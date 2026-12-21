import GemmPackets
import GemmOutput

open RocmLeanVerify RocmLeanVerify.Offset GemmPackets
namespace GemmEndToEnd

-- The address projection forgets numeric VGPR results. They must not
-- silently replace a pinned fragment between its DS read and its MFMA.
-- This is an additional destination check, not the instruction decoder.
-- Only the tracked DS reads may refresh pinned VGPRs. Other known forms
-- must write below v112 or have no architectural VGPR destination.
def preservesPinned (code : List (List Nat)) := code.all fun row => Id.run do
  let w :: ws := row | return false
  let s := w/2^23 -- operand/control legality is checked by the wave replay
  if 0x100≤s && s<0x140 then return Scalar.integer (s-0x100)
  if 0x160≤s && s≤0x16f then return true -- ordinary SOPK ALU
  if s==0x17d then return [0,1,48].contains (w/256%256) -- mov or abs
  if 0xbf00≤w/65536 && w/65536≤0xbf0b then return true
  if [0xbf80,0xbf84,0xbf85,0xbf87,0xbf8a,0xbf8c].contains (w/65536) then return ws.isEmpty
  if [0x3000,0x3001,0x3002,0x3003].contains (w/0x40000) then return ws.length==1 -- SMEM -> SGPR
  if [0xd86c,0xd9fe].contains (w/65536) || w==0xe0511000 || w==0xe05d1000 then return ws.length==1 -- DS read or direct LDS fill
  if (Ingress.AccMove.decode w ws).isSome then return w/256==0xd3d940 && ws==[0x18000080] -- only tracked AGPR zeroing
  if w==0xd3ac0000 then return (VMWindow.matrixOp row).isSome
  if let some op := Ingress.IntALU.decode w ws then return op.dst<112
  if w/2^25==0x3f then -- readfirstlane is scalar; these other VOP1 results are single VGPRs
    let op := w/512%256
    return op==2 || ([1,6,7,35].contains op && w/2^17%256<112)
  if w/2^25==5 then return w/2^17%256<112 -- mul_f32 in alternate path
  return [0xd28500,0xd1c800,0xd1f300,0xd1ff00,0xd20000,0xd20100,0xd20200,0xd23405,0xd23406].contains (w/256) && w%256<112

theorem pinned : preservesPinned (GemmFlow.entry++guardedWords++GemmMatrix.readyExit) = true ∧
    preservesPinned [[0x7f000280]] = false := by decide +kernel

-- Same width as a known VALU; a new opcode or cross-bank read must not pass
-- merely because the checker did not recognize its write to v112.
example : !preservesPinned [[0xd1340070,0x00020902]] &&
    !preservesPinned [[0xd3d84070,0x18000106]] && !preservesPinned [[0xb9000000]] && !preservesPinned [[0xffffffff]] := by decide +kernel

-- Turn the compact wave's bound into an unclamped, backed global token
-- for an arbitrary physical producer lane. The scalar uniform offset is
-- checked against backing independently of the VGPR resource range check.
theorem raw_packet (r : Ingress.Resource) (cap bytes soff v last : Nat) (width : bytes=4 ∨ bytes=16)
    (raw : r.control=0x20000) (ptr : r.base%bytes=0) (sa : soff%bytes=0) (va : v%bytes=0)
    (inside : v+bytes≤last) (records : last≤r.records) (backing : soff+last≤cap) (range : r.base+cap≤2^48) :
    r.packet cap bytes v (soff+v) = some (some (r.base+soff+v)) := by
  have valid : v<r.records := by rcases width with rfl|rfl <;> omega
  have bound : soff+(v+bytes)≤cap := by omega
  have align : (soff+v)%bytes=0 := by rw [Nat.add_mod,sa,va]; simp
  have legal : ((bytes==4 || bytes==16) && r.control==0x20000 && r.base%bytes==0 && v%bytes==0 &&
      (soff+v)%bytes==0 && r.base+cap≤2^48) = true := by
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]; exact ⟨⟨⟨⟨⟨width,raw⟩,ptr⟩,va⟩,align⟩,range⟩
  have backed : (decide (v+bytes≤r.records) && decide (soff+(v+bytes)≤cap)) = true := by
    simp only [Bool.and_eq_true,decide_eq_true_eq]; exact ⟨Nat.le_trans inside records,bound⟩
  simp only [Ingress.Resource.packet,legal,guard,ite_true,pure,bind,Option.bind]
  rw [if_neg (Nat.not_le_of_lt valid)]; simp only [backed,ite_true,Nat.add_assoc]

private def approved (s : Snap) (x y : Nat) (fr : Array Packet) :=
  (List.range 4).all fun w => match fr[w]? with | some (.mat op) => accepts s x y w op | _ => false

private theorem progress (h : issue m k x y s fr = some t) :
    t.matrices=s.matrices ∨ (t.matrices=s.matrices+1 ∧ approved s x y fr=true) := by
  unfold issue at h
  cases size : fr.size==4 <;> simp [size,guard] at h
  · cases h
  · split at h
    · split at h
      · rename_i ok; cases h; exact Or.inr ⟨rfl,by simpa [approved] using ok⟩
      · cases h
    · cases out : memory m k x y s fr with
      | none => simp [out] at h
      | some r => simp [out] at h; cases h; exact Or.inl rfl

-- Deterministic matrix observer. No chosen fragment or schedule snapshot
-- can be slipped in as an extra witness to the numerical theorem.
def findMatrix (m k x y q : Nat) (s : Snap) : Block → Option (Snap × Array Packet)
  | [] => none
  | fr::fs => do
    let t ← issue m k x y s fr
    if s.matrices==q && t.matrices==q+1 then return (s,fr)
    findMatrix m k x y q t fs

private theorem found (fs : Block) (h : fs.foldlM (issue m k x y) s = some last)
    (lo : s.matrices≤q) (hi : q<last.matrices) :
    ∃ u fr, findMatrix m k x y q s fs = some (u,fr) ∧ u.matrices=q ∧ approved u x y fr=true := by
  induction fs generalizing s with
  | nil => simp at h; cases h; exfalso; omega
  | cons f fs ih =>
    cases e : issue m k x y s f with
    | none => simp [List.foldlM_cons,e] at h
    | some t =>
      simp [List.foldlM_cons,e] at h
      rcases Decidable.em (q<t.matrices) with earlier|later
      · rcases progress e with eq|⟨eq,ok⟩
        · exfalso; omega
        · have same : s.matrices=q := by omega
          refine ⟨s,f,?_,same,ok⟩
          rw [findMatrix,e]; change (if _ then _ else _) = _
          exact if_pos (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr same,beq_iff_eq.mpr (eq.trans (congrArg (·+1) same))⟩)
      · obtain ⟨u,fr,atU,n,ok⟩ := ih h (by omega)
        have no : t.matrices≠q+1 := by omega
        refine ⟨u,fr,?_,n,ok⟩
        rw [findMatrix,e]; change (if _ then _ else _) = _
        rw [if_neg (fun h => no (eq_of_beq (Bool.and_eq_true_iff.mp h).2))]; exact atU

private theorem flat (bs : List Block) (h : bs.foldlM (batch m k x y) s = some last) :
    bs.flatten.foldlM (issue m k x y) s = some last := by
  induction bs generalizing s with
  | nil => exact h
  | cons b bs ih =>
    cases e : batch m k x y s b with
    | none => simp [List.foldlM_cons,e] at h
    | some t =>
      simp [List.foldlM_cons,e] at h
      unfold batch at e; simp [guard] at e; split at e
      · simp at e; simp [List.foldlM_append,e,ih h]
      · cases e

private def axisA (l : Fin 64) (z : Fin 4) : Fin 16 := ⟨4*(l.val/16)+z.val,by have := l.isLt; have := z.isLt; omega⟩
private def axisB (l : Fin 64) : Fin 16 := ⟨l.val%16,by omega⟩

-- The two data ranges are interpreted by their actual global byte tokens;
-- only the dedicated scale buffers carry the unit E8M0 coefficient.
def sample (bs : List Block) (m k x y : Nat) (bytes : Nat → BitVec 8)
    (w : Fin 4) (l : Fin 64) (z : Fin 4) (i : Fin 64) (j : Nat) : Option Int := do
  let (s,fr) ← findMatrix m k x y (64*(j/128)+i.val) {} bs.flatten
  let .mat op ← fr[w.val]? | none
  let d : Fin 128 := ⟨j%128,by omega⟩
  let a := (operand s w 0 (d.val/64) op).1; let b := (operand s w 1 (d.val/64) op).1
  guard ((operand s w 0 2 op).1.arg==2 && (operand s w 1 2 op).1.arg==3)
  return GemmMatrix.coeff (bytes (physicalByte a k (axisA l z) d))*GemmMatrix.coeff (bytes (physicalByte b k (axisB l) d))

private theorem sample_eq (bs : List Block) (run : bs.foldlM (batch m k x y) {} = some last)
    (count : last.matrices=64*(k/128)) (multiple : k%128=0)
    (bytes : Nat → BitVec 8) (w : Fin 4) (l : Fin 64) (z : Fin 4) (i : Fin 64) (j : Nat) (hj : j<k) :
    let pos := GemmMatrix.output w l (4*i.val+z.val)
    sample bs m k x y bytes w l z i j = some (GemmMatrix.coeff (bytes (GemmFlow.base 0+(256*x+pos.1)*k+j))*
                                              GemmMatrix.coeff (bytes (GemmFlow.base 1+(256*y+pos.2)*k+j))) := by
  let q := 64*(j/128)+i.val
  have hi : q<last.matrices := by dsimp [q]; have := i.isLt; omega
  obtain ⟨s,fr,hit,t,ok⟩ := found bs.flatten (flat bs run) (q:=q) (Nat.zero_le _) hi
  have approvedW := List.all_eq_true.mp ok w.val (List.mem_range.mpr w.isLt)
  cases atW : fr[w.val]? with
  | none => simp [atW] at approvedW
  | some p =>
    cases p <;> simp [atW] at approvedW
    rename_i op
    let tag : Fin 3 := ⟨j%128/64,by omega⟩
    have a := delivered approvedW (0 : Fin 2) tag; have b := delivered approvedW (1 : Fin 2) tag
    have sa := delivered approvedW (0 : Fin 2) (2 : Fin 3); have sb := delivered approvedW (1 : Fin 2) (2 : Fin 3)
    have mt : s.matrices%64=i.val := by dsimp [q] at t; have := i.isLt; omega
    have et : s.matrices/64=j/128 := by dsimp [q] at t; have := i.isLt; omega
    have small : j%128/64≠2 := by omega
    have depth : 128*(j/128)+j%128=j := by omega
    have group : (4*i.val+z.val)/4=i.val := by have := z.isLt; omega
    have tail : (4*i.val+z.val)%4=z.val := by have := z.isLt; omega
    dsimp only [q] at hit
    have scA : (operand s w 0 2 op).1.arg=2 := congrArg Slice.arg sa
    have scB : (operand s w 1 2 op).1.arg=3 := congrArg Slice.arg sb
    have gate := Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr scA,beq_iff_eq.mpr scB⟩
    have noHalf : ¬(tag.val==2)=true := fun h => small (eq_of_beq h)
    rw [if_neg noHalf] at a b
    simp only [sample,hit,atW,bind,Option.bind,gate,guard,ite_true,pure]
    simp [tag] at a b
    have oa : origin x y w i 0 = 256*x+128*(i.val/32)+64*(w.val/2)+16*(i.val/4%4) := rfl
    have ob : origin x y w i 1 = 256*y+128*(i.val/16%2)+64*(w.val%2)+16*(i.val%4) := rfl
    simp [physical_eq,a,b,mt,et,oa,ob,axisA,axisB,GemmMatrix.output,group,tail,Nat.add_assoc,depth]

private theorem rowBits : ∀ a b : Fin 2, ∀ c d e : Fin 4,
    let r := 128*a.val+64*b.val+16*c.val+4*d.val+e.val
    r<256 ∧ r/128=a.val ∧ r/64%2=b.val ∧ r/16%4=c.val ∧ r/4%4=d.val ∧ r%4=e.val := by decide +kernel
private theorem colBits : ∀ a b : Fin 2, ∀ c : Fin 4, ∀ d : Fin 16,
    let n := 128*a.val+64*b.val+16*c.val+d.val
    n<256 ∧ n/128=a.val ∧ n/64%2=b.val ∧ n/16%4=c.val ∧ n%16=d.val := by decide +kernel
private theorem accBits : ∀ a : Fin 256,
    128*(a.val/4/32)+64*(a.val/4/16%2)+16*(a.val/4/4%4)+4*(a.val/4%4)+a.val%4=a.val := by decide +kernel

-- The inverse map is also a left inverse: two active lanes cannot race on
-- the same output element, including in different 256-row/column blocks.
theorem inverse (w : Fin 4) (l : Fin 64) (a : Fin 256) :
    let (r,c) := GemmMatrix.output w l a
    r<256 ∧ c<256 ∧ 2*(r/64%2)+c/64%2=w.val ∧ 16*(r/4%4)+c%16=l.val ∧
      128*(r/128)+64*(c/128)+16*(r/16%4)+4*(c/16%4)+r%4=a.val := by
  have := w.isLt; have := l.isLt; have := a.isLt
  obtain ⟨rb,rh,rw,rt,rl,rz⟩ := rowBits ⟨a.val/4/32,by omega⟩ ⟨w.val/2,by omega⟩
    ⟨a.val/4/4%4,by omega⟩ ⟨l.val/16,by omega⟩ ⟨a.val%4,by omega⟩
  obtain ⟨cb,ch,cw,ct,cl⟩ := colBits ⟨a.val/4/16%2,by omega⟩ ⟨w.val%2,by omega⟩
    ⟨a.val/4%4,by omega⟩ ⟨l.val%16,by omega⟩
  simp only [GemmMatrix.output,rh,rw,rt,rl,rz,ch,cw,ct,cl,accBits a]
  exact ⟨rb,cb,by omega,by omega,True.intro⟩

private theorem site (r c : Fin m) (w : Fin 4) (l : Fin 64) (a : Fin 256)
    (layout : GemmMatrix.output w l a = (r.val%256,c.val%256)) : ∃ p : MatrixStore.Plane,
    (a.val,p) ∈ GemmOutput.expected m m (r.val/256) (c.val/256) w ∧ p.atLane l=2*(r.val*m+c.val) := by
  have row := congrArg Prod.fst layout; have col := congrArg Prod.snd layout
  have r0 : (GemmMatrix.output w 0 a).1≤(GemmMatrix.output w l a).1 := by simp [GemmMatrix.output]
  have c0 : (GemmMatrix.output w 0 a).2≤(GemmMatrix.output w l a).2 := by simp [GemmMatrix.output]
  have actual : 256*(r.val/256)+(GemmMatrix.output w l a).1=r.val ∧ 256*(c.val/256)+(GemmMatrix.output w l a).2=c.val := by
    change (GemmMatrix.output w l a).1=r.val%256 at row
    change (GemmMatrix.output w l a).2=c.val%256 at col
    constructor <;> omega
  have ok : 256*(r.val/256)+(GemmMatrix.output w 0 a).1<m ∧ 256*(c.val/256)+(GemmMatrix.output w 0 a).2<m := by
    have := r.isLt; have := c.isLt; constructor <;> omega
  have tar : ∃ p, GemmOutput.target m m (r.val/256) (c.val/256) w a = some p := ⟨_,by rw [GemmOutput.target,if_pos ok]⟩
  obtain ⟨p,hp⟩ := tar; refine ⟨p,?_,?_⟩
  · exact (GemmOutput.member_iff ..).mpr ⟨a.isLt,hp⟩
  · rw [GemmOutput.lane_address _ _ _ _ _ _ l _ hp,actual.1,Nat.add_assoc,actual.2]

theorem covers (r c : Fin m) (h : ∀ w : Fin 4, GemmOutput.observed m m (r.val/256) (c.val/256) w =
    some (GemmOutput.expected m m (r.val/256) (c.val/256) w)) :
    ∃ (w : Fin 4) (l : Fin 64) (a : Fin 256) (p : MatrixStore.Plane),
    (a.val,p) ∈ (GemmOutput.observed m m (r.val/256) (c.val/256) w).getD [] ∧ p.atLane l=2*(r.val*m+c.val) := by
  obtain ⟨hw,hl,ha,layout⟩ := GemmMatrix.unique_output ⟨r.val%256,by omega⟩ ⟨c.val%256,by omega⟩
  let w : Fin 4 := ⟨_,hw⟩; let l : Fin 64 := ⟨_,hl⟩; let a : Fin 256 := ⟨_,ha⟩
  refine ⟨w,l,a,?_⟩; rw [h w]; exact site r c w l a layout

theorem frame (m bx by_ w a : Nat) (hm : m%16=0) (l : Fin 64) (p : MatrixStore.Plane)
    (store : (a,p) ∈ GemmOutput.expected m m bx by_ w) : p.atLane l+2 ≤ 2*(m*m) := by
  have h := ((GemmOutput.member_iff ..).mp store).2
  have someP : (GemmOutput.target m m bx by_ w a).isSome := by rw [h]; rfl
  obtain ⟨row,col⟩ := GemmOutput.lane_bounds _ _ _ _ _ _ hm hm l someP
  have le := Nat.mul_le_mul_right m row
  rw [Nat.succ_mul] at le
  rw [GemmOutput.lane_address _ _ _ _ _ _ l _ h]; omega

-- The sum below samples the operand generations *at the decoded MFMA*,
-- not the intended matrix inputs. The equality follows from successful
-- execution, the producer-lane inverse and the guarded AGPR writeback.
def Result (m k x y : Nat) : Prop :=
    preservesPinned (GemmFlow.entry++guardedWords++GemmMatrix.readyExit) = true ∧ ∃ bs : List Block, (∀ w : Fin 4, stream m k x y w = some (projection bs w)) ∧
    (∀ w : Fin 4, (GemmFlow.wave m m k x y w).map (fun (_,s) => GemmFlow.outputInputs m m x y w s) = some true) ∧
    ∀ (bytes : Nat → BitVec 8),
      (∀ r j, (GridDot.eighth (bytes (GemmFlow.base 0+r*k+j))).isSome) →
      (∀ c j, (GridDot.eighth (bytes (GemmFlow.base 1+c*k+j))).isSome) →
    ∀ (w : Fin 4) (l : Fin 64) (z : Fin 4) (i : Fin 64) (p : MatrixStore.Plane),
      ((GemmOutput.observed m m x y w).getD []).contains (4*i.val+z.val,p) = true →
    let pos := GemmMatrix.output w l (4*i.val+z.val)
    let row := 256*x+pos.1; let col := 256*y+pos.2
    let fp := GridDot.accum 143 ((List.range k).map fun j => (sample bs m k x y bytes w l z i j).getD 0)
    p.atLane l = 2*(row*m+col) ∧
    fp = ((List.range k).map fun j => GemmMatrix.coeff (bytes (GemmFlow.base 0+row*k+j))*
      GemmMatrix.coeff (bytes (GemmFlow.base 1+col*k+j))).sum*(2^143:Nat) ∧
    ∃ half, Rounding.halfMagnitude (Rounding.pack (if fp<0 then 1 else 0) fp.natAbs) = some half ∧
      2*fp.natAbs ≤ 2*half+2^(Rounding.shift fp.natAbs) ∧ 2*half ≤ 2*fp.natAbs+2^(Rounding.shift fp.natAbs)

theorem result (cert : Certified m k x y) (hk : k≤1024) (multiple : k%128=0)
    (output : ∀ w : Fin 4, GemmOutput.observed m m x y w = some (GemmOutput.expected m m x y w)) :
    Result m k x y := by
  obtain ⟨bs,last,bound,live,run,count⟩ := cert
  refine ⟨pinned.1,bs,bound,live,?_⟩; intro bytes ha hb w l z i p present
  rw [output w] at present
  let A := fun r j => bytes (GemmFlow.base 0+r*k+j); let B := fun c j => bytes (GemmFlow.base 1+c*k+j)
  let a := fun r j => GemmMatrix.coeff (A (256*x+r) j); let b := fun c j => GemmMatrix.coeff (B (256*y+c) j)
  have same : ((List.range k).map fun j => (sample bs m k x y bytes w l z i j).getD 0) =
      (List.range k).map (GemmMatrix.term (GemmMatrix.operation i) a b w l z) := by
    apply List.map_congr_left; intro j hj
    rw [sample_eq bs run count multiple bytes w l z i j (List.mem_range.mp hj),GemmMatrix.routed w l z i j a b]; rfl
  dsimp only; rw [same]
  simpa only [A,B,a,b,Nat.add_assoc] using GemmOutput.stored_dot m m x y k hk w l i z p (List.mem_of_elem_eq_true present) A B ha hb

theorem output_checked (side : m=256 ∨ m=272) (hx : 256*x<m) (hy : 256*y<m) (w : Fin 4) :
    GemmOutput.observed m m x y w = some (GemmOutput.expected m m x y w) := by
  rcases side with rfl|rfl
  · have a : x=0 := by omega
    have b : y=0 := by omega
    subst x; subst y; exact GemmOutput.fullTile w
  · exact GemmOutput.edgeTile ⟨x,by omega⟩ ⟨y,by omega⟩ w

theorem dispatch (cert : Certified m k x y) (side : m=256 ∨ m=272) (hx : 256*x<m) (hy : 256*y<m)
    (hk : k≤1024) (whole : k%128=0) : Result m k x y := result cert hk whole (output_checked side hx hy)

end GemmEndToEnd
