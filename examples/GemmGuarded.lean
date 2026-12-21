import GemmLaunch
import Startup272K384
import Startup272K512
import Startup272K640
import Startup272K1024

open RocmLeanVerify GemmLaunch
namespace GemmGuarded

theorem startup : ∀ k ∈ [384,512,640,1024], ∀ w : Fin 4, startupCheck true 272 k 1 1 w = some () := by
  intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact k272_384
  · exact k272_512
  · exact k272_640
  · exact k272_1024

theorem order (e : Execution (Fin 4) safeTrace) (w v : Fin 4) (rd : Fin 24) (wr : Fin 12) :
    e.complete w (52+rd.val) < e.issue v (78+wr.val) := by
  have h : ∀ i : Fin 24, Published safeTrace (52+i.val) 78 := by decide +kernel
  have early := published_before_consume e (h rd) w v
  by_cases zero : wr.val=0
  · simpa [zero] using early
  · have len : safeTrace.length = 91 := by decide +kernel
    have valid : 78+wr.val < safeTrace.length := by have := wr.isLt; omega
    exact Nat.lt_trans early (Nat.lt_of_le_of_lt (e.issue_return v _ (by omega)) (e.in_wave v _ _ (by omega) valid))

end GemmGuarded
