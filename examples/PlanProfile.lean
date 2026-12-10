import PlanData
open Examples RocmLeanVerify

def main : IO UInt32 := do
  if decide Contract then return 0
  if !(decide (Protocol candidate.body)) then IO.eprintln "refuted: plan protocol"; return 21
  let lanes := List.finRange sourceAt.size
  for i in lanes do
    let (s,p,g) := (candidate.source i,candidate.putAt i,candidate.getAt i)
    if !(decide (Legal (16*lanes.length) 16 16 s ∧ Legal (16*lanes.length) 16 16 p)) ||
       lanes.any (fun j => i != j && candidate.putAt j == p) ||
       !lanes.any (fun j => candidate.putAt j == g && candidate.source j == expected i) then
      IO.eprintln s!"refuted: lane={i} source/put/get={(s,p,g)} expectedSource={expected i}"
      return 21
  IO.eprintln "unknown: no plan witness"; return 22
