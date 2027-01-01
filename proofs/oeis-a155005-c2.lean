import OMAStatements.S_oeis_a155005_c2

open OMA.S_oeis_a155005_c2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in

-- 核对源表第 19、20 项对应的 A121041 计数。
private theorem checkCounts : count 1125000 = 19 ∧ count 3124800 = 20 := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a155005_c2.main) := by
  intro h
  have hc : count 1125000 = 20 := (h 3 (by decide)).1.2
  exact (by decide : (19 : ℕ) ≠ 20) (checkCounts.1.symm.trans hc)
