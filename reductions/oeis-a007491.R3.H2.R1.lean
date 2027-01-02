import OMAReductions.R_oeis_a007491_R3
import Mathlib

/-!
Threshold split of `oeis-a007491.R3.H2` at `p = 600`.

`H1` is the finite range `p ≤ 600`, proved below as `H1_holds`: for every prime `p ≤ 600` the value
`m = ⌊√(p^3)⌋` is certified by `Nat.eq_sqrt` and the least prime above `m^2` is given.
`H2` is the open range `p > 600`.
-/

namespace OMA.R_oeis_a007491_R3_H2_R1

private theorem blk_2 (p : ℕ) (hlo : 2 ≤ p) (hhi : p ≤ 51) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ (Nat.sqrt (p^3))^2 < q ∧ q < (Nat.sqrt (p^3)+1)^2 := by
  interval_cases p
  · rw [show Nat.sqrt (2^3) = 2 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · rw [show Nat.sqrt (3^3) = 5 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (5^3) = 11 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (7^3) = 18 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (11^3) = 36 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨1297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (13^3) = 46 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨2129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (17^3) = 70 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨4903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (19^3) = 82 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨6733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (23^3) = 110 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨12101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (29^3) = 156 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨24337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (31^3) = 172 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨29587, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (37^3) = 225 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨50627, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (41^3) = 262 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨68659, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (43^3) = 281 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨78977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (47^3) = 322 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨103687, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem blk_52 (p : ℕ) (hlo : 52 ≤ p) (hhi : p ≤ 101) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ (Nat.sqrt (p^3))^2 < q ∧ q < (Nat.sqrt (p^3)+1)^2 := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (53^3) = 385 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨148229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (59^3) = 453 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨205211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (61^3) = 476 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨226601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (67^3) = 548 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨300317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (71^3) = 598 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨357611, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (73^3) = 623 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨388133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (79^3) = 702 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨492839, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (83^3) = 756 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨571541, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (89^3) = 839 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨703943, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (97^3) = 955 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨912031, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (101^3) = 1015 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨1030241, by norm_num, by norm_num, by norm_num⟩

private theorem blk_102 (p : ℕ) (hlo : 102 ≤ p) (hhi : p ≤ 151) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ (Nat.sqrt (p^3))^2 < q ∧ q < (Nat.sqrt (p^3)+1)^2 := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (103^3) = 1045 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨1092041, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (107^3) = 1106 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨1223237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (109^3) = 1137 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨1292783, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (113^3) = 1201 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨1442411, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (127^3) = 1431 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨2047781, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (131^3) = 1499 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨2247019, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (137^3) = 1603 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨2569649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (139^3) = 1638 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨2683049, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (149^3) = 1818 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨3305147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (151^3) = 1855 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨3441041, by norm_num, by norm_num, by norm_num⟩

private theorem blk_152 (p : ℕ) (hlo : 152 ≤ p) (hhi : p ≤ 201) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ (Nat.sqrt (p^3))^2 < q ∧ q < (Nat.sqrt (p^3)+1)^2 := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (157^3) = 1967 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨3869101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (163^3) = 2081 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨4330567, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (167^3) = 2158 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨4656973, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (173^3) = 2275 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨5175637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (179^3) = 2394 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨5731259, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (181^3) = 2435 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨5929283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (191^3) = 2639 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨6964343, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (193^3) = 2681 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨7187767, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (197^3) = 2765 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨7645237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (199^3) = 2807 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨7879253, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem blk_202 (p : ℕ) (hlo : 202 ≤ p) (hhi : p ≤ 251) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ (Nat.sqrt (p^3))^2 < q ∧ q < (Nat.sqrt (p^3)+1)^2 := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (211^3) = 3064 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨9388103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (223^3) = 3330 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨11088907, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (227^3) = 3420 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨11696413, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (229^3) = 3465 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨12006229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (233^3) = 3556 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨12645163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (239^3) = 3694 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨13645691, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (241^3) = 3741 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨13995089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (251^3) = 3976 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨15808601, by norm_num, by norm_num, by norm_num⟩

private theorem blk_252 (p : ℕ) (hlo : 252 ≤ p) (hhi : p ≤ 301) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ (Nat.sqrt (p^3))^2 < q ∧ q < (Nat.sqrt (p^3)+1)^2 := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (257^3) = 4120 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨16974401, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (263^3) = 4265 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨18190241, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (269^3) = 4411 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨19456937, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (271^3) = 4461 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨19900537, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (277^3) = 4610 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨21252107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (281^3) = 4710 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨22184117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (283^3) = 4760 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨22657639, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (293^3) = 5015 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨25150283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem blk_302 (p : ℕ) (hlo : 302 ≤ p) (hhi : p ≤ 351) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ (Nat.sqrt (p^3))^2 < q ∧ q < (Nat.sqrt (p^3)+1)^2 := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (307^3) = 5379 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨28933649, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (311^3) = 5484 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨30074263, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (313^3) = 5537 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨30658387, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (317^3) = 5644 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨31854751, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (331^3) = 6022 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨36264497, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (337^3) = 6186 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨38266607, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (347^3) = 6463 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨41770387, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (349^3) = 6519 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨42497369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem blk_352 (p : ℕ) (hlo : 352 ≤ p) (hhi : p ≤ 401) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ (Nat.sqrt (p^3))^2 < q ∧ q < (Nat.sqrt (p^3)+1)^2 := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (353^3) = 6632 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨43983463, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (359^3) = 6802 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨46267211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (367^3) = 7030 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨49420909, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (373^3) = 7203 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨51883211, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (379^3) = 7378 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨54434899, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (383^3) = 7495 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨56175029, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (389^3) = 7672 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨58859597, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (397^3) = 7910 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨62568101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (401^3) = 8030 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨64480901, by norm_num, by norm_num, by norm_num⟩

private theorem blk_402 (p : ℕ) (hlo : 402 ≤ p) (hhi : p ≤ 451) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ (Nat.sqrt (p^3))^2 < q ∧ q < (Nat.sqrt (p^3)+1)^2 := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (409^3) = 8271 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨68409457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (419^3) = 8576 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨73547777, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (421^3) = 8638 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨74615053, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (431^3) = 8947 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨80048821, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (433^3) = 9010 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨81180101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (439^3) = 9198 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨84603217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (443^3) = 9324 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨86936977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (449^3) = 9514 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨90516203, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem blk_452 (p : ℕ) (hlo : 452 ≤ p) (hhi : p ≤ 501) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ (Nat.sqrt (p^3))^2 < q ∧ q < (Nat.sqrt (p^3)+1)^2 := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (457^3) = 9769 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨95433367, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (461^3) = 9898 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨97970417, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (463^3) = 9962 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨99241469, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (467^3) = 10091 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨101828327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (479^3) = 10483 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨109893299, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (487^3) = 10747 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨115498013, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (491^3) = 10879 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨118352651, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (499^3) = 11146 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨124233353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem blk_502 (p : ℕ) (hlo : 502 ≤ p) (hhi : p ≤ 551) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ (Nat.sqrt (p^3))^2 < q ∧ q < (Nat.sqrt (p^3)+1)^2 := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (503^3) = 11281 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨127260977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (509^3) = 11483 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨131859313, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (521^3) = 11892 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨141419671, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (523^3) = 11960 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨143041603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (541^3) = 12583 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨158331893, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (547^3) = 12793 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨163660877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem blk_552 (p : ℕ) (hlo : 552 ≤ p) (hhi : p ≤ 600) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ (Nat.sqrt (p^3))^2 < q ∧ q < (Nat.sqrt (p^3)+1)^2 := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (557^3) = 13145 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨172791037, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (563^3) = 13358 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨178436171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (569^3) = 13572 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨184199201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (571^3) = 13644 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨186158761, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (577^3) = 13860 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨192099623, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (587^3) = 14221 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨202236847, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (593^3) = 14440 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨208513603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [show Nat.sqrt (599^3) = 14660 from (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm]
    exact ⟨214915601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)

private theorem grp_2 (p : ℕ) (hlo : 2 ≤ p) (hhi : p ≤ 600) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ (Nat.sqrt (p^3))^2 < q ∧ q < (Nat.sqrt (p^3)+1)^2 := by
  rcases Nat.lt_or_ge p 52 with g51 | g51
  · exact blk_2 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 102 with g101 | g101
  · exact blk_52 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 152 with g151 | g151
  · exact blk_102 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 202 with g201 | g201
  · exact blk_152 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 252 with g251 | g251
  · exact blk_202 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 302 with g301 | g301
  · exact blk_252 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 352 with g351 | g351
  · exact blk_302 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 402 with g401 | g401
  · exact blk_352 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 452 with g451 | g451
  · exact blk_402 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 502 with g501 | g501
  · exact blk_452 p (by omega) (by omega) hp
  rcases Nat.lt_or_ge p 552 with g551 | g551
  · exact blk_502 p (by omega) (by omega) hp
  exact blk_552 p (by omega) (by omega) hp

private theorem small (p : ℕ) (hlo : 2 ≤ p) (hhi : p ≤ 600) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ (Nat.sqrt (p^3))^2 < q ∧ q < (Nat.sqrt (p^3)+1)^2 := by
  exact grp_2 p (by omega) (by omega) hp

/-- The finite range `p ≤ 600` (proved below as `H1_holds`). -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 600 → p.Prime →
    let m := Nat.sqrt (p^3)
    ∃ q : ℕ, q.Prime ∧ m^2 < q ∧ q < (m+1)^2

/-- The open range `p > 600`. -/
def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime →
    let m := Nat.sqrt (p^3)
    ∃ q : ℕ, q.Prime ∧ m^2 < q ∧ q < (m+1)^2

theorem H1_holds : H1 := fun p hle hp => small p hp.two_le hle hp

theorem main : H1 → H2 → OMA.R_oeis_a007491_R3.H2 := by
  intro h1 h2 p hp
  by_cases hle : p ≤ 600
  · exact h1 p hle hp
  · exact h2 p (by omega) hp

end OMA.R_oeis_a007491_R3_H2_R1
