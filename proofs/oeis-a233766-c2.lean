import OMAStatements.S_oeis_a233766_c2

open OMA.S_oeis_a233766_c2 PowerSeries

namespace Correction

local instance : DecidablePred eligible := fun n => by unfold eligible; infer_instance

private theorem shift (m : ℕ) : eligible (m + 120) ↔ eligible m := by
  unfold eligible
  omega

private theorem countShift (m : ℕ) :
    Nat.count eligible (m + 120) = Nat.count eligible m + 32 := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [Nat.succ_add, Nat.count_succ eligible (m + 120), Nat.count_succ eligible m, ih]
    simp only [shift]
    omega

private theorem rootShift (m : ℕ) : roots (m + 24) = roots m := by
  induction m with
  | zero => decide +kernel
  | succ m ih => rw [Nat.succ_add, roots, ih]; rfl

private def pos : List ℕ :=
  [1,7,11,13,17,19,23,29,31,37,41,43,47,49,53,59,
   61,67,71,73,77,79,83,89,91,97,101,103,107,109,113,119]

private def val (i : ℕ) := numerator[i]?.getD 0

set_option maxHeartbeats 2000000 in
private theorem block : ∀ i : Fin 32,
    let m := pos[i.val]?.getD 0
    eligible m ∧ Nat.count eligible m = i.val ∧
      (roots (m - 1)).1 = val (i.val + 1) := by
  decide +kernel

private theorem witness (i : ℕ) : ∃ m, eligible m ∧ Nat.count eligible m = i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < 32
    · have b := block ⟨i,hi⟩
      exact ⟨_, b.1, b.2.1⟩
    obtain ⟨m, hm, hc⟩ := ih (i-32) (by omega)
    exact ⟨m+120, (shift m).mpr hm, by rw [countShift, hc]; omega⟩

private theorem period (n : ℕ) (hn : 0 < n) : a (n+32) = a n := by
  obtain ⟨m,hm,hc⟩ := witness (n-1)
  have hp : 0 < m := by unfold eligible at hm; omega
  have h := countShift m
  rw [hc] at h
  simp only [a, if_neg (by omega : n+32 ≠ 0), if_neg hn.ne']
  rw [show n+32-1 = n-1+32 by omega, ← h, Nat.nth_count ((shift m).mpr hm),
      ← hc, Nat.nth_count hm, show m+120-1 = m-1+24+24+24+24+24 by omega]
  simp only [rootShift]

private theorem initial (n : ℕ) (hn : n ≤ 32) : a n = val n := by
  cases n with
  | zero => rfl
  | succ i =>
    let m := pos[i]?.getD 0
    have b : eligible m ∧ Nat.count eligible m = i ∧
        (roots (m-1)).1 = val (i+1) := block ⟨i, by omega⟩
    have e : Nat.nth eligible i = m := b.2.1 ▸ Nat.nth_count b.1
    simp only [a, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, e]
    exact b.2.2

private theorem least (p : ℕ) (hp : 0 < p) (h : ∀ n, 0 < n → a (n+p) = a n) :
    32 ≤ p := by
  by_contra! lt
  have test : ∀ j : Fin 32, 0 < j.val → ∃ i : Fin 32,
      val (if i.val+1+j.val ≤ 32 then i.val+1+j.val else i.val+1+j.val-32) ≠
        val (i.val+1) := by decide +kernel
  obtain ⟨i, hi⟩ := test ⟨p,lt⟩ hp
  apply hi
  change val (if i.val+1+p ≤ 32 then i.val+1+p else i.val+1+p-32) = _
  rw [← initial (i.val+1) (by omega), ← h _ (by omega)]
  split
  · exact (initial _ (by omega)).symm
  · rw [← initial _ (by omega), ← period (i.val+1+p-32) (by omega),
        Nat.sub_add_cancel (by omega)]

end Correction

open Correction

theorem OMA.solution : type_of% @OMA.S_oeis_a233766_c2.main := by
  refine ⟨⟨⟨by decide, period⟩, fun p hp => least p hp.1 hp.2⟩, ?_⟩
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_mk, coeff_mk]
  by_cases h : n ≤ 32
  · rw [initial n h]
    by_cases he : 32 ≤ n
    · have : n = 32 := by omega
      subst n
      simp [a, val]
    · simp [he, val]
  · have e := period (n-32) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at e
    rw [if_pos (by omega), e, sub_self, List.getElem?_eq_none (by
      change 33 ≤ n
      omega)]
    simp
