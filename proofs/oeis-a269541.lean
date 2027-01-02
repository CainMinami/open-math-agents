import OMAStatements.S_oeis_a269541

-- Adapted from the upstream proof of A269540.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/proofs/oeis-a269540.lean
open PowerSeries Finset
open OMA.S_oeis_a269541

abbrev R (x y : ℕ) := y = x + 1 ∨ x = y + 1

lemma V k : let I := range (k+2); (∑ x ∈ I, ∑ y ∈ I, if R x y then 1 else 0 : ℚ) = 2 * k + 2 ∧ (∑ x ∈ I, ∑ y ∈ I, (if R x y then 1 else 0) * ∑ z ∈ I, if R y z then 1 else 0 : ℚ) = 4 * k + 2 := by
  dsimp only
  have h x := sum_congr (@rfl _ (range (k+2))) λ y _ ↦
    show (if R x y then 1 else 0 : ℚ) = (if y = x + 1 then 1 else 0 : ℚ) + if y = x - 1 then if 0 < x then 1 else 0 else 0 by grind
  simp [sum_add_distrib, -sum_boole] at h
  constructor
  on_goal 2 =>
    rw [sum_comm]
    simp only [← sum_mul]
    simp only [R,or_comm] at h ⊢
  all_goals
    simp only [h]
    rw [sum_range_succ, sum_range_succ']
  · rw [sum_eq_card_nsmul (b := 2)] <;> simp <;> grind
  rw [sum_eq_card_nsmul (b := 4)] <;> simp <;> grind

lemma D k : (a (k+1) : ℚ) = 30+k*(149+k*(292+k*(303+k*(190+k*(69+k*(k+14)))))) := by
  let F m (v : Fin (k + 2)) l : ℚ := ∑ x : Fin m → Fin (k + 2), if (l ++ reps (Fin.cons v x : Fin (m + 1) → _)).IsChain λ p c : Fin (k+2) ↦ R p c then 1 else 0
  have P m v l : F (m + 1) v l = ∑ y, F m y l - F m v l + F m v (l ++ [v]) := by
    have J x : reps (Fin.cons v x : Fin (m + 2) → _) = if v = x 0 then v :: reps x else reps x := by
      simp [reps,List.finRange_succ]
      split_ifs <;> simp_all
    change ∑ _, _ = _
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type, ← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ (F m · l) (mem_univ v), add_comm, add_sub_cancel_left]
    congr 1
    · refine sum_congr rfl λ y h ↦ ?_
      simp [F, Fin.consEquiv, J, (ne_of_mem_erase h).symm]
    simp [F, Fin.consEquiv, J]
  have T m l : ∑ v, F (m + 1) v l = (k + 1) * ∑ v, F m v l + ∑ v, F m v (l ++ [v]) := by
    simp [P, sum_add_distrib]
    ring
  have L m r v : F m v [r, v] = (if R r v then 1 else 0) * F m v [v] := by
    simp [F, ite_and, mul_sum, -sum_boole]
    split_ifs <;> simp
  have Z v : F 0 v [] = 1 ∧ ∀ r, F 0 v [r] = 1 := by simp [F, reps]
  have V := V k
  simp only [sum_range] at V
  have : a (k + 1) = ∑ v, F 6 v [] := by
    rw [a, card_filter]
    push_cast
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
    rfl
  simp [this, ↓T, λ m r v ↦ P m v [r], L, Z, V, mul_comm _ (k : ℚ), mul_left_comm _ (k : ℚ), add_mul, mul_add, mul_sub, mul_two, sum_add_distrib, ← mul_sum, -sum_boole, -mul_ite, -ite_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a269541.main := by
  constructor
  · have D := D
    generalize a = f at *
    ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
      simp [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',D] <;> ring
  rintro (_|_|_|_|_|_|_|_|_|n) h <;> try lia
  qify
  simp [D]
  ring
