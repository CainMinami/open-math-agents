import OMAStatements.S_oeis_a209944

namespace OMAA209944Helpers
open OMA.S_oeis_a209944 Finset
abbrev R := Fin 2 → Fin 3

abbrev Edge (u v : R) := BlockOK u v
instance (u v : R) : Decidable (Edge u v) := by unfold Edge BlockOK CW; infer_instance
abbrev Walk {n : ℕ} (x : Fin (n+1) → R) : Prop := ∀ i : Fin n, Edge (x i.castSucc) (x i.succ)

-- Count walks with a weight at the first column.
def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if Walk x then f (x 0) else 0

def push (f : R → ℕ) (v : R) := ∑ u, if Edge u v then f u else 0

lemma count_succ (n : ℕ) (f : R → ℕ) : count (n+1) f = count n (push f) := by
  unfold count
  rw [← (Fin.consEquiv (fun _ : Fin (n+2) => R)).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  unfold push
  change (∑ r : R, if Walk (Fin.cons r x : Fin (n+2) → R) then f r else 0) = _
  have e (r : R) : Walk (Fin.cons r x : Fin (n+2) → R) ↔ Edge r (x 0) ∧ Walk x := by
    simp only [Walk, Fin.forall_fin_succ (n := n), Fin.cons_zero, Fin.castSucc_zero,
      ← Fin.succ_castSucc, Fin.cons_succ]
  by_cases h : Walk x
  · simp only [e, iff_true_intro h, and_true, if_true]
  · simp only [e, h, and_false, if_false, sum_const_zero]

lemma start (n : ℕ) : N n = count n (fun _ => 1) := by
  unfold N count
  change Nat.card {x : Fin (n+1) → R // Walk x} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

-- Weights after successively prepending columns.
def tab : ℕ → R → ℕ
  | 0 => fun _ => 1
  | i+1 => push (tab i)

lemma tally (i n : ℕ) : N (n+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih, count_succ, tab]

lemma small (i : ℕ) : N i = ∑ r, tab i r := by
  have h := tally i 0
  rw [Nat.zero_add] at h
  rw [h, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply]
  rfl

lemma rel : ∀ r : R, tab 3 r = 6 * tab 2 r + 12 * tab 1 r := by decide +kernel

lemma N_rec (n : ℕ) : N (n+3) = 6 * N (n+2) + 12 * N (n+1) := by
  rw [tally 3 n, tally 2 n, tally 1 n]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma n1 : N 1 = 68 := (small 1).trans (by decide +kernel)
lemma n2 : N 2 = 516 := (small 2).trans (by decide +kernel)
lemma a_one : a 1 = 34 := by rw [a,n1]
lemma a_two : a 2 = 258 := by rw [a,n2]

lemma twice (n : ℕ) : N (n+1) = 2 * a (n+1) := by
  unfold a
  cases n with
  | zero => rw [n1]
  | succ n =>
    cases n with
    | zero => rw [n2]
    | succ n => rw [N_rec n]; omega

lemma a_rec (n : ℕ) : a (n+3) = 6 * a (n+2) + 12 * a (n+1) := by
  have h := N_rec n
  rw [twice (n+2), twice (n+1), twice n] at h
  change 2 * a (n+3) = 6 * (2 * a (n+2)) + 12 * (2 * a (n+1)) at h
  omega

theorem closedT (k : ℕ) :
    4 * Real.sqrt 21 * (a (k + 1) : ℝ) = (3 - Real.sqrt 21) ^ (k + 1) * (-41 + 9 * Real.sqrt 21) +
      (3 + Real.sqrt 21) ^ (k + 1) * (41 + 9 * Real.sqrt 21) ∧
    4 * Real.sqrt 21 * (a (k + 2) : ℝ) = (3 - Real.sqrt 21) ^ (k + 2) * (-41 + 9 * Real.sqrt 21) +
      (3 + Real.sqrt 21) ^ (k + 2) * (41 + 9 * Real.sqrt 21) := by
  have hs : Real.sqrt 21 * Real.sqrt 21 = 21 := Real.mul_self_sqrt (by norm_num)
  have r1 : (3 + Real.sqrt 21) ^ 2 = 6 * (3 + Real.sqrt 21) + 12 := by linear_combination hs
  have r2 : (3 - Real.sqrt 21) ^ 2 = 6 * (3 - Real.sqrt 21) + 12 := by linear_combination hs
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [a_one]; push_cast; linear_combination (0 : ℝ) * hs
    · rw [a_two]; push_cast; linear_combination (-18 * Real.sqrt 21) * hs
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h : ((a (k + 3) : ℕ) : ℝ) = ((6 * a (k + 2) + 12 * a (k + 1) : ℕ) : ℝ) := by rw [a_rec]
    push_cast at h
    rw [show k + 1 + 2 = k + 3 from rfl, h]
    obtain ⟨h1, h2⟩ := ih
    linear_combination (6 : ℝ) * h2 + (12 : ℝ) * h1 -
      (3 - Real.sqrt 21) ^ (k + 1) * (-41 + 9 * Real.sqrt 21) * r2 -
      (3 + Real.sqrt 21) ^ (k + 1) * (41 + 9 * Real.sqrt 21) * r1

end OMAA209944Helpers

open OMA.S_oeis_a209944 OMAA209944Helpers

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a209944.main := by
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_, fun x => ?_⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact a_rec k
  · rw [G, eq_mul_inv_iff_mul_eq (by simp)]
    ext (_|_|_|n) <;>
      simp [a_one,a_two,pow_succ,mul_add,mul_sub,← mul_assoc,coeff_succ_mul_X,coeff_X,
        coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
    have h := a_rec n
    qify at h
    linear_combination h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h := (closedT k).1
    have hs : (0 : ℝ) < Real.sqrt 21 := Real.sqrt_pos.mpr (by norm_num)
    rw [eq_div_iff (by positivity), ← h]
    ring
  · have hs : Real.sqrt 21 * Real.sqrt 21 = 21 := Real.mul_self_sqrt (by norm_num)
    have hs0 : (0 : ℝ) < Real.sqrt 21 := Real.sqrt_pos.mpr (by norm_num)
    have hE : ∀ y : ℝ, HasSum (fun n => y ^ n / (n.factorial : ℝ)) (Real.exp y) := fun y => by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp y
    have h1 := (hE ((3 + Real.sqrt 21) * x)).mul_left ((189 + 41 * Real.sqrt 21) / 84)
    have h2 := (hE ((3 - Real.sqrt 21) * x)).mul_left ((189 - 41 * Real.sqrt 21) / 84)
    have h3 : HasSum (fun n : ℕ => if n = 0 then (-9 / 2 : ℝ) else 0) (-9 / 2) := hasSum_ite_eq 0 _
    have h := (h1.add h2).add h3
    have hf : (fun n => (if n = 0 then (0 : ℝ) else (a n : ℝ)) * x ^ n / (n.factorial : ℝ)) =
        (fun n => (189 + 41 * Real.sqrt 21) / 84 * (((3 + Real.sqrt 21) * x) ^ n / (n.factorial : ℝ)) +
          (189 - 41 * Real.sqrt 21) / 84 * (((3 - Real.sqrt 21) * x) ^ n / (n.factorial : ℝ)) +
          if n = 0 then (-9 / 2 : ℝ) else 0) := by
      funext n
      rcases n with _ | k
      · simp; ring
      · have hk := (closedT k).1
        simp only [Nat.add_one_ne_zero, if_false, add_zero]
        have ha : (a (k + 1) : ℝ) = (189 + 41 * Real.sqrt 21) / 84 * (3 + Real.sqrt 21) ^ (k + 1) +
            (189 - 41 * Real.sqrt 21) / 84 * (3 - Real.sqrt 21) ^ (k + 1) := by
          have h5 : (4 * Real.sqrt 21) ≠ 0 := by positivity
          apply mul_left_cancel₀ h5
          linear_combination hk - ((41 / 21) * (3 + Real.sqrt 21) ^ (k + 1) -
            (41 / 21) * (3 - Real.sqrt 21) ^ (k + 1)) * hs
        rw [ha, mul_pow, mul_pow]
        ring
    have hv : Real.exp (3 * x) * (189 * Real.cosh (Real.sqrt 21 * x) +
        41 * Real.sqrt 21 * Real.sinh (Real.sqrt 21 * x)) / 42 - 9 / 2 =
        (189 + 41 * Real.sqrt 21) / 84 * Real.exp ((3 + Real.sqrt 21) * x) +
          (189 - 41 * Real.sqrt 21) / 84 * Real.exp ((3 - Real.sqrt 21) * x) + -9 / 2 := by
      have e1 : Real.exp ((3 + Real.sqrt 21) * x) = Real.exp (3 * x) * Real.exp (Real.sqrt 21 * x) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp ((3 - Real.sqrt 21) * x) =
          Real.exp (3 * x) * Real.exp (-(Real.sqrt 21 * x)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e1, e2, Real.cosh_eq, Real.sinh_eq]
      ring
    rw [hf, hv]
    exact h
