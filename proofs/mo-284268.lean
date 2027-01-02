import OMAStatements.S_mo_284268

section
open OMA.S_mo_284268

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (C : HigherSpinCalculus V)

lemma boxPow_eq (z : ℤ) : boxPow C z = ↑(LinearMap.GeneralLinearGroup.ofLinearEquiv C.box ^ z) := by
  cases z <;> rfl

lemma boxPow_comm (f : V →ₗ[ℚ] V) (hf : ∀ x, C.box (f x) = f (C.box x)) (z : ℤ) (x : V) :
    f (boxPow C z x) = boxPow C z (f x) := by
  refine LinearMap.congr_fun (?_ : Commute f (boxPow C z)) x
  rw [boxPow_eq]
  exact Commute.units_zpow_right (LinearMap.ext fun y => (hf y).symm) z

lemma boxPow_box (z : ℤ) (x : V) : boxPow C z (C.box x) = C.box (boxPow C z x) :=
  (boxPow_comm C C.box (fun _ => rfl) z x).symm

lemma box_symm_boxPow (z : ℤ) (x : V) : C.box.symm (boxPow C z x) = boxPow C (z - 1) x := by
  rw [boxPow_eq, boxPow_eq, sub_eq_neg_add, zpow_add, zpow_neg_one]
  rfl

def basisTerm (ϕ : V) (q r : ℕ) : V :=
  boxPow C (1 - q - r) (C.grad (q + 2 * r) (C.div^[q] (C.trace^[r] ϕ)))

lemma op1 (ϕ : V) (q r : ℕ) : C.box.symm (C.grad 1 (C.div (basisTerm C ϕ q r))) =
    ((q + 2 * r : ℕ) : ℚ) • basisTerm C ϕ q r +
    ((q + 2 * r + 1 : ℕ) : ℚ) • basisTerm C ϕ (q + 1) r := by
  have e : q + 1 + 2 * r = q + 2 * r + 1 := by omega
  have z : (1 : ℤ) - (q + 1 : ℕ) - r = 1 - q - r - 1 := by omega
  simp only [basisTerm, e, z, Function.iterate_succ_apply']
  rw [boxPow_comm C _ C.box_div, boxPow_comm C _ (C.box_grad _)]
  generalize q + 2 * r = p
  cases p <;> simp [C.grad_zero, C.div_grad_succ, ← C.box_grad, C.grad_grad, add_comm 1,
    boxPow_box, box_symm_boxPow]

lemma op2 (ϕ : V) (q r : ℕ) : C.box.symm (C.grad 2 (C.trace (basisTerm C ϕ q r))) =
    ((q + 2 * r).choose 2 : ℚ) • basisTerm C ϕ q r +
    (2 * ((q + 2 * r + 1).choose 2 : ℚ)) • basisTerm C ϕ (q + 1) r +
    ((q + 2 * r + 2).choose 2 : ℚ) • basisTerm C ϕ q (r + 1) := by
  have h : C.trace (C.div^[q] (C.trace^[r] ϕ)) = C.div^[q] (C.trace^[r + 1] ϕ) := by
    rw [Function.iterate_succ_apply' C.trace]
    exact Function.Commute.iterate_right (fun y => (C.div_trace y).symm) q _
  have h2 : ∀ p x, C.grad 2 (C.grad p x) = ((p + 2).choose 2 : ℚ) • C.grad (p + 2) x := fun p x => by
    rw [C.grad_grad, Nat.add_comm 2, Nat.choose_symm_add]
  have e : q + 1 + 2 * r = q + 2 * r + 1 := by omega
  have e' : q + 2 * (r + 1) = q + 2 * r + 2 := by omega
  have z : (1 : ℤ) - (q + 1 : ℕ) - r = 1 - q - r - 1 := by omega
  have z' : (1 : ℤ) - q - (r + 1 : ℕ) = 1 - q - r - 1 := by omega
  simp only [basisTerm, e, e', z, z', ← h, Function.iterate_succ_apply' C.div]
  rw [boxPow_comm C _ C.box_trace, boxPow_comm C _ (C.box_grad _)]
  generalize q + 2 * r = p
  generalize C.div^[q] (C.trace^[r] ϕ) = x
  rcases p with _|_|p <;> simp [C.grad_zero, C.trace_grad_one, C.trace_grad_add_two, ← C.box_grad, h2,
    boxPow_box, box_symm_boxPow, add_assoc, smul_smul, Nat.choose_two_right]

lemma closedCoeff_zero (n q r : ℕ) (h : n < q + r) : closedCoeff n q r = 0 := by
  rcases lt_or_ge n r with h' | h' <;> simp (disch := omega) [closedCoeff, Nat.choose_eq_zero_of_lt]

open scoped Nat in
lemma closedCoeff_fact (N q r s : ℕ) (h : q + r + s = N) : closedCoeff N q r =
    (-2) ^ q * N ! * (q + 2 * r)! * (q + 2 * s)! / (r ! * q ! * s ! * (2 * N)!) := by
  subst h
  rw [closedCoeff, Nat.cast_choose ℚ (by omega : r ≤ q + r + s),
    Nat.cast_choose ℚ (by omega : q ≤ q + r + s - r),
    Nat.cast_choose ℚ (by omega : q + 2 * r ≤ 2 * (q + r + s)),
    show q + r + s - r - q = s by omega, show q + r + s - r = q + s by omega,
    show 2 * (q + r + s) - (q + 2 * r) = q + 2 * s by omega]
  field_simp

lemma coeff_steps (n q r : ℕ) :
    closedCoeff n q r * (1 - ((q + 2 * r : ℕ) : ℚ) / (n + 1) +
        ((q + 2 * r).choose 2 : ℚ) / ((n + 1) * (2 * n + 1))) =
      ((n + 1 - q - r : ℕ) : ℚ) / (n + 1) * closedCoeff (n + 1) q r ∧
    closedCoeff n q r * (-((q + 2 * r + 1 : ℕ) : ℚ) / (n + 1) +
        2 * ((q + 2 * r + 1).choose 2 : ℚ) / ((n + 1) * (2 * n + 1))) =
      (q + 1) / (n + 1) * closedCoeff (n + 1) (q + 1) r ∧
    closedCoeff n q r * (((q + 2 * r + 2).choose 2 : ℚ) / ((n + 1) * (2 * n + 1))) =
      (r + 1) / (n + 1) * closedCoeff (n + 1) q (r + 1) := by
  rcases lt_or_ge n (q + r) with h | h
  · simp (disch := omega) [closedCoeff_zero, Nat.sub_eq_zero_of_le]
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show q + r + s + 1 - q - r = s + 1 by omega, closedCoeff_fact _ q r s rfl,
      closedCoeff_fact (q + r + s + 1) q r (s + 1) rfl,
      closedCoeff_fact (q + r + s + 1) (q + 1) r s (by omega),
      closedCoeff_fact (q + r + s + 1) q (r + 1) s (by omega)]
    simp only [Nat.factorial_succ, Nat.mul_add_one, ← Nat.add_assoc, Nat.add_right_comm _ 1,
      Nat.cast_choose_two, pow_succ]
    refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> field_simp <;> ring

lemma sum_sq_succ {M : Type*} [AddCommGroup M] [Module ℚ M] (n N : ℕ) (h : n < N) (G : ℕ → ℕ → M)
    (hG : ∀ q r, n + 1 < q + r → G q r = 0) :
    ∑ r ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1), G q r =
      ∑ r ∈ Finset.range N, ∑ q ∈ Finset.range N,
        ((((n + 1 - q - r : ℕ) : ℚ) / (n + 1)) • G q r + (((q : ℚ) + 1) / (n + 1)) • G (q + 1) r +
          (((r : ℚ) + 1) / (n + 1)) • G q (r + 1)) := by
  have e : ∀ q r, G q r = (((n + 1 - q - r : ℕ) : ℚ) / (n + 1)) • G q r +
      ((q : ℚ) / (n + 1)) • G q r + ((r : ℚ) / (n + 1)) • G q r := fun q r => by
    rcases lt_or_ge (n + 1) (q + r) with e | e
    · simp [hG q r e]
    · rw [Nat.sub_sub, Nat.cast_sub e]
      match_scalars
      field_simp
      ring
  conv_lhs => enter [2, r, 2, q]; rw [e q r]
  simp only [Finset.sum_add_distrib]
  congr 1
  congr 1
  · simp (disch := omega) [Finset.sum_range_succ, Nat.sub_sub, Nat.sub_eq_zero_of_le]
  · rw [Finset.sum_range_succ]
    simp (disch := omega) [Finset.sum_range_succ', hG]
  · rw [Finset.sum_range_succ']
    simp (disch := omega) [Finset.sum_range_succ, hG]

theorem OMA.solution : type_of% @OMA.S_mo_284268.main :=
  by
  intro V _ _ C ϕ n
  have key : ∀ n k, tensorRec C ϕ n = ∑ r ∈ Finset.range (n + k + 1),
      ∑ q ∈ Finset.range (n + k + 1), closedCoeff n q r • basisTerm C ϕ q r := by
    intro n
    induction n with
    | zero =>
      intro k
      simp [Finset.sum_range_succ', closedCoeff, basisTerm, tensorRec, C.grad_zero]
      rfl
    | succ n ih =>
      intro k
      rw [Nat.add_right_comm n 1, sum_sq_succ n (n + k + 1) (by omega)
        (fun q r => closedCoeff (n + 1) q r • basisTerm C ϕ q r)
        (fun q r e => by rw [closedCoeff_zero _ _ _ e, zero_smul])]
      simp only [tensorRec, ih k, map_sum, map_smul, op1, op2, Finset.smul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
      obtain ⟨h1, h2, h3⟩ := coeff_steps n q r
      simp only [smul_smul, ← h1, ← h2, ← h3]
      module
  rw [key n 0]
  refine Finset.sum_congr rfl fun r _ =>
    (Finset.sum_subset (Finset.range_mono (by omega)) fun q _ h => ?_).symm
  rw [closedCoeff_zero _ _ _ (by simp at h; omega), zero_smul]

end
