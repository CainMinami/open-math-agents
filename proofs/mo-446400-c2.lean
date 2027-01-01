import OMAStatements.S_mo_446400_c2
open PowerSeries OMA.S_mo_446400_c2
namespace BGVC
variable {K : Type} [Field K] [CharZero K]
@[simp] lemma ez : E (0 : K) = 1 := by simp [E]
lemma em (x y : K) : E x * E y = E (x+y) := by
  exact exp_mul_exp_eq_exp_add x y
@[simp] lemma ec (x : K) : constantCoeff (E x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, E, coeff_rescale]
  simp
lemma el (x : K) : coeff 1 (E x) = x := by
  simp [E, coeff_rescale, coeff_exp]
omit [CharZero K] in
lemma nc (x : K) (f : PowerSeries K) (h : coeff 1 f = x) :
    constantCoeff (normalized x f) = 1 := by
  unfold normalized
  split
  · simp
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp [*]
omit [CharZero K] in
lemma fac (x : K) (hx : x ≠ 0) (f : PowerSeries K) (h : constantCoeff f = 0) :
    C x * X * normalized x f = f := by
  rw [normalized, if_neg hx, mul_assoc]
  ext n
  cases n with
  | zero => simp [h]
  | succ n => rw [coeff_C_mul, coeff_succ_X_mul, coeff_mk]; field_simp
lemma evenQ (x : K) : Q (-x) = Q x := by
  unfold Q
  congr 1
  by_cases hx : x = 0
  · simp [hx]
  rw [normalized, normalized, if_neg (neg_ne_zero.mpr hx), if_neg hx, neg_div, neg_neg]
  ext n
  rw [coeff_mk, coeff_mk, map_sub, map_sub]
  ring
lemma qcAux (x : K) :
    constantCoeff (normalized x (E (x/2) - E (-(x/2)))) = 1 := by
  apply nc
  rw [map_sub, el, el]
  ring
@[simp] lemma qc (x : K) : constantCoeff (Q x) = 1 := by
  rw [Q, constantCoeff_inv, qcAux, inv_one]
lemma toddQ (x : K) : Todd x = E (x/2) * Q x := by
  by_cases hx : x = 0
  · simp [hx, Todd, Q, normalized]
  let d := normalized x (1 - E (-x))
  have hd : constantCoeff d = 1 := by
    apply nc
    simp [el]
  have h : d * E (x/2) = normalized x (E (x/2) - E (-(x/2))) := by
    apply mul_left_cancel₀ (show C x * (X : PowerSeries K) ≠ 0 from
      mul_ne_zero (by simpa using hx) X_ne_zero)
    unfold d
    rw [← mul_assoc, fac x hx _ (by simp), fac x hx _ (by simp), sub_mul, one_mul, em,
      show -x + x/2 = -(x/2) by ring]
  have hi := PowerSeries.mul_inv_cancel d (by simp [hd])
  apply mul_left_cancel₀ (show d ≠ 0 from fun he => by rw [he, map_zero] at hd; exact zero_ne_one hd)
  change d * d⁻¹ = _
  rw [hi, ← mul_assoc, h, Q, PowerSeries.mul_inv_cancel _ (by rw [qcAux]; exact one_ne_zero)]
lemma esum {r : ℕ} (x : Fin r → K) (s : Finset (Fin r)) :
    (∏ i ∈ s, E (x i / 2)) = E ((∑ i ∈ s, x i) / 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, em, add_div]
end BGVC
open BGVC
theorem OMA.solution : type_of% @OMA.S_mo_446400_c2.main := by
  intro K _ _ r x a
  have ht : (∏ i, Todd (x i)) = E ((∑ i, x i)/2) * ∏ i, Q (x i) := by
    simp only [toddQ, Finset.prod_mul_distrib, esum]
  simp only [evenQ]
  rw [Finset.prod_mul_distrib, ← sq]
  constructor
  · rintro ⟨ha, hs⟩
    have he : a = ∏ i, Q (x i) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
      · exact h
      · rw [h, map_neg, map_prod] at ha
        simp only [qc, Finset.prod_const_one] at ha
        norm_num at ha
    exact ⟨he, he.symm ▸ ht⟩
  · rintro ⟨rfl, _⟩
    simp [map_prod]
