import OMAStatements.S_mo_236677_c2

namespace OMA.P_mo_236677_c2

open OMA.S_mo_236677_c2 Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma shift (hF : ringChar F ≠ 2) {a b : F} (h : a ≠ b) :
    ∑ t, quadraticChar F (t + a) * quadraticChar F (t + b) = -1 := by
  have key : ∀ t, quadraticChar F (t * (t + (b - a))) =
      quadraticChar F ((b - a) * t⁻¹ + 1) - if t = 0 then 1 else 0 := fun t => by
    split_ifs with ht
    · simp [ht]
    rw [show t * (t + (b - a)) = t ^ 2 * ((b - a) * t⁻¹ + 1) by field_simp; ring, map_mul,
      quadraticChar_sq_one' ht, one_mul, sub_zero]
  rw [← Equiv.sum_comp (Equiv.subRight a)]
  simp [-quadraticChar_apply, ← map_mul, sub_add_eq_add_sub, add_sub_assoc, key]
  exact (Equiv.sum_comp (((Equiv.inv F).trans (Equiv.mulLeft₀ _ (sub_ne_zero.2 h.symm))).trans
    (Equiv.addRight 1)) _).trans (quadraticChar_sum_zero hF)

def u (r : ℤˣ × F) (x : Option F) : ℤ :=
  x.elim 1 fun j => r.1 * quadraticChar F (j + r.2) - if j = -r.2 then 1 else 0

lemma u_unit (r : ℤˣ × F) (x) : IsUnit (u r x) := by
  obtain _ | j := x
  · exact isUnit_one
  by_cases h : j = -r.2
  · simp [u, h]
  · simpa [u, h] using (Ne.isUnit (mt eq_neg_of_add_eq_zero_left h)).map (quadraticChar F)

lemma u_row (hF : ringChar F ≠ 2) (r : ℤˣ × F) : ∑ x, u r x = 0 := by
  have : ∑ j, quadraticChar F (j + r.2) = 0 :=
    (Equiv.sum_comp (Equiv.addRight r.2) _).trans (quadraticChar_sum_zero hF)
  simp [-quadraticChar_apply, u, sum_sub_distrib, ← mul_sum, this]

lemma u_col (hF : ringChar F ≠ 2) (x y : Option F) (h : x ≠ y) :
    ∑ r : ℤˣ × F, u r x * u r y = -2 := by
  rw [Fintype.sum_prod_type_right]
  rcases x with _ | j <;> rcases y with _ | k
  · exact (h rfl).elim
  iterate 2 simp [u, UnitsInt.univ, ← neg_eq_iff_eq_neg]
  have hjk : j ≠ k := fun e => h (e ▸ rfl)
  rw [sum_congr rfl (g := fun i => 2 * (quadraticChar F (i + j) * quadraticChar F (i + k))),
    ← mul_sum, shift hF hjk]
  · rfl
  intro i _
  simp [-quadraticChar_apply, u, UnitsInt.univ, add_comm]
  split_ifs <;> first | (subst_vars; contradiction) | ring

lemma u_inj (hF : ringChar F ≠ 2) (hq : 5 ≤ Fintype.card F) :
    Function.Injective (u : ℤˣ × F → Option F → ℤ) := by
  rintro ⟨a, i⟩ ⟨b, k⟩ h
  by_cases hik : i = k
  · subst hik
    have := congrFun h (some (1 - i))
    simp [u] at this
    rw [Units.ext this]
  have h2 : ∑ x, u (a, i) x * u (b, k) x = Fintype.card (Option F) := by
    simp [← h, Int.isUnit_mul_self (u_unit _ _)]
  simp [-quadraticChar_apply, u, mul_sub, sub_mul, sum_sub_distrib,
    mul_mul_mul_comm _ (quadraticChar F _), ← mul_sum, shift hF hik, Ne.symm hik] at h2
  have := quadraticChar_dichotomy (F := F) (a := -i + k) (mt neg_add_eq_zero.1 hik)
  have := quadraticChar_dichotomy (F := F) (a := -k + i) (mt neg_add_eq_zero.1 (Ne.symm hik))
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [-quadraticChar_apply] at h2 <;> omega

lemma design (q : ℕ) (hq : 5 ≤ q) (hpp : IsPrimePow q) (hodd : Odd q) :
    ∃ B : Finset (Finset (Fin (2 * ((q + 1) / 2)))),
      IsSelfComplementaryDesign ((q + 1) / 2) B := by
  obtain ⟨_⟩ := (Fintype.nonempty_field_iff (α := Fin q)).2 (by simpa)
  have hF : ringChar (Fin q) ≠ 2 :=
    mt FiniteField.even_card_iff_char_two.1 (by simpa [Nat.odd_iff] using hodd)
  have hn := Nat.two_mul_div_two_of_even hodd.add_one
  let e : Fin (2 * ((q + 1) / 2)) ≃ Option (Fin q) := Fintype.equivOfCardEq (by simp [hn])
  let f (p : ℤˣ × ℤˣ × Fin q) : Finset (Fin (2 * ((q + 1) / 2))) := {x | p.1 * u p.2 (e x) = 1}
  have unit (s : ℤˣ) (r) (x) := Int.isUnit_iff.1 (s.isUnit.mul (u_unit (F := Fin q) r x))
  have inj : f.Injective := by
    rintro ⟨s, r⟩ ⟨t, r'⟩ heq
    have h : ∀ x, (s : ℤ) * u r x = t * u r' x := fun x => by
      have := unit s r x
      have := unit t r' x
      have : (s : ℤ) * u r x = 1 ↔ t * u r' x = 1 := by
        simpa [f] using Finset.ext_iff.1 heq (e.symm x)
      omega
    obtain rfl : s = t := Units.ext (by simpa [u] using h none)
    rw [u_inj hF (by simpa) (funext fun x => mul_left_cancel₀ s.ne_zero (h x))]
  have key (x y) : (#{c ∈ univ.image f | x ∈ c ∧ y ∈ c} : ℤ) * 2 =
      ∑ r, (1 + u r (e x) * u r (e y)) := by
    rw [filter_image, card_image_of_injective _ inj, card_filter, Fintype.sum_prod_type_right]
    push_cast [sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rcases Int.isUnit_iff.1 (u_unit r (e x)) with h | h <;>
      rcases Int.isUnit_iff.1 (u_unit r (e y)) with g | g <;> simp [f, h, g, UnitsInt.univ]
  refine ⟨univ.image f, ?_, forall_mem_image.2 fun p _ => ?_, fun x => ?_, fun x y h => ?_,
    forall_mem_image.2 fun p _ => mem_image.2 ⟨(-p.1, p.2), mem_univ _, ?_⟩⟩
  · simp [card_image_of_injective _ inj]
    omega
  · have : (#(f p) : ℤ) * 2 = ∑ x, (1 + p.1 * u p.2 (e x)) := by
      rw [card_filter]
      push_cast [sum_mul]
      exact sum_congr rfl fun x _ => by rcases unit p.1 p.2 (e x) with h | h <;> simp [h]
    rw [sum_add_distrib, ← mul_sum, e.sum_comp (u p.2), u_row hF] at this
    simp at this
    omega
  · have := key x x
    simp [Int.isUnit_mul_self (u_unit _ _)] at this
    omega
  · have := key x y
    rw [sum_add_distrib, u_col hF _ _ (e.injective.ne h)] at this
    simp at this
    omega
  · ext x
    have := unit p.1 p.2 (e x)
    simp [f]
    omega

end OMA.P_mo_236677_c2

theorem OMA.solution : type_of% @OMA.S_mo_236677_c2.main := by
  refine ⟨?_, OMA.P_mo_236677_c2.design, Set.infinite_of_forall_exists_gt fun a => ?_⟩
  · exact OMA.P_mo_236677_c2.design 9 (by omega) (Nat.prime_three.isPrimePow.pow two_ne_zero)
      ⟨4, rfl⟩
  · obtain ⟨p, hp, ha, hm : p % 4 = 1⟩ := Nat.exists_prime_gt_modEq_one (2 * a + 5) four_ne_zero
    exact ⟨(p + 1) / 2, ⟨⟨p / 4, by omega⟩, by omega,
      OMA.P_mo_236677_c2.design p (by omega) hp.isPrimePow ⟨p / 2, by omega⟩⟩, by omega⟩
