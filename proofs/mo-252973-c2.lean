import OMAStatements.S_mo_252973_c2

open OMA.S_mo_252973_c2 Finset ZMod AddChar

namespace MO252973
variable {p n : ℕ} [Fact p.Prime]

private lemma coeff (m : ℕ) (y h : ZMod p) :
    intervalCoeff m y h =
      ∑ j ∈ range (2*m+1), stdAddChar (h * (y + (j : ZMod p) - (m : ZMod p))) := by
  have hg : (if h = 0 then ((2*m+1 : ℕ) : ℂ)
      else (stdAddChar h ^ (2*m+1) - 1) / (stdAddChar h - 1)) =
      ∑ j ∈ range (2*m+1), stdAddChar h ^ j := by
    by_cases hh : h = 0
    · simp [hh]
    · rw [if_neg hh, geom_sum_eq]
      exact fun he => hh (injective_stdAddChar (he.trans stdAddChar.map_zero_eq_one.symm))
  unfold intervalCoeff
  rw [hg, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← map_nsmul_eq_pow, ← map_add_eq_mul, nsmul_eq_mul]
  congr 1
  ring

private def hits (m : ℕ) (y z : ZMod p) : ℕ :=
  ((range (2*m+1)).filter (fun j : ℕ => y + (j : ZMod p) - (m : ZMod p) = z)).card

private lemma localCount (m : ℕ) (y z : ZMod p) :
    (∑ h : ZMod p, stdAddChar (h * (-z)) * intervalCoeff m y h) =
      ((hits m y z * p : ℕ) : ℂ) := by
  simp only [coeff, mul_sum, ← map_add_eq_mul, ← mul_add]
  rw [sum_comm]
  simp only [sum_mulShift _ (isPrimitive_stdAddChar p), ZMod.card,
    neg_add_eq_sub, sub_eq_zero, apply_ite (Nat.cast : ℕ → ℂ), Nat.cast_zero,
    ← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_mul, hits]

private lemma hit_iff (a : ℝ) (ha : 0 ≤ a) (y z : ZMod p) :
    hits ⌊a⌋₊ y z ≠ 0 ↔ ∃ e : ℤ, |(e : ℝ)| ≤ a ∧ z = y + (e : ZMod p) := by
  let m := ⌊a⌋₊
  have bound (e : ℤ) : |(e : ℝ)| ≤ a ↔ e.natAbs ≤ m := by
    rw [Nat.le_floor_iff ha, Nat.cast_natAbs, Int.cast_abs]
  unfold hits
  rw [← Nat.pos_iff_ne_zero, card_pos]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨hj,hz⟩ := mem_filter.mp hj
    have hj' : j < 2*m+1 := mem_range.mp hj
    refine ⟨(j : ℤ) - m, (bound _).mpr (by omega), ?_⟩
    rw [← hz, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, add_sub_assoc]
  · rintro ⟨e,he,rfl⟩
    have he' := (bound e).mp he
    let j := (e + (m : ℤ)).toNat
    have hj : (j : ℤ) - (m : ℤ) = e := by unfold j; omega
    refine ⟨j, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩⟩
    · change j < 2*m+1
      omega
    · rw [← hj, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, add_sub_assoc]

private lemma phase (f : Fin n → ZMod p) (s : Finset (Fin n)) :
    ∏ i ∈ s, stdAddChar (f i) = stdAddChar (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, map_add_eq_mul]

private lemma duality (m : ℕ) (x y : Fin n → ZMod p) :
    ((∑ r : ZMod p, ∏ i, hits m (y i) (r * x i) * p : ℕ) : ℂ) =
      (∑ h ∈ (univ : Finset (Fin n → ZMod p)).filter (fun h => ∑ i, h i * x i = 0),
        ∏ i, intervalCoeff m (y i) (h i)) * (p : ℂ) := by
  rw [sum_filter, sum_mul, Nat.cast_sum]
  simp only [Nat.cast_prod, ← localCount]
  simp only [Fintype.prod_sum, prod_mul_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [← sum_mul]
  have hp (r : ZMod p) :
      (∏ i, stdAddChar (h i * -(r * x i))) =
      stdAddChar (r * -(∑ i, h i * x i)) := by
    rw [phase, ← sum_neg_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  simp only [hp, sum_mulShift _ (isPrimitive_stdAddChar p), ZMod.card, neg_eq_zero]
  split <;> simp [mul_comm]

end MO252973

open MO252973

theorem OMA.solution : type_of% @OMA.S_mo_252973_c2.main := by
  intro p n hp _hn x y _hx d hd _hd'
  have hpos : 0 ≤ d * p := by positivity
  have hne : p ≠ 0 := hp.out.ne_zero
  have hc : (p : ℂ) ≠ 0 := by exact_mod_cast hne
  rw [← mul_ne_zero_iff_right hc, ← duality, Nat.cast_ne_zero]
  simp only [Ne, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), mem_univ,
    forall_const, not_forall]
  simp only [← ne_eq, prod_ne_zero_iff, mem_univ, forall_const, mul_ne_zero_iff_right hne,
     hit_iff _ hpos]
