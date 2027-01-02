import OMAStatements.S_mo_175912_c2

open Polynomial NumberField IntermediateField OMA.S_mo_175912_c2

namespace PureUnits

private theorem list_repr {R : Type} [CommRing R] (P : R[X]) :
    ∃ l : List R, fromCoeffs l = P := by
  refine ⟨List.ofFn fun i : Fin (P.natDegree + 1) => P.coeff i.val, ?_⟩
  unfold fromCoeffs
  rw [List.length_ofFn]
  refine Eq.trans ?_ P.as_sum_range.symm
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Finset.mem_range.mp hi
  rw [List.getElem?_eq_getElem (by simpa using h)]
  simp only [Option.getD_some, List.getElem_ofFn]

private theorem enum_surj (P : ℚ[X]) (f g : ℤ[X]) :
    ∃ n : ℕ, entry n = (P, f, g) := by
  obtain ⟨a, ha⟩ := list_repr P
  obtain ⟨b, hb⟩ := list_repr f
  obtain ⟨c, hc⟩ := list_repr g
  obtain ⟨n, hn⟩ : ∃ n, Denumerable.ofNat (List ℚ × List ℤ × List ℤ) n = (a, b, c) :=
    (Denumerable.eqv _).symm.surjective _
  refine ⟨n, ?_⟩
  unfold entry
  rw [hn]
  exact congrArg₂ Prod.mk ha (congrArg₂ Prod.mk hb hc)

private theorem strict_sum {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {p : ℕ} (hp : 1 < p) :
    x ^ p + y ^ p < (x + y) ^ p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  have hn : n ≠ 0 := by omega
  rw [pow_succ, pow_succ, pow_succ, mul_add]
  exact add_lt_add (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by linarith) hx.le hn) hx)
    (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by linarith) hy.le hn) hy)

private theorem family {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (D : ℕ) (hD : 0 < D) :
    Irreducible (X ^ p - C ((D : ℚ) ^ p + 1)) := by
  apply X_pow_sub_C_irreducible_of_prime hp
  intro q hq
  have hInt : IsIntegral ℤ (q ^ p) := by
    rw [hq]
    exact ((isIntegral_natCast D).pow p).add isIntegral_one
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hp.pos hInt
  have he : z ^ p = (D : ℤ) ^ p + 1 := by
    rw [← hz] at hq
    change (z : ℚ) ^ p = (D : ℚ) ^ p + 1 at hq
    exact_mod_cast hq
  have hm := (hp.odd_of_ne_two (by omega)).strictMono_pow (R := ℤ)
  have h₁ : (D : ℤ) < z := hm.lt_iff_lt.mp (by omega)
  have h₂ : (D : ℤ) ^ p + 1 < ((D : ℤ) + 1) ^ p := by
    have h := strict_sum (show 0 < (D : ℝ) by positivity) zero_lt_one hp.one_lt
    rw [one_pow] at h
    exact_mod_cast h
  have h₃ : z < (D : ℤ) + 1 := hm.lt_iff_lt.mp (by omega)
  omega

private theorem small {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    {p : ℕ} (hp : 1 < p) : |(x - y) ^ p / (x ^ p - y ^ p)| < 1 := by
  rw [abs_div, abs_pow]
  suffices h : |x - y| ^ p < |x ^ p - y ^ p| from
    (div_lt_one (lt_of_le_of_lt (by positivity) h)).mpr h
  rcases hne.lt_or_gt with h | h
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h), abs_sub_comm,
      abs_of_pos (sub_pos.mpr (pow_lt_pow_left₀ h hx.le (by omega)))]
    have hs := strict_sum (sub_pos.mpr h) hx hp
    rw [sub_add_cancel] at hs
    linarith
  · rw [abs_of_pos (sub_pos.mpr h),
      abs_of_pos (sub_pos.mpr (pow_lt_pow_left₀ h hy.le (by omega)))]
    have hs := strict_sum (sub_pos.mpr h) hy hp
    rw [sub_add_cancel] at hs
    linarith

variable {K : Type} [Field K]

private theorem make_unit {x : K} (hne : x ≠ 0) (hx : IsIntegral ℤ x)
    (hi : IsIntegral ℤ x⁻¹) : ∃ u : (𝓞 K)ˣ, (u : K) = x := by
  exact ⟨⟨⟨x, hx⟩, ⟨x⁻¹, hi⟩, RingOfIntegers.ext (mul_inv_cancel₀ hne),
    RingOfIntegers.ext (inv_mul_cancel₀ hne)⟩, rfl⟩

private theorem unit_integrals (u : (𝓞 K)ˣ) :
    IsIntegral ℤ (u : K) ∧ IsIntegral ℤ (u : K)⁻¹ := by
  have h : (u : K)⁻¹ = ((u⁻¹ : (𝓞 K)ˣ) : K) := by
    simp
  rw [h]
  exact ⟨u.val.property, (u⁻¹).val.property⟩

/- 在复数域中取有符号差的 p 次根 r。归一化后两个整元的 p 次幂之差为 1，
   所以它们的差是单位，其 p 次幂恰为所求的 ε。 -/
private theorem normalized {z : ℂ} {p D d : ℕ} (hp : 0 < p) (hd : 0 < d)
    (hdiv : d ∣ D ^ p)
    (hs : z ^ p - (D : ℂ) ^ p = d ∨ z ^ p - (D : ℂ) ^ p = -(d : ℂ)) :
    ∃ u : (𝓞 ℂ)ˣ, (u : ℂ) = (z - D) ^ p / (z ^ p - (D : ℂ) ^ p) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ p - (D : ℂ) ^ p) hp
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hne : z ^ p - (D : ℂ) ^ p ≠ 0 := by
    rcases hs with h | h <;> rw [h]
    · exact hd'
    · exact neg_ne_zero.mpr hd'
  have hdiff : (z / r) ^ p - ((D : ℂ) / r) ^ p = 1 := by
    rw [div_pow, div_pow, ← sub_div, hr, div_self hne]
  have hy : IsIntegral ℤ ((D : ℂ) / r) := by
    apply IsIntegral.of_pow hp
    obtain ⟨k, hk⟩ := hdiv
    have hk' : (D : ℂ) ^ p = (d : ℂ) * k := by exact_mod_cast hk
    rw [div_pow, hr]
    rcases hs with h | h
    · rw [h, hk', mul_div_cancel_left₀ _ hd']
      exact isIntegral_natCast k
    · rw [h, hk', div_neg, mul_div_cancel_left₀ _ hd']
      exact (isIntegral_natCast k).neg
  have hx : IsIntegral ℤ (z / r) :=
    IsIntegral.of_pow hp (by rw [sub_eq_iff_eq_add.mp hdiff]; exact isIntegral_one.add (hy.pow p))
  let a : 𝓞 ℂ := ⟨z / r, hx⟩
  let b : 𝓞 ℂ := ⟨(D : ℂ) / r, hy⟩
  have hab : a ^ p - b ^ p = 1 := by
    apply RingOfIntegers.ext
    simp only [map_sub, map_pow, map_one]
    exact hdiff
  have hu := isUnit_of_dvd_unit (sub_dvd_pow_sub_pow a b p) (hab ▸ isUnit_one : IsUnit (a ^ p - b ^ p))
  refine ⟨hu.unit ^ p, ?_⟩
  rw [NumberField.Units.coe_pow]
  change (z / r - (D : ℂ) / r) ^ p = _
  rw [← sub_div, div_pow, hr]


private theorem descend (φ : K →+* ℂ) {e : K}
    (h : ∃ u : (𝓞 ℂ)ˣ, (u : ℂ) = φ e) : ∃ u : (𝓞 K)ˣ, (u : K) = e := by
  obtain ⟨u, hu⟩ := h
  have hi := unit_integrals u
  have hn := NumberField.Units.coe_ne_zero u
  rw [hu] at hi hn
  have iffI (x : K) : IsIntegral ℤ (φ x) ↔ IsIntegral ℤ x :=
    isIntegral_algHom_iff φ.toIntAlgHom φ.injective
  exact make_unit (fun he => hn (by rw [he, map_zero])) ((iffI e).mp hi.1)
    ((iffI e⁻¹).mp (by rw [map_inv₀]; exact hi.2))

open NumberField.Units NumberField.InfinitePlace

private theorem relation (u y : (𝓞 K)ˣ) (a b : ℤ) (he : u ^ a * y ^ b = 1)
    (v : InfinitePlace K) :
    (a : ℝ) * Real.log (v (u : K)) + (b : ℝ) * Real.log (v (y : K)) = 0 := by
  have h := congrArg (fun z : (𝓞 K)ˣ => Real.log (v (z : K))) he
  simp only [NumberField.Units.coe_mul, coe_zpow, NumberField.Units.coe_one,
    map_mul, map_zpow₀, map_one, Real.log_one] at h
  rw [Real.log_mul (zpow_ne_zero _ (pos_at_place u v).ne')
    (zpow_ne_zero _ (pos_at_place y v).ne'), Real.log_zpow, Real.log_zpow] at h
  exact h

private theorem independence (u y : (𝓞 K)ˣ) (v w : InfinitePlace K)
    (hu : v (u : K) < 1) (hu' : 1 < w (u : K))
    (hy : v (y : K) < 1) (hy' : w (y : K) < 1)
    (a b : ℤ) (he : u ^ a * y ^ b = 1) : a = 0 ∧ b = 0 := by
  have hv := relation u y a b he v
  have hw := relation u y a b he w
  have hvu := Real.log_neg (pos_at_place u v) hu
  have hwu := Real.log_pos hu'
  have hvy := Real.log_neg (pos_at_place y v) hy
  have hwy := Real.log_neg (pos_at_place y w) hy'
  have hdet : 0 < Real.log (v (u : K)) * Real.log (w (y : K)) -
      Real.log (w (u : K)) * Real.log (v (y : K)) :=
    sub_pos.mpr ((mul_neg_of_pos_of_neg hwu hvy).trans (mul_pos_of_neg_of_neg hvu hwy))
  have ha : (a : ℝ) = 0 := by
    apply (mul_eq_zero.mp (show (a : ℝ) * (Real.log (v (u : K)) * Real.log (w (y : K)) -
        Real.log (w (u : K)) * Real.log (v (y : K))) = 0 by
      linear_combination Real.log (w (y : K)) * hv - Real.log (v (y : K)) * hw)).resolve_right
    exact hdet.ne'
  rw [ha, zero_mul, zero_add] at hv
  have hb := (mul_eq_zero.mp hv).resolve_right hvy.ne
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

variable [NumberField K]

private theorem expand_place (u : (𝓞 K)ˣ) (v : InfinitePlace K) (hv : v (u : K) < 1) :
    ∃ w : InfinitePlace K, 1 < w (u : K) := by
  by_contra! hn
  have h : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (u : K)) < 0 := by
    apply Finset.sum_neg'
    · intro w _
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (Real.log_nonpos (pos_at_place u w).le (hn w))
    · exact ⟨v, Finset.mem_univ _, mul_neg_of_pos_of_neg (lt_of_lt_of_le zero_lt_one one_le_mult)
        (Real.log_neg (pos_at_place u v) hv)⟩
  rw [sum_mult_mul_log] at h
  exact lt_irrefl _ h

private theorem contract_pair (hdeg : 5 ≤ Module.finrank ℚ K) (v w : InfinitePlace K) :
    ∃ y : (𝓞 K)ˣ, v (y : K) < 1 ∧ w (y : K) < 1 := by
  classical
  have hcard : 2 < Fintype.card (InfinitePlace K) := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces]
    have := card_add_two_mul_card_eq_rank K
    omega
  have hlt : ({v, w} : Finset (InfinitePlace K)).card < Finset.univ.card :=
    Finset.card_le_two.trans_lt (by simpa using hcard)
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  obtain ⟨y, hy⟩ := dirichletUnitTheorem.exists_unit K s
  exact ⟨y, (Real.log_neg_iff (pos_at_place y v)).mp (hy v (Ne.symm hs.1)),
    (Real.log_neg_iff (pos_at_place y w)).mp (hy w (Ne.symm hs.2))⟩


/- 枚举涵盖整个数域中的单位以及各自的两份整性证书。 -/
private theorem termination (x : K) (u : (𝓞 K)ˣ)
    (hrep : ∀ z : K, ∃ P : ℚ[X], z = aeval x P)
    (hdeg : 5 ≤ Module.finrank ℚ K) (v : InfinitePlace K) (hv : v (u : K) < 1) :
    ∃ n, passes x (u : K) n := by
  obtain ⟨w, hw⟩ := expand_place u v hv
  obtain ⟨y, hy, hy'⟩ := contract_pair hdeg v w
  obtain ⟨P, hP⟩ := hrep (y : K)
  obtain ⟨⟨f, hf, hf0⟩, ⟨g, hg, hg0⟩⟩ := unit_integrals y
  obtain ⟨n, hn⟩ := enum_surj P f g
  refine ⟨n, ?_⟩
  simp only [passes, candidate, hn, ← hP]
  exact ⟨NumberField.Units.coe_ne_zero y, hf, hf0, hg, hg0, v, w, hv, hw, hy, hy'⟩

private theorem search (x e : K) (hu : ∃ u : (𝓞 K)ˣ, (u : K) = e)
    (hrep : ∀ z : K, ∃ P : ℚ[X], z = aeval x P)
    (hdeg : 5 ≤ Module.finrank ℚ K) (v : InfinitePlace K) (hv : v e < 1) :
    ∃ n : ℕ, IsLeast {j | passes x e j} n ∧
      ∃ u y : (𝓞 K)ˣ, (u : K) = e ∧ (y : K) = candidate x n ∧
        ∀ a b : ℤ, u ^ a * y ^ b = 1 → a = 0 ∧ b = 0 := by
  classical
  obtain ⟨u, rfl⟩ := hu
  have hex := termination x u hrep hdeg v hv
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun _ hj => Nat.find_min' hex hj⟩, ?_⟩
  obtain ⟨hne, hf, hf0, hg, hg0, v', w, h₁, h₂, h₃, h₄⟩ := Nat.find_spec hex
  obtain ⟨y, hy⟩ := make_unit hne ⟨_, hf, hf0⟩ ⟨_, hg, hg0⟩
  refine ⟨u, y, rfl, hy, independence u y v' w h₁ h₂ ?_ ?_⟩
  · rw [hy]; exact h₃
  · rw [hy]; exact h₄

end PureUnits

open PureUnits

theorem OMA.solution : type_of% @OMA.S_mo_175912_c2.main := by
  intro p hp hp5
  refine ⟨family hp hp5, ?_⟩
  intro D d t hD hd ht hdiv hs hirr ω K x ε
  have hω : ω ^ p = (t : ℝ) :=
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hp.ne_zero
  have hpos : 0 < ω := Real.rpow_pos_of_pos (by positivity) _
  have hz : aeval ω (X ^ p - C (t : ℚ)) = 0 := by simp [hω]
  have hm := monic_X_pow_sub_C (t : ℚ) hp.ne_zero
  have hi : IsIntegral ℚ ω := ⟨_, hm, hz⟩
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hz hm
  let _ : NumberField K := {
    to_charZero := inferInstance
    to_finiteDimensional := adjoin.finiteDimensional hi }
  have hdeg : 5 ≤ Module.finrank ℚ K := by
    rw [adjoin.finrank hi, ← hmin, natDegree_X_pow_sub_C]
    exact hp5
  let φ : K →+* ℂ := Complex.ofRealHom.comp K.subtype
  have hφ : φ x = (ω : ℂ) := rfl
  have hx : (ω : ℂ) ^ p = (t : ℂ) := by exact_mod_cast hω
  have hne : ω ≠ (D : ℝ) := by
    intro he
    rw [he] at hω
    have : D ^ p = t := by exact_mod_cast hω
    omega
  have he : φ ε = ((ω : ℂ) - D) ^ p / ((ω : ℂ) ^ p - (D : ℂ) ^ p) := by
    simp only [ε, map_div₀, map_sub, map_pow, map_natCast, hφ]
  refine search x ε (descend φ ?_) (adjoin.powerBasis hi).exists_eq_aeval' hdeg
    (InfinitePlace.mk φ) ?_
  · rw [he]
    apply normalized hp.pos hd hdiv
    rw [hx]
    rcases hs with h | h
    · left
      rw [h, Nat.cast_add, Nat.cast_pow, add_sub_cancel_left]
    · right
      have h' : (t : ℂ) + d = (D : ℂ) ^ p := by exact_mod_cast h
      rw [← h']
      ring
  · rw [InfinitePlace.apply, he]
    exact_mod_cast small hpos (show 0 < (D : ℝ) by positivity) hne hp.one_lt
