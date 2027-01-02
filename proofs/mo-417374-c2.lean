import OMAStatements.S_mo_417374_c2

open IsLocalRing Polynomial

namespace OMA.S_mo_417374_c2

variable {R : Type} [CommRing R]

private theorem unitSq [HenselianLocalRing R] (h₂ : IsUnit (2 : R))
    (hq : ∀ t : ResidueField R, ∃ s : ResidueField R, s ^ 2 = t)
    {u : R} (hu : IsUnit u) : ∃ s : R, s ^ 2 = u := by
  obtain ⟨t, ht⟩ := hq (residue R u)
  obtain ⟨r, rfl⟩ := residue_surjective t
  have hr : residue R r ≠ 0 := by
    intro h
    exact (residue_ne_zero_iff_isUnit u).mpr hu (by rw [← ht, h, zero_pow (by decide : 2 ≠ 0)])
  have hval : (X ^ 2 - C u).eval r ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp [ht]
  have hder : IsUnit ((X ^ 2 - C u).derivative.eval r) := by
    simpa [derivative_X_pow, one_add_one_eq_two] using
      h₂.mul ((residue_ne_zero_iff_isUnit r).mp hr)
  obtain ⟨s, hs, _⟩ := HenselianLocalRing.is_henselian _ (monic_X_pow_sub_C u (by decide : 2 ≠ 0))
    r hval hder
  exact ⟨s, by simpa [IsRoot, sub_eq_zero] using hs⟩

private theorem unitFourth (hsq : ∀ {u : R}, IsUnit u → ∃ s : R, s ^ 2 = u)
    {u : R} (hu : IsUnit u) : ∃ s : R, s ^ 4 = u := by
  obtain ⟨t, ht⟩ := hsq hu
  have htu : t ∣ u := by rw [← ht]; exact dvd_pow_self _ (by decide)
  obtain ⟨s, hs⟩ := hsq (isUnit_of_dvd_unit htu hu)
  exact ⟨s, by rw [show 4 = 2 * 2 by decide, pow_mul, hs, ht]⟩

variable [UniqueFactorizationMonoid R]

private theorem fourthFactor (hf : ∀ {u : R}, IsUnit u → ∃ s : R, s ^ 4 = u)
    {a b y : R} (hab : IsRelPrime a b) (he : a * b = y ^ 4) :
    ∃ s : R, s ^ 4 = a := by
  let := UniqueFactorizationMonoid.toGCDMonoid R
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow
    (hab (gcd_dvd_left a b) (gcd_dvd_right a b)) he
  obtain ⟨s, hs⟩ := hf u.isUnit
  exact ⟨d * s, by rw [mul_pow, hs, hu]⟩

variable [HenselianLocalRing R]

/- 在所有可能的 y⁴ 中选取整除意义下的极小元。
   两个因子都在极大理想中，因而抽取四次根后能严格递降。 -/
private theorem descent (h₂ : IsUnit (2 : R))
    (hsq : ∀ {u : R}, IsUnit u → ∃ s : R, s ^ 2 = u)
    {x₀ y₀ z₀ : R} (hx₀ : x₀ ∈ maximalIdeal R) (hy₀ : y₀ ∈ maximalIdeal R)
    (hz₀ : z₀ ∈ maximalIdeal R) (hp₀ : IsRelPrime x₀ y₀) :
    x₀ ^ 4 + y₀ ^ 4 ≠ z₀ ^ 2 := by
  intro he₀
  let S : Set R := {w | ∃ x y z : R, x ∈ maximalIdeal R ∧ y ∈ maximalIdeal R ∧
    z ∈ maximalIdeal R ∧ IsRelPrime x y ∧ x ^ 4 + y ^ 4 = z ^ 2 ∧ w = y ^ 4}
  obtain ⟨w, hw, hmin⟩ := wellFounded_dvdNotUnit.has_min S
    ⟨y₀ ^ 4, x₀, y₀, z₀, hx₀, hy₀, hz₀, hp₀, he₀, rfl⟩
  obtain ⟨x, y, z, hx, hy, hz, hp, he, rfl⟩ := hw
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact (notMem_maximalIdeal.mpr (hp.isUnit_of_dvd (dvd_zero x))) hx
  have prod : (z + x ^ 2) * (z - x ^ 2) = y ^ 4 := by linear_combination -he
  have cop : IsRelPrime (z + x ^ 2) (z - x ^ 2) := by
    intro d hd hd'
    have hdx : d ∣ 2 * x ^ 2 := by
      rw [show 2 * x ^ 2 = (z + x ^ 2) - (z - x ^ 2) by ring]
      exact dvd_sub hd hd'
    have hdy : d ∣ y ^ 4 := prod ▸ dvd_mul_of_dvd_left hd _
    exact (show IsRelPrime (x ^ 2) (y ^ 4) from hp.pow) (h₂.dvd_mul_left.mp hdx) hdy
  obtain ⟨a, ha⟩ := fourthFactor (unitFourth hsq) cop prod
  obtain ⟨b, hb⟩ := fourthFactor (unitFourth hsq) cop.symm ((mul_comm _ _).trans prod)
  obtain ⟨i, hi⟩ := unitFourth hsq (show IsUnit (-1 : R) from isUnit_one.neg)
  obtain ⟨t, ht⟩ := hsq h₂
  have hx2 := (maximalIdeal R).pow_mem_of_mem hx 2 (by decide)
  have hap : a ^ 4 ∈ maximalIdeal R := ha.symm ▸ (maximalIdeal R).add_mem hz hx2
  have hbp : b ^ 4 ∈ maximalIdeal R := hb.symm ▸ (maximalIdeal R).sub_mem hz hx2
  have prime : (maximalIdeal R).IsPrime := inferInstance
  have hba : IsRelPrime b a := by
    apply (IsRelPrime.pow_iff (by decide : 0 < 4) (by decide : 0 < 4)).mp
    rw [hb, ha]
    exact cop.symm
  have hiu : IsUnit i := isUnit_of_dvd_unit (dvd_pow_self i (by decide : 4 ≠ 0))
    (by rw [hi]; exact isUnit_one.neg)
  /- 新解为 (i * b, a, t * x)，因为 a⁴ - b⁴ = 2x²，且 y⁴ = a⁴ b⁴。 -/
  have hnew : a ^ 4 ∈ S := by
    refine ⟨i * b, a, t * x, Ideal.mul_mem_left _ _ (prime.mem_of_pow_mem 4 hbp),
      prime.mem_of_pow_mem 4 hap, Ideal.mul_mem_left _ _ hx,
      hiu.isRelPrime_left.mul_left hba, ?_, rfl⟩
    rw [mul_pow, mul_pow, hi, ht, ha, hb]
    ring
  apply hmin _ hnew
  refine ⟨?_, b ^ 4, fun hu => notMem_maximalIdeal.mpr hu hbp, ?_⟩
  · intro h
    apply pow_ne_zero 4 hy0
    rw [← prod, ← ha, h, zero_mul]
  · rw [ha, hb, prod]

end OMA.S_mo_417374_c2

open OMA.S_mo_417374_c2

theorem OMA.solution : type_of% @OMA.S_mo_417374_c2.main := by
  intro R _ _ _ h₂ hq a b c ha hb hc x y z hx hy hz hxy _ _
  rw [pow_mul, pow_mul, pow_mul]
  have hu : IsUnit (2 : R) := (residue_ne_zero_iff_isUnit _).mp (by simpa only [map_ofNat] using h₂)
  exact descent hu (unitSq hu hq) ((maximalIdeal R).pow_mem_of_mem hx a ha)
    ((maximalIdeal R).pow_mem_of_mem hy b hb) ((maximalIdeal R).pow_mem_of_mem hz c hc) hxy.pow
