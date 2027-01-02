import OMAReductions.R_mo_245276_R1
import Mathlib.NumberTheory.SumTwoSquares

open Filter
open scoped BigOperators Topology Classical nonZeroDivisors

namespace OMA_mo_245276_H1

noncomputable section

abbrev R_ord (D : ℕ) := OMA.S_mo_245276.quadOrder D
abbrev K_fld (D : ℕ) := FractionRing (R_ord D)
abbrev omega (D : ℕ) : ℝ := OMA.S_mo_245276.quadGen D

/-! ### Section 1: Basic properties of `quadOrder D`, conjugation, norm, and units -/

lemma isQuadDisc_ge_five {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) : 5 ≤ D := by
  rcases hD with ⟨hpos, hmod, hnsq⟩
  by_contra hlt
  have hlt' : D < 5 := Nat.lt_of_not_ge hlt
  interval_cases D
  · exact hnsq ⟨1, by norm_num⟩
  · omega
  · omega
  · exact hnsq ⟨2, by norm_num⟩

lemma isQuadDisc_sqrt_gt_two {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    (2 : ℝ) < Real.sqrt (D : ℝ) := by
  have h5 : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast isQuadDisc_ge_five hD
  have h4 : (2 : ℝ) ^ 2 < (D : ℝ) := by linarith
  calc
    (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := by norm_num
    _ < Real.sqrt (D : ℝ) := Real.sqrt_lt_sqrt (by norm_num) h4

lemma irrational_sqrt_of_isQuadDisc {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    Irrational (Real.sqrt (D : ℝ)) :=
  irrational_sqrt_natCast_iff.mpr hD.2.2

lemma quadGen_sq {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    omega D ^ 2 = ((D % 2 : ℕ) : ℝ) * omega D + (((D - D % 2) / 4 : ℕ) : ℝ) := by
  unfold omega OMA.S_mo_245276.quadGen
  have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
  rcases hD.2.1 with h0 | h1
  · have hm2 : D % 2 = 0 := by omega
    have hdiv : (D - D % 2) / 4 * 4 = D := by omega
    have hcast : (((D - D % 2) / 4 : ℕ) : ℝ) * 4 = (D : ℝ) := by exact_mod_cast hdiv
    rw [hm2] at hcast ⊢
    simp only [Nat.cast_zero, zero_add, zero_mul]
    linear_combination (1 / 4 : ℝ) * hsq - (1 / 4 : ℝ) * hcast
  · have hm2 : D % 2 = 1 := by omega
    have hdiv : (D - D % 2) / 4 * 4 + 1 = D := by omega
    have hcast : (((D - D % 2) / 4 : ℕ) : ℝ) * 4 + 1 = (D : ℝ) := by exact_mod_cast hdiv
    rw [hm2] at hcast ⊢
    simp only [Nat.cast_one, one_mul]
    linear_combination (1 / 4 : ℝ) * hsq - (1 / 4 : ℝ) * hcast

lemma quad_linear_unique {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    {a b a' b' : ℤ}
    (h : (a : ℝ) + (b : ℝ) * omega D = (a' : ℝ) + (b' : ℝ) * omega D) :
    a = a' ∧ b = b' := by
  have hirr := irrational_sqrt_of_isQuadDisc hD
  unfold omega OMA.S_mo_245276.quadGen at h
  let num : ℤ := 2 * (a - a') + (b - b') * ((D % 2 : ℕ) : ℤ)
  have hmul : (num : ℝ) + ((b - b' : ℤ) : ℝ) * Real.sqrt (D : ℝ) = 0 := by
    simp only [num, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    linarith
  have hb : b = b' := by
    by_contra hne
    have hne' : (b - b' : ℤ) ≠ 0 := sub_ne_zero.mpr hne
    have hneR : ((b - b' : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne'
    have hrat : (((-num : ℚ) / ((b - b' : ℤ) : ℚ) : ℚ) : ℝ) = Real.sqrt (D : ℝ) := by
      simp only [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast]
      field_simp [hneR]
      linarith
    exact hirr ⟨(-num : ℚ) / ((b - b' : ℤ) : ℚ), hrat⟩
  subst hb
  have haR : (a : ℝ) = (a' : ℝ) := by linarith
  exact ⟨Int.cast_injective haR, rfl⟩

def quadOrderCarrier (D : ℕ) : Set ℝ :=
  {r : ℝ | ∃ a b : ℤ, r = (a : ℝ) + (b : ℝ) * omega D}

def quadOrderSubring {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) : Subring ℝ where
  carrier := quadOrderCarrier D
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    push_cast
    ring
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨-a, -b, ?_⟩
    push_cast
    ring
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    let cN : ℕ := (D - D % 2) / 4
    let tN : ℕ := D % 2
    refine ⟨a₁ * a₂ + b₁ * b₂ * (cN : ℤ), a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * (tN : ℤ), ?_⟩
    have hsq : omega D ^ 2 = (tN : ℝ) * omega D + (cN : ℝ) := quadGen_sq hD
    push_cast
    linear_combination (b₁ : ℝ) * (b₂ : ℝ) * hsq

lemma mem_quadOrder_iff {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (r : ℝ) :
    r ∈ R_ord D ↔ ∃ a b : ℤ, r = (a : ℝ) + (b : ℝ) * omega D := by
  constructor
  · intro hr
    have hr' : r ∈ Algebra.adjoin ℤ ({omega D} : Set ℝ) := hr
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hr'
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨0, 1, by simp⟩
    · intro a
      exact ⟨a, 0, by simp⟩
    · intro x y _ _ hx hy
      exact (quadOrderSubring hD).add_mem hx hy
    · intro x y _ _ hx hy
      exact (quadOrderSubring hD).mul_mem hx hy
  · rintro ⟨a, b, rfl⟩
    have hgen : omega D ∈ R_ord D := Algebra.subset_adjoin (Set.mem_singleton _)
    have ha : (a : ℝ) ∈ R_ord D := intCast_mem _ a
    have hb : (b : ℝ) ∈ R_ord D := intCast_mem _ b
    exact add_mem ha (mul_mem hb hgen)

def quadMk {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (a b : ℤ) : R_ord D :=
  ⟨(a : ℝ) + (b : ℝ) * omega D, (mem_quadOrder_iff hD _).mpr ⟨a, b, rfl⟩⟩

def omegaR {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) : R_ord D := quadMk hD 0 1

def quadCoord {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x : R_ord D) : ℤ × ℤ :=
  let h := (mem_quadOrder_iff hD (x : ℝ)).mp x.2
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

lemma quadCoord_spec {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x : R_ord D) :
    (x : ℝ) = ((quadCoord hD x).1 : ℝ) + ((quadCoord hD x).2 : ℝ) * omega D :=
  Classical.choose_spec (Classical.choose_spec ((mem_quadOrder_iff hD (x : ℝ)).mp x.2))

lemma quadCoord_eq {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x : R_ord D) {a b : ℤ}
    (h : (x : ℝ) = (a : ℝ) + (b : ℝ) * omega D) :
    quadCoord hD x = (a, b) := by
  have h1 := quadCoord_spec hD x
  rw [h] at h1
  have huniq := quad_linear_unique hD h1.symm
  exact Prod.ext huniq.1 huniq.2

lemma quadMk_quadCoord {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x : R_ord D) :
    quadMk hD (quadCoord hD x).1 (quadCoord hD x).2 = x := by
  apply Subtype.ext
  exact (quadCoord_spec hD x).symm

lemma quadCoord_quadMk {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (a b : ℤ) :
    quadCoord hD (quadMk hD a b) = (a, b) :=
  quadCoord_eq hD _ rfl

lemma quadCoord_add {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x y : R_ord D) :
    quadCoord hD (x + y) = ((quadCoord hD x).1 + (quadCoord hD y).1,
      (quadCoord hD x).2 + (quadCoord hD y).2) := by
  apply quadCoord_eq hD
  rw [Subring.coe_add, quadCoord_spec hD x, quadCoord_spec hD y]
  push_cast
  ring

lemma quadCoord_neg {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x : R_ord D) :
    quadCoord hD (-x) = (-(quadCoord hD x).1, -(quadCoord hD x).2) := by
  apply quadCoord_eq hD
  rw [NegMemClass.coe_neg, quadCoord_spec hD x]
  push_cast
  ring

lemma quadCoord_zero {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    quadCoord hD (0 : R_ord D) = (0, 0) :=
  quadCoord_eq hD 0 (by simp)

lemma quadCoord_intCast {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (n : ℤ) :
    quadCoord hD (n : R_ord D) = (n, 0) :=
  quadCoord_eq hD _ (by simp)

lemma quadCoord_mul {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x y : R_ord D) :
    quadCoord hD (x * y) =
      ((quadCoord hD x).1 * (quadCoord hD y).1 +
         (quadCoord hD x).2 * (quadCoord hD y).2 * (((D - D % 2) / 4 : ℕ) : ℤ),
       (quadCoord hD x).1 * (quadCoord hD y).2 + (quadCoord hD x).2 * (quadCoord hD y).1 +
         (quadCoord hD x).2 * (quadCoord hD y).2 * ((D % 2 : ℕ) : ℤ)) := by
  apply quadCoord_eq hD
  let tN : ℕ := D % 2
  let cN : ℕ := (D - D % 2) / 4
  have hsq : omega D ^ 2 = (tN : ℝ) * omega D + (cN : ℝ) := quadGen_sq hD
  rw [Subring.coe_mul, quadCoord_spec hD x, quadCoord_spec hD y]
  change (((quadCoord hD x).1 : ℝ) + ((quadCoord hD x).2 : ℝ) * omega D) *
    (((quadCoord hD y).1 : ℝ) + ((quadCoord hD y).2 : ℝ) * omega D) =
    (((quadCoord hD x).1 * (quadCoord hD y).1 +
       (quadCoord hD x).2 * (quadCoord hD y).2 * (cN : ℤ) : ℤ) : ℝ) +
    (((quadCoord hD x).1 * (quadCoord hD y).2 + (quadCoord hD x).2 * (quadCoord hD y).1 +
       (quadCoord hD x).2 * (quadCoord hD y).2 * (tN : ℤ) : ℤ) : ℝ) * omega D
  push_cast
  linear_combination ((quadCoord hD x).2 : ℝ) * ((quadCoord hD y).2 : ℝ) * hsq

def quadConj {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x : R_ord D) : R_ord D :=
  let ab := quadCoord hD x
  quadMk hD (ab.1 + ((D % 2 : ℕ) : ℤ) * ab.2) (-ab.2)

lemma quadConj_val {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x : R_ord D) :
    ((quadConj hD x : R_ord D) : ℝ) =
      (((2 * (quadCoord hD x).1 + ((D % 2 : ℕ) : ℤ) * (quadCoord hD x).2 : ℤ) : ℝ) -
        ((quadCoord hD x).2 : ℝ) * Real.sqrt (D : ℝ)) / 2 := by
  simp only [quadConj, quadMk, omega, OMA.S_mo_245276.quadGen, Int.cast_add, Int.cast_mul,
    Int.cast_neg, Int.cast_ofNat, Int.cast_natCast]
  ring

lemma quadVal_eq_half {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x : R_ord D) :
    (x : ℝ) =
      (((2 * (quadCoord hD x).1 + ((D % 2 : ℕ) : ℤ) * (quadCoord hD x).2 : ℤ) : ℝ) +
        ((quadCoord hD x).2 : ℝ) * Real.sqrt (D : ℝ)) / 2 := by
  have hx := quadCoord_spec hD x
  unfold omega OMA.S_mo_245276.quadGen at hx
  rw [hx]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  ring

lemma quadConj_add {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x y : R_ord D) :
    quadConj hD (x + y) = quadConj hD x + quadConj hD y := by
  apply Subtype.ext
  rw [Subring.coe_add, quadConj_val hD, quadConj_val hD, quadConj_val hD, quadCoord_add hD]
  push_cast
  ring

lemma quadConj_mul {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x y : R_ord D) :
    quadConj hD (x * y) = quadConj hD x * quadConj hD y := by
  apply Subtype.ext
  let a₁ := (quadCoord hD x).1
  let b₁ := (quadCoord hD x).2
  let a₂ := (quadCoord hD y).1
  let b₂ := (quadCoord hD y).2
  let cN : ℕ := (D - D % 2) / 4
  let tN : ℕ := D % 2
  have hsq : omega D ^ 2 = (tN : ℝ) * omega D + (cN : ℝ) := quadGen_sq hD
  have hxy_coord := quadCoord_mul hD x y
  rw [Subring.coe_mul]
  change ((quadConj hD (x * y) : R_ord D) : ℝ) =
    ((quadConj hD x : R_ord D) : ℝ) * ((quadConj hD y : R_ord D) : ℝ)
  simp only [quadConj, quadMk, hxy_coord]
  change (((a₁ * a₂ + b₁ * b₂ * (cN : ℤ) + (tN : ℤ) * (a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * (tN : ℤ)) : ℤ) : ℝ) +
      ((-(a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * (tN : ℤ)) : ℤ) : ℝ) * omega D) =
    (((a₁ + (tN : ℤ) * b₁ : ℤ) : ℝ) + ((-b₁ : ℤ) : ℝ) * omega D) *
    (((a₂ + (tN : ℤ) * b₂ : ℤ) : ℝ) + ((-b₂ : ℤ) : ℝ) * omega D)
  push_cast
  linear_combination -((b₁ : ℝ) * (b₂ : ℝ)) * hsq

lemma quadConj_invol {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x : R_ord D) :
    quadConj hD (quadConj hD x) = x := by
  apply Subtype.ext
  have hc : quadCoord hD (quadConj hD x) =
      ((quadCoord hD x).1 + ((D % 2 : ℕ) : ℤ) * (quadCoord hD x).2, -(quadCoord hD x).2) :=
    quadCoord_quadMk hD _ _
  rw [quadConj_val hD, hc, quadVal_eq_half hD]
  push_cast
  ring

def quadConjEquiv {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) : R_ord D ≃+* R_ord D where
  toFun := quadConj hD
  invFun := quadConj hD
  left_inv := quadConj_invol hD
  right_inv := quadConj_invol hD
  map_mul' := quadConj_mul hD
  map_add' := quadConj_add hD

lemma quadConj_zero {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) : quadConj hD 0 = 0 :=
  (quadConjEquiv hD).map_zero

def quadNorm {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x : R_ord D) : ℤ :=
  let ab := quadCoord hD x
  ab.1 ^ 2 + ((D % 2 : ℕ) : ℤ) * ab.1 * ab.2 - (((D - D % 2) / 4 : ℕ) : ℤ) * ab.2 ^ 2

lemma four_mul_quadNorm {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x : R_ord D) :
    4 * quadNorm hD x =
      (2 * (quadCoord hD x).1 + ((D % 2 : ℕ) : ℤ) * (quadCoord hD x).2) ^ 2 -
        (D : ℤ) * (quadCoord hD x).2 ^ 2 := by
  unfold quadNorm
  dsimp only
  rcases hD.2.1 with h0 | h1
  · have hm2 : D % 2 = 0 := by omega
    have hdiv : (D - D % 2) / 4 * 4 = D := by omega
    have hdivZ : (((D - D % 2) / 4 : ℕ) : ℤ) * 4 = (D : ℤ) := by exact_mod_cast hdiv
    rw [hm2] at hdivZ ⊢
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linear_combination -((quadCoord hD x).2 ^ 2) * hdivZ
  · have hm2 : D % 2 = 1 := by omega
    have hdiv : (D - D % 2) / 4 * 4 + 1 = D := by omega
    have hdivZ : (((D - D % 2) / 4 : ℕ) : ℤ) * 4 + 1 = (D : ℤ) := by exact_mod_cast hdiv
    rw [hm2] at hdivZ ⊢
    simp only [Nat.cast_one, one_mul]
    linear_combination -((quadCoord hD x).2 ^ 2) * hdivZ

lemma quadNorm_cast_eq_mul_conj {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x : R_ord D) :
    (quadNorm hD x : ℝ) = (x : ℝ) * ((quadConj hD x : R_ord D) : ℝ) := by
  rw [quadVal_eq_half hD x, quadConj_val hD x]
  have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
  have h4 : (4 : ℝ) * (quadNorm hD x : ℝ) =
      ((2 * (quadCoord hD x).1 + (D % 2 : ℕ) * (quadCoord hD x).2 : ℤ) : ℝ) ^ 2 -
        (D : ℝ) * ((quadCoord hD x).2 : ℝ) ^ 2 := by
    exact_mod_cast four_mul_quadNorm hD x
  nlinarith [hsq, h4]

lemma quadNorm_eq_mul_conj_R {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x : R_ord D) :
    (quadNorm hD x : R_ord D) = x * quadConj hD x := by
  apply Subtype.ext
  rw [Subring.coe_intCast, Subring.coe_mul]
  exact quadNorm_cast_eq_mul_conj hD x

lemma quadNorm_mul {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x y : R_ord D) :
    quadNorm hD (x * y) = quadNorm hD x * quadNorm hD y := by
  have hR : (quadNorm hD (x * y) : ℝ) = (quadNorm hD x : ℝ) * (quadNorm hD y : ℝ) := by
    rw [quadNorm_cast_eq_mul_conj hD (x * y), quadNorm_cast_eq_mul_conj hD x,
      quadNorm_cast_eq_mul_conj hD y, quadConj_mul hD x y, Subring.coe_mul, Subring.coe_mul]
    ring
  exact_mod_cast hR

lemma quadNorm_one {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) : quadNorm hD 1 = 1 := by
  have h1 : quadCoord hD (1 : R_ord D) = (1, 0) := quadCoord_eq hD 1 (by simp)
  simp [quadNorm, h1]

lemma quadNorm_intCast {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (n : ℤ) :
    quadNorm hD (n : R_ord D) = n ^ 2 := by
  simp [quadNorm, quadCoord_intCast hD]

lemma quadNorm_eq_zero_iff {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x : R_ord D) :
    quadNorm hD x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hR : (x : ℝ) * ((quadConj hD x : R_ord D) : ℝ) = 0 := by
      rw [← quadNorm_cast_eq_mul_conj hD x, h]; simp
    rcases mul_eq_zero.mp hR with hx | hcx
    · exact Subtype.ext hx
    · have hcx' : quadConj hD x = 0 := Subtype.ext hcx
      have := congrArg (quadConj hD) hcx'
      rw [quadConj_invol hD, quadConj_zero hD] at this
      exact this
  · rintro rfl
    have hR : (quadNorm hD 0 : ℝ) = 0 := by
      rw [quadNorm_cast_eq_mul_conj hD 0]; simp
    exact_mod_cast hR

lemma isUnit_quadOrder_iff {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x : R_ord D) :
    IsUnit x ↔ quadNorm hD x = 1 ∨ quadNorm hD x = -1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : quadNorm hD u.val * quadNorm hD u.inv = 1 := by
      rw [← quadNorm_mul hD, u.val_inv, quadNorm_one hD]
    exact Int.eq_one_or_neg_one_of_mul_eq_one hmul
  · rintro (h1 | hm1)
    · refine ⟨⟨x, quadConj hD x, ?_, ?_⟩, rfl⟩
      · rw [← quadNorm_eq_mul_conj_R hD x, h1]; simp
      · rw [mul_comm, ← quadNorm_eq_mul_conj_R hD x, h1]; simp
    · refine ⟨⟨x, -quadConj hD x, ?_, ?_⟩, rfl⟩
      · rw [mul_neg, ← quadNorm_eq_mul_conj_R hD x, hm1]; simp
      · rw [neg_mul, mul_comm, ← quadNorm_eq_mul_conj_R hD x, hm1]; simp

/-! ### Fundamental unit (adapted from R_mo_245276_R1) -/

def PellSol (D u v : ℕ) : Prop :=
  0 < u ∧ 0 < v ∧
    ((u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2 = 4 ∨
     (u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2 = -4)

def pellVal (D u v : ℕ) : ℝ :=
  ((u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ)) / 2

lemma pellVal_gt_one {D u v : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (hu : 0 < u) (hv : 0 < v) : 1 < pellVal D u v := by
  unfold pellVal
  have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have h2 := isQuadDisc_sqrt_gt_two hD
  nlinarith

lemma pellSol_to_unit {D u v : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (huv : PellSol D u v) :
    ∃ η : (R_ord D)ˣ, ((η : R_ord D) : ℝ) = pellVal D u v ∧ 1 < ((η : R_ord D) : ℝ) := by
  rcases huv with ⟨hu, hv, heq⟩
  have hpar : (u : ℤ) % 2 = ((D % 2 : ℕ) : ℤ) * (v : ℤ) % 2 := by
    rcases hD.2.1 with h0 | h1
    · have hm2 : D % 2 = 0 := by omega
      have hD4 : (4 : ℤ) ∣ (D : ℤ) := by omega
      have hu2 : (4 : ℤ) ∣ (u : ℤ) ^ 2 := by
        rcases hD4 with ⟨k, hk⟩
        rcases heq with h4 | hm4
        · exact ⟨k * (v : ℤ) ^ 2 + 1, by rw [hk] at h4; linarith⟩
        · exact ⟨k * (v : ℤ) ^ 2 - 1, by rw [hk] at hm4; linarith⟩
      have hu_even : (2 : ℤ) ∣ (u : ℤ) :=
        Int.prime_two.dvd_or_dvd (by simpa [sq] using dvd_trans (by norm_num) hu2) |>.elim id id
      rw [hm2]; omega
    · have hm2 : D % 2 = 1 := by omega
      have hmod2 : ((u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2) % 2 = 0 := by
        rcases heq with h4 | hm4 <;> omega
      rw [hm2]
      have hD2 : (D : ℤ) % 2 = 1 := by omega
      have hu2 : ((u : ℤ) % 2) ^ 2 = (u : ℤ) % 2 := by
        have : (u : ℤ) % 2 = 0 ∨ (u : ℤ) % 2 = 1 := by omega
        rcases this with h | h <;> simp [h]
      have hv2 : ((v : ℤ) % 2) ^ 2 = (v : ℤ) % 2 := by
        have : (v : ℤ) % 2 = 0 ∨ (v : ℤ) % 2 = 1 := by omega
        rcases this with h | h <;> simp [h]
      have hsq : ((u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2) % 2 =
          (((u : ℤ) % 2) ^ 2 - ((D : ℤ) % 2) * ((v : ℤ) % 2) ^ 2) % 2 := by
        simp [Int.sub_emod, Int.mul_emod, sq]
      rw [hsq, hD2, hu2, hv2] at hmod2
      omega
  have hdvd : (2 : ℤ) ∣ (u : ℤ) - ((D % 2 : ℕ) : ℤ) * (v : ℤ) := by omega
  rcases hdvd with ⟨a, ha⟩
  have hval : pellVal D u v = (a : ℝ) + ((v : ℤ) : ℝ) * omega D := by
    unfold pellVal omega OMA.S_mo_245276.quadGen
    have haR : (u : ℝ) - ((D % 2 : ℕ) : ℝ) * (v : ℝ) = 2 * (a : ℝ) := by exact_mod_cast ha
    push_cast; linarith
  let x : R_ord D := ⟨pellVal D u v, (mem_quadOrder_iff hD _).mpr ⟨a, (v : ℤ), hval⟩⟩
  have hcoord : quadCoord hD x = (a, (v : ℤ)) := quadCoord_eq hD x hval
  have h4n := four_mul_quadNorm hD x
  rw [hcoord] at h4n
  dsimp only at h4n
  have hu_eq : 2 * a + ((D % 2 : ℕ) : ℤ) * (v : ℤ) = (u : ℤ) := by linarith
  rw [hu_eq] at h4n
  have hnorm : quadNorm hD x = 1 ∨ quadNorm hD x = -1 := by
    rcases heq with h4 | hm4 <;> omega
  obtain ⟨η, hη⟩ := (isUnit_quadOrder_iff hD x).mpr hnorm
  exact ⟨η, by rw [hη], by rw [hη]; exact pellVal_gt_one hD hu hv⟩

lemma gt_one_unit_to_pellSol {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (η : (R_ord D)ˣ) (hgt : 1 < ((η : R_ord D) : ℝ)) :
    ∃ u v : ℕ, PellSol D u v ∧ ((η : R_ord D) : ℝ) = pellVal D u v := by
  let x : R_ord D := η.val
  have hnorm : quadNorm hD x = 1 ∨ quadNorm hD x = -1 :=
    (isUnit_quadOrder_iff hD x).mp ⟨η, rfl⟩
  have hprod : (x : ℝ) * ((quadConj hD x : R_ord D) : ℝ) = (quadNorm hD x : ℝ) :=
    (quadNorm_cast_eq_mul_conj hD x).symm
  have hconj_abs : |((quadConj hD x : R_ord D) : ℝ)| < 1 := by
    have hxpos : 0 < (x : ℝ) := by linarith
    have hmul_abs : |(x : ℝ)| * |((quadConj hD x : R_ord D) : ℝ)| = 1 := by
      rw [← abs_mul, hprod]
      rcases hnorm with h1 | hm1
      · simp [h1]
      · simp [hm1]
    rw [abs_of_pos hxpos] at hmul_abs
    nlinarith [abs_nonneg ((quadConj hD x : R_ord D) : ℝ)]
  have hconj_lt := (abs_lt.mp hconj_abs).2
  have hconj_gt := (abs_lt.mp hconj_abs).1
  let uz : ℤ := 2 * (quadCoord hD x).1 + (D % 2 : ℕ) * (quadCoord hD x).2
  let vz : ℤ := (quadCoord hD x).2
  have hx_eq : (x : ℝ) = ((uz : ℝ) + (vz : ℝ) * Real.sqrt (D : ℝ)) / 2 := quadVal_eq_half hD x
  have hc_eq : ((quadConj hD x : R_ord D) : ℝ) =
      ((uz : ℝ) - (vz : ℝ) * Real.sqrt (D : ℝ)) / 2 := quadConj_val hD x
  have huz_pos : 0 < uz := by exact_mod_cast (show (0 : ℝ) < (uz : ℝ) by linarith)
  have hvz_pos : 0 < vz := by
    have hspos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD.1)
    have hR : (0 : ℝ) < (vz : ℝ) * Real.sqrt (D : ℝ) := by linarith
    exact_mod_cast (show (0 : ℝ) < (vz : ℝ) by nlinarith)
  lift uz to ℕ using huz_pos.le with u hu_eq
  lift vz to ℕ using hvz_pos.le with v hv_eq
  have h4n := four_mul_quadNorm hD x
  have h4n' : 4 * quadNorm hD x = (u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2 := by
    rw [hu_eq, hv_eq]; exact h4n
  refine ⟨u, v, ⟨by exact_mod_cast huz_pos, by exact_mod_cast hvz_pos, ?_⟩, ?_⟩
  · rcases hnorm with h1 | hm1
    · left; linarith
    · right; linarith
  · unfold pellVal; simpa [x] using hx_eq

lemma pellSol_exists {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    ∃ u v : ℕ, PellSol D u v := by
  have hDposZ : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr hD.1
  have hDnsqZ : ¬ IsSquare (D : ℤ) := by
    rintro ⟨k, hk⟩
    apply hD.2.2
    refine ⟨k.natAbs, ?_⟩
    have hk' : (D : ℤ) = (k.natAbs : ℤ) * (k.natAbs : ℤ) := by rw [hk, Int.natAbs_mul_self']
    exact_mod_cast hk'
  obtain ⟨a, ha⟩ := Pell.IsFundamental.exists_of_not_isSquare hDposZ hDnsqZ
  have hxpos : (0 : ℤ) < a.x := by linarith [ha.1]
  have hypos : (0 : ℤ) < a.y := ha.2.1
  lift a.x to ℕ using hxpos.le with x hx_eq
  lift a.y to ℕ using hypos.le with y hy_eq
  refine ⟨2 * x, 2 * y, by omega, by omega, Or.inl ?_⟩
  have hprop : (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = 1 := by simpa [hx_eq, hy_eq] using a.prop
  push_cast; linarith

lemma exists_fundamental_unit {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    ∃ η₀ : (R_ord D)ˣ,
      1 < ((η₀ : R_ord D) : ℝ) ∧
      ∀ η : (R_ord D)ˣ, ∃ (s : Bool) (k : ℤ),
        η = (if s then (-1 : (R_ord D)ˣ) else 1) * η₀ ^ k := by
  obtain ⟨u₀, v₀, h₀⟩ := pellSol_exists hD
  let t₀ : ℝ := pellVal D u₀ v₀
  let Pset : Set ℝ := {t : ℝ | ∃ u v : ℕ, PellSol D u v ∧ t = pellVal D u v}
  let T : Set ℝ := Pset ∩ Set.Iic t₀
  have hT_ne : T.Nonempty := ⟨t₀, ⟨u₀, v₀, h₀, rfl⟩, Set.mem_Iic.mpr le_rfl⟩
  have hT_fin : T.Finite := by
    let N : ℕ := Nat.ceil (2 * max t₀ 0)
    have hsub : T ⊆ (fun p : ℕ × ℕ => pellVal D p.1 p.2) ''
        ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro t ⟨⟨u, v, ⟨_, _, _⟩, rfl⟩, htM⟩
      rw [Set.mem_Iic] at htM
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (D : ℝ) := by linarith [isQuadDisc_sqrt_gt_two hD]
      have hu_le : (u : ℝ) ≤ 2 * max t₀ 0 := by
        unfold pellVal at htM
        have hv0 : (0 : ℝ) ≤ (v : ℝ) * Real.sqrt (D : ℝ) := by positivity
        linarith [le_max_left t₀ 0]
      have hv_le : (v : ℝ) ≤ 2 * max t₀ 0 := by
        unfold pellVal at htM
        have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
        have hv0 : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
        nlinarith [le_max_left t₀ 0]
      exact ⟨(u, v), by
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (Nat.cast_le.mp (le_trans hu_le (Nat.le_ceil _))),
          Nat.lt_succ_of_le (Nat.cast_le.mp (le_trans hv_le (Nat.le_ceil _)))⟩, rfl⟩
    exact ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).finite_toSet.image _).subset hsub
  obtain ⟨tmin, htmin_mem, htmin_le⟩ := hT_fin.isCompact.exists_isMinOn hT_ne continuousOn_id
  have htmin_le_all : ∀ t ∈ Pset, tmin ≤ t := by
    intro t ht
    by_cases hle : t ≤ t₀
    · exact htmin_le ⟨ht, hle⟩
    · exact le_trans htmin_mem.2 (le_of_not_ge hle)
  rcases htmin_mem.1 with ⟨u, v, huv, rfl⟩
  obtain ⟨η₀, hη₀_val, hη₀_gt⟩ := pellSol_to_unit hD huv
  refine ⟨η₀, hη₀_gt, ?_⟩
  have hpos_gen : ∀ η : (R_ord D)ˣ, 0 < ((η : R_ord D) : ℝ) → ∃ k : ℤ, η = η₀ ^ k := by
    intro η hη_pos
    have hlog_pos : 0 < Real.log ((η₀ : R_ord D) : ℝ) := Real.log_pos hη₀_gt
    let k : ℤ := ⌊Real.log ((η : R_ord D) : ℝ) / Real.log ((η₀ : R_ord D) : ℝ)⌋
    let w : (R_ord D)ˣ := η * (η₀ ^ k)⁻¹
    have hcoe_zpow : ∀ (e : (R_ord D)ˣ) (m : ℤ),
        (((e ^ m : (R_ord D)ˣ) : R_ord D) : ℝ) = (((e : R_ord D) : ℝ)) ^ m := by
      intro e m
      let f : (R_ord D)ˣ →* ℝˣ := Units.map (R_ord D).subtype.toMonoidHom
      have h1 : (((e ^ m : (R_ord D)ˣ) : R_ord D) : ℝ) = ((f (e ^ m) : ℝˣ) : ℝ) := rfl
      rw [h1, map_zpow, Units.val_zpow_eq_zpow_val]; rfl
    have hw_val : ((w : R_ord D) : ℝ) =
        ((η : R_ord D) : ℝ) * (((η₀ : R_ord D) : ℝ) ^ k)⁻¹ := by
      have hw_eq : w = η * η₀ ^ (-k) := by simp [w, zpow_neg]
      rw [hw_eq, Units.val_mul, Subring.coe_mul, hcoe_zpow η₀ (-k), zpow_neg]
    have hη₀_pos : 0 < ((η₀ : R_ord D) : ℝ) := by linarith
    have hpow_le : ((η₀ : R_ord D) : ℝ) ^ k ≤ ((η : R_ord D) : ℝ) := by
      have h1 : (k : ℝ) * Real.log ((η₀ : R_ord D) : ℝ) ≤ Real.log ((η : R_ord D) : ℝ) :=
        (le_div_iff₀ hlog_pos).mp (Int.floor_le _)
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log hη_pos, mul_comm, ← Real.rpow_def_of_pos hη₀_pos, Real.rpow_intCast] at h2
      exact h2
    have hpow_lt : ((η : R_ord D) : ℝ) <
        ((η₀ : R_ord D) : ℝ) ^ k * ((η₀ : R_ord D) : ℝ) := by
      have h1 : Real.log ((η : R_ord D) : ℝ) < ((k : ℝ) + 1) * Real.log ((η₀ : R_ord D) : ℝ) :=
        (div_lt_iff₀ hlog_pos).mp (Int.lt_floor_add_one _)
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log hη_pos, add_mul, one_mul, Real.exp_add, Real.exp_log hη₀_pos,
        mul_comm (k : ℝ), ← Real.rpow_def_of_pos hη₀_pos, Real.rpow_intCast] at h2
      exact h2
    have hpow_pos : 0 < ((η₀ : R_ord D) : ℝ) ^ k := zpow_pos hη₀_pos k
    have hw_ge_one : 1 ≤ ((w : R_ord D) : ℝ) := by
      rw [hw_val, le_mul_inv_iff₀ hpow_pos, one_mul]; exact hpow_le
    have hw_lt : ((w : R_ord D) : ℝ) < ((η₀ : R_ord D) : ℝ) := by
      rw [hw_val]
      exact (mul_inv_lt_iff₀ hpow_pos).mpr (by simpa [mul_comm] using hpow_lt)
    have hw_eq_one : ((w : R_ord D) : ℝ) = 1 := by
      by_contra hne
      have hgt : 1 < ((w : R_ord D) : ℝ) := lt_of_le_of_ne hw_ge_one (Ne.symm hne)
      obtain ⟨u', v', huv', hw_pell⟩ := gt_one_unit_to_pellSol hD w hgt
      have hle := htmin_le_all _ ⟨u', v', huv', rfl⟩
      linarith
    exact ⟨k, eq_of_mul_inv_eq_one (Units.ext (Subtype.ext hw_eq_one))⟩
  intro η
  have hne : ((η : R_ord D) : ℝ) ≠ 0 := by
    intro h0
    have h1 : (η : R_ord D) = 0 := Subtype.ext h0
    exact η.ne_zero h1
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨k, hk⟩ := hpos_gen (-η) (by simp; linarith)
    refine ⟨true, k, ?_⟩
    simp only [ite_true, neg_mul, one_mul]
    rw [← hk, neg_neg]
  · obtain ⟨k, hk⟩ := hpos_gen η hpos
    exact ⟨false, k, by simp [hk]⟩

/-! ### FractionRing embedding, conjugation, and norm -/

def emb {D : ℕ} : K_fld D →+* ℝ :=
  IsLocalization.lift (M := (R_ord D)⁰) (g := (R_ord D).subtype) fun y => by
    have hy0 : (y : R_ord D) ≠ 0 := nonZeroDivisors.ne_zero y.2
    have hyR : ((y : R_ord D) : ℝ) ≠ 0 := fun h => hy0 (Subtype.ext h)
    exact isUnit_iff_ne_zero.mpr hyR

lemma emb_algebraMap {D : ℕ} (x : R_ord D) :
    emb (algebraMap (R_ord D) (K_fld D) x) = (x : ℝ) :=
  IsLocalization.lift_eq _ x

lemma emb_injective {D : ℕ} : Function.Injective (emb (D := D)) :=
  emb.injective

def conjK {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) : K_fld D ≃+* K_fld D :=
  IsLocalization.ringEquivOfRingEquiv (M := (R_ord D)⁰) (T := (R_ord D)⁰)
    (S := K_fld D) (Q := K_fld D) (quadConjEquiv hD) (by
      ext x
      simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
      constructor
      · rintro ⟨y, hy, rfl⟩ h0
        exact hy ((quadConjEquiv hD).injective (by simpa using h0))
      · intro hx
        refine ⟨quadConjEquiv hD x, ?_, quadConj_invol hD x⟩
        intro h0
        exact hx (by simpa [quadConj_invol hD] using congrArg (quadConjEquiv hD) h0))

lemma conjK_algebraMap {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x : R_ord D) :
    conjK hD (algebraMap (R_ord D) (K_fld D) x) =
      algebraMap (R_ord D) (K_fld D) (quadConj hD x) :=
  IsLocalization.ringEquivOfRingEquiv_eq (M := (R_ord D)⁰) (T := (R_ord D)⁰)
    (S := K_fld D) (Q := K_fld D) _ x

lemma conjK_invol {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (z : K_fld D) :
    conjK hD (conjK hD z) = z := by
  obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective (R_ord D)⁰ z
  dsimp only
  rw [IsFractionRing.mk'_eq_div, map_div₀, map_div₀, conjK_algebraMap hD, conjK_algebraMap hD,
    conjK_algebraMap hD, conjK_algebraMap hD, quadConj_invol hD, quadConj_invol hD]

lemma exists_div_int {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (z : K_fld D) :
    ∃ (x : R_ord D) (n : ℤ), n ≠ 0 ∧
      z = algebraMap (R_ord D) (K_fld D) x / algebraMap (R_ord D) (K_fld D) (n : R_ord D) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (R_ord D)⁰ z
  dsimp only
  have hb0 : (b : R_ord D) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hn0 : quadNorm hD (b : R_ord D) ≠ 0 := fun h => hb0 ((quadNorm_eq_zero_iff hD _).mp h)
  refine ⟨a * quadConj hD (b : R_ord D), quadNorm hD (b : R_ord D), hn0, ?_⟩
  have hbn : algebraMap (R_ord D) (K_fld D) (b : R_ord D) ≠ 0 := by
    intro h
    exact hb0 (IsFractionRing.injective (R_ord D) (K_fld D) (h.trans (map_zero _).symm))
  have hcn : algebraMap (R_ord D) (K_fld D) (quadConj hD (b : R_ord D)) ≠ 0 := by
    intro h
    have hc0 : quadConj hD (b : R_ord D) = 0 :=
      IsFractionRing.injective (R_ord D) (K_fld D) (h.trans (map_zero _).symm)
    exact hb0 (by simpa [quadConj_invol hD, quadConj_zero hD] using congrArg (quadConj hD) hc0)
  rw [IsFractionRing.mk'_eq_div, quadNorm_eq_mul_conj_R hD, map_mul, map_mul]
  field_simp [hbn, hcn]

lemma conjK_fixed_iff {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (z : K_fld D) :
    conjK hD z = z ↔ ∃ q : ℚ, z = algebraMap ℚ (K_fld D) q := by
  constructor
  · intro hz
    obtain ⟨x, n, hn0, rfl⟩ := exists_div_int hD z
    have hnn : algebraMap (R_ord D) (K_fld D) (n : R_ord D) ≠ 0 := by
      intro h
      have h0 : (n : R_ord D) = 0 := IsFractionRing.injective _ _ (h.trans (map_zero _).symm)
      have h0R : (n : ℝ) = 0 := by simpa using congrArg Subtype.val h0
      exact hn0 (by exact_mod_cast h0R)
    have hcn : conjK hD (algebraMap (R_ord D) (K_fld D) (n : R_ord D)) =
        algebraMap (R_ord D) (K_fld D) (n : R_ord D) := by
      rw [map_intCast, map_intCast]
    rw [map_div₀, hcn, div_eq_div_iff hnn hnn, conjK_algebraMap hD] at hz
    have hcx : quadConj hD x = x :=
      IsFractionRing.injective _ _ (mul_right_cancel₀ hnn hz)
    have hcoord := congrArg (quadCoord hD) hcx
    rw [quadConj, quadCoord_quadMk hD] at hcoord
    have hb0 : (quadCoord hD x).2 = 0 := by
      have h2 := congrArg Prod.snd hcoord
      dsimp only at h2
      omega
    let m : ℤ := (quadCoord hD x).1
    have hx_int : x = (m : R_ord D) := by
      apply Subtype.ext
      rw [quadCoord_spec hD x, hb0]
      simp [m]
    refine ⟨(m : ℚ) / (n : ℚ), ?_⟩
    rw [hx_int, map_div₀]
    simp
  · rintro ⟨q, rfl⟩
    change conjK hD (q : K_fld D) = (q : K_fld D)
    simp

def normR {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) : K_fld D →* ℝ where
  toFun z := emb z * emb (conjK hD z)
  map_one' := by simp
  map_mul' x y := by simp [map_mul]; ring

lemma normR_algebraMap {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x : R_ord D) :
    normR hD (algebraMap (R_ord D) (K_fld D) x) = (quadNorm hD x : ℝ) := by
  simp only [normR, MonoidHom.coe_mk, OneHom.coe_mk, conjK_algebraMap, emb_algebraMap]
  exact (quadNorm_cast_eq_mul_conj hD x).symm

lemma normR_eq_zero_iff {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (z : K_fld D) :
    normR hD z = 0 ↔ z = 0 := by
  simp only [normR, MonoidHom.coe_mk, OneHom.coe_mk, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact emb_injective (by simpa using h)
    · have h0 : conjK hD z = 0 := emb_injective (by simpa using h)
      exact (conjK hD).injective (by simpa using h0)
  · rintro rfl
    left
    simp

lemma normR_conjK {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (z : K_fld D) :
    normR hD (conjK hD z) = normR hD z := by
  simp only [normR, MonoidHom.coe_mk, OneHom.coe_mk, conjK_invol, mul_comm]

lemma normR_ratCast {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (q : ℚ) :
    normR hD (algebraMap ℚ (K_fld D) q) = (q : ℝ) ^ 2 := by
  have h1 : emb (algebraMap ℚ (K_fld D) q) = (q : ℝ) := by
    change emb (q : K_fld D) = (q : ℝ)
    simp
  have h2 : conjK hD (algebraMap ℚ (K_fld D) q) = algebraMap ℚ (K_fld D) q := by
    change conjK hD (q : K_fld D) = (q : K_fld D)
    simp
  simp only [normR, MonoidHom.coe_mk, OneHom.coe_mk, h2, h1, sq]

/-! ### Section 2: Conjugation on fractional ideals, HNF, and invertibility -/

def conjSubmodule {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (M : Submodule (R_ord D) (K_fld D)) : Submodule (R_ord D) (K_fld D) where
  carrier := {z : K_fld D | conjK hD z ∈ M}
  add_mem' {x y} hx hy := by
    show conjK hD (x + y) ∈ M
    rw [map_add]
    exact M.add_mem hx hy
  zero_mem' := by
    show conjK hD 0 ∈ M
    rw [map_zero]
    exact M.zero_mem
  smul_mem' r {x} hx := by
    show conjK hD (r • x) ∈ M
    rw [Algebra.smul_def, map_mul, conjK_algebraMap hD, ← Algebra.smul_def]
    exact M.smul_mem (quadConj hD r) hx

def conjFracFun {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (I : FractionalIdeal (R_ord D)⁰ (K_fld D)) : FractionalIdeal (R_ord D)⁰ (K_fld D) :=
  ⟨conjSubmodule hD (I : Submodule (R_ord D) (K_fld D)), by
    rcases I.isFractional with ⟨a, ha, hI⟩
    refine ⟨quadConj hD a, ?_, ?_⟩
    · rw [mem_nonZeroDivisors_iff_ne_zero] at ha ⊢
      intro h0
      exact ha (by simpa [quadConj_invol hD, quadConj_zero hD] using congrArg (quadConj hD) h0)
    · intro b hb
      rcases hI (conjK hD b) hb with ⟨r, hr⟩
      refine ⟨quadConj hD r, ?_⟩
      have h1 := congrArg (conjK hD) hr
      rw [conjK_algebraMap hD, Algebra.smul_def, map_mul, conjK_algebraMap hD,
        conjK_invol hD, ← Algebra.smul_def] at h1
      exact h1⟩

lemma mem_conjFracFun {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (I : FractionalIdeal (R_ord D)⁰ (K_fld D)) (z : K_fld D) :
    z ∈ conjFracFun hD I ↔ conjK hD z ∈ I := Iff.rfl

lemma conjFracFun_invol {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (I : FractionalIdeal (R_ord D)⁰ (K_fld D)) :
    conjFracFun hD (conjFracFun hD I) = I := by
  ext z
  simp [mem_conjFracFun, conjK_invol hD]

lemma conjFracFun_mono {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    {I J : FractionalIdeal (R_ord D)⁰ (K_fld D)} (h : I ≤ J) :
    conjFracFun hD I ≤ conjFracFun hD J :=
  fun _ hz => h hz

lemma conjFracFun_mul_le {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (I J : FractionalIdeal (R_ord D)⁰ (K_fld D)) :
    conjFracFun hD I * conjFracFun hD J ≤ conjFracFun hD (I * J) := by
  rw [← FractionalIdeal.coe_le_coe, FractionalIdeal.coe_mul]
  refine Submodule.mul_le.mpr ?_
  intro x hx y hy
  show conjK hD (x * y) ∈ (I * J : FractionalIdeal (R_ord D)⁰ (K_fld D))
  rw [map_mul]
  exact FractionalIdeal.mul_mem_mul hx hy

lemma conjFracFun_mul {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (I J : FractionalIdeal (R_ord D)⁰ (K_fld D)) :
    conjFracFun hD (I * J) = conjFracFun hD I * conjFracFun hD J := by
  apply le_antisymm _ (conjFracFun_mul_le hD I J)
  have h1 := conjFracFun_mul_le hD (conjFracFun hD I) (conjFracFun hD J)
  rw [conjFracFun_invol hD, conjFracFun_invol hD] at h1
  have h2 := conjFracFun_mono hD h1
  rwa [conjFracFun_invol hD] at h2

def conjFrac {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    FractionalIdeal (R_ord D)⁰ (K_fld D) ≃* FractionalIdeal (R_ord D)⁰ (K_fld D) where
  toFun := conjFracFun hD
  invFun := conjFracFun hD
  left_inv := conjFracFun_invol hD
  right_inv := conjFracFun_invol hD
  map_mul' := conjFracFun_mul hD

lemma mem_conjFrac {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (I : FractionalIdeal (R_ord D)⁰ (K_fld D)) (z : K_fld D) :
    z ∈ conjFrac hD I ↔ conjK hD z ∈ I := Iff.rfl

lemma ratCast_K_ne_zero {D : ℕ} {q : ℚ} (hq : q ≠ 0) :
    algebraMap ℚ (K_fld D) q ≠ 0 := by
  intro h
  apply hq
  have h1 := congrArg emb h
  have h2 : emb (algebraMap ℚ (K_fld D) q) = (q : ℝ) := by
    change emb (q : K_fld D) = (q : ℝ); simp
  rw [h2, map_zero] at h1
  exact_mod_cast h1

lemma mem_spanSingleton_mul {D : ℕ} {a : K_fld D} (ha : a ≠ 0)
    {I : FractionalIdeal (R_ord D)⁰ (K_fld D)} {z : K_fld D} :
    z ∈ FractionalIdeal.spanSingleton (R_ord D)⁰ a * I ↔ ∃ y ∈ I, z = a * y := by
  constructor
  · intro hz
    refine ⟨a⁻¹ * z, ?_, by rw [mul_inv_cancel_left₀ ha]⟩
    have h1 : a⁻¹ * z ∈ FractionalIdeal.spanSingleton (R_ord D)⁰ a⁻¹ *
        (FractionalIdeal.spanSingleton (R_ord D)⁰ a * I) :=
      FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hz
    rwa [← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ ha,
      FractionalIdeal.spanSingleton_one, one_mul] at h1
  · rintro ⟨y, hy, rfl⟩
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hy

def conjInv {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    OMA.S_mo_245276.InvFracIdeal D ≃* OMA.S_mo_245276.InvFracIdeal D :=
  Units.mapEquiv (conjFrac hD)

lemma conjFrac_spanSingleton {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (z : K_fld D) :
    conjFrac hD (FractionalIdeal.spanSingleton (R_ord D)⁰ z) =
      FractionalIdeal.spanSingleton (R_ord D)⁰ (conjK hD z) := by
  ext w
  simp only [conjFrac, MulEquiv.coe_mk, Equiv.coe_fn_mk, mem_conjFracFun,
    FractionalIdeal.mem_spanSingleton]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨quadConj hD r, ?_⟩
    have h1 := congrArg (conjK hD) hr
    rw [Algebra.smul_def, map_mul, conjK_algebraMap hD, conjK_invol hD, ← Algebra.smul_def] at h1
    exact h1
  · rintro ⟨r, hr⟩
    refine ⟨quadConj hD r, ?_⟩
    have h1 := congrArg (conjK hD) hr
    rw [Algebra.smul_def, map_mul, conjK_algebraMap hD, conjK_invol hD, ← Algebra.smul_def] at h1
    exact h1

lemma conjInv_principal {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x : (K_fld D)ˣ) :
    conjInv hD (OMA.S_mo_245276.principalFracIdealHom D x) =
      OMA.S_mo_245276.principalFracIdealHom D (Units.map (conjK hD).toMonoidHom x) := by
  ext1
  exact conjFrac_spanSingleton hD (x : K_fld D)

lemma conjInv_invol {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (I : OMA.S_mo_245276.InvFracIdeal D) :
    conjInv hD (conjInv hD I) = I := by
  ext1
  exact conjFracFun_invol hD (I : FractionalIdeal (R_ord D)⁰ (K_fld D))

/-! ### Section 3: Primitive integral ideals, HNF, and invertibility -/

lemma int_addSubgroup_eq_zmultiples (S : AddSubgroup ℤ) (hne : ∃ x ∈ S, x ≠ 0) :
    ∃ g : ℕ, 0 < g ∧ ∀ x : ℤ, x ∈ S ↔ (g : ℤ) ∣ x := by
  have hex : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ S := by
    rcases hne with ⟨x, hx, hx0⟩
    refine ⟨x.natAbs, Int.natAbs_pos.mpr hx0, ?_⟩
    rcases Int.natAbs_eq x with h | h
    · simpa [← h] using hx
    · have : (x.natAbs : ℤ) = -x := by omega
      rw [this]
      exact S.neg_mem hx
  let g := Nat.find hex
  have hg_spec : 0 < g ∧ (g : ℤ) ∈ S := Nat.find_spec hex
  refine ⟨g, hg_spec.1, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have hr_mem : x % (g : ℤ) ∈ S := by
      have heq : x % (g : ℤ) = x - (x / (g : ℤ)) • (g : ℤ) := by
        rw [zsmul_eq_mul, Int.cast_id, mul_comm]
        have := Int.mul_ediv_add_emod x (g : ℤ)
        linarith
      rw [heq]
      exact S.sub_mem hx (S.zsmul_mem hg_spec.2 _)
    have hr0 : x % (g : ℤ) = 0 := by
      by_contra hrne
      have hr_nn : 0 ≤ x % (g : ℤ) := Int.emod_nonneg x (by omega)
      have hr_lt : x % (g : ℤ) < (g : ℤ) := Int.emod_lt_of_pos x (by omega)
      have hr_pos : 0 < (x % (g : ℤ)).natAbs := Int.natAbs_pos.mpr hrne
      have hr_ltN : (x % (g : ℤ)).natAbs < g := by omega
      have hcast : ((x % (g : ℤ)).natAbs : ℤ) = x % (g : ℤ) := Int.natAbs_of_nonneg hr_nn
      exact Nat.find_min hex hr_ltN ⟨hr_pos, hcast ▸ hr_mem⟩
    exact Int.dvd_of_emod_eq_zero hr0
  · rintro ⟨k, rfl⟩
    have : (g : ℤ) * k = k • (g : ℤ) := by rw [zsmul_eq_mul, Int.cast_id, mul_comm]
    rw [this]
    exact S.zsmul_mem hg_spec.2 k

def ratUnit {D : ℕ} (q : ℚ) (hq : q ≠ 0) : (K_fld D)ˣ :=
  Units.mk0 (algebraMap ℚ (K_fld D) q) (by
    intro h
    apply hq
    have h1 := congrArg emb h
    have h2 : emb (algebraMap ℚ (K_fld D) q) = (q : ℝ) := by
      change emb (q : K_fld D) = (q : ℝ); simp
    rw [h2, map_zero] at h1
    exact_mod_cast h1)

def primIdeal {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (a : ℕ) (c : ℤ)
    (hdvd : (a : ℤ) ∣ quadNorm hD (quadMk hD c 1)) : Ideal (R_ord D) where
  carrier := {x : R_ord D | (a : ℤ) ∣ (quadCoord hD x).1 - c * (quadCoord hD x).2}
  add_mem' {x y} hx hy := by
    show (a : ℤ) ∣ (quadCoord hD (x + y)).1 - c * (quadCoord hD (x + y)).2
    rw [quadCoord_add hD]
    have : (quadCoord hD x).1 + (quadCoord hD y).1 - c * ((quadCoord hD x).2 + (quadCoord hD y).2) =
        ((quadCoord hD x).1 - c * (quadCoord hD x).2) +
          ((quadCoord hD y).1 - c * (quadCoord hD y).2) := by ring
    rw [this]
    exact dvd_add hx hy
  zero_mem' := by
    show (a : ℤ) ∣ (quadCoord hD 0).1 - c * (quadCoord hD 0).2
    have h0 : quadCoord hD (0 : R_ord D) = (0, 0) := quadCoord_eq hD 0 (by simp)
    rw [h0]; simp
  smul_mem' r {x} hx := by
    show (a : ℤ) ∣ (quadCoord hD (r * x)).1 - c * (quadCoord hD (r * x)).2
    rw [quadCoord_mul hD]
    dsimp only
    have hN : quadNorm hD (quadMk hD c 1) =
        c ^ 2 + ((D % 2 : ℕ) : ℤ) * c - (((D - D % 2) / 4 : ℕ) : ℤ) := by
      simp [quadNorm, quadCoord_quadMk hD]
    have hid :
        (quadCoord hD r).1 * (quadCoord hD x).1 +
          (quadCoord hD r).2 * (quadCoord hD x).2 * (((D - D % 2) / 4 : ℕ) : ℤ) -
          c * ((quadCoord hD r).1 * (quadCoord hD x).2 + (quadCoord hD r).2 * (quadCoord hD x).1 +
            (quadCoord hD r).2 * (quadCoord hD x).2 * ((D % 2 : ℕ) : ℤ)) =
        ((quadCoord hD r).1 - c * (quadCoord hD r).2) *
            ((quadCoord hD x).1 - c * (quadCoord hD x).2) -
          (quadCoord hD r).2 * (quadCoord hD x).2 * quadNorm hD (quadMk hD c 1) := by
      rw [hN]; ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hdvd _)

lemma mem_primIdeal_iff {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (a : ℕ) (c : ℤ)
    (hdvd : (a : ℤ) ∣ quadNorm hD (quadMk hD c 1)) (x : R_ord D) :
    x ∈ primIdeal hD a c hdvd ↔ (a : ℤ) ∣ (quadCoord hD x).1 - c * (quadCoord hD x).2 := Iff.rfl

lemma natCast_mem_primIdeal {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (a : ℕ) (c : ℤ)
    (hdvd : (a : ℤ) ∣ quadNorm hD (quadMk hD c 1)) :
    ((a : ℤ) : R_ord D) ∈ primIdeal hD a c hdvd := by
  rw [mem_primIdeal_iff, quadCoord_intCast hD]
  simp

lemma beta_mem_primIdeal {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (a : ℕ) (c : ℤ)
    (hdvd : (a : ℤ) ∣ quadNorm hD (quadMk hD c 1)) :
    quadMk hD c 1 ∈ primIdeal hD a c hdvd := by
  rw [mem_primIdeal_iff, quadCoord_quadMk hD]
  simp

lemma primIdeal_decomp {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (a : ℕ) (c : ℤ)
    (hdvd : (a : ℤ) ∣ quadNorm hD (quadMk hD c 1)) {x : R_ord D}
    (hx : x ∈ primIdeal hD a c hdvd) :
    ∃ k : ℤ, x = (k : R_ord D) * ((a : ℤ) : R_ord D) + ((quadCoord hD x).2 : R_ord D) * quadMk hD c 1 := by
  rcases hx with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  apply Subtype.ext
  rw [quadCoord_spec hD x]
  simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_intCast, quadMk]
  have hkR : ((quadCoord hD x).1 : ℝ) - (c : ℝ) * ((quadCoord hD x).2 : ℝ) = (a : ℝ) * (k : ℝ) := by
    exact_mod_cast hk
  push_cast
  linarith

def IsInvertiblePrim {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (a : ℕ) (c : ℤ) : Prop :=
  0 < a ∧ 0 ≤ c ∧ c < (a : ℤ) ∧
    (a : ℤ) ∣ quadNorm hD (quadMk hD c 1) ∧
    Int.gcd (a : ℤ) (Int.gcd (2 * c + ((D % 2 : ℕ) : ℤ))
      (quadNorm hD (quadMk hD c 1) / (a : ℤ))) = 1

lemma beta_add_conj {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (c : ℤ) :
    quadMk hD c 1 + quadConj hD (quadMk hD c 1) = ((2 * c + ((D % 2 : ℕ) : ℤ) : ℤ) : R_ord D) := by
  apply Subtype.ext
  rw [Subring.coe_add, quadVal_eq_half hD, quadConj_val hD, quadCoord_quadMk hD, Subring.coe_intCast]
  push_cast
  ring

lemma quadConj_intCast {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (n : ℤ) :
    quadConj hD (n : R_ord D) = (n : R_ord D) :=
  map_intCast (quadConjEquiv hD) n

lemma beta_sq_eq {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (c : ℤ) :
    quadMk hD c 1 * quadMk hD c 1 =
      ((2 * c + ((D % 2 : ℕ) : ℤ) : ℤ) : R_ord D) * quadMk hD c 1 -
        ((quadNorm hD (quadMk hD c 1) : ℤ) : R_ord D) := by
  have h1 := beta_add_conj hD c
  have h2 := quadNorm_eq_mul_conj_R hD (quadMk hD c 1)
  rw [← h1, h2]
  ring

lemma primIdeal_mul_conj_eq_span {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    {a : ℕ} {c : ℤ} (h : IsInvertiblePrim hD a c) :
    FractionalIdeal.coeIdeal (primIdeal hD a c h.2.2.2.1) *
        conjFrac hD (FractionalIdeal.coeIdeal (primIdeal hD a c h.2.2.2.1)) =
      FractionalIdeal.spanSingleton (R_ord D)⁰
        (algebraMap (R_ord D) (K_fld D) ((a : ℤ) : R_ord D)) := by
  let P := primIdeal hD a c h.2.2.2.1
  let β := quadMk hD c 1
  let b : ℤ := 2 * c + ((D % 2 : ℕ) : ℤ)
  let q₀ : ℤ := quadNorm hD β / (a : ℤ)
  have hq₀ : (a : ℤ) * q₀ = quadNorm hD β := Int.mul_ediv_cancel' h.2.2.2.1
  apply le_antisymm
  · rw [← FractionalIdeal.coe_le_coe, FractionalIdeal.coe_mul]
    refine Submodule.mul_le.mpr ?_
    intro u hu v hv
    rw [FractionalIdeal.mem_coe, FractionalIdeal.mem_coeIdeal] at hu
    rcases hu with ⟨x, hxP, rfl⟩
    have hv' : conjK hD v ∈ FractionalIdeal.coeIdeal (S := (R_ord D)⁰) (P := K_fld D) P := hv
    rw [FractionalIdeal.mem_coeIdeal] at hv'
    rcases hv' with ⟨y, hyP, hy_eq⟩
    have hv_eq : v = algebraMap (R_ord D) (K_fld D) (quadConj hD y) := by
      have := congrArg (conjK hD) hy_eq
      rw [conjK_algebraMap hD, conjK_invol hD] at this
      exact this.symm
    rw [hv_eq, ← map_mul, FractionalIdeal.mem_coe, FractionalIdeal.mem_spanSingleton]
    obtain ⟨kx, hkx⟩ := primIdeal_decomp hD a c h.2.2.2.1 hxP
    obtain ⟨ky, hky⟩ := primIdeal_decomp hD a c h.2.2.2.1 hyP
    let r : R_ord D :=
      (kx : R_ord D) * (ky : R_ord D) * ((a : ℤ) : R_ord D) +
      (kx : R_ord D) * ((quadCoord hD y).2 : R_ord D) * quadConj hD β +
      (ky : R_ord D) * ((quadCoord hD x).2 : R_ord D) * β +
      ((quadCoord hD x).2 : R_ord D) * ((quadCoord hD y).2 : R_ord D) * (q₀ : R_ord D)
    refine ⟨r, ?_⟩
    rw [Algebra.smul_def, ← map_mul]
    congr 1
    have hconj_y : quadConj hD y =
        (ky : R_ord D) * ((a : ℤ) : R_ord D) +
          ((quadCoord hD y).2 : R_ord D) * quadConj hD β := by
      set y2 : ℤ := (quadCoord hD y).2
      rw [hky, quadConj_add hD, quadConj_mul hD, quadConj_mul hD,
        quadConj_intCast hD, quadConj_intCast hD, quadConj_intCast hD]
    have hβ_mul : β * quadConj hD β = ((a : ℤ) : R_ord D) * (q₀ : R_ord D) := by
      rw [← quadNorm_eq_mul_conj_R hD β, ← hq₀, Int.cast_mul]
    rw [hkx, hconj_y]
    simp only [r]
    linear_combination -((quadCoord hD x).2 : R_ord D) * ((quadCoord hD y).2 : R_ord D) * hβ_mul
  · rw [FractionalIdeal.spanSingleton_le_iff_mem]
    have hgcd1 : Int.gcd (a : ℤ) (Int.gcd b q₀) = 1 := h.2.2.2.2
    have hbez1 : ((a : ℤ) : ℤ) * Int.gcdA (a : ℤ) (Int.gcd b q₀) +
        (Int.gcd b q₀ : ℤ) * Int.gcdB (a : ℤ) (Int.gcd b q₀) = 1 := by
      have := Int.gcd_eq_gcd_ab (a : ℤ) (Int.gcd b q₀ : ℤ)
      rw [show Int.gcd (a : ℤ) (Int.gcd b q₀ : ℤ) = 1 from by simpa using hgcd1] at this
      exact_mod_cast this.symm
    have hbez2 : b * Int.gcdA b q₀ + q₀ * Int.gcdB b q₀ = (Int.gcd b q₀ : ℤ) :=
      (Int.gcd_eq_gcd_ab b q₀).symm
    let u : ℤ := Int.gcdA (a : ℤ) (Int.gcd b q₀)
    let v : ℤ := Int.gcdB (a : ℤ) (Int.gcd b q₀) * Int.gcdA b q₀
    let w : ℤ := Int.gcdB (a : ℤ) (Int.gcd b q₀) * Int.gcdB b q₀
    have huvw : u * (a : ℤ) + v * b + w * q₀ = 1 := by
      simp only [u, v, w]
      linear_combination hbez1 + Int.gcdB (a : ℤ) (Int.gcd b q₀) * hbez2
    have haP : algebraMap (R_ord D) (K_fld D) ((a : ℤ) : R_ord D) ∈
        FractionalIdeal.coeIdeal (S := (R_ord D)⁰) (P := K_fld D) P :=
      FractionalIdeal.mem_coeIdeal_of_mem (R_ord D)⁰ (natCast_mem_primIdeal hD a c h.2.2.2.1)
    have haCP : algebraMap (R_ord D) (K_fld D) ((a : ℤ) : R_ord D) ∈
        conjFrac hD (FractionalIdeal.coeIdeal (S := (R_ord D)⁰) (P := K_fld D) P) := by
      rw [mem_conjFrac hD, conjK_algebraMap hD, quadConj_intCast hD]
      exact haP
    have hβP : algebraMap (R_ord D) (K_fld D) β ∈
        FractionalIdeal.coeIdeal (S := (R_ord D)⁰) (P := K_fld D) P :=
      FractionalIdeal.mem_coeIdeal_of_mem (R_ord D)⁰ (beta_mem_primIdeal hD a c h.2.2.2.1)
    have hβCP : algebraMap (R_ord D) (K_fld D) (quadConj hD β) ∈
        conjFrac hD (FractionalIdeal.coeIdeal (S := (R_ord D)⁰) (P := K_fld D) P) := by
      rw [mem_conjFrac hD, conjK_algebraMap hD, quadConj_invol hD]
      exact hβP
    have hterm1 := FractionalIdeal.mul_mem_mul haP haCP
    have hterm2 := FractionalIdeal.mul_mem_mul hβP haCP
    have hterm3 := FractionalIdeal.mul_mem_mul haP hβCP
    have hterm4 := FractionalIdeal.mul_mem_mul hβP hβCP
    let M := (FractionalIdeal.coeIdeal (S := (R_ord D)⁰) (P := K_fld D) P *
      conjFrac hD (FractionalIdeal.coeIdeal (S := (R_ord D)⁰) (P := K_fld D) P) :
      FractionalIdeal (R_ord D)⁰ (K_fld D)).val
    have hcomb :
        (u : R_ord D) • (algebraMap (R_ord D) (K_fld D) ((a : ℤ) : R_ord D) *
          algebraMap (R_ord D) (K_fld D) ((a : ℤ) : R_ord D)) +
        (v : R_ord D) • (algebraMap (R_ord D) (K_fld D) β *
          algebraMap (R_ord D) (K_fld D) ((a : ℤ) : R_ord D) +
          algebraMap (R_ord D) (K_fld D) ((a : ℤ) : R_ord D) *
          algebraMap (R_ord D) (K_fld D) (quadConj hD β)) +
        (w : R_ord D) • (algebraMap (R_ord D) (K_fld D) β *
          algebraMap (R_ord D) (K_fld D) (quadConj hD β)) ∈ M :=
      M.add_mem (M.add_mem (M.smul_mem _ hterm1)
        (M.smul_mem _ (M.add_mem hterm2 hterm3))) (M.smul_mem _ hterm4)
    have heq :
        (u : R_ord D) • (algebraMap (R_ord D) (K_fld D) ((a : ℤ) : R_ord D) *
          algebraMap (R_ord D) (K_fld D) ((a : ℤ) : R_ord D)) +
        (v : R_ord D) • (algebraMap (R_ord D) (K_fld D) β *
          algebraMap (R_ord D) (K_fld D) ((a : ℤ) : R_ord D) +
          algebraMap (R_ord D) (K_fld D) ((a : ℤ) : R_ord D) *
          algebraMap (R_ord D) (K_fld D) (quadConj hD β)) +
        (w : R_ord D) • (algebraMap (R_ord D) (K_fld D) β *
          algebraMap (R_ord D) (K_fld D) (quadConj hD β)) =
        algebraMap (R_ord D) (K_fld D) ((a : ℤ) : R_ord D) := by
      simp only [Algebra.smul_def, ← map_mul, ← map_add]
      congr 1
      have hsum : β + quadConj hD β = (b : R_ord D) := beta_add_conj hD c
      have hprod : β * quadConj hD β = ((a : ℤ) : R_ord D) * (q₀ : R_ord D) := by
        rw [← quadNorm_eq_mul_conj_R hD β, ← hq₀, Int.cast_mul]
      have huvwR : (u : R_ord D) * ((a : ℤ) : R_ord D) + (v : R_ord D) * (b : R_ord D) +
          (w : R_ord D) * (q₀ : R_ord D) = 1 := by exact_mod_cast huvw
      linear_combination (v : R_ord D) * ((a : ℤ) : R_ord D) * hsum +
        (w : R_ord D) * hprod + ((a : ℤ) : R_ord D) * huvwR
    rwa [heq] at hcomb

def primInvIdeal {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    {a : ℕ} {c : ℤ} (h : IsInvertiblePrim hD a c) : OMA.S_mo_245276.InvFracIdeal D where
  val := FractionalIdeal.coeIdeal (primIdeal hD a c h.2.2.2.1)
  inv := FractionalIdeal.spanSingleton (R_ord D)⁰
      (algebraMap (R_ord D) (K_fld D) ((a : ℤ) : R_ord D))⁻¹ *
    conjFrac hD (FractionalIdeal.coeIdeal (primIdeal hD a c h.2.2.2.1))
  val_inv := by
    have ha0 : algebraMap (R_ord D) (K_fld D) ((a : ℤ) : R_ord D) ≠ 0 := by
      intro hz
      have h0 : ((a : ℤ) : R_ord D) = 0 := IsFractionRing.injective _ _ (hz.trans (map_zero _).symm)
      have h0R : ((a : ℤ) : ℝ) = 0 := by simpa using congrArg Subtype.val h0
      have : (a : ℤ) = 0 := by exact_mod_cast h0R
      have := h.1
      omega
    rw [mul_left_comm, primIdeal_mul_conj_eq_span hD h,
      FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ ha0,
      FractionalIdeal.spanSingleton_one]
  inv_val := by
    have ha0 : algebraMap (R_ord D) (K_fld D) ((a : ℤ) : R_ord D) ≠ 0 := by
      intro hz
      have h0 : ((a : ℤ) : R_ord D) = 0 := IsFractionRing.injective _ _ (hz.trans (map_zero _).symm)
      have h0R : ((a : ℤ) : ℝ) = 0 := by simpa using congrArg Subtype.val h0
      have : (a : ℤ) = 0 := by exact_mod_cast h0R
      have := h.1
      omega
    rw [mul_assoc, mul_comm (conjFrac hD _), primIdeal_mul_conj_eq_span hD h,
      FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ ha0,
      FractionalIdeal.spanSingleton_one]

lemma primInvIdeal_mul_conj {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    {a : ℕ} {c : ℤ} (h : IsInvertiblePrim hD a c) :
    primInvIdeal hD h * conjInv hD (primInvIdeal hD h) =
      OMA.S_mo_245276.principalFracIdealHom D (ratUnit (a : ℚ) (by exact_mod_cast h.1.ne')) := by
  ext1
  change FractionalIdeal.coeIdeal (primIdeal hD a c h.2.2.2.1) *
      conjFrac hD (FractionalIdeal.coeIdeal (primIdeal hD a c h.2.2.2.1)) =
    FractionalIdeal.spanSingleton (R_ord D)⁰ (algebraMap ℚ (K_fld D) (a : ℚ))
  rw [primIdeal_mul_conj_eq_span hD h]
  congr 1
  simp

lemma invFrac_hnf {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (I : OMA.S_mo_245276.InvFracIdeal D) :
    ∃ (q : ℚ) (hq : 0 < q) (a : ℕ) (c : ℤ) (h : IsInvertiblePrim hD a c),
      I = OMA.S_mo_245276.principalFracIdealHom D (ratUnit q hq.ne') * primInvIdeal hD h := by
  rcases I.val.isFractional with ⟨r, hr, hIr⟩
  have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
  let n : ℕ := (quadNorm hD r).natAbs
  have hn_pos : 0 < n := Int.natAbs_pos.mpr fun h0 => hr0 ((quadNorm_eq_zero_iff hD r).mp h0)
  have hmem_int : ∀ z ∈ (I.val : FractionalIdeal (R_ord D)⁰ (K_fld D)),
      ∃ x : R_ord D, algebraMap (R_ord D) (K_fld D) x =
        algebraMap (R_ord D) (K_fld D) ((n : ℤ) : R_ord D) * z := by
    intro z hz
    rcases hIr z hz with ⟨w, hw⟩
    rcases Int.natAbs_eq (quadNorm hD r) with hpos | hneg
    · refine ⟨quadConj hD r * w, ?_⟩
      rw [map_mul, hw, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_comm (quadConj hD r),
        ← quadNorm_eq_mul_conj_R hD r, ← hpos]
    · refine ⟨-(quadConj hD r * w), ?_⟩
      rw [map_neg, map_mul, hw, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_comm (quadConj hD r),
        ← quadNorm_eq_mul_conj_R hD r]
      have hcast : ((n : ℤ) : R_ord D) = -((quadNorm hD r : ℤ) : R_ord D) := by
        have : (n : ℤ) = -quadNorm hD r := by omega
        rw [this, Int.cast_neg]
      rw [hcast, map_neg, neg_mul]
  let nI : FractionalIdeal (R_ord D)⁰ (K_fld D) :=
    FractionalIdeal.spanSingleton (R_ord D)⁰
      (algebraMap (R_ord D) (K_fld D) ((n : ℤ) : R_ord D)) * I.val
  have hnK0 : algebraMap (R_ord D) (K_fld D) ((n : ℤ) : R_ord D) ≠ 0 := by
    intro hz
    have : ((n : ℤ) : R_ord D) = 0 := IsFractionRing.injective _ _ (hz.trans (map_zero _).symm)
    have : ((n : ℤ) : ℝ) = 0 := by simpa using congrArg Subtype.val this
    have : (n : ℤ) = 0 := by exact_mod_cast this
    omega
  let J : Ideal (R_ord D) :=
    { carrier := {x : R_ord D | algebraMap (R_ord D) (K_fld D) x ∈ nI}
      add_mem' := fun {x y} hx hy => by
        change algebraMap (R_ord D) (K_fld D) (x + y) ∈ nI.val
        rw [map_add]; exact nI.val.add_mem hx hy
      zero_mem' := by
        change algebraMap (R_ord D) (K_fld D) 0 ∈ nI.val
        rw [map_zero]; exact nI.val.zero_mem
      smul_mem' := fun s {x} hx => by
        change algebraMap (R_ord D) (K_fld D) (s * x) ∈ nI.val
        rw [map_mul, ← Algebra.smul_def]; exact nI.val.smul_mem s hx }
  have hJ_eq : FractionalIdeal.coeIdeal (S := (R_ord D)⁰) (P := K_fld D) J = nI := by
    apply le_antisymm
    · intro z hz
      rw [FractionalIdeal.mem_coeIdeal] at hz
      rcases hz with ⟨x, hxJ, rfl⟩
      exact hxJ
    · intro z hz
      rw [FractionalIdeal.mem_coeIdeal]
      rcases (mem_spanSingleton_mul hnK0).mp hz with ⟨y, hyI, rfl⟩
      obtain ⟨x, hx⟩ := hmem_int y hyI
      refine ⟨x, ?_, hx⟩
      change algebraMap (R_ord D) (K_fld D) x ∈ nI
      rw [hx]
      exact hz
  have hJ_ne : ∃ x ∈ J, x ≠ 0 := by
    by_contra h0
    have h0' : ∀ x ∈ J, x = 0 := fun x hx => by
      by_contra hne; exact h0 ⟨x, hx, hne⟩
    have hJbot : J = ⊥ := by
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨fun hx => h0' x hx, fun h => h ▸ J.zero_mem⟩
    have hI0 : (I.val : FractionalIdeal (R_ord D)⁰ (K_fld D)) = 0 := by
      have h1 : FractionalIdeal.spanSingleton (R_ord D)⁰
          (algebraMap (R_ord D) (K_fld D) ((n : ℤ) : R_ord D)) * I.val = 0 := by
        change nI = 0
        rw [← hJ_eq, hJbot, FractionalIdeal.coeIdeal_bot]
      have hmul := congrArg (FractionalIdeal.spanSingleton (R_ord D)⁰
        (algebraMap (R_ord D) (K_fld D) ((n : ℤ) : R_ord D))⁻¹ * ·) h1
      rw [← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hnK0,
        FractionalIdeal.spanSingleton_one, one_mul, mul_zero] at hmul
      exact hmul
    have h10 : (1 : FractionalIdeal (R_ord D)⁰ (K_fld D)) = 0 := by
      rw [← I.val_inv, hI0, zero_mul]
    have hmem : (1 : K_fld D) ∈ (0 : FractionalIdeal (R_ord D)⁰ (K_fld D)) := by
      rw [← h10]
      exact FractionalIdeal.one_mem_one _
    rw [FractionalIdeal.mem_zero_iff] at hmem
    exact one_ne_zero hmem
  -- S₂ = ω-coordinates of J
  let S₂ : AddSubgroup ℤ :=
    { carrier := {y : ℤ | ∃ x ∈ J, (quadCoord hD x).2 = y}
      add_mem' := by
        rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
        exact ⟨x₁ + x₂, J.add_mem hx₁ hx₂, by rw [quadCoord_add hD]⟩
      zero_mem' := ⟨0, J.zero_mem, by rw [quadCoord_zero hD]⟩
      neg_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨-x, J.neg_mem hx, by rw [quadCoord_neg hD]⟩ }
  have hS₂_ne : ∃ y ∈ S₂, y ≠ 0 := by
    rcases hJ_ne with ⟨x, hxJ, hx0⟩
    by_cases h2 : (quadCoord hD x).2 = 0
    · have h1 : (quadCoord hD x).1 ≠ 0 := by
        intro h10
        apply hx0
        rw [← quadMk_quadCoord hD x, h10, h2]
        apply Subtype.ext; simp [quadMk]
      refine ⟨(quadCoord hD x).1, ⟨x * omegaR hD, J.mul_mem_right _ hxJ, ?_⟩, h1⟩
      rw [quadCoord_mul hD, omegaR, quadCoord_quadMk hD, h2]
      simp
    · exact ⟨(quadCoord hD x).2, ⟨x, hxJ, rfl⟩, h2⟩
  obtain ⟨g, hg_pos, hg_iff⟩ := int_addSubgroup_eq_zmultiples S₂ hS₂_ne
  obtain ⟨β₀, hβ₀J, hβ₀_snd⟩ := (hg_iff (g : ℤ)).mpr dvd_rfl
  have hg_dvd_fst : (g : ℤ) ∣ (quadCoord hD β₀).1 := by
    have hmem : (quadCoord hD (β₀ * omegaR hD)).2 ∈ S₂ := ⟨β₀ * omegaR hD, J.mul_mem_right _ hβ₀J, rfl⟩
    rw [quadCoord_mul hD, omegaR, quadCoord_quadMk hD, hβ₀_snd] at hmem
    dsimp only at hmem
    have h1 : (g : ℤ) ∣ (quadCoord hD β₀).1 * 1 + (g : ℤ) * 0 + (g : ℤ) * 1 * ((D % 2 : ℕ) : ℤ) :=
      (hg_iff _).mp hmem
    have h2 : (quadCoord hD β₀).1 =
        ((quadCoord hD β₀).1 * 1 + (g : ℤ) * 0 + (g : ℤ) * 1 * ((D % 2 : ℕ) : ℤ)) -
          (g : ℤ) * ((D % 2 : ℕ) : ℤ) := by ring
    rw [h2]
    exact dvd_sub h1 (dvd_mul_right _ _)
  rcases hg_dvd_fst with ⟨c₀, hc₀⟩
  -- S₁ = J ∩ ℤ
  let S₁ : AddSubgroup ℤ :=
    { carrier := {m : ℤ | (m : R_ord D) ∈ J}
      add_mem' := fun {x y} hx hy => by
        show ((x + y : ℤ) : R_ord D) ∈ J
        rw [Int.cast_add]; exact J.add_mem hx hy
      zero_mem' := by show ((0 : ℤ) : R_ord D) ∈ J; rw [Int.cast_zero]; exact J.zero_mem
      neg_mem' := fun {x} hx => by
        show ((-x : ℤ) : R_ord D) ∈ J
        rw [Int.cast_neg]; exact J.neg_mem hx }
  have hS₁_ne : ∃ m ∈ S₁, m ≠ 0 := by
    have hβ₀_ne : β₀ ≠ 0 := by
      intro h0
      have := congrArg (fun x => (quadCoord hD x).2) h0
      rw [hβ₀_snd, quadCoord_zero hD] at this
      dsimp only at this
      omega
    refine ⟨quadNorm hD β₀, ?_, fun h0 => hβ₀_ne ((quadNorm_eq_zero_iff hD β₀).mp h0)⟩
    show (quadNorm hD β₀ : R_ord D) ∈ J
    rw [quadNorm_eq_mul_conj_R hD β₀]
    exact J.mul_mem_right _ hβ₀J
  obtain ⟨m₀, hm₀_pos, hm₀_iff⟩ := int_addSubgroup_eq_zmultiples S₁ hS₁_ne
  have hg_dvd_m₀ : g ∣ m₀ := by
    have hm₀J : ((m₀ : ℤ) : R_ord D) ∈ J := (hm₀_iff (m₀ : ℤ)).mpr dvd_rfl
    have hmem : (quadCoord hD (((m₀ : ℤ) : R_ord D) * omegaR hD)).2 ∈ S₂ :=
      ⟨((m₀ : ℤ) : R_ord D) * omegaR hD, J.mul_mem_right _ hm₀J, rfl⟩
    rw [quadCoord_mul hD, quadCoord_intCast hD, omegaR, quadCoord_quadMk hD] at hmem
    dsimp only at hmem
    have h1 : (g : ℤ) ∣ (m₀ : ℤ) := by simpa using (hg_iff _).mp hmem
    exact Int.ofNat_dvd.mp h1
  rcases hg_dvd_m₀ with ⟨a, ha_eq⟩
  have ha_pos : 0 < a := by
    by_contra h0
    have : a = 0 := by omega
    rw [this, mul_zero] at ha_eq
    omega
  let c : ℤ := c₀ % (a : ℤ)
  have hc_nn : 0 ≤ c := Int.emod_nonneg c₀ (by omega)
  have hc_lt : c < (a : ℤ) := Int.emod_lt_of_pos c₀ (by omega)
  have hβ_mem : ((g : ℤ) : R_ord D) * quadMk hD c 1 ∈ J := by
    have hβ₀_eq : β₀ = ((g : ℤ) : R_ord D) * quadMk hD c₀ 1 := by
      apply Subtype.ext
      rw [quadCoord_spec hD β₀, hc₀, hβ₀_snd, Subring.coe_mul, Subring.coe_intCast]
      simp [quadMk]; ring
    have hdiff : ((g : ℤ) : R_ord D) * quadMk hD c 1 =
        β₀ - ((c₀ / (a : ℤ)) : R_ord D) * ((m₀ : ℤ) : R_ord D) := by
      apply Subtype.ext
      rw [hβ₀_eq, AddSubgroupClass.coe_sub]
      simp only [Subring.coe_mul, Subring.coe_intCast, quadMk]
      have hm₀R : (m₀ : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast ha_eq
      have hdiv : (a : ℤ) * (c₀ / (a : ℤ)) + c = c₀ := Int.mul_ediv_add_emod c₀ (a : ℤ)
      have hdivR : (a : ℝ) * ((c₀ / (a : ℤ) : ℤ) : ℝ) + (c : ℝ) = (c₀ : ℝ) := by exact_mod_cast hdiv
      push_cast
      linear_combination (g : ℝ) * hdivR + ((c₀ / (a : ℤ) : ℤ) : ℝ) * hm₀R
    rw [hdiff]
    exact J.sub_mem hβ₀J (J.mul_mem_left _ ((hm₀_iff (m₀ : ℤ)).mpr dvd_rfl))
  have ha_dvd_norm : (a : ℤ) ∣ quadNorm hD (quadMk hD c 1) := by
    have hNmem : ((g : ℤ) : R_ord D) * ((g : ℤ) : R_ord D) * (quadNorm hD (quadMk hD c 1) : R_ord D) ∈ J := by
      have : ((g : ℤ) : R_ord D) * ((g : ℤ) : R_ord D) * (quadNorm hD (quadMk hD c 1) : R_ord D) =
          (((g : ℤ) : R_ord D) * quadMk hD c 1) * (((g : ℤ) : R_ord D) * quadConj hD (quadMk hD c 1)) := by
        rw [quadNorm_eq_mul_conj_R hD]; ring
      rw [this]
      exact J.mul_mem_right _ hβ_mem
    have hS1 : ((g : ℤ) * (g : ℤ) * quadNorm hD (quadMk hD c 1) : ℤ) ∈ S₁ := by
      show (((g : ℤ) * (g : ℤ) * quadNorm hD (quadMk hD c 1) : ℤ) : R_ord D) ∈ J
      simpa only [Int.cast_mul] using hNmem
    have hdvd := (hm₀_iff _).mp hS1
    rw [ha_eq, Nat.cast_mul] at hdvd
    rcases hdvd with ⟨k, hk⟩
    have hg0 : (g : ℤ) ≠ 0 := by omega
    have hk' : (g : ℤ) * quadNorm hD (quadMk hD c 1) = (a : ℤ) * k :=
      mul_left_cancel₀ hg0 (by linarith)
    -- Wait: we only need g * a ∣ g * g * N, which gives a ∣ g * N? No! Need g * β * conj β ∈ J!
    -- Even better: β * conj β = N(β), so g * N(β) = (g * β) * conj β ∈ J!!
    have hNmem2 : (((g : ℤ) * quadNorm hD (quadMk hD c 1) : ℤ) : R_ord D) ∈ J := by
      have : (((g : ℤ) * quadNorm hD (quadMk hD c 1) : ℤ) : R_ord D) =
          (((g : ℤ) : R_ord D) * quadMk hD c 1) * quadConj hD (quadMk hD c 1) := by
        rw [Int.cast_mul, quadNorm_eq_mul_conj_R hD]; ring
      rw [this]
      exact J.mul_mem_right _ hβ_mem
    have hdvd2 := (hm₀_iff _).mp hNmem2
    rw [ha_eq, Nat.cast_mul] at hdvd2
    rcases hdvd2 with ⟨k2, hk2⟩
    exact ⟨k2, mul_left_cancel₀ hg0 (by linarith)⟩
  let P := primIdeal hD a c ha_dvd_norm
  have hJ_eq_gP : J = Ideal.span {((g : ℤ) : R_ord D)} * P := by
    apply le_antisymm
    · intro x hxJ
      have h2 : (g : ℤ) ∣ (quadCoord hD x).2 := (hg_iff _).mp ⟨x, hxJ, rfl⟩
      rcases h2 with ⟨y2, hy2⟩
      have hsub_mem : x - (y2 : R_ord D) * (((g : ℤ) : R_ord D) * quadMk hD c 1) ∈ J :=
        J.sub_mem hxJ (J.mul_mem_left _ hβ_mem)
      have hsub_int : x - (y2 : R_ord D) * (((g : ℤ) : R_ord D) * quadMk hD c 1) =
          (((quadCoord hD x).1 - c * (g : ℤ) * y2 : ℤ) : R_ord D) := by
        apply Subtype.ext
        rw [AddSubgroupClass.coe_sub, Subring.coe_mul, Subring.coe_mul, Subring.coe_intCast,
          Subring.coe_intCast, Subring.coe_intCast, quadCoord_spec hD x, hy2]
        simp only [quadMk]; push_cast; ring
      rw [hsub_int] at hsub_mem
      have hdvd_m₀ : (m₀ : ℤ) ∣ (quadCoord hD x).1 - c * (g : ℤ) * y2 := (hm₀_iff _).mp hsub_mem
      rcases hdvd_m₀ with ⟨k, hk⟩
      have hx_eq : x = ((g : ℤ) : R_ord D) *
          ((k : R_ord D) * ((a : ℤ) : R_ord D) + (y2 : R_ord D) * quadMk hD c 1) := by
        apply Subtype.ext
        rw [quadCoord_spec hD x, hy2]
        simp only [Subring.coe_mul, Subring.coe_add, Subring.coe_intCast, quadMk]
        have hm₀R : (m₀ : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast ha_eq
        have hkR : ((quadCoord hD x).1 : ℝ) - (c : ℝ) * (g : ℝ) * (y2 : ℝ) = (m₀ : ℝ) * (k : ℝ) := by
          exact_mod_cast hk
        push_cast
        linear_combination hkR + (k : ℝ) * hm₀R
      rw [hx_eq]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
        (P.add_mem (P.mul_mem_left _ (natCast_mem_primIdeal hD a c ha_dvd_norm))
          (P.mul_mem_left _ (beta_mem_primIdeal hD a c ha_dvd_norm)))
    · rw [Ideal.mul_le]
      intro r hr y hyP
      rw [Ideal.mem_span_singleton] at hr
      rcases hr with ⟨s, rfl⟩
      obtain ⟨k, hky⟩ := primIdeal_decomp hD a c ha_dvd_norm hyP
      have hgy : ((g : ℤ) : R_ord D) * y ∈ J := by
        rw [hky, mul_add]
        refine J.add_mem ?_ ?_
        · have : ((g : ℤ) : R_ord D) * ((k : R_ord D) * ((a : ℤ) : R_ord D)) =
              (k : R_ord D) * ((m₀ : ℤ) : R_ord D) := by
            rw [ha_eq, Nat.cast_mul, Int.cast_mul]; ring
          rw [this]
          exact J.mul_mem_left _ ((hm₀_iff (m₀ : ℤ)).mpr dvd_rfl)
        · have : ((g : ℤ) : R_ord D) * (((quadCoord hD y).2 : R_ord D) * quadMk hD c 1) =
              ((quadCoord hD y).2 : R_ord D) * (((g : ℤ) : R_ord D) * quadMk hD c 1) := by ring
          rw [this]
          exact J.mul_mem_left _ hβ_mem
      have : ((g : ℤ) : R_ord D) * s * y = s * (((g : ℤ) : R_ord D) * y) := by ring
      rw [this]
      exact J.mul_mem_left s hgy
  -- Show I = (g / n) * P
  let q : ℚ := (g : ℚ) / (n : ℚ)
  have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr hg_pos) (Nat.cast_pos.mpr hn_pos)
  have hI_eq_qP : (I.val : FractionalIdeal (R_ord D)⁰ (K_fld D)) =
      FractionalIdeal.spanSingleton (R_ord D)⁰ (algebraMap ℚ (K_fld D) q) *
        FractionalIdeal.coeIdeal P := by
    have h1 := hJ_eq
    rw [hJ_eq_gP, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] at h1
    have hn0 : algebraMap (R_ord D) (K_fld D) ((n : ℤ) : R_ord D) ≠ 0 := by
      intro hz
      have : ((n : ℤ) : R_ord D) = 0 := IsFractionRing.injective _ _ (hz.trans (map_zero _).symm)
      have : ((n : ℤ) : ℝ) = 0 := by simpa using congrArg Subtype.val this
      have : (n : ℤ) = 0 := by exact_mod_cast this
      omega
    have hmul := congrArg (FractionalIdeal.spanSingleton (R_ord D)⁰
      (algebraMap (R_ord D) (K_fld D) ((n : ℤ) : R_ord D))⁻¹ * ·) h1
    rw [← mul_assoc, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton,
      FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hn0,
      FractionalIdeal.spanSingleton_one, one_mul] at hmul
    rw [← hmul]
    congr 2
    simp [q, div_eq_inv_mul]
  -- Prove gcd(a, b, q₀) = 1 from invertibility of P
  have hP_unit : IsUnit (FractionalIdeal.coeIdeal (S := (R_ord D)⁰) (P := K_fld D) P) := by
    have h1 : (FractionalIdeal.coeIdeal (S := (R_ord D)⁰) (P := K_fld D) P) =
        FractionalIdeal.spanSingleton (R_ord D)⁰ (algebraMap ℚ (K_fld D) q)⁻¹ * I.val := by
      rw [hI_eq_qP, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton,
        inv_mul_cancel₀ (ratCast_K_ne_zero hq_pos.ne'), FractionalIdeal.spanSingleton_one, one_mul]
    rw [h1]
    exact (OMA.S_mo_245276.principalFracIdealHom D (ratUnit q hq_pos.ne')⁻¹).isUnit.mul I.isUnit
  have hgcd : Int.gcd (a : ℤ) (Int.gcd (2 * c + ((D % 2 : ℕ) : ℤ))
      (quadNorm hD (quadMk hD c 1) / (a : ℤ))) = 1 := by
    let b : ℤ := 2 * c + ((D % 2 : ℕ) : ℤ)
    let q₀ : ℤ := quadNorm hD (quadMk hD c 1) / (a : ℤ)
    let d : ℕ := Int.gcd (a : ℤ) (Int.gcd b q₀)
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have ha0 : (a : ℤ) = 0 := Int.gcd_eq_zero_iff.mp hd0 |>.1
      omega
    have hd_a : (d : ℤ) ∣ (a : ℤ) := Int.gcd_dvd_left _ _
    have hd_b : (d : ℤ) ∣ b := dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
    have hd_q₀ : (d : ℤ) ∣ q₀ := dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
    rcases hd_a with ⟨a', ha'⟩
    rcases hd_b with ⟨b', hb'⟩
    rcases hd_q₀ with ⟨q₀', hq₀'⟩
    have hq₀_mul : (a : ℤ) * q₀ = quadNorm hD (quadMk hD c 1) := Int.mul_ediv_cancel' ha_dvd_norm
    let γ : K_fld D :=
      algebraMap (R_ord D) (K_fld D) (quadMk hD c 1) /
        algebraMap (R_ord D) (K_fld D) ((d : ℤ) : R_ord D)
    have hdK0 : algebraMap (R_ord D) (K_fld D) ((d : ℤ) : R_ord D) ≠ 0 := by
      intro hz
      have : ((d : ℤ) : R_ord D) = 0 := IsFractionRing.injective _ _ (hz.trans (map_zero _).symm)
      have : ((d : ℤ) : ℝ) = 0 := by simpa using congrArg Subtype.val this
      have : (d : ℤ) = 0 := by exact_mod_cast this
      omega
    have hγ0 : γ ≠ 0 := by
      simp only [γ]
      refine div_ne_zero ?_ hdK0
      intro hz
      have h0 : quadMk hD c 1 = 0 := IsFractionRing.injective _ _ (hz.trans (map_zero _).symm)
      have := congrArg (fun x => (quadCoord hD x).2) h0
      rw [quadCoord_quadMk hD, quadCoord_zero hD] at this
      dsimp only at this
      omega
    have hγP : FractionalIdeal.spanSingleton (R_ord D)⁰ γ * FractionalIdeal.coeIdeal P ≤
        FractionalIdeal.coeIdeal P := by
      intro z hz
      rcases (mem_spanSingleton_mul hγ0).mp hz with ⟨w, hw, rfl⟩
      rw [FractionalIdeal.mem_coeIdeal] at hw ⊢
      rcases hw with ⟨x, hxP, rfl⟩
      obtain ⟨k, hkx⟩ := primIdeal_decomp hD a c ha_dvd_norm hxP
      let x₂ := (quadCoord hD x).2
      let y : R_ord D :=
        ((k * a' + x₂ * b' : ℤ) : R_ord D) * quadMk hD c 1 -
          ((x₂ * q₀' : ℤ) : R_ord D) * ((a : ℤ) : R_ord D)
      refine ⟨y, P.sub_mem (P.mul_mem_left _ (beta_mem_primIdeal hD a c ha_dvd_norm))
        (P.mul_mem_left _ (natCast_mem_primIdeal hD a c ha_dvd_norm)), ?_⟩
      change algebraMap (R_ord D) (K_fld D) y = γ * algebraMap (R_ord D) (K_fld D) x
      simp only [γ]
      rw [div_mul_eq_mul_div, eq_div_iff hdK0, ← map_mul, ← map_mul]
      congr 1
      have hsq := beta_sq_eq hD c
      have h1 : quadMk hD c 1 * quadMk hD c 1 =
          (b : R_ord D) * quadMk hD c 1 - ((a : ℤ) : R_ord D) * (q₀ : R_ord D) := by
        rw [hsq, ← hq₀_mul, Int.cast_mul]
      have ha'R : ((a : ℤ) : R_ord D) = ((d : ℤ) : R_ord D) * (a' : R_ord D) := by exact_mod_cast ha'
      have hb'R : (b : R_ord D) = ((d : ℤ) : R_ord D) * (b' : R_ord D) := by exact_mod_cast hb'
      have hq₀'R : (q₀ : R_ord D) = ((d : ℤ) : R_ord D) * (q₀' : R_ord D) := by exact_mod_cast hq₀'
      rw [hkx]
      simp only [y, x₂, Int.cast_add, Int.cast_mul]
      linear_combination (x₂ : R_ord D) * h1.symm + (k : R_ord D) * quadMk hD c 1 * ha'R.symm +
        (x₂ : R_ord D) * quadMk hD c 1 * hb'R.symm - (x₂ : R_ord D) * ((a : ℤ) : R_ord D) * hq₀'R.symm
    obtain ⟨uP, huP⟩ := hP_unit
    have hγ1 : FractionalIdeal.spanSingleton (R_ord D)⁰ γ ≤ 1 := by
      have hmul := mul_le_mul_right hγP uP.inv
      rw [mul_left_comm, ← huP, uP.inv_val, mul_one] at hmul
      exact hmul
    have hγ_mem : γ ∈ (1 : FractionalIdeal (R_ord D)⁰ (K_fld D)) :=
      hγ1 (FractionalIdeal.mem_spanSingleton_self _ γ)
    rw [FractionalIdeal.mem_one_iff] at hγ_mem
    rcases hγ_mem with ⟨r₀, hr₀⟩
    have hβ_eq : ((d : ℤ) : R_ord D) * r₀ = quadMk hD c 1 := by
      apply IsFractionRing.injective (R_ord D) (K_fld D)
      rw [map_mul, hr₀]
      simp only [γ]
      exact mul_div_cancel₀ _ hdK0
    have h2 := congrArg (fun x => (quadCoord hD x).2) hβ_eq
    rw [quadCoord_mul hD, quadCoord_intCast hD, quadCoord_quadMk hD] at h2
    dsimp only at h2
    have hd_dvd_1 : (d : ℤ) ∣ 1 := ⟨(quadCoord hD r₀).2, by linarith⟩
    have hd1 : (d : ℤ) = 1 := Int.eq_one_of_dvd_one (by omega) hd_dvd_1
    exact_mod_cast hd1
  have hprim : IsInvertiblePrim hD a c := ⟨ha_pos, hc_nn, hc_lt, ha_dvd_norm, hgcd⟩
  refine ⟨q, hq_pos, a, c, hprim, ?_⟩
  ext1
  exact hI_eq_qP

lemma invFrac_hnf_unique {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    {q₁ q₂ : ℚ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    {a₁ a₂ : ℕ} {c₁ c₂ : ℤ}
    (h₁ : IsInvertiblePrim hD a₁ c₁) (h₂ : IsInvertiblePrim hD a₂ c₂)
    (heq : OMA.S_mo_245276.principalFracIdealHom D (ratUnit q₁ hq₁.ne') * primInvIdeal hD h₁ =
           OMA.S_mo_245276.principalFracIdealHom D (ratUnit q₂ hq₂.ne') * primInvIdeal hD h₂) :
    q₁ = q₂ ∧ a₁ = a₂ ∧ c₁ = c₂ := by
  have hval : FractionalIdeal.spanSingleton (R_ord D)⁰ (algebraMap ℚ (K_fld D) q₁) *
        FractionalIdeal.coeIdeal (primIdeal hD a₁ c₁ h₁.2.2.2.1) =
      FractionalIdeal.spanSingleton (R_ord D)⁰ (algebraMap ℚ (K_fld D) q₂) *
        FractionalIdeal.coeIdeal (primIdeal hD a₂ c₂ h₂.2.2.2.1) :=
    congrArg Units.val heq
  -- Clear denominators using q₁ / q₂ = n₁ / n₂
  let r : ℚ := q₁ / q₂
  have hr_pos : 0 < r := div_pos hq₁ hq₂
  have hr_eq : FractionalIdeal.spanSingleton (R_ord D)⁰ (algebraMap ℚ (K_fld D) r) *
        FractionalIdeal.coeIdeal (primIdeal hD a₁ c₁ h₁.2.2.2.1) =
      FractionalIdeal.coeIdeal (primIdeal hD a₂ c₂ h₂.2.2.2.1) := by
    have hmul := congrArg (FractionalIdeal.spanSingleton (R_ord D)⁰
      (algebraMap ℚ (K_fld D) q₂)⁻¹ * ·) hval
    rw [← mul_assoc, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton,
      FractionalIdeal.spanSingleton_mul_spanSingleton,
      inv_mul_cancel₀ (ratCast_K_ne_zero hq₂.ne'), FractionalIdeal.spanSingleton_one, one_mul] at hmul
    rw [← hmul]
    congr 2
    simp [r, div_eq_inv_mul]
  -- r * β₁ ∈ P₂ implies (r.num : ℤ) / r.den is an integer!
  have hβ₁_mem : algebraMap ℚ (K_fld D) r * algebraMap (R_ord D) (K_fld D) (quadMk hD c₁ 1) ∈
      FractionalIdeal.coeIdeal (S := (R_ord D)⁰) (P := K_fld D) (primIdeal hD a₂ c₂ h₂.2.2.2.1) := by
    rw [← hr_eq]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
      (FractionalIdeal.mem_coeIdeal_of_mem (R_ord D)⁰ (beta_mem_primIdeal hD a₁ c₁ h₁.2.2.2.1))
  rw [FractionalIdeal.mem_coeIdeal] at hβ₁_mem
  rcases hβ₁_mem with ⟨y, _, hy⟩
  have hr_int : ∃ k : ℤ, r = (k : ℚ) := by
    refine ⟨(quadCoord hD y).2, ?_⟩
    have hyR := congrArg emb hy
    rw [emb_algebraMap, map_mul, emb_algebraMap] at hyR
    have hrR : emb (algebraMap ℚ (K_fld D) r) = (r : ℝ) := by
      change emb (r : K_fld D) = (r : ℝ); simp
    rw [hrR] at hyR
    have hnum : (r.den : ℝ) * (y : ℝ) = (r.num : ℝ) * (quadMk hD c₁ 1 : ℝ) := by
      have hden0 : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hmulR : (r : ℝ) * (r.den : ℝ) = (r.num : ℝ) := by
        exact_mod_cast Rat.mul_den_eq_num r
      linear_combination (r.den : ℝ) * hyR + (quadMk hD c₁ 1 : ℝ) * hmulR
    have huniq := quad_linear_unique hD (a := (r.den : ℤ) * (quadCoord hD y).1)
      (b := (r.den : ℤ) * (quadCoord hD y).2) (a' := r.num * c₁) (b' := r.num) (by
        have hy_sp := quadCoord_spec hD y
        have hβ_sp : (quadMk hD c₁ 1 : ℝ) = (c₁ : ℝ) + (1 : ℝ) * omega D := by simp [quadMk]
        push_cast
        linear_combination hnum - (r.den : ℝ) * hy_sp + (r.num : ℝ) * hβ_sp)
    have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have h2 : (r.den : ℚ) * ((quadCoord hD y).2 : ℚ) = (r.num : ℚ) := by exact_mod_cast huniq.2
    rw [← Rat.num_div_den r, div_eq_iff hden0]
    linarith
  -- Similarly r⁻¹ is an integer!
  have hβ₂_mem : algebraMap ℚ (K_fld D) r⁻¹ * algebraMap (R_ord D) (K_fld D) (quadMk hD c₂ 1) ∈
      FractionalIdeal.coeIdeal (S := (R_ord D)⁰) (P := K_fld D) (primIdeal hD a₁ c₁ h₁.2.2.2.1) := by
    have hr_inv : FractionalIdeal.spanSingleton (R_ord D)⁰ (algebraMap ℚ (K_fld D) r⁻¹) *
        FractionalIdeal.coeIdeal (primIdeal hD a₂ c₂ h₂.2.2.2.1) =
        FractionalIdeal.coeIdeal (primIdeal hD a₁ c₁ h₁.2.2.2.1) := by
      rw [← hr_eq, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, ← map_mul,
        inv_mul_cancel₀ hr_pos.ne', map_one, FractionalIdeal.spanSingleton_one, one_mul]
    rw [← hr_inv]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
      (FractionalIdeal.mem_coeIdeal_of_mem (R_ord D)⁰ (beta_mem_primIdeal hD a₂ c₂ h₂.2.2.2.1))
  rw [FractionalIdeal.mem_coeIdeal] at hβ₂_mem
  rcases hβ₂_mem with ⟨z, _, hz⟩
  have hrinv_int : ∃ l : ℤ, r⁻¹ = (l : ℚ) := by
    refine ⟨(quadCoord hD z).2, ?_⟩
    have hzR := congrArg emb hz
    rw [emb_algebraMap, map_mul, emb_algebraMap] at hzR
    have hrR : emb (algebraMap ℚ (K_fld D) r⁻¹) = ((r⁻¹ : ℚ) : ℝ) := by
      change emb ((r⁻¹ : ℚ) : K_fld D) = ((r⁻¹ : ℚ) : ℝ); simp
    rw [hrR] at hzR
    have hnum : ((r⁻¹).den : ℝ) * (z : ℝ) = ((r⁻¹).num : ℝ) * (quadMk hD c₂ 1 : ℝ) := by
      have hmulR : ((r⁻¹ : ℚ) : ℝ) * ((r⁻¹).den : ℝ) = ((r⁻¹).num : ℝ) := by
        exact_mod_cast Rat.mul_den_eq_num r⁻¹
      linear_combination ((r⁻¹).den : ℝ) * hzR + (quadMk hD c₂ 1 : ℝ) * hmulR
    have huniq := quad_linear_unique hD (a := ((r⁻¹).den : ℤ) * (quadCoord hD z).1)
      (b := ((r⁻¹).den : ℤ) * (quadCoord hD z).2) (a' := (r⁻¹).num * c₂) (b' := (r⁻¹).num) (by
        have hz_sp := quadCoord_spec hD z
        have hβ_sp : (quadMk hD c₂ 1 : ℝ) = (c₂ : ℝ) + (1 : ℝ) * omega D := by simp [quadMk]
        push_cast
        linear_combination hnum - ((r⁻¹).den : ℝ) * hz_sp + ((r⁻¹).num : ℝ) * hβ_sp)
    have hden0 : ((r⁻¹).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r⁻¹).den_nz
    have h2 : ((r⁻¹).den : ℚ) * ((quadCoord hD z).2 : ℚ) = ((r⁻¹).num : ℚ) := by
      exact_mod_cast huniq.2
    rw [← Rat.num_div_den r⁻¹, div_eq_iff hden0]
    linarith
  rcases hr_int with ⟨k, hk⟩
  rcases hrinv_int with ⟨l, hl⟩
  have hkl : k * l = 1 := by
    have : ((k * l : ℤ) : ℚ) = 1 := by
      push_cast
      rw [← hk, ← hl, mul_inv_cancel₀ hr_pos.ne']
    exact_mod_cast this
  have hk1 : k = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hkl with h | h
    · exact h
    · exfalso; rw [hk, h] at hr_pos; norm_num at hr_pos
  have hr1 : r = 1 := by rw [hk, hk1]; norm_num
  have hq_eq : q₁ = q₂ := (div_eq_one_iff_eq hq₂.ne').mp hr1
  have hP_eq : primIdeal hD a₁ c₁ h₁.2.2.2.1 = primIdeal hD a₂ c₂ h₂.2.2.2.1 := by
    rw [hr1, map_one, FractionalIdeal.spanSingleton_one, one_mul] at hr_eq
    exact FractionalIdeal.coeIdeal_injective hr_eq
  have ha_eq : a₁ = a₂ := by
    have h12 : (a₂ : ℤ) ∣ (a₁ : ℤ) := by
      have hm : ((a₁ : ℤ) : R_ord D) ∈ primIdeal hD a₂ c₂ h₂.2.2.2.1 := by
        rw [← hP_eq]; exact natCast_mem_primIdeal hD a₁ c₁ h₁.2.2.2.1
      rw [mem_primIdeal_iff, quadCoord_intCast hD] at hm
      simpa using hm
    have h21 : (a₁ : ℤ) ∣ (a₂ : ℤ) := by
      have hm : ((a₂ : ℤ) : R_ord D) ∈ primIdeal hD a₁ c₁ h₁.2.2.2.1 := by
        rw [hP_eq]; exact natCast_mem_primIdeal hD a₂ c₂ h₂.2.2.2.1
      rw [mem_primIdeal_iff, quadCoord_intCast hD] at hm
      simpa using hm
    exact Nat.dvd_antisymm (Int.ofNat_dvd.mp h21) (Int.ofNat_dvd.mp h12)
  have hc_eq : c₁ = c₂ := by
    have hm : quadMk hD c₁ 1 ∈ primIdeal hD a₂ c₂ h₂.2.2.2.1 := by
      rw [← hP_eq]; exact beta_mem_primIdeal hD a₁ c₁ h₁.2.2.2.1
    rw [mem_primIdeal_iff, quadCoord_quadMk hD] at hm
    dsimp only at hm
    rw [mul_one, ← ha_eq] at hm
    rcases hm with ⟨k, hk⟩
    have hc1_nn := h₁.2.1
    have hc1_lt := h₁.2.2.1
    have hc2_nn := h₂.2.1
    have hc2_lt : c₂ < (a₁ : ℤ) := ha_eq ▸ h₂.2.2.1
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    linarith
  exact ⟨hq_eq, ha_eq, hc_eq⟩

lemma invFrac_mul_conj_rat {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (I : OMA.S_mo_245276.InvFracIdeal D) :
    ∃ (q : ℚ) (hq : 0 < q),
      I * conjInv hD I = OMA.S_mo_245276.principalFracIdealHom D (ratUnit q hq.ne') := by
  obtain ⟨q₀, hq₀, a, c, h, rfl⟩ := invFrac_hnf hD I
  have hq_pos : 0 < q₀ ^ 2 * (a : ℚ) := mul_pos (sq_pos_of_pos hq₀) (Nat.cast_pos.mpr h.1)
  refine ⟨q₀ ^ 2 * (a : ℚ), hq_pos, ?_⟩
  have hconj_q : conjInv hD (OMA.S_mo_245276.principalFracIdealHom D (ratUnit q₀ hq₀.ne')) =
      OMA.S_mo_245276.principalFracIdealHom D (ratUnit q₀ hq₀.ne') := by
    rw [conjInv_principal hD]
    congr 1
    ext1
    change conjK hD (q₀ : K_fld D) = (q₀ : K_fld D)
    simp
  rw [map_mul, hconj_q, mul_mul_mul_comm, primInvIdeal_mul_conj hD h, ← map_mul, ← map_mul]
  congr 1
  ext1
  simp only [Units.val_mul, ratUnit, Units.val_mk0, ← map_mul]
  congr 1
  ring

lemma primInvIdeal_amb_iff {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    {a : ℕ} {c : ℤ} (h : IsInvertiblePrim hD a c) :
    conjInv hD (primInvIdeal hD h) = primInvIdeal hD h ↔
      (a : ℤ) ∣ (2 * c + ((D % 2 : ℕ) : ℤ)) := by
  let P := primIdeal hD a c h.2.2.2.1
  constructor
  · intro hamb
    have hval : conjFrac hD (FractionalIdeal.coeIdeal P) = FractionalIdeal.coeIdeal P :=
      congrArg Units.val hamb
    have hmem : algebraMap (R_ord D) (K_fld D) (quadConj hD (quadMk hD c 1)) ∈
        FractionalIdeal.coeIdeal (S := (R_ord D)⁰) (P := K_fld D) P := by
      rw [← hval, mem_conjFrac hD, conjK_algebraMap hD, quadConj_invol hD]
      exact FractionalIdeal.mem_coeIdeal_of_mem (R_ord D)⁰ (beta_mem_primIdeal hD a c h.2.2.2.1)
    rw [FractionalIdeal.mem_coeIdeal] at hmem
    rcases hmem with ⟨y, hyP, hy⟩
    have hyeq : y = quadConj hD (quadMk hD c 1) := IsFractionRing.injective _ _ hy
    rw [hyeq, mem_primIdeal_iff] at hyP
    have hcoord : quadCoord hD (quadConj hD (quadMk hD c 1)) =
        (c + ((D % 2 : ℕ) : ℤ), -1) := by
      simp [quadConj, quadCoord_quadMk hD]
    rw [hcoord] at hyP
    dsimp only at hyP
    have : c + ((D % 2 : ℕ) : ℤ) - c * -1 = 2 * c + ((D % 2 : ℕ) : ℤ) := by ring
    rwa [this] at hyP
  · intro hdvd
    ext1
    change conjFrac hD (FractionalIdeal.coeIdeal P) = FractionalIdeal.coeIdeal P
    have hle : conjFrac hD (FractionalIdeal.coeIdeal P) ≤ FractionalIdeal.coeIdeal P := by
      intro z hz
      have hz' : conjK hD z ∈ FractionalIdeal.coeIdeal (S := (R_ord D)⁰) (P := K_fld D) P := hz
      rw [FractionalIdeal.mem_coeIdeal] at hz' ⊢
      rcases hz' with ⟨x, hxP, hx_eq⟩
      refine ⟨quadConj hD x, ?_, ?_⟩
      · rw [mem_primIdeal_iff] at hxP ⊢
        have hcoord : quadCoord hD (quadConj hD x) =
            ((quadCoord hD x).1 + ((D % 2 : ℕ) : ℤ) * (quadCoord hD x).2, -(quadCoord hD x).2) := by
          simp [quadConj, quadCoord_quadMk hD]
        rw [hcoord]
        dsimp only
        have : (quadCoord hD x).1 + ((D % 2 : ℕ) : ℤ) * (quadCoord hD x).2 - c * -(quadCoord hD x).2 =
            ((quadCoord hD x).1 - c * (quadCoord hD x).2) +
              (quadCoord hD x).2 * (2 * c + ((D % 2 : ℕ) : ℤ)) := by ring
        rw [this]
        exact dvd_add hxP (dvd_mul_of_dvd_right hdvd _)
      · have := congrArg (conjK hD) hx_eq
        rw [conjK_algebraMap hD, conjK_invol hD] at this
        exact this
    apply le_antisymm hle
    have h2 : conjFracFun hD (conjFracFun hD (FractionalIdeal.coeIdeal P)) ≤
        conjFracFun hD (FractionalIdeal.coeIdeal P) := conjFracFun_mono hD hle
    rw [conjFracFun_invol hD] at h2
    exact h2

/-! ### Section 4: Counting primitive ambiguous invertible ideals (`2 ^ mu`) -/

def genusMu (D : ℕ) : ℕ :=
  let r := (D.primeFactors.filter (· ≠ 2)).card
  if D % 4 = 1 ∨ D % 16 = 4 then r
  else if D % 32 = 0 then r + 2
  else r + 1

def genusHasNeg (D : ℕ) : Prop :=
  (∃ p ∈ D.primeFactors, p % 4 = 3) ∨
  D % 16 = 12 ∨ D % 32 = 16 ∨ D % 32 = 24 ∨ D % 32 = 0

def UnitaryDiv (n : ℕ) := {d : ℕ // d ∣ n ∧ Nat.Coprime d (n / d)}

lemma card_unitary_divisors (n : ℕ) (hn : 0 < n) :
    Nat.card (UnitaryDiv n) = 2 ^ n.primeFactors.card := by
  let e : {S : Finset ℕ // S ⊆ n.primeFactors} ≃ UnitaryDiv n :=
    { toFun := fun S =>
        let d := ∏ p ∈ S.1, p ^ (n.factorization p)
        let d' := ∏ p ∈ n.primeFactors \ S.1, p ^ (n.factorization p)
        have hprod : d * d' = n := by
          have h1 : d' * d = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
            Finset.prod_sdiff S.2
          have h2 : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
            rw [← Nat.support_factorization, ← Finsupp.prod]
            exact Nat.prod_factorization_pow_eq_self hn.ne'
          linarith [mul_comm d d', h1, h2]
        have hd_pos : 0 < d := Finset.prod_pos fun p hp =>
          pow_pos (Nat.prime_of_mem_primeFactors (S.2 hp)).pos _
        have hdiv : n / d = d' := by
          rw [← hprod, Nat.mul_div_cancel_left _ hd_pos]
        have hcop : Nat.Coprime d d' := by
          rw [Nat.coprime_prod_left_iff]
          intro p hp
          rw [Nat.coprime_prod_right_iff]
          intro q hq
          have hp_pr := Nat.prime_of_mem_primeFactors (S.2 hp)
          have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
          have hne : p ≠ q := fun heq => (Finset.mem_sdiff.mp hq).2 (heq ▸ hp)
          exact ((hp_pr.coprime_iff_not_dvd).mpr fun hdvd =>
            hne ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hdvd)).pow _ _
        ⟨d, ⟨d', hprod.symm⟩, hdiv ▸ hcop⟩
      invFun := fun d => ⟨d.1.primeFactors, Nat.primeFactors_mono d.2.1 hn.ne'⟩
      left_inv := fun S => by
        apply Subtype.ext
        ext p
        simp only [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hp, hdvd, _⟩
          obtain ⟨q, hqS, hqp⟩ := hp.prime.exists_mem_finset_dvd hdvd
          have hq_pr := Nat.prime_of_mem_primeFactors (S.2 hqS)
          have hqp' : p ∣ q := hp.prime.dvd_of_dvd_pow hqp
          have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hqp'
          exact heq ▸ hqS
        · intro hpS
          have hp_mem := S.2 hpS
          have hp_pr := Nat.prime_of_mem_primeFactors hp_mem
          have hne0 : (∏ q ∈ S.1, q ^ n.factorization q) ≠ 0 := (Finset.prod_pos fun q hq =>
            pow_pos (Nat.prime_of_mem_primeFactors (S.2 hq)).pos _).ne'
          refine ⟨hp_pr, ?_, hne0⟩
          have he_pos : 1 ≤ n.factorization p := by
            rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp_mem
            omega
          exact dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hpS)
      right_inv := fun d => by
        apply Subtype.ext
        dsimp only
        have hd0 : d.1 ≠ 0 := fun h0 => hn.ne' (eq_zero_of_zero_dvd (h0 ▸ d.2.1))
        have hmul : d.1 * (n / d.1) = n := Nat.mul_div_cancel' d.2.1
        have hnd0 : n / d.1 ≠ 0 := fun h0 => hn.ne' (by rw [← hmul, h0, mul_zero])
        have hcongr : ∏ p ∈ d.1.primeFactors, p ^ (n.factorization p) =
            ∏ p ∈ d.1.primeFactors, p ^ (d.1.factorization p) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hp_dvd_d := Nat.dvd_of_mem_primeFactors hp
          have hp_ndvd : ¬ (p ∣ n / d.1) := fun h => by
            have := d.2.2.gcd_eq_one
            have hp1 : p ∣ 1 := this ▸ Nat.dvd_gcd hp_dvd_d h
            exact hp_pr.not_dvd_one hp1
          have hfac : n.factorization p = d.1.factorization p := by
            have hm := Nat.factorization_mul hd0 hnd0
            rw [hmul] at hm
            have h2 := congrArg (fun f : ℕ →₀ ℕ => f p) hm
            simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hp_ndvd, add_zero] at h2
            exact h2
          rw [hfac]
        rw [hcongr, ← Nat.support_factorization, ← Finsupp.prod]
        exact Nat.prod_factorization_pow_eq_self hd0 }
  rw [← Nat.card_congr e]
  have he2 : {S : Finset ℕ // S ⊆ n.primeFactors} ≃ n.primeFactors.powerset :=
    { toFun := fun S => ⟨S.1, Finset.mem_powerset.mpr S.2⟩
      invFun := fun S => ⟨S.1, Finset.mem_powerset.mp S.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr he2, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset]

lemma int_gcd_of_dvd {a b q : ℤ} (h : a ∣ b) :
    Int.gcd a (Int.gcd b q) = Int.gcd a q := by
  apply Nat.dvd_antisymm
  · exact Int.dvd_gcd (Int.gcd_dvd_left _ _)
      (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right b q))
  · exact Int.dvd_gcd (Int.gcd_dvd_left _ _)
      (Int.ofNat_dvd.mpr (Int.dvd_gcd (dvd_trans (Int.gcd_dvd_left a q) h)
        (Int.gcd_dvd_right a q)))

lemma card_of_isEmpty (α : Type*) [IsEmpty α] : Nat.card α = 0 := by
  have : Fintype α := Fintype.ofIsEmpty
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_eq_zero

def AmbPair {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :=
  {p : ℕ × ℤ // IsInvertiblePrim hD p.1 p.2 ∧ (p.1 : ℤ) ∣ (2 * p.2 + ((D % 2 : ℕ) : ℤ))}

def AmbZero {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :=
  {p : AmbPair hD // 2 * p.1.2 + ((D % 2 : ℕ) : ℤ) = 0}

def AmbDiag {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :=
  {p : AmbPair hD // 2 * p.1.2 + ((D % 2 : ℕ) : ℤ) = (p.1.1 : ℤ)}

lemma primeFactors_div_four_odd {D : ℕ} (hD4 : D % 4 = 0) (hodd : (D / 4) % 2 = 1) :
    (D / 4).primeFactors = D.primeFactors.filter (· ≠ 2) := by
  have hm0 : D / 4 ≠ 0 := by omega
  have hD0 : D ≠ 0 := by omega
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hpd, _⟩
    have hp2 : p ≠ 2 := by rintro rfl; omega
    exact ⟨⟨hp, dvd_trans hpd ⟨4, by omega⟩, hD0⟩, hp2⟩
  · rintro ⟨⟨hp, hpd, _⟩, hp2⟩
    refine ⟨hp, ?_, hm0⟩
    have hcop : Nat.Coprime p 4 :=
      ((hp.coprime_iff_not_dvd).mpr fun h =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).pow_right 2
    exact hcop.dvd_of_dvd_mul_left (show p ∣ 4 * (D / 4) by rw [show 4 * (D / 4) = D by omega]; exact hpd)

lemma primeFactors_div_four_even {D : ℕ} (hD8 : D % 8 = 0) (hpos : 0 < D) :
    (D / 4).primeFactors = insert 2 (D.primeFactors.filter (· ≠ 2)) := by
  have hm0 : D / 4 ≠ 0 := by omega
  have hD0 : D ≠ 0 := by omega
  ext p
  simp only [Finset.mem_insert, Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hpd, _⟩
    by_cases hp2 : p = 2
    · left; exact hp2
    · right; exact ⟨⟨hp, dvd_trans hpd ⟨4, by omega⟩, hD0⟩, hp2⟩
  · rintro (rfl | ⟨⟨hp, hpd, _⟩, hp2⟩)
    · exact ⟨Nat.prime_two, ⟨D / 8, by omega⟩, hm0⟩
    · refine ⟨hp, ?_, hm0⟩
      have hcop : Nat.Coprime p 4 :=
        ((hp.coprime_iff_not_dvd).mpr fun h =>
          hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).pow_right 2
      exact hcop.dvd_of_dvd_mul_left (show p ∣ 4 * (D / 4) by rw [show 4 * (D / 4) = D by omega]; exact hpd)

lemma four_mul_quadNorm_mk {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (c : ℤ) :
    4 * quadNorm hD (quadMk hD c 1) = (2 * c + ((D % 2 : ℕ) : ℤ)) ^ 2 - (D : ℤ) := by
  have := four_mul_quadNorm hD (quadMk hD c 1)
  rw [quadCoord_quadMk hD] at this
  simpa using this

def ambPair_equiv_sum {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    AmbPair hD ≃ AmbZero hD ⊕ AmbDiag hD where
  toFun p :=
    if h0 : 2 * p.1.2 + ((D % 2 : ℕ) : ℤ) = 0 then Sum.inl ⟨p, h0⟩
    else Sum.inr ⟨p, by
      rcases p.2.2 with ⟨k, hk⟩
      have ha : (0 : ℤ) < (p.1.1 : ℤ) := Int.natCast_pos.mpr p.2.1.1
      have hc0 := p.2.1.2.1
      have hca := p.2.1.2.2.1
      have ht : ((D % 2 : ℕ) : ℤ) ≤ 1 := by omega
      have hge0 : (0 : ℤ) ≤ (p.1.1 : ℤ) * k := by linarith
      have hlt2 : (p.1.1 : ℤ) * k < (p.1.1 : ℤ) * 2 := by linarith
      have hk0 : 0 ≤ k := nonneg_of_mul_nonneg_right hge0 ha
      have hk2 : k < 2 := lt_of_mul_lt_mul_left hlt2 ha.le
      have hk_ne0 : k ≠ 0 := fun h => h0 (by rw [hk, h, mul_zero])
      have hk1 : k = 1 := by omega
      rw [hk, hk1, mul_one]⟩
  invFun s := s.elim Subtype.val Subtype.val
  left_inv p := by
    dsimp only
    split_ifs <;> rfl
  right_inv s := by
    rcases s with ⟨p, hp⟩ | ⟨p, hp⟩
    · dsimp only
      split_ifs with h0
      · rfl
      · exact absurd hp h0
    · have ha : (0 : ℤ) < (p.1.1 : ℤ) := Int.natCast_pos.mpr p.2.1.1
      have hne : 2 * p.1.2 + ((D % 2 : ℕ) : ℤ) ≠ 0 := by omega
      dsimp only
      split_ifs with h0
      · exact absurd h0 hne
      · rfl

lemma card_ambZero_even {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (hD4 : D % 4 = 0) :
    Nat.card (AmbZero hD) = 2 ^ (D / 4).primeFactors.card := by
  let m : ℕ := D / 4
  have hm_pos : 0 < m := by have := isQuadDisc_ge_five hD; omega
  have hD2 : D % 2 = 0 := by omega
  let eB0 : AmbZero hD ≃ UnitaryDiv m :=
    { toFun := fun ⟨⟨⟨a, c⟩, ⟨hinv, hdvd⟩⟩, hb0⟩ =>
        ⟨a, by
          dsimp only at hb0
          have hc0 : c = 0 := by omega
          have hN : quadNorm hD (quadMk hD c 1) = -(m : ℤ) := by
            have := four_mul_quadNorm_mk hD c; rw [hb0] at this; omega
          have ham : a ∣ m := by
            have := hinv.2.2.2.1; rw [hN] at this
            exact Int.ofNat_dvd.mp (dvd_neg.mp this)
          have hcop : Nat.Coprime a (m / a) := by
            have hg := hinv.2.2.2.2
            rw [int_gcd_of_dvd hdvd, hN] at hg
            have hq : (-(m : ℤ)) / (a : ℤ) = -((m / a : ℕ) : ℤ) := by
              rcases ham with ⟨k, hk⟩
              have hdiv : m / a = k := by rw [hk, Nat.mul_div_cancel_left _ hinv.1]
              rw [hdiv, hk, Nat.cast_mul, show -((a : ℤ) * (k : ℤ)) = (a : ℤ) * (-k) by ring,
                Int.mul_ediv_cancel_left _ (by have := hinv.1; omega)]
            rw [hq, Int.gcd_neg] at hg
            exact hg
          exact ⟨ham, hcop⟩⟩
      invFun := fun ⟨a, ham, hcop⟩ =>
        ⟨⟨⟨a, 0⟩, by
          have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ham hm_pos
          have hN : quadNorm hD (quadMk hD 0 1) = -(m : ℤ) := by
            have := four_mul_quadNorm_mk hD 0; rw [hD2] at this; omega
          have hdvdN : (a : ℤ) ∣ quadNorm hD (quadMk hD 0 1) := by
            rw [hN]; exact dvd_neg.mpr (Int.ofNat_dvd.mpr ham)
          have hq : quadNorm hD (quadMk hD 0 1) / (a : ℤ) = -((m / a : ℕ) : ℤ) := by
            rw [hN]
            rcases ham with ⟨k, hk⟩
            have hdiv : m / a = k := by rw [hk, Nat.mul_div_cancel_left _ ha_pos]
            rw [hdiv, hk, Nat.cast_mul, show -((a : ℤ) * (k : ℤ)) = (a : ℤ) * (-k) by ring,
              Int.mul_ediv_cancel_left _ (by omega)]
          have hg : Int.gcd (a : ℤ) (Int.gcd (2 * (0 : ℤ) + ((D % 2 : ℕ) : ℤ))
              (quadNorm hD (quadMk hD 0 1) / (a : ℤ))) = 1 := by
            rw [hD2, hq, int_gcd_of_dvd (by simp), Int.gcd_neg]
            exact hcop
          have h0eq : 2 * (0 : ℤ) + ((D % 2 : ℕ) : ℤ) = 0 := by omega
          exact ⟨⟨ha_pos, le_rfl, by omega, hdvdN, hg⟩, by rw [h0eq]; exact dvd_zero _⟩⟩,
          by change 2 * (0 : ℤ) + ((D % 2 : ℕ) : ℤ) = 0; omega⟩
      left_inv := fun ⟨⟨⟨a, c⟩, ⟨hinv, hdvd⟩⟩, hb0⟩ => by
        dsimp only at hb0
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · rfl
        · dsimp only; omega
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [Nat.card_congr eB0, card_unitary_divisors m hm_pos]

lemma ambDiag_even_props {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (hD4 : D % 4 = 0)
    (p : AmbDiag hD) :
    let m := D / 4
    let k := p.1.1.2.natAbs
    p.1.1.1 = 2 * k ∧ p.1.1.2 = (k : ℤ) ∧ 0 < k ∧ k ∣ m ∧
      (2 : ℤ) ∣ ((k : ℤ) - ((m / k : ℕ) : ℤ)) ∧
      (((k : ℤ) - ((m / k : ℕ) : ℤ)) / 2) % 2 ≠ 0 ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ (q ∣ k ∧ q ∣ (m / k))) := by
  rcases p with ⟨⟨⟨a, c⟩, ⟨hinv, hdvd⟩⟩, hba⟩
  dsimp only at hba ⊢
  let m := D / 4
  let k := c.natAbs
  have hD2 : D % 2 = 0 := by omega
  have ha_eq : a = 2 * k := by have := hinv.2.1; omega
  have hc_eq : c = (k : ℤ) := (Int.natAbs_of_nonneg hinv.2.1).symm
  have hk_pos : 0 < k := by have := hinv.1; omega
  have hN : quadNorm hD (quadMk hD c 1) = (k : ℤ) ^ 2 - (m : ℤ) := by
    have h4 := four_mul_quadNorm_mk hD c
    rw [hba] at h4
    have ha2 : (a : ℤ) = 2 * (k : ℤ) := by omega
    rw [ha2] at h4
    have hDm : (D : ℤ) = 4 * (m : ℤ) := by omega
    linarith
  have h2k_dvd : (2 * (k : ℤ)) ∣ ((k : ℤ) ^ 2 - (m : ℤ)) := by
    have := hinv.2.2.2.1; rw [hN] at this
    rwa [show (a : ℤ) = 2 * (k : ℤ) by omega] at this
  have hk_dvd_m : k ∣ m := by
    have h1 : (k : ℤ) ∣ ((k : ℤ) ^ 2 - (m : ℤ)) := dvd_trans (dvd_mul_left _ 2) h2k_dvd
    have h2 : (k : ℤ) ∣ (m : ℤ) := by
      have : (m : ℤ) = (k : ℤ) ^ 2 - ((k : ℤ) ^ 2 - (m : ℤ)) := by ring
      rw [this]; exact dvd_sub (dvd_pow_self _ (by norm_num)) h1
    exact Int.ofNat_dvd.mp h2
  have hm_eq : (m : ℤ) = (k : ℤ) * ((m / k : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hk_dvd_m).symm
  have hdiff_eq : (k : ℤ) ^ 2 - (m : ℤ) = (k : ℤ) * ((k : ℤ) - ((m / k : ℕ) : ℤ)) := by
    rw [hm_eq]; ring
  have h2_dvd : (2 : ℤ) ∣ ((k : ℤ) - ((m / k : ℕ) : ℤ)) := by
    rcases h2k_dvd with ⟨t, ht⟩
    rw [hdiff_eq] at ht
    refine ⟨t, mul_left_cancel₀ (show (k : ℤ) ≠ 0 by omega) (by linarith)⟩
  have hq_eq : quadNorm hD (quadMk hD c 1) / (a : ℤ) = ((k : ℤ) - ((m / k : ℕ) : ℤ)) / 2 := by
    rw [hN, hdiff_eq, show (a : ℤ) = (k : ℤ) * 2 by omega]
    exact Int.mul_ediv_mul_of_pos _ _ (by omega)
  have hg : Int.gcd (2 * (k : ℤ)) (((k : ℤ) - ((m / k : ℕ) : ℤ)) / 2) = 1 := by
    have := hinv.2.2.2.2
    rw [int_gcd_of_dvd hdvd, hq_eq, show (a : ℤ) = 2 * (k : ℤ) by omega] at this
    exact this
  have hq_odd : (((k : ℤ) - ((m / k : ℕ) : ℤ)) / 2) % 2 ≠ 0 := by
    intro h0
    have h2q : (2 : ℤ) ∣ (((k : ℤ) - ((m / k : ℕ) : ℤ)) / 2) := Int.dvd_of_emod_eq_zero h0
    have h2g : 2 ∣ Int.gcd (2 * (k : ℤ)) (((k : ℤ) - ((m / k : ℕ) : ℤ)) / 2) :=
      Int.dvd_gcd (dvd_mul_right 2 _) h2q
    rw [hg] at h2g; omega
  have hodd_cop : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ (q ∣ k ∧ q ∣ (m / k)) := by
    rintro q hqp hq2 ⟨hqk, hqd⟩
    have hq_diff : (q : ℤ) ∣ ((k : ℤ) - ((m / k : ℕ) : ℤ)) :=
      dvd_sub (Int.ofNat_dvd.mpr hqk) (Int.ofNat_dvd.mpr hqd)
    have hq_cop2 : IsCoprime (q : ℤ) 2 := by
      have : Nat.Coprime q 2 := (hqp.coprime_iff_not_dvd).mpr fun h =>
        hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h)
      exact Nat.isCoprime_iff_coprime.mpr this
    have hq_div : (q : ℤ) ∣ (((k : ℤ) - ((m / k : ℕ) : ℤ)) / 2) := by
      have h2q := Int.mul_ediv_cancel' h2_dvd
      rw [← h2q] at hq_diff
      exact hq_cop2.dvd_of_dvd_mul_left hq_diff
    have hqg : q ∣ Int.gcd (2 * (k : ℤ)) (((k : ℤ) - ((m / k : ℕ) : ℤ)) / 2) :=
      Int.dvd_gcd (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hqk) 2) hq_div
    rw [hg] at hqg
    exact hqp.not_dvd_one hqg
  exact ⟨ha_eq, hc_eq, hk_pos, hk_dvd_m, h2_dvd, hq_odd, hodd_cop⟩

lemma card_ambDiag_mod12 {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (h12 : D % 16 = 12) :
    Nat.card (AmbDiag hD) = 2 ^ (D / 4).primeFactors.card := by
  let m : ℕ := D / 4
  have hm_pos : 0 < m := by have := isQuadDisc_ge_five hD; omega
  have hD4 : D % 4 = 0 := by omega
  have hD2 : D % 2 = 0 := by omega
  let eBa : AmbDiag hD ≃ UnitaryDiv m :=
    { toFun := fun p =>
        ⟨p.1.1.2.natAbs, by
          have hp := ambDiag_even_props hD hD4 p
          dsimp only at hp
          rcases hp with ⟨_, _, hk_pos, hk_dvd, _, _, hodd_cop⟩
          refine ⟨hk_dvd, ?_⟩
          by_contra hnc
          have hg1 : 1 < Nat.gcd p.1.1.2.natAbs (m / p.1.1.2.natAbs) := by
            have hne0 : Nat.gcd p.1.1.2.natAbs (m / p.1.1.2.natAbs) ≠ 0 := by
              intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).1; omega
            have hne1 : Nat.gcd p.1.1.2.natAbs (m / p.1.1.2.natAbs) ≠ 1 := hnc
            omega
          obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd hg1.ne'
          have hq1 : q ∣ p.1.1.2.natAbs := dvd_trans hqdvd (Nat.gcd_dvd_left _ _)
          have hq2 : q ∣ m / p.1.1.2.natAbs := dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
          have hqne2 : q ≠ 2 := by
            rintro rfl; have : 2 ∣ m := dvd_trans hq1 hk_dvd; omega
          exact hodd_cop q hqp hqne2 ⟨hq1, hq2⟩⟩
      invFun := fun u =>
        ⟨⟨⟨2 * u.1, (u.1 : ℤ)⟩, by
          rcases u with ⟨k, hk_dvd, hcop⟩
          dsimp only
          have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk_dvd hm_pos
          have hmul : k * (m / k) = m := Nat.mul_div_cancel' hk_dvd
          have h2_dvd : (2 : ℤ) ∣ ((k : ℤ) - ((m / k : ℕ) : ℤ)) := by
            have : k % 2 = 1 := by
              by_contra h0; have : 2 ∣ m := dvd_trans (by omega : 2 ∣ k) hk_dvd; omega
            have : (m / k) % 2 = 1 := by
              by_contra h0
              have h2d : 2 ∣ (m / k) := by omega
              have : 2 ∣ m := by rw [← hmul]; exact dvd_mul_of_dvd_right h2d k
              omega
            omega
          have hq_odd : (((k : ℤ) - ((m / k : ℕ) : ℤ)) / 2) % 2 ≠ 0 := by
            have hmod : (k % 4) * ((m / k) % 4) % 4 = 3 := by rw [← Nat.mul_mod, hmul]; omega
            have h1 : k % 4 < 4 := Nat.mod_lt _ (by omega)
            have h2 : (m / k) % 4 < 4 := Nat.mod_lt _ (by omega)
            have hne4 : k % 4 ≠ (m / k) % 4 := by
              intro heq; rw [heq] at hmod
              generalize (m / k) % 4 = r at h2 hmod
              interval_cases r <;> omega
            have hodd1 : k % 2 = 1 := by
              by_contra h0; have : 2 ∣ m := dvd_trans (by omega : 2 ∣ k) hk_dvd; omega
            have hodd2 : (m / k) % 2 = 1 := by
              by_contra h0
              have : 2 ∣ m := by rw [← hmul]; exact dvd_mul_of_dvd_right (by omega : 2 ∣ m / k) k
              omega
            omega
          have hN : quadNorm hD (quadMk hD (k : ℤ) 1) = (k : ℤ) ^ 2 - (m : ℤ) := by
            have h4 := four_mul_quadNorm_mk hD (k : ℤ)
            rw [hD2] at h4
            have hDm : (D : ℤ) = 4 * (m : ℤ) := by omega
            have hsq : (2 * (k : ℤ) + ((0 : ℕ) : ℤ)) ^ 2 = 4 * (k : ℤ) ^ 2 := by ring
            linarith
          have hm_eq : (m : ℤ) = (k : ℤ) * ((m / k : ℕ) : ℤ) := by exact_mod_cast hmul.symm
          have hdiff_eq : (k : ℤ) ^ 2 - (m : ℤ) = (k : ℤ) * ((k : ℤ) - ((m / k : ℕ) : ℤ)) := by
            rw [hm_eq]; ring
          have hdvdN : ((2 * k : ℕ) : ℤ) ∣ quadNorm hD (quadMk hD (k : ℤ) 1) := by
            rw [hN, hdiff_eq]
            rcases h2_dvd with ⟨t, ht⟩
            exact ⟨t, by rw [Nat.cast_mul, Nat.cast_ofNat, ht]; ring⟩
          have hq_eq : quadNorm hD (quadMk hD (k : ℤ) 1) / ((2 * k : ℕ) : ℤ) =
              ((k : ℤ) - ((m / k : ℕ) : ℤ)) / 2 := by
            rw [hN, hdiff_eq, show ((2 * k : ℕ) : ℤ) = (k : ℤ) * 2 by push_cast; ring]
            exact Int.mul_ediv_mul_of_pos _ _ (by omega)
          have hg : Int.gcd ((2 * k : ℕ) : ℤ)
              (Int.gcd (2 * (k : ℤ) + ((D % 2 : ℕ) : ℤ))
                (quadNorm hD (quadMk hD (k : ℤ) 1) / ((2 * k : ℕ) : ℤ))) = 1 := by
            rw [hD2, hq_eq, int_gcd_of_dvd (by push_cast; simp)]
            by_contra hne1
            have hgt1 : 1 < Int.gcd ((2 * k : ℕ) : ℤ) (((k : ℤ) - ((m / k : ℕ) : ℤ)) / 2) := by
              have hne0 : Int.gcd ((2 * k : ℕ) : ℤ) (((k : ℤ) - ((m / k : ℕ) : ℤ)) / 2) ≠ 0 := by
                intro h0; have := (Int.gcd_eq_zero_iff.mp h0).1; omega
              omega
            obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd hgt1.ne'
            have hq_2k : (q : ℤ) ∣ ((2 * k : ℕ) : ℤ) :=
              dvd_trans (Int.ofNat_dvd.mpr hqdvd) (Int.gcd_dvd_left _ _)
            have hq_q0 : (q : ℤ) ∣ (((k : ℤ) - ((m / k : ℕ) : ℤ)) / 2) :=
              dvd_trans (Int.ofNat_dvd.mpr hqdvd) (Int.gcd_dvd_right _ _)
            have hqne2 : q ≠ 2 := by rintro rfl; omega
            have hq_k : q ∣ k := by
              have h1 : q ∣ 2 * k := Int.ofNat_dvd.mp hq_2k
              exact ((hqp.coprime_iff_not_dvd).mpr fun h =>
                hqne2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h)).dvd_of_dvd_mul_left h1
            have hq_diff : (q : ℤ) ∣ ((k : ℤ) - ((m / k : ℕ) : ℤ)) := by
              rw [← Int.mul_ediv_cancel' h2_dvd]
              exact dvd_mul_of_dvd_right hq_q0 2
            have hq_mk : q ∣ m / k := by
              have : (q : ℤ) ∣ ((m / k : ℕ) : ℤ) := by
                have : ((m / k : ℕ) : ℤ) = (k : ℤ) - ((k : ℤ) - ((m / k : ℕ) : ℤ)) := by ring
                rw [this]; exact dvd_sub (Int.ofNat_dvd.mpr hq_k) hq_diff
              exact Int.ofNat_dvd.mp this
            exact hqp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hq_k hq_mk)
          have hba_eq : 2 * (k : ℤ) + ((D % 2 : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) := by
            rw [hD2]; push_cast; ring
          exact ⟨⟨by omega, by omega, by omega, hdvdN, hg⟩, by rw [hba_eq]⟩⟩,
          by change 2 * (u.1 : ℤ) + ((D % 2 : ℕ) : ℤ) = ((2 * u.1 : ℕ) : ℤ); rw [hD2]; push_cast; ring⟩
      left_inv := fun p => by
        have hp := ambDiag_even_props hD hD4 p
        dsimp only at hp
        rcases hp with ⟨ha_eq, hc_eq, _, _, _, _, _⟩
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · dsimp only; exact ha_eq.symm
        · dsimp only; exact hc_eq.symm
      right_inv := fun ⟨k, _, _⟩ => by apply Subtype.ext; simp }
  rw [Nat.card_congr eBa, card_unitary_divisors m hm_pos]

def ambDiagMod32_toFun {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (h32 : D % 32 = 0)
    (p : AmbDiag hD) : Bool × UnitaryDiv ((D / 4) / 2 ^ (D / 4).factorization 2) :=
  (decide (p.1.1.2.natAbs.factorization 2 ≠ 1),
   ⟨p.1.1.2.natAbs / 2 ^ p.1.1.2.natAbs.factorization 2, by
    set m : ℕ := D / 4
    have hD4 : D % 4 = 0 := by omega
    have hm_pos : 0 < m := by have := isQuadDisc_ge_five hD; omega
    let e := m.factorization 2
    let m_odd : ℕ := m / 2 ^ e
    have hm_split : 2 ^ e * m_odd = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m 2)
    have hp := ambDiag_even_props hD hD4 p
    dsimp only at hp
    rcases hp with ⟨_, _, hk_pos, hk_dvd, _, _, hodd_cop⟩
    set k := p.1.1.2.natAbs
    set j := k.factorization 2
    set k_odd := k / 2 ^ j
    have hk_split : 2 ^ j * k_odd = k := Nat.mul_div_cancel' (Nat.ordProj_dvd k 2)
    have hk_odd_ndvd2 : ¬ (2 ∣ k_odd) := by
      intro h2
      have hpow : 2 ^ (j + 1) ∣ k := by
        rcases h2 with ⟨t, ht⟩
        exact ⟨t, by rw [← hk_split, ht, pow_succ]; ring⟩
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hk_pos.ne').mp hpow
      omega
    have hj_le : j ≤ e :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm_pos.ne').mp
        (dvd_trans (Nat.ordProj_dvd k 2) hk_dvd)
    have hk_odd_dvd : k_odd ∣ m_odd := by
      have h1 : k_odd ∣ m := dvd_trans ⟨2 ^ j, by linarith⟩ hk_dvd
      have hcop : Nat.Coprime k_odd (2 ^ e) :=
        (Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr hk_odd_ndvd2)).pow_right e
      exact hcop.dvd_of_dvd_mul_left (hm_split.symm ▸ h1)
    have hcop_odd : Nat.Coprime k_odd (m_odd / k_odd) := by
      by_contra hnc
      have hgt1 : 1 < Nat.gcd k_odd (m_odd / k_odd) := by
        have hne0 : Nat.gcd k_odd (m_odd / k_odd) ≠ 0 := by
          intro h0
          have hko0 : k_odd = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
          rw [hko0, mul_zero] at hk_split; omega
        have hne1 : Nat.gcd k_odd (m_odd / k_odd) ≠ 1 := hnc
        omega
      obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd hgt1.ne'
      have hq1 : q ∣ k_odd := dvd_trans hqdvd (Nat.gcd_dvd_left _ _)
      have hq2 : q ∣ m_odd / k_odd := dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
      have hqne2 : q ≠ 2 := by rintro rfl; exact hk_odd_ndvd2 hq1
      have hqk : q ∣ k := dvd_trans hq1 ⟨2 ^ j, by linarith⟩
      have hmk_eq : m / k = 2 ^ (e - j) * (m_odd / k_odd) := by
        have h1 : m = k * (2 ^ (e - j) * (m_odd / k_odd)) := by
          calc m = 2 ^ e * m_odd := hm_split.symm
            _ = 2 ^ (j + (e - j)) * (k_odd * (m_odd / k_odd)) := by
                  rw [Nat.add_sub_of_le hj_le, Nat.mul_div_cancel' hk_odd_dvd]
            _ = (2 ^ j * k_odd) * (2 ^ (e - j) * (m_odd / k_odd)) := by rw [pow_add]; ring
            _ = k * (2 ^ (e - j) * (m_odd / k_odd)) := by rw [hk_split]
        rw [h1, Nat.mul_div_cancel_left _ hk_pos]
      exact hodd_cop q hqp hqne2 ⟨hqk, hmk_eq ▸ dvd_mul_of_dvd_right hq2 _⟩
    exact ⟨hk_odd_dvd, hcop_odd⟩⟩)

def ambDiagMod32_invFun {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (h32 : D % 32 = 0)
    (x : Bool × UnitaryDiv ((D / 4) / 2 ^ (D / 4).factorization 2)) : AmbDiag hD :=
  let j : ℕ := if x.1 then (D / 4).factorization 2 - 1 else 1
  let k : ℕ := 2 ^ j * x.2.1
  ⟨⟨⟨2 * k, (k : ℤ)⟩, by
    rcases x with ⟨flg, ⟨k_odd, hk_odd_dvd, hcop_odd⟩⟩
    set m : ℕ := D / 4
    have hD2 : D % 2 = 0 := by omega
    have hm_pos : 0 < m := by have := isQuadDisc_ge_five hD; omega
    set e := m.factorization 2
    have he3 : 3 ≤ e := by
      have h8 : 2 ^ 3 ∣ m := ⟨m / 8, by omega⟩
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm_pos.ne').mp h8
    set m_odd : ℕ := m / 2 ^ e
    have hj_def : j = if flg then e - 1 else 1 := rfl
    have hk_def : k = 2 ^ j * k_odd := rfl
    have hm_split : 2 ^ e * m_odd = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m 2)
    have hm_odd_pos : 0 < m_odd := by
      by_contra h0
      have h0' : m_odd = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
      rw [h0', mul_zero] at hm_split; omega
    have hm_odd_ndvd2 : ¬ (2 ∣ m_odd) := by
      intro h2
      have hpow : 2 ^ (e + 1) ∣ m := by
        rcases h2 with ⟨t, ht⟩
        exact ⟨t, by rw [← hm_split, ht, pow_succ]; ring⟩
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm_pos.ne').mp hpow
      omega
    have hj_le : j ≤ e := by rw [hj_def]; split_ifs <;> omega
    have hj_pos : 1 ≤ j := by rw [hj_def]; split_ifs <;> omega
    have hko_pos : 0 < k_odd := Nat.pos_of_dvd_of_pos hk_odd_dvd hm_odd_pos
    have hko_odd : k_odd % 2 = 1 := by
      by_contra h0; exact hm_odd_ndvd2 (dvd_trans (by omega : 2 ∣ k_odd) hk_odd_dvd)
    have hdo_odd : (m_odd / k_odd) % 2 = 1 := by
      by_contra h0
      have h2d : 2 ∣ m_odd / k_odd := by omega
      exact hm_odd_ndvd2 (by rw [← Nat.mul_div_cancel' hk_odd_dvd]; exact dvd_mul_of_dvd_right h2d _)
    have hk_pos : 0 < k := by rw [hk_def]; exact mul_pos (pow_pos (by omega) _) hko_pos
    have hmul_k : m = k * (2 ^ (e - j) * (m_odd / k_odd)) := by
      calc m = 2 ^ e * m_odd := hm_split.symm
        _ = 2 ^ (j + (e - j)) * (k_odd * (m_odd / k_odd)) := by
              rw [Nat.add_sub_of_le hj_le, Nat.mul_div_cancel' hk_odd_dvd]
        _ = k * (2 ^ (e - j) * (m_odd / k_odd)) := by rw [hk_def, pow_add]; ring
    have hmk_val : m / k = 2 ^ (e - j) * (m_odd / k_odd) := by
      rw [hmul_k, Nat.mul_div_cancel_left _ hk_pos]
    have hk_dvd : k ∣ m := ⟨2 ^ (e - j) * (m_odd / k_odd), hmul_k⟩
    have h2_dvd : (2 : ℤ) ∣ ((k : ℤ) - ((m / k : ℕ) : ℤ)) := by
      have h2k : 2 ∣ k := by rw [hk_def]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have h2mk : 2 ∣ m / k := by
        rw [hmk_val]
        have : 1 ≤ e - j := by rw [hj_def]; split_ifs <;> omega
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      omega
    have hq_odd : (((k : ℤ) - ((m / k : ℕ) : ℤ)) / 2) % 2 ≠ 0 := by
      cases flg
      · have hj1 : j = 1 := by rw [hj_def]; rfl
        have h4mk : 4 ∣ m / k := by
          rw [hmk_val, hj1]
          have : 2 ^ 2 ∣ 2 ^ (e - 1) := Nat.pow_dvd_pow 2 (by omega)
          exact dvd_mul_of_dvd_left (by simpa using this) _
        have hk4 : k % 4 = 2 := by rw [hk_def, hj1, pow_one]; omega
        omega
      · have hje : j = e - 1 := by rw [hj_def]; rfl
        have h4k : 4 ∣ k := by
          rw [hk_def, hje]
          have : 2 ^ 2 ∣ 2 ^ (e - 1) := Nat.pow_dvd_pow 2 (by omega)
          exact dvd_mul_of_dvd_left (by simpa using this) _
        have hmk4 : (m / k) % 4 = 2 := by
          rw [hmk_val, hje, show e - (e - 1) = 1 by omega, pow_one]; omega
        omega
    have hN : quadNorm hD (quadMk hD (k : ℤ) 1) = (k : ℤ) ^ 2 - (m : ℤ) := by
      have h4 := four_mul_quadNorm_mk hD (k : ℤ)
      rw [hD2] at h4
      have hDmZ : (D : ℤ) = 4 * (m : ℤ) := by omega
      have hsq : (2 * (k : ℤ) + ((0 : ℕ) : ℤ)) ^ 2 = 4 * (k : ℤ) ^ 2 := by ring
      linarith
    have hm_eq : (m : ℤ) = (k : ℤ) * ((m / k : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hk_dvd).symm
    have hdiff_eq : (k : ℤ) ^ 2 - (m : ℤ) = (k : ℤ) * ((k : ℤ) - ((m / k : ℕ) : ℤ)) := by
      rw [hm_eq]; ring
    have hdvdN : ((2 * k : ℕ) : ℤ) ∣ quadNorm hD (quadMk hD (k : ℤ) 1) := by
      rw [hN, hdiff_eq]
      rcases h2_dvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have h2k : ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) := by push_cast; ring
      rw [h2k, ht]; ring
    have hq_eq : quadNorm hD (quadMk hD (k : ℤ) 1) / ((2 * k : ℕ) : ℤ) =
        ((k : ℤ) - ((m / k : ℕ) : ℤ)) / 2 := by
      rw [hN, hdiff_eq, show ((2 * k : ℕ) : ℤ) = (k : ℤ) * 2 by push_cast; ring]
      exact Int.mul_ediv_mul_of_pos _ _ (by omega)
    have hg : Int.gcd ((2 * k : ℕ) : ℤ)
        (Int.gcd (2 * (k : ℤ) + ((D % 2 : ℕ) : ℤ))
          (quadNorm hD (quadMk hD (k : ℤ) 1) / ((2 * k : ℕ) : ℤ))) = 1 := by
      rw [hD2, hq_eq, int_gcd_of_dvd (by push_cast; simp)]
      by_contra hne1
      have hgt1 : 1 < Int.gcd ((2 * k : ℕ) : ℤ) (((k : ℤ) - ((m / k : ℕ) : ℤ)) / 2) := by
        have hne0 : Int.gcd ((2 * k : ℕ) : ℤ) (((k : ℤ) - ((m / k : ℕ) : ℤ)) / 2) ≠ 0 := by
          intro h0; have := (Int.gcd_eq_zero_iff.mp h0).1; omega
        omega
      obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd hgt1.ne'
      have hq_2k : (q : ℤ) ∣ ((2 * k : ℕ) : ℤ) :=
        dvd_trans (Int.ofNat_dvd.mpr hqdvd) (Int.gcd_dvd_left _ _)
      have hq_q0 : (q : ℤ) ∣ (((k : ℤ) - ((m / k : ℕ) : ℤ)) / 2) :=
        dvd_trans (Int.ofNat_dvd.mpr hqdvd) (Int.gcd_dvd_right _ _)
      have hqne2 : q ≠ 2 := by rintro rfl; omega
      have hq_cop2 : Nat.Coprime q 2 := (hqp.coprime_iff_not_dvd).mpr fun h =>
        hqne2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h)
      have hq_ko : q ∣ k_odd := by
        have h1 : q ∣ 2 ^ (j + 1) * k_odd := by
          have := Int.ofNat_dvd.mp hq_2k
          rwa [show 2 * k = 2 ^ (j + 1) * k_odd by rw [hk_def, pow_succ]; ring] at this
        exact (hq_cop2.pow_right _).dvd_of_dvd_mul_left h1
      have hq_diff : (q : ℤ) ∣ ((k : ℤ) - ((m / k : ℕ) : ℤ)) := by
        rw [← Int.mul_ediv_cancel' h2_dvd]
        exact dvd_mul_of_dvd_right hq_q0 2
      have hq_mk : q ∣ m / k := by
        have hq_k : q ∣ k := by rw [hk_def]; exact dvd_mul_of_dvd_right hq_ko _
        have : (q : ℤ) ∣ ((m / k : ℕ) : ℤ) := by
          have : ((m / k : ℕ) : ℤ) = (k : ℤ) - ((k : ℤ) - ((m / k : ℕ) : ℤ)) := by ring
          rw [this]; exact dvd_sub (Int.ofNat_dvd.mpr hq_k) hq_diff
        exact Int.ofNat_dvd.mp this
      rw [hmk_val] at hq_mk
      have hq_do : q ∣ m_odd / k_odd := (hq_cop2.pow_right _).dvd_of_dvd_mul_left hq_mk
      exact hqp.not_dvd_one (hcop_odd.gcd_eq_one ▸ Nat.dvd_gcd hq_ko hq_do)
    have hba_eq : 2 * (k : ℤ) + ((D % 2 : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) := by
      rw [hD2]; push_cast; ring
    exact ⟨⟨by omega, by omega, by omega, hdvdN, hg⟩, by rw [hba_eq]⟩⟩,
    by change 2 * (k : ℤ) + ((D % 2 : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ); have : D % 2 = 0 := by omega
       rw [this]; push_cast; ring⟩

lemma card_ambDiag_mod32 {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (h32 : D % 32 = 0) :
    Nat.card (AmbDiag hD) = 2 * 2 ^ (D.primeFactors.filter (· ≠ 2)).card := by
  set m : ℕ := D / 4
  have hD4 : D % 4 = 0 := by omega
  have hDm : D = 4 * m := by omega
  have hm_pos : 0 < m := by have := isQuadDisc_ge_five hD; omega
  set e := m.factorization 2
  have he3 : 3 ≤ e := by
    have h8 : 2 ^ 3 ∣ m := ⟨m / 8, by omega⟩
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm_pos.ne').mp h8
  set m_odd : ℕ := m / 2 ^ e
  have hm_split : 2 ^ e * m_odd = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m 2)
  have hm_odd_pos : 0 < m_odd := by
    by_contra h0
    have h0' : m_odd = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    rw [h0', mul_zero] at hm_split; omega
  have hm_odd_ndvd2 : ¬ (2 ∣ m_odd) := by
    intro h2
    have hpow : 2 ^ (e + 1) ∣ m := by
      rcases h2 with ⟨t, ht⟩
      exact ⟨t, by rw [← hm_split, ht, pow_succ]; ring⟩
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm_pos.ne').mp hpow
    omega
  have hm_odd_pf : m_odd.primeFactors = D.primeFactors.filter (· ≠ 2) := by
    ext q
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq, hqd, _⟩
      have hq2 : q ≠ 2 := by rintro rfl; exact hm_odd_ndvd2 hqd
      have h1 : q ∣ m := dvd_trans hqd ⟨2 ^ e, by linarith⟩
      exact ⟨⟨hq, dvd_trans h1 ⟨4, by omega⟩, by omega⟩, hq2⟩
    · rintro ⟨⟨hq, hqd, _⟩, hq2⟩
      refine ⟨hq, ?_, hm_odd_pos.ne'⟩
      have hcop2 : Nat.Coprime q (2 ^ (e + 2)) :=
        ((hq.coprime_iff_not_dvd).mpr fun h =>
          hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).pow_right _
      have hD_eq : D = 2 ^ (e + 2) * m_odd := by
        rw [hDm, ← hm_split, pow_add]; ring
      exact hcop2.dvd_of_dvd_mul_left (hD_eq ▸ hqd)
  let eBa : AmbDiag hD ≃ Bool × UnitaryDiv m_odd :=
    { toFun := ambDiagMod32_toFun hD h32
      invFun := ambDiagMod32_invFun hD h32
      left_inv := fun p => by
        have hp := ambDiag_even_props hD hD4 p
        dsimp only at hp
        rcases hp with ⟨ha_eq, hc_eq, hk_pos, hk_dvd, h2_dvd, hq_odd, _⟩
        set k := p.1.1.2.natAbs
        set j := k.factorization 2
        set k_odd := k / 2 ^ j
        have hk_split : 2 ^ j * k_odd = k := Nat.mul_div_cancel' (Nat.ordProj_dvd k 2)
        have hj_le : j ≤ e := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm_pos.ne').mp
          (dvd_trans (Nat.ordProj_dvd k 2) hk_dvd)
        have hj_cases : j = 1 ∨ j = e - 1 := by
          have hmul : k * (m / k) = m := Nat.mul_div_cancel' hk_dvd
          have hmk0 : m / k ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
          have hmk_fac : (m / k).factorization 2 = e - j := by
            have hm := Nat.factorization_mul hk_pos.ne' hmk0
            rw [hmul] at hm
            have h2 := congrArg (fun f : ℕ →₀ ℕ => f 2) hm
            simp only [Finsupp.add_apply] at h2
            omega
          have h2_mod : ((k : ℤ) - ((m / k : ℕ) : ℤ)) % 2 = 0 := Int.emod_eq_zero_of_dvd h2_dvd
          by_contra hneither
          have hne1 : j ≠ 1 := fun h => hneither (Or.inl h)
          have hnee : j ≠ e - 1 := fun h => hneither (Or.inr h)
          by_cases hj0 : j = 0
          · have h1 : k % 2 = 1 := by
              have hnd : ¬ (2 ∣ k) := fun h2 => by
                have h2' : 2 ^ 1 ∣ k := by simpa using h2
                have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hk_pos.ne').mp h2'
                omega
              omega
            have h2 : 2 ∣ m / k := by
              have hpow := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hmk0).mpr
                (show 1 ≤ (m / k).factorization 2 by omega)
              simpa using hpow
            have h3 : (m / k) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2
            omega
          · by_cases hje : j = e
            · have h1 : 2 ∣ k := by
                have hpow := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hk_pos.ne').mpr
                  (show 1 ≤ j by omega)
                simpa using hpow
              have h1' : k % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h1
              have h2 : (m / k) % 2 = 1 := by
                have hnd : ¬ (2 ∣ m / k) := fun h2 => by
                  have h2' : 2 ^ 1 ∣ m / k := by simpa using h2
                  have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hmk0).mp h2'
                  omega
                omega
              omega
            · have h4k : 4 ∣ k := by
                have hpow := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hk_pos.ne').mpr
                  (show 2 ≤ j by omega)
                simpa using hpow
              have h4mk : 4 ∣ m / k := by
                have hpow := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hmk0).mpr
                  (show 2 ≤ (m / k).factorization 2 by omega)
                simpa using hpow
              rcases h4k with ⟨a1, ha1⟩
              rcases h4mk with ⟨a2, ha2⟩
              have h4kZ : (k : ℤ) = 4 * (a1 : ℤ) := by exact_mod_cast ha1
              have h4mkZ : ((m / k : ℕ) : ℤ) = 4 * (a2 : ℤ) := by exact_mod_cast ha2
              rw [h4kZ, h4mkZ] at hq_odd
              omega
        have hk_reconstruct : 2 ^ (if decide (j ≠ 1) then e - 1 else 1) * k_odd = k := by
          rcases hj_cases with hj1 | hje1
          · rw [show decide (j ≠ 1) = false by simp [hj1]]
            simpa [hj1] using hk_split
          · rw [show decide (j ≠ 1) = true by simp [show j ≠ 1 by omega]]
            simpa [hje1] using hk_split
        have hval : (ambDiagMod32_invFun hD h32 (ambDiagMod32_toFun hD h32 p)).1.1 =
            (2 * (2 ^ (if decide (j ≠ 1) then e - 1 else 1) * k_odd),
             ((2 ^ (if decide (j ≠ 1) then e - 1 else 1) * k_odd : ℕ) : ℤ)) := rfl
        apply Subtype.ext; apply Subtype.ext
        rw [hval, hk_reconstruct]
        exact Prod.ext ha_eq.symm hc_eq.symm
      right_inv := fun ⟨flg, ⟨k_odd, hk_odd_dvd, hcop_odd⟩⟩ => by
        let j : ℕ := if flg then e - 1 else 1
        have hko_pos : 0 < k_odd := Nat.pos_of_dvd_of_pos hk_odd_dvd hm_odd_pos
        have hko_ndvd2 : ¬ (2 ∣ k_odd) := fun h => hm_odd_ndvd2 (dvd_trans h hk_odd_dvd)
        have hfac2 : (2 ^ j * k_odd).factorization 2 = j := by
          rw [Nat.factorization_mul (pow_pos (by omega) _).ne' hko_pos.ne', Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hko_ndvd2, add_zero]
        have hdiv : 2 ^ j * k_odd / 2 ^ j = k_odd := Nat.mul_div_cancel_left _ (pow_pos (by omega) _)
        have hfst : (ambDiagMod32_toFun hD h32 (ambDiagMod32_invFun hD h32
            (flg, ⟨k_odd, hk_odd_dvd, hcop_odd⟩))).1 =
            decide ((((2 ^ j * k_odd : ℕ) : ℤ).natAbs).factorization 2 ≠ 1) := rfl
        have hsnd : (ambDiagMod32_toFun hD h32 (ambDiagMod32_invFun hD h32
            (flg, ⟨k_odd, hk_odd_dvd, hcop_odd⟩))).2.1 =
            (((2 ^ j * k_odd : ℕ) : ℤ).natAbs) /
              2 ^ ((((2 ^ j * k_odd : ℕ) : ℤ).natAbs).factorization 2) := rfl
        apply Prod.ext
        · rw [hfst, Int.natAbs_natCast, hfac2]
          cases flg
          · simp [j]
          · simp [j]; omega
        · apply Subtype.ext
          rw [hsnd, Int.natAbs_natCast, hfac2, hdiv] }
  rw [Nat.card_congr eBa, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, card_unitary_divisors m_odd hm_odd_pos, hm_odd_pf]

lemma card_ambDiag_odd {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (hD1 : D % 4 = 1) :
    Nat.card (AmbDiag hD) = 2 ^ D.primeFactors.card := by
  have hD2 : D % 2 = 1 := by omega
  let eBa : AmbDiag hD ≃ UnitaryDiv D :=
    { toFun := fun ⟨⟨⟨a, c⟩, ⟨hinv, hdvd⟩⟩, hba⟩ =>
        ⟨a, by
          dsimp only at hba
          have ha_odd : a % 2 = 1 := by omega
          have h4N' : 4 * quadNorm hD (quadMk hD c 1) = (a : ℤ) ^ 2 - (D : ℤ) := by
            have := four_mul_quadNorm_mk hD c; rwa [hba] at this
          have ha_dvd_D : a ∣ D := by
            have h1 : (a : ℤ) ∣ 4 * quadNorm hD (quadMk hD c 1) := dvd_mul_of_dvd_right hinv.2.2.2.1 4
            rw [h4N'] at h1
            have h2 : (a : ℤ) ∣ (D : ℤ) := by
              have : (D : ℤ) = (a : ℤ) ^ 2 - ((a : ℤ) ^ 2 - (D : ℤ)) := by ring
              rw [this]; exact dvd_sub (dvd_pow_self _ (by norm_num)) h1
            exact Int.ofNat_dvd.mp h2
          have hD_eq : (D : ℤ) = (a : ℤ) * ((D / a : ℕ) : ℤ) := by
            exact_mod_cast (Nat.mul_div_cancel' ha_dvd_D).symm
          have h4q : 4 * (quadNorm hD (quadMk hD c 1) / (a : ℤ)) = (a : ℤ) - ((D / a : ℕ) : ℤ) := by
            have h1 : 4 * ((a : ℤ) * (quadNorm hD (quadMk hD c 1) / (a : ℤ))) =
                (a : ℤ) * ((a : ℤ) - ((D / a : ℕ) : ℤ)) := by
              rw [Int.mul_ediv_cancel' hinv.2.2.2.1, h4N', hD_eq]; ring
            exact mul_left_cancel₀ (show (a : ℤ) ≠ 0 by have := hinv.1; omega) (by linarith)
          have hcop : Nat.Coprime a (D / a) := by
            have hg := hinv.2.2.2.2
            rw [int_gcd_of_dvd hdvd] at hg
            by_contra hnc
            have hgt1 : 1 < Nat.gcd a (D / a) := by
              have hne0 : Nat.gcd a (D / a) ≠ 0 := by
                intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).1; have := hinv.1; omega
              have hne1 : Nat.gcd a (D / a) ≠ 1 := hnc
              omega
            obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd hgt1.ne'
            have hqa : q ∣ a := dvd_trans hqdvd (Nat.gcd_dvd_left _ _)
            have hqd : q ∣ D / a := dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
            have hqne2 : q ≠ 2 := by rintro rfl; omega
            have hq_cop4 : IsCoprime (q : ℤ) 4 := by
              have h2 : Nat.Coprime q 2 := (hqp.coprime_iff_not_dvd).mpr fun h =>
                hqne2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h)
              exact Nat.isCoprime_iff_coprime.mpr (h2.pow_right 2)
            have hq_q0 : (q : ℤ) ∣ (quadNorm hD (quadMk hD c 1) / (a : ℤ)) := by
              have : (q : ℤ) ∣ 4 * (quadNorm hD (quadMk hD c 1) / (a : ℤ)) := by
                rw [h4q]; exact dvd_sub (Int.ofNat_dvd.mpr hqa) (Int.ofNat_dvd.mpr hqd)
              exact hq_cop4.dvd_of_dvd_mul_left this
            have hqg : q ∣ Int.gcd (a : ℤ) (quadNorm hD (quadMk hD c 1) / (a : ℤ)) :=
              Int.dvd_gcd (Int.ofNat_dvd.mpr hqa) hq_q0
            rw [hg] at hqg
            exact hqp.not_dvd_one hqg
          exact ⟨ha_dvd_D, hcop⟩⟩
      invFun := fun ⟨a, ha_dvd_D, hcop⟩ =>
        ⟨⟨⟨a, ((a - 1) / 2 : ℕ)⟩, by
          have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd_D hD.1
          have ha_odd : a % 2 = 1 := by
            by_contra h0; have : 2 ∣ D := dvd_trans (by omega : 2 ∣ a) ha_dvd_D; omega
          let c : ℤ := ((a - 1) / 2 : ℕ)
          have h2c1 : 2 * c + ((D % 2 : ℕ) : ℤ) = (a : ℤ) := by simp only [c, hD2]; omega
          have h4N' : 4 * quadNorm hD (quadMk hD c 1) = (a : ℤ) ^ 2 - (D : ℤ) := by
            have := four_mul_quadNorm_mk hD c; rwa [h2c1] at this
          have hD_eq : (D : ℤ) = (a : ℤ) * ((D / a : ℕ) : ℤ) := by
            exact_mod_cast (Nat.mul_div_cancel' ha_dvd_D).symm
          have h4_dvd : (4 : ℤ) ∣ ((a : ℤ) - ((D / a : ℕ) : ℤ)) := by
            have hmul : a * (D / a) = D := Nat.mul_div_cancel' ha_dvd_D
            have hmod : (a % 4) * ((D / a) % 4) % 4 = 1 := by rw [← Nat.mul_mod, hmul]; omega
            have h1 : a % 4 < 4 := Nat.mod_lt _ (by omega)
            have h2 : (D / a) % 4 < 4 := Nat.mod_lt _ (by omega)
            have heq4 : a % 4 = (D / a) % 4 := by
              generalize a % 4 = r1 at h1 hmod
              generalize (D / a) % 4 = r2 at h2 hmod
              interval_cases r1 <;> interval_cases r2 <;> omega
            omega
          have hdvdN : (a : ℤ) ∣ quadNorm hD (quadMk hD c 1) := by
            rcases h4_dvd with ⟨t, ht⟩
            refine ⟨t, ?_⟩
            have : 4 * quadNorm hD (quadMk hD c 1) = 4 * ((a : ℤ) * t) := by
              rw [h4N', hD_eq]; linear_combination (a : ℤ) * ht
            linarith
          have h4q : 4 * (quadNorm hD (quadMk hD c 1) / (a : ℤ)) = (a : ℤ) - ((D / a : ℕ) : ℤ) := by
            have h1 : 4 * ((a : ℤ) * (quadNorm hD (quadMk hD c 1) / (a : ℤ))) =
                (a : ℤ) * ((a : ℤ) - ((D / a : ℕ) : ℤ)) := by
              rw [Int.mul_ediv_cancel' hdvdN, h4N', hD_eq]; ring
            exact mul_left_cancel₀ (show (a : ℤ) ≠ 0 by omega) (by linarith)
          have hg : Int.gcd (a : ℤ) (Int.gcd (2 * c + ((D % 2 : ℕ) : ℤ))
              (quadNorm hD (quadMk hD c 1) / (a : ℤ))) = 1 := by
            rw [int_gcd_of_dvd (by rw [h2c1])]
            by_contra hne1
            have hgt1 : 1 < Int.gcd (a : ℤ) (quadNorm hD (quadMk hD c 1) / (a : ℤ)) := by
              have hne0 : Int.gcd (a : ℤ) (quadNorm hD (quadMk hD c 1) / (a : ℤ)) ≠ 0 := by
                intro h0; have := (Int.gcd_eq_zero_iff.mp h0).1; omega
              omega
            obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd hgt1.ne'
            have hqa : q ∣ a := Int.ofNat_dvd.mp (dvd_trans (Int.ofNat_dvd.mpr hqdvd) (Int.gcd_dvd_left _ _))
            have hqq : (q : ℤ) ∣ (quadNorm hD (quadMk hD c 1) / (a : ℤ)) :=
              dvd_trans (Int.ofNat_dvd.mpr hqdvd) (Int.gcd_dvd_right _ _)
            have hqd : q ∣ D / a := by
              have : (q : ℤ) ∣ ((D / a : ℕ) : ℤ) := by
                have : ((D / a : ℕ) : ℤ) = (a : ℤ) - 4 * (quadNorm hD (quadMk hD c 1) / (a : ℤ)) := by linarith
                rw [this]; exact dvd_sub (Int.ofNat_dvd.mpr hqa) (dvd_mul_of_dvd_right hqq 4)
              exact Int.ofNat_dvd.mp this
            exact hqp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqa hqd)
          exact ⟨⟨ha_pos, by omega, by omega, hdvdN, hg⟩, by rw [h2c1]⟩⟩,
          by change 2 * (((a - 1) / 2 : ℕ) : ℤ) + ((D % 2 : ℕ) : ℤ) = (a : ℤ)
             have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd_D hD.1
             have ha_odd : a % 2 = 1 := by
               by_contra h0; have : 2 ∣ D := dvd_trans (by omega : 2 ∣ a) ha_dvd_D; omega
             omega⟩
      left_inv := fun ⟨⟨⟨a, c⟩, ⟨hinv, hdvd⟩⟩, hba⟩ => by
        dsimp only at hba
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · rfl
        · dsimp only; omega
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [Nat.card_congr eBa, card_unitary_divisors D hD.1]

lemma card_ambPair {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    Nat.card (AmbPair hD) = 2 ^ genusMu D := by
  have hsplit := ambPair_equiv_sum hD
  rcases hD.2.1 with hD4 | hD1
  · have hcardB0 := card_ambZero_even hD hD4
    have : Finite (AmbZero hD) := Nat.finite_of_card_ne_zero (by rw [hcardB0]; positivity)
    set m := D / 4
    have hmod8 : m % 4 = 1 ∨ m % 4 = 3 ∨ m % 4 = 2 ∨ m % 8 = 4 ∨ m % 8 = 0 := by omega
    rcases hmod8 with hm1 | hm3 | hm2 | hm4 | hm0
    · have hEmpty : IsEmpty (AmbDiag hD) := ⟨fun p => by
        have hp := ambDiag_even_props hD hD4 p
        dsimp only at hp
        rcases hp with ⟨_, _, _, hk_dvd, _, hq_odd, _⟩
        set k := p.1.1.2.natAbs
        set q := m / k
        have hmul : k * q = m := Nat.mul_div_cancel' hk_dvd
        have hmod : (k % 4) * (q % 4) % 4 = 1 := by rw [← Nat.mul_mod, hmul]; omega
        have h1 : k % 4 < 4 := Nat.mod_lt _ (by omega)
        have h2 : q % 4 < 4 := Nat.mod_lt _ (by omega)
        have heq4 : k % 4 = q % 4 := by
          generalize k % 4 = r1 at h1 hmod
          generalize q % 4 = r2 at h2 hmod
          interval_cases r1 <;> interval_cases r2 <;> omega
        omega⟩
      have hpf := primeFactors_div_four_odd hD4 (by omega)
      have hmu : genusMu D = (D.primeFactors.filter (· ≠ 2)).card := by
        unfold genusMu; dsimp only; rw [if_pos (Or.inr (by omega))]
      rw [Nat.card_congr hsplit, Nat.card_sum, hcardB0, card_of_isEmpty, add_zero, hpf, hmu]
    · have hcardBa := card_ambDiag_mod12 hD (by omega)
      have : Finite (AmbDiag hD) := Nat.finite_of_card_ne_zero (by rw [hcardBa]; positivity)
      have hpf := primeFactors_div_four_odd hD4 (by omega)
      have hmu : genusMu D = (D.primeFactors.filter (· ≠ 2)).card + 1 := by
        unfold genusMu; dsimp only; rw [if_neg (by omega), if_neg (by omega)]
      rw [Nat.card_congr hsplit, Nat.card_sum, hcardB0, hcardBa, hpf, hmu, pow_succ, mul_two]
    · have hEmpty : IsEmpty (AmbDiag hD) := ⟨fun p => by
        have hp := ambDiag_even_props hD hD4 p
        dsimp only at hp
        rcases hp with ⟨_, _, _, hk_dvd, h2_dvd, _, _⟩
        set k := p.1.1.2.natAbs
        set q := m / k
        have h2_mod : ((k : ℤ) - (q : ℤ)) % 2 = 0 := Int.emod_eq_zero_of_dvd h2_dvd
        have hmul : k * q = m := Nat.mul_div_cancel' hk_dvd
        have hmod : (k % 4) * (q % 4) % 4 = 2 := by rw [← Nat.mul_mod, hmul]; omega
        have h1 : k % 4 < 4 := Nat.mod_lt _ (by omega)
        have h2 : q % 4 < 4 := Nat.mod_lt _ (by omega)
        have hne2 : k % 2 ≠ q % 2 := by
          intro heq
          have h1' : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
          have h2' : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
          rcases h1' with a | a | a | a <;> rcases h2' with b | b | b | b <;>
            rw [a, b] at hmod <;> omega
        omega⟩
      have hpf := primeFactors_div_four_even (by omega) hD.1
      have h2n : 2 ∉ D.primeFactors.filter (· ≠ 2) := by simp
      have hmu : genusMu D = (D.primeFactors.filter (· ≠ 2)).card + 1 := by
        unfold genusMu; dsimp only; rw [if_neg (by omega), if_neg (by omega)]
      rw [Nat.card_congr hsplit, Nat.card_sum, hcardB0, card_of_isEmpty, add_zero,
        hpf, Finset.card_insert_of_notMem h2n, hmu]
    · have hEmpty : IsEmpty (AmbDiag hD) := ⟨fun p => by
        have hp := ambDiag_even_props hD hD4 p
        dsimp only at hp
        rcases hp with ⟨_, _, _, hk_dvd, h2_dvd, hq_odd, _⟩
        set k := p.1.1.2.natAbs
        set q := m / k
        have h2_mod : ((k : ℤ) - (q : ℤ)) % 2 = 0 := Int.emod_eq_zero_of_dvd h2_dvd
        have hmul : k * q = m := Nat.mul_div_cancel' hk_dvd
        have hmod : (k % 8) * (q % 8) % 8 = 4 := by rw [← Nat.mul_mod, hmul]; omega
        have hpar : k % 2 = q % 2 := by omega
        have heq4 : k % 4 = q % 4 := by
          have h1 : k % 8 < 8 := Nat.mod_lt _ (by omega)
          have h2 : q % 8 < 8 := Nat.mod_lt _ (by omega)
          have h14 : k % 4 = (k % 8) % 4 := by omega
          have h24 : q % 4 = (q % 8) % 4 := by omega
          have h12 : k % 2 = (k % 8) % 2 := by omega
          have h22 : q % 2 = (q % 8) % 2 := by omega
          rw [h14, h24]
          rw [h12, h22] at hpar
          generalize k % 8 = r1 at h1 hmod hpar
          generalize q % 8 = r2 at h2 hmod hpar
          interval_cases r1 <;> interval_cases r2 <;> omega
        omega⟩
      have hpf := primeFactors_div_four_even (by omega) hD.1
      have h2n : 2 ∉ D.primeFactors.filter (· ≠ 2) := by simp
      have hmu : genusMu D = (D.primeFactors.filter (· ≠ 2)).card + 1 := by
        unfold genusMu; dsimp only; rw [if_neg (by omega), if_neg (by omega)]
      rw [Nat.card_congr hsplit, Nat.card_sum, hcardB0, card_of_isEmpty, add_zero,
        hpf, Finset.card_insert_of_notMem h2n, hmu]
    · have hcardBa := card_ambDiag_mod32 hD (by omega)
      have : Finite (AmbDiag hD) := Nat.finite_of_card_ne_zero (by rw [hcardBa]; positivity)
      have hpf := primeFactors_div_four_even (by omega) hD.1
      have h2n : 2 ∉ D.primeFactors.filter (· ≠ 2) := by simp
      have hmu : genusMu D = (D.primeFactors.filter (· ≠ 2)).card + 2 := by
        unfold genusMu; dsimp only; rw [if_neg (by omega), if_pos (by omega)]
      rw [Nat.card_congr hsplit, Nat.card_sum, hcardB0, hcardBa, hpf,
        Finset.card_insert_of_notMem h2n, hmu]
      ring
  · have hEmpty : IsEmpty (AmbZero hD) := ⟨fun ⟨_, hb0⟩ => by omega⟩
    have hcardBa := card_ambDiag_odd hD hD1
    have : Finite (AmbDiag hD) := Nat.finite_of_card_ne_zero (by rw [hcardBa]; positivity)
    have hpf : D.primeFactors.filter (· ≠ 2) = D.primeFactors := by
      rw [Finset.filter_eq_self]
      intro p hp; rintro rfl; have := Nat.dvd_of_mem_primeFactors hp; omega
    have hmu : genusMu D = D.primeFactors.card := by
      unfold genusMu; dsimp only; rw [if_pos (Or.inl hD1), hpf]
    rw [Nat.card_congr hsplit, Nat.card_sum, card_of_isEmpty, hcardBa, zero_add, hmu]

/-! ### Section 5: Ambiguous ideal quotient, Hilbert 90, kernel of `ψ`, and `signHom` -/

def AmbFrac {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    Subgroup (OMA.S_mo_245276.InvFracIdeal D) where
  carrier := {I | conjInv hD I = I}
  mul_mem' {I J} hI hJ := by show conjInv hD (I * J) = I * J; rw [map_mul, hI, hJ]
  one_mem' := by show conjInv hD 1 = 1; exact map_one _
  inv_mem' {I} hI := by show conjInv hD I⁻¹ = I⁻¹; rw [map_inv, hI]

lemma conjInv_ratUnit {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (q : ℚ) (hq : q ≠ 0) :
    conjInv hD (OMA.S_mo_245276.principalFracIdealHom D (ratUnit q hq)) =
      OMA.S_mo_245276.principalFracIdealHom D (ratUnit q hq) := by
  rw [conjInv_principal hD]
  congr 1
  ext1
  change conjK hD (q : K_fld D) = (q : K_fld D)
  simp

def QSubgroup {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) : Subgroup (AmbFrac hD) where
  carrier := {I : AmbFrac hD | ∃ (q : ℚ) (hq : 0 < q),
    I.1 = OMA.S_mo_245276.principalFracIdealHom D (ratUnit q hq.ne')}
  mul_mem' := by
    rintro _ _ ⟨q₁, hq₁, h₁⟩ ⟨q₂, hq₂, h₂⟩
    refine ⟨q₁ * q₂, mul_pos hq₁ hq₂, ?_⟩
    show (_ : OMA.S_mo_245276.InvFracIdeal D) * _ = _
    rw [h₁, h₂, ← map_mul]
    congr 1; ext1
    simp only [Units.val_mul, ratUnit, Units.val_mk0, map_mul]
  one_mem' := ⟨1, one_pos, by
    show (1 : OMA.S_mo_245276.InvFracIdeal D) = _
    rw [← map_one (OMA.S_mo_245276.principalFracIdealHom D)]
    congr 1; ext1; simp [ratUnit]⟩
  inv_mem' := by
    rintro _ ⟨q, hq, h⟩
    refine ⟨q⁻¹, inv_pos.mpr hq, ?_⟩
    show (_ : OMA.S_mo_245276.InvFracIdeal D)⁻¹ = _
    rw [h, ← map_inv]
    congr 1; ext1
    simp only [Units.val_inv_eq_inv_val, ratUnit, Units.val_mk0, map_inv₀]

lemma card_ambQuot {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    Nat.card (AmbFrac hD ⧸ QSubgroup hD) = 2 ^ genusMu D := by
  let f : AmbPair hD → (AmbFrac hD ⧸ QSubgroup hD) := fun p =>
    QuotientGroup.mk ⟨primInvIdeal hD p.2.1, (primInvIdeal_amb_iff hD p.2.1).mpr p.2.2⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro p₁ p₂ heq
      rw [QuotientGroup.eq] at heq
      rcases heq with ⟨q, hq, hqeq⟩
      have hmul : primInvIdeal hD p₂.2.1 =
          OMA.S_mo_245276.principalFracIdealHom D (ratUnit q hq.ne') * primInvIdeal hD p₁.2.1 := by
        have h1 : (primInvIdeal hD p₁.2.1)⁻¹ * primInvIdeal hD p₂.2.1 =
            OMA.S_mo_245276.principalFracIdealHom D (ratUnit q hq.ne') := hqeq
        calc primInvIdeal hD p₂.2.1
            = primInvIdeal hD p₁.2.1 * ((primInvIdeal hD p₁.2.1)⁻¹ * primInvIdeal hD p₂.2.1) := by group
          _ = OMA.S_mo_245276.principalFracIdealHom D (ratUnit q hq.ne') * primInvIdeal hD p₁.2.1 := by
                rw [h1, mul_comm]
      have h1eq : OMA.S_mo_245276.principalFracIdealHom D (ratUnit 1 one_pos.ne') * primInvIdeal hD p₂.2.1 =
          OMA.S_mo_245276.principalFracIdealHom D (ratUnit q hq.ne') * primInvIdeal hD p₁.2.1 := by
        have h1unit : OMA.S_mo_245276.principalFracIdealHom D (ratUnit 1 one_pos.ne') = 1 := by
          rw [← map_one (OMA.S_mo_245276.principalFracIdealHom D)]
          congr 1; ext1; simp [ratUnit]
        rw [h1unit, one_mul, hmul]
      have huniq := invFrac_hnf_unique hD one_pos hq p₂.2.1 p₁.2.1 h1eq
      apply Subtype.ext
      exact Prod.ext huniq.2.1.symm huniq.2.2.symm
    · intro x
      obtain ⟨⟨I, hIamb⟩, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨q, hq, a, c, hinv, hIeq⟩ := invFrac_hnf hD I
      have hPamb : conjInv hD (primInvIdeal hD hinv) = primInvIdeal hD hinv := by
        have h1 : conjInv hD I = I := hIamb
        rw [hIeq, map_mul, conjInv_ratUnit hD q hq.ne'] at h1
        exact mul_left_cancel h1
      have hdvd : (a : ℤ) ∣ 2 * c + ((D % 2 : ℕ) : ℤ) := (primInvIdeal_amb_iff hD hinv).mp hPamb
      refine ⟨⟨(a, c), ⟨hinv, hdvd⟩⟩, ?_⟩
      dsimp only [f]
      rw [QuotientGroup.eq]
      refine ⟨q, hq, ?_⟩
      change (primInvIdeal hD hinv)⁻¹ * I = _
      rw [hIeq, mul_left_comm, inv_mul_cancel, mul_one]
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), card_ambPair hD]

def Tor2 (D : ℕ) : Subgroup (OMA.S_mo_245276.OrderPicardGroup D) where
  carrier := {c | c ^ 2 = 1}
  mul_mem' {a b} ha hb := by
    obtain ⟨I, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨J, rfl⟩ := QuotientGroup.mk_surjective b
    show (QuotientGroup.mk I * QuotientGroup.mk J : OMA.S_mo_245276.OrderPicardGroup D) ^ 2 = 1
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, mul_pow, QuotientGroup.mk_mul,
      QuotientGroup.mk_pow, QuotientGroup.mk_pow]
    have ha' : (QuotientGroup.mk I : OMA.S_mo_245276.OrderPicardGroup D) ^ 2 = 1 := ha
    have hb' : (QuotientGroup.mk J : OMA.S_mo_245276.OrderPicardGroup D) ^ 2 = 1 := hb
    rw [ha', hb']
    exact one_mul (1 : OMA.S_mo_245276.OrderPicardGroup D)
  one_mem' := by show (1 : OMA.S_mo_245276.OrderPicardGroup D) ^ 2 = 1; simp
  inv_mem' {a} ha := by show a⁻¹ ^ 2 = 1; rw [inv_pow, ha, inv_one]

lemma h2_eq_card_tor2 (D : ℕ) : OMA.S_mo_245276.h2 D = Nat.card (Tor2 D) := rfl

def psiPre {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) : AmbFrac hD →* Tor2 D where
  toFun I := ⟨QuotientGroup.mk I.1, by
    show (QuotientGroup.mk I.1 : OMA.S_mo_245276.OrderPicardGroup D) ^ 2 = 1
    rw [sq, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    obtain ⟨q, hq, hmul⟩ := invFrac_mul_conj_rat hD I.1
    have hI2 : I.1 * I.1 = OMA.S_mo_245276.principalFracIdealHom D (ratUnit q hq.ne') := by
      have hIa : conjInv hD I.1 = I.1 := I.2
      rwa [hIa] at hmul
    exact ⟨ratUnit q hq.ne', hI2.symm⟩⟩
  map_one' := by apply Subtype.ext; rfl
  map_mul' x y := by apply Subtype.ext; rfl

def psiHom {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    (AmbFrac hD ⧸ QSubgroup hD) →* Tor2 D :=
  QuotientGroup.lift (QSubgroup hD) (psiPre hD) (by
    rintro I ⟨q, hq, hI⟩
    apply Subtype.ext
    show (QuotientGroup.mk I.1 : OMA.S_mo_245276.OrderPicardGroup D) = 1
    rw [QuotientGroup.eq_one_iff]
    exact ⟨ratUnit q hq.ne', hI.symm⟩)

lemma hilbert90 {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (u : (K_fld D)ˣ)
    (hnorm : normR hD (u : K_fld D) = 1) :
    ∃ θ : (K_fld D)ˣ, conjK hD (θ : K_fld D) = (u : K_fld D) * (θ : K_fld D) := by
  have hmul : (u : K_fld D) * conjK hD (u : K_fld D) = 1 := by
    apply emb_injective
    rw [map_mul, map_one]
    exact hnorm
  by_cases hm1 : (u : K_fld D) = -1
  · let δ : R_ord D := quadMk hD (-((D % 2 : ℕ) : ℤ)) 2
    have hδ_val : (δ : ℝ) = Real.sqrt (D : ℝ) := by
      simp only [δ, quadMk, omega, OMA.S_mo_245276.quadGen, Int.cast_neg, Int.cast_natCast,
        Int.cast_ofNat]
      ring
    have hδ0 : δ ≠ 0 := by
      intro h0
      have hR : Real.sqrt (D : ℝ) = 0 := by rw [← hδ_val, h0]; rfl
      have hpos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD.1)
      linarith
    have hδK0 : algebraMap (R_ord D) (K_fld D) δ ≠ 0 := fun h =>
      hδ0 (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    have hconjδ : quadConj hD δ = -δ := by
      apply Subtype.ext
      rw [quadConj_val hD, NegMemClass.coe_neg, hδ_val]
      have hcoord : quadCoord hD δ = (-((D % 2 : ℕ) : ℤ), 2) := quadCoord_quadMk hD _ _
      rw [hcoord]; dsimp only; push_cast; ring
    refine ⟨Units.mk0 (algebraMap (R_ord D) (K_fld D) δ) hδK0, ?_⟩
    simp only [Units.val_mk0, hm1, conjK_algebraMap hD, hconjδ, map_neg, neg_mul, one_mul]
  · have hθ0 : (1 : K_fld D) + (u⁻¹ : (K_fld D)ˣ) ≠ 0 := by
      intro h0
      apply hm1
      have h1 : ((u⁻¹ : (K_fld D)ˣ) : K_fld D) = -1 := by linear_combination h0
      have h2 := congrArg ((u : K_fld D) * ·) h1
      rw [Units.mul_inv] at h2
      linear_combination h2
    refine ⟨Units.mk0 (1 + ((u⁻¹ : (K_fld D)ˣ) : K_fld D)) hθ0, ?_⟩
    simp only [Units.val_mk0, map_add, map_one]
    have hcu : conjK hD (u : K_fld D) = ((u⁻¹ : (K_fld D)ˣ) : K_fld D) := by
      apply mul_left_cancel₀ u.ne_zero
      rw [hmul, Units.mul_inv]
    have hcui : conjK hD ((u⁻¹ : (K_fld D)ˣ) : K_fld D) = (u : K_fld D) := by
      rw [← hcu, conjK_invol hD]
    rw [hcui]
    have : (u : K_fld D) * (1 + ((u⁻¹ : (K_fld D)ˣ) : K_fld D)) =
        (u : K_fld D) + (u : K_fld D) * ((u⁻¹ : (K_fld D)ˣ) : K_fld D) := by ring
    rw [this, Units.mul_inv, add_comm]

lemma unit_of_principal_eq {D : ℕ} {α β : (K_fld D)ˣ}
    (h : OMA.S_mo_245276.principalFracIdealHom D α = OMA.S_mo_245276.principalFracIdealHom D β) :
    ∃ u : (R_ord D)ˣ, (β : K_fld D) = algebraMap (R_ord D) (K_fld D) (u : R_ord D) * (α : K_fld D) := by
  have hval : FractionalIdeal.spanSingleton (R_ord D)⁰ (α : K_fld D) =
      FractionalIdeal.spanSingleton (R_ord D)⁰ (β : K_fld D) := congrArg Units.val h
  have h1 : (α : K_fld D)⁻¹ * (β : K_fld D) ∈ (1 : FractionalIdeal (R_ord D)⁰ (K_fld D)) := by
    have hm : (β : K_fld D) ∈ FractionalIdeal.spanSingleton (R_ord D)⁰ (α : K_fld D) := by
      rw [hval]; exact FractionalIdeal.mem_spanSingleton_self _ _
    rw [FractionalIdeal.mem_spanSingleton] at hm
    rcases hm with ⟨r, hr⟩
    rw [FractionalIdeal.mem_one_iff]
    refine ⟨r, ?_⟩
    rw [← hr, Algebra.smul_def, mul_left_comm, inv_mul_cancel₀ α.ne_zero, mul_one]
  have h2 : (β : K_fld D)⁻¹ * (α : K_fld D) ∈ (1 : FractionalIdeal (R_ord D)⁰ (K_fld D)) := by
    have hm : (α : K_fld D) ∈ FractionalIdeal.spanSingleton (R_ord D)⁰ (β : K_fld D) := by
      rw [← hval]; exact FractionalIdeal.mem_spanSingleton_self _ _
    rw [FractionalIdeal.mem_spanSingleton] at hm
    rcases hm with ⟨r, hr⟩
    rw [FractionalIdeal.mem_one_iff]
    refine ⟨r, ?_⟩
    rw [← hr, Algebra.smul_def, mul_left_comm, inv_mul_cancel₀ β.ne_zero, mul_one]
  rw [FractionalIdeal.mem_one_iff] at h1 h2
  rcases h1 with ⟨r₁, hr₁⟩
  rcases h2 with ⟨r₂, hr₂⟩
  have hmul : r₁ * r₂ = 1 := by
    apply IsFractionRing.injective (R_ord D) (K_fld D)
    rw [map_mul, map_one, hr₁, hr₂]
    field_simp [α.ne_zero, β.ne_zero]
  refine ⟨⟨r₁, r₂, hmul, by rw [mul_comm, hmul]⟩, ?_⟩
  change (β : K_fld D) = algebraMap (R_ord D) (K_fld D) r₁ * (α : K_fld D)
  rw [hr₁, mul_comm, mul_inv_cancel_left₀ α.ne_zero]

lemma unit_zpow_unique {D : ℕ} (_hD : OMA.S_mo_245276.IsQuadDisc D)
    {η₀ : (R_ord D)ˣ} (hgt : 1 < ((η₀ : R_ord D) : ℝ))
    {s₁ s₂ : Bool} {k₁ k₂ : ℤ}
    (heq : (if s₁ then (-1 : (R_ord D)ˣ) else 1) * η₀ ^ k₁ =
           (if s₂ then (-1 : (R_ord D)ˣ) else 1) * η₀ ^ k₂) :
    s₁ = s₂ ∧ k₁ = k₂ := by
  have hcoe_zpow : ∀ m : ℤ,
      (((η₀ ^ m : (R_ord D)ˣ) : R_ord D) : ℝ) = (((η₀ : R_ord D) : ℝ)) ^ m := by
    intro m
    let f : (R_ord D)ˣ →* ℝˣ := Units.map (R_ord D).subtype.toMonoidHom
    change ((f (η₀ ^ m) : ℝˣ) : ℝ) = _
    rw [map_zpow, Units.val_zpow_eq_zpow_val]; rfl
  have hR : (if s₁ then (-1 : ℝ) else 1) * ((η₀ : R_ord D) : ℝ) ^ k₁ =
      (if s₂ then (-1 : ℝ) else 1) * ((η₀ : R_ord D) : ℝ) ^ k₂ := by
    have h1 := congrArg (fun u : (R_ord D)ˣ => ((u : R_ord D) : ℝ)) heq
    simp only [Units.val_mul, Subring.coe_mul, hcoe_zpow] at h1
    cases s₁ <;> cases s₂ <;> simpa using h1
  have hpos1 : 0 < ((η₀ : R_ord D) : ℝ) ^ k₁ := zpow_pos (by linarith) k₁
  have hpos2 : 0 < ((η₀ : R_ord D) : ℝ) ^ k₂ := zpow_pos (by linarith) k₂
  have hs : s₁ = s₂ := by
    cases s₁ <;> cases s₂
    · rfl
    · simp at hR; linarith
    · simp at hR; linarith
    · rfl
  subst hs
  have hpow : ((η₀ : R_ord D) : ℝ) ^ (k₁ - k₂) = 1 := by
    rw [zpow_sub₀ (by linarith : ((η₀ : R_ord D) : ℝ) ≠ 0), div_eq_one_iff_eq hpos2.ne']
    cases s₁ <;> simp at hR <;> linarith
  have hk : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · have : ((η₀ : R_ord D) : ℝ) ^ (k₁ - k₂) < 1 := by
        have hpos : 0 < k₂ - k₁ := by omega
        have hgt1 : 1 < ((η₀ : R_ord D) : ℝ) ^ (k₂ - k₁) := one_lt_zpow₀ hgt hpos
        have hinv : ((η₀ : R_ord D) : ℝ) ^ (k₁ - k₂) = (((η₀ : R_ord D) : ℝ) ^ (k₂ - k₁))⁻¹ := by
          rw [← zpow_neg, neg_sub]
        rw [hinv]
        exact inv_lt_one_of_one_lt₀ hgt1
      linarith
    · have hgt1 : 1 < ((η₀ : R_ord D) : ℝ) ^ (k₁ - k₂) := one_lt_zpow₀ hgt (by omega)
      linarith
  exact ⟨rfl, hk⟩

lemma quadNorm_unit_zpow {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (u : (R_ord D)ˣ) (k : ℤ) :
    quadNorm hD ((u ^ k : (R_ord D)ˣ) : R_ord D) =
      if quadNorm hD u.val = -1 ∧ k % 2 ≠ 0 then -1 else 1 := by
  have hnorm : quadNorm hD u.val = 1 ∨ quadNorm hD u.val = -1 :=
    (isUnit_quadOrder_iff hD u.val).mp ⟨u, rfl⟩
  let nh : (R_ord D)ˣ →* ℤˣ :=
    { toFun := fun v => if quadNorm hD v.val = 1 then 1 else -1
      map_one' := by simp [quadNorm_one hD]
      map_mul' := fun x y => by
        have hx := (isUnit_quadOrder_iff hD x.val).mp ⟨x, rfl⟩
        have hy := (isUnit_quadOrder_iff hD y.val).mp ⟨y, rfl⟩
        rcases hx with hx | hx <;> rcases hy with hy | hy <;>
          simp [quadNorm_mul hD, hx, hy] }
  have hnh : ∀ v : (R_ord D)ˣ, ((nh v : ℤˣ) : ℤ) = quadNorm hD v.val := fun v => by
    rcases (isUnit_quadOrder_iff hD v.val).mp ⟨v, rfl⟩ with h | h <;> simp [nh, h]
  rw [← hnh (u ^ k), map_zpow]
  rcases hnorm with h1 | hm1
  · have hnhu : nh u = 1 := by simp [nh, h1]
    rw [hnhu, one_zpow]; simp [h1]
  · have hnhu : nh u = -1 := by simp [nh, hm1]
    rw [hnhu]
    by_cases hodd : k % 2 ≠ 0
    · have hk : k = 2 * (k / 2) + 1 := by omega
      rw [hk, zpow_add, zpow_mul, show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide, one_zpow, one_mul, zpow_one]
      simp [hm1]
    · have hk : k = 2 * (k / 2) := by omega
      rw [hk, zpow_mul, show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide, one_zpow]
      simp [hm1]

lemma quadNorm_sign_unit {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (s : Bool) :
    quadNorm hD ((if s then (-1 : (R_ord D)ˣ) else 1 : (R_ord D)ˣ) : R_ord D) = 1 := by
  cases s
  · simpa using quadNorm_one hD
  · simpa [Int.cast_neg, Int.cast_one] using quadNorm_intCast hD (-1)

lemma quadConj_unit_mul_inv {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (v : (R_ord D)ˣ) :
    Units.map (quadConjEquiv hD).toMonoidHom v * v⁻¹ =
      (if quadNorm hD v.val = -1 then (-1 : (R_ord D)ˣ) else 1) * v ^ (-2 : ℤ) := by
  apply Units.ext
  have hmul : v.val * quadConj hD v.val = (quadNorm hD v.val : R_ord D) :=
    (quadNorm_eq_mul_conj_R hD v.val).symm
  have hcv : Units.map (quadConjEquiv hD).toMonoidHom v =
      (if quadNorm hD v.val = -1 then (-1 : (R_ord D)ˣ) else 1) * v⁻¹ := by
    apply Units.ext
    rcases (isUnit_quadOrder_iff hD v.val).mp ⟨v, rfl⟩ with h1 | hm1
    · rw [if_neg (by omega), one_mul]
      apply mul_left_cancel₀ v.ne_zero
      change v.val * quadConj hD v.val = v.val * v.inv
      rw [hmul, h1, v.val_inv]; simp
    · rw [if_pos hm1]
      apply mul_left_cancel₀ v.ne_zero
      change v.val * quadConj hD v.val = v.val * (-1 * v.inv)
      rw [hmul, hm1, neg_one_mul, mul_neg, v.val_inv]; simp
  rw [hcv]
  have : (v⁻¹ : (R_ord D)ˣ) * v⁻¹ = v ^ (-2 : ℤ) := by group
  rw [mul_assoc, this]

def hasNegUnit {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) : Prop :=
  ∃ u : (R_ord D)ˣ, quadNorm hD u.val = -1

lemma ker_psi_extract {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x : (psiHom hD).ker) :
    ∃ (I : AmbFrac hD) (α : (K_fld D)ˣ) (u : (R_ord D)ˣ),
      QuotientGroup.mk I = x.1 ∧
      I.1 = OMA.S_mo_245276.principalFracIdealHom D α ∧
      conjK hD (α : K_fld D) = algebraMap (R_ord D) (K_fld D) (u : R_ord D) * (α : K_fld D) ∧
      quadNorm hD u.val = 1 := by
  obtain ⟨I, hI⟩ := QuotientGroup.mk_surjective x.1
  have hker : psiHom hD (QuotientGroup.mk I) = 1 := hI.symm ▸ x.2
  have hpr : I.1 ∈ (OMA.S_mo_245276.principalFracIdealHom D).range := by
    have h1 : (QuotientGroup.mk I.1 : OMA.S_mo_245276.OrderPicardGroup D) = 1 :=
      congrArg Subtype.val hker
    exact (QuotientGroup.eq_one_iff _).mp h1
  rcases hpr with ⟨α, hα⟩
  have hconj : OMA.S_mo_245276.principalFracIdealHom D α =
      OMA.S_mo_245276.principalFracIdealHom D (Units.map (conjK hD).toMonoidHom α) := by
    rw [← conjInv_principal hD, hα, I.2]
  obtain ⟨u, hu⟩ := unit_of_principal_eq hconj
  have hnorm : quadNorm hD u.val = 1 := by
    have hR : (quadNorm hD u.val : ℝ) = 1 := by
      have h1 := congrArg (normR hD) hu
      rw [map_mul, normR_algebraMap hD] at h1
      change normR hD (conjK hD (α : K_fld D)) = _ at h1
      rw [normR_conjK hD] at h1
      have hα0 : normR hD (α : K_fld D) ≠ 0 := fun h => α.ne_zero ((normR_eq_zero_iff hD _).mp h)
      exact mul_right_cancel₀ hα0 (by linarith)
    exact_mod_cast hR
  exact ⟨I, α, u, hI, hα.symm, hu, hnorm⟩

lemma ker_psi_eq_iff {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    {I₁ I₂ : AmbFrac hD} {α₁ α₂ : (K_fld D)ˣ} {u₁ u₂ : (R_ord D)ˣ}
    (h₁ : I₁.1 = OMA.S_mo_245276.principalFracIdealHom D α₁)
    (h₂ : I₂.1 = OMA.S_mo_245276.principalFracIdealHom D α₂)
    (hc₁ : conjK hD (α₁ : K_fld D) = algebraMap (R_ord D) (K_fld D) (u₁ : R_ord D) * (α₁ : K_fld D))
    (hc₂ : conjK hD (α₂ : K_fld D) = algebraMap (R_ord D) (K_fld D) (u₂ : R_ord D) * (α₂ : K_fld D)) :
    (QuotientGroup.mk I₁ : AmbFrac hD ⧸ QSubgroup hD) = QuotientGroup.mk I₂ ↔
      ∃ v : (R_ord D)ˣ, u₁ * u₂⁻¹ = Units.map (quadConjEquiv hD).toMonoidHom v * v⁻¹ := by
  constructor
  · intro heq
    rw [QuotientGroup.eq] at heq
    rcases heq with ⟨q, hq, hqeq⟩
    have hpr : OMA.S_mo_245276.principalFracIdealHom D (α₁⁻¹ * α₂) =
        OMA.S_mo_245276.principalFracIdealHom D (ratUnit q hq.ne') := by
      rw [map_mul, map_inv, ← h₁, ← h₂]; exact hqeq
    obtain ⟨v, hv⟩ := unit_of_principal_eq hpr.symm
    have hcv : conjK hD ((α₁⁻¹ * α₂ : (K_fld D)ˣ) : K_fld D) =
        algebraMap (R_ord D) (K_fld D) ((u₁⁻¹ * u₂ : (R_ord D)ˣ) : R_ord D) *
          ((α₁⁻¹ * α₂ : (K_fld D)ˣ) : K_fld D) := by
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hc₁, hc₂]
      have hu1K : algebraMap (R_ord D) (K_fld D) (u₁ : R_ord D) ≠ 0 := fun h =>
        u₁.ne_zero (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
      have hu1inv : algebraMap (R_ord D) (K_fld D) ((u₁⁻¹ : (R_ord D)ˣ) : R_ord D) =
          (algebraMap (R_ord D) (K_fld D) (u₁ : R_ord D))⁻¹ := by
        apply mul_right_cancel₀ hu1K
        rw [← map_mul, Units.inv_mul, map_one, inv_mul_cancel₀ hu1K]
      rw [hu1inv]
      field_simp [hu1K, α₁.ne_zero, α₂.ne_zero]
    have hcv2 : conjK hD ((α₁⁻¹ * α₂ : (K_fld D)ˣ) : K_fld D) =
        algebraMap (R_ord D) (K_fld D) (quadConj hD (v : R_ord D)) *
          ((ratUnit q hq.ne' : (K_fld D)ˣ) : K_fld D) := by
      rw [hv, map_mul, conjK_algebraMap hD]
      have hcq : conjK hD ((ratUnit q hq.ne' : (K_fld D)ˣ) : K_fld D) =
          ((ratUnit q hq.ne' : (K_fld D)ˣ) : K_fld D) := by
        change conjK hD (q : K_fld D) = (q : K_fld D); simp
      rw [hcq]
    have hv_eq : algebraMap (R_ord D) (K_fld D) ((u₁⁻¹ * u₂ : (R_ord D)ˣ) : R_ord D) *
        algebraMap (R_ord D) (K_fld D) (v : R_ord D) =
        algebraMap (R_ord D) (K_fld D) (quadConj hD (v : R_ord D)) := by
      have h1 := hcv.symm.trans hcv2
      rw [hv, ← mul_assoc] at h1
      exact mul_right_cancel₀ (ratUnit q hq.ne').ne_zero h1
    have hu_rel : (u₁⁻¹ * u₂) * v = Units.map (quadConjEquiv hD).toMonoidHom v := by
      apply Units.ext
      apply IsFractionRing.injective (R_ord D) (K_fld D)
      change algebraMap (R_ord D) (K_fld D) (((u₁⁻¹ * u₂ : (R_ord D)ˣ) : R_ord D) * (v : R_ord D)) =
        algebraMap (R_ord D) (K_fld D) (quadConj hD (v : R_ord D))
      rw [map_mul]
      exact hv_eq
    refine ⟨v⁻¹, ?_⟩
    have h1 : u₁⁻¹ * u₂ = Units.map (quadConjEquiv hD).toMonoidHom v * v⁻¹ :=
      eq_mul_inv_of_mul_eq hu_rel
    have h2 := congrArg Inv.inv h1
    simp only [mul_inv_rev, inv_inv] at h2
    rw [map_inv, inv_inv, mul_comm u₁, h2, mul_comm]
  · rintro ⟨v, hv⟩
    let z : (K_fld D)ˣ := Units.map (algebraMap (R_ord D) (K_fld D)).toMonoidHom v⁻¹ * α₁ * α₂⁻¹
    have hcz : conjK hD (z : K_fld D) = (z : K_fld D) := by
      have hcv : algebraMap (R_ord D) (K_fld D) ((Units.map (quadConjEquiv hD).toMonoidHom v : (R_ord D)ˣ) : R_ord D) *
          (algebraMap (R_ord D) (K_fld D) (v : R_ord D))⁻¹ =
          algebraMap (R_ord D) (K_fld D) (u₁ : R_ord D) *
          (algebraMap (R_ord D) (K_fld D) (u₂ : R_ord D))⁻¹ := by
        have h1 := congrArg (fun w : (R_ord D)ˣ => algebraMap (R_ord D) (K_fld D) w.val) hv
        have hinv : ∀ w : (R_ord D)ˣ, algebraMap (R_ord D) (K_fld D) ((w⁻¹ : (R_ord D)ˣ) : R_ord D) =
            (algebraMap (R_ord D) (K_fld D) (w : R_ord D))⁻¹ := fun w => by
          have hw0 : algebraMap (R_ord D) (K_fld D) (w : R_ord D) ≠ 0 := fun h =>
            w.ne_zero (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
          apply mul_right_cancel₀ hw0
          rw [← map_mul, Units.inv_mul, map_one, inv_mul_cancel₀ hw0]
        simp only [Units.val_mul, map_mul, hinv] at h1
        exact h1.symm
      have hv0 : algebraMap (R_ord D) (K_fld D) (v : R_ord D) ≠ 0 := fun h =>
        v.ne_zero (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
      have hu20 : algebraMap (R_ord D) (K_fld D) (u₂ : R_ord D) ≠ 0 := fun h =>
        u₂.ne_zero (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
      have hvinv : algebraMap (R_ord D) (K_fld D) ((v⁻¹ : (R_ord D)ˣ) : R_ord D) =
          (algebraMap (R_ord D) (K_fld D) (v : R_ord D))⁻¹ := by
        apply mul_right_cancel₀ hv0
        rw [← map_mul, Units.inv_mul, map_one, inv_mul_cancel₀ hv0]
      have hconj_vinv : conjK hD ((algebraMap (R_ord D) (K_fld D) (v : R_ord D))⁻¹) =
          (algebraMap (R_ord D) (K_fld D) ((Units.map (quadConjEquiv hD).toMonoidHom v : (R_ord D)ˣ) : R_ord D))⁻¹ := by
        rw [map_inv₀, conjK_algebraMap hD]; rfl
      have hv_val : ((Units.map (algebraMap (R_ord D) (K_fld D)).toMonoidHom v⁻¹ : (K_fld D)ˣ) : K_fld D) =
          (algebraMap (R_ord D) (K_fld D) (v : R_ord D))⁻¹ := by
        change algebraMap (R_ord D) (K_fld D) ((v⁻¹ : (R_ord D)ˣ) : R_ord D) = _
        exact hvinv
      simp only [z, Units.val_mul, Units.val_inv_eq_inv_val, hv_val, map_mul, map_inv₀,
        hconj_vinv, hc₁, hc₂]
      have hcv0 : algebraMap (R_ord D) (K_fld D) ((Units.map (quadConjEquiv hD).toMonoidHom v : (R_ord D)ˣ) : R_ord D) ≠ 0 := by
        intro h
        exact (Units.map (quadConjEquiv hD).toMonoidHom v).ne_zero
          (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
      have h1 : algebraMap (R_ord D) (K_fld D) ((Units.map (quadConjEquiv hD).toMonoidHom v : (R_ord D)ˣ) : R_ord D) *
          algebraMap (R_ord D) (K_fld D) (u₂ : R_ord D) =
          algebraMap (R_ord D) (K_fld D) (u₁ : R_ord D) * algebraMap (R_ord D) (K_fld D) (v : R_ord D) := by
        have h2 := congrArg (· * algebraMap (R_ord D) (K_fld D) (v : R_ord D) *
          algebraMap (R_ord D) (K_fld D) (u₂ : R_ord D)) hcv
        have hL : algebraMap (R_ord D) (K_fld D) ((Units.map (quadConjEquiv hD).toMonoidHom v : (R_ord D)ˣ) : R_ord D) *
            (algebraMap (R_ord D) (K_fld D) (v : R_ord D))⁻¹ * algebraMap (R_ord D) (K_fld D) (v : R_ord D) *
            algebraMap (R_ord D) (K_fld D) (u₂ : R_ord D) =
            algebraMap (R_ord D) (K_fld D) ((Units.map (quadConjEquiv hD).toMonoidHom v : (R_ord D)ˣ) : R_ord D) *
            algebraMap (R_ord D) (K_fld D) (u₂ : R_ord D) := by
          field_simp [hv0]
        have hR : algebraMap (R_ord D) (K_fld D) (u₁ : R_ord D) *
            (algebraMap (R_ord D) (K_fld D) (u₂ : R_ord D))⁻¹ * algebraMap (R_ord D) (K_fld D) (v : R_ord D) *
            algebraMap (R_ord D) (K_fld D) (u₂ : R_ord D) =
            algebraMap (R_ord D) (K_fld D) (u₁ : R_ord D) * algebraMap (R_ord D) (K_fld D) (v : R_ord D) := by
          field_simp [hu20]
        rw [hL, hR] at h2
        exact h2
      field_simp [hv0, hcv0, hu20, α₁.ne_zero, α₂.ne_zero]
      linear_combination -h1
    obtain ⟨q, hq⟩ := (conjK_fixed_iff hD (z : K_fld D)).mp hcz
    have hq0 : q ≠ 0 := fun h0 => z.ne_zero (by rw [hq, h0, map_zero])
    let qabs : ℚ := |q|⁻¹
    have hqabs_pos : 0 < qabs := inv_pos.mpr (abs_pos.mpr hq0)
    rw [QuotientGroup.eq]
    refine ⟨qabs, hqabs_pos, ?_⟩
    change I₁.1⁻¹ * I₂.1 = OMA.S_mo_245276.principalFracIdealHom D (ratUnit qabs hqabs_pos.ne')
    rw [h₁, h₂, ← map_inv, ← map_mul]
    have heq_pr : OMA.S_mo_245276.principalFracIdealHom D (α₁⁻¹ * α₂) =
        OMA.S_mo_245276.principalFracIdealHom D (ratUnit qabs hqabs_pos.ne') := by
      have hz_eq : ((α₁⁻¹ * α₂ : (K_fld D)ˣ) : K_fld D) =
          algebraMap (R_ord D) (K_fld D) (((if 0 < q then v⁻¹ else -v⁻¹ : (R_ord D)ˣ) : R_ord D)) *
            ((ratUnit qabs hqabs_pos.ne' : (K_fld D)ˣ) : K_fld D) := by
        have hv0 : algebraMap (R_ord D) (K_fld D) (v : R_ord D) ≠ 0 := fun h =>
          v.ne_zero (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
        have hvinv : algebraMap (R_ord D) (K_fld D) ((v⁻¹ : (R_ord D)ˣ) : R_ord D) =
            (algebraMap (R_ord D) (K_fld D) (v : R_ord D))⁻¹ := by
          apply mul_right_cancel₀ hv0
          rw [← map_mul, Units.inv_mul, map_one, inv_mul_cancel₀ hv0]
        have hv_val : ((Units.map (algebraMap (R_ord D) (K_fld D)).toMonoidHom v⁻¹ : (K_fld D)ˣ) : K_fld D) =
            (algebraMap (R_ord D) (K_fld D) (v : R_ord D))⁻¹ := by
          change algebraMap (R_ord D) (K_fld D) ((v⁻¹ : (R_ord D)ˣ) : R_ord D) = _
          exact hvinv
        have hqeq : (z : K_fld D) = algebraMap ℚ (K_fld D) q := hq
        simp only [z, Units.val_mul, Units.val_inv_eq_inv_val, hv_val] at hqeq
        have hα : (α₁ : K_fld D)⁻¹ * (α₂ : K_fld D) =
            (algebraMap (R_ord D) (K_fld D) (v : R_ord D))⁻¹ * (algebraMap ℚ (K_fld D) q)⁻¹ := by
          have hqK0 : algebraMap ℚ (K_fld D) q ≠ 0 := ratCast_K_ne_zero hq0
          apply mul_left_cancel₀ (mul_ne_zero α₁.ne_zero (mul_ne_zero hv0 hqK0))
          have h1 : (algebraMap (R_ord D) (K_fld D) (v : R_ord D))⁻¹ * (α₁ : K_fld D) * (α₂ : K_fld D)⁻¹ =
              algebraMap ℚ (K_fld D) q := hqeq
          have h2 : (α₁ : K_fld D) * (algebraMap (R_ord D) (K_fld D) (v : R_ord D) * algebraMap ℚ (K_fld D) q) *
              ((α₁ : K_fld D)⁻¹ * (α₂ : K_fld D)) =
              algebraMap (R_ord D) (K_fld D) (v : R_ord D) * algebraMap ℚ (K_fld D) q * (α₂ : K_fld D) := by
            field_simp [α₁.ne_zero]
          have h3 : (α₁ : K_fld D) * (algebraMap (R_ord D) (K_fld D) (v : R_ord D) * algebraMap ℚ (K_fld D) q) *
              ((algebraMap (R_ord D) (K_fld D) (v : R_ord D))⁻¹ * (algebraMap ℚ (K_fld D) q)⁻¹) =
              (α₁ : K_fld D) := by
            field_simp [hv0, hqK0]
          rw [h2, h3, ← h1]
          field_simp [hv0, α₂.ne_zero]
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, ratUnit, Units.val_mk0, qabs]
        rw [hα]
        by_cases hqp : 0 < q
        · rw [if_pos hqp, hvinv, abs_of_pos hqp, map_inv₀]
        · have hqn : q < 0 := lt_of_le_of_ne (le_of_not_gt hqp) hq0
          rw [if_neg hqp, Units.val_neg, map_neg, hvinv, abs_of_neg hqn, inv_neg, map_neg,
            map_inv₀, neg_mul_neg]
      ext1
      change FractionalIdeal.spanSingleton (R_ord D)⁰ ((α₁⁻¹ * α₂ : (K_fld D)ˣ) : K_fld D) =
        FractionalIdeal.spanSingleton (R_ord D)⁰ ((ratUnit qabs hqabs_pos.ne' : (K_fld D)ˣ) : K_fld D)
      rw [hz_eq, ← FractionalIdeal.spanSingleton_mul_spanSingleton]
      have hu1 : FractionalIdeal.spanSingleton (R_ord D)⁰
          (algebraMap (R_ord D) (K_fld D) (((if 0 < q then v⁻¹ else -v⁻¹ : (R_ord D)ˣ) : R_ord D))) = 1 := by
        rw [← FractionalIdeal.coeIdeal_span_singleton,
          Ideal.span_singleton_eq_top.mpr (Units.isUnit _), FractionalIdeal.coeIdeal_top]
      rw [hu1, one_mul]
    exact heq_pr

lemma ker_psi_of_unit {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (u : (R_ord D)ˣ)
    (hnorm : quadNorm hD u.val = 1) :
    ∃ (I : AmbFrac hD) (α : (K_fld D)ˣ),
      I.1 = OMA.S_mo_245276.principalFracIdealHom D α ∧
      conjK hD (α : K_fld D) = algebraMap (R_ord D) (K_fld D) (u : R_ord D) * (α : K_fld D) ∧
      (QuotientGroup.mk I : AmbFrac hD ⧸ QSubgroup hD) ∈ (psiHom hD).ker := by
  let uK : (K_fld D)ˣ := Units.map (algebraMap (R_ord D) (K_fld D)).toMonoidHom u
  have huK_norm : normR hD (uK : K_fld D) = 1 := by
    change normR hD (algebraMap (R_ord D) (K_fld D) u.val) = 1
    rw [normR_algebraMap hD, hnorm]; norm_num
  obtain ⟨α, hα⟩ := hilbert90 hD uK huK_norm
  have hIamb : conjInv hD (OMA.S_mo_245276.principalFracIdealHom D α) =
      OMA.S_mo_245276.principalFracIdealHom D α := by
    ext1
    change conjFrac hD (FractionalIdeal.spanSingleton (R_ord D)⁰ (α : K_fld D)) =
      FractionalIdeal.spanSingleton (R_ord D)⁰ (α : K_fld D)
    rw [conjFrac_spanSingleton hD, hα]
    change FractionalIdeal.spanSingleton (R_ord D)⁰ (algebraMap (R_ord D) (K_fld D) u.val * (α : K_fld D)) = _
    rw [← FractionalIdeal.spanSingleton_mul_spanSingleton, ← FractionalIdeal.coeIdeal_span_singleton,
      Ideal.span_singleton_eq_top.mpr u.isUnit, FractionalIdeal.coeIdeal_top, one_mul]
  let I : AmbFrac hD := ⟨OMA.S_mo_245276.principalFracIdealHom D α, hIamb⟩
  refine ⟨I, α, rfl, hα, ?_⟩
  show psiHom hD (QuotientGroup.mk I) = 1
  apply Subtype.ext
  show (QuotientGroup.mk I.1 : OMA.S_mo_245276.OrderPicardGroup D) = 1
  rw [QuotientGroup.eq_one_iff]
  exact ⟨α, rfl⟩

lemma card_ker_psi_of_negUnit {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (hneg : hasNegUnit hD) : Nat.card (psiHom hD).ker = 2 := by
  obtain ⟨η₀, hη₀_gt, hη₀_gen⟩ := exists_fundamental_unit hD
  have hη₀_norm : quadNorm hD η₀.val = -1 := by
    rcases (isUnit_quadOrder_iff hD η₀.val).mp ⟨η₀, rfl⟩ with h1 | hm1
    · exfalso
      rcases hneg with ⟨u, hu⟩
      obtain ⟨s, k, rfl⟩ := hη₀_gen u
      rw [Units.val_mul, quadNorm_mul hD, quadNorm_sign_unit hD s, one_mul,
        quadNorm_unit_zpow hD, h1] at hu
      simp at hu
    · exact hm1
  obtain ⟨decomp, hdecomp⟩ : ∃ decomp : (R_ord D)ˣ → Bool × ℤ,
      ∀ u, u = (if (decomp u).1 then (-1 : (R_ord D)ˣ) else 1) * η₀ ^ (decomp u).2 :=
    ⟨fun u => (Classical.choose (hη₀_gen u), Classical.choose (Classical.choose_spec (hη₀_gen u))),
     fun u => Classical.choose_spec (Classical.choose_spec (hη₀_gen u))⟩
  have hdecomp_eq : ∀ u s k, u = (if s then (-1 : (R_ord D)ˣ) else 1) * η₀ ^ k → decomp u = (s, k) := by
    intro u s k heq
    have hu := unit_zpow_unique hD hη₀_gt ((hdecomp u).symm.trans heq)
    exact Prod.ext hu.1 hu.2
  have hev_of_norm1 : ∀ u : (R_ord D)ˣ, quadNorm hD u.val = 1 → (decomp u).2 % 2 = 0 := by
    intro u hu
    have hn := congrArg (fun w : (R_ord D)ˣ => quadNorm hD w.val) (hdecomp u)
    rw [hu, Units.val_mul, quadNorm_mul hD, quadNorm_sign_unit hD, one_mul,
      quadNorm_unit_zpow hD, hη₀_norm] at hn
    by_contra hodd
    simp [hodd] at hn
  obtain ⟨f, hf_def⟩ : ∃ f : (psiHom hD).ker → Bool,
      ∀ x : (psiHom hD).ker, ∃ (I : AmbFrac hD) (α : (K_fld D)ˣ) (u : (R_ord D)ˣ),
        QuotientGroup.mk I = x.1 ∧
        I.1 = OMA.S_mo_245276.principalFracIdealHom D α ∧
        conjK hD (α : K_fld D) = algebraMap (R_ord D) (K_fld D) (u : R_ord D) * (α : K_fld D) ∧
        quadNorm hD u.val = 1 ∧
        f x = xor (decomp u).1 (decide (((decomp u).2 / 2) % 2 ≠ 0)) := by
    refine ⟨fun x =>
      let u := Classical.choose (Classical.choose_spec (Classical.choose_spec (ker_psi_extract hD x)))
      xor (decomp u).1 (decide (((decomp u).2 / 2) % 2 ≠ 0)), fun x => ?_⟩
    exact ⟨Classical.choose (ker_psi_extract hD x),
      Classical.choose (Classical.choose_spec (ker_psi_extract hD x)),
      Classical.choose (Classical.choose_spec (Classical.choose_spec (ker_psi_extract hD x))),
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ker_psi_extract hD x)))).1,
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ker_psi_extract hD x)))).2.1,
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ker_psi_extract hD x)))).2.2.1,
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ker_psi_extract hD x)))).2.2.2,
      rfl⟩
  have hf_val : ∀ (x : (psiHom hD).ker) (I : AmbFrac hD) (α : (K_fld D)ˣ) (u : (R_ord D)ˣ),
      QuotientGroup.mk I = x.1 →
      I.1 = OMA.S_mo_245276.principalFracIdealHom D α →
      conjK hD (α : K_fld D) = algebraMap (R_ord D) (K_fld D) (u : R_ord D) * (α : K_fld D) →
      f x = xor (decomp u).1 (decide (((decomp u).2 / 2) % 2 ≠ 0)) := by
    intro x I α u hI hα hc
    obtain ⟨I₀, α₀, u₀, hI₀, hα₀, hc₀, hn₀, hfx⟩ := hf_def x
    have heqQ : (QuotientGroup.mk I₀ : AmbFrac hD ⧸ QSubgroup hD) = QuotientGroup.mk I :=
      hI₀.trans hI.symm
    obtain ⟨v, hv⟩ := (ker_psi_eq_iff hD hα₀ hα hc₀ hc).mp heqQ
    have hnorm_u : quadNorm hD u.val = 1 := by
      have hR : (quadNorm hD u.val : ℝ) = 1 := by
        have h2 := congrArg (normR hD) hc
        rw [map_mul, normR_algebraMap hD] at h2
        change normR hD (conjK hD (α : K_fld D)) = _ at h2
        rw [normR_conjK hD] at h2
        exact mul_right_cancel₀ (fun h => α.ne_zero ((normR_eq_zero_iff hD _).mp h)) (by linarith)
      exact_mod_cast hR
    have hev_u : (decomp u).2 % 2 = 0 := hev_of_norm1 u hnorm_u
    rw [quadConj_unit_mul_inv hD v] at hv
    obtain ⟨sv, n, hveq⟩ := hη₀_gen v
    have hv_norm : quadNorm hD v.val = if n % 2 ≠ 0 then -1 else 1 := by
      rw [hveq, Units.val_mul, quadNorm_mul hD, quadNorm_sign_unit hD, one_mul,
        quadNorm_unit_zpow hD, hη₀_norm]
      simp
    have hv_sq : v ^ (-2 : ℤ) = η₀ ^ (-2 * n) := by
      rw [hveq, mul_zpow]
      have hs2 : (if sv then (-1 : (R_ord D)ˣ) else 1) ^ (-2 : ℤ) = 1 := by
        cases sv <;> simp [show (-1 : (R_ord D)ˣ) ^ (-2 : ℤ) = 1 by
          rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]; simp]
      rw [hs2, one_mul, ← zpow_mul, mul_comm]
    rcases hdu : decomp u with ⟨su, ku⟩
    have hev_u' : ku % 2 = 0 := by rw [hdu] at hev_u; exact hev_u
    have hu_eq : u = (if su then (-1 : (R_ord D)ˣ) else 1) * η₀ ^ ku := by
      have h1 := hdecomp u; rw [hdu] at h1; exact h1
    have hu0_eq : u₀ = (if xor su (decide (n % 2 ≠ 0)) then (-1 : (R_ord D)ˣ) else 1) *
        η₀ ^ (ku + (-2 * n)) := by
      have h1 : u₀ = ((if quadNorm hD v.val = -1 then (-1 : (R_ord D)ˣ) else 1) * v ^ (-2 : ℤ)) * u :=
        eq_mul_of_mul_inv_eq hv
      rw [h1, hv_norm, hv_sq, hu_eq]
      have hsign_eq : (if (if n % 2 ≠ 0 then (-1 : ℤ) else 1) = -1 then (-1 : (R_ord D)ˣ) else 1) *
          (if su then (-1 : (R_ord D)ˣ) else 1) =
          if xor su (decide (n % 2 ≠ 0)) then (-1 : (R_ord D)ˣ) else 1 := by
        by_cases hn : n % 2 ≠ 0 <;> cases su <;> simp [hn]
      rw [mul_assoc, mul_left_comm (η₀ ^ (-2 * n)), ← mul_assoc, hsign_eq, ← zpow_add, add_comm]
    have hd0 := hdecomp_eq u₀ _ _ hu0_eq
    rw [hfx, hd0]
    dsimp only
    have hdiv : (ku + -2 * n) / 2 = ku / 2 - n := by omega
    rw [hdiv]
    have hiff : ((ku / 2 - n) % 2 ≠ 0) ↔ ¬(((ku / 2) % 2 ≠ 0) ↔ (n % 2 ≠ 0)) := by omega
    by_cases hn : n % 2 ≠ 0 <;> by_cases hm : (ku / 2) % 2 ≠ 0 <;>
      cases su <;> simp [hn, hm, hiff]
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x₁ x₂ heq
      obtain ⟨I₁, α₁, u₁, hI₁, hα₁, hc₁, hn₁⟩ := ker_psi_extract hD x₁
      obtain ⟨I₂, α₂, u₂, hI₂, hα₂, hc₂, hn₂⟩ := ker_psi_extract hD x₂
      rw [hf_val x₁ I₁ α₁ u₁ hI₁ hα₁ hc₁, hf_val x₂ I₂ α₂ u₂ hI₂ hα₂ hc₂] at heq
      have hev1 : (decomp u₁).2 % 2 = 0 := hev_of_norm1 u₁ hn₁
      have hev2 : (decomp u₂).2 % 2 = 0 := hev_of_norm1 u₂ hn₂
      rcases hdu₁ : decomp u₁ with ⟨s₁, k₁⟩
      rcases hdu₂ : decomp u₂ with ⟨s₂, k₂⟩
      rw [hdu₁, hdu₂] at heq; dsimp only at heq
      rw [hdu₁] at hev1; dsimp only at hev1
      rw [hdu₂] at hev2; dsimp only at hev2
      have hu₁ : u₁ = (if s₁ then (-1 : (R_ord D)ˣ) else 1) * η₀ ^ k₁ := by
        have h1 := hdecomp u₁; rw [hdu₁] at h1; exact h1
      have hu₂ : u₂ = (if s₂ then (-1 : (R_ord D)ˣ) else 1) * η₀ ^ k₂ := by
        have h1 := hdecomp u₂; rw [hdu₂] at h1; exact h1
      let n : ℤ := k₂ / 2 - k₁ / 2
      apply Subtype.ext
      rw [← hI₁, ← hI₂, ker_psi_eq_iff hD hα₁ hα₂ hc₁ hc₂]
      refine ⟨η₀ ^ n, ?_⟩
      rw [quadConj_unit_mul_inv hD (η₀ ^ n), quadNorm_unit_zpow hD, hη₀_norm, ← zpow_mul, hu₁, hu₂]
      have hsign : (if s₁ then (-1 : (R_ord D)ˣ) else 1) *
          (if s₂ then (-1 : (R_ord D)ˣ) else 1)⁻¹ =
          if (if True ∧ n % 2 ≠ 0 then (-1 : ℤ) else 1) = -1 then (-1 : (R_ord D)ˣ) else 1 := by
        have hxor : xor s₁ s₂ = decide (n % 2 ≠ 0) := by
          cases s₁ <;> cases s₂ <;>
            by_cases hm1 : (k₁ / 2) % 2 ≠ 0 <;>
            by_cases hm2 : (k₂ / 2) % 2 ≠ 0 <;>
            simp [hm1, hm2] at heq ⊢ <;> omega
        cases s₁ <;> cases s₂ <;> simp at hxor ⊢ <;> simp [hxor]
      have hexp : k₁ - k₂ = n * -2 := by omega
      calc (if s₁ then (-1 : (R_ord D)ˣ) else 1) * η₀ ^ k₁ *
            ((if s₂ then (-1 : (R_ord D)ˣ) else 1) * η₀ ^ k₂)⁻¹
          = ((if s₁ then (-1 : (R_ord D)ˣ) else 1) * (if s₂ then (-1 : (R_ord D)ˣ) else 1)⁻¹) *
            (η₀ ^ k₁ * η₀ ^ (-k₂)) := by
              rw [mul_inv_rev, ← zpow_neg, mul_comm (η₀ ^ (-k₂)), mul_mul_mul_comm]
        _ = (if (if True ∧ n % 2 ≠ 0 then (-1 : ℤ) else 1) = -1 then (-1 : (R_ord D)ˣ) else 1) *
            η₀ ^ (n * -2) := by rw [hsign, ← zpow_add, ← sub_eq_add_neg, hexp]
        _ = _ := by simp
    · intro b
      cases b
      · obtain ⟨I, α, hα, hc, hmem⟩ := ker_psi_of_unit hD 1 (quadNorm_one hD)
        refine ⟨⟨QuotientGroup.mk I, hmem⟩, ?_⟩
        rw [hf_val _ I α 1 rfl hα hc, hdecomp_eq 1 false 0 (by simp)]
        simp
      · obtain ⟨I, α, hα, hc, hmem⟩ := ker_psi_of_unit hD (-1)
          (by simpa [Int.cast_neg, Int.cast_one] using quadNorm_intCast hD (-1))
        refine ⟨⟨QuotientGroup.mk I, hmem⟩, ?_⟩
        rw [hf_val _ I α (-1) rfl hα hc, hdecomp_eq (-1) true 0 (by simp)]
        simp
  rw [Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card, Fintype.card_bool]

lemma card_ker_psi_of_not_negUnit {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (hpos : ¬ hasNegUnit hD) : Nat.card (psiHom hD).ker = 4 := by
  obtain ⟨η₀, hη₀_gt, hη₀_gen⟩ := exists_fundamental_unit hD
  have hall_pos : ∀ u : (R_ord D)ˣ, quadNorm hD u.val = 1 := fun u => by
    rcases (isUnit_quadOrder_iff hD u.val).mp ⟨u, rfl⟩ with h1 | hm1
    · exact h1
    · exact absurd ⟨u, hm1⟩ hpos
  obtain ⟨decomp, hdecomp⟩ : ∃ decomp : (R_ord D)ˣ → Bool × ℤ,
      ∀ u, u = (if (decomp u).1 then (-1 : (R_ord D)ˣ) else 1) * η₀ ^ (decomp u).2 :=
    ⟨fun u => (Classical.choose (hη₀_gen u), Classical.choose (Classical.choose_spec (hη₀_gen u))),
     fun u => Classical.choose_spec (Classical.choose_spec (hη₀_gen u))⟩
  have hdecomp_eq : ∀ u s k, u = (if s then (-1 : (R_ord D)ˣ) else 1) * η₀ ^ k → decomp u = (s, k) := by
    intro u s k heq
    have hu := unit_zpow_unique hD hη₀_gt ((hdecomp u).symm.trans heq)
    exact Prod.ext hu.1 hu.2
  obtain ⟨f, hf_def⟩ : ∃ f : (psiHom hD).ker → Bool × Bool,
      ∀ x : (psiHom hD).ker, ∃ (I : AmbFrac hD) (α : (K_fld D)ˣ) (u : (R_ord D)ˣ),
        QuotientGroup.mk I = x.1 ∧
        I.1 = OMA.S_mo_245276.principalFracIdealHom D α ∧
        conjK hD (α : K_fld D) = algebraMap (R_ord D) (K_fld D) (u : R_ord D) * (α : K_fld D) ∧
        f x = ((decomp u).1, decide ((decomp u).2 % 2 ≠ 0)) := by
    refine ⟨fun x =>
      let u := Classical.choose (Classical.choose_spec (Classical.choose_spec (ker_psi_extract hD x)))
      ((decomp u).1, decide ((decomp u).2 % 2 ≠ 0)), fun x => ?_⟩
    exact ⟨Classical.choose (ker_psi_extract hD x),
      Classical.choose (Classical.choose_spec (ker_psi_extract hD x)),
      Classical.choose (Classical.choose_spec (Classical.choose_spec (ker_psi_extract hD x))),
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ker_psi_extract hD x)))).1,
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ker_psi_extract hD x)))).2.1,
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ker_psi_extract hD x)))).2.2.1,
      rfl⟩
  have hf_val : ∀ (x : (psiHom hD).ker) (I : AmbFrac hD) (α : (K_fld D)ˣ) (u : (R_ord D)ˣ),
      QuotientGroup.mk I = x.1 →
      I.1 = OMA.S_mo_245276.principalFracIdealHom D α →
      conjK hD (α : K_fld D) = algebraMap (R_ord D) (K_fld D) (u : R_ord D) * (α : K_fld D) →
      f x = ((decomp u).1, decide ((decomp u).2 % 2 ≠ 0)) := by
    intro x I α u hI hα hc
    obtain ⟨I₀, α₀, u₀, hI₀, hα₀, hc₀, hfx⟩ := hf_def x
    have heqQ : (QuotientGroup.mk I₀ : AmbFrac hD ⧸ QSubgroup hD) = QuotientGroup.mk I :=
      hI₀.trans hI.symm
    obtain ⟨v, hv⟩ := (ker_psi_eq_iff hD hα₀ hα hc₀ hc).mp heqQ
    rw [quadConj_unit_mul_inv hD v, hall_pos v] at hv
    simp only [Int.reduceNeg, reduceCtorEq, ↓reduceIte, one_mul] at hv
    obtain ⟨sv, n, hveq⟩ := hη₀_gen v
    have hv_sq : v ^ (-2 : ℤ) = η₀ ^ (-2 * n) := by
      rw [hveq, mul_zpow]
      have hs2 : (if sv then (-1 : (R_ord D)ˣ) else 1) ^ (-2 : ℤ) = 1 := by
        cases sv <;> simp [show (-1 : (R_ord D)ˣ) ^ (-2 : ℤ) = 1 by
          rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]; simp]
      rw [hs2, one_mul, ← zpow_mul, mul_comm]
    rcases hdu : decomp u with ⟨su, ku⟩
    have hu_eq : u = (if su then (-1 : (R_ord D)ˣ) else 1) * η₀ ^ ku := by
      have h1 := hdecomp u; rw [hdu] at h1; exact h1
    have hu0_eq : u₀ = (if su then (-1 : (R_ord D)ˣ) else 1) * η₀ ^ (ku + (-2 * n)) := by
      have h1 : u₀ = v ^ (-2 : ℤ) * u := eq_mul_of_mul_inv_eq hv
      rw [h1, hv_sq, hu_eq, mul_left_comm, ← zpow_add, add_comm]
    have hd0 := hdecomp_eq u₀ _ _ hu0_eq
    rw [hfx, hd0]
    dsimp only
    congr 1
    simp [show (ku + -2 * n) % 2 = ku % 2 by omega]
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x₁ x₂ heq
      obtain ⟨I₁, α₁, u₁, hI₁, hα₁, hc₁, _⟩ := ker_psi_extract hD x₁
      obtain ⟨I₂, α₂, u₂, hI₂, hα₂, hc₂, _⟩ := ker_psi_extract hD x₂
      rw [hf_val x₁ I₁ α₁ u₁ hI₁ hα₁ hc₁, hf_val x₂ I₂ α₂ u₂ hI₂ hα₂ hc₂] at heq
      rcases hdu₁ : decomp u₁ with ⟨s₁, k₁⟩
      rcases hdu₂ : decomp u₂ with ⟨s₂, k₂⟩
      rw [hdu₁, hdu₂] at heq; dsimp only at heq
      have hu₁ : u₁ = (if s₁ then (-1 : (R_ord D)ˣ) else 1) * η₀ ^ k₁ := by
        have h1 := hdecomp u₁; rw [hdu₁] at h1; exact h1
      have hu₂ : u₂ = (if s₂ then (-1 : (R_ord D)ˣ) else 1) * η₀ ^ k₂ := by
        have h1 := hdecomp u₂; rw [hdu₂] at h1; exact h1
      have hs : s₁ = s₂ := congrArg Prod.fst heq
      have hk : (k₁ - k₂) % 2 = 0 := by
        have h2 := congrArg Prod.snd heq
        dsimp only at h2
        by_cases h1 : k₁ % 2 ≠ 0 <;> by_cases h2' : k₂ % 2 ≠ 0 <;>
          simp [h1, h2'] at h2 <;> omega
      let n : ℤ := (k₂ - k₁) / 2
      apply Subtype.ext
      rw [← hI₁, ← hI₂, ker_psi_eq_iff hD hα₁ hα₂ hc₁ hc₂]
      refine ⟨η₀ ^ n, ?_⟩
      rw [quadConj_unit_mul_inv hD (η₀ ^ n), hall_pos (η₀ ^ n)]
      simp only [Int.reduceNeg, reduceCtorEq, ↓reduceIte, one_mul, ← zpow_mul]
      rw [hu₁, hu₂, hs]
      calc (if s₂ then (-1 : (R_ord D)ˣ) else 1) * η₀ ^ k₁ *
            ((if s₂ then (-1 : (R_ord D)ˣ) else 1) * η₀ ^ k₂)⁻¹
          = ((if s₂ then (-1 : (R_ord D)ˣ) else 1) * (if s₂ then (-1 : (R_ord D)ˣ) else 1)⁻¹) *
            (η₀ ^ k₁ * η₀ ^ (-k₂)) := by
              rw [mul_inv_rev, ← zpow_neg, mul_comm (η₀ ^ (-k₂)), mul_mul_mul_comm]
        _ = η₀ ^ (k₁ - k₂) := by rw [mul_inv_cancel, one_mul, ← zpow_add, sub_eq_add_neg]
        _ = η₀ ^ (n * -2) := by congr 1; omega
    · rintro ⟨s, k⟩
      let u : (R_ord D)ˣ := (if s then (-1 : (R_ord D)ˣ) else 1) * η₀ ^ (if k then (1 : ℤ) else 0)
      obtain ⟨I, α, hα, hc, hmem⟩ := ker_psi_of_unit hD u (hall_pos u)
      refine ⟨⟨QuotientGroup.mk I, hmem⟩, ?_⟩
      rw [hf_val _ I α u rfl hα hc, hdecomp_eq u s (if k then 1 else 0) rfl]
      cases k <;> simp
  rw [Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

lemma mem_range_psi_iff {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (c : Tor2 D) :
    c ∈ (psiHom hD).range ↔
      ∃ (I : OMA.S_mo_245276.InvFracIdeal D) (α : (K_fld D)ˣ),
        QuotientGroup.mk I = c.1 ∧
        I ^ 2 = OMA.S_mo_245276.principalFracIdealHom D α ∧
        0 < normR hD (α : K_fld D) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨I, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨q, hq, hmul⟩ := invFrac_mul_conj_rat hD I.1
    refine ⟨I.1, ratUnit q hq.ne', congrArg Subtype.val hx, ?_, ?_⟩
    · rw [sq]
      have hIa : conjInv hD I.1 = I.1 := I.2
      rwa [hIa] at hmul
    · change 0 < normR hD (algebraMap ℚ (K_fld D) q)
      rw [normR_ratCast hD]
      exact sq_pos_of_pos (by exact_mod_cast hq)
  · rintro ⟨I, α, hI, hI2, hpos⟩
    obtain ⟨q, hq, hmul⟩ := invFrac_mul_conj_rat hD I
    let lam : (K_fld D)ˣ := ratUnit q hq.ne' * α⁻¹
    have hconjI : conjInv hD I = OMA.S_mo_245276.principalFracIdealHom D lam * I := by
      have h1 : I * conjInv hD I = OMA.S_mo_245276.principalFracIdealHom D lam * (I * I) := by
        rw [hmul, ← sq, hI2, ← map_mul]
        congr 1; simp [lam]
      have h2 : I * conjInv hD I = I * (OMA.S_mo_245276.principalFracIdealHom D lam * I) := by
        rw [h1, mul_left_comm]
      exact mul_left_cancel h2
    have hlam_norm : normR hD (lam : K_fld D) = 1 := by
      have hI_back : I = OMA.S_mo_245276.principalFracIdealHom D
          (Units.map (conjK hD).toMonoidHom lam * lam) * I := by
        calc I = conjInv hD (conjInv hD I) := (conjInv_invol hD I).symm
          _ = conjInv hD (OMA.S_mo_245276.principalFracIdealHom D lam * I) := by rw [hconjI]
          _ = OMA.S_mo_245276.principalFracIdealHom D (Units.map (conjK hD).toMonoidHom lam) *
                conjInv hD I := by rw [map_mul, conjInv_principal hD]
          _ = OMA.S_mo_245276.principalFracIdealHom D (Units.map (conjK hD).toMonoidHom lam * lam) * I := by
                rw [hconjI, ← mul_assoc, ← map_mul]
      have hpr1 : OMA.S_mo_245276.principalFracIdealHom D
          (Units.map (conjK hD).toMonoidHom lam * lam) =
          OMA.S_mo_245276.principalFracIdealHom D 1 := by
        rw [map_one]
        exact mul_right_cancel (by rw [one_mul]; exact hI_back.symm)
      obtain ⟨u, hu⟩ := unit_of_principal_eq hpr1.symm
      rw [Units.val_one, mul_one] at hu
      have hlam_pos : 0 < normR hD (lam : K_fld D) := by
        have hqR : normR hD ((ratUnit q hq.ne' : (K_fld D)ˣ) : K_fld D) = (q : ℝ) ^ 2 :=
          normR_ratCast hD q
        have hmul_norm : normR hD (lam : K_fld D) * normR hD (α : K_fld D) = (q : ℝ) ^ 2 := by
          rw [← map_mul]
          have : (lam : K_fld D) * (α : K_fld D) = (ratUnit q hq.ne' : (K_fld D)ˣ) := by
            simp [lam]
          rw [this, hqR]
        have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hq)
        exact pos_of_mul_pos_left (by rw [hmul_norm]; exact hq2) hpos.le
      have hu_emb : (u.val : ℝ) = normR hD (lam : K_fld D) := by
        have h1 := congrArg emb hu
        rw [emb_algebraMap] at h1
        change emb (conjK hD (lam : K_fld D) * (lam : K_fld D)) = (u.val : ℝ) at h1
        rw [map_mul, mul_comm] at h1
        exact h1.symm
      have hu_conj : quadConj hD u.val = u.val := by
        apply IsFractionRing.injective (R_ord D) (K_fld D)
        rw [← conjK_algebraMap hD, ← hu]
        change conjK hD (conjK hD (lam : K_fld D) * (lam : K_fld D)) =
          conjK hD (lam : K_fld D) * (lam : K_fld D)
        rw [map_mul, conjK_invol hD, mul_comm]
      have hu_norm : quadNorm hD u.val = 1 ∨ quadNorm hD u.val = -1 :=
        (isUnit_quadOrder_iff hD u.val).mp ⟨u, rfl⟩
      have hu_sq : (u.val : ℝ) ^ 2 = (quadNorm hD u.val : ℝ) := by
        rw [quadNorm_cast_eq_mul_conj hD, hu_conj, sq]
      have hu1 : (u.val : ℝ) = 1 := by
        rcases hu_norm with h1 | hm1
        · rw [h1] at hu_sq; norm_num at hu_sq
          rcases hu_sq with h1' | hm1'
          · simp [h1']
          · linarith
        · rw [hm1] at hu_sq; norm_num at hu_sq
          nlinarith [sq_nonneg (u.val : ℝ)]
      linarith
    have hlam_inv_norm : normR hD ((lam⁻¹ : (K_fld D)ˣ) : K_fld D) = 1 := by
      have h1 : normR hD ((lam⁻¹ : (K_fld D)ˣ) : K_fld D) * normR hD (lam : K_fld D) = 1 := by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      rw [hlam_norm, mul_one] at h1
      exact h1
    obtain ⟨θ, hθ⟩ := hilbert90 hD lam⁻¹ hlam_inv_norm
    let J : OMA.S_mo_245276.InvFracIdeal D := OMA.S_mo_245276.principalFracIdealHom D θ * I
    have hJamb : conjInv hD J = J := by
      simp only [J]
      rw [map_mul, conjInv_principal hD, hconjI, ← mul_assoc, ← map_mul]
      congr 2
      ext1
      change conjK hD (θ : K_fld D) * (lam : K_fld D) = (θ : K_fld D)
      rw [hθ]
      simp only [Units.val_inv_eq_inv_val]
      rw [mul_comm ((lam : K_fld D)⁻¹), mul_assoc, inv_mul_cancel₀ lam.ne_zero, mul_one]
    refine ⟨QuotientGroup.mk ⟨J, hJamb⟩, ?_⟩
    apply Subtype.ext
    show (QuotientGroup.mk J : OMA.S_mo_245276.OrderPicardGroup D) = c.1
    rw [← hI]
    simp only [J]
    have hθ1 : (QuotientGroup.mk (OMA.S_mo_245276.principalFracIdealHom D θ) :
        OMA.S_mo_245276.OrderPicardGroup D) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨θ, rfl⟩
    rw [QuotientGroup.mk_mul, hθ1]
    exact one_mul (QuotientGroup.mk I : OMA.S_mo_245276.OrderPicardGroup D)

lemma card_tor2_of_negUnit {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (hneg : hasNegUnit hD) : Nat.card (Tor2 D) = 2 ^ (genusMu D - 1) := by
  have hsurj : Function.Surjective (psiHom hD) := by
    intro c
    obtain ⟨I, hI⟩ := QuotientGroup.mk_surjective c.1
    have hI2_mem : I ^ 2 ∈ (OMA.S_mo_245276.principalFracIdealHom D).range := by
      have h1 : (QuotientGroup.mk (I ^ 2) : OMA.S_mo_245276.OrderPicardGroup D) = 1 := by
        rw [QuotientGroup.mk_pow, hI]; exact c.2
      exact (QuotientGroup.eq_one_iff _).mp h1
    rcases hI2_mem with ⟨α, hα⟩
    have hα_ne : normR hD (α : K_fld D) ≠ 0 := fun h => α.ne_zero ((normR_eq_zero_iff hD _).mp h)
    rcases lt_or_gt_of_ne hα_ne with hlt | hgt
    · rcases hneg with ⟨η, hη⟩
      let ηK : (K_fld D)ˣ := Units.map (algebraMap (R_ord D) (K_fld D)).toMonoidHom η
      have hη_pr : OMA.S_mo_245276.principalFracIdealHom D ηK = 1 := by
        ext1
        change FractionalIdeal.spanSingleton (R_ord D)⁰ (algebraMap (R_ord D) (K_fld D) η.val) = 1
        rw [← FractionalIdeal.coeIdeal_span_singleton,
          Ideal.span_singleton_eq_top.mpr η.isUnit, FractionalIdeal.coeIdeal_top]
      have hpos : 0 < normR hD ((ηK * α : (K_fld D)ˣ) : K_fld D) := by
        rw [Units.val_mul, map_mul]
        have : normR hD (ηK : K_fld D) = -1 := by
          change normR hD (algebraMap (R_ord D) (K_fld D) η.val) = -1
          rw [normR_algebraMap hD, hη]; norm_num
        rw [this]; linarith
      exact (mem_range_psi_iff hD c).mpr ⟨I, ηK * α, hI, by rw [map_mul, hη_pr, one_mul, hα], hpos⟩
    · exact (mem_range_psi_iff hD c).mpr ⟨I, α, hI, hα.symm, hgt⟩
  have hcardQ := card_ambQuot hD
  have : Finite (AmbFrac hD ⧸ QSubgroup hD) := Nat.finite_of_card_ne_zero (by rw [hcardQ]; positivity)
  have hmul : Nat.card (AmbFrac hD ⧸ QSubgroup hD) =
      Nat.card (psiHom hD).ker * Nat.card (psiHom hD).range := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (psiHom hD).ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (psiHom hD)).toEquiv, mul_comm] at h1
    exact h1
  have hrange : Nat.card (psiHom hD).range = Nat.card (Tor2 D) := by
    have hr : (psiHom hD).range = ⊤ := MonoidHom.range_eq_top.mpr hsurj
    rw [hr]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  rw [hcardQ, card_ker_psi_of_negUnit hD hneg, hrange] at hmul
  have hmu1 : 1 ≤ genusMu D := by
    by_contra h0
    have hmu0 : genusMu D = 0 := by omega
    rw [hmu0, pow_zero] at hmul
    omega
  have hpow : 2 ^ genusMu D = 2 * 2 ^ (genusMu D - 1) := by
    conv_lhs => rw [show genusMu D = (genusMu D - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpow] at hmul
  omega

lemma tor2_rep_exists {D : ℕ} (c : Tor2 D) :
    ∃ (I : OMA.S_mo_245276.InvFracIdeal D) (α : (K_fld D)ˣ),
      QuotientGroup.mk I = c.1 ∧ I ^ 2 = OMA.S_mo_245276.principalFracIdealHom D α := by
  obtain ⟨I, hI⟩ := QuotientGroup.mk_surjective c.1
  have h1 : (QuotientGroup.mk (I ^ 2) : OMA.S_mo_245276.OrderPicardGroup D) = 1 := by
    rw [QuotientGroup.mk_pow, hI]; exact c.2
  obtain ⟨α, hα⟩ := (QuotientGroup.eq_one_iff _).mp h1
  exact ⟨I, α, hI, hα.symm⟩

def tor2SignFun {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (c : Tor2 D) : ℤˣ :=
  let h := tor2_rep_exists c
  let α := Classical.choose (Classical.choose_spec h)
  if 0 < normR hD (α : K_fld D) then 1 else -1

lemma tor2SignFun_apply {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (hpos : ¬ hasNegUnit hD)
    {c : Tor2 D} {I : OMA.S_mo_245276.InvFracIdeal D} {α : (K_fld D)ˣ}
    (hI : QuotientGroup.mk I = c.1) (hα : I ^ 2 = OMA.S_mo_245276.principalFracIdealHom D α) :
    tor2SignFun hD c = if 0 < normR hD (α : K_fld D) then 1 else -1 := by
  have hall_pos : ∀ u : (R_ord D)ˣ, quadNorm hD u.val = 1 := fun u => by
    rcases (isUnit_quadOrder_iff hD u.val).mp ⟨u, rfl⟩ with h1 | hm1
    · exact h1
    · exact absurd ⟨u, hm1⟩ hpos
  let h := tor2_rep_exists c
  let I₀ := Classical.choose h
  let α₀ := Classical.choose (Classical.choose_spec h)
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  have heqQ : (QuotientGroup.mk I : OMA.S_mo_245276.OrderPicardGroup D) = QuotientGroup.mk I₀ :=
    hI.trans hspec.1.symm
  rw [QuotientGroup.eq] at heqQ
  rcases heqQ with ⟨β, hβ⟩
  have hpr : OMA.S_mo_245276.principalFracIdealHom D (α * β ^ 2) =
      OMA.S_mo_245276.principalFracIdealHom D α₀ := by
    rw [map_mul, map_pow, ← hα, hβ, ← hspec.2, ← mul_pow, mul_inv_cancel_left]
  obtain ⟨u, hu⟩ := unit_of_principal_eq hpr
  have hnorm_eq : normR hD (α₀ : K_fld D) = normR hD (α : K_fld D) * normR hD (β : K_fld D) ^ 2 := by
    rw [hu, map_mul, normR_algebraMap hD, hall_pos u, Int.cast_one, one_mul, Units.val_mul,
      map_mul, Units.val_pow_eq_pow_val, map_pow]
  have hβ2 : 0 < normR hD (β : K_fld D) ^ 2 :=
    sq_pos_of_ne_zero (fun h0 => β.ne_zero ((normR_eq_zero_iff hD _).mp h0))
  have hiff : 0 < normR hD (α₀ : K_fld D) ↔ 0 < normR hD (α : K_fld D) := by
    rw [hnorm_eq]
    exact ⟨fun h => pos_of_mul_pos_left h hβ2.le, fun h => mul_pos h hβ2⟩
  change (if 0 < normR hD (α₀ : K_fld D) then 1 else -1) = _
  by_cases hgt : 0 < normR hD (α : K_fld D)
  · rw [if_pos (hiff.mpr hgt), if_pos hgt]
  · rw [if_neg (mt hiff.mp hgt), if_neg hgt]

def tor2SignHom {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (hpos : ¬ hasNegUnit hD) :
    Tor2 D →* ℤˣ where
  toFun := tor2SignFun hD
  map_one' := by
    have h1 := tor2SignFun_apply hD hpos (c := 1) (I := 1) (α := 1) rfl (by simp)
    rw [h1, Units.val_one, map_one, if_pos one_pos]
  map_mul' c₁ c₂ := by
    obtain ⟨I₁, α₁, hI₁, hα₁⟩ := tor2_rep_exists c₁
    obtain ⟨I₂, α₂, hI₂, hα₂⟩ := tor2_rep_exists c₂
    rw [tor2SignFun_apply hD hpos hI₁ hα₁, tor2SignFun_apply hD hpos hI₂ hα₂,
      tor2SignFun_apply hD hpos (I := I₁ * I₂) (α := α₁ * α₂)
        (by rw [QuotientGroup.mk_mul, hI₁, hI₂]; rfl)
        (by rw [mul_pow, hα₁, hα₂, map_mul])]
    have h1ne : normR hD (α₁ : K_fld D) ≠ 0 := fun h => α₁.ne_zero ((normR_eq_zero_iff hD _).mp h)
    have h2ne : normR hD (α₂ : K_fld D) ≠ 0 := fun h => α₂.ne_zero ((normR_eq_zero_iff hD _).mp h)
    rw [Units.val_mul, map_mul]
    rcases lt_or_gt_of_ne h1ne with h1n | h1p <;> rcases lt_or_gt_of_ne h2ne with h2n | h2p
    · rw [if_pos (mul_pos_of_neg_of_neg h1n h2n), if_neg (not_lt.mpr h1n.le),
        if_neg (not_lt.mpr h2n.le)]; simp
    · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos h1n h2p).le), if_neg (not_lt.mpr h1n.le),
        if_pos h2p]; simp
    · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg h1p h2n).le), if_pos h1p,
        if_neg (not_lt.mpr h2n.le)]; simp
    · rw [if_pos (mul_pos h1p h2p), if_pos h1p, if_pos h2p]; simp

lemma ker_tor2SignHom_eq_range_psi {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (hpos : ¬ hasNegUnit hD) : (tor2SignHom hD hpos).ker = (psiHom hD).range := by
  ext c
  rw [MonoidHom.mem_ker, mem_range_psi_iff hD]
  constructor
  · intro h1
    obtain ⟨I, α, hI, hα⟩ := tor2_rep_exists c
    change tor2SignFun hD c = 1 at h1
    rw [tor2SignFun_apply hD hpos hI hα] at h1
    have hgt : 0 < normR hD (α : K_fld D) := by
      by_contra hng
      rw [if_neg hng] at h1
      exact absurd h1 (by decide)
    exact ⟨I, α, hI, hα, hgt⟩
  · rintro ⟨I, α, hI, hα, hgt⟩
    change tor2SignFun hD c = 1
    rw [tor2SignFun_apply hD hpos hI hα, if_pos hgt]

lemma card_ker_tor2SignHom {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (hpos : ¬ hasNegUnit hD) :
    Nat.card (tor2SignHom hD hpos).ker = 2 ^ (genusMu D - 2) ∧ 2 ≤ genusMu D := by
  have hcardQ := card_ambQuot hD
  have : Finite (AmbFrac hD ⧸ QSubgroup hD) := Nat.finite_of_card_ne_zero (by rw [hcardQ]; positivity)
  have hmul : Nat.card (AmbFrac hD ⧸ QSubgroup hD) =
      Nat.card (psiHom hD).ker * Nat.card (psiHom hD).range := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (psiHom hD).ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (psiHom hD)).toEquiv, mul_comm] at h1
    exact h1
  rw [hcardQ, card_ker_psi_of_not_negUnit hD hpos, ← ker_tor2SignHom_eq_range_psi hD hpos] at hmul
  have hmu2 : 2 ≤ genusMu D := by
    by_contra hlt
    have hcases : genusMu D = 0 ∨ genusMu D = 1 := by omega
    rcases hcases with h | h <;> rw [h] at hmul <;> omega
  have hpow : 2 ^ genusMu D = 4 * 2 ^ (genusMu D - 2) := by
    conv_lhs => rw [show genusMu D = (genusMu D - 2) + 2 by omega, pow_add]
    ring
  rw [hpow] at hmul
  exact ⟨by omega, hmu2⟩

/-! ### Section 6A: Fermat two-squares existence of negative-norm squares when `¬ genusHasNeg D` -/

lemma quadNorm_zero {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) : quadNorm hD 0 = 0 := by
  simpa using quadNorm_intCast hD 0

lemma quadCoord_injective {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) {x y : R_ord D}
    (h : quadCoord hD x = quadCoord hD y) : x = y := by
  apply Subtype.ext
  rw [quadCoord_spec hD x, quadCoord_spec hD y, h]

lemma quadCoord_sub {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (x y : R_ord D) :
    quadCoord hD (x - y) = ((quadCoord hD x).1 - (quadCoord hD y).1,
      (quadCoord hD x).2 - (quadCoord hD y).2) := by
  rw [sub_eq_add_neg, quadCoord_add hD, quadCoord_neg hD]
  apply Prod.ext <;> dsimp only <;> ring

lemma quadCoord_intCast_mul {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (n : ℤ) (x : R_ord D) :
    quadCoord hD ((n : R_ord D) * x) = (n * (quadCoord hD x).1, n * (quadCoord hD x).2) := by
  rw [quadCoord_mul hD, quadCoord_intCast hD]
  apply Prod.ext <;> dsimp only <;> ring

lemma exists_coprime_sq_add_sq_prime_pow {p k : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ x y : ℕ, x ^ 2 + y ^ 2 = p ^ k ∧ Nat.Coprime x y := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (by omega : p % 4 ≠ 3)
  let z : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  have hz_norm : z.norm = (p : ℤ) := by
    simp only [Zsqrtd.norm_def, z]
    have habZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
    linarith
  have hzk_norm : (z ^ k).norm = (p : ℤ) ^ k := by
    change Zsqrtd.normMonoidHom (z ^ k) = (p : ℤ) ^ k
    rw [map_pow]
    exact congrArg (· ^ k) hz_norm
  refine ⟨(z ^ k).re.natAbs, (z ^ k).im.natAbs, ?_, ?_⟩
  · have hZ : ((z ^ k).re.natAbs : ℤ) ^ 2 + ((z ^ k).im.natAbs : ℤ) ^ 2 = ((p ^ k : ℕ) : ℤ) := by
      simp only [Int.natAbs_sq, Nat.cast_pow]
      rw [← hzk_norm, Zsqrtd.norm_def]
      ring
    exact_mod_cast hZ
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hnc
    obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd hnc
    have hqx : q ∣ (z ^ k).re.natAbs := dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
    have hqy : q ∣ (z ^ k).im.natAbs := dvd_trans hq_dvd (Nat.gcd_dvd_right _ _)
    have hqxZ : (q : ℤ) ∣ (z ^ k).re := Int.natCast_dvd.mpr hqx
    have hqyZ : (q : ℤ) ∣ (z ^ k).im := Int.natCast_dvd.mpr hqy
    have hq_pk : q ∣ p ^ k := by
      have hsq : (q : ℤ) ∣ (z ^ k).re * (z ^ k).re - (-1) * (z ^ k).im * (z ^ k).im :=
        dvd_sub (dvd_mul_of_dvd_left hqxZ _) (dvd_mul_of_dvd_right hqyZ _)
      rw [← Zsqrtd.norm_def, hzk_norm] at hsq
      exact_mod_cast hsq
    have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq_pk)
    rcases hq_eq with rfl
    rcases hqxZ with ⟨r, hr⟩
    rcases hqyZ with ⟨s, hs⟩
    have hp_dvd : (q : GaussianInt) ∣ z ^ k := by
      refine ⟨⟨r, s⟩, ?_⟩
      ext <;> simp [hr, hs]
    have hp_eq : (q : GaussianInt) = z * star z := by
      have h1 := Zsqrtd.norm_eq_mul_conj z
      rw [hz_norm] at h1
      exact_mod_cast h1
    have hstar_dvd_pow : star z ∣ z ^ k :=
      dvd_trans ⟨z, by rw [mul_comm, ← hp_eq]⟩ hp_dvd
    have hstar_irr : Irreducible (star z) := by
      have hsn : (star z).norm = (q : ℤ) := by rw [Zsqrtd.norm_conj, hz_norm]
      refine ⟨?_, ?_⟩
      · intro hu
        rcases hu with ⟨u, hu⟩
        have h1 : (star z).norm * ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm = 1 := by
          rw [← Zsqrtd.norm_mul, ← hu, Units.mul_inv, Zsqrtd.norm_one]
        rw [hsn] at h1
        have hp1 : (q : ℤ) ∣ 1 := ⟨_, h1.symm⟩
        have hp1N : q ∣ 1 := by exact_mod_cast hp1
        exact hp.not_dvd_one hp1N
      · intro u v huv
        have hnm : (q : ℤ) = u.norm * v.norm := by rw [← hsn, huv, Zsqrtd.norm_mul]
        have hu0 : 0 ≤ u.norm := Zsqrtd.norm_nonneg (by norm_num) u
        have hv0 : 0 ≤ v.norm := Zsqrtd.norm_nonneg (by norm_num) v
        have hnmN : q = u.norm.natAbs * v.norm.natAbs := by
          have : (q : ℤ) = (u.norm.natAbs : ℤ) * (v.norm.natAbs : ℤ) := by
            rw [Int.natAbs_of_nonneg hu0, Int.natAbs_of_nonneg hv0, hnm]
          exact_mod_cast this
        have hisu : ∀ w : GaussianInt, w.norm = 1 → IsUnit w := fun w hw => by
          refine ⟨⟨w, star w, ?_, ?_⟩, rfl⟩
          · rw [← Zsqrtd.norm_eq_mul_conj, hw, Int.cast_one]
          · rw [mul_comm, ← Zsqrtd.norm_eq_mul_conj, hw, Int.cast_one]
        rcases (Nat.dvd_prime hp).mp ⟨v.norm.natAbs, hnmN⟩ with h1 | hq1
        · left
          exact hisu u (by omega)
        · right
          have hv1 : v.norm.natAbs = 1 := by
            have : q * 1 = q * v.norm.natAbs := by
              rw [mul_one]
              conv_rhs => rw [← hq1]
              exact hnmN
            exact (Nat.mul_left_cancel hp.pos this).symm
          exact hisu v (by omega)
    have hstar_prime : Prime (star z) := irreducible_iff_prime.mp hstar_irr
    have hstar_dvd : star z ∣ z := hstar_prime.dvd_of_dvd_pow hstar_dvd_pow
    rcases hstar_dvd with ⟨w, hw⟩
    have hwn : w.norm = 1 := by
      have h1 : (q : ℤ) = (q : ℤ) * w.norm := by
        calc (q : ℤ) = z.norm := hz_norm.symm
          _ = (star z * w).norm := congrArg Zsqrtd.norm hw
          _ = (star z).norm * w.norm := Zsqrtd.norm_mul _ _
          _ = (q : ℤ) * w.norm := by rw [Zsqrtd.norm_conj, hz_norm]
      exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (q : ℤ) ≠ 0) (by linarith)
    have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
      rw [Zsqrtd.norm_def] at hwn; linarith
    have hwre_bd : -1 ≤ w.re ∧ w.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg w.im]
    have hwim_bd : -1 ≤ w.im ∧ w.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg w.re]
    have hre : (a : ℤ) = (a : ℤ) * w.re + (b : ℤ) * w.im := by
      have h1 := congrArg Zsqrtd.re hw
      simp [z] at h1
      linarith
    have him : (b : ℤ) = (a : ℤ) * w.im - (b : ℤ) * w.re := by
      have h1 := congrArg Zsqrtd.im hw
      simp [z] at h1
      linarith
    have hab_ne : a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
      refine ⟨?_, ?_, ?_⟩
      · intro h0; subst h0; simp at hab
        have hsq : q = b * b := by rw [← hab]; ring
        rcases (Nat.dvd_prime hp).mp ⟨b, hsq⟩ with hb1 | hbq
        · rw [hb1] at hsq; have := hp.two_le; omega
        · rw [hbq] at hsq; nlinarith [hp.two_le]
      · intro h0; subst h0; simp at hab
        have hsq : q = a * a := by rw [← hab]; ring
        rcases (Nat.dvd_prime hp).mp ⟨a, hsq⟩ with ha1 | haq
        · rw [ha1] at hsq; have := hp.two_le; omega
        · rw [haq] at hsq; nlinarith [hp.two_le]
      · intro heq; subst heq
        have : q = 2 * a ^ 2 := by omega
        omega
    rcases (show w.re = -1 ∨ w.re = 0 ∨ w.re = 1 by omega) with hr | hr | hr <;>
      rcases (show w.im = -1 ∨ w.im = 0 ∨ w.im = 1 by omega) with hi | hi | hi <;>
      simp only [hr, hi] at hw_sq hre him <;> omega

lemma exists_coprime_sq_add_sq_mul {m₁ m₂ x₁ y₁ x₂ y₂ : ℕ}
    (hcop : Nat.Coprime m₁ m₂)
    (h1 : x₁ ^ 2 + y₁ ^ 2 = m₁) (hc1 : Nat.Coprime x₁ y₁)
    (h2 : x₂ ^ 2 + y₂ ^ 2 = m₂) (hc2 : Nat.Coprime x₂ y₂) :
    ∃ x y : ℕ, x ^ 2 + y ^ 2 = m₁ * m₂ ∧ Nat.Coprime x y := by
  let X : ℤ := (x₁ : ℤ) * x₂ - (y₁ : ℤ) * y₂
  let Y : ℤ := (x₁ : ℤ) * y₂ + (y₁ : ℤ) * x₂
  have hsumZ : X ^ 2 + Y ^ 2 = (m₁ : ℤ) * m₂ := by
    have h1Z : (x₁ : ℤ) ^ 2 + (y₁ : ℤ) ^ 2 = (m₁ : ℤ) := by exact_mod_cast h1
    have h2Z : (x₂ : ℤ) ^ 2 + (y₂ : ℤ) ^ 2 = (m₂ : ℤ) := by exact_mod_cast h2
    simp only [X, Y]
    linear_combination (m₂ : ℤ) * h1Z + ((x₁ : ℤ) ^ 2 + (y₁ : ℤ) ^ 2) * h2Z
  refine ⟨X.natAbs, Y.natAbs, ?_, ?_⟩
  · have hZ : (X.natAbs : ℤ) ^ 2 + (Y.natAbs : ℤ) ^ 2 = ((m₁ * m₂ : ℕ) : ℤ) := by
      simp only [Int.natAbs_sq, Nat.cast_mul]
      exact hsumZ
    exact_mod_cast hZ
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hnc
    obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd hnc
    have hqX : (q : ℤ) ∣ X := Int.natCast_dvd.mpr (dvd_trans hq_dvd (Nat.gcd_dvd_left _ _))
    have hqY : (q : ℤ) ∣ Y := Int.natCast_dvd.mpr (dvd_trans hq_dvd (Nat.gcd_dvd_right _ _))
    have hqm : q ∣ m₁ * m₂ := by
      have hZ : (q : ℤ) ∣ (m₁ : ℤ) * m₂ := by
        rw [← hsumZ]
        exact dvd_add (dvd_pow hqX two_ne_zero) (dvd_pow hqY two_ne_zero)
      exact_mod_cast hZ
    rcases hq.dvd_mul.mp hqm with hq1 | hq2
    · have hnq2 : ¬ q ∣ m₂ := fun h => hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hq1 h)
      have hx1m : (x₁ : ℤ) * m₂ = X * x₂ + Y * y₂ := by
        have h2Z : (x₂ : ℤ) ^ 2 + (y₂ : ℤ) ^ 2 = (m₂ : ℤ) := by exact_mod_cast h2
        simp only [X, Y]; linear_combination -(x₁ : ℤ) * h2Z
      have hy1m : (y₁ : ℤ) * m₂ = Y * x₂ - X * y₂ := by
        have h2Z : (x₂ : ℤ) ^ 2 + (y₂ : ℤ) ^ 2 = (m₂ : ℤ) := by exact_mod_cast h2
        simp only [X, Y]; linear_combination -(y₁ : ℤ) * h2Z
      have hqx1 : q ∣ x₁ := by
        have hd : q ∣ x₁ * m₂ := by
          have : (q : ℤ) ∣ (x₁ : ℤ) * m₂ := by
            rw [hx1m]; exact dvd_add (dvd_mul_of_dvd_left hqX _) (dvd_mul_of_dvd_left hqY _)
          exact_mod_cast this
        exact (hq.dvd_mul.mp hd).resolve_right hnq2
      have hqy1 : q ∣ y₁ := by
        have hd : q ∣ y₁ * m₂ := by
          have : (q : ℤ) ∣ (y₁ : ℤ) * m₂ := by
            rw [hy1m]; exact dvd_sub (dvd_mul_of_dvd_left hqY _) (dvd_mul_of_dvd_left hqX _)
          exact_mod_cast this
        exact (hq.dvd_mul.mp hd).resolve_right hnq2
      exact hq.not_dvd_one (hc1 ▸ Nat.dvd_gcd hqx1 hqy1)
    · have hnq1 : ¬ q ∣ m₁ := fun h => hq.not_dvd_one (hcop ▸ Nat.dvd_gcd h hq2)
      have hx2m : (x₂ : ℤ) * m₁ = X * x₁ + Y * y₁ := by
        have h1Z : (x₁ : ℤ) ^ 2 + (y₁ : ℤ) ^ 2 = (m₁ : ℤ) := by exact_mod_cast h1
        simp only [X, Y]; linear_combination -(x₂ : ℤ) * h1Z
      have hy2m : (y₂ : ℤ) * m₁ = Y * x₁ - X * y₁ := by
        have h1Z : (x₁ : ℤ) ^ 2 + (y₁ : ℤ) ^ 2 = (m₁ : ℤ) := by exact_mod_cast h1
        simp only [X, Y]; linear_combination -(y₂ : ℤ) * h1Z
      have hqx2 : q ∣ x₂ := by
        have hd : q ∣ x₂ * m₁ := by
          have : (q : ℤ) ∣ (x₂ : ℤ) * m₁ := by
            rw [hx2m]; exact dvd_add (dvd_mul_of_dvd_left hqX _) (dvd_mul_of_dvd_left hqY _)
          exact_mod_cast this
        exact (hq.dvd_mul.mp hd).resolve_right hnq1
      have hqy2 : q ∣ y₂ := by
        have hd : q ∣ y₂ * m₁ := by
          have : (q : ℤ) ∣ (y₂ : ℤ) * m₁ := by
            rw [hy2m]; exact dvd_sub (dvd_mul_of_dvd_left hqY _) (dvd_mul_of_dvd_left hqX _)
          exact_mod_cast this
        exact (hq.dvd_mul.mp hd).resolve_right hnq1
      exact hq.not_dvd_one (hc2 ▸ Nat.dvd_gcd hqx2 hqy2)

lemma exists_coprime_sq_add_sq {n : ℕ} (hn : 0 < n) (h4 : ¬ 4 ∣ n)
    (h3 : ∀ p ∈ n.primeFactors, p % 4 ≠ 3) :
    ∃ x y : ℕ, x ^ 2 + y ^ 2 = n ∧ Nat.Coprime x y := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨1, 0, by norm_num, by norm_num⟩
    · have hn2 : 2 ≤ n := by omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      let k := n.factorization p
      have hk_pos : 0 < k := hp.factorization_pos_of_dvd hn.ne' hp_dvd
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      let m := n / p ^ k
      have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0, mul_zero] at hmul; omega
      have hpk_ge2 : 2 ≤ p ^ k := by
        have h1 : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk_pos
        rw [pow_one] at h1
        have := hp.two_le
        omega
      have hm_lt : m < n := by
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right (by omega) hm_pos
          _ = n := hmul
      have hcop : Nat.Coprime (p ^ k) m := by
        have hndvd : ¬ p ∣ m := by
          intro hpm
          have : p ^ (k + 1) ∣ n := by
            rw [← hmul, pow_succ]
            exact mul_dvd_mul_left (p ^ k) hpm
          have hle : k + 1 ≤ n.factorization p :=
            (hp.pow_dvd_iff_le_factorization hn.ne').mp this
          omega
        exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
      have h4m : ¬ 4 ∣ m := fun h => h4 (dvd_trans h ⟨p ^ k, by rw [mul_comm, hmul]⟩)
      have h3m : ∀ q ∈ m.primeFactors, q % 4 ≠ 3 := fun q hq => by
        apply h3 q
        rw [Nat.mem_primeFactors] at hq ⊢
        exact ⟨hq.1, dvd_trans hq.2.1 ⟨p ^ k, by rw [mul_comm, hmul]⟩, hn.ne'⟩
      obtain ⟨x₂, y₂, h2, hc2⟩ := ih m hm_lt hm_pos h4m h3m
      have h1_ex : ∃ x₁ y₁ : ℕ, x₁ ^ 2 + y₁ ^ 2 = p ^ k ∧ Nat.Coprime x₁ y₁ := by
        by_cases hp2 : p = 2
        · have hk1 : k = 1 := by
            by_contra hk1
            have hk2 : 2 ≤ k := by omega
            have h4pk : 4 ∣ p ^ k := by
              rw [hp2]
              exact dvd_trans (by decide : 4 ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 hk2)
            exact h4 (dvd_trans h4pk hpk_dvd)
          rw [hp2, hk1, pow_one]
          exact ⟨1, 1, by norm_num, by norm_num⟩
        · have hp_odd : p % 2 = 1 := by
            rcases hp.eq_two_or_odd with h2' | ho
            · exact absurd h2' hp2
            · exact ho
          have hp_ne3 : p % 4 ≠ 3 := h3 p (Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hn.ne'⟩)
          exact exists_coprime_sq_add_sq_prime_pow hp (by omega)
      obtain ⟨x₁, y₁, h1, hc1⟩ := h1_ex
      rw [← hmul]
      exact exists_coprime_sq_add_sq_mul hcop h1 hc1 h2 hc2

lemma exists_neg_square_of_not_hasNeg {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (hno : ¬ genusHasNeg D) :
    ∃ (I : OMA.S_mo_245276.InvFracIdeal D) (α : (K_fld D)ˣ),
      I ^ 2 = OMA.S_mo_245276.principalFracIdealHom D α ∧ normR hD (α : K_fld D) < 0 := by
  have hno_p : ∀ p ∈ D.primeFactors, p % 4 ≠ 3 := fun p hp hp3 =>
    hno (Or.inl ⟨p, hp, hp3⟩)
  have hne12 : D % 16 ≠ 12 := fun h => hno (Or.inr (Or.inl h))
  have hne16 : D % 32 ≠ 16 := fun h => hno (Or.inr (Or.inr (Or.inl h)))
  have hne24 : D % 32 ≠ 24 := fun h => hno (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hne0 : D % 32 ≠ 0 := fun h => hno (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hab_ex : ∃ (a : ℕ) (b : ℤ), 0 < a ∧ b ^ 2 + (2 * (a : ℤ)) ^ 2 = (D : ℤ) ∧
      b % 2 = ((D % 2 : ℕ) : ℤ) ∧ Nat.Coprime a b.natAbs := by
    rcases hD.2.1 with hmod0 | hmod1
    · have hm_cases : D % 16 = 4 ∨ D % 32 = 8 := by omega
      let m := D / 4
      have hDm : 4 * m = D := by omega
      have hm_pos : 0 < m := by omega
      have h4m : ¬ 4 ∣ m := by omega
      have h3m : ∀ p ∈ m.primeFactors, p % 4 ≠ 3 := fun p hp => by
        apply hno_p p
        rw [Nat.mem_primeFactors] at hp ⊢
        exact ⟨hp.1, dvd_trans hp.2.1 ⟨4, by omega⟩, hD.1.ne'⟩
      obtain ⟨x, y, hxy, hcop⟩ := exists_coprime_sq_add_sq hm_pos h4m h3m
      have hodd_pair : ∃ u v : ℕ, u ^ 2 + v ^ 2 = m ∧ Nat.Coprime u v ∧ v % 2 = 1 := by
        by_cases hy : y % 2 = 1
        · exact ⟨x, y, hxy, hcop, hy⟩
        · have hx : x % 2 = 1 := by
            by_contra hxe
            have h4xy : 4 ∣ x ^ 2 + y ^ 2 := by
              have hx2 : 2 ∣ x := by omega
              have hy2 : 2 ∣ y := by omega
              rcases hx2 with ⟨x', rfl⟩
              rcases hy2 with ⟨y', rfl⟩
              exact ⟨x' ^ 2 + y' ^ 2, by ring⟩
            rw [hxy] at h4xy
            exact h4m h4xy
          exact ⟨y, x, by linarith, hcop.symm, hx⟩
      obtain ⟨u, v, huv, hcop', hv_odd⟩ := hodd_pair
      refine ⟨v, 2 * (u : ℤ), by omega, ?_, by omega, ?_⟩
      · have huvZ : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 = (m : ℤ) := by exact_mod_cast huv
        have hDmZ : 4 * (m : ℤ) = (D : ℤ) := by exact_mod_cast hDm
        linarith
      · have hnat : (2 * (u : ℤ)).natAbs = 2 * u := by omega
        rw [hnat]
        exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hv_odd)).mul_right hcop'.symm
    · have h4D : ¬ 4 ∣ D := by omega
      obtain ⟨x, y, hxy, hcop⟩ := exists_coprime_sq_add_sq hD.1 h4D hno_p
      have hodd_even : ∃ u v : ℕ, u ^ 2 + v ^ 2 = D ∧ Nat.Coprime u v ∧ u % 2 = 1 ∧ v % 2 = 0 := by
        have hpar : (x % 2 = 1 ∧ y % 2 = 0) ∨ (x % 2 = 0 ∧ y % 2 = 1) := by
          have hx2 : x ^ 2 % 2 = x % 2 := by
            rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [sq, Nat.mul_mod, h]
          have hy2 : y ^ 2 % 2 = y % 2 := by
            rcases Nat.mod_two_eq_zero_or_one y with h | h <;> rw [sq, Nat.mul_mod, h]
          omega
        rcases hpar with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact ⟨x, y, hxy, hcop, hx, hy⟩
        · exact ⟨y, x, by linarith, hcop.symm, hy, hx⟩
      obtain ⟨u, v, huv, hcop', hu_odd, hv_even⟩ := hodd_even
      have hv_pos : 0 < v := by
        by_contra h0
        have hv0 : v = 0 := by omega
        rw [hv0, zero_pow two_ne_zero, add_zero] at huv
        exact hD.2.2 ⟨u, by rw [← huv, sq]⟩
      let a := v / 2
      have ha_eq : 2 * a = v := by omega
      refine ⟨a, (u : ℤ), by omega, ?_, by omega, ?_⟩
      · have huvZ : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 = (D : ℤ) := by exact_mod_cast huv
        have haZ : 2 * (a : ℤ) = (v : ℤ) := by exact_mod_cast ha_eq
        rw [haZ]; exact huvZ
      · have : Nat.Coprime (2 * a) u := by rw [ha_eq]; exact hcop'.symm
        simpa using (Nat.coprime_mul_iff_left.mp this).2
  obtain ⟨a, b, ha_pos, hab_eq, hb_mod, hcop_ab⟩ := hab_ex
  let c₀ : ℤ := (b - ((D % 2 : ℕ) : ℤ)) / 2
  have hc₀_eq : 2 * c₀ + ((D % 2 : ℕ) : ℤ) = b := by omega
  let c : ℤ := c₀ % (a : ℤ)
  let k : ℤ := c₀ / (a : ℤ)
  have hc_ge : 0 ≤ c := Int.emod_nonneg c₀ (by omega)
  have hc_lt : c < (a : ℤ) := Int.emod_lt_of_pos c₀ (by omega)
  have hc₀_split : c₀ = c + k * (a : ℤ) := by
    have := Int.emod_add_mul_ediv c₀ (a : ℤ)
    linarith
  let β₀ : R_ord D := quadMk hD c₀ 1
  let β : R_ord D := quadMk hD c 1
  have hβ₀_norm : quadNorm hD β₀ = -((a : ℤ) ^ 2) := by
    have h4 := four_mul_quadNorm_mk hD c₀
    change 4 * quadNorm hD β₀ = (2 * c₀ + ((D % 2 : ℕ) : ℤ)) ^ 2 - (D : ℤ) at h4
    rw [hc₀_eq] at h4
    linarith
  have hβ_norm : quadNorm hD β = (a : ℤ) * (k ^ 2 * (a : ℤ) - k * b - (a : ℤ)) := by
    have h4 := four_mul_quadNorm_mk hD c
    change 4 * quadNorm hD β = (2 * c + ((D % 2 : ℕ) : ℤ)) ^ 2 - (D : ℤ) at h4
    have h2c : 2 * c + ((D % 2 : ℕ) : ℤ) = b - 2 * k * (a : ℤ) := by linarith
    rw [h2c] at h4
    linarith
  have ha_dvd_β : (a : ℤ) ∣ quadNorm hD β := ⟨k ^ 2 * (a : ℤ) - k * b - (a : ℤ), hβ_norm⟩
  have hgcd_ab : Int.gcd (a : ℤ) (2 * c + ((D % 2 : ℕ) : ℤ)) = 1 := by
    have h2c : 2 * c + ((D % 2 : ℕ) : ℤ) = b - 2 * k * (a : ℤ) := by linarith
    rw [h2c]
    have hdvd_eq : Int.gcd (a : ℤ) (b - 2 * k * (a : ℤ)) ∣ Int.gcd (a : ℤ) b := by
      apply Int.dvd_gcd
      · exact Int.gcd_dvd_left _ _
      · have h1 : ((Int.gcd (a : ℤ) (b - 2 * k * (a : ℤ)) : ℕ) : ℤ) ∣ (a : ℤ) :=
          Int.gcd_dvd_left _ _
        have h2 : ((Int.gcd (a : ℤ) (b - 2 * k * (a : ℤ)) : ℕ) : ℤ) ∣ (b - 2 * k * (a : ℤ)) :=
          Int.gcd_dvd_right _ _
        have h3 := dvd_add h2 (dvd_mul_of_dvd_right h1 (2 * k))
        simpa [sub_add_cancel] using h3
    have h1 : Int.gcd (a : ℤ) b = 1 := by
      simpa [Int.gcd] using hcop_ab
    rw [h1] at hdvd_eq
    exact Nat.dvd_one.mp hdvd_eq
  have hinv : IsInvertiblePrim hD a c := by
    refine ⟨ha_pos, hc_ge, hc_lt, ha_dvd_β, ?_⟩
    have hdvd : Int.gcd (a : ℤ) (Int.gcd (2 * c + ((D % 2 : ℕ) : ℤ)) (quadNorm hD β / (a : ℤ))) ∣
        Int.gcd (a : ℤ) (2 * c + ((D % 2 : ℕ) : ℤ)) := by
      apply Int.dvd_gcd
      · exact Int.gcd_dvd_left _ _
      · have h1 : ((Int.gcd (a : ℤ) (Int.gcd (2 * c + ((D % 2 : ℕ) : ℤ)) (quadNorm hD β / (a : ℤ))) : ℕ) : ℤ) ∣
            ((Int.gcd (2 * c + ((D % 2 : ℕ) : ℤ)) (quadNorm hD β / (a : ℤ)) : ℕ) : ℤ) :=
          Int.gcd_dvd_right _ _
        exact dvd_trans h1 (Int.gcd_dvd_left _ _)
    rw [hgcd_ab] at hdvd
    exact Nat.dvd_one.mp hdvd
  let P := primIdeal hD a c hinv.2.2.2.1
  have hβ₀_ne0 : β₀ ≠ 0 := fun h0 => by
    have h1 := congrArg (quadNorm hD) h0
    rw [hβ₀_norm, quadNorm_zero hD] at h1
    have : (a : ℤ) ^ 2 = 0 := by linarith
    have : a = 0 := by nlinarith
    omega
  have hβ₀K_ne0 : algebraMap (R_ord D) (K_fld D) β₀ ≠ 0 := fun h =>
    hβ₀_ne0 (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  have ha_mem_P : ((a : ℤ) : R_ord D) ∈ P := by
    change (a : ℤ) ∣ (quadCoord hD ((a : ℤ) : R_ord D)).1 - c * (quadCoord hD ((a : ℤ) : R_ord D)).2
    rw [quadCoord_intCast hD]
    simp
  have hβ₀_mem_P : β₀ ∈ P := by
    change (a : ℤ) ∣ (quadCoord hD β₀).1 - c * (quadCoord hD β₀).2
    rw [quadCoord_quadMk hD]
    refine ⟨k, ?_⟩
    dsimp only; linarith
  have hP2_eq : P * P = Ideal.span ({β₀} : Set (R_ord D)) := by
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro r hr s hs
      have hdecomp_P : ∀ w ∈ P, ∃ m n : ℤ, w = (m : R_ord D) * ((a : ℤ) : R_ord D) + (n : R_ord D) * β₀ := by
        intro w hw
        change (a : ℤ) ∣ (quadCoord hD w).1 - c * (quadCoord hD w).2 at hw
        rcases hw with ⟨t, ht⟩
        refine ⟨t - k * (quadCoord hD w).2, (quadCoord hD w).2, ?_⟩
        apply quadCoord_injective hD
        apply Prod.ext
        · have h1 := quadCoord_add hD (((t - k * (quadCoord hD w).2 : ℤ) : R_ord D) * ((a : ℤ) : R_ord D))
            (((quadCoord hD w).2 : R_ord D) * β₀)
          rw [h1]
          have hma : ((t - k * (quadCoord hD w).2 : ℤ) : R_ord D) * ((a : ℤ) : R_ord D) =
              (((t - k * (quadCoord hD w).2) * (a : ℤ) : ℤ) : R_ord D) := by push_cast; rfl
          rw [hma, quadCoord_intCast hD, quadCoord_intCast_mul hD, quadCoord_quadMk hD]
          dsimp only
          linear_combination ht - (quadCoord hD w).2 * hc₀_split
        · have h1 := quadCoord_add hD (((t - k * (quadCoord hD w).2 : ℤ) : R_ord D) * ((a : ℤ) : R_ord D))
            (((quadCoord hD w).2 : R_ord D) * β₀)
          rw [h1]
          have hma : ((t - k * (quadCoord hD w).2 : ℤ) : R_ord D) * ((a : ℤ) : R_ord D) =
              (((t - k * (quadCoord hD w).2) * (a : ℤ) : ℤ) : R_ord D) := by push_cast; rfl
          rw [hma, quadCoord_intCast hD, quadCoord_intCast_mul hD, quadCoord_quadMk hD]
          dsimp only; ring
      obtain ⟨m₁, n₁, rfl⟩ := hdecomp_P r hr
      obtain ⟨m₂, n₂, rfl⟩ := hdecomp_P s hs
      have ha2 : ((a : ℤ) : R_ord D) * ((a : ℤ) : R_ord D) = (-quadConj hD β₀) * β₀ := by
        have h1 := quadNorm_eq_mul_conj_R hD β₀
        rw [hβ₀_norm] at h1
        have h2 : (((a : ℤ) ^ 2 : ℤ) : R_ord D) = ((a : ℤ) : R_ord D) * ((a : ℤ) : R_ord D) := by
          push_cast; ring
        rw [Int.cast_neg, h2] at h1
        linear_combination -h1
      rw [Ideal.mem_span_singleton]
      refine ⟨(m₁ * m₂ : R_ord D) * (-quadConj hD β₀) +
        (m₁ * n₂ + n₁ * m₂ : R_ord D) * ((a : ℤ) : R_ord D) + (n₁ * n₂ : R_ord D) * β₀, ?_⟩
      linear_combination (m₁ * m₂ : R_ord D) * ha2
    · rw [Ideal.span_singleton_le_iff_mem]
      have hbez : (1 : ℤ) = (a : ℤ) * Int.gcdA (a : ℤ) b + b * Int.gcdB (a : ℤ) b := by
        have h1 := Int.gcd_eq_gcd_ab (a : ℤ) b
        have hg1 : (Int.gcd (a : ℤ) b : ℤ) = 1 := by
          have : Int.gcd (a : ℤ) b = 1 := by simpa [Int.gcd] using hcop_ab
          exact_mod_cast this
        rw [hg1] at h1
        exact h1
      have hbezR : (1 : R_ord D) = ((a : ℤ) : R_ord D) * (Int.gcdA (a : ℤ) b : R_ord D) +
          (b : R_ord D) * (Int.gcdB (a : ℤ) b : R_ord D) := by
        exact_mod_cast hbez
      have hbβ₀ : (b : R_ord D) * β₀ = β₀ * β₀ - ((a : ℤ) : R_ord D) * ((a : ℤ) : R_ord D) := by
        have hsq := beta_sq_eq hD c₀
        change β₀ * β₀ = ((2 * c₀ + ((D % 2 : ℕ) : ℤ) : ℤ) : R_ord D) * β₀ -
          ((quadNorm hD β₀ : ℤ) : R_ord D) at hsq
        rw [hc₀_eq, hβ₀_norm, Int.cast_neg] at hsq
        have ha2 : (((a : ℤ) ^ 2 : ℤ) : R_ord D) = ((a : ℤ) : R_ord D) * ((a : ℤ) : R_ord D) := by
          push_cast; ring
        rw [ha2] at hsq
        linear_combination -hsq
      have hβ₀_eq : β₀ = (Int.gcdA (a : ℤ) b : R_ord D) * (((a : ℤ) : R_ord D) * β₀) +
          (Int.gcdB (a : ℤ) b : R_ord D) * (β₀ * β₀ - ((a : ℤ) : R_ord D) * ((a : ℤ) : R_ord D)) := by
        calc β₀ = (1 : R_ord D) * β₀ := (one_mul β₀).symm
          _ = (((a : ℤ) : R_ord D) * (Int.gcdA (a : ℤ) b : R_ord D) +
                (b : R_ord D) * (Int.gcdB (a : ℤ) b : R_ord D)) * β₀ := by rw [← hbezR]
          _ = (Int.gcdA (a : ℤ) b : R_ord D) * (((a : ℤ) : R_ord D) * β₀) +
                (Int.gcdB (a : ℤ) b : R_ord D) * ((b : R_ord D) * β₀) := by ring
          _ = _ := by rw [hbβ₀]
      rw [hβ₀_eq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ha_mem_P hβ₀_mem_P))
        (Ideal.mul_mem_left _ _ (Ideal.sub_mem _
          (Ideal.mul_mem_mul hβ₀_mem_P hβ₀_mem_P)
          (Ideal.mul_mem_mul ha_mem_P ha_mem_P)))
  refine ⟨primInvIdeal hD hinv, Units.mk0 (algebraMap (R_ord D) (K_fld D) β₀) hβ₀K_ne0, ?_, ?_⟩
  · ext1
    rw [Units.val_pow_eq_pow_val, sq]
    change FractionalIdeal.coeIdeal P * FractionalIdeal.coeIdeal P =
      FractionalIdeal.spanSingleton (R_ord D)⁰ (algebraMap (R_ord D) (K_fld D) β₀)
    rw [← FractionalIdeal.coeIdeal_mul, hP2_eq, FractionalIdeal.coeIdeal_span_singleton]
  · change normR hD (algebraMap (R_ord D) (K_fld D) β₀) < 0
    rw [normR_algebraMap hD, hβ₀_norm]
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
    push_cast
    nlinarith

/-! ### Section 6B: Modular obstruction when `genusHasNeg D` -/

lemma neg_square_even_cases_absurd {a : ℕ} {B q₀ M k v m : ℤ}
    (hdiscM : B ^ 2 - (a : ℤ) * q₀ = M)
    (heq1M : ((a : ℤ) * k + B * v) ^ 2 + (a : ℤ) ^ 2 = M * v ^ 2)
    (heq3M : (a : ℤ) * m = 2 * B * k + q₀ * v)
    (heq4 : k ^ 2 + 1 = -v * m)
    (hcop2 : ¬ ((a : ℤ) % 2 = 0 ∧ q₀ % 2 = 0))
    (hM : M % 4 = 3 ∨ M % 4 = 0 ∨ M % 8 = 6) : False := by
  have hsq_mod4 : ∀ z : ℤ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := fun z => by
    have hz : z = 2 * (z / 2) + z % 2 := by omega
    have hr : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases hr with h | h <;> rw [hz, h] <;> ring_nf <;> omega
  have hsq_mod8 : ∀ z : ℤ, z ^ 2 % 8 = 0 ∨ z ^ 2 % 8 = 1 ∨ z ^ 2 % 8 = 4 := fun z => by
    have hz : z = 4 * (z / 4) + z % 4 := by omega
    have hr : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    rcases hr with h | h | h | h <;> rw [hz, h] <;> ring_nf <;> omega
  have h4_sum_sq : ∀ X Y : ℤ, (X ^ 2 + Y ^ 2) % 4 = 0 → X % 2 = 0 ∧ Y % 2 = 0 := fun X Y h => by
    have hX : X = 2 * (X / 2) + X % 2 := by omega
    have hY : Y = 2 * (Y / 2) + Y % 2 := by omega
    have hXr : X % 2 = 0 ∨ X % 2 = 1 := by omega
    have hYr : Y % 2 = 0 ∨ Y % 2 = 1 := by omega
    rcases hXr with hx | hx <;> rcases hYr with hy | hy
    · exact ⟨hx, hy⟩
    · rw [hX, hY, hx, hy] at h; ring_nf at h; omega
    · rw [hX, hY, hx, hy] at h; ring_nf at h; omega
    · rw [hX, hY, hx, hy] at h; ring_nf at h; omega
  have h16_sum_sq : ∀ X Y : ℤ, (X ^ 2 + Y ^ 2) % 16 = 0 → X % 4 = 0 ∧ Y % 4 = 0 := fun X Y h => by
    have h2 := h4_sum_sq X Y (by omega)
    have hX : X = 2 * (X / 2) := by omega
    have hY : Y = 2 * (Y / 2) := by omega
    rw [hX, hY] at h
    have h4' : ((X / 2) ^ 2 + (Y / 2) ^ 2) % 4 = 0 := by ring_nf at h; omega
    have h2' := h4_sum_sq (X / 2) (Y / 2) h4'
    omega
  have hv_even_props : v % 2 = 0 → v % 4 = 2 ∧ k % 2 = 1 ∧ m % 2 = 1 := fun hv2 => by
    have hk_odd : k % 2 = 1 := by
      have hk0 : k = 2 * (k / 2) + k % 2 := by omega
      have hkr : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hkr with h | h
      · rw [hk0, h] at heq4
        have hv0 : v = 2 * (v / 2) := by omega
        rw [hv0] at heq4; ring_nf at heq4; omega
      · exact h
    have hk2 : (k ^ 2 + 1) % 4 = 2 := by
      have : k = 2 * (k / 2) + 1 := by omega
      rw [this]; ring_nf; omega
    have hvm : (-v * m) % 4 = 2 := by rw [← heq4]; exact hk2
    have hv4 : v % 4 = 2 := by
      have : v % 4 = 0 ∨ v % 4 = 2 := by omega
      rcases this with h0 | h2
      · have : v = 4 * (v / 4) := by omega
        rw [this] at hvm; ring_nf at hvm; omega
      · exact h2
    have hm1 : m % 2 = 1 := by
      have : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases this with h0 | h1
      · have hv0 : v = 2 * (v / 2) := by omega
        have hm0 : m = 2 * (m / 2) := by omega
        rw [hv0, hm0] at hvm; ring_nf at hvm; omega
      · exact h1
    exact ⟨hv4, hk_odd, hm1⟩
  rcases hM with hM3 | hM4 | hM6
  · rcases (show v % 2 = 0 ∨ v % 2 = 1 by omega) with hv0 | hv1
    · obtain ⟨hv4, hk1, hm1⟩ := hv_even_props hv0
      have hv_sq4 : (M * v ^ 2) % 4 = 0 := by
        have : v = 2 * (v / 2) := by omega
        rw [this]; ring_nf; omega
      have h2 := h4_sum_sq ((a : ℤ) * k + B * v) (a : ℤ) (by rw [heq1M]; exact hv_sq4)
      have ha2 : (a : ℤ) % 2 = 0 := h2.2
      have hq1 : q₀ % 2 = 1 := by omega
      have hB2 := hsq_mod4 B
      have ha4_B1 : (a : ℤ) % 4 = 2 ∧ B % 2 = 1 := by
        have ha_r : (a : ℤ) % 4 = 0 ∨ (a : ℤ) % 4 = 2 := by omega
        have hq_r : q₀ = 2 * (q₀ / 2) + 1 := by omega
        rcases ha_r with ha0 | ha2'
        · have : (a : ℤ) = 4 * ((a : ℤ) / 4) := by omega
          rw [this] at hdiscM
          have hB3 : B ^ 2 % 4 = 3 := by
            have h1 : B ^ 2 = M + 4 * (((a : ℤ) / 4) * q₀) := by linarith
            omega
          omega
        · have : (a : ℤ) = 4 * ((a : ℤ) / 4) + 2 := by omega
          rw [this, hq_r] at hdiscM
          have hB1 : B ^ 2 % 4 = 1 := by
            have h1 : B ^ 2 = M + 2 + 4 * (((a : ℤ) / 4) * (2 * (q₀ / 2) + 1) + (q₀ / 2)) := by
              linarith
            omega
          have hB_odd : B % 2 = 1 := by
            have hBr : B % 2 = 0 ∨ B % 2 = 1 := by omega
            rcases hBr with h | h
            · have : B = 2 * (B / 2) := by omega
              rw [this] at hB1; ring_nf at hB1; omega
            · exact h
          exact ⟨ha2', hB_odd⟩
      have ha_eq : (a : ℤ) = 4 * ((a : ℤ) / 4) + 2 := by omega
      have hm_eq : m = 2 * (m / 2) + 1 := by omega
      have hB_eq : B = 2 * (B / 2) + 1 := by omega
      have hk_eq : k = 2 * (k / 2) + 1 := by omega
      have hq_eq : q₀ = 2 * (q₀ / 2) + 1 := by omega
      have hv_eq : v = 4 * (v / 4) + 2 := by omega
      rw [ha_eq, hm_eq, hB_eq, hk_eq, hq_eq, hv_eq] at heq3M
      ring_nf at heq3M; omega
    · have hv_sq : v ^ 2 % 4 = 1 := by
        have : v = 2 * (v / 2) + 1 := by omega
        rw [this]; ring_nf; omega
      have hRHS3 : (M * v ^ 2) % 4 = 3 := by
        have hM' : M = 4 * (M / 4) + 3 := by omega
        have hv : v ^ 2 = 4 * (v ^ 2 / 4) + 1 := by omega
        rw [hM', hv]; ring_nf; omega
      have hX := hsq_mod4 ((a : ℤ) * k + B * v)
      have hY := hsq_mod4 (a : ℤ)
      rw [← heq1M] at hRHS3
      omega
  · rcases (show v % 2 = 0 ∨ v % 2 = 1 by omega) with hv0 | hv1
    · obtain ⟨hv4, _, _⟩ := hv_even_props hv0
      have h16 : (M * v ^ 2) % 16 = 0 := by
        have hM' : M = 4 * (M / 4) := by omega
        have hv : v = 2 * (v / 2) := by omega
        rw [hM', hv]; ring_nf; omega
      have h4 := h16_sum_sq ((a : ℤ) * k + B * v) (a : ℤ) (by rw [heq1M]; exact h16)
      have hq1 : q₀ % 2 = 1 := by omega
      have hB2 : B % 2 = 0 := by
        have ha0 : (a : ℤ) = 4 * ((a : ℤ) / 4) := by omega
        have hv0' : v = 4 * (v / 4) + 2 := by omega
        have hBv : (B * v) % 4 = 0 := by
          have h41 := h4.1
          rw [ha0] at h41; ring_nf at h41; omega
        rw [hv0'] at hBv
        have hBr : B % 2 = 0 ∨ B % 2 = 1 := by omega
        rcases hBr with h | h
        · exact h
        · have : B = 2 * (B / 2) + 1 := by omega
          rw [this] at hBv; ring_nf at hBv; omega
      have ha0 : (a : ℤ) = 4 * ((a : ℤ) / 4) := by omega
      have hB0 : B = 2 * (B / 2) := by omega
      have hq_eq : q₀ = 2 * (q₀ / 2) + 1 := by omega
      have hv_eq : v = 4 * (v / 4) + 2 := by omega
      rw [ha0, hB0, hq_eq, hv_eq] at heq3M
      ring_nf at heq3M; omega
    · have h4 : (M * v ^ 2) % 4 = 0 := by
        have hM' : M = 4 * (M / 4) := by omega
        rw [hM']; ring_nf; omega
      have h2 := h4_sum_sq ((a : ℤ) * k + B * v) (a : ℤ) (by rw [heq1M]; exact h4)
      have hq1 : q₀ % 2 = 1 := by omega
      have ha0 : (a : ℤ) = 2 * ((a : ℤ) / 2) := by omega
      have hq_eq : q₀ = 2 * (q₀ / 2) + 1 := by omega
      have hv_eq : v = 2 * (v / 2) + 1 := by omega
      rw [ha0, hq_eq, hv_eq] at heq3M
      ring_nf at heq3M; omega
  · rcases (show v % 2 = 0 ∨ v % 2 = 1 by omega) with hv0 | hv1
    · obtain ⟨hv4, _, _⟩ := hv_even_props hv0
      have hv_sq4 : (M * v ^ 2) % 4 = 0 := by
        have : v = 2 * (v / 2) := by omega
        rw [this]; ring_nf; omega
      have h2 := h4_sum_sq ((a : ℤ) * k + B * v) (a : ℤ) (by rw [heq1M]; exact hv_sq4)
      let a₀ : ℤ := (a : ℤ) / 2
      let v₀ : ℤ := v / 2
      have ha_eq : (a : ℤ) = 2 * a₀ := by omega
      have hv_eq : v = 2 * v₀ := by omega
      have hv₀_odd : v₀ % 2 = 1 := by omega
      have heq_div : (a₀ * k + B * v₀) ^ 2 + a₀ ^ 2 = M * v₀ ^ 2 := by
        rw [ha_eq, hv_eq] at heq1M; linarith
      have hv0_sq : v₀ ^ 2 % 8 = 1 := by
        have hq := (show (v₀ / 2) % 2 = 0 ∨ (v₀ / 2) % 2 = 1 by omega)
        rcases hq with h0 | h1
        · have : v₀ = 4 * ((v₀ / 2) / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        · have : v₀ = 4 * ((v₀ / 2) / 2) + 3 := by omega
          rw [this]; ring_nf; omega
      have hRHS6 : (M * v₀ ^ 2) % 8 = 6 := by
        have hM' : M = 8 * (M / 8) + 6 := by omega
        have hv : v₀ ^ 2 = 8 * (v₀ ^ 2 / 8) + 1 := by omega
        rw [hM', hv]; ring_nf; omega
      have hX := hsq_mod8 (a₀ * k + B * v₀)
      have hY := hsq_mod8 a₀
      rw [← heq_div] at hRHS6
      omega
    · have hv_sq : v ^ 2 % 8 = 1 := by
        have hq := (show (v / 2) % 2 = 0 ∨ (v / 2) % 2 = 1 by omega)
        rcases hq with h0 | h1
        · have : v = 4 * ((v / 2) / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        · have : v = 4 * ((v / 2) / 2) + 3 := by omega
          rw [this]; ring_nf; omega
      have hRHS6 : (M * v ^ 2) % 8 = 6 := by
        have hM' : M = 8 * (M / 8) + 6 := by omega
        have hv : v ^ 2 = 8 * (v ^ 2 / 8) + 1 := by omega
        rw [hM', hv]; ring_nf; omega
      have hX := hsq_mod8 ((a : ℤ) * k + B * v)
      have hY := hsq_mod8 (a : ℤ)
      rw [← heq1M] at hRHS6
      omega

lemma pos_norm_of_hasNeg {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (hhas : genusHasNeg D)
    (I : OMA.S_mo_245276.InvFracIdeal D) (α : (K_fld D)ˣ)
    (hα : I ^ 2 = OMA.S_mo_245276.principalFracIdealHom D α) :
    0 < normR hD (α : K_fld D) := by
  by_contra hng
  have hα_ne : normR hD (α : K_fld D) ≠ 0 := fun h => α.ne_zero ((normR_eq_zero_iff hD _).mp h)
  have hα_neg : normR hD (α : K_fld D) < 0 := lt_of_le_of_ne (not_lt.mp hng) hα_ne
  obtain ⟨q, hq, a, c, hinv, hIeq⟩ := invFrac_hnf hD I
  let Pinv := primInvIdeal hD hinv
  let P := primIdeal hD a c hinv.2.2.2.1
  let γ : (K_fld D)ˣ := (ratUnit q hq.ne')⁻¹ ^ 2 * α
  have hP2 : Pinv ^ 2 = OMA.S_mo_245276.principalFracIdealHom D γ := by
    have h1 : OMA.S_mo_245276.principalFracIdealHom D (ratUnit q hq.ne') ^ 2 * Pinv ^ 2 =
        OMA.S_mo_245276.principalFracIdealHom D α := by
      rw [← mul_pow, ← hIeq, hα]
    rw [map_mul, map_pow, map_inv]
    calc Pinv ^ 2 = (OMA.S_mo_245276.principalFracIdealHom D (ratUnit q hq.ne'))⁻¹ ^ 2 *
          (OMA.S_mo_245276.principalFracIdealHom D (ratUnit q hq.ne') ^ 2 * Pinv ^ 2) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, one_mul]
      _ = (OMA.S_mo_245276.principalFracIdealHom D (ratUnit q hq.ne'))⁻¹ ^ 2 *
          OMA.S_mo_245276.principalFracIdealHom D α := by rw [h1]
  have hγ_neg : normR hD (γ : K_fld D) < 0 := by
    have hqR : normR hD ((ratUnit q hq.ne' : (K_fld D)ˣ) : K_fld D) = (q : ℝ) ^ 2 :=
      normR_ratCast hD q
    have hq_pos : (0 : ℝ) < (q : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hq)
    have hmul : normR hD ((ratUnit q hq.ne' : (K_fld D)ˣ) : K_fld D) ^ 2 * normR hD (γ : K_fld D) =
        normR hD (α : K_fld D) := by
      rw [← map_pow, ← map_mul]
      congr 1
      have : ((ratUnit q hq.ne' : (K_fld D)ˣ) : K_fld D) ^ 2 * (γ : K_fld D) = (α : K_fld D) := by
        simp only [γ, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ratUnit q hq.ne').ne_zero, one_pow, one_mul]
      exact this
    rw [hqR] at hmul
    nlinarith [sq_pos_of_pos hq_pos]
  have hγ_norm : normR hD (γ : K_fld D) = -((a : ℝ) ^ 2) := by
    have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast hinv.1.ne'
    have hpr_eq : OMA.S_mo_245276.principalFracIdealHom D (ratUnit (a : ℚ) ha_ne ^ 2) =
        OMA.S_mo_245276.principalFracIdealHom D (γ * Units.map (conjK hD).toMonoidHom γ) := by
      rw [map_pow, ← primInvIdeal_mul_conj hD hinv, mul_pow, map_mul, ← hP2, ← conjInv_principal hD,
        ← hP2, map_pow]
    obtain ⟨u, hu⟩ := unit_of_principal_eq hpr_eq
    have hu_conj : quadConj hD u.val = u.val := by
      apply IsFractionRing.injective (R_ord D) (K_fld D)
      have haK0 : ((ratUnit (a : ℚ) ha_ne ^ 2 : (K_fld D)ˣ) : K_fld D) ≠ 0 :=
        (ratUnit (a : ℚ) ha_ne ^ 2).ne_zero
      apply mul_right_cancel₀ haK0
      rw [← conjK_algebraMap hD]
      have hcq : conjK hD ((ratUnit (a : ℚ) ha_ne ^ 2 : (K_fld D)ˣ) : K_fld D) =
          ((ratUnit (a : ℚ) ha_ne ^ 2 : (K_fld D)ˣ) : K_fld D) := by
        rw [Units.val_pow_eq_pow_val, map_pow]
        congr 1
        change conjK hD (algebraMap ℚ (K_fld D) (a : ℚ)) = algebraMap ℚ (K_fld D) (a : ℚ)
        simp
      have h1 : conjK hD (algebraMap (R_ord D) (K_fld D) u.val *
            ((ratUnit (a : ℚ) ha_ne ^ 2 : (K_fld D)ˣ) : K_fld D)) =
          algebraMap (R_ord D) (K_fld D) u.val *
            ((ratUnit (a : ℚ) ha_ne ^ 2 : (K_fld D)ˣ) : K_fld D) := by
        rw [← hu, Units.val_mul]
        change conjK hD ((γ : K_fld D) * conjK hD (γ : K_fld D)) =
          (γ : K_fld D) * conjK hD (γ : K_fld D)
        rw [map_mul, conjK_invol hD, mul_comm]
      rw [map_mul, hcq] at h1
      exact h1
    have hu_sq : (u.val : ℝ) ^ 2 = (quadNorm hD u.val : ℝ) := by
      rw [quadNorm_cast_eq_mul_conj hD, hu_conj, sq]
    have hnorm_eq : normR hD (γ : K_fld D) = (u.val : ℝ) * (a : ℝ) ^ 2 := by
      have h1 := congrArg emb hu
      rw [Units.val_mul, map_mul] at h1
      conv_rhs at h1 => rw [map_mul, emb_algebraMap]
      have ha_emb : emb ((ratUnit (a : ℚ) ha_ne ^ 2 : (K_fld D)ˣ) : K_fld D) = (a : ℝ) ^ 2 := by
        rw [Units.val_pow_eq_pow_val, map_pow]
        change emb (algebraMap ℚ (K_fld D) (a : ℚ)) ^ 2 = (a : ℝ) ^ 2
        rw [show algebraMap ℚ (K_fld D) (a : ℚ) = (a : K_fld D) by simp, map_natCast]
      rw [ha_emb] at h1
      exact h1
    have hu_m1 : (u.val : ℝ) = -1 := by
      rcases (isUnit_quadOrder_iff hD u.val).mp ⟨u, rfl⟩ with h1 | hm1
      · rw [h1] at hu_sq; norm_num at hu_sq
        rcases hu_sq with h1' | hm1'
        · have hu1 : (u.val : ℝ) = 1 := by simp [h1']
          have ha2 : (0 : ℝ) < (a : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hinv.1)
          nlinarith
        · exact hm1'
      · rw [hm1] at hu_sq; norm_num at hu_sq
        nlinarith [sq_nonneg (u.val : ℝ)]
    rw [hnorm_eq, hu_m1]; ring
  have hγ_mem_P : (γ : K_fld D) ∈ (FractionalIdeal.coeIdeal P : FractionalIdeal (R_ord D)⁰ (K_fld D)) := by
    have h1 : (γ : K_fld D) ∈ (Pinv ^ 2).val := by
      rw [hP2]
      exact FractionalIdeal.mem_spanSingleton_self (R_ord D)⁰ (γ : K_fld D)
    have hle : (Pinv ^ 2).val ≤ (FractionalIdeal.coeIdeal P : FractionalIdeal (R_ord D)⁰ (K_fld D)) := by
      rw [Units.val_pow_eq_pow_val, sq]
      change (FractionalIdeal.coeIdeal P : FractionalIdeal (R_ord D)⁰ (K_fld D)) *
        FractionalIdeal.coeIdeal P ≤ FractionalIdeal.coeIdeal P
      rw [← FractionalIdeal.coeIdeal_mul]
      exact (FractionalIdeal.coeIdeal_le_coeIdeal (K_fld D)).mpr Ideal.mul_le_left
    exact hle h1
  rw [FractionalIdeal.mem_coeIdeal] at hγ_mem_P
  obtain ⟨x, hxP, hx_eq⟩ := hγ_mem_P
  have hx_norm : quadNorm hD x = -((a : ℤ) ^ 2) := by
    have hR : ((quadNorm hD x : ℤ) : ℝ) = ((-((a : ℤ) ^ 2) : ℤ) : ℝ) := by
      rw [← normR_algebraMap hD x, hx_eq, hγ_norm]
      push_cast; rfl
    exact Int.cast_injective hR
  let β : R_ord D := quadMk hD c 1
  let b : ℤ := 2 * c + ((D % 2 : ℕ) : ℤ)
  let q₀ : ℤ := quadNorm hD β / (a : ℤ)
  have hβ_norm : quadNorm hD β = (a : ℤ) * q₀ :=
    (Int.mul_ediv_cancel' hinv.2.2.2.1).symm
  have hdisc : b ^ 2 - 4 * (a : ℤ) * q₀ = (D : ℤ) := by
    have h4 := four_mul_quadNorm_mk hD c
    change 4 * quadNorm hD β = b ^ 2 - (D : ℤ) at h4
    rw [hβ_norm] at h4
    linarith
  have hgcd : Int.gcd (a : ℤ) (Int.gcd b q₀) = 1 := hinv.2.2.2.2
  have hx_dvd : (a : ℤ) ∣ (quadCoord hD x).1 - c * (quadCoord hD x).2 := hxP
  let v : ℤ := (quadCoord hD x).2
  let k : ℤ := ((quadCoord hD x).1 - c * v) / (a : ℤ)
  have hx_c1 : (quadCoord hD x).1 = k * (a : ℤ) + c * v := by
    have h1 := Int.mul_ediv_cancel' hx_dvd
    change (a : ℤ) * k = (quadCoord hD x).1 - c * v at h1
    linarith
  have hx_eq_comb : x = ((k * (a : ℤ) : ℤ) : R_ord D) + (v : R_ord D) * β := by
    apply quadCoord_injective hD
    rw [quadCoord_add hD, quadCoord_intCast hD, quadCoord_intCast_mul hD, quadCoord_quadMk hD]
    apply Prod.ext
    · dsimp only; linarith
    · dsimp only; simp [v]
  have heq1 : (2 * (a : ℤ) * k + b * v) ^ 2 + (2 * (a : ℤ)) ^ 2 = (D : ℤ) * v ^ 2 := by
    have h4 := four_mul_quadNorm hD x
    rw [hx_norm, hx_c1] at h4
    change 4 * -((a : ℤ) ^ 2) =
      (2 * (k * (a : ℤ) + c * v) + ((D % 2 : ℕ) : ℤ) * v) ^ 2 - (D : ℤ) * v ^ 2 at h4
    have hlin : 2 * (k * (a : ℤ) + c * v) + ((D % 2 : ℕ) : ℤ) * v = 2 * (a : ℤ) * k + b * v := by
      simp only [b]; ring
    rw [hlin] at h4
    linarith
  have heq2 : (a : ℤ) * (k ^ 2 + 1) + b * k * v + q₀ * v ^ 2 = 0 := by
    have h4a : 4 * (a : ℤ) * ((a : ℤ) * (k ^ 2 + 1) + b * k * v + q₀ * v ^ 2) = 0 := by
      linear_combination heq1 - v ^ 2 * hdisc
    have ha0 : (4 * (a : ℤ)) ≠ 0 := by have := hinv.1; omega
    exact (mul_eq_zero.mp h4a).resolve_left ha0
  have hβ_mem_P : β ∈ P := by
    change (a : ℤ) ∣ (quadCoord hD β).1 - c * (quadCoord hD β).2
    rw [quadCoord_quadMk hD]; simp
  have hβ2_mem : algebraMap (R_ord D) (K_fld D) (β * β) ∈
      FractionalIdeal.spanSingleton (R_ord D)⁰ (algebraMap (R_ord D) (K_fld D) x) := by
    rw [hx_eq]
    have h1 : algebraMap (R_ord D) (K_fld D) β ∈
        (FractionalIdeal.coeIdeal P : FractionalIdeal (R_ord D)⁰ (K_fld D)) :=
      FractionalIdeal.mem_coeIdeal_of_mem (R_ord D)⁰ hβ_mem_P
    have h2 : algebraMap (R_ord D) (K_fld D) (β * β) ∈
        (FractionalIdeal.coeIdeal P : FractionalIdeal (R_ord D)⁰ (K_fld D)) *
        FractionalIdeal.coeIdeal P := by
      rw [map_mul]
      exact FractionalIdeal.mul_mem_mul h1 h1
    have h3 : (Pinv ^ 2).val = FractionalIdeal.spanSingleton (R_ord D)⁰ (γ : K_fld D) :=
      congrArg Units.val hP2
    rw [Units.val_pow_eq_pow_val, sq] at h3
    change (FractionalIdeal.coeIdeal P : FractionalIdeal (R_ord D)⁰ (K_fld D)) *
      FractionalIdeal.coeIdeal P =
      FractionalIdeal.spanSingleton (R_ord D)⁰ (γ : K_fld D) at h3
    rwa [← h3]
  rw [FractionalIdeal.mem_spanSingleton] at hβ2_mem
  obtain ⟨y, hy⟩ := hβ2_mem
  have hyx : y * x = β * β := by
    apply IsFractionRing.injective (R_ord D) (K_fld D)
    rw [map_mul, ← Algebra.smul_def, hy]
  let m : ℤ := -(quadCoord hD y).2
  have heq3 : (a : ℤ) * m = k * b + v * q₀ := by
    have hmul_conj : y * ((quadNorm hD x : ℤ) : R_ord D) = β * β * quadConj hD x := by
      rw [quadNorm_eq_mul_conj_R hD x, ← mul_assoc, hyx]
    have hconj_x : quadConj hD x = ((k * (a : ℤ) : ℤ) : R_ord D) + (v : R_ord D) * quadConj hD β := by
      change quadConjEquiv hD x = _
      rw [hx_eq_comb, map_add, map_mul]
      change quadConj hD ((k * (a : ℤ) : ℤ) : R_ord D) + quadConj hD (v : R_ord D) * quadConj hD β = _
      rw [quadConj_intCast hD, quadConj_intCast hD]
    have hβ_sq : β * β = (b : R_ord D) * β - (((a : ℤ) * q₀ : ℤ) : R_ord D) := by
      have h1 := beta_sq_eq hD c
      change β * β = (b : R_ord D) * β - ((quadNorm hD β : ℤ) : R_ord D) at h1
      rw [hβ_norm] at h1
      exact h1
    have hβ_normR : β * quadConj hD β = (((a : ℤ) * q₀ : ℤ) : R_ord D) := by
      rw [← quadNorm_eq_mul_conj_R hD β, hβ_norm]
    have hRHS : β * β * quadConj hD x =
        (((a : ℤ) * (k * b + v * q₀) : ℤ) : R_ord D) * β -
        (((a : ℤ) * k * (a : ℤ) * q₀ : ℤ) : R_ord D) := by
      rw [hconj_x, mul_add]
      have hterm1 : β * β * ((k * (a : ℤ) : ℤ) : R_ord D) =
          (((a : ℤ) * k * b : ℤ) : R_ord D) * β - (((a : ℤ) * k * (a : ℤ) * q₀ : ℤ) : R_ord D) := by
        rw [hβ_sq]; push_cast; ring
      have hterm2 : β * β * ((v : R_ord D) * quadConj hD β) =
          (((a : ℤ) * (v * q₀) : ℤ) : R_ord D) * β := by
        calc β * β * ((v : R_ord D) * quadConj hD β)
            = (v : R_ord D) * (β * quadConj hD β) * β := by ring
          _ = (v : R_ord D) * (((a : ℤ) * q₀ : ℤ) : R_ord D) * β := by rw [hβ_normR]
          _ = (((a : ℤ) * (v * q₀) : ℤ) : R_ord D) * β := by push_cast; ring
      rw [hterm1, hterm2]; push_cast; ring
    rw [hx_norm, hRHS] at hmul_conj
    have hcoord2 := congrArg (fun z => (quadCoord hD z).2) hmul_conj
    rw [mul_comm y, quadCoord_intCast_mul hD, quadCoord_sub hD, quadCoord_intCast_mul hD,
      quadCoord_quadMk hD, quadCoord_intCast hD] at hcoord2
    dsimp only at hcoord2
    have ha0 : (a : ℤ) ≠ 0 := by have := hinv.1; omega
    have hlin : (a : ℤ) * ((a : ℤ) * m - (k * b + v * q₀)) = 0 := by
      simp only [m]; linarith
    have hzero := (mul_eq_zero.mp hlin).resolve_left ha0
    linarith
  have heq4 : k ^ 2 + 1 = -v * m := by
    have h1 : (a : ℤ) * (k ^ 2 + 1 + v * m) = 0 := by
      linear_combination heq2 + v * heq3
    have ha0 : (a : ℤ) ≠ 0 := by have := hinv.1; omega
    have hzero := (mul_eq_zero.mp h1).resolve_left ha0
    linarith
  rcases hhas with ⟨p, hp_mem, hp4⟩ | hmod12 | hmod16 | hmod24 | hmod0
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpD : p ∣ D := Nat.dvd_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    have hp_dvd_sum : (p : ℤ) ∣ (2 * (a : ℤ) * k + b * v) ^ 2 + (2 * (a : ℤ)) ^ 2 := by
      rw [heq1]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpD) _
    have h2a_zero : ((2 * (a : ℤ) : ℤ) : ZMod p) = 0 := by
      by_contra hne
      have hsqZ : ((2 * (a : ℤ) * k + b * v : ℤ) : ZMod p) ^ 2 +
          ((2 * (a : ℤ) : ℤ) : ZMod p) ^ 2 = 0 := by
        have h1 : (((2 * (a : ℤ) * k + b * v) ^ 2 + (2 * (a : ℤ)) ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd_sum
        rw [Int.cast_add, Int.cast_pow, Int.cast_pow] at h1
        exact h1
      have hsq_eq : ((2 * (a : ℤ) * k + b * v : ℤ) : ZMod p) ^ 2 =
          -((2 * (a : ℤ) : ℤ) : ZMod p) ^ 2 := eq_neg_of_add_eq_zero_left hsqZ
      exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hne hsq_eq hp4
    have hp_dvd_2a : (p : ℤ) ∣ 2 * (a : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h2a_zero
    have hp_dvd_a : (p : ℤ) ∣ (a : ℤ) := by
      have hp2 : p ∣ 2 * a := by exact_mod_cast hp_dvd_2a
      have hpa : p ∣ a := (hp.dvd_mul.mp hp2).resolve_left (fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega)
      exact_mod_cast hpa
    have hp_dvd_b : (p : ℤ) ∣ b := by
      have hb2 : (p : ℤ) ∣ b ^ 2 := by
        have : b ^ 2 = (D : ℤ) + 4 * (a : ℤ) * q₀ := by linarith
        rw [this]
        exact dvd_add (Int.natCast_dvd_natCast.mpr hpD)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp_dvd_a 4) q₀)
      have hbN : p ∣ b.natAbs ^ 2 := by
        have : (p : ℤ) ∣ (b.natAbs : ℤ) ^ 2 := by simpa [Int.natAbs_sq] using hb2
        exact_mod_cast this
      exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hbN)
    have hp_ndvd_q0 : ¬ (p : ℤ) ∣ q₀ := by
      intro hq0
      have hd1 : p ∣ Int.gcd b q₀ := Int.dvd_gcd hp_dvd_b hq0
      have hd2 : p ∣ Int.gcd (a : ℤ) (Int.gcd b q₀) :=
        Int.dvd_gcd hp_dvd_a (Int.natCast_dvd_natCast.mpr hd1)
      rw [hgcd] at hd2
      exact hp.not_dvd_one hd2
    have hp_dvd_v : (p : ℤ) ∣ v := by
      have hqv2 : (p : ℤ) ∣ q₀ * v ^ 2 := by
        have : q₀ * v ^ 2 = -((a : ℤ) * (k ^ 2 + 1) + b * k * v) := by linarith
        rw [this]
        exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left hp_dvd_a _)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd_b _) _))
      have hqv2N : p ∣ q₀.natAbs * v.natAbs ^ 2 := by
        have : (p : ℤ) ∣ ((q₀.natAbs * v.natAbs ^ 2 : ℕ) : ℤ) := by
          have h1 : (q₀ * v ^ 2).natAbs = q₀.natAbs * v.natAbs ^ 2 := by
            rw [Int.natAbs_mul, Int.natAbs_pow]
          rw [← h1]
          exact Int.natCast_dvd_natCast.mpr (Int.natCast_dvd.mp hqv2)
        exact_mod_cast this
      have hnq0N : ¬ p ∣ q₀.natAbs := fun h => hp_ndvd_q0 (Int.natCast_dvd.mpr h)
      have hv2N : p ∣ v.natAbs ^ 2 := (hp.dvd_mul.mp hqv2N).resolve_left hnq0N
      exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hv2N)
    have hp_dvd_k2 : (p : ℤ) ∣ k ^ 2 + 1 := by
      rw [heq4]
      exact dvd_mul_of_dvd_left (dvd_neg.mpr hp_dvd_v) m
    have hk_sq : ((k : ℤ) : ZMod p) ^ 2 = -(1 : ZMod p) ^ 2 := by
      have h1 : ((k ^ 2 + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd_k2
      push_cast at h1
      rw [one_pow]
      exact eq_neg_of_add_eq_zero_left h1
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' one_ne_zero hk_sq hp4
  all_goals
    have hD2 : D % 2 = 0 := by omega
    let M : ℤ := ((D / 4 : ℕ) : ℤ)
    have hDM : (D : ℤ) = 4 * M := by omega
    let B : ℤ := c
    have hbB : b = 2 * B := by simp only [b, B, hD2]; ring
    have hdiscM : B ^ 2 - (a : ℤ) * q₀ = M := by rw [hbB, hDM] at hdisc; linarith
    have heq1M : ((a : ℤ) * k + B * v) ^ 2 + (a : ℤ) ^ 2 = M * v ^ 2 := by
      rw [hbB, hDM] at heq1; linarith
    have heq3M : (a : ℤ) * m = 2 * B * k + q₀ * v := by rw [hbB] at heq3; linarith
    have hcop2 : ¬ ((a : ℤ) % 2 = 0 ∧ q₀ % 2 = 0) := by
      rintro ⟨ha2, hq2⟩
      have hd1 : 2 ∣ Int.gcd b q₀ := by
        apply Int.dvd_gcd
        · rw [hbB]; exact ⟨B, rfl⟩
        · omega
      have hd2 : 2 ∣ Int.gcd (a : ℤ) (Int.gcd b q₀) :=
        Int.dvd_gcd (by omega) (Int.natCast_dvd_natCast.mpr hd1)
      rw [hgcd] at hd2
      omega
    exact neg_square_even_cases_absurd hdiscM heq1M heq3M heq4 hcop2 (by omega)

lemma not_hasNegUnit_of_hasNeg {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (hhas : genusHasNeg D) : ¬ hasNegUnit hD := by
  rintro ⟨η, hη⟩
  let ηK : (K_fld D)ˣ := Units.map (algebraMap (R_ord D) (K_fld D)).toMonoidHom η
  have h1 : (1 : OMA.S_mo_245276.InvFracIdeal D) ^ 2 =
      OMA.S_mo_245276.principalFracIdealHom D ηK := by
    rw [one_pow]
    ext1
    change (1 : FractionalIdeal (R_ord D)⁰ (K_fld D)) =
      FractionalIdeal.spanSingleton (R_ord D)⁰ (algebraMap (R_ord D) (K_fld D) η.val)
    rw [← FractionalIdeal.coeIdeal_span_singleton,
      Ideal.span_singleton_eq_top.mpr η.isUnit, FractionalIdeal.coeIdeal_top]
  have hpos := pos_norm_of_hasNeg hD hhas 1 ηK h1
  have hneg : normR hD (ηK : K_fld D) = -1 := by
    change normR hD (algebraMap (R_ord D) (K_fld D) η.val) = -1
    rw [normR_algebraMap hD, hη]; norm_num
  linarith

/-! ### Section 7: Final Gauss-Dirichlet genus theorem -/

theorem h2_formula (D : ℕ) (hD : OMA.S_mo_245276.IsQuadDisc D) :
    OMA.S_mo_245276.h2 D =
      if genusHasNeg D then 2 ^ (genusMu D - 2) else 2 ^ (genusMu D - 1) := by
  rw [h2_eq_card_tor2]
  by_cases hhas : genusHasNeg D
  · rw [if_pos hhas]
    have hpos : ¬ hasNegUnit hD := not_hasNegUnit_of_hasNeg hD hhas
    have hker_top : (tor2SignHom hD hpos).ker = ⊤ := by
      ext c
      simp only [MonoidHom.mem_ker, Subgroup.mem_top, iff_true]
      obtain ⟨I, α, hI, hα⟩ := tor2_rep_exists c
      change tor2SignFun hD c = 1
      rw [tor2SignFun_apply hD hpos hI hα, if_pos (pos_norm_of_hasNeg hD hhas I α hα)]
    have hcard_eq : Nat.card (Tor2 D) = Nat.card (tor2SignHom hD hpos).ker := by
      rw [hker_top]
      exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
    rw [hcard_eq]
    exact (card_ker_tor2SignHom hD hpos).1
  · rw [if_neg hhas]
    by_cases hneg : hasNegUnit hD
    · exact card_tor2_of_negUnit hD hneg
    · obtain ⟨hker_card, hmu2⟩ := card_ker_tor2SignHom hD hneg
      obtain ⟨I₀, α₀, hα₀, hnorm₀⟩ := exists_neg_square_of_not_hasNeg hD hhas
      let c₀ : Tor2 D := ⟨QuotientGroup.mk I₀, by
        show (QuotientGroup.mk I₀ : OMA.S_mo_245276.OrderPicardGroup D) ^ 2 = 1
        rw [← QuotientGroup.mk_pow, hα₀]
        exact (QuotientGroup.eq_one_iff _).mpr ⟨α₀, rfl⟩⟩
      have hc₀_val : tor2SignHom hD hneg c₀ = -1 := by
        change tor2SignFun hD c₀ = -1
        rw [tor2SignFun_apply hD hneg (I := I₀) (α := α₀) rfl hα₀, if_neg (not_lt.mpr hnorm₀.le)]
      have hsurj : Function.Surjective (tor2SignHom hD hneg) := by
        intro s
        rcases Int.units_eq_one_or s with rfl | rfl
        · exact ⟨1, map_one _⟩
        · exact ⟨c₀, hc₀_val⟩
      have hrange_card : Nat.card (tor2SignHom hD hneg).range = 2 := by
        rw [MonoidHom.range_eq_top.mpr hsurj, Nat.card_congr Subgroup.topEquiv.toEquiv,
          Nat.card_eq_fintype_card]
        decide
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (tor2SignHom hD hneg).ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (tor2SignHom hD hneg)).toEquiv,
        hrange_card, hker_card] at hmul
      rw [hmul, show genusMu D - 1 = (genusMu D - 2) + 1 by omega, pow_succ, mul_comm]

end

end OMA_mo_245276_H1

theorem OMA.solution : OMA.R_mo_245276_R1.H1 := by
  intro D hD
  have h := OMA_mo_245276_H1.h2_formula D hD
  dsimp only [OMA_mo_245276_H1.genusHasNeg, OMA_mo_245276_H1.genusMu] at h
  dsimp only
  rw [h]
  simp
