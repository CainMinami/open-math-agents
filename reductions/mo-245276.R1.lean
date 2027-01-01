import OMAStatements.S_mo_245276

-- Reduction mo-245276.R1 of An asymptotic formula involving the 2-torsion subgroup of the class group of real quadratic fields
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_245276_R1

open Filter
open scoped BigOperators Topology Classical

section Unconditional

private lemma isQuadDisc_ge_five {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) : 5 ≤ D := by
  rcases hD with ⟨hpos, hmod, hnsq⟩
  by_contra hlt
  have hlt' : D < 5 := Nat.lt_of_not_ge hlt
  interval_cases D
  · exact hnsq ⟨1, by norm_num⟩
  · omega
  · omega
  · exact hnsq ⟨2, by norm_num⟩

private lemma isQuadDisc_sqrt_gt_two {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    (2 : ℝ) < Real.sqrt (D : ℝ) := by
  have h5 : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast isQuadDisc_ge_five hD
  have h4 : (2 : ℝ) ^ 2 < (D : ℝ) := by linarith
  calc
    (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := by norm_num
    _ < Real.sqrt (D : ℝ) := Real.sqrt_lt_sqrt (by norm_num) h4

private lemma irrational_sqrt_of_isQuadDisc {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    Irrational (Real.sqrt (D : ℝ)) :=
  irrational_sqrt_natCast_iff.mpr hD.2.2

private lemma quadGen_sq {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    OMA.S_mo_245276.quadGen D ^ 2 =
      ((D % 2 : ℕ) : ℝ) * OMA.S_mo_245276.quadGen D + (((D - D % 2) / 4 : ℕ) : ℝ) := by
  unfold OMA.S_mo_245276.quadGen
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

private lemma quad_linear_unique {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    {a b a' b' : ℤ}
    (h : (a : ℝ) + (b : ℝ) * OMA.S_mo_245276.quadGen D =
         (a' : ℝ) + (b' : ℝ) * OMA.S_mo_245276.quadGen D) :
    a = a' ∧ b = b' := by
  have hirr := irrational_sqrt_of_isQuadDisc hD
  unfold OMA.S_mo_245276.quadGen at h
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

private def quadOrderCarrier (D : ℕ) : Set ℝ :=
  {r : ℝ | ∃ a b : ℤ, r = (a : ℝ) + (b : ℝ) * OMA.S_mo_245276.quadGen D}

private def quadOrderSubring {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) : Subring ℝ where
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
    have hsq : OMA.S_mo_245276.quadGen D ^ 2 =
        (tN : ℝ) * OMA.S_mo_245276.quadGen D + (cN : ℝ) := quadGen_sq hD
    push_cast
    linear_combination (b₁ : ℝ) * (b₂ : ℝ) * hsq

private lemma mem_quadOrder_iff {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (r : ℝ) :
    r ∈ OMA.S_mo_245276.quadOrder D ↔
      ∃ a b : ℤ, r = (a : ℝ) + (b : ℝ) * OMA.S_mo_245276.quadGen D := by
  constructor
  · intro hr
    have hr' : r ∈ Algebra.adjoin ℤ ({OMA.S_mo_245276.quadGen D} : Set ℝ) := hr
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
    have hgen : OMA.S_mo_245276.quadGen D ∈ OMA.S_mo_245276.quadOrder D :=
      Algebra.subset_adjoin (Set.mem_singleton _)
    have ha : (a : ℝ) ∈ OMA.S_mo_245276.quadOrder D := intCast_mem _ a
    have hb : (b : ℝ) ∈ OMA.S_mo_245276.quadOrder D := intCast_mem _ b
    exact add_mem ha (mul_mem hb hgen)

private noncomputable def quadCoord {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (x : OMA.S_mo_245276.quadOrder D) : ℤ × ℤ :=
  let h := (mem_quadOrder_iff hD (x : ℝ)).mp x.2
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

private lemma quadCoord_spec {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (x : OMA.S_mo_245276.quadOrder D) :
    (x : ℝ) = ((quadCoord hD x).1 : ℝ) + ((quadCoord hD x).2 : ℝ) * OMA.S_mo_245276.quadGen D :=
  Classical.choose_spec (Classical.choose_spec ((mem_quadOrder_iff hD (x : ℝ)).mp x.2))

private lemma quadCoord_eq {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (x : OMA.S_mo_245276.quadOrder D) {a b : ℤ}
    (h : (x : ℝ) = (a : ℝ) + (b : ℝ) * OMA.S_mo_245276.quadGen D) :
    quadCoord hD x = (a, b) := by
  have h1 := quadCoord_spec hD x
  rw [h] at h1
  have huniq := quad_linear_unique hD h1.symm
  exact Prod.ext huniq.1 huniq.2

private noncomputable def quadConj {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (x : OMA.S_mo_245276.quadOrder D) : OMA.S_mo_245276.quadOrder D :=
  let ab := quadCoord hD x
  ⟨((ab.1 + ((D % 2 : ℕ) : ℤ) * ab.2 : ℤ) : ℝ) + ((-ab.2 : ℤ) : ℝ) * OMA.S_mo_245276.quadGen D,
    (mem_quadOrder_iff hD _).mpr ⟨ab.1 + ((D % 2 : ℕ) : ℤ) * ab.2, -ab.2, rfl⟩⟩

private lemma quadConj_val {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (x : OMA.S_mo_245276.quadOrder D) :
    ((quadConj hD x : OMA.S_mo_245276.quadOrder D) : ℝ) =
      (((2 * (quadCoord hD x).1 + ((D % 2 : ℕ) : ℤ) * (quadCoord hD x).2 : ℤ) : ℝ) -
        ((quadCoord hD x).2 : ℝ) * Real.sqrt (D : ℝ)) / 2 := by
  simp only [quadConj, OMA.S_mo_245276.quadGen, Int.cast_add, Int.cast_mul, Int.cast_neg,
    Int.cast_ofNat, Int.cast_natCast]
  ring

private lemma quadVal_eq_half {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (x : OMA.S_mo_245276.quadOrder D) :
    (x : ℝ) =
      (((2 * (quadCoord hD x).1 + ((D % 2 : ℕ) : ℤ) * (quadCoord hD x).2 : ℤ) : ℝ) +
        ((quadCoord hD x).2 : ℝ) * Real.sqrt (D : ℝ)) / 2 := by
  have hx := quadCoord_spec hD x
  unfold OMA.S_mo_245276.quadGen at hx
  rw [hx]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  ring

private noncomputable def quadNorm {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (x : OMA.S_mo_245276.quadOrder D) : ℤ :=
  let ab := quadCoord hD x
  ab.1 ^ 2 + ((D % 2 : ℕ) : ℤ) * ab.1 * ab.2 - (((D - D % 2) / 4 : ℕ) : ℤ) * ab.2 ^ 2

private lemma four_mul_quadNorm {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (x : OMA.S_mo_245276.quadOrder D) :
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

private lemma quadNorm_cast_eq_mul_conj {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (x : OMA.S_mo_245276.quadOrder D) :
    (quadNorm hD x : ℝ) = (x : ℝ) * ((quadConj hD x : OMA.S_mo_245276.quadOrder D) : ℝ) := by
  rw [quadVal_eq_half hD x, quadConj_val hD x]
  have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
  have h4 : (4 : ℝ) * (quadNorm hD x : ℝ) =
      ((2 * (quadCoord hD x).1 + (D % 2 : ℕ) * (quadCoord hD x).2 : ℤ) : ℝ) ^ 2 -
        (D : ℝ) * ((quadCoord hD x).2 : ℝ) ^ 2 := by
    exact_mod_cast four_mul_quadNorm hD x
  nlinarith [hsq, h4]

private lemma quadConj_mul {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (x y : OMA.S_mo_245276.quadOrder D) :
    quadConj hD (x * y) = quadConj hD x * quadConj hD y := by
  apply Subtype.ext
  have hx := quadCoord_spec hD x
  have hy := quadCoord_spec hD y
  let a₁ := (quadCoord hD x).1
  let b₁ := (quadCoord hD x).2
  let a₂ := (quadCoord hD y).1
  let b₂ := (quadCoord hD y).2
  let cN : ℕ := (D - D % 2) / 4
  let tN : ℕ := D % 2
  have hsq : OMA.S_mo_245276.quadGen D ^ 2 =
      (tN : ℝ) * OMA.S_mo_245276.quadGen D + (cN : ℝ) := quadGen_sq hD
  have hxy_val : ((x * y : OMA.S_mo_245276.quadOrder D) : ℝ) =
      ((a₁ * a₂ + b₁ * b₂ * (cN : ℤ) : ℤ) : ℝ) +
        ((a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * (tN : ℤ) : ℤ) : ℝ) * OMA.S_mo_245276.quadGen D := by
    rw [Subring.coe_mul, hx, hy]
    change ((a₁ : ℝ) + (b₁ : ℝ) * OMA.S_mo_245276.quadGen D) *
      ((a₂ : ℝ) + (b₂ : ℝ) * OMA.S_mo_245276.quadGen D) = _
    push_cast
    linear_combination (b₁ : ℝ) * (b₂ : ℝ) * hsq
  have hxy_coord := quadCoord_eq hD (x * y) hxy_val
  rw [Subring.coe_mul]
  change ((quadConj hD (x * y) : OMA.S_mo_245276.quadOrder D) : ℝ) =
    ((quadConj hD x : OMA.S_mo_245276.quadOrder D) : ℝ) *
    ((quadConj hD y : OMA.S_mo_245276.quadOrder D) : ℝ)
  simp only [quadConj, hxy_coord]
  change (((a₁ * a₂ + b₁ * b₂ * (cN : ℤ) + (tN : ℤ) * (a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * (tN : ℤ)) : ℤ) : ℝ) +
      ((-(a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * (tN : ℤ)) : ℤ) : ℝ) * OMA.S_mo_245276.quadGen D) =
    (((a₁ + (tN : ℤ) * b₁ : ℤ) : ℝ) + ((-b₁ : ℤ) : ℝ) * OMA.S_mo_245276.quadGen D) *
    (((a₂ + (tN : ℤ) * b₂ : ℤ) : ℝ) + ((-b₂ : ℤ) : ℝ) * OMA.S_mo_245276.quadGen D)
  push_cast
  linear_combination -((b₁ : ℝ) * (b₂ : ℝ)) * hsq

private lemma quadNorm_mul {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (x y : OMA.S_mo_245276.quadOrder D) :
    quadNorm hD (x * y) = quadNorm hD x * quadNorm hD y := by
  have hR : (quadNorm hD (x * y) : ℝ) = (quadNorm hD x : ℝ) * (quadNorm hD y : ℝ) := by
    rw [quadNorm_cast_eq_mul_conj hD (x * y), quadNorm_cast_eq_mul_conj hD x,
      quadNorm_cast_eq_mul_conj hD y, quadConj_mul hD x y, Subring.coe_mul, Subring.coe_mul]
    ring
  exact_mod_cast hR

private lemma quadNorm_one {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    quadNorm hD 1 = 1 := by
  have h1 : quadCoord hD (1 : OMA.S_mo_245276.quadOrder D) = (1, 0) :=
    quadCoord_eq hD 1 (by simp)
  simp [quadNorm, h1]

private lemma isUnit_quadOrder_iff {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (x : OMA.S_mo_245276.quadOrder D) :
    IsUnit x ↔ quadNorm hD x = 1 ∨ quadNorm hD x = -1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : quadNorm hD u.val * quadNorm hD u.inv = 1 := by
      rw [← quadNorm_mul hD, u.val_inv, quadNorm_one hD]
    exact Int.eq_one_or_neg_one_of_mul_eq_one hmul
  · rintro (h1 | hm1)
    · refine ⟨⟨x, quadConj hD x, ?_, ?_⟩, rfl⟩
      · apply Subtype.ext
        rw [Subring.coe_mul, OneMemClass.coe_one, ← quadNorm_cast_eq_mul_conj hD x, h1]
        norm_num
      · apply Subtype.ext
        rw [Subring.coe_mul, OneMemClass.coe_one, mul_comm, ← quadNorm_cast_eq_mul_conj hD x, h1]
        norm_num
    · refine ⟨⟨x, -quadConj hD x, ?_, ?_⟩, rfl⟩
      · apply Subtype.ext
        rw [Subring.coe_mul, NegMemClass.coe_neg, OneMemClass.coe_one, mul_neg,
          ← quadNorm_cast_eq_mul_conj hD x, hm1]
        norm_num
      · apply Subtype.ext
        rw [Subring.coe_mul, NegMemClass.coe_neg, OneMemClass.coe_one, neg_mul, mul_comm,
          ← quadNorm_cast_eq_mul_conj hD x, hm1]
        norm_num

private def PellSol (D u v : ℕ) : Prop :=
  0 < u ∧ 0 < v ∧
    ((u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2 = 4 ∨
     (u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2 = -4)

private noncomputable def pellVal (D u v : ℕ) : ℝ :=
  ((u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ)) / 2

private lemma pellVal_ge_lower {D u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (1 + Real.sqrt (D : ℝ)) / 2 ≤ pellVal D u v := by
  unfold pellVal
  have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hs0 : 0 ≤ Real.sqrt (D : ℝ) := Real.sqrt_nonneg _
  nlinarith

private lemma pellVal_gt_one {D u v : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (hu : 0 < u) (hv : 0 < v) :
    1 < pellVal D u v := by
  have h1 := pellVal_ge_lower (D := D) hu hv
  have h2 := isQuadDisc_sqrt_gt_two hD
  linarith

private lemma pellSol_to_unit {D u v : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (huv : PellSol D u v) :
    ∃ η : (OMA.S_mo_245276.quadOrder D)ˣ, ((η : OMA.S_mo_245276.quadOrder D) : ℝ) = pellVal D u v ∧
      1 < ((η : OMA.S_mo_245276.quadOrder D) : ℝ) := by
  rcases huv with ⟨hu, hv, heq⟩
  have hpar : (u : ℤ) % 2 = ((D % 2 : ℕ) : ℤ) * (v : ℤ) % 2 := by
    rcases hD.2.1 with h0 | h1
    · have hm2 : D % 2 = 0 := by omega
      have hD4 : (4 : ℤ) ∣ (D : ℤ) := by omega
      have hu2 : (4 : ℤ) ∣ (u : ℤ) ^ 2 := by
        rcases hD4 with ⟨k, hk⟩
        rcases heq with h4 | hm4
        · refine ⟨k * (v : ℤ) ^ 2 + 1, ?_⟩
          rw [hk] at h4
          linarith
        · refine ⟨k * (v : ℤ) ^ 2 - 1, ?_⟩
          rw [hk] at hm4
          linarith
      have hu_even : (2 : ℤ) ∣ (u : ℤ) := by
        have h2 : (2 : ℤ) ∣ (u : ℤ) ^ 2 := dvd_trans (by norm_num) hu2
        exact Int.prime_two.dvd_or_dvd (by simpa [sq] using h2) |>.elim id id
      rw [hm2]
      omega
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
  have hval : pellVal D u v = (a : ℝ) + ((v : ℤ) : ℝ) * OMA.S_mo_245276.quadGen D := by
    unfold pellVal OMA.S_mo_245276.quadGen
    have haR : (u : ℝ) - ((D % 2 : ℕ) : ℝ) * (v : ℝ) = 2 * (a : ℝ) := by exact_mod_cast ha
    push_cast
    linarith
  let x : OMA.S_mo_245276.quadOrder D :=
    ⟨pellVal D u v, (mem_quadOrder_iff hD _).mpr ⟨a, (v : ℤ), hval⟩⟩
  have hcoord : quadCoord hD x = (a, (v : ℤ)) := quadCoord_eq hD x hval
  have h4n := four_mul_quadNorm hD x
  rw [hcoord] at h4n
  dsimp only at h4n
  have hu_eq : 2 * a + ((D % 2 : ℕ) : ℤ) * (v : ℤ) = (u : ℤ) := by linarith
  rw [hu_eq] at h4n
  have hnorm : quadNorm hD x = 1 ∨ quadNorm hD x = -1 := by
    rcases heq with h4 | hm4 <;> omega
  obtain ⟨η, hη⟩ := (isUnit_quadOrder_iff hD x).mpr hnorm
  refine ⟨η, ?_, ?_⟩
  · rw [hη]
  · rw [hη]
    exact pellVal_gt_one hD hu hv

private lemma gt_one_unit_to_pellSol {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (η : (OMA.S_mo_245276.quadOrder D)ˣ)
    (hgt : 1 < ((η : OMA.S_mo_245276.quadOrder D) : ℝ)) :
    ∃ u v : ℕ, PellSol D u v ∧ ((η : OMA.S_mo_245276.quadOrder D) : ℝ) = pellVal D u v := by
  let x : OMA.S_mo_245276.quadOrder D := η.val
  have hnorm : quadNorm hD x = 1 ∨ quadNorm hD x = -1 :=
    (isUnit_quadOrder_iff hD x).mp ⟨η, rfl⟩
  have hprod : (x : ℝ) * ((quadConj hD x : OMA.S_mo_245276.quadOrder D) : ℝ) =
      (quadNorm hD x : ℝ) := (quadNorm_cast_eq_mul_conj hD x).symm
  have hconj_abs : |((quadConj hD x : OMA.S_mo_245276.quadOrder D) : ℝ)| < 1 := by
    have hxpos : 0 < (x : ℝ) := by linarith
    have hmul_abs : |(x : ℝ)| * |((quadConj hD x : OMA.S_mo_245276.quadOrder D) : ℝ)| = 1 := by
      rw [← abs_mul, hprod]
      rcases hnorm with h1 | hm1
      · simp [h1]
      · simp [hm1]
    rw [abs_of_pos hxpos] at hmul_abs
    nlinarith [abs_nonneg ((quadConj hD x : OMA.S_mo_245276.quadOrder D) : ℝ)]
  have hconj_lt : ((quadConj hD x : OMA.S_mo_245276.quadOrder D) : ℝ) < 1 :=
    (abs_lt.mp hconj_abs).2
  have hconj_gt : -1 < ((quadConj hD x : OMA.S_mo_245276.quadOrder D) : ℝ) :=
    (abs_lt.mp hconj_abs).1
  let uz : ℤ := 2 * (quadCoord hD x).1 + (D % 2 : ℕ) * (quadCoord hD x).2
  let vz : ℤ := (quadCoord hD x).2
  have hx_eq : (x : ℝ) = ((uz : ℝ) + (vz : ℝ) * Real.sqrt (D : ℝ)) / 2 :=
    quadVal_eq_half hD x
  have hc_eq : ((quadConj hD x : OMA.S_mo_245276.quadOrder D) : ℝ) =
      ((uz : ℝ) - (vz : ℝ) * Real.sqrt (D : ℝ)) / 2 :=
    quadConj_val hD x
  have huz_pos : 0 < uz := by
    have hR : (0 : ℝ) < (uz : ℝ) := by linarith
    exact_mod_cast hR
  have hvz_pos : 0 < vz := by
    have hspos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD.1)
    have hR : (0 : ℝ) < (vz : ℝ) * Real.sqrt (D : ℝ) := by linarith
    have hvR : (0 : ℝ) < (vz : ℝ) := by nlinarith
    exact_mod_cast hvR
  lift uz to ℕ using huz_pos.le with u hu_eq
  lift vz to ℕ using hvz_pos.le with v hv_eq
  have h4n := four_mul_quadNorm hD x
  have h4n' : 4 * quadNorm hD x = (u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2 := by
    rw [hu_eq, hv_eq]
    exact h4n
  refine ⟨u, v, ⟨by exact_mod_cast huz_pos, by exact_mod_cast hvz_pos, ?_⟩, ?_⟩
  · rcases hnorm with h1 | hm1
    · left; linarith
    · right; linarith
  · unfold pellVal
    simpa [x] using hx_eq

private lemma pellSol_exists {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    ∃ u v : ℕ, PellSol D u v := by
  have hDposZ : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr hD.1
  have hDnsqZ : ¬ IsSquare (D : ℤ) := by
    rintro ⟨k, hk⟩
    apply hD.2.2
    refine ⟨k.natAbs, ?_⟩
    have hk' : (D : ℤ) = (k.natAbs : ℤ) * (k.natAbs : ℤ) := by
      rw [hk, Int.natAbs_mul_self']
    exact_mod_cast hk'
  obtain ⟨a, ha⟩ := Pell.IsFundamental.exists_of_not_isSquare hDposZ hDnsqZ
  have hxpos : (0 : ℤ) < a.x := by linarith [ha.1]
  have hypos : (0 : ℤ) < a.y := ha.2.1
  lift a.x to ℕ using hxpos.le with x hx_eq
  lift a.y to ℕ using hypos.le with y hy_eq
  refine ⟨2 * x, 2 * y, by omega, by omega, Or.inl ?_⟩
  have hprop : (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = 1 := by
    simpa [hx_eq, hy_eq] using a.prop
  push_cast
  linarith

private def pellValSet (D : ℕ) : Set ℝ :=
  {t : ℝ | ∃ u v : ℕ, PellSol D u v ∧ t = pellVal D u v}

private lemma pellValSet_eq_eps_set (D : ℕ) :
    pellValSet D =
      {t : ℝ | ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
        ((u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2 = 4 ∨
         (u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2 = -4) ∧
        t = ((u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ)) / 2} := by
  ext t
  simp only [pellValSet, PellSol, pellVal, Set.mem_ofPred_eq, and_assoc]

private lemma pellValSet_inter_Iic_finite {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) (M : ℝ) :
    (pellValSet D ∩ Set.Iic M).Finite := by
  let N : ℕ := Nat.ceil (2 * max M 0)
  have hsub : pellValSet D ∩ Set.Iic M ⊆
      (fun p : ℕ × ℕ => pellVal D p.1 p.2) ''
        ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro t ⟨⟨u, v, ⟨_, _, _⟩, rfl⟩, htM⟩
    rw [Set.mem_Iic] at htM
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (D : ℝ) := by
      have := isQuadDisc_sqrt_gt_two hD
      linarith
    have hu_le : (u : ℝ) ≤ 2 * max M 0 := by
      unfold pellVal at htM
      have hv0 : (0 : ℝ) ≤ (v : ℝ) * Real.sqrt (D : ℝ) := by positivity
      have hM : M ≤ max M 0 := le_max_left M 0
      linarith
    have hv_le : (v : ℝ) ≤ 2 * max M 0 := by
      unfold pellVal at htM
      have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
      have hv0 : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
      have hM : M ≤ max M 0 := le_max_left M 0
      nlinarith
    have huN : u ≤ N := Nat.cast_le.mp (le_trans hu_le (Nat.le_ceil _))
    have hvN : v ≤ N := Nat.cast_le.mp (le_trans hv_le (Nat.le_ceil _))
    refine ⟨(u, v), ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le huN, Nat.lt_succ_of_le hvN⟩
  exact ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).finite_toSet.image _).subset hsub

private lemma eps_attained_min_pell {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    ∃ u v : ℕ, PellSol D u v ∧
      OMA.S_mo_245276.eps D = pellVal D u v ∧
      ∀ u' v' : ℕ, PellSol D u' v' → pellVal D u v ≤ pellVal D u' v' := by
  obtain ⟨u₀, v₀, h₀⟩ := pellSol_exists hD
  let t₀ : ℝ := pellVal D u₀ v₀
  let T : Set ℝ := pellValSet D ∩ Set.Iic t₀
  have hT_ne : T.Nonempty := ⟨t₀, ⟨u₀, v₀, h₀, rfl⟩, Set.mem_Iic.mpr le_rfl⟩
  have hT_fin : T.Finite := pellValSet_inter_Iic_finite hD t₀
  obtain ⟨tmin, htmin_mem, htmin_le⟩ := hT_fin.isCompact.exists_isMinOn hT_ne continuousOn_id
  have htmin_le_all : ∀ t ∈ pellValSet D, tmin ≤ t := by
    intro t ht
    by_cases hle : t ≤ t₀
    · exact htmin_le ⟨ht, hle⟩
    · exact le_trans htmin_mem.2 (le_of_not_ge hle)
  have heps_eq : OMA.S_mo_245276.eps D = tmin := by
    unfold OMA.S_mo_245276.eps
    rw [← pellValSet_eq_eps_set D]
    exact le_antisymm (csInf_le ⟨tmin, htmin_le_all⟩ htmin_mem.1)
      (le_csInf ⟨t₀, ⟨u₀, v₀, h₀, rfl⟩⟩ htmin_le_all)
  rcases htmin_mem.1 with ⟨u, v, huv, rfl⟩
  exact ⟨u, v, huv, heps_eq, fun u' v' huv' => htmin_le_all _ ⟨u', v', huv', rfl⟩⟩

private lemma eps_gt_one {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    1 < OMA.S_mo_245276.eps D := by
  obtain ⟨u, v, huv, heps, _⟩ := eps_attained_min_pell hD
  rw [heps]
  exact pellVal_gt_one hD huv.1 huv.2.1

private lemma log_eps_pos {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    0 < Real.log (OMA.S_mo_245276.eps D) :=
  Real.log_pos (eps_gt_one hD)

private lemma exists_fundamental_unit {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) :
    ∃ η₀ : (OMA.S_mo_245276.quadOrder D)ˣ,
      ((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ) = OMA.S_mo_245276.eps D ∧
      ∀ η : (OMA.S_mo_245276.quadOrder D)ˣ,
        0 < ((η : OMA.S_mo_245276.quadOrder D) : ℝ) →
        ∃ k : ℤ, η = η₀ ^ k := by
  obtain ⟨u, v, huv, heps, hmin⟩ := eps_attained_min_pell hD
  obtain ⟨η₀, hη₀_val, _⟩ := pellSol_to_unit hD huv
  have hη₀_eps : ((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ) = OMA.S_mo_245276.eps D :=
    hη₀_val.trans heps.symm
  refine ⟨η₀, hη₀_eps, ?_⟩
  intro η hη_pos
  have hlog_pos : 0 < Real.log ((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ) := by
    rw [hη₀_eps]
    exact log_eps_pos hD
  let k : ℤ := ⌊Real.log ((η : OMA.S_mo_245276.quadOrder D) : ℝ) /
    Real.log ((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ)⌋
  have hk_le : (k : ℝ) ≤ Real.log ((η : OMA.S_mo_245276.quadOrder D) : ℝ) /
      Real.log ((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ) := Int.floor_le _
  have hk_lt : Real.log ((η : OMA.S_mo_245276.quadOrder D) : ℝ) /
      Real.log ((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  let w : (OMA.S_mo_245276.quadOrder D)ˣ := η * (η₀ ^ k)⁻¹
  have hcoe_zpow : ∀ (e : (OMA.S_mo_245276.quadOrder D)ˣ) (m : ℤ),
      (((e ^ m : (OMA.S_mo_245276.quadOrder D)ˣ) : OMA.S_mo_245276.quadOrder D) : ℝ) =
      (((e : OMA.S_mo_245276.quadOrder D) : ℝ)) ^ m := by
    intro e m
    let f : (OMA.S_mo_245276.quadOrder D)ˣ →* ℝˣ :=
      Units.map (OMA.S_mo_245276.quadOrder D).subtype.toMonoidHom
    have h1 : (((e ^ m : (OMA.S_mo_245276.quadOrder D)ˣ) : OMA.S_mo_245276.quadOrder D) : ℝ) =
        ((f (e ^ m) : ℝˣ) : ℝ) := rfl
    rw [h1, map_zpow, Units.val_zpow_eq_zpow_val]
    rfl
  have hw_val : ((w : OMA.S_mo_245276.quadOrder D) : ℝ) =
      ((η : OMA.S_mo_245276.quadOrder D) : ℝ) *
        (((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ) ^ k)⁻¹ := by
    have hw_eq : w = η * η₀ ^ (-k) := by simp [w, zpow_neg]
    rw [hw_eq, Units.val_mul, Subring.coe_mul, hcoe_zpow η₀ (-k), zpow_neg]
  have hη₀_pos : 0 < ((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ) := by
    rw [hη₀_eps]
    linarith [eps_gt_one hD]
  have hpow_le : ((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ) ^ k ≤
      ((η : OMA.S_mo_245276.quadOrder D) : ℝ) := by
    have h1 : (k : ℝ) * Real.log ((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ) ≤
        Real.log ((η : OMA.S_mo_245276.quadOrder D) : ℝ) :=
      (le_div_iff₀ hlog_pos).mp hk_le
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log hη_pos] at h2
    have h3 : Real.exp ((k : ℝ) * Real.log ((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ)) =
        ((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ) ^ k := by
      rw [mul_comm, ← Real.rpow_def_of_pos hη₀_pos, Real.rpow_intCast]
    linarith
  have hpow_lt : ((η : OMA.S_mo_245276.quadOrder D) : ℝ) <
      ((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ) ^ k *
        ((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ) := by
    have h1 : Real.log ((η : OMA.S_mo_245276.quadOrder D) : ℝ) <
        ((k : ℝ) + 1) * Real.log ((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ) :=
      (div_lt_iff₀ hlog_pos).mp hk_lt
    have h2 := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log hη_pos] at h2
    have h3 : Real.exp (((k : ℝ) + 1) * Real.log ((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ)) =
        ((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ) ^ k *
          ((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ) := by
      rw [add_mul, one_mul, Real.exp_add, Real.exp_log hη₀_pos,
        mul_comm (k : ℝ), ← Real.rpow_def_of_pos hη₀_pos, Real.rpow_intCast]
    linarith
  have hpow_pos : 0 < ((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ) ^ k := zpow_pos hη₀_pos k
  have hw_ge_one : 1 ≤ ((w : OMA.S_mo_245276.quadOrder D) : ℝ) := by
    rw [hw_val, le_mul_inv_iff₀ hpow_pos, one_mul]
    exact hpow_le
  have hw_lt_eps : ((w : OMA.S_mo_245276.quadOrder D) : ℝ) < OMA.S_mo_245276.eps D := by
    rw [hw_val, ← hη₀_eps]
    have := (mul_inv_lt_iff₀ hpow_pos).mpr (by simpa [mul_comm] using hpow_lt)
    exact this
  have hw_eq_one : ((w : OMA.S_mo_245276.quadOrder D) : ℝ) = 1 := by
    by_contra hne
    have hgt : 1 < ((w : OMA.S_mo_245276.quadOrder D) : ℝ) := lt_of_le_of_ne hw_ge_one (Ne.symm hne)
    obtain ⟨u', v', huv', hw_pell⟩ := gt_one_unit_to_pellSol hD w hgt
    have hle := hmin u' v' huv'
    rw [← heps, ← hw_pell] at hle
    linarith
  refine ⟨k, ?_⟩
  have hw1 : w = 1 := by
    apply Units.ext
    apply Subtype.ext
    exact hw_eq_one
  exact eq_of_mul_inv_eq_one hw1

private def genusMu (D : ℕ) : ℕ :=
  let r := (D.primeFactors.filter (· ≠ 2)).card
  if D % 4 = 1 ∨ D % 16 = 4 then r
  else if D % 32 = 0 then r + 2
  else r + 1

private def genusHasNeg (D : ℕ) : Prop :=
  (∃ p ∈ D.primeFactors, p % 4 = 3) ∨
  D % 16 = 12 ∨ D % 32 = 16 ∨ D % 32 = 24 ∨ D % 32 = 0

private noncomputable def genusH2 (D : ℕ) : ℕ :=
  if genusHasNeg D then 2 ^ (genusMu D - 2) else 2 ^ (genusMu D - 1)

private lemma odd_not_isSquare_has_odd_prime {m : ℕ} (hm : 1 < m) (hodd : m % 2 = 1) :
    ∃ p ∈ m.primeFactors, p ≠ 2 := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hm)
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩, ?_⟩
  rintro rfl
  omega

private lemma prime_pow_mod_four_three {p k : ℕ} (hp : p % 4 = 3) (hodd : k % 2 = 1) :
    p ^ k % 4 = 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  have hp2 : (p ^ 2) % 4 = 1 := by
    rw [sq, Nat.mul_mod, hp]
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hp2, one_pow, Nat.one_mod, hp]

private lemma odd_one_mod_four_not_sq_two_odd_primes {m p : ℕ}
    (hmod : m % 4 = 1) (hnsq : ¬ IsSquare m) (hp : p.Prime) (hpd : p ∣ m) (hp3 : p % 4 = 3) :
    2 ≤ (m.primeFactors.filter (· ≠ 2)).card := by
  have hm0 : m ≠ 0 := by omega
  have hp_mem : p ∈ m.primeFactors.filter (· ≠ 2) := by
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hp, hpd, hm0⟩, by omega⟩
  by_contra hlt
  have hle1 : (m.primeFactors.filter (· ≠ 2)).card ≤ 1 := by omega
  have hsub : m.primeFactors ⊆ {p} := by
    intro q hq
    have hq_odd : q ≠ 2 := by
      rintro rfl
      have := (Nat.mem_primeFactors.mp hq).2.1
      omega
    have hq_mem : q ∈ m.primeFactors.filter (· ≠ 2) := Finset.mem_filter.mpr ⟨hq, hq_odd⟩
    have hcard : (m.primeFactors.filter (· ≠ 2)).card = 1 :=
      le_antisymm hle1 (Finset.one_le_card.mpr ⟨p, hp_mem⟩)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hpx : p = x := Finset.mem_singleton.mp (hx ▸ hp_mem)
    have hqx : q = x := Finset.mem_singleton.mp (hx ▸ hq_mem)
    exact Finset.mem_singleton.mpr (hqx.trans hpx.symm)
  have hm_eq : m = p ^ m.factorization p := by
    have hprod := Nat.prod_factorization_pow_eq_self hm0
    have hsupp : m.factorization.support = {p} := by
      apply Finset.Subset.antisymm
      · rwa [Nat.support_factorization]
      · intro q hq
        rw [Finset.mem_singleton.mp hq, Nat.support_factorization]
        exact Nat.mem_primeFactors.mpr ⟨hp, hpd, hm0⟩
    rw [Finsupp.prod, hsupp, Finset.prod_singleton] at hprod
    exact hprod.symm
  by_cases hev : m.factorization p % 2 = 0
  · apply hnsq
    refine ⟨p ^ (m.factorization p / 2), ?_⟩
    rw [← pow_add, show m.factorization p / 2 + m.factorization p / 2 = m.factorization p by omega]
    exact hm_eq
  · have hodd : m.factorization p % 2 = 1 := by omega
    have h3 : m % 4 = 3 := by
      rw [hm_eq]
      exact prime_pow_mod_four_three hp3 hodd
    omega

private lemma genusMu_ge_one {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D) : 1 ≤ genusMu D := by
  unfold genusMu
  dsimp only
  split_ifs with h1 h2
  · rcases h1 with hm1 | hm4
    · have h5 := isQuadDisc_ge_five hD
      obtain ⟨p, hp, hp2⟩ := odd_not_isSquare_has_odd_prime (m := D) (by omega) (by omega)
      exact Finset.one_le_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hp2⟩⟩
    · let m := D / 4
      have hDm : D = 4 * m := by omega
      have hm_odd : m % 2 = 1 := by omega
      have hnsq_m : ¬ IsSquare m := by
        rintro ⟨k, hk⟩
        exact hD.2.2 ⟨2 * k, by nlinarith⟩
      have hm1 : 1 < m := by
        by_contra hle
        have : m = 0 ∨ m = 1 := by omega
        rcases this with h0 | h1'
        · omega
        · exact hnsq_m ⟨1, by omega⟩
      obtain ⟨p, hp, hp2⟩ := odd_not_isSquare_has_odd_prime hm1 hm_odd
      have hpD : p ∈ D.primeFactors := by
        rw [Nat.mem_primeFactors] at hp ⊢
        exact ⟨hp.1, dvd_trans hp.2.1 ⟨4, by omega⟩, by omega⟩
      exact Finset.one_le_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hpD, hp2⟩⟩
  · omega
  · omega

private lemma genusMu_ge_two_of_hasNeg {D : ℕ} (hD : OMA.S_mo_245276.IsQuadDisc D)
    (hneg : genusHasNeg D) : 2 ≤ genusMu D := by
  unfold genusMu
  dsimp only
  split_ifs with h1 h2
  · have h3 : ∃ p ∈ D.primeFactors, p % 4 = 3 := by
      rcases hneg with hp | h12 | h16 | h24 | h0
      · exact hp
      · omega
      · omega
      · omega
      · omega
    obtain ⟨p, hp, hp3⟩ := h3
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_prime, hpd, _⟩
    rcases h1 with hm1 | hm4
    · exact odd_one_mod_four_not_sq_two_odd_primes hm1 hD.2.2 hp_prime hpd hp3
    · let m := D / 4
      have hDm : D = 4 * m := by omega
      have hm_mod : m % 4 = 1 := by omega
      have hnsq_m : ¬ IsSquare m := by
        rintro ⟨k, hk⟩
        exact hD.2.2 ⟨2 * k, by nlinarith⟩
      have hpd_m : p ∣ m := by
        have hp2 : Nat.Coprime p 2 := hp_prime.coprime_iff_not_dvd.mpr fun hd => by
          have heq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hd
          omega
        have hcop : Nat.Coprime p 4 := hp2.pow_right 2
        exact hcop.dvd_of_dvd_mul_left (hDm ▸ hpd)
      have h2m := odd_one_mod_four_not_sq_two_odd_primes hm_mod hnsq_m hp_prime hpd_m hp3
      refine le_trans h2m (Finset.card_le_card ?_)
      intro q hq
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hq ⊢
      exact ⟨⟨hq.1.1, dvd_trans hq.1.2.1 ⟨4, by omega⟩, by omega⟩, hq.2⟩
  · omega
  · have hr1 : 1 ≤ (D.primeFactors.filter (· ≠ 2)).card := by
      rcases hneg with ⟨p, hp, hp3⟩ | h12 | h16 | h24 | h0
      · exact Finset.one_le_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, by omega⟩⟩
      · let m := D / 4
        have hDm : D = 4 * m := by omega
        obtain ⟨p, hp, hp2⟩ := odd_not_isSquare_has_odd_prime (m := m) (by omega) (by omega)
        have hpD : p ∈ D.primeFactors := by
          rw [Nat.mem_primeFactors] at hp ⊢
          exact ⟨hp.1, dvd_trans hp.2.1 ⟨4, by omega⟩, by omega⟩
        exact Finset.one_le_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hpD, hp2⟩⟩
      · let m := D / 16
        have hDm : D = 16 * m := by omega
        have hnsq_m : ¬ IsSquare m := by
          rintro ⟨k, hk⟩
          exact hD.2.2 ⟨4 * k, by nlinarith⟩
        have hm1 : 1 < m := by
          by_contra hle
          have : m = 0 ∨ m = 1 := by omega
          rcases this with h0' | h1'
          · omega
          · exact hnsq_m ⟨1, by omega⟩
        obtain ⟨p, hp, hp2⟩ := odd_not_isSquare_has_odd_prime hm1 (by omega)
        have hpD : p ∈ D.primeFactors := by
          rw [Nat.mem_primeFactors] at hp ⊢
          exact ⟨hp.1, dvd_trans hp.2.1 ⟨16, by omega⟩, by omega⟩
        exact Finset.one_le_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hpD, hp2⟩⟩
      · let m := D / 8
        have hDm : D = 8 * m := by omega
        obtain ⟨p, hp, hp2⟩ := odd_not_isSquare_has_odd_prime (m := m) (by omega) (by omega)
        have hpD : p ∈ D.primeFactors := by
          rw [Nat.mem_primeFactors] at hp ⊢
          exact ⟨hp.1, dvd_trans hp.2.1 ⟨8, by omega⟩, by omega⟩
        exact Finset.one_le_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hpD, hp2⟩⟩
      · omega
    omega

private lemma genusH2_pos (D : ℕ) : 1 ≤ genusH2 D := by
  unfold genusH2
  split_ifs <;> exact Nat.one_le_two_pow

end Unconditional

/-- Classical Gauss-Dirichlet genus theorem for real quadratic orders `R_D` (maximal and
non-maximal): the size `h₂(D) = |Pic(R_D)[2]|` of the 2-torsion subgroup of the wide Picard group
equals `2^{μ(D) - 1}` when every genus character evaluates to `+1` on `-1`, and `2^{μ(D) - 2}`
otherwise. -/
def H1 : Prop :=
  ∀ D : ℕ, OMA.S_mo_245276.IsQuadDisc D →
    OMA.S_mo_245276.h2 D =
      let r := (D.primeFactors.filter (· ≠ 2)).card
      let mu :=
        if D % 4 = 1 ∨ D % 16 = 4 then r
        else if D % 32 = 0 then r + 2
        else r + 1
      let hasNeg :=
        (∃ p ∈ D.primeFactors, p % 4 = 3) ∨
        D % 16 = 12 ∨ D % 32 = 16 ∨ D % 32 = 24 ∨ D % 32 = 0
      if hasNeg then 2 ^ (mu - 2) else 2 ^ (mu - 1)

/-- Elementary analytic Pell-regulator average core: for any regulator function `reg` assigning to
each positive quadratic discriminant `D` the logarithm of the minimal positive solution
`(u + v √D) / 2` of `u² - D v² = ±4`, the genus-weighted sum admits a leading asymptotic
`c x^α (log x)^β` with `c > 0`. Completely free of `FractionalIdeal`, `OrderPicardGroup`,
and `sInf`. -/
def H2 : Prop :=
  ∀ reg : ℕ → ℝ,
    (∀ D : ℕ, OMA.S_mo_245276.IsQuadDisc D →
      ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
        ((u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2 = 4 ∨
         (u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2 = -4) ∧
        reg D = Real.log (((u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ)) / 2) ∧
        ∀ u' v' : ℕ, 0 < u' → 0 < v' →
          ((u' : ℤ) ^ 2 - (D : ℤ) * (v' : ℤ) ^ 2 = 4 ∨
           (u' : ℤ) ^ 2 - (D : ℤ) * (v' : ℤ) ^ 2 = -4) →
          ((u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ)) / 2 ≤
          ((u' : ℝ) + (v' : ℝ) * Real.sqrt (D : ℝ)) / 2) →
    ∃ c α β : ℝ, 0 < c ∧
      Filter.Tendsto
        (fun x : ℕ =>
          (∑ D ∈ (Finset.Ico 1 x).filter (fun D => OMA.S_mo_245276.IsQuadDisc D),
            (((let r := (D.primeFactors.filter (· ≠ 2)).card
               let mu :=
                 if D % 4 = 1 ∨ D % 16 = 4 then r
                 else if D % 32 = 0 then r + 2
                 else r + 1
               let hasNeg :=
                 (∃ p ∈ D.primeFactors, p % 4 = 3) ∨
                 D % 16 = 12 ∨ D % 32 = 16 ∨ D % 32 = 24 ∨ D % 32 = 0
               if hasNeg then 2 ^ (mu - 2) else 2 ^ (mu - 1)) : ℕ) : ℝ) * reg D) /
          ((x : ℝ) ^ α * (Real.log (x : ℝ)) ^ β))
        Filter.atTop (nhds c)

theorem main : H1 → H2 → type_of% @OMA.S_mo_245276.main := by
  intro h1 h2
  have hreg : ∀ D : ℕ, OMA.S_mo_245276.IsQuadDisc D →
      ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
        ((u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2 = 4 ∨
         (u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2 = -4) ∧
        Real.log (OMA.S_mo_245276.eps D) =
          Real.log (((u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ)) / 2) ∧
        ∀ u' v' : ℕ, 0 < u' → 0 < v' →
          ((u' : ℤ) ^ 2 - (D : ℤ) * (v' : ℤ) ^ 2 = 4 ∨
           (u' : ℤ) ^ 2 - (D : ℤ) * (v' : ℤ) ^ 2 = -4) →
          ((u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ)) / 2 ≤
          ((u' : ℝ) + (v' : ℝ) * Real.sqrt (D : ℝ)) / 2 := by
    intro D hD
    obtain ⟨η₀, hη₀_eps, _⟩ := exists_fundamental_unit hD
    obtain ⟨u, v, huv, heps, hmin⟩ := eps_attained_min_pell hD
    have _ : 1 ≤ genusH2 D := genusH2_pos D
    have _ : 0 < Real.log ((η₀ : OMA.S_mo_245276.quadOrder D) : ℝ) := by
      rw [hη₀_eps]
      exact log_eps_pos hD
    exact ⟨u, v, huv.1, huv.2.1, huv.2.2, congrArg Real.log heps,
      fun u' v' hu' hv' heq' => hmin u' v' ⟨hu', hv', heq'⟩⟩
  obtain ⟨c, α, β, hc, htend⟩ := h2 (fun D => Real.log (OMA.S_mo_245276.eps D)) hreg
  refine ⟨c, α, β, hc, ?_⟩
  have hsum_eq : ∀ x : ℕ, OMA.S_mo_245276.weightedH2Sum x =
      ∑ D ∈ (Finset.Ico 1 x).filter (fun D => OMA.S_mo_245276.IsQuadDisc D),
        (((let r := (D.primeFactors.filter (· ≠ 2)).card
           let mu :=
             if D % 4 = 1 ∨ D % 16 = 4 then r
             else if D % 32 = 0 then r + 2
             else r + 1
           let hasNeg :=
             (∃ p ∈ D.primeFactors, p % 4 = 3) ∨
             D % 16 = 12 ∨ D % 32 = 16 ∨ D % 32 = 24 ∨ D % 32 = 0
           if hasNeg then 2 ^ (mu - 2) else 2 ^ (mu - 1)) : ℕ) : ℝ) *
          Real.log (OMA.S_mo_245276.eps D) := by
    intro x
    unfold OMA.S_mo_245276.weightedH2Sum
    have hflt : ∀ (p q : DecidablePred (fun D => OMA.S_mo_245276.IsQuadDisc D)),
        @Finset.filter ℕ (fun D => OMA.S_mo_245276.IsQuadDisc D) p (Finset.Ico 1 x) =
        @Finset.filter ℕ (fun D => OMA.S_mo_245276.IsQuadDisc D) q (Finset.Ico 1 x) := by
      intro p q
      ext D
      simp
    rw [hflt]
    refine Finset.sum_congr rfl ?_
    intro D hD
    have hD' : OMA.S_mo_245276.IsQuadDisc D := (Finset.mem_filter.mp hD).2
    rw [h1 D hD']
  simpa only [hsum_eq] using htend

end OMA.R_mo_245276_R1
