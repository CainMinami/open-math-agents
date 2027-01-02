import OMAReductions.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext

-- Proof of step wp-hodge-conjecture.R2.H1.R2.H1.R1.H1.R1.H1.R1.H1

/-!
# Projective Elimination Algebraicity for Regular Polynomial Images

Proves `OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H1_R1_H1_R1.H1` unconditionally:
for any smooth projective `(k + 1)`-fold `Z ⊆ HSpace m`, any regular polynomial
morphism `F : C(HSpace m, HSpace n)` on `Z`, and any `A ⊆ Z` with `SmallSupport m k A`,
the image `F '' A` is projective algebraic (`ProjAlg n (F '' A)`).

Restricts the regular tuple representation from `Z` to `A` and applies the doubly
homogeneous graph-elimination argument (`projY`, `power_of_only_zero`, `uniform_killer`).
-/

namespace RegularImageElim

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open MvPolynomial Set
open scoped BigOperators Classical Pointwise

open MvPolynomial
open scoped Pointwise

variable {σ τ : Type}

/-- An empty projective fibre forces a power of the irrelevant ideal into the
ideal of the fibre equations. No finite list of defining equations is required. -/
theorem power_of_only_zero [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hA : ∀ z : σ → ℂ, (∀ f ∈ A, eval z f = 0) → z = 0) :
    ∃ N : ℕ, Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N ≤ Ideal.span A := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.finite_range _))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  intro z hz
  rw [zeroLocus_span] at hz
  have hz' : z = 0 := hA z (fun f hf => hz f hf)
  rw [aeval_X, hz']
  rfl

/-- The degree N component is contained in the Nth power of the irrelevant
ideal, by evaluating a second copy of the polynomial ring. -/
theorem degree_mem_power {R : Type} [CommRing R] (N : ℕ) (q : MvPolynomial σ R)
    (hq : q ∈ homogeneousSubmodule σ R N) :
    q ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine ⟨MvPolynomial.map C q, (show q.IsHomogeneous N from hq).map C, ?_⟩
  rw [eval_map, eval₂_eta]

/-- A single coefficient polynomial works for the whole degree N piece.
The determinant trick is used in the form of Nakayama's lemma for finite
submodules, without assuming a choice of basis. -/
theorem uniform_killer [Fintype σ] {R : Type} [CommRing R] (J : Ideal (MvPolynomial σ R))
    (hJ : letI := gradedAlgebra (σ := σ) (R := R)
      J.IsHomogeneous (homogeneousSubmodule σ R))
    (I : Ideal R) (N : ℕ)
    (hN : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤
      J ⊔ I.map (algebraMap R (MvPolynomial σ R))) :
    ∃ p : R, p - 1 ∈ I ∧ ∀ i : σ, C p * X i ^ N ∈ J := by
  let _ := gradedAlgebra (σ := σ) (R := R)
  let V := homogeneousSubmodule σ R N
  have le : V ≤ J.restrictScalars R ⊔ I • V := by
    intro q hq
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hN (degree_mem_power N q hq))
    have hb' : b ∈ I • (⊤ : Submodule R (MvPolynomial σ R)) := by
      rw [Ideal.smul_top_eq_map]
      exact hb
    have hbN : homogeneousComponent N b ∈ I • V := by
      refine Submodule.smul_induction_on (p := fun t => homogeneousComponent N t ∈ I • V)
        hb' ?_ ?_
      · intro r hr y _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (homogeneousComponent_mem N y)
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    refine Submodule.mem_sup.mpr ⟨_, homogeneousComponent_mem_of_mem hJ ha N, _, hbN, ?_⟩
    rw [← map_add, hab, homogeneousComponent_eq_self hq]
  obtain ⟨p, hp, kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (homogeneousSubmodule_fg σ R N) le_rfl le
  refine ⟨p, hp, fun i => ?_⟩
  have hg : X i ^ N ∈ V := isHomogeneous_X_pow i N
  have hh := kill (Submodule.smul_mem_pointwise_smul _ p _ hg)
  change p • (X i ^ N : MvPolynomial σ R) ∈ J at hh
  rwa [smul_eq_C_mul] at hh

open scoped BigOperators Classical Pointwise

/-! ## Section 1. Homogeneous Evaluation & Collinearity Helpers -/

private lemma exists_smul_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hp : projPt z = projPt w) :
    ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), w t ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hrel : ∀ i : Fin (n + 1), z i = (z t / w t) * w i := by
    intro i
    have hLw : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * w l = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hLz : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * z l = 0 :=
      dot_eq_zero_of_projPt_eq hz hp.symm _ hLw
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hLz
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination hLz
  have hsmul : z = (z t / w t) • w := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hrel i]
  refine ⟨z t / w t, ?_, hsmul⟩
  intro h0
  apply hz
  rw [hsmul, h0, zero_smul]

private lemma finset_prod_pow {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ℂ) (g : ι → ℕ) :
    (∏ i ∈ s, c ^ g i) = c ^ (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]

private lemma eval_smul_of_isHomogeneous {n e : ℕ} {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hf : f.IsHomogeneous e) (c : ℂ) (w : Fin (n + 1) → ℂ) :
    eval (c • w) f = c ^ e * eval w f := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, map_add, hp, hq, mul_add]
  | monomial d r hr =>
    rw [eval_monomial, eval_monomial]
    have hd : ∑ i ∈ d.support, d i = e := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hr
    simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      finset_prod_pow, hd]
    ring

private lemma projPt_mem_iff_of_hom {n : ℕ}
    {eqs : Set (MvPolynomial (Fin (n + 1)) ℂ)} {A : Set (HSpace n)}
    (hhom : ∀ f ∈ eqs, ∃ e : ℕ, f.IsHomogeneous e)
    (hiff : ∀ x, x ∈ A ↔ ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ f ∈ eqs, eval z f = 0)
    {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    projPt w ∈ A ↔ ∀ f ∈ eqs, eval w f = 0 := by
  constructor
  · intro hA f hf
    obtain ⟨w', hw', hp, hw'f⟩ := (hiff (projPt w)).mp hA
    obtain ⟨c, _, rfl⟩ := exists_smul_of_projPt_eq hw hw' hp.symm
    obtain ⟨e, he⟩ := hhom f hf
    rw [eval_smul_of_isHomogeneous he, hw'f f hf, mul_zero]
  · intro hall
    exact (hiff (projPt w)).mpr ⟨w, hw, rfl, hall⟩

private lemma projPt_eq_of_minors {n : ℕ} {u v : Fin (n + 1) → ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hmin : ∀ i j : Fin (n + 1), v i * u j - v j * u i = 0) :
    projPt u = projPt v := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), u t ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  have hrel : v = (v t / u t) • u := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination hmin i t
  have hc : v t / u t ≠ 0 := by
    intro h0
    apply hv
    rw [hrel, h0, zero_smul]
  rw [hrel]
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul]
  have hnum : (v t / u t * u ij.1) * star (v t / u t * u ij.2) =
      ((v t / u t) * star (v t / u t)) * (u ij.1 * star (u ij.2)) := by
    rw [star_mul']; ring
  have hden : (∑ j : Fin (n + 1), (v t / u t * u j) * star (v t / u t * u j)) =
      ((v t / u t) * star (v t / u t)) * ∑ j : Fin (n + 1), u j * star (u j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [star_mul']; ring
  have hcc : (v t / u t) * star (v t / u t) ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  rw [hnum, hden, mul_div_mul_left _ _ hcc]

/-! ## Section 2. Homogeneous Component Convolution & `Y`-Degree Projection -/

private lemma homogeneousComponent_eq_zero_of_isHomogeneous_ne {σ R : Type*} [CommSemiring R]
    {k d : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous d) (h : d ≠ k) :
    homogeneousComponent k p = 0 := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_homogeneousComponent, coeff_zero]
  by_cases hm : Finsupp.degree m = k
  · rw [if_pos hm]
    by_contra hc
    have hwt := hp hc
    have : Finsupp.degree m = d := by
      rw [Finsupp.degree_apply]
      simpa [Finsupp.weight_apply, Finsupp.sum] using hwt
    exact h (this.symm.trans hm)
  · rw [if_neg hm]

private lemma homogeneousComponent_mul_fix {σ R : Type*} [CommSemiring R]
    (k : ℕ) (p q : MvPolynomial σ R) :
    homogeneousComponent k (p * q) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
        homogeneousComponent ab.1 p * homogeneousComponent ab.2 q := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_homogeneousComponent, coeff_mul, coeff_sum]
  simp_rw [coeff_mul, coeff_homogeneousComponent]
  by_cases hm : Finsupp.degree m = k
  · rw [if_pos hm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xy hxy => ?_
    have hsum : xy.1 + xy.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
    have hdeg : Finsupp.degree xy.1 + Finsupp.degree xy.2 = k := by
      rw [← map_add, hsum, hm]
    rw [Finset.sum_eq_single (Finsupp.degree xy.1, Finsupp.degree xy.2)]
    · simp
    · intro ab _ hne
      by_cases h1 : Finsupp.degree xy.1 = ab.1
      · have h2 : Finsupp.degree xy.2 ≠ ab.2 := fun h2 => hne (Prod.ext h1.symm h2.symm)
        simp [h1, h2]
      · simp [h1]
    · intro hnot
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr hdeg) hnot
  · rw [if_neg hm]
    symm
    refine Finset.sum_eq_zero fun ab hab => Finset.sum_eq_zero fun xy hxy => ?_
    have hdeg_ab : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hsum_xy : xy.1 + xy.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
    by_cases h1 : Finsupp.degree xy.1 = ab.1
    · have h2 : Finsupp.degree xy.2 ≠ ab.2 := by
        intro h2
        apply hm
        rw [← hsum_xy, map_add, h1, h2, hdeg_ab]
      simp [h1, h2]
    · simp [h1]

private lemma coe_decompose_eq_hc {σ : Type*} [Fintype σ] (d : ℕ) (f : MvPolynomial σ ℂ) :
    letI := gradedAlgebra (σ := σ) (R := ℂ)
    ((DirectSum.decompose (homogeneousSubmodule σ ℂ) f) d : MvPolynomial σ ℂ) =
      homogeneousComponent d f := by
  let _ := gradedAlgebra (σ := σ) (R := ℂ)
  change ((DirectSum.decomposeAddEquiv (homogeneousSubmodule σ ℂ) f) d : MvPolynomial σ ℂ) =
    homogeneousComponent d f
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum]
  change (↑((∑ x ∈ Finset.range (f.totalDegree + 1),
    DirectSum.decompose (homogeneousSubmodule σ ℂ) (homogeneousComponent x f)) d) :
    MvPolynomial σ ℂ) = homogeneousComponent d f
  rw [DFinsupp.finsetSum_apply, Submodule.coe_sum]
  by_cases hd : d < f.totalDegree + 1
  · rw [Finset.sum_eq_single d]
    · exact DirectSum.decompose_of_mem_same (homogeneousSubmodule σ ℂ)
        (homogeneousComponent_isHomogeneous d f)
    · intro j _ hjd
      exact DirectSum.decompose_of_mem_ne (homogeneousSubmodule σ ℂ)
        (homogeneousComponent_isHomogeneous j f) hjd
    · intro hnot
      exact absurd (Finset.mem_range.mpr hd) hnot
  · rw [homogeneousComponent_eq_zero d f (by omega)]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjd : j ≠ d := by
      intro h; subst h; exact hd (Finset.mem_range.mp hj)
    exact DirectSum.decompose_of_mem_ne (homogeneousSubmodule σ ℂ)
      (homogeneousComponent_isHomogeneous j f) hjd

private lemma aeval_comp_mk_quot {σ τ : Type*} (I : Ideal (MvPolynomial τ ℂ))
    (P : σ → MvPolynomial τ ℂ) (q : MvPolynomial σ ℂ) :
    Ideal.Quotient.mk I (aeval P q) = aeval (fun i => Ideal.Quotient.mk I (P i)) q := by
  have hcomp : (Ideal.Quotient.mkₐ ℂ I).comp (aeval P) =
      aeval (fun i => Ideal.Quotient.mk I (P i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [Ideal.Quotient.mkₐ_eq_mk]
  exact congrFun (congrArg DFunLike.coe hcomp) q

private lemma isHomogeneous_of_ker_mem {σ τ : Type*} [Fintype τ]
    {I : Ideal (MvPolynomial τ ℂ)}
    (hI : letI := gradedAlgebra (σ := τ) (R := ℂ); I.IsHomogeneous (homogeneousSubmodule τ ℂ))
    {e : ℕ} (he : 1 ≤ e) (P : σ → MvPolynomial τ ℂ) (hP : ∀ i, (P i).IsHomogeneous e)
    (q : MvPolynomial σ ℂ) (hq : aeval (fun i => Ideal.Quotient.mk I (P i)) q = 0)
    (k : ℕ) :
    aeval (fun i => Ideal.Quotient.mk I (P i)) (homogeneousComponent k q) = 0 := by
  let _ := gradedAlgebra (σ := τ) (R := ℂ)
  have hcomp_hom : ∀ j : ℕ, (aeval P (homogeneousComponent j q)).IsHomogeneous (j * e) := by
    intro j
    have hqj : (homogeneousComponent j q).IsHomogeneous j := homogeneousComponent_isHomogeneous j q
    rw [(homogeneousComponent j q).as_sum, map_sum]
    refine IsHomogeneous.sum _ _ _ fun d hd => ?_
    have hdeg := hqj (mem_support_iff.mp hd)
    have hsum_d : ∑ i ∈ d.support, d i = j := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
    rw [aeval_monomial]
    have hprod : (d.prod fun i m => P i ^ m).IsHomogeneous (∑ i ∈ d.support, d i * e) := by
      rw [Finsupp.prod]
      exact IsHomogeneous.prod d.support (fun i => P i ^ d i) (fun i => d i * e)
        (fun i _ => by simpa [mul_comm] using (hP i).pow (d i))
    have hmul : (∑ i ∈ d.support, d i * e) = j * e := by
      rw [← Finset.sum_mul, hsum_d]
    rw [hmul] at hprod
    simpa [zero_add, MvPolynomial.algebraMap_eq] using
      (isHomogeneous_C τ (coeff d (homogeneousComponent j q))).mul hprod
  have hlift : aeval P q ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, aeval_comp_mk_quot, hq]
  have hmem_deg : homogeneousComponent (k * e) (aeval P q) ∈ I :=
    homogeneousComponent_mem_of_mem hI hlift (k * e)
  have hsum : aeval P q = ∑ j ∈ Finset.range (q.totalDegree + 1), aeval P (homogeneousComponent j q) := by
    conv_lhs => rw [← sum_homogeneousComponent q, map_sum]
  rw [hsum, map_sum] at hmem_deg
  have hsel : (∑ j ∈ Finset.range (q.totalDegree + 1),
      homogeneousComponent (k * e) (aeval P (homogeneousComponent j q))) =
      aeval P (homogeneousComponent k q) := by
    by_cases hk : k < q.totalDegree + 1
    · rw [Finset.sum_eq_single k]
      · exact homogeneousComponent_eq_self (hcomp_hom k)
      · intro j _ hjk
        have hne : j * e ≠ k * e := fun heq => hjk (Nat.eq_of_mul_eq_mul_right he heq)
        exact homogeneousComponent_eq_zero_of_isHomogeneous_ne (hcomp_hom j) hne
      · intro hnot
        exact absurd (Finset.mem_range.mpr hk) hnot
    · have hk_zero : homogeneousComponent k q = 0 :=
        homogeneousComponent_eq_zero k q (by omega)
      rw [hk_zero, map_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : j ≠ k := by
        intro h
        subst h
        exact hk (Finset.mem_range.mp hj)
      have hne : j * e ≠ k * e := fun heq => hjk (Nat.eq_of_mul_eq_mul_right he heq)
      exact homogeneousComponent_eq_zero_of_isHomogeneous_ne (hcomp_hom j) hne
  rw [hsel] at hmem_deg
  rw [← aeval_comp_mk_quot, Ideal.Quotient.eq_zero_iff_mem]
  exact hmem_deg

/-! ## Section 3. `Y`-Degree Projection & Projective Elimination (`ProjAlg n (F '' A)`) -/

private lemma coeff_projY_aux {n m : ℕ} (k : ℕ)
    (r : MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin (n + 1)) ℂ)) (μ : Fin (m + 1) →₀ ℕ) :
    coeff μ (∑ ν ∈ r.support, monomial ν (homogeneousComponent k (coeff ν r))) =
      homogeneousComponent k (coeff μ r) := by
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  by_cases hμ : μ ∈ r.support
  · rw [Finset.sum_eq_single μ]
    · simp
    · intro ν _ hne; simp [hne]
    · intro hnot; exact absurd hμ hnot
  · have h0 : coeff μ r = 0 := notMem_support_iff.mp hμ
    rw [h0, map_zero]
    refine Finset.sum_eq_zero fun ν hν => ?_
    have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
    simp [hne]

private noncomputable def projY {n m : ℕ} (k : ℕ) :
    MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin (n + 1)) ℂ) →ₗ[ℂ]
      MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin (n + 1)) ℂ) where
  toFun p := ∑ μ ∈ p.support, monomial μ (homogeneousComponent k (coeff μ p))
  map_add' p q := by
    apply MvPolynomial.ext
    intro μ
    rw [coeff_add, coeff_projY_aux, coeff_projY_aux, coeff_projY_aux, coeff_add, map_add]
  map_smul' c p := by
    apply MvPolynomial.ext
    intro μ
    change coeff μ (∑ x ∈ (c • p).support, monomial x (homogeneousComponent k (coeff x (c • p)))) =
      c • coeff μ (∑ x ∈ p.support, monomial x (homogeneousComponent k (coeff x p)))
    rw [coeff_projY_aux, coeff_smul, coeff_projY_aux]
    exact map_smul (homogeneousComponent k) c (coeff μ p)

private lemma coeff_projY {n m : ℕ} (k : ℕ)
    (p : MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin (n + 1)) ℂ)) (μ : Fin (m + 1) →₀ ℕ) :
    coeff μ (projY k p) = homogeneousComponent k (coeff μ p) :=
  coeff_projY_aux k p μ

private lemma projY_mul {n m : ℕ} (k : ℕ)
    (p q : MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin (n + 1)) ℂ)) :
    projY k (p * q) = ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k, projY ab.1 p * projY ab.2 q := by
  apply MvPolynomial.ext
  intro μ
  rw [coeff_projY, coeff_mul, map_sum, coeff_sum]
  simp_rw [coeff_mul, coeff_projY]
  have h1 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal μ,
      homogeneousComponent k (coeff x.1 p * coeff x.2 q) =
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
          homogeneousComponent ab.1 (coeff x.1 p) * homogeneousComponent ab.2 (coeff x.2 q) :=
    fun x _ => homogeneousComponent_mul_fix k (coeff x.1 p) (coeff x.2 q)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]

private lemma projY_eq_self_of_coeff_hom {n m k : ℕ}
    {p : MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin (n + 1)) ℂ)}
    (hp : ∀ μ, (coeff μ p).IsHomogeneous k) :
    projY k p = p := by
  apply MvPolynomial.ext
  intro μ
  rw [coeff_projY, homogeneousComponent_eq_self (hp μ)]

private lemma projY_eq_zero_of_coeff_hom_ne {n m k d : ℕ}
    {p : MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin (n + 1)) ℂ)}
    (hp : ∀ μ, (coeff μ p).IsHomogeneous d) (h : d ≠ k) :
    projY k p = 0 := by
  apply MvPolynomial.ext
  intro μ
  rw [coeff_projY, coeff_zero, homogeneousComponent_eq_zero_of_isHomogeneous_ne (hp μ) h]

lemma projAlg_regular_image {m n j : ℕ} {A : Set (HSpace m)} {F : C(HSpace m, HSpace n)}
    (hA : SmallSupport m j A)
    (hrep : ∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z ∈ A →
      ∃ (e : ℕ) (P : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (m + 1) → ℂ, w ≠ 0 → projPt w ∈ A →
          (fun i => eval w (P i)) ≠ 0 →
          projPt (fun i => eval w (P i)) = F (projPt w)) :
    ProjAlg n (F '' A) := by
  obtain ⟨⟨E_A, hEA_hom, hEA_iff⟩, _, _⟩ := hA
  let R_Y := MvPolynomial (Fin (n + 1)) ℂ
  let R_YW := MvPolynomial (Fin (m + 1)) R_Y
  let ValidPair : (e : ℕ) → (Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℂ) → Prop :=
    fun e P => (∀ i, (P i).IsHomogeneous e) ∧
      ∀ w : Fin (m + 1) → ℂ, w ≠ 0 → projPt w ∈ A →
        (fun i => eval w (P i)) ≠ 0 → projPt (fun i => eval w (P i)) = F (projPt w)
  let GenJ : Set R_YW :=
    (MvPolynomial.map C '' E_A) ∪
    { g : R_YW | ∃ (e : ℕ) (P : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℂ)
        (i k : Fin (n + 1)),
        ValidPair e P ∧ g = C (X i) * MvPolynomial.map C (P k) - C (X k) * MvPolynomial.map C (P i) }
  let J : Ideal R_YW := Ideal.span GenJ
  let _ := gradedAlgebra (σ := Fin (m + 1)) (R := R_Y)
  have homJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) R_Y) := by
    apply Ideal.homogeneous_span
    rintro g (⟨f, hf, rfl⟩ | ⟨e, P, i, k, hV, rfl⟩)
    · obtain ⟨d, hd⟩ := hEA_hom f hf
      exact ⟨d, hd.map C⟩
    · refine ⟨e, ?_⟩
      have hi : (C (X i : R_Y) * MvPolynomial.map C (P k)).IsHomogeneous e := by
        simpa [zero_add] using (isHomogeneous_C (Fin (m + 1)) (X i : R_Y)).mul ((hV.1 k).map C)
      have hk : (C (X k : R_Y) * MvPolynomial.map C (P i)).IsHomogeneous e := by
        simpa [zero_add] using (isHomogeneous_C (Fin (m + 1)) (X k : R_Y)).mul ((hV.1 i).map C)
      exact hi.sub hk
  have hprojY_mem : ∀ x ∈ J, ∀ k : ℕ, projY k x ∈ J := by
    have hmem_gen : ∀ g ∈ GenJ, ∀ k : ℕ, projY k g ∈ J := by
      intro g hg k
      rcases hg with ⟨f, hf, rfl⟩ | ⟨e, P, i, l, hV, rfl⟩
      · have hhom0 : ∀ μ, (coeff μ (MvPolynomial.map (C : ℂ →+* R_Y) f)).IsHomogeneous 0 := by
          intro μ
          rw [coeff_map]
          exact isHomogeneous_C (Fin (n + 1)) (coeff μ f)
        by_cases hk : k = 0
        · subst hk
          rw [projY_eq_self_of_coeff_hom hhom0]
          exact Ideal.subset_span (Or.inl ⟨f, hf, rfl⟩)
        · rw [projY_eq_zero_of_coeff_hom_ne hhom0 (Ne.symm hk)]
          exact J.zero_mem
      · have hhom1 : ∀ μ, (coeff μ (C (X i : R_Y) * MvPolynomial.map C (P l) -
            C (X l : R_Y) * MvPolynomial.map C (P i))).IsHomogeneous 1 := by
          intro μ
          rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_map, coeff_map]
          have h1 : (X i * C (coeff μ (P l)) : R_Y).IsHomogeneous 1 := by
            rw [mul_comm]; exact isHomogeneous_C_mul_X (coeff μ (P l)) i
          have h2 : (X l * C (coeff μ (P i)) : R_Y).IsHomogeneous 1 := by
            rw [mul_comm]; exact isHomogeneous_C_mul_X (coeff μ (P i)) l
          exact h1.sub h2
        by_cases hk : k = 1
        · subst hk
          rw [projY_eq_self_of_coeff_hom hhom1]
          exact Ideal.subset_span (Or.inr ⟨e, P, i, l, hV, rfl⟩)
        · rw [projY_eq_zero_of_coeff_hom_ne hhom1 (Ne.symm hk)]
          exact J.zero_mem
    intro x hx
    induction hx using Submodule.span_induction with
    | mem g hg => exact hmem_gen g hg
    | zero =>
      intro k
      rw [map_zero]
      exact J.zero_mem
    | add a b _ _ iha ihb =>
      intro k
      rw [map_add]
      exact J.add_mem (iha k) (ihb k)
    | smul r a _ iha =>
      intro k
      change projY k (r * a) ∈ J
      rw [projY_mul]
      refine J.sum_mem fun ab _ => ?_
      exact J.mul_mem_left (projY ab.1 r) (iha ab.2)
  let E_im : Set R_Y :=
    { q : R_Y | (∃ k : ℕ, q.IsHomogeneous k) ∧
      ∃ N : ℕ, ∀ l : Fin (m + 1), C q * X l ^ N ∈ J }
  refine ⟨E_im, fun _ hq => hq.1, ?_⟩
  intro x
  constructor
  · rintro ⟨w, hwA, rfl⟩
    obtain ⟨z, hz0, hpz, hzEA⟩ := (hEA_iff w).mp hwA
    obtain ⟨e, P, hPhom, hPz_ne, hPeq⟩ := hrep z hz0 (hpz ▸ hwA)
    let y : Fin (n + 1) → ℂ := fun i => eval z (P i)
    refine ⟨y, hPz_ne, (hPeq z hz0 (hpz ▸ hwA) hPz_ne).trans (congrArg F hpz), ?_⟩
    rintro q ⟨_, N, hkill⟩
    have hvan : J ≤ RingHom.ker (eval₂Hom (eval y) z) := by
      rw [show J = Ideal.span GenJ from rfl, Ideal.span_le]
      rintro g (⟨f, hf, rfl⟩ | ⟨e', P', i, l, hV', rfl⟩)
      · simp only [SetLike.mem_coe, RingHom.mem_ker]
        have hcomp : (eval y).comp (C : ℂ →+* R_Y) = RingHom.id ℂ := RingHom.ext fun c => eval_C c
        change eval₂ (eval y) z (MvPolynomial.map C f) = 0
        rw [eval₂_map, hcomp]
        exact hzEA f hf
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul]
        have hcomp : (eval y).comp (C : ℂ →+* R_Y) = RingHom.id ℂ := RingHom.ext fun c => eval_C c
        have hevP : ∀ r : Fin (n + 1), eval₂Hom (eval y) z (MvPolynomial.map C (P' r)) = eval z (P' r) := by
          intro r
          change eval₂ (eval y) z (MvPolynomial.map C (P' r)) = eval z (P' r)
          rw [eval₂_map, hcomp]
          rfl
        have hevX : ∀ r : Fin (n + 1), eval₂Hom (eval y) z (C (X r : R_Y)) = y r := by
          intro r
          rw [eval₂Hom_C, eval_X]
        rw [hevX i, hevX l, hevP l, hevP i]
        by_cases hP'z : (fun r => eval z (P' r)) = 0
        · have hi0 : eval z (P' i) = 0 := congrFun hP'z i
          have hl0 : eval z (P' l) = 0 := congrFun hP'z l
          simp [hi0, hl0]
        · have hpeq : projPt (fun r => eval z (P' r)) = projPt y := by
            rw [hV'.2 z hz0 (hpz ▸ hwA) hP'z, ← hPeq z hz0 (hpz ▸ hwA) hPz_ne]
          obtain ⟨c, _, hsm⟩ := exists_smul_of_projPt_eq hP'z hPz_ne hpeq
          have hi := congrFun hsm i
          have hl := congrFun hsm l
          simp only [Pi.smul_apply, smul_eq_mul] at hi hl
          rw [hi, hl]
          ring
    obtain ⟨l₀, hl₀⟩ : ∃ l : Fin (m + 1), z l ≠ 0 := by
      by_contra h
      push Not at h
      exact hz0 (funext h)
    have hzk := hvan (hkill l₀)
    rw [RingHom.mem_ker, map_mul, eval₂Hom_C, map_pow, eval₂Hom_X'] at hzk
    exact (mul_eq_zero.mp hzk).resolve_right (pow_ne_zero N hl₀)
  · rintro ⟨y, hy0, rfl, hyE⟩
    by_contra hnot
    -- Show that the fiber {z | ∀ f ∈ E_A, f(z)=0 ∧ ∀ valid P, minors(y, P(z))=0} has only z = 0
    let Fibre : Set (MvPolynomial (Fin (m + 1)) ℂ) :=
      E_A ∪ { g | ∃ (e : ℕ) (P : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℂ)
        (i k : Fin (n + 1)),
        ValidPair e P ∧ g = C (y i) * P k - C (y k) * P i }
    have hisol : ∀ z : Fin (m + 1) → ℂ, (∀ g ∈ Fibre, eval z g = 0) → z = 0 := by
      intro z hz
      by_contra hz0
      have hzA : projPt z ∈ A :=
        (hEA_iff (projPt z)).mpr ⟨z, hz0, rfl, fun f hf => hz f (Or.inl hf)⟩
      obtain ⟨e, P, hPhom, hPz_ne, hPeq⟩ := hrep z hz0 hzA
      have hmin : ∀ i k : Fin (n + 1), y i * eval z (P k) - y k * eval z (P i) = 0 := by
        intro i k
        have := hz _ (Or.inr ⟨e, P, i, k, ⟨hPhom, hPeq⟩, rfl⟩)
        simpa only [map_sub, map_mul, eval_C] using this
      have hpy : projPt (fun i => eval z (P i)) = projPt y :=
        projPt_eq_of_minors hPz_ne hy0 hmin
      apply hnot
      exact ⟨projPt z, hzA, (hPeq z hz0 hzA hPz_ne).symm.trans hpy⟩
    obtain ⟨N, hN⟩ := power_of_only_zero Fibre hisol
    let F_hom : MvPolynomial (Fin (m + 1)) ℂ →+* R_YW := MvPolynomial.map C
    let I_y : Ideal R_Y := RingHom.ker (eval y)
    let B : Ideal R_YW := I_y.map (algebraMap R_Y R_YW)
    have hle : Ideal.span (Set.range (X : Fin (m + 1) → R_YW)) ^ N ≤ J ⊔ B := by
      have hx : Ideal.map F_hom (Ideal.span (Set.range (X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ)) ^ N) =
          Ideal.span (Set.range (X : Fin (m + 1) → R_YW)) ^ N := by
        have hrange : F_hom '' Set.range (X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ) =
            Set.range (X : Fin (m + 1) → R_YW) := by
          rw [← Set.range_comp]
          refine congrArg Set.range (funext fun a => ?_)
          exact MvPolynomial.map_X C a
        rw [Ideal.map_pow, Ideal.map_span, hrange]
      rw [← hx]
      apply (Ideal.map_mono (f := F_hom) hN).trans
      rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro g (hf | ⟨e, P, i, k, hV, rfl⟩)
      · exact Ideal.mem_sup_left (Ideal.subset_span (Or.inl ⟨g, hf, rfl⟩))
      · change F_hom (C (y i) * P k - C (y k) * P i) ∈ J ⊔ B
        let U : R_YW := C (X i : R_Y) * MvPolynomial.map C (P k) - C (X k : R_Y) * MvPolynomial.map C (P i)
        have hU : U ∈ J := Ideal.subset_span (Or.inr ⟨e, P, i, k, hV, rfl⟩)
        have hdiff : F_hom (C (y i) * P k - C (y k) * P i) - U ∈ B := by
          have heq : F_hom (C (y i) * P k - C (y k) * P i) - U =
              C (C (y i) - X i : R_Y) * MvPolynomial.map C (P k) -
              C (C (y k) - X k : R_Y) * MvPolynomial.map C (P i) := by
            dsimp only [F_hom, U]
            rw [map_sub, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C]
            simp only [map_sub]
            ring
          rw [heq]
          have hki : (C (y i) - X i : R_Y) ∈ I_y := by
            rw [show I_y = RingHom.ker (eval y) from rfl, RingHom.mem_ker, map_sub, eval_C, eval_X, sub_self]
          have hkk : (C (y k) - X k : R_Y) ∈ I_y := by
            rw [show I_y = RingHom.ker (eval y) from rfl, RingHom.mem_ker, map_sub, eval_C, eval_X, sub_self]
          exact B.sub_mem
            (B.mul_mem_right _ (Ideal.mem_map_of_mem (algebraMap R_Y R_YW) hki))
            (B.mul_mem_right _ (Ideal.mem_map_of_mem (algebraMap R_Y R_YW) hkk))
        exact (sub_add_cancel (F_hom (C (y i) * P k - C (y k) * P i)) U) ▸
          add_mem (Ideal.mem_sup_right hdiff) (Ideal.mem_sup_left hU)
    obtain ⟨p, hp, hkill⟩ := uniform_killer J homJ I_y N hle
    change p - 1 ∈ RingHom.ker (eval y) at hp
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
    have hcomp_zero : ∀ k : ℕ, eval y (homogeneousComponent k p) = 0 := by
      intro k
      have hk_mem : homogeneousComponent k p ∈ E_im := by
        refine ⟨⟨k, homogeneousComponent_isHomogeneous k p⟩, N, fun l => ?_⟩
        have h1 : projY k (C p * X l ^ N) ∈ J := hprojY_mem _ (hkill l) k
        have heq : projY k (C p * X l ^ N) = C (homogeneousComponent k p) * X l ^ N := by
          apply MvPolynomial.ext
          intro μ
          rw [coeff_projY, coeff_C_mul, coeff_C_mul]
          have hc0 : (coeff μ ((X l : R_YW) ^ N)).IsHomogeneous 0 := by
            rw [X_pow_eq_monomial, coeff_monomial]
            split_ifs
            · exact isHomogeneous_one _ _
            · exact isHomogeneous_zero _ _ _
          have hmul_k := homogeneousComponent_mul_fix k p (coeff μ ((X l : R_YW) ^ N))
          rw [hmul_k, Finset.sum_eq_single (k, 0)]
          · rw [homogeneousComponent_eq_self hc0]
          · intro ab hab hne
            have hb0 : ab.2 ≠ 0 := by
              intro h0
              have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
              exact hne (Prod.ext (by omega) h0)
            rw [homogeneousComponent_eq_zero_of_isHomogeneous_ne hc0 hb0.symm, mul_zero]
          · intro hnot
            exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero k)) hnot
        rwa [heq] at h1
      exact hyE _ hk_mem
    have hpy0 : eval y p = 0 := by
      rw [← sum_homogeneousComponent p, map_sum]
      exact Finset.sum_eq_zero fun k _ => hcomp_zero k
    rw [hpy0] at hp
    exact zero_ne_one hp


end RegularImageElim

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro m n k Z F _ hReg A hAZ hASm
  refine RegularImageElim.projAlg_regular_image hASm ?_
  intro z hz0 hzA
  obtain ⟨e, T, hTh, hTne, hTeq⟩ := hReg z hz0 (hAZ hzA)
  exact ⟨e, T, hTh, hTne, fun w hw0 hwA => hTeq w hw0 (hAZ hwA)⟩
