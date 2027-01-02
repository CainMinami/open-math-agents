import OMAStatements.S_arxiv_2107_00216_c2
import Mathlib

/-!
Proof of arxiv-2107.00216-c2. The value is due to C. Jones and A. Potechin, Almost-Orthogonal Bases for Inner Product
Polynomials, https://arxiv.org/abs/2107.00216 (Section 3.1 and the appendix on the inner product of K_5).

The argument here. The moments of order at most 4 of the uniform distribution on the sphere follow from its rotation
invariance by polarization. For a 5-cycle put P = trace of the product of the matrices (d_v d_v^T - I/n) along the
cycle. Expanding, P is the monomial of the cycle plus monomials with fewer edges; a monomial with at most 4 edges has
a vertex of degree at most 1, and integrating over that vertex gives 0. So P has the two defining properties, and any
other function with these properties has the same inner products. Finally E[P_G P_H] is a sum over the matchings of
edge ends at each vertex, which is evaluated by contracting indices one vertex at a time.
-/

open MeasureTheory OMA.S_arxiv_2107_00216_c2
open scoped Pointwise

namespace JP

noncomputable def sphMap {n : ℕ} (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (x : Sph n) : Sph n :=
  ⟨L x, by simp⟩

lemma sphMap_cont {n : ℕ} (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Continuous (sphMap L) :=
  Continuous.subtype_mk (L.continuous.comp continuous_subtype_val) _

lemma map_toSphere {n : ℕ} (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Measure.map (sphMap L) (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  ext s hs
  rw [Measure.map_apply (sphMap_cont L).measurable hs,
    Measure.toSphere_apply' _ ((sphMap_cont L).measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  have h : Set.Ioo (0 : ℝ) 1 • ((↑) '' (sphMap L ⁻¹' s) : Set (EuclideanSpace ℝ (Fin n)))
      = L ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s : Set (EuclideanSpace ℝ (Fin n)))) := by
    ext y
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, z, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨_, hw, rfl⟩, by simp [sphMap]⟩
    · rintro ⟨r, hr, z, ⟨w, hw, rfl⟩, hy⟩
      refine ⟨r, hr, L.symm w, ⟨⟨L.symm w, by simp⟩, ?_, rfl⟩, ?_⟩
      · have : sphMap L ⟨L.symm w, by simp⟩ = w := by
          ext1; simp [sphMap]
        show sphMap L _ ∈ s; rw [this]; exact hw
      · apply L.injective; rw [← hy]; simp
  rw [h]
  exact (L.measurePreserving).measure_preimage_equiv (f := L.toHomeomorph.toMeasurableEquiv) _

lemma unif_prob {n : ℕ} (hn : 1 ≤ n) : IsProbabilityMeasure (unif n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  rw [unif, Measure.smul_apply, smul_eq_mul]
  refine ENNReal.inv_mul_cancel ?_ (measure_ne_top _ _)
  rw [Ne, Measure.measure_univ_eq_zero]
  exact Measure.toSphere_ne_zero _

lemma integral_inv {n : ℕ} (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : Sph n → ℝ) (hf : Continuous f) : ∫ x, f (sphMap L x) ∂(unif n) = ∫ x, f x ∂(unif n) := by
  have h : ∫ x, f (sphMap L x) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      = ∫ x, f x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    conv_rhs => rw [← map_toSphere L]
    rw [integral_map (sphMap_cont L).measurable.aemeasurable hf.aestronglyMeasurable]
  rw [unif, integral_smul_measure, integral_smul_measure, h]

/-- linear form -/
noncomputable def lf {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (x : Sph n) : ℝ :=
  inner ℝ (x : EuclideanSpace ℝ (Fin n)) v

lemma lf_cont {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : Continuous (lf v) := by
  unfold lf; fun_prop

lemma lf_rot {n : ℕ} (v w : EuclideanSpace ℝ (Fin n)) (h : ‖v‖ = ‖w‖) (k : ℕ) :
    ∫ x, lf v x ^ k ∂(unif n) = ∫ x, lf w x ^ k ∂(unif n) := by
  have hL := Submodule.reflection_sub h
  set L := (Submodule.span ℝ {v - w})ᗮ.reflection
  rw [← integral_inv L (fun x => lf w x ^ k) ((lf_cont w).pow k)]
  congr 1; ext x; congr 1
  simp only [lf, sphMap]
  rw [← hL, LinearIsometryEquiv.inner_map_map]

lemma lf_hom {n : ℕ} (v e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) (k : ℕ) :
    ∫ x, lf v x ^ k ∂(unif n) = ‖v‖ ^ k * ∫ x, lf e x ^ k ∂(unif n) := by
  rw [lf_rot v (‖v‖ • e) (by simp [norm_smul, he]), ← integral_const_mul]
  congr 1; ext x; rw [← mul_pow]; congr 1; simp [lf, inner_smul_right]

lemma lf_odd {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (k : ℕ) (hk : Odd k) :
    ∫ x, lf v x ^ k ∂(unif n) = 0 := by
  have h := lf_rot v (-v) (by simp) k
  have h2 : ∫ x, lf (-v) x ^ k ∂(unif n) = - ∫ x, lf v x ^ k ∂(unif n) := by
    rw [← integral_neg]; congr 1; ext x; simp [lf, hk.neg_pow]
  linarith

lemma int_of_cont {n : ℕ} (hn : 1 ≤ n) {f : Sph n → ℝ} (hf : Continuous f) : Integrable f (unif n) := by
  have := unif_prob hn
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

noncomputable def dl {n : ℕ} (a b : Fin n) : ℝ := if a = b then 1 else 0

/-- coordinate -/
noncomputable def co {n : ℕ} (i : Fin n) (x : Sph n) : ℝ := (x : EuclideanSpace ℝ (Fin n)) i

lemma co_eq {n : ℕ} (i : Fin n) (x : Sph n) : co i x = lf (EuclideanSpace.single i 1) x := by
  simp [co, lf, EuclideanSpace.inner_single_right]

lemma co_cont {n : ℕ} (i : Fin n) : Continuous (co i : Sph n → ℝ) := by
  have : (co i : Sph n → ℝ) = lf (EuclideanSpace.single i 1) := by ext x; exact co_eq i x
  rw [this]; exact lf_cont _

lemma sum_sq {n : ℕ} (x : Sph n) : ∑ i, co i x * co i x = 1 := by
  have h := x.2
  rw [mem_sphere_zero_iff_norm] at h
  have h2 := EuclideanSpace.real_norm_sq_eq (x : EuclideanSpace ℝ (Fin n))
  rw [h] at h2
  simp only [co, ← pow_two]; linarith

lemma inner_single {n : ℕ} (i j : Fin n) :
    inner ℝ (EuclideanSpace.single i (1:ℝ)) (EuclideanSpace.single j (1:ℝ)) = dl i j := by
  simp [dl, EuclideanSpace.inner_single_left, Pi.single_apply]

lemma m1 {n : ℕ} (i : Fin n) : ∫ x, co i x ∂(unif n) = 0 := by
  have := lf_odd (EuclideanSpace.single i (1:ℝ)) 1 (by decide)
  simpa [co_eq] using this

lemma m2 {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) : ∫ x, co i x * co j x ∂(unif n) = dl i j / n := by
  have := unif_prob hn
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1 with he
  have hen : ‖e‖ = 1 := by simp [he]
  set c := ∫ x, lf e x ^ 2 ∂(unif n) with hc
  have key : ∀ i j : Fin n, ∫ x, co i x * co j x ∂(unif n) = c * dl i j := by
    intro i j
    set u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    set v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
    have h1 := lf_hom (u + v) e hen 2
    have h2 := lf_hom (u - v) e hen 2
    have e1 : ∫ x, co i x * co j x ∂(unif n)
        = (1/4) * (∫ x, lf (u+v) x ^ 2 ∂(unif n) - ∫ x, lf (u-v) x ^ 2 ∂(unif n)) := by
      rw [← integral_sub (f := fun x => lf (u+v) x ^ 2) (g := fun x => lf (u-v) x ^ 2)
        (int_of_cont hn ((lf_cont _).pow 2)) (int_of_cont hn ((lf_cont _).pow 2)), ← integral_const_mul]
      congr 1; ext x; rw [co_eq, co_eq]; simp only [lf, inner_add_right, inner_sub_right]; ring
    rw [e1, h1, h2, ← hc, ← inner_single i j]
    have a1 := norm_add_sq_real u v
    have a2 := norm_sub_sq_real u v
    rw [a1, a2]; ring
  have hs : ∑ i : Fin n, ∫ x, co i x * co i x ∂(unif n) = 1 := by
    rw [← integral_finsetSum (f := fun i x => co i x * co i x) _ (fun i _ => int_of_cont hn ((co_cont i).mul (co_cont i)))]
    simp [sum_sq]
  simp only [key] at hs
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp [dl] at hs
  rw [key]; field_simp; linear_combination (dl i j) * hs

lemma m3 {n : ℕ} (hn : 1 ≤ n) (i j k : Fin n) : ∫ x, co i x * co j x * co k x ∂(unif n) = 0 := by
  set u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  set v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  set w : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
  have h3 : Odd 3 := by decide
  have I : ∀ v, Integrable (fun x => lf v x ^ 3) (unif n) := fun v => int_of_cont hn ((lf_cont v).pow 3)
  have e1 : ∫ x, co i x * co j x * co k x ∂(unif n)
      = ∫ x, (1/24) * (lf (u+v+w) x ^ 3 - lf (u+v-w) x ^ 3 - lf (u-v+w) x ^ 3 + lf (u-v-w) x ^ 3) ∂(unif n) := by
    congr 1; ext x; rw [co_eq, co_eq, co_eq]; simp only [lf, inner_add_right, inner_sub_right]; ring
  rw [e1, integral_const_mul, integral_add, integral_sub, integral_sub]
  · simp only [lf_odd _ 3 h3]; ring
  all_goals exact int_of_cont hn (by unfold lf; fun_prop)

lemma m4 {n : ℕ} (hn : 1 ≤ n) (i j k l : Fin n) :
    ∫ x, co i x * co j x * (co k x * co l x) ∂(unif n)
      = (dl i j * dl k l + dl i k * dl j l + dl i l * dl j k) / (n * (n + 2)) := by
  have := unif_prob hn
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1 with he
  have hen : ‖e‖ = 1 := by simp [he]
  set c := ∫ x, lf e x ^ 4 ∂(unif n) with hc
  have key : ∀ i j k l : Fin n, ∫ x, co i x * co j x * (co k x * co l x) ∂(unif n)
      = c / 3 * (dl i j * dl k l + dl i k * dl j l + dl i l * dl j k) := by
    intro i j k l
    set t : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    set u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
    set v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
    set w : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single l 1
    have I : ∀ v, Integrable (fun x => lf v x ^ 4) (unif n) := fun v => int_of_cont hn ((lf_cont v).pow 4)
    have e1 : ∫ x, co i x * co j x * (co k x * co l x) ∂(unif n)
        = ∫ x, (1/192) * ((((((lf (t+u+v+w) x ^ 4 - lf (t+u+v-w) x ^ 4) - lf (t+u-v+w) x ^ 4)
          + lf (t+u-v-w) x ^ 4) - lf (t-u+v+w) x ^ 4) + lf (t-u+v-w) x ^ 4) + lf (t-u-v+w) x ^ 4
          - lf (t-u-v-w) x ^ 4) ∂(unif n) := by
      congr 1; ext x; rw [co_eq, co_eq, co_eq, co_eq]
      simp only [lf, inner_add_right, inner_sub_right]; ring
    have N : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ^ 4 = (inner ℝ z z) ^ 2 := by
      intro z; rw [real_inner_self_eq_norm_sq]; ring
    have H : ∀ v, ∫ x, lf v x ^ 4 ∂(unif n) = ‖v‖ ^ 4 * c := fun v => lf_hom v e hen 4
    rw [e1, integral_const_mul, integral_sub, integral_add, integral_add, integral_sub, integral_add,
      integral_sub, integral_sub]
    · simp only [H, N, ← inner_single]
      simp only [inner_add_right, inner_sub_right, inner_add_left, inner_sub_left]
      rw [real_inner_comm t u, real_inner_comm t v, real_inner_comm t w, real_inner_comm u v,
        real_inner_comm u w, real_inner_comm v w]
      ring
    all_goals exact int_of_cont hn (by unfold lf; fun_prop)
  have hs : ∑ i : Fin n, ∑ j : Fin n, ∫ x, co i x * co i x * (co j x * co j x) ∂(unif n) = 1 := by
    have : ∀ i : Fin n, ∑ j : Fin n, ∫ x, co i x * co i x * (co j x * co j x) ∂(unif n)
        = ∫ x, co i x * co i x ∂(unif n) := by
      intro i
      rw [← integral_finsetSum (f := fun j x => co i x * co i x * (co j x * co j x)) _ (fun j _ => int_of_cont hn
        (((co_cont i).mul (co_cont i)).mul ((co_cont j).mul (co_cont j))))]
      congr 1; ext x; rw [← Finset.mul_sum, sum_sq, mul_one]
    simp only [this]
    rw [← integral_finsetSum (f := fun i x => co i x * co i x) _ (fun i _ => int_of_cont hn ((co_cont i).mul (co_cont i)))]
    simp [sum_sq]
  simp only [key] at hs
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  simp [dl, ← Finset.mul_sum, Finset.sum_add_distrib] at hs
  rw [key]; field_simp
  linear_combination (dl i j * dl k l + dl i k * dl j l + dl i l * dl j k) * 3 * hs
lemma dl_comm {n : ℕ} (a b : Fin n) : dl a b = dl b a := by simp [dl, eq_comm]
lemma dl_mul {n : ℕ} (a b : Fin n) (c : ℝ) : dl a b * c = if a = b then c else 0 := by simp [dl]
noncomputable def W {n : ℕ} (A B : ℝ) (a a' b b' : Fin n) : ℝ :=
  A * (dl a b * dl a' b') + A * (dl a b' * dl a' b) + B * (dl a a' * dl b b')
/-- contraction stage 1 -/
noncomputable def F1 {n : ℕ} (A B N : ℝ) (a4 b4 b0 a1 b2 b3 : Fin n) : ℝ :=
    (1*A^2*B^0*N^0) * (dl a1 b3 * dl a4 b4 * dl b0 b2) +
    (1*A^2*B^0*N^0) * (dl a1 b2 * dl a4 b4 * dl b0 b3) +
    (1*A^1*B^1*N^0) * (dl a1 b0 * dl a4 b4 * dl b2 b3) +
    (1*A^2*B^0*N^0) * (dl a1 b3 * dl a4 b0 * dl b2 b4) +
    (1*A^2*B^0*N^0) * (dl a1 b2 * dl a4 b0 * dl b3 b4) +
    (1*A^1*B^1*N^0) * (dl a1 b4 * dl a4 b0 * dl b2 b3) +
    (1*A^1*B^1*N^0) * (dl a1 b3 * dl a4 b2 * dl b0 b4) +
    (1*A^1*B^1*N^0) * (dl a1 b2 * dl a4 b3 * dl b0 b4) +
    (1*A^0*B^2*N^0) * (dl a1 a4 * dl b0 b4 * dl b2 b3)

/-- contraction stage 2 -/
noncomputable def F2 {n : ℕ} (A B N : ℝ) (a4 b4 a2 b1 b2 b3 : Fin n) : ℝ :=
    (2*A^1*B^2*N^0 + 2*A^2*B^1*N^0 + 1*A^2*B^1*N^1 + 2*A^3*B^0*N^0) * (dl a2 b1 * dl a4 b4 * dl b2 b3) +
    (1*A^2*B^1*N^0 + 1*A^3*B^0*N^0) * (dl a2 b2 * dl a4 b4 * dl b1 b3) +
    (1*A^2*B^1*N^0 + 1*A^3*B^0*N^0) * (dl a2 b3 * dl a4 b4 * dl b1 b2) +
    (1*A^2*B^1*N^0 + 1*A^3*B^0*N^0) * (dl a2 b1 * dl a4 b3 * dl b2 b4) +
    (1*A^3*B^0*N^0) * (dl a2 a4 * dl b1 b3 * dl b2 b4) +
    (1*A^2*B^1*N^0) * (dl a2 b3 * dl a4 b1 * dl b2 b4) +
    (1*A^2*B^1*N^0 + 1*A^3*B^0*N^0) * (dl a2 b1 * dl a4 b2 * dl b3 b4) +
    (1*A^3*B^0*N^0) * (dl a2 a4 * dl b1 b2 * dl b3 b4) +
    (1*A^2*B^1*N^0) * (dl a2 b2 * dl a4 b1 * dl b3 b4) +
    (1*A^0*B^3*N^0 + 1*A^2*B^1*N^0) * (dl a2 a4 * dl b1 b4 * dl b2 b3) +
    (2*A^1*B^2*N^0) * (dl a2 b4 * dl a4 b1 * dl b2 b3) +
    (1*A^2*B^1*N^0) * (dl a2 b4 * dl a4 b2 * dl b1 b3) +
    (1*A^1*B^2*N^0) * (dl a2 b3 * dl a4 b2 * dl b1 b4) +
    (1*A^2*B^1*N^0) * (dl a2 b4 * dl a4 b3 * dl b1 b2) +
    (1*A^1*B^2*N^0) * (dl a2 b2 * dl a4 b3 * dl b1 b4)

/-- contraction stage 3 -/
noncomputable def F3 {n : ℕ} (A B N : ℝ) (a4 b2 a3 b1 : Fin n) : ℝ :=
    (1*A^0*B^4*N^0 + 6*A^2*B^2*N^0 + 8*A^3*B^1*N^0 + 4*A^3*B^1*N^1 + 7*A^4*B^0*N^0 + 1*A^4*B^0*N^1) * (dl a3 a4 * dl b1 b2) +
    (4*A^1*B^3*N^0 + 6*A^2*B^2*N^0 + 3*A^2*B^2*N^1 + 8*A^3*B^1*N^0 + 2*A^3*B^1*N^1 + 4*A^4*B^0*N^0) * (dl a3 b2 * dl a4 b1) +
    (4*A^1*B^3*N^0 + 6*A^2*B^2*N^0 + 3*A^2*B^2*N^1 + 8*A^3*B^1*N^0 + 2*A^3*B^1*N^1 + 4*A^4*B^0*N^0) * (dl a3 b1 * dl a4 b2)

lemma step1 {n : ℕ} (A B : ℝ) (a4 b4 b0 a1 b2 b3 : Fin n) :
    ∑ a0, W A B a4 a0 b4 b0 * W A B a0 a1 b2 b3 = F1 A B n a4 b4 b0 a1 b2 b3 := by
  have hN : (∑ _x : Fin n, (1 : ℝ)) = n := by simp
  simp (maxSteps := 10000000) only [W, F1, add_mul, mul_add, Finset.sum_add_distrib]
  simp (maxSteps := 10000000) only [dl, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_irrel, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp (maxSteps := 10000000) only [← dl_mul, dl_comm]
  ring

lemma step2 {n : ℕ} (A B : ℝ) (a4 b4 a2 b1 b2 b3 : Fin n) :
    ∑ a1, ∑ b0, F1 A B n a4 b4 b0 a1 b2 b3 * W A B a1 a2 b0 b1 = F2 A B n a4 b4 a2 b1 b2 b3 := by
  have hN : (∑ _x : Fin n, (1 : ℝ)) = n := by simp
  simp (maxSteps := 10000000) only [W, F1, F2, add_mul, mul_add, Finset.sum_add_distrib]
  simp (maxSteps := 10000000) only [dl, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_irrel, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp (maxSteps := 10000000) only [← dl_mul, dl_comm]
  ring

set_option maxHeartbeats 4000000 in
lemma step3 {n : ℕ} (A B : ℝ) (a4 b2 a3 b1 : Fin n) :
    ∑ a2, ∑ b3, ∑ b4, F2 A B n a4 b4 a2 b1 b2 b3 * W A B a2 a3 b3 b4 = F3 A B n a4 b2 a3 b1 := by
  have hN : (∑ _x : Fin n, (1 : ℝ)) = n := by simp
  simp (maxSteps := 10000000) only [W, F2, F3, add_mul, mul_add, Finset.sum_add_distrib]
  simp (maxSteps := 10000000) only [dl, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_irrel, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp (maxSteps := 10000000) only [← dl_mul, dl_comm]
  ring

set_option maxHeartbeats 4000000 in
lemma step4 {n : ℕ} (A B : ℝ) :
    ∑ a3 : Fin n, ∑ a4, ∑ b1, ∑ b2, F3 A B n a4 b2 a3 b1 * W A B a3 a4 b1 b2 = 1*A^0*B^5*(n:ℝ)^2 + 10*A^1*B^4*(n:ℝ)^1 + 20*A^2*B^3*(n:ℝ)^1 + 20*A^2*B^3*(n:ℝ)^2 + 40*A^3*B^2*(n:ℝ)^1 + 30*A^3*B^2*(n:ℝ)^2 + 10*A^3*B^2*(n:ℝ)^3 + 40*A^4*B^1*(n:ℝ)^1 + 35*A^4*B^1*(n:ℝ)^2 + 5*A^4*B^1*(n:ℝ)^3 + 22*A^5*B^0*(n:ℝ)^1 + 10*A^5*B^0*(n:ℝ)^2 := by
  have hN : (∑ _x : Fin n, (1 : ℝ)) = n := by simp
  simp (maxSteps := 10000000) only [W, F3, add_mul, mul_add, Finset.sum_add_distrib]
  simp (maxSteps := 10000000) only [dl, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_irrel, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring


/-- the traceless rank one matrix of a unit vector -/
noncomputable def Aop {n : ℕ} (x : Sph n) (a b : Fin n) : ℝ := co a x * co b x - dl a b / n

lemma Aop_cont {n : ℕ} (a b : Fin n) : Continuous (fun x : Sph n => Aop x a b) :=
  ((co_cont a).mul (co_cont b)).sub continuous_const

lemma Aop_m0 {n : ℕ} (hn : 1 ≤ n) (a b : Fin n) : ∫ x, Aop x a b ∂(unif n) = 0 := by
  have := unif_prob hn
  unfold Aop
  have c1 := co_cont a; have c2 := co_cont b
  rw [integral_sub, m2 hn]
  · simp
  all_goals exact int_of_cont hn (by fun_prop)

lemma Aop_m1 {n : ℕ} (hn : 1 ≤ n) (a b i : Fin n) : ∫ x, Aop x a b * co i x ∂(unif n) = 0 := by
  have := unif_prob hn
  have e : ∀ x : Sph n, Aop x a b * co i x = co a x * co b x * co i x - dl a b / n * co i x := by
    intro x; unfold Aop; ring
  simp only [e]
  have c1 := co_cont a; have c2 := co_cont b; have c3 := co_cont i
  rw [integral_sub, m3 hn, integral_const_mul, m1]
  · simp
  all_goals exact int_of_cont hn (by fun_prop)

lemma Aop_m2 {n : ℕ} (hn : 1 ≤ n) (a b c e : Fin n) :
    ∫ x, Aop x a b * Aop x c e ∂(unif n) = W (1 / (n * (n + 2))) (-2 / (n ^ 2 * (n + 2))) a b c e := by
  have := unif_prob hn
  have h : ∀ x : Sph n, Aop x a b * Aop x c e = co a x * co b x * (co c x * co e x)
      - dl c e / n * (co a x * co b x) - dl a b / n * (co c x * co e x) + dl a b / n * (dl c e / n) := by
    intro x; unfold Aop; ring
  simp only [h]
  have c1 := co_cont a; have c2 := co_cont b; have c3 := co_cont c; have c4 := co_cont e
  rw [integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul, m4 hn, m2 hn, m2 hn,
    integral_const]
  · have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    simp only [W, probReal_univ, one_smul]
    field_simp
    ring
  all_goals exact int_of_cont hn (by fun_prop)

/-- contraction along a labelled 2-regular graph -/
noncomputable def Pg {n : ℕ} (h : Fin 5 → Fin 5 × Fin 5) (d : Fin 5 → Sph n) : ℝ :=
  ∑ a : Fin 5 → Fin n, ∏ v, Aop (d v) (a (h v).1) (a (h v).2)

lemma Pg_cont {n : ℕ} (h : Fin 5 → Fin 5 × Fin 5) : Continuous (Pg h : (Fin 5 → Sph n) → ℝ) := by
  unfold Pg
  exact continuous_finsetSum _ fun a _ => continuous_finsetProd _ fun v _ =>
    (Aop_cont _ _).comp (continuous_apply v)

lemma int_pi {n : ℕ} (hn : 1 ≤ n) {f : (Fin 5 → Sph n) → ℝ} (hf : Continuous f) :
    Integrable f (Measure.pi fun _ : Fin 5 => unif n) := by
  have := unif_prob hn
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma expect_prod {n : ℕ} (hn : 1 ≤ n) (f : Fin 5 → Sph n → ℝ) :
    expect n (fun d : Fin 5 → Sph n => ∏ v, f v (d v)) = ∏ v, ∫ x, f v x ∂(unif n) := by
  have := unif_prob hn
  exact integral_fintype_prod_eq_prod (𝕜 := ℝ) f

lemma expect_add {n : ℕ} (hn : 1 ≤ n) {f g : (Fin 5 → Sph n) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    expect n (fun d => f d + g d) = expect n f + expect n g := integral_add (int_pi hn hf) (int_pi hn hg)

lemma expect_smul {n : ℕ} (c : ℝ) (f : (Fin 5 → Sph n) → ℝ) :
    expect n (fun d => c * f d) = c * expect n f := integral_const_mul _ _

lemma expect_sum {n : ℕ} (hn : 1 ≤ n) {ι : Type} (s : Finset ι) (f : ι → (Fin 5 → Sph n) → ℝ)
    (hf : ∀ i, Continuous (f i)) : expect n (fun d => ∑ i ∈ s, f i d) = ∑ i ∈ s, expect n (f i) :=
  integral_finsetSum _ fun i _ => int_pi hn (hf i)

lemma edgeVar_mk {n : ℕ} (d : Fin 5 → Sph n) (u v : Fin 5) :
    edgeVar d s(u, v) = ∑ i, co i (d u) * co i (d v) := by
  simp only [edgeVar, Sym2.lift_mk, co, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- products of coordinates with `m` factors in all -/
def T (n m : ℕ) : Set ((Fin 5 → Sph n) → ℝ) :=
  {f | ∃ l : Fin 5 → List (Fin n), ∑ v, (l v).length = m ∧
    f = fun d => ∏ v, ((l v).map (fun i => co i (d v))).prod}

/-- the monomial of a multiset of pairs -/
noncomputable def mn (n : ℕ) (s : Multiset (Sym2 (Fin 5))) (d : Fin 5 → Sph n) : ℝ := (s.map (edgeVar d)).prod

lemma mn_mem {n : ℕ} (s : Multiset (Sym2 (Fin 5))) : mn n s ∈ Submodule.span ℝ (T n (2 * s.card)) := by
  induction s using Multiset.induction_on with
  | empty => exact Submodule.subset_span ⟨fun _ => [], by simp, by funext d; simp [mn]⟩
  | cons e s ih =>
    induction e with
    | _ u w =>
    have key : ∀ i : Fin n, ∀ f ∈ Submodule.span ℝ (T n (2 * s.card)),
        (fun d : Fin 5 → Sph n => co i (d u) * co i (d w) * f d) ∈ Submodule.span ℝ (T n (2 * (s.card + 1))) := by
      intro i f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨l, hl, rfl⟩ := hf
        refine Submodule.subset_span ⟨fun v => (if v = u then [i] else []) ++ ((if v = w then [i] else []) ++ l v),
          ?_, ?_⟩
        · simp only [List.length_append, Finset.sum_add_distrib, hl, apply_ite List.length]
          simp; ring
        · funext d
          simp only [List.map_append, List.prod_append, Finset.prod_mul_distrib]
          have q : ∀ z : Fin 5, ∏ v, ((if v = z then [i] else []).map (fun i => co i (d v))).prod = co i (d z) := by
            intro z
            rw [Finset.prod_eq_single z] <;> simp +contextual
          simp only [q]; ring
      | zero =>
        have h0 : (fun d : Fin 5 → Sph n => co i (d u) * co i (d w) * (0 : (Fin 5 → Sph n) → ℝ) d) = 0 := by
          funext d; simp
        rw [h0]; exact Submodule.zero_mem _
      | add f g _ _ h1 h2 =>
        have := Submodule.add_mem _ h1 h2
        convert this using 1; funext d; simp; ring
      | smul c f _ h1 =>
        have := Submodule.smul_mem _ c h1
        convert this using 1; funext d; simp; ring
    have e1 : mn n (s(u, w) ::ₘ s) = ∑ i, fun d : Fin 5 → Sph n => co i (d u) * co i (d w) * mn n s d := by
      funext d
      simp only [mn, Multiset.map_cons, Multiset.prod_cons, edgeVar_mk, Finset.sum_apply, Finset.sum_mul]
    rw [e1, Multiset.card_cons]
    exact Submodule.sum_mem _ fun i _ => key i _ ih

lemma orth {n : ℕ} (hn : 1 ≤ n) (h : Fin 5 → Fin 5 × Fin 5) (s : Multiset (Sym2 (Fin 5))) (hs : s.card < 5) :
    Continuous (mn n s) ∧ expect n (fun d => Pg h d * mn n s d) = 0 := by
  have H := mn_mem (n := n) s
  generalize mn n s = f at H ⊢
  induction H using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, hl, rfl⟩ := hf
    have hc : ∀ v, Continuous (fun x : Sph n => ((l v).map (fun i => co i x)).prod) := fun v =>
      continuous_list_prod _ fun i _ => co_cont i
    refine ⟨continuous_finsetProd _ fun v _ => (hc v).comp (continuous_apply v), ?_⟩
    have e : ∀ d : Fin 5 → Sph n, Pg h d * ∏ v, ((l v).map (fun i => co i (d v))).prod
        = ∑ a : Fin 5 → Fin n, ∏ v, (Aop (d v) (a (h v).1) (a (h v).2) * ((l v).map (fun i => co i (d v))).prod) := by
      intro d; simp only [Pg, Finset.sum_mul, Finset.prod_mul_distrib]
    simp only [e]
    rw [expect_sum hn _ (fun (a : Fin 5 → Fin n) d => ∏ v, (Aop (d v) (a (h v).1) (a (h v).2) * ((l v).map (fun i => co i (d v))).prod))
      (fun a => continuous_finsetProd _ fun v _ => ((Aop_cont _ _).mul (hc v)).comp (continuous_apply v))]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [expect_prod hn (fun v x => Aop x (a (h v).1) (a (h v).2) * ((l v).map (fun i => co i x)).prod)]
    have hv : ∃ v, (l v).length ≤ 1 := by
      by_contra hcon
      push Not at hcon
      have : ∑ v : Fin 5, 2 ≤ ∑ v, (l v).length := Finset.sum_le_sum fun v _ => hcon v
      simp at this
      omega
    obtain ⟨v, hv⟩ := hv
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    rcases hlv : l v with _ | ⟨i, t⟩
    · simpa using Aop_m0 hn _ _
    · rw [hlv] at hv
      have : t = [] := by
        rw [← List.length_eq_zero_iff]; simp at hv; simpa using hv
      subst this
      simpa using Aop_m1 hn _ _ i
  | zero => exact ⟨continuous_const, by simp [expect]⟩
  | add f g _ _ h1 h2 =>
    refine ⟨h1.1.add h2.1, ?_⟩
    simp only [Pi.add_apply, mul_add]
    rw [expect_add hn (f := fun d => Pg h d * f d) (g := fun d => Pg h d * g d) ((Pg_cont h).mul h1.1)
      ((Pg_cont h).mul h2.1), h1.2, h2.2, add_zero]
  | smul c f _ h1 =>
    refine ⟨h1.1.const_smul c, ?_⟩
    have : ∀ d : Fin 5 → Sph n, Pg h d * (c • f) d = c * (Pg h d * f d) := by intro d; simp; ring
    simp only [this]
    rw [expect_smul c (fun d => Pg h d * f d), h1.2, mul_zero]

/-- the matrix `x x^T - I/n` -/
noncomputable def Mx {n : ℕ} (x : Sph n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => Aop x a b

/-- the trace of a product of five such matrices -/
noncomputable def tr5 {n : ℕ} (x0 x1 x2 x3 x4 : Sph n) : ℝ :=
  Matrix.trace (Mx x0 * Mx x1 * Mx x2 * Mx x3 * Mx x4)

/-- coordinate form of the inner product -/
noncomputable def ip {n : ℕ} (x y : Sph n) : ℝ := ∑ i, co i x * co i y

lemma edgeVar_ip {n : ℕ} (d : Fin 5 → Sph n) (u v : Fin 5) : edgeVar d s(u, v) = ip (d u) (d v) := edgeVar_mk d u v

lemma ip_comm {n : ℕ} (x y : Sph n) : ip x y = ip y x := by simp only [ip, mul_comm]

lemma Mx_eq {n : ℕ} (x : Sph n) :
    Mx x = Matrix.vecMulVec (fun i => co i x) (fun i => co i x) - (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext a b
  simp only [Mx, Aop, Matrix.vecMulVec_apply, Matrix.one_apply, dl, Matrix.of_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

lemma dot_eq {n : ℕ} (x y : Sph n) : (fun i => co i x) ⬝ᵥ (fun i => co i y) = ip x y := rfl

lemma tr5_eq {n : ℕ} (hn : 1 ≤ n) (x0 x1 x2 x3 x4 : Sph n) : tr5 x0 x1 x2 x3 x4 =
    ip x0 x1 * ip x1 x2 * ip x2 x3 * ip x3 x4 * ip x4 x0
    - (1 / (n : ℝ)) * (ip x1 x2 * ip x2 x3 * ip x3 x4 * ip x4 x1 + ip x0 x2 * ip x2 x3 * ip x3 x4 * ip x4 x0
      + ip x0 x1 * ip x1 x3 * ip x3 x4 * ip x4 x0 + ip x0 x1 * ip x1 x2 * ip x2 x4 * ip x4 x0
      + ip x0 x1 * ip x1 x2 * ip x2 x3 * ip x3 x0)
    + (1 / (n : ℝ)) ^ 2 * (ip x0 x1 * ip x1 x2 * ip x2 x0 + ip x0 x1 * ip x1 x3 * ip x3 x0
      + ip x0 x1 * ip x1 x4 * ip x4 x0 + ip x0 x2 * ip x2 x3 * ip x3 x0 + ip x0 x2 * ip x2 x4 * ip x4 x0
      + ip x0 x3 * ip x3 x4 * ip x4 x0 + ip x1 x2 * ip x2 x3 * ip x3 x1 + ip x1 x2 * ip x2 x4 * ip x4 x1
      + ip x1 x3 * ip x3 x4 * ip x4 x1 + ip x2 x3 * ip x3 x4 * ip x4 x2)
    - (1 / (n : ℝ)) ^ 3 * (ip x0 x1 ^ 2 + ip x0 x2 ^ 2 + ip x0 x3 ^ 2 + ip x0 x4 ^ 2 + ip x1 x2 ^ 2 + ip x1 x3 ^ 2
      + ip x1 x4 ^ 2 + ip x2 x3 ^ 2 + ip x2 x4 ^ 2 + ip x3 x4 ^ 2)
    + 4 * (1 / (n : ℝ)) ^ 4 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h1 : ∀ x : Sph n, ip x x = 1 := sum_sq
  have hN : (1 / (n : ℝ)) * n = 1 := by field_simp
  set t := 1 / (n : ℝ) with ht
  have e : tr5 x0 x1 x2 x3 x4 = Matrix.trace (Mx x0 * Mx x1 * Mx x2 * Mx x3 * Mx x4) := rfl
  rw [e]
  simp only [Mx_eq, ← ht, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.one_mul, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_vecMulVec,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, dot_eq, h1]
  simp only [ip_comm]
  linear_combination (-t ^ 4) * hN

lemma monic_G {n : ℕ} (hn : 1 ≤ n) : (fun d => tr5 (d 0) (d 1) (d 2) (d 3) (d 4)) - mono n pentagon ∈
    Submodule.span ℝ {f | ∃ K : Multigraph (Fin 5), K.edges.card < 5 ∧ f = mono n K} := by
  have hm : ∀ s : Multiset (Sym2 (Fin 5)), s.card < 5 → (∀ e ∈ s, ¬ e.IsDiag) →
      mn n s ∈ Submodule.span ℝ {f | ∃ K : Multigraph (Fin 5), K.edges.card < 5 ∧ f = mono n K} :=
    fun s h1 h2 => Submodule.subset_span ⟨⟨s, h2⟩, h1, rfl⟩
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have e : (fun d => tr5 (d 0) (d 1) (d 2) (d 3) (d 4)) - mono n pentagon =
      (-1/(n:ℝ))^1 • mn n {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} +
      (-1/(n:ℝ))^1 • mn n {s(0, 1), s(1, 2), s(2, 4), s(4, 0)} +
      (-1/(n:ℝ))^1 • mn n {s(0, 1), s(1, 3), s(3, 4), s(4, 0)} +
      (-1/(n:ℝ))^1 • mn n {s(0, 2), s(2, 3), s(3, 4), s(4, 0)} +
      (-1/(n:ℝ))^1 • mn n {s(1, 2), s(2, 3), s(3, 4), s(4, 1)} +
      (-1/(n:ℝ))^2 • mn n {s(0, 1), s(1, 2), s(2, 0)} +
      (-1/(n:ℝ))^2 • mn n {s(0, 1), s(1, 3), s(3, 0)} +
      (-1/(n:ℝ))^2 • mn n {s(0, 1), s(1, 4), s(4, 0)} +
      (-1/(n:ℝ))^2 • mn n {s(0, 2), s(2, 3), s(3, 0)} +
      (-1/(n:ℝ))^2 • mn n {s(0, 2), s(2, 4), s(4, 0)} +
      (-1/(n:ℝ))^2 • mn n {s(0, 3), s(3, 4), s(4, 0)} +
      (-1/(n:ℝ))^2 • mn n {s(1, 2), s(2, 3), s(3, 1)} +
      (-1/(n:ℝ))^2 • mn n {s(1, 2), s(2, 4), s(4, 1)} +
      (-1/(n:ℝ))^2 • mn n {s(1, 3), s(3, 4), s(4, 1)} +
      (-1/(n:ℝ))^2 • mn n {s(2, 3), s(3, 4), s(4, 2)} +
      (-1/(n:ℝ))^3 • mn n {s(0, 1), s(1, 0)} +
      (-1/(n:ℝ))^3 • mn n {s(0, 2), s(2, 0)} +
      (-1/(n:ℝ))^3 • mn n {s(0, 3), s(3, 0)} +
      (-1/(n:ℝ))^3 • mn n {s(0, 4), s(4, 0)} +
      (-1/(n:ℝ))^3 • mn n {s(1, 2), s(2, 1)} +
      (-1/(n:ℝ))^3 • mn n {s(1, 3), s(3, 1)} +
      (-1/(n:ℝ))^3 • mn n {s(1, 4), s(4, 1)} +
      (-1/(n:ℝ))^3 • mn n {s(2, 3), s(3, 2)} +
      (-1/(n:ℝ))^3 • mn n {s(2, 4), s(4, 2)} +
      (-1/(n:ℝ))^3 • mn n {s(3, 4), s(4, 3)} +
      (4/(n:ℝ)^4) • mn n 0 := by
    funext d
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mn, mono, pentagon, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton, Multiset.map_zero,
      Multiset.prod_zero, edgeVar_ip, tr5_eq hn]
    simp only [ip_comm]
    field_simp
    ring
  rw [e]
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  exact Submodule.smul_mem _ _ (hm _ (by decide) (by decide))

lemma monic_H {n : ℕ} (hn : 1 ≤ n) : (fun d => tr5 (d 0) (d 2) (d 4) (d 1) (d 3)) - mono n pentagram ∈
    Submodule.span ℝ {f | ∃ K : Multigraph (Fin 5), K.edges.card < 5 ∧ f = mono n K} := by
  have hm : ∀ s : Multiset (Sym2 (Fin 5)), s.card < 5 → (∀ e ∈ s, ¬ e.IsDiag) →
      mn n s ∈ Submodule.span ℝ {f | ∃ K : Multigraph (Fin 5), K.edges.card < 5 ∧ f = mono n K} :=
    fun s h1 h2 => Submodule.subset_span ⟨⟨s, h2⟩, h1, rfl⟩
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have e : (fun d => tr5 (d 0) (d 2) (d 4) (d 1) (d 3)) - mono n pentagram =
      (-1/(n:ℝ))^1 • mn n {s(0, 2), s(2, 4), s(4, 1), s(1, 0)} +
      (-1/(n:ℝ))^1 • mn n {s(0, 2), s(2, 4), s(4, 3), s(3, 0)} +
      (-1/(n:ℝ))^1 • mn n {s(0, 2), s(2, 1), s(1, 3), s(3, 0)} +
      (-1/(n:ℝ))^1 • mn n {s(0, 4), s(4, 1), s(1, 3), s(3, 0)} +
      (-1/(n:ℝ))^1 • mn n {s(2, 4), s(4, 1), s(1, 3), s(3, 2)} +
      (-1/(n:ℝ))^2 • mn n {s(0, 2), s(2, 4), s(4, 0)} +
      (-1/(n:ℝ))^2 • mn n {s(0, 2), s(2, 1), s(1, 0)} +
      (-1/(n:ℝ))^2 • mn n {s(0, 2), s(2, 3), s(3, 0)} +
      (-1/(n:ℝ))^2 • mn n {s(0, 4), s(4, 1), s(1, 0)} +
      (-1/(n:ℝ))^2 • mn n {s(0, 4), s(4, 3), s(3, 0)} +
      (-1/(n:ℝ))^2 • mn n {s(0, 1), s(1, 3), s(3, 0)} +
      (-1/(n:ℝ))^2 • mn n {s(2, 4), s(4, 1), s(1, 2)} +
      (-1/(n:ℝ))^2 • mn n {s(2, 4), s(4, 3), s(3, 2)} +
      (-1/(n:ℝ))^2 • mn n {s(2, 1), s(1, 3), s(3, 2)} +
      (-1/(n:ℝ))^2 • mn n {s(4, 1), s(1, 3), s(3, 4)} +
      (-1/(n:ℝ))^3 • mn n {s(0, 2), s(2, 0)} +
      (-1/(n:ℝ))^3 • mn n {s(0, 4), s(4, 0)} +
      (-1/(n:ℝ))^3 • mn n {s(0, 1), s(1, 0)} +
      (-1/(n:ℝ))^3 • mn n {s(0, 3), s(3, 0)} +
      (-1/(n:ℝ))^3 • mn n {s(2, 4), s(4, 2)} +
      (-1/(n:ℝ))^3 • mn n {s(2, 1), s(1, 2)} +
      (-1/(n:ℝ))^3 • mn n {s(2, 3), s(3, 2)} +
      (-1/(n:ℝ))^3 • mn n {s(4, 1), s(1, 4)} +
      (-1/(n:ℝ))^3 • mn n {s(4, 3), s(3, 4)} +
      (-1/(n:ℝ))^3 • mn n {s(1, 3), s(3, 1)} +
      (4/(n:ℝ)^4) • mn n 0 := by
    funext d
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mn, mono, pentagram, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton, Multiset.map_zero,
      Multiset.prod_zero, edgeVar_ip, tr5_eq hn]
    simp only [ip_comm]
    field_simp
    ring
  rw [e]
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hm _ (by decide) (by decide)))
  exact Submodule.smul_mem _ _ (hm _ (by decide) (by decide))

/-- edge labels at the vertices of the pentagon -/
def hG : Fin 5 → Fin 5 × Fin 5 := ![(4, 0), (0, 1), (1, 2), (2, 3), (3, 4)]
/-- edge labels at the vertices of the pentagram -/
def hH : Fin 5 → Fin 5 × Fin 5 := ![(4, 0), (2, 3), (0, 1), (3, 4), (1, 2)]

lemma sum5 {α : Type} [Fintype α] (f : (Fin 5 → α) → ℝ) :
    ∑ a, f a = ∑ a4, ∑ a3, ∑ a2, ∑ a1, ∑ a0, f ![a0, a1, a2, a3, a4] := by
  have h : ∑ x : (((α × α) × α) × α) × α, f ![x.2, x.1.2, x.1.1.2, x.1.1.1.2, x.1.1.1.1] =
      ∑ a4, ∑ a3, ∑ a2, ∑ a1, ∑ a0, f ![a0, a1, a2, a3, a4] := by simp only [Fintype.sum_prod_type]
  rw [← h]
  refine Fintype.sum_equiv ⟨fun a => ((((a 4, a 3), a 2), a 1), a 0),
    fun x => ![x.2, x.1.2, x.1.1.2, x.1.1.1.2, x.1.1.1.1], ?_, ?_⟩ _ _ ?_
  · intro a; funext i; fin_cases i <;> rfl
  · intro x; rfl
  · intro a; congr 1; funext i; fin_cases i <;> rfl

lemma PgG {n : ℕ} (d : Fin 5 → Sph n) : Pg hG d = tr5 (d 0) (d 1) (d 2) (d 3) (d 4) := by
  simp only [Pg, sum5, tr5, Matrix.trace, Matrix.diag, Matrix.mul_apply, Mx, Matrix.of_apply, Finset.sum_mul]
  simp [Fin.prod_univ_five, hG]

lemma PgH {n : ℕ} (d : Fin 5 → Sph n) : Pg hH d = tr5 (d 0) (d 2) (d 4) (d 1) (d 3) := by
  simp only [Pg, sum5, tr5, Matrix.trace, Matrix.diag, Matrix.mul_apply, Mx, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a4 _ => Finset.sum_congr rfl fun a3 _ => Finset.sum_congr rfl fun a2 _ =>
    Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a0 _ => ?_
  simp [Fin.prod_univ_five, hH]; ring

lemma sum10 {α : Type} [Fintype α] (f : (Fin 5 → α) → (Fin 5 → α) → ℝ) :
    ∑ a, ∑ b, f a b = ∑ a3, ∑ a4, ∑ b1, ∑ b2, ∑ a2, ∑ b3, ∑ b4, ∑ a1, ∑ b0, ∑ a0,
      f ![a0, a1, a2, a3, a4] ![b0, b1, b2, b3, b4] := by
  have h : ∑ x : ((((((((α × α) × α) × α) × α) × α) × α) × α) × α) × α,
      f ![x.2, x.1.1.2, x.1.1.1.1.1.2, x.1.1.1.1.1.1.1.1.1, x.1.1.1.1.1.1.1.1.2]
        ![x.1.2, x.1.1.1.1.1.1.1.2, x.1.1.1.1.1.1.2, x.1.1.1.1.2, x.1.1.1.2] =
      ∑ a3, ∑ a4, ∑ b1, ∑ b2, ∑ a2, ∑ b3, ∑ b4, ∑ a1, ∑ b0, ∑ a0,
        f ![a0, a1, a2, a3, a4] ![b0, b1, b2, b3, b4] := by simp only [Fintype.sum_prod_type]
  have h' : ∑ a, ∑ b, f a b = ∑ x : (Fin 5 → α) × (Fin 5 → α), f x.1 x.2 := by simp only [Fintype.sum_prod_type]
  rw [← h, h']
  refine Fintype.sum_equiv ⟨fun c => (((((((((c.1 3, c.1 4), c.2 1), c.2 2), c.1 2), c.2 3), c.2 4), c.1 1), c.2 0), c.1 0),
    fun x => (![x.2, x.1.1.2, x.1.1.1.1.1.2, x.1.1.1.1.1.1.1.1.1, x.1.1.1.1.1.1.1.1.2],
      ![x.1.2, x.1.1.1.1.1.1.1.2, x.1.1.1.1.1.1.2, x.1.1.1.1.2, x.1.1.1.2]), ?_, ?_⟩ _ _ ?_
  · rintro ⟨a, b⟩; ext i <;> fin_cases i <;> rfl
  · intro x; rfl
  · rintro ⟨a, b⟩; congr 1 <;> funext i <;> fin_cases i <;> rfl

lemma value {n : ℕ} (hn : 1 ≤ n) : expect n (fun d => Pg hG d * Pg hH d) =
    -8 * ((n : ℝ) - 1) * (n - 2) * (n - 4) / ((n : ℝ) ^ 8 * (n + 2) ^ 4) := by
  have e : ∀ d : Fin 5 → Sph n, Pg hG d * Pg hH d = ∑ a : Fin 5 → Fin n, ∑ b : Fin 5 → Fin n,
      ∏ v, (Aop (d v) (a (hG v).1) (a (hG v).2) * Aop (d v) (b (hH v).1) (b (hH v).2)) := by
    intro d; simp only [Pg, Finset.sum_mul_sum, Finset.prod_mul_distrib]
  simp only [e]
  have hc : ∀ a b : Fin 5 → Fin n, Continuous (fun d : Fin 5 → Sph n =>
      ∏ v, (Aop (d v) (a (hG v).1) (a (hG v).2) * Aop (d v) (b (hH v).1) (b (hH v).2))) := fun a b =>
    continuous_finsetProd _ fun v _ => ((Aop_cont _ _).mul (Aop_cont _ _)).comp (continuous_apply v)
  rw [expect_sum hn _ (fun (a : Fin 5 → Fin n) d => ∑ b : Fin 5 → Fin n,
      ∏ v, (Aop (d v) (a (hG v).1) (a (hG v).2) * Aop (d v) (b (hH v).1) (b (hH v).2)))
      (fun a => continuous_finsetSum _ fun b _ => hc a b)]
  have e2 : ∀ a : Fin 5 → Fin n, expect n (fun d => ∑ b : Fin 5 → Fin n,
      ∏ v, (Aop (d v) (a (hG v).1) (a (hG v).2) * Aop (d v) (b (hH v).1) (b (hH v).2)))
      = ∑ b : Fin 5 → Fin n, ∏ v, W (1 / (n * (n + 2))) (-2 / (n ^ 2 * (n + 2)))
          (a (hG v).1) (a (hG v).2) (b (hH v).1) (b (hH v).2) := by
    intro a
    rw [expect_sum hn _ _ (hc a)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [expect_prod hn (fun v x => Aop x (a (hG v).1) (a (hG v).2) * Aop x (b (hH v).1) (b (hH v).2))]
    simp only [Aop_m2 hn]
  simp only [e2]
  rw [sum10]
  generalize hA : (1 / ((n:ℝ) * (n + 2))) = A
  generalize hB : (-2 / ((n:ℝ) ^ 2 * (n + 2))) = B
  have e3 := step4 (n := n) A B
  simp only [← step3, ← step2, ← step1, Finset.sum_mul] at e3
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  refine Eq.trans ?_ (e3.trans ?_)
  · refine Finset.sum_congr rfl fun a3 _ => Finset.sum_congr rfl fun a4 _ => Finset.sum_congr rfl fun b1 _ =>
      Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b3 _ =>
      Finset.sum_congr rfl fun b4 _ => Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b0 _ =>
      Finset.sum_congr rfl fun a0 _ => ?_
    simp [Fin.prod_univ_five, hG, hH]
  · rw [← hA, ← hB]; field_simp; ring

/-- the span of the monomials with fewer than five edges -/
noncomputable def low (n : ℕ) : Submodule ℝ ((Fin 5 → Sph n) → ℝ) :=
  Submodule.span ℝ {f | ∃ K : Multigraph (Fin 5), K.edges.card < 5 ∧ f = mono n K}

lemma low_cont {n : ℕ} (hn : 1 ≤ n) {f : (Fin 5 → Sph n) → ℝ} (hf : f ∈ low n) : Continuous f := by
  unfold low at hf
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨K, hK, rfl⟩ := hf; exact (orth hn hG K.edges hK).1
  | zero => exact continuous_const
  | add f g _ _ h1 h2 => exact h1.add h2
  | smul c f _ h1 => exact h1.const_smul c

lemma orth_low {n : ℕ} (hn : 1 ≤ n) {p f : (Fin 5 → Sph n) → ℝ} (hp : Continuous p)
    (h : ∀ K : Multigraph (Fin 5), K.edges.card < 5 → expect n (fun d => p d * mono n K d) = 0)
    (hf : f ∈ low n) : expect n (fun d => p d * f d) = 0 := by
  have hf' := hf
  unfold low at hf
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨K, hK, rfl⟩ := hf; exact h K hK
  | zero => simp [expect]
  | add f g h3 h4 h1 h2 =>
    simp only [Pi.add_apply, mul_add]
    rw [expect_add hn (f := fun d => p d * f d) (g := fun d => p d * g d) (hp.mul (low_cont hn h3))
      (hp.mul (low_cont hn h4)), h1 h3, h2 h4, add_zero]
  | smul c f h3 h1 =>
    have : ∀ d : Fin 5 → Sph n, p d * (c • f) d = c * (p d * f d) := by intro d; simp; ring
    simp only [this]
    rw [expect_smul c (fun d => p d * f d), h1 h3, mul_zero]

lemma basisG {n : ℕ} (hn : 1 ≤ n) : IsBasisPoly n pentagon (Pg hG) := by
  refine ⟨?_, fun K hK => (orth hn hG K.edges hK).2⟩
  have : (Pg hG : (Fin 5 → Sph n) → ℝ) = fun d => tr5 (d 0) (d 1) (d 2) (d 3) (d 4) := funext PgG
  rw [this]; exact monic_G hn

lemma basisH {n : ℕ} (hn : 1 ≤ n) : IsBasisPoly n pentagram (Pg hH) := by
  refine ⟨?_, fun K hK => (orth hn hH K.edges hK).2⟩
  have : (Pg hH : (Fin 5 → Sph n) → ℝ) = fun d => tr5 (d 0) (d 2) (d 4) (d 1) (d 3) := funext PgH
  rw [this]; exact monic_H hn

lemma diff_low {n : ℕ} {G : Multigraph (Fin 5)} (hG5 : G.edges.card = 5) {p q : (Fin 5 → Sph n) → ℝ}
    (hp : IsBasisPoly n G p) (hq : IsBasisPoly n G q) : p - q ∈ low n := by
  have h := Submodule.sub_mem _ hp.1 hq.1
  rw [hG5] at h
  have e : p - q = (p - mono n G) - (q - mono n G) := by abel
  rw [e]; exact h

lemma transfer {n : ℕ} (hn : 1 ≤ n) {p q : (Fin 5 → Sph n) → ℝ} (hp : IsBasisPoly n pentagon p)
    (hq : IsBasisPoly n pentagram q) :
    expect n (fun d => p d * q d) = expect n (fun d => Pg hG d * Pg hH d) := by
  have d1 := diff_low rfl hp (basisG hn)
  have d2 := diff_low rfl hq (basisH hn)
  have cG := Pg_cont (n := n) hG
  have cH := Pg_cont (n := n) hH
  have c1 := low_cont hn d1
  have c2 := low_cont hn d2
  have cq : Continuous q := by
    have : q = (q - Pg hH) + Pg hH := by abel
    rw [this]; exact c2.add cH
  have o1 := orth_low hn cq hq.2 d1
  have o2 := orth_low hn cG (basisG hn).2 d2
  have e : ∀ d : Fin 5 → Sph n, p d * q d = 
      Pg hG d * Pg hH d + Pg hG d * (q - Pg hH : (Fin 5 → Sph n) → ℝ) d +
        q d * (p - Pg hG : (Fin 5 → Sph n) → ℝ) d := by
    intro d; simp only [Pi.sub_apply]; ring
  simp only [e]
  rw [expect_add hn (f := fun d => Pg hG d * Pg hH d + Pg hG d * (q - Pg hH : (Fin 5 → Sph n) → ℝ) d)
      (g := fun d => q d * (p - Pg hG : (Fin 5 → Sph n) → ℝ) d) ((cG.mul cH).add (cG.mul c2)) (cq.mul c1),
    expect_add hn (f := fun d => Pg hG d * Pg hH d)
      (g := fun d => Pg hG d * (q - Pg hH : (Fin 5 → Sph n) → ℝ) d) (cG.mul cH) (cG.mul c2), o1, o2, add_zero, add_zero]

end JP

open JP in
theorem OMA.solution : type_of% @OMA.S_arxiv_2107_00216_c2.main := by
  refine ⟨by decide, fun n hn => ⟨⟨_, basisG hn⟩, ⟨_, basisH hn⟩, fun p q hp hq => ?_⟩⟩
  have h := (transfer hn hp hq).trans (value hn)
  refine ⟨h, fun h5 => ?_⟩
  rw [h]
  have h5' : (5 : ℝ) ≤ n := by exact_mod_cast h5
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have a1 : 0 < ((n : ℝ) - 1) * (n - 2) * (n - 4) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith
