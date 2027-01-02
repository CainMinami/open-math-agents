import OMAStatements.S_arxiv_2108_11612_c2
import Mathlib

/-!
Proof of arxiv-2108.11612-c2. Source of the argument: self-written. The fact itself (q = 1, k at least 3) was
announced by Wang, https://arxiv.org/abs/2608.24702 , since merged into Wang, Yu, Zhang, Zhang and Zhao,
https://arxiv.org/abs/2602.04136 ; the question is from Addona, Muratori and Rossi, https://arxiv.org/abs/2108.11612 .

Sketch. Everything happens on `ℝ^n` with the standard Gaussian measure `γ`, with constants independent of `n` and `V`.
1. `L^1` Poincare inequality `∫ ‖f - ∫ f‖ ≤ (π/2) ∫ ‖∇f‖`, from the rotation invariance of `γ × γ`.
2. For every `f` there is a polynomial `P` of degree less than `k` with `∫ D^j (f - P) = 0` for all `j < k`; iterating 1,
   the `L^1` norms of `f - P` and `∇(f - P)` are at most a constant times that of `D^k f`.
3. For a polynomial `P` of degree less than `k`, `θ ↦ P (cos θ x + sin θ y)` is a trigonometric polynomial, so its
   derivative at `0`, which is `DP(x)[y]`, is a fixed finite combination of its values; integrating over `γ × γ` gives
   `∫ ‖∇P‖ ≤ C_k ∫ ‖P‖`.
4. Hence `∫ ‖∇f‖ ≤ C_k (∫ ‖f‖ + ∫ ‖D^k f‖)`, and an induction on `k` (applied to `∇f`) bounds all the derivatives.
5. The random vector `(W h_1, ..., W h_m)` has law `γ` on `ℝ^m`.
-/

open MeasureTheory ProbabilityTheory
namespace MS

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable abbrev gam (n : ℕ) : Measure (E n) := stdGaussian (E n)

noncomputable abbrev bv {n : ℕ} (i : Fin n) : E n := EuclideanSpace.single i (1 : ℝ)

noncomputable def grad {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (f : E n → V) :
    E n → PiLp 2 (fun _ : Fin n => V) :=
  fun x => WithLp.toLp 2 (fun i => fderiv ℝ f x (bv i))

noncomputable def hs {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (l : ℕ) (f : E n → V)
    (x : E n) : ℝ :=
  Real.sqrt (∑ i : Fin l → Fin n, ‖iteratedFDeriv ℝ l f x (fun a => bv (i a))‖ ^ 2)

noncomputable def c0 : ℝ := ∫ x : ℝ, |x| ∂(gaussianReal 0 1)

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem integrable_pow (n N : ℕ) : Integrable (fun x : E n => (1 + ‖x‖) ^ N) (gam n) := by
  have h : MemLp (fun x : E n => 1 + ‖x‖) (N : ENNReal) (gam n) :=
    (memLp_const (1 : ℝ)).add (IsGaussian.memLp_id (gam n) N (by simp)).norm
  refine (h.integrable_norm_pow').congr (Filter.Eventually.of_forall fun x => ?_)
  have : (0 : ℝ) ≤ 1 + ‖x‖ := by positivity
  simp [abs_of_nonneg this]

theorem integrable_of_bound {F : Type*} [NormedAddCommGroup F] {g : E n → F} (hg : Continuous g)
    {C : ℝ} {N : ℕ} (h : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ N) : Integrable g (gam n) :=
  ((integrable_pow n N).const_mul C).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall h)

theorem integrable_temp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E n → F}
    (hg : g.HasTemperateGrowth) : Integrable g (gam n) := by
  obtain ⟨k, C, h⟩ := hg.2 0
  exact integrable_of_bound hg.1.continuous (fun x => by simpa using h x)

theorem integral_abs_dual (L : E n →L[ℝ] ℝ) : ∫ y, |L y| ∂(gam n) = ‖L‖ * c0 := by
  have h1 : (gam n).map L = gaussianReal 0 (‖L‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  have h2 : (gaussianReal 0 1).map (fun x => ‖L‖ * x) = gaussianReal 0 (‖L‖ ^ 2).toNNReal := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.coe_toNNReal _ (sq_nonneg ‖L‖)]
  calc ∫ y, |L y| ∂(gam n) = ∫ t, |t| ∂((gam n).map L) := by
        rw [integral_map L.continuous.aemeasurable (by fun_prop)]
    _ = ∫ x, |‖L‖ * x| ∂(gaussianReal 0 1) := by
        rw [h1, ← h2, integral_map (by fun_prop) (by fun_prop)]
    _ = ‖L‖ * c0 := by
        simp_rw [abs_mul, abs_norm]
        rw [integral_const_mul, c0]

theorem integral_sq_dual (L : E n →L[ℝ] ℝ) : ∫ y, (L y) ^ 2 ∂(gam n) = ‖L‖ ^ 2 := by
  have h := variance_dual_stdGaussian L
  rw [variance_eq_integral L.continuous.aemeasurable, integral_strongDual_stdGaussian] at h
  simpa using h

theorem c0_pos : 0 < c0 := by
  have h0 : 0 ≤ c0 := integral_nonneg fun x => abs_nonneg x
  refine lt_of_le_of_ne h0 fun h => ?_
  have hi : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    (IsGaussian.integrable_id (μ := gaussianReal 0 1)).abs
  have h1 := (integral_eq_zero_iff_of_nonneg (fun x : ℝ => abs_nonneg x) hi).1 h.symm
  have h2 : (id : ℝ → ℝ) =ᵐ[gaussianReal 0 1] 0 := by
    filter_upwards [h1] with x hx
    simpa using hx
  have h3 : Var[(id : ℝ → ℝ); gaussianReal 0 1] = 0 := by
    rw [variance_congr h2]; exact variance_zero _
  rw [variance_id_gaussianReal] at h3
  simp at h3

/-- coordinates of the range -/
theorem exists_coord (T : E n →L[ℝ] V) : ∃ (d : ℕ) (L : Fin d → (E n →L[ℝ] ℝ)),
    (∀ y, ‖T y‖ ^ 2 = ∑ a, (L a y) ^ 2) ∧ ∑ a, ‖L a‖ ^ 2 = ∑ i, ‖T (bv i)‖ ^ 2 := by
  let U : Submodule ℝ V := LinearMap.range (T : E n →ₗ[ℝ] V)
  have : FiniteDimensional ℝ U := inferInstance
  let b := stdOrthonormalBasis ℝ U
  let L : Fin (Module.finrank ℝ U) → (E n →L[ℝ] ℝ) := fun a => (innerSL ℝ (b a : V)).comp T
  have h1 : ∀ y, ‖T y‖ ^ 2 = ∑ a, (L a y) ^ 2 := by
    intro y
    have h := b.sum_sq_norm_inner_right (⟨T y, LinearMap.mem_range_self _ y⟩ : U)
    have h' : ‖(⟨T y, LinearMap.mem_range_self _ y⟩ : U)‖ = ‖T y‖ := rfl
    rw [h'] at h
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [L]
  refine ⟨_, L, h1, ?_⟩
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(EuclideanSpace.basisFun (Fin n) ℝ).norm_dual (L a)]
  simp

theorem norm_toLp_sq (T : E n →L[ℝ] V) :
    ‖(WithLp.toLp 2 (fun i => T (bv i)) : PiLp 2 (fun _ : Fin n => V))‖ ^ 2 = ∑ i, ‖T (bv i)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]

theorem int_norm_le (T : E n →L[ℝ] V) :
    ∫ y, ‖T y‖ ∂(gam n) ≤ ‖(WithLp.toLp 2 (fun i => T (bv i)) : PiLp 2 (fun _ : Fin n => V))‖ := by
  obtain ⟨d, L, h1, h2⟩ := exists_coord T
  have hm : MemLp (fun y => ‖T y‖) 2 (gam n) :=
    (T.comp_memLp' (IsGaussian.memLp_id (gam n) 2 (by simp))).norm
  have h3 : ∫ y, ‖T y‖ ^ 2 ∂(gam n) = ∑ i, ‖T (bv i)‖ ^ 2 := by
    rw [← h2]
    simp_rw [h1]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun a _ => integral_sq_dual (L a)
    · intro a _
      exact ((L a).comp_memLp' (IsGaussian.memLp_id (gam n) 2 (by simp))).integrable_sq
  have h4 := variance_nonneg (fun y => ‖T y‖) (gam n)
  rw [variance_eq_sub hm] at h4
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_toLp_sq, ← h3]
  simpa using h4

theorem le_int_norm (T : E n →L[ℝ] V) :
    c0 * ‖(WithLp.toLp 2 (fun i => T (bv i)) : PiLp 2 (fun _ : Fin n => V))‖ ≤ ∫ y, ‖T y‖ ∂(gam n) := by
  obtain ⟨d, L, h1, h2⟩ := exists_coord T
  set S := ‖(WithLp.toLp 2 (fun i => T (bv i)) : PiLp 2 (fun _ : Fin n => V))‖ with hS
  have hS2 : S ^ 2 = ∑ a, ‖L a‖ ^ 2 := by rw [hS, norm_toLp_sq, h2]
  have hS0 : 0 ≤ S := norm_nonneg _
  have hiT : Integrable (fun y => ‖T y‖) (gam n) :=
    (T.integrable_comp IsGaussian.integrable_id).norm
  have hiL : ∀ a, Integrable (fun y => |L a y|) (gam n) := fun a =>
    ((L a).integrable_comp IsGaussian.integrable_id).abs
  have key : ∀ y, ∑ a, ‖L a‖ * |L a y| ≤ S * ‖T y‖ := by
    intro y
    refine le_of_sq_le_sq ?_ (by positivity)
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => ‖L a‖) (fun a => |L a y|)
    simp only [sq_abs] at this
    rw [mul_pow, h1, hS2]
    exact this
  have h5 : S * (c0 * S) ≤ S * ∫ y, ‖T y‖ ∂(gam n) := by
    rw [← integral_const_mul]
    calc S * (c0 * S) = c0 * S ^ 2 := by ring
      _ = ∑ a, ‖L a‖ * (‖L a‖ * c0) := by
          rw [hS2, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∫ y, ∑ a, ‖L a‖ * |L a y| ∂(gam n) := by
          rw [integral_finsetSum _ fun a _ => (hiL a).const_mul _]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [integral_const_mul, integral_abs_dual]
      _ ≤ _ := integral_mono (integrable_finsetSum _ fun a _ => (hiL a).const_mul _) (hiT.const_mul S) key
  rcases hS0.eq_or_lt with h | h
  · rw [← h, mul_zero]; exact integral_nonneg fun y => norm_nonneg _
  · exact le_of_mul_le_mul_left h5 h

theorem symm_aux {f : E n → V} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) :
    ∀ (i : Fin k) (x : E n) (v : Fin (k + 1) → E n),
      iteratedFDeriv ℝ (k + 1) f x (v ∘ (Equiv.swap i.castSucc i.succ)) = iteratedFDeriv ℝ (k + 1) f x v := by
  have hd : ∀ m : ℕ, Differentiable ℝ (iteratedFDeriv ℝ m f) := fun m =>
    hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
  induction k with
  | zero => intro i; exact i.elim0
  | succ k ih =>
    intro i x v
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · have e : ∀ w : Fin (k + 1 + 1) → E n, iteratedFDeriv ℝ (k + 1 + 1) f x w =
          (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ k f)) x (w 0) (w 1)) (Fin.tail (Fin.tail w)) := by
        intro w
        rw [iteratedFDeriv_succ_apply_left]
        have h1 : ∀ y (u : Fin (k + 1) → E n), iteratedFDeriv ℝ (k + 1) f y u =
            fderiv ℝ (iteratedFDeriv ℝ k f) y (u 0) (Fin.tail u) := fun y u =>
          iteratedFDeriv_succ_apply_left u
        have hdd : Differentiable ℝ (fderiv ℝ (iteratedFDeriv ℝ k f)) := by
          have : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ k f) := hf.iteratedFDeriv_right (by exact_mod_cast le_top)
          exact (this.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
        have h2 : HasFDerivAt (fun y => iteratedFDeriv ℝ (k + 1) f y (Fin.tail w))
            ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => E n) V (Fin.tail w)).comp
              (fderiv ℝ (iteratedFDeriv ℝ (k + 1) f) x)) x :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => E n) V (Fin.tail w)).hasFDerivAt.comp x
            (hd (k + 1) x).hasFDerivAt
        have h3 : HasFDerivAt (fun y => iteratedFDeriv ℝ (k + 1) f y (Fin.tail w))
            ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E n) V (Fin.tail (Fin.tail w))).comp
              ((ContinuousLinearMap.apply ℝ _ (Fin.tail w 0)).comp
                (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ k f)) x))) x := by
          have : (fun y => iteratedFDeriv ℝ (k + 1) f y (Fin.tail w)) = fun y =>
              (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E n) V (Fin.tail (Fin.tail w)))
                ((ContinuousLinearMap.apply ℝ _ (Fin.tail w 0)) (fderiv ℝ (iteratedFDeriv ℝ k f) y)) := by
            funext y; exact h1 y _
          rw [this]
          have q1 : HasFDerivAt (fun y => (ContinuousLinearMap.apply ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => E n) V)
              (Fin.tail w 0)) (fderiv ℝ (iteratedFDeriv ℝ k f) y)) _ x :=
            (ContinuousLinearMap.apply ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => E n) V)
              (Fin.tail w 0)).hasFDerivAt.comp x (hdd x).hasFDerivAt
          exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E n) V (Fin.tail (Fin.tail w))).hasFDerivAt.comp x q1
        have h4 := congrArg (fun L => L (w 0)) (h2.unique h3)
        exact h4
      rw [e, e]
      have hs : IsSymmSndFDerivAt ℝ (iteratedFDeriv ℝ k f) x := by
        have : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ k f) := hf.iteratedFDeriv_right (by exact_mod_cast le_top)
        exact this.contDiffAt.isSymmSndFDerivAt (by
          rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
      have t : Fin.tail (Fin.tail (v ∘ ⇑(Equiv.swap (Fin.castSucc (0 : Fin (k+1))) (Fin.succ 0)))) = Fin.tail (Fin.tail v) := by
        funext a
        simp only [Fin.tail, Function.comp]
        rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]
      rw [t]
      have a0 : (v ∘ ⇑(Equiv.swap (Fin.castSucc (0 : Fin (k+1))) (Fin.succ 0))) 0 = v 1 := by
        simp [Function.comp]
      have a1 : (v ∘ ⇑(Equiv.swap (Fin.castSucc (0 : Fin (k+1))) (Fin.succ 0))) 1 = v 0 := by
        have : (1 : Fin (k+1+1)) = Fin.succ 0 := rfl
        rw [this]
        simp only [Function.comp, Equiv.swap_apply_right]
        rfl
      rw [a0, a1, hs.eq]
    · rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
      have a0 : (v ∘ ⇑(Equiv.swap (Fin.castSucc j.succ) j.succ.succ)) 0 = v 0 := by
        simp only [Function.comp]
        rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]
      have t : Fin.tail (v ∘ ⇑(Equiv.swap (Fin.castSucc j.succ) j.succ.succ)) =
          Fin.tail v ∘ ⇑(Equiv.swap j.castSucc j.succ) := by
        funext a
        simp only [Fin.tail, Function.comp]
        congr 1
        have : Fin.castSucc j.succ = Fin.succ j.castSucc := rfl
        rw [this, (Fin.succ_injective _).swap_apply]
      rw [a0, t]
      have h2 : ∀ u : Fin (k + 1) → E n, HasFDerivAt (fun y => iteratedFDeriv ℝ (k + 1) f y u)
            ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => E n) V u).comp
              (fderiv ℝ (iteratedFDeriv ℝ (k + 1) f) x)) x := fun u =>
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => E n) V u).hasFDerivAt.comp x
            (hd (k + 1) x).hasFDerivAt
      have h3 := h2 (Fin.tail v ∘ ⇑(Equiv.swap j.castSucc j.succ))
      simp_rw [ih j] at h3
      exact congrArg (fun L => L (v 0)) (h3.unique (h2 (Fin.tail v)))

theorem symm_all {f : E n → V} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) (σ : Equiv.Perm (Fin k)) (x : E n)
    (v : Fin k → E n) : iteratedFDeriv ℝ k f x (fun i => v (σ i)) = iteratedFDeriv ℝ k f x v := by
  cases k with
  | zero => congr 1; funext i; exact i.elim0
  | succ k =>
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin k ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hσ using Submonoid.closure_induction generalizing v with
    | mem σ h => obtain ⟨i, rfl⟩ := h; exact symm_aux hf k i x v
    | one => rfl
    | mul a b _ _ ha hb =>
      have := hb (fun i => v (a i))
      rw [ha] at this
      exact this

theorem trig (k : ℕ) : ∃ c : ℝ →₀ ℝ, ∀ a < k, ∀ b < k,
    deriv (fun t : ℝ => Real.cos t ^ a * Real.sin t ^ b) 0 =
      c.sum fun t r => r * (Real.cos t ^ a * Real.sin t ^ b) := by
  let G : ℝ → (Fin k × Fin k → ℝ) := fun t p => Real.cos t ^ (p.1 : ℕ) * Real.sin t ^ (p.2 : ℕ)
  have hG : Differentiable ℝ G := by
    rw [differentiable_pi]; intro p; fun_prop
  have h1 : deriv G 0 ∈ closure (Submodule.span ℝ (G '' Set.univ) : Set (Fin k × Fin k → ℝ)) :=
    range_deriv_subset_closure_span_image G dense_univ (Set.mem_range_self 0)
  rw [(Submodule.closed_of_finiteDimensional _).closure_eq, Set.image_univ] at h1
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  refine ⟨c, fun a ha b hb => ?_⟩
  have h2 := congrFun hc (⟨a, ha⟩, ⟨b, hb⟩)
  rw [deriv_pi (fun p => (differentiable_pi.1 hG p) 0)] at h2
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
  rw [Finsupp.sum]
  exact h2.symm

def IsPoly (k : ℕ) (P : E n → V) : Prop :=
  ∃ M : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => E n) V,
    ∀ x, P x = ∑ j ∈ Finset.range k, M j (fun _ => x)

theorem diag_expand {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => E n) V) (x y : E n) (a b : ℝ) :
    M (fun _ => a • x + b • y) = ∑ s : Finset (Fin j), (a ^ s.card * b ^ (j - s.card)) •
      M (s.piecewise (fun _ => x) (fun _ => y)) := by
  have h : (fun _ : Fin j => a • x + b • y) = (fun _ => a • x) + (fun _ => b • y) := rfl
  rw [h, M.map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h2 : s.piecewise (fun _ : Fin j => a • x) (fun _ => b • y) =
      fun i => (s.piecewise (fun _ => a) (fun _ => b) i) • (s.piecewise (fun _ => x) (fun _ => y) i) := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi]
  rw [h2, M.map_smul_univ]
  congr 1
  rw [Finset.prod_piecewise]
  simp [← Finset.compl_eq_univ_sdiff, Finset.card_compl]

theorem poly_contDiff {k : ℕ} {P : E n → V} (hP : IsPoly k P) : ContDiff ℝ (⊤ : ℕ∞) P := by
  obtain ⟨M, hM⟩ := hP
  have : P = fun x => ∑ j ∈ Finset.range k, M j (fun _ => x) := funext hM
  rw [this]
  refine ContDiff.sum fun j _ => ?_
  exact (M j).contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)

theorem bern {k : ℕ} {c : ℝ →₀ ℝ} (hc : ∀ a < k, ∀ b < k,
    deriv (fun t : ℝ => Real.cos t ^ a * Real.sin t ^ b) 0 =
      c.sum fun t r => r * (Real.cos t ^ a * Real.sin t ^ b)) {P : E n → V} (hP : IsPoly k P) (x y : E n) :
    fderiv ℝ P x y = c.sum fun t r => r • P (Real.cos t • x + Real.sin t • y) := by
  have hd := (poly_contDiff hP).differentiable (by simp)
  obtain ⟨M, hM⟩ := hP
  have h1 : HasDerivAt (fun t : ℝ => P (Real.cos t • x + Real.sin t • y)) (fderiv ℝ P x y) 0 := by
    have a1 : HasDerivAt (fun t : ℝ => Real.cos t • x + Real.sin t • y) y 0 := by
      have := ((Real.hasDerivAt_cos 0).smul_const x).fun_add ((Real.hasDerivAt_sin 0).smul_const y)
      exact this.congr_deriv (by simp)
    have a2 : HasFDerivAt P (fderiv ℝ P x) (Real.cos 0 • x + Real.sin 0 • y) := by
      have := (hd x).hasFDerivAt
      simpa using this
    exact a2.comp_hasDerivAt (0 : ℝ) a1
  have h2 : ∀ t : ℝ, P (Real.cos t • x + Real.sin t • y) = ∑ j ∈ Finset.range k, ∑ s : Finset (Fin j),
      (Real.cos t ^ s.card * Real.sin t ^ (j - s.card)) • M j (s.piecewise (fun _ => x) (fun _ => y)) := by
    intro t
    rw [hM]
    exact Finset.sum_congr rfl fun j _ => diag_expand _ _ _ _ _
  have h3 : HasDerivAt (fun t : ℝ => P (Real.cos t • x + Real.sin t • y))
      (∑ j ∈ Finset.range k, ∑ s : Finset (Fin j),
        (deriv (fun t : ℝ => Real.cos t ^ s.card * Real.sin t ^ (j - s.card)) 0) •
          M j (s.piecewise (fun _ => x) (fun _ => y))) 0 := by
    simp_rw [h2]
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun s _ => ?_
    refine HasDerivAt.smul_const ?_ _
    exact DifferentiableAt.hasDerivAt (by fun_prop)
  rw [h1.unique h3]
  simp_rw [h2, Finsupp.sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : s.card ≤ j := by simpa using s.card_le_univ
  rw [hc _ (by have := Finset.mem_range.1 hj; omega) _ (by have := Finset.mem_range.1 hj; omega), Finsupp.sum,
    Finset.sum_smul]
  exact Finset.sum_congr rfl fun t _ => by rw [mul_smul]

theorem diag_deriv_zero {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => E n) V) (m : ℕ) (hm : j < m) :
    iteratedFDeriv ℝ m (fun x => M (fun _ => x)) = 0 := by
  have h0 : ∀ x, iteratedFDeriv ℝ j (fun x => M (fun _ => x)) x = iteratedFDeriv ℝ j (fun x => M (fun _ => x)) 0 := by
    intro x; ext v
    rw [M.iteratedFDeriv_comp_diagonal, M.iteratedFDeriv_comp_diagonal]
  have step : ∀ m (T : ContinuousMultilinearMap ℝ (fun _ : Fin m => E n) V),
      (∀ x, iteratedFDeriv ℝ m (fun x => M (fun _ => x)) x = T) →
      iteratedFDeriv ℝ (m + 1) (fun x => M (fun _ => x)) = 0 := by
    intro m T h
    funext x; ext v
    rw [iteratedFDeriv_succ_apply_left, show iteratedFDeriv ℝ m (fun x => M (fun _ => x)) = fun _ => T from funext h]
    simp
  induction m, hm using Nat.le_induction with
  | base => exact step j _ h0
  | succ m _ ih => exact step m 0 fun x => by rw [ih]; rfl

theorem poly_deriv_zero {k : ℕ} {P : E n → V} (hP : IsPoly k P) (m : ℕ) (hm : k ≤ m) :
    iteratedFDeriv ℝ m P = 0 := by
  obtain ⟨M, hM⟩ := hP
  have : P = fun x => ∑ j ∈ Finset.range k, M j (fun _ => x) := funext hM
  funext x
  rw [this, iteratedFDeriv_fun_sum_apply]
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [diag_deriv_zero (M j) m (by have := Finset.mem_range.1 hj; omega)]
    rfl
  · intro j _
    exact ((M j).contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)).contDiffAt

theorem diag_temp {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => E n) V) :
    (fun x => M (fun _ => x)).HasTemperateGrowth := by
  have h1 : (M : (Fin j → E n) → V).HasTemperateGrowth := by
    refine ⟨M.contDiff, fun m => ⟨j, (j.descFactorial m) * ‖M‖, fun x => ?_⟩⟩
    have := M.norm_iteratedFDeriv_le m x
    simp only [Fintype.card_fin] at this
    refine this.trans ?_
    gcongr
    calc ‖x‖ ^ (j - m) ≤ (1 + ‖x‖) ^ (j - m) := by gcongr; linarith
      _ ≤ (1 + ‖x‖) ^ j := by gcongr; · linarith [norm_nonneg x]
                              · omega
  exact h1.comp (ContinuousLinearMap.hasTemperateGrowth (ContinuousLinearMap.pi fun _ : Fin j => ContinuousLinearMap.id ℝ (E n)))

theorem poly_temp {k : ℕ} {P : E n → V} (hP : IsPoly k P) : P.HasTemperateGrowth := by
  obtain ⟨M, hM⟩ := hP
  have : P = fun x => ∑ j ∈ Finset.range k, M j (fun _ => x) := funext hM
  rw [this]
  exact Function.HasTemperateGrowth.sum fun j _ => diag_temp (M j)

theorem rot_mp (n : ℕ) (θ : ℝ) : MeasurePreserving (ContinuousLinearMap.rotation (E := E n) θ)
    ((gam n).prod (gam n)) ((gam n).prod (gam n)) :=
  ⟨by fun_prop, IsGaussian.map_rotation_eq_self (by simpa using integral_id_stdGaussian (E := E n)) θ⟩

theorem rot_deriv {f : E n → V} (hf : Differentiable ℝ f) (z : E n × E n) (θ : ℝ) :
    HasDerivAt (fun t => f (ContinuousLinearMap.rotation t z).1)
      (fderiv ℝ f (ContinuousLinearMap.rotation θ z).1 (ContinuousLinearMap.rotation θ z).2) θ := by
  have a1 : HasDerivAt (fun t : ℝ => (ContinuousLinearMap.rotation t z).1)
      (ContinuousLinearMap.rotation θ z).2 θ := by
    have := ((Real.hasDerivAt_cos θ).smul_const z.1).fun_add ((Real.hasDerivAt_sin θ).smul_const z.2)
    exact this.congr_deriv (by simp [ContinuousLinearMap.rotation_apply])
  exact (hf _).hasFDerivAt.comp_hasDerivAt θ a1

theorem integrable_G {f : E n → V} (hf : ContDiff ℝ 1 f) {C : ℝ} {N : ℕ}
    (hb : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ N) (hi : Integrable (fun x : E n => (1 + ‖x‖) ^ (N + 1)) (gam n)) :
    Integrable (fun p : ℝ × (E n × E n) => ‖fderiv ℝ f (ContinuousLinearMap.rotation p.1 p.2).1
      (ContinuousLinearMap.rotation p.1 p.2).2‖)
      ((volume.restrict (Set.Ioc 0 (Real.pi / 2))).prod ((gam n).prod (gam n))) := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0)
    simpa using this
  have h1 : Integrable (fun p : ℝ × (E n × E n) => C * ((1 + ‖p.2.1‖) ^ (N + 1) * (1 + ‖p.2.2‖) ^ (N + 1)))
      ((volume.restrict (Set.Ioc 0 (Real.pi / 2))).prod ((gam n).prod (gam n))) := by
    have h2 : Integrable (fun z : E n × E n => C * ((1 + ‖z.1‖) ^ (N + 1) * (1 + ‖z.2‖) ^ (N + 1)))
      ((gam n).prod (gam n)) := (hi.mul_prod hi).const_mul C
    exact h2.comp_snd _
  refine h1.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
    have r1 : Continuous fun p : ℝ × (E n × E n) => (ContinuousLinearMap.rotation p.1 p.2).1 := by
      simp only [ContinuousLinearMap.rotation_apply]; fun_prop
    have r2 : Continuous fun p : ℝ × (E n × E n) => (ContinuousLinearMap.rotation p.1 p.2).2 := by
      simp only [ContinuousLinearMap.rotation_apply]; fun_prop
    exact ((hc.comp r1).clm_apply r2).norm
  · obtain ⟨θ, x, y⟩ := p
    simp only [norm_norm]
    have n1 : ‖(ContinuousLinearMap.rotation θ (x, y)).1‖ ≤ ‖x‖ + ‖y‖ := by
      simp only [ContinuousLinearMap.rotation_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      have := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (norm_nonneg x)
      have := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (norm_nonneg y)
      simp only [Real.norm_eq_abs]; linarith
    have n2 : ‖(ContinuousLinearMap.rotation θ (x, y)).2‖ ≤ ‖x‖ + ‖y‖ := by
      simp only [ContinuousLinearMap.rotation_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_neg]
      have := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (norm_nonneg y)
      have := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (norm_nonneg x)
      simp only [Real.norm_eq_abs]; linarith
    have n3 : 1 + (‖x‖ + ‖y‖) ≤ (1 + ‖x‖) * (1 + ‖y‖) := by nlinarith [norm_nonneg x, norm_nonneg y]
    calc _ ≤ ‖fderiv ℝ f (ContinuousLinearMap.rotation θ (x, y)).1‖ * ‖(ContinuousLinearMap.rotation θ (x, y)).2‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * (1 + (‖x‖ + ‖y‖)) ^ N) * (1 + (‖x‖ + ‖y‖)) := by
          gcongr
          · refine (hb _).trans ?_
            gcongr
          · linarith
      _ = C * (1 + (‖x‖ + ‖y‖)) ^ (N + 1) := by ring
      _ ≤ C * ((1 + ‖x‖) * (1 + ‖y‖)) ^ (N + 1) := by gcongr
      _ = _ := by rw [mul_pow]

theorem poinc_aux [CompleteSpace V] {f : E n → V} (hf : ContDiff ℝ 1 f) {C : ℝ} {N : ℕ}
    (hb : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ N) (hi : Integrable (fun x : E n => (1 + ‖x‖) ^ (N + 1)) (gam n))
    (hf0 : Integrable f (gam n)) :
    ∫ z, ‖f z.2 - f z.1‖ ∂((gam n).prod (gam n)) ≤
      Real.pi / 2 * ∫ z, ‖fderiv ℝ f z.1 z.2‖ ∂((gam n).prod (gam n)) := by
  have hG := integrable_G hf hb hi
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hp : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have key : ∀ z : E n × E n, ‖f z.2 - f z.1‖ ≤ ∫ θ in Set.Ioc 0 (Real.pi / 2),
      ‖fderiv ℝ f (ContinuousLinearMap.rotation θ z).1 (ContinuousLinearMap.rotation θ z).2‖ := by
    intro z
    have r1 : Continuous fun t : ℝ => (ContinuousLinearMap.rotation t z).1 := by
      simp only [ContinuousLinearMap.rotation_apply]; fun_prop
    have r2 : Continuous fun t : ℝ => (ContinuousLinearMap.rotation t z).2 := by
      simp only [ContinuousLinearMap.rotation_apply]; fun_prop
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi / 2)
      (fun θ _ => rot_deriv (hf.differentiable (by simp)) z θ)
      (((hc.comp r1).clm_apply r2).intervalIntegrable _ _)
    have h2 : f z.2 - f z.1 = f (ContinuousLinearMap.rotation (Real.pi / 2) z).1 -
        f (ContinuousLinearMap.rotation 0 z).1 := by
      simp [ContinuousLinearMap.rotation_apply]
    rw [h2, ← h1, ← intervalIntegral.integral_of_le hp]
    exact intervalIntegral.norm_integral_le_integral_norm hp
  have hsub : Integrable (fun z : E n × E n => ‖f z.2 - f z.1‖) ((gam n).prod (gam n)) :=
    ((hf0.comp_snd _).sub (hf0.comp_fst _)).norm
  calc _ ≤ ∫ z, (∫ θ in Set.Ioc 0 (Real.pi / 2),
      ‖fderiv ℝ f (ContinuousLinearMap.rotation θ z).1 (ContinuousLinearMap.rotation θ z).2‖)
        ∂((gam n).prod (gam n)) := integral_mono hsub hG.integral_prod_right key
    _ = ∫ θ in Set.Ioc 0 (Real.pi / 2), ∫ z,
      ‖fderiv ℝ f (ContinuousLinearMap.rotation θ z).1 (ContinuousLinearMap.rotation θ z).2‖
        ∂((gam n).prod (gam n)) := (integral_integral_swap hG).symm
    _ = ∫ θ in Set.Ioc 0 (Real.pi / 2), ∫ z, ‖fderiv ℝ f z.1 z.2‖ ∂((gam n).prod (gam n)) := by
        congr 1; funext θ
        have hm : AEStronglyMeasurable (fun z : E n × E n => ‖fderiv ℝ f z.1 z.2‖)
            (((gam n).prod (gam n)).map (ContinuousLinearMap.rotation (E := E n) θ)) :=
          ((hc.comp continuous_fst).clm_apply continuous_snd).norm.aestronglyMeasurable
        have := integral_map (rot_mp n θ).measurable.aemeasurable hm
        rw [(rot_mp n θ).map_eq] at this
        exact this.symm
    _ = _ := by simp [hp]

noncomputable def Lam (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (E n →L[ℝ] V) →L[ℝ] PiLp 2 (fun _ : Fin n => V) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => V)).symm : (Fin n → V) →L[ℝ] PiLp 2 (fun _ : Fin n => V)).comp
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ V (bv i))

theorem grad_eq (f : E n → V) : grad f = (Lam n V) ∘ (fderiv ℝ f) := rfl

theorem fderiv_temp {f : E n → V} (hf : f.HasTemperateGrowth) : (fderiv ℝ f).HasTemperateGrowth :=
  ⟨hf.1.fderiv_right (by exact_mod_cast le_top), fun m => by
    obtain ⟨k, C, h⟩ := hf.2 (m + 1)
    exact ⟨k, C, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact h x⟩⟩

theorem grad_temp {f : E n → V} (hf : f.HasTemperateGrowth) : (grad f).HasTemperateGrowth :=
  (Lam n V).hasTemperateGrowth.comp (fderiv_temp hf)

theorem iter_grad {f : E n → V} (hf : f.HasTemperateGrowth) (l : ℕ) (x : E n) (w : Fin l → E n) (i : Fin n) :
    (iteratedFDeriv ℝ l (grad f) x w) i = iteratedFDeriv ℝ (l + 1) f x (Fin.snoc w (bv i)) := by
  rw [iteratedFDeriv_succ_apply_right, grad_eq,
    ContinuousLinearMap.iteratedFDeriv_comp_left _ (fderiv_temp hf).1.contDiffAt (by exact_mod_cast le_top)]
  rw [Fin.init_snoc, Fin.snoc_last]
  rfl

theorem hs_succ {f : E n → V} (hf : f.HasTemperateGrowth) (l : ℕ) (x : E n) :
    hs (l + 1) f x = hs l (grad f) x := by
  unfold hs
  congr 1
  rw [← (Fin.snocEquiv (fun _ => Fin n)).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iter_grad hf]
  congr 3
  funext a
  refine Fin.lastCases ?_ (fun b => ?_) a <;> simp [Fin.snocEquiv]

theorem hs_zero (f : E n → V) (x : E n) : hs 0 f x = ‖f x‖ := by
  simp [hs, Real.sqrt_sq]

theorem hs_nonneg (l : ℕ) (f : E n → V) (x : E n) : 0 ≤ hs l f x := Real.sqrt_nonneg _

theorem hs_int (l : ℕ) : ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {f : E n → V},
    f.HasTemperateGrowth → Integrable (hs l f) (gam n) := by
  induction l with
  | zero =>
    intro V _ _ f hf
    exact (integrable_temp hf).norm.congr (Filter.Eventually.of_forall fun x => (hs_zero f x).symm)
  | succ l ih =>
    intro V _ _ f hf
    exact (ih (grad_temp hf)).congr (Filter.Eventually.of_forall fun x => (hs_succ hf l x).symm)

theorem int_D {f : E n → V} (hf : f.HasTemperateGrowth) :
    Integrable (fun z : E n × E n => ‖fderiv ℝ f z.1 z.2‖) ((gam n).prod (gam n)) := by
  have h1 : Integrable (fun z : E n × E n => ‖fderiv ℝ f z.1‖ * ‖z.2‖) ((gam n).prod (gam n)) :=
    (integrable_temp (fderiv_temp hf)).norm.mul_prod (IsGaussian.integrable_id (μ := gam n)).norm
  refine h1.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact (((fderiv_temp hf).1.continuous.comp continuous_fst).clm_apply
      continuous_snd).norm.aestronglyMeasurable
  · rw [norm_norm]; exact ContinuousLinearMap.le_opNorm _ _

theorem poinc [CompleteSpace V] {f : E n → V} (hf : f.HasTemperateGrowth) :
    ∫ x, ‖f x - ∫ y, f y ∂(gam n)‖ ∂(gam n) ≤ Real.pi / 2 * ∫ x, ‖grad f x‖ ∂(gam n) := by
  have hf0 := integrable_temp hf
  have hsub : Integrable (fun z : E n × E n => ‖f z.2 - f z.1‖) ((gam n).prod (gam n)) :=
    ((hf0.comp_snd _).sub (hf0.comp_fst _)).norm
  obtain ⟨N, C, hb⟩ := hf.2 1
  have hb' : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ N := fun x => by
    rw [← norm_iteratedFDeriv_one]; exact hb x
  calc _ ≤ ∫ x, (∫ y, ‖f y - f x‖ ∂(gam n)) ∂(gam n) := by
        refine integral_mono (hf0.sub (integrable_const _)).norm hsub.integral_prod_left fun x => ?_
        have : f x - ∫ y, f y ∂(gam n) = ∫ y, (f x - f y) ∂(gam n) := by
          rw [integral_sub (integrable_const _) hf0]; simp
        simp only
        rw [this]
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        congr 1; funext y; exact norm_sub_rev _ _
    _ = ∫ z, ‖f z.2 - f z.1‖ ∂((gam n).prod (gam n)) := (integral_prod _ hsub).symm
    _ ≤ Real.pi / 2 * ∫ z, ‖fderiv ℝ f z.1 z.2‖ ∂((gam n).prod (gam n)) :=
        poinc_aux (hf.1.of_le (by exact_mod_cast le_top)) hb' (integrable_pow n (N + 1)) hf0
    _ ≤ _ := by
        rw [integral_prod _ (int_D hf)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact integral_mono (int_D hf).integral_prod_left (integrable_temp (grad_temp hf)).norm
          fun x => int_norm_le (fderiv ℝ f x)

theorem bern_int {k : ℕ} {c : ℝ →₀ ℝ} (hc : ∀ a < k, ∀ b < k,
    deriv (fun t : ℝ => Real.cos t ^ a * Real.sin t ^ b) 0 =
      c.sum fun t r => r * (Real.cos t ^ a * Real.sin t ^ b)) {P : E n → V} (hP : IsPoly k P) :
    c0 * ∫ x, ‖grad P x‖ ∂(gam n) ≤ (∑ t ∈ c.support, |c t|) * ∫ x, ‖P x‖ ∂(gam n) := by
  have hT := poly_temp hP
  have hi : ∀ t : ℝ, Integrable (fun z : E n × E n => ‖P (ContinuousLinearMap.rotation t z).1‖)
      ((gam n).prod (gam n)) := fun t => by
    have h1 : Integrable (fun z : E n × E n => ‖P z.1‖) ((gam n).prod (gam n)) :=
      ((integrable_temp hT).comp_fst _).norm
    exact (rot_mp n t).integrable_comp_of_integrable h1
  have he : ∀ t : ℝ, ∫ z, ‖P (ContinuousLinearMap.rotation t z).1‖ ∂((gam n).prod (gam n)) =
      ∫ x, ‖P x‖ ∂(gam n) := fun t => by
    have hm : AEStronglyMeasurable (fun z : E n × E n => ‖P z.1‖)
        (((gam n).prod (gam n)).map (ContinuousLinearMap.rotation (E := E n) t)) :=
      (hT.1.continuous.comp continuous_fst).norm.aestronglyMeasurable
    have := integral_map (rot_mp n t).measurable.aemeasurable hm
    rw [(rot_mp n t).map_eq] at this
    rw [← this, integral_fun_fst (fun x => ‖P x‖)]
    simp
  calc _ = ∫ x, c0 * ‖grad P x‖ ∂(gam n) := (integral_const_mul _ _).symm
    _ ≤ ∫ x, (∫ y, ‖fderiv ℝ P x y‖ ∂(gam n)) ∂(gam n) :=
        integral_mono ((integrable_temp (grad_temp hT)).norm.const_mul _) (int_D hT).integral_prod_left
          fun x => le_int_norm (fderiv ℝ P x)
    _ = ∫ z, ‖fderiv ℝ P z.1 z.2‖ ∂((gam n).prod (gam n)) := (integral_prod _ (int_D hT)).symm
    _ ≤ ∫ z, ∑ t ∈ c.support, |c t| * ‖P (ContinuousLinearMap.rotation t z).1‖ ∂((gam n).prod (gam n)) := by
        refine integral_mono (int_D hT) (integrable_finsetSum _ fun t _ => (hi t).const_mul _) fun z => ?_
        simp only
        rw [bern hc hP, Finsupp.sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]; rfl
    _ = _ := by
        rw [integral_finsetSum _ fun t _ => (hi t).const_mul _, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [integral_const_mul, he]

def MZ (k : ℕ) (g : E n → V) : Prop :=
  ∀ j < k, ∀ v : Fin j → E n, ∫ x, iteratedFDeriv ℝ j g x v ∂(gam n) = 0

theorem int_iter {f : E n → V} (hf : f.HasTemperateGrowth) (j : ℕ) : Integrable (iteratedFDeriv ℝ j f) (gam n) := by
  obtain ⟨N, C, h⟩ := hf.2 j
  exact integrable_of_bound (hf.1.continuous_iteratedFDeriv (by exact_mod_cast le_top)) h

theorem int_iter_apply {f : E n → V} (hf : f.HasTemperateGrowth) (j : ℕ) (v : Fin j → E n) :
    Integrable (fun x => iteratedFDeriv ℝ j f x v) (gam n) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E n) V v).integrable_comp (int_iter hf j)

theorem mz_grad [CompleteSpace V] {k : ℕ} {g : E n → V} (hg : g.HasTemperateGrowth) (h : MZ (k + 1) g) :
    MZ k (grad g) := by
  intro j hj v
  have h1 := int_iter_apply (grad_temp hg) j v
  ext i
  have h2 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) i).integral_comp_comm h1
  have h3 : ∀ x, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) i) (iteratedFDeriv ℝ j (grad g) x v) =
      iteratedFDeriv ℝ (j + 1) g x (Fin.snoc v (bv i)) := fun x => iter_grad hg j x v i
  simp_rw [h3] at h2
  rw [h (j + 1) (by omega)] at h2
  exact h2.symm

theorem iter_poinc (k : ℕ) : ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {g : E n → V}, g.HasTemperateGrowth → MZ k g →
    ∫ x, ‖g x‖ ∂(gam n) ≤ (Real.pi / 2) ^ k * ∫ x, hs k g x ∂(gam n) := by
  induction k with
  | zero => intro V _ _ _ g hg _; simp [hs_zero]
  | succ k ih =>
    intro V _ _ _ g hg h
    have h0 : ∫ x, g x ∂(gam n) = 0 := by
      have := h 0 (by omega) (fun i => i.elim0)
      simpa using this
    have h1 := poinc hg
    rw [h0] at h1
    simp only [sub_zero] at h1
    have h2 := ih (grad_temp hg) (mz_grad hg h)
    simp_rw [hs_succ hg]
    calc _ ≤ _ := h1
      _ ≤ Real.pi / 2 * ((Real.pi / 2) ^ k * ∫ x, hs k (grad g) x ∂(gam n)) := by gcongr
      _ = _ := by ring

theorem approx [CompleteSpace V] (k : ℕ) : ∀ {f : E n → V}, f.HasTemperateGrowth →
    ∃ P : E n → V, IsPoly k P ∧ MZ k (fun x => f x - P x) := by
  induction k with
  | zero => intro f _; exact ⟨fun _ => 0, ⟨fun _ => 0, by simp⟩, fun j hj => by omega⟩
  | succ k ih =>
    intro f hf
    let mu : ContinuousMultilinearMap ℝ (fun _ : Fin k => E n) V := ∫ x, iteratedFDeriv ℝ k f x ∂(gam n)
    have hmu : ∀ v, mu v = ∫ x, iteratedFDeriv ℝ k f x v ∂(gam n) := fun v =>
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E n) V v).integral_comp_comm (int_iter hf k)).symm
    let Mk := ((k.factorial : ℝ)⁻¹) • mu
    have hp : (fun x => Mk (fun _ => x)).HasTemperateGrowth := diag_temp Mk
    have hpD : ∀ x v, iteratedFDeriv ℝ k (fun x => Mk (fun _ => x)) x v = mu v := by
      intro x v
      rw [Mk.iteratedFDeriv_comp_diagonal]
      have : ∀ σ : Equiv.Perm (Fin k), Mk (fun i => v (σ i)) = ((k.factorial : ℝ)⁻¹) • mu v := by
        intro σ
        change ((k.factorial : ℝ)⁻¹) • mu (fun i => v (σ i)) = _
        rw [hmu, hmu]
        simp_rw [symm_all hf.1 k σ]
      simp_rw [this]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ (by positivity), one_smul]
    obtain ⟨P', hP', hz⟩ := ih (hf.sub hp)
    have hT' := poly_temp hP'
    obtain ⟨M', hM'⟩ := id hP'
    refine ⟨fun x => P' x + Mk (fun _ => x), ⟨Function.update M' k Mk, fun x => ?_⟩, ?_⟩
    · change P' x + Mk (fun _ => x) = _
      rw [Finset.sum_range_succ, Function.update_self, hM']
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.mem_range.1 hj).ne]
    · have e : (fun x => f x - (P' x + Mk (fun _ => x))) =
          fun x => (f - fun x => Mk (fun _ => x)) x - P' x := by
        funext x; simp only [Pi.sub_apply]; abel
      rw [e]
      intro j hj v
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact hz j h v
      · have h1 : ∀ x, iteratedFDeriv ℝ j (fun x => (f - fun x => Mk (fun _ => x)) x - P' x) x v =
            iteratedFDeriv ℝ j f x v - mu v := by
          intro x
          have c1 : ContDiffAt ℝ j f x := (hf.1.of_le (by exact_mod_cast le_top)).contDiffAt
          have c2 : ContDiffAt ℝ j (fun x => Mk (fun _ => x)) x := (hp.1.of_le (by exact_mod_cast le_top)).contDiffAt
          have c3 : ContDiffAt ℝ j P' x := (hT'.1.of_le (by exact_mod_cast le_top)).contDiffAt
          have : (fun x => (f - fun x => Mk (fun _ => x)) x - P' x) = (f - fun x => Mk (fun _ => x)) - P' := rfl
          have c12 : ContDiffAt ℝ j (f - fun x => Mk (fun _ => x)) x := c1.sub c2
          rw [this, iteratedFDeriv_sub_apply c12 c3, iteratedFDeriv_sub_apply c1 c2,
            poly_deriv_zero hP' j le_rfl, ← hpD x v]
          simp
        simp_rw [h1]
        rw [integral_sub (int_iter_apply hf j v) (integrable_const _), ← hmu]
        simp

theorem T_lemma.{u} (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (f : E n → V), f.HasTemperateGrowth →
    ∫ x, ‖grad f x‖ ∂(gam n) ≤ C * (∫ x, ‖f x‖ ∂(gam n) + ∫ x, hs (k + 1) f x ∂(gam n)) := by
  obtain ⟨c, hc⟩ := trig (k + 1)
  set S := ∑ t ∈ c.support, |c t| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc0 := c0_pos
  set q := Real.pi / 2 with hq
  have hq0 : 0 ≤ q := by positivity
  refine ⟨q ^ k + S / c0 * (1 + q ^ (k + 1)), by positivity, fun n V _ _ _ f hf => ?_⟩
  obtain ⟨P, hP, hz⟩ := approx (k + 1) hf
  have hPT := poly_temp hP
  have hg : (fun x => f x - P x).HasTemperateGrowth := hf.sub hPT
  have hsg : ∀ x, hs (k + 1) (fun x => f x - P x) x = hs (k + 1) f x := by
    intro x
    have : iteratedFDeriv ℝ (k + 1) (fun x => f x - P x) x = iteratedFDeriv ℝ (k + 1) f x := by
      have c1 : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f x := (hf.1.of_le (by exact_mod_cast le_top)).contDiffAt
      have c3 : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) P x := (hPT.1.of_le (by exact_mod_cast le_top)).contDiffAt
      have e : (fun x => f x - P x) = f - P := rfl
      rw [e, iteratedFDeriv_sub_apply c1 c3, poly_deriv_zero hP (k + 1) le_rfl]
      simp
    unfold hs; rw [this]
  set a := ∫ x, hs (k + 1) f x ∂(gam n) with ha
  have ha0 : 0 ≤ a := integral_nonneg fun x => hs_nonneg _ _ _
  have h1 : ∫ x, ‖f x - P x‖ ∂(gam n) ≤ q ^ (k + 1) * a := by
    have := iter_poinc (k + 1) hg hz
    simp_rw [hsg] at this
    exact this
  have h2 : ∫ x, ‖grad (fun x => f x - P x) x‖ ∂(gam n) ≤ q ^ k * a := by
    have := iter_poinc k (grad_temp hg) (mz_grad hg hz)
    simp_rw [← hs_succ hg, hsg] at this
    exact this
  have h3 : ∫ x, ‖P x‖ ∂(gam n) ≤ ∫ x, ‖f x‖ ∂(gam n) + q ^ (k + 1) * a := by
    refine le_trans ?_ (add_le_add_right h1 _)
    rw [← integral_add (integrable_temp hf).norm (integrable_temp hg).norm]
    refine integral_mono (integrable_temp hPT).norm ((integrable_temp hf).norm.add (integrable_temp hg).norm)
      fun x => ?_
    have : P x = f x - (f x - P x) := by abel
    calc ‖P x‖ = ‖f x - (f x - P x)‖ := by rw [← this]
      _ ≤ _ := norm_sub_le _ _
  have h4 : ∫ x, ‖grad P x‖ ∂(gam n) ≤ S / c0 * (∫ x, ‖f x‖ ∂(gam n) + q ^ (k + 1) * a) := by
    have := (bern_int hc hP).trans (mul_le_mul_of_nonneg_left h3 hS0)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
    linarith
  have h5 : ∫ x, ‖grad f x‖ ∂(gam n) ≤
      ∫ x, ‖grad (fun x => f x - P x) x‖ ∂(gam n) + ∫ x, ‖grad P x‖ ∂(gam n) := by
    rw [← integral_add (integrable_temp (grad_temp hg)).norm (integrable_temp (grad_temp hPT)).norm]
    refine integral_mono (integrable_temp (grad_temp hf)).norm
      ((integrable_temp (grad_temp hg)).norm.add (integrable_temp (grad_temp hPT)).norm) fun x => ?_
    have : grad f x = grad (fun x => f x - P x) x + grad P x := by
      ext i
      simp only [grad, PiLp.add_apply]
      rw [fderiv_fun_sub ((hf.1.differentiable (by simp)) x) ((hPT.1.differentiable (by simp)) x)]
      simp
    simp only [this]
    exact norm_add_le _ _
  have hf0 : 0 ≤ ∫ x, ‖f x‖ ∂(gam n) := integral_nonneg fun x => norm_nonneg _
  have hSc : 0 ≤ S / c0 := by positivity
  have r1 : 0 ≤ q ^ k * ∫ x, ‖f x‖ ∂(gam n) := by positivity
  have r2 : 0 ≤ S / c0 * a := by positivity
  have r3 : 0 ≤ S / c0 * (q ^ (k + 1) * ∫ x, ‖f x‖ ∂(gam n)) := by positivity
  nlinarith [h5, h2, h4]

theorem full.{u} (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (f : E n → V), f.HasTemperateGrowth → ∀ j ≤ k,
    ∫ x, hs j f x ∂(gam n) ≤ C * (∫ x, ‖f x‖ ∂(gam n) + ∫ x, hs k f x ∂(gam n)) := by
  induction k with
  | zero =>
    refine ⟨1, by norm_num, fun n V _ _ _ f hf j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    have : 0 ≤ ∫ x, ‖f x‖ ∂(gam n) := integral_nonneg fun x => norm_nonneg _
    linarith
  | succ k ih =>
    obtain ⟨C2, hC2, h2⟩ := ih
    obtain ⟨C1, hC1, h1⟩ := T_lemma.{u} k
    refine ⟨1 + C2 * (C1 + 1), by positivity, fun n V _ _ _ f hf j hj => ?_⟩
    have hf0 : 0 ≤ ∫ x, ‖f x‖ ∂(gam n) := integral_nonneg fun x => norm_nonneg _
    have ha0 : 0 ≤ ∫ x, hs (k + 1) f x ∂(gam n) := integral_nonneg fun x => hs_nonneg _ _ _
    have r : 0 ≤ C2 * (C1 + 1) * (∫ x, ‖f x‖ ∂(gam n) + ∫ x, hs (k + 1) f x ∂(gam n)) := by positivity
    cases j with
    | zero =>
      simp_rw [hs_zero]
      nlinarith
    | succ j =>
      have h3 := h2 n _ (grad f) (grad_temp hf) j (by omega)
      have h4 := h1 n V f hf
      simp_rw [← hs_succ hf] at h3
      have h5 : C2 * (∫ x, ‖grad f x‖ ∂(gam n) + ∫ x, hs (k + 1) f x ∂(gam n)) ≤
          C2 * (C1 * (∫ x, ‖f x‖ ∂(gam n) + ∫ x, hs (k + 1) f x ∂(gam n)) + ∫ x, hs (k + 1) f x ∂(gam n)) := by
        gcongr
      have r4 : 0 ≤ C2 * ∫ x, ‖f x‖ ∂(gam n) := by positivity
      nlinarith

theorem law_vec {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : H → Ω → ℝ} (hG : IsGaussianProcess W P)
    (h0 : ∀ h : H, ∫ ω, W h ω ∂P = 0) (hcov : ∀ g h : H, ∫ ω, W g ω * W h ω ∂P = inner ℝ g h)
    {m : ℕ} {h : Fin m → H} (ho : Orthonormal ℝ h) :
    AEMeasurable (fun ω => (WithLp.toLp 2 (fun a => W (h a) ω) : E m)) P ∧
      P.map (fun ω => (WithLp.toLp 2 (fun a => W (h a) ω) : E m)) = gam m := by
  have hinj := ho.linearIndependent.injective
  have h1 : HasGaussianLaw (fun ω => (fun a => W (h a) ω : Fin m → ℝ)) P :=
    ((hG.comp_right h).hasGaussianLaw Finset.univ).map_fun
      (ContinuousLinearMap.pi fun a : Fin m => ContinuousLinearMap.proj (⟨a, Finset.mem_univ a⟩ : (Finset.univ : Finset (Fin m))))
  have h2 : HasGaussianLaw (fun ω => (WithLp.toLp 2 (fun a => W (h a) ω) : E m)) P := h1.toLp_pi 2
  have hL2 : ∀ a, MemLp (W (h a)) 2 P := fun a => (h1.eval a).memLp_two
  refine ⟨h2.aemeasurable, ?_⟩
  have := h2.aemeasurable
  have hpm : IsProbabilityMeasure (P.map (fun ω => (WithLp.toLp 2 (fun a => W (h a) ω) : E m))) :=
    Measure.isProbabilityMeasure_map this
  apply Measure.ext_of_charFun (E := E m)
  ext t
  rw [h2.charFun_map_eq, charFun_stdGaussian]
  have e : ∀ ω, (inner ℝ t (WithLp.toLp 2 (fun a => W (h a) ω) : E m) : ℝ) = ∑ a, t a * W (h a) ω := by
    intro ω
    simp [PiLp.inner_apply, mul_comm]
  have m1 : ∫ ω, (inner ℝ t (WithLp.toLp 2 (fun a => W (h a) ω) : E m) : ℝ) ∂P = 0 := by
    simp_rw [e]
    rw [integral_finsetSum _ fun a _ => ((hL2 a).integrable (by norm_num)).const_mul _]
    simp [integral_const_mul, h0]
  have v1 : Var[fun ω => (inner ℝ t (WithLp.toLp 2 (fun a => W (h a) ω) : E m) : ℝ); P] = ‖t‖ ^ 2 := by
    rw [variance_of_integral_eq_zero]
    · simp_rw [e, sq, Finset.sum_mul_sum]
      rw [integral_finsetSum]
      · rw [← sq, EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_finsetSum]
        · have : ∀ b, ∫ ω, t a * W (h a) ω * (t b * W (h b) ω) ∂P = t a * t b * (if a = b then 1 else 0) := by
            intro b
            rw [← orthonormal_iff_ite.1 ho a b, ← hcov, ← integral_const_mul]
            congr 1; funext ω; ring
          simp_rw [this]
          simp [sq]
        · intro b _
          have := ((hL2 a).integrable_mul (hL2 b)).const_mul (t a * t b)
          refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
          simp only [Pi.mul_apply]; ring
      · intro a _
        refine integrable_finsetSum _ fun b _ => ?_
        have := ((hL2 a).integrable_mul (hL2 b)).const_mul (t a * t b)
        refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
        simp only [Pi.mul_apply]; ring
    · exact (h2.aemeasurable.const_inner (c := t))
    · exact m1
  rw [m1, v1]
  simp [neg_div]

end MS

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_11612_c2.main := by
  intro k hk
  obtain ⟨C, hC, hfull⟩ := MS.full k
  refine ⟨1 + k * C, ?_⟩
  intro H _ _ _ V _ _ _ Ω _ P _ W hW F
  obtain ⟨hm, hlaw⟩ := MS.law_vec hW.gaussian hW.centred hW.covariance F.orthonormal
  have hm' : AEMeasurable (F.vec W) P := hm
  have hlaw' : P.map (F.vec W) = MS.gam F.m := hlaw
  have hdn : ∀ l, F.derivNorm W l = fun ω => MS.hs l F.f (F.vec W ω) := fun l => rfl
  have hhs : ∀ l, Integrable (MS.hs l F.f) (P.map (F.vec W)) := fun l => by
    rw [hlaw']; exact MS.hs_int l F.smooth
  have hff : Integrable F.f (P.map (F.vec W)) := by
    rw [hlaw']; exact MS.integrable_temp F.smooth
  have i1 : ∫ ω, ‖F.toFun W ω‖ ∂P = ∫ x, ‖F.f x‖ ∂(MS.gam F.m) := by
    rw [← hlaw', integral_map hm' hff.norm.aestronglyMeasurable]; rfl
  have i2 : ∀ l, ∫ ω, F.derivNorm W l ω ∂P = ∫ x, MS.hs l F.f x ∂(MS.gam F.m) := fun l => by
    rw [← hlaw', integral_map hm' (hhs l).aestronglyMeasurable]; rfl
  have n0 : 0 ≤ ∫ x, ‖F.f x‖ ∂(MS.gam F.m) := integral_nonneg fun x => norm_nonneg _
  have n1 : ∀ l, 0 ≤ ∫ x, MS.hs l F.f x ∂(MS.gam F.m) := fun l => integral_nonneg fun x => MS.hs_nonneg _ _ _
  refine ⟨hff.comp_aemeasurable hm', fun l => (hhs l).comp_aemeasurable hm', ?_, ?_⟩
  · unfold OMA.S_arxiv_2108_11612_c2.SmoothRV.graphNorm OMA.S_arxiv_2108_11612_c2.SmoothRV.fullNorm
    simp_rw [i1, i2]
    have := Finset.single_le_sum (f := fun l => ∫ x, MS.hs l F.f x ∂(MS.gam F.m)) (fun l _ => n1 l)
      (Finset.mem_Icc.2 ⟨hk, le_rfl⟩ : k ∈ Finset.Icc 1 k)
    simpa using this
  · unfold OMA.S_arxiv_2108_11612_c2.SmoothRV.graphNorm OMA.S_arxiv_2108_11612_c2.SmoothRV.fullNorm
    simp_rw [i1, i2]
    have h1 := Finset.sum_le_card_nsmul (Finset.Icc 1 k) (fun l => ∫ x, MS.hs l F.f x ∂(MS.gam F.m)) _
      fun l hl => hfull F.m V F.f F.smooth l (Finset.mem_Icc.1 hl).2
    simp only [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
    have h2 := n1 k
    nlinarith
