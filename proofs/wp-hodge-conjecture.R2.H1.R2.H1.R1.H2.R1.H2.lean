import OMAReductions.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H2_R1
import Mathlib

-- Proof of step wp-hodge-conjecture.R2.H1.R2.H1.R1.H2.R1.H2

/-!
Unconditional proof of smooth ambient extension of regular morphisms
between smooth projective complex varieties inside HSpace.

Given a regular morphism F : Z -> X from SmoothProj m h Z to SmoothProj n d X:
1. Z is compact as the image of a closed subset of the unit sphere under projPt.
2. Around each x in Z, a nonzero diagonal entry x(t, t) != 0 provides a local
   column lift q |-> (l |-> q(l, t)) so the homogeneous representative T of F
   yields a local smooth map Phi_x on an open ambient neighborhood U_x agreeing
   with F on Z intersect U_x.
3. A finite subcover of smooth bumps on EuclideanSpace glued without division
   singularities (using b0(chi_tot) + chi_tot > 0 everywhere) yields a global
   C-infty ambient extension G : C(HSpace m, HSpace n) matching F on Z.
4. For any holomorphic lift (V, g) into Z and point y in V, dehomogenizing a
   chart p of X at u = h_X(F(projPt(g y))) and applying the complex inverse
   function theorem yields a local C-differentiable coordinate map u_loc with
   G(projPt(g tau)) = projPt(p(u_loc tau)) near y, establishing C-linear tangent
   compatibility directly by the chain rule.
-/

namespace WP.SmoothAmbientRegularExtension

open OMA.S_wp_hodge_conjecture Set Filter Metric Topology
open scoped BigOperators ContDiff Classical

private abbrev EucIdx (m : ℕ) := (Fin (m + 1) × Fin (m + 1)) × Bool
private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (EucIdx m)

private noncomputable def toEuc (m : ℕ) : HSpace m ≃L[ℝ] Euc m :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun A => (WithLp.equiv 2 (EucIdx m → ℝ)).symm
        (fun p => if p.2 then (A p.1).im else (A p.1).re)
      invFun := fun v ij => ⟨v (ij, false), v (ij, true)⟩
      map_add' := fun A B => by
        ext p; rcases p with ⟨ij, b⟩; cases b <;> simp
      map_smul' := fun c A => by
        ext p; rcases p with ⟨ij, b⟩; cases b <;> simp
      left_inv := fun A => by
        funext ij; apply Complex.ext <;> simp
      right_inv := fun v => by
        ext p; rcases p with ⟨ij, b⟩; cases b <;> simp }

private theorem mul_star_eq_ofReal_norm_sq (w : ℂ) :
    w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem normSum_ne_zero {m : ℕ} {z : Fin (m + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (m + 1), z j * star (z j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (m + 1), z i ≠ 0 := by
    by_contra h; exact hz (funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩)
  have hre : (∑ j : Fin (m + 1), z j * star (z j)).re =
      ∑ j : Fin (m + 1), ‖z j‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_star_eq_ofReal_norm_sq, Complex.ofReal_re]
  have hpos : 0 < ∑ j : Fin (m + 1), ‖z j‖ ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  intro h0
  rw [h0, Complex.zero_re] at hre
  linarith

private theorem projPt_smul {m : ℕ} {z : Fin (m + 1) → ℂ} {c : ℂ} (hc : c ≠ 0) :
    projPt (c • z) = projPt z := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul]
  have hnum : (c * z ij.1) * star (c * z ij.2) = (c * star c) * (z ij.1 * star (z ij.2)) := by
    rw [star_mul']; ring
  have hden : (∑ j : Fin (m + 1), (c * z j) * star (c * z j)) =
      (c * star c) * ∑ j : Fin (m + 1), z j * star (z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [star_mul']; ring
  have hcc : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  rw [hnum, hden, mul_div_mul_left _ _ hcc]

private theorem exists_smul_of_projPt_eq {n : ℕ} {q q₀ : Fin (n + 1) → ℂ}
    (hq : q ≠ 0) (hq₀ : q₀ ≠ 0) (heq : projPt q = projPt q₀) :
    ∃ s : ℂ, s ≠ 0 ∧ q = s • q₀ := by
  have hex : ∃ i₀ : Fin (n + 1), q₀ i₀ ≠ 0 := by
    by_contra h
    exact hq₀ (funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩)
  obtain ⟨i₀, hi₀⟩ := hex
  have hns : (∑ i : Fin (n + 1), q i * star (q i)) ≠ 0 := normSum_ne_zero hq
  have hns₀ : (∑ i : Fin (n + 1), q₀ i * star (q₀ i)) ≠ 0 := normSum_ne_zero hq₀
  have hdiag := congrFun heq (i₀, i₀)
  simp only [projPt] at hdiag
  have hqi₀ : q i₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_div] at hdiag
    exact mul_ne_zero hi₀ (star_ne_zero.mpr hi₀)
      ((div_eq_zero_iff.mp hdiag.symm).resolve_right hns₀)
  let s : ℂ := q i₀ / q₀ i₀
  have hs_ne : s ≠ 0 := div_ne_zero hqi₀ hi₀
  refine ⟨s, hs_ne, funext fun i => ?_⟩
  have hij := congrFun heq (i, i₀)
  simp only [projPt] at hij
  have hdiag' : q i₀ * star (q i₀) * (∑ j, q₀ j * star (q₀ j)) =
      q₀ i₀ * star (q₀ i₀) * (∑ j, q j * star (q j)) :=
    (div_eq_div_iff hns hns₀).mp hdiag
  have hij' : q i * star (q i₀) * (∑ j, q₀ j * star (q₀ j)) =
      q₀ i * star (q₀ i₀) * (∑ j, q j * star (q j)) :=
    (div_eq_div_iff hns hns₀).mp hij
  have hcross : (q i * q₀ i₀ - q₀ i * q i₀) *
      (star (q i₀) * (∑ j, q₀ j * star (q₀ j))) = 0 := by
    linear_combination q₀ i₀ * hij' - q₀ i * hdiag'
  have hsub : q i * q₀ i₀ - q₀ i * q i₀ = 0 :=
    (mul_eq_zero.mp hcross).resolve_right (mul_ne_zero (star_ne_zero.mpr hqi₀) hns₀)
  have hmul_eq : q i * q₀ i₀ = q i₀ * q₀ i := by linear_combination hsub
  simp only [Pi.smul_apply, smul_eq_mul, s, div_mul_eq_mul_div, eq_div_iff hi₀]
  exact hmul_eq

private theorem eval_smul_homogeneous {m e : ℕ}
    {f : MvPolynomial (Fin (m + 1)) ℂ} (hf : f.IsHomogeneous e)
    (c : ℂ) (z : Fin (m + 1) → ℂ) :
    MvPolynomial.eval (c • z) f = c ^ e * MvPolynomial.eval z f := by
  rw [f.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : (Finsupp.weight 1) d = e := hf (MvPolynomial.mem_support_iff.mp hd)
  have hsum : ∑ i ∈ d.support, d i = e := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
  simp only [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, Finsupp.prod]
  have hprod : (∏ i ∈ d.support, (c * z i) ^ d i) = c ^ e * ∏ i ∈ d.support, z i ^ d i := by
    calc
      (∏ i ∈ d.support, (c * z i) ^ d i)
          = ∏ i ∈ d.support, (c ^ d i * z i ^ d i) :=
            Finset.prod_congr rfl fun i _ => mul_pow c (z i) (d i)
      _ = (∏ i ∈ d.support, c ^ d i) * ∏ i ∈ d.support, z i ^ d i := Finset.prod_mul_distrib
      _ = c ^ (∑ i ∈ d.support, d i) * ∏ i ∈ d.support, z i ^ d i := by rw [Finset.prod_pow_eq_pow_sum]
      _ = c ^ e * ∏ i ∈ d.support, z i ^ d i := by rw [hsum]
  rw [hprod]; ring

private theorem contDiff_eval_mvPoly_complex {σ : Type*} [Fintype σ] (f : MvPolynomial σ ℂ) :
    ContDiff ℂ (⊤ : ℕ∞) (fun z : σ → ℂ => MvPolynomial.eval z f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h : (fun z : σ → ℂ => MvPolynomial.eval z (MvPolynomial.C a)) = fun _ => a := by
      funext z; simp only [MvPolynomial.eval_C]
    rw [h]; exact contDiff_const
  | add p q hp hq =>
    have h : (fun z : σ → ℂ => MvPolynomial.eval z (p + q)) =
        fun z => MvPolynomial.eval z p + MvPolynomial.eval z q := by
      funext z; exact map_add (MvPolynomial.eval z) p q
    rw [h]; exact hp.add hq
  | mul_X p i hp =>
    have h : (fun z : σ → ℂ => MvPolynomial.eval z (p * MvPolynomial.X i)) =
        fun z => MvPolynomial.eval z p * z i := by
      funext z; simp only [map_mul, MvPolynomial.eval_X]
    rw [h]; exact hp.mul (contDiff_apply ℂ ℂ i)

private theorem contDiff_eval_mvPoly_real {σ : Type*} [Fintype σ] (f : MvPolynomial σ ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : σ → ℂ => MvPolynomial.eval z f) :=
  (contDiff_eval_mvPoly_complex f).restrict_scalars ℝ

private theorem contDiffAt_finset_sum_complex {α ι : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (s : Finset ι) (x : α) (f : ι → α → ℂ) (hf : ∀ i ∈ s, ContDiffAt ℝ (⊤ : ℕ∞) (f i) x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => ∑ i ∈ s, f i y) x := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact contDiffAt_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem contDiffAt_projPt {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (projPt : (Fin (n + 1) → ℂ) → HSpace n) z := by
  have hden_ne : (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := normSum_ne_zero hz
  have hden : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Fin (n + 1) → ℂ => ∑ j : Fin (n + 1), w j * star (w j)) z :=
    contDiffAt_finset_sum_complex Finset.univ z (fun j w => w j * star (w j)) fun j _ =>
      ((contDiff_apply ℝ ℂ j).contDiffAt).mul
        (Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ j)).contDiffAt
  have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Fin (n + 1) → ℂ => (∑ j : Fin (n + 1), w j * star (w j))⁻¹) z :=
    (contDiffAt_inv (𝕜 := ℝ) hden_ne).comp z hden
  rw [contDiffAt_pi]
  intro ij
  change ContDiffAt ℝ (⊤ : ℕ∞)
    (fun w : Fin (n + 1) → ℂ => (w ij.1 * star (w ij.2)) * (∑ j : Fin (n + 1), w j * star (w j))⁻¹) z
  exact (((contDiff_apply ℝ ℂ ij.1).contDiffAt).mul
    (Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ ij.2)).contDiffAt).mul hinv

private theorem exists_diag_ne_zero_of_projPt {m : ℕ} {z : Fin (m + 1) → ℂ} (hz : z ≠ 0) :
    ∃ t : Fin (m + 1), projPt z (t, t) ≠ 0 := by
  have hden : (∑ j : Fin (m + 1), z j * star (z j)) ≠ 0 := normSum_ne_zero hz
  have htr : (∑ t : Fin (m + 1), projPt z (t, t)) = 1 := by
    simp only [projPt, ← Finset.sum_div]
    exact div_self hden
  by_contra h
  have hall : ∀ t : Fin (m + 1), projPt z (t, t) = 0 :=
    fun t => Classical.not_not.mp fun hne => h ⟨t, hne⟩
  simp only [hall, Finset.sum_const_zero] at htr
  exact zero_ne_one htr

private theorem projPt_col_lift {m : ℕ} {z : Fin (m + 1) → ℂ} (hz : z ≠ 0)
    {t : Fin (m + 1)} (ht : projPt z (t, t) ≠ 0) :
    ∃ α : ℂ, α ≠ 0 ∧ (fun l : Fin (m + 1) => projPt z (l, t)) = α • z := by
  have hden : (∑ j : Fin (m + 1), z j * star (z j)) ≠ 0 := normSum_ne_zero hz
  have hzt : z t ≠ 0 := by
    intro h0; apply ht; simp [projPt, h0]
  let α : ℂ := star (z t) / (∑ j : Fin (m + 1), z j * star (z j))
  refine ⟨α, div_ne_zero (star_ne_zero.mpr hzt) hden, funext fun l => ?_⟩
  simp only [projPt, Pi.smul_apply, smul_eq_mul, α]
  ring

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem isCompact_of_projAlg {m : ℕ} {Z : Set (HSpace m)} (hZ : ProjAlg m Z) :
    IsCompact Z := by
  obtain ⟨E, hEhom, hEiff⟩ := hZ
  let S : Set (Fin (m + 1) → ℂ) :=
    {z | (∑ j : Fin (m + 1), ‖z j‖ ^ 2) = 1} ∩
      ⋂ f ∈ E, {z | MvPolynomial.eval z f = 0}
  let box : Set (Fin (m + 1) → ℂ) :=
    Set.pi Set.univ (fun _ : Fin (m + 1) => Metric.closedBall (0 : ℂ) 1)
  have hbox_compact : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hS_sub : S ⊆ box := by
    intro z hz i _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z i‖ ^ 2 ≤ 1 := by
      rw [← hz.1]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖z j‖) (Finset.mem_univ i)
    nlinarith [norm_nonneg (z i)]
  have hS_closed : IsClosed S := by
    refine (isClosed_eq ?_ continuous_const).inter
      (isClosed_biInter fun f _ =>
        isClosed_eq (contDiff_eval_mvPoly_complex f).continuous continuous_const)
    exact continuous_finset_sum_real Finset.univ (fun j (z : Fin (m + 1) → ℂ) => ‖z j‖ ^ 2)
      fun j _ => (continuous_norm.comp (continuous_apply j)).pow 2
  have hS_compact : IsCompact S := hbox_compact.of_isClosed_subset hS_closed hS_sub
  let q : (Fin (m + 1) → ℂ) → HSpace m := fun z ij => z ij.1 * star (z ij.2)
  have hq_cont : Continuous q :=
    continuous_pi fun ij =>
      (continuous_apply ij.1).mul (continuous_star.comp (continuous_apply ij.2))
  have hq_eq : ∀ z ∈ S, projPt z = q z := by
    intro z hz
    have hden : (∑ j : Fin (m + 1), z j * star (z j)) = 1 := by
      have h1 : (∑ j : Fin (m + 1), z j * star (z j)) =
          ((∑ j : Fin (m + 1), ‖z j‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [mul_star_eq_ofReal_norm_sq]; push_cast; rfl
      rw [h1, hz.1, Complex.ofReal_one]
    funext ij; simp only [projPt, hden, div_one, q]
  have himg : q '' S = Z := by
    ext x
    constructor
    · rintro ⟨z, hzS, rfl⟩
      rw [← hq_eq z hzS]
      have hz_ne : z ≠ 0 := by
        intro h0; have := hzS.1; simp [h0] at this
      exact (hEiff _).mpr ⟨z, hz_ne, rfl, fun f hf => (Set.mem_iInter₂.mp hzS.2) f hf⟩
    · intro hxZ
      obtain ⟨z, hz_ne, rfl, hz_eq⟩ := (hEiff x).mp hxZ
      have hpos : 0 < ∑ j : Fin (m + 1), ‖z j‖ ^ 2 := by
        obtain ⟨i₀, hi₀⟩ : ∃ i, z i ≠ 0 := by
          by_contra h; exact hz_ne (funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩)
        exact Finset.sum_pos' (fun j _ => sq_nonneg _)
          ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
      let r : ℝ := Real.sqrt (∑ j : Fin (m + 1), ‖z j‖ ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      let c : ℂ := ((r⁻¹ : ℝ) : ℂ)
      have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hr_pos.ne')
      have hwS : c • z ∈ S := by
        refine ⟨?_, Set.mem_iInter₂.mpr fun f hf => ?_⟩
        · change (∑ j : Fin (m + 1), ‖c * z j‖ ^ 2) = 1
          have hmul : (∑ j : Fin (m + 1), ‖c * z j‖ ^ 2) =
              r⁻¹ ^ 2 * ∑ j : Fin (m + 1), ‖z j‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
              mul_pow]
          rw [hmul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
        · obtain ⟨e, he⟩ := hEhom f hf
          change MvPolynomial.eval (c • z) f = 0
          rw [eval_smul_homogeneous he c z, hz_eq f hf, mul_zero]
      exact ⟨c • z, hwS, by rw [← hq_eq _ hwS, projPt_smul hc_ne]⟩
  rw [← himg]
  exact hS_compact.image hq_cont

private theorem exists_smooth_extension {m n : ℕ} {Z : Set (HSpace m)} {F : C(HSpace m, HSpace n)}
    (hZalg : ProjAlg m Z)
    (hReg : ∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (T : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℂ),
        (∀ i, (T i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (T i)) ≠ 0 ∧
        ∀ w : Fin (m + 1) → ℂ, w ≠ 0 → projPt w ∈ Z →
          (fun i => MvPolynomial.eval w (T i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (T i)) = F (projPt w)) :
    ∃ G : HSpace m → HSpace n, ContDiff ℝ (⊤ : ℕ∞) G ∧ ∀ x ∈ Z, G x = F x := by
  by_cases hne : Z.Nonempty
  · have hZcomp : IsCompact Z := isCompact_of_projAlg hZalg
    have hloc : ∀ x : Z, ∃ (U : Set (HSpace m)) (Φ : HSpace m → HSpace n),
        IsOpen U ∧ x.1 ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) Φ U ∧ ∀ q ∈ Z ∩ U, Φ q = F q := by
      intro ⟨x, hxZ⟩
      obtain ⟨_, _, hxiff⟩ := hZalg
      obtain ⟨z, hz_ne, hpx, _⟩ := (hxiff x).mp hxZ
      obtain ⟨t, ht⟩ := exists_diag_ne_zero_of_projPt hz_ne
      rw [hpx] at ht
      obtain ⟨e, T, hThom, hTz_ne, hTeq⟩ := hReg z hz_ne (hpx.symm ▸ hxZ)
      let Ψ : HSpace m → Fin (n + 1) → ℂ := fun q i => MvPolynomial.eval (fun l => q (l, t)) (T i)
      let U : Set (HSpace m) := {q | q (t, t) ≠ 0 ∧ Ψ q ≠ 0}
      let Φ : HSpace m → HSpace n := fun q => projPt (Ψ q)
      have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ := by
        rw [contDiff_pi]
        intro i
        exact (contDiff_eval_mvPoly_real (T i)).comp
          (contDiff_pi.mpr fun l => contDiff_apply ℝ ℂ (l, t))
      have hU_open : IsOpen U :=
        (isOpen_ne.preimage (continuous_apply (t, t))).inter
          (isOpen_ne.preimage hΨ_smooth.continuous)
      have hxU : x ∈ U := by
        refine ⟨ht, ?_⟩
        obtain ⟨α, hα_ne, hcol⟩ := projPt_col_lift hz_ne (by rwa [hpx])
        rw [hpx] at hcol
        have hΨx : Ψ x = α ^ e • (fun i => MvPolynomial.eval z (T i)) := by
          funext i
          simp only [Ψ, hcol, Pi.smul_apply, smul_eq_mul]
          exact eval_smul_homogeneous (hThom i) α z
        rw [hΨx]
        intro h0
        apply hTz_ne
        funext i
        have := congrFun h0 i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero e hα_ne)
      have hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Φ U := by
        intro q hq
        exact ((contDiffAt_projPt hq.2).comp q hΨ_smooth.contDiffAt).contDiffWithinAt
      have hΦ_eq : ∀ q ∈ Z ∩ U, Φ q = F q := by
        intro q ⟨hqZ, hq_diag, hq_Ψ⟩
        obtain ⟨w, hw_ne, hpw, _⟩ := (hxiff q).mp hqZ
        obtain ⟨α, hα_ne, hcol⟩ := projPt_col_lift hw_ne (by rwa [hpw])
        rw [hpw] at hcol
        have hΨq : Ψ q = α ^ e • (fun i => MvPolynomial.eval w (T i)) := by
          funext i
          simp only [Ψ, hcol, Pi.smul_apply, smul_eq_mul]
          exact eval_smul_homogeneous (hThom i) α w
        have hTw_ne : (fun i => MvPolynomial.eval w (T i)) ≠ 0 := by
          intro h0
          apply hq_Ψ
          rw [hΨq, h0, smul_zero]
        have hproj : projPt (Ψ q) = projPt (fun i => MvPolynomial.eval w (T i)) := by
          rw [hΨq]
          exact projPt_smul (pow_ne_zero e hα_ne)
        change projPt (Ψ q) = F q
        rw [hproj, hTeq w hw_ne (hpw.symm ▸ hqZ) hTw_ne, hpw]
      exact ⟨U, Φ, hU_open, hxU, hΦ_sm, hΦ_eq⟩
    choose U Φ hU_open hxU hΦ_sm hΦ_eq using hloc
    have hr_ex : ∀ a : Z, ∃ r : ℝ, 0 < r ∧
        Metric.closedBall (toEuc m a.1) (2 * r) ⊆ toEuc m '' U a := by
      intro a
      have hopen' : IsOpen (toEuc m '' U a) := (toEuc m).toHomeomorph.isOpenMap _ (hU_open a)
      have hmem' : toEuc m a.1 ∈ toEuc m '' U a := ⟨a.1, hxU a, rfl⟩
      obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen' _ hmem'
      refine ⟨ε / 3, by positivity, fun v hv => hball ?_⟩
      rw [Metric.mem_ball]
      have hd := Metric.mem_closedBall.mp hv
      linarith
    choose r hr_pos hr_sub using hr_ex
    have hZ'_comp : IsCompact (toEuc m '' Z) := hZcomp.image (toEuc m).continuous
    have hcov : toEuc m '' Z ⊆ ⋃ a : Z, Metric.ball (toEuc m a.1) (r a) := by
      rintro _ ⟨x, hxZ, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨x, hxZ⟩, Metric.mem_ball_self (hr_pos ⟨x, hxZ⟩)⟩
    obtain ⟨A, hA_cov⟩ := hZ'_comp.elim_finite_subcover
      (fun a : Z => Metric.ball (toEuc m a.1) (r a))
      (fun _ => Metric.isOpen_ball) hcov
    let bump : Z → ContDiffBump (0 : Euc m) := fun a =>
      { rIn := r a, rOut := 2 * r a, rIn_pos := hr_pos a, rIn_lt_rOut := by linarith [hr_pos a] }
    let χ : Z → HSpace m → ℝ := fun a q => bump a (toEuc m q - toEuc m a.1)
    have hχ_sm : ∀ a : Z, ContDiff ℝ (⊤ : ℕ∞) (χ a) := fun a =>
      (bump a).contDiff.comp ((toEuc m).contDiff.sub contDiff_const)
    have hχ_nonneg : ∀ a q, 0 ≤ χ a q := fun a q => (bump a).nonneg
    have hχ_zero_out : ∀ a q, q ∉ U a → χ a q = 0 := by
      intro a q hqU
      by_contra hne0
      have hlt : dist (toEuc m q - toEuc m a.1) 0 < 2 * r a := by
        by_contra hge
        push Not at hge
        exact hne0 ((bump a).zero_of_le_dist hge)
      have hcb : toEuc m q ∈ Metric.closedBall (toEuc m a.1) (2 * r a) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        rw [dist_zero_right] at hlt
        exact hlt.le
      obtain ⟨q', hq'U, hq'eq⟩ := hr_sub a hcb
      have : q' = q := (toEuc m).injective hq'eq
      exact hqU (this ▸ hq'U)
    have hχ_tsupp : ∀ a : Z, tsupport (χ a) ⊆ U a := by
      intro a q hq
      have hmem : toEuc m q ∈ Metric.closedBall (toEuc m a.1) (2 * r a) := by
        by_contra hout
        have hopen_out : IsOpen ((toEuc m) ⁻¹' (Metric.closedBall (toEuc m a.1) (2 * r a))ᶜ) :=
          Metric.isClosed_closedBall.isOpen_compl.preimage (toEuc m).continuous
        have hdisj : Disjoint (Function.support (χ a))
            ((toEuc m) ⁻¹' (Metric.closedBall (toEuc m a.1) (2 * r a))ᶜ) := by
          rw [Set.disjoint_left]
          intro y hy hyout
          apply hy
          apply (bump a).zero_of_le_dist
          rw [dist_zero_right, ← dist_eq_norm]
          exact le_of_not_ge (by simpa [Metric.mem_closedBall] using hyout)
        have hnot : q ∉ closure (Function.support (χ a)) := by
          intro hcl
          obtain ⟨y, hy_out, hy_supp⟩ := mem_closure_iff.mp hcl _ hopen_out hout
          exact Set.disjoint_left.mp hdisj hy_supp hy_out
        exact hnot hq
      obtain ⟨q', hq'U, hq'eq⟩ := hr_sub a hmem
      exact (toEuc m).injective hq'eq ▸ hq'U
    let H : Z → HSpace m → HSpace n := fun a q => if q ∈ U a then χ a q • Φ a q else 0
    have hH_sm : ∀ a : Z, ContDiff ℝ (⊤ : ℕ∞) (H a) := by
      intro a
      rw [contDiff_iff_contDiffAt]
      intro q
      by_cases hq : q ∈ U a
      · have hsm : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => χ a y • Φ a y) q :=
          (hχ_sm a).contDiffAt.smul ((hΦ_sm a).contDiffAt ((hU_open a).mem_nhds hq))
        refine hsm.congr_of_eventuallyEq ?_
        filter_upwards [(hU_open a).mem_nhds hq] with y hy
        simp [H, hy]
      · have hnot : q ∈ (tsupport (χ a))ᶜ := fun hmem => hq (hχ_tsupp a hmem)
        have hopen_c : IsOpen (tsupport (χ a))ᶜ := (isClosed_tsupport (χ a)).isOpen_compl
        refine contDiffAt_const (c := (0 : HSpace n)) |>.congr_of_eventuallyEq ?_
        filter_upwards [hopen_c.mem_nhds hnot] with y hy
        have h0 : χ a y = 0 := image_eq_zero_of_notMem_tsupport hy
        by_cases hyU : y ∈ U a <;> simp [H, hyU, h0]
    let χ_tot : HSpace m → ℝ := fun q => ∑ a ∈ A, χ a q
    have hχ_tot_sm : ContDiff ℝ (⊤ : ℕ∞) χ_tot :=
      ContDiff.sum fun a _ => hχ_sm a
    let b0 : ContDiffBump (0 : ℝ) :=
      { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
    let denom : HSpace m → ℝ := fun q => b0 (χ_tot q) + χ_tot q
    have hdenom_sm : ContDiff ℝ (⊤ : ℕ∞) denom :=
      (b0.contDiff.comp hχ_tot_sm).add hχ_tot_sm
    have hdenom_pos : ∀ q : HSpace m, 0 < denom q := by
      intro q
      have hnn : 0 ≤ χ_tot q := Finset.sum_nonneg fun a _ => hχ_nonneg a q
      by_cases h0 : χ_tot q = 0
      · have hb1 : b0 0 = 1 := b0.one_of_mem_closedBall (by simp [b0])
        simp [denom, h0, hb1]
      · have hpos : 0 < χ_tot q := lt_of_le_of_ne hnn (Ne.symm h0)
        linarith [b0.nonneg (x := χ_tot q)]
    let G : HSpace m → HSpace n := fun q => (denom q)⁻¹ • ∑ a ∈ A, H a q
    have hG_sm : ContDiff ℝ (⊤ : ℕ∞) G :=
      (hdenom_sm.inv fun q => (hdenom_pos q).ne').smul (ContDiff.sum fun a _ => hH_sm a)
    have hG_eq : ∀ q ∈ Z, G q = F q := by
      intro q hqZ
      have hsum_H : (∑ a ∈ A, H a q) = χ_tot q • F q := by
        calc
          (∑ a ∈ A, H a q) = ∑ a ∈ A, χ a q • F q := by
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases hqU : q ∈ U a
            · simp [H, hqU, hΦ_eq a q ⟨hqZ, hqU⟩]
            · simp [H, hqU, hχ_zero_out a q hqU]
          _ = χ_tot q • F q := by rw [← Finset.sum_smul]
      have hq_mem : toEuc m q ∈ ⋃ a ∈ A, Metric.ball (toEuc m a.1) (r a) :=
        hA_cov ⟨q, hqZ, rfl⟩
      obtain ⟨a₀, ha₀A, hqa₀⟩ := Set.mem_iUnion₂.mp hq_mem
      have hχ1 : χ a₀ q = 1 := (bump a₀).one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
        exact (Metric.mem_ball.mp hqa₀).le)
      have htot_ge : 1 ≤ χ_tot q := by
        calc
          (1 : ℝ) = χ a₀ q := hχ1.symm
          _ ≤ ∑ a ∈ A, χ a q :=
            Finset.single_le_sum (fun a _ => hχ_nonneg a q) ha₀A
      have hb0_zero : b0 (χ_tot q) = 0 := b0.zero_of_le_dist (by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact htot_ge)
      have htot_ne : χ_tot q ≠ 0 := by linarith
      simp only [G, hsum_H, denom, hb0_zero, zero_add, smul_smul, inv_mul_cancel₀ htot_ne, one_smul]
    exact ⟨G, hG_sm, hG_eq⟩
  · refine ⟨fun _ => 0, contDiff_const, fun x hx => False.elim (hne ⟨x, hx⟩)⟩

private theorem differentiableOn_eval_mvPoly {h : ℕ} {V : Set (HChartSpace h)}
    {g : HChartSpace h → Fin (m + 1) → ℂ} (hg : DifferentiableOn ℂ g V)
    (P : MvPolynomial (Fin (m + 1)) ℂ) :
    DifferentiableOn ℂ (fun τ => MvPolynomial.eval (g τ) P) V := by
  have hd : Differentiable ℂ (fun z : Fin (m + 1) → ℂ => MvPolynomial.eval z P) :=
    (contDiff_eval_mvPoly_complex P).differentiable (by decide)
  exact hd.comp_differentiableOn hg

private theorem dehomog_injective {n d : ℕ} {W : Set (HChartSpace d)}
    {p : HChartSpace d → Fin (n + 1) → ℂ} {u : HChartSpace d} {k₀ : Fin (n + 1)}
    (hW : IsOpen W) (hu : u ∈ W) (hp : DifferentiableOn ℂ p W) (hpk : p u k₀ ≠ 0)
    (hinj : Function.Injective (fderiv ℝ (fun t => projPt (p t)) u)) :
    Function.Injective (fderiv ℂ (fun t j => p t j / p t k₀) u) := by
  let Φ : HChartSpace d → Fin (n + 1) → ℂ := fun t j => p t j / p t k₀
  have hpu : DifferentiableAt ℂ p u := hp.differentiableAt (hW.mem_nhds hu)
  have hΦ_diff : DifferentiableAt ℂ Φ u := by
    rw [differentiableAt_pi]
    intro j
    have hj : DifferentiableAt ℂ (fun t => p t j) u := differentiableAt_pi.mp hpu j
    have hk : DifferentiableAt ℂ (fun t => p t k₀) u := differentiableAt_pi.mp hpu k₀
    exact hj.mul (hk.inv hpk)
  have hΦ_ne : Φ u ≠ 0 := by
    intro h0
    have := congrFun h0 k₀
    simp only [Φ, div_self hpk, Pi.zero_apply] at this
    exact one_ne_zero this
  have hne_ev : ∀ᶠ t in 𝓝 u, p t k₀ ≠ 0 :=
    (differentiableAt_pi.mp hpu k₀).continuousAt.eventually_ne hpk
  have heq_ev : (fun t => projPt (p t)) =ᶠ[𝓝 u] (fun t => projPt (Φ t)) := by
    filter_upwards [hne_ev] with t ht
    have hpt : p t = p t k₀ • Φ t := by
      funext j
      simp only [Φ, Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ ht]
    rw [hpt, projPt_smul ht]
  have hf_eq : fderiv ℝ (fun t => projPt (p t)) u =
      (fderiv ℝ (projPt : (Fin (n + 1) → ℂ) → HSpace n) (Φ u)).comp
        (fderiv ℝ Φ u) := by
    have hcomp := (contDiffAt_projPt hΦ_ne).differentiableAt (by simp) |>.hasFDerivAt.comp u
      (hΦ_diff.restrictScalars ℝ).hasFDerivAt
    exact (heq_ev.fderiv_eq).trans hcomp.fderiv
  intro v₁ v₂ hv
  apply hinj
  rw [hf_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hr : fderiv ℝ Φ u = (fderiv ℂ Φ u).restrictScalars ℝ :=
    hΦ_diff.fderiv_restrictScalars ℝ
  rw [hr]
  change fderiv ℝ (projPt : (Fin (n + 1) → ℂ) → HSpace n) (Φ u) (fderiv ℂ Φ u v₁) =
    fderiv ℝ (projPt : (Fin (n + 1) → ℂ) → HSpace n) (Φ u) (fderiv ℂ Φ u v₂)
  rw [hv]

theorem regular_morphism_smooth_extension :
    OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H2_R1.H2 := by
  intro n d X hX m h Z hZ F hFX hReg
  obtain ⟨Gfun, hGsm, hGeq⟩ := exists_smooth_extension hZ.1 hReg
  let G : C(HSpace m, HSpace n) := ⟨Gfun, hGsm.continuous⟩
  refine ⟨G, ?_, hGeq, fun l => hGsm.of_le (mod_cast le_top), ?_⟩
  · intro x hx
    change Gfun x ∈ X
    rw [hGeq x hx]
    exact hFX hx
  · intro V g hg y hy
    obtain ⟨hV_open, hg_hol, hg_prop⟩ := hg
    obtain ⟨hgy_ne, hgy_Z⟩ := hg_prop y hy
    let x : HSpace m := projPt (g y)
    obtain ⟨e, T, hThom, hT_ne, hT_eq⟩ := hReg (g y) hgy_ne hgy_Z
    let gtilde : HChartSpace h → Fin (n + 1) → ℂ :=
      fun τ i => MvPolynomial.eval (g τ) (T i)
    have hgt_hol : DifferentiableOn ℂ gtilde V :=
      differentiableOn_pi.mpr fun i => differentiableOn_eval_mvPoly hg_hol (T i)
    have hgt_ne_y : gtilde y ≠ 0 := hT_ne
    have hFx_X : F x ∈ X := hFX hgy_Z
    obtain ⟨W, VX, p, hXmap, hp_hol, hVX_open, hFx_VX, hW_img, hhX_cont, hhX_left, hp_inj⟩ :=
      hX.2.2 (F x) hFx_X
    obtain ⟨hW_open, hp_diff, hp_prop⟩ := hp_hol
    have hFx_inter : F x ∈ X ∩ VX := ⟨hFx_X, hFx_VX⟩
    rw [← hW_img] at hFx_inter
    obtain ⟨u, huW, hpu_eq⟩ := hFx_inter
    have hgt_proj_y : projPt (gtilde y) = F x := hT_eq (g y) hgy_ne hgy_Z hgt_ne_y
    have hpu_proj : projPt (p u) = projPt (gtilde y) := hpu_eq.trans hgt_proj_y.symm
    obtain ⟨hpu_ne, _⟩ := hp_prop u huW
    have hex_k0 : ∃ k₀ : Fin (n + 1), p u k₀ ≠ 0 := by
      by_contra hall
      exact hpu_ne (funext fun i => Classical.not_not.mp fun hi => hall ⟨i, hi⟩)
    obtain ⟨k₀, hpk0⟩ := hex_k0
    obtain ⟨s0, hs0_ne, hgt_smul⟩ := exists_smul_of_projPt_eq hgt_ne_y hpu_ne hpu_proj.symm
    have hgt_k0 : gtilde y k₀ ≠ 0 := by
      rw [hgt_smul]; exact mul_ne_zero hs0_ne hpk0
    let Φhol : HChartSpace d → Fin (n + 1) → ℂ := fun u' j => p u' j / p u' k₀
    let Ψhol : HChartSpace h → Fin (n + 1) → ℂ := fun τ j => gtilde τ j / gtilde τ k₀
    have hpu_diff : DifferentiableAt ℂ p u := hp_diff.differentiableAt (hW_open.mem_nhds huW)
    have hΦ_diff_u : DifferentiableAt ℂ Φhol u := by
      rw [differentiableAt_pi]
      intro j
      have hj : DifferentiableAt ℂ (fun t => p t j) u := differentiableAt_pi.mp hpu_diff j
      have hk : DifferentiableAt ℂ (fun t => p t k₀) u := differentiableAt_pi.mp hpu_diff k₀
      exact hj.mul (hk.inv hpk0)
    have hDΦ_inj : Function.Injective (fderiv ℂ Φhol u) :=
      dehomog_injective hW_open huW hp_diff hpk0 (hp_inj u huW)
    obtain ⟨πlin, hπ_left⟩ := (fderiv ℂ Φhol u).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hDΦ_inj)
    let πC : (Fin (n + 1) → ℂ) →L[ℂ] HChartSpace d := πlin.toContinuousLinearMap
    let fC : HChartSpace d → HChartSpace d := fun u' => πC (Φhol u')
    have hfC_has : HasFDerivAt fC (ContinuousLinearMap.id ℂ (HChartSpace d)) u := by
      have hc := πC.hasFDerivAt.comp u hΦ_diff_u.hasFDerivAt
      have heq_clm : πC.comp (fderiv ℂ Φhol u) = ContinuousLinearMap.id ℂ (HChartSpace d) := by
        apply ContinuousLinearMap.ext
        intro v
        exact DFunLike.congr_fun hπ_left v
      rwa [heq_clm] at hc
    let uLoc : HChartSpace h → HChartSpace d := fun τ => hXmap (projPt (gtilde τ))
    have huLoc_y : uLoc y = u := by
      change hXmap (projPt (gtilde y)) = u
      rw [hgt_proj_y, ← hpu_eq, hhX_left u huW]
    have hgt_ne_ev : ∀ᶠ τ in 𝓝 y, gtilde τ ≠ 0 :=
      (hgt_hol.differentiableAt (hV_open.mem_nhds hy)).continuousAt.eventually_ne hgt_ne_y
    have hproj_gt_cont : ContinuousAt (fun τ => projPt (gtilde τ)) y :=
      (contDiffAt_projPt hgt_ne_y).continuousAt.comp
        (hgt_hol.differentiableAt (hV_open.mem_nhds hy)).continuousAt
    have hproj_gt_in_X : ∀ᶠ τ in 𝓝 y, projPt (gtilde τ) ∈ X ∩ VX := by
      have hVX_ev : ∀ᶠ τ in 𝓝 y, projPt (gtilde τ) ∈ VX :=
        hproj_gt_cont.eventually (hVX_open.mem_nhds (by change projPt (gtilde y) ∈ VX; rwa [hgt_proj_y]))
      filter_upwards [hV_open.mem_nhds hy, hgt_ne_ev, hVX_ev] with τ hτV hτ_ne hτVX
      refine ⟨?_, hτVX⟩
      obtain ⟨_, hτZ⟩ := hg_prop τ hτV
      rw [hT_eq (g τ) (hg_prop τ hτV).1 hτZ hτ_ne]
      exact hFX hτZ
    have huLoc_tendsto : Tendsto uLoc (𝓝 y) (𝓝 u) := by
      rw [← huLoc_y]
      have hhX_at : ContinuousWithinAt hXmap (X ∩ VX) (projPt (gtilde y)) :=
        hhX_cont _ (by rw [hgt_proj_y]; exact ⟨hFx_X, hFx_VX⟩)
      exact hhX_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hproj_gt_cont hproj_gt_in_X)
    have huLoc_prop : ∀ᶠ τ in 𝓝 y, uLoc τ ∈ W ∧ projPt (p (uLoc τ)) = projPt (gtilde τ) := by
      filter_upwards [hproj_gt_in_X] with τ hτ
      have hτ_img : projPt (gtilde τ) ∈ (fun t => projPt (p t)) '' W := by rwa [hW_img]
      rcases hτ_img with ⟨u', hu'W, hu'eq⟩
      have heq_u : uLoc τ = u' := by
        change hXmap (projPt (gtilde τ)) = u'
        rw [← hu'eq, hhX_left u' hu'W]
      rw [heq_u]
      exact ⟨hu'W, hu'eq⟩
    have hpk0_ev : ∀ᶠ τ in 𝓝 y, p (uLoc τ) k₀ ≠ 0 :=
      huLoc_tendsto.eventually ((differentiableAt_pi.mp hpu_diff k₀).continuousAt.eventually_ne hpk0)
    have hgtk0_ev : ∀ᶠ τ in 𝓝 y, gtilde τ k₀ ≠ 0 :=
      (differentiableAt_pi.mp
        (hgt_hol.differentiableAt (hV_open.mem_nhds hy)) k₀).continuousAt.eventually_ne hgt_k0
    let gC : HChartSpace h → HChartSpace d := fun τ => πC (Ψhol τ)
    have hfC_uLoc_ev : (fun τ => fC (uLoc τ)) =ᶠ[𝓝 y] gC := by
      filter_upwards [huLoc_prop, hgt_ne_ev, hpk0_ev, hgtk0_ev] with τ
        ⟨hτW, hτproj⟩ hτgt hτpk hτgk
      have hpτ_ne : p (uLoc τ) ≠ 0 := (hp_prop (uLoc τ) hτW).1
      obtain ⟨s, hs_ne, hs_eq⟩ := exists_smul_of_projPt_eq hpτ_ne hτgt hτproj
      have hΦΨ : Φhol (uLoc τ) = Ψhol τ := by
        funext j
        have hj : p (uLoc τ) j = s * gtilde τ j := congrFun hs_eq j
        have hk : p (uLoc τ) k₀ = s * gtilde τ k₀ := congrFun hs_eq k₀
        simp only [Φhol, Ψhol, hj, hk, mul_div_mul_left _ _ hs_ne]
      simp [fC, gC, hΦΨ]
    have hΨ_diff_y : DifferentiableAt ℂ Ψhol y := by
      rw [differentiableAt_pi]
      intro j
      have hgy := hgt_hol.differentiableAt (hV_open.mem_nhds hy)
      have hj : DifferentiableAt ℂ (fun τ => gtilde τ j) y := differentiableAt_pi.mp hgy j
      have hk : DifferentiableAt ℂ (fun τ => gtilde τ k₀) y := differentiableAt_pi.mp hgy k₀
      exact hj.mul (hk.inv hgt_k0)
    have hgC_diff_y : DifferentiableAt ℂ gC y := πC.differentiableAt.comp y hΨ_diff_y
    have hπΨ_y : gC y = fC u := by
      have hΦΨy : Φhol u = Ψhol y := by
        funext j
        have hj : gtilde y j = s0 * p u j := congrFun hgt_smul j
        have hk : gtilde y k₀ = s0 * p u k₀ := congrFun hgt_smul k₀
        simp only [Φhol, Ψhol, hj, hk, mul_div_mul_left _ _ hs0_ne]
      simp [fC, gC, hΦΨy]
    have hfC_o : (fun x => fC x - fC u - (x - u)) =o[𝓝 u] (fun x => x - u) :=
      hfC_has.isLittleO
    have hfC_lip : ∀ᶠ x in 𝓝 u, ‖x - u‖ ≤ 2 * ‖fC x - fC u‖ := by
      have hb := hfC_o.bound (by norm_num : (0 : ℝ) < 1 / 2)
      filter_upwards [hb] with x hx
      have htri : ‖x - u‖ - ‖fC x - fC u‖ ≤ ‖fC x - fC u - (x - u)‖ := by
        have h1 : ‖x - u‖ ≤ ‖(x - u) - (fC x - fC u)‖ + ‖fC x - fC u‖ := by
          simpa only [sub_add_cancel] using norm_add_le ((x - u) - (fC x - fC u)) (fC x - fC u)
        rw [norm_sub_rev (x - u) (fC x - fC u)] at h1
        linarith
      linarith
    have huLoc_bigO : (fun τ => uLoc τ - u) =O[𝓝 y] (fun τ => τ - y) := by
      have hg_bigO : (fun τ => gC τ - gC y) =O[𝓝 y] (fun τ => τ - y) :=
        hgC_diff_y.hasFDerivAt.isBigO_sub
      have hbound : (fun τ => uLoc τ - u) =O[𝓝 y] (fun τ => gC τ - gC y) := by
        refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
        filter_upwards [huLoc_tendsto.eventually hfC_lip, hfC_uLoc_ev] with τ hτ hfeq
        rw [hfeq, ← hπΨ_y] at hτ
        exact hτ
      exact hbound.trans hg_bigO
    have hcomp_o : (fun τ => gC τ - gC y - (uLoc τ - u)) =o[𝓝 y] (fun τ => τ - y) := by
      have h1 : (fun τ => fC (uLoc τ) - fC u - (uLoc τ - u)) =o[𝓝 y] (fun τ => uLoc τ - u) :=
        hfC_o.comp_tendsto huLoc_tendsto
      have h2 : (fun τ => fC (uLoc τ) - fC u - (uLoc τ - u)) =o[𝓝 y] (fun τ => τ - y) :=
        h1.trans_isBigO huLoc_bigO
      refine h2.congr' ?_ EventuallyEq.rfl
      filter_upwards [hfC_uLoc_ev] with τ hfeq
      rw [hfeq, ← hπΨ_y]
    have huLoc_has : HasFDerivAt uLoc (fderiv ℂ gC y) y := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hg_zero : (fun h => gC (y + h) - gC y - fderiv ℂ gC y h) =o[𝓝 0] id :=
        hasFDerivAt_iff_isLittleO_nhds_zero.mp hgC_diff_y.hasFDerivAt
      have hc_zero : (fun h => gC (y + h) - gC y - (uLoc (y + h) - u)) =o[𝓝 0] id := by
        have ht : Tendsto (fun h : HChartSpace h => y + h) (𝓝 0) (𝓝 y) := by
          simpa using (tendsto_const_nhds.add tendsto_id : Tendsto (fun h => y + h) (𝓝 0) (𝓝 (y + 0)))
        have hcomp : (fun h => gC (y + h) - gC y - (uLoc (y + h) - u)) =o[𝓝 0] (fun h => y + h - y) :=
          hcomp_o.comp_tendsto ht
        have heq_id : (fun h : HChartSpace h => y + h - y) = id := by
          funext h; simp [add_sub_cancel_left]
        rwa [heq_id] at hcomp
      have hdiff_o := hg_zero.sub hc_zero
      refine hdiff_o.congr' ?_ EventuallyEq.rfl
      filter_upwards with h
      rw [huLoc_y]
      abel
    have huLoc_diff : DifferentiableAt ℂ uLoc y := huLoc_has.differentiableAt
    have hG_comp_ev : (fun τ => Gfun (projPt (g τ))) =ᶠ[𝓝 y] (fun τ => projPt (p (uLoc τ))) := by
      filter_upwards [hV_open.mem_nhds hy, hgt_ne_ev, huLoc_prop] with τ hτV hτgt ⟨_, hτproj⟩
      obtain ⟨hτg_ne, hτZ⟩ := hg_prop τ hτV
      rw [hGeq _ hτZ, ← hT_eq (g τ) hτg_ne hτZ hτgt, ← hτproj]
    have hproj_g_diff : DifferentiableAt ℝ (fun τ => projPt (g τ)) y :=
      (contDiffAt_projPt hgy_ne).differentiableAt (by simp) |>.comp y
        ((hg_hol.differentiableAt (hV_open.mem_nhds hy)).restrictScalars ℝ)
    have hproj_p_diff : DifferentiableAt ℝ (fun τ => projPt (p τ)) u :=
      (contDiffAt_projPt hpu_ne).differentiableAt (by simp) |>.comp u
        ((hp_diff.differentiableAt (hW_open.mem_nhds huW)).restrictScalars ℝ)
    have hchain_eq :
        (fderiv ℝ Gfun (projPt (g y))).comp (fderiv ℝ (fun τ => projPt (g τ)) y) =
        (fderiv ℝ (fun τ => projPt (p τ)) u).comp (fderiv ℝ uLoc y) := by
      have hlhs : HasFDerivAt (fun τ => Gfun (projPt (g τ)))
          ((fderiv ℝ Gfun (projPt (g y))).comp (fderiv ℝ (fun τ => projPt (g τ)) y)) y :=
        (hGsm.differentiable (by simp) _).hasFDerivAt.comp y hproj_g_diff.hasFDerivAt
      have hrhs : HasFDerivAt (fun τ => projPt (p (uLoc τ)))
          ((fderiv ℝ (fun τ => projPt (p τ)) u).comp (fderiv ℝ uLoc y)) y := by
        rw [← huLoc_y]
        exact (huLoc_y.symm ▸ hproj_p_diff).hasFDerivAt.comp y
          (huLoc_diff.restrictScalars ℝ).hasFDerivAt
      exact hlhs.fderiv.symm.trans (hG_comp_ev.fderiv_eq.trans hrhs.fderiv)
    refine ⟨W, p, u, ⟨hW_open, hp_diff, hp_prop⟩, huW, ?_, ?_⟩
    · change Gfun x = projPt (p u)
      rw [hGeq x hgy_Z, hpu_eq.symm]
    · intro v
      refine ⟨fderiv ℂ uLoc y v, fun z => ?_⟩
      have h1 := DFunLike.congr_fun hchain_eq (z • v)
      simp only [ContinuousLinearMap.comp_apply] at h1
      change fderiv ℝ Gfun (projPt (g y)) (fderiv ℝ (fun τ => projPt (g τ)) y (z • v)) =
        fderiv ℝ (fun τ => projPt (p τ)) u (z • fderiv ℂ uLoc y v)
      rw [h1, huLoc_diff.fderiv_restrictScalars ℝ]
      change fderiv ℝ (fun τ => projPt (p τ)) u (fderiv ℂ uLoc y (z • v)) = _
      rw [map_smul]

end WP.SmoothAmbientRegularExtension

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H2_R1.H2 :=
  WP.SmoothAmbientRegularExtension.regular_morphism_smooth_extension
