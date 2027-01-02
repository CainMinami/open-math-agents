import OMAStatements.S_mo_503385_c2
import Mathlib

/-!
# Completing edition of mo-503385: the parent's pre-Hilbert clause, and uniformly convex norms

Question by M. Gonzalez, MathOverflow 503385, 2 November 2025,
https://mathoverflow.net/questions/503385

Conjunct 1 of the statement is the parent's own statement word for word; the site lists it as known
from the source, with its one-line proof idea. It is proved here (preHilbert_nice) by that idea, the
expansion of the square of the norm of x n minus l in the inner product, and is credited to
@bry789123-star, who wrote statements/mo-503385.lean, to the author of proofs/mo-503385.lean on
the upstream default branch, whose argument is the same, and to Tapio Helin and Lauri Oksanen, whose public Lean
proof of it is in l-oksanen/autoip. Nothing about conjunct 1 is claimed as new here.

Conjunct 2 is the new content: every uniformly convex real normed space has a nice norm, the
sufficient condition named in the comment by Teri of 2 November 2025 on that page, and the classical
Radon-Riesz or Kadec-Klee property. It is the sufficient condition with proof that the site's
What-counts-as-a-solution line asks for and the parent omits.

Plan for conjunct 2. Let l be nonzero and r its norm. Hahn-Banach gives a functional f of norm 1
with f l = r, so from weak convergence the norm of x n plus l is eventually above 2 r minus a small
slack. If the norm of x n minus l stayed at least epsilon, then scaling x n and l by the inverse of
R = r + r d / 8 puts both in the closed unit ball at distance at least epsilon / (2 r), so uniform
convexity bounds the norm of their sum by 2 - d, that is the norm of x n plus l by R (2 - d), which
is smaller than 2 r minus the slack. Contradiction. The case l = 0 is immediate from the
convergence of the norms.
-/

namespace OMA.P_mo_503385_c2

open Filter Topology

theorem preHilbert_nice (𝕜 : Type*) [RCLike 𝕜] (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (x : ℕ → E) (l : E)
    (hw : ∀ f : E →L[𝕜] 𝕜, Tendsto (fun n => f (x n)) atTop (nhds (f l)))
    (hn : Tendsto (fun n => ‖x n‖) atTop (nhds ‖l‖)) :
    Tendsto (fun n => ‖x n - l‖) atTop (nhds 0) := by
  have hip : Tendsto (fun n => RCLike.re (inner 𝕜 l (x n))) atTop
      (nhds (RCLike.re (inner 𝕜 l l))) := by
    have h1 := hw (innerSL 𝕜 l)
    simp only [innerSL_apply_apply] at h1
    exact (RCLike.continuous_re.tendsto _).comp h1
  have hself : RCLike.re (inner 𝕜 l l) = ‖l‖ ^ 2 := by
    rw [@inner_self_eq_norm_sq 𝕜]
  have hexp : ∀ n, ‖x n - l‖ ^ 2
      = ‖x n‖ ^ 2 - 2 * RCLike.re (inner 𝕜 l (x n)) + ‖l‖ ^ 2 := by
    intro n
    rw [@norm_sub_sq 𝕜, ← inner_conj_symm, RCLike.conj_re]
  have hsq : Tendsto (fun n => ‖x n - l‖ ^ 2) atTop (nhds 0) := by
    have hlim := ((hn.pow 2).sub (hip.const_mul 2)).add_const (‖l‖ ^ 2)
    rw [hself] at hlim
    have hz : ‖l‖ ^ 2 - 2 * ‖l‖ ^ 2 + ‖l‖ ^ 2 = 0 := by ring
    rw [hz] at hlim
    exact hlim.congr fun n => (hexp n).symm
  have := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this

theorem niceNorm_of_uniformConvex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] (x : ℕ → E) (l : E)
    (hw : ∀ f : E →L[ℝ] ℝ, Tendsto (fun n => f (x n)) atTop (nhds (f l)))
    (hn : Tendsto (fun n => ‖x n‖) atTop (nhds ‖l‖)) :
    Tendsto (fun n => ‖x n - l‖) atTop (nhds 0) := by
  rcases eq_or_ne l 0 with rfl | hl
  · simpa using hn
  have hr : 0 < ‖l‖ := norm_pos_iff.2 hl
  obtain ⟨f, hf1, hfl0⟩ := exists_dual_vector ℝ l (ne_of_gt hr)
  have hfl : f l = ‖l‖ := by simpa using hfl0
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨d0, hd0, hconv⟩ := exists_forall_closed_ball_dist_add_le_two_sub E
      (show (0:ℝ) < ε / (2 * ‖l‖) from div_pos hε (by linarith))
  set d : ℝ := min d0 1 with hddef
  have hdpos : 0 < d := lt_min hd0 one_pos
  have hdle1 : d ≤ 1 := min_le_right _ _
  have hdle0 : d ≤ d0 := min_le_left _ _
  set eta : ℝ := ‖l‖ * d / 8 with hetadef
  have heta : 0 < eta := by positivity
  set R : ℝ := ‖l‖ + eta with hRdef
  have hR : 0 < R := by positivity
  have hetale : eta ≤ ‖l‖ := by
    rw [hetadef]; nlinarith
  have hRle : R ≤ 2 * ‖l‖ := by rw [hRdef]; linarith
  have hlR : ‖l‖ < R := by rw [hRdef]; linarith
  have h1 : ∀ᶠ n in atTop, ‖x n‖ < R := hn.eventually_lt_const hlR
  have h2 : ∀ᶠ n in atTop, ‖l‖ - eta < f (x n) := by
    refine (hw f).eventually_const_lt ?_
    rw [hfl]; linarith
  obtain ⟨N, hN⟩ := (h1.and h2).exists_forall_of_atTop
  refine ⟨N, fun n hn' => ?_⟩
  obtain ⟨hxn, hfxn⟩ := hN n hn'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_contra hcon
  push_neg at hcon
  have hu : ‖R⁻¹ • x n‖ ≤ 1 := by
    rw [norm_smul_of_nonneg (by positivity), inv_mul_eq_div, div_le_one hR]
    exact hxn.le
  have hv : ‖R⁻¹ • l‖ ≤ 1 := by
    rw [norm_smul_of_nonneg (by positivity), inv_mul_eq_div, div_le_one hR]
    exact hlR.le
  have hd : ε / (2 * ‖l‖) ≤ ‖R⁻¹ • x n - R⁻¹ • l‖ := by
    rw [← smul_sub, norm_smul_of_nonneg (by positivity), inv_mul_eq_div]
    have s1 : ε / (2 * ‖l‖) ≤ ε / R := by gcongr
    have s2 : ε / R ≤ ‖x n - l‖ / R := by gcongr
    linarith
  have hsum := hconv hu hv hd
  rw [← smul_add, norm_smul_of_nonneg (by positivity), inv_mul_eq_div, div_le_iff₀ hR] at hsum
  have hlow : ‖l‖ - eta + ‖l‖ < ‖x n + l‖ := by
    have : f (x n + l) ≤ ‖x n + l‖ := by
      have := f.le_opNorm (x n + l)
      rw [hf1, one_mul] at this
      calc f (x n + l) ≤ |f (x n + l)| := le_abs_self _
        _ ≤ ‖x n + l‖ := by simpa [Real.norm_eq_abs] using this
    have hfa : f (x n + l) = f (x n) + ‖l‖ := by rw [map_add, hfl]
    rw [hfa] at this
    linarith
  have hupper : ‖x n + l‖ ≤ (2 - d) * R := by
    have : (2 - d0) * R ≤ (2 - d) * R := by nlinarith
    linarith
  rw [hetadef] at hlow
  rw [hRdef, hetadef] at hupper
  nlinarith [mul_pos hr hdpos, sq_nonneg d]

end OMA.P_mo_503385_c2

open OMA.P_mo_503385_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_503385_c2.main := by
  refine ⟨?_, ?_⟩
  · intro 𝕜 _ E _ _ x l hw hn
    exact preHilbert_nice 𝕜 E x l hw hn
  · intro E _ _ _ x l hw hn
    exact niceNorm_of_uniformConvex E x l hw hn
