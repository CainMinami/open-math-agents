import OMAStatements.S_mo_398465_c2
import Mathlib

namespace DiskTors
open OMA.S_mo_398465_c2 Filter Topology Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma iter {g : E → E} {p : E} (h : HasStrictFDerivAt g (ContinuousLinearMap.id ℝ E) p) (hp : g p = p)
    (k : ℕ) : HasStrictFDerivAt (g^[k]) (ContinuousLinearMap.id ℝ E) p := by
  induction k with
  | zero => exact hasStrictFDerivAt_id p
  | succ k ih =>
    rw [Function.iterate_succ]
    have h2 : HasStrictFDerivAt (g^[k]) (ContinuousLinearMap.id ℝ E) (g p) := by rwa [hp]
    have := h2.comp p h
    rwa [ContinuousLinearMap.id_comp] at this

/-- Near a fixed point with derivative the identity, a map of finite order is the identity. -/
private lemma loc {U : Set E} {g : E → E} {n : ℕ} {p : E} (hU : U ∈ 𝓝 p) (hn : 0 < n)
    (hit : ∀ x ∈ U, g^[n] x = x) (hp : g p = p) (h : HasStrictFDerivAt g (ContinuousLinearMap.id ℝ E) p) :
    ∀ᶠ y in 𝓝 p, g y = y := by
  set A : E → E := fun y => ∑ k ∈ Finset.range n, g^[k] y with hA
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 (n : ℝ) hn')
  have hd : HasStrictFDerivAt A (e : E →L[ℝ] E) p := by
    have := HasStrictFDerivAt.fun_sum (u := Finset.range n) fun k _ => iter h hp k
    convert this using 1
    ext x
    simp [e, Units.smul_def, Nat.cast_smul_eq_nsmul]
  have hinv := hd.eventually_left_inverse
  have hc : Tendsto g (𝓝 p) (𝓝 p) := by
    have := h.hasFDerivAt.continuousAt.tendsto; rwa [hp] at this
  filter_upwards [hinv, hc.eventually hinv, hU] with y h1 h2 h3
  have h4 : A (g y) = A y := by
    have a1 := Finset.sum_range_succ (fun k => g^[k] y) n
    have a2 := Finset.sum_range_succ' (fun k => g^[k] y) n
    rw [a1, hit y h3] at a2
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id] at a2
    exact (add_right_cancel a2).symm
  rw [h4, h1] at h2
  exact h2.symm

private lemma glob {U : Set E} {g : E → E} {n : ℕ} {p : E} (hU : IsOpen U) (hc : IsPreconnected U)
    (hg : ContDiffOn ℝ 1 g U) (hn : 0 < n) (hit : ∀ x ∈ U, g^[n] x = x) (hpU : p ∈ U) (hp : g p = p)
    (h : fderiv ℝ g p = ContinuousLinearMap.id ℝ E) : ∀ x ∈ U, g x = x := by
  have hs : ∀ q ∈ U, HasStrictFDerivAt g (fderiv ℝ g q) q := fun q hq =>
    (hg.contDiffAt (hU.mem_nhds hq)).hasStrictFDerivAt (by norm_num)
  have hl : ∀ q ∈ U, g q = q → fderiv ℝ g q = ContinuousLinearMap.id ℝ E → ∀ᶠ y in 𝓝 q, g y = y :=
    fun q hq h1 h2 => loc (hU.mem_nhds hq) hn hit h1 (h2 ▸ hs q hq)
  have hopen : IsOpen {q | ∀ᶠ y in 𝓝 q, g y = y} := isOpen_setOfPred_eventually_nhds
  have hsub : U ⊆ {q | ∀ᶠ y in 𝓝 q, g y = y} := by
    refine hc.subset_of_closure_inter_subset hopen ⟨p, hpU, hl p hpU hp h⟩ ?_
    rintro q ⟨hq, hqU⟩
    have hf : ∃ᶠ x in 𝓝 q, x ∈ {q | ∀ᶠ y in 𝓝 q, g y = y} := mem_closure_iff_frequently.1 hq
    refine hl q hqU ?_ ?_
    · by_contra hne
      have h1 : Tendsto (fun x => (g x, x)) (𝓝 q) (𝓝 (g q, q)) :=
        (hs q hqU).hasFDerivAt.continuousAt.tendsto.prodMk_nhds tendsto_id
      have h2 := h1.eventually (isClosed_diagonal.isOpen_compl.mem_nhds (show (g q, q) ∈ (diagonal E)ᶜ from hne))
      obtain ⟨x, hx, hx'⟩ := (hf.and_eventually h2).exists
      exact hx' hx.self_of_nhds
    · by_contra hne
      have hcd : ContinuousAt (fderiv ℝ g) q :=
        (hg.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hqU)
      have h2 := hcd.tendsto.eventually (isOpen_ne.mem_nhds hne)
      obtain ⟨x, hx, hx'⟩ := (hf.and_eventually h2).exists
      apply hx'
      have : g =ᶠ[𝓝 x] id := hx
      rw [this.fderiv_eq, fderiv_id]
  exact fun x hx => (hsub hx).self_of_nhds

private lemma disk (d : ℕ) (g : DiffDisk d) (h : IsOfFinOrder g) : g = 1 := by
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  obtain ⟨g, h1, h2, h3⟩ := g
  apply Subtype.ext
  show g = 1
  have hg : g ^ n = 1 := congrArg Subtype.val hgn
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim _ _
  have hit : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin d))), g^[n] x = x := by
    intro x _
    rw [← Equiv.Perm.coe_pow, hg]; rfl
  let p : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 2
  have hp : 1 < ‖p‖ := by simp [p]
  have hev : ∀ᶠ y in 𝓝 p, g y = y := by
    filter_upwards [continuous_norm.continuousAt.eventually (isOpen_Ioi.mem_nhds hp)] with y hy
    exact h3 y (le_of_lt hy)
  have hfd : fderiv ℝ g p = ContinuousLinearMap.id ℝ _ := by
    have : (g : _ → _) =ᶠ[𝓝 p] id := hev
    rw [this.fderiv_eq, fderiv_id]
  ext1 x
  exact glob isOpen_univ isPreconnected_univ (h1.of_le (by exact_mod_cast le_top)).contDiffOn hn hit (mem_univ p)
    hev.self_of_nhds hfd x (mem_univ x)

end DiskTors

open OMA.S_mo_398465_c2 DiskTors in
theorem OMA.solution : type_of% @OMA.S_mo_398465_c2.main := by
  refine ⟨disk, fun d Θ _ _ φ => ?_, fun d U g n p hU hc hg _ hn hit hpU hp h =>
    glob hU hc hg hn hit hpU hp h⟩
  ext1 x
  exact disk d (φ x) (φ.isOfFinOrder (isOfFinOrder_of_finite x))
