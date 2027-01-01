import OMAStatements.S_arxiv_2302_14194_c2
import Mathlib

namespace P2302_14194
open OMA.S_arxiv_2302_14194_c2

/-- Strictly positive weights with barycentre the origin. -/
lemma weights {e : ℕ} {ι : Type} [Fintype ι] (q : ι → E e)
    (h0 : (0 : E e) ∈ interior (poly q)) : ∃ α : ι → ℝ, (∀ i, 0 < α i) ∧ ∑ i, α i • q i = 0 := by
  have hnh : poly q ∈ nhds (0 : E e) := mem_interior_iff_mem_nhds.1 h0
  have hc : Filter.Tendsto (fun t : ℝ => -(t • ∑ i, q i)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : Continuous (fun t : ℝ => -(t • ∑ i, q i)) := by fun_prop
    have h := this.tendsto 0
    simp only [zero_smul, neg_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht1, ht2⟩ := ((hc.eventually hnh).and self_mem_nhdsWithin).exists
  have ht2 : 0 < t := ht2
  have hm : -(t • ∑ i, q i) ∈ convexHull ℝ (Set.range q) := ht1
  rw [convexHull_range_eq_exists_affineCombination] at hm
  obtain ⟨s, w, hw0, hw1, hw⟩ := hm
  rw [s.affineCombination_eq_linear_combination _ _ hw1] at hw
  classical
  refine ⟨fun i => t + if i ∈ s then w i else 0, fun i => ?_, ?_⟩
  · by_cases hi : i ∈ s
    · simpa [hi] using add_pos_of_pos_of_nonneg ht2 (hw0 i hi)
    · simpa [hi] using ht2
  · have : ∑ i, (if i ∈ s then w i else 0) • q i = ∑ i ∈ s, w i • q i := by
      simp [ite_smul, Finset.sum_ite_mem]
    simp only [add_smul, Finset.sum_add_distrib]
    rw [this, hw, ← Finset.smul_sum]
    simp

lemma expand {d : ℕ} {ι : Type} [Fintype ι] (p : ι → E d) (α : ι → ℝ) :
    ∑ i, ∑ j, α i * α j * dist (p i) (p j) ^ 2
      = 2 * (∑ i, α i) * (∑ i, α i * ‖p i‖ ^ 2) - 2 * ‖∑ i, α i • p i‖ ^ 2 := by
  have h1 : ‖∑ i, α i • p i‖ ^ 2 = ∑ i, ∑ j, α i * α j * inner ℝ (p i) (p j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have h2 : ∀ i j, α i * α j * dist (p i) (p j) ^ 2 = α j * (α i * ‖p i‖ ^ 2) + α i * (α j * ‖p j‖ ^ 2)
      - 2 * (α i * α j * inner ℝ (p i) (p j)) := by
    intro i j
    rw [dist_eq_norm, norm_sub_sq_real]; ring
  simp only [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [h1]
  ring

lemma inner_eq {d e : ℕ} {ι : Type} [Fintype ι] (p : ι → E d) (q : ι → E e)
    (h0 : (0 : E e) ∈ interior (poly q))
    (hd : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j)) (hr : ∀ i, ‖p i‖ ≤ ‖q i‖) :
    ∀ i j, inner ℝ (p i) (p j) = (inner ℝ (q i) (q j) : ℝ) := by
  obtain ⟨α, hα, hq⟩ := weights q h0
  have ep := expand p α
  have eq := expand q α
  rw [hq] at eq
  have hA : 0 ≤ ∑ i, α i := Finset.sum_nonneg fun i _ => (hα i).le
  have hsq : ∀ i, ‖p i‖ ^ 2 ≤ ‖q i‖ ^ 2 := fun i => pow_le_pow_left₀ (norm_nonneg _) (hr i) 2
  have hdq : ∀ i j, dist (q i) (q j) ^ 2 ≤ dist (p i) (p j) ^ 2 := fun i j =>
    pow_le_pow_left₀ dist_nonneg (hd i j) 2
  have s1 : ∑ i, α i * ‖p i‖ ^ 2 ≤ ∑ i, α i * ‖q i‖ ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsq i) (hα i).le
  have t1 : ∀ i j, α i * α j * dist (q i) (q j) ^ 2 ≤ α i * α j * dist (p i) (p j) ^ 2 := fun i j =>
    mul_le_mul_of_nonneg_left (hdq i j) (mul_pos (hα i) (hα j)).le
  have s2 : ∑ i, ∑ j, α i * α j * dist (q i) (q j) ^ 2 ≤ ∑ i, ∑ j, α i * α j * dist (p i) (p j) ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => t1 i j
  have hm := mul_le_mul_of_nonneg_left s1 hA
  have hn : 0 ≤ ‖∑ i, α i • p i‖ ^ 2 := by positivity
  rw [norm_zero] at eq
  have s2' : ∑ i, ∑ j, α i * α j * dist (q i) (q j) ^ 2 = ∑ i, ∑ j, α i * α j * dist (p i) (p j) ^ 2 := by
    nlinarith
  have d1 : ∀ i j, dist (q i) (q j) ^ 2 = dist (p i) (p j) ^ 2 := by
    intro i j
    have a1 := (Finset.sum_eq_sum_iff_of_le fun i _ => Finset.sum_le_sum fun j _ => t1 i j).1 s2' i
      (Finset.mem_univ _)
    have a2 := (Finset.sum_eq_sum_iff_of_le fun j _ => t1 i j).1 a1 j (Finset.mem_univ _)
    exact mul_left_cancel₀ (mul_pos (hα i) (hα j)).ne' a2
  have n1 : ∀ i, ‖p i‖ ^ 2 = ‖q i‖ ^ 2 := by
    intro i
    have hApos : 0 < ∑ i, α i := Finset.sum_pos (fun i _ => hα i) ⟨i, Finset.mem_univ _⟩
    have s1' : ∑ i, α i * ‖p i‖ ^ 2 = ∑ i, α i * ‖q i‖ ^ 2 := by
      refine le_antisymm s1 ?_
      by_contra hlt
      have := mul_lt_mul_of_pos_left (not_le.1 hlt) hApos
      nlinarith
    have := (Finset.sum_eq_sum_iff_of_le fun i _ =>
      mul_le_mul_of_nonneg_left (hsq i) (hα i).le).1 s1' i (Finset.mem_univ _)
    exact mul_left_cancel₀ (hα i).ne' this
  intro i j
  have h1 := d1 i j
  rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, n1, n1] at h1
  linarith

lemma span_top {e : ℕ} {ι : Type} (q : ι → E e) (h : (interior (poly q)).Nonempty) :
    Submodule.span ℝ (Set.range q) = ⊤ := by
  have h1 : poly q ⊆ (Submodule.span ℝ (Set.range q) : Set (E e)) :=
    convexHull_min Submodule.subset_span (Submodule.convex _)
  exact Submodule.eq_top_of_nonempty_interior' _ (h.mono (interior_mono h1))

lemma congr_of_le {d e : ℕ} {ι : Type} [Finite ι] (p : ι → E d) (q : ι → E e)
    (h0 : (0 : E e) ∈ interior (poly q))
    (hd : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j)) (hr : ∀ i, ‖p i‖ ≤ ‖q i‖) : IsIsometricPair p q := by
  have := Fintype.ofFinite ι
  have hin := inner_eq p q h0 hd hr
  let Φq := Fintype.linearCombination ℝ q
  let Φp := Fintype.linearCombination ℝ p
  have hnorm : ∀ c, ‖Φp c‖ = ‖Φq c‖ := by
    intro c
    have : ‖Φp c‖ ^ 2 = ‖Φq c‖ ^ 2 := by
      simp only [Φp, Φq, Fintype.linearCombination_apply, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right, hin]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  have hsurj : Function.Surjective Φq := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact span_top q ⟨0, h0⟩
  have hle : LinearMap.ker Φq ≤ LinearMap.ker Φp := fun c hc => by
    rw [LinearMap.mem_ker] at *
    rw [← norm_eq_zero, hnorm, hc, norm_zero]
  let L₀ : E e →ₗ[ℝ] E d :=
    ((LinearMap.ker Φq).liftQ Φp hle).comp (Φq.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hL₀ : ∀ c, L₀ (Φq c) = Φp c := by
    intro c
    have : (Φq.quotKerEquivOfSurjective hsurj).symm (Φq c) = (LinearMap.ker Φq).mkQ c := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [L₀, LinearMap.comp_apply, LinearEquiv.coe_coe, this]
    simp
  let L : E e →ₗᵢ[ℝ] E d := ⟨L₀, fun x => by
    obtain ⟨c, rfl⟩ := hsurj x
    rw [hL₀, hnorm]⟩
  have hLq : ∀ i, L (q i) = p i := by
    classical
    intro i
    have h1 := hL₀ (Pi.single i 1)
    have h2 : L₀ (q i) = p i := by
      simpa [Φq, Φp, Fintype.linearCombination_apply, Pi.single_apply, ite_smul] using h1
    exact h2
  refine ⟨L, hLq, ?_, fun hP => ⟨L.injective, ?_⟩⟩
  · have h1 := L.toLinearMap.image_convexHull (Set.range q)
    have h2 : (L.toLinearMap : E e → E d) '' Set.range q = Set.range p := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext hLq)
    rw [h2] at h1
    exact h1
  · have h1 : LinearMap.range L.toLinearMap = ⊤ := by
      rw [eq_top_iff, ← span_top p hP, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨q i, hLq i⟩
    exact LinearMap.range_eq_top.1 h1

end P2302_14194

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14194_c2.main := by
  intro d e ι _ p q h
  constructor
  · intro hc
    refine P2302_14194.congr_of_le p q h.origin (fun i j => ?_) h.radii
    by_cases hij : i = j
    · simp [hij]
    · exact h.edges i j ((h.sameGraph i j).1 (hc i j hij))
  · by_cases hx : ∃ i j, i ≠ j ∧ ¬ OMA.S_arxiv_2302_14194_c2.IsEdge p i j ∧ dist (p i) (p j) < dist (q i) (q j)
    · exact Or.inr hx
    · left
      push Not at hx
      refine P2302_14194.congr_of_le p q h.origin (fun i j => ?_) h.radii
      by_cases hij : i = j
      · simp [hij]
      by_cases he : OMA.S_arxiv_2302_14194_c2.IsEdge p i j
      · exact h.edges i j ((h.sameGraph i j).1 he)
      · exact hx i j hij he
