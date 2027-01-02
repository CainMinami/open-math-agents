import OMAStatements.S_arxiv_1901_08393_c2
import Mathlib

open OMA.S_arxiv_1901_08393_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1901_08393_c2.main := by
  intro E _ _ a load u c C hc hsym hb hex
  have hpi : 0 < 4 * Real.pi := by positivity
  have nn : ∀ x, 0 ≤ a x x := fun x => le_trans (by positivity) (hb x).1
  have key : ∀ V uh v, IsGalerkin a load V uh → v ∈ V →
      a (uh - v) (uh - v) = load uh - 2 * load v + a v v := by
    rintro V uh v ⟨huh, hV⟩ hv
    simp [hV v hv, hV uh huh, hsym v uh]
    ring
  have top : IsGalerkin a load ⊤ u := ⟨trivial, fun w _ => hex w⟩
  have mono : ∀ V uh w, IsGalerkin a load V uh → w ∈ V → a w w = load w →
      capacity load w ≤ capacity load uh := fun V uh w g hw h =>
    div_le_div_of_nonneg_right (by linarith [key V uh w g hw, nn (uh - w)]) hpi.le
  refine (fun h => ⟨h, fun _ _ _ _ hle g1 g2 => mono _ _ _ g2 (hle g1.1) (g1.2 _ g1.1),
    fun V uh v hg hv ht => ?_⟩) fun V uh v g hv => ⟨mono _ _ _ top trivial (g.2 _ g.1), ?_⟩
  · have := ((ht.pow 2).const_mul C).div_const (4 * Real.pi)
    simp at this
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) this
    have ⟨h1, h2⟩ := h _ _ _ (hg n) (hv n)
    rwa [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h1), le_div_iff₀' hpi]
  · unfold capacity
    field_simp
    linarith [key _ _ v top trivial, key _ _ _ g hv, nn (uh - v), (hb (u - v)).2]
