import OMAStatements.S_mo_366309_c2
open Metric Topology OMA.S_mo_366309_c2
open scoped NNReal

private theorem criterion (d : ℕ) (X : Type) [MetricSpace X] (L K : ℝ≥0) :
    (∃ f : X → E d, DenseRange f ∧ LipschitzWith L f ∧ AntilipschitzWith K f) ↔
    FiniteTest X d L K := by
  classical
  constructor
  · rintro ⟨f, hd, hl, hk⟩
    obtain ⟨o, _⟩ := denseRange_iff.mp hd 0 1 one_pos
    let g := fun x => f x - f o
    have nets (p : ℝ × ℝ) : ∃ u : Finset X, 0 < p.2 →
        ∀ z ∈ closedBall (0 : E d) p.1, ∃ x ∈ u, dist z (g x) ≤ p.2 := by
      by_cases h : 0 < p.2
      · obtain ⟨u, hu⟩ := (isCompact_closedBall (0 : E d) p.1).elim_finite_subcover
          (fun x => ball (g x) p.2) (fun _ => isOpen_ball) (by
            intro z _
            obtain ⟨x, hx⟩ := denseRange_iff.mp hd (z + f o) p.2 h
            exact Set.mem_iUnion.mpr ⟨x, mem_ball.mpr (by
              simpa only [g, dist_sub_eq_dist_add_right] using hx)⟩)
        refine ⟨u, fun _ z hz => ?_⟩
        obtain ⟨x, hx, he⟩ := Set.mem_iUnion₂.mp (hu hz)
        exact ⟨x, hx, (mem_ball.mp he).le⟩
      · exact ⟨∅, fun hp => (h hp).elim⟩
    choose pool hp using nets
    refine ⟨o, pool, fun s t => ⟨g, ?_, ?_, fun p _ => hp p⟩⟩
    · intro x
      simpa only [g, dist_zero_right, ← dist_eq_norm] using hl.dist_le_mul x o
    · intro x _ y _
      simp only [g, dist_sub_right]
      exact ⟨hl.dist_le_mul x y, hk.le_mul_dist x y⟩
  · rintro ⟨o, pool, test⟩
    let B := fun x : X => closedBall (0 : E d) ((L : ℝ) * dist x o)
    have hc : IsCompact {g : X → E d | ∀ x, g x ∈ B x} :=
      isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
    let C := fun i : Finset X × Finset (ℝ × ℝ) =>
      {g : X → E d | (∀ x ∈ i.1, ∀ y ∈ i.1, dist (g x) (g y) ≤ L * dist x y ∧
        dist x y ≤ K * dist (g x) (g y)) ∧
        ∀ p ∈ i.2, 0 < p.2 → ∀ z ∈ closedBall (0 : E d) p.1,
          ∃ x ∈ pool p, dist z (g x) ≤ p.2}
    have cl : ∀ i, IsClosed (C i) := by
      intro i
      unfold C
      rw [Set.ofPred_and]
      apply IsClosed.inter
      · simp only [Set.ofPred_forall, Set.ofPred_and]
        repeat' apply isClosed_iInter; intro
        exact IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
          (isClosed_le continuous_const (by fun_prop))
      · simp only [Set.ofPred_forall]
        repeat' apply isClosed_iInter; intro
        rename_i p _ _ z _
        have eq : {g : X → E d | ∃ x ∈ pool p, dist z (g x) ≤ p.2} =
            ⋃ x ∈ pool p, {g : X → E d | dist z (g x) ≤ p.2} := by ext; simp
        rw [eq]
        exact isClosed_biUnion_finset fun _ _ => isClosed_le (by fun_prop) continuous_const
    obtain ⟨f, _, hf⟩ := hc.inter_iInter_nonempty C cl (by
      intro u
      obtain ⟨g, hg, hs, ht⟩ := test (u.sup Prod.fst) (u.sup Prod.snd)
      refine ⟨g, hg, Set.mem_iInter₂.mpr ?_⟩
      intro i hi
      have a : i.1 ⊆ u.sup Prod.fst := Finset.le_sup (f := Prod.fst) hi
      have b : i.2 ⊆ u.sup Prod.snd := Finset.le_sup (f := Prod.snd) hi
      exact ⟨fun x hx y hy => hs x (a hx) y (a hy), fun p hp => ht p (b hp)⟩)
    have allC := Set.mem_iInter.mp hf
    have bounds (x y : X) := (allC ({x,y}, ∅)).1 x (by simp) y (by simp)
    refine ⟨f, denseRange_iff.mpr ?_, LipschitzWith.of_dist_le_mul
      (fun x y => (bounds x y).1), AntilipschitzWith.of_le_mul_dist (fun x y => (bounds x y).2)⟩
    intro z r hr
    let p := (dist z 0, r / 2)
    obtain ⟨x, _, hx⟩ := (allC (∅, {p})).2 p (by simp) (half_pos hr) z
      (mem_closedBall.mpr le_rfl)
    exact ⟨x, hx.trans_lt (half_lt_self hr)⟩

theorem OMA.solution : type_of% @OMA.S_mo_366309_c2.main := by
  intro d _ X m
  refine ⟨criterion d X, ?_⟩
  constructor
  · rintro ⟨f, hd, he⟩
    refine ⟨Set.range f, inferInstance, ⟨he.toHomeomorph⟩, (criterion d _ 1 1).mp ?_⟩
    have hi : Isometry (Subtype.val : Set.range f → E d) := Isometry.of_dist_eq fun _ _ => rfl
    refine ⟨Subtype.val, denseRange_iff.mpr ?_, hi.lipschitz, hi.antilipschitz⟩
    intro z r hr
    obtain ⟨x, hx⟩ := denseRange_iff.mp hd z r hr
    exact ⟨⟨f x, x, rfl⟩, hx⟩
  · rintro ⟨Y, my, ⟨e⟩, h⟩
    obtain ⟨g, hd, hl, hk⟩ := (criterion d Y 1 1).mpr h
    exact ⟨g ∘ e, hd.comp e.surjective.denseRange hl.continuous,
      (hk.isEmbedding hl.continuous).comp e.isEmbedding⟩
