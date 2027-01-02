import OMAStatements.S_mo_330312_c2
open Filter Topology OMA.S_mo_330312_c2
open scoped Matrix.Norms.Frobenius

private theorem closedAll {X I : Type} [TopologicalSpace X] {p : X → I → Prop}
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

private theorem closedMagic (n d : ℕ) : IsClosed {x : Blocks n d | Magic x} := by
  unfold Magic Rows
  repeat' first | apply IsClosed.inter | (apply closedAll; intro)
  all_goals apply isClosed_eq <;> fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_330312_c2.main := by
  intro n d u q hu _hrows _hcols hq
  choose v hv heq using fun k =>
    (closedMagic n d).exists_infDist_eq_dist ⟨u, hu⟩ (q k)
  have best (k : ℕ) (w : Blocks n d) (hw : Magic w) : ‖q k - v k‖ ≤ ‖q k - w‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, ← heq k]
    exact Metric.infDist_le_dist_of_mem hw
  have close := squeeze_zero (fun k => norm_nonneg (q k - v k)) (fun k => best k u hu) hq
  refine ⟨v, hv, best, close, ?_⟩
  apply squeeze_zero (fun k => norm_nonneg (v k - u))
    (fun k => show ‖v k - u‖ ≤ ‖q k - v k‖ + ‖q k - u‖ from ?_)
  · simpa using close.add hq
  · rw [norm_sub_rev (q k)]
    simpa only [dist_eq_norm] using dist_triangle (v k) (q k) u
