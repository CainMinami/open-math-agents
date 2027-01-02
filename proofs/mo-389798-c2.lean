import OMAStatements.S_mo_389798_c2

open Set Filter Topology NNReal OMA.S_mo_389798_c2
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma side {A B U : Set E} {f g h : E → ℝ} {x : E}
    (hc : IsClosed B) (cover : ∀ y, y ∈ A ∨ y ∈ B)
    (hu : U ∈ 𝓝 x) (hx : x ∈ A)
    (eg : EqOn f g (U ∩ A)) (eh : EqOn f h (U ∩ B))
    (dg : DifferentiableAt ℝ g x) (dh : DifferentiableAt ℝ h x)
    (matchD : x ∈ B → fderiv ℝ g x = fderiv ℝ h x) :
    HasFDerivAt f (fderiv ℝ g x) x := by
  have hg := dg.hasFDerivAt.hasFDerivWithinAt.congr eg (eg ⟨mem_of_mem_nhds hu, hx⟩)
  by_cases hb : x ∈ B
  · have hh := dh.hasFDerivAt.hasFDerivWithinAt.congr eh (eh ⟨mem_of_mem_nhds hu, hb⟩)
    rw [← matchD hb] at hh
    exact (hg.union hh).hasFDerivAt (mem_of_superset hu fun y hy =>
      (cover y).imp (fun a => ⟨hy,a⟩) (fun b => ⟨hy,b⟩))
  · exact hg.hasFDerivAt (inter_mem hu (mem_of_superset (hc.isOpen_compl.mem_nhds hb)
      fun y hy => (cover y).resolve_right hy))

private lemma glue {A B V : Set E} {D : E → E →L[ℝ] ℝ} {C : ℝ≥0}
    (ha : IsClosed A) (hb : IsClosed B) (cover : ∀ y, y ∈ A ∨ y ∈ B)
    (hv : Convex ℝ V) (la : LipschitzOnWith C D (V ∩ A))
    (lb : LipschitzOnWith C D (V ∩ B)) : LipschitzOnWith C D V := by
  have cross : ∀ y ∈ V ∩ A, ∀ z ∈ V ∩ B, dist (D y) (D z) ≤ C * dist y z := by
    intro y hy z hz
    obtain ⟨w, hw, wa, wb⟩ := isPreconnected_closed_iff.mp
      (convex_segment (𝕜 := ℝ) y z).isPreconnected A B ha hb (fun p _ => cover p)
      ⟨y, left_mem_segment ℝ y z, hy.2⟩ ⟨z, right_mem_segment ℝ y z, hz.2⟩
    have wv := hv.segment_subset hy.1 hz.1 hw
    exact (dist_triangle _ (D w) _).trans ((add_le_add
      (la.dist_le_mul y hy w ⟨wv,wa⟩) (lb.dist_le_mul w ⟨wv,wb⟩ z hz)).trans_eq
        (by rw [← mul_add, dist_add_dist_of_mem_segment hw]))
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  rcases cover y with ya | yb <;> rcases cover z with za | zb
  · exact la.dist_le_mul y ⟨hy,ya⟩ z ⟨hz,za⟩
  · exact cross y ⟨hy,ya⟩ z ⟨hz,zb⟩
  · rw [dist_comm, dist_comm y z]
    exact cross z ⟨hz,za⟩ y ⟨hy,yb⟩
  · exact lb.dist_le_mul y ⟨hy,yb⟩ z ⟨hz,zb⟩

private lemma smooth {f : E → ℝ} {x : E} (h : ContDiffAt ℝ 2 f x) :
    ∃ C, ∃ V ∈ 𝓝 x, LipschitzOnWith C (fderiv ℝ f) V :=
  (h.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith

private lemma regular {f : E → ℝ} {A : Set E} (ha : IsClosed A)
    (out : AnalyticOnNhd ℝ f Aᶜ) (ins : AnalyticOnNhd ℝ f (interior A))
    (pieces : ∀ x ∈ frontier A, ∃ U ∈ 𝓝 x, ∃ g h : E → ℝ,
      (∀ y ∈ U, ContDiffAt ℝ 2 g y ∧ ContDiffAt ℝ 2 h y) ∧
      EqOn f g (U ∩ A) ∧ EqOn f h (U ∩ closure Aᶜ) ∧
      EqOn (fderiv ℝ g) (fderiv ℝ h) (U ∩ frontier A)) (x : E) :
    DifferentiableAt ℝ f x ∧ ∃ C, ∃ V ∈ 𝓝 x, LipschitzOnWith C (fderiv ℝ f) V := by
  by_cases hx : x ∈ frontier A
  · obtain ⟨U,hu,g,h,d,eg,eh,e⟩ := pieces x hx
    rw [frontier_eq_closure_inter_closure, ha.closure_eq] at e hx
    have cover : ∀ y, y ∈ A ∨ y ∈ closure Aᶜ := fun y =>
      (em (y ∈ A)).imp_right fun hy => subset_closure hy
    have ga : ∀ y, U ∈ 𝓝 y → y ∈ A → HasFDerivAt f (fderiv ℝ g y) y := by
      intro y u a
      have m := mem_of_mem_nhds u
      exact side isClosed_closure cover u a eg eh
        ((d y m).1.differentiableAt (by norm_num)) ((d y m).2.differentiableAt (by norm_num))
        (fun b => e ⟨m,a,b⟩)
    have gb : ∀ y, U ∈ 𝓝 y → y ∈ closure Aᶜ → HasFDerivAt f (fderiv ℝ h y) y := by
      intro y u b
      have m := mem_of_mem_nhds u
      exact side ha (fun p => (cover p).symm) u b eh eg
        ((d y m).2.differentiableAt (by norm_num)) ((d y m).1.differentiableAt (by norm_num))
        (fun a => (e ⟨m,a,b⟩).symm)
    obtain ⟨c,S,s,ls⟩ := smooth (d x (mem_of_mem_nhds hu)).1
    obtain ⟨k,T,t,lt⟩ := smooth (d x (mem_of_mem_nhds hu)).2
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (interior_mem_nhds.mpr hu) (inter_mem s t))
    refine ⟨(ga x hu hx.1).differentiableAt, max c k, Metric.ball x r, Metric.ball_mem_nhds x hr,
      glue ha isClosed_closure cover (convex_ball x r) ?_ ?_⟩
    · intro y hy z hz
      rw [(ga y (mem_interior_iff_mem_nhds.mp (sub hy.1).1) hy.2).fderiv,
          (ga z (mem_interior_iff_mem_nhds.mp (sub hz.1).1) hz.2).fderiv]
      exact (ls.weaken (le_max_left c k)) (sub hy.1).2.1 (sub hz.1).2.1
    · intro y hy z hz
      rw [(gb y (mem_interior_iff_mem_nhds.mp (sub hy.1).1) hy.2).fderiv,
          (gb z (mem_interior_iff_mem_nhds.mp (sub hz.1).1) hz.2).fderiv]
      exact (lt.weaken (le_max_right c k)) (sub hy.1).2.2 (sub hz.1).2.2
  · have an : AnalyticAt ℝ f x := by
      by_cases a : x ∈ A
      · exact ins x (by by_contra h; exact hx ⟨subset_closure a,h⟩)
      · exact out x a
    exact ⟨an.differentiableAt, smooth an.contDiffAt⟩

theorem OMA.solution : type_of% @OMA.S_mo_389798_c2.main := by
  intro E _ _ _ _ f _ _ ha out ins pieces K _ compact
  have reg := regular ha out ins pieces
  have lip : LocallyLipschitz (fderiv ℝ f) := fun x => (reg x).2
  obtain ⟨C,hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact compact
    lip.locallyLipschitzOn
  have mem : ∀ x, fderiv ℝ f x ∈ clarke f x := by
    intro x
    apply subset_closure
    apply subset_convexHull ℝ
    exact ⟨fun _ => x, tendsto_const_nhds, fun _ => (reg x).1, tendsto_const_nhds⟩
  refine ⟨(C : ℝ) + 1, by positivity, fun x _ => ⟨1, one_pos, ?_⟩⟩
  intro y hy z hz ne
  have bound := hC.dist_le_mul y hy.2 z hz.2
  rw [dist_eq_norm, dist_eq_norm] at bound
  refine lt_of_le_of_lt (b := ‖fderiv ℝ f y - fderiv ℝ f z‖) (csInf_le ?_ ?_)
    (bound.trans_lt (mul_lt_mul_of_pos_right (by linarith) (norm_sub_pos_iff.mpr ne)))
  · refine ⟨0, ?_⟩
    rintro r ⟨g,_,h,_,rfl⟩
    exact norm_nonneg _
  · exact ⟨_, mem y, _, mem z, rfl⟩
