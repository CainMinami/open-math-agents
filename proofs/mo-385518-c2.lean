import OMAStatements.S_mo_385518_c2

open Matrix OMA.S_mo_385518_c2
variable {n m z : ℕ}

private theorem denseMix (P : Fin m → Mat n) :
    closure (Set.range (evalMix P)) = convexHull ℝ (Set.range P) := by
  have hc := convex_convexHull ℝ (Set.range P)
  apply Set.Subset.antisymm
  · apply closure_minimal _ ((Set.finite_range P).isCompact_convexHull ℝ).isClosed
    rintro _ ⟨t,rfl⟩
    induction t with
    | leaf i => exact subset_convexHull ℝ _ ⟨i,rfl⟩
    | node q h l r hl hr =>
      have hq : (q : ℝ) ∈ Set.Icc 0 1 := by
        constructor
        · exact_mod_cast h.1
        · exact_mod_cast h.2
      exact hc hl hr hq.1 (sub_nonneg.mpr hq.2) (by ring)
  apply convexHull_min
  · rintro _ ⟨i,rfl⟩
    exact subset_closure ⟨Mix.leaf i,rfl⟩
  intro A hA B hB a b ha hb hab
  let D := (fun q : ℚ => (q : ℝ)) '' Set.Icc 0 1
  have hd : a ∈ closure D := by
    have hi : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha,by linarith⟩
    rw [← closure_Ioo zero_ne_one] at hi
    refine closure_minimal ?_ isClosed_closure hi
    intro u hu
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show u < min 1 (u + ε) from
      lt_min hu.2 (by linarith))
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hq'
    have h0 := hu.1.trans hq
    refine ⟨q, ⟨q, ⟨?_,?_⟩,rfl⟩,?_⟩
    · exact_mod_cast h0.le
    · exact_mod_cast h1.le
    · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq)]
      linarith
  rw [show b = 1 - a by linarith]
  let S := Set.range (evalMix P)
  let f : ℝ × Mat n × Mat n → Mat n := fun p => p.1 • p.2.1 + (1-p.1) • p.2.2
  have hf : Continuous f := by unfold f; fun_prop
  apply map_mem_closure (s := D ×ˢ S ×ˢ S) (x := (a,A,B)) hf
  · rw [closure_prod_eq, closure_prod_eq]
    exact ⟨hd,hA,hB⟩
  · rintro ⟨u,L,R⟩ ⟨⟨q,hq,rfl⟩,⟨l,rfl⟩,⟨r,rfl⟩⟩
    exact ⟨Mix.node q hq l r,rfl⟩

private theorem reachClosure (x : Row n) (P : Fin m → Mat n) :
    reachable z x P = closure (Set.range fun t : Fin z → Mix m =>
      endpoint x (evalMix P ∘ t)) := by
  let S := Set.univ.pi fun _ : Fin z => Set.range (evalMix P)
  have he : Continuous (endpoint (z := z) x) := by
    unfold endpoint
    simp only [List.ofFn_eq_map]
    exact continuous_const.matrix_vecMul (continuous_list_prod
      (f := fun i (Q : Fin z → Mat n) => Q i) _ (fun i _ => continuous_apply i))
  have hs : endpoint x '' S = Set.range (fun t : Fin z → Mix m =>
      endpoint x (evalMix P ∘ t)) := by
    ext y
    constructor
    · rintro ⟨Q,hQ,rfl⟩
      choose t ht using fun i => hQ i (Set.mem_univ i)
      exact ⟨t,congrArg (endpoint x) (funext ht)⟩
    · rintro ⟨t,rfl⟩
      exact ⟨evalMix P ∘ t, fun i _ => ⟨t i,rfl⟩,rfl⟩
  rw [← hs]
  have hS : closure S = Set.univ.pi (fun _ : Fin z => convexHull ℝ (Set.range P)) := by
    unfold S
    rw [closure_pi_set]
    simp only [denseMix]
  unfold reachable
  rw [← hS]
  refine Set.Subset.antisymm (image_closure_subset_closure_image he)
    (closure_minimal (Set.image_mono subset_closure) ?_)
  rw [hS]
  exact ((isCompact_univ_pi fun _ => (Set.finite_range P).isCompact_convexHull ℝ).image he).isClosed

private theorem repeatMode (π v : Row n) (A : Mat n) (c : ℝ)
    (hp : π ᵥ* A = π) (hv : v ᵥ* A = c • v) (k : ℕ) :
    endpoint (π + v) (fun _ : Fin k => A) = π + c ^ k • v := by
  unfold endpoint
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_eq_map, List.map_const', List.prod_replicate] at ih ⊢
    simp only [List.length_finRange] at ih ⊢
    rw [pow_succ, ← vecMul_vecMul, ih, add_vecMul, hp, smul_vecMul, hv, smul_smul, pow_succ]

theorem OMA.solution : type_of% @OMA.S_mo_385518_c2.main := by
  intro n m z _ x P _ _
  constructor
  · intro w
    rw [reachClosure, Metric.mem_closure_iff]
    simp only [Set.mem_range]
    constructor
    · intro h ε he
      obtain ⟨_,⟨t,rfl⟩,ht⟩ := h ε he
      exact ⟨t,ht⟩
    · intro h ε he
      obtain ⟨t,ht⟩ := h ε he
      exact ⟨_,⟨t,rfl⟩,ht⟩
  intro a b π v α β _ _ hx ha hb hα hβ r hr
  let f : ℝ → ℝ := fun t => ((1-t)*α + t*β)^z
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1)
    hf.continuousOn (show r ∈ Set.Icc (f 0) (f 1) by simpa [f] using hr)
  let A := (1-t) • P a + t • P b
  have hA : A ∈ convexHull ℝ (Set.range P) :=
    convex_convexHull ℝ (Set.range P) (subset_convexHull ℝ (Set.range P) (Set.mem_range_self a))
      (subset_convexHull ℝ (Set.range P) (Set.mem_range_self b)) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  refine ⟨fun _ => A, fun _ _ => hA, ?_⟩
  rw [hx, ← ht']
  apply repeatMode
  · unfold A
    rw [vecMul_add, vecMul_smul, vecMul_smul, ha, hb, ← add_smul, sub_add_cancel, one_smul]
  · unfold A
    rw [vecMul_add, vecMul_smul, vecMul_smul, hα, hβ, smul_smul, smul_smul, add_smul]
