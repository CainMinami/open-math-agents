import OMAStatements.S_mo_163381_c2

open Set OMA.S_mo_163381_c2

namespace StripProof

variable {n : ℕ} {u : Space n × ℝ → ℝ}

lemma restrictBUC {D E : Set (Space n × ℝ)} (h : BUCOn u D) (hs : E ⊆ D) :
    BUCOn u E := by
  obtain ⟨⟨M,hM⟩,hc⟩ := h
  exact ⟨⟨M, fun p hp => hM p (hs hp)⟩, hc.mono hs⟩

lemma trajectory (h : StripBUC u) : StrongTrajectory u := by
  intro t ht
  obtain ⟨⟨M,hM⟩,hc⟩ := h (t+1) (by linarith)
  have mem (x : Space n) : (x,t) ∈ (univ ×ˢ Icc 0 (t+1) : Set (Space n × ℝ)) :=
    ⟨mem_univ _, ht, by dsimp; linarith⟩
  rw [Metric.uniformContinuousOn_iff] at hc
  refine ⟨⟨⟨M, fun x _ => hM _ (mem x)⟩, ?_⟩, ?_⟩
  · rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    obtain ⟨d,hd,H⟩ := hc ε hε
    refine ⟨d,hd,fun x _ y _ hxy => H _ (mem x) _ (mem y) ?_⟩
    exact Prod.dist_eq.trans_lt (max_lt hxy (by simp [hd]))
  · intro ε hε
    obtain ⟨d,hd,H⟩ := hc ε hε
    refine ⟨min d 1,lt_min hd one_pos,?_⟩
    intro s hs hst x
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hst
    rw [Real.dist_eq, abs_lt] at h₂
    apply H (x,s) ⟨mem_univ _,hs,by dsimp; linarith⟩ _ (mem x)
    exact Prod.dist_eq.trans_lt (max_lt (by simp [hd]) h₁)

lemma localEstimates (h : StrongTrajectory u) (T ε : ℝ) (he : 0 < ε) :
    ∃ M d : ℝ, 0 < d ∧ ∀ t ∈ Icc 0 T, ∀ x : Space n, |u (x,t)| ≤ M ∧
      ∀ s : ℝ, 0 ≤ s → ∀ y : Space n, dist (x,t) (y,s) < d →
        dist (u (x,t)) (u (y,s)) < ε := by
  let P := fun K : Set ℝ => ∃ M d : ℝ, 0 < d ∧ ∀ t ∈ K, ∀ x : Space n,
    |u (x,t)| ≤ M ∧ ∀ s : ℝ, 0 ≤ s → ∀ y : Space n, dist (x,t) (y,s) < d →
      dist (u (x,t)) (u (y,s)) < ε
  refine isCompact_Icc.induction_on (p := P) ⟨0,1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro A B hab ⟨M,d,hd,H⟩
    exact ⟨M,d,hd,fun t ht => H t (hab ht)⟩
  · rintro A B ⟨M,d,hd,H⟩ ⟨N,r,hr,G⟩
    refine ⟨max M N,min d r,lt_min hd hr,?_⟩
    rintro t (ht|ht) x
    · exact ⟨(H t ht x).1.trans (le_max_left _ _), fun s hs y hy =>
        (H t ht x).2 s hs y (lt_min_iff.mp hy).1⟩
    · exact ⟨(G t ht x).1.trans (le_max_right _ _), fun s hs y hy =>
        (G t ht x).2 s hs y (lt_min_iff.mp hy).2⟩
  · intro a ha
    obtain ⟨⟨⟨M,hM⟩,hc⟩,htime⟩ := h a ha.1
    have hp : 0 < ε/3 := by linarith
    obtain ⟨r,hr,R⟩ := htime _ hp
    obtain ⟨d,hd,D⟩ := Metric.uniformContinuousOn_iff.mp hc _ hp
    refine ⟨Icc 0 T ∩ Metric.ball a (r/2),
      inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ (half_pos hr)),
      M + ε/3,min d (r/2),lt_min hd (half_pos hr),?_⟩
    rintro t ⟨hK,ht⟩ x
    change dist t a < r/2 at ht
    have hx := R t hK.1 (by linarith) x
    constructor
    · rw [Real.dist_eq] at hx
      linarith [abs_sub_abs_le_abs_sub (u (x,t)) (u (x,a)), hM x (mem_univ _)]
    · intro s hs y hxy
      rw [Prod.dist_eq] at hxy
      obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hxy
      have hxt : dist x y < d := (lt_min_iff.mp h₁).1
      have hts : dist t s < r/2 := (lt_min_iff.mp h₂).2
      have hy := R s hs (by linarith [dist_triangle s t a, dist_comm s t]) y
      have hz : dist (u (x,a)) (u (y,a)) < ε/3 := D x (mem_univ _) y (mem_univ _) hxt
      rw [dist_comm] at hy
      linarith [dist_triangle (u (x,t)) (u (x,a)) (u (y,s)),
        dist_triangle (u (x,a)) (u (y,a)) (u (y,s))]

lemma strips (h : StrongTrajectory u) : StripBUC u := by
  intro T _
  obtain ⟨M,_,_,H⟩ := localEstimates h T 1 one_pos
  refine ⟨⟨M,fun p hp => (H p.2 hp.2 p.1).1⟩,?_⟩
  rw [Metric.uniformContinuousOn_iff]
  intro ε he
  obtain ⟨_,d,hd,G⟩ := localEstimates h T ε he
  exact ⟨d,hd,fun p hp q hq => (G p.2 hp.2 p.1).2 q.2 hq.2.1 q.1⟩

lemma viscosity : ViscosityExample (Prod.snd : Space n × ℝ → ℝ) := by
  refine ⟨continuous_snd.continuousOn, fun _ => rfl, ?_⟩
  intro p _ φ _ L hL
  have H (he : IsLocalExtr (Prod.snd - φ) p) :
      L (0,1) + ‖L.comp (ContinuousLinearMap.inl ℝ (Space n) ℝ)‖ = 1 := by
    let S := ContinuousLinearMap.snd ℝ (Space n) ℝ
    have hs : HasFDerivAt Prod.snd S p := S.hasFDerivAt
    have eq : S = L := sub_eq_zero.mp (he.hasFDerivAt_eq_zero (hs.sub hL))
    have hz : S.comp (ContinuousLinearMap.inl ℝ (Space n) ℝ) = 0 := by ext; rfl
    rw [← eq,hz,norm_zero,add_zero]
    rfl
  exact ⟨fun hm => (H (Or.inr hm)).le, fun hm => (H (Or.inl hm)).ge⟩

lemma compactOnly (hn : 0 < n) :
    ∃ v : Space n × ℝ → ℝ, (∀ x, v (x,0) = 0) ∧ CompactBUC v ∧ ¬ StripBUC v := by
  let v : Space n × ℝ → ℝ := fun p => p.2 * ‖p.1‖
  have hv : Continuous v := continuous_snd.mul continuous_fst.norm
  refine ⟨v,by simp [v],?_,?_⟩
  · intro K _ hk
    obtain ⟨M,hM⟩ := hk.bddAbove_image hv.abs.continuousOn
    exact ⟨⟨M,fun p hp => hM (mem_image_of_mem _ hp)⟩,
      hk.uniformContinuousOn_of_continuous hv.continuousOn⟩
  · intro h
    obtain ⟨M,hM⟩ := (h 1 one_pos).1
    let i : Fin n := ⟨0,hn⟩
    let x : Space n := EuclideanSpace.single i (|M|+1 : ℝ)
    have hm := hM (x,1) ⟨mem_univ _,zero_le_one,le_rfl⟩
    simp [v,x, Real.norm_eq_abs,
      abs_of_pos (show 0 < |M| + 1 by positivity)] at hm
    linarith [le_abs_self M]

end StripProof

open StripProof

theorem OMA.solution : type_of% @OMA.S_mo_163381_c2.main := by
  intro n
  refine ⟨?_,?_,compactOnly⟩
  · intro u
    refine ⟨⟨trajectory,strips⟩,fun h T _ => restrictBUC h (fun p hp =>
      ⟨hp.1,hp.2.1⟩),?_⟩
    intro h K hK hk
    obtain ⟨M,hM⟩ := hk.bddAbove_image (continuous_snd.continuousOn)
    exact restrictBUC (h (max M 1) (lt_of_lt_of_le one_pos (le_max_right _ _)))
      (fun p hp => ⟨mem_univ _,(hK hp).2,(hM (mem_image_of_mem _ hp)).trans (le_max_left _ _)⟩)
  · refine ⟨viscosity, LipschitzWith.of_dist_le_mul (by
      intro p q
      simp [Prod.dist_eq]),?_,?_⟩
    · intro T _
      exact ⟨⟨T,fun p hp => (abs_of_nonneg hp.2.1).le.trans hp.2.2⟩,
        uniformContinuous_snd.uniformContinuousOn⟩
    · rintro ⟨⟨M,hM⟩,_⟩
      have hm : |(|M| + 1)| ≤ M := hM (0,|M|+1) ⟨mem_univ _,show 0 ≤ |M|+1 by positivity⟩
      linarith [le_abs_self (|M|+1), le_abs_self M]
