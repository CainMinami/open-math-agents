import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1

private theorem h1_image_mass_nonneg {n : Type} [Fintype n] [DecidableEq n]
    (w : Equiv.Perm n → ℝ)
    (hw : ∀ I J : Finset n, 0 ≤ ∑ σ : Equiv.Perm n,
      w σ * (if ∀ i ∈ I, σ i ∈ J then (1 : ℝ) else 0))
    (I J : Finset n) :
    0 ≤ ∑ σ : Equiv.Perm n, if I.image σ = J then w σ else 0 := by
  by_cases h : I.card = J.card
  · refine (hw I J).trans_eq (Finset.sum_congr rfl fun σ _ => ?_)
    have e : (∀ i ∈ I, σ i ∈ J) ↔ I.image σ = J := by
      rw [← Finset.image_subset_iff]
      exact ⟨fun h' => Finset.eq_of_subset_of_card_le h'
        (by rw [Finset.card_image_of_injective I σ.injective, h]), Eq.subset⟩
    simp [e]
  · refine (Finset.sum_eq_zero fun σ _ => if_neg fun e => h ?_).ge
    rw [← e, Finset.card_image_of_injective I σ.injective]

/-- Layer cake: the directed cut inequalities give the maximizing orientation bound. -/
private lemma h1_signed_max {n : Type} [Fintype n] [DecidableEq n]
    (w : Equiv.Perm n → ℝ)
    (hw : ∀ I J : Finset n, 0 ≤ ∑ σ : Equiv.Perm n,
      w σ * (if ∀ i ∈ I, σ i ∈ J then (1 : ℝ) else 0))
    (r s : n) (f : n → ℝ) :
    (∑ σ : Equiv.Perm n, w σ * f (σ s)) ≤
      ∑ σ : Equiv.Perm n, w σ * max (f (σ r)) (f (σ s)) := by
  classical
  have h : 0 ≤ ∫ t : ℝ, ∑ σ : Equiv.Perm n,
      (Set.Ico (f (σ s)) (f (σ r))).indicator (fun _ => w σ) t :=
    MeasureTheory.integral_nonneg fun t => by
      let J := Finset.univ.filter fun b => t < f b
      let F (I : Finset n) : ℝ := if r ∈ I ∧ s ∉ I then 1 else 0
      have e (I : Finset n) (σ : Equiv.Perm n) :
          I.image σ = J ↔ I = (Equiv.finsetCongr σ).symm J := by
        rw [Equiv.eq_symm_apply, Equiv.finsetCongr_apply, Finset.map_eq_image]; rfl
      refine (Finset.sum_nonneg fun I (_ : I ∈ Finset.univ) =>
        mul_nonneg (h1_image_mass_nonneg w hw I J)
          (show 0 ≤ F I by dsimp [F]; positivity)).trans_eq ?_
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp [e, ite_mul]
      simp [F, J, Set.indicator_apply, and_comm]
  rw [MeasureTheory.integral_finsetSum _ fun σ _ =>
    (MeasureTheory.integrable_indicator_iff measurableSet_Ico).2
      (MeasureTheory.integrableOn_const (by simp))] at h
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  refine h.trans_eq (Finset.sum_congr rfl fun σ _ => ?_)
  rw [MeasureTheory.integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico,
    ← mul_sub, ← max_sub_sub_right, sub_self, smul_eq_mul, mul_comm]

open FunOnFinite in
/-- Separate the desired row marginal from the compact convex set of marginals of
probability distributions with the prescribed unordered pair masses. -/
private theorem h1_two_rows {n : Type} [Fintype n] [DecidableEq n]
    (w : Equiv.Perm n → ℝ)
    (hw₁ : (∑ σ, w σ) = 1)
    (hw : ∀ I J : Finset n, 0 ≤ ∑ σ : Equiv.Perm n,
      w σ * (if ∀ i ∈ I, σ i ∈ J then (1 : ℝ) else 0))
    (r s : n) :
    ∃ t : Equiv.Perm n → ℝ,
      (∀ σ, 0 ≤ t σ) ∧ (∑ σ, t σ) = 1 ∧
      ∀ S ⊆ ({r,s} : Finset n), ∀ J : Finset n,
        (∑ σ : Equiv.Perm n, if S.image σ = J then w σ else 0) =
          ∑ σ : Equiv.Perm n, if S.image σ = J then t σ else 0 := by
  classical
  let p (σ : Equiv.Perm n) := ({r,s} : Finset n).image σ
  let q := linearMap ℝ ℝ p
  let row := linearMap ℝ ℝ fun σ : Equiv.Perm n => σ s
  have hmem : row w ∈ row '' (stdSimplex ℝ _ ∩ q ⁻¹' {q w}) := by
    by_contra hbad
    obtain ⟨F, u, hu, hwu⟩ := geometric_hahn_banach_closed_point
      (((convex_stdSimplex ℝ _).inter ((convex_singleton _).linear_preimage q)).linear_image row)
      (((isCompact_stdSimplex ℝ _).inter_right
        (isClosed_singleton.preimage q.continuous_of_finiteDimensional)).image
          row.continuous_of_finiteDimensional).isClosed hbad
    let f (j : n) := F (Pi.single j 1)
    have eval (g : Equiv.Perm n → n) : F (linearMap ℝ ℝ g w) = ∑ σ, w σ * f (g σ) := by
      have e (j : n) (c : ℝ) : F (Pi.single j c) = c * f j := by
        rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
      conv_lhs => rw [← Finset.univ_sum_single w]
      simp only [map_sum, linearMap_piSingle, e]
    let g (τ : Equiv.Perm n) :=
      Classical.epsilon fun σ => p σ = p τ ∧ ∀ ρ, p ρ = p τ → f (ρ s) ≤ f (σ s)
    have hg (τ : Equiv.Perm n) : p (g τ) = p τ ∧ ∀ ρ, p ρ = p τ → f (ρ s) ≤ f (g τ s) :=
      Classical.epsilon_spec (p := fun σ => p σ = p τ ∧ ∀ ρ, p ρ = p τ → f (ρ s) ≤ f (σ s)) (by
        simpa using Finset.exists_max_image (Finset.univ.filter fun σ => p σ = p τ)
          (fun σ => f (σ s)) ⟨τ, by simp⟩)
    have ht : linearMap ℝ ℝ g w ∈ stdSimplex ℝ _ ∩ q ⁻¹' {q w} := by
      refine ⟨⟨fun σ => ?_, ?_⟩, ?_⟩
      · rw [linearMap_apply_apply]
        rcases (Finset.univ.filter fun τ => g τ = σ).eq_empty_or_nonempty with h | ⟨τ, h⟩
        · simp [h]
        obtain rfl := (Finset.mem_filter.1 h).2
        refine (h1_image_mass_nonneg w hw {r,s} (p τ)).trans_eq ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ρ _ => if_congr
          ⟨fun h => ?_, fun h => (hg ρ).1.symm.trans (h ▸ (hg τ).1)⟩ rfl rfl
        simp only [g, show p ρ = p τ from h]
      · simp only [linearMap_apply_apply, Finset.sum_fiberwise, hw₁]
      · change q (linearMap ℝ ℝ g w) = q w
        rw [← LinearMap.comp_apply, ← linearMap_comp, show p ∘ g = p from funext fun τ => (hg τ).1]
    have hlt := (hu _ ⟨_, ht, rfl⟩).trans hwu
    rw [← LinearMap.comp_apply, ← linearMap_comp, eval, eval] at hlt
    refine (h1_signed_max w hw r s f).not_gt (lt_of_eq_of_lt ?_ hlt)
    refine Finset.sum_congr rfl fun τ _ => congrArg _ (le_antisymm (max_le ?_ ((hg τ).2 τ rfl)) ?_)
    · simpa using (hg τ).2 (τ * Equiv.swap r s) (by simp [p, Finset.image_insert, Finset.pair_comm])
    · have h : g τ s ∈ p τ := (hg τ).1 ▸ Finset.mem_image_of_mem _ (by simp)
      simp [p] at h
      rcases h with h | h <;> simp [h]
  obtain ⟨t, ⟨⟨ht₀, ht₁⟩, (ht₂ : q t = q w)⟩, htrow⟩ := hmem
  refine ⟨t, ht₀, ht₁, fun S hS J => ?_⟩
  let I (σ : Equiv.Perm n) := S.image σ
  suffices linearMap ℝ ℝ I w = linearMap ℝ ℝ I t by
    simpa only [I, linearMap_apply_apply, Finset.sum_filter] using congrFun this J
  have one (x : n) (hx : linearMap ℝ ℝ (fun σ : Equiv.Perm n => σ x) w =
      linearMap ℝ ℝ (fun σ => σ x) t) (h : ∀ i ∈ S, i = x) :
      linearMap ℝ ℝ I w = linearMap ℝ ℝ I t := by
    rw [show I = (fun j => S.image fun _ => j) ∘ fun σ => σ x from
      funext fun σ => Finset.image_congr fun i hi => by rw [h i hi], linearMap_comp,
      LinearMap.comp_apply, LinearMap.comp_apply, hx]
  by_cases hr : r ∈ S
  · by_cases hs : s ∈ S
    · rw [show I = p by simp only [I, p, hS.antisymm (show {r,s} ⊆ S by simp [Finset.insert_subset_iff, hr, hs])]]
      exact ht₂.symm
    refine one r ?_ fun i hi =>
      (by simpa using hS hi : i = r ∨ i = s).resolve_right fun h => hs (h ▸ hi)
    funext j
    have hrs : r ≠ s := fun h => hs (h ▸ hr)
    have key (x : Equiv.Perm n → ℝ) : (∑ σ, if j ∈ p σ then x σ else 0) =
        (∑ σ, if σ r = j then x σ else 0) + ∑ σ, if σ s = j then x σ else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have := σ.injective.ne hrs
      by_cases h : σ r = j <;> by_cases h' : σ s = j <;> simp_all [p, eq_comm]
    have hp := congrFun (show linearMap ℝ ℝ ((j ∈ ·) ∘ p) t = linearMap ℝ ℝ ((j ∈ ·) ∘ p) w by
      rw [linearMap_comp]; exact congrArg (linearMap ℝ ℝ (j ∈ ·)) ht₂) True
    have hj := congrFun htrow j
    simp only [row, linearMap_apply_apply, Finset.sum_filter, Function.comp_apply, eq_iff_iff,
      iff_true] at hp hj ⊢
    linarith [key w, key t]
  · exact one s htrow.symm fun i hi =>
      (by simpa using hS hi : i = r ∨ i = s).resolve_left fun h => hr (h ▸ hi)

theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1.H1 := by
  classical
  intro n _ _ w hw₁ hw T hT
  rcases isEmpty_or_nonempty n with _ | _
  · exact ⟨w, fun σ => by rw [Fintype.sum_subsingleton w σ] at hw₁; simp [hw₁], hw₁,
      fun _ _ _ => rfl⟩
  obtain ⟨r, s, h⟩ : ∃ r s : n, T ⊆ {r,s} := by
    rcases T.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
    · have a := Classical.arbitrary n
      exact ⟨a, a, Finset.empty_subset _⟩
    obtain ⟨s, hs⟩ := Finset.card_le_one_iff_subset_singleton.mp
      (show (T.erase r).card ≤ 1 by rw [Finset.card_erase_of_mem hr]; omega)
    exact ⟨r, s, Finset.subset_insert_iff.mpr hs⟩
  obtain ⟨t, ht₀, ht₁, ht⟩ := h1_two_rows w hw₁ hw r s
  exact ⟨t, ht₀, ht₁, fun S hS => ht S (hS.trans h)⟩
