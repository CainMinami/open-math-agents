import OMAStatements.S_mo_77949_c2

namespace OMA.S_mo_77949_c2
open scoped InnerProductSpace
open Module
variable {V : Type} [Fintype V] [Nonempty V] {k : ℕ} (F : KMap V k)

private theorem dimension (hk : 1 ≤ k) (hc : Connected F) :
    finrank ℝ (cycles F) = (k - 1) * Fintype.card V + 1 := by
  let a := Classical.arbitrary V
  have ker : (grad F).ker = Submodule.span ℝ ({1} : Set (V → ℝ)) := by
    ext p
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro h
      have const : ∀ x y, p x = p y := by
        intro x y
        induction hc x y with
        | rel v w hw =>
          have eq := congrArg (fun z : Flow F => z.ofLp ⟨v, w, hw⟩) h
          exact (sub_eq_zero.mp (show p w - p v = 0 from eq)).symm
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ij => exact ih.trans ij
      exact ⟨p a, by funext x; simpa using const a x⟩
    · rintro ⟨r, rfl⟩
      ext e
      change r * 1 - r * 1 = 0
      ring
  have rank := (grad F).finrank_range_add_finrank_ker
  rw [ker, finrank_span_singleton (by exact one_ne_zero), finrank_pi] at rank
  have total := (grad F).range.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace, Fintype.card_sigma] at total
  simp only [Fintype.card_coe, F.card_targets, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at total
  unfold cycles
  rw [Nat.sub_mul, one_mul, Nat.mul_comm k]
  have bound := Nat.mul_le_mul_left (Fintype.card V) hk
  rw [Nat.mul_one] at bound
  omega

private theorem minimalExists : ∃ s, MinimalClosed F s := by
  classical
  let P := fun s : Finset V => s.Nonempty ∧ ∀ v ∈ s, F.targets v ⊆ s
  let A := Finset.univ.filter P
  have hu : (Finset.univ : Finset V) ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty,
      fun _ _ => Finset.subset_univ _⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image A Finset.card ⟨_, hu⟩
  obtain ⟨hn, hcl⟩ := (Finset.mem_filter.mp hs).2
  refine ⟨s, hn, hcl, fun t ht htc hts => Finset.eq_of_subset_of_card_le hts ?_⟩
  exact hmin t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, htc⟩)

omit [Nonempty V] in
private theorem conserved (F : KMap V 1) (s : Finset V) (hs : MinimalClosed F s) :
    indicator F s ∈ cycles F := by
  classical
  choose f hf using fun v => Finset.card_eq_one.mp (F.card_targets v)
  have mem (v w : V) : w ∈ F.targets v ↔ w = f v := by simp [hf]
  have sub : s.image f ⊆ s := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact hs.2.1 v hv ((mem v _).mpr rfl)
  have im : s.image f = s := by
    apply hs.2.2 _ (hs.1.image f) _ sub
    intro v hv w hw
    rw [(mem v w).mp hw]
    exact Finset.mem_image_of_mem f (sub hv)
  have inj : Set.InjOn f ↑s := Finset.card_image_iff.mp (congrArg Finset.card im)
  apply (Submodule.mem_orthogonal _ _).mpr
  rintro _ ⟨p, rfl⟩
  rw [PiLp.inner_apply, Fintype.sum_sigma]
  have term (v : V) :
      (∑ w : ↥(F.targets v), inner ℝ ((grad F p).ofLp ⟨v,w⟩)
        ((indicator F s).ofLp ⟨v,w⟩)) = if v ∈ s then p (f v) - p v else 0 := by
    let inst : Unique ↥(F.targets v) :=
      { default := ⟨f v, (mem v _).mpr rfl⟩
        uniq := fun w => Subtype.ext ((mem v _).mp w.property) }
    rw [Fintype.sum_unique]
    change inner ℝ (p (f v) - p v) (if v ∈ s then (1 : ℝ) else 0) = _
    split <;> simp
  simp_rw [term]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_sub_distrib,
    ← Finset.sum_image inj, im, sub_self]

omit [Fintype V] [Nonempty V] in
private theorem target (hk : 1 ≤ k) (v : V) : (F.targets v).Nonempty :=
  Finset.card_pos.mp (by rw [F.card_targets]; exact hk)

private theorem projection (hk : 1 ≤ k) :
    ∃! c : Flow F, c ≠ 0 ∧ c ∈ cycles F ∧ unitWeights F - c ∈ (grad F).range := by
  obtain ⟨g,c,h,hu⟩ := Submodule.existsUnique_add_of_isCompl
    (Submodule.isCompl_orthogonal (K := (grad F).range))
    (unitWeights F)
  refine ⟨c, ⟨?_, c.property, ?_⟩, ?_⟩
  · intro hz
    rw [hz, add_zero] at h
    obtain ⟨p,hp⟩ := (show unitWeights F ∈ (grad F).range by rw [← h]; exact g.property)
    obtain ⟨v,_,hv⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
    obtain ⟨w,hw⟩ := target F hk v
    have eq : p w - p v = 1 := congrArg (fun x : Flow F => x.ofLp ⟨v,w,hw⟩) hp
    linarith [hv w (Finset.mem_univ w)]
  · rw [← h, add_sub_cancel_right]
    exact g.property
  · rintro y ⟨_,hy,hd⟩
    exact congrArg Subtype.val (hu ⟨_,hd⟩ ⟨_,hy⟩ (sub_add_cancel _ _)).2

private theorem recover (F : KMap V 1) (hc : Connected F) (c : Flow F)
    (hc₁ : c ∈ cycles F) (hc₂ : unitWeights F - c ∈ (grad F).range)
    (s : Finset V) (hs : MinimalClosed F s) : c = indicator F s := by
  classical
  obtain ⟨v,hv⟩ := hs.1
  obtain ⟨w,hw⟩ := target F le_rfl v
  have nz : indicator F s ≠ 0 := by
    intro h
    have eq := congrArg (fun z : Flow F => z.ofLp ⟨v,w,hw⟩) h
    simp [indicator, hv] at eq
  have span : Submodule.span ℝ {indicator F s} = cycles F := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (conserved F s hs)
    · rw [finrank_span_singleton nz, dimension F le_rfl hc]
      simp
  have orth : inner ℝ (unitWeights F - indicator F s) (indicator F s) = 0 := by
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro e _
    by_cases h : e.1 ∈ s <;> simp [unitWeights, indicator, h]
  have hd := (cycles F).sub_mem hc₁ (conserved F s hs)
  have zero := (Submodule.mem_orthogonal _ _).mp hd _ hc₂
  rw [← span, Submodule.mem_span_singleton] at hd
  obtain ⟨r,hr⟩ := hd
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  nth_rw 1 [show c - indicator F s = (unitWeights F - indicator F s) -
    (unitWeights F - c) by abel]
  rw [inner_sub_left, zero, sub_zero, ← hr, inner_smul_right, orth, mul_zero]

end OMA.S_mo_77949_c2
open OMA.S_mo_77949_c2

theorem OMA.solution : type_of% @OMA.S_mo_77949_c2.main := by
  classical
  intro V inst ne k F hk hc
  obtain ⟨c, ⟨hn,hc₁,hc₂⟩, hu⟩ := projection F hk
  refine ⟨dimension F hk hc, c, ⟨hn,hc₁,hc₂,?_⟩, ?_⟩
  · intro he
    subst k
    obtain ⟨s,hs⟩ := minimalExists F
    have eq := recover F hc c hc₁ hc₂ s hs
    refine ⟨s,hs,?_,?_,eq⟩
    · obtain ⟨v,hv⟩ := hs.1
      obtain ⟨w,hw⟩ := target F hk v
      exact Finset.one_lt_card.mpr ⟨v,hv,w,hs.2.1 v hv hw,
        fun h => F.no_loop v (h.symm ▸ hw)⟩
    · intro t ht
      have same := (recover F hc c hc₁ hc₂ t ht).symm.trans eq
      ext v
      obtain ⟨w,hw⟩ := target F hk v
      have val := congrArg (fun z : Flow F => z.ofLp ⟨v,w,hw⟩) same
      by_cases hv : v ∈ t <;> by_cases hv' : v ∈ s <;>
        simp [indicator, hv, hv'] at val ⊢
  · exact fun y hy => hu y ⟨hy.1, hy.2.1, hy.2.2.1⟩
