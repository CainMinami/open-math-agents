import OMAStatements.S_mo_139433_c2
import Mathlib

namespace P139433
open Set Filter Topology Pointwise OMA.S_mo_139433_c2
open scoped Classical

section counting
variable {G X : Type} [Group G] [MulAction G X]

/-- number of visits -/
noncomputable def cnt (K : Finset G) (E : Set X) (x : X) : ℕ := (K.filter fun g => g • x ∈ E).card

/-- number of elements moved out -/
noncomputable def bad (K : Finset G) (t : G) : ℕ := (K.filter fun g => t * g ∉ K).card

lemma sum_eq (K : Finset G) (E : Set X) (x : X) :
    ∑ g ∈ K, E.indicator (fun _ => (1 : ℝ)) (g • x) = cnt K E x := by
  unfold cnt
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun g _ => by simp [Set.indicator_apply]

lemma bad_eq (K : Finset G) (t : G) : ((t • (K : Set G)) \ K).ncard = bad K t := by
  have : ((t • (K : Set G)) \ K) = (fun g => t * g) '' ((K.filter fun g => t * g ∉ K : Finset G) : Set G) := by
    ext y
    simp only [Set.mem_sdiff, mem_smul_set, smul_eq_mul, Finset.coe_filter, mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨⟨g, hg, rfl⟩, h⟩; exact ⟨g, ⟨hg, h⟩, rfl⟩
    · rintro ⟨g, ⟨hg, h⟩, rfl⟩; exact ⟨⟨g, hg, rfl⟩, h⟩
  rw [this, ncard_image_of_injective _ (mul_right_injective t), ncard_coe_finset]
  rfl

lemma bad_tendsto {F : ℕ → Finset G} (hF : IsFolner F) (T : Finset G) :
    Tendsto (fun n => ((∑ t ∈ T, bad (F n) t : ℕ) : ℝ) / (F n).card) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∑ t ∈ T, (bad (F n) t : ℝ) / (F n).card) atTop (𝓝 (∑ t ∈ T, (0 : ℝ))) := by
    refine tendsto_finsetSum _ fun t _ => ?_
    have := hF.2 t
    simpa only [bad_eq] using this
  simpa [Finset.sum_div] using h

/-- sets with disjoint translates are visited rarely -/
lemma wander (K T : Finset G) (U : Set X)
    (hU : ∀ t ∈ T, ∀ t' ∈ T, ∀ y ∈ U, ∀ y' ∈ U, t • y = t' • y' → t = t') (x : X) :
    T.card * cnt K U x ≤ K.card + ∑ t ∈ T, bad K t := by
  let S := K.filter fun g => g • x ∈ U
  have h1 : ∀ t ∈ T, S.card ≤ (S.filter fun g => t * g ∈ K).card + bad K t := by
    intro t _
    rw [← Finset.card_filter_add_card_filter_not (s := S) (fun g => t * g ∈ K)]
    gcongr
    unfold bad
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have h2 : ∑ t ∈ T, (S.filter fun g => t * g ∈ K).card ≤ K.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun p => p.1 * p.2) ?_ ?_
    · rintro ⟨t, g⟩ hp
      simp at hp ⊢
      exact hp.2.2
    · rintro ⟨t, g⟩ hp ⟨t', g'⟩ hp' he
      simp [S] at hp hp' he
      have := hU t hp.1 t' hp'.1 _ hp.2.1.2 _ hp'.2.1.2 (by rw [smul_smul, smul_smul, he])
      subst this
      simpa using he
  calc T.card * cnt K U x = ∑ t ∈ T, S.card := by simp [cnt, S]
    _ ≤ ∑ t ∈ T, ((S.filter fun g => t * g ∈ K).card + bad K t) := Finset.sum_le_sum h1
    _ ≤ _ := by rw [Finset.sum_add_distrib]; gcongr

/-- a dominated set is visited at most as often as the dominating one, up to boundary terms -/
lemma dom [TopologicalSpace X] (K : Finset G) {A U : Set X} {M : ℕ} {V : Fin M → Set X} {g : Fin M → G}
    (hA : A ⊆ ⋃ i, V i) (hU : ∀ i, g i • V i ⊆ U)
    (hd : Pairwise fun i j => Disjoint (g i • V i) (g j • V j)) (x : X) :
    cnt K A x ≤ cnt K U x + ∑ i, bad K (g i) := by
  have hc : ∀ h : G, ∃ i : Option (Fin M), h • x ∈ A → ∃ j, i = some j ∧ h • x ∈ V j := by
    intro h
    by_cases hh : h • x ∈ A
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hA hh)
      exact ⟨some j, fun _ => ⟨j, rfl, hj⟩⟩
    · exact ⟨none, fun h' => absurd h' hh⟩
  choose i hi using hc
  let sh : G → G := fun h => match i h with
    | some j => g j * h
    | none => h
  have hsh : ∀ h, h • x ∈ A → ∃ j, sh h = g j * h ∧ h • x ∈ V j := by
    intro h hh
    obtain ⟨j, hj, hV⟩ := hi h hh
    exact ⟨j, by simp [sh, hj], hV⟩
  let S := K.filter fun h => h • x ∈ A
  have h1 : (S.filter fun h => sh h ∈ K).card ≤ cnt K U x := by
    refine Finset.card_le_card_of_injOn sh ?_ ?_
    · intro h hh
      simp [S] at hh ⊢
      obtain ⟨j, hj, hV⟩ := hsh h hh.1.2
      refine ⟨hh.2, ?_⟩
      rw [hj, mul_smul]
      exact hU j (smul_mem_smul_set hV)
    · intro h hh h' hh' he
      simp [S] at hh hh' he
      obtain ⟨j, hj, hV⟩ := hsh h hh.1.2
      obtain ⟨j', hj', hV'⟩ := hsh h' hh'.1.2
      have hjj : j = j' := by
        by_contra hne
        refine Set.disjoint_left.1 (hd hne) (smul_mem_smul_set hV) ?_
        have : g j • h • x = g j' • h' • x := by rw [smul_smul, smul_smul, ← hj, ← hj', he]
        rw [this]; exact smul_mem_smul_set hV'
      subst hjj
      rw [hj, hj'] at he
      exact mul_left_cancel he
  have h2 : (S.filter fun h => ¬ sh h ∈ K).card ≤ ∑ i, bad K (g i) := by
    refine (Finset.card_le_card (t := Finset.univ.biUnion fun j => K.filter fun h => g j * h ∉ K) ?_).trans
      Finset.card_biUnion_le
    intro h hh
    simp [S] at hh ⊢
    obtain ⟨j, hj, hV⟩ := hsh h hh.1.2
    exact ⟨hh.1.1, j, hj ▸ hh.2⟩
  have h3 := Finset.card_filter_add_card_filter_not (s := S) (fun h => sh h ∈ K)
  have h4 : cnt K A x = S.card := rfl
  omega

/-- uniform smallness of the visit frequencies gives orbit capacity zero -/
lemma ocap_zero {F : ℕ → Finset G} (hF : IsFolner F) {A : Set X}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : X, (cnt (F n) A x : ℝ) ≤ ε * (F n).card) : ocap F A = 0 := by
  unfold ocap
  refine Tendsto.limsup_eq ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn => ?_⟩
  have hpos : (0 : ℝ) < (F n).card := by exact_mod_cast (hF.1 n).card_pos
  simp only [sum_eq]
  have h0 : (0 : ℝ) ≤ ⨆ x : X, (cnt (F n) A x : ℝ) := Real.iSup_nonneg fun _ => by positivity
  have h1 : ⨆ x : X, (cnt (F n) A x : ℝ) ≤ ε / 2 * (F n).card :=
    Real.iSup_le (hN n hn) (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), one_div_mul_eq_div, div_lt_iff₀ hpos]
  nlinarith

lemma card_large [Infinite G] {F : ℕ → Finset G} (hF : IsFolner F) (N : ℕ) :
    ∀ᶠ n in atTop, N ≤ (F n).card := by
  obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq G N
  filter_upwards [(bad_tendsto hF T).eventually (gt_mem_nhds one_pos)] with n hn
  have hpos : (0 : ℝ) < (F n).card := by exact_mod_cast (hF.1 n).card_pos
  rw [div_lt_one hpos] at hn
  have hn' : ∑ t ∈ T, bad (F n) t < (F n).card := by exact_mod_cast hn
  obtain ⟨g, hg, hg'⟩ : ∃ g ∈ F n, g ∉ T.biUnion fun t => (F n).filter fun g => t * g ∉ F n := by
    by_contra hc
    push Not at hc
    exact absurd (Finset.card_le_card hc) (not_le.2 (Finset.card_biUnion_le.trans_lt hn'))
  rw [← hT]
  refine Finset.card_le_card_of_injOn (fun t => t * g) ?_ (fun a _ b _ h => mul_right_cancel h)
  intro t ht
  by_contra hc
  exact hg' (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_filter.2 ⟨hg, hc⟩⟩)

/-- finite sets visited injectively -/
lemma ocap_finite [Infinite G] {F : ℕ → Finset G} (hF : IsFolner F) {A : Set X} (hA : A.Finite)
    (hi : ∀ (x : X) (g h : G), g • x ∈ A → g • x = h • x → g = h) : ocap F A = 0 := by
  refine ocap_zero hF fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((hA.toFinset.card : ℝ) / ε)
  filter_upwards [card_large hF N] with n hn x
  have h1 : cnt (F n) A x ≤ hA.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun g => g • x) ?_ ?_
    · intro g hg; simp at hg ⊢; exact hg.2
    · intro g hg h _ he
      simp at hg
      exact hi x g h hg.2 he
  rw [div_lt_iff₀ hε] at hN
  have h2 : (N : ℝ) ≤ (F n).card := by exact_mod_cast hn
  have h3 : (cnt (F n) A x : ℝ) ≤ hA.toFinset.card := by exact_mod_cast h1
  nlinarith

end counting

section actions
variable {G X : Type} [Group G] [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]

lemma free_inj (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) {x : X} {g h : G} (he : g • x = h • x) :
    g = h := by
  have := hfree (h⁻¹ * g) x (by rw [mul_smul, he, inv_smul_smul])
  exact (inv_mul_eq_one.1 this).symm

lemma wander_exists [Nonempty X] (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) (T : Finset G) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      ∀ t ∈ T, ∀ t' ∈ T, ∀ y ∈ U, ∀ y' ∈ U, t • y = t' • y' → t = t' := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨W, hW, hd⟩ := (T.finite_toSet.image fun t => t • x).t2_separation
  refine ⟨⋂ t ∈ T, (fun y => t • y) ⁻¹' W (t • x), ?_, ⟨x, ?_⟩, ?_⟩
  · exact isOpen_biInter_finset fun t _ => (hW _).2.preimage (continuous_const_smul t)
  · exact mem_iInter₂.2 fun t _ => (hW _).1
  · intro t ht t' ht' y hy y' hy' he
    by_contra hne
    have h1 : t • y ∈ W (t • x) := mem_iInter₂.1 hy t ht
    have h2 : t' • y' ∈ W (t' • x) := mem_iInter₂.1 hy' t' ht'
    exact Set.disjoint_left.1 (hd ⟨t, ht, rfl⟩ ⟨t', ht', rfl⟩ fun h => hne (free_inj hfree h)) h1 (he ▸ h2)

lemma thin_ocap [Infinite G] [Nonempty X] {F : ℕ → Finset G} (hF : IsFolner F)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) {A : Set X} (hA : Thin G A) : ocap F A = 0 := by
  refine ocap_zero hF fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq G N
  obtain ⟨U, hUo, hUn, hU⟩ := wander_exists (X := X) hfree T
  obtain ⟨M, V, g, -, hAV, hVU, hd⟩ := hA.2 U hUo hUn
  have h2 : Tendsto (fun n => ∑ i : Fin M, (bad (F n) (g i) : ℝ) / (F n).card) atTop
      (𝓝 (∑ i : Fin M, (0 : ℝ))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    simpa only [bad_eq] using hF.2 (g i)
  rw [Finset.sum_const_zero] at h2
  have hε4 : (0 : ℝ) < ε / 4 := by positivity
  have hε5 : (0 : ℝ) < N * (ε / 4) := by positivity
  filter_upwards [(bad_tendsto hF T).eventually (gt_mem_nhds hε5),
    h2.eventually (gt_mem_nhds hε4)] with n h3 h4 x
  have hpos : (0 : ℝ) < (F n).card := by exact_mod_cast (hF.1 n).card_pos
  rw [← Finset.sum_div, div_lt_iff₀ hpos] at h4
  rw [div_lt_iff₀ hpos] at h3
  have h5 : ((T.card * cnt (F n) U x : ℕ) : ℝ) ≤ ((F n).card + ∑ t ∈ T, bad (F n) t : ℕ) := by
    exact_mod_cast wander (F n) T U hU x
  have h6 : (cnt (F n) A x : ℝ) ≤ (cnt (F n) U x + ∑ i, bad (F n) (g i) : ℕ) := by
    exact_mod_cast dom (F n) hAV hVU hd x
  rw [hT] at h5
  push_cast at h3 h5 h6
  rw [div_lt_iff₀ hε] at hN
  have h7 : (N : ℝ) * cnt (F n) U x ≤ N * ((3 / 4) * ε * (F n).card) := by nlinarith
  have h8 := le_of_mul_le_mul_left h7 hN0
  nlinarith

lemma returns [Infinite G] [CompactSpace X] (hmin : ∀ x : X, Dense (MulAction.orbit G x))
    {U : Set X} (hU : IsOpen U) (hUn : U.Nonempty) (a : X) : {g : G | g • a ∈ U}.Infinite := by
  intro hfin
  have hcov : (univ : Set X) ⊆ ⋃ g : G, (fun y => g • y) ⁻¹' U := by
    intro y _
    obtain ⟨_, hz, g, rfl⟩ := (hmin y).inter_open_nonempty U hU hUn
    exact mem_iUnion.2 ⟨g, hz⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover _
    (fun g : G => hU.preimage (continuous_const_smul g)) hcov
  refine infinite_univ (α := G) ((T.finite_toSet.biUnion fun t _ => hfin.image fun g => t⁻¹ * g).subset ?_)
  intro h _
  obtain ⟨t, ht, hm⟩ := mem_iUnion₂.1 (hT (mem_univ (h • a)))
  refine mem_iUnion₂.2 ⟨t, ht, t * h, ?_, by simp⟩
  have : t • h • a ∈ U := hm
  rwa [smul_smul] at this

lemma finite_thin [Infinite G] [CompactSpace X] (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    (hmin : ∀ x : X, Dense (MulAction.orbit G x)) {A : Set X} (hA : A.Finite) : Thin G A := by
  refine ⟨hA.isClosed, fun U hU hUn => ?_⟩
  have sel : ∀ s : Finset X, ∃ f : X → G, (∀ a ∈ s, f a • a ∈ U) ∧ InjOn (fun a => f a • a) s := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, by simp, by simp⟩
    | insert b s hb ih =>
      obtain ⟨f, h1, h2⟩ := ih
      have hinf : ((fun g : G => g • b) '' {g : G | g • b ∈ U}).Infinite :=
        (returns hmin hU hUn b).image fun g _ h _ he => free_inj hfree he
      obtain ⟨_, ⟨g, hg, rfl⟩, hn⟩ := hinf.exists_notMem_finset (s.image fun a => f a • a)
      have hne : ∀ a ∈ s, a ≠ b := fun a ha h => hb (h ▸ ha)
      refine ⟨Function.update f b g, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha
        · simpa using hg
        · rw [Function.update_of_ne (hne a ha)]; exact h1 a ha
      · intro a ha c hc he
        rw [Finset.mem_coe, Finset.mem_insert] at ha hc
        dsimp at he
        rcases ha with rfl | ha <;> rcases hc with rfl | hc
        · rfl
        · rw [Function.update_self, Function.update_of_ne (hne c hc)] at he
          exact (hn (Finset.mem_image.2 ⟨c, hc, he.symm⟩)).elim
        · rw [Function.update_self, Function.update_of_ne (hne a ha)] at he
          exact (hn (Finset.mem_image.2 ⟨a, ha, he⟩)).elim
        · rw [Function.update_of_ne (hne a ha), Function.update_of_ne (hne c hc)] at he
          exact h2 ha hc he
  obtain ⟨f, hf, hinj⟩ := sel hA.toFinset
  obtain ⟨W, hW, hd⟩ := (hA.image fun a => f a • a).t2_separation
  let e := hA.toFinset.equivFin
  have hmem : ∀ i, ((e.symm i : hA.toFinset) : X) ∈ A := fun i => hA.mem_toFinset.1 (e.symm i).2
  refine ⟨hA.toFinset.card, fun i => (fun y => f (e.symm i) • y) ⁻¹' (W (f (e.symm i) • (e.symm i : X)) ∩ U),
    fun i => f (e.symm i), ?_, ?_, ?_, ?_⟩
  · exact fun i => ((hW _).2.inter hU).preimage (continuous_const_smul _)
  · intro a ha
    have ha' := hA.mem_toFinset.2 ha
    refine mem_iUnion.2 ⟨e ⟨a, ha'⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨(hW _).1, hf a ha'⟩
  · rintro i _ ⟨y, hy, rfl⟩
    exact hy.2
  · intro i j hij
    have hne : f (e.symm i) • (e.symm i : X) ≠ f (e.symm j) • (e.symm j : X) := fun h =>
      hij (e.symm.injective (Subtype.ext (hinj (e.symm i).2 (e.symm j).2 h)))
    refine (hd ⟨_, hmem i, rfl⟩ ⟨_, hmem j, rfl⟩ hne).mono ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩; exact hy.1
    · rintro _ ⟨y, hy, rfl⟩; exact hy.1

end actions

/-! ### the translation action of ℤ on its one-point compactification -/

instance act : MulAction (Multiplicative ℤ) (OnePoint ℤ) where
  smul g x := OnePoint.map (fun k => g.toAdd + k) x
  one_smul x := by
    show OnePoint.map (fun k => (1 : Multiplicative ℤ).toAdd + k) x = x
    induction x using OnePoint.rec <;> simp
  mul_smul g h x := by
    show OnePoint.map _ x = OnePoint.map _ (OnePoint.map _ x)
    induction x using OnePoint.rec <;> simp [add_assoc]

lemma act_coe (g : Multiplicative ℤ) (k : ℤ) : g • (k : OnePoint ℤ) = ((g.toAdd + k : ℤ) : OnePoint ℤ) := rfl
lemma act_infty (g : Multiplicative ℤ) : g • (OnePoint.infty : OnePoint ℤ) = OnePoint.infty := rfl

instance : ContinuousConstSMul (Multiplicative ℤ) (OnePoint ℤ) where
  continuous_const_smul g := by
    have h := ((Homeomorph.addLeft g.toAdd).onePointCongr).continuous
    exact h

def two : Set (OnePoint ℤ) := {((0 : ℤ) : OnePoint ℤ), ((1 : ℤ) : OnePoint ℤ)}

lemma two_finite : two.Finite := (finite_singleton _).insert _

lemma two_not_thin : ¬ Thin (Multiplicative ℤ) two := by
  rintro ⟨-, h⟩
  have hopen : IsOpen ({((0 : ℤ) : OnePoint ℤ)} : Set (OnePoint ℤ)) := by
    have := OnePoint.isOpenEmbedding_coe.isOpenMap ({0} : Set ℤ) (isOpen_discrete _)
    simpa using this
  obtain ⟨M, V, g, -, hA, hU, hd⟩ := h _ hopen (singleton_nonempty _)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hA (show ((0 : ℤ) : OnePoint ℤ) ∈ two from Or.inl rfl))
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hA (show ((1 : ℤ) : OnePoint ℤ) ∈ two from Or.inr rfl))
  have h1 := hU i (smul_mem_smul_set hi)
  have h2 := hU j (smul_mem_smul_set hj)
  by_cases hij : i = j
  · subst hij
    rw [mem_singleton_iff, act_coe, OnePoint.coe_eq_coe] at h1 h2
    omega
  · refine Set.disjoint_left.1 (hd hij) (smul_mem_smul_set hi) ?_
    rw [mem_singleton_iff] at h1 h2
    rw [h1, ← h2]
    exact smul_mem_smul_set hj

lemma two_ocap {F : ℕ → Finset (Multiplicative ℤ)} (hF : IsFolner F) : ocap F two = 0 := by
  refine ocap_finite hF two_finite ?_
  intro x g h hg he
  induction x using OnePoint.rec with
  | infty => rw [act_infty] at hg; simp [two] at hg
  | coe k =>
    rw [act_coe, act_coe, OnePoint.coe_eq_coe] at he
    exact Multiplicative.toAdd.injective (by omega)

end P139433

open P139433 OMA.S_mo_139433_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_139433_c2.main := by
  refine ⟨?_, OnePoint ℤ, inferInstance, act, inferInstance, inferInstance, inferInstance, two,
    two_finite.isClosed, fun F hF => two_ocap hF, two_not_thin⟩
  intro G X _ _ _ _ _ _ _ _ F hF hfree
  refine ⟨fun A hA => thin_ocap hF hfree hA, fun hmin A hA => ⟨?_, finite_thin hfree hmin hA⟩⟩
  exact ocap_finite hF hA fun x g h _ he => free_inj hfree he
