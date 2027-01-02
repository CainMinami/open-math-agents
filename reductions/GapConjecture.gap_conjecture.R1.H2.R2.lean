import OMAReductions.R_GapConjecture_gap_conjecture_R1

/-!
# Passing the growth gap to a quotient with virtually nilpotent proper quotients

Order the kernels that retain superpolynomial growth by inclusion. If growth
drops at a chain union, the first two hypotheses give finitely many normal
generators there. They already occur together at a single stage of the chain.
This gives a maximal kernel. Exact transport of word balls controls the
growth of the resulting quotient in the original marking.
-/

namespace OMA.R_GapConjecture_gap_conjecture_R1_H2_R2

open Filter GromovPolynomialGrowth

/-- The weak growth criterion for virtual nilpotence. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (S : Set G), S.Finite → Subgroup.closure S = ⊤ →
    ¬ HasSuperPolynomialGrowth G → Group.IsVirtuallyNilpotent G

/-- Finite relations for a virtually nilpotent quotient of a finitely generated group. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (S : Set G), S.Finite → Subgroup.closure S = ⊤ →
    ∀ (N : Subgroup G) [N.Normal], Group.IsVirtuallyNilpotent (G ⧸ N) →
      N.IsFinitelyNormallyGenerated

/-- Only the gap for groups with virtually nilpotent proper quotients. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] (S : Set G), S.Finite → Subgroup.closure S = ⊤ →
    HasSuperPolynomialGrowth G →
    (∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → Group.IsVirtuallyNilpotent (G ⧸ N)) →
    ¬ (∃ c : ℝ, 1 < c ∧ ∀ᶠ n : ℕ in atTop, c ^ n ≤ (GrowthFunction S n : ℝ)) →
    ∃ C : ℕ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, Real.exp (Real.sqrt (n : ℝ)) ≤ (GrowthFunction S (C * n) : ℝ)

variable {G Q : Type} [Group G] [Group Q]

private lemma finiteBall {S : Set G} (hs : S.Finite) (n : ℕ) : (CayleyBall S n).Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton (1 : G)).subset
    rintro _ ⟨l, hl, _, rfl⟩
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this]
  | succ n ih =>
    have hf := (hs.union (hs.image fun x => x⁻¹)).image2 (· * ·) ih
    apply (hf.insert 1).subset
    rintro _ ⟨l, hl, hw, rfl⟩
    cases l with
    | nil => simp
    | cons x l =>
      refine Or.inr ⟨x, ?_, l.prod, ⟨l, ?_, ?_, rfl⟩, List.prod_cons.symm⟩
      · rcases hw x (by simp) with hx | hx
        · exact Or.inl hx
        · exact Or.inr ⟨x⁻¹, hx, inv_inv x⟩
      · simpa using hl
      · exact fun y hy => hw y (List.mem_cons_of_mem _ hy)

private lemma liftWord (f : G →* Q) (S : Set G) (l : List Q)
    (h : ∀ x ∈ l, x ∈ f '' S ∨ x⁻¹ ∈ f '' S) :
    ∃ w : List G, w.length = l.length ∧ (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧ f w.prod = l.prod := by
  induction l with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x l ih =>
    obtain ⟨w, hw, ha, hp⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx : ∃ z : G, (z ∈ S ∨ z⁻¹ ∈ S) ∧ f z = x := by
      rcases h x (by simp) with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
      · exact ⟨z, Or.inl hz, he⟩
      · exact ⟨z⁻¹, Or.inr (by simpa using hz), by rw [map_inv, he, inv_inv]⟩
    obtain ⟨z, hz, he⟩ := hx
    refine ⟨z :: w, by simp [hw], ?_, by simp [hp, he]⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hz
    · exact ha y hy

private lemma imageBall (f : G →* Q) (S : Set G) (n : ℕ) :
    CayleyBall (f '' S) n = f '' CayleyBall S n := by
  ext x
  constructor
  · rintro ⟨l, hl, ha, rfl⟩
    obtain ⟨w, hw, hb, hp⟩ := liftWord f S l ha
    exact ⟨w.prod, ⟨w, hw.le.trans hl, hb, rfl⟩, hp⟩
  · rintro ⟨_, ⟨w, hw, ha, rfl⟩, rfl⟩
    refine ⟨w.map f, by simpa using hw, ?_, (map_list_prod f w).symm⟩
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    rcases ha z hz with h | h
    · exact Or.inl ⟨z, h, rfl⟩
    · exact Or.inr ⟨z⁻¹, h, map_inv f z⟩

private lemma imageGen (f : G →* Q) (hf : Function.Surjective f)
    {S : Set G} (hg : Subgroup.closure S = ⊤) : Subgroup.closure (f '' S) = ⊤ := by
  rw [← f.map_closure, hg, Subgroup.map_top_of_surjective f hf]

private lemma transport (e : G ≃* Q) (h : HasSuperPolynomialGrowth G) :
    HasSuperPolynomialGrowth Q := by
  obtain ⟨S, hs, hg, hp⟩ := h
  let f := e.toMonoidHom
  refine ⟨f '' S, hs.image _, imageGen f e.surjective hg, fun d => ?_⟩
  obtain ⟨C, hc, he⟩ := hp d
  refine ⟨C, hc, ?_⟩
  filter_upwards [he] with n hn
  unfold GrowthFunction
  rw [imageBall, Set.ncard_image_of_injective _ (show Function.Injective f from e.injective)]
  exact hn

private lemma capture {c : Set (Subgroup G)} (hne : c.Nonempty)
    (hd : DirectedOn (· ≤ ·) c) {T : Set G} (ht : T.Finite) (h : T ⊆ ↑(sSup c)) :
    ∃ N ∈ c, T ⊆ (N : Set G) := by
  induction T, ht using Set.Finite.induction_on with
  | empty =>
    obtain ⟨N, hn⟩ := hne
    exact ⟨N, hn, Set.empty_subset _⟩
  | @insert x T _ _ ih =>
    obtain ⟨N, hn, ht⟩ := ih (fun y hy => h (Set.mem_insert_of_mem x hy))
    obtain ⟨M, hm, hx⟩ := (Subgroup.mem_sSup_of_directedOn hne hd).mp
      (show x ∈ sSup c from h (Set.mem_insert x T))
    obtain ⟨K, hk, hn', hm'⟩ := hd N hn M hm
    exact ⟨K, hk, Set.insert_subset (hm' hx) (fun _ hy => hn' (ht hy))⟩

private def kernels (G : Type) [Group G] : Set (Subgroup G) :=
  {N | ∃ _ : N.Normal, HasSuperPolynomialGrowth (G ⧸ N)}

private lemma maximalKernel (criterion : H1) (relations : H2) (S : Set G) (hs : S.Finite)
    (hg : Subgroup.closure S = ⊤) (hp : HasSuperPolynomialGrowth G) :
    ∃ N : Subgroup G, Maximal (fun M => M ∈ kernels G) N := by
  have hb : (⊥ : Subgroup G) ∈ kernels G :=
    ⟨inferInstance, transport QuotientGroup.quotientBot.symm hp⟩
  suffices ∀ c ⊆ kernels G, IsChain (· ≤ ·) c →
      ∀ y ∈ c, ∃ ub ∈ kernels G, ∀ z ∈ c, z ≤ ub by
    obtain ⟨N, _, hn⟩ := zorn_le_nonempty₀ _ this _ hb
    exact ⟨N, hn⟩
  intro c hc hchain y hy
  have hn : (sSup c).Normal :=
    Subgroup.sSup_normal c fun N hN => (hc hN).choose
  refine ⟨sSup c, ?_, fun _ hz => le_sSup hz⟩
  by_cases hp' : HasSuperPolynomialGrowth (G ⧸ sSup c)
  · exact ⟨hn, hp'⟩
  let q := QuotientGroup.mk' (sSup c)
  have hv := criterion _ (q '' S) (hs.image _) (imageGen q
    (QuotientGroup.mk'_surjective _) hg) hp'
  obtain ⟨T, ht, he⟩ := relations G S hs hg (sSup c) hv
  obtain ⟨M, hm, hT⟩ := capture ⟨y, hy⟩ hchain.directedOn ht
    (by rw [← he]; exact Subgroup.subset_normalClosure)
  have : M.Normal := (hc hm).choose
  have hme : sSup c = M := le_antisymm
    (he ▸ (Subgroup.normalClosure_le_normal hT)) (le_sSup hm)
  rw [hme]
  exact hc hm

private lemma properQuotients (criterion : H1) (S : Set G) (hs : S.Finite)
    (hg : Subgroup.closure S = ⊤) (N : Subgroup G) [N.Normal]
    (hmax : Maximal (fun M => M ∈ kernels G) N)
    (K : Subgroup (G ⧸ N)) [K.Normal] (hk : K ≠ ⊥) :
    Group.IsVirtuallyNilpotent ((G ⧸ N) ⧸ K) := by
  let q := QuotientGroup.mk' N
  let p := (QuotientGroup.mk' K).comp q
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hsurj : Function.Surjective p := (QuotientGroup.mk'_surjective K).comp hq
  apply criterion _ (p '' S) (hs.image _) (imageGen p hsurj hg)
  intro hp
  have hker : p.ker ∈ kernels G :=
    ⟨inferInstance, transport (QuotientGroup.quotientKerEquivOfSurjective p hsurj).symm hp⟩
  have hle : N ≤ p.ker := by
    intro x hx
    have hx' : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    change (QuotientGroup.mk' K) (q x) = 1
    rw [hx', map_one]
  have hrev := hmax.2 hker hle
  apply hk
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨g, rfl⟩ := hq x
  have hg' : g ∈ p.ker := (QuotientGroup.eq_one_iff (q g)).mpr hx
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr (hrev hg'))

theorem main : H1 → H2 → H3 → OMA.R_GapConjecture_gap_conjecture_R1.H2 := by
  intro criterion relations gap G _ S hs hg hp hslow
  obtain ⟨N, hmax⟩ := maximalKernel criterion relations S hs hg hp
  obtain ⟨hn, hp'⟩ := hmax.1
  let q := QuotientGroup.mk' N
  have bound (n : ℕ) : (GrowthFunction (q '' S) n : ℝ) ≤ GrowthFunction S n := by
    apply Nat.cast_le.mpr
    unfold GrowthFunction
    rw [imageBall]
    exact Set.ncard_image_le (finiteBall hs n)
  have hslow' : ¬ ∃ c : ℝ, 1 < c ∧ ∀ᶠ n : ℕ in atTop, c ^ n ≤
      (GrowthFunction (q '' S) n : ℝ) := by
    rintro ⟨c, hc, he⟩
    exact hslow ⟨c, hc, he.mono fun n h => h.trans (bound n)⟩
  obtain ⟨C, hc, he⟩ := gap _ (q '' S) (hs.image _) (imageGen q
    (QuotientGroup.mk'_surjective N) hg) hp' (properQuotients criterion S hs hg N hmax) hslow'
  exact ⟨C, hc, he.mono fun n h => h.trans (bound (C * n))⟩

end OMA.R_GapConjecture_gap_conjecture_R1_H2_R2
