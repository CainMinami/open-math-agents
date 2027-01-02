import OMAStatements.S_mo_138368

-- Reduction mo-138368.R2 of Tarski Monster group with prime 5
-- Credit: @kumagi

/-!
Work with finite additional relators over the free Burnside group.
At each stage we need only preserve infinitude after adjoining one relation.
Schreier's lemma prevents a finite quotient at the limit.
-/
namespace OMA.R_mo_138368_R2

open Subgroup Filter

/-- Infinitude of the rank-two free Burnside group of exponent five. -/
def H1 : Prop :=
  (normalClosure (Set.range (fun g : FreeGroup Bool => g ^ 5))).index = 0

/-- One-relator extension test. Given a finite list of extra relations leaving an
infinite group, and three words x,y,z, at least one of the equations x=1,
y=x^k or z=w(x,y) can be added while retaining infinitude. -/
def H2 : Prop :=
  let F := FreeGroup Bool
  let K := fun S : Finset F =>
    normalClosure (Set.range (fun g : F => g ^ 5) ∪ (S : Set F))
  ∀ S : Finset F, (K S).index = 0 → ∀ x y z : F,
    ∃ r : F, (K (insert r S)).index = 0 ∧
      (r = x ∨ (∃ k : ℤ, r = (x ^ k)⁻¹ * y) ∨
        ∃ w ∈ closure ({x, y} : Set F), r = w⁻¹ * z)

/-- In a finitely generated group a sequential union of nested subgroups
of infinite index still has infinite index, even without normality. -/
lemma infinite_limit {G : Type} [Group G] [Group.FG G] (N : ℕ → Subgroup G)
    (h : Monotone N) (hinf : ∀ i, (N i).index = 0) :
    (⨆ i, N i).index = 0 := by
  by_contra hfin
  let U := ⨆ i, N i
  have : U.FiniteIndex := ⟨hfin⟩
  obtain ⟨S, hS, hf⟩ := (Subgroup.fg_iff U).mp
    ((Group.fg_iff_subgroup_fg U).mp U.fg_of_index_ne_zero)
  have hev : ∀ᶠ i in atTop, ∀ s ∈ S, s ∈ N i := by
    apply (eventually_all_finite hf).mpr
    intro s hs
    have hsU : s ∈ U := hS ▸ (show s ∈ closure S from subset_closure hs)
    obtain ⟨j, hj⟩ := (mem_iSup_of_directed h.directed_le).mp hsU
    exact (eventually_ge_atTop j).mono fun i hi => h hi hj
  obtain ⟨i, hi⟩ := hev.exists
  have hle : U ≤ N i := hS ▸ ((N i).closure_le.mpr hi)
  have : (N i).FiniteIndex := finiteIndex_of_le hle
  exact FiniteIndex.index_ne_zero (hinf i)

/-- A single word z outside a proper subgroup rules out the third alternative
for every pair in that subgroup. -/
lemma card_five {F : Type} [Group F] (N : Subgroup F) [N.Normal]
    (hp : ∀ x : F, x ^ 5 ∈ N)
    (hr : ∀ x y z : F, x ∈ N ∨ (∃ k : ℤ, (x ^ k)⁻¹ * y ∈ N) ∨
      ∃ w ∈ closure ({x, y} : Set F), w⁻¹ * z ∈ N)
    (H : Subgroup (F ⧸ N)) (hb : H ≠ ⊥) (ht : H ≠ ⊤) : Nat.card H = 5 := by
  let q := QuotientGroup.mk' N
  obtain ⟨a, ha⟩ := ne_bot_iff_exists_ne_one.mp hb
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective N a.val
  have hmem : q x ∈ H := hx.symm ▸ a.property
  have hne : q x ≠ 1 := fun h => ha (Subtype.ext (hx.symm.trans h))
  rw [ne_eq, H.eq_top_iff'] at ht
  obtain ⟨b, hb'⟩ := not_forall.mp ht
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective N b
  have he : H = zpowers (q x) := by
    refine le_antisymm ?_ (zpowers_le.mpr hmem)
    intro c hc
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N c
    rcases hr x y z with h | ⟨k, hk⟩ | ⟨w, hw, he⟩
    · exact (hne ((QuotientGroup.eq_one_iff x).mpr h)).elim
    · apply mem_zpowers_iff.mpr
      refine ⟨k, ?_⟩
      rw [← map_zpow]
      exact QuotientGroup.eq.mpr hk
    · have hle : closure ({x,y} : Set F) ≤ H.comap q :=
        (H.comap q).closure_le.mpr (Set.pair_subset_iff.mpr ⟨hmem, hc⟩)
      have hz : q w = q z := QuotientGroup.eq.mpr he
      exact (hb' (hz ▸ (show q w ∈ H from hle hw))).elim
  have hpow : (q x)^5 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hp x)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [he, Nat.card_zpowers, orderOf_eq_prime hpow hne]

theorem main : H1 → H2 → type_of% @OMA.S_mo_138368.main := by
  intro h₁ h₂
  let F := FreeGroup Bool
  let K := fun S : Finset F =>
    normalClosure (Set.range (fun g : F => g ^ 5) ∪ (S : Set F))
  let C := {S : Finset F // (K S).index = 0}
  have h0 : (K ∅).index = 0 := by simpa [K, F, H1] using h₁
  obtain ⟨e, he⟩ := exists_surjective_nat (F × F × F)
  have step (i : ℕ) (S : C) :
      ∃ r : F, (K (insert r S.val)).index = 0 ∧
        (r = (e i).1 ∨ (∃ k : ℤ, r = ((e i).1 ^ k)⁻¹ * (e i).2.1) ∨
          ∃ w ∈ closure ({(e i).1, (e i).2.1} : Set F), r = w⁻¹ * (e i).2.2) :=
    h₂ S.val S.property (e i).1 (e i).2.1 (e i).2.2
  choose r hr using step
  let S : ℕ → C := Nat.rec ⟨∅, h0⟩ (fun i s => ⟨insert (r i s) s.val, (hr i s).1⟩)
  let N := fun i => K (S i).val
  have hm : Monotone N := by
    apply monotone_nat_of_le_succ
    intro i
    apply normalClosure_mono
    exact Set.union_subset_union_right _ (show (↑(S i).val : Set F) ⊆
      ↑(insert (r i (S i)) (S i).val : Finset F) from fun _ h => Finset.mem_insert_of_mem h)
  let U := ⨆ i, N i
  have : ∀ i, (N i).Normal := fun i => inferInstanceAs (normalClosure _).Normal
  have : U.Normal := iSup_normal N
  have hinf := infinite_limit N hm (fun i => (S i).property)
  refine ⟨F ⧸ U, inferInstance, index_eq_zero_iff_infinite.mp hinf, card_five U ?_ ?_⟩
  · intro x
    exact (le_iSup N 0) (subset_normalClosure (Or.inl ⟨x, rfl⟩))
  · intro x y z
    obtain ⟨i, hi⟩ := he (x,y,z)
    have hrel : r i (S i) ∈ U := by
      apply le_iSup N (i+1)
      apply subset_normalClosure
      exact Or.inr (Finset.mem_insert_self _ (S i).val)
    have h := (hr i (S i)).2
    rw [hi] at h
    dsimp only at h
    rcases h with h | ⟨k, hk⟩ | ⟨w, hw, hw'⟩
    · exact Or.inl (h ▸ hrel)
    · exact Or.inr (Or.inl ⟨k, hk ▸ hrel⟩)
    · exact Or.inr (Or.inr ⟨w, hw, hw' ▸ hrel⟩)
end OMA.R_mo_138368_R2

