import OMAStatements.S_mo_482783_c2

namespace OMA.S_mo_482783_c2

variable {X : Type} {R : Set X → Set X}

private lemma maximal {S : Set X} {p : Set X → Prop} (h : Separates S p) :
    ⋂₀ {U | S ⊆ U ∧ p U} = S := by
  apply Set.Subset.antisymm
  · intro z hz
    by_contra hn
    obtain ⟨U, hs, hp, hu⟩ := h z hn
    exact hu (Set.mem_sInter.mp hz U ⟨hs, hp⟩)
  · exact fun _ hz => Set.mem_sInter.mpr fun _ hu => hu.1 hz

private lemma separatesOf {F : Set (Set X)} {p : Set X → Prop}
    (h : ∀ U ∈ F, p U) : Separates (⋂₀ F) p := by
  intro z hz
  by_contra hn
  apply hz
  refine Set.mem_sInter.mpr fun U hu => ?_
  by_contra hzu
  exact hn ⟨U, Set.sInter_subset_of_mem hu, h U hu, hzu⟩

private lemma laxIff : LaxAlg R ↔ TransversalLaw R := by
  constructor
  · rintro ⟨unit, mul⟩
    refine ⟨unit, ?_⟩
    intro S B sep x hx
    have h := mul {U | S ⊆ U ∧ R U ⊆ B}
    rw [maximal sep] at h
    obtain ⟨V, ⟨hit, cov⟩, hv⟩ := h hx
    refine ⟨V, ?_, hv, fun U hs hb => hit U ⟨hs, hb⟩⟩
    intro y hy
    obtain ⟨U, hu, hyu⟩ := cov y hy
    exact hu.2 hyu
  · rintro ⟨unit, law⟩
    refine ⟨unit, ?_⟩
    intro F x hx
    let B := {y | ∃ U ∈ F, y ∈ R U}
    have sub : ∀ U ∈ F, R U ⊆ B := fun U hu _ hy => ⟨U, hu, hy⟩
    obtain ⟨V, hv, hr, hit⟩ := law _ B (separatesOf sub) x hx
    exact ⟨V, ⟨fun U hu => hit U (Set.sInter_subset_of_mem hu) (sub U hu),
      fun _ hy => hv hy⟩, hr⟩

private lemma oplaxIff : OplaxAlg R ↔ ClosureLaw R := by
  constructor
  · rintro ⟨unit, mul⟩
    refine ⟨unit, ?_⟩
    intro S B sep cov x hx
    have h := mul {U | S ⊆ U ∧ Hits (R U) B}
    rw [maximal sep] at h
    refine h ⟨B, ⟨fun _ hu => hu.2, ?_⟩, hx⟩
    intro y hy
    obtain ⟨U, hs, hp, hu⟩ := cov y hy
    exact ⟨U, ⟨hs, hp⟩, hu⟩
  · rintro ⟨unit, law⟩
    refine ⟨unit, ?_⟩
    rintro F x ⟨B, ⟨hit, cov⟩, hx⟩
    have hp : ∀ U ∈ F, Hits (R U) B := hit
    refine law _ B (separatesOf hp) ?_ hx
    intro y hy
    obtain ⟨U, hu, hyu⟩ := cov y hy
    exact ⟨U, Set.sInter_subset_of_mem hu, hp U hu, hyu⟩

private lemma strictIff : StrictAlg R ↔ Subsingleton X ∧ ∀ S, R S = Set.univ := by
  constructor
  · rintro ⟨unit, mul⟩
    have top : R Set.univ = R ∅ := by
      have h := mul ∅
      rw [Set.sInter_empty] at h
      refine h.trans ?_
      ext x
      constructor
      · rintro ⟨V, ⟨_, cov⟩, hx⟩
        have he : V = ∅ := Set.eq_empty_of_forall_notMem fun y hy => by
          obtain ⟨U, hu, _⟩ := cov y hy
          exact hu
        rwa [he] at hx
      · exact fun hx => ⟨∅, by simp [liftRel], hx⟩
    have pair (x : X) : ({x} : Set X) = second R {Set.univ, {x}} := by
      simpa [unit] using mul {Set.univ, {x}}
    have unique (x y : X) (hy : y ∈ R Set.univ) : y = x := by
      by_contra hn
      have hd : ({x} : Set X) ∩ {y} = ∅ := by
        ext z
        simp [Ne.symm hn]
      have hm := mul {{x}, {y}}
      rw [Set.sInter_pair, hd, ← top] at hm
      obtain ⟨V, ⟨hit, cov⟩, hv⟩ := hm.subset hy
      have hxv : x ∈ V := by simpa [unit] using hit {x} (by simp)
      have hyv : y ∈ V := by simpa [unit] using hit {y} (by simp)
      apply hn
      apply Set.mem_singleton_iff.mp
      rw [pair x]
      refine ⟨V, ⟨?_, ?_⟩, hv⟩
      · intro U hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact ⟨y, hyv, hy⟩
        · rw [Set.mem_singleton_iff.mp hu, unit]
          exact ⟨x, hxv, rfl⟩
      · intro z hz
        obtain ⟨U, hu, hzu⟩ := cov z hz
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact ⟨{x}, by simp, hzu⟩
        · rw [Set.mem_singleton_iff.mp hu, unit] at hzu
          rw [Set.mem_singleton_iff.mp hzu]
          exact ⟨Set.univ, by simp, hy⟩
    have all (x : X) : x ∈ R Set.univ := by
      obtain ⟨V, ⟨hit, _⟩, _⟩ := (pair x).subset (Set.mem_singleton x)
      obtain ⟨y, _, hy⟩ := hit Set.univ (by simp)
      rwa [unique x y hy] at hy
    refine ⟨⟨fun a b => unique b a (all a)⟩, ?_⟩
    intro S
    apply Set.eq_univ_of_forall
    intro x
    by_cases hs : S.Nonempty
    · obtain ⟨a, ha⟩ := hs
      have e : S = Set.univ := Set.eq_univ_of_forall fun b => unique b a (all a) ▸ ha
      rw [e]
      exact all x
    · rw [Set.not_nonempty_iff_eq_empty.mp hs, ← top]
      exact all x
  · rintro ⟨hs, total⟩
    constructor
    · intro x
      rw [total]
      exact (Set.eq_univ_of_forall fun y => Set.mem_singleton_iff.mpr (hs.elim y x)).symm
    · intro F
      rw [total]
      symm
      apply Set.eq_univ_of_forall
      intro x
      refine ⟨{y | ∃ U ∈ F, y ∈ R U}, ⟨?_, fun _ hy => hy⟩, by simp [total]⟩
      intro U hu
      have hx : x ∈ R U := by simp [total]
      exact ⟨x, ⟨U, hu, hx⟩, hx⟩

end OMA.S_mo_482783_c2

open OMA.S_mo_482783_c2

theorem OMA.solution : type_of% @OMA.S_mo_482783_c2.main :=
  fun _ _ => ⟨strictIff, laxIff, oplaxIff⟩
