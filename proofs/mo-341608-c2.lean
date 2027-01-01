import OMAStatements.S_mo_341608_c2

open OMA.S_mo_341608_c2 Filter

theorem OMA.solution : type_of% @OMA.S_mo_341608_c2.main := by
  classical
  intro V E A B fin
  constructor
  · rintro ⟨f, hf, hd⟩ s
    exact ⟨f, fun a _ => hf a trivial, hd.mono (Set.subset_univ _)⟩
  intro h
  choose f hf using h
  let u : Ultrafilter (Finset A) := Ultrafilter.of atTop
  have large (a : A) : ∀ᶠ s in (u : Filter (Finset A)), a ∈ s :=
    (eventually_ge_atTop ({a} : Finset A) |>.mono fun s hs =>
      hs (Finset.mem_singleton_self a)).filter_mono (Ultrafilter.of_le _)
  have pick (a : A) : ∃ p ∈ routes E A B a.val,
      ∀ᶠ s in (u : Filter (Finset A)), f s a = p := by
    by_contra! hn
    have avoid : ∀ᶠ s in (u : Filter (Finset A)),
        ∀ p ∈ routes E A B a.val, f s a ≠ p := by
      apply (eventually_all_finite (fin a)).2
      intro p hp
      exact hn p hp
    obtain ⟨s, hs, ha⟩ := (avoid.and (large a)).exists
    exact hs _ ((hf s).1 a ha) rfl
  choose g hg eq using pick
  refine ⟨g, fun a _ => hg a, ?_⟩
  intro a _ b _ hab
  obtain ⟨s, ha, hb, ea, eb⟩ :=
    ((large a).and ((large b).and ((eq a).and (eq b)))).exists
  rw [← ea, ← eb]
  exact (hf s).2 ha hb hab
