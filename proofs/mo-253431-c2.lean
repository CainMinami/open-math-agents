import OMAStatements.S_mo_253431_c2

namespace OMA.S_mo_253431_c2

variable {n : ℕ}

/-- The cover property supplied by KP at a representable stage. -/
private def PrimeCover (D : Sieve n) : Prop :=
  ∀ B C : Sieve n, (∀ s, D.mem s → B.mem s ∨ C.mem s) →
    (∀ s, D.mem s → B.mem s) ∨ (∀ s, D.mem s → C.mem s)

private theorem kp (A : Sieve n) : PrimeCover (neg A) := by
  classical
  intro B C cover
  let r := Finset.univ.filter (fun i : Fin (n + 1) =>
    ¬ A.mem ⟨{i}, Finset.singleton_nonempty i⟩)
  have sub (s : Face n) (hs : (neg A).mem s) : s.val ⊆ r := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      hs ⟨{i}, Finset.singleton_nonempty i⟩ (Finset.singleton_subset_iff.mpr hi)⟩
  by_cases hr : r.Nonempty
  · have topFace : (neg A).mem ⟨r, hr⟩ := by
      intro t ht ha
      obtain ⟨i, hi⟩ := t.property
      exact (Finset.mem_filter.mp (ht hi)).2
        (A.down (Finset.singleton_subset_iff.mpr hi) ha)
    rcases cover _ topFace with hb | hc
    · exact Or.inl fun s hs => B.down (sub s hs) hb
    · exact Or.inr fun s hs => C.down (sub s hs) hc
  · exact Or.inl fun s hs => (hr (s.property.mono (sub s hs))).elim

private def missing (s : Face n) : Sieve n where
  mem u := ¬ s.val ⊆ u.val
  down h hu hs := hu (hs.trans h)

/-- If no face contains both s and t, the two subcomplexes missing
s and missing t form a cover. Neither can cover D alone. -/
private theorem commonFace {D : Sieve n} (kpD : PrimeCover D)
    (s t : Face n) (hs : D.mem s) (ht : D.mem t) :
    ∃ u : Face n, D.mem u ∧ s.val ⊆ u.val ∧ t.val ⊆ u.val := by
  by_contra H
  have cover : ∀ u, D.mem u → (missing s).mem u ∨ (missing t).mem u := by
    intro u hu
    by_cases h : s.val ⊆ u.val
    · exact Or.inr fun h' => H ⟨u, hu, h, h'⟩
    · exact Or.inl h
  rcases kpD _ _ cover with h | h
  · exact h s hs (Finset.Subset.refl _)
  · exact h t ht (Finset.Subset.refl _)

private theorem convex_of_cover {D : Sieve n} (kpD : PrimeCover D) :
    Convex ℝ (realization D) := by
  rintro x ⟨hx, s, hs, xs⟩ y ⟨hy, t, ht, yt⟩ a b ha hb hab
  obtain ⟨u, hu, su, tu⟩ := commonFace kpD s t hs ht
  refine ⟨convex_stdSimplex ℝ _ hx hy ha hb hab, u, hu, ?_⟩
  intro i hi
  simp [xs i (fun h => hi (su h)), yt i (fun h => hi (tu h))]

end OMA.S_mo_253431_c2

open OMA.S_mo_253431_c2

theorem OMA.solution : type_of% @OMA.S_mo_253431_c2.main := by
  intro n A
  have h := convex_of_cover (kp A)
  exact ⟨h, fun hne => h.contractibleSpace hne⟩
