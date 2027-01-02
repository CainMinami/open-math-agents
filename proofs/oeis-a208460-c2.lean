import OMAStatements.S_oeis_a208460_c2

open OMA.S_oeis_a208460_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a208460_c2.main := by
  intro n hn
  have hd : diagonal n = n.properDivisors := by
    ext d
    simp only [diagonal, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      Nat.mem_divisors, Nat.mem_properDivisors]
    constructor
    · rintro ⟨x, _, ⟨h, hx⟩, he⟩
      exact ⟨he ▸ dvd_add h (dvd_refl d), by omega⟩
    · rintro ⟨h, hlt⟩
      have := Nat.pos_of_dvd_of_pos h (by omega)
      exact ⟨n - d, by omega, ⟨Nat.dvd_sub h (dvd_refl d), by omega⟩, by omega⟩
  have hs : n.properDivisors.sort ++ [n] = n.divisors.sort := by
    refine List.SortedLT.eq_of_mem_iff ?_ (Finset.sortedLT_sort _) ?_
    · rw [List.sortedLT_iff_pairwise, List.pairwise_append]
      refine ⟨(Finset.sortedLT_sort _).pairwise, by simp, ?_⟩
      intro a ha b hb
      obtain rfl : b = n := by simpa using hb
      simp only [Finset.mem_sort, Nat.mem_properDivisors] at ha
      exact ha.2
    · intro a
      simp only [List.mem_append, Finset.mem_sort, List.mem_singleton,
        Nat.mem_properDivisors, Nat.mem_divisors]
      constructor
      · rintro (⟨h, _⟩ | rfl)
        · exact ⟨h, by omega⟩
        · exact ⟨dvd_refl _, by omega⟩
      · rintro ⟨h, _⟩
        have := Nat.le_of_dvd (by omega : 0 < n) h
        by_cases he : a = n
        · exact Or.inr he
        · exact Or.inl ⟨h, by omega⟩
  rw [hd]
  refine ⟨hs, ?_⟩
  intro k hk hkn
  have hi : k - 1 < n.properDivisors.sort.length := by
    rw [Finset.length_sort]
    omega
  unfold kthDivisor T
  rw [← hs, List.getD_append _ _ _ _ hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]
  have hm := List.getElem_mem hi
  simp only [Finset.mem_sort, Nat.mem_properDivisors] at hm
  obtain ⟨hdvd, hlt⟩ := hm
  exact ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_sub hdvd (dvd_refl _), by omega⟩,
    Nat.sub_add_cancel hlt.le⟩
