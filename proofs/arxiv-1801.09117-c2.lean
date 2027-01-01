import OMAStatements.S_arxiv_1801_09117_c2
import Mathlib

open OMA.S_arxiv_1801_09117_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_09117_c2.main := by
  refine ⟨?_, ?_⟩
  · intro G _ H hG y hy
    have hy' : orderOf (y : G) = 2 := by rw [Subgroup.orderOf_coe]; exact hy
    have := hG (y : G) hy'
    let f : Subgroup.centralizer ({y} : Set H) →* Subgroup.centralizer ({(y : G)} : Set G) :=
      (H.subtype.comp (Subgroup.centralizer ({y} : Set H)).subtype).codRestrict _ (by
        intro z
        rw [Subgroup.mem_centralizer_iff]
        intro h hh
        rw [Set.mem_singleton_iff] at hh
        subst hh
        have := Subgroup.mem_centralizer_iff.mp z.2 y rfl
        simpa using congrArg Subtype.val this)
    refine Group.isSolvable_of_isSolvable_injective (f := f) ?_
    intro a b hab
    have := Subtype.ext_iff.mp hab
    exact Subtype.ext (Subtype.ext this)
  · intro G H _ _ _ _ hG hH
    have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    constructor
    · intro hs
      obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (even_iff_two_dvd.mp hG)
      obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (even_iff_two_dvd.mp hH)
      have o1 : orderOf ((1 : G), b) = 2 := by rw [Prod.orderOf]; simp [hb]
      have o2 : orderOf (a, (1 : H)) = 2 := by rw [Prod.orderOf]; simp [ha]
      refine ⟨?_, ?_⟩
      · have := hs _ o1
        let f : G →* Subgroup.centralizer ({((1 : G), b)} : Set (G × H)) :=
          (MonoidHom.inl G H).codRestrict _ (by
            intro g
            rw [Subgroup.mem_centralizer_iff]
            intro h hh
            rw [Set.mem_singleton_iff] at hh
            subst hh
            simp)
        refine Group.isSolvable_of_isSolvable_injective (f := f) ?_
        intro x y hxy
        have := congrArg Prod.fst (Subtype.ext_iff.mp hxy)
        simpa [f] using this
      · have := hs _ o2
        let f : H →* Subgroup.centralizer ({(a, (1 : H))} : Set (G × H)) :=
          (MonoidHom.inr G H).codRestrict _ (by
            intro g
            rw [Subgroup.mem_centralizer_iff]
            intro h hh
            rw [Set.mem_singleton_iff] at hh
            subst hh
            simp)
        refine Group.isSolvable_of_isSolvable_injective (f := f) ?_
        intro x y hxy
        have := congrArg Prod.snd (Subtype.ext_iff.mp hxy)
        simpa [f] using this
    · rintro ⟨hg, hh⟩ y _
      infer_instance
