import OMAStatements.S_oeis_a179108_c2

open OMA.S_oeis_a179108_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a179108_c2.main) := by
  classical
  rintro ⟨_, _, ⟨_, h16⟩, ⟨_, h17⟩⟩
  have sub : preceding 471477085999389000 ⊆ preceding 810574762403977000 := by
    intro x hx
    unfold preceding at *
    obtain ⟨hxlt, hr⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (lt_trans (Finset.mem_range.mp hxlt) (by decide)), hr⟩
  have h := Finset.card_le_card sub
  omega
