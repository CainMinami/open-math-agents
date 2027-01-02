import OMAStatements.S_mo_380144_c2
import Mathlib

namespace Y5_380144

noncomputable def e : Finset ℕ ≃ ℕ := Denumerable.eqv (Finset ℕ)

noncomputable def g : Option (Finset ℕ) ≃ Finset ℕ :=
  (Denumerable.eqv (Option (Finset ℕ))).trans (Denumerable.eqv (Finset ℕ)).symm

def mem : Option (Finset ℕ) → Option (Finset ℕ) → Prop
  | none, _ => False
  | some _, none => True
  | some s, some t => e s ∈ t

end Y5_380144

open Y5_380144 in
theorem OMA.solution : type_of% @OMA.S_mo_380144_c2.main := by
  refine ⟨?_, ?_⟩
  · intro M mem X F hF hinj ⟨R, hR, hRm⟩
    by_cases h : mem (F R) R
    · obtain ⟨Y, hY, hFY, hn⟩ := (hRm _).mp h
      have : R = Y := hinj _ _ hR hY hFY
      subst this
      exact hn h
    · exact h ((hRm _).mpr ⟨R, hR, rfl, h⟩)
  · refine ⟨Option (Finset ℕ), mem, none, fun Y => some (g Y), ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      rcases x with _ | t <;> rcases y with _ | t'
      · rfl
      · exfalso
        have hall : ∀ n : ℕ, n ∈ t' := by
          intro n
          have := (hxy (some (e.symm n))).mp trivial
          simpa [mem] using this
        exact Set.infinite_univ (Set.Finite.subset t'.finite_toSet (fun n _ => hall n))
      · exfalso
        have hall : ∀ n : ℕ, n ∈ t := by
          intro n
          have := (hxy (some (e.symm n))).mpr trivial
          simpa [mem] using this
        exact Set.infinite_univ (Set.Finite.subset t.finite_toSet (fun n _ => hall n))
      · congr 1
        ext n
        have := hxy (some (e.symm n))
        simpa [mem] using this
    · intro Y _; trivial
    · intro Y Z _ _ h
      exact g.injective (Option.some_injective _ h)
    · intro z hz
      rcases z with _ | s
      · exact absurd hz (by simp [mem])
      · refine ⟨g.symm s, ?_, by simp⟩
        intro w hw
        rcases w with _ | w
        · exact absurd hw (by simp [mem])
        · trivial
    · have : Set.range (some : Finset ℕ → Option (Finset ℕ)) ⊆ {z | mem z none} := by
        rintro _ ⟨s, rfl⟩; trivial
      exact Set.Infinite.mono this (Set.infinite_range_of_injective (Option.some_injective _))
