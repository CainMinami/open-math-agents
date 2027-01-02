-- corrects: mo-346952
import Mathlib

/-!
Is every manifold a double coset space?, https://mathoverflow.net/questions/346952
Credit: @pankajarm
This is a partial answer: it settles the case of the n-torus `Fin n → AddCircle 1` for every `n`, which is
homeomorphic to the double coset space `Γ \ G / H` with `G = ℝ^n` (the additive Lie group `Fin n → ℝ`),
`Γ = ℤ^n` the closed integer lattice and `H` trivial, with the quotient topology. The general question
(every nonempty manifold) is not covered. Groups are additive here; `≅` is read as homeomorphism.
-/

namespace OMA.S_mo_346952_c2

/-- The setoid on an additive group whose classes are the double cosets `Γ + g + H`. -/
def AddDoubleCosetSetoid {G : Type} [AddGroup G] (Γ H : AddSubgroup G) : Setoid G where
  r g g' := ∃ γ ∈ Γ, ∃ h ∈ H, g' = γ + g + h
  iseqv := ⟨
    fun g => ⟨0, Γ.zero_mem, 0, H.zero_mem, by simp⟩,
    fun {g g'} ⟨γ, hγ, h, hh, eq⟩ =>
      ⟨-γ, Γ.neg_mem hγ, -h, H.neg_mem hh, by subst eq; simp [add_assoc]⟩,
    fun {g g' g''} ⟨γ, hγ, h, hh, e1⟩ ⟨γ', hγ', h', hh', e2⟩ =>
      ⟨γ' + γ, Γ.add_mem hγ' hγ, h + h', H.add_mem hh hh',
        by subst e1; subst e2; simp [add_assoc]⟩⟩

/-- The integer lattice `ℤ^n` inside `ℝ^n`. -/
def lattice (n : ℕ) : AddSubgroup (Fin n → ℝ) where
  carrier := {x | ∀ i, ∃ k : ℤ, (k : ℝ) = x i}
  zero_mem' := fun i => ⟨0, by simp⟩
  add_mem' := fun {x y} hx hy i => by
    obtain ⟨a, ha⟩ := hx i
    obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, by simp [ha, hb]⟩
  neg_mem' := fun {x} hx i => by
    obtain ⟨a, ha⟩ := hx i
    exact ⟨-a, by simp [ha]⟩

theorem main :
    ∀ n : ℕ, IsClosed ((lattice n : AddSubgroup (Fin n → ℝ)) : Set (Fin n → ℝ)) ∧
      Nonempty ((Fin n → AddCircle (1 : ℝ)) ≃ₜ
        Quotient (AddDoubleCosetSetoid (lattice n) (⊥ : AddSubgroup (Fin n → ℝ)))) := by
  sorry

end OMA.S_mo_346952_c2
