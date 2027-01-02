-- corrects: mo-289024
import Mathlib

namespace OMA.S_mo_289024_c2
open NumberField
variable (K : Type) [Field K] [NumberField K]

noncomputable def act (σ : K ≃ₐ[ℚ] K) : (𝓞 K)ˣ →* (𝓞 K)ˣ :=
  Units.map (MulSemiringAction.toRingHom (K ≃ₐ[ℚ] K) (𝓞 K) σ).toMonoidHom

def base : Subgroup (𝓞 K)ˣ :=
  NumberField.Units.torsion K ⊔ (powMonoidHom (α := (𝓞 K)ˣ) 2).range

abbrev V := (𝓞 K)ˣ ⧸ base K

noncomputable def orbitGroup (u : (𝓞 K)ˣ) : Subgroup (𝓞 K)ˣ :=
  Subgroup.closure (Set.range fun σ => act K σ u)

/-!
MathOverflow 289024 (kmcooke22), https://mathoverflow.net/questions/289024

We classify fields by the finite Galois representation on unit square
classes modulo roots of unity. For each proper subgroup B take the
intersection of its inverse images under all Galois elements. Count the
union of these intersections, counting overlaps only once. This test uses
only finite subgroup and matrix data once the representation is given.

The rank condition concerns the actual orbit subgroup. For the index
we include roots of unity, as in generation modulo torsion.
-/

noncomputable def actionMod (σ : K ≃ₐ[ℚ] K) : V K →* V K :=
  QuotientGroup.map (base K) (base K) (act K σ) (by
    apply sup_le
    · intro x hx
      apply (show NumberField.Units.torsion K ≤ base K from le_sup_left)
      obtain ⟨n, hn, he⟩ := ((CommGroup.mem_torsion x).mp hx).exists_pow_eq_one
      exact (CommGroup.mem_torsion _).mpr (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨n, hn, by rw [← map_pow, he, map_one]⟩)
    · rintro _ ⟨x, rfl⟩
      apply (show (powMonoidHom (α := (𝓞 K)ˣ) 2).range ≤ base K from le_sup_right)
      exact ⟨act K σ x, (map_pow (act K σ) x 2).symm⟩)

def covered : Set (V K) :=
  {v | ∃ B : Subgroup (V K), B ≠ ⊤ ∧ ∀ σ, actionMod K σ v ∈ B}

theorem main : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
    (∃ u : (𝓞 L)ˣ,
      (∀ x : (𝓞 L)ˣ, ∃ n : ℕ, 0 < n ∧ x ^ n ∈ orbitGroup L u) ∧
      Odd (orbitGroup L u ⊔ NumberField.Units.torsion L).index) ↔
    (covered L).ncard < Nat.card (V L) := by sorry
end OMA.S_mo_289024_c2
