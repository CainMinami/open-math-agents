-- corrects: mo-500419
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Hom.Basic

/-!
A universal property of left coset words, https://mathoverflow.net/questions/500419
Credit: @pankajarm
The earlier statement characterizes cosets and least coset closures. The question asks
for a universal property. We take Benjamin Steinberg's powerset interpretation, identifying
nonempty words by equality of their setwise products. This product is associative. A group
homomorphism f induces a unique multiplicative map sending each gK to f(g) exactly when f
kills K. This partial answer does not classify these semigroups or construct a categorical
completion.
-/

namespace OMA.S_mo_500419_c2

variable {G : Type} [Group G]

def coset (K : Subgroup G) (g : G) : Set G := {x | ∃ k ∈ K, g * k = x}

def productSet (S T : Set G) : Set G := {z | ∃ x ∈ S, ∃ y ∈ T, x * y = z}

inductive Word (K : Subgroup G) : Set G → Prop
  | single (g : G) : Word K (coset K g)
  | join {S T : Set G} : Word K S → Word K T → Word K (productSet S T)

abbrev Words (K : Subgroup G) := {S : Set G // Word K S}

def generator (K : Subgroup G) (g : G) : Words K := ⟨coset K g, .single g⟩

def joinWords {K : Subgroup G} (S T : Words K) : Words K :=
  ⟨productSet S.val T.val, .join S.property T.property⟩

theorem main : ∀ (G : Type) [Group G] (K : Subgroup G),
    (∀ S T U : Words K, joinWords (joinWords S T) U = joinWords S (joinWords T U)) ∧
    ∀ (H : Type) [Group H] (f : G →* H), (∀ k ∈ K, f k = 1) ↔
      ∃! φ : Words K → H, (∀ g, φ (generator K g) = f g) ∧
        ∀ S T, φ (joinWords S T) = φ S * φ T := by sorry

end OMA.S_mo_500419_c2
