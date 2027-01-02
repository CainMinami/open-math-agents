-- corrects: arxiv-1906.01636
import Mathlib

/-!
Formulating basic notions of finite group theory via the lifting property, https://arxiv.org/abs/1906.01636
Masha Gavrilovich

Question: the paper restates in lifting-property language "the conjecture of Farjoun that a localisation
of a nilpotent group is nilpotent" (Conjecture 2.7).

Background result (a known positive case; the conjecture itself has since been refuted, see below): for an
arbitrary class `L` of group homomorphisms and an arbitrary `L`-localisation `η : G → H`, if `G` is nilpotent of
class at most 2 then `H` is nilpotent of class at most 2, and if `G` is abelian then `H` is abelian. Moreover (for
every `G`) `η` maps the centre of `G` into the centre of `H`. In general the conjecture is false: S. O. Ivanov and
G. Kadantsev (arXiv:2610.16241, October 2026) construct a finite p-group of nilpotency class 3 with a localisation
that is not nilpotent. So the bound 2 in `main` cannot be replaced by 3. `main` does not prove this counterexample,
and says nothing on the transfinite version.

Modelling: `H` is `L`-local when it has the unique right lifting property `f ⋌! (H → 1)` for all `f` in `L`.
An `L`-localisation of `G` is a homomorphism to an `L`-local group through which every homomorphism from `G`
to an `L`-local group factors uniquely. "Class at most c" is `Subgroup.upperCentralSeries _ c = ⊤`.

The parent stated lifting-property characterisations of surjections, injections and abelian groups, not the
conjecture. The results are known: abelian groups are treated in Casacuberta's survey "On structures preserved by
idempotent transformations of groups", class at most 2 in Libman's "Cardinality and nilpotency of localizations of
groups and G-modules" (both as cited in arXiv:2610.16241).
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1906_01636_c2

/-- A class of homomorphisms between groups. -/
abbrev HomClass := ∀ (A B : Type) [Group A] [Group B], (A →* B) → Prop

/-- `H` is `L`-local: every `A → H` extends uniquely along every `f : A → B` in `L`. -/
def IsLocal (L : HomClass) (H : Type) [Group H] : Prop :=
  ∀ (A B : Type) [Group A] [Group B] (f : A →* B), L A B f →
    ∀ u : A →* H, ∃! l : B →* H, l.comp f = u

/-- `η : G → H` is an `L`-localisation: `H` is local and `η` is universal among maps to local groups. -/
def IsLocalisation (L : HomClass) {G H : Type} [Group G] [Group H] (η : G →* H) : Prop :=
  IsLocal L H ∧ ∀ (K : Type) [Group K], IsLocal L K →
    ∀ φ : G →* K, ∃! ψ : H →* K, ψ.comp η = φ

theorem main : ∀ (L : HomClass) (G H : Type) [Group G] [Group H] (η : G →* H),
    IsLocalisation L η →
      (Subgroup.upperCentralSeries G 2 = ⊤ → Subgroup.upperCentralSeries H 2 = ⊤) ∧
      ((∀ x y : G, x * y = y * x) → ∀ x y : H, x * y = y * x) ∧
      (∀ g ∈ Subgroup.center G, η g ∈ Subgroup.center H) := by sorry

end OMA.S_arxiv_1906_01636_c2
