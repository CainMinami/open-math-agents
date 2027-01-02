-- corrects: mo-76496
import Mathlib

/-!
Boolean Prime Ideal Theorem and non-principal ultrafilters, https://mathoverflow.net/questions/76496
Credit: @pankajarm
Background result, not an answer to the consistency question over ZF (which is about models of set
theory and is not covered). It locates "every infinite set has a free ultrafilter" inside the Boolean
Prime Ideal Theorem: for every set X the free ultrafilters on X correspond bijectively to the prime
ideals of the single Boolean algebra P(X)/fin, an ultrafilter U going to the classes of the sets not
in U, and P(X)/fin is nontrivial exactly when X is infinite. So the free-ultrafilter statement for X
is the prime ideal statement for P(X)/fin only, not for arbitrary Boolean algebras.
P(X) is modelled as the Boolean ring `AsBoolRing (Set X)` (sum = symmetric difference, product =
intersection), so its ring ideals are the Boolean algebra ideals. The correspondence is folklore.
-/

namespace OMA.S_mo_76496_c2

/-- The ideal of finite sets in the Boolean ring of all subsets of `X`. -/
def finIdeal (X : Type) : Ideal (AsBoolRing (Set X)) where
  carrier := {s | (ofBoolRing s).Finite}
  zero_mem' := Set.finite_empty
  add_mem' := fun {a b} ha hb => (Set.Finite.union ha hb).subset (by
    rintro x (hx | hx)
    · exact Or.inl hx.1
    · exact Or.inr hx.1)
  smul_mem' := fun _ _ ha => Set.Finite.subset ha (fun _ hx => hx.2)

/-- The Boolean ring `P(X)/fin`. -/
abbrev PowModFin (X : Type) : Type := AsBoolRing (Set X) ⧸ finIdeal X

/-- The class of a set in `P(X)/fin`. -/
def cls {X : Type} (s : Set X) : PowModFin X := Ideal.Quotient.mk (finIdeal X) (toBoolRing s)

theorem main : ∀ X : Type,
    (Nontrivial (PowModFin X) ↔ Infinite X) ∧
    ∃ e : {U : Ultrafilter X // ∀ x : X, {x} ∉ U} ≃ PrimeSpectrum (PowModFin X),
      ∀ (U : {U : Ultrafilter X // ∀ x : X, {x} ∉ U}) (s : Set X),
        cls s ∈ (e U).asIdeal ↔ s ∉ U.1 := by sorry

end OMA.S_mo_76496_c2
