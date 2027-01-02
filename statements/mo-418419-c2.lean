-- corrects: mo-418419
import Mathlib

/-!
# Proper extensions of prime ideals along an integrally closed extension of domains

Source: https://mathoverflow.net/questions/418419
Credit: @koolkao, @yhay81

The parent statement `mo-418419` asked whether `P S` is always prime for an extension `R ⊆ S` of
integral domains with `R` integrally closed in `S` and `P` prime in `R`, without requiring `P S`
to be a proper ideal of `S`; the accepted 10-line disproof exploited `R = ℤ`, `S = ℚ`, `P = (2)`,
where `P S = ⊤`. This statement adds the properness hypothesis `P.map (algebraMap R S) ≠ ⊤` and
states the resulting claim: if `R ⊆ S` is an extension of domains with `R` integrally closed in `S`
and `P` is a prime ideal of `R` whose extension `P S` is proper in `S`, is `P S` always prime?

Not covered: the follow-up question restricting `R` and `S` to valuation domains.
-/

namespace OMA.S_mo_418419_c2

/-- If `R ⊆ S` is an extension of integral domains with `R` integrally closed in `S` and `P` is a
prime ideal of `R` whose extension `P S` is proper in `S`, then `P S` is a prime ideal of `S`. -/
theorem main :
    ∀ (R S : Type) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [Algebra R S],
      Function.Injective (algebraMap R S) →
      IsIntegrallyClosedIn R S →
      ∀ P : Ideal R, P.IsPrime →
        P.map (algebraMap R S) ≠ ⊤ →
        (P.map (algebraMap R S)).IsPrime := by
  sorry

end OMA.S_mo_418419_c2
