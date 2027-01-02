-- corrects: mse-69325
import Mathlib

/-!
# Social golfer problem: the triplet row and several other cases

Source: https://math.stackexchange.com/questions/69325
Credit: @pankajarm

Question by Ed Pegg. Answers used: Floris van Doorn and IW33 point to the design theory that
settles some cases: Kirkman triple systems (Ray-Chaudhuri and Wilson 1971), nearly Kirkman
triple systems (see Colbourn et al., Discrete Math. 311 (2011) 827-834), resolvable designs with
blocks of size 4 (Hanani, Ray-Chaudhuri and Wilson 1972; Kageyama 1972; Lam and Miao 1999), and
the affine plane of order 5.

Each day v people are split into v/g groups of g people. D(v, g) is the largest number of days for
which this can be done so that no two people are in the same group more than once. The source
asks for D(v, g) for g = 3, v = 30, 33, 36; g = 4, v = 40, 44, 48, 52; g = 5, v = 25, 30, ..., 60;
g = 6, v = 36, 42, ..., 72. An answer for a pair is a schedule together with a proof that no
longer schedule exists.

Below, a schedule of d days is a map `f` giving the group `f i p` (one of v/g labels) of player p
on day i. Every group holds exactly g players each day, and two different players share a group on
at most one day. `days v g` is the set of d for which such a schedule exists, so D(v, g) is its
greatest element.

The theorem states:
* the counting bound of the source, for every v > 0 and g: d days force d(g-1) ≤ v-1;
* D(30,3) = 14, D(33,3) = 16, D(36,3) = 17 (the whole g = 3 row);
* D(40,4) = 13, D(52,4) = 17;
* D(25,5) = 6.
Each value equals the counting bound ⌊(v-1)/(g-1)⌋, so each of these six pairs is settled.

This is partial progress on the list. The pairs g = 4 with v = 44, 48; g = 5 with
v = 30, 35, ..., 60; and g = 6 with v = 36, ..., 72 are not treated here and stay open in
this edition.

The former edition treated only the pair (25, 5), as a schedule for the 25 points of a plane over
ZMod 5. The other 21 pairs of the question were missing.
-/

namespace OMA.S_mse_69325_c2

/-- `f` is a schedule of `d` days for `v` players in groups of `g`: on day `i` player `p` is in
group `f i p`, every one of the `v / g` groups holds exactly `g` players each day, and two
different players are in the same group on at most one day. -/
def IsSchedule (v g d : ℕ) (f : Fin d → Fin v → Fin (v / g)) : Prop :=
  (∀ i b, (Finset.univ.filter fun p => f i p = b).card = g) ∧
  ∀ p q, p ≠ q → (Finset.univ.filter fun i => f i p = f i q).card ≤ 1

/-- The numbers of days `d` for which a schedule of `v` players in groups of `g` exists.
`D(v, g)` is the greatest element of this set. -/
def days (v g : ℕ) : Set ℕ := {d | ∃ f : Fin d → Fin v → Fin (v / g), IsSchedule v g d f}

theorem main :
    (∀ v g d : ℕ, 0 < v → d ∈ days v g → d * (g - 1) ≤ v - 1) ∧
    IsGreatest (days 30 3) 14 ∧ IsGreatest (days 33 3) 16 ∧ IsGreatest (days 36 3) 17 ∧
    IsGreatest (days 40 4) 13 ∧ IsGreatest (days 52 4) 17 ∧
    IsGreatest (days 25 5) 6 := by
  sorry

end OMA.S_mse_69325_c2
