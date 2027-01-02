-- corrects: arxiv-2103.14594
import Mathlib

/-!
On the Local-Global Conjecture for Commutator Traces, https://arxiv.org/abs/2103.14594 (Brooke Ogrodnik)
Question: "We conjecture that any trace in the commutator subgroup of Γ(2) can be represented with either 1 or 2
commutators."

Partial answer: `main` proves, for Γ(2) in SL(2,ℤ) and [X,Y] = X Y X⁻¹ Y⁻¹,
(1) every trace t of an element of Γ(2)' satisfies t mod 256 ∈ {2,18,66,146} and t mod 9 ∈ {0,2,3,6,7};
(2) the conjecture holds for all traces t of Γ(2)' with -1000 ≤ t ≤ 1600: each is the trace of a product of two
    commutators of elements of Γ(2) (the second one may be trivial);
(3) if t > -2 is the trace of a single commutator [X,Y] with X, Y in Γ(2), then t = 16a² + 2, or
    t + 2 = u² + v² + w² + uvw for positive integers u, v, w ≡ 2 mod 4;
(4) hence one commutator is not enough: 1554 is the trace of an element of Γ(2)', but not of any single [X,Y].
The conjecture for all traces stays open.
(1) is one direction of Theorem 1.5 of the paper, (3) is the descent on x²+y²+z²-xyz = t+2 behind its Theorem 7.11
(Ghosh and Sarnak), and the paper reports a computer check of (2) for |t| < 150000.

The parent was about Conjecture 1.8 (the list of missing traces) with a misplaced bracket, which made it refutable for
a reason unrelated to the conjecture.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2103_14594_c2

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- The principal congruence subgroup `Γ(2)`. -/
abbrev Gam : Subgroup SL := CongruenceSubgroup.Gamma 2

def tr (g : SL) : ℤ := Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℤ)

/-- The commutator `[X,Y] = X Y X⁻¹ Y⁻¹`. -/
def comm (X Y : SL) : SL := X * Y * X⁻¹ * Y⁻¹

/-- `t` is the trace of some `[X,Y]` with `X, Y ∈ Γ(2)`. -/
def OneComm (t : ℤ) : Prop := ∃ X ∈ Gam, ∃ Y ∈ Gam, tr (comm X Y) = t

/-- `t` is the trace of some `[X,Y][Z,W]` with `X, Y, Z, W ∈ Γ(2)`. -/
def TwoComm (t : ℤ) : Prop := ∃ X ∈ Gam, ∃ Y ∈ Gam, ∃ Z ∈ Gam, ∃ W ∈ Gam, tr (comm X Y * comm Z W) = t

theorem main :
    (∀ g ∈ ⁅Gam, Gam⁆, tr g % 256 ∈ ({2, 18, 66, 146} : Finset ℤ) ∧
      tr g % 9 ∈ ({0, 2, 3, 6, 7} : Finset ℤ)) ∧
    (∀ g ∈ ⁅Gam, Gam⁆, -1000 ≤ tr g → tr g ≤ 1600 → TwoComm (tr g)) ∧
    (∀ t : ℤ, -2 < t → OneComm t → (∃ a : ℤ, t = 16 * a ^ 2 + 2) ∨
      ∃ u v w : ℤ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u % 4 = 2 ∧ v % 4 = 2 ∧ w % 4 = 2 ∧
        t + 2 = u ^ 2 + v ^ 2 + w ^ 2 + u * v * w) ∧
    ((∃ g ∈ ⁅Gam, Gam⁆, tr g = 1554) ∧ ¬ OneComm 1554) := by sorry

end OMA.S_arxiv_2103_14594_c2
