-- corrects: mo-96765
import Mathlib

/-!
MathOverflow 96765. We give an application of the Lie superalgebra action.
Polynomial forms are presented by words in xᵢ and dxᵢ modulo adjacent signed
swaps in every context. This is the generators and relations presentation of
ℂ[xᵢ] ⊗ Λ(dxᵢ), including the vanishing of repeated odd factors over ℂ.
The two odd block sums are d and contraction with the radial vector field.
-/
namespace OMA.S_mo_96765_c2
noncomputable section
abbrev Letter (n : ℕ) := Bool × Fin n
abbrev Words (n : ℕ) := List (Letter n) →₀ ℂ
variable {n : ℕ}
def sign (a b : Bool) : ℂ := if a && b then -1 else 1
def atom (w : List (Letter n)) : Words n := Finsupp.single w 1
def relations (n : ℕ) : Submodule ℂ (Words n) :=
  Submodule.span ℂ {r | ∃ (u v : List (Letter n)) (a b : Letter n),
    r = atom (u ++ a :: b :: v) - sign a.1 b.1 • atom (u ++ b :: a :: v)}
abbrev Forms (n : ℕ) := Words n ⧸ relations n
def word (w : List (Letter n)) : Forms n := (relations n).mkQ (atom w)
abbrev Op (n : ℕ) := Module.End ℂ (Forms n)
def parity (a b : Letter n) := xor a.1 b.1
def delta (a b : Letter n) : ℂ := if a = b then 1 else 0
def block (R : Letter n → Letter n → Op n) (p : Bool) : Op n :=
  ∑ i : Fin n, R (p,i) (!p,i)
def degree (n k : ℕ) : Submodule ℂ (Forms n) :=
  Submodule.span ℂ {f | ∃ w : List (Letter n), w.length = k ∧ f = word w}

/-- Matrix-unit presentation of the gl(n|n) action, its enveloping algebra
relations and the resulting homogeneous polynomial Poincaré lemma. -/
theorem main : ∀ n : ℕ, ∃ (M : Letter n → Op n) (R : Letter n → Letter n → Op n),
    (∀ a w, M a (word w) = word (a :: w)) ∧
    (∀ a b, R a b (word []) = 0) ∧
    (∀ a b c f, R a b (M c f) = delta b c • M a f +
      sign (parity a b) c.1 • M c (R a b f)) ∧
    (∀ a b c e, R a b * R c e - sign (parity a b) (parity c e) • (R c e * R a b) =
      delta b c • R a e - (sign (parity a b) (parity c e) * delta e a) • R c b) ∧
    (let d := block R true
     let h := block R false
     d * d = 0 ∧
     ∀ (k : ℕ) (f : Forms n), f ∈ degree n k →
       d (h f) + h (d f) = (k : ℂ) • f ∧
       (0 < k → d f = 0 → ∃ g : Forms n, g ∈ degree n k ∧ d g = f)) := by sorry
end
end OMA.S_mo_96765_c2
