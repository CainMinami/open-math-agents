-- corrects: mo-336378
import Mathlib.Init

/-!
Fractional compact Sobolev embedding, https://mathoverflow.net/questions/336378
Credit: @pankajarm
Background on the interpolation argument suggested by Hannes. For any
family X, a bound dZ(gx,gy)^q ≤ C dY(fx,fy) transfers subsequential Cauchy
compactness of f to subsequential convergence of g in a complete target.
The abstract model uses rational distance values, q ≥ 2 and the estimate
corresponding to δ = 1 − 1/q after absorbing the strong bound into C.
It does not prove the Sobolev estimates or compactness of the L² embedding.
-/

namespace OMA.S_mo_336378_c2

def IsCauchy {A : Type} (d : A → A → Rat) (u : Nat → A) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j → d (u i) (u j) < ε

def Converges {A : Type} (d : A → A → Rat) (u : Nat → A) (x : A) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ i, N ≤ i → d (u i) x < ε

def Increasing (s : Nat → Nat) : Prop := ∀ i j, i < j → s i < s j

theorem main : ∀ (X Y Z : Type) (dY : Y → Y → Rat) (dZ : Z → Z → Rat)
    (f : X → Y) (g : X → Z) (C : Rat) (q : Nat),
    0 < C → 2 ≤ q →
    (∀ x y, dZ (g x) (g y) ^ q ≤ C * dY (f x) (f y)) →
    (∀ u : Nat → Z, IsCauchy dZ u → ∃ z, Converges dZ u z) →
    (∀ u : Nat → X, ∃ s, Increasing s ∧ IsCauchy dY (fun i => f (u (s i)))) →
    ∀ u : Nat → X, ∃ s, Increasing s ∧ ∃ z, Converges dZ (fun i => g (u (s i))) z := by sorry

end OMA.S_mo_336378_c2
