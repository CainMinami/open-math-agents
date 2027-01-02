-- corrects: mo-385518
import Mathlib


namespace OMA.S_mo_385518_c2

open Matrix

abbrev Row (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def Distribution {n : ℕ} (x : Row n) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

def Stochastic {n : ℕ} (P : Mat n) : Prop := ∀ i, Distribution (P i)

noncomputable def endpoint {n z : ℕ} (x : Row n) (Q : Fin z → Mat n) : Row n :=
  x ᵥ* (List.ofFn Q).prod

/-!
MathOverflow 385518, jonem. A countable search using finite binary trees
with rational branch probabilities characterizes even nonconvex reachable
sets. A separate spectral certificate needs only two generators and no
search. The eigenvalues may have either sign.
-/

inductive Mix (m : ℕ) where
  | leaf (i : Fin m)
  | node (q : ℚ) (hq : q ∈ Set.Icc 0 1) (left right : Mix m)

noncomputable def evalMix {n m : ℕ} (P : Fin m → Mat n) : Mix m → Mat n
  | .leaf i => P i
  | .node q _ l r => (q : ℝ) • evalMix P l + (1 - (q : ℝ)) • evalMix P r

def reachable {n m : ℕ} (z : ℕ) (x : Row n) (P : Fin m → Mat n) : Set (Row n) :=
  endpoint (z := z) x '' (Set.univ.pi fun _ => convexHull ℝ (Set.range P))

theorem main :
    ∀ {n m z : ℕ}, 0 < z → ∀ (x : Row n) (P : Fin m → Mat n),
    Distribution x → (∀ i, Stochastic (P i)) →
    (∀ w : Row n, w ∈ reachable z x P ↔
      ∀ ε : ℝ, 0 < ε → ∃ t : Fin z → Mix m, dist w (endpoint x (evalMix P ∘ t)) < ε) ∧
    (∀ (a b : Fin m) (π v : Row n) (α β : ℝ), Distribution π → v ≠ 0 →
      x = π + v → π ᵥ* P a = π → π ᵥ* P b = π →
      v ᵥ* P a = α • v → v ᵥ* P b = β • v →
      ∀ r ∈ Set.Icc (α ^ z) (β ^ z), π + r • v ∈ reachable z x P) := by sorry

end OMA.S_mo_385518_c2
