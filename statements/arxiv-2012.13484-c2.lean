-- corrects: arxiv-2012.13484
import Mathlib
/-!
Lodato, Shekatkar and Wong, Conjecture 5.1 (5.19–5.20).
https://arxiv.org/abs/2012.13484
A deterministic plan completes each search to a permutation of the boxes.
Only the prefix through success matters. Locality compares the contents of
all boxes opened before the decision, including empty boxes. Randomized
plans are placement-independent mixtures of deterministic protocols, so
the uniform deterministic bounds imply the mixed bounds by convexity.
KS⁰ starts at the matching box and follows every observed key until success.
With empty boxes we allow any numbering of the occupied-key labels among
the box labels. An empty observation before success prevents continuation
by the original rule. Hybrid rules that restart are different strategies.
-/
namespace OMA.S_arxiv_2012_13484_c2
noncomputable section
open Classical


structure Plan (n : ℕ) (B : Type) [Fintype B] where
  time : Fin n → (Fin n ↪ B) → B → ℕ
  bounded : ∀ i f b, time i f b < Fintype.card B
  separate : ∀ i f, Function.Injective (time i f)
  localChoice : ∀ i f g a, (∀ j, time i f (f j) < a ∨ time i f (g j) < a → f j = g j) →
    ∀ b, time i f b = a ↔ time i g b = a

def winners {n : ℕ} {B : Type} [Fintype B] (p : Plan n B) (f : Fin n ↪ B) (a : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => p.time i f (f i) < a)).card

def mass {n : ℕ} {B : Type} [Fintype B] (p : Plan n B) (a w : ℕ) : ℝ :=
  ((Finset.univ.filter (fun f : Fin n ↪ B => winners p f a = w)).card : ℝ) /
    (Fintype.card (Fin n ↪ B) : ℝ)

def randomMass (N n a w : ℕ) : ℝ :=
  (n.choose w : ℝ) * ((a:ℝ)/N)^w * (1-(a:ℝ)/N)^(n-w)

def error {n : ℕ} {B : Type} [Fintype B] (p : Plan n B) : ℝ :=
  (∑ a ∈ Finset.Icc 1 (Fintype.card B), ∑ w ∈ Finset.range (n+1),
    |mass p a w - randomMass (Fintype.card B) n a w|) /
      ((n+1:ℕ) * (Fintype.card B : ℝ))

def keyZero {n : ℕ} {B : Type} [Fintype B] (p : Plan n B) (label : Fin n ↪ B) : Prop :=
  ∀ i f, p.time i f (label i) = 0 ∧
    ∀ b, p.time i f b < p.time i f (f i) →
      ∃ j, f j = b ∧ p.time i f (label j) = p.time i f b + 1

theorem main : (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n ≥ M, ∀ p : Plan n (Fin n),
      ¬ keyZero p (Function.Embedding.refl _) → error p < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (B : Type) [Fintype B], 0 < n → n < Fintype.card B →
        (n:ℝ) / Fintype.card B < δ → ∀ p : Plan n B,
          (∀ label, ¬ keyZero p label) → error p < ε) := by sorry

end
end OMA.S_arxiv_2012_13484_c2
