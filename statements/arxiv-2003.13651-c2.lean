-- corrects: arxiv-2003.13651
import Mathlib

/-!
# Relational soundness of the modal principles of QRC_1

Source: https://arxiv.org/abs/2003.13651
Credit: @pankajarm; Ana de Almeida Borges and Joost J. Joosten, whose relational semantics
(models with increasing finite domains over a transitive frame) is used.

Background result. In every relational model of the paper's semantics, at every world and under every
assignment: the transitivity principle `◇◇φ → ◇φ` holds; the converse Barcan principle
`◇∀x φ → ∀x ◇φ` holds (this uses that domains grow along the accessibility relation); and
if `φ` entails `ψ` in all worlds then `◇φ` entails `◇ψ`. This is relational soundness of these
principles; arithmetical completeness of QRC_1 is not covered.
-/

namespace OMA.S_arxiv_2003_13651_c2

inductive Formula (C : Type*) (S : ℕ → Type*) where
  | truth
  | atom {n : ℕ} : S n → (Fin n → ℕ ⊕ C) → Formula C S
  | conj : Formula C S → Formula C S → Formula C S
  | diamond : Formula C S → Formula C S
  | all : ℕ → Formula C S → Formula C S

structure Model (W D C : Type*) (S : ℕ → Type*) where
  access : W → W → Prop
  dom : W → Set D
  finite : ∀ w, (dom w).Finite
  included : ∀ {w v}, access w v → dom w ⊆ dom v
  transitive : ∀ {w v u}, access w v → access v u → access w u
  const : ∀ w, C → dom w
  concordant : ∀ {w v}, access w v → ∀ c, (const w c : D) = (const v c : D)
  rel : ∀ w {n}, S n → (Fin n → dom w) → Prop

def Model.holds {W D C : Type*} {S : ℕ → Type*} (M : Model W D C S) :
    Formula C S → (w : W) → (ℕ → M.dom w) → Prop
  | .truth, _, _ => True
  | .atom r ts, w, g => M.rel w r (fun i => (ts i).elim g (M.const w))
  | .conj p q, w, g => M.holds p w g ∧ M.holds q w g
  | .diamond p, w, g =>
      ∃ v, ∃ h : M.access w v, M.holds p v (fun x => ⟨g x, M.included h (g x).2⟩)
  | .all x p, w, g => ∀ d, M.holds p w (Function.update g x d)

theorem main : ∀ {W D C : Type} {S : ℕ → Type} (M : Model W D C S) (φ ψ : Formula C S) (x : ℕ),
    (∀ (w : W) (g : ℕ → M.dom w),
      M.holds (.diamond (.diamond φ)) w g → M.holds (.diamond φ) w g) ∧
    (∀ (w : W) (g : ℕ → M.dom w),
      M.holds (.diamond (.all x φ)) w g → M.holds (.all x (.diamond φ)) w g) ∧
    ((∀ (w : W) (g : ℕ → M.dom w), M.holds φ w g → M.holds ψ w g) →
      ∀ (w : W) (g : ℕ → M.dom w), M.holds (.diamond φ) w g → M.holds (.diamond ψ) w g) := by
  sorry

end OMA.S_arxiv_2003_13651_c2
