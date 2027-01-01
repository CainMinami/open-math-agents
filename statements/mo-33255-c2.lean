-- corrects: mo-33255
import Mathlib

namespace OMA.S_mo_33255_c2
open Matrix Polynomial
noncomputable section

/-! Weighted maximum independent set. Use one LR cone of rank two with
two spectra for each vertex, upper-bound slack and ordered edge slack.
The construction uses the ordering inequalities of the cone. -/
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev Spectra (I : Type) := I → ℝ × ℝ

def LR (I : Type) [Fintype I] : Set (Spectra I) :=
  {a | ∃ A : I → M, (∑ i, A i) = 0 ∧ ∀ i,
    (A i).IsHermitian ∧ (a i).2 ≤ (a i).1 ∧
    (A i).charpoly = (X - C ((a i).1 : ℂ)) * (X - C ((a i).2 : ℂ))}

abbrev Slot (V : Type) := V ⊕ V ⊕ (V × V)
abbrev Index (V : Type) := Slot V × Bool

def readOut {V : Type} (a : Spectra (Index V)) (v : V) : ℝ :=
  (a (.inl v, false)).1

def slack {V : Type} (G : SimpleGraph V) (x : V → ℝ) : Slot V → ℝ
  | .inl v => x v
  | .inr (.inl v) => 1 - x v
  | .inr (.inr (u,v)) => by
    classical
    exact if G.Adj u v then 1 - x u - x v else 0

def encode {V : Type} (G : SimpleGraph V) (x : V → ℝ) : Spectra (Index V) :=
  fun (s,b) => if b then (0, -slack G x s) else (slack G x s, 0)

def fractional {V : Type} (G : SimpleGraph V) : Set (V → ℝ) :=
  {x | (∀ v, x v ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v, G.Adj u v → x u + x v ≤ 1}

def independent {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u v, G.Adj u v → u ∈ S → v ∉ S

def point {V : Type} (S : Set V) : V → ℝ := S.indicator (fun _ => 1)

def weight {V : Type} [Fintype V] (w x : V → ℝ) : ℝ := ∑ v, w v * x v

/-- A single affine slice and linear objective for each weighted graph.
The projected feasible set is exactly the fractional stable set polytope.
The relaxation attains its bound and has unbounded gap on complete graphs. -/
def relaxation {V : Type} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  ∃ (P : AffineSubspace ℝ (Spectra (Index V))) (L : Spectra (Index V) →ₗ[ℝ] ℝ),
    let F := LR (Index V) ∩ (P : Set (Spectra (Index V)))
    (∀ a, L a = weight w (readOut a)) ∧
    readOut '' F = fractional G ∧
    (∀ S, independent G S ↔ encode G (point S) ∈ F) ∧
    (∃ a ∈ F, (∀ b ∈ F, L b ≤ L a) ∧
      ∀ S, independent G S → weight w (point S) ≤ L a)

theorem main :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (w : V → ℝ), relaxation G w) ∧
    ∀ n : ℕ, let G := (⊤ : SimpleGraph (Fin n))
              let w : Fin n → ℝ := fun _ => 1
              encode G (fun _ => 1/2) ∈ LR (Index (Fin n)) ∧
              weight w (readOut (encode G (fun _ => 1/2))) = (n : ℝ)/2 ∧
              ∀ S, independent G S → weight w (point S) ≤ 1 := by sorry

end
end OMA.S_mo_33255_c2
