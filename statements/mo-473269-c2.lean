-- corrects: mo-473269
import Mathlib

/-!
https://mathoverflow.net/questions/473269
We count widths including input and output, so the displayed L-1 maps
correspond to L-2 hidden widths. The question explicitly allows L = 2.
The hidden widths are fixed throughout the sequence and grid refinement.
We use uniform error on the cube and cubic splines, allowing arbitrary
knot placement and even reduced continuity at internal knots.
-/
namespace OMA.S_mo_473269_c2
open scoped ContDiff

abbrev Cube (n : ℕ) := Fin n → Set.Icc (0 : ℝ) 1
abbrev CM (n : ℕ) := C(Cube n, ℝ)

def Spline (G : ℕ) (p : C(ℝ, ℝ)) : Prop :=
  ∃ knots : Finset ℝ, knots.card < G ∧ ∀ a b : ℝ, a ≤ b →
    Disjoint (Set.Ioo a b) (knots : Set ℝ) →
    ∃ q : Polynomial ℝ, q.natDegree ≤ 3 ∧ ∀ x ∈ Set.Icc a b, p x = q.eval x

/-- Each step consumes exactly one prescribed hidden width. -/
inductive Net {n : ℕ} (G : ℕ) :
    List ℕ → {m : ℕ} → (Fin m → CM n) → CM n → Prop
  | output {m : ℕ} (v : Fin m → CM n) (p : Fin m → C(ℝ, ℝ))
      (hp : ∀ j, Spline G (p j)) :
      Net G [] v (∑ j, (p j).comp (v j))
  | layer {m k : ℕ} {ws : List ℕ} (v : Fin m → CM n)
      (p : Fin k → Fin m → C(ℝ, ℝ)) (hp : ∀ i j, Spline G (p i j))
      {u : CM n} (next : Net G ws (fun i => ∑ j, (p i j).comp (v j)) u) :
      Net G (k :: ws) v u

def inputs (n : ℕ) (j : Fin n) : CM n := ⟨fun x => x j, by fun_prop⟩

def restrictMap {n : ℕ} (f : (Fin n → ℝ) → ℝ) (h : Continuous f) : CM n :=
  ⟨fun x => f (fun i => x i), h.comp (by fun_prop)⟩

theorem main :
    ∃ (ws : List ℕ) (_ : ∀ w ∈ ws, 0 < w)
      (n : ℕ → ℕ) (_ : StrictMono n)
      (f : ∀ i, (Fin (n i) → ℝ) → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
      (ζ : ℕ → ℝ) (_ : StrictMono ζ) (c : ℝ) (_ : 0 < c),
      ∀ i G, 0 < G → ∀ u, Net G ws (inputs (n i)) u →
        dist (restrictMap (f i) (hf i).continuous) u > c * (G : ℝ) ^ ζ (n i) := by sorry

end OMA.S_mo_473269_c2
