-- corrects: mo-210872
import Mathlib

/-!
# Distribution of trivial subset sums

Igor Rivin, https://mathoverflow.net/questions/210872 (CC BY-SA 3.0).

The sample is an ordered tuple of independent uniform integers. Subsets are
of positions, including the empty subset. The probability of z = m is
mass n L m divided by (2L+1)^n.

The first formula gives a binary linear representation of every point count.
For fixed n, start with a fixed finite table at zero, then apply one of two
fixed transfer operators per binary digit of L, most significant first.
The state records offsets for the two faces of each coordinate interval
and a target for each subset sum (none means impossible). Neither the state
space nor either operator depends on L.

The limiting distribution is a point mass at one. The last formula
resolves even the vanishing probabilities to leading order. Within
a cell of constant subset-sum signs, its dimension is the fewest coordinates
that distinguish all its integer points. Take the maximum dimension d among
cells with m zero sums. Every attainable atom has probability asymptotic
to c L^(d-n) for some strictly positive constant c. Unattainable atoms
vanish identically.
-/

namespace OMA.S_mo_210872_c2
open Finset
noncomputable section

abbrev Point (n : ℕ) := Fin n → ℤ
abbrev Mask (n : ℕ) := Finset (Fin n)

def box (n L : ℕ) : Finset (Point n) :=
  Icc (fun _ => -(L : ℤ)) (fun _ => (L : ℤ))

def subsum {n : ℕ} (x : Point n) (s : Mask n) : ℤ := ∑ i ∈ s, x i

def z {n : ℕ} (x : Point n) : ℕ :=
  #{s : Mask n | subsum x s = 0}

def mass (n L m : ℕ) : ℕ := #{x ∈ box n L | z x = m}

def probability (n L m : ℕ) : ℚ :=
  (mass n L m : ℚ) / (box n L).card

abbrev Offset (k : ℕ) := Set.Icc (-(k : ℤ)) (k : ℤ)
abbrev State (n : ℕ) :=
  (Fin n → Offset 1) × (Fin n → Offset 1) × (Mask n → Option (Offset n))
abbrev Bits (n : ℕ) := Fin n → Fin 2

def start (n : ℕ) : State n :=
  (fun _ => ⟨0, by simp⟩, fun _ => ⟨0, by simp⟩, fun _ => some ⟨0, by simp⟩)

def window {n : ℕ} (L : ℕ) (q : State n) : Finset (Point n) :=
  Icc (fun i => -(L : ℤ) - (q.1 i).val) (fun i => (L : ℤ) + (q.2.1 i).val)

def score {n : ℕ} (q : State n) (x : Point n) : ℕ :=
  #{s : Mask n | (q.2.2 s).map Subtype.val = some (subsum x s)}

def initial (n m : ℕ) (q : State n) : ℕ :=
  #{x ∈ window 0 q | score q x = m}

def digit {n : ℕ} (b : Bits n) : Point n := fun i => (b i).val

def halfFace (a : Offset 1) (r t : Fin 2) (sign : Bool) : Offset 1 :=
  ⟨(a.val + r.val + (if sign then (t.val : ℤ) else -(t.val : ℤ))) / 2, by
    obtain ⟨h₁, h₂⟩ := a.property
    cases sign <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> omega⟩

def halfTarget {n : ℕ} (b : Bits n) (s : Mask n) (a : Offset n) : Option (Offset n) :=
  let u := a.val - subsum (digit b) s
  if h : u % 2 = 0 ∧ u / 2 ∈ Set.Icc (-(n : ℤ)) (n : ℤ) then
    some ⟨u / 2, h.2⟩
  else none

def advance {n : ℕ} (r : Fin 2) (b : Bits n) (q : State n) : State n :=
  (fun i => halfFace (q.1 i) r (b i) true,
   fun i => halfFace (q.2.1 i) r (b i) false,
   fun s => (q.2.2 s).bind (halfTarget b s))

def transfer {n : ℕ} (r : Fin 2) (v : State n → ℕ) (q : State n) : ℕ :=
  ∑ b : Bits n, v (advance r b q)

def table (n m : ℕ) (L : ℕ) : State n → ℕ :=
  if h : L = 0 then initial n m
  else transfer ⟨L % 2, by omega⟩ (table n m (L / 2))
termination_by L
decreasing_by omega

abbrev Pattern (n : ℕ) := Mask n → Ordering

def pattern {n : ℕ} (x : Point n) : Pattern n :=
  fun s => compare (subsum x s) 0

def separates {n : ℕ} (p : Pattern n) (J : Mask n) : Prop :=
  ∀ x y : Point n, pattern x = p → pattern y = p → (∀ i ∈ J, x i = y i) → x = y

open scoped Classical in
def dimension {n : ℕ} (p : Pattern n) : ℕ :=
  (univ.filter (separates p)).inf' (by
    refine ⟨univ, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact fun x y _ _ h => funext fun i => h i (mem_univ _)) card

open scoped Classical in
def degree (n m : ℕ) : ℕ :=
  (univ.filter (fun p : Pattern n => ∃ x : Point n, pattern x = p ∧ z x = m)).sup dimension

open Filter Topology

theorem main : ∀ n m : ℕ,
    (∀ L : ℕ, probability n L m =
      (table n m L (start n) : ℚ) / (2 * (L : ℚ) + 1)^n) ∧
    Tendsto (fun L : ℕ => (probability n L m : ℝ)) atTop (𝓝 (if m = 1 then 1 else 0)) ∧
    ((∀ L : ℕ, probability n L m = 0) ∨
      (degree n m ≤ n ∧ ∃ c : ℝ, 0 < c ∧
        Tendsto (fun L : ℕ => (L : ℝ)^(n - degree n m) * (probability n L m : ℝ))
          atTop (𝓝 c))) := by
  sorry

end
end OMA.S_mo_210872_c2
