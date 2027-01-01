-- corrects: mo-206832
import Mathlib

/-!
# Sharp bounds for the Euclidean MST with one point per open grid cell

Source: https://mathoverflow.net/questions/206832

The answer is numerical with certified precision. At resolution k, enumerate
the k² subcell centres in each cell independently. The two finite extrema
give the sharp bounds to within 2 n² / k, for every positive k.

Root each labelled spanning tree at the bottom left cell. Every other vertex
points to its parent at strictly smaller depth, so all paths reach the root.
Conversely any spanning tree admits this orientation using graph distance.
The root's self term contributes zero to the sum.
-/

namespace OMA.S_mo_206832_c2

noncomputable section

abbrev Cell (n : ℕ) := Fin 2 → Fin n
abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable (n : ℕ) [NeZero n]

def Tree := {p : Cell n → Cell n // p 0 = 0 ∧
  ∃ d : Cell n → ℕ, ∀ v, v ≠ 0 → d (p v) < d v}

instance : Fintype (Tree n) := by unfold Tree; exact Fintype.ofFinite _
instance : Nonempty (Tree n) :=
  ⟨⟨fun _ => 0, rfl, fun v => if v = 0 then 0 else 1, by
    intro v hv
    simp [hv]⟩⟩

def inside (x : Cell n → Plane) : Prop :=
  ∀ v i, x v i ∈ Set.Ioo ((v i).val : ℝ) ((v i).val + 1 : ℝ)

def mst (x : Cell n → Plane) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun t : Tree n => ∑ v, dist (x v) (x (t.val v)))

def lengths : Set ℝ := {r | ∃ x, inside n x ∧ mst n x = r}

variable (k : ℕ) [NeZero k]

abbrev ChoiceGrid (n k : ℕ) := Cell n → Fin 2 → Fin k

def centres (a : ChoiceGrid n k) (v : Cell n) : Plane :=
  WithLp.toLp 2 fun i => ((v i).val : ℝ) + ((a v i).val + 1/2 : ℝ) / k

def low : ℝ := Finset.univ.inf' Finset.univ_nonempty
  (fun a : ChoiceGrid n k => mst n (centres n k a))

def high : ℝ := Finset.univ.sup' Finset.univ_nonempty
  (fun a : ChoiceGrid n k => mst n (centres n k a))

theorem main : ∀ (m : ℕ) [NeZero m], ∃ L U : ℝ,
    IsGLB (lengths m) L ∧ IsLUB (lengths m) U ∧
    ∀ (q : ℕ) [NeZero q],
      L ∈ Set.Icc (low m q - 2 * (m : ℝ)^2 / q) (low m q) ∧
      U ∈ Set.Icc (high m q) (high m q + 2 * (m : ℝ)^2 / q) := by sorry

end
end OMA.S_mo_206832_c2
