-- corrects: mo-255860
import Mathlib

/-!
Sequential generation of any random graph (MathOverflow 255860).
At time t only edges from t to earlier vertices are drawn. The diagonal
is a deterministic register for strictly earlier rows. It is updated
before seeing the new noise. The simple graph ignores the diagonal.
The finite noise law and the row sampling table may depend on the target
law. No efficiency bound on the size of the table is intended.
-/
namespace OMA.S_mo_255860_c2
noncomputable section

abbrev V (n : ℕ) := Fin (n+1)
abbrev Row (n : ℕ) := V n → ℝ
abbrev Bits (n : ℕ) := V n → Bool
abbrev Path (n : ℕ) := V n → Row n

variable {n : ℕ}

def initial (n : ℕ) : Row n := fun j => if j = 0 then 1 else 0

open Classical in
def expose (G : SimpleGraph (V n)) (i : V n) : Bits n :=
  fun j => decide (j < i ∧ G.Adj i j)

def lower (i : V n) (x : Row n) : Bits n :=
  fun j => decide (j < i ∧ x j = 2)

def register (i : V n) (x : Row n) : ℕ :=
  Nat.pair ⌊x i⌋₊ (Fintype.equivFin (Bits n) (lower i x)).val

def step (t : Fin n) (x : Row n) (b : Bits n) : Row n :=
  fun j => if j = t.succ then (register t.castSucc x : ℝ)
    else if j < t.succ ∧ b j = true then 2 else 0

/-- Path law with an independent draw from q at every step.
Unvisited positions are filled with the initial row. -/
def run {E : Type} (q : PMF E) (draw : Fin n → Row n → E → Bits n) :
    ℕ → PMF (Path n)
  | 0 => PMF.pure (fun _ => initial n)
  | k+1 => if h : k < n then
      (run q draw k).bind fun z => q.map fun e =>
        let t : Fin n := ⟨k,h⟩
        let x := z t.castSucc
        Function.update z t.succ (step t x (draw t x e))
    else run q draw k

/-- The deterministic path of row exposures for a given graph. -/
def history (G : SimpleGraph (V n)) : ℕ → Path n
  | 0 => fun _ => initial n
  | k+1 => if h : k < n then
      let t : Fin n := ⟨k,h⟩
      let z := history G k
      Function.update z t.succ (step t (z t.castSucc) (expose G t.succ))
    else history G k

open Classical in
def adjacency (G : SimpleGraph (V n)) (i j : V n) : ℝ :=
  if G.Adj i j then 1 else 0

theorem main : ∀ n : ℕ, ∀ p : PMF (SimpleGraph (V n)),
    ∃ (E : Type) (_ : Finite E) (q : PMF E) (draw : Fin n → Row n → E → Bits n),
      (∀ k ≤ n, run q draw k = p.map (fun G => history G k)) ∧
      (∀ G : SimpleGraph (V n), ∀ i j : V n, i ≠ j →
        (history G n i j + history G n j i) / 2 = adjacency G i j) := by
  sorry

end
end OMA.S_mo_255860_c2
