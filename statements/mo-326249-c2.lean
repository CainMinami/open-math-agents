-- corrects: mo-326249
import Mathlib

/-!
# A four-stage recurrence for balanced 4 by 4 matrices

Each entry is at most N when the total is N. A row contributes its
total and signed column difference. The first two row totals enter
the signed row balance with opposite signs. Only these three running
sums and the stage need to be retained.
Source: https://mathoverflow.net/questions/326249
Credit: @lee-young-jik
-/

namespace OMA.S_mo_326249_c2
open Finset
def walk {A S : Type} (step : S → A → S) : ∀ {l : ℕ}, (Fin l → A) → S → S
  | 0, _, s => s
  | l+1, w, s => walk step (fun i : Fin l => w i.succ) (step s (w 0))

def dp {A S : Type} [Fintype A] (step : S → A → S) (finish : S → ℕ) : ℕ → S → ℕ
  | 0, s => finish s
  | l+1, s => ∑ a, dp step finish l (step s a)

abbrev Row (N : ℕ) := Fin 4 → Fin (N+1)
def mass {N : ℕ} (r : Row N) : ℕ := ∑ j, (r j).val
def diff {N : ℕ} (r : Row N) : ℤ := (r 0).val - (r 1).val
abbrev State := ℕ × ℕ × ℤ × ℤ
def addRow (N : ℕ) (s : State) (r : Row N) : State :=
  (s.1+1, s.2.1 + mass r,
   s.2.2.1 + (if s.1 = 0 then (mass r : ℤ) else if s.1 = 1 then -(mass r : ℤ) else 0),
   s.2.2.2 + diff r)
def done (N : ℕ) (s : State) : ℕ :=
  if s.2.1 = N ∧ s.2.2.1 = 0 ∧ s.2.2.2 = 0 then 1 else 0

theorem main : ∀ N : ℕ,
    (univ.filter fun a : Fin 4 → Row N =>
      (∑ i, mass (a i)) = N ∧ mass (a 0) = mass (a 1) ∧
      (∑ i, ((a i 0).val : ℤ)) = ∑ i, ((a i 1).val : ℤ)).card =
    dp (addRow N) (done N) 4 (0,0,0,0) := by
  sorry
end OMA.S_mo_326249_c2
