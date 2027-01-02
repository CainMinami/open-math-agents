-- corrects: mo-359899
import Mathlib

/-!
# Row transfer for boards avoiding a white two by two square

True means white. The switch torus adds both wrap edges. A black
sentinel row makes the initial comparison unconditional. The state
retains only first and last rows, a validity flag and a black count.
The recurrence gives both unrestricted and prescribed black counts.
Source: https://mathoverflow.net/questions/359899
Credit: @lee-young-jik
-/

namespace OMA.S_mo_359899_c2
open Finset
def walk {A S : Type} (step : S → A → S) : ∀ {l : ℕ}, (Fin l → A) → S → S
  | 0, _, s => s
  | l+1, w, s => walk step (fun i : Fin l => w i.succ) (step s (w 0))

def dp {A S : Type} [Fintype A] (step : S → A → S) (finish : S → ℕ) : ℕ → S → ℕ
  | 0, s => finish s
  | l+1, s => ∑ a, dp step finish l (step s a)

abbrev Row (n : ℕ) := Fin n → Bool
def compatible {n : ℕ} (torus : Bool) (a b : Row n) : Bool :=
  decide (∀ j : Fin n, (torus = true ∨ j.val+1 < n) →
    ¬ (a j = true ∧ b j = true ∧ a (finRotate n j) = true ∧ b (finRotate n j) = true))
def blacks {n : ℕ} (a : Row n) := (univ.filter fun j => a j = false).card
structure State (n : ℕ) where
  first : Option (Row n)
  last : Row n
  ok : Bool
  total : ℕ

def start (n : ℕ) : State n := ⟨none, fun _ => false, true, 0⟩
def nextRow {n : ℕ} (torus : Bool) (s : State n) (a : Row n) : State n :=
  ⟨some (s.first.getD a), a, s.ok && compatible torus s.last a, s.total + blacks a⟩
def closed {n : ℕ} (torus : Bool) (s : State n) : Bool :=
  s.ok && (!torus || compatible torus s.last (s.first.getD s.last))
def finish {n : ℕ} (torus : Bool) (k : Option ℕ) (s : State n) : ℕ :=
  if closed torus s = true ∧ (k = none ∨ k = some s.total) then 1 else 0

theorem main : ∀ (n : ℕ) (t : Bool) (k : Option ℕ),
    (univ.filter fun b : Fin n → Row n =>
      closed t (walk (nextRow t) b (start n)) = true ∧
      (k = none ∨ k = some (∑ i, blacks (b i)))).card =
    dp (nextRow t) (finish t k) n (start n) := by
  sorry
end OMA.S_mo_359899_c2
