-- corrects: mo-293189
import Mathlib

/-!
MathOverflow 293189. Compare two simplices of the same dimension.
We count real field operations, excluding comparisons, absolute values,
indexing and permutations. Both methods start with squared distances
(the same squaring pass suffices for both). The baseline uses dense
row elimination, swapping the first two rows for the initial unit pivot.
No optimality claim over all determinant algorithms is intended.
-/
namespace OMA.S_mo_293189_c2
open Matrix
noncomputable section

structure Run (α : Type) where
  val : α
  ops : ℕ

def bindR {α β : Type} (x : Run α) (f : α → Run β) : Run β :=
  ⟨(f x.val).val, x.ops + (f x.val).ops⟩

def times (a b : ℝ) : Run ℝ := ⟨a * b, 1⟩
def divide (a b : ℝ) : Run ℝ := ⟨a / b, 1⟩
def minus (a b : ℝ) : Run ℝ := ⟨a - b, 1⟩

def tab {ι α : Type} [Fintype ι] (f : ι → Run α) : Run (ι → α) :=
  ⟨fun i => (f i).val, ∑ i, (f i).ops⟩

abbrev Sq (ι : Type) := Matrix ι ι ℝ
abbrev More (ι : Type) := Unit ⊕ ι
def top {ι : Type} : More ι := .inl ()
def rest {ι : Type} (i : ι) : More ι := .inr i

/-- Share one multiplier per row, then update every trailing entry. -/
def update {ι : Type} [Fintype ι] (M : Sq (More ι)) : Run (Sq ι) :=
  bindR (tab fun i => divide (M (rest i) top) (M top top)) fun l =>
    tab fun i => tab fun j =>
      bindR (times (l i) (M top (rest j))) fun x => minus (M (rest i) (rest j)) x

def step {ι : Type} [Fintype ι] (M : Sq (More ι)) (next : Sq ι → Run ℝ) : Run ℝ :=
  bindR (update M) fun D => bindR (next D) fun d => times |M top top| d

def splitIndex (n : ℕ) : Fin (n+1) ≃ More (Fin n) :=
  (finSuccEquiv n).trans ((Equiv.optionEquivSumPUnit (Fin n)).trans (Equiv.sumComm _ _))

/-- First available pivot. Stop on a zero column. -/
def pivot {n : ℕ} (M : Sq (More (Fin n))) (next : Sq (Fin n) → Run ℝ) : Run ℝ :=
  if M top top = 0 then
    let rows := Finset.univ.filter fun i => M (rest i) top ≠ 0
    if h : rows.Nonempty then
      step (M.submatrix (Equiv.swap top (rest (rows.min' h))) id) next
    else ⟨0, 0⟩
  else step M next

def elim : (n : ℕ) → Sq (Fin n) → Run ℝ
  | 0, _ => ⟨1, 0⟩
  | n+1, M => pivot (reindex (splitIndex n) (splitIndex n) M) (elim n)

abbrev Sides (n : ℕ) := Sq (More (Fin n))

def cm {n : ℕ} (s : Sides n) : Sq (More (More (Fin n))) :=
  fromBlocks 0 (fun _ _ => 1) (fun _ _ => 1) s

def baseline {n : ℕ} (s : Sides n) : Run ℝ :=
  step ((cm s).submatrix (Equiv.swap top (rest top)) id) fun D => step D (elim n)

/-- Form minus twice the edge Gram matrix directly. -/
def fast {n : ℕ} (s : Sides n) : Run ℝ :=
  bindR (show Run (Sq (Fin n)) from tab fun i => tab fun j =>
    bindR (minus (s (rest i) (rest j)) (s top (rest j))) fun x =>
      minus x (s (rest i) top)) (elim n)

abbrev Points (n : ℕ) := More (Fin n) → EuclideanSpace ℝ (Fin n)
def sides {n : ℕ} (p : Points n) : Sides n := fun i j => dist (p i) (p j) ^ 2
def vol {n : ℕ} (p : Points n) : ℝ :=
  Real.sqrt (gram ℝ (fun i => p (rest i) - p top)).det / n.factorial

def compareBy {n : ℕ} (alg : Sides n → Run ℝ) (s t : Sides n) : Run Prop :=
  bindR (alg s) fun a => bindR (alg t) fun b => ⟨a < b, 0⟩

theorem main : ∀ (n : ℕ) (p q : Points n),
    (baseline (sides p)).val = |(cm (sides p)).det| ∧
    (fast (sides p)).val = (baseline (sides p)).val ∧
    ((compareBy fast (sides p) (sides q)).val ↔ vol p < vol q) ∧
    (compareBy fast (sides p) (sides q)).ops <
      (compareBy baseline (sides p) (sides q)).ops := by
  sorry

end
end OMA.S_mo_293189_c2
