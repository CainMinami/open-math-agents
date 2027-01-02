-- corrects: mo-186958
import Mathlib

/-!
MathOverflow 186958. Rows, columns and labels start at zero. Strict monotonicity
in the product order expresses increase along the rows and columns of a partition.
Injectivity uses every label since the two sizes agree. The added label is stored
separately. When the extended shape is a partition, imposing the column condition
gives precisely its standard tableaux.
-/
namespace OMA.S_mo_186958_c2

noncomputable section

variable {n : ℕ}

abbrev Cell (w : Fin n → ℕ) := {x : Fin n × Fin (∑ i, w i) // x.2.val < w x.1}

def lastCell (w : Fin n → ℕ) (r : Fin n) (h : 0 < w r) : Cell w :=
  ⟨(r, ⟨w r - 1, lt_of_lt_of_le (Nat.sub_lt h Nat.one_pos)
    (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))⟩),
    Nat.sub_lt h Nat.one_pos⟩

abbrev Standard (w : Fin n → ℕ) :=
  {t : Cell w → Fin (∑ i, w i) // Function.Injective t ∧ StrictMono t}

abbrev Almost (w : Fin n → ℕ) (a : Cell w) :=
  {q : Fin ((∑ i, w i) + 1) × (Cell w → Fin ((∑ i, w i) + 1)) //
    Function.Injective q.2 ∧ StrictMono q.2 ∧ (∀ x, q.2 x ≠ q.1) ∧ q.2 a < q.1}

abbrev Extended (w : Fin n → ℕ) (a : Cell w) :=
  {q : Almost w a // ∀ x : Cell w, x.val.1 < a.val.1 →
    x.val.2.val = a.val.2.val + 1 → q.val.2 x < q.val.1}

open Classical in
theorem main : ∀ {n : ℕ} (w : Fin n → ℕ) (_hw : Antitone w) (hp : ∀ i, 0 < w i) (r : Fin n),
    let a := lastCell w r (hp r)
    Fintype.card (Almost w a) =
      ∑ t : Standard w, ((∑ i, w i) - (t.val a).val) ∧
    Fintype.card (Extended w a) ≤ Fintype.card (Almost w a) := by sorry

end
end OMA.S_mo_186958_c2
