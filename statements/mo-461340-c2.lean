-- corrects: mo-461340
import Mathlib

namespace OMA.S_mo_461340_c2
open Finset

abbrev Row (n : ℕ) := Fin n → Bool
abbrev Grid (n h : ℕ) := Fin h → Row n
abbrev Cell (n h : ℕ) := Fin h × Fin n

def edge {n h : ℕ} (g : Grid n h) (a b : Cell n h) : Prop :=
  g a.1 a.2 = true ∧ g b.1 b.2 = true ∧ a ≠ b ∧
    Nat.dist a.1.val b.1.val ≤ 1 ∧ Nat.dist a.2.val b.2.val ≤ 1

def crosses {n h : ℕ} (g : Grid n h) : Prop :=
  ∃ a b : Cell n h, a.1.val = 0 ∧ b.1.val + 1 = h ∧
    g a.1 a.2 = true ∧ g b.1 b.2 = true ∧ Relation.ReflTransGen (edge g) a b

def weight {n : ℕ} (r : Row n) : ℕ := #{i | r i = true}

noncomputable def total (n k : ℕ) : ℕ := by
  classical
  exact #{g : Grid n n | (∑ i, weight (g i)) = k ∧ crosses g}

/-!
Sweep from the bottom upwards. A Boolean label must be constant along
black edges and false on black cells of the bottom row. Keep all possible
restrictions of such labellings to the current frontier. White labels are
irrelevant. Membership of the row itself witnesses separation from the bottom.
The table groups equal states after every row, retaining their multiplicities.
-/

def compatible {n : ℕ} (r x s y : Row n) : Prop :=
  ∀ i j, r i = true → s j = true → Nat.dist i.val j.val ≤ 1 → x i = y j

instance {n : ℕ} (r x s y : Row n) : Decidable (compatible r x s y) := by
  unfold compatible
  infer_instance

abbrev State (n : ℕ) := ℕ × Row n × Finset (Row n)
abbrev Table (n : ℕ) := Finset (State n × ℕ)

def initial (n : ℕ) : State n := (0, fun _ => false, {fun _ => false})

def step {n : ℕ} (h : ℕ) (r : Row n) (q : State n) : State n :=
  (weight r + q.1, r, univ.filter fun x =>
    compatible r x r x ∧ (h = 0 → ∀ i, r i = true → x i = false) ∧
      ∃ y ∈ q.2.2, compatible r x q.2.1 y)

def advance {n : ℕ} (h : ℕ) (t : Table n) : Table n :=
  let pairs := (univ : Finset (Row n)) ×ˢ t
  let key := fun p : Row n × (State n × ℕ) => step h p.1 p.2.1
  (pairs.image key).image fun q => (q, ∑ p ∈ pairs with key p = q, p.2.2)

def sweep (n : ℕ) : ℕ → Table n
  | 0 => {(initial n, 1)}
  | h + 1 => advance h (sweep n h)

def answer (n k : ℕ) : ℕ :=
  ∑ p ∈ sweep n n, p.2 * (if p.1.1 = k ∧ p.1.2.1 ∉ p.1.2.2 then 1 else 0)

theorem main : ∀ n k : ℕ, total n k = answer n k := by
  sorry

end OMA.S_mo_461340_c2
