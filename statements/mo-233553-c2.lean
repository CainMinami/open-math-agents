-- corrects: mo-233553
import Mathlib

/-!
MathOverflow 233553, Amin235. A catalogue can be incomplete. We compare
parameter values, allowing ties between different codes. BKLC uses zero
for a missing entry. BLLC and BDLC are graphs of the optimal values.
The examples use inclusive distance, whereas the quoted strict BDLC
at d is the inclusive query at d+1. Only positive dimensions are queried.
-/
namespace OMA.S_mo_233553_c2

abbrev Code (n : ℕ) := Submodule (ZMod 2) (Fin n → ZMod 2)
abbrev Catalogue := (n : ℕ) → Code n → Prop

def feasible (T : Catalogue) (n k d : ℕ) : Prop :=
  ∃ C : Code n, T n C ∧ Module.finrank (ZMod 2) C = k ∧
    ∀ x ∈ C, x ≠ 0 → d ≤ (Finset.univ.filter (fun i => x i ≠ 0)).card

noncomputable def BKLC (T : Catalogue) (n k : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (feasible T n k) n

def BLLC (T : Catalogue) (k d n : ℕ) : Prop :=
  feasible T n k d ∧ ∀ m, feasible T m k d → n ≤ m

def BDLC (T : Catalogue) (n d k : ℕ) : Prop :=
  feasible T n k d ∧ ∀ j, feasible T n j d → j ≤ k

/-- Closure of attainable parameters under zero extension and subcodes. -/
def ClosedTable (T : Catalogue) : Prop :=
  ∀ n k d m j, n ≤ m → 0 < j → j ≤ k → feasible T n k d → feasible T m j d

theorem main :
    ∀ (T : Catalogue) (n k d : ℕ), 0 < k → k ≤ n → 0 < d → d ≤ n →
    BKLC T n k = d →
    ¬ BDLC T n (d+1) k ∧
    (BLLC T k d n ↔ ∀ m < n, BKLC T m k < d) ∧
    (BDLC T n d k ↔ ∀ j > k, BKLC T n j < d) ∧
    (ClosedTable T →
      (BLLC T k d n ∧ BDLC T n d k ↔
        BKLC T (n-1) k < d ∧ BKLC T n (k+1) < d)) := by
  sorry

end OMA.S_mo_233553_c2
