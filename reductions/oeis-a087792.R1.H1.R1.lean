import OMAReductions.R_oeis_a087792_R1
import Mathlib

/-!
Replace the rational orbit by its integer ceilings. The count up to
a square differs from the corresponding residue count by at most one.
Monotonicity then fills each gap between successive squares.
-/

namespace OMA.R_oeis_a087792_R1_H1_R1

open OMA.S_oeis_a087792

def H1 : Prop := ∀ k : ℕ, P (k+1) ↔
    (fun a : ℕ => (4*a+2)/3)^[k] 1 % 3 = 0

def H2 : Prop :=
  ∀ (f : ℕ → ℕ), Monotone f → ∀ C : ℝ, 0 ≤ C →
    (∀ t : ℕ, |3 * (f (t^2) : ℝ) - (t:ℝ)^2| ≤ C * t) →
    ∀ N : ℕ, |3 * (f N : ℝ) - N| ≤ (2*C+3) * Real.sqrt N

/-- A purely integer estimate at square times. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ t : ℕ,
    let c := Nat.count (fun k => (fun a : ℕ => (4*a+2)/3)^[k] 1 % 3 = 0) (t^2)
    t^2 ≤ 3*c + B*t ∧ 3*c ≤ t^2 + B*t

theorem main : H1 → H2 → H3 → OMA.R_oeis_a087792_R1.H1 := by
  intro orbit interpolate estimate
  obtain ⟨B, hB⟩ := estimate
  refine ⟨2*((B:ℝ)+3)+3, interpolate (Nat.count P) (Nat.count_monotone P)
    (B+3) (by positivity) ?_⟩
  intro t
  by_cases ht : t = 0
  · simp [ht]
  let Q := fun k : ℕ => (fun a : ℕ => (4*a+2)/3)^[k] 1 % 3 = 0
  have he : Nat.count P (t^2+1) = 1 + Nat.count Q (t^2) := by
    rw [Nat.add_comm, Nat.count_add]
    have h0 : Nat.count P 1 = 1 := by
      rw [Nat.count_succ, if_pos (show P 0 by simp [P])]
      simp
    have heq : (fun k => P (1 + k)) = Q := by
      funext k
      rw [Nat.add_comm]
      exact propext (orbit k)
    simp only [h0, heq]
  rw [Nat.count_succ] at he
  have hb : t^2 ≤ 3 * Nat.count Q (t^2) + B*t ∧
      3 * Nat.count Q (t^2) ≤ t^2 + B*t := hB t
  have lo : t^2 ≤ 3 * Nat.count P (t^2) + (B+3)*t := by
    rw [add_mul]
    split at he <;> omega
  have hi : 3 * Nat.count P (t^2) ≤ t^2 + (B+3)*t := by
    rw [add_mul]
    split at he <;> omega
  have hlo : (t:ℝ)^2 ≤ 3 * (Nat.count P (t^2) : ℝ) + (B+3 : ℝ)*t := by exact_mod_cast lo
  have hhi : 3 * (Nat.count P (t^2) : ℝ) ≤ (t:ℝ)^2 + (B+3 : ℝ)*t := by exact_mod_cast hi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end OMA.R_oeis_a087792_R1_H1_R1
