-- corrects: mo-481445
import Mathlib

/-!
MathOverflow 481445, Maximally "unexpected" binary time series.
No compressor is specified. We give two choices with different computational status.

The finite dictionary model scores a continuation by how much of its suffix
can be copied from earlier in the string (overlap allowed). Prefer the most
recent source on ties. This gives the Ehrenfeucht–Mycielski rule starting
with zero. We ask for recurrence of every block, without asserting normality.

The ideal model uses continuous a priori complexity -log₂ M. We express
Martin-Löf randomness by the bounded capital criterion for all lower
semicomputable semimeasures, and state the sharp bound for M itself.
-/
namespace OMA.S_mo_481445_c2

abbrev Predictor := (n : ℕ) → (Fin n → Bool) → Bool

def play (p : Predictor) (n : ℕ) : Bool :=
  !(p n (fun i => play p i.val))
termination_by n

/-- A copy of k preceding bits followed by b, with b at position i. -/
def copies {n : ℕ} (x : Fin n → Bool) (b : Bool) (a : Fin n × Fin n) : Prop :=
  x a.1 = b ∧ a.2.val ≤ a.1.val ∧
    ∀ j : Fin a.2.val,
      x ⟨n - 1 - j.val, by omega⟩ = x ⟨a.1.val - 1 - j.val, by omega⟩

instance {n : ℕ} (x : Fin n → Bool) (b : Bool) (a : Fin n × Fin n) :
    Decidable (copies x b a) := by unfold copies; infer_instance

def copyScore {n : ℕ} (x : Fin n → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter (copies x b)).sup fun a => (a.2.val + 1) * n + a.1.val

def dictionary : Predictor := fun _ x => decide (copyScore x false ≤ copyScore x true)

def headWord (s : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin n => s i.val)

def semimeasure (M : List Bool → ℝ) : Prop :=
  M [] ≤ 1 ∧ (∀ w, 0 ≤ M w) ∧
  ∀ w, M (w ++ [false]) + M (w ++ [true]) ≤ M w

/-- Uniform computable increasing rational approximations from below. -/
def effective (M : List Bool → ℝ) : Prop :=
  ∃ q : List Bool × ℕ → ℕ × ℕ, Computable q ∧
    ∀ w, let r := fun t : ℕ => ((q (w, t)).1 : ℝ) / ((q (w, t)).2 + 1)
         Monotone r ∧ Filter.Tendsto r Filter.atTop (nhds (M w))

def universal (M : List Bool → ℝ) : Prop :=
  semimeasure M ∧ effective M ∧
  ∀ Q, semimeasure Q → effective Q → ∃ C : ℝ, 0 < C ∧ ∀ w, Q w ≤ C * M w

noncomputable def prior (M : List Bool → ℝ) : Predictor :=
  fun _ x => decide (M (List.ofFn x ++ [false]) ≤ M (List.ofFn x ++ [true]))

theorem main :
    (∀ k : ℕ, ∀ w : Fin k → Bool, ∀ N : ℕ, ∃ i ≥ N,
      ∀ j : Fin k, play dictionary (i + j.val) = w j) ∧
    (∀ M, universal M →
      (∀ n, M (headWord (play (prior M)) n) * 2 ^ n ≤ 1) ∧
      (∀ Q, semimeasure Q → effective Q → ∃ C : ℝ, ∀ n,
        Q (headWord (play (prior M)) n) * 2 ^ n ≤ C)) := by sorry

end OMA.S_mo_481445_c2
