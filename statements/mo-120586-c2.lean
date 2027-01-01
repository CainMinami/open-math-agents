-- corrects: mo-120586
import Mathlib

/-!
Large numbers in small systems (MathOverflow 120586).
We measure the calculating system by the description complexity of its fixed
executable code and also bound its literal binary size. The query is external input. Time and work tape are unrestricted.
The result is uniform in the description machine, in particular for any optimal
plain Kolmogorov machine. Programs are binary strings in length-lexicographic
order starting at zero, so exactly 2^(b+1)-1 programs have length at most b.
Decimal places start at 1. A query (s,l) skips s fractional places and reads l.
Mode 0 returns the block and sum. Mode 1 returns just the sum.
Taking (0,10^(10^100)) asks for the prefix and its sum, and (10^(10^90),10^9)
asks for the block in the edit. No physical feasibility claim is intended.
-/

namespace OMA.S_mo_120586_c2

open Nat.Partrec

structure Decoder where
  run : ℕ →. ℕ
  effective : Partrec run
  complete : ∀ n, ∃ b p : ℕ, p < 2^(b+1) - 1 ∧ n ∈ run p

noncomputable def K (U : Decoder) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (U.complete n)

noncomputable def digit (i : ℕ) : ℕ := ⌊(10 : ℝ)^i * Real.pi⌋₊ % 10

noncomputable def digits (s l : ℕ) : List ℕ :=
  (List.range l).map (fun i => digit (s+i+1))

def query (s l mode : ℕ) := Nat.pair (Nat.pair s l) mode

noncomputable def budget (U : Decoder) (c : Code) : ℕ :=
  max (K U (Encodable.encode c)) (Nat.size (Encodable.encode c))

def answers (c : Code) (s l : ℕ) : Prop :=
  Encodable.encode (digits s l, (digits s l).sum) ∈ c.eval (query s l 0) ∧
  (digits s l).sum ∈ c.eval (query s l 1)

theorem main :
    ∃ c : Code, (∀ s l, answers c s l) ∧
      ∀ (U : Decoder) (gap : ℕ), ∃ n : ℕ, 0 < n ∧
        budget U c + gap < K U n ∧
        (∀ p : ℕ, p < 2^(budget U c + gap + 1) - 1 → n ∉ U.run p) ∧
        Encodable.encode ([digit n], digit n) ∈ c.eval (query (n-1) 1 0) ∧
        ∀ l, answers c n l := by sorry

end OMA.S_mo_120586_c2
