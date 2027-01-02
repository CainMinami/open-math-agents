import OMAReductions.R_oeis_a065712_c2_R1
import Mathlib

/-!
Digit 1 is the intersection of odd parity with residue 1 modulo 5.
The two centered tests and their product give three separate one-sided
estimates. Each allows a negative bias as large as a quarter of the
decimal length. The resulting bound on the exponent is linear in the
specified digit count, apart from an initial segment.

Source https://oeis.org/A065712. Corrected statement by @luciusacarr,
parent #427189 by @adavidzh. Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a065712_c2_R1_H1_R1
open OMA.S_oeis_a065712_c2

/-- Parity bias. -/
def H1 : Prop := ∃ N : ℕ, ∀ n ≥ N,
  let L := Nat.digits 10 (2^n)
  let u := fun d : ℕ => if d%2 = 1 then (1 : ℤ) else -1
  0 ≤ (L.length : ℤ) + 4*(L.map u).sum

/-- Bias of the class containing 1 and 6. -/
def H2 : Prop := ∃ N : ℕ, ∀ n ≥ N,
  let L := Nat.digits 10 (2^n)
  let v := fun d : ℕ => if d%5 = 1 then (4 : ℤ) else -1
  0 ≤ (L.length : ℤ) + 4*(L.map v).sum

/-- Mixed term with both tests centered on the ten-digit alphabet. -/
def H3 : Prop := ∃ N : ℕ, ∀ n ≥ N,
  let L := Nat.digits 10 (2^n)
  let u := fun d : ℕ => if d%2 = 1 then (1 : ℤ) else -1
  let v := fun d : ℕ => if d%5 = 1 then (4 : ℤ) else -1
  0 ≤ (L.length : ℤ) + 4*(L.map fun d => u d * v d).sum

lemma digit_identity (L : List ℕ) (digits : ∀ d ∈ L, d < 10) :
  let u := fun d : ℕ => if d%2 = 1 then (1 : ℤ) else -1
  let v := fun d : ℕ => if d%5 = 1 then (4 : ℤ) else -1
  10*(L.count 1 : ℤ) = L.length + (L.map u).sum + (L.map v).sum +
      (L.map fun d => u d * v d).sum := by
  intro u v
  induction L with
  | nil => simp
  | cons d t ih =>
    have hd := digits d (by simp)
    have ht := ih (fun z hz => digits z (List.mem_cons_of_mem _ hz))
    have step : 10*(if d = 1 then (1 : ℤ) else 0) = 1 + u d + v d + u d * v d := by
      unfold u v
      interval_cases d <;> decide
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.count_cons,
      beq_iff_eq, Nat.cast_add, Nat.cast_one]
    have bit : ((if d = 1 then 1 else 0 : ℕ) : ℤ) =
        (if d = 1 then 1 else 0) := by split <;> rfl
    rw [bit]
    omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a065712_c2_R1.H1 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩ ⟨C, hc⟩ x _
  refine (Set.finite_Iic (A+B+C+160*x)).subset ?_
  intro n hn
  change n ≤ A+B+C+160*x
  by_cases small : n < A+B+C
  · omega
  let L := Nat.digits 10 (2^n)
  let u := fun d : ℕ => if d%2 = 1 then (1 : ℤ) else -1
  let v := fun d : ℕ => if d%5 = 1 then (4 : ℤ) else -1
  change L.count 1 = x at hn
  have s : 0 ≤ (L.length : ℤ) + 4*(L.map u).sum := ha n (by omega)
  have t : 0 ≤ (L.length : ℤ) + 4*(L.map v).sum := hb n (by omega)
  have r : 0 ≤ (L.length : ℤ) + 4*(L.map fun d => u d * v d).sum := hc n (by omega)
  have idn : 10*(L.count 1 : ℤ) = L.length + (L.map u).sum + (L.map v).sum +
      (L.map fun d => u d * v d).sum :=
    digit_identity L (fun _ hd => Nat.digits_lt_base (by decide : 1 < 10) hd)
  have upper : 2^n < 10^L.length := Nat.lt_base_pow_length_digits (by decide)
  have power := upper.trans_le (Nat.pow_le_pow_left (by decide : 10 ≤ 2^4) L.length)
  rw [← pow_mul] at power
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp power
  omega

end OMA.R_oeis_a065712_c2_R1_H1_R1
