import OMAStatements.S_oeis_a034108
import Mathlib

open OMA.S_oeis_a034108 PowerSeries

theorem D (k j : ℕ) (h : j ≤ 2 * k) : digit (k ^ 2 + j) = 2 ↔ 40 * k + 4 ≤ 100 * j ∧ 100 * j < 60 * k + 9 := by
  have f : Int.fract √(k ^ 2 + j : ℕ) = √(k ^ 2 + j : ℕ) - k := by
    rw [Int.fract_eq_iff]
    refine ⟨sub_nonneg.2 (Real.le_sqrt_of_sq_le (by simp)), sub_lt_iff_lt_add'.2 ((Real.sqrt_lt' (by positivity)).2 ?_), k, by simp⟩
    norm_cast
    lia
  rw [digit, f, Int.floor_eq_iff]
  have a : (2 : ℤ) ≤ 10 * (√(k ^ 2 + j : ℕ) - k) ↔ (k + 1 / 5 : ℝ) ≤ √(k ^ 2 + j : ℕ) := by constructor <;> intro <;> push_cast at * <;> linarith
  have b : 10 * (√(k ^ 2 + j : ℕ) - k) < (2 : ℤ) + 1 ↔ √(k ^ 2 + j : ℕ) < (k + 3 / 10 : ℝ) := by constructor <;> intro <;> push_cast at * <;> linarith
  rw [a, b, Real.le_sqrt' (by positivity), Real.sqrt_lt' (by positivity)]
  rify
  constructor <;> intro <;> constructor <;> linarith

def f : ℕ → ℕ
  | 0 => 5
  | i + 1 => (i + 4) ^ 2 + 2 * (i + 4) / 5 + 1

theorem R (m) : RunStart m ↔ ∃ i, f i = m := by
  constructor
  · intro ⟨p, q, r⟩
    obtain ⟨k, j, h, rfl⟩ : ∃ k j, j ≤ 2 * k ∧ m = k ^ 2 + j := ⟨m.sqrt, m - m.sqrt ^ 2, by grind [m.sqrt_le', m.lt_succ_sqrt'], by grind [m.sqrt_le']⟩
    rw [D k j h] at q
    obtain _ | j := j
    · grind
    · rw [← add_assoc, Nat.add_sub_cancel, ne_eq, D k j (by grind)] at r
      by_cases k = 2
      · exact ⟨0, by grind [f]⟩
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (by lia : 4 ≤ k)
        exact ⟨i + 1, by rw [f]; lia⟩
  · rintro ⟨_ | i, rfl⟩
    · exact ⟨by simp [f], (D 2 1 (by simp)).2 (by simp), fun h => by simpa using (D 2 0 (by simp)).1 h⟩
    · exact ⟨by simp [f], (D (i + 4) (2 * (i + 4) / 5 + 1) (by lia)).2 (by lia), fun h => by have := (D (i + 4) (2 * (i + 4) / 5) (by lia)).1 h; lia⟩

theorem A (n) : Nat.nth RunStart n = f n := by
  have h : StrictMono f := strictMono_nat_of_lt_succ fun i => by cases i <;> grind [f]
  have := Nat.nth_comp_of_strictMono (n := n) (p := RunStart) h (fun k h => (R k).1 h) fun g => absurd g (Set.infinite_of_injective_forall_mem h.injective fun i => (R _).2 ⟨i, rfl⟩)
  simpa [R] using this.symm

theorem OMA.solution : type_of% @OMA.S_oeis_a034108.main := by
  have A n : a (n + 1) = f n := A n
  have b n : (f (n + 8) : ℤ) = 2 * f (n + 7) - f (n + 6) + f (n + 3) - 2 * f (n + 2) + f (n + 1) := by grind [f]
  constructor
  · intro n h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp only [← A] at b
    exact b n
  · have b n := congrArg (Int.cast (R := ℚ)) (b n)
    push_cast at b
    have v : f 0 = 5 ∧ f 1 = 18 ∧ f 2 = 28 ∧ f 3 = 39 ∧ f 4 = 52 ∧ f 5 = 68 ∧ f 6 = 85 ∧ f 7 = 105 := by decide
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [A, v, pow_succ, coeff_X, mul_add, mul_sub, ← mul_assoc, -eq_ratCast, ← map_ofNat C] <;> grind
