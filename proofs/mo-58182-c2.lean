import OMAStatements.S_mo_58182_c2
import Mathlib

namespace W9_58182
open Complex Finset

theorem range_zmod (q : ℕ) [NeZero q] (g : ZMod q → ℂ) :
    ∑ r ∈ range q, g (r : ZMod q) = ∑ x : ZMod q, g x := by
  refine Finset.sum_nbij' (fun r => (r : ZMod q)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro r _; simp
  · intro x _; simp [ZMod.val_lt]
  · intro r hr; simp only [Finset.mem_range] at hr; exact ZMod.val_cast_of_lt hr
  · intro x _; simp
  · intro r _; rfl

theorem block (q : ℕ) [NeZero q] (h : ZMod q → ℂ) (M : ℕ) :
    ∑ n ∈ Ico M (M + q), h (n : ZMod q) = ∑ x : ZMod q, h x := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have := range_zmod q (fun y => h ((M : ZMod q) + y))
  simp only [Nat.cast_add]
  rw [this]
  exact Fintype.sum_equiv (Equiv.addLeft (M : ZMod q)) _ _ (fun _ => rfl)

theorem periodic (q : ℕ) [NeZero q] (h : ZMod q → ℂ) (N k : ℕ) :
    ∑ n ∈ Ico N (N + k * q), h (n : ZMod q) = k * ∑ x : ZMod q, h x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Finset.sum_Ico_consecutive _ (Nat.le_add_right N (k * q))
      (by nlinarith : N + k * q ≤ N + (k + 1) * q), ih]
    have : N + (k + 1) * q = (N + k * q) + q := by ring
    rw [this, block]
    push_cast; ring

theorem exp_eq (q : ℕ) [NeZero q] (j : ℤ) :
    exp (2 * Real.pi * I * (j : ℂ) / q) = ZMod.stdAddChar (j : ZMod q) := by
  rw [ZMod.stdAddChar_coe]

theorem part1 (P : Polynomial ℤ) (q N k : ℕ) (hq : 0 < q) :
    ∑ n ∈ Finset.Ico N (N + k * q),
          exp (2 * Real.pi * I * ((P.eval (n : ℤ) : ℤ) : ℂ) / q) =
        k * ∑ r ∈ Finset.range q, exp (2 * Real.pi * I * ((P.eval (r : ℤ) : ℤ) : ℂ) / q) := by
  have : NeZero q := ⟨hq.ne'⟩
  let h : ZMod q → ℂ := fun x => ZMod.stdAddChar ((P.map (Int.castRingHom (ZMod q))).eval x)
  have hf : ∀ n : ℕ, exp (2 * Real.pi * I * ((P.eval (n : ℤ) : ℤ) : ℂ) / q) = h (n : ZMod q) := by
    intro n
    rw [exp_eq]
    simp only [h, Polynomial.eval_map, Polynomial.eval₂_at_natCast]
    rfl
  simp only [hf]
  rw [periodic q h N k, range_zmod q h]

theorem gauss_zmod (q : ℕ) [NeZero q] (c : ZMod q) (u : ZMod q) (hu : u * (2 * c) = 1) :
    (∑ x : ZMod q, ZMod.stdAddChar (c * x ^ 2)) *
      (starRingEnd ℂ) (∑ x : ZMod q, ZMod.stdAddChar (c * x ^ 2)) = q := by
  set ψ := (ZMod.stdAddChar : AddChar (ZMod q) ℂ)
  rw [map_sum]
  simp_rw [← AddChar.map_neg_eq_conj]
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  have step : ∀ y : ZMod q, ∑ x : ZMod q, ψ (c * x ^ 2) * ψ (-(c * y ^ 2)) =
      ∑ t : ZMod q, ψ (c * t ^ 2) * ψ (y * (2 * c * t)) := by
    intro y
    rw [(Fintype.sum_equiv (Equiv.addLeft y) (fun t => ψ (c * (y + t) ^ 2) * ψ (-(c * y ^ 2)))
      (fun x => ψ (c * x ^ 2) * ψ (-(c * y ^ 2))) (fun t => rfl)).symm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1; ring
  simp_rw [step]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have inner : ∀ t : ZMod q, ∑ y : ZMod q, ψ (y * (2 * c * t)) = if t = 0 then (q : ℂ) else 0 := by
    intro t
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
    have : (2 * c * t = 0) ↔ t = 0 := by
      constructor
      · intro h0
        have := congrArg (u * ·) h0
        simp only [mul_zero] at this
        rw [← mul_assoc, hu, one_mul] at this
        exact this
      · intro h0; simp [h0]
    simp only [this, ZMod.card]
    split_ifs <;> simp
  simp_rw [inner]
  simp

theorem part2 (a : ℤ) (q : ℕ) (hq : Odd q) (hg : Int.gcd a q = 1) :
    ‖∑ r ∈ Finset.range q, exp (2 * Real.pi * I * ((a * (r : ℤ) ^ 2 : ℤ) : ℂ) / q)‖ ^ 2 = q := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have : NeZero q := ⟨hq0⟩
  have hsum : ∑ r ∈ Finset.range q, exp (2 * Real.pi * I * ((a * (r : ℤ) ^ 2 : ℤ) : ℂ) / q) =
      ∑ x : ZMod q, ZMod.stdAddChar ((a : ZMod q) * x ^ 2) := by
    rw [← range_zmod q (fun x => ZMod.stdAddChar ((a : ZMod q) * x ^ 2))]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [exp_eq]; push_cast; rfl
  have hco : IsCoprime (2 * a) (q : ℤ) := by
    have h1 : IsCoprime a (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hg
    have h2 : IsCoprime (2 : ℤ) (q : ℤ) := by
      obtain ⟨m, hm⟩ := hq
      exact ⟨-(m : ℤ), 1, by rw [hm]; push_cast; ring⟩
    exact h2.mul_left h1
  obtain ⟨u, v, huv⟩ := hco
  have hu : (u : ZMod q) * (2 * (a : ZMod q)) = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod q) huv
    push_cast at this
    simpa using this
  rw [hsum]
  have := gauss_zmod q (a : ZMod q) (u : ZMod q) hu
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at this
  exact_mod_cast this

end W9_58182

theorem OMA.solution : type_of% @OMA.S_mo_58182_c2.main :=
  ⟨W9_58182.part1, W9_58182.part2⟩
