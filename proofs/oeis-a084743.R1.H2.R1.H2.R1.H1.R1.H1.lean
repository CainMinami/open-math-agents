import OMAReductions.R_oeis_a084743_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Step H1: `7^34 + 34` and `14^17 + 17` are prime

Both are settled by Lucas (Pratt) certificates. Modular powers are computed by
binary exponentiation, which the kernel evaluates with `decide`; the small prime
factors of `N - 1` are checked by `norm_num`.

* `7^34 + 34 - 1 = 2 * 29 * 433 * 547 * 11261 * 349826887262086139`, witness `2`;
  `349826887262086139 - 1 = 2 * 103 * 7703 * 18839 * 11702219`, witness `2`.
* `14^17 + 17 - 1 = 2^4 * 3^2 * 5 * 59 * 346361 * 2072350039`, witness `14`;
  `2072350039 - 1 = 2 * 3 * 11 * 47 * 668069`, witness `3`.
-/

namespace OMA.P_oeis_a084743_R1_H2_R1_H2_R1_H1_R1_H1

def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

theorem mem_factors {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hf : ∀ d ∈ fs, Nat.Prime d) (h : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

theorem lucas_cert (N a : ℕ) (fs : List ℕ) (hN : 1 < N)
    (hprod : fs.prod = N - 1) (hf : ∀ d ∈ fs, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : fs.all (fun q => decide (modPower a ((N - 1) / q) N ≠ 1)) = true) :
    N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_factors hq fs hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    have hne := of_decide_eq_true ((List.all_eq_true.mp hrest) q hmem)
    exact hne (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt hN] using hcong)

theorem p11702219 : Nat.Prime 11702219 := by norm_num

set_option maxRecDepth 100000 in
theorem p349826887262086139 : Nat.Prime 349826887262086139 := by
  apply lucas_cert 349826887262086139 2 [2, 103, 7703, 18839, 11702219]
    (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p11702219 | norm_num
  · decide
  · decide

set_option maxRecDepth 100000 in
theorem p1 : Nat.Prime (7 ^ 34 + 34) := by
  apply lucas_cert (7 ^ 34 + 34) 2 [2, 29, 433, 547, 11261, 349826887262086139]
    (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p349826887262086139 | norm_num
  · decide
  · decide

set_option maxRecDepth 100000 in
theorem p2072350039 : Nat.Prime 2072350039 := by
  apply lucas_cert 2072350039 3 [2, 3, 11, 47, 668069] (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · decide

set_option maxRecDepth 100000 in
theorem p2 : Nat.Prime (14 ^ 17 + 17) := by
  apply lucas_cert (14 ^ 17 + 17) 14 [2, 2, 2, 2, 3, 3, 5, 59, 346361, 2072350039]
    (by norm_num) (by norm_num)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p2072350039 | norm_num
  · decide
  · decide

end OMA.P_oeis_a084743_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a084743_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a084743_R1_H2_R1_H2_R1_H1_R1.H1
  exact ⟨OMA.P_oeis_a084743_R1_H2_R1_H2_R1_H1_R1_H1.p1, OMA.P_oeis_a084743_R1_H2_R1_H2_R1_H1_R1_H1.p2⟩
