import OMAStatements.S_mo_435190_c2
import Mathlib

namespace W4hConcat
open OMA.S_mo_435190_c2

private lemma foldl_mod (l : List ℕ) : ∀ a : ℕ,
    (l.foldl (fun a k => 10 ^ (Nat.digits 10 k).length * a + k) a) % 9 = (a + l.sum) % 9 := by
  induction l with
  | nil => intro a; simp
  | cons k l ih =>
    intro a
    rw [List.foldl_cons, ih, List.sum_cons]
    have h : (10 ^ (Nat.digits 10 k).length) % 9 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have h2 : (10 ^ (Nat.digits 10 k).length * a) % 9 = a % 9 := by
      rw [Nat.mul_mod, h]; simp
    omega

private lemma sum_range' (n : ℕ) : 2 * (List.range' 1 n).sum = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_1_concat, List.sum_append, mul_add, ih]
    simp; ring

/-- a prime dividing a perfect power divides it twice -/
private lemma sq_dvd {p m : ℕ} (hp : p.Prime) (h : PerfectPower m) (hd : p ∣ m) : p ^ 2 ∣ m := by
  obtain ⟨b, j, hj, rfl⟩ := h
  exact (pow_dvd_pow p hj).trans (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) j)

private lemma T_res : ∀ k ∈ T, 10 ≤ k →
    k < 100 ∧ ((k % 2 = 0 ∧ k % 4 ≠ 0) ∨ (k % 5 = 0 ∧ k % 25 ≠ 0)) := by decide +kernel

private lemma T_cube : ∀ r < 100, r ∈ T ↔ ∀ c < 100, c ^ 3 % 100 ≠ r := by decide +kernel

end W4hConcat

open W4hConcat OMA.S_mo_435190_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_435190_c2.main := by
  refine ⟨?_, ?_, ⟨[15, 6, 2, 5], by decide, by decide, by norm_num [concat]⟩, ?_⟩
  · intro n l hn hl hp
    have h1 : concat l % 9 = (List.range' 1 n).sum % 9 := by
      rw [concat, foldl_mod, hl.sum_eq, zero_add]
    have h2 := sum_range' n
    have h3 : (n * (n + 1)) % 9 = ((n % 9) * (n % 9 + 1)) % 9 := by
      simp [Nat.mul_mod, Nat.add_mod]
    have h4 : concat l % 9 = 3 ∨ concat l % 9 = 6 := by
      rcases hn with h | h | h | h <;> rw [h] at h3 <;> norm_num at h3 <;> omega
    have h5 := sq_dvd Nat.prime_three hp (by omega)
    omega
  · intro r hr
    rw [T_cube r hr]
    constructor
    · intro h b hb
      exact h (b % 100) (Nat.mod_lt _ (by norm_num)) (by rw [← Nat.pow_mod, hb])
    · intro h c _
      exact h c
  · intro l k hk h10 hp
    obtain ⟨hlt, hres⟩ := T_res k hk h10
    have hlen : (Nat.digits 10 k).length = 2 := by
      rw [Nat.length_digits 10 k (by norm_num) (by omega)]
      have : Nat.log 10 k = 1 := by
        rw [Nat.log_eq_iff (by norm_num)]; omega
      omega
    have hc : concat (l ++ [k]) = 100 * concat l + k := by
      simp [concat, List.foldl_append, hlen]
    rcases hres with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := sq_dvd Nat.prime_two hp (by omega)
      omega
    · have := sq_dvd Nat.prime_five hp (by omega)
      omega
