import OMAReductions.R_oeis_a065712_c2_R2

/-!
# Proof of oeis-a065712-c2.R2.H3

Splitting a natural number `v` at `10^d` splits its base-10 digit count of `1` additively
into the counts for `v % 10^d` and `v / 10^d`.
-/

theorem OMA.solution : OMA.R_oeis_a065712_c2_R2.H3 := by
  intro v d
  induction d generalizing v with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hdiv : v / 10 ^ (d + 1) = (v / 10) / 10 ^ d := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    have hmod_mod : (v % 10 ^ (d + 1)) % 10 = v % 10 := by
      rw [pow_succ', Nat.mod_mul_right_mod]
    have hmod_div : (v % 10 ^ (d + 1)) / 10 = (v / 10) % 10 ^ d := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have hdv : Nat.digits 10 v = v % 10 :: Nat.digits 10 (v / 10) :=
      Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hv)
    rw [hdv, List.count_cons, ih (v / 10), hdiv]
    rcases eq_or_ne (v % 10 ^ (d + 1)) 0 with h0 | hne
    · have h0m : v % 10 = 0 := by rw [← hmod_mod, h0]
      have h0d : (v / 10) % 10 ^ d = 0 := by rw [← hmod_div, h0]
      simp [h0, h0m, h0d]
    · have hdm : Nat.digits 10 (v % 10 ^ (d + 1)) =
          (v % 10 ^ (d + 1)) % 10 :: Nat.digits 10 ((v % 10 ^ (d + 1)) / 10) :=
        Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hne)
      rw [hdm, hmod_mod, hmod_div, List.count_cons]
      omega
