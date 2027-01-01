import OMAStatements.S_oeis_a173643_c2

-- Credit: @Cameron-Lyons
-- Source: Ralf Stephan, OEIS A173643 and A172233
-- https://oeis.org/A173643
-- https://oeis.org/A172233

/- Factor the smallest power of two out of the three terms. The remaining
factor is odd. After cancelling powers of two, the divisibility condition
leaves exactly two cases modulo 9. The second case needs k = 0 when b = 1,
as allowed in the corrected statement. -/

private theorem odd_part_unique {u v : ℤ} (hu : Odd u) (hv : Odd v)
    (i j : ℕ) (h : (2 : ℤ)^i * u = 2^j * v) : u = v := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using h
    | succ j =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
      obtain ⟨a, ha⟩ := hu
      omega
  | succ i ih =>
    cases j with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
      obtain ⟨a, ha⟩ := hv
      omega
    | succ j =>
      rw [pow_succ', pow_succ' _ j, mul_assoc, mul_assoc] at h
      exact ih j (by omega)

private theorem residues (b d : ℕ) (h : (2 : ZMod 9)^b * (2^d - 1) = 3) :
    (b % 2 = 0 ∧ d % 6 = 2) ∨ (b % 2 = 1 ∧ d % 6 = 4) := by
  have reduce (n : ℕ) : (2 : ZMod 9)^n = 2^(n % 6) := by
    calc
      _ = (2 : ZMod 9)^(n % 6 + 6 * (n / 6)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, show (2 : ZMod 9)^6 = 1 by decide, one_pow, mul_one]
  have table : ∀ i j : Fin 6, (2 : ZMod 9)^i.val * (2^j.val - 1) = 3 →
      (i.val % 2 = 0 ∧ j.val = 2) ∨ (i.val % 2 = 1 ∧ j.val = 4) := by decide
  rw [reduce b, reduce d] at h
  have ht := table ⟨b % 6, by omega⟩ ⟨d % 6, by omega⟩ h
  dsimp only at ht
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a173643_c2.main := by
  rintro x e o ⟨_, a, l, c, hla, hcl, hx⟩ h9 hq ho
  let b := l - c
  let d := a - l
  have hb : 0 < b := by omega
  have ha : a = c + b + d := by omega
  have hl : l = c + b := by omega
  have hdiv : (x : ℤ) = 9 * (2^e * (o : ℤ)) := by
    exact_mod_cast (show x = 9 * (2^e * o) by rw [← hq, Nat.mul_div_cancel' h9])
  have hu : Odd ((2 : ℤ)^b * (2^d - 1) - 3) := by
    refine ⟨2^(b-1) * (2^d - 1) - 2, ?_⟩
    rw [show (2 : ℤ)^b = 2 * 2^(b-1) by rw [← pow_succ', Nat.sub_add_cancel hb]]
    ring
  have hv : Odd (9 * (o : ℤ)) := by
    exact_mod_cast (show Odd (9 * o) from (by decide : Odd (9 : ℕ)).mul ho)
  have h : (2 : ℤ)^b * (2^d - 1) = 9 * (o : ℤ) + 3 := by
    apply sub_eq_iff_eq_add.mp
    apply odd_part_unique hu hv c e
    rw [ha, hl, pow_add, pow_add] at hx
    linear_combination hdiv - hx
  have hz : (2 : ZMod 9)^b * (2^d - 1) = 3 := by
    have hm := congrArg (Int.castRingHom (ZMod 9)) h
    simpa [show (9 : ZMod 9) = 0 by decide] using hm
  have hr : (2 : ℚ)^b * (2^d - 1) = 9 * (o : ℚ) + 3 := by exact_mod_cast h
  rcases residues b d hz with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine ⟨b / 2, 2 * (d / 6) + 1, by omega, ?_⟩
    rw [show b = 2 * (b / 2) by omega, show d = 6 * (d / 6) + 2 by omega] at hr
    norm_num [pow_add, pow_mul] at hr ⊢
    linarith
  · refine ⟨b / 2, 2 * (d / 6) + 2, by omega, ?_⟩
    rw [show b = 2 * (b / 2) + 1 by omega, show d = 6 * (d / 6) + 4 by omega] at hr
    norm_num [pow_add, pow_mul] at hr ⊢
    linarith
