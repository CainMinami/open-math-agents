import OMAStatements.S_oeis_a189733

-- Problem: A189733: Denominator of B(0,n) where B(n,n)=0, B(n-1,n) = (-1)^(n+1)/n, and B(m,n) = B(m+1,n-1) + B(m,n-1), n >= 0, m >= 0, is an array of fractions.
-- Upstream: formal-conjectures statements/oeis-a189733.lean:0 (declaration OMA.S_oeis_a189733.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)

namespace A189733
open OMA.S_oeis_a189733

-- The correction term cancels the extra U (d+1) m that the factor
-- d+2m+1 would otherwise introduce into the array recurrence.
def V (d m : ℕ) : ℚ :=
  (d + 2 * (m : ℚ) + 1) * U d m + m * U (d+1) (m-1)

lemma step (d m : ℕ) : V (d+2) m = V (d+1) m + V d (m+1) := by
  cases m <;> simp only [V, Nat.add_sub_cancel, Nat.cast_zero, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one, U] <;> ring

-- Away from column zero, adjacent columns differ by a sign.
lemma alt (d m : ℕ) : V d (m+2) = -V d (m+1) := by
  induction d using Nat.twoStepInduction generalizing m with
  | zero =>
    simp [V, U, pow_add]
    field_simp
    ring
  | one =>
    simp [V, U, pow_add]
    field_simp
    ring
  | more d a b =>
    rw [step, step, b m, a (m+1)]
    ring

lemma flip (d : ℕ) : V (d+3) 1 = -V d 1 := by
  rw [show d+3=d+1+2 by rfl, step, show d+1+1=d+2 by rfl, step,
    show (1:ℕ)+1=0+2 by rfl, alt, alt]
  ring

lemma period (d : ℕ) : V (d+6) 0 = V d 0 := by
  cases d with
  | zero => norm_num [V,U]
  | succ d =>
    have h (k : ℕ) : V (k+2) 0 = V (k+1) 0 + V k 1 := step k 0
    have a := h d
    have b := h (d+1)
    have c := h (d+2)
    have e := h (d+3)
    have f := h (d+4)
    have g := h (d+5)
    have i := flip d
    have j := flip (d+1)
    have k := flip (d+2)
    grind

lemma value (n r : ℕ) : (((r + 6*n : ℕ) : ℚ) + 1) * U (r+6*n) 0 = V r 0 := by
  have h : V (r+6*n) 0 = V r 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [show r+6*(n+1)=r+6*n+6 by ring,period,ih]
  simpa [V] using h

end A189733

open OMA.S_oeis_a189733 A189733 in
theorem OMA.solution : type_of% @OMA.S_oeis_a189733.main := by
  have hden (x : ℚ) (b : ℕ) (hb : 0 < b) (h : (b:ℚ)*x=1 ∨ (b:ℚ)*x= -1) :
      x.den = b := by
    have hinv := Rat.inv_natCast_den b
    rw [if_neg (show b ≠ 0 by omega)] at hinv
    rcases h with h|h
    · rwa [eq_inv_of_mul_eq_one_right h]
    · have e : (b:ℚ)*(-x) = 1 := by linarith
      rw [← Rat.den_neg_eq_den x, eq_inv_of_mul_eq_one_right e, hinv]
  have z (d : ℕ) (h : ((d : ℚ)+1)*U d 0 = 0) : a d = 1 := by
    rw [a, (mul_eq_zero.mp h).resolve_left (by positivity), Rat.den_zero]
  have hA : ∀ n : ℕ, a (6 * n) = 1 ∧ a (1 + 6 * n) = 1 + 3 * n ∧ a (2 + 6 * n) = 1 + 2 * n ∧
      a (3 + 6 * n) = 2 + 3 * n ∧ a (4 + 6 * n) = 1 ∧ a (5 + 6 * n) = 6 + 6 * n := by
    intro n
    have u0 := value n 0
    have u1 := value n 1
    have u2 := value n 2
    have u3 := value n 3
    have u4 := value n 4
    have u5 := value n 5
    norm_num [V,U,-mul_eq_zero] at u0 u1 u2 u3 u4 u5
    refine ⟨z _ (by push_cast; exact u0), ?_, ?_, ?_, z _ (by push_cast; exact u4), ?_⟩
    all_goals
      apply hden _ _ (by omega)
      push_cast
      first | left; linarith | right; linarith
  refine ⟨hA, ?_⟩
  -- the recurrence
  intro n hn
  obtain ⟨p, r, hr, rfl⟩ : ∃ p r, r < 6 ∧ n = r + 6 * (p + 2) :=
    ⟨n / 6 - 2, n % 6, Nat.mod_lt _ (by norm_num), by omega⟩
  rw [show r + 6 * (p + 2) - 6 = r + 6 * (p + 1) by omega,
    show r + 6 * (p + 2) - 12 = r + 6 * p by omega]
  have h := hA p
  have i := hA (p+1)
  have j := hA (p+2)
  interval_cases r <;> (try simp only [Nat.zero_add]) <;> omega
