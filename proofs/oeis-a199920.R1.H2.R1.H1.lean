import OMAReductions.R_oeis_a199920_R1_H2_R1

-- Step oeis-a199920.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a199920.R1.H2.R1
-- Credit: @shingokmg
-- H1 := ∀ n : ℕ, 6 < n → n ≠ 319 → n ≤ 506 → ∃ p k : ℕ, 1 ≤ k ∧ n = p + k ∧ p.Prime ∧ (p + 6).Prime ∧ (3 * k - 2 + n % 2).Prime ∧ (3 * k + 2 - n % 2).Prime
namespace OMA.Oa199920s13
/-- `n` is below `(K + 1) ^ 2` and coprime to `K !`. -/
def g (K n : ℕ) : Bool :=
  Nat.blt n ((K + 1) ^ 2) && Nat.beq (n.gcd K.factorial) 1
lemma G {K n : ℕ} (h1 : 1 < n) (h : g K n = true) : n.Prime := by
  simp only [g, Bool.and_eq_true, Nat.blt_eq] at h
  refine Nat.prime_def_le_sqrt.2 ⟨h1, fun m a b d => ?_⟩
  have hb := Nat.le_sqrt.1 b
  have h3 := Nat.dvd_gcd d (Nat.dvd_factorial (by omega) (by nlinarith [h.1] : m ≤ K))
  rw [Nat.eq_of_beq_eq_true h.2, Nat.dvd_one] at h3
  omega
/-- A sound primality test; it finds the primes below 390625. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with ((h | h) | h) | h <;> exact G h1 h
/-- Row test: `n = 319`, or a `k = j + 1 < n`, `j < 225`, with the four numbers prime. -/
def r (n : ℕ) : Bool :=
  n == 319 || (List.range 225).any fun j => Nat.blt (j + 1) n && pb (n - (j + 1)) && pb (n - (j + 1) + 6) &&
    pb (3 * (j + 1) - 2 + n % 2) && pb (3 * (j + 1) + 2 - n % 2)

lemma T0 : ((List.range 500).all fun k => r (7 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 7 ≤ n) (h2 : n < 507) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  exact key _ _ T0 (by omega) (by omega)

end OMA.Oa199920s13

open OMA.Oa199920s13 in
theorem OMA.solution : OMA.R_oeis_a199920_R1_H2_R1.H1 := by
  intro n h1 h2 h3
  have hr := T n (by omega) (by omega)
  simp only [r, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at hr
  rcases hr with h | ⟨j, -, ⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
  · exact absurd h h2
  · exact ⟨n - (j + 1), j + 1, by omega, by omega, L b, L c, L d, L e⟩
