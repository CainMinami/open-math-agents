import OMAReductions.R_oeis_a154723_R1_H1_R1

-- Step oeis-a154723.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a154723.R1.H1.R1
-- H1 := ∀ n : ℕ, 2001 < n → n ≤ 3001 → n % 3 = 2 → ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n
namespace OMA.Oa154723qj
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
/-- Row test: `n % 3 ≠ 2`, or primes `n - 1 - d` and `n + 1 + d` with `d < n`, `d < 180`. -/
def r (n : ℕ) : Bool :=
  n % 3 != 2 || (List.range 180).any fun d => Nat.blt d n && pb (n - 1 - d) && pb (n + 1 + d)

lemma T0 : ((List.range 1000).all fun k => r (2002 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 2002 ≤ n) (h2 : n < 3002) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  exact key _ _ T0 (by omega) (by omega)

end OMA.Oa154723qj

open OMA.Oa154723qj in
theorem OMA.solution : OMA.R_oeis_a154723_R1_H1_R1.H1 := by
  intro n h1 h2 h3
  have hr := T n (by omega) (by omega)
  simp only [r, Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at hr
  rcases hr with h | ⟨d, -, ⟨a, b⟩, c⟩
  · exact absurd h3 h
  · exact ⟨n - 1 - d, n + 1 + d, Or.inr (L b), Or.inr (L c), by omega, by omega, by omega⟩
