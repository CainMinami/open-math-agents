import OMAReductions.R_oeis_a020483_R1_H2_R1_H4_R1

-- Step oeis-a020483.R1.H2.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a020483.R1.H2.R1.H4.R1
-- H1 := ∀ n : ℕ, 5501 ≤ n → n ≤ 21884 → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime
namespace OMA.Oa020483s11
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
/-- Small primes for the search. -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181]
lemma PP : P.all pb = true := by decide +kernel
/-- Row test: a prime `p` of the list with `p + 2 * n` prime. -/
def r (n : ℕ) : Bool := P.any fun p => pb (p + 2 * n)

lemma T0 : ((List.range 4096).all fun k => r (5501 + k)) = true := by
  decide +kernel
lemma T1 : ((List.range 4096).all fun k => r (9597 + k)) = true := by
  decide +kernel
lemma T2 : ((List.range 4096).all fun k => r (13693 + k)) = true := by
  decide +kernel
lemma T3 : ((List.range 4096).all fun k => r (17789 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 5501 ≤ n) (h2 : n < 21885) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  rcases Nat.lt_or_ge n 9597 with g0 | g0
  · exact key _ _ T0 (by omega) (by omega)
  rcases Nat.lt_or_ge n 13693 with g1 | g1
  · exact key _ _ T1 (by omega) (by omega)
  rcases Nat.lt_or_ge n 17789 with g2 | g2
  · exact key _ _ T2 (by omega) (by omega)
  exact key _ _ T3 (by omega) (by omega)

end OMA.Oa020483s11

open OMA.Oa020483s11 in
theorem OMA.solution : OMA.R_oeis_a020483_R1_H2_R1_H4_R1.H1 := by
  intro n h1 h2
  have h := T n (by omega) (by omega)
  simp only [r, List.any_eq_true] at h
  obtain ⟨p, hp, h⟩ := h
  exact ⟨p, L (List.all_eq_true.1 PP p hp), L h⟩
