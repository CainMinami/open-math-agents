import OMAReductions.R_mse_1854187_R1

-- Step mse-1854187.R1.H1: hypothesis H1 of reduction mse-1854187.R1
-- Credit: @LordMike
-- H1 := ∀ x : ℕ, x ≤ 50000 → ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime
namespace OMA.mse1854187s3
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
/-- Row test: an `m < 382` with `2 * x + 1 + 2 * m` and `2 * x + 1 + 4 * m` prime. -/
def r (x : ℕ) : Bool := (List.range 382).any fun m => pb (2 * x + 1 + 2 * m) && pb (2 * x + 1 + 4 * m)

lemma T0 : ((List.range 4096).all fun k => r (0 + k)) = true := by
  decide +kernel
lemma T1 : ((List.range 4096).all fun k => r (4096 + k)) = true := by
  decide +kernel
lemma T2 : ((List.range 4096).all fun k => r (8192 + k)) = true := by
  decide +kernel
lemma T3 : ((List.range 4096).all fun k => r (12288 + k)) = true := by
  decide +kernel
lemma T4 : ((List.range 4096).all fun k => r (16384 + k)) = true := by
  decide +kernel
lemma T5 : ((List.range 4096).all fun k => r (20480 + k)) = true := by
  decide +kernel
lemma T6 : ((List.range 4096).all fun k => r (24576 + k)) = true := by
  decide +kernel
lemma T7 : ((List.range 4096).all fun k => r (28672 + k)) = true := by
  decide +kernel
lemma T8 : ((List.range 4096).all fun k => r (32768 + k)) = true := by
  decide +kernel
lemma T9 : ((List.range 4096).all fun k => r (36864 + k)) = true := by
  decide +kernel
lemma T10 : ((List.range 4096).all fun k => r (40960 + k)) = true := by
  decide +kernel
lemma T11 : ((List.range 4096).all fun k => r (45056 + k)) = true := by
  decide +kernel
lemma T12 : ((List.range 849).all fun k => r (49152 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 50001) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  rcases Nat.lt_or_ge n 4096 with g0 | g0
  · exact key _ _ T0 (by omega) (by omega)
  rcases Nat.lt_or_ge n 8192 with g1 | g1
  · exact key _ _ T1 (by omega) (by omega)
  rcases Nat.lt_or_ge n 12288 with g2 | g2
  · exact key _ _ T2 (by omega) (by omega)
  rcases Nat.lt_or_ge n 16384 with g3 | g3
  · exact key _ _ T3 (by omega) (by omega)
  rcases Nat.lt_or_ge n 20480 with g4 | g4
  · exact key _ _ T4 (by omega) (by omega)
  rcases Nat.lt_or_ge n 24576 with g5 | g5
  · exact key _ _ T5 (by omega) (by omega)
  rcases Nat.lt_or_ge n 28672 with g6 | g6
  · exact key _ _ T6 (by omega) (by omega)
  rcases Nat.lt_or_ge n 32768 with g7 | g7
  · exact key _ _ T7 (by omega) (by omega)
  rcases Nat.lt_or_ge n 36864 with g8 | g8
  · exact key _ _ T8 (by omega) (by omega)
  rcases Nat.lt_or_ge n 40960 with g9 | g9
  · exact key _ _ T9 (by omega) (by omega)
  rcases Nat.lt_or_ge n 45056 with g10 | g10
  · exact key _ _ T10 (by omega) (by omega)
  rcases Nat.lt_or_ge n 49152 with g11 | g11
  · exact key _ _ T11 (by omega) (by omega)
  exact key _ _ T12 (by omega) (by omega)

end OMA.mse1854187s3

open OMA.mse1854187s3 in
theorem OMA.solution : OMA.R_mse_1854187_R1.H1 := by
  intro x h1
  have h := T x (by omega) (by omega)
  simp only [r, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨m, -, a, b⟩ := h
  exact ⟨m, L a, L b⟩
