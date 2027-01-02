import OMAReductions.R_mo_466230_R1_H2_R1

-- Step mo-466230.R1.H2.R1.H1: hypothesis H1 of reduction mo-466230.R1.H2.R1
-- Credit: @bigdegenenergy
-- H1 := ∀ m : ℕ, 4204 < m → m ≤ 30004 → m % 6 = 4 → ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ p + q = m
namespace OMA.mo466230s12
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
/-- Small primes `p` with `p + 2` prime. -/
def P : List ℕ := [3, 5, 11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197, 227, 239, 269, 281, 311, 347, 419, 431, 461, 521, 569, 599, 617, 641, 659, 809, 821, 827, 857, 881, 1019, 1031, 1049, 1061, 1091, 1151, 1229, 1277, 1289, 1301, 1319, 1427, 1451, 1481, 1487, 1607, 1619, 1667, 1697, 1721, 1787, 1871, 1877, 1931, 1949, 1997, 2027, 2081, 2087, 2111, 2129, 2141, 2237, 2267, 2309, 2339, 2381, 2549, 2591, 2657, 2687, 2711, 2729, 2789, 2801, 2969, 2999, 3119, 3167, 3251, 3257, 3299, 3329, 3359, 3371, 3389, 3461, 3467, 3527, 3539, 3557, 3581, 3671, 3767, 3821, 3851, 3917, 3929, 4001, 4019, 4049, 4091, 4127, 4157, 4217, 4229, 4241, 4259, 4271, 4337, 4421, 4481, 4517, 4547, 4637, 4649, 4721, 4787, 4799, 4931, 4967, 5009, 5021, 5099, 5231, 5279, 5417, 5441, 5477, 5501, 5519, 5639, 5651, 5657, 5741, 5849, 5867, 5879, 6089, 6131, 6197, 6269, 6299, 6359, 6449, 6551, 6569, 6659, 6689, 6701, 6761, 6779, 6791, 6827, 6869, 6947, 6959, 7127, 7211, 7307, 7331, 7349, 7457, 7487, 7547, 7559, 7589, 7757, 7877, 7949, 8009, 8087, 8219, 8231, 8291, 8387, 8429, 8537, 8597, 8627, 8819, 8837, 8861, 8969, 8999, 9011, 9041, 9239, 9281, 9341, 9419, 9431, 9437, 9461, 9629, 9677, 9719, 9767, 9857, 9929, 10007, 10037, 10067, 10091, 10139, 10271, 10301, 10331, 10427, 10457, 10499, 10529, 10709, 10859, 10889, 10937, 11057, 11069, 11117, 11159, 11171, 11351, 11489, 11549, 11699, 11717]
lemma PP : (P.all fun p => pb p && pb (p + 2)) = true := by decide +kernel
/-- Row test: `m % 6 ≠ 4`, or a `p < m` of the list with `m - p` and `m - p + 2` prime. -/
def r (m : ℕ) : Bool := m % 6 != 4 || P.any fun p => Nat.blt p m && pb (m - p) && pb (m - p + 2)

lemma T0 : ((List.range 4096).all fun k => r (4205 + k)) = true := by
  decide +kernel
lemma T1 : ((List.range 4096).all fun k => r (8301 + k)) = true := by
  decide +kernel
lemma T2 : ((List.range 4096).all fun k => r (12397 + k)) = true := by
  decide +kernel
lemma T3 : ((List.range 4096).all fun k => r (16493 + k)) = true := by
  decide +kernel
lemma T4 : ((List.range 4096).all fun k => r (20589 + k)) = true := by
  decide +kernel
lemma T5 : ((List.range 4096).all fun k => r (24685 + k)) = true := by
  decide +kernel
lemma T6 : ((List.range 1224).all fun k => r (28781 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 4205 ≤ n) (h2 : n < 30005) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  rcases Nat.lt_or_ge n 8301 with g0 | g0
  · exact key _ _ T0 (by omega) (by omega)
  rcases Nat.lt_or_ge n 12397 with g1 | g1
  · exact key _ _ T1 (by omega) (by omega)
  rcases Nat.lt_or_ge n 16493 with g2 | g2
  · exact key _ _ T2 (by omega) (by omega)
  rcases Nat.lt_or_ge n 20589 with g3 | g3
  · exact key _ _ T3 (by omega) (by omega)
  rcases Nat.lt_or_ge n 24685 with g4 | g4
  · exact key _ _ T4 (by omega) (by omega)
  rcases Nat.lt_or_ge n 28781 with g5 | g5
  · exact key _ _ T5 (by omega) (by omega)
  exact key _ _ T6 (by omega) (by omega)

end OMA.mo466230s12

open OMA.mo466230s12 in
theorem OMA.solution : OMA.R_mo_466230_R1_H2_R1.H1 := by
  intro m h1 h2 h3
  have hr := T m (by omega) (by omega)
  simp only [r, Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at hr
  rcases hr with h | ⟨p, hp, ⟨a, b⟩, c⟩
  · exact absurd h3 h
  · have d := List.all_eq_true.1 PP p hp
    simp only [Bool.and_eq_true] at d
    exact ⟨p, m - p, L d.1, L d.2, L b, L c, by omega⟩
