import OMAReductions.R_OeisA110854_conjecture_R1_H2_R1_H2_R1_H1_R1

/-!
# Step H1: local parity transfer

Let `k` be the index of the prime `x`. The four consecutive primes from `x` are the primes of index
`k, k + 1, k + 2, k + 3`, and the same holds for `y`. The two indices differ by an odd number, so one
of them is even, and `n = k / 2 + 1` is then the required position.
-/

private theorem next {k v w : ℕ} (hk : Nat.nth Nat.Prime k = v) (hw : w.Prime) (hvw : v < w)
    (hno : ∀ u, v < u → u < w → ¬ u.Prime) : Nat.nth Nat.Prime (k + 1) = w := by
  have h1 : v < Nat.nth Nat.Prime (k + 1) := by
    rw [← hk]
    exact (Nat.nth_lt_nth Nat.infinite_setOf_prime).mpr (Nat.lt_succ_self k)
  have h2 : Nat.nth Nat.Prime (k + 1) ≤ w := by
    have hc : Nat.nth Nat.Prime (Nat.count Nat.Prime w) = w := Nat.nth_count hw
    have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (Nat.count Nat.Prime w) := by
      rw [hc, hk]; exact hvw
    have h3 := (Nat.nth_lt_nth Nat.infinite_setOf_prime).mp hlt
    have h4 := (Nat.nth_le_nth Nat.infinite_setOf_prime).mpr (Nat.succ_le_of_lt h3)
    rw [hc] at h4
    exact h4
  by_contra hne
  exact hno _ h1 (lt_of_le_of_ne h2 hne) (Nat.prime_nth_prime _)

private theorem place {d p : ℕ} (hev : Nat.count Nat.Prime p % 2 = 0)
    (h : ∃ q r s : ℕ, p < q ∧ q < r ∧ r < s ∧ s ≤ p + 2000 ∧
      (∀ u : ℕ, p ≤ u → u ≤ s → (u.Prime ↔ u = p ∨ u = q ∨ u = r ∨ u = s)) ∧
      d = ((s : ℤ) - r - q + p).natAbs) :
    ∃ n : ℕ, 0 < n ∧ d = (OeisA110854.a n).natAbs := by
  obtain ⟨q, r, s, hpq, hqr, hrs, -, hc, hd⟩ := h
  have hp : p.Prime := (hc p (le_refl _) (by omega)).mpr (Or.inl rfl)
  have hq : q.Prime := (hc q (by omega) (by omega)).mpr (by omega)
  have hr : r.Prime := (hc r (by omega) (by omega)).mpr (by omega)
  have hs : s.Prime := (hc s (by omega) (by omega)).mpr (by omega)
  have e0 : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  obtain ⟨m, hm⟩ : ∃ m, Nat.count Nat.Prime p = 2 * m :=
    ⟨Nat.count Nat.Prime p / 2, by omega⟩
  rw [hm] at e0
  have e1 := next e0 hq hpq fun u h1 h2 hu => by
    have := (hc u (by omega) (by omega)).mp hu
    omega
  have e2 := next e1 hr hqr fun u h1 h2 hu => by
    have := (hc u (by omega) (by omega)).mp hu
    omega
  have e3 := next e2 hs hrs fun u h1 h2 hu => by
    have := (hc u (by omega) (by omega)).mp hu
    omega
  refine ⟨m + 1, by omega, ?_⟩
  have ha : OeisA110854.a (m + 1) = (s : ℤ) - r - q + p := by
    simp only [OeisA110854.a]
    rw [if_neg (by omega), show 2 * (m + 1) + 2 - 1 = 2 * m + 1 + 1 + 1 by omega,
      show 2 * (m + 1) + 1 - 1 = 2 * m + 1 + 1 by omega,
      show 2 * (m + 1) - 1 - 1 = 2 * m by omega,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega, e0, e1, e2, e3]
  rw [ha]
  exact hd

theorem OMA.solution : OMA.R_OeisA110854_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_OeisA110854_conjecture_R1_H2_R1_H2_R1_H1_R1.H1
  rintro d x y ⟨hxy, hodd, h⟩
  have hadd := Nat.count_add Nat.Prime x (y - x)
  rw [show x + (y - x) = y by omega] at hadd
  rcases Nat.mod_two_eq_zero_or_one (Nat.count Nat.Prime x) with q | q
  · exact place q (h x (by simp))
  · exact place (by omega) (h y (by simp))
