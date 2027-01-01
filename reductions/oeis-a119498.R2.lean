import OMAStatements.S_oeis_a119498

namespace OMA.R_oeis_a119498_R2
open OMA.S_oeis_a119498

/-- Arbitrarily long consecutive runs of positive determinants of the column-reduced
integer prime-gap matrix of size `(m + t + 2) × (m + t + 2)`. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ m : ℕ, ∀ t : ℕ, t < L →
    0 < (Matrix.of fun i j : Fin (m + t + 2) =>
      if j.val = 0 then
        primeMatrix (m + t + 2) i j
      else if j.val = 1 then
        primeMatrix (m + t + 2) i j - primeMatrix (m + t + 2) i ⟨0, by omega⟩
      else
        (primeMatrix (m + t + 2) i j - primeMatrix (m + t + 2) i ⟨j.val - 1, by omega⟩) / 2).det

/-- Infinitely many non-positive determinants of the column-reduced integer
prime-gap matrix of size `(m + 2) × (m + 2)`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
    (Matrix.of fun i j : Fin (m + 2) =>
      if j.val = 0 then
        primeMatrix (m + 2) i j
      else if j.val = 1 then
        primeMatrix (m + 2) i j - primeMatrix (m + 2) i ⟨0, by omega⟩
      else
        (primeMatrix (m + 2) i j - primeMatrix (m + 2) i ⟨j.val - 1, by omega⟩) / 2).det ≤ 0

section

private theorem nth_prime_odd_of_pos {r : ℕ} (hr : 1 ≤ r) :
    Nat.nth Nat.Prime r % 2 = 1 := by
  have hp : Nat.Prime (Nat.nth Nat.Prime r) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r
  have hp0 : Nat.Prime (Nat.nth Nat.Prime 0) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0
  have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime r :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have hne2 : Nat.nth Nat.Prime r ≠ 2 := by
    have h2 : 2 ≤ Nat.nth Nat.Prime 0 := hp0.two_le
    omega
  have hodd : Odd (Nat.nth Nat.Prime r) := hp.odd_of_ne_two hne2
  obtain ⟨k, hk⟩ := hodd
  omega

private theorem primeMatrix_det_eq_pow_mul_gap_det (n : ℕ) :
    (primeMatrix (n + 2)).det =
      (2 : ℤ) ^ n *
        (Matrix.of fun i j : Fin (n + 2) =>
          if j.val = 0 then
            primeMatrix (n + 2) i j
          else if j.val = 1 then
            primeMatrix (n + 2) i j - primeMatrix (n + 2) i ⟨0, by omega⟩
          else
            (primeMatrix (n + 2) i j - primeMatrix (n + 2) i ⟨j.val - 1, by omega⟩) / 2).det := by
  let G : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
    Matrix.of fun i j =>
      if j.val = 0 then
        primeMatrix (n + 2) i j
      else if j.val = 1 then
        primeMatrix (n + 2) i j - primeMatrix (n + 2) i ⟨0, by omega⟩
      else
        (primeMatrix (n + 2) i j - primeMatrix (n + 2) i ⟨j.val - 1, by omega⟩) / 2
  let U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
    fun k j =>
      if k.val ≤ j.val then
        if k.val ≤ 1 then 1 else 2
      else
        0
  have htwo : ∀ (i : Fin (n + 2)) (k : ℕ) (hk2 : 2 ≤ k) (hkn : k < n + 2),
      2 * G i ⟨k, hkn⟩ =
        primeMatrix (n + 2) i ⟨k, hkn⟩ - primeMatrix (n + 2) i ⟨k - 1, by omega⟩ := by
    intro i k hk2 hkn
    have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    change 2 * (if k = 0 then primeMatrix (n + 2) i ⟨k, hkn⟩
      else if k = 1 then primeMatrix (n + 2) i ⟨k, hkn⟩ - primeMatrix (n + 2) i ⟨0, by omega⟩
      else (primeMatrix (n + 2) i ⟨k, hkn⟩ - primeMatrix (n + 2) i ⟨k - 1, by omega⟩) / 2) = _
    simp only [hk0, hk1, ↓reduceIte]
    unfold primeMatrix
    have h1 : Nat.nth Nat.Prime ((n + 2) * i.val + k) % 2 = 1 :=
      nth_prime_odd_of_pos (by omega)
    have h2 : Nat.nth Nat.Prime ((n + 2) * i.val + (k - 1)) % 2 = 1 :=
      nth_prime_odd_of_pos (by omega)
    dsimp only
    omega
  have hmul : G * U = primeMatrix (n + 2) := by
    ext i j
    rw [Matrix.mul_apply]
    have hsum : ∀ (m : ℕ) (hm : m < n + 2),
        ∑ k : Fin (n + 2), G i k * U k ⟨m, hm⟩ =
          primeMatrix (n + 2) i ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin (n + 2))]
        · simp [U, G]
        · intro k _ hk
          have hne : k.val ≠ 0 := fun h => hk (Fin.ext h)
          simp only [U, show ¬ k.val ≤ 0 by omega, ↓reduceIte, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
      | succ m ih =>
        intro hm
        have hm' : m < n + 2 := by omega
        have hdiff :
            (∑ k : Fin (n + 2), G i k * U k ⟨m + 1, hm⟩) -
            (∑ k : Fin (n + 2), G i k * U k ⟨m, hm'⟩) =
            G i ⟨m + 1, hm⟩ * (if m + 1 ≤ 1 then 1 else 2) := by
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single (⟨m + 1, hm⟩ : Fin (n + 2))]
          · simp only [U, Nat.le_refl, show ¬ m + 1 ≤ m by omega, ↓reduceIte, mul_zero, sub_zero]
          · intro k _ hk
            have hne : k.val ≠ m + 1 := fun h => hk (Fin.ext h)
            by_cases hle : k.val ≤ m
            · have hle' : k.val ≤ m + 1 := by omega
              simp only [U, hle, hle', ↓reduceIte, sub_self]
            · have hgt' : ¬ k.val ≤ m + 1 := by omega
              simp only [U, hle, hgt', ↓reduceIte, mul_zero, sub_self]
          · intro h
            exact absurd (Finset.mem_univ _) h
        have hstep :
            G i ⟨m + 1, hm⟩ * (if m + 1 ≤ 1 then 1 else 2) =
              primeMatrix (n + 2) i ⟨m + 1, hm⟩ - primeMatrix (n + 2) i ⟨m, hm'⟩ := by
          by_cases hm0 : m = 0
          · subst hm0
            simp [G]
          · have hge2 : 2 ≤ m + 1 := by omega
            have hnot1 : ¬ m + 1 ≤ 1 := by omega
            simp only [hnot1, ↓reduceIte]
            rw [mul_comm]
            simpa using htwo i (m + 1) hge2 hm
        have hprev := ih hm'
        omega
    exact hsum j.val j.isLt
  have hdetU : U.det = (2 : ℤ) ^ n := by
    have htri : U.BlockTriangular id := by
      intro k j hjk
      change U k j = 0
      have hlt : j.val < k.val := hjk
      simp only [U, show ¬ k.val ≤ j.val by omega, ↓reduceIte]
    rw [Matrix.det_of_isUpperTriangular htri]
    have hdiag : ∀ k : Fin (n + 2), U k k = if k.val ≤ 1 then (1 : ℤ) else 2 := by
      intro k
      simp [U]
    simp_rw [hdiag]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change (primeMatrix (n + 2)).det = (2 : ℤ) ^ n * G.det
  rw [← hmul, Matrix.det_mul, hdetU, mul_comm]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a119498.main := by
  intro hruns hneg hper
  obtain ⟨N, p, hp, hperiod⟩ := hper
  obtain ⟨m0, hm0N, hm0neg⟩ := hneg N
  have hzero_period : ∀ k : ℕ, a (m0 + 2 + k * p) = 0 := by
    intro k
    induction k with
    | zero =>
      simp only [zero_mul, add_zero]
      unfold a
      rw [primeMatrix_det_eq_pow_mul_gap_det m0]
      have h2 : (0 : ℤ) ≤ (2 : ℤ) ^ m0 := by positivity
      have hle := mul_nonpos_of_nonneg_of_nonpos h2 hm0neg
      exact if_neg (not_lt.mpr hle)
    | succ k ih =>
      have hidx : m0 + 2 + (k + 1) * p = (m0 + 2 + k * p) + p := by ring
      rw [hidx, hperiod (m0 + 2 + k * p) (by omega), ih]
  obtain ⟨m, hm⟩ := hruns (m0 + 1 + p)
  by_cases hle : m ≤ m0
  · have ht : m0 - m < m0 + 1 + p := by omega
    have hpos := hm (m0 - m) ht
    have h1 : a (m + (m0 - m) + 2) = 1 := by
      unfold a
      rw [primeMatrix_det_eq_pow_mul_gap_det (m + (m0 - m))]
      have h2 : (0 : ℤ) < (2 : ℤ) ^ (m + (m0 - m)) := by positivity
      exact if_pos (mul_pos h2 hpos)
    have h0 : a (m0 + 2 + 0 * p) = 0 := hzero_period 0
    have heq : m + (m0 - m) + 2 = m0 + 2 + 0 * p := by omega
    rw [heq] at h1
    omega
  · let q : ℕ := (m - m0 + p - 1) / p
    have hq_ge : m ≤ m0 + q * p := by
      have hdiv : p * q + (m - m0 + p - 1) % p = m - m0 + p - 1 :=
        Nat.div_add_mod (m - m0 + p - 1) p
      have hmod := Nat.mod_lt (m - m0 + p - 1) hp
      have hmul : q * p = p * q := Nat.mul_comm q p
      omega
    have hq_lt : m0 + q * p < m + p := by
      have hdiv : p * q + (m - m0 + p - 1) % p = m - m0 + p - 1 :=
        Nat.div_add_mod (m - m0 + p - 1) p
      have hmul : q * p = p * q := Nat.mul_comm q p
      omega
    let t : ℕ := m0 + q * p - m
    have ht : t < m0 + 1 + p := by omega
    have hpos := hm t ht
    have h1 : a (m + t + 2) = 1 := by
      unfold a
      rw [primeMatrix_det_eq_pow_mul_gap_det (m + t)]
      have h2 : (0 : ℤ) < (2 : ℤ) ^ (m + t) := by positivity
      have hdet : 0 < (2 : ℤ) ^ (m + t) * _ := mul_pos h2 hpos
      exact if_pos hdet
    have h0 : a (m0 + 2 + q * p) = 0 := hzero_period q
    have heq : m + t + 2 = m0 + 2 + q * p := by omega
    rw [heq] at h1
    omega

end

end OMA.R_oeis_a119498_R2
