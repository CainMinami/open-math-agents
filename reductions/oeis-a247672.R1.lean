import OMAStatements.S_oeis_a247672

-- Reduction oeis-a247672.R1 of A247672: Least integer m > 0 with pi(m*n) = phi(m) + phi(n), where pi(.) is the prime-counting function and phi(.) is Euler's totient funct
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a247672_R1

private lemma fifth_power {p q : ℕ} (hp : 1 < p) (hs : q ^ 2 < p ^ 5) :
    q < p ^ 3 := by
  by_contra! h
  have h' := Nat.pow_le_pow_left h 2
  rw [← pow_mul, show 3 * 2 = 6 from rfl] at h'
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (by omega : 0 < p) (by decide : 5 ≤ 6)).trans h')) hs

-- A composite surviving the sieve cannot have a third prime factor.
private lemma balanced {q : ℕ} (hq : 1 < q) (hs : q ^ 2 < q.minFac ^ 5)
    (hc : ¬ Nat.Prime q) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ r ∧ r ^ 2 < p ^ 3 ∧ q = p * r := by
  have hp := Nat.minFac_prime (show q ≠ 1 by omega)
  obtain ⟨r, hr⟩ := Nat.minFac_dvd q
  have hr1 : 1 < r := by
    have hne : r ≠ 1 := by
      intro h
      rw [h, mul_one] at hr
      exact hc (hr.symm ▸ hp)
    have hpos : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ (show 0 < q by omega))
    omega
  have hrd : r ∣ q := hr.symm ▸ dvd_mul_left r q.minFac
  have hl : q.minFac ≤ r := Nat.minFac_le_of_dvd hr1 hrd
  have hpair : r ^ 2 < q.minFac ^ 3 := by
    apply Nat.lt_of_mul_lt_mul_left (a := q.minFac ^ 2)
    rw [← pow_add, ← mul_pow]
    exact lt_of_eq_of_lt (congrArg (fun x : ℕ => x ^ 2) hr.symm) hs
  have hsmall : r < q.minFac ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := q.minFac)
    calc
      _ = q := hr.symm
      _ < q.minFac ^ 3 := fifth_power hp.one_lt hs
      _ = _ := by ring
  refine ⟨q.minFac, r, hp, ?_, hl, hpair, hr⟩
  by_contra hn
  have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime (show r ≠ 1 by omega)).one_lt
    ((Nat.minFac_dvd r).trans hrd)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) hn))) hsmall

-- Map (a, p, r) to (a, p*r). If every second coordinate were composite,
-- the image would cover the entire set of sifted pairs.
private lemma sift {s : Finset (ℕ × ℕ)} {t : Finset (ℕ × ℕ × ℕ)}
    (hs : ∀ z ∈ s, 1 < z.2 ∧ z.2 ^ 2 < z.2.minFac ^ 5)
    (ht : ∀ a q : ℕ, (a, q) ∈ s → ∀ p r : ℕ, p.Prime → r.Prime →
      p ≤ r → r ^ 2 < p ^ 3 → q = p * r → (a, p, r) ∈ t)
    (hcard : t.card < s.card) :
    ∃ z ∈ s, z.2.Prime := by
  classical
  by_contra! bad
  have hsub : s ⊆ t.image (fun z => (z.1, z.2.1 * z.2.2)) := by
    rintro ⟨a, q⟩ hz
    obtain ⟨hq, hs'⟩ := hs (a, q) hz
    obtain ⟨p, r, hp, hr, hpr, hb, he⟩ := balanced hq hs' (bad (a, q) hz)
    exact Finset.mem_image.mpr ⟨(a, p, r), ht a q hz p r hp hr hpr hb he,
      Prod.ext rfl he.symm⟩
  exact (not_le.mpr hcard) ((Finset.card_le_card hsub).trans Finset.card_image_le)

private lemma lift_prime {n a p : ℕ} (ha : 0 < a)
    (hp : Nat.Prime p) (hcop : a.Coprime p)
    (heq : (p * (a * n)).primeCounting = a.totient * (p - 1) + n.totient) :
    ∃ m : ℕ, 0 < m ∧ (m * n).primeCounting = m.totient + n.totient := by
  refine ⟨a * p, Nat.mul_pos ha hp.pos, ?_⟩
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, mul_comm a p, mul_assoc]
  exact heq

private lemma counted (n B : ℕ)
    (h : (((Finset.Icc 1 B) ×ˢ ((Finset.Icc 2 B) ×ˢ (Finset.Icc 2 B))).filter fun ⟨a, p, r⟩ =>
      p.Prime ∧ r.Prime ∧ p ≤ r ∧ r ^ 2 < p ^ 3 ∧
      a < (p * r) ^ 2 ∧ p * r * (a * n) ≤ B ∧ a.Coprime (p * r) ∧
      (p * r * (a * n)).primeCounting = a.totient * (p * r - 1) + n.totient).card <
    (((Finset.Icc 1 B) ×ˢ (Finset.Icc 2 B)).filter fun ⟨a, q⟩ =>
      a < q ^ 2 ∧ q * (a * n) ≤ B ∧ a.Coprime q ∧ q ^ 2 < q.minFac ^ 5 ∧
      (q * (a * n)).primeCounting = a.totient * (q - 1) + n.totient).card) :
    ∃ m : ℕ, 0 < m ∧ Nat.primeCounting (m * n) = Nat.totient m + Nat.totient n := by
  have hhit := sift (hcard := h) (by
    rintro ⟨a, q⟩ hz
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hz
    exact ⟨hz.1.2.1, hz.2.2.2.2.1⟩) (by
    rintro a q hz p r hp hr hpr hb rfl
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hz ⊢
    obtain ⟨⟨ha, -, hq⟩, ha', hb', hco, -, hpi⟩ := hz
    have hpB := le_trans (Nat.le_mul_of_pos_right p hr.pos) hq
    have hrB := le_trans (Nat.le_mul_of_pos_left r hp.pos) hq
    exact ⟨⟨ha, ⟨hp.two_le, hpB⟩, hr.two_le, hrB⟩, hp, hr, hpr, hb, ha', hb', hco, hpi⟩)
  obtain ⟨⟨a, q⟩, hz, hp⟩ := hhit
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hz
  exact lift_prime hz.1.1.1 hp hz.2.2.2.1 hz.2.2.2.2.2

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
private lemma small_cases (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 7) :
    ∃ m : ℕ, 0 < m ∧ Nat.primeCounting (m * n) = Nat.totient m + Nat.totient n := by
  interval_cases n
  · exact ⟨6, by decide, by decide +kernel⟩
  · exact ⟨2, by decide, by decide +kernel⟩
  · exact ⟨2, by decide, by decide +kernel⟩
  · exact ⟨23, by decide, by decide +kernel⟩
  · exact ⟨3, by decide, by decide +kernel⟩
  · exact ⟨1, by decide, by decide +kernel⟩
  · exact ⟨3, by decide, by decide +kernel⟩

-- Count pairs (a, q) for which the prime count meets an affine function of q.
-- The sieve removes q with a prime factor at most q^(2/5).
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n →
    let B := 4 ^ n
    n / 3 ≤ (((Finset.Icc 1 B) ×ˢ (Finset.Icc 2 B)).filter fun ⟨a, q⟩ =>
      a < q ^ 2 ∧ q * (a * n) ≤ B ∧ a.Coprime q ∧ q ^ 2 < q.minFac ^ 5 ∧
      (q * (a * n)).primeCounting = a.totient * (q - 1) + n.totient).card

-- Bound the contribution of products of two primes, including squares.
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n →
    let B := 4 ^ n
    (((Finset.Icc 1 B) ×ˢ ((Finset.Icc 2 B) ×ˢ (Finset.Icc 2 B))).filter fun ⟨a, p, r⟩ =>
      p.Prime ∧ r.Prime ∧ p ≤ r ∧ r ^ 2 < p ^ 3 ∧
      a < (p * r) ^ 2 ∧ p * r * (a * n) ≤ B ∧ a.Coprime (p * r) ∧
      (p * r * (a * n)).primeCounting = a.totient * (p * r - 1) + n.totient).card < n / 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247672.main := by
  intro h₁ h₂ n hn
  by_cases h : n ≤ 7
  · exact small_cases n hn h
  have h8 : 8 ≤ n := by omega
  exact counted n (4 ^ n) (lt_of_lt_of_le (h₂ n h8) (h₁ n h8))

end OMA.R_oeis_a247672_R1
