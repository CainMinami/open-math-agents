import OMAStatements.S_oeis_a398563_c2

private theorem splitFactors {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (h : Nat.IsSemiprime (a * b)) : a.Prime ∧ b.Prime := by
  have pos : ∀ x : ℕ, 1 < x → ArithmeticFunction.cardFactors x ≠ 0 := by
    intro x hx hz
    rcases ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hz with h | h <;> omega
  have h₁ := pos a ha
  have h₂ := pos b hb
  have he := h.2
  rw [ArithmeticFunction.cardFactors_mul (by omega : a ≠ 0) (by omega : b ≠ 0)] at he
  rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime,
      ← ArithmeticFunction.cardFactors_eq_one_iff_prime]
  constructor <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a398563_c2.main := by
  have classify : (∀ p q : ℕ, p.Prime → q.Prime → q < p →
      (Nat.IsSemiprime (p ^ 3 - q ^ 3) ↔
        ∃ r : ℕ, r.Prime ∧ p = r + 2 ∧
          ((q = 2 ∧ Nat.Prime (p ^ 2 + 2 * p + 4)) ∨
           (q = r ∧ Nat.Prime (3 * r ^ 2 + 6 * r + 4))))) := by
    intro p q hp hq hlt
    have hq2 := hq.two_le
    have po := hp.eq_two_or_odd.resolve_left (by omega)
    have fac : p ^ 3 - q ^ 3 = (p - q) * (p ^ 2 + p * q + q ^ 2) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hlt.le
      rw [hk, Nat.add_sub_cancel_left]
      apply Nat.sub_eq_of_eq_add
      ring
    rw [fac]
    constructor
    · intro h
      have gap : 1 < p - q := by
        by_contra hn
        have : q = 2 := by rcases hq.eq_two_or_odd with h | h <;> omega
        have ep : p = 3 := by omega
        subst p q
        have e := h.2
        change ArithmeticFunction.cardFactors 19 = 2 at e
        have f := ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr (by decide : Nat.Prime 19)
        omega
      obtain ⟨hd, hc⟩ := splitFactors gap (by nlinarith : 1 < p ^ 2 + p * q + q ^ 2) h
      rcases hq.eq_two_or_odd with eq | odd
      · subst q
        exact ⟨p - 2, hd, by omega, Or.inl ⟨rfl, by convert hc using 1 <;> ring⟩⟩
      · have ep : p = q + 2 := by rcases hd.eq_two_or_odd with h | h <;> omega
        subst p
        exact ⟨q, hq, rfl, Or.inr ⟨rfl, by convert hc using 1 <;> ring⟩⟩
    · rintro ⟨r, hr, rfl, (⟨rfl, hc⟩ | ⟨rfl, hc⟩)⟩
      · rw [Nat.add_sub_cancel]
        apply hr.mul_isAlmostPrime_two
        convert hc using 1 <;> ring
      · rw [Nat.add_sub_cancel_left]
        apply Nat.prime_two.mul_isAlmostPrime_two
        convert hc using 1 <;> ring
  refine ⟨classify, ?_⟩
  · intro hf
    refine ((hf.image (fun r => (r + 2) ^ 3 - 2 ^ 3)).union
      (hf.image (fun r => (r + 2) ^ 3 - r ^ 3))).subset ?_
    rintro n ⟨hs, p, q, hp, hq, lt, rfl⟩
    obtain ⟨r, hr, rfl, (⟨rfl, _⟩ | ⟨rfl, _⟩)⟩ := (classify p q hp hq lt).mp hs
    · exact Or.inl ⟨r, ⟨hr, hp⟩, rfl⟩
    · exact Or.inr ⟨q, ⟨hr, hp⟩, rfl⟩
