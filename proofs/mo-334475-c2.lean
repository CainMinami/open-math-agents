import OMAStatements.S_mo_334475_c2
-- Problem: mo-334475-c2
-- Upstream: open-math-agents statements/mo-334475-c2.lean (declaration OMA.S_mo_334475_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! For n = p q with distinct primes, gcd(k, n) is 1, p, q or n; the revealing k in [1, n] are the
multiples of p or q other than n, so there are p + q - 2 of them. -/

namespace OMA.P334
open OMA.S_mo_334475_c2 Finset

lemma mem_iff (p q k : ℕ) (hp : p.Prime) (hq : q.Prime) (_hpq : p ≠ q) (hk : 0 < k) :
    (1 < Nat.gcd k (p * q) ∧ Nat.gcd k (p * q) < p * q) ↔
      ((p ∣ k ∨ q ∣ k) ∧ ¬ p * q ∣ k) := by
  have hpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hg0 : 0 < Nat.gcd k (p * q) := Nat.gcd_pos_of_pos_left _ hk
  have hle : Nat.gcd k (p * q) ≤ p * q := Nat.gcd_le_right _ hpos
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hn
      push Not at hn
      have c1 : Nat.Coprime k p := (Nat.coprime_comm).mp ((hp.coprime_iff_not_dvd).mpr hn.1)
      have c2 : Nat.Coprime k q := (Nat.coprime_comm).mp ((hq.coprime_iff_not_dvd).mpr hn.2)
      have : Nat.Coprime k (p * q) := Nat.Coprime.mul_right c1 c2
      rw [this] at h1; omega
    · intro hd
      rw [Nat.gcd_eq_right hd] at h2; omega
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rcases h1 with h | h
      · have : p ∣ Nat.gcd k (p * q) := Nat.dvd_gcd h (dvd_mul_right p q)
        have := Nat.le_of_dvd hg0 this
        have := hp.two_le; omega
      · have : q ∣ Nat.gcd k (p * q) := Nat.dvd_gcd h (dvd_mul_left q p)
        have := Nat.le_of_dvd hg0 this
        have := hq.two_le; omega
    · rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exact absurd (h ▸ Nat.gcd_dvd_left k (p * q)) h2

lemma good_card (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (good (p * q)).card + 2 = p + q := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hI : Finset.Icc 1 (p * q) = Finset.Ioc 0 (p * q) := by
    ext x; simp [Finset.mem_Icc, Finset.mem_Ioc]; omega
  set I := Finset.Ioc 0 (p * q)
  have hgood : good (p * q) =
      (I.filter fun k => p ∣ k ∨ q ∣ k).filter fun k => ¬ p * q ∣ k := by
    unfold good; rw [hI, Finset.filter_filter]
    apply Finset.filter_congr
    intro k hk
    exact mem_iff p q k hp hq hpq (Finset.mem_Ioc.mp hk).1
  set C := I.filter fun k => p ∣ k ∨ q ∣ k
  have hsplit := Finset.card_filter_add_card_filter_not (s := C) (fun k => p * q ∣ k)
  have hC1 : C.filter (fun k => p * q ∣ k) = I.filter (fun k => p * q ∣ k) := by
    rw [Finset.filter_filter]; apply Finset.filter_congr
    intro k _
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨Or.inl (dvd_trans (dvd_mul_right p q) h), h⟩
  have hpqc : (I.filter fun k => p * q ∣ k).card = 1 := by
    rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.div_self hpos]
  have hU : C = (I.filter fun k => p ∣ k) ∪ (I.filter fun k => q ∣ k) := Finset.filter_or _ _ _
  have hInt : (I.filter fun k => p ∣ k) ∩ (I.filter fun k => q ∣ k) =
      I.filter fun k => p * q ∣ k := by
    rw [← Finset.filter_and]; apply Finset.filter_congr
    intro k _
    constructor
    · exact fun h => Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h.1 h.2
    · exact fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩
  have hu := Finset.card_union_add_card_inter (I.filter fun k => p ∣ k) (I.filter fun k => q ∣ k)
  rw [← hU, hInt, hpqc, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel _ hq.pos] at hu
  rw [hC1, hpqc] at hsplit
  rw [hgood]; omega

lemma bad_card (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (bad (p * q)).card + p + q = p * q + 2 := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (p * q))
    (fun k => 1 < Nat.gcd k (p * q) ∧ Nat.gcd k (p * q) < p * q)
  have hg := good_card p q hp hq hpq
  unfold good at hg; unfold bad
  simp only [Nat.card_Icc] at h
  omega

theorem sol_aux : type_of% @OMA.S_mo_334475_c2.main := by
  refine ⟨good_card, bad_card, ?_, ?_⟩
  · intro p q hp hq _
    have h1 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have h2 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
    constructor <;> field_simp <;> ring
  · intro p q hp hq hpq hle
    have hg := good_card p q hp hq hpq
    have h2 := hp.two_le
    have : (good (p * q)).card ≤ 2 * q := by omega
    calc (good (p * q)).card * p ≤ (2 * q) * p := Nat.mul_le_mul_right p this
      _ = 2 * (p * q) := by ring

end OMA.P334

theorem OMA.solution : type_of% @OMA.S_mo_334475_c2.main := OMA.P334.sol_aux
