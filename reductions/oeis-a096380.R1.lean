import OMAStatements.S_oeis_a096380
import Mathlib

/-!
Reduction `oeis-a096380.R1` for OEIS A096380 (`a n = p_n + p_{n+1} + p_{n+2} − p_{n+3}`
over consecutive primes; the conjecture is that `a (n+1) < a n` infinitely often).

The target follows from the Maynard–Tao theorem: Banks, Freiberg, Turnage-Butterbaugh,
"Consecutive primes in tuples" (arXiv:1311.7003, 2014) apply it to the tuple `x + 2^j` and
deduce that `a (n+1) < a n` infinitely often.

`H1` is Maynard–Tao for `m = 5` restricted to the family `{Q x + a + 2^j}` (a special case
of the quoted theorem: common linear factor `Q`, distinct constants `a + 2^j`), with
admissibility written out. This is the only unproved input.

`H2` is the sieving residue `(Q, a)`; it is PROVED in this file as `h2_holds` (the
elementary Chinese-remainder part of the paper) and is listed as a hypothesis only because
a reduction has to name at least two of them.

Also proved here: `a (n+1) < a n` ⟺ `2 p_{n+3} < p_n + p_{n+4}` ⟺
`p_{n+4} − p_{n+3} > (p_{n+1} − p_n) + (p_{n+2} − p_{n+1}) + (p_{n+3} − p_{n+2})`; five
consecutive primes are extracted from a window in which all non-`2^j` numbers are
composite; the five exponents of two satisfy `2^{j_5} − 2^{j_4} > 2^{j_4} − 2^{j_1}`; and
the resulting indices are unbounded.
-/

open OMA.S_oeis_a096380

namespace OMA.R_oeis_a096380_R1

/-- Maynard–Tao for `m = 5` on the family `{Q x + a + 2^j}`; admissibility is written
out: for every prime `p` fewer than `p` residue classes `r` meet some `Q r + a + 2^j`. -/
def H1 : Prop :=
  ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ Q a : ℕ, 0 < Q →
    (∀ p : ℕ, p.Prime →
      ((Finset.range p).filter (fun r =>
        0 < ((Finset.Icc 1 k).filter (fun j => (Q * r + a + 2 ^ j) % p = 0)).card)).card < p) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      5 ≤ ((Finset.Icc 1 k).filter (fun j => (Q * n + a + 2 ^ j).Prime)).card

/-- The sieving residue `(Q, a)`: `{Q x + a + 2^j}` is admissible and every `Q n + a + t`
(`n ≥ 1`, `1 ≤ t ≤ 2^k`, `t` no power `2^j`, `1 ≤ j ≤ k`) is composite. Proved in this
file as `h2_holds`; it is kept as a hypothesis only because a reduction needs two of
them. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ Q : ℕ, 0 < Q ∧ ∃ a : ℕ,
    (∀ p : ℕ, p.Prime →
      ((Finset.range p).filter (fun r =>
        0 < ((Finset.Icc 1 k).filter (fun j => (Q * r + a + 2 ^ j) % p = 0)).card)).card < p) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, 1 ≤ t → t ≤ 2 ^ k →
      (∀ j : ℕ, 1 ≤ j → j ≤ k → t ≠ 2 ^ j) → ¬ (Q * n + a + t).Prime

lemma prime_lt_succ {n : ℕ} (hn : 1 ≤ n) : prime n < prime (n + 1) := by
  unfold prime
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)

private lemma prime_mono : Monotone prime := by
  intro m n hmn
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · unfold prime
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · subst hm0
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
    · exact le_of_lt ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega))

private lemma a_succ (n : ℕ) :
    a (n + 1) = ((prime (n + 1) : ℤ) + (prime (n + 2) : ℤ) + (prime (n + 3) : ℤ)) -
      (prime (n + 4) : ℤ) := by
  have e1 : n + 1 + 1 = n + 2 := by omega
  have e2 : n + 1 + 2 = n + 3 := by omega
  have e3 : n + 1 + 3 = n + 4 := by omega
  unfold a
  rw [e1, e2, e3]

private lemma a_succ_lt_iff (n : ℕ) :
    a (n + 1) < a n ↔ 2 * (prime (n + 3) : ℤ) < (prime n : ℤ) + (prime (n + 4) : ℤ) := by
  rw [a_succ]
  unfold a
  push_cast
  omega

private lemma gap_form (n : ℕ) :
    2 * (prime (n + 3) : ℤ) < (prime n : ℤ) + (prime (n + 4) : ℤ) ↔
      (prime (n + 4) : ℤ) - (prime (n + 3) : ℤ) >
        ((prime (n + 1) : ℤ) - (prime n : ℤ)) +
          ((prime (n + 2) : ℤ) - (prime (n + 1) : ℤ)) +
          ((prime (n + 3) : ℤ) - (prime (n + 2) : ℤ)) := by
  omega

/-- Five largest elements of a finset of cardinality at least five. -/
private lemma exists_five_top {P : Finset ℕ} (hP : 5 ≤ P.card) :
    ∃ j : ℕ → ℕ, j 1 ∈ P ∧ j 2 ∈ P ∧ j 3 ∈ P ∧ j 4 ∈ P ∧ j 5 ∈ P ∧
      j 1 < j 2 ∧ j 2 < j 3 ∧ j 3 < j 4 ∧ j 4 < j 5 ∧
      ∀ x ∈ P, j 1 ≤ x → x = j 1 ∨ x = j 2 ∨ x = j 3 ∨ x = j 4 ∨ x = j 5 := by
  have hne : ∀ S : Finset ℕ, 1 ≤ S.card → S.Nonempty := fun S hS =>
    Finset.card_pos.mp (by omega)
  set j5 := P.max' (hne P (by omega)) with hj5
  have hm5 : j5 ∈ P := Finset.max'_mem P _
  have hle5 : ∀ x ∈ P, x ≤ j5 := fun x hx => Finset.le_max' P x hx
  set S4 := P.erase j5 with hS4def
  have hc4 : 4 ≤ S4.card := by rw [hS4def, Finset.card_erase_of_mem hm5]; omega
  set j4 := S4.max' (hne S4 (by omega)) with hj4
  have hm4 : j4 ∈ S4 := Finset.max'_mem S4 _
  have hle4 : ∀ x ∈ S4, x ≤ j4 := fun x hx => Finset.le_max' S4 x hx
  set S3 := S4.erase j4 with hS3def
  have hc3 : 3 ≤ S3.card := by rw [hS3def, Finset.card_erase_of_mem hm4]; omega
  set j3 := S3.max' (hne S3 (by omega)) with hj3
  have hm3 : j3 ∈ S3 := Finset.max'_mem S3 _
  have hle3 : ∀ x ∈ S3, x ≤ j3 := fun x hx => Finset.le_max' S3 x hx
  set S2 := S3.erase j3 with hS2def
  have hc2 : 2 ≤ S2.card := by rw [hS2def, Finset.card_erase_of_mem hm3]; omega
  set j2 := S2.max' (hne S2 (by omega)) with hj2
  have hm2 : j2 ∈ S2 := Finset.max'_mem S2 _
  have hle2 : ∀ x ∈ S2, x ≤ j2 := fun x hx => Finset.le_max' S2 x hx
  set S1 := S2.erase j2 with hS1def
  have hc1 : 1 ≤ S1.card := by rw [hS1def, Finset.card_erase_of_mem hm2]; omega
  set j1 := S1.max' (hne S1 (by omega)) with hj1
  have hm1 : j1 ∈ S1 := Finset.max'_mem S1 _
  have hle1 : ∀ x ∈ S1, x ≤ j1 := fun x hx => Finset.le_max' S1 x hx
  have h45 : j4 < j5 := by
    have h1 : j4 ∈ P := (Finset.mem_erase.mp hm4).2
    have h2 : j4 ≠ j5 := (Finset.mem_erase.mp hm4).1
    exact lt_of_le_of_ne (hle5 j4 h1) h2
  have h34 : j3 < j4 := by
    have h1 : j3 ∈ S4 := (Finset.mem_erase.mp hm3).2
    have h2 : j3 ≠ j4 := (Finset.mem_erase.mp hm3).1
    exact lt_of_le_of_ne (hle4 j3 h1) h2
  have h23 : j2 < j3 := by
    have h1 : j2 ∈ S3 := (Finset.mem_erase.mp hm2).2
    have h2 : j2 ≠ j3 := (Finset.mem_erase.mp hm2).1
    exact lt_of_le_of_ne (hle3 j2 h1) h2
  have h12 : j1 < j2 := by
    have h1 : j1 ∈ S2 := (Finset.mem_erase.mp hm1).2
    have h2 : j1 ≠ j2 := (Finset.mem_erase.mp hm1).1
    exact lt_of_le_of_ne (hle2 j1 h1) h2
  have h4P : j4 ∈ P := (Finset.mem_erase.mp hm4).2
  have h3P : j3 ∈ P := (Finset.mem_erase.mp (Finset.mem_erase.mp hm3).2).2
  have h2P : j2 ∈ P :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hm2).2).2).2
  have h1P : j1 ∈ P :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
      (Finset.mem_erase.mp hm1).2).2).2).2
  refine ⟨fun i => if i = 1 then j1 else if i = 2 then j2 else if i = 3 then j3
    else if i = 4 then j4 else j5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h1P
  · simpa using h2P
  · simpa using h3P
  · simpa using h4P
  · simpa using hm5
  · simpa using h12
  · simpa using h23
  · simpa using h34
  · simpa using h45
  · intro x hx hx1
    have hx5 := hle5 x hx
    rcases eq_or_lt_of_le hx5 with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · have hxS4 : x ∈ S4 := Finset.mem_erase.mpr ⟨fun hh => by rw [hh] at h; exact lt_irrefl _ h, hx⟩
      have hx4 := hle4 x hxS4
      rcases eq_or_lt_of_le hx4 with h4 | h4
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · have hxS3 : x ∈ S3 := Finset.mem_erase.mpr ⟨fun hh => by rw [hh] at h4; exact lt_irrefl _ h4, hxS4⟩
        have hx3 := hle3 x hxS3
        rcases eq_or_lt_of_le hx3 with h3 | h3
        · exact Or.inr (Or.inr (Or.inl h3))
        · have hxS2 : x ∈ S2 := Finset.mem_erase.mpr ⟨fun hh => by rw [hh] at h3; exact lt_irrefl _ h3, hxS3⟩
          have hx2 := hle2 x hxS2
          rcases eq_or_lt_of_le hx2 with h2 | h2
          · exact Or.inr (Or.inl h2)
          · have hxS1 : x ∈ S1 := Finset.mem_erase.mpr ⟨fun hh => by rw [hh] at h2; exact lt_irrefl _ h2, hxS2⟩
            have hx1' := hle1 x hxS1
            have : x = j1 := le_antisymm hx1' hx1
            exact Or.inl this

theorem h2_holds : H2 := by
  intro k hk
  set N0 : ℕ := 2 ^ (k + 1) with hN0def
  have hN0ge : 4 ≤ N0 := by
    have h1 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have h2 : N0 = 2 * 2 ^ k := by rw [hN0def, pow_succ, mul_comm]
    omega
  have hinf : {m : ℕ | m.Prime ∧ N0 < m}.Infinite := by
    have h1 : {p : ℕ | p.Prime}.Infinite := Nat.infinite_setOfPred_prime
    have h2 : ({p : ℕ | p.Prime} \ {m : ℕ | m ≤ N0}).Infinite :=
      h1.diff (Set.finite_le_nat N0)
    refine h2.mono ?_
    intro m hm
    exact ⟨hm.1, not_le.mp hm.2⟩
  let qf : ℕ → ℕ := fun t => Nat.nth (fun m => m.Prime ∧ N0 < m) t
  have hqf : ∀ t, (qf t).Prime ∧ N0 < qf t := fun t => Nat.nth_mem_of_infinite hinf t
  have hqf_mono : StrictMono qf := Nat.nth_strictMono hinf
  let T : Finset ℕ := by
    classical
    exact (Finset.Icc 1 (2 ^ k)).filter (fun t => ∀ j ∈ Finset.Icc 1 k, t ≠ 2 ^ j)
  have hTmem : ∀ t, t ∈ T ↔ 1 ≤ t ∧ t ≤ 2 ^ k ∧ (∀ j, 1 ≤ j → j ≤ k → t ≠ 2 ^ j) := by
    intro t
    simp only [T, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun j hj1 hjk => h3 j ⟨hj1, hjk⟩⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, fun j hj => h3 j hj.1 hj.2⟩
  have hcop : ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 → Nat.Coprime (qf t1) (qf t2) := by
    intro t1 _ t2 _ hne
    rw [Nat.coprime_primes (hqf t1).1 (hqf t2).1]
    intro h
    exact hne (hqf_mono.injective h)
  have hqne : ∀ t ∈ T, qf t ≠ 0 := fun t _ => (hqf t).1.ne_zero
  have hpp : Set.Pairwise (T : Set ℕ) (fun t1 t2 => Nat.Coprime (qf t1) (qf t2)) := by
    intro t1 ht1 t2 ht2 hne
    exact hcop t1 ht1 t2 ht2 hne
  let r0 : ℕ → ℕ := fun t => qf t - t % qf t
  obtain ⟨a, ha⟩ := Nat.chineseRemainderOfFinset r0 qf T hqne hpp
  have hdiv : ∀ t ∈ T, qf t ∣ a + t := by
    intro t ht
    have h := ha t ht
    have h1 : (a + t) ≡ (r0 t + t) [MOD qf t] := h.add_right t
    have h2 : (r0 t + t) ≡ 0 [MOD qf t] := by
      rw [Nat.modEq_zero_iff_dvd]
      have hsplit : qf t * (t / qf t) + t % qf t = t := Nat.div_add_mod t (qf t)
      have hle : t % qf t ≤ qf t := le_of_lt (Nat.mod_lt t (hqf t).1.pos)
      refine ⟨t / qf t + 1, ?_⟩
      have e1 : r0 t + t = qf t + (t - t % qf t) := by unfold r0; omega
      have e2 : t - t % qf t = qf t * (t / qf t) := by omega
      rw [e1, e2]
      ring
    exact Nat.modEq_zero_iff_dvd.mp (h1.trans h2)
  have hQodd : ¬ (2 ∣ ∏ t ∈ T, qf t) := by
    intro h2d
    obtain ⟨t0, -, ht0⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff qf).mp h2d
    have hthis := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hqf t0).1).mp ht0
    have h4 : 4 ≤ qf t0 := le_trans hN0ge (le_of_lt (hqf t0).2)
    omega
  have hQmod : (∏ t ∈ T, qf t) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (∏ t ∈ T, qf t) with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hQodd
    · exact h
  -- unpacking the inner filter
  have unhit : ∀ (r : ℕ) (p : ℕ),
      0 < ((Finset.Icc 1 k).filter (fun j =>
        ((∏ t ∈ T, qf t) * r + a + 2 ^ j) % p = 0)).card →
      ∃ j ∈ Finset.Icc 1 k, ((∏ t ∈ T, qf t) * r + a + 2 ^ j) % p = 0 := by
    intro r p h
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h
    exact ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩
  refine ⟨∏ t ∈ T, qf t, Finset.prod_pos (fun t _ => (hqf t).1.pos), a, ?_, ?_⟩
  · -- admissibility
    intro p hp
    by_cases hpQ : p ∣ ∏ t ∈ T, qf t
    · -- `p = qf t0` divides `Q`: no class is hit
      obtain ⟨t0, ht0, hpt0⟩ := (hp.prime.dvd_finsetProd_iff qf).mp hpQ
      have hpeq : p = qf t0 := (Nat.prime_dvd_prime_iff_eq hp (hqf t0).1).mp hpt0
      have hempty : (Finset.filter (fun r =>
          0 < ((Finset.Icc 1 k).filter (fun j =>
            ((∏ t ∈ T, qf t) * r + a + 2 ^ j) % p = 0)).card) (Finset.range p)) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro r _
        intro hcard
        obtain ⟨j, hj, hmod⟩ := unhit r p hcard
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
        have hdvd : p ∣ (∏ t ∈ T, qf t) * r + a + 2 ^ j := Nat.dvd_of_mod_eq_zero hmod
        have hdvdQr : p ∣ (∏ t ∈ T, qf t) * r := dvd_mul_of_dvd_left hpQ r
        have hdvdA : p ∣ a + t0 := hpeq ▸ hdiv t0 ht0
        have hsum : p ∣ (∏ t ∈ T, qf t) * r + (a + t0) := dvd_add hdvdQr hdvdA
        have hne : t0 ≠ 2 ^ j := ((hTmem t0).mp ht0).2.2 j hj1 hjk
        have hpowlt : 2 ^ k < N0 := by
          have h3 : N0 = 2 * 2 ^ k := by rw [hN0def, pow_succ, mul_comm]
          omega
        have hltp : 2 ^ j < p := by
          rw [hpeq]
          have h1 : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hjk
          have h3 : N0 < qf t0 := (hqf t0).2
          omega
        have hgtp : t0 < p := by
          rw [hpeq]
          have h1 : t0 ≤ 2 ^ k := ((hTmem t0).mp ht0).2.1
          have h3 : N0 < qf t0 := (hqf t0).2
          omega
        rcases lt_or_ge (2 ^ j) t0 with hlt | hge
        · have hsub2 : p ∣ ((∏ t ∈ T, qf t) * r + (a + t0)) -
              ((∏ t ∈ T, qf t) * r + a + 2 ^ j) := Nat.dvd_sub hsum hdvd
          have heq2 : ((∏ t ∈ T, qf t) * r + (a + t0)) -
              ((∏ t ∈ T, qf t) * r + a + 2 ^ j) = t0 - 2 ^ j := by omega
          rw [heq2] at hsub2
          have hle' : p ≤ t0 - 2 ^ j := Nat.le_of_dvd (by omega) hsub2
          have hsub_le : t0 - 2 ^ j ≤ t0 := Nat.sub_le _ _
          omega
        · have hsub1 : p ∣ ((∏ t ∈ T, qf t) * r + a + 2 ^ j) -
              ((∏ t ∈ T, qf t) * r + (a + t0)) := Nat.dvd_sub hdvd hsum
          have heq1 : ((∏ t ∈ T, qf t) * r + a + 2 ^ j) -
              ((∏ t ∈ T, qf t) * r + (a + t0)) = 2 ^ j - t0 := by omega
          rw [heq1] at hsub1
          have hle' : p ≤ 2 ^ j - t0 := Nat.le_of_dvd (by omega) hsub1
          have hsub_le : 2 ^ j - t0 ≤ 2 ^ j := Nat.sub_le _ _
          omega
      rw [hempty]
      simpa using hp.pos
    · -- `p` does not divide `Q`
      by_cases hp2 : p = 2
      · -- parity: only `r ≡ a` mod 2 can be hit
        subst hp2
        have hsub : (Finset.range 2).filter (fun r =>
            0 < ((Finset.Icc 1 k).filter (fun j =>
              ((∏ t ∈ T, qf t) * r + a + 2 ^ j) % 2 = 0)).card) ⊆
            (Finset.range 2).filter (fun r => r % 2 = a % 2) := by
          intro r hr
          rw [Finset.mem_filter] at hr ⊢
          refine ⟨hr.1, ?_⟩
          obtain ⟨j, hj, hmod⟩ := unhit r 2 hr.2
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hQ1 : (∏ t ∈ T, qf t) ≡ 1 [MOD 2] := by
            show (∏ t ∈ T, qf t) % 2 = 1 % 2
            rw [hQmod]
          have h2jc : 2 ^ j ≡ 0 [MOD 2] := by
            rw [Nat.modEq_zero_iff_dvd]
            obtain ⟨m, hm⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
            rw [hm, pow_succ]
            exact dvd_mul_left 2 (2 ^ m)
          have hstep1 : ((∏ t ∈ T, qf t) * r + a + 2 ^ j) % 2 = (r + a) % 2 := by
            have e1 : (∏ t ∈ T, qf t) * r ≡ 1 * r [MOD 2] :=
              hQ1.mul_right r
            have e2 : (∏ t ∈ T, qf t) * r + a + 2 ^ j ≡ 1 * r + a + 0 [MOD 2] :=
              (e1.add (Nat.ModEq.refl a)).add h2jc
            have e3 : (1 : ℕ) * r + a + 0 = r + a := by ring
            rw [e3] at e2
            exact e2
          rw [hstep1] at hmod
          omega
        have hsub2 : (Finset.range 2).filter (fun r => r % 2 = a % 2) ⊆ {a % 2} := by
          intro r hr
          rw [Finset.mem_filter] at hr
          rw [Finset.mem_singleton]
          have hr1 : r < 2 := Finset.mem_range.mp hr.1
          have hr2 : r % 2 = a % 2 := hr.2
          have hr' : r = r % 2 := (Nat.mod_eq_of_lt hr1).symm
          rw [hr', hr2]
        have hcard1 : ((Finset.range 2).filter (fun r => r % 2 = a % 2)).card ≤ 1 := by
          calc ((Finset.range 2).filter (fun r => r % 2 = a % 2)).card
              ≤ ({a % 2} : Finset ℕ).card := Finset.card_le_card hsub2
            _ = 1 := Finset.card_singleton _
        have := Finset.card_le_card hsub
        omega
      · -- `p` odd: the bad residues inject into `{x < p | x ≠ 0}`
        have hinj : Set.InjOn (fun r => ((∏ t ∈ T, qf t) * r + a) % p)
            (((Finset.range p).filter (fun r =>
              0 < ((Finset.Icc 1 k).filter (fun j =>
                ((∏ t ∈ T, qf t) * r + a + 2 ^ j) % p = 0)).card) : Finset ℕ) : Set ℕ) := by
          intro r1 hr1 r2 hr2 heq
          have hr1' : r1 < p := Finset.mem_range.mp (Finset.mem_filter.mp hr1).1
          have hr2' : r2 < p := Finset.mem_range.mp (Finset.mem_filter.mp hr2).1
          have h2 : (∏ t ∈ T, qf t) * r1 ≡ (∏ t ∈ T, qf t) * r2 [MOD p] :=
            Nat.ModEq.add_right_cancel' a heq
          rcases le_total r1 r2 with hle | hle
          · have hd : p ∣ (∏ t ∈ T, qf t) * r2 - (∏ t ∈ T, qf t) * r1 := h2.dvd'
            have hsubr : (∏ t ∈ T, qf t) * r2 - (∏ t ∈ T, qf t) * r1 =
                (∏ t ∈ T, qf t) * (r2 - r1) := by
              rw [Nat.mul_sub_left_distrib]
            rw [hsubr] at hd
            rcases hp.dvd_mul.mp hd with h | h
            · exact absurd h hpQ
            · have hlt : r2 - r1 < p := by omega
              have := Nat.eq_zero_of_dvd_of_lt h hlt
              omega
          · have hd : p ∣ (∏ t ∈ T, qf t) * r1 - (∏ t ∈ T, qf t) * r2 := h2.symm.dvd'
            have hsubr : (∏ t ∈ T, qf t) * r1 - (∏ t ∈ T, qf t) * r2 =
                (∏ t ∈ T, qf t) * (r1 - r2) := by
              rw [Nat.mul_sub_left_distrib]
            rw [hsubr] at hd
            rcases hp.dvd_mul.mp hd with h | h
            · exact absurd h hpQ
            · have hlt : r1 - r2 < p := by omega
              have := Nat.eq_zero_of_dvd_of_lt h hlt
              omega
        have himg : Finset.image (fun r => ((∏ t ∈ T, qf t) * r + a) % p)
            ((Finset.range p).filter (fun r =>
              0 < ((Finset.Icc 1 k).filter (fun j =>
                ((∏ t ∈ T, qf t) * r + a + 2 ^ j) % p = 0)).card)) ⊆
            (Finset.range p).erase 0 := by
          intro x hx
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
          have hrS := hr
          rw [Finset.mem_filter] at hrS
          obtain ⟨j, hj, hmod⟩ := unhit r p hrS.2
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)⟩
          intro h0
          have hd1 : p ∣ (∏ t ∈ T, qf t) * r + a := Nat.dvd_of_mod_eq_zero h0
          have hd2 : p ∣ (∏ t ∈ T, qf t) * r + a + 2 ^ j := Nat.dvd_of_mod_eq_zero hmod
          have hds := Nat.dvd_sub hd2 hd1
          have heq : ((∏ t ∈ T, qf t) * r + a + 2 ^ j) - ((∏ t ∈ T, qf t) * r + a) =
              2 ^ j := Nat.add_sub_cancel_left ((∏ t ∈ T, qf t) * r + a) (2 ^ j)
          rw [heq] at hds
          have hdvd2 : p ∣ 2 := hp.dvd_of_dvd_pow hds
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd2)
        set S := (Finset.range p).filter (fun r =>
          0 < ((Finset.Icc 1 k).filter (fun j =>
            ((∏ t ∈ T, qf t) * r + a + 2 ^ j) % p = 0)).card) with hSdef
        calc S.card = (Finset.image (fun r => ((∏ t ∈ T, qf t) * r + a) % p) S).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((Finset.range p).erase 0).card := Finset.card_le_card himg
          _ = p - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos), Finset.card_range]
          _ < p := by have := hp.two_le; omega
  · -- compositeness in the window
    intro n hn t ht1 htk htnp
    have htT : t ∈ T := (hTmem t).mpr ⟨ht1, htk, htnp⟩
    have hd1 : qf t ∣ ∏ t' ∈ T, qf t' := Finset.dvd_prod_of_mem qf htT
    have hd2 : qf t ∣ a + t := hdiv t htT
    have hdvd : qf t ∣ (∏ t' ∈ T, qf t') * n + a + t := by
      have hre : (∏ t' ∈ T, qf t') * n + a + t = (∏ t' ∈ T, qf t') * n + (a + t) := by omega
      rw [hre]
      exact dvd_add (dvd_mul_of_dvd_left hd1 n) hd2
    have hgt : qf t < (∏ t' ∈ T, qf t') * n + a + t := by
      have hprod : qf t ≤ ∏ t' ∈ T, qf t' :=
        Finset.single_le_prod' (f := qf) (fun t' _ => (hqf t').1.pos) htT
      have hmul : (∏ t' ∈ T, qf t') * 1 ≤ (∏ t' ∈ T, qf t') * n :=
        Nat.mul_le_mul_left _ hn
      omega
    intro hpM
    have hcases := hpM.eq_one_or_self_of_dvd (qf t) hdvd
    have hgt1 : 1 < qf t := (hqf t).1.one_lt
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a096380.main := by
  intro h1 h2
  obtain ⟨k0, hk0⟩ := h1
  set k := max k0 1 with hkdef
  have hk1 : 1 ≤ k := le_max_right _ _
  have hk0' : k0 ≤ k := le_max_left _ _
  obtain ⟨Q, hQ, a, hadm, hcomp⟩ := h2 k hk1
  have hinf : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      5 ≤ ((Finset.Icc 1 k).filter (fun j => (Q * n + a + 2 ^ j).Prime)).card :=
    fun N => hk0 k hk0' Q a hQ hadm N
  rw [Set.infinite_iff_exists_gt]
  intro M
  obtain ⟨n0, hn0, hcard⟩ := hinf (prime M + 1)
  set P := (Finset.Icc 1 k).filter (fun j => (Q * n0 + a + 2 ^ j).Prime) with hPdef
  have hP5 : 5 ≤ P.card := hcard
  obtain ⟨j, hj1, hj2, hj3, hj4, hj5, h12, h23, h34, h45, htop⟩ := exists_five_top hP5
  have hjP : ∀ i, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 → j i ∈ P := by
    intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hjle : ∀ i, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 → j i ≤ k := by
    intro i hi
    have hmem := hjP i hi
    rw [hPdef, Finset.mem_filter] at hmem
    exact (Finset.mem_Icc.mp hmem.1).2
  have hjge : ∀ i, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 → 1 ≤ j i := by
    intro i hi
    have hmem := hjP i hi
    rw [hPdef, Finset.mem_filter] at hmem
    exact (Finset.mem_Icc.mp hmem.1).1
  have hjprime : ∀ i, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 →
      (Q * n0 + a + 2 ^ (j i)).Prime := by
    intro i hi
    have hmem := hjP i hi
    rw [hPdef, Finset.mem_filter] at hmem
    exact hmem.2
  -- every prime in the window sits at a power `2^jj` with `jj in P`
  have hwin : ∀ x : ℕ, Q * n0 + a + 1 ≤ x → x ≤ Q * n0 + a + 2 ^ k → x.Prime →
      ∃ jj ∈ P, x = Q * n0 + a + 2 ^ jj := by
    intro x hx1 hx2 hxp
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hx1
    set t := u + 1 with htdef
    have hxeq : x = Q * n0 + a + t := by omega
    have ht1 : 1 ≤ t := by omega
    have htk : t ≤ 2 ^ k := by omega
    by_cases hpow : ∃ jj ∈ Finset.Icc 1 k, t = 2 ^ jj
    · obtain ⟨jj, hj, h3⟩ := hpow
      refine ⟨jj, ?_, ?_⟩
      · rw [hPdef, Finset.mem_filter]
        exact ⟨hj, by rw [← h3, ← hxeq]; exact hxp⟩
      · rw [← h3]; exact hxeq
    · exfalso
      push_neg at hpow
      exact absurd (hxeq ▸ hxp)
        (hcomp n0 (by omega) t ht1 htk (fun j hj1 hjk heq => hpow j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩) heq))
  -- the five numbers, in increasing order, are consecutive primes
  obtain ⟨idx, hidx⟩ := Nat.subset_range_nth (p := Nat.Prime) (hjprime 1 (Or.inl rfl))
  set n' := idx + 1 with hn'def
  have hstart : prime n' = Q * n0 + a + 2 ^ (j 1) := by
    have : prime n' = Nat.nth Nat.Prime idx := by
      unfold prime
      rw [hn'def]
      norm_num
    rw [this]
    exact hidx
  have hmono : ∀ a b : ℕ, (a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) →
      (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) → a ≤ b → j a ≤ j b := by
    intro a b ha hb hab
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> omega
  have hstrict : ∀ a b : ℕ, (a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) →
      (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) → a < b → j a < j b := by
    intro a b ha hb hab
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> omega
  have hstep : ∀ m : ℕ, m ≤ 4 → prime (n' + m) = Q * n0 + a + 2 ^ (j (m + 1)) := by
    intro m hm
    induction m with
    | zero =>
      simpa using hstart
    | succ m ih =>
      have ihm : prime (n' + m) = Q * n0 + a + 2 ^ (j (m + 1)) := ih (by omega)
      have hlt := prime_lt_succ (n := n' + m) (by omega)
      rw [show n' + m + 1 = n' + (m + 1) by omega] at hlt
      set q := prime (n' + (m + 1)) with hqdef
      have hqprime : q.Prime := Nat.prime_nth_prime (n' + (m + 1) - 1)
      have hqgt : q > Q * n0 + a + 2 ^ (j (m + 1)) := by rw [← ihm]; exact hlt
      have hqle : q ≤ Q * n0 + a + 2 ^ (j (m + 2)) := by
        obtain ⟨idx2, hidx2⟩ := Nat.subset_range_nth (p := Nat.Prime)
          (hjprime (m + 2) (by omega))
        have hprime2 : prime (idx2 + 1) = Q * n0 + a + 2 ^ (j (m + 2)) := by
          have h : prime (idx2 + 1) = Nat.nth Nat.Prime idx2 := by unfold prime; norm_num
          rw [h]; exact hidx2
        have hidx2gt : n' + m < idx2 + 1 := by
          have hpow2 : 2 ^ (j (m + 1)) < 2 ^ (j (m + 2)) :=
            Nat.pow_lt_pow_right (by norm_num)
              (hstrict (m + 1) (m + 2) (by omega) (by omega) (by omega))
          by_contra hle'
          push_neg at hle'
          have hle2 : prime (idx2 + 1) ≤ prime (n' + m) := prime_mono hle'
          rw [hprime2] at hle2
          omega
        have hge := prime_mono (show n' + (m + 1) ≤ idx2 + 1 by omega)
        rw [hprime2] at hge
        exact hge
      by_cases heq : q = Q * n0 + a + 2 ^ (j (m + 2))
      · exact heq
      exfalso
      have hqlt : q < Q * n0 + a + 2 ^ (j (m + 2)) := lt_of_le_of_ne hqle heq
      have hlow : Q * n0 + a + 1 ≤ q := by
        have hj1 := hjge (m + 1) (by omega)
        have hjle1 : j 1 ≤ j (m + 1) :=
          hmono 1 (m + 1) (Or.inl rfl) (by omega) (by omega)
        have hp1 : 0 < 2 ^ (j 1) := by positivity
        have hp2 : 2 ^ (j 1) ≤ 2 ^ (j (m + 1)) := Nat.pow_le_pow_right (by norm_num) hjle1
        omega
      have hhigh : q ≤ Q * n0 + a + 2 ^ k := by
        have hjk : j (m + 2) ≤ k := hjle (m + 2) (by omega)
        have hp : 2 ^ (j (m + 2)) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hjk
        omega
      obtain ⟨jj, hjP, hqeq⟩ := hwin q hlow hhigh hqprime
      have hj1le : j 1 ≤ jj := by
        by_contra hlt1
        push_neg at hlt1
        have h1 : 2 ^ jj < 2 ^ (j 1) := Nat.pow_lt_pow_right (by norm_num) hlt1
        have h2 : 2 ^ (j 1) ≤ 2 ^ (j (m + 1)) := Nat.pow_le_pow_right (by norm_num)
          (hmono 1 (m + 1) (Or.inl rfl) (by omega) (by omega))
        omega
      have hkey : ∀ i : ℕ, (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) → jj = j i → False := by
        intro i hi hji
        rw [hji] at hqeq
        have hgti : 2 ^ (j (m + 1)) < 2 ^ (j i) := by omega
        have hlti : 2 ^ (j i) < 2 ^ (j (m + 2)) := by omega
        have hg1 : j (m + 1) < j i := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hgti
        have hg2 : j i < j (m + 2) := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlti
        have hc1 : m + 1 < i := by
          by_contra hc
          push_neg at hc
          have := hmono i (m + 1) hi (by omega) hc
          omega
        have hc2 : i < m + 2 := by
          by_contra hc
          push_neg at hc
          have := hmono (m + 2) i (by omega) hi hc
          omega
        omega
      rcases htop jj hjP hj1le with h | h | h | h | h
      · exact absurd h (hkey 1 (Or.inl rfl))
      · exact absurd h (hkey 2 (by omega))
      · exact absurd h (hkey 3 (by omega))
      · exact absurd h (hkey 4 (by omega))
      · exact absurd h (hkey 5 (by omega))
  -- the gap inequality
  have hgap : (prime (n' + 4) : ℤ) - (prime (n' + 3) : ℤ) >
      ((prime (n' + 1) : ℤ) - (prime n' : ℤ)) +
        ((prime (n' + 2) : ℤ) - (prime (n' + 1) : ℤ)) +
        ((prime (n' + 3) : ℤ) - (prime (n' + 2) : ℤ)) := by
    have hpow : 2 * 2 ^ (j 4) ≤ 2 ^ (j 5) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have e0 : (prime n' : ℤ) = ((Q * n0 : ℕ) : ℤ) + (a : ℤ) + ((2 ^ (j 1) : ℕ) : ℤ) := by
      have h : prime n' = Q * n0 + a + 2 ^ (j 1) := by simpa using hstep 0 (by omega)
      rw [h, Nat.cast_add, Nat.cast_add]
    have e1 : (prime (n' + 1) : ℤ) = ((Q * n0 : ℕ) : ℤ) + (a : ℤ) + ((2 ^ (j 2) : ℕ) : ℤ) := by
      have h : prime (n' + 1) = Q * n0 + a + 2 ^ (j 2) := by simpa using hstep 1 (by omega)
      rw [h, Nat.cast_add, Nat.cast_add]
    have e2 : (prime (n' + 2) : ℤ) = ((Q * n0 : ℕ) : ℤ) + (a : ℤ) + ((2 ^ (j 3) : ℕ) : ℤ) := by
      have h : prime (n' + 2) = Q * n0 + a + 2 ^ (j 3) := by simpa using hstep 2 (by omega)
      rw [h, Nat.cast_add, Nat.cast_add]
    have e3 : (prime (n' + 3) : ℤ) = ((Q * n0 : ℕ) : ℤ) + (a : ℤ) + ((2 ^ (j 4) : ℕ) : ℤ) := by
      have h : prime (n' + 3) = Q * n0 + a + 2 ^ (j 4) := by simpa using hstep 3 (by omega)
      rw [h, Nat.cast_add, Nat.cast_add]
    have e4 : (prime (n' + 4) : ℤ) = ((Q * n0 : ℕ) : ℤ) + (a : ℤ) + ((2 ^ (j 5) : ℕ) : ℤ) := by
      have h : prime (n' + 4) = Q * n0 + a + 2 ^ (j 5) := by simpa using hstep 4 (by omega)
      rw [h, Nat.cast_add, Nat.cast_add]
    rw [e0, e1, e2, e3, e4]
    have hpowZ : (2 : ℤ) * (2 ^ (j 4) : ℕ) ≤ (2 ^ (j 5) : ℕ) := by exact_mod_cast hpow
    have hposZ : (0 : ℤ) < (2 ^ (j 1) : ℕ) := by positivity
    omega
  refine ⟨n', ⟨?_, ?_⟩, ?_⟩
  · -- 1 ≤ n'
    have h1 : 2 ≤ prime n' := (Nat.prime_nth_prime (n' - 1)).two_le
    have h2 : prime 0 = 2 := by
      unfold prime
      norm_num
    rcases Nat.eq_zero_or_pos n' with h0' | hpos'
    · rw [h0'] at h1
      have : prime n' = prime 0 := by rw [h0']
      omega
    · exact hpos'
  · rw [a_succ_lt_iff n']
    exact (gap_form n').mpr hgap
  · -- M < n'
    by_contra hle'
    push_neg at hle'
    have h1 : prime n' ≤ prime M := prime_mono hle'
    have h2 : prime M + 1 ≤ Q * n0 + a + 2 ^ (j 1) := by
      have h3 : 0 < 2 ^ (j 1) := by positivity
      have h4 : n0 ≤ Q * n0 := by
        calc n0 = 1 * n0 := (one_mul n0).symm
          _ ≤ Q * n0 := Nat.mul_le_mul_right n0 (by omega)
      omega
    omega

end OMA.R_oeis_a096380_R1
