import OMAStatements.S_oeis_a365060_c2

-- Upstream: lefttosolve statements/oeis-a365060-c2.lean (declaration OMA.S_oeis_a365060_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof (the argument follows the sketch in review issue #371944 by chalu72; the Lean is our own).
-- With b k = a (k+1) and s_k = sopf (b k): all terms are >= 2 and distinct, so b is injective.
-- Key lemma: if a prime p divides s_k for infinitely many k, every positive multiple x of p is a
-- term (else x is a candidate infinitely often, so b (k+1) <= x infinitely often).
-- Parity: s_k is even infinitely often. Otherwise, from some point on no number above a bound W
-- with even sopf is a term; then late s_k have only prime factors q > W (else q*r, r > W prime,
-- would be an earlier candidate), late terms are q or 2q (3q has even sopf), q is followed by 2q,
-- and the least late 2m forces m, m+2, m+4 all prime, impossible mod 3.
-- So every even number is a term; for an odd prime p, Dirichlet (Nat.forall_exists_prime_gt_and_eq_mod)
-- gives primes r = -2 mod p, and the term 2r has sopf r + 2 divisible by p.

namespace OMA.P_oeis_a365060_c2
open OMA.S_oeis_a365060_c2

/-- `b k = a (k + 1)`, the newest term of `terms k`. -/
noncomputable def b (k : ℕ) : ℕ := (terms k).headD 0

theorem b_zero : b 0 = 2 := rfl

theorem b_succ (k : ℕ) : b (k + 1) = next (terms k) := rfl

theorem mem_terms (k x : ℕ) : x ∈ terms k ↔ ∃ i ≤ k, b i = x := by
  induction k with
  | zero =>
    simp only [terms, List.mem_singleton, Nat.le_zero, exists_eq_left, b_zero]
    exact eq_comm
  | succ k ih =>
    show x ∈ next (terms k) :: terms k ↔ _
    rw [List.mem_cons, ih, ← b_succ]
    constructor
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact ⟨k + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · exact Or.inr ⟨i, by omega, rfl⟩
      · obtain rfl : i = k + 1 := by omega
        exact Or.inl rfl

/-- The candidate set for `b (k + 1)`. -/
def Cand (k : ℕ) : Set ℕ := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ 1 < Nat.gcd m (sopf (b k))}

theorem sopf_ge {x : ℕ} (hx : 2 ≤ x) : 2 ≤ sopf x := by
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
  have hmem : p ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpx, by omega⟩
  show 2 ≤ ∑ p ∈ x.primeFactors, p
  exact hp.two_le.trans (Finset.single_le_sum (f := fun p => p) (fun _ _ => Nat.zero_le _) hmem)

theorem cand_nonempty (k : ℕ) (hk : 2 ≤ b k) : (Cand k).Nonempty := by
  set s := sopf (b k)
  have hs : 2 ≤ s := sopf_ge hk
  set L := (terms k).sum
  refine ⟨s * (L + 1), by positivity, ?_, ?_⟩
  · intro hm
    have h1 := List.le_sum_of_mem hm
    have h2 : L + 1 ≤ s * (L + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · rw [Nat.gcd_mul_right_left]
    omega

theorem b_ge2 : ∀ k, 2 ≤ b k
  | 0 => le_rfl
  | k + 1 => by
    have hm : b (k + 1) ∈ Cand k := Nat.sInf_mem (cand_nonempty k (b_ge2 k))
    obtain ⟨h0, _, h1⟩ := hm
    by_contra h
    have h1' : b (k + 1) = 1 := by omega
    rw [h1', Nat.gcd_one_left] at h1
    omega

theorem b_mem (k : ℕ) : b (k + 1) ∈ Cand k := Nat.sInf_mem (cand_nonempty k (b_ge2 k))

theorem b_le (k m : ℕ) (hm : m ∈ Cand k) : b (k + 1) ≤ m := Nat.sInf_le hm

theorem b_inj : Function.Injective b := by
  have h : ∀ i j, i < j → b i ≠ b j := by
    intro i j hij heq
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have h1 := (b_mem j).2.1
    exact h1 ((mem_terms j _).mpr ⟨i, by omega, heq⟩)
  intro i j hij
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd hij (h i j h')
  · exact h'
  · exact absurd hij.symm (h j i h')

theorem finite_le (B : ℕ) : {n : ℕ | b n ≤ B}.Finite :=
  Set.Finite.preimage (b_inj.injOn) (Set.finite_Iic B)

theorem eventually_gt (B : ℕ) : ∃ N, ∀ n ≥ N, B < b n := by
  obtain ⟨N, hN⟩ := (finite_le B).bddAbove
  exact ⟨N + 1, fun n hn => by
    by_contra h
    have := hN (show n ∈ {n | b n ≤ B} from not_lt.mp h)
    omega⟩

/-- Key lemma: if a prime divides `sopf (b n)` for infinitely many `n`, all its positive
multiples are terms. -/
theorem key (p : ℕ) (hp : p.Prime) (hinf : ∀ N, ∃ n ≥ N, p ∣ sopf (b n)) :
    ∀ x, 0 < x → p ∣ x → ∃ i, b i = x := by
  intro x hx hpx
  by_contra hne
  push_neg at hne
  have hsub : {n | p ∣ sopf (b n)} ⊆ (fun n => n + 1) ⁻¹' {n | b n ≤ x} := by
    intro n hn
    show b (n + 1) ≤ x
    apply b_le
    refine ⟨hx, fun hm => ?_, ?_⟩
    · obtain ⟨i, _, hi⟩ := (mem_terms n x).mp hm
      exact hne i hi
    · have hg : p ∣ Nat.gcd x (sopf (b n)) := Nat.dvd_gcd hpx hn
      have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) hg
      have := hp.two_le
      omega
  have hfin : ((fun n => n + 1) ⁻¹' {n | b n ≤ x}).Finite :=
    Set.Finite.preimage (fun a _ b _ h => by simpa using h) (finite_le x)
  have hinf' : {n | p ∣ sopf (b n)}.Infinite := Set.infinite_of_forall_exists_gt fun N => by
    obtain ⟨n, hn, h⟩ := hinf (N + 1)
    exact ⟨n, h, by omega⟩
  exact hinf' (hfin.subset hsub)

theorem sopf_prime {q : ℕ} (hq : q.Prime) : sopf q = q := by
  simp [sopf, hq.primeFactors]

theorem sopf_mul {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) : sopf (q * r) = q + r := by
  rw [sopf, Nat.primeFactors_mul hq.ne_zero hr.ne_zero, hq.primeFactors, hr.primeFactors]
  rw [show ({q} : Finset ℕ) ∪ {r} = {q, r} by rfl, Finset.sum_pair hqr]

theorem odd_of_prime {q : ℕ} (hq : q.Prime) (h : 2 < q) : Odd q :=
  hq.eq_two_or_odd'.resolve_left (by omega)

/-- Infinitely often `sopf (b n)` is even. -/
theorem even_often : ∀ N, ∃ n ≥ N, 2 ∣ sopf (b n) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨N, hN⟩ := hcon
  set W := max ((Finset.range (N + 1)).sup b) 3 with hW
  have hW3 : 3 ≤ W := le_max_right _ _
  -- F3: a number above `W` with even `sopf` is never a term
  have F3 : ∀ x, W < x → 2 ∣ sopf x → ∀ i, b i ≠ x := by
    intro x hx hev i hi
    rcases Nat.lt_or_ge i (N + 1) with h | h
    · have : b i ≤ (Finset.range (N + 1)).sup b := Finset.le_sup (Finset.mem_range.mpr h)
      have : b i ≤ W := this.trans (le_max_left _ _)
      omega
    · exact hN i (by omega) (hi ▸ hev)
  have F3' : ∀ x, W < x → 2 ∣ sopf x → ∀ n, x ∉ terms n := by
    intro x hx hev n hm
    obtain ⟨i, _, hi⟩ := (mem_terms n x).mp hm
    exact F3 x hx hev i hi
  obtain ⟨r, hrW, hr⟩ := Nat.exists_infinite_primes (W + 1)
  have hr2 : 2 < r := by omega
  obtain ⟨N1, hN1⟩ := eventually_gt (3 * W * r)
  set N2 := max N1 N with hN2
  -- F6: late `sopf` values have only prime factors above `W`
  have F6 : ∀ n ≥ N2, ∀ q, q.Prime → q ∣ sopf (b n) → W < q := by
    intro n hn q hq hqs
    by_contra hle
    push_neg at hle
    have hodd : ¬ 2 ∣ sopf (b n) := hN n (by omega)
    have hq2 : q ≠ 2 := by rintro rfl; exact hodd hqs
    have hqr : q ≠ r := by omega
    have hev : 2 ∣ sopf (q * r) := by
      rw [sopf_mul hq hr hqr]
      exact (even_iff_two_dvd.mp ((odd_of_prime hq (by have := hq.two_le; omega)).add_odd
        (odd_of_prime hr hr2)))
    have hqrW : W < q * r := by nlinarith [hq.two_le]
    have hc : q * r ∈ Cand n := by
      refine ⟨Nat.mul_pos hq.pos hr.pos, F3' _ hqrW hev n, ?_⟩
      have hg : q ∣ Nat.gcd (q * r) (sopf (b n)) := Nat.dvd_gcd (dvd_mul_right _ _) hqs
      have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hq.pos hr.pos)) hg
      have := hq.two_le
      omega
    have h1 := b_le n _ hc
    have h2 := hN1 (n + 1) (by omega)
    have : q * r ≤ 3 * W * r := by nlinarith
    omega
  -- F7: late terms are `q'` or `2 q'` for a prime `q'` dividing the previous `sopf`
  have F7 : ∀ n ≥ N2, ∃ q', q'.Prime ∧ q' ∣ sopf (b n) ∧ W < q' ∧
      (b (n + 1) = q' ∨ b (n + 1) = 2 * q') := by
    intro n hn
    set s := sopf (b n) with hsd
    have hs2 : 2 ≤ s := sopf_ge (b_ge2 n)
    set q := s.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqW : W < q := F6 n hn q hq (Nat.minFac_dvd s)
    have hq3 : q ≠ 3 := by omega
    have hev3 : 2 ∣ sopf (3 * q) := by
      rw [sopf_mul Nat.prime_three hq hq3.symm]
      exact even_iff_two_dvd.mp ((show Odd 3 by decide).add_odd (odd_of_prime hq (by omega)))
    have hc : 3 * q ∈ Cand n := by
      refine ⟨Nat.mul_pos (by norm_num) hq.pos, F3' _ (by omega) hev3 n, ?_⟩
      show 1 < Nat.gcd (3 * q) s
      have hg : q ∣ Nat.gcd (3 * q) s := Nat.dvd_gcd (dvd_mul_left _ _) (Nat.minFac_dvd s)
      have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (by norm_num) hq.pos)) hg
      have := hq.two_le
      omega
    have hle := b_le n _ hc
    obtain ⟨_, _, hg⟩ := b_mem n
    rw [← hsd] at hg
    set y := b (n + 1) with hyd
    obtain ⟨q', hq', hq'd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd y s ≠ 1 by omega)
    have hq'y : q' ∣ y := hq'd.trans (Nat.gcd_dvd_left _ _)
    have hq's : q' ∣ s := hq'd.trans (Nat.gcd_dvd_right _ _)
    have hqq' : q ≤ q' := Nat.minFac_le_of_dvd hq'.two_le hq's
    have hq'W : W < q' := F6 n hn q' hq' hq's
    obtain ⟨t, ht⟩ := hq'y
    have hy2 := b_ge2 (n + 1)
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h, mul_zero] at ht; omega
      · exact h
    have ht3 : t ≤ 3 := by
      by_contra h
      have : q' * 4 ≤ q' * t := Nat.mul_le_mul_left q' (by omega)
      omega
    refine ⟨q', hq', hq's, hq'W, ?_⟩
    rcases (show t = 1 ∨ t = 2 ∨ t = 3 by omega) with h | h | h
    · left; rw [ht, h, mul_one]
    · right; rw [ht, h, mul_comm]
    · exfalso
      have hq'3 : q' ≠ 3 := by omega
      have hev : 2 ∣ sopf (3 * q') := by
        rw [sopf_mul Nat.prime_three hq' hq'3.symm]
        exact even_iff_two_dvd.mp
          ((show Odd 3 by decide).add_odd (odd_of_prime hq' (by omega)))
      exact F3 (3 * q') (by omega) hev (n + 1) (by rw [← hyd, ht, h, mul_comm])
  -- F8: a late prime term `q` is followed by `2 q`
  have F8 : ∀ n ≥ N2, ∀ q, q.Prime → b n = q → b (n + 1) = 2 * q := by
    intro n hn q hq hbn
    obtain ⟨q', hq', hdvd, _, h⟩ := F7 n hn
    rw [hbn, sopf_prime hq] at hdvd
    have : q' = q := (Nat.prime_dvd_prime_iff_eq hq' hq).mp hdvd
    subst this
    rcases h with h | h
    · exact absurd (h.trans hbn.symm) (b_inj.ne (by omega))
    · exact h
  -- F10: a late term `2 m0` is followed (one or two steps on) by `2 q'` with `q' ∣ m0 + 2`
  have F10 : ∀ n ≥ N2, ∀ m0, m0.Prime → W < m0 → b n = 2 * m0 →
      ∃ q', q'.Prime ∧ q' ∣ m0 + 2 ∧ W < q' ∧ ∃ n' ≥ n + 1, b n' = 2 * q' := by
    intro n hn m0 hm0 hm0W hbn
    obtain ⟨q', hq', hdvd, hq'W, h⟩ := F7 n hn
    rw [hbn, sopf_mul Nat.prime_two hm0 (by omega), add_comm] at hdvd
    refine ⟨q', hq', hdvd, hq'W, ?_⟩
    rcases h with h | h
    · exact ⟨n + 2, by omega, F8 (n + 1) (by omega) q' hq' h⟩
    · exact ⟨n + 1, le_rfl, h⟩
  -- a late term of the form `2 m`
  have hex : ∃ m, m.Prime ∧ W < m ∧ ∃ n ≥ N2, b n = 2 * m := by
    obtain ⟨q', hq', _, hq'W, h⟩ := F7 N2 le_rfl
    rcases h with h | h
    · exact ⟨q', hq', hq'W, N2 + 2, by omega, F8 (N2 + 1) (by omega) q' hq' h⟩
    · exact ⟨q', hq', hq'W, N2 + 1, by omega, h⟩
  classical
  set m := Nat.find hex with hm
  obtain ⟨hmp, hmW, n1, hn1, hb1⟩ := Nat.find_spec hex
  rw [← hm] at hmp hmW hb1
  have step : ∀ m0, m0.Prime → W < m0 → (∃ n ≥ N2, b n = 2 * m0) → m ≤ m0 →
      m0 + 2 < 2 * m → (m0 + 2).Prime ∧ ∃ n ≥ N2, b n = 2 * (m0 + 2) := by
    intro m0 hm0 hm0W ⟨n0, hn0, hb0⟩ hmm0 hlt
    obtain ⟨q', hq', hdvd, hq'W, n', hn', hb'⟩ := F10 n0 hn0 m0 hm0 hm0W hb0
    have hmq : m ≤ q' := Nat.find_min' hex ⟨hq', hq'W, n', by omega, hb'⟩
    obtain ⟨c, hc⟩ := hdvd
    have hc1 : c = 1 := by
      rcases Nat.lt_or_ge c 2 with h | h
      · rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0, mul_zero] at hc; omega
        · omega
      · have : q' * 2 ≤ q' * c := Nat.mul_le_mul_left q' h
        omega
    rw [hc1, mul_one] at hc
    rw [hc]
    exact ⟨hq', n', by omega, hb'⟩
  have hm5 : 3 < m := by omega
  have hm4 : m ≠ 4 := by rintro h; rw [h] at hmp; norm_num at hmp
  obtain ⟨hp2, n2, hn2, hb2⟩ := step m hmp hmW ⟨n1, hn1, hb1⟩ le_rfl (by omega)
  obtain ⟨hp4, _⟩ := step (m + 2) hp2 (by omega) ⟨n2, hn2, hb2⟩ (by omega) (by omega)
  have h3 : 3 ∣ m ∨ 3 ∣ m + 2 ∨ 3 ∣ m + 2 + 2 := by omega
  rcases h3 with h | h | h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hmp).mp h; omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp2).mp h; omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp4).mp h; omega

theorem all_appear (x : ℕ) (hx : 2 ≤ x) : ∃ i, b i = x := by
  set p := x.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpx : p ∣ x := Nat.minFac_dvd x
  refine key p hp ?_ x (by omega) hpx
  rcases hp.eq_two_or_odd' with h2 | hodd
  · rw [h2]; exact even_often
  · intro N
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by rintro h; rw [h] at hodd; exact absurd hodd (by decide)
    have hunit : IsUnit (-2 : ZMod p) := by
      rw [isUnit_iff_ne_zero, neg_ne_zero]
      intro h0
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
      rw [ZMod.natCast_eq_zero_iff] at this
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    set B := (Finset.range (N + 1)).sup b
    obtain ⟨r, hrB, hr, hrmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit (B + 2)
    obtain ⟨i, hi⟩ := key 2 Nat.prime_two even_often (2 * r) (Nat.mul_pos (by norm_num) hr.pos) (dvd_mul_right _ _)
    refine ⟨i, ?_, ?_⟩
    · by_contra h
      have : b i ≤ B := Finset.le_sup (Finset.mem_range.mpr (by omega))
      omega
    · rw [hi, sopf_mul Nat.prime_two hr (by omega), ← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [hrmod]
      ring

end OMA.P_oeis_a365060_c2

open OMA.P_oeis_a365060_c2 OMA.S_oeis_a365060_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a365060_c2.main := by
  refine ⟨fun n _ => b_ge2 (n - 1), fun n1 h1 n2 h2 h => ?_, fun x hx => ?_⟩
  · have := b_inj h
    simp only [Set.mem_ofPred_eq] at h1 h2
    omega
  · obtain ⟨i, hi⟩ := all_appear x hx
    exact ⟨i + 1, by simp, hi⟩
