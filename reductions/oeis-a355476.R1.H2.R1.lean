import OMAReductions.R_oeis_a355476_R1

-- Reduction oeis-a355476.R1.H2.R1 of step oeis-a355476.R1.H2
-- Credit: @HoganV

/-!
# A factorial barrier to skipping a prime in A355476

If a prime `q` occurs with a smaller prime `p` still absent, trace back
from the prime power `r^(q-1)` immediately before `q`. A repeat move along
this tower cannot jump over exponent `p-1`, since that multiplier would
already have been used. The jump must come from a divisor count `r^b`
with `p ≤ b`. This is a much more expensive way to enter the tower.

The arithmetic estimate applies to any positive integer `x`:
if `r^b` divides its divisor count, then `((b+1)!)^(r-1) ≤ x`.
Extract distinct factors `l^(r^j)` for each prime `l` of `x` and each
`j` below the `r`-adic valuation of `1 + v_l(x)`. The product of these
factors raised to `r-1` still divides `x`.
-/

namespace OMA.R_oeis_a355476_R1_H2_R1

open OMA.S_oeis_a355476 Finset

-- Adapted to factors at least two.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c877318352d1c449234ba7ce3b982978bbf6b44/reductions/Erdos890.erdos_890.parts.b.R1.lean#L129-L147 (via LTS Wiki)
lemma distinct_cost (s : Finset ℕ) : (∀ x ∈ s, 1 < x) →
    (s.card + 1).factorial ≤ ∏ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro h
    have hnot : a ∉ s := fun he => lt_irrefl a (ha a he)
    have hi := ih (fun x hx => h x (mem_insert_of_mem hx))
    have hc : s.card + 1 + 1 ≤ a := by
      have hs : insert a s ⊆ Icc 2 a := by
        intro x hx
        rw [mem_Icc]
        refine ⟨h x hx, ?_⟩
        rcases mem_insert.mp hx with rfl | hx'
        · exact le_rfl
        · exact (ha x hx').le
      have := card_le_card hs
      rw [card_insert_of_notMem hnot, Nat.card_Icc] at this
      omega
    rw [card_insert_of_notMem hnot, prod_insert hnot, Nat.factorial_succ (s.card+1)]
    exact Nat.mul_le_mul hc hi

lemma geometric_product (l r m : ℕ) (hr : r.Prime) :
    (∏ j ∈ range m, l ^ (r ^ j)) ^ (r-1) = l ^ (r^m-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, mul_pow, ih, ← pow_mul, ← pow_add]
    congr 1
    rw [Nat.mul_sub, mul_one, pow_succ]
    have := Nat.pow_pos hr.pos (n := m)
    have := Nat.le_mul_of_pos_right (r^m) hr.pos
    omega

lemma tau_lower {x : ℕ} (hx : 1 < x) : 1 < x.divisors.card := by
  have hs : ({1,x} : Finset ℕ) ⊆ x.divisors := by
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact Nat.one_mem_divisors.mpr (by omega)
    · rw [mem_singleton.mp h]
      exact Nat.mem_divisors_self _ (by omega)
  have hc := card_le_card hs
  rw [card_pair hx.ne] at hc
  omega

lemma tau_prime_pow {l : ℕ} (hl : l.Prime) (d : ℕ) :
    (l^d).divisors.card = d + 1 := by simp [Nat.divisors_prime_pow hl]

/-- The distinct factors can be extracted simultaneously, also when
different primes of `x` contribute to the same valuation of `τ(x)`. -/
lemma extract_factors (r : ℕ) (hr : r.Prime) (x : ℕ) (hx : 0 < x) :
    ∃ s : Finset ℕ, s.card = x.divisors.card.factorization r ∧
      (∀ z ∈ s, 1 < z) ∧ (∏ z ∈ s, z) ^ (r-1) ∣ x := by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨∅, by simp, by simp, by simp⟩
  | prime_pow l k hl _ =>
    let m := (k+1).factorization r
    let f := fun j : ℕ => l ^ (r ^ j)
    have hfi : Function.Injective f :=
      (Nat.pow_right_injective hl.two_le).comp (Nat.pow_right_injective hr.two_le)
    refine ⟨(range m).image f, ?_, ?_, ?_⟩
    · rw [card_image_of_injective _ hfi, card_range, tau_prime_pow hl]
    · intro z hz
      obtain ⟨j, _, rfl⟩ := mem_image.mp hz
      exact Nat.one_lt_pow (Nat.pow_pos hr.pos).ne' hl.one_lt
    · rw [prod_image hfi.injOn]
      change (∏ j ∈ range m, l ^ (r ^ j)) ^ (r-1) ∣ l ^ k
      rw [geometric_product l r m hr]
      have hle : r ^ m ≤ k+1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)
      exact Nat.pow_dvd_pow _ (by omega)
  | coprime u v hu hv huv ihu ihv =>
    obtain ⟨s, hs, hsp, hsu⟩ := ihu (by omega)
    obtain ⟨t, ht, htp, htv⟩ := ihv (by omega)
    have dis : Disjoint s t := by
      apply disjoint_left.mpr
      intro z hz hzt
      have hpow : r-1 ≠ 0 := by have := hr.two_le; omega
      have hzu : z ∣ u :=
        (dvd_prod_of_mem (fun i => i) hz).trans ((dvd_pow_self _ hpow).trans hsu)
      have hzv : z ∣ v :=
        (dvd_prod_of_mem (fun i => i) hzt).trans ((dvd_pow_self _ hpow).trans htv)
      have h := Nat.dvd_gcd hzu hzv
      rw [huv.gcd_eq_one, Nat.dvd_one] at h
      exact (hsp z hz).ne h.symm
    refine ⟨s ∪ t, ?_, ?_, ?_⟩
    · have huc := tau_lower hu
      have hvc := tau_lower hv
      rw [card_union_of_disjoint dis, hs, ht, huv.card_divisors_mul,
        Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
    · intro z hz
      exact (mem_union.mp hz).elim (hsp z) (htp z)
    · rw [prod_union dis, mul_pow]
      exact Nat.mul_dvd_mul hsu htv

lemma valuation_cost {x r b : ℕ} (hx : 0 < x) (hr : r.Prime)
    (hb : r^b ∣ x.divisors.card) : (b+1).factorial ^ (r-1) ≤ x := by
  obtain ⟨s, hs, hsp, hd⟩ := extract_factors r hr x hx
  have hpos : 0 < x.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hx.ne'⟩
  have hle : b ≤ s.card := hs.symm ▸ (hr.pow_dvd_iff_le_factorization hpos.ne').mp hb
  have hc := (Nat.factorial_le (Nat.succ_le_succ hle)).trans (distinct_cost s hsp)
  exact (Nat.pow_le_pow_left hc _).trans (Nat.le_of_dvd hx hd)

/-- A prime divisor count has only one contributing prime. -/
lemma prime_tau {x q : ℕ} (hx : 1 < x) (hq : q.Prime) (h : x.divisors.card = q) :
    ∃ r : ℕ, r.Prime ∧ x = r^(q-1) := by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero | one => omega
  | prime_pow l k hl _ =>
    rw [tau_prime_pow hl] at h
    exact ⟨l, hl, by rw [← h, Nat.add_sub_cancel]⟩
  | coprime u v hu hv huv _ _ =>
    rw [← h, huv.card_divisors_mul, Nat.prime_mul_iff] at hq
    have := tau_lower hu
    have := tau_lower hv
    rcases hq with ⟨_, he⟩ | ⟨_, he⟩ <;> omega

/-! ## Ranks and crossings of an exponent

Use zero-based indices internally: the current value of `terms n` is
`a (n+1)`. The intermediate-multiplier observation is from the A355476
desk note of 2026-12-15 by @PythonProgrammer77. The prime predecessor
characterization is also used in PR #222265.
-/

lemma rule (n : ℕ) :
    a (n+2) = if (terms n).count (a (n+1)) = 1 then (a (n+1)).divisors.card
      else (terms n).count (a (n+1)) * a (n+1) := by
  cases n <;> rfl

lemma current_count (n : ℕ) : 0 < (terms n).count (a (n+1)) := by
  apply List.count_pos_iff.mpr
  cases n with
  | zero => exact List.mem_cons_self
  | succ n => exact List.mem_cons_self

lemma large (n : ℕ) : 2 ≤ a (n+3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 2 ≤ a ((n+2)+2)
    rw [rule]
    split
    · exact tau_lower ih
    · exact ih.trans (Nat.le_mul_of_pos_left _ (current_count _))

lemma positive (n : ℕ) : 0 < a (n+1) := by
  match n with
  | 0 | 1 => decide
  | m+2 => exact lt_of_lt_of_le (by decide : 0 < 2) (large m)

-- Rank interpolation, adapted from prefix counts to the reversed lists.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c877318352d1c449234ba7ce3b982978bbf6b44/reductions/oeis-a353960.R2.lean#L99-L112 (via LTS Wiki)
lemma rank_hit {x k n : ℕ} (hk : 0 < k) (hc : k ≤ (terms n).count x) :
    ∃ i ≤ n, a (i+1) = x ∧ (terms i).count x = k := by
  induction n with
  | zero =>
    by_cases h : 1 = x
    · subst x
      have h1 : (terms 0).count 1 = 1 := by decide
      exact ⟨0, le_rfl, rfl, by omega⟩
    · rw [terms, List.count_cons_of_ne h, List.count_nil] at hc
      omega
  | succ n ih =>
    by_cases ho : k ≤ (terms n).count x
    · obtain ⟨i, hi, hx, he⟩ := ih ho
      exact ⟨i, by omega, hx, he⟩
    have hs : terms (n+1) = a (n+2) :: terms n := rfl
    by_cases he : a (n+2) = x
    · refine ⟨n+1, le_rfl, he, ?_⟩
      rw [hs, he, List.count_cons_self] at hc ⊢
      omega
    · rw [hs, List.count_cons_of_ne he] at hc
      omega

/-- Whatever happens on a later visit, the first visit already produced
the divisor count of this label. -/
lemma first_output (n : ℕ) :
    ∃ i ≤ n, a (i+2) = (a (n+1)).divisors.card := by
  obtain ⟨i, hi, he, hc⟩ := rank_hit (by decide : 0 < 1) (current_count n)
  exact ⟨i, hi, by rw [rule, he, if_pos hc]⟩

lemma intermediate {n k : ℕ} (hk : 1 < k) (hlt : k < (terms n).count (a (n+1))) :
    ∃ i < n, a (i+2) = k * a (n+1) := by
  obtain ⟨i, hi, he, hc⟩ := rank_hit (by omega : 0 < k) hlt.le
  have hi' : i < n := hi.lt_of_ne (by rintro rfl; omega)
  refine ⟨i, hi', ?_⟩
  rw [rule, he, hc, if_neg hk.ne']

/-- To get past exponent `d` without hitting it in this base, some
earlier first departure must have produced a power with exponent `> d`.
In particular the factorial barrier is witnessed inside the prefix. -/
lemma tower {r d n e : ℕ} (hr : r.Prime) (hd : 0 < d) (he : d ≤ e)
    (hit : a (n+1) = r^e) :
    (∃ i ≤ n, a (i+1) = r^d) ∨
    ∃ i < n, r^(d+1) ∣ (a (i+1)).divisors.card ∧
      (d+2).factorial ^ (r-1) ≤ a (i+1) := by
  induction n generalizing e with
  | zero =>
    have h1 : a 1 = 1 := rfl
    have hbig := Nat.one_lt_pow (by omega : e ≠ 0) hr.one_lt
    exact (hbig.ne (h1.symm.trans hit)).elim
  | succ n ih =>
    by_cases hde : d = e
    · exact Or.inl ⟨n+1, le_rfl, hde.symm ▸ hit⟩
    rw [rule n] at hit
    split at hit
    · have dvd : r^(d+1) ∣ (a (n+1)).divisors.card := by
        rw [hit]
        exact Nat.pow_dvd_pow _ (by omega)
      exact Or.inr ⟨n, by omega, dvd, valuation_cost (positive n) hr dvd⟩
    · have hdiv : a (n+1) ∣ r^e := hit ▸ dvd_mul_left _ _
      obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hr).mp hdiv
      by_cases hdb : d ≤ b
      · rcases ih hdb hb with ⟨i, hi, hi'⟩ | ⟨i, hi, hi'⟩
        · exact Or.inl ⟨i, by omega, hi'⟩
        · exact Or.inr ⟨i, by omega, hi'⟩
      have hmul : r^(d-b) * a (n+1) = r^d := by
        rw [hb, ← pow_add, Nat.sub_add_cancel (by omega)]
      have hlt : r^(d-b) < (terms n).count (a (n+1)) := by
        apply (Nat.mul_lt_mul_right (positive n)).mp
        rw [hmul, hit]
        exact Nat.pow_lt_pow_right hr.one_lt (by omega)
      obtain ⟨i, hi, hi'⟩ := intermediate (Nat.one_lt_pow (by omega) hr.one_lt) hlt
      exact Or.inl ⟨i+1, by omega, hi'.trans hmul⟩

/-- A high exponent in *any* base suffices unless there was already
an expensive divisor-count arrival. -/
lemma exponent_crossing {p r n e : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hn : 1 ≤ n) (he : p-1 ≤ e) (hit : a n = r^e) :
    (∃ i, 1 ≤ i ∧ i ≤ n+1 ∧ a i = p) ∨
    ∃ i, 1 ≤ i ∧ i < n ∧ r^p ∣ (a i).divisors.card ∧
      (p+1).factorial ^ (r-1) ≤ a i := by
  have hp2 := hp.two_le
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  rcases tower hr (by omega : 0 < p-1) he hit with
    ⟨i, hi, hi'⟩ | ⟨i, hi, hd, hl⟩
  · obtain ⟨t, ht, ho⟩ := first_output i
    rw [hi', tau_prime_pow hr, Nat.sub_add_cancel hp.pos] at ho
    exact Or.inl ⟨t+2, by omega, by omega, ho⟩
  · rw [Nat.sub_add_cancel hp.pos] at hd
    rw [show p-1+2 = p+1 by omega] at hl
    exact Or.inr ⟨i+1, by omega, by omega, hd, hl⟩

/-- This is uniform in the base of the power which generated `q`; it
does not assume any ordering of first visits between different bases. -/
lemma skipped_prime {p q j : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hj : 1 ≤ j) (hval : a j = q) (miss : ∀ i, 1 ≤ i → i < j → a i ≠ p) :
    ∃ r i : ℕ, r.Prime ∧ 1 ≤ i ∧ i+2 ≤ j ∧ r^p ∣ (a i).divisors.card ∧
      (p+1).factorial ^ (r-1) ≤ a i := by
  have hp2 := hp.two_le
  have hj4 : 4 ≤ j := by
    by_contra! h
    have h1 : a 1 = 1 := by decide
    have h2 : a 2 = 1 := by decide
    have h3 : a 3 = 2 := by decide
    interval_cases j <;> omega
  have miss' : ∀ i, 1 ≤ i → i ≤ j → a i ≠ p := by
    intro i hi h
    rcases h.eq_or_lt with rfl | hlt
    · exact hval ▸ hpq.ne'
    · exact miss i hi hlt
  obtain ⟨n, rfl⟩ : ∃ n, j = n+4 := ⟨j-4, by omega⟩
  rw [rule (n+2)] at hval
  split at hval
  · obtain ⟨r, hr, hpow⟩ := prime_tau (large n) hq hval
    rcases exponent_crossing hp hr (by omega) (by omega) hpow with
      ⟨i, hi, hi', ho⟩ | ⟨i, hi, hi', hd, hl⟩
    · exact (miss' i hi hi' ho).elim
    · exact ⟨r, i, hr, hi, by omega, hd, hl⟩
  · rename_i hne
    rw [← hval, Nat.prime_mul_iff] at hq
    have hgt : 1 < a (n+3) := large n
    exact (hq.elim (fun h => hgt.ne' h.2) (fun h => hne h.2)).elim

/-- By time `2^p` the exponent record among prime powers reaches at
least `p-1`. Neither the base nor the precise exponent is prescribed. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∃ n r e : ℕ,
    1 ≤ n ∧ n ≤ 2^p ∧ r.Prime ∧ p-1 ≤ e ∧ a n = r^e

/-- A separate upper bound on the size of terms in dyadic prefixes. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → ∀ i : ℕ, 1 ≤ i → i < 2^p →
    a i < (p+1).factorial

lemma small_prefix (h : H2) {p r i : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hi : 1 ≤ i) (hlarge : (p+1).factorial ^ (r-1) ≤ a i) : 2^p ≤ i := by
  by_contra! hlt
  have hpos : r-1 ≠ 0 := by have := hr.two_le; omega
  exact (h p hp i hi hlt).not_ge ((Nat.le_self_pow hpos _).trans hlarge)

theorem main : H1 → H2 → OMA.R_oeis_a355476_R1.H2 := by
  intro hpower hsize p q j hp hq hpq hj hval
  by_contra! hmiss
  obtain ⟨r, i, hr, hi, hij, _, hlarge⟩ := skipped_prime hp hq hpq hj hval hmiss
  have hlate := small_prefix hsize hp hr hi hlarge
  obtain ⟨n, l, e, hn, ht, hl, he, hh⟩ := hpower p hp
  rcases exponent_crossing hp hl hn he hh with
    ⟨k, hk, hkn, hkp⟩ | ⟨k, hk, hkn, _, hbig⟩
  · exact hmiss k hk (by omega) hkp
  · have := small_prefix hsize hp hl hk hbig
    omega

end OMA.R_oeis_a355476_R1_H2_R1
