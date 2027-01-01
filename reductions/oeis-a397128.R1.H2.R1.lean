import OMAReductions.R_oeis_a397128_R1

-- Reduction oeis-a397128.R1.H2.R1 of step oeis-a397128.R1.H2
-- Credit: @PythonProgrammer77

/-!
# Local choices and recurrent primes in A397128

Source: https://oeis.org/A397128

Unconditional results for any lexicographically least valid sequence:
* Every unused eligible value compatible with the previous entry can be compared
  to the greedy choice. The proof constructs a valid infinite continuation.
* For prime p, the first multiple appears by zero-based index p⁴ + 2.
* If M is a power of p with exponent at least two, strictly above all earlier
  multiples of p, the next M² + 3 terms include another multiple of p.
  In particular every prime occurs infinitely often.

A support is the set of prime divisors. The remaining hypotheses concern only
transitions between supports. H1 treats two primes. H2 is the induction step
from all one-prime deletions to larger sets. Both tests are necessary too:
if all eligible numbers occur, each support P of at least two primes occurs
arbitrarily late by large_rep and injectivity. A right entry with support P
witnesses both transition tests for P.
-/

namespace OMA.R_oeis_a397128_R1_H2_R1

open Finset OMA.S_oeis_a397128

lemma support_prod {D : Finset ℕ} (hD : ∀ q ∈ D, Nat.Prime q) {q : ℕ} (hq : Nat.Prime q) :
    q ∣ ∏ r ∈ D, r ↔ q ∈ D := by
  have hn : (∏ r ∈ D, r) ≠ 0 := prod_ne_zero_iff.mpr fun _ hr => (hD _ hr).ne_zero
  have he := Nat.primeFactors_prod hD
  exact ⟨fun h => he ▸ hq.mem_primeFactors h hn, fun h => dvd_prod_of_mem _ h⟩

lemma eligible {D : Finset ℕ} (hD : ∀ q ∈ D, Nat.Prime q) (hne : D.Nonempty)
    {p t : ℕ} (hp : p.Prime) (hout : p ∉ D) (ht : 2 ≤ t) :
    S (p ^ t * ∏ r ∈ D, r) := by
  have hpos : 0 < ∏ r ∈ D, r := prod_pos fun _ hr => (hD _ hr).pos
  refine ⟨mul_pos (pow_pos hp.pos _) hpos, ?_, ?_⟩
  · intro h
    have hd : p ^ 2 ∣ p ^ t * ∏ r ∈ D, r :=
      (pow_dvd_pow p ht).trans (dvd_mul_right _ _)
    exact hp.ne_one (Nat.isUnit_iff.mp (h p (by rwa [pow_two] at hd)))
  · intro h
    obtain ⟨q, hq⟩ := hne
    have hq' := hD q hq
    have hd := h q hq' ((support_prod hD hq').mpr hq |>.trans (dvd_mul_left _ _))
    rw [pow_two, ← prod_erase_mul _ _ hq, ← mul_assoc] at hd
    have hdiv := Nat.dvd_of_mul_dvd_mul_right hq'.pos hd
    rcases hq'.dvd_mul.mp hdiv with hpow | hprod
    · have he := (Nat.prime_dvd_prime_iff_eq hq' hp).mp (hq'.dvd_of_dvd_pow hpow)
      exact hout (he ▸ hq)
    · have hD' : ∀ r ∈ D.erase q, Nat.Prime r :=
        fun r hr => hD r (mem_erase.mp hr).2
      exact (notMem_erase _ _) ((support_prod hD' hq').mp hprod)

/-- Every finite history admits a fresh legal next value. Only primes in
the immediately preceding term have a prescribed divisibility pattern. -/
lemma next_value (f : ℕ → ℕ) (n : ℕ) :
    ∃ k, S k ∧ (∀ j < n, f j ≠ k) ∧
      (0 < n → 0 < f (n-1) → ∀ q : ℕ, q.Prime → q ∣ f (n-1) →
        (q ∣ k ↔ n = 1 ∨ ¬q ∣ f (n-2))) := by
  let M := (range n).sup f + f (n-1)
  obtain ⟨p, hpm, hp⟩ := Nat.exists_infinite_primes (M+1)
  obtain ⟨r, hrp, hr⟩ := Nat.exists_infinite_primes (p+1)
  let D := insert r ((f (n-1)).primeFactors.filter (fun q => n = 1 ∨ ¬q ∣ f (n-2)))
  have hprev : f (n-1) < p := by unfold M at hpm; omega
  have hD : ∀ q ∈ D, Nat.Prime q := by
    intro q hq
    rcases mem_insert.mp hq with h | h
    · exact h.symm ▸ hr
    · exact (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1
  have hout : p ∉ D := by
    intro h
    rcases mem_insert.mp h with h | h
    · omega
    · obtain ⟨_, hd, hn⟩ := Nat.mem_primeFactors.mp (mem_filter.mp h).1
      exact hprev.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
  have hS := eligible hD ⟨r, mem_insert_self _ _⟩ hp hout (le_refl 2)
  refine ⟨_, hS, ?_, ?_⟩
  · intro j hj he
    have hle : f j ≤ (range n).sup f := le_sup (f := f) (mem_range.mpr hj)
    have hd : p ∣ p ^ 2 * ∏ q ∈ D, q :=
      (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans (dvd_mul_right _ _)
    have := Nat.le_of_dvd hS.1 hd
    unfold M at hpm
    omega
  · intro _ hpos q hq hd
    have hlt := Nat.le_of_dvd hpos hd
    have hnq : ¬q ∣ p ^ 2 := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
      omega
    rw [hq.dvd_mul, or_iff_right hnq, support_prod hD hq, mem_insert, or_iff_right
      (show q ≠ r by omega), mem_filter, and_iff_right (hq.mem_primeFactors hd hpos.ne')]

/-- The run condition is equivalent to a one-step rule on primes of the last entry. -/
lemma run_rule {a : ℕ → ℕ} (ha : Valid a) {q : ℕ} (hq : q.Prime)
    {i : ℕ} (hd : q ∣ a i) :
    q ∣ a (i+1) ↔ i = 0 ∨ ¬q ∣ a (i-1) := by
  induction i with
  | zero => exact iff_of_true (ha.2.2 q hq 0 hd (Or.inl rfl)).1 (Or.inl rfl)
  | succ i ih =>
    refine ⟨?_, fun h => (ha.2.2 q hq (i+1) hd h).1⟩
    intro h
    right
    simp only [Nat.add_sub_cancel]
    intro hi
    exact (ha.2.2 q hq i hi ((ih hi).mp hd)).2 h

/-- Sequential choice for a rule depending on the strict prefix. -/
lemma prolong (R : (ℕ → ℕ) → ℕ → ℕ → Prop)
    (congrR : ∀ f g : ℕ → ℕ, ∀ i x, (∀ j < i, f j = g j) → R f i x → R g i x)
    (total : ∀ f i, ∃ x, R f i x) (a : ℕ → ℕ) (n : ℕ)
    (h : ∀ i ≤ n, R a i (a i)) :
    ∃ b : ℕ → ℕ, (∀ i ≤ n, b i = a i) ∧ ∀ i, R b i (b i) := by
  classical
  let F (i : ℕ) (s : ∀ j : ℕ, j < i → ℕ) : ℕ :=
    if i ≤ n then a i else
      (total (fun j => if hj : j < i then s j hj else 0) i).choose
  let b : ℕ → ℕ := Nat.lt_wfRel.wf.fix (C := fun _ => ℕ) F
  have eqn (i : ℕ) : b i = F i (fun j _ => b j) :=
    WellFounded.fix_eq _ F i
  have agree (i) (hi : i ≤ n) : b i = a i := by
    rw [eqn i]
    exact if_pos hi
  refine ⟨b, agree, ?_⟩
  intro i
  by_cases hi : i ≤ n
  · rw [agree i hi]
    exact congrR a b i _ (fun j hj => (agree j (by omega)).symm) (h i hi)
  · rw [eqn i]
    simp only [F, if_neg hi]
    exact congrR (fun j => if j < i then b j else 0) b i _
      (fun _ hj => if_pos hj) (total _ i).choose_spec

lemma extend (a : ℕ → ℕ) (n : ℕ)
    (hs : ∀ i ≤ n, S (a i)) (hinj : ∀ i ≤ n, ∀ j < i, a j ≠ a i)
    (hr : ∀ i ≤ n, 0 < i → ∀ q : ℕ, q.Prime → q ∣ a (i-1) →
      (q ∣ a i ↔ i = 1 ∨ ¬q ∣ a (i-2))) :
    ∃ b : ℕ → ℕ, (∀ i ≤ n, b i = a i) ∧ Valid b := by
  let R (f : ℕ → ℕ) (i k : ℕ) : Prop :=
    S k ∧ (∀ j < i, f j ≠ k) ∧
      (0 < i → 0 < f (i-1) → ∀ q : ℕ, q.Prime → q ∣ f (i-1) →
        (q ∣ k ↔ i = 1 ∨ ¬q ∣ f (i-2)))
  have hc : ∀ f g : ℕ → ℕ, ∀ i x, (∀ j < i, f j = g j) → R f i x → R g i x := by
    intro f g i x he hv
    refine ⟨hv.1, fun j hj => he j hj ▸ hv.2.1 j hj, ?_⟩
    intro hpos
    rw [← he (i-1) (by omega), ← he (i-2) (by omega)]
    exact hv.2.2 hpos
  obtain ⟨b, hag, hb⟩ := prolong R hc next_value a n
    (fun i hi => ⟨hs i hi, hinj i hi, fun hp _ => hr i hi hp⟩)
  refine ⟨b, hag, ?_, fun i => (hb i).1, ?_⟩
  · intro i j h
    exact le_antisymm (le_of_not_gt fun hg => (hb i).2.1 j hg h.symm)
      (le_of_not_gt fun hg => (hb j).2.1 i hg h)
  · intro p hp i hi hprev
    have once (j : ℕ) (hj : p ∣ b j) :
        p ∣ b (j+1) ↔ j = 0 ∨ ¬p ∣ b (j-1) := by
      have hh := (hb (j+1)).2.2 (by omega)
      rw [Nat.add_sub_cancel, show j + 1 - 2 = j - 1 by omega] at hh
      simpa using hh (hb j).1.1 p hp hj
    have hit := (once i hi).mpr hprev
    refine ⟨hit, ?_⟩
    intro hnext
    have hbad := (once (i+1) hit).mp hnext
    simp [hi] at hbad

/-- An unused eligible replacement respecting the prime constraints from
the preceding term cannot improve the term chosen at n. -/
lemma greedy {a : ℕ → ℕ} (ha : IsLexLeast a) (n : ℕ) {k : ℕ} (hk : S k)
    (hf : ∀ i < n, a i ≠ k)
    (hcompat : 0 < n → ∀ q : ℕ, q.Prime → q ∣ a (n-1) → (q ∣ k ↔ q ∣ a n)) :
    a n ≤ k := by
  let f (i : ℕ) := if i < n then a i else k
  have hprev (i) (hi : i < n) : f i = a i := if_pos hi
  have he : f n = k := if_neg (lt_irrefl _)
  have hs (i) (hi : i ≤ n) : S (f i) := by
    rcases hi.eq_or_lt with rfl | h
    · rwa [he]
    · rw [hprev i h]
      exact ha.1.2.1 i
  have hinj (i) (hi : i ≤ n) (j) (hj : j < i) : f j ≠ f i := by
    rw [hprev j (by omega)]
    rcases hi.eq_or_lt with rfl | h
    · rw [he]
      exact hf j hj
    · rw [hprev i h]
      exact fun h' => hj.ne (ha.1.1 h')
  have hr (i) (hi : i ≤ n) (hpos : 0 < i) (q : ℕ) (hq : q.Prime)
      (hd : q ∣ f (i-1)) : q ∣ f i ↔ i = 1 ∨ ¬q ∣ f (i-2) := by
    rw [hprev (i-1) (by omega)] at hd
    rw [hprev (i-2) (by omega)]
    have hh := run_rule ha.1 hq hd
    rw [show i - 1 + 1 = i by omega, show i - 1 - 1 = i - 2 by omega,
      show i - 1 = 0 ↔ i = 1 by omega] at hh
    rcases hi.eq_or_lt with rfl | h
    · rw [he, hcompat hpos q hq hd]
      exact hh
    · rwa [hprev i h]
  obtain ⟨b, hb, hv⟩ := extend f n hs hinj hr
  have hbn : b n = k := (hb n le_rfl).trans he
  rcases ha.2 b hv with h | ⟨i, h, hi⟩
  · exact (h ▸ hbn : a n = k).le
  · have hn : n ≤ i := by
      by_contra! hlt
      exact hi.ne ((hb i hlt.le).trans (hprev i hlt)).symm
    rcases hn.eq_or_lt with rfl | hlt
    · exact hi.le.trans hbn.le
    · exact (h _ hlt).le.trans hbn.le

/-- When a power of p is larger than every past multiple of p, it is
a fresh multiplier for any nonempty subset of the current prime factors
containing all those carried over from the previous entry. -/
lemma replace_bound {a : ℕ → ℕ} (ha : IsLexLeast a) {p t : ℕ} (hp : p.Prime)
    (ht : 2 ≤ t)
    {n : ℕ} (hm : ∀ j < n, p ∣ a j → a j < p ^ t) (hprev : ¬p ∣ a (n-1)) (hcur : ¬p ∣ a n)
    {D : Finset ℕ} (hsub : D ⊆ (a n).primeFactors) (hne : D.Nonempty)
    (hreq : ∀ q ∈ (a n).primeFactors, q ∣ a (n-1) → q ∈ D) :
    a n ≤ p ^ t * ∏ r ∈ D, r := by
  have hD : ∀ q ∈ D, Nat.Prime q := fun q h => (Nat.mem_primeFactors.mp (hsub h)).1
  have hout : p ∉ D := fun h => hcur (Nat.mem_primeFactors.mp (hsub h)).2.1
  have hs := eligible hD hne hp hout ht
  refine greedy ha n hs ?_ ?_
  · intro j hj he
    have hpow : p ^ t ∣ a j := he.symm ▸ dvd_mul_right _ _
    have hd : p ∣ a j := (dvd_pow_self p (by omega : t ≠ 0)).trans hpow
    exact (hm j hj hd).not_ge (Nat.le_of_dvd (ha.1.2.1 j).1 hpow)
  · intro _ q hq hd
    have hno : ¬q ∣ p ^ t := by
      intro h
      have e := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
      exact hprev (e ▸ hd)
    rw [hq.dvd_mul, or_iff_right hno, support_prod hD hq]
    exact ⟨fun h => (Nat.mem_primeFactors.mp (hsub h)).2.1,
      fun h => hreq q (hq.mem_primeFactors h (ha.1.2.1 n).1.ne') hd⟩

lemma square_witness {x : ℕ} (hx : S x) :
    ∃ r ∈ x.primeFactors, r * (∏ q ∈ x.primeFactors, q) ≤ x := by
  have h := hx.2.1
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨r, hr, hd⟩ := h
  refine ⟨r, hr.mem_primeFactors ((dvd_mul_right r r).trans hd) hx.1.ne', ?_⟩
  obtain ⟨y, hy⟩ := hd
  have hny : y ≠ 0 := by intro he; simp [he] at hy; exact hx.1.ne' hy
  have he : x.primeFactors = (r * y).primeFactors := by
    rw [hy, ← pow_two, Nat.primeFactors_mul (pow_ne_zero _ hr.ne_zero) hny,
      Nat.primeFactors_pow _ (by decide), Nat.primeFactors_mul hr.ne_zero hny]
  rw [he]
  calc
    _ ≤ r * (r * y) := Nat.mul_le_mul_left _ (Nat.le_of_dvd
      (mul_pos hr.pos (Nat.pos_of_ne_zero hny)) (Nat.prod_primeFactors_dvd _))
    _ = x := by rw [← mul_assoc, ← hy]

lemma bound_without_overlap {a : ℕ → ℕ} (ha : IsLexLeast a) {p t : ℕ} (hp : p.Prime)
    (ht : 2 ≤ t) {n : ℕ} (hm : ∀ j < n, p ∣ a j → a j < p ^ t)
    (hprev : ¬p ∣ a (n-1)) (hcur : ¬p ∣ a n)
    (hsep : ∀ q ∈ (a n).primeFactors, ¬q ∣ a (n-1)) :
    (∏ q ∈ (a n).primeFactors, q) ≤ p ^ t ∧ a n ≤ (p ^ t) ^ 2 := by
  obtain ⟨r, hr, hle⟩ := square_witness (ha.1.2.1 n)
  have hr' := (Nat.mem_primeFactors.mp hr).1
  have hb := replace_bound ha hp ht hm hprev hcur (singleton_subset_iff.mpr hr)
    (singleton_nonempty r) (fun q hq h => (hsep q hq h).elim)
  rw [prod_singleton, mul_comm] at hb
  have hrad := Nat.le_of_mul_le_mul_left (hle.trans hb) hr'.pos
  have hpos : 0 < ∏ q ∈ (a n).primeFactors, q :=
    prod_pos fun _ h => (Nat.mem_primeFactors.mp h).1.pos
  have hrl := (Nat.le_of_dvd hpos (dvd_prod_of_mem _ hr)).trans hrad
  exact ⟨hrad, hb.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hrl)⟩

/-- Bound the product of primes carried into the next position. If a
prime comes in, cancellation leaves only the outgoing product. Otherwise
the nonsquarefree condition provides an extra factor to cancel. -/
lemma outgoing_bound {a : ℕ → ℕ} (ha : IsLexLeast a) {p t : ℕ} (hp : p.Prime)
    (ht : 2 ≤ t) {n : ℕ} (hn : 0 < n) (hm : ∀ j < n, p ∣ a j → a j < p ^ t)
    (hprev : ¬p ∣ a (n-1)) (hcur : ¬p ∣ a n) :
    (∏ q ∈ (a n).primeFactors ∩ (a (n+1)).primeFactors, q) ≤ p ^ t := by
  let E := (a n).primeFactors ∩ (a (n+1)).primeFactors
  let D := (a n).primeFactors \ E
  have hreq : ∀ q ∈ (a n).primeFactors, q ∣ a (n-1) → q ∈ D := by
    intro q hq hd
    obtain ⟨hp', hd', _⟩ := Nat.mem_primeFactors.mp hq
    refine mem_sdiff.mpr ⟨hq, ?_⟩
    intro he
    have hx := (Nat.mem_primeFactors.mp (mem_inter.mp he).2).2.1
    exact ((run_rule ha.1 hp' hd').mp hx).resolve_left hn.ne' hd
  have hsub : E ⊆ (a n).primeFactors := inter_subset_left
  by_cases hne : D.Nonempty
  · have hle := replace_bound ha hp ht hm hprev hcur (sdiff_subset) hne hreq
    have hdpos : 0 < ∏ r ∈ D, r :=
      prod_pos fun _ h => (Nat.mem_primeFactors.mp (mem_sdiff.mp h).1).1.pos
    have hprod := Nat.le_of_dvd (ha.1.2.1 n).1 (Nat.prod_primeFactors_dvd (a n))
    rw [← prod_sdiff hsub] at hprod
    rw [mul_comm] at hle
    exact Nat.le_of_mul_le_mul_left (hprod.trans hle) hdpos
  · have hle := (bound_without_overlap ha hp ht hm hprev hcur
      (fun q hq hd => hne ⟨q, hreq q hq hd⟩)).1
    have hpos : 0 < ∏ q ∈ (a n).primeFactors, q :=
      prod_pos fun _ h => (Nat.mem_primeFactors.mp h).1.pos
    exact (Nat.le_of_dvd hpos (prod_dvd_prod_of_subset _ _ _ hsub)).trans hle

lemma three_misses {a : ℕ → ℕ} (ha : IsLexLeast a) {p t : ℕ} (hp : p.Prime)
    (ht : 2 ≤ t) {n : ℕ} (hn : 0 < n) (hm : ∀ j < n+1, p ∣ a j → a j < p ^ t)
    (h₁ : ¬p ∣ a (n-1)) (h₂ : ¬p ∣ a n) (h₃ : ¬p ∣ a (n+1)) :
    a (n+1) ≤ (p ^ t) ^ 2 := by
  let E := (a n).primeFactors ∩ (a (n+1)).primeFactors
  have hreq : ∀ q ∈ (a (n+1)).primeFactors, q ∣ a n → q ∈ E := by
    intro q hq hd
    exact mem_inter.mpr ⟨(Nat.mem_primeFactors.mp hq).1.mem_primeFactors hd
      (ha.1.2.1 n).1.ne', hq⟩
  by_cases hne : E.Nonempty
  · have hle := outgoing_bound ha hp ht hn (fun j hj => hm j (by omega)) h₁ h₂
    have hb := replace_bound ha hp ht hm h₂ h₃ inter_subset_right hne hreq
    exact hb.trans (by rw [sq]; exact Nat.mul_le_mul_left _ hle)
  · exact (bound_without_overlap ha hp ht hm h₂ h₃
      (fun q hq hd => hne ⟨q, hreq q hq hd⟩)).2

/-- A quantitative return theorem. Given an upper bound M = p^t strictly
above every earlier multiple of p, the next M²+3 positions contain a multiple. -/
theorem return_bound {a : ℕ → ℕ} (ha : IsLexLeast a) {p t : ℕ} (hp : p.Prime)
    (ht : 2 ≤ t) (N : ℕ) (hm : ∀ j < N, p ∣ a j → a j < p ^ t) :
    ∃ n ≥ N, n ≤ N + (p ^ t) ^ 2 + 2 ∧ p ∣ a n := by
  by_contra! h
  let K := (p ^ t) ^ 2
  let T := Icc (N + 2) (N + K + 2)
  have hmap : T.image a ⊆ Icc 1 K := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
    refine mem_Icc.mpr ⟨(ha.1.2.1 i).1, ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have hprev : ∀ j < n+1, p ∣ a j → a j < p ^ t := by
      intro j hj hd
      by_cases hjN : j < N
      · exact hm j hjN hd
      exact (h j (by omega) (by change j ≤ N + K + 2; omega) hd).elim
    apply three_misses ha hp ht (by omega : 0 < n) hprev
    · exact h _ (by omega) (by change n - 1 ≤ N + K + 2; omega)
    · exact h _ (by omega) (by change n ≤ N + K + 2; omega)
    · exact h _ (by omega) hhi
  have hc := card_le_card hmap
  rw [card_image_of_injective _ ha.1.1, Nat.card_Icc, Nat.card_Icc] at hc
  omega

theorem first_hit {a : ℕ → ℕ} (ha : IsLexLeast a) {p : ℕ} (hp : p.Prime) :
    ∃ n ≤ p ^ 4 + 2, p ∣ a n := by
  obtain ⟨n, _, hn, hd⟩ := return_bound ha hp (le_refl 2) 0 (by simp)
  exact ⟨n, by simpa [← pow_mul] using hn, hd⟩

theorem prime_recurrence {a : ℕ → ℕ} (ha : IsLexLeast a) (p : ℕ) (hp : p.Prime) (N : ℕ) :
    ∃ n ≥ N, p ∣ a n := by
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt ((range N).sup a) hp.one_lt
  have hm (j : ℕ) (hj : j < N) (_ : p ∣ a j) : a j < p ^ (s+2) :=
    ((le_sup (f := a) (mem_range.mpr hj)).trans_lt hs).trans_le
      (pow_right_mono₀ hp.one_lt.le (by omega))
  obtain ⟨n, hn, _, hd⟩ := return_bound ha hp (by omega : 2 ≤ s+2) N hm
  exact ⟨n, hn, hd⟩

lemma another_prime {x : ℕ} (hx : S x) (r : ℕ) :
    (x.primeFactors.erase r).Nonempty := by
  obtain ⟨hx0, hsq, hweak⟩ := hx
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq hweak
  obtain ⟨u, hu, hu2⟩ := hsq
  obtain ⟨v, hv, hvd, hv2⟩ := hweak
  by_cases e : v = r
  · have hne : u ≠ r := by
      intro he
      rw [← e] at he
      subst u
      exact hv2 (by rwa [pow_two])
    exact ⟨u, mem_erase.mpr ⟨hne,
      hu.mem_primeFactors ((dvd_mul_right u u).trans hu2) hx0.ne'⟩⟩
  · exact ⟨v, mem_erase.mpr ⟨e, hv.mem_primeFactors hvd hx0.ne'⟩⟩

lemma late_large {a : ℕ → ℕ} (ha : Valid a) (K : ℕ) :
    ∃ N, ∀ n ≥ N, K < a n := by
  have ht := ha.1.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at ht
  exact Filter.eventually_atTop.1 (ht.eventually (Filter.eventually_gt_atTop K))

/-- Each prime support of size at least two has arbitrarily large
eligible representatives, by increasing a single exponent. -/
lemma large_rep {P : Finset ℕ} (hp : ∀ q ∈ P, Nat.Prime q) (hc : 2 ≤ P.card) (B : ℕ) :
    ∃ k, S k ∧ k.primeFactors = P ∧ B < k := by
  obtain ⟨p, hpm⟩ := card_pos.mp (show 0 < P.card by omega)
  have hD : ∀ q ∈ P.erase p, Nat.Prime q := fun q h => hp q (mem_erase.mp h).2
  have hne : (P.erase p).Nonempty := card_pos.mp (by rw [card_erase_of_mem hpm]; omega)
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt B (hp p hpm).one_lt
  have he := eligible hD hne (hp p hpm) (notMem_erase _ _) (by omega : 2 ≤ s+2)
  refine ⟨_, he, ?_, ?_⟩
  · rw [Nat.primeFactors_mul (pow_ne_zero _ (hp p hpm).ne_zero)
      (prod_ne_zero_iff.mpr (fun q h => (hD q h).ne_zero)),
      Nat.primeFactors_prime_pow (by omega) (hp p hpm), Nat.primeFactors_prod hD,
      singleton_union, insert_erase hpm]
  · exact hs.trans_le ((pow_right_mono₀ (hp p hpm).one_lt.le
      (show s ≤ s+2 by omega)).trans (Nat.le_of_dvd he.1 (dvd_mul_right _ _)))

lemma support_size {k : ℕ} (hk : S k) : 2 ≤ k.primeFactors.card := by
  obtain ⟨p, hp, _⟩ := square_witness hk
  obtain ⟨q, hq⟩ := another_prime hk p
  by_contra! h
  exact (mem_erase.mp hq).1 (card_le_one.mp (by omega : k.primeFactors.card ≤ 1)
    _ (mem_erase.mp hq).2 _ hp)

/-- If a fixed support can be inserted arbitrarily late, then every
eligible value with this support occurs. -/
lemma covers {a : ℕ → ℕ} (ha : IsLexLeast a) {P : Finset ℕ}
    (ho : ∀ N : ℕ, ∃ i ≥ N, ∀ q : ℕ, q.Prime → q ∣ a i →
      (q ∈ P ↔ q ∣ a (i+1))) {k : ℕ} (hk : S k) (hP : k.primeFactors = P) :
    ∃ n, a n = k := by
  by_contra! hm
  obtain ⟨N, hN⟩ := late_large ha.1 k
  obtain ⟨i, hi, hh⟩ := ho N
  refine (hN (i+1) (by omega)).not_ge (greedy ha (i+1) hk (fun j _ => hm j) ?_)
  intro _ q hq hd
  rw [← hh q hq hd, ← hP, Nat.mem_primeFactors_of_ne_zero hk.1.ne', and_iff_right hq]

/-- For a pair of recurrent primes find arbitrarily late transitions
where the primes retained from the left entry are exactly those in the
pair which divide that entry. The intersection may be empty. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexLeast a → ∀ P : Finset ℕ, P.card = 2 →
    (∀ p ∈ P, Nat.Prime p) → (∀ p ∈ P, ∀ N : ℕ, ∃ n ≥ N, p ∣ a n) →
    ∀ N : ℕ, ∃ i ≥ N, (a i).primeFactors ∩ (a (i+1)).primeFactors =
      (a i).primeFactors ∩ P

/-- For larger prime sets, assume every support obtained by deleting
one prime recurs. Find arbitrarily late terms using only primes of P
where either no prime in P has just dropped out, or no prime is shared
with the preceding term. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexLeast a → ∀ P : Finset ℕ, 3 ≤ P.card →
    (∀ p ∈ P, Nat.Prime p) →
    (∀ p ∈ P, ∀ N : ℕ, ∃ n ≥ N, (a n).primeFactors = P.erase p) →
    ∀ N : ℕ, ∃ i ≥ N, (a (i+1)).primeFactors ⊆ P ∧
      ((a i).primeFactors ∩ P ⊆ (a (i+1)).primeFactors ∨
        Disjoint (a i).primeFactors (a (i+1)).primeFactors)

lemma contexts (h₁ : H1) (h₂ : H2) {a : ℕ → ℕ} (ha : IsLexLeast a)
    (P : Finset ℕ) (hp : ∀ q ∈ P, Nat.Prime q) (hc : 2 ≤ P.card) :
    ∀ N : ℕ, ∃ i ≥ N, ∀ q : ℕ, q.Prime → q ∣ a i → (q ∈ P ↔ q ∣ a (i+1)) := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    intro N
    by_cases he : P.card = 2
    · obtain ⟨i, hi, heq⟩ := h₁ a ha P he hp
        (fun p h => prime_recurrence ha p (hp p h)) N
      refine ⟨i, hi, ?_⟩
      intro q hq hd
      have hqi := hq.mem_primeFactors hd (ha.1.2.1 i).1.ne'
      have hh : q ∈ (a i).primeFactors ∩ P ↔
          q ∈ (a i).primeFactors ∩ (a (i+1)).primeFactors := by rw [heq]
      rw [mem_inter, mem_inter, and_iff_right hqi, and_iff_right hqi,
        Nat.mem_primeFactors_of_ne_zero (ha.1.2.1 (i+1)).1.ne', and_iff_right hq] at hh
      exact hh
    have hdel (p : ℕ) (h : p ∈ P) (B : ℕ) :
        ∃ n ≥ B, (a n).primeFactors = P.erase p := by
      have hp' : ∀ q ∈ P.erase p, Nat.Prime q := fun _ hq => hp _ (mem_erase.mp hq).2
      have hc' : 2 ≤ (P.erase p).card := by rw [card_erase_of_mem h]; omega
      obtain ⟨k, hk, hkP, hbig⟩ := large_rep hp' hc' ((range B).sup a)
      obtain ⟨n, hn⟩ := covers ha (ih _ (erase_ssubset h) hp' hc') hk hkP
      refine ⟨n, ?_, by rwa [hn]⟩
      by_contra! hlt
      exact hbig.not_ge (hn ▸ le_sup (f := a) (mem_range.mpr hlt))
    obtain ⟨i, hi, hs, hw⟩ := h₂ a ha P (by omega) hp hdel N
    rcases hw with hw | hw
    · refine ⟨i, hi, ?_⟩
      intro q hq hd
      have hqi := hq.mem_primeFactors hd (ha.1.2.1 i).1.ne'
      exact ⟨fun h => (Nat.mem_primeFactors.mp (hw (mem_inter.mpr ⟨hqi, h⟩))).2.1,
        fun h => hs (hq.mem_primeFactors h (ha.1.2.1 (i+1)).1.ne')⟩
    · refine ⟨i + 1, by omega, ?_⟩
      intro q hq hd
      have hqi := hq.mem_primeFactors hd (ha.1.2.1 (i+1)).1.ne'
      have hnot : ¬q ∣ a i :=
        fun h => disjoint_left.mp hw (hq.mem_primeFactors h (ha.1.2.1 i).1.ne') hqi
      exact iff_of_true (hs hqi) ((run_rule ha.1 hq hd).mpr (Or.inr hnot))

theorem main : H1 → H2 → OMA.R_oeis_a397128_R1.H2 := by
  intro h₁ h₂ a ha k hk
  exact covers ha (contexts h₁ h₂ ha k.primeFactors
    (fun _ h => (Nat.mem_primeFactors.mp h).1) (support_size hk)) hk rfl

end OMA.R_oeis_a397128_R1_H2_R1
