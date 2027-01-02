import OMAReductions.R_oeis_a137996_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-!
# Counting triangular translates of a sieve

Adapted from the proof of oeis-a137996.R1.H1.R1.H2.R2.H2.R1.H2.R1.H1
(the sibling step for the previous range, 9001 through 18000)
by @BAIPIAOKER: https://github.com/lefttosolve2/open-math-agents/commit/d1c87b9a7de91a8b56c49781134c3028a252440f

Source: https://oeis.org/A137996 (Zhi-Wei Sun)
Credit: @niclorusso for the statement and @bravehon8690 for the sieve reduction.
Related earlier interval (8001 through 9000):
https://github.com/lefttosolve2/open-math-agents/blob/7c790738fbfee0237f69229ad7f0e22e8dfde0a6/proofs/oeis-a137996.R1.H1.R1.H2.R2.H2.R1.H1.lean

For every nontriangular n from 18001 through 36000 that is not divisible by 3,
take s = floor(sqrt n) and y = s - floor(sqrt s) / 3. Count indices whose
remainder has no prime factor at most y; this number strictly exceeds the
number of primes in (y, s], which is at most two.
-/

namespace TriangularSieve
open Finset

def tri (i : ℕ) := i*(i+1)/2
def bit (i : ℕ) := (1:ℕ) <<< i
def ones (w : ℕ) := bit w - 1

/-- Mark the first 2^j multiples of d, beginning with zero. -/
def stripe (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => let s := stripe d j
           s ||| (s <<< (d * (1 <<< j)))

def struck (u : ℕ) : ℕ → ℕ
  | 0 => 3
  | j+1 => struck u j ||| stripe (j+2) ((u / (j+2)).log2+1)

def sieve (u D : ℕ) := ones (u+1) ^^^ struck u (D-1)

structure Bands where
  one : ℕ
  two : ℕ
  three : ℕ
  four : ℕ
  five : ℕ
  six : ℕ
  triangles : ℕ

def add (a : Bands) (P i : ℕ) : Bands :=
  let t := tri i
  let b := P <<< t
  ⟨a.one ||| b, a.two ||| (a.one &&& b), a.three ||| (a.two &&& b),
   a.four ||| (a.three &&& b), a.five ||| (a.four &&& b), a.six ||| (a.five &&& b),
   a.triangles ||| bit t⟩

def bands (P : ℕ) : ℕ → Bands
  | 0 => ⟨0,0,0,0,0,0,0⟩
  | i+1 => add (bands P i) P i

def full (lo hi x : ℕ) : Prop :=
  (x ||| ones lo) &&& ones (hi+1) = ones (hi+1)

def checkSmall (a : Bands) : Prop :=
  full 18001 36000 (a.three ||| (a.triangles ||| bit 30045))

lemma bit_at (n i : ℕ) : (bit n).testBit i = decide (n=i) := by
  rw [bit, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

lemma ones_at (n i : ℕ) : (ones n).testBit i = decide (i<n) := by
  rw [ones, bit, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

lemma stripe_marks (d j k : ℕ) (h : k < 2^j) :
    (stripe d j).testBit (d*k) = true := by
  induction j generalizing k with
  | zero =>
    have : k = 0 := by simpa using h
    subst k
    simp [stripe, Nat.testBit_zero]
  | succ j ih =>
    rw [stripe, Nat.testBit_or, Bool.or_eq_true]
    by_cases hk : k < 2^j
    · exact Or.inl (ih _ hk)
    · right
      rw [Nat.shiftLeft_eq 1, one_mul, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq, ← Nat.mul_sub]
      rw [pow_succ] at h
      exact ⟨Nat.mul_le_mul_left d (by omega), ih _ (by omega)⟩

lemma struck_marks {u n d h : ℕ} (hn : n ≤ u) (hd : 2 ≤ d) (hb : d ≤ h+1)
    (dvd : d ∣ n) : (struck u h).testBit n = true := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [struck, Nat.testBit_or, Bool.or_eq_true]
    by_cases he : d = h+2
    · right
      rw [← he]
      have he' := stripe_marks d ((u/d).log2+1) (n/d)
        (lt_of_le_of_lt (Nat.div_le_div_right hn) Nat.lt_log2_self)
      rwa [Nat.mul_div_cancel' dvd] at he'
    · exact Or.inl (ih (by omega))

lemma struck_small (u h n : ℕ) (hn : n < 2) : (struck u h).testBit n = true := by
  induction h with
  | zero => rw [struck]; interval_cases n <;> decide
  | succ h ih => rw [struck, Nat.testBit_or, ih, Bool.true_or]

lemma sieve_spec {u D n : ℕ} (hn : n ≤ u) (hit : (sieve u D).testBit n = true) :
    2 ≤ n ∧ D < n.minFac := by
  have clean : (struck u (D-1)).testBit n = false := by
    rw [sieve, Nat.testBit_xor, ones_at, decide_eq_true (by omega : n < u+1)] at hit
    cases hh : (struck u (D-1)).testBit n <;> simp_all
  have hn' : 2 ≤ n := by
    by_contra! h
    rw [struck_small _ _ _ h] at clean
    contradiction
  refine ⟨hn', ?_⟩
  by_contra! he
  have hm := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  rw [struck_marks hn hm (by omega) (Nat.minFac_dvd n)] at clean
  contradiction

lemma full_at {lo hi x n : ℕ} (h : full lo hi x) (hl : lo ≤ n) (hu : n ≤ hi) :
    x.testBit n = true := by
  have hh := congrArg (fun a : ℕ => a.testBit n) h
  simp [Nat.testBit_and, Nat.testBit_or, ones_at, show ¬ n < lo by omega,
    show n < hi+1 by omega] at hh
  exact hh

def hits (n y r : ℕ) : ℕ :=
  ((range r).filter fun i => 2 ≤ n-tri i ∧ y < (n-tri i).minFac).card

def records (a : Bands) (n y i : ℕ) : Prop :=
  (a.one.testBit n = true → 1 ≤ hits n y i) ∧
  (a.two.testBit n = true → 2 ≤ hits n y i) ∧
  (a.three.testBit n = true → 3 ≤ hits n y i) ∧
  (a.four.testBit n = true → 4 ≤ hits n y i) ∧
  (a.five.testBit n = true → 5 ≤ hits n y i) ∧
  (a.six.testBit n = true → 6 ≤ hits n y i) ∧
  (a.triangles.testBit n = true → ∃ k, tri k = n)

lemma hits_mono (n y : ℕ) {i j : ℕ} (h : i ≤ j) : hits n y i ≤ hits n y j :=
  card_le_card (filter_subset_filter _ (range_mono h))

lemma hits_anti (n y y' r : ℕ) (h : y' ≤ y) : hits n y r ≤ hits n y' r := by
  unfold hits
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_range] at hi ⊢
  exact ⟨hi.1, hi.2.1, lt_of_le_of_lt h hi.2.2⟩

lemma success {u D n y i : ℕ} (hn : n ≤ u) (hy : y ≤ D)
    (h : ((sieve u D) <<< tri i).testBit n = true) :
    hits n y (i+1) = hits n y i + 1 := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h
  obtain ⟨hp, he⟩ := sieve_spec (show n-tri i ≤ u by omega) h.2
  have hgood : 2 ≤ n-tri i ∧ y < (n-tri i).minFac := ⟨hp, hy.trans_lt he⟩
  unfold hits
  rw [range_add_one, filter_insert, if_pos hgood, card_insert_of_notMem (by simp)]

lemma increase {n y i b a c r : ℕ}
    (ok : b.testBit n = true → hits n y (i+1) = hits n y i + 1)
    (ha : a.testBit n = true → r ≤ hits n y i)
    (hc : c.testBit n = true → r+1 ≤ hits n y i)
    (hit : (c ||| (a &&& b)).testBit n = true) : r+1 ≤ hits n y (i+1) := by
  rw [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hit
  rcases hit with h | ⟨h, hb⟩
  · exact (hc h).trans (hits_mono n y (Nat.le_succ i))
  · rw [ok hb]
    exact Nat.succ_le_succ (ha h)

/-- Each shift adds the current index at most once, irrespective of repeated remainders. -/
lemma bands_sound {u D n y : ℕ} (hn : n ≤ u) (hy : y ≤ D) (r : ℕ) :
    records (bands (sieve u D) r) n y r := by
  induction r with
  | zero => simp [records, bands]
  | succ i ih =>
    obtain ⟨h1,h2,h3,h4,h5,h6,ht⟩ := ih
    have step := success (i := i) hn hy
    rw [bands]
    refine ⟨?_, increase step h1 h2, increase step h2 h3, increase step h3 h4,
      increase step h4 h5, increase step h5 h6, ?_⟩
    · intro h
      simp only [add, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact (h1 h).trans (hits_mono n y (Nat.le_succ i))
      · rw [step h]
        omega
    · intro h
      simp only [add, Nat.testBit_or, bit_at, Bool.or_eq_true, decide_eq_true_eq] at h
      exact h.elim ht (fun he => ⟨i, he⟩)

def cut (s : ℕ) := s - s.sqrt/3
def loss (s : ℕ) := ((Ioc (cut s) s).filter Nat.Prime).card

/-- Above 5, discarding multiples of 2, 3 and 5 gives an upper bound on the
number of primes lost at the cutoff. This bound depends only on the square root. -/
def candidate (p : ℕ) : Bool := p % 2 != 0 && p % 3 != 0 && p % 5 != 0

def count (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => count y i + (candidate (y+i+1)).toNat

lemma count_ge (y : ℕ) (hy : 5 ≤ y) (i : ℕ) :
    ((Ioc y (y+i)).filter Nat.Prime).card ≤ count y i := by
  induction i with
  | zero => simp [count]
  | succ i ih =>
    have he : Ioc y (y+(i+1)) = insert (y+i+1) (Ioc y (y+i)) := by
      ext p
      simp only [mem_Ioc, mem_insert]
      omega
    rw [he, filter_insert, count]
    split
    next hp =>
      have h : candidate (y+i+1) = true := by
        have nd : ∀ d : ℕ, 2 ≤ d → d ≤ 5 → (y+i+1) % d ≠ 0 := by
          intro d hd hu hm
          have hdvd := Nat.dvd_of_mod_eq_zero hm
          have := (Nat.dvd_prime hp).mp hdvd
          omega
        have odd : (y+i+1) % 2 = 1 := by
          have := nd 2 (by decide) (by decide)
          omega
        simp [candidate, odd, nd 3 (by decide) (by decide),
          nd 5 (by decide) (by decide)]
      rw [card_insert_of_notMem (by simp), h]
      exact Nat.succ_le_succ ih
    next => exact ih.trans (Nat.le_add_right _ _)

def bound (s : ℕ) := count (cut s) (s-cut s)

lemma loss_le {s : ℕ} (h : 5 ≤ cut s) : loss s ≤ bound s := by
  have hc := count_ge (cut s) h (s-cut s)
  rw [Nat.add_sub_of_le (show cut s ≤ s from Nat.sub_le _ _)] at hc
  exact hc

abbrev fits (s : ℕ) : Prop :=
  8*((s+1)^2-1) ≤ 9*(cut s)^2 ∧ cut s + s.sqrt/3 ≤ s ∧
    5 ≤ cut s ∧ bound s ≤ 4 ∧ (s ≤ 362 → bound s ≤ 2)

def test : ℕ → Bool
  | 0 => true
  | j+1 => test j && decide (fits (j+94))

lemma test_spec {j r : ℕ} (h : test r = true) (hj : j < r) : fits (j+94) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [test, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he|hl
    · subst j
      exact h.2
    · exact ih h.1 hl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
lemma roots : test 96 = true := by decide +kernel

lemma fits_at {n : ℕ} (hl : 18001 ≤ n) (hu : n ≤ 36000) :
    8*n ≤ 9*(cut n.sqrt)^2 ∧ cut n.sqrt + n.sqrt.sqrt/3 ≤ n.sqrt ∧
    loss n.sqrt ≤ 2 := by
  have h1 : 94 ≤ n.sqrt := (show 94 ≤ Nat.sqrt 18001 by decide +kernel).trans (Nat.sqrt_le_sqrt hl)
  have h2 : n.sqrt ≤ 189 := (Nat.sqrt_le_sqrt hu).trans (by decide +kernel)
  have h := test_spec (j := n.sqrt-94) roots (by omega)
  rw [Nat.sub_add_cancel h1] at h
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  refine ⟨?_, hb, (loss_le hc).trans (he ?_)⟩
  · have : n < (n.sqrt + 1)^2 := Nat.lt_succ_sqrt' n
    omega
  · omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem small : checkSmall (bands (sieve 36000 190) 270) := by
  unfold checkSmall full
  decide +kernel

lemma low_band {n : ℕ} (hl : 18001 ≤ n) (hu : n ≤ 36000)
    (nt : ∀ k : ℕ, tri k ≠ n) (hnot3 : ¬ 3 ∣ n) :
    loss n.sqrt < hits n (cut n.sqrt) (n+1) := by
  have hroot : n.sqrt ≤ 189 := (Nat.sqrt_le_sqrt hu).trans (by decide +kernel)
  have hcut : cut n.sqrt ≤ n.sqrt := Nat.sub_le _ _
  have hy : cut n.sqrt ≤ 190 := by omega
  obtain ⟨_, _, h3, _, _, _, ht⟩ := bands_sound hu hy 270
  have no : (bands (sieve 36000 190) 270).triangles.testBit n = false := by
    by_contra! hn
    obtain ⟨k, hk⟩ := ht (by simpa using hn)
    exact nt k hk
  have hloss2 : loss n.sqrt ≤ 2 := (fits_at hl hu).2.2
  apply lt_of_lt_of_le _ (hits_mono n (cut n.sqrt) (show 270 ≤ n+1 by omega))
  have hc := full_at small hl hu
  rw [Nat.testBit_or, Bool.or_eq_true] at hc
  rcases hc with h3b | hrest
  · exact lt_of_lt_of_le (by omega) (h3 h3b)
  · rw [Nat.testBit_or, Bool.or_eq_true] at hrest
    rcases hrest with htbit | hbit
    · obtain ⟨k, hk⟩ := ht htbit
      exact (nt k hk).elim
    · have hn : n = 30045 := by
        simpa [bit_at, eq_comm] using hbit
      subst n
      exact (hnot3 ⟨10015, by norm_num⟩).elim

theorem window {n : ℕ} (hl : 18001 ≤ n) (hu : n ≤ 36000)
    (nt : ∀ k : ℕ, tri k ≠ n) (hnot3 : ¬ 3 ∣ n) :
    ∃ y : ℕ, 8*n ≤ 9*y^2 ∧ y + n.sqrt.sqrt/3 ≤ n.sqrt ∧
      ((Ioc y n.sqrt).filter Nat.Prime).card <
        ((range (n+1)).filter fun i => 2 ≤ n-i*(i+1)/2 ∧ y < (n-i*(i+1)/2).minFac).card := by
  obtain ⟨ha,hb,_⟩ := fits_at hl hu
  refine ⟨cut n.sqrt, ha, hb, ?_⟩
  have hs := low_band hl hu nt hnot3
  exact hs

end TriangularSieve

theorem OMA.solution : OMA.R_oeis_a137996_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _ hnot3 nt
  exact TriangularSieve.window (by omega) (by omega) nt hnot3
