import OMAReductions.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Short intervals beyond 90000

An odd integer larger than 19 can be prime only if it survives the sieve
by primes up to 17. The resulting upper bounds repeat every 255255 odd
positions. We check all the required window lengths in a single sweep.
-/
namespace ShortInterval

def cost (t : ℕ) := if Nat.gcd (2*t+1) 510510 = 1 then 1 else 0

def digit (s k : ℕ) := (s >>> (8*k)) % 256

def ones : ℕ → ℕ
  | 0 => 0
  | m+1 => 1+256*ones m

lemma dig0 (s : ℕ) : digit s 0 = s % 256 := by simp [digit]

lemma digS (s k : ℕ) : digit s (k+1) = digit (s/256) k := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mul_add,
    Nat.mul_one, pow_add, Nat.div_div_eq_div_mul, Nat.mul_comm (2^(8*k))]
  rfl

lemma plus_ones (s m k : ℕ) (hk : k < m)
    (hs : ∀ i, i ≤ k → digit s i < 255) :
    digit (s+ones m) k = digit s k + 1 := by
  induction k generalizing s m with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      have := hs 0 (by omega)
      rw [dig0] at this
      rw [dig0, dig0, ones, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
      omega
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      have := hs 0 (by omega)
      rw [dig0] at this
      have he : (s+ones (m+1))/256 = s/256 + ones m := by
        rw [ones, ← Nat.add_assoc, Nat.add_mul_div_left _ _ (by decide)]
        omega
      rw [digS, digS, he]
      apply ih _ _ (by omega)
      intro i hi
      rw [← digS]
      exact hs _ (by omega)

lemma digit_mod (s m k : ℕ) (hk : k < m) :
    digit (s % 256^m) k = digit s k := by
  induction k generalizing s m with
  | zero =>
    rw [dig0, dig0, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega : m ≠ 0))]
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [digS, digS, pow_succ', Nat.mod_mul_right_div_self]
      exact ih _ _ (by omega)

def push (s t : ℕ) := ((s + cost t * ones 189) * 256) % (256 ^ 190)

def count (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => cost t + count (t+1) k

lemma cost_le (t : ℕ) : cost t ≤ 1 := by unfold cost; split <;> decide

lemma count_le (t k : ℕ) : count t k ≤ k := by
  induction k generalizing t with
  | zero => exact le_rfl
  | succ k ih =>
    rw [count]
    have := cost_le t
    have := ih (t+1)
    omega

def Fits (s t n : ℕ) := ∀ k, k ≤ 189 → k ≤ n → digit s k = count t k

lemma extend (s t n : ℕ) (h : Fits s (t+1) n) : Fits (push s t) t (n+1) := by
  intro k hk hn
  rw [push, digit_mod _ _ _ (by omega)]
  cases k with
  | zero => simp [dig0, count]
  | succ k =>
    rw [digS, Nat.mul_div_cancel _ (by decide), count]
    have ht := h k (by omega) (by omega)
    have hc : cost t = 0 ∨ cost t = 1 := by have := cost_le t; omega
    rcases hc with hc|hc
    · simp [hc, ht]
    · rw [hc, one_mul, plus_ones _ _ _ (by omega), ht, Nat.add_comm]
      intro i hi
      rw [h _ (by omega) (by omega)]
      have := count_le (t+1) i
      omega

def fine (t r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (if (2*r+1)%19 = 0 then 0 else cost t) + fine (t+1) (r+1) k

lemma fine_le (t r k : ℕ) : fine t r k ≤ count t k := by
  induction k generalizing t r with
  | zero => exact le_rfl
  | succ k ih =>
    rw [fine, count]
    apply Nat.add_le_add _ (ih _ _)
    split <;> omega

def all19 (t k c : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => decide (fine t n k ≤ c) && all19 t k c n

lemma aux19 {t k c n : ℕ} (h : all19 t k c n = true) {r : ℕ} (hr : r < n) :
    fine t r k ≤ c := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [all19, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le (show r ≤ n by omega) with e|e
    · rw [e]; exact h.1
    · exact ih h.2 e

def ok (s t k c : ℕ) := decide (digit s k ≤ c) || all19 t k c 19

lemma good {s t k c r : ℕ} (h : Fits s t 189) (hr : r < 19)
    (hk : k ≤ 189) (ht : ok s t k c = true) : fine t r k ≤ c := by
  rw [ok, Bool.or_eq_true, decide_eq_true_eq, h _ hk hk] at ht
  rcases ht with hb|hb
  · exact (fine_le t r k).trans hb
  · exact aux19 hb hr

def seed (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => push (seed (t+1) k) t

lemma seed_ok (t k : ℕ) : Fits (seed t k) t k := by
  induction k generalizing t with
  | zero =>
    intro i _ hi
    have : i = 0 := by omega
    subst i
    rfl
  | succ k ih =>
    rw [seed]
    exact extend _ _ _ (ih _)

def forceValue (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | m+1 => f (m+1)

lemma forceValue_eq (n : ℕ) (f : ℕ → Bool) : forceValue n f = f n := by
  cases n <;> rfl

def bias : ℕ := 0x3500003600003700000038000039003a3b000000003c00003d0000000000003e003f400041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def mask : ℕ := 0x80000080000080000000800000800080800000000080000080000000000000800080800080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def quick (u : ℕ) := decide ((u+bias) &&& mask = 0)

/-- The marker at bit seven of each selected byte detects excess.
All the count bytes are at most 189, so the bias cannot cause a carry. -/
lemma add_digit (s b k : ℕ) (h : ∀ i, i ≤ k → digit s i + digit b i < 256) :
    digit (s+b) k = digit s k + digit b k := by
  induction k generalizing s b with
  | zero =>
    have h₀ := h 0 (by omega)
    simp only [dig0] at h₀ ⊢
    omega
  | succ k ih =>
    have h₀ := h 0 (by omega)
    simp only [dig0] at h₀
    rw [digS, digS, digS, Nat.add_div_eq_of_add_mod_lt h₀]
    apply ih
    intro i hi
    rw [← digS, ← digS]
    exact h _ (by omega)

lemma bias_le (k : ℕ) (hk : k ≤ 189) : digit bias k ≤ 65 := by
  have h : (List.range 190).all (fun i => decide (digit bias i ≤ 65)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr (by omega)))

lemma fast {s t r k c : ℕ} (h : Fits s t 189) (hq : quick s = true)
    (hk : k ≤ 189) (hm : mask.testBit (8*k+7) = true)
    (hb : digit bias k + c = 127) : fine t r k ≤ c := by
  have hd : digit (s+bias) k = digit s k + digit bias k := by
    apply add_digit
    intro i hi
    rw [h i (by omega) (by omega)]
    have := count_le t i
    have := bias_le i (by omega)
    omega
  rw [quick, decide_eq_true_eq] at hq
  have he := congrArg (fun x : ℕ => x.testBit (8*k+7)) hq
  simp only [Nat.testBit_and, hm, Bool.and_true, Nat.zero_testBit] at he
  rw [Nat.testBit_eq_decide_div_mod_eq, pow_add, ← Nat.div_div_eq_div_mul] at he
  have he' : digit (s+bias) k ≤ 127 := by
    rw [digit, Nat.shiftRight_eq_div_pow]
    have := of_decide_eq_false he
    omega
  rw [h _ hk hk] at hd
  have := fine_le t r k
  omega

def scan (a : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, s =>
    forceValue (push s (a+n)) fun u =>
      (quick u || (ok u (a+n) 153 62 &&
      ok u (a+n) 155 63 &&
      ok u (a+n) 156 64 &&
      ok u (a+n) 158 65 &&
      ok u (a+n) 165 66 &&
      ok u (a+n) 168 67 &&
      ok u (a+n) 173 68 &&
      ok u (a+n) 174 69 &&
      ok u (a+n) 176 70 &&
      ok u (a+n) 179 71 &&
      ok u (a+n) 183 72 &&
      ok u (a+n) 186 73 &&
      ok u (a+n) 189 74)) &&
      scan a n u

def check (a n : ℕ) := scan a n (seed (a+n) 189)

def Span (a b : ℕ) := ∀ t, a ≤ t → t < b → ∀ r, r < 19 →
    fine t r 153 ≤ 62 ∧
    fine t r 155 ≤ 63 ∧
    fine t r 156 ≤ 64 ∧
    fine t r 158 ≤ 65 ∧
    fine t r 165 ≤ 66 ∧
    fine t r 168 ≤ 67 ∧
    fine t r 173 ≤ 68 ∧
    fine t r 174 ≤ 69 ∧
    fine t r 176 ≤ 70 ∧
    fine t r 179 ≤ 71 ∧
    fine t r 183 ≤ 72 ∧
    fine t r 186 ≤ 73 ∧
    fine t r 189 ≤ 74

lemma join {a b c : ℕ} (ab : Span a b) (bc : Span b c) : Span a c := by
  intro t ha hc
  rcases Nat.lt_or_ge t b with h|h
  · exact ab t ha h
  · exact bc t h hc

lemma scan_ok (a n s : ℕ) (hs : Fits s (a+n) 189) (okscan : scan a n s = true) :
    Span a (a+n) := by
  induction n generalizing s with
  | zero => intro t h₁ h₂; omega
  | succ n ih =>
    have hu : Fits (push s (a+n)) (a+n) 189 := by
      intro k hk hn
      exact extend s (a+n) 189 hs k hk (by omega)
    simp only [scan, forceValue_eq, Bool.and_eq_true, Bool.or_eq_true] at okscan
    intro t hl hh
    rcases Nat.lt_or_ge t (a+n) with ht|ht
    · exact ih _ hu okscan.2 t hl ht
    · rw [show t = a+n by omega]
      intro r hr
      rcases okscan.1 with hfast | hslow
      · exact ⟨fast hu hfast (by decide) (by decide +kernel) (by decide +kernel),
          fast hu hfast (by decide) (by decide +kernel) (by decide +kernel),
          fast hu hfast (by decide) (by decide +kernel) (by decide +kernel),
          fast hu hfast (by decide) (by decide +kernel) (by decide +kernel),
          fast hu hfast (by decide) (by decide +kernel) (by decide +kernel),
          fast hu hfast (by decide) (by decide +kernel) (by decide +kernel),
          fast hu hfast (by decide) (by decide +kernel) (by decide +kernel),
          fast hu hfast (by decide) (by decide +kernel) (by decide +kernel),
          fast hu hfast (by decide) (by decide +kernel) (by decide +kernel),
          fast hu hfast (by decide) (by decide +kernel) (by decide +kernel),
          fast hu hfast (by decide) (by decide +kernel) (by decide +kernel),
          fast hu hfast (by decide) (by decide +kernel) (by decide +kernel),
          fast hu hfast (by decide) (by decide +kernel) (by decide +kernel)⟩
      · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩, b8⟩, b9⟩, b10⟩, b11⟩, b12⟩ := hslow
        exact ⟨good hu hr (by decide) b0,
          good hu hr (by decide) b1,
          good hu hr (by decide) b2,
          good hu hr (by decide) b3,
          good hu hr (by decide) b4,
          good hu hr (by decide) b5,
          good hu hr (by decide) b6,
          good hu hr (by decide) b7,
          good hu hr (by decide) b8,
          good hu hr (by decide) b9,
          good hu hr (by decide) b10,
          good hu hr (by decide) b11,
          good hu hr (by decide) b12⟩

lemma checked (a n : ℕ) (h : check a n = true) : Span a (a+n) :=
  scan_ok _ _ _ (seed_ok _ _) h

/-- Translate a prime in an arbitrary interval to its two sieve residues. -/
lemma hit (a t r : ℕ) (ha : 19 < a) (ht : a % 255255 = t % 255255)
    (hr : a % 19 = r % 19) (hp : Nat.Prime (2*a+1)) :
    (if (2*r+1)%19 = 0 then 0 else cost t) = 1 := by
  have hw : 510510 ∣ Nat.factorial 17 := by decide +kernel
  have hcop : Nat.gcd (2*a+1) 510510 = 1 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have := hp.dvd_factorial.mp (dvd_trans hd hw)
    omega
  have heq : Nat.gcd (2*t+1) 510510 = Nat.gcd (2*a+1) 510510 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm (2*a+1), Nat.gcd_rec 510510 (2*a+1)]
    congr 1
    omega
  have hne : (2*r+1)%19 ≠ 0 := by
    intro hm
    have hd : 19 ∣ (2*a+1) := by omega
    have := (Nat.dvd_prime hp).mp hd
    omega
  simp [hne, cost, heq, hcop]

lemma bound (a t r k : ℕ) (ha : 19 < a) (ht : a % 255255 = t % 255255)
    (hr : a % 19 = r % 19) :
    Nat.primeCounting (2*(a+k)-1) ≤ Nat.primeCounting (2*a-1) + fine t r k := by
  induction k generalizing a t r with
  | zero => simp [fine]
  | succ k ih =>
    have he : ¬ Nat.Prime (2*a) := by
      intro hp
      have := (Nat.dvd_prime hp).mp (show 2 ∣ 2*a by omega)
      omega
    have h₀ : Nat.primeCounting (2*a) = Nat.primeCounting (2*a-1) +
        if Nat.Prime (2*a) then 1 else 0 := by
      have h : Nat.primeCounting (2*a-1+1) = Nat.primeCounting (2*a-1) +
          if Nat.Prime (2*a-1+1) then 1 else 0 := Nat.count_succ Nat.Prime (2*a-1+1)
      rw [show 2*a-1+1=2*a by omega] at h
      exact h
    have h₁ : Nat.primeCounting (2*a+1) = Nat.primeCounting (2*a) +
        if Nat.Prime (2*a+1) then 1 else 0 := Nat.count_succ Nat.Prime (2*a+1)
    have hi := ih (a+1) (t+1) (r+1) (by omega) (by omega) (by omega)
    rw [show 2*(a+1)-1 = 2*a+1 by omega, h₁, h₀, if_neg he,
        Nat.add_zero, show a+1+k = a+(k+1) by omega] at hi
    rw [fine]
    by_cases hp : Nat.Prime (2*a+1)
    · rw [hit a t r ha ht hr hp]
      rw [if_pos hp] at hi
      omega
    · rw [if_neg hp] at hi
      omega

set_option maxRecDepth 5000 in
private def block0 : PLift (Span 0 2350) :=
  ⟨checked 0 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block2350 : PLift (Span 2350 4700) :=
  ⟨checked 2350 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block4700 : PLift (Span 4700 7050) :=
  ⟨checked 4700 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block7050 : PLift (Span 7050 9400) :=
  ⟨checked 7050 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block9400 : PLift (Span 9400 11750) :=
  ⟨checked 9400 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block11750 : PLift (Span 11750 14100) :=
  ⟨checked 11750 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block14100 : PLift (Span 14100 16450) :=
  ⟨checked 14100 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block16450 : PLift (Span 16450 18800) :=
  ⟨checked 16450 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block18800 : PLift (Span 18800 21150) :=
  ⟨checked 18800 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block21150 : PLift (Span 21150 23500) :=
  ⟨checked 21150 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block23500 : PLift (Span 23500 25850) :=
  ⟨checked 23500 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block25850 : PLift (Span 25850 28200) :=
  ⟨checked 25850 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block28200 : PLift (Span 28200 30550) :=
  ⟨checked 28200 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block30550 : PLift (Span 30550 32900) :=
  ⟨checked 30550 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block32900 : PLift (Span 32900 35250) :=
  ⟨checked 32900 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block35250 : PLift (Span 35250 37600) :=
  ⟨checked 35250 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block37600 : PLift (Span 37600 39950) :=
  ⟨checked 37600 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block39950 : PLift (Span 39950 42300) :=
  ⟨checked 39950 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block42300 : PLift (Span 42300 44650) :=
  ⟨checked 42300 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block44650 : PLift (Span 44650 47000) :=
  ⟨checked 44650 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block47000 : PLift (Span 47000 49350) :=
  ⟨checked 47000 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block49350 : PLift (Span 49350 51700) :=
  ⟨checked 49350 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block51700 : PLift (Span 51700 54050) :=
  ⟨checked 51700 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block54050 : PLift (Span 54050 56400) :=
  ⟨checked 54050 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block56400 : PLift (Span 56400 58750) :=
  ⟨checked 56400 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block58750 : PLift (Span 58750 61100) :=
  ⟨checked 58750 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block61100 : PLift (Span 61100 63450) :=
  ⟨checked 61100 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block63450 : PLift (Span 63450 65800) :=
  ⟨checked 63450 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block65800 : PLift (Span 65800 68150) :=
  ⟨checked 65800 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block68150 : PLift (Span 68150 70500) :=
  ⟨checked 68150 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block70500 : PLift (Span 70500 72850) :=
  ⟨checked 70500 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block72850 : PLift (Span 72850 75200) :=
  ⟨checked 72850 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block75200 : PLift (Span 75200 77550) :=
  ⟨checked 75200 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block77550 : PLift (Span 77550 79900) :=
  ⟨checked 77550 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block79900 : PLift (Span 79900 82250) :=
  ⟨checked 79900 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block82250 : PLift (Span 82250 84600) :=
  ⟨checked 82250 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block84600 : PLift (Span 84600 86950) :=
  ⟨checked 84600 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block86950 : PLift (Span 86950 89300) :=
  ⟨checked 86950 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block89300 : PLift (Span 89300 91650) :=
  ⟨checked 89300 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block91650 : PLift (Span 91650 94000) :=
  ⟨checked 91650 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block94000 : PLift (Span 94000 96350) :=
  ⟨checked 94000 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block96350 : PLift (Span 96350 98700) :=
  ⟨checked 96350 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block98700 : PLift (Span 98700 101050) :=
  ⟨checked 98700 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block101050 : PLift (Span 101050 103400) :=
  ⟨checked 101050 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block103400 : PLift (Span 103400 105750) :=
  ⟨checked 103400 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block105750 : PLift (Span 105750 108100) :=
  ⟨checked 105750 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block108100 : PLift (Span 108100 110450) :=
  ⟨checked 108100 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block110450 : PLift (Span 110450 112800) :=
  ⟨checked 110450 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block112800 : PLift (Span 112800 115150) :=
  ⟨checked 112800 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block115150 : PLift (Span 115150 117500) :=
  ⟨checked 115150 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block117500 : PLift (Span 117500 119850) :=
  ⟨checked 117500 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block119850 : PLift (Span 119850 122200) :=
  ⟨checked 119850 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block122200 : PLift (Span 122200 124550) :=
  ⟨checked 122200 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block124550 : PLift (Span 124550 126900) :=
  ⟨checked 124550 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block126900 : PLift (Span 126900 129250) :=
  ⟨checked 126900 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block129250 : PLift (Span 129250 131600) :=
  ⟨checked 129250 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block131600 : PLift (Span 131600 133950) :=
  ⟨checked 131600 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block133950 : PLift (Span 133950 136300) :=
  ⟨checked 133950 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block136300 : PLift (Span 136300 138650) :=
  ⟨checked 136300 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block138650 : PLift (Span 138650 141000) :=
  ⟨checked 138650 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block141000 : PLift (Span 141000 143350) :=
  ⟨checked 141000 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block143350 : PLift (Span 143350 145700) :=
  ⟨checked 143350 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block145700 : PLift (Span 145700 148050) :=
  ⟨checked 145700 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block148050 : PLift (Span 148050 150400) :=
  ⟨checked 148050 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block150400 : PLift (Span 150400 152750) :=
  ⟨checked 150400 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block152750 : PLift (Span 152750 155100) :=
  ⟨checked 152750 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block155100 : PLift (Span 155100 157450) :=
  ⟨checked 155100 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block157450 : PLift (Span 157450 159800) :=
  ⟨checked 157450 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block159800 : PLift (Span 159800 162150) :=
  ⟨checked 159800 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block162150 : PLift (Span 162150 164500) :=
  ⟨checked 162150 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block164500 : PLift (Span 164500 166850) :=
  ⟨checked 164500 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block166850 : PLift (Span 166850 169200) :=
  ⟨checked 166850 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block169200 : PLift (Span 169200 171550) :=
  ⟨checked 169200 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block171550 : PLift (Span 171550 173900) :=
  ⟨checked 171550 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block173900 : PLift (Span 173900 176250) :=
  ⟨checked 173900 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block176250 : PLift (Span 176250 178600) :=
  ⟨checked 176250 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block178600 : PLift (Span 178600 180950) :=
  ⟨checked 178600 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block180950 : PLift (Span 180950 183300) :=
  ⟨checked 180950 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block183300 : PLift (Span 183300 185650) :=
  ⟨checked 183300 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block185650 : PLift (Span 185650 188000) :=
  ⟨checked 185650 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block188000 : PLift (Span 188000 190350) :=
  ⟨checked 188000 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block190350 : PLift (Span 190350 192700) :=
  ⟨checked 190350 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block192700 : PLift (Span 192700 195050) :=
  ⟨checked 192700 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block195050 : PLift (Span 195050 197400) :=
  ⟨checked 195050 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block197400 : PLift (Span 197400 199750) :=
  ⟨checked 197400 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block199750 : PLift (Span 199750 202100) :=
  ⟨checked 199750 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block202100 : PLift (Span 202100 204450) :=
  ⟨checked 202100 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block204450 : PLift (Span 204450 206800) :=
  ⟨checked 204450 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block206800 : PLift (Span 206800 209150) :=
  ⟨checked 206800 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block209150 : PLift (Span 209150 211500) :=
  ⟨checked 209150 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block211500 : PLift (Span 211500 213850) :=
  ⟨checked 211500 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block213850 : PLift (Span 213850 216200) :=
  ⟨checked 213850 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block216200 : PLift (Span 216200 218550) :=
  ⟨checked 216200 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block218550 : PLift (Span 218550 220900) :=
  ⟨checked 218550 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block220900 : PLift (Span 220900 223250) :=
  ⟨checked 220900 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block223250 : PLift (Span 223250 225600) :=
  ⟨checked 223250 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block225600 : PLift (Span 225600 227950) :=
  ⟨checked 225600 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block227950 : PLift (Span 227950 230300) :=
  ⟨checked 227950 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block230300 : PLift (Span 230300 232650) :=
  ⟨checked 230300 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block232650 : PLift (Span 232650 235000) :=
  ⟨checked 232650 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block235000 : PLift (Span 235000 237350) :=
  ⟨checked 235000 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block237350 : PLift (Span 237350 239700) :=
  ⟨checked 237350 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block239700 : PLift (Span 239700 242050) :=
  ⟨checked 239700 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block242050 : PLift (Span 242050 244400) :=
  ⟨checked 242050 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block244400 : PLift (Span 244400 246750) :=
  ⟨checked 244400 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block246750 : PLift (Span 246750 249100) :=
  ⟨checked 246750 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block249100 : PLift (Span 249100 251450) :=
  ⟨checked 249100 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block251450 : PLift (Span 251450 253800) :=
  ⟨checked 251450 2350 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block253800 : PLift (Span 253800 255255) :=
  ⟨checked 253800 1455 (by decide +kernel)⟩

lemma coverage : Span 0 255255 :=
  (join (join (join (join (join (join block0.down (join block2350.down block4700.down))
    (join block7050.down (join block9400.down block11750.down)))
    (join (join block14100.down (join block16450.down block18800.down))
    (join (join block21150.down block23500.down)
    (join block25850.down block28200.down))))
    (join (join (join block30550.down (join block32900.down block35250.down))
    (join (join block37600.down block39950.down)
    (join block42300.down block44650.down)))
    (join (join block47000.down (join block49350.down block51700.down))
    (join (join block54050.down block56400.down)
    (join block58750.down block61100.down)))))
    (join (join (join (join block63450.down (join block65800.down block68150.down))
    (join block70500.down (join block72850.down block75200.down)))
    (join (join block77550.down (join block79900.down block82250.down))
    (join (join block84600.down block86950.down)
    (join block89300.down block91650.down))))
    (join (join (join block94000.down (join block96350.down block98700.down))
    (join (join block101050.down block103400.down)
    (join block105750.down block108100.down)))
    (join (join block110450.down (join block112800.down block115150.down))
    (join (join block117500.down block119850.down)
    (join block122200.down block124550.down))))))
    (join (join (join (join (join block126900.down (join block129250.down block131600.down))
    (join block133950.down (join block136300.down block138650.down)))
    (join (join block141000.down (join block143350.down block145700.down))
    (join (join block148050.down block150400.down)
    (join block152750.down block155100.down))))
    (join (join (join block157450.down (join block159800.down block162150.down))
    (join (join block164500.down block166850.down)
    (join block169200.down block171550.down)))
    (join (join block173900.down (join block176250.down block178600.down))
    (join (join block180950.down block183300.down)
    (join block185650.down block188000.down)))))
    (join (join (join (join block190350.down (join block192700.down block195050.down))
    (join (join block197400.down block199750.down)
    (join block202100.down block204450.down)))
    (join (join block206800.down (join block209150.down block211500.down))
    (join (join block213850.down block216200.down)
    (join block218550.down block220900.down))))
    (join (join (join block223250.down (join block225600.down block227950.down))
    (join (join block230300.down block232650.down)
    (join block235000.down block237350.down)))
    (join (join block239700.down (join block242050.down block244400.down))
    (join (join block246750.down block249100.down)
    (join block251450.down block253800.down)))))))
/-- Integers in (44, 2024] with no divisor in [2,44] are prime. -/
def lowerCount : ℕ → ℕ
  | 0 => 14
  | n + 1 => lowerCount n + if Nat.gcd (44+n+1) (Nat.factorial 44) = 1 then 1 else 0

lemma lower (n : ℕ) (hn : 44+n ≤ 2024) : lowerCount n ≤ Nat.primeCounting (44+n) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have h : Nat.primeCounting (44+n+1) = Nat.primeCounting (44+n) +
        if Nat.Prime (44+n+1) then 1 else 0 := Nat.count_succ Nat.Prime (44+n+1)
    rw [← Nat.add_assoc, h, lowerCount]
    apply Nat.add_le_add (ih (by omega))
    split_ifs with hg hp
    · exact le_rfl
    · have hf := Nat.minFac_prime (n := 44+n+1) (by omega)
      have hs := Nat.minFac_sq_le_self (by omega) hp
      have hle : Nat.minFac (44+n+1) ≤ 44 := by
        by_contra! ht
        have := Nat.pow_le_pow_left (show 45 ≤ Nat.minFac (44+n+1) by omega) 2
        omega
      have hd := Nat.dvd_gcd (Nat.minFac_dvd _) (hf.dvd_factorial.mpr hle)
      rw [hg] at hd
      exact (hf.ne_one (Nat.eq_one_of_dvd_one hd)).elim
    all_goals exact Nat.zero_le _

set_option maxRecDepth 8000 in
theorem pi62 : 62 ≤ Nat.primeCounting 300 :=
  le_trans (by decide +kernel : 62 ≤ lowerCount 256) (lower _ (by decide))

set_option maxRecDepth 8000 in
theorem pi63 : 63 ≤ Nat.primeCounting 307 :=
  le_trans (by decide +kernel : 63 ≤ lowerCount 263) (lower _ (by decide))

set_option maxRecDepth 8000 in
theorem pi64 : 64 ≤ Nat.primeCounting 311 :=
  le_trans (by decide +kernel : 64 ≤ lowerCount 267) (lower _ (by decide))

set_option maxRecDepth 8000 in
theorem pi65 : 65 ≤ Nat.primeCounting 313 :=
  le_trans (by decide +kernel : 65 ≤ lowerCount 269) (lower _ (by decide))

set_option maxRecDepth 8000 in
theorem pi66 : 66 ≤ Nat.primeCounting 317 :=
  le_trans (by decide +kernel : 66 ≤ lowerCount 273) (lower _ (by decide))

set_option maxRecDepth 8000 in
theorem pi67 : 67 ≤ Nat.primeCounting 331 :=
  le_trans (by decide +kernel : 67 ≤ lowerCount 287) (lower _ (by decide))

set_option maxRecDepth 8000 in
theorem pi68 : 68 ≤ Nat.primeCounting 337 :=
  le_trans (by decide +kernel : 68 ≤ lowerCount 293) (lower _ (by decide))

set_option maxRecDepth 8000 in
theorem pi69 : 69 ≤ Nat.primeCounting 347 :=
  le_trans (by decide +kernel : 69 ≤ lowerCount 303) (lower _ (by decide))

set_option maxRecDepth 8000 in
theorem pi70 : 70 ≤ Nat.primeCounting 349 :=
  le_trans (by decide +kernel : 70 ≤ lowerCount 305) (lower _ (by decide))

set_option maxRecDepth 8000 in
theorem pi71 : 71 ≤ Nat.primeCounting 353 :=
  le_trans (by decide +kernel : 71 ≤ lowerCount 309) (lower _ (by decide))

set_option maxRecDepth 8000 in
theorem pi72 : 72 ≤ Nat.primeCounting 359 :=
  le_trans (by decide +kernel : 72 ≤ lowerCount 315) (lower _ (by decide))

set_option maxRecDepth 8000 in
theorem pi73 : 73 ≤ Nat.primeCounting 367 :=
  le_trans (by decide +kernel : 73 ≤ lowerCount 323) (lower _ (by decide))

set_option maxRecDepth 8000 in
theorem pi74 : 74 ≤ Nat.primeCounting 373 :=
  le_trans (by decide +kernel : 74 ≤ lowerCount 329) (lower _ (by decide))

lemma use_bound (x y k c : ℕ) (hy : 300 < y) (ho : y % 2 = 1) (hx : x ≤ 2*k)
    (hc : c ≤ Nat.primeCounting x)
    (hb : fine (((y+1)/2)%255255) (((y+1)/2)%19) k ≤ c) :
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  let a := (y+1)/2
  have h := bound a (a%255255) (a%19) k (by unfold a; omega) (by simp) (by simp)
  rw [show 2*a-1 = y by unfold a; omega] at h
  have hx' : x+y ≤ 2*(a+k)-1 := by unfold a; omega
  rw [Nat.add_comm (Nat.primeCounting x)]
  exact ((Nat.monotone_primeCounting hx').trans h).trans (Nat.add_le_add (Nat.le_refl _) (hb.trans hc))

theorem interval (x y : ℕ) (hx : 300 < x) (hx' : x ≤ 375)
    (hy : x^2 < y) (ho : y % 2 = 1) :
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  have hy' : 300 < y := by nlinarith
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := coverage (((y+1)/2)%255255) (by omega) (by omega)
    (((y+1)/2)%19) (by omega)
  by_cases hs0 : x ≤ 306
  · exact use_bound x y 153 62 hy' ho (by omega)
      (pi62.trans (Nat.monotone_primeCounting (by omega))) h0
  by_cases hs1 : x ≤ 310
  · exact use_bound x y 155 63 hy' ho (by omega)
      (pi63.trans (Nat.monotone_primeCounting (by omega))) h1
  by_cases hs2 : x ≤ 312
  · exact use_bound x y 156 64 hy' ho (by omega)
      (pi64.trans (Nat.monotone_primeCounting (by omega))) h2
  by_cases hs3 : x ≤ 316
  · exact use_bound x y 158 65 hy' ho (by omega)
      (pi65.trans (Nat.monotone_primeCounting (by omega))) h3
  by_cases hs4 : x ≤ 330
  · exact use_bound x y 165 66 hy' ho (by omega)
      (pi66.trans (Nat.monotone_primeCounting (by omega))) h4
  by_cases hs5 : x ≤ 336
  · exact use_bound x y 168 67 hy' ho (by omega)
      (pi67.trans (Nat.monotone_primeCounting (by omega))) h5
  by_cases hs6 : x ≤ 346
  · exact use_bound x y 173 68 hy' ho (by omega)
      (pi68.trans (Nat.monotone_primeCounting (by omega))) h6
  by_cases hs7 : x ≤ 348
  · exact use_bound x y 174 69 hy' ho (by omega)
      (pi69.trans (Nat.monotone_primeCounting (by omega))) h7
  by_cases hs8 : x ≤ 352
  · exact use_bound x y 176 70 hy' ho (by omega)
      (pi70.trans (Nat.monotone_primeCounting (by omega))) h8
  by_cases hs9 : x ≤ 358
  · exact use_bound x y 179 71 hy' ho (by omega)
      (pi71.trans (Nat.monotone_primeCounting (by omega))) h9
  by_cases hs10 : x ≤ 366
  · exact use_bound x y 183 72 hy' ho (by omega)
      (pi72.trans (Nat.monotone_primeCounting (by omega))) h10
  by_cases hs11 : x ≤ 372
  · exact use_bound x y 186 73 hy' ho (by omega)
      (pi73.trans (Nat.monotone_primeCounting (by omega))) h11
  exact use_bound x y 189 74 hy' ho (by omega)
      (pi74.trans (Nat.monotone_primeCounting (by omega))) h12

end ShortInterval

theorem OMA.solution : OMA.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro x y hx hx' _ _ _ hy ho _ _ _
  exact ShortInterval.interval x y hx hx' hy ho

