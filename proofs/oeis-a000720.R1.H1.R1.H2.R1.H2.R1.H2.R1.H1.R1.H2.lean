import OMAReductions.R_oeis_a000720_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# A000720 in the range 900 < x ≤ 1200

Round y down to a multiple of 240 and cover (y,y+x] by six blocks.
The sieve tests only eight residues modulo thirty. In each moving window
at most 154 integers are coprime to 599 factorial, while π(900) ≥ 154.
-/
namespace Sieve1440

def weight (m : ℕ) : ℕ := if Nat.gcd m (Nat.factorial 599) = 1 then 1 else 0

def size (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => size a n + weight (a + (n + 1))

lemma upper (a n : ℕ) (ha : 599 ≤ a) :
    Nat.primeCounting (a+n) ≤ Nat.primeCounting a + size a n := by
  induction n with
  | zero => simp [size]
  | succ n ih =>
    have h : Nat.primeCounting (a+n+1) = Nat.primeCounting (a+n) +
        if Nat.Prime (a+n+1) then 1 else 0 := Nat.count_succ Nat.Prime (a+n+1)
    rw [← Nat.add_assoc, h, size, ← Nat.add_assoc, ← Nat.add_assoc]
    apply Nat.add_le_add ih
    split_ifs with hp
    · have hc := hp.coprime_iff_not_dvd.mpr
        (mt hp.dvd_factorial.mp (show ¬ a+n+1 ≤ 599 by omega))
      simp [weight, show Nat.gcd (a+n+1) (Nat.factorial 599) = 1 from hc]
    · exact Nat.zero_le _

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
theorem base : 154 ≤ Nat.primeCounting 900 :=
  le_trans (by decide +kernel : 154 ≤ lowerCount 856) (lower _ (by decide))

lemma miss (t p : ℕ) (hp : Nat.Prime p) (hle : p ≤ 599)
    (hd : p ∣ 30) (i : ℕ) (hi : p ∣ i) : weight (t*30+i) = 0 := by
  have h := Nat.dvd_gcd (dvd_add (dvd_mul_of_dvd_right hd t) hi) (hp.dvd_factorial.mpr hle)
  unfold weight
  apply if_neg
  intro e
  rw [e] at h
  exact hp.ne_one (Nat.eq_one_of_dvd_one h)

/-- Only eight residues modulo thirty need to be tested. -/
def stripe (t : ℕ) : ℕ :=
  weight (t*30+1) +
  weight (t*30+7) +
  weight (t*30+11) +
  weight (t*30+13) +
  weight (t*30+17) +
  weight (t*30+19) +
  weight (t*30+23) +
  weight (t*30+29)

set_option maxHeartbeats 500000 in
lemma stripe_eq (t : ℕ) : size (t*30) 30 = stripe t := by
  have m2 := miss t 2 (by decide) (by decide) (by decide)
  have m3 := miss t 3 (by decide) (by decide) (by decide)
  have m5 := miss t 5 (by decide) (by decide) (by decide)
  simp only [size, stripe, Nat.reduceAdd, m2 2 (by decide),
    m3 3 (by decide),
    m2 4 (by decide),
    m5 5 (by decide),
    m2 6 (by decide),
    m2 8 (by decide),
    m3 9 (by decide),
    m2 10 (by decide),
    m2 12 (by decide),
    m2 14 (by decide),
    m3 15 (by decide),
    m2 16 (by decide),
    m2 18 (by decide),
    m2 20 (by decide),
    m3 21 (by decide),
    m2 22 (by decide),
    m2 24 (by decide),
    m5 25 (by decide),
    m2 26 (by decide),
    m3 27 (by decide),
    m2 28 (by decide),
    m2 30 (by decide),
    Nat.zero_add, Nat.add_zero]

lemma stripe_bound (t : ℕ) (ht : 20 ≤ t) :
    Nat.primeCounting ((t+1)*30) ≤ Nat.primeCounting (t*30) + stripe t := by
  rw [← stripe_eq, Nat.add_mul, one_mul]
  exact upper _ _ (by omega)

def charge (t : ℕ) :=
  stripe (t*8) +
  stripe (t*8+1) +
  stripe (t*8+2) +
  stripe (t*8+3) +
  stripe (t*8+4) +
  stripe (t*8+5) +
  stripe (t*8+6) +
  stripe (t*8+7)

def Fits (t b : ℕ) := Nat.primeCounting ((t+1)*240) ≤ Nat.primeCounting (t*240) + b

lemma sumStripes {p0 p1 p2 p3 p4 p5 p6 p7 p8 x0 x1 x2 x3 x4 x5 x6 x7 : ℕ}
    (h0 : p1 ≤ p0 + x0)
    (h1 : p2 ≤ p1 + x1)
    (h2 : p3 ≤ p2 + x2)
    (h3 : p4 ≤ p3 + x3)
    (h4 : p5 ≤ p4 + x4)
    (h5 : p6 ≤ p5 + x5)
    (h6 : p7 ≤ p6 + x6)
    (h7 : p8 ≤ p7 + x7) :
    p8 ≤ p0 + (x0+x1+x2+x3+x4+x5+x6+x7) := by omega

lemma fits (t : ℕ) (ht : 4 ≤ t) : Fits t (charge t) := by
  have h := sumStripes
    (stripe_bound (t*8) (by omega))
    (stripe_bound (t*8+1) (by omega))
    (stripe_bound (t*8+2) (by omega))
    (stripe_bound (t*8+3) (by omega))
    (stripe_bound (t*8+4) (by omega))
    (stripe_bound (t*8+5) (by omega))
    (stripe_bound (t*8+6) (by omega))
    (stripe_bound (t*8+7) (by omega))
  rw [show (t*8+7+1)*30 = (t+1)*240 by ring, show t*8*30 = t*240 by ring] at h
  exact h

def forceValue (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | m+1 => f (m+1)

lemma forceValue_eq (n : ℕ) (f : ℕ → Bool) : forceValue n f = f n := by
  cases n <;> rfl

/-- Five consecutive block bounds are carried from right to left.
Each step adds one block and checks the resulting window of length 1440. -/
def slide (a : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | n+1, b, c, d, e, f =>
    forceValue (charge (a+n)) fun z =>
      decide (z+b+c+d+e+f ≤ 154) && slide a n z b c d e

def check (a n : ℕ) := slide a n (charge (a+n)) (charge (a+n+1))
  (charge (a+n+2)) (charge (a+n+3)) (charge (a+n+4))

def Span (a b : ℕ) : Prop := ∀ t : ℕ, a ≤ t → t < b →
  Nat.primeCounting ((t+6)*240) ≤ Nat.primeCounting (t*240) + 154

lemma join {a b c : ℕ} (ab : Span a b) (bc : Span b c) : Span a c := by
  intro t ha hc
  rcases Nat.lt_or_ge t b with h|h
  · exact ab t ha h
  · exact bc t h hc

lemma telescope {p q r s t u v a b c d e f : ℕ}
    (h₁ : q ≤ p+a) (h₂ : r ≤ q+b) (h₃ : s ≤ r+c)
    (h₄ : t ≤ s+d) (h₅ : u ≤ t+e) (h₆ : v ≤ u+f)
    (hs : a+b+c+d+e+f ≤ 154) : v ≤ p + 154 := by omega

lemma slide_span (a n b c d e f : ℕ) (ha : 4 ≤ a) (h : slide a n b c d e f = true)
    (hb : Fits (a+n) b) (hc : Fits (a+n+1) c) (hd : Fits (a+n+2) d)
    (he : Fits (a+n+3) e) (hf : Fits (a+n+4) f) : Span a (a+n) := by
  induction n generalizing b c d e f with
  | zero => intro t h₁ h₂; omega
  | succ n ih =>
    rw [slide, forceValue_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    have hz := fits (a+n) (by omega)
    intro t hlo hhi
    rcases Nat.lt_or_ge t (a+n) with ht|ht
    · exact ih _ _ _ _ _ h.2 hz hb hc hd he t hlo ht
    · rw [show t = a+n by omega]
      unfold Fits at hz hb hc hd he hf
      exact telescope hz hb hc hd he hf h.1

lemma checked (a n : ℕ) (ha : 4 ≤ a) (ok : check a n = true) : Span a (a+n) :=
  slide_span _ _ _ _ _ _ _ ha ok (fits _ (by omega)) (fits _ (by omega))
    (fits _ (by omega)) (fits _ (by omega)) (fits _ (by omega))

set_option maxRecDepth 4000 in
private def part745 : PLift (Span 745 1030) :=
  ⟨checked 745 285 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part1030 : PLift (Span 1030 1315) :=
  ⟨checked 1030 285 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part1315 : PLift (Span 1315 1600) :=
  ⟨checked 1315 285 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part1600 : PLift (Span 1600 1885) :=
  ⟨checked 1600 285 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part1885 : PLift (Span 1885 2170) :=
  ⟨checked 1885 285 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part2170 : PLift (Span 2170 2455) :=
  ⟨checked 2170 285 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part2455 : PLift (Span 2455 2740) :=
  ⟨checked 2455 285 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part2740 : PLift (Span 2740 3025) :=
  ⟨checked 2740 285 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part3025 : PLift (Span 3025 3310) :=
  ⟨checked 3025 285 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part3310 : PLift (Span 3310 3595) :=
  ⟨checked 3310 285 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part3595 : PLift (Span 3595 3880) :=
  ⟨checked 3595 285 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part3880 : PLift (Span 3880 4165) :=
  ⟨checked 3880 285 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part4165 : PLift (Span 4165 4450) :=
  ⟨checked 4165 285 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part4450 : PLift (Span 4450 4735) :=
  ⟨checked 4450 285 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part4735 : PLift (Span 4735 5020) :=
  ⟨checked 4735 285 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part5020 : PLift (Span 5020 5305) :=
  ⟨checked 5020 285 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part5305 : PLift (Span 5305 5590) :=
  ⟨checked 5305 285 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part5590 : PLift (Span 5590 5875) :=
  ⟨checked 5590 285 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part5875 : PLift (Span 5875 6001) :=
  ⟨checked 5875 126 (by decide) (by decide +kernel)⟩

lemma coverage : Span 745 6001 :=
  (join (join (join (join part745.down part1030.down)
    (join part1315.down part1600.down))
    (join (join part1885.down part2170.down)
    (join part2455.down (join part2740.down part3025.down))))
    (join (join (join part3310.down part3595.down)
    (join part3880.down (join part4165.down part4450.down)))
    (join (join part4735.down part5020.down)
    (join part5305.down (join part5590.down part5875.down)))))

theorem interval (x y : ℕ) (hx : 900 < x) (hx' : x ≤ 1200)
    (hy : y ≤ x ^ 2) (hxy : 180000 < x + y) :
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  have hy' : y ≤ 1440000 := hy.trans (Nat.pow_le_pow_left hx' 2)
  let t := y / 240
  have tl : 745 ≤ t := by unfold t; omega
  have th : t < 6001 := by unfold t; omega
  have hl : t*240 ≤ y := by unfold t; omega
  have hu : x+y ≤ (t+6)*240 := by unfold t; omega
  have h₁ := Nat.monotone_primeCounting hu
  have h₃ := coverage t tl th
  have h₄ := Nat.monotone_primeCounting hl
  have h₅ := base.trans (Nat.monotone_primeCounting hx.le)
  omega

end Sieve1440

theorem OMA.solution : OMA.R_oeis_a000720_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro x y hx hx' _ _ hy hxy _ _ _ _
  exact Sieve1440.interval x y hx hx' hy hxy
