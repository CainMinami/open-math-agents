import OMAReductions.R_oeis_a000720_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# A short interval bound for A000720

Any interval (y,y+x] in this branch is contained in one of 1506 aligned
windows of length 720. Each window is covered by six blocks of length 120.
An integer above 211 can be prime only if it is coprime to 211 factorial.
The sieve counts at most 87 survivors per window, and π(450) is at least 87.
-/
namespace Sieve720

def weight (m : ℕ) : ℕ := if Nat.gcd m (Nat.factorial 211) = 1 then 1 else 0

def size (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => size a n + weight (a + (n + 1))

lemma upper (a n : ℕ) (ha : 211 ≤ a) :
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
        (mt hp.dvd_factorial.mp (show ¬ a+n+1 ≤ 211 by omega))
      simp [weight, show Nat.gcd (a+n+1) (Nat.factorial 211) = 1 from hc]
    · exact Nat.zero_le _

set_option maxRecDepth 4000 in
theorem base : 87 ≤ Nat.primeCounting 450 := by decide +kernel

lemma miss (t p : ℕ) (hp : Nat.Prime p) (hle : p ≤ 211)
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

lemma stripe_bound (t : ℕ) (ht : 8 ≤ t) :
    Nat.primeCounting ((t+1)*30) ≤ Nat.primeCounting (t*30) + stripe t := by
  rw [← stripe_eq, Nat.add_mul, one_mul]
  exact upper _ _ (by omega)

def charge (t : ℕ) := stripe (t*4) + stripe (t*4+1) + stripe (t*4+2) + stripe (t*4+3)

def Fits (t b : ℕ) := Nat.primeCounting ((t+1)*120) ≤ Nat.primeCounting (t*120) + b

lemma addFour {p q r s t a b c d : ℕ} (h₁ : q ≤ p+a) (h₂ : r ≤ q+b)
    (h₃ : s ≤ r+c) (h₄ : t ≤ s+d) : t ≤ p + (a+b+c+d) := by omega

lemma fits (t : ℕ) (ht : 2 ≤ t) : Fits t (charge t) := by
  have h := addFour (stripe_bound (t*4) (by omega)) (stripe_bound (t*4+1) (by omega))
    (stripe_bound (t*4+2) (by omega)) (stripe_bound (t*4+3) (by omega))
  rw [show (t*4+3+1)*30 = (t+1)*120 by ring, show t*4*30 = t*120 by ring] at h
  exact h

def forceValue (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | m+1 => f (m+1)

lemma forceValue_eq (n : ℕ) (f : ℕ → Bool) : forceValue n f = f n := by
  cases n <;> rfl

/-- Five consecutive block bounds are carried from right to left.
Each step adds one block and checks the resulting window of length 720. -/
def slide (a : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | n+1, b, c, d, e, f =>
    forceValue (charge (a+n)) fun z =>
      decide (z+b+c+d+e+f ≤ 87) && slide a n z b c d e

def check (a n : ℕ) := slide a n (charge (a+n)) (charge (a+n+1))
  (charge (a+n+2)) (charge (a+n+3)) (charge (a+n+4))

def Span (a b : ℕ) : Prop := ∀ t : ℕ, a ≤ t → t < b →
  Nat.primeCounting ((t+6)*120) ≤ Nat.primeCounting (t*120) + 87

lemma join {a b c : ℕ} (ab : Span a b) (bc : Span b c) : Span a c := by
  intro t ha hc
  rcases Nat.lt_or_ge t b with h|h
  · exact ab t ha h
  · exact bc t h hc

lemma telescope {p q r s t u v a b c d e f : ℕ}
    (h₁ : q ≤ p+a) (h₂ : r ≤ q+b) (h₃ : s ≤ r+c)
    (h₄ : t ≤ s+d) (h₅ : u ≤ t+e) (h₆ : v ≤ u+f)
    (hs : a+b+c+d+e+f ≤ 87) : v ≤ p + 87 := by omega

lemma slide_span (a n b c d e f : ℕ) (ha : 2 ≤ a) (h : slide a n b c d e f = true)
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

lemma checked (a n : ℕ) (ha : 2 ≤ a) (ok : check a n = true) : Span a (a+n) :=
  slide_span _ _ _ _ _ _ _ ha ok (fits _ (by omega)) (fits _ (by omega))
    (fits _ (by omega)) (fits _ (by omega)) (fits _ (by omega))

set_option maxRecDepth 4000 in
private def part1495 : PLift (Span 1495 1621) := ⟨checked 1495 126 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part1621 : PLift (Span 1621 1747) := ⟨checked 1621 126 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part1747 : PLift (Span 1747 1873) := ⟨checked 1747 126 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part1873 : PLift (Span 1873 1999) := ⟨checked 1873 126 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part1999 : PLift (Span 1999 2125) := ⟨checked 1999 126 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part2125 : PLift (Span 2125 2251) := ⟨checked 2125 126 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part2251 : PLift (Span 2251 2377) := ⟨checked 2251 126 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part2377 : PLift (Span 2377 2503) := ⟨checked 2377 126 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part2503 : PLift (Span 2503 2629) := ⟨checked 2503 126 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part2629 : PLift (Span 2629 2755) := ⟨checked 2629 126 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part2755 : PLift (Span 2755 2881) := ⟨checked 2755 126 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4000 in
private def part2881 : PLift (Span 2881 3001) := ⟨checked 2881 120 (by decide) (by decide +kernel)⟩

lemma coverage : Span 1495 3001 :=
  (join (join (join part1495.down (join part1621.down part1747.down)) (join part1873.down (join part1999.down part2125.down))) (join (join part2251.down (join part2377.down part2503.down)) (join part2629.down (join part2755.down part2881.down))))

theorem interval (x y : ℕ) (hx : 450 < x) (hx' : x ≤ 600)
    (hy : y ≤ x ^ 2) (hxy : 180000 < x + y) :
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  have hy' : y ≤ 360000 := hy.trans (Nat.pow_le_pow_left hx' 2)
  let t := y / 120
  have tl : 1495 ≤ t := by unfold t; omega
  have th : t < 3001 := by unfold t; omega
  have hl : t*120 ≤ y := by unfold t; omega
  have hu : x+y ≤ (t+6)*120 := by unfold t; omega
  have h₁ := Nat.monotone_primeCounting hu
  have h₃ := coverage t tl th
  have h₄ := Nat.monotone_primeCounting hl
  have h₅ := base.trans (Nat.monotone_primeCounting hx.le)
  omega

end Sieve720

theorem OMA.solution : OMA.R_oeis_a000720_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro x y hx _ hx' _ _ hy hxy _ _ _ _
  exact Sieve720.interval x y hx hx' hy hxy
