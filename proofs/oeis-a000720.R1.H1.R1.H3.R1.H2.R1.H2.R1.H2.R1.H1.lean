import OMAReductions.R_oeis_a000720_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# A000720 for 1200 < x ≤ 2400

The primes in (y,y+x] are coprime to the product of primes up to 599.
Round y down to a multiple of 300 and cover the interval with 6, 8 or 9 blocks
of length 300. Each window bound is compared with a certified lower bound
for π(x) at the left endpoint of the corresponding range.
-/
namespace Sieve2400

def wheel : ℕ :=
  31593200588075913689970182876007553570909421666260419385429299398402529944517173289900520347153350493497280131802427122599698326552878073675733671818666226970431485829830266569226518041925342790985720668473442619880541151076677539407004895703510

lemma wheel_dvd : wheel ∣ Nat.factorial 599 := by decide +kernel

lemma thirty : 30 ∣ wheel := by decide +kernel

def weight (m : ℕ) : ℕ := if Nat.gcd m wheel = 1 then 1 else 0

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
        (show ¬ a+n+1 ∣ wheel from fun hd => by
          have := hp.dvd_factorial.mp (dvd_trans hd wheel_dvd)
          omega)
      simp [weight, show Nat.gcd (a+n+1) wheel = 1 from hc]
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
theorem base : 196 ≤ Nat.primeCounting 1200 :=
  le_trans (by decide +kernel : 196 ≤ lowerCount 1156) (lower _ (by decide))

set_option maxRecDepth 8000 in
theorem second : 239 ≤ Nat.primeCounting 1500 :=
  le_trans (by decide +kernel : 239 ≤ lowerCount 1456) (lower _ (by decide))

set_option maxRecDepth 8000 in
theorem third : 278 ≤ Nat.primeCounting 1800 :=
  le_trans (by decide +kernel : 278 ≤ lowerCount 1756) (lower _ (by decide))

lemma miss (t p : ℕ) (hp : Nat.Prime p)
    (hd : p ∣ 30) (i : ℕ) (hi : p ∣ i) : weight (t*30+i) = 0 := by
  have h := Nat.dvd_gcd (dvd_add (dvd_mul_of_dvd_right hd t) hi) (dvd_trans hd thirty)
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
  have m2 := miss t 2 (by decide) (by decide)
  have m3 := miss t 3 (by decide) (by decide)
  have m5 := miss t 5 (by decide) (by decide)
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
  stripe (t*10) +
  stripe (t*10+1) +
  stripe (t*10+2) +
  stripe (t*10+3) +
  stripe (t*10+4) +
  stripe (t*10+5) +
  stripe (t*10+6) +
  stripe (t*10+7) +
  stripe (t*10+8) +
  stripe (t*10+9)

def Fits (t b : ℕ) := Nat.primeCounting ((t+1)*300) ≤ Nat.primeCounting (t*300) + b

lemma sumStripes {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℕ}
    (h0 : p1 ≤ p0 + x0)
    (h1 : p2 ≤ p1 + x1)
    (h2 : p3 ≤ p2 + x2)
    (h3 : p4 ≤ p3 + x3)
    (h4 : p5 ≤ p4 + x4)
    (h5 : p6 ≤ p5 + x5)
    (h6 : p7 ≤ p6 + x6)
    (h7 : p8 ≤ p7 + x7)
    (h8 : p9 ≤ p8 + x8)
    (h9 : p10 ≤ p9 + x9) :
    p10 ≤ p0 + (x0+x1+x2+x3+x4+x5+x6+x7+x8+x9) := by omega

lemma fits (t : ℕ) (ht : 4 ≤ t) : Fits t (charge t) := by
  have h := sumStripes
    (stripe_bound (t*10) (by omega))
    (stripe_bound (t*10+1) (by omega))
    (stripe_bound (t*10+2) (by omega))
    (stripe_bound (t*10+3) (by omega))
    (stripe_bound (t*10+4) (by omega))
    (stripe_bound (t*10+5) (by omega))
    (stripe_bound (t*10+6) (by omega))
    (stripe_bound (t*10+7) (by omega))
    (stripe_bound (t*10+8) (by omega))
    (stripe_bound (t*10+9) (by omega))
  rw [show (t*10+9+1)*30 = (t+1)*300 by ring, show t*10*30 = t*300 by ring] at h
  exact h

def forceValue (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | m+1 => f (m+1)

lemma forceValue_eq (n : ℕ) (f : ℕ → Bool) : forceValue n f = f n := by
  cases n <;> rfl

/-- Carry the bounds for the next eight blocks, right to left.
Check all three window lengths using each newly computed block. -/
def slide (a : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _, _ => true
  | n+1, b, c, d, e, f, g, i, j =>
    forceValue (charge (a+n)) fun z =>
      decide (z+b+c+d+e+f ≤ 196) && decide (z+b+c+d+e+f+g+i ≤ 239) &&
        decide (z+b+c+d+e+f+g+i+j ≤ 278) && slide a n z b c d e f g i

def check (a n : ℕ) := slide a n (charge (a+n)) (charge (a+n+1))
  (charge (a+n+2)) (charge (a+n+3)) (charge (a+n+4)) (charge (a+n+5))
  (charge (a+n+6)) (charge (a+n+7))

def Span (a b : ℕ) : Prop := ∀ t : ℕ, a ≤ t → t < b →
  Nat.primeCounting ((t+6)*300) ≤ Nat.primeCounting (t*300) + 196 ∧
  Nat.primeCounting ((t+8)*300) ≤ Nat.primeCounting (t*300) + 239 ∧
  Nat.primeCounting ((t+9)*300) ≤ Nat.primeCounting (t*300) + 278

lemma join {a b c : ℕ} (ab : Span a b) (bc : Span b c) : Span a c := by
  intro t ha hc
  rcases Nat.lt_or_ge t b with h|h
  · exact ab t ha h
  · exact bc t h hc

lemma telescope {p q r s t u v w x y a b c d e f g i j : ℕ}
    (h₁ : q ≤ p+a) (h₂ : r ≤ q+b) (h₃ : s ≤ r+c) (h₄ : t ≤ s+d)
    (h₅ : u ≤ t+e) (h₆ : v ≤ u+f) (h₇ : w ≤ v+g) (h₈ : x ≤ w+i) (h₉ : y ≤ x+j)
    (hs : a+b+c+d+e+f ≤ 196) (hm : a+b+c+d+e+f+g+i ≤ 239)
    (hl : a+b+c+d+e+f+g+i+j ≤ 278) :
    v ≤ p + 196 ∧ x ≤ p + 239 ∧ y ≤ p + 278 := by omega

lemma slide_span (a n b c d e f g i j : ℕ) (ha : 4 ≤ a)
    (h : slide a n b c d e f g i j = true)
    (hb : Fits (a+n) b) (hc : Fits (a+n+1) c) (hd : Fits (a+n+2) d)
    (he : Fits (a+n+3) e) (hf : Fits (a+n+4) f) (hg : Fits (a+n+5) g)
    (hi : Fits (a+n+6) i) (hj : Fits (a+n+7) j) : Span a (a+n) := by
  induction n generalizing b c d e f g i j with
  | zero => intro t h₁ h₂; omega
  | succ n ih =>
    simp only [slide, forceValue_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    have hz := fits (a+n) (by omega)
    intro t hlo hhi
    rcases Nat.lt_or_ge t (a+n) with ht|ht
    · exact ih _ _ _ _ _ _ _ _ h.2 hz hb hc hd he hf hg hi t hlo ht
    · rw [show t = a+n by omega]
      unfold Fits at hz hb hc hd he hf hg hi hj
      exact telescope hz hb hc hd he hf hg hi hj h.1.1.1 h.1.1.2 h.1.2

lemma checked (a n : ℕ) (ha : 4 ≤ a) (ok : check a n = true) : Span a (a+n) :=
  slide_span _ _ _ _ _ _ _ _ _ _ ha ok (fits _ (by omega)) (fits _ (by omega))
    (fits _ (by omega)) (fits _ (by omega)) (fits _ (by omega)) (fits _ (by omega))
    (fits _ (by omega)) (fits _ (by omega))

set_option maxRecDepth 5000 in
private def part592 : PLift (Span 592 952) :=
  ⟨checked 592 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part952 : PLift (Span 952 1312) :=
  ⟨checked 952 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part1312 : PLift (Span 1312 1672) :=
  ⟨checked 1312 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part1672 : PLift (Span 1672 2032) :=
  ⟨checked 1672 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part2032 : PLift (Span 2032 2392) :=
  ⟨checked 2032 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part2392 : PLift (Span 2392 2752) :=
  ⟨checked 2392 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part2752 : PLift (Span 2752 3112) :=
  ⟨checked 2752 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part3112 : PLift (Span 3112 3472) :=
  ⟨checked 3112 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part3472 : PLift (Span 3472 3832) :=
  ⟨checked 3472 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part3832 : PLift (Span 3832 4192) :=
  ⟨checked 3832 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part4192 : PLift (Span 4192 4552) :=
  ⟨checked 4192 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part4552 : PLift (Span 4552 4912) :=
  ⟨checked 4552 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part4912 : PLift (Span 4912 5272) :=
  ⟨checked 4912 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part5272 : PLift (Span 5272 5632) :=
  ⟨checked 5272 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part5632 : PLift (Span 5632 5992) :=
  ⟨checked 5632 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part5992 : PLift (Span 5992 6352) :=
  ⟨checked 5992 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part6352 : PLift (Span 6352 6712) :=
  ⟨checked 6352 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part6712 : PLift (Span 6712 7072) :=
  ⟨checked 6712 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part7072 : PLift (Span 7072 7432) :=
  ⟨checked 7072 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part7432 : PLift (Span 7432 7792) :=
  ⟨checked 7432 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part7792 : PLift (Span 7792 8152) :=
  ⟨checked 7792 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part8152 : PLift (Span 8152 8512) :=
  ⟨checked 8152 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part8512 : PLift (Span 8512 8872) :=
  ⟨checked 8512 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part8872 : PLift (Span 8872 9232) :=
  ⟨checked 8872 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part9232 : PLift (Span 9232 9592) :=
  ⟨checked 9232 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part9592 : PLift (Span 9592 9952) :=
  ⟨checked 9592 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part9952 : PLift (Span 9952 10312) :=
  ⟨checked 9952 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part10312 : PLift (Span 10312 10672) :=
  ⟨checked 10312 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part10672 : PLift (Span 10672 11032) :=
  ⟨checked 10672 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part11032 : PLift (Span 11032 11392) :=
  ⟨checked 11032 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part11392 : PLift (Span 11392 11752) :=
  ⟨checked 11392 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part11752 : PLift (Span 11752 12112) :=
  ⟨checked 11752 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part12112 : PLift (Span 12112 12472) :=
  ⟨checked 12112 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part12472 : PLift (Span 12472 12832) :=
  ⟨checked 12472 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part12832 : PLift (Span 12832 13192) :=
  ⟨checked 12832 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part13192 : PLift (Span 13192 13552) :=
  ⟨checked 13192 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part13552 : PLift (Span 13552 13912) :=
  ⟨checked 13552 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part13912 : PLift (Span 13912 14272) :=
  ⟨checked 13912 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part14272 : PLift (Span 14272 14632) :=
  ⟨checked 14272 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part14632 : PLift (Span 14632 14992) :=
  ⟨checked 14632 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part14992 : PLift (Span 14992 15352) :=
  ⟨checked 14992 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part15352 : PLift (Span 15352 15712) :=
  ⟨checked 15352 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part15712 : PLift (Span 15712 16072) :=
  ⟨checked 15712 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part16072 : PLift (Span 16072 16432) :=
  ⟨checked 16072 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part16432 : PLift (Span 16432 16792) :=
  ⟨checked 16432 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part16792 : PLift (Span 16792 17152) :=
  ⟨checked 16792 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part17152 : PLift (Span 17152 17512) :=
  ⟨checked 17152 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part17512 : PLift (Span 17512 17872) :=
  ⟨checked 17512 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part17872 : PLift (Span 17872 18232) :=
  ⟨checked 17872 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part18232 : PLift (Span 18232 18592) :=
  ⟨checked 18232 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part18592 : PLift (Span 18592 18952) :=
  ⟨checked 18592 360 (by decide) (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def part18952 : PLift (Span 18952 19201) :=
  ⟨checked 18952 249 (by decide) (by decide +kernel)⟩

lemma coverage : Span 592 19201 :=
  (join (join (join (join (join part592.down (join part952.down part1312.down))
    (join part1672.down (join part2032.down part2392.down)))
    (join (join part2752.down (join part3112.down part3472.down))
    (join (join part3832.down part4192.down)
    (join part4552.down part4912.down))))
    (join (join (join part5272.down (join part5632.down part5992.down))
    (join part6352.down (join part6712.down part7072.down)))
    (join (join part7432.down (join part7792.down part8152.down))
    (join (join part8512.down part8872.down)
    (join part9232.down part9592.down)))))
    (join (join (join (join part9952.down (join part10312.down part10672.down))
    (join part11032.down (join part11392.down part11752.down)))
    (join (join part12112.down (join part12472.down part12832.down))
    (join (join part13192.down part13552.down)
    (join part13912.down part14272.down))))
    (join (join (join part14632.down (join part14992.down part15352.down))
    (join part15712.down (join part16072.down part16432.down)))
    (join (join part16792.down (join part17152.down part17512.down))
    (join (join part17872.down part18232.down)
    (join part18592.down part18952.down))))))

theorem interval (x y : ℕ) (hx : 1200 < x) (hx' : x ≤ 2400)
    (hy : y ≤ x ^ 2) (hxy : 180000 < x + y) :
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  have hy' : y ≤ 5760000 := hy.trans (Nat.pow_le_pow_left hx' 2)
  let t := y / 300
  have tl : 592 ≤ t := by unfold t; omega
  have th : t < 19201 := by unfold t; omega
  have hl : t*300 ≤ y := by unfold t; omega
  have h₄ := Nat.monotone_primeCounting hl
  obtain ⟨h₆, h₈, h₉⟩ := coverage t tl th
  rw [Nat.add_comm (Nat.primeCounting x)]
  by_cases hs : x ≤ 1500
  · have hu : x+y ≤ (t+6)*300 := by unfold t; omega
    exact ((Nat.monotone_primeCounting hu).trans h₆).trans
      (Nat.add_le_add h₄ (base.trans (Nat.monotone_primeCounting hx.le)))
  by_cases hm : x ≤ 1800
  · have hu : x+y ≤ (t+8)*300 := by unfold t; omega
    exact ((Nat.monotone_primeCounting hu).trans h₈).trans
      (Nat.add_le_add h₄ (second.trans (Nat.monotone_primeCounting (by omega))))
  · have hu : x+y ≤ (t+9)*300 := by unfold t; omega
    exact ((Nat.monotone_primeCounting hu).trans h₉).trans
      (Nat.add_le_add h₄ (third.trans (Nat.monotone_primeCounting (by omega))))

end Sieve2400

theorem OMA.solution : OMA.R_oeis_a000720_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x y hx hx' _ _ hy hxy _ _ _ _ _
  exact Sieve2400.interval x y hx hx' hy hxy
