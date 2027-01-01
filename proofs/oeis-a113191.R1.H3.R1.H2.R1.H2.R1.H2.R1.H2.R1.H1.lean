import OMAReductions.R_oeis_a113191_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
For noncoprime Lucas terms in the specified range, some prime divides
the product but its fifth power does not. The prime need not divide both terms.
-/

namespace LucasBand2400

open OMA.S_oeis_a113191 (lucas)

def allPos (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i + 1 => f (i+1) && allPos f i

lemma allPos_spec {f : ℕ → Bool} {n : ℕ} (h : allPos f n = true)
    {i : ℕ} (hi : 0 < i) (hle : i ≤ n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allPos, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hle with rfl | hl
    · exact h.1
    · exact ih h.2 (by omega)

def trial (q : ℕ) := allPos (fun i =>
  allPos (fun j => q % ((i - 1) * 150 + j + 1) != 0) 150) 150

lemma trial_prime {q : ℕ} (hq : 2 ≤ q) (hs : q < 22502 * 22502)
    (he : trial q = true) : Nat.Prime q := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hq, ?_⟩
  intro m hm hm' hd
  have ht : Nat.sqrt q < 22502 := Nat.sqrt_lt.mpr hs
  unfold trial at he
  have h1 := allPos_spec he (by omega : 0 < (m-2) / 150 + 1) (by omega)
  have h2 := allPos_spec h1 (by omega : 0 < (m-2) % 150 + 1) (by omega)
  rw [show ((m - 2) / 150 + 1 - 1) * 150 + ((m - 2) % 150 + 1) + 1 = m by omega,
    Nat.mod_eq_zero_of_dvd hd] at h2
  contradiction

def quick (u : ℕ) := 2 * Nat.fastFib (u + 1) - Nat.fastFib u

lemma quick_eq (u : ℕ) : quick u = lucas u := by
  have aux (n : ℕ) : lucas n + Nat.fib n = 2 * Nat.fib (n + 1) := by
    induction n using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more n ih ih' =>
      have hf := Nat.fib_add_two (n := n)
      rw [lucas, Nat.fib_add_two (n := n+1)]
      omega
  unfold quick
  rw [Nat.fastFib_eq, Nat.fastFib_eq, ← aux]
  omega

def useful (x q k : ℕ) := x % q == 0 && x % (q ^ k) != 0

def good (x : ℕ) :=
  useful x 2 3 ||
  useful x 11 2 ||
  useful x 29 3 ||
  useful x 139 3 ||
  useful x 199 3 ||
  useful x 521 3 ||
  useful x 3571 3 ||
  useful x 59 3 ||
  useful x 709 3 ||
  useful x 1559 3 ||
  useful x 6709 3 ||
  useful x 7069 3 ||
  useful x 9349 3 ||
  useful x 3010349 3 ||
  useful x 9029 3 ||
  useful x 22091 3 ||
  useful x 54018521 3 ||
  useful x 370248451 3

def safe (x : ℕ) :=
  x % (2 ^ 3) != 0 &&
  x % (11 ^ 4) != 0 &&
  x % (29 ^ 3) != 0 &&
  x % (139 ^ 3) != 0 &&
  x % (199 ^ 3) != 0 &&
  x % (521 ^ 3) != 0 &&
  x % (3571 ^ 3) != 0 &&
  x % (59 ^ 3) != 0 &&
  x % (709 ^ 3) != 0 &&
  x % (1559 ^ 3) != 0 &&
  x % (6709 ^ 3) != 0 &&
  x % (7069 ^ 3) != 0 &&
  x % (9349 ^ 3) != 0 &&
  x % (3010349 ^ 3) != 0 &&
  x % (9029 ^ 3) != 0 &&
  x % (22091 ^ 3) != 0 &&
  x % (54018521 ^ 3) != 0 &&
  x % (370248451 ^ 3) != 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private def bounds : PLift (allPos (fun i => safe (quick i)) 2400 = true) :=
  ⟨by decide +kernel⟩

lemma useful_ne {x y q k l : ℕ} (hq : Nat.Prime q) (hkl : k + l = 6)
    (hx : useful x q k = true) (hy : (y % (q ^ l) != 0) = true)
    (a p : ℕ) (hp : 5 ≤ p) : x * y ≠ a ^ p := by
  intro he
  simp [useful] at hx hy
  have hn : x ≠ 0 := by intro h; exact hx.2 (by rw [h, Nat.zero_mod])
  have hn' : y ≠ 0 := by intro h; exact hy (by rw [h, Nat.zero_mod])
  have hax : x.factorization q < k := lt_of_not_ge fun h =>
    hx.2 (Nat.mod_eq_zero_of_dvd ((hq.pow_dvd_iff_le_factorization hn).mpr h))
  have hay : y.factorization q < l := lt_of_not_ge fun h =>
    hy (Nat.mod_eq_zero_of_dvd ((hq.pow_dvd_iff_le_factorization hn').mpr h))
  have hpow : q ∣ a ^ p := by
    rw [← he]
    exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hx.1) _
  have ha : q ∣ a := hq.dvd_of_dvd_pow hpow
  have h5 : q ^ 5 ∣ x * y := by
    rw [he]
    exact (pow_dvd_pow_of_dvd ha 5).trans (pow_dvd_pow a hp)
  have h := (hq.pow_dvd_iff_le_factorization (mul_ne_zero hn hn')).mp h5
  rw [Nat.factorization_mul hn hn', Finsupp.add_apply] at h
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
lemma good_ne {x y : ℕ} (hx : good x = true) (hy : safe y = true)
    (a p : ℕ) (hp : 5 ≤ p) : x * y ≠ a ^ p := by
  simp only [good, Bool.or_eq_true] at hx
  simp only [safe, Bool.and_eq_true] at hy
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, h11⟩, h29⟩, h139⟩, h199⟩, h521⟩, h3571⟩, h59⟩, h709⟩, h1559⟩, h6709⟩, h7069⟩, h9349⟩, h3010349⟩, h9029⟩, h22091⟩, h54018521⟩, h370248451⟩ := hy
  rcases hx with ((((((((((((((((g | g) | g) | g) | g) | g) | g) | g) | g) | g) | g) | g) | g) | g) | g) | g) | g) | g
  · exact useful_ne (by norm_num) (by decide) g h2 a p hp
  · exact useful_ne (by norm_num) (by decide) g h11 a p hp
  · exact useful_ne (by norm_num) (by decide) g h29 a p hp
  · exact useful_ne (by norm_num) (by decide) g h139 a p hp
  · exact useful_ne (by norm_num) (by decide) g h199 a p hp
  · exact useful_ne (by norm_num) (by decide) g h521 a p hp
  · exact useful_ne (by norm_num) (by decide) g h3571 a p hp
  · exact useful_ne (by norm_num) (by decide) g h59 a p hp
  · exact useful_ne (by norm_num) (by decide) g h709 a p hp
  · exact useful_ne (by norm_num) (by decide) g h1559 a p hp
  · exact useful_ne (by norm_num) (by decide) g h6709 a p hp
  · exact useful_ne (by norm_num) (by decide) g h7069 a p hp
  · exact useful_ne (by norm_num) (by decide) g h9349 a p hp
  · exact useful_ne (trial_prime (by decide) (by decide) (by decide +kernel)) (by decide) g h3010349 a p hp
  · exact useful_ne (by norm_num) (by decide) g h9029 a p hp
  · exact useful_ne (by norm_num) (by decide) g h22091 a p hp
  · exact useful_ne (trial_prime (by decide) (by decide) (by decide +kernel)) (by decide) g h54018521 a p hp
  · exact useful_ne (trial_prime (by decide) (by decide) (by decide +kernel)) (by decide) g h370248451 a p hp

def block (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 =>
    let y := quick (2 * (b+j) + 1)
    (if good y then 1 else y) * block b j

lemma dvd_block (b i n : ℕ) (hi : i < n) (h : ¬good (quick (2 * (b+i) + 1)) = true) :
    quick (2 * (b+i) + 1) ∣ block b n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [block]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · simp only [if_neg h]
      exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hl) _

def row (u : ℕ) := good (quick u) || allPos (fun k =>
  let b := (k - 1) * 40
  Nat.gcd (quick u) (block b (min 40 (u / 2 - b))) == 1) ((u / 2 + 39) / 40)

lemma get {u v : ℕ} (a p : ℕ) (hp : 5 ≤ p) (hu : u ≤ 2400) (hv : v < u)
    (ho : Odd v) (hxy : ¬ (lucas u).Coprime (lucas v)) (hr : row u = true) :
    lucas u * lucas v ≠ a ^ p := by
  obtain ⟨j, rfl⟩ := ho
  simp only [← quick_eq] at hxy ⊢
  rw [row, Bool.or_eq_true] at hr
  rcases hr with h | h
  · exact good_ne h (allPos_spec bounds.down (by omega) (by omega)) a p hp
  by_cases hg : good (quick (2*j+1)) = true
  · rw [mul_comm]
    exact good_ne hg (allPos_spec bounds.down (by omega) hu) a p hp
  have hh := allPos_spec h (by omega : 0 < j / 40 + 1) (by omega)
  have hc : (quick u).Coprime (block (j / 40 * 40) (min 40 (u / 2 - j / 40 * 40))) :=
    eq_of_beq hh
  refine (hxy (hc.of_dvd_right ?_)).elim
  have hd := dvd_block (j / 40 * 40) (j % 40) (min 40 (u / 2 - j / 40 * 40)) (by omega)
  rw [show j / 40 * 40 + j % 40 = j by omega] at hd
  exact hd hg

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def cert1300 : PLift (allPos (fun i => row (1200 + i)) 100 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def cert1400 : PLift (allPos (fun i => row (1300 + i)) 100 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def cert1500 : PLift (allPos (fun i => row (1400 + i)) 100 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def cert1600 : PLift (allPos (fun i => row (1500 + i)) 100 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def cert1700 : PLift (allPos (fun i => row (1600 + i)) 100 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def cert1800 : PLift (allPos (fun i => row (1700 + i)) 100 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def cert1900 : PLift (allPos (fun i => row (1800 + i)) 100 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def cert2000 : PLift (allPos (fun i => row (1900 + i)) 100 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def cert2100 : PLift (allPos (fun i => row (2000 + i)) 100 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def cert2200 : PLift (allPos (fun i => row (2100 + i)) 100 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def cert2300 : PLift (allPos (fun i => row (2200 + i)) 100 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def cert2400 : PLift (allPos (fun i => row (2300 + i)) 100 = true) := ⟨by decide +kernel⟩

end LucasBand2400

open LucasBand2400

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a113191_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u v a p hlo hu hv ho hxy _ hp _ _
  apply get a p hp hu hv ho hxy
  by_cases h1300 : u ≤ 1300
  · have hr : row (1200 + (u - 1200)) = true :=
      allPos_spec cert1300.down (by omega : 0 < u - 1200) (by omega)
    rwa [show 1200 + (u - 1200) = u by omega] at hr
  by_cases h1400 : u ≤ 1400
  · have hr : row (1300 + (u - 1300)) = true :=
      allPos_spec cert1400.down (by omega : 0 < u - 1300) (by omega)
    rwa [show 1300 + (u - 1300) = u by omega] at hr
  by_cases h1500 : u ≤ 1500
  · have hr : row (1400 + (u - 1400)) = true :=
      allPos_spec cert1500.down (by omega : 0 < u - 1400) (by omega)
    rwa [show 1400 + (u - 1400) = u by omega] at hr
  by_cases h1600 : u ≤ 1600
  · have hr : row (1500 + (u - 1500)) = true :=
      allPos_spec cert1600.down (by omega : 0 < u - 1500) (by omega)
    rwa [show 1500 + (u - 1500) = u by omega] at hr
  by_cases h1700 : u ≤ 1700
  · have hr : row (1600 + (u - 1600)) = true :=
      allPos_spec cert1700.down (by omega : 0 < u - 1600) (by omega)
    rwa [show 1600 + (u - 1600) = u by omega] at hr
  by_cases h1800 : u ≤ 1800
  · have hr : row (1700 + (u - 1700)) = true :=
      allPos_spec cert1800.down (by omega : 0 < u - 1700) (by omega)
    rwa [show 1700 + (u - 1700) = u by omega] at hr
  by_cases h1900 : u ≤ 1900
  · have hr : row (1800 + (u - 1800)) = true :=
      allPos_spec cert1900.down (by omega : 0 < u - 1800) (by omega)
    rwa [show 1800 + (u - 1800) = u by omega] at hr
  by_cases h2000 : u ≤ 2000
  · have hr : row (1900 + (u - 1900)) = true :=
      allPos_spec cert2000.down (by omega : 0 < u - 1900) (by omega)
    rwa [show 1900 + (u - 1900) = u by omega] at hr
  by_cases h2100 : u ≤ 2100
  · have hr : row (2000 + (u - 2000)) = true :=
      allPos_spec cert2100.down (by omega : 0 < u - 2000) (by omega)
    rwa [show 2000 + (u - 2000) = u by omega] at hr
  by_cases h2200 : u ≤ 2200
  · have hr : row (2100 + (u - 2100)) = true :=
      allPos_spec cert2200.down (by omega : 0 < u - 2100) (by omega)
    rwa [show 2100 + (u - 2100) = u by omega] at hr
  by_cases h2300 : u ≤ 2300
  · have hr : row (2200 + (u - 2200)) = true :=
      allPos_spec cert2300.down (by omega : 0 < u - 2200) (by omega)
    rwa [show 2200 + (u - 2200) = u by omega] at hr
  have hr : row (2300 + (u - 2300)) = true :=
    allPos_spec cert2400.down (by omega : 0 < u - 2300) (by omega)
  rwa [show 2300 + (u - 2300) = u by omega] at hr
