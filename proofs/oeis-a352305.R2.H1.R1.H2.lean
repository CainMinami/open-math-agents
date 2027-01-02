import OMAReductions.R_oeis_a352305_R2_H1_R1
import Mathlib
/-
For u = n/2, bit i = u − a in each block counts small odd primes p
for which u − (p+1)/2 indexes an odd prime. The first 2048 bits give
room for the shifts. The sieve is adapted from my A288244 proof.
The small-range sibling by @sashaMSU also uses bit masks.

The counter starts at two. Each new prime contributes at most one to
the counter at each bit, and overflow is recorded permanently. Overflow
therefore certifies at least six hits. The prime list, the counters
and the entire coverage computation are checked in the kernel.
-/
namespace BJ
def reps (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => let v := reps p d; v ||| (v <<< (p * 2^d))
def small (p : ℕ) := p ≤ 100 || Nat.gcd p (Nat.factorial 100) == 1
def mark (a i : ℕ) :=
  let p := 2*i+3
  if p ≤ 10000 && small p && p*p ≤ 2*(a+524288)+1 then
    let r := (i+1+p-a%p)%p
    reps p (19 - Nat.log2 p) <<< r
  else 0
def sieve (a : ℕ) : ℕ → ℕ → ℕ
  | 0, i => mark a i
  | d+1, i => sieve a d i ||| sieve a d (i + 2^d)
def run (a : ℕ) := sieve a 13 0

def x (a : ℕ) := 2*a+1

def pm (a : ℕ) := (run a) ^^^ ((1 <<< 524288)-1)
lemma bits (p d j : ℕ) (hp : 0 < p) (hj : j < p*2^d) :
    (reps p d).testBit j = true ↔ p ∣ j := by
  induction d generalizing j with
  | zero =>
    simp only [pow_zero,mul_one] at hj
    rw [reps, show 1 = (2:ℕ)^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq,
        Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt hj, eq_comm]
  | succ d ih =>
    rw [pow_succ, ← mul_assoc] at hj
    rw [reps,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq]
    have hb : reps p d < 2^(p*2^d) := by
      clear ih hj
      induction d with
      | zero => simpa [reps] using Nat.one_lt_two_pow hp.ne'
      | succ d h =>
        rw [reps, pow_succ, ← mul_assoc, mul_two]
        apply Nat.or_lt_two_pow
        · exact h.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
        · rw [Nat.shiftLeft_eq,pow_add]
          exact Nat.mul_lt_mul_of_pos_right h (by positivity)
    by_cases h : j < p*2^d
    · simp [ih j h, not_le.mpr h]
    · have ge := not_lt.mp h
      rw [Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by omega) ge)),
          ih _ (by omega), Nat.dvd_sub_iff_left ge (dvd_mul_right _ _)]
      simp [ge]

lemma point (i a j : ℕ) (hj : j < 524288) :
    (mark a i).testBit j = true ↔
    ((2*i+3 ≤ 10000 ∧ small (2*i+3) = true) ∧ (2*i+3)*(2*i+3) ≤ 2*(a+524288)+1) ∧ 2*i+3 ∣ x (a+j) := by
  let p := 2*i+3
  let t := i+1+p-a%p
  let r := t%p
  have pp : 0 < p := by unfold p; omega
  have hr : r < p := Nat.mod_lt _ pp
  have hd : p ∣ x (a+r) := by
    have ht : p ∣ x (a+t) := by
      have ha := Nat.mod_lt a pp
      have hm := Nat.mod_le a p
      have hx : x (a+t) = 2*(a-a%p)+3*p := by unfold x t; have ep : p = 2*i+3 := rfl; omega
      rw [hx]
      exact dvd_add (dvd_mul_of_dvd_right (Nat.dvd_sub_mod a) _) (dvd_mul_left _ _)
    have hh : x (a+r) ≡ x (a+t) [MOD p] :=
      ((Nat.ModEq.refl 2).mul ((Nat.ModEq.refl a).add (Nat.mod_mod t p))).add_right 1
    exact Nat.dvd_of_mod_eq_zero (Eq.trans hh (Nat.mod_eq_zero_of_dvd ht))
  have cop : p.Coprime 2 := Nat.coprime_two_right.mpr ⟨i+1,by unfold p; omega⟩
  change (if decide (p ≤ 10000) && small p && decide (p*p ≤ 2*(a+524288)+1) then reps p (19-p.log2) <<< r else 0 : ℕ).testBit j = true ↔ ((p ≤ 10000 ∧ small p = true) ∧ p*p ≤ 2*(a+524288)+1) ∧ p ∣ x (a+j)
  split
  next ok =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    have hn : 524288 ≤ p*2^(19-p.log2) := by
      calc
        _ = 2^19 := by rfl
        _ ≤ 2^(p.log2+(19-p.log2)) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.log2_self_le pp.ne')
    rw [and_iff_right ok,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        bits _ _ _ pp (by omega)]
    constructor
    · rintro ⟨h,h'⟩
      rw [show x (a+j) = x (a+r) + 2*(j-r) by unfold x; omega]
      exact dvd_add hd (dvd_mul_of_dvd_right h' _)
    · intro h
      have ge : r ≤ j := by
        by_contra! he
        have sub := Nat.dvd_sub hd h
        rw [show x (a+r)-x (a+j) = 2*(r-j) by unfold x; omega] at sub
        have := Nat.le_of_dvd (by omega : 0 < r-j) (cop.dvd_of_dvd_mul_left sub)
        omega
      have sub := Nat.dvd_sub h hd
      rw [show x (a+j)-x (a+r) = 2*(j-r) by unfold x; omega] at sub
      exact ⟨ge,cop.dvd_of_dvd_mul_left sub⟩
  next bad =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at bad
    simp [bad]

lemma sweep (a d i j : ℕ) :
    (sieve a d i).testBit j = true ↔ ∃ k, i ≤ k ∧ k < i+2^d ∧ (mark a k).testBit j = true := by
  induction d generalizing i with
  | zero =>
    rw [sieve]
    constructor
    · exact fun h => ⟨i,le_rfl,by simp,h⟩
    · rintro ⟨k,h1,h2,h⟩
      have : k = i := by simp only [pow_zero] at h2; omega
      exact this ▸ h
  | succ d ih =>
    rw [sieve,Nat.testBit_or,Bool.or_eq_true,ih,ih,pow_succ]
    constructor
    · rintro (⟨k,hl,hr,h⟩|⟨k,hl,hr,h⟩) <;> exact ⟨k,by omega,by omega,h⟩
    · rintro ⟨k,hl,hr,h⟩
      by_cases e : k < i+2^d
      · exact Or.inl ⟨k,hl,e,h⟩
      · exact Or.inr ⟨k,by omega,by omega,h⟩

lemma pm_spec (a j : ℕ) (ha : 5001 ≤ a) (hj : j < 524288) (hx : x (a+j) < 100000000) :
    (pm a).testBit j = true ↔ (x (a+j)).Prime := by
  have aux (k : ℕ) : ((1 <<< k)-1 : ℕ).testBit j = decide (j < k) := by
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
  rw [pm,run,Nat.testBit_xor,aux,decide_eq_true hj,Bool.xor_true,Bool.not_eq_true',← Bool.not_eq_true,sweep]
  have gt : 10000 < x (a+j) := by unfold x; omega
  constructor
  · intro h
    by_contra hc
    let p := (x (a+j)).minFac
    have prime : p.Prime := Nat.minFac_prime (by omega)
    have ub : p ≤ 10000 := by
      have hb : p^2 ≤ x (a+j) := Nat.minFac_sq_le_self (by omega) hc
      nlinarith
    have dv : p ∣ x (a+j) := Nat.minFac_dvd _
    have odd : p%2 = 1 := prime.eq_two_or_odd.resolve_left (by
      intro he
      rw [he] at dv
      unfold x at dv
      omega)
    have pl := prime.two_le
    have smallp : small p = true := by
      simp only [small,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
      by_cases e : p ≤ 100
      · exact Or.inl e
      · exact Or.inr ((Nat.coprime_factorial_iff prime.ne_one).mpr (by rw [prime.minFac_eq]; omega)).gcd_eq_one
    apply h
    refine ⟨(p-3)/2,by omega,by norm_num; omega,(point _ _ _ hj).mpr ?_⟩
    rw [show 2*((p-3)/2)+3=p by omega]
    have hb : p^2 ≤ x (a+j) := Nat.minFac_sq_le_self (by omega) hc
    rw [pow_two] at hb
    exact ⟨⟨⟨ub,smallp⟩,hb.trans (by unfold x; omega)⟩,dv⟩
  · rintro prime ⟨i,_,_,h⟩
    obtain ⟨⟨⟨le,_⟩,_⟩,dv⟩ := (point i a j hj).mp h
    rcases (Nat.dvd_prime prime).mp dv with e|e <;> omega


-- Use three bit planes as a binary counter initialized to two. The fourth mask
-- records the positions at which at least six distinct shifts have hit.
abbrev C := ℕ × ℕ × ℕ × ℕ
def inc (v : C) (z : ℕ) : C :=
  let a := v.1
  let b := v.2.1
  let c := v.2.2.1
  let t := a &&& z
  let u := b &&& t
  (a ^^^ z, b ^^^ t, c ^^^ u, v.2.2.2 ||| (c &&& u))
def src (A : ℕ) := (1 <<< A) - 1
def scan (M : ℕ) : List ℕ → C → C
  | [], v => v
  | p::ps, v => scan M ps (inc v (M <<< ((p+1)/2)))
def good (a l : ℕ) (ps : List ℕ) :=
  let B := src 524288
  let v := scan (pm a) ps (0,B,0,0)
  ((v.2.2.2 >>> 2048) &&& src l) == src l


def digit (b : Bool) : ℕ := if b then 1 else 0
def value (a b c d : Bool) : ℕ := if d then 8 else digit a + 2 * digit b + 4 * digit c
def atPos (v : C) (i : ℕ) : ℕ :=
  value (v.1.testBit i) (v.2.1.testBit i) (v.2.2.1.testBit i) (v.2.2.2.testBit i)

theorem counter (v : C) (z i : ℕ) :
    atPos (inc v z) i ≤ atPos v i + digit (z.testBit i) := by
  have step : ∀ a b c d q : Bool,
      value (a ^^ q) (b ^^ (a && q)) (c ^^ (b && (a && q)))
        (d || (c && (b && (a && q)))) ≤ value a b c d + digit q := by decide +kernel
  simp only [inc, atPos, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  exact step _ _ _ _ _

def checkPrime (p : ℕ) : Bool :=
  if p ≤ 64 then decide p.Prime else Nat.gcd p (Nat.factorial 64) == 1

theorem checked {p : ℕ} (hp : p ≤ 4096) (h : checkPrime p = true) : p.Prime := by
  unfold checkPrime at h
  split at h
  · exact of_decide_eq_true h
  next hb =>
    by_contra hn
    have h1 : p ≠ 1 := by omega
    have hs : p.minFac ≤ 64 := by
      have hl := Nat.minFac_sq_le_self (by omega : 0 < p) hn
      nlinarith
    have hq := (Nat.minFac_prime h1).two_le
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (by omega : 0 < p.minFac) hs)
    rw [eq_of_beq h, Nat.dvd_one] at hd
    omega

def valid : List ℕ → ℕ → Bool
  | [], _ => true
  | p::xs, b => decide (b < p) && decide (p ≤ 4096) && checkPrime p && valid xs p

theorem spec {xs : List ℕ} {b p : ℕ} (v : valid xs b = true) (h : p ∈ xs) :
    b < p ∧ p ≤ 4096 ∧ p.Prime := by
  induction xs generalizing b with
  | nil => simp at h
  | cons a xs ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at v
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨v.1.1.1,v.1.1.2,checked v.1.1.2 v.1.2⟩
    obtain ⟨lt,le,pr⟩ := ih v.2 h
    exact ⟨v.1.1.1.trans lt,le,pr⟩

abbrev ok (n p : ℕ) : Prop := p < n - p ∧ p.Prime ∧ (n - p).Prime

theorem count (xs : List ℕ) (b : ℕ) (hb : 2 ≤ b) (v : valid xs b = true)
    (i M n : ℕ)
    (hits : ∀ p : ℕ, 2 < p → p ≤ 4096 → p.Prime →
      (M <<< ((p+1)/2)).testBit i = true → ok n p) (w : C) :
    atPos (scan M xs w) i ≤ atPos w i + (xs.toFinset.filter (ok n)).card := by
  induction xs generalizing b w with
  | nil => simp [scan]
  | cons p xs ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at v
    have hp := v.1.1.1
    have hnp : p ∉ xs.toFinset.filter (ok n) := by
      intro h
      have hm := List.mem_toFinset.mp (Finset.mem_filter.mp h).1
      exact (lt_irrefl p) (spec v.2 hm).1
    rw [scan,List.toFinset_cons,Finset.filter_insert]
    refine (ih p (by omega) v.2 _).trans ?_
    have hn := counter w (M <<< ((p+1)/2)) i
    have hd : digit ((M <<< ((p+1)/2)).testBit i) ≤ 1 := by unfold digit; split <;> decide
    split
    next h => rw [Finset.card_insert_of_notMem hnp]; omega
    next h =>
      have hq : (M <<< ((p+1)/2)).testBit i ≠ true := fun hm =>
        h (hits p (by omega) v.1.1.2 (checked v.1.1.2 v.1.2) hm)
      rw [digit,if_neg hq] at hn
      omega

def Done (s e : ℕ) := ∀ u : ℕ, s ≤ u → u < e →
    6 ≤ ((Finset.Icc 3 4096).filter (ok (2*u))).card

theorem merge {s e t : ℕ} (a : Done s e) (b : Done e t) : Done s t := by
  intro u hu hl
  by_cases h : u < e
  · exact a u hu h
  · exact b u (by omega) hl

theorem bit_src {i m : ℕ} (h : i < m) : (src m).testBit i = true := by
  rw [src,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true h]

theorem block (a l : ℕ) (ha : 5001 ≤ a) (hl : l + 2048 ≤ 524288)
    (hz : a + 2048 + l ≤ 50000000) (xs : List ℕ)
    (v : valid xs 2 = true) (h : good a l xs = true) :
    Done (a + 2048) (a + 2048 + l) := by
  intro u hu he
  let i := u - a
  have hi : 2048 ≤ i := by unfold i; omega
  have hi' : i < 524288 := by unfold i; omega
  let init : C := (0,src 524288,0,0)
  have hx : atPos init i = 2 := by
    simp [atPos, init, bit_src hi', value, digit]
  have hc : atPos (scan (pm a) xs init) i = 8 := by
    change ((scan (pm a) xs init).2.2.2 >>> 2048 &&& src l == src l) = true at h
    have hq := congrArg (fun n : ℕ => n.testBit (i-2048)) (eq_of_beq h)
    have hb := bit_src (show i-2048 < l by unfold i; omega)
    change (((scan (pm a) xs init).2.2.2 >>> 2048) &&& src l).testBit (i-2048) = (src l).testBit (i-2048) at hq
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hb, Bool.and_true,
        show 2048+(i-2048)=i by omega] at hq
    simp only [atPos, value, hq, if_true]
  have hh (p : ℕ) (lo : 2 < p) (up : p ≤ 4096) (pr : p.Prime)
      (hm : (pm a <<< ((p+1)/2)).testBit i = true) : ok (2*u) p := by
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hm
    have odd := pr.eq_two_or_odd.resolve_left (by omega)
    have heq : x (a + (i - (p+1)/2)) = 2*u-p := by unfold i x; omega
    have hp := (pm_spec a (i - (p+1)/2) ha (by omega) (by rw [heq]; omega)).mp hm.2
    exact ⟨by omega, pr, heq ▸ hp⟩
  have hsum := count xs 2 le_rfl v i (pm a) (2*u) hh init
  rw [hx,hc] at hsum
  have hs : xs.toFinset ⊆ Finset.Icc 3 4096 := by
    intro p hp
    obtain ⟨hlo,hup,_⟩ := spec v (List.mem_toFinset.mp hp)
    exact Finset.mem_Icc.mpr ⟨hlo,hup⟩
  exact le_trans (show 6 ≤ (xs.toFinset.filter (ok (2*u))).card by omega)
    (Finset.card_le_card (by
      intro p hp
      obtain ⟨hmem,ho⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hs hmem,ho⟩))




def ps : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem ps_valid : valid ps 2 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch0 : PLift (Done 50001 572241) := by
  constructor
  exact block 47953 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch1 : PLift (Done 572241 1094481) := by
  constructor
  exact block 570193 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch2 : PLift (Done 1094481 1616721) := by
  constructor
  exact block 1092433 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch3 : PLift (Done 1616721 2138961) := by
  constructor
  exact block 1614673 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch4 : PLift (Done 2138961 2661201) := by
  constructor
  exact block 2136913 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch5 : PLift (Done 2661201 3183441) := by
  constructor
  exact block 2659153 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch6 : PLift (Done 3183441 3705681) := by
  constructor
  exact block 3181393 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch7 : PLift (Done 3705681 4227921) := by
  constructor
  exact block 3703633 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch8 : PLift (Done 4227921 4750161) := by
  constructor
  exact block 4225873 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch9 : PLift (Done 4750161 5272401) := by
  constructor
  exact block 4748113 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch10 : PLift (Done 5272401 5794641) := by
  constructor
  exact block 5270353 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch11 : PLift (Done 5794641 6316881) := by
  constructor
  exact block 5792593 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch12 : PLift (Done 6316881 6839121) := by
  constructor
  exact block 6314833 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch13 : PLift (Done 6839121 7361361) := by
  constructor
  exact block 6837073 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch14 : PLift (Done 7361361 7883601) := by
  constructor
  exact block 7359313 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch15 : PLift (Done 7883601 8405841) := by
  constructor
  exact block 7881553 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch16 : PLift (Done 8405841 8928081) := by
  constructor
  exact block 8403793 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch17 : PLift (Done 8928081 9450321) := by
  constructor
  exact block 8926033 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch18 : PLift (Done 9450321 9972561) := by
  constructor
  exact block 9448273 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch19 : PLift (Done 9972561 10494801) := by
  constructor
  exact block 9970513 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch20 : PLift (Done 10494801 11017041) := by
  constructor
  exact block 10492753 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch21 : PLift (Done 11017041 11539281) := by
  constructor
  exact block 11014993 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch22 : PLift (Done 11539281 12061521) := by
  constructor
  exact block 11537233 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch23 : PLift (Done 12061521 12583761) := by
  constructor
  exact block 12059473 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch24 : PLift (Done 12583761 13106001) := by
  constructor
  exact block 12581713 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch25 : PLift (Done 13106001 13628241) := by
  constructor
  exact block 13103953 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch26 : PLift (Done 13628241 14150481) := by
  constructor
  exact block 13626193 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch27 : PLift (Done 14150481 14672721) := by
  constructor
  exact block 14148433 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch28 : PLift (Done 14672721 15194961) := by
  constructor
  exact block 14670673 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch29 : PLift (Done 15194961 15717201) := by
  constructor
  exact block 15192913 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch30 : PLift (Done 15717201 16239441) := by
  constructor
  exact block 15715153 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch31 : PLift (Done 16239441 16761681) := by
  constructor
  exact block 16237393 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch32 : PLift (Done 16761681 17283921) := by
  constructor
  exact block 16759633 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch33 : PLift (Done 17283921 17806161) := by
  constructor
  exact block 17281873 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch34 : PLift (Done 17806161 18328401) := by
  constructor
  exact block 17804113 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch35 : PLift (Done 18328401 18850641) := by
  constructor
  exact block 18326353 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch36 : PLift (Done 18850641 19372881) := by
  constructor
  exact block 18848593 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch37 : PLift (Done 19372881 19895121) := by
  constructor
  exact block 19370833 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch38 : PLift (Done 19895121 20417361) := by
  constructor
  exact block 19893073 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch39 : PLift (Done 20417361 20939601) := by
  constructor
  exact block 20415313 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch40 : PLift (Done 20939601 21461841) := by
  constructor
  exact block 20937553 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch41 : PLift (Done 21461841 21984081) := by
  constructor
  exact block 21459793 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch42 : PLift (Done 21984081 22506321) := by
  constructor
  exact block 21982033 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch43 : PLift (Done 22506321 23028561) := by
  constructor
  exact block 22504273 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch44 : PLift (Done 23028561 23550801) := by
  constructor
  exact block 23026513 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch45 : PLift (Done 23550801 24073041) := by
  constructor
  exact block 23548753 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch46 : PLift (Done 24073041 24595281) := by
  constructor
  exact block 24070993 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch47 : PLift (Done 24595281 25117521) := by
  constructor
  exact block 24593233 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch48 : PLift (Done 25117521 25639761) := by
  constructor
  exact block 25115473 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch49 : PLift (Done 25639761 26162001) := by
  constructor
  exact block 25637713 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch50 : PLift (Done 26162001 26684241) := by
  constructor
  exact block 26159953 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch51 : PLift (Done 26684241 27206481) := by
  constructor
  exact block 26682193 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch52 : PLift (Done 27206481 27728721) := by
  constructor
  exact block 27204433 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch53 : PLift (Done 27728721 28250961) := by
  constructor
  exact block 27726673 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch54 : PLift (Done 28250961 28773201) := by
  constructor
  exact block 28248913 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch55 : PLift (Done 28773201 29295441) := by
  constructor
  exact block 28771153 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch56 : PLift (Done 29295441 29817681) := by
  constructor
  exact block 29293393 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch57 : PLift (Done 29817681 30339921) := by
  constructor
  exact block 29815633 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch58 : PLift (Done 30339921 30862161) := by
  constructor
  exact block 30337873 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch59 : PLift (Done 30862161 31384401) := by
  constructor
  exact block 30860113 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch60 : PLift (Done 31384401 31906641) := by
  constructor
  exact block 31382353 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch61 : PLift (Done 31906641 32428881) := by
  constructor
  exact block 31904593 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch62 : PLift (Done 32428881 32951121) := by
  constructor
  exact block 32426833 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch63 : PLift (Done 32951121 33473361) := by
  constructor
  exact block 32949073 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch64 : PLift (Done 33473361 33995601) := by
  constructor
  exact block 33471313 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch65 : PLift (Done 33995601 34517841) := by
  constructor
  exact block 33993553 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch66 : PLift (Done 34517841 35040081) := by
  constructor
  exact block 34515793 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch67 : PLift (Done 35040081 35562321) := by
  constructor
  exact block 35038033 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch68 : PLift (Done 35562321 36084561) := by
  constructor
  exact block 35560273 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch69 : PLift (Done 36084561 36606801) := by
  constructor
  exact block 36082513 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch70 : PLift (Done 36606801 37129041) := by
  constructor
  exact block 36604753 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch71 : PLift (Done 37129041 37651281) := by
  constructor
  exact block 37126993 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch72 : PLift (Done 37651281 38173521) := by
  constructor
  exact block 37649233 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch73 : PLift (Done 38173521 38695761) := by
  constructor
  exact block 38171473 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch74 : PLift (Done 38695761 39218001) := by
  constructor
  exact block 38693713 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch75 : PLift (Done 39218001 39740241) := by
  constructor
  exact block 39215953 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch76 : PLift (Done 39740241 40262481) := by
  constructor
  exact block 39738193 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch77 : PLift (Done 40262481 40784721) := by
  constructor
  exact block 40260433 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch78 : PLift (Done 40784721 41306961) := by
  constructor
  exact block 40782673 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch79 : PLift (Done 41306961 41829201) := by
  constructor
  exact block 41304913 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch80 : PLift (Done 41829201 42351441) := by
  constructor
  exact block 41827153 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch81 : PLift (Done 42351441 42873681) := by
  constructor
  exact block 42349393 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch82 : PLift (Done 42873681 43395921) := by
  constructor
  exact block 42871633 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch83 : PLift (Done 43395921 43918161) := by
  constructor
  exact block 43393873 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch84 : PLift (Done 43918161 44440401) := by
  constructor
  exact block 43916113 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch85 : PLift (Done 44440401 44962641) := by
  constructor
  exact block 44438353 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch86 : PLift (Done 44962641 45484881) := by
  constructor
  exact block 44960593 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch87 : PLift (Done 45484881 46007121) := by
  constructor
  exact block 45482833 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch88 : PLift (Done 46007121 46529361) := by
  constructor
  exact block 46005073 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch89 : PLift (Done 46529361 47051601) := by
  constructor
  exact block 46527313 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch90 : PLift (Done 47051601 47573841) := by
  constructor
  exact block 47049553 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch91 : PLift (Done 47573841 48096081) := by
  constructor
  exact block 47571793 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch92 : PLift (Done 48096081 48618321) := by
  constructor
  exact block 48094033 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch93 : PLift (Done 48618321 49140561) := by
  constructor
  exact block 48616273 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch94 : PLift (Done 49140561 49662801) := by
  constructor
  exact block 49138513 522240 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def batch95 : PLift (Done 49662801 50000000) := by
  constructor
  exact block 49660753 337199 (by decide) (by decide) (by decide) ps ps_valid (by decide +kernel)
private theorem full : Done 50001 50000000 :=
  (merge (merge (merge (merge (merge (merge batch0.down (merge batch1.down batch2.down)) (merge batch3.down (merge batch4.down batch5.down))) (merge (merge batch6.down (merge batch7.down batch8.down)) (merge batch9.down (merge batch10.down batch11.down)))) (merge (merge (merge batch12.down (merge batch13.down batch14.down)) (merge batch15.down (merge batch16.down batch17.down))) (merge (merge batch18.down (merge batch19.down batch20.down)) (merge batch21.down (merge batch22.down batch23.down))))) (merge (merge (merge (merge batch24.down (merge batch25.down batch26.down)) (merge batch27.down (merge batch28.down batch29.down))) (merge (merge batch30.down (merge batch31.down batch32.down)) (merge batch33.down (merge batch34.down batch35.down)))) (merge (merge (merge batch36.down (merge batch37.down batch38.down)) (merge batch39.down (merge batch40.down batch41.down))) (merge (merge batch42.down (merge batch43.down batch44.down)) (merge batch45.down (merge batch46.down batch47.down)))))) (merge (merge (merge (merge (merge batch48.down (merge batch49.down batch50.down)) (merge batch51.down (merge batch52.down batch53.down))) (merge (merge batch54.down (merge batch55.down batch56.down)) (merge batch57.down (merge batch58.down batch59.down)))) (merge (merge (merge batch60.down (merge batch61.down batch62.down)) (merge batch63.down (merge batch64.down batch65.down))) (merge (merge batch66.down (merge batch67.down batch68.down)) (merge batch69.down (merge batch70.down batch71.down))))) (merge (merge (merge (merge batch72.down (merge batch73.down batch74.down)) (merge batch75.down (merge batch76.down batch77.down))) (merge (merge batch78.down (merge batch79.down batch80.down)) (merge batch81.down (merge batch82.down batch83.down)))) (merge (merge (merge batch84.down (merge batch85.down batch86.down)) (merge batch87.down (merge batch88.down batch89.down))) (merge (merge batch90.down (merge batch91.down batch92.down)) (merge batch93.down (merge batch94.down batch95.down)))))))
end BJ
theorem OMA.solution : OMA.R_oeis_a352305_R2_H1_R1.H2 := by
  intro n hl hu he
  obtain ⟨u, rfl⟩ := he
  rw [← two_mul]
  exact BJ.full u (by omega) (by omega)
