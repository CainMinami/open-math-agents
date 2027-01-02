import OMAReductions.R_oeis_a000720_R3_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Admissible sets in intervals of width at most 396

Combine the forbidden residues by the Chinese remainder theorem. For each
possible shift of an interval of odd numbers, count the survivors of the
sieve through 17 in parallel for all required lengths. If that test is
inconclusive, check the remaining possibilities modulo 19.
-/
namespace ShortInterval

def cost (t : ℕ) := if Nat.gcd (2*t+1) 510510 = 1 then 1 else 0

def digit (s k : ℕ) := (s >>> (9*k)) % 512

def ones : ℕ → ℕ
  | 0 => 0
  | m+1 => 1+512*ones m

lemma dig0 (s : ℕ) : digit s 0 = s % 512 := by simp [digit]

lemma digS (s k : ℕ) : digit s (k+1) = digit (s/512) k := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mul_add,
    Nat.mul_one, pow_add, Nat.div_div_eq_div_mul, Nat.mul_comm (2^(9*k))]
  rfl

lemma plus_ones (s m k : ℕ) (hk : k < m)
    (hs : ∀ i, i ≤ k → digit s i < 511) :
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
      have he : (s+ones (m+1))/512 = s/512 + ones m := by
        rw [ones, ← Nat.add_assoc, Nat.add_mul_div_left _ _ (by decide)]
        omega
      rw [digS, digS, he]
      apply ih _ _ (by omega)
      intro i hi
      rw [← digS]
      exact hs _ (by omega)

lemma digit_mod (s m k : ℕ) (hk : k < m) :
    digit (s % 512^m) k = digit s k := by
  induction k generalizing s m with
  | zero =>
    rw [dig0, dig0, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega : m ≠ 0))]
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [digS, digS, pow_succ', Nat.mod_mul_right_div_self]
      exact ih _ _ (by omega)

def push (s t : ℕ) := ((s + cost t * ones 198) * 512) % (512 ^ 199)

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

def Fits (s t n : ℕ) := ∀ k, k ≤ 198 → k ≤ n → digit s k = count t k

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

lemma good {s t k c r : ℕ} (h : Fits s t 198) (hr : r < 19)
    (hk : k ≤ 198) (ht : ok s t k c = true) : fine t r k ≤ c := by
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

def bias : ℕ := 0x2c80000002cc00005a0016a00002d800005b80000005c00000b9002e976000000000bc000017a00000000000002f800bf6000182000000000000030800000000186c40031400006331c00006400000c90000194000000000cb6600000cd003399e0068000000000001a2000000000006934c00d46a800000000359ae000036000006c801b4000036c00006e374000000001bcdf00001c0007080000000000000e20038dc80072b9800e70000000e800001d2007500000eb76001da00003b9de00003c0000078801e4f3003d000007abd800007b801f0f9003e9f6007e3f40000
def mask : ℕ := 0x4000000004000000800020000004000000800000000800000100004020000000000100000020000000000000004000100800020000000000000004000000000020100004000000804000000800000100000020000000000100800000100004020000800000000000020000000000000804000100800000000004020000004000000800020000004000000804000000000020100000020000800000000000000100004020000804000100000000100000020000800000100800020000004020000004000000800020100004000000804000000800020100004020000804000000

def quick (u : ℕ) := decide ((u+bias) &&& mask = 0)

/-- The marker at bit eight of each selected field detects excess.
All the counts are at most 198, so the bias cannot cause a carry. -/
lemma add_digit (s b k : ℕ) (h : ∀ i, i ≤ k → digit s i + digit b i < 512) :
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

lemma bias_le (k : ℕ) (hk : k ≤ 198) : digit bias k ≤ 253 := by
  have h : (List.range 199).all (fun i => decide (digit bias i ≤ 253)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr (by omega)))

lemma fast {s t r k c : ℕ} (h : Fits s t 198) (hq : quick s = true)
    (hk : k ≤ 198) (hm : mask.testBit (9*k+8) = true)
    (hb : digit bias k + c = 255) : fine t r k ≤ c := by
  have hd : digit (s+bias) k = digit s k + digit bias k := by
    apply add_digit
    intro i hi
    rw [h i (by omega) (by omega)]
    have := count_le t i
    have := bias_le i (by omega)
    omega
  rw [quick, decide_eq_true_eq] at hq
  have he := congrArg (fun x : ℕ => x.testBit (9*k+8)) hq
  simp only [Nat.testBit_and, hm, Bool.and_true, Nat.zero_testBit] at he
  rw [Nat.testBit_eq_decide_div_mod_eq, pow_add, ← Nat.div_div_eq_div_mul] at he
  have he' : digit (s+bias) k ≤ 255 := by
    rw [digit, Nat.shiftRight_eq_div_pow]
    have := of_decide_eq_false he
    omega
  rw [h _ hk hk] at hd
  have := fine_le t r k
  omega

def windows : List (ℕ × ℕ) :=
  [(2,2), (3,3), (5,4), (6,5), (8,6), (9,7), (11,8), 
   (14,9), (15,10), (18,11), (20,12), (21,13), (23,14), (26,15), 
   (29,16), (30,17), (33,18), (35,19), (36,20), (39,21), (41,22), 
   (44,23), (48,24), (50,25), (51,26), (53,27), (54,28), (56,29), 
   (63,30), (65,31), (68,32), (69,33), (74,34), (75,35), (78,36), 
   (81,37), (83,38), (86,39), (89,40), (90,41), (95,42), (96,43), 
   (98,44), (99,45), (105,46), (111,47), (113,48), (114,49), (116,50), 
   (119,51), (120,52), (125,53), (128,54), (131,55), (134,56), (135,57), 
   (138,58), (140,59), (141,60), (146,61), (153,62), (155,63), (156,64), 
   (158,65), (165,66), (168,67), (173,68), (174,69), (176,70), (179,71), 
   (183,72), (186,73), (189,74), (191,75), (194,76), (198,77)]

lemma config (p : ℕ × ℕ) (hp : p ∈ windows) :
    p.1 ≤ 198 ∧ mask.testBit (9*p.1+8) = true ∧ digit bias p.1 + p.2 = 255 := by
  have h : windows.all (fun z => decide (z.1 ≤ 198 ∧ mask.testBit (9*z.1+8) = true ∧
      digit bias z.1 + z.2 = 255)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

def scan (a : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, s =>
    forceValue (push s (a+n)) fun u =>
      (quick u || windows.all (fun z => ok u (a+n) z.1 z.2)) && scan a n u

def check (a n : ℕ) := scan a n (seed (a+n) 198)

def Span (a b : ℕ) := ∀ t, a ≤ t → t < b → ∀ r, r < 19 →
    ∀ p ∈ windows, fine t r p.1 ≤ p.2

lemma join {a b c : ℕ} (ab : Span a b) (bc : Span b c) : Span a c := by
  intro t ha hc
  rcases Nat.lt_or_ge t b with h|h
  · exact ab t ha h
  · exact bc t h hc

lemma scan_ok (a n s : ℕ) (hs : Fits s (a+n) 198) (okscan : scan a n s = true) :
    Span a (a+n) := by
  induction n generalizing s with
  | zero => intro t h₁ h₂; omega
  | succ n ih =>
    have hu : Fits (push s (a+n)) (a+n) 198 := by
      intro k hk hn
      exact extend s (a+n) 198 hs k hk (by omega)
    simp only [scan, forceValue_eq, Bool.and_eq_true, Bool.or_eq_true] at okscan
    intro t hl hh
    rcases Nat.lt_or_ge t (a+n) with ht|ht
    · exact ih _ hu okscan.2 t hl ht
    · rw [show t = a+n by omega]
      intro r hr p hp
      obtain ⟨hk, hm, hb⟩ := config p hp
      rcases okscan.1 with hfast | hslow
      · exact fast hu hfast hk hm hb
      · exact good hu hr hk (List.all_eq_true.mp hslow p hp)

lemma checked (a n : ℕ) (h : check a n = true) : Span a (a+n) :=
  scan_ok _ _ _ (seed_ok _ _) h

set_option maxRecDepth 5000 in
private def block0 : PLift (Span 0 2300) :=
  ⟨checked 0 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block2300 : PLift (Span 2300 4600) :=
  ⟨checked 2300 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block4600 : PLift (Span 4600 6900) :=
  ⟨checked 4600 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block6900 : PLift (Span 6900 9200) :=
  ⟨checked 6900 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block9200 : PLift (Span 9200 11500) :=
  ⟨checked 9200 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block11500 : PLift (Span 11500 13800) :=
  ⟨checked 11500 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block13800 : PLift (Span 13800 16100) :=
  ⟨checked 13800 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block16100 : PLift (Span 16100 18400) :=
  ⟨checked 16100 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block18400 : PLift (Span 18400 20700) :=
  ⟨checked 18400 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block20700 : PLift (Span 20700 23000) :=
  ⟨checked 20700 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block23000 : PLift (Span 23000 25300) :=
  ⟨checked 23000 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block25300 : PLift (Span 25300 27600) :=
  ⟨checked 25300 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block27600 : PLift (Span 27600 29900) :=
  ⟨checked 27600 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block29900 : PLift (Span 29900 32200) :=
  ⟨checked 29900 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block32200 : PLift (Span 32200 34500) :=
  ⟨checked 32200 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block34500 : PLift (Span 34500 36800) :=
  ⟨checked 34500 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block36800 : PLift (Span 36800 39100) :=
  ⟨checked 36800 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block39100 : PLift (Span 39100 41400) :=
  ⟨checked 39100 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block41400 : PLift (Span 41400 43700) :=
  ⟨checked 41400 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block43700 : PLift (Span 43700 46000) :=
  ⟨checked 43700 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block46000 : PLift (Span 46000 48300) :=
  ⟨checked 46000 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block48300 : PLift (Span 48300 50600) :=
  ⟨checked 48300 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block50600 : PLift (Span 50600 52900) :=
  ⟨checked 50600 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block52900 : PLift (Span 52900 55200) :=
  ⟨checked 52900 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block55200 : PLift (Span 55200 57500) :=
  ⟨checked 55200 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block57500 : PLift (Span 57500 59800) :=
  ⟨checked 57500 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block59800 : PLift (Span 59800 62100) :=
  ⟨checked 59800 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block62100 : PLift (Span 62100 64400) :=
  ⟨checked 62100 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block64400 : PLift (Span 64400 66700) :=
  ⟨checked 64400 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block66700 : PLift (Span 66700 69000) :=
  ⟨checked 66700 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block69000 : PLift (Span 69000 71300) :=
  ⟨checked 69000 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block71300 : PLift (Span 71300 73600) :=
  ⟨checked 71300 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block73600 : PLift (Span 73600 75900) :=
  ⟨checked 73600 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block75900 : PLift (Span 75900 78200) :=
  ⟨checked 75900 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block78200 : PLift (Span 78200 80500) :=
  ⟨checked 78200 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block80500 : PLift (Span 80500 82800) :=
  ⟨checked 80500 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block82800 : PLift (Span 82800 85100) :=
  ⟨checked 82800 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block85100 : PLift (Span 85100 87400) :=
  ⟨checked 85100 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block87400 : PLift (Span 87400 89700) :=
  ⟨checked 87400 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block89700 : PLift (Span 89700 92000) :=
  ⟨checked 89700 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block92000 : PLift (Span 92000 94300) :=
  ⟨checked 92000 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block94300 : PLift (Span 94300 96600) :=
  ⟨checked 94300 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block96600 : PLift (Span 96600 98900) :=
  ⟨checked 96600 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block98900 : PLift (Span 98900 101200) :=
  ⟨checked 98900 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block101200 : PLift (Span 101200 103500) :=
  ⟨checked 101200 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block103500 : PLift (Span 103500 105800) :=
  ⟨checked 103500 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block105800 : PLift (Span 105800 108100) :=
  ⟨checked 105800 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block108100 : PLift (Span 108100 110400) :=
  ⟨checked 108100 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block110400 : PLift (Span 110400 112700) :=
  ⟨checked 110400 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block112700 : PLift (Span 112700 115000) :=
  ⟨checked 112700 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block115000 : PLift (Span 115000 117300) :=
  ⟨checked 115000 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block117300 : PLift (Span 117300 119600) :=
  ⟨checked 117300 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block119600 : PLift (Span 119600 121900) :=
  ⟨checked 119600 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block121900 : PLift (Span 121900 124200) :=
  ⟨checked 121900 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block124200 : PLift (Span 124200 126500) :=
  ⟨checked 124200 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block126500 : PLift (Span 126500 128800) :=
  ⟨checked 126500 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block128800 : PLift (Span 128800 131100) :=
  ⟨checked 128800 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block131100 : PLift (Span 131100 133400) :=
  ⟨checked 131100 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block133400 : PLift (Span 133400 135700) :=
  ⟨checked 133400 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block135700 : PLift (Span 135700 138000) :=
  ⟨checked 135700 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block138000 : PLift (Span 138000 140300) :=
  ⟨checked 138000 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block140300 : PLift (Span 140300 142600) :=
  ⟨checked 140300 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block142600 : PLift (Span 142600 144900) :=
  ⟨checked 142600 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block144900 : PLift (Span 144900 147200) :=
  ⟨checked 144900 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block147200 : PLift (Span 147200 149500) :=
  ⟨checked 147200 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block149500 : PLift (Span 149500 151800) :=
  ⟨checked 149500 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block151800 : PLift (Span 151800 154100) :=
  ⟨checked 151800 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block154100 : PLift (Span 154100 156400) :=
  ⟨checked 154100 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block156400 : PLift (Span 156400 158700) :=
  ⟨checked 156400 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block158700 : PLift (Span 158700 161000) :=
  ⟨checked 158700 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block161000 : PLift (Span 161000 163300) :=
  ⟨checked 161000 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block163300 : PLift (Span 163300 165600) :=
  ⟨checked 163300 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block165600 : PLift (Span 165600 167900) :=
  ⟨checked 165600 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block167900 : PLift (Span 167900 170200) :=
  ⟨checked 167900 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block170200 : PLift (Span 170200 172500) :=
  ⟨checked 170200 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block172500 : PLift (Span 172500 174800) :=
  ⟨checked 172500 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block174800 : PLift (Span 174800 177100) :=
  ⟨checked 174800 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block177100 : PLift (Span 177100 179400) :=
  ⟨checked 177100 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block179400 : PLift (Span 179400 181700) :=
  ⟨checked 179400 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block181700 : PLift (Span 181700 184000) :=
  ⟨checked 181700 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block184000 : PLift (Span 184000 186300) :=
  ⟨checked 184000 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block186300 : PLift (Span 186300 188600) :=
  ⟨checked 186300 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block188600 : PLift (Span 188600 190900) :=
  ⟨checked 188600 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block190900 : PLift (Span 190900 193200) :=
  ⟨checked 190900 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block193200 : PLift (Span 193200 195500) :=
  ⟨checked 193200 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block195500 : PLift (Span 195500 197800) :=
  ⟨checked 195500 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block197800 : PLift (Span 197800 200100) :=
  ⟨checked 197800 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block200100 : PLift (Span 200100 202400) :=
  ⟨checked 200100 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block202400 : PLift (Span 202400 204700) :=
  ⟨checked 202400 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block204700 : PLift (Span 204700 207000) :=
  ⟨checked 204700 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block207000 : PLift (Span 207000 209300) :=
  ⟨checked 207000 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block209300 : PLift (Span 209300 211600) :=
  ⟨checked 209300 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block211600 : PLift (Span 211600 213900) :=
  ⟨checked 211600 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block213900 : PLift (Span 213900 216200) :=
  ⟨checked 213900 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block216200 : PLift (Span 216200 218500) :=
  ⟨checked 216200 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block218500 : PLift (Span 218500 220800) :=
  ⟨checked 218500 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block220800 : PLift (Span 220800 223100) :=
  ⟨checked 220800 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block223100 : PLift (Span 223100 225400) :=
  ⟨checked 223100 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block225400 : PLift (Span 225400 227700) :=
  ⟨checked 225400 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block227700 : PLift (Span 227700 230000) :=
  ⟨checked 227700 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block230000 : PLift (Span 230000 232300) :=
  ⟨checked 230000 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block232300 : PLift (Span 232300 234600) :=
  ⟨checked 232300 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block234600 : PLift (Span 234600 236900) :=
  ⟨checked 234600 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block236900 : PLift (Span 236900 239200) :=
  ⟨checked 236900 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block239200 : PLift (Span 239200 241500) :=
  ⟨checked 239200 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block241500 : PLift (Span 241500 243800) :=
  ⟨checked 241500 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block243800 : PLift (Span 243800 246100) :=
  ⟨checked 243800 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block246100 : PLift (Span 246100 248400) :=
  ⟨checked 246100 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block248400 : PLift (Span 248400 250700) :=
  ⟨checked 248400 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block250700 : PLift (Span 250700 253000) :=
  ⟨checked 250700 2300 (by decide +kernel)⟩

set_option maxRecDepth 5000 in
private def block253000 : PLift (Span 253000 255255) :=
  ⟨checked 253000 2255 (by decide +kernel)⟩

lemma coverage : Span 0 255255 :=
  (join (join (join (join (join (join block0.down (join block2300.down block4600.down))
    (join block6900.down (join block9200.down block11500.down)))
    (join (join block13800.down (join block16100.down block18400.down))
    (join (join block20700.down block23000.down)
    (join block25300.down block27600.down))))
    (join (join (join block29900.down (join block32200.down block34500.down))
    (join (join block36800.down block39100.down)
    (join block41400.down block43700.down)))
    (join (join block46000.down (join block48300.down block50600.down))
    (join (join block52900.down block55200.down)
    (join block57500.down block59800.down)))))
    (join (join (join (join block62100.down (join block64400.down block66700.down))
    (join (join block69000.down block71300.down)
    (join block73600.down block75900.down)))
    (join (join block78200.down (join block80500.down block82800.down))
    (join (join block85100.down block87400.down)
    (join block89700.down block92000.down))))
    (join (join (join block94300.down (join block96600.down block98900.down))
    (join (join block101200.down block103500.down)
    (join block105800.down block108100.down)))
    (join (join block110400.down (join block112700.down block115000.down))
    (join (join block117300.down block119600.down)
    (join block121900.down block124200.down))))))
    (join (join (join (join (join block126500.down (join block128800.down block131100.down))
    (join (join block133400.down block135700.down)
    (join block138000.down block140300.down)))
    (join (join block142600.down (join block144900.down block147200.down))
    (join (join block149500.down block151800.down)
    (join block154100.down block156400.down))))
    (join (join (join block158700.down (join block161000.down block163300.down))
    (join (join block165600.down block167900.down)
    (join block170200.down block172500.down)))
    (join (join block174800.down (join block177100.down block179400.down))
    (join (join block181700.down block184000.down)
    (join block186300.down block188600.down)))))
    (join (join (join (join block190900.down (join block193200.down block195500.down))
    (join (join block197800.down block200100.down)
    (join block202400.down block204700.down)))
    (join (join block207000.down (join block209300.down block211600.down))
    (join (join block213900.down block216200.down)
    (join block218500.down block220800.down))))
    (join (join (join block223100.down (join block225400.down block227700.down))
    (join (join block230000.down block232300.down)
    (join block234600.down block236900.down)))
    (join (join block239200.down (join block241500.down block243800.down))
    (join (join block246100.down block248400.down)
    (join block250700.down block253000.down)))))))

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

def low (w : ℕ) := if w ≤ 44 then Nat.primeCounting w else lowerCount (w-44)

lemma low_le (w : ℕ) (hw : w ≤ 396) : low w ≤ Nat.primeCounting w := by
  unfold low
  split
  · exact le_rfl
  · have h := lower (w-44) (by omega)
    rw [show 44+(w-44) = w by omega] at h
    exact h

set_option maxRecDepth 5000 in
lemma select (w : ℕ) (hl : 2 < w) (hw : w ≤ 396) :
    ∃ p ∈ windows, w ≤ 2*p.1 ∧ p.2 ≤ Nat.primeCounting w := by
  have h : (List.range 397).all (fun n => decide (n ≤ 2) ||
      windows.any (fun z => decide (n ≤ 2*z.1 ∧ z.2 ≤ low n))) = true := by decide +kernel
  have h' := List.all_eq_true.mp h w (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h'
  rcases h' with h'|⟨p,hp,hc⟩
  · omega
  rw [decide_eq_true_eq] at hc
  exact ⟨p, hp, hc.1, hc.2.trans (low_le w hw)⟩

def factors : List ℕ := [2,3,5,7,11,13,17,19]

lemma translate {w : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.range w)
    (hadm : ∀ q : ℕ, q.Prime → q ≤ w → ∃ r < q, ∀ j ∈ T, (r+j)%q ≠ 0) :
    ∃ b : ℕ, ∀ j ∈ T, Nat.gcd (b+j) 510510 = 1 ∧ (b+j)%19 ≠ 0 := by
  have hh : ∀ q : ℕ, ∃ r : ℕ, q ∈ factors → ∀ j ∈ T, (r+j)%q ≠ 0 := by
    intro q
    by_cases hq : q ∈ factors
    · have hp : q.Prime := by
        have h : factors.all (fun p => decide p.Prime) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp h q hq)
      by_cases hw : q ≤ w
      · obtain ⟨r, _, hr⟩ := hadm q hp hw
        exact ⟨r, fun _ => hr⟩
      · refine ⟨1, fun _ j hj => ?_⟩
        have := Finset.mem_range.mp (hT hj)
        rw [Nat.mod_eq_of_lt (by omega : 1+j < q)]
        omega
    · exact ⟨0, fun h => (hq h).elim⟩
  choose r hr using hh
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfList r (fun p => p) factors (by decide +kernel)
  refine ⟨b, fun j hj => ?_⟩
  have ha (q : ℕ) (hq : q ∈ factors) : (b+j)%q ≠ 0 := by
    have e : (b+j)%q = (r q+j)%q := (hb q hq).add_right j
    rw [e]
    exact hr q hq j hj
  have hc (q : ℕ) (hq : q ∈ factors) (hp : q.Prime) : (b+j).Coprime q := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact fun h => ha q hq (Nat.mod_eq_zero_of_dvd h)
  refine ⟨?_, ha 19 (by decide)⟩
  change Nat.Coprime (b+j) (2*3*5*7*11*13*17)
  simp only [Nat.coprime_mul_iff_right]
  exact ⟨⟨⟨⟨⟨⟨hc 2 (by decide) (by decide), hc 3 (by decide) (by decide)⟩,
    hc 5 (by decide) (by decide)⟩, hc 7 (by decide) (by decide)⟩,
    hc 11 (by decide) (by decide)⟩, hc 13 (by decide) (by decide)⟩,
    hc 17 (by decide) (by decide)⟩

lemma fine_card (t r k : ℕ) :
    ((Finset.range k).filter (fun i =>
      (2*(r+i)+1)%19 ≠ 0 ∧ Nat.gcd (2*(t+i)+1) 510510 = 1)).card = fine t r k := by
  rw [Finset.card_filter]
  induction k generalizing t r with
  | zero => simp [fine]
  | succ k ih =>
    rw [Finset.sum_range_succ', fine, ← ih (t+1) (r+1), Nat.add_comm]
    congr 1
    · simp only [Nat.add_zero, cost]
      split_ifs <;> simp_all
    · apply Finset.sum_congr rfl
      intro i _
      rw [show t + (i+1) = t+1+i by omega, show r + (i+1) = r+1+i by omega]

theorem admissible (w : ℕ) (hl : 2 < w) (hw : w ≤ 396) (T : Finset ℕ)
    (hT : T ⊆ Finset.range w) (h0 : 0 ∈ T)
    (hadm : ∀ q : ℕ, q.Prime → q ≤ w → ∃ r < q, ∀ j ∈ T, (r+j)%q ≠ 0) :
    T.card ≤ Nat.primeCounting w := by
  obtain ⟨b,hb⟩ := translate hT hadm
  have odd (j : ℕ) (hj : j ∈ T) : (b+j)%2 = 1 := by
    by_contra hc
    have hd := Nat.dvd_gcd (show 2 ∣ b+j by omega) (show 2 ∣ 510510 by decide)
    rw [(hb j hj).1] at hd
    omega
  have hb0 := odd 0 h0
  have ev (j : ℕ) (hj : j ∈ T) : j % 2 = 0 := by
    have := odd j hj
    rw [Nat.add_mod] at this
    rw [Nat.add_zero] at hb0
    omega
  let t := b/2 % 255255
  let r := b/2 % 19
  obtain ⟨p, hp, hk, hc⟩ := select w hl hw
  have htop := coverage t (by omega) (by unfold t; omega) r (by unfold r; omega) p hp
  apply le_trans _ (htop.trans hc)
  rw [← fine_card]
  apply Finset.card_le_card_of_injOn (fun j => j/2)
  · intro j hj
    have hj' := Finset.mem_range.mp (hT hj)
    have hjo := ev j hj
    change j/2 ∈ (Finset.range p.1).filter _
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
    · have := (hb j hj).2
      unfold r
      omega
    · refine Eq.trans ?_ (hb j hj).1
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm (b+j),
        Nat.gcd_rec 510510 (b+j)]
      congr 1
      unfold t
      omega
  · intro i hi j hj he
    change i/2 = j/2 at he
    have := ev i hi
    have := ev j hj
    omega

end ShortInterval

theorem OMA.solution : OMA.R_oeis_a000720_R3_H1_R1_H1_R1_H1_R1.H1 := by
  intro w hl hw _ _ _ T hT h0 _ hadm _
  exact ShortInterval.admissible w hl hw T hT h0 hadm

