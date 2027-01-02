import OMAReductions.R_oeis_a227156_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Finset OMA.S_oeis_a227156

/-! Admissible tuples of size at most 59, using the bit sieve and witnesses of worker j. -/

namespace OMA.P_A227156_tuple1

/-- One bit per position. Spacing by ten permits constant-time counting
by taking the remainder modulo 1023 for intervals below that size. -/
def cells : ℕ → ℕ
  | 0 => 0
  | d+1 => 2^(10*d) ||| cells d

def avoid (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => if d%p = 0 then avoid p d else 2^(10*d) ||| avoid p d

def row (d p : ℕ) : List ℕ :=
  ((List.range (p-1)).map fun a => avoid p (d+p) >>> (10*(a+1)))

def prune (k : ℕ) (bits : ℕ) : List (List ℕ) → ℕ → Bool
  | [], x => decide ((x &&& bits) % 1023 < k)
  | ms :: rest, x =>
    if (x &&& bits) % 1023 < k then true
    else if rest.isEmpty then ms.all (fun m => decide (((x &&& m) &&& bits) % 1023 < k))
    else if ms.any (fun m => x &&& m == x) then prune k bits rest x
    else ms.all (fun m => prune k bits rest (x &&& m))

def cert (k d : ℕ) (ps : List ℕ) : Bool :=
  prune k (cells d) (ps.map (row d)) (cells d)

theorem cells_lt (d : ℕ) : cells d < 2^(10*d) := by
  induction d with
  | zero => decide
  | succ d ih =>
    have lt : (2:ℕ)^(10*d) < 2^(10*(d+1)) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    exact Nat.or_lt_two_pow lt (ih.trans lt)

theorem cells_mem {d i : ℕ} (hi : i < d) : (cells d).testBit (10*i) = true := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [cells,Nat.testBit_or]
    by_cases e : i = d
    · simp [e]
    · simp [ih (by omega)]

theorem avoid_mem {p d i : ℕ} (hi : i < d) (hn : i%p ≠ 0) :
    (avoid p d).testBit (10*i) = true := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [avoid]
    split
    · exact ih (by by_cases h : i = d; · subst i; contradiction
                   omega)
    · rw [Nat.testBit_or]
      by_cases e : i = d
      · simp [e]
      · simp [ih (by omega)]

def live (d x : ℕ) : Finset ℕ :=
  (range d).filter (fun i => x.testBit (10*i))

theorem count_eq (d x : ℕ) (hd : d < 1023) :
    (x &&& cells d) % 1023 = (live d x).card := by
  have aux (n : ℕ) : x &&& cells n ≡ (live n x).card [MOD 1023] := by
    induction n with
    | zero => simp [cells,live,Nat.ModEq]
    | succ n ih =>
      have lt : x &&& cells n < 2^(10*n) :=
        Nat.lt_of_le_of_lt Nat.and_le_right (cells_lt n)
      rw [cells,Nat.and_or_distrib_left,Nat.and_two_pow,mul_comm,← Nat.two_pow_add_eq_or_of_lt lt]
      have he : (live (n+1) x).card = (x.testBit (10*n)).toNat + (live n x).card := by
        simp only [live,card_filter,sum_range_succ]
        rw [add_comm]
        cases x.testBit (10*n) <;> simp
      rw [he]
      apply Nat.ModEq.add _ ih
      rw [pow_mul]
      have h : (2:ℕ)^10 ≡ 1 [MOD 1023] := by decide
      simpa using (h.pow n).mul_right (x.testBit (10*n)).toNat
  have e : (live d x).card % 1023 = (live d x).card := Nat.mod_eq_of_lt (by
    have h : (live d x).card ≤ d := by simpa [live] using card_filter_le (range d) (fun i => x.testBit (10*i))
    omega)
  exact Eq.trans (aux d) e

theorem sieve_sound {k d : ℕ} (hd : d < 1023)
    (H : Finset ℤ) (hc : H.card = k) (ha : Admissible H)
    (u : ℤ) (hu : u ∈ H) (hm : ∀ z ∈ H, u ≤ z) (hs : ∀ z ∈ H, z-u < d)
    (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) (hcert : cert k d ps = true) : False := by
  let f : ℤ → ℕ := fun z => (z-u).toNat
  have hf (z : ℤ) (hz : z ∈ H) : (f z : ℤ) = z-u := Int.toNat_of_nonneg (by linarith [hm z hz])
  have hlt (z : ℤ) (hz : z ∈ H) : f z < d := by
    have := hf z hz
    have := hs z hz
    omega
  have aux (qs : List ℕ) (hqs : ∀ p ∈ qs, Nat.Prime p) (x : ℕ)
      (hx : ∀ z ∈ H, x.testBit (10*f z) = true)
      (h : prune k (cells d) (qs.map (row d)) x = true) : False := by
    have hcard' (x : ℕ) (hx : ∀ z ∈ H, x.testBit (10*f z) = true) : k ≤ (x &&& cells d) % 1023 := by
      rw [count_eq _ _ hd,← hc]
      apply card_le_card_of_injOn f
      · exact fun z hz => mem_filter.mpr ⟨mem_range.mpr (hlt z hz),hx z hz⟩
      · intro z hz w hw e
        have h1 := hf z hz
        have h2 := hf w hw
        omega
    induction qs generalizing x with
    | nil => simp [prune,not_lt.mpr (hcard' x hx)] at h
    | cons p qs ih =>
      rw [List.map_cons,prune,if_neg (not_lt.mpr (hcard' x hx))] at h
      have hpr := hqs p (by simp)
      have hrest : ∀ p ∈ qs, Nat.Prime p := fun q hq => hqs q (by simp [hq])
      by_cases unchanged : (row d p).any (fun m => x &&& m == x) = true
      · by_cases last : (qs.map (row d)).isEmpty = true
        · rw [if_pos last] at h
          obtain ⟨m,hm,he⟩ := List.any_eq_true.mp unchanged
          have hlt' := of_decide_eq_true (List.all_eq_true.mp h m hm)
          rw [beq_iff_eq.mp he] at hlt'
          exact (not_lt.mpr (hcard' x hx)) hlt'
        · rw [if_neg last,if_pos unchanged] at h
          exact ih hrest x hx h
      · obtain ⟨r,hr⟩ := ha p hpr
        let a := ((u-r) % p).toNat
        have pp : (0:ℤ) < p := by exact_mod_cast hpr.pos
        have ha' : (a:ℤ) = (u-r) % p := Int.toNat_of_nonneg (Int.emod_nonneg _ pp.ne')
        have al : a < p := by have := Int.emod_lt_of_pos (u-r) pp; omega
        have ap : 0 < a := by
          have hh := hr u hu
          rw [Int.dvd_iff_emod_eq_zero] at hh
          omega
        let m := avoid p (d+p) >>> (10*a)
        have mem : m ∈ row d p := by
          refine List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),?_⟩
          rw [Nat.sub_add_cancel ap]
        have survive (z : ℤ) (hz : z ∈ H) : (x &&& m).testBit (10*f z) = true := by
          rw [Nat.testBit_and,hx z hz,Bool.true_and]
          unfold m
          rw [Nat.testBit_shiftRight,← mul_add]
          apply avoid_mem (by have := hlt z hz; omega)
          intro bad
          have eq : ((a:ℤ) + f z) % p = 0 := by exact_mod_cast bad
          rw [ha',Int.emod_add_emod, hf z hz] at eq
          apply hr z hz
          rw [Int.dvd_iff_emod_eq_zero,show z-r = u-r+(z-u) by ring]
          exact eq
        split at h
        · exact (not_lt.mpr (hcard' _ survive)) (of_decide_eq_true (List.all_eq_true.mp h m mem))
        · exact ih hrest _ survive (List.all_eq_true.mp h m mem)
  exact aux ps hp _ (fun z hz => cells_mem (hlt z hz)) hcert

def witness (k d : ℕ) (X B : List ℕ) : Bool :=
  decide (X.length = k) && (decide X.Nodup && (decide (∀ z ∈ X, z ≤ d) &&
    (List.range (k+1)).all (fun p => if Nat.Prime p then
      X.all (fun z => decide (z%p ≠ B[p]?.getD 0 % p)) else true)))

theorem realize {k d : ℕ} (X B : List ℕ) (w : witness k d X B = true) :
    ∃ H : Finset ℤ, H.card = k ∧ Admissible H ∧ ∀ x ∈ H, ∀ y ∈ H, x-y ≤ d := by
  unfold witness at w
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at w
  obtain ⟨hc,hn,hb,hr⟩ := w
  let S := X.toFinset
  have cs : S.card = k := (List.toFinset_card_of_nodup hn).trans hc
  refine ⟨S.image (fun z : ℕ => (z:ℤ)),?_,?_,?_⟩
  · exact (card_image_iff.mpr (by intro a _ b _ e; exact Int.ofNat_injective e)).trans cs
  · intro p hp
    have miss : ∃ r : ℕ, ∀ z ∈ X, z % p ≠ r % p := by
      by_cases h : p ≤ k
      · have hn' := hr p (List.mem_range.mpr (by omega))
        simp only [if_pos hp,List.all_eq_true,decide_eq_true_eq] at hn'
        exact ⟨_,hn'⟩
      · have l : (S.image (fun z => z % p)).card < (range p).card := by
          rw [card_range]
          exact lt_of_le_of_lt card_image_le (by omega)
        obtain ⟨r,hrp,hm⟩ := exists_mem_notMem_of_card_lt_card l
        refine ⟨r,?_⟩
        intro z hz e
        rw [Nat.mod_eq_of_lt (mem_range.mp hrp)] at e
        exact hm (mem_image.mpr ⟨z,List.mem_toFinset.mpr hz,e⟩)
    obtain ⟨r,h⟩ := miss
    refine ⟨r,?_⟩
    intro z hz he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact h i (List.mem_toFinset.mp hi) (Nat.modEq_of_dvd he).symm
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have := hb i (List.mem_toFinset.mp hi)
    omega

theorem optimal {k d : ℕ} (hk : 0 < k) (hd : d < 1023)
    (w : ∃ H : Finset ℤ, H.card = k ∧ Admissible H ∧ ∀ x ∈ H, ∀ y ∈ H, x-y ≤ d)
    (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) (hcert : cert k d ps = true) : s k = d := by
  have hle : s k ≤ d := Nat.sInf_le w
  apply le_antisymm hle
  by_contra! lt
  obtain ⟨H,hc,ha,hb⟩ := Nat.sInf_mem
    (show {t : ℕ | ∃ H : Finset ℤ, H.card = k ∧ Admissible H ∧
      ∀ x ∈ H, ∀ y ∈ H, x-y ≤ t}.Nonempty from ⟨d,w⟩)
  have Hne := card_pos.mp (by omega : 0 < H.card)
  refine sieve_sound hd H hc ha _ (min'_mem H Hne) (fun z hz => min'_le H z hz)
    ?_ ps hp hcert
  intro z hz
  have h : z - H.min' Hne ≤ (s k : ℤ) := hb z hz _ (min'_mem H Hne)
  omega


set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam3 : s 3 = 6 :=
  optimal (by decide) (by decide) (realize [0,2,6]
    [0,0,1,1] (by decide +kernel))
    [2,3] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam4 : s 4 = 8 :=
  optimal (by decide) (by decide) (realize [0,2,6,8]
    [0,0,1,1,0] (by decide +kernel))
    [2,3] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam5 : s 5 = 12 :=
  optimal (by decide) (by decide) (realize [0,2,6,8,12]
    [0,0,1,1,0,4] (by decide +kernel))
    [2,3] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam6 : s 6 = 16 :=
  optimal (by decide) (by decide) (realize [0,4,6,10,12,16]
    [0,0,1,2,0,3,0] (by decide +kernel))
    [2,3,5] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam7 : s 7 = 20 :=
  optimal (by decide) (by decide) (realize [0,2,8,12,14,18,20]
    [0,0,1,1,0,1,0,3] (by decide +kernel))
    [2,3,5] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam8 : s 8 = 26 :=
  optimal (by decide) (by decide) (realize [0,6,8,14,18,20,24,26]
    [0,0,1,1,0,2,0,2,0] (by decide +kernel))
    [2,3,5,7] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam9 : s 9 = 30 :=
  optimal (by decide) (by decide) (realize [0,2,6,12,14,20,24,26,30]
    [0,0,1,1,0,3,0,1,0,0] (by decide +kernel))
    [2,3,5] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam10 : s 10 = 32 :=
  optimal (by decide) (by decide) (realize [0,2,6,12,14,20,24,26,30,32]
    [0,0,1,1,0,3,0,1,0,0,0] (by decide +kernel))
    [2,3,5] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam11 : s 11 = 36 :=
  optimal (by decide) (by decide) (realize [0,2,6,8,12,18,20,26,30,32,36]
    [0,0,1,1,0,4,0,3,0,0,0,5] (by decide +kernel))
    [2,3,5] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam12 : s 12 = 42 :=
  optimal (by decide) (by decide) (realize [0,2,6,8,12,18,20,26,30,32,36,42]
    [0,0,1,1,0,4,0,3,0,0,0,5,0] (by decide +kernel))
    [2,3,5,7] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam13 : s 13 = 48 :=
  optimal (by decide) (by decide) (realize [0,2,12,14,18,20,24,30,32,38,42,44,48]
    [0,0,1,1,0,1,0,1,0,0,0,6,0,8] (by decide +kernel))
    [2,3,5,7] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam14 : s 14 = 50 :=
  optimal (by decide) (by decide) (realize [0,2,8,14,18,20,24,30,32,38,42,44,48,50]
    [0,0,1,1,0,1,0,5,0,0,0,1,0,10,0] (by decide +kernel))
    [2,3,5,7] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam15 : s 15 = 56 :=
  optimal (by decide) (by decide) (realize [0,6,8,14,20,24,26,30,36,38,44,48,50,54,56]
    [0,0,1,1,0,2,0,4,0,0,0,7,0,3,0,0] (by decide +kernel))
    [2,3,5,7] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam16 : s 16 = 60 :=
  optimal (by decide) (by decide) (realize [0,2,6,12,14,20,26,30,32,36,42,44,50,54,56,60]
    [0,0,1,1,0,3,0,3,0,0,0,7,0,9,0,0,0] (by decide +kernel))
    [2,3,5,7] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam17 : s 17 = 66 :=
  optimal (by decide) (by decide) (realize [0,2,6,12,14,20,24,26,30,36,42,44,50,54,56,62,66]
    [0,0,1,1,0,3,0,4,0,0,0,5,0,8,0,0,0,1] (by decide +kernel))
    [2,3,5,7,11] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam18 : s 18 = 70 :=
  optimal (by decide) (by decide) (realize [0,4,6,10,16,18,24,28,30,34,40,46,48,54,58,60,66,70]
    [0,0,1,2,0,2,0,1,0,0,0,9,0,12,0,0,0,5,0] (by decide +kernel))
    [2,3,5,7,11] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam19 : s 19 = 76 :=
  optimal (by decide) (by decide) (realize [0,4,6,10,16,18,24,28,30,34,40,46,48,54,58,60,66,70,76]
    [0,0,1,2,0,2,0,1,0,0,0,9,0,12,0,0,0,5,0,7] (by decide +kernel))
    [2,3,5,7,11] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam20 : s 20 = 80 :=
  optimal (by decide) (by decide) (realize [0,2,8,12,14,18,24,30,32,38,42,44,50,54,60,68,72,74,78,80]
    [0,0,1,1,0,1,0,6,0,0,0,4,0,10,0,0,0,5,0,1,0] (by decide +kernel))
    [2,3,5,7,11] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam21 : s 21 = 84 :=
  optimal (by decide) (by decide) (realize [0,2,8,12,14,18,24,30,32,38,42,44,50,54,60,68,72,74,78,80,84]
    [0,0,1,1,0,1,0,6,0,0,0,4,0,10,0,0,0,5,0,1,0,0] (by decide +kernel))
    [2,3,5,7] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam22 : s 22 = 90 :=
  optimal (by decide) (by decide) (realize [0,6,8,14,18,20,24,30,36,38,44,48,50,56,60,66,74,78,80,84,86,90]
    [0,0,1,1,0,2,0,5,0,0,0,10,0,3,0,0,0,11,0,7,0,0,0] (by decide +kernel))
    [2,3,5,7,11] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam24 : s 24 = 100 :=
  optimal (by decide) (by decide) (realize [0,4,6,10,16,18,24,28,30,34,40,48,54,58,60,66,70,76,84,88,90,94,96,100]
    [0,0,1,2,0,2,0,1,0,0,0,9,0,7,0,0,0,12,0,7,0,0,0,3,0] (by decide +kernel))
    [2,3,5,7,11,13,17] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam26 : s 26 = 114 :=
  optimal (by decide) (by decide) (realize [0,2,14,18,20,24,30,32,38,42,44,48,54,62,68,72,74,80,84,90,98,102,104,108,110,114]
    [0,0,1,1,0,1,0,1,0,0,0,1,0,8,0,0,0,9,0,12,0,0,0,4,0,0,0] (by decide +kernel))
    [2,3,5,7,11,13] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam27 : s 27 = 120 :=
  optimal (by decide) (by decide) (realize [0,2,6,14,20,26,32,36,42,44,50,54,60,62,72,74,84,86,90,92,96,102,104,110,114,116,120]
    [0,0,1,1,0,3,0,3,0,0,0,1,0,4,0,0,0,13,0,11,0,0,0,7,0,0,0,0] (by decide +kernel))
    [2,3,5,7,11,13] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam28 : s 28 = 126 :=
  optimal (by decide) (by decide) (realize [0,2,6,12,14,24,26,30,32,44,54,56,60,62,66,72,74,80,84,90,96,102,104,110,114,116,122,126]
    [0,0,1,1,0,3,0,1,0,0,0,9,0,3,0,0,0,1,0,10,0,0,0,13,0,0,0,0,0] (by decide +kernel))
    [2,3,5,7,11,13,17] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam30 : s 30 = 136 :=
  optimal (by decide) (by decide) (realize [0,4,6,10,16,18,28,30,34,36,48,58,60,64,66,70,76,78,84,88,94,100,106,108,114,118,120,126,130,136]
    [0,0,1,2,0,2,0,5,0,0,0,2,0,7,0,0,0,5,0,14,0,0,0,17,0,0,0,0,0,3,0] (by decide +kernel))
    [2,3,5,7,11,13,17] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam31 : s 31 = 140 :=
  optimal (by decide) (by decide) (realize [0,2,8,12,20,24,30,38,42,44,50,54,62,68,72,78,84,90,92,98,104,108,110,114,120,122,128,132,134,138,140]
    [0,0,1,1,0,1,0,4,0,0,0,3,0,9,0,0,0,14,0,10,0,0,0,10,0,0,0,0,0,7,0,1] (by decide +kernel))
    [2,3,5,7,11,13] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam32 : s 32 = 146 :=
  optimal (by decide) (by decide) (realize [0,6,8,14,18,26,30,36,44,48,50,56,60,68,74,78,84,90,96,98,104,110,114,116,120,126,128,134,138,140,144,146]
    [0,0,1,1,0,2,0,3,0,0,0,9,0,2,0,0,0,3,0,4,0,0,0,16,0,0,0,0,0,5,0,1,0] (by decide +kernel))
    [2,3,5,7,11,13] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam33 : s 33 = 152 :=
  optimal (by decide) (by decide) (realize [0,2,8,12,14,18,24,30,32,38,42,44,50,54,60,68,72,74,78,80,84,98,102,108,110,120,122,128,134,138,144,150,152]
    [0,0,1,1,0,1,0,6,0,0,0,4,0,10,0,0,0,5,0,9,0,0,0,17,0,0,0,0,0,17,0,3,0,0] (by decide +kernel))
    [2,3,5,7,11,13,17] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam34 : s 34 = 156 :=
  optimal (by decide) (by decide) (realize [0,2,6,12,14,20,24,30,32,42,44,54,56,62,66,72,74,80,84,90,96,102,104,110,116,122,126,132,140,144,146,150,152,156]
    [0,0,1,1,0,3,0,1,0,0,0,4,0,8,0,0,0,1,0,3,0,0,0,13,0,0,0,0,0,18,0,5,0,0,0] (by decide +kernel))
    [2,3,5,7,11,13] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam37 : s 37 = 168 :=
  optimal (by decide) (by decide) (realize [0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138,140,146,152,156,158,162,168]
    [0,0,1,1,0,4,0,3,0,0,0,5,0,1,0,0,0,7,0,9,0,0,0,11,0,0,0,0,0,5,0,15,0,0,0,0,0,1] (by decide +kernel))
    [2,3,5,7,11,13] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam38 : s 38 = 176 :=
  optimal (by decide) (by decide) (realize [0,6,8,14,18,20,24,30,36,38,44,50,56,60,66,74,78,84,86,90,98,104,108,116,120,126,128,134,140,144,146,150,156,164,168,170,174,176]
    [0,0,1,1,0,2,0,5,0,0,0,4,0,2,0,0,0,12,0,15,0,0,0,22,0,0,0,0,0,13,0,3,0,0,0,0,0,3,0] (by decide +kernel))
    [2,3,5,7,11,13,17] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam42 : s 42 = 196 :=
  optimal (by decide) (by decide) (realize [0,4,6,10,12,16,24,30,34,40,42,46,52,54,60,70,72,76,82,84,90,94,96,112,114,130,132,136,142,144,150,154,156,160,166,172,174,180,184,186,192,196]
    [0,0,1,2,0,3,0,1,0,0,0,3,0,9,0,0,0,15,0,7,0,0,0,9,0,0,0,0,0,8,0,2,0,0,0,0,0,13,0,0,0,3,0] (by decide +kernel))
    [2,3,5,7,11,13,17,19] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam43 : s 43 = 200 :=
  optimal (by decide) (by decide) (realize [0,2,12,14,18,24,32,38,42,44,48,54,60,62,68,72,80,84,90,98,102,104,110,114,122,128,132,138,144,150,152,158,164,168,170,174,180,182,188,192,194,198,200]
    [0,0,1,1,0,1,0,1,0,0,0,8,0,4,0,0,0,6,0,1,0,0,0,5,0,0,0,0,0,1,0,16,0,0,0,0,0,8,0,0,0,11,0,6] (by decide +kernel))
    [2,3,5,7,11,13,17,19] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam44 : s 44 = 210 :=
  optimal (by decide) (by decide) (realize [0,2,6,12,14,20,24,26,30,36,42,44,50,56,62,66,72,80,84,90,92,96,104,110,114,122,126,132,134,140,146,150,152,156,162,170,176,180,182,192,194,204,206,210]
    [0,0,1,1,0,3,0,4,0,0,0,10,0,8,0,0,0,1,0,3,0,0,0,5,0,0,0,0,0,19,0,9,0,0,0,0,0,1,0,0,0,4,0,9,0] (by decide +kernel))
    [2,3,5,7,11,13,17,19] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam46 : s 46 = 216 :=
  optimal (by decide) (by decide) (realize [0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138,140,146,152,156,158,162,168,176,182,186,188,198,200,210,212,216]
    [0,0,1,1,0,4,0,3,0,0,0,5,0,1,0,0,0,7,0,9,0,0,0,11,0,0,0,0,0,5,0,15,0,0,0,0,0,7,0,0,0,3,0,15,0,0,0] (by decide +kernel))
    [2,3,5,7,11,13,17,19] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam48 : s 48 = 236 :=
  optimal (by decide) (by decide) (realize [0,6,8,14,18,24,26,48,50,54,56,60,66,68,74,78,80,84,90,96,98,104,110,116,120,126,134,138,144,150,158,164,168,176,180,186,188,194,200,204,206,210,216,224,228,230,234,236]
    [0,0,1,1,0,2,0,2,0,0,0,9,0,10,0,0,0,4,0,13,0,0,0,13,0,0,0,0,0,15,0,1,0,0,0,0,0,7,0,0,0,10,0,2,0,0,0,5,0] (by decide +kernel))
    [2,3,5,7,11,13,17,19,23] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam49 : s 49 = 240 :=
  optimal (by decide) (by decide) (realize [0,2,6,8,12,20,26,30,32,36,42,48,50,56,60,68,72,78,86,92,98,102,110,116,120,126,132,138,140,146,152,156,158,162,168,170,176,180,182,186,188,210,212,218,222,228,230,236,240]
    [0,0,1,1,0,4,0,3,0,0,0,7,0,5,0,0,0,11,0,14,0,0,0,16,0,0,0,0,0,18,0,4,0,0,0,0,0,7,0,0,0,11,0,1,0,0,0,7,0,0] (by decide +kernel))
    [2,3,5,7,11,13,17,19] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam53 : s 53 = 264 :=
  optimal (by decide) (by decide) (realize [0,2,8,12,14,18,24,30,32,38,42,44,50,54,60,68,72,74,78,80,84,98,102,108,110,120,122,128,134,138,144,150,152,162,164,168,170,182,194,198,200,204,210,212,222,228,234,240,242,248,252,254,264]
    [0,0,1,1,0,1,0,6,0,0,0,4,0,10,0,0,0,5,0,9,0,0,0,17,0,0,0,0,0,27,0,3,0,0,0,0,0,3,0,0,0,10,0,3,0,0,0,1,0,0,0,0,0,6] (by decide +kernel))
    [2,3,5,7,11,13,17,19,23] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam58 : s 58 = 288 :=
  optimal (by decide) (by decide) (realize [0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138,140,146,152,156,158,162,168,176,182,186,188,198,200,210,212,216,230,240,242,246,252,260,266,270,272,278,282,288]
    [0,0,1,1,0,4,0,3,0,0,0,5,0,1,0,0,0,7,0,9,0,0,0,11,0,0,0,0,0,25,0,15,0,0,0,0,0,33,0,0,0,3,0,21,0,0,0,13,0,0,0,0,0,11,0,0,0,0,0] (by decide +kernel))
    [2,3,5,7,11,13,17,19] (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem diam59 : s 59 = 300 :=
  optimal (by decide) (by decide) (realize [0,2,6,12,14,20,24,30,32,44,54,56,60,62,66,72,74,80,90,96,102,104,110,116,122,126,132,140,144,150,152,156,164,170,174,182,186,192,194,206,210,212,216,230,234,236,240,242,252,254,264,266,270,272,282,284,294,296,300]
    [0,0,1,1,0,3,0,1,0,0,0,4,0,3,0,0,0,1,0,10,0,0,0,15,0,0,0,0,0,26,0,7,0,0,0,0,0,3,0,0,0,4,0,5,0,0,0,21,0,0,0,0,0,8,0,0,0,0,0,10] (by decide +kernel))
    [2,3,5,7,11,13,17,19,23] (by decide) (by decide +kernel)

end OMA.P_A227156_tuple1

open OMA.P_A227156_tuple1

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a227156_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n lo hi h60 h66 h68 h69 h74
  interval_cases n
  · exact ⟨2,3,by decide,by decide,rfl,3,diam3.symm⟩
  · exact ⟨2,4,by decide,by decide,rfl,4,diam4.symm⟩
  · exact ⟨1,6,by decide,by decide,rfl,3,diam3.symm⟩
  · exact ⟨2,6,by decide,by decide,rfl,5,diam5.symm⟩
  · exact ⟨1,8,by decide,by decide,rfl,4,diam4.symm⟩
  · exact ⟨2,8,by decide,by decide,rfl,6,diam6.symm⟩
  · exact ⟨5,6,by decide,by decide,rfl,9,diam9.symm⟩
  · exact ⟨2,10,by decide,by decide,rfl,7,diam7.symm⟩
  · exact ⟨1,12,by decide,by decide,rfl,5,diam5.symm⟩
  · exact ⟨6,8,by decide,by decide,rfl,13,diam13.symm⟩
  · exact ⟨2,13,by decide,by decide,rfl,8,diam8.symm⟩
  · exact ⟨4,12,by decide,by decide,rfl,13,diam13.symm⟩
  · exact ⟨1,16,by decide,by decide,rfl,6,diam6.symm⟩
  · exact ⟨2,16,by decide,by decide,rfl,10,diam10.symm⟩
  · exact ⟨3,16,by decide,by decide,rfl,13,diam13.symm⟩
  · exact ⟨2,18,by decide,by decide,rfl,11,diam11.symm⟩
  · exact ⟨1,20,by decide,by decide,rfl,7,diam7.symm⟩
  · exact ⟨10,12,by decide,by decide,rfl,27,diam27.symm⟩
  · exact ⟨2,21,by decide,by decide,rfl,12,diam12.symm⟩
  · exact ⟨4,20,by decide,by decide,rfl,20,diam20.symm⟩
  · exact ⟨3,22,by decide,by decide,rfl,17,diam17.symm⟩
  · exact ⟨2,24,by decide,by decide,rfl,13,diam13.symm⟩
  · exact ⟨1,26,by decide,by decide,rfl,8,diam8.symm⟩
  · exact ⟨14,14,by decide,by decide,rfl,42,diam42.symm⟩
  · exact ⟨4,25,by decide,by decide,rfl,24,diam24.symm⟩
  · exact ⟨2,28,by decide,by decide,rfl,15,diam15.symm⟩
  · exact ⟨1,30,by decide,by decide,rfl,9,diam9.symm⟩
  · exact ⟨2,30,by decide,by decide,rfl,16,diam16.symm⟩
  · exact ⟨1,32,by decide,by decide,rfl,10,diam10.symm⟩
  · exact ⟨4,30,by decide,by decide,rfl,27,diam27.symm⟩
  · exact ⟨2,33,by decide,by decide,rfl,17,diam17.symm⟩
  · exact ⟨12,24,by decide,by decide,rfl,58,diam58.symm⟩
  · exact ⟨1,36,by decide,by decide,rfl,11,diam11.symm⟩
  · exact ⟨4,34,by decide,by decide,rfl,30,diam30.symm⟩
  · exact ⟨4,35,by decide,by decide,rfl,31,diam31.symm⟩
  · exact ⟨2,38,by decide,by decide,rfl,19,diam19.symm⟩
  · exact ⟨3,38,by decide,by decide,rfl,26,diam26.symm⟩
  · exact ⟨2,40,by decide,by decide,rfl,20,diam20.symm⟩
  · exact ⟨1,42,by decide,by decide,rfl,12,diam12.symm⟩
  · exact ⟨2,42,by decide,by decide,rfl,21,diam21.symm⟩
  · exact ⟨3,42,by decide,by decide,rfl,28,diam28.symm⟩
  · exact ⟨4,42,by decide,by decide,rfl,37,diam37.symm⟩
  · exact ⟨2,45,by decide,by decide,rfl,22,diam22.symm⟩
  · exact ⟨4,44,by decide,by decide,rfl,38,diam38.symm⟩
  · exact ⟨1,48,by decide,by decide,rfl,13,diam13.symm⟩
  · exact ⟨6,44,by decide,by decide,rfl,53,diam53.symm⟩
  · exact ⟨1,50,by decide,by decide,rfl,14,diam14.symm⟩
  · exact ⟨2,50,by decide,by decide,rfl,24,diam24.symm⟩
  · exact ⟨4,49,by decide,by decide,rfl,42,diam42.symm⟩
  · exact ⟨4,50,by decide,by decide,rfl,43,diam43.symm⟩
  · exact ⟨3,52,by decide,by decide,rfl,34,diam34.symm⟩
  · exact ⟨6,50,by decide,by decide,rfl,59,diam59.symm⟩
  · exact ⟨1,56,by decide,by decide,rfl,15,diam15.symm⟩
  · exact ⟨4,54,by decide,by decide,rfl,46,diam46.symm⟩
  · exact ⟨2,57,by decide,by decide,rfl,26,diam26.symm⟩
  · exact (h60 rfl).elim
  · exact ⟨1,60,by decide,by decide,rfl,16,diam16.symm⟩
  · exact ⟨2,60,by decide,by decide,rfl,27,diam27.symm⟩
  · exact ⟨4,59,by decide,by decide,rfl,48,diam48.symm⟩
  · exact ⟨4,60,by decide,by decide,rfl,49,diam49.symm⟩
  · exact ⟨2,63,by decide,by decide,rfl,28,diam28.symm⟩
  · exact (h66 rfl).elim
  · exact ⟨1,66,by decide,by decide,rfl,17,diam17.symm⟩
  · exact (h68 rfl).elim
  · exact (h69 rfl).elim
  · exact ⟨2,68,by decide,by decide,rfl,30,diam30.symm⟩
  · exact ⟨1,70,by decide,by decide,rfl,18,diam18.symm⟩
  · exact ⟨2,70,by decide,by decide,rfl,31,diam31.symm⟩
  · exact ⟨3,70,by decide,by decide,rfl,44,diam44.symm⟩
  · exact (h74 rfl).elim
  · exact ⟨2,73,by decide,by decide,rfl,32,diam32.symm⟩
  · exact ⟨4,72,by decide,by decide,rfl,58,diam58.symm⟩
  · exact ⟨1,76,by decide,by decide,rfl,19,diam19.symm⟩
  · exact ⟨2,76,by decide,by decide,rfl,33,diam33.symm⟩
  · exact ⟨4,75,by decide,by decide,rfl,59,diam59.symm⟩
