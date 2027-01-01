import OMAReductions.R_oeis_a257912_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Finset OMA.S_oeis_a257912 OMA.R_oeis_a257912_R1
open scoped Classical

/-!
The visited values and the differences shifted by 256 are two finite
bit sets. A successful transition certifies that every smaller positive
candidate is blocked and the selected value is free. The simulator only
queries differences less than 44. Initial differences at least 44 can
therefore share one representative.
-/

namespace OMA.P_A257912_finite

def mask (x A D : ℕ) := (A ||| (D >>> (256-x))) ||| 1
def least (w : ℕ) := Nat.log2 (w ^^^ (w+1))

def run : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, D => D
  | t+1, x, A, D =>
    let w := mask x A D
    let y := least w
    if x ≤ 256 ∧ 0 < y ∧ y < x+44 ∧ w % 2^y = 2^y-1 ∧ w.testBit y = false then
      run t y (A ||| 2^y) (D ||| 2^(256+y-x))
    else 0

def hit (a d : ℕ) : Bool :=
  ((run 72 a (2^a) (2^(256+d)) >>> 257) % 2^32 == 2^32-1)

def row (a : ℕ) := (List.range 45).all (hit a)

def Rep (a : ℕ) (d : ℤ) (n x A D : ℕ) : Prop :=
  x = aSeq a d n ∧
  (∀ v, A.testBit v = true ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ aSeq a d i = v) ∧
  (∀ b : ℕ, b < 300 → (D.testBit b = true ↔
      ∃ i, 1 ≤ i ∧ i ≤ n ∧ dSeq a d i + 256 = (b:ℤ)))

lemma initial (a : ℕ) (d : ℤ) (hd : 0 ≤ d) :
    Rep a d 1 a (2^a) (2^(256 + min 44 d.toNat)) := by
  refine ⟨(aSeq_one a d).symm,?_,?_⟩
  · intro v
    rw [Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · exact fun h => ⟨1,le_rfl,le_rfl,by rw [aSeq_one,h]⟩
    · rintro ⟨i,hi,hl,he⟩
      rwa [show i = 1 by omega,aSeq_one] at he
  · intro b hb
    rw [Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨1,le_rfl,le_rfl,by rw [dSeq_one]; omega⟩
    · rintro ⟨i,hi,hl,he⟩
      rw [show i = 1 by omega,dSeq_one] at he
      omega

lemma bit {a n x A D : ℕ} {d : ℤ} (rep : Rep a d n x A D)
    (hx : x ≤ 256) {v : ℕ} (hv : 0 < v) (ht : v < x+44) :
    (mask x A D).testBit v = true ↔
      (∃ i, 1 ≤ i ∧ i ≤ n ∧ aSeq a d i = v) ∨
      (∃ i, 1 ≤ i ∧ i ≤ n ∧ dSeq a d i = (v:ℤ) - aSeq a d n) := by
  have h1 : (1:ℕ).testBit v = false :=
    Nat.testBit_eq_false_of_lt (one_lt_pow₀ (by decide) hv.ne')
  rw [mask,Nat.testBit_or,h1,Bool.or_false,Nat.testBit_or,Bool.or_eq_true,
    Nat.testBit_shiftRight,rep.2.1,rep.2.2 _ (by omega),← rep.1]
  refine or_congr_right ?_
  exact exists_congr fun i => and_congr Iff.rfl (and_congr Iff.rfl (by omega))

lemma next_eq {a n x A D y : ℕ} {d : ℤ} (rep : Rep a d n x A D) (hn : 1 ≤ n)
    (hx : x ≤ 256) (hy : 0 < y) (ht : y < x+44)
    (full : mask x A D % 2^y = 2^y-1) (free : (mask x A D).testBit y = false) :
    aSeq a d (n+1) = y := by
  have hfree := mt (bit rep hx hy ht).mpr (by simp [free])
  apply le_antisymm
  · exact aSeq_succ_le hn hy
      (fun i hi ht he => hfree (.inl ⟨i,hi,ht,he⟩))
      (fun i hi ht he => hfree (.inr ⟨i,hi,ht,he⟩))
  · by_contra! lt
    obtain ⟨hv,ha,hd⟩ := aSeq_succ_mem a d hn
    have h := congrArg (fun z : ℕ => z.testBit (aSeq a d (n+1))) full
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,
      decide_eq_true lt,Bool.true_and] at h
    rcases (bit rep hx hv (lt.trans ht)).mp h with ⟨i,h1,h2,e⟩|⟨i,h1,h2,e⟩
    · exact ha i h1 h2 e
    · exact hd i h1 h2 e

lemma advance {a n x A D y : ℕ} {d : ℤ} (rep : Rep a d n x A D) (hn : 1 ≤ n)
    (hx : x ≤ 256) (he : aSeq a d (n+1) = y) :
    Rep a d (n+1) y (A ||| 2^y) (D ||| 2^(256+y-x)) := by
  refine ⟨he.symm,?_,?_⟩
  · intro v
    rw [Nat.testBit_or,Bool.or_eq_true,rep.2.1,Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · rintro (⟨i,hi,hl,h⟩|h)
      · exact ⟨i,hi,by omega,h⟩
      · exact ⟨n+1,by omega,le_rfl,he.trans h⟩
    · rintro ⟨i,hi,hl,h⟩
      rcases hl.eq_or_lt with h'|h'
      · subst i; exact .inr (he.symm.trans h)
      · exact .inl ⟨i,hi,by omega,h⟩
  · intro b hb
    rw [Nat.testBit_or,Bool.or_eq_true,rep.2.2 _ hb,Nat.testBit_two_pow,decide_eq_true_eq]
    have eq := dSeq_succ a d hn
    rw [he,← rep.1] at eq
    constructor
    · rintro (⟨i,hi,hl,h⟩|h)
      · exact ⟨i,hi,by omega,h⟩
      · exact ⟨n+1,by omega,le_rfl,by omega⟩
    · rintro ⟨i,hi,hl,h⟩
      rcases hl.eq_or_lt with h'|h'
      · subst i; exact .inr (by omega)
      · exact .inl ⟨i,hi,by omega,h⟩

lemma sound {a n x A D b : ℕ} {d : ℤ} (t : ℕ) (rep : Rep a d n x A D) (hn : 1 ≤ n)
    (hb : b < 300) (ok : (run t x A D).testBit b = true) :
    ∃ j, 1 ≤ j ∧ j ≤ n+t ∧ dSeq a d j + 256 = (b:ℤ) := by
  induction t generalizing n x A D with
  | zero => exact (rep.2.2 b hb).mp ok
  | succ t ih =>
    rw [run] at ok
    split at ok
    · rename_i cond
      obtain ⟨hx,hy,ht,full,free⟩ := cond
      have new := advance rep hn hx (next_eq rep hn hx hy ht full free)
      rw [show n+t.succ = (n+1)+t by omega]
      exact ih new (by omega) ok
    · simp at ok

lemma small (cert : ∀ a, a ≤ 75 → row a = true)
    (a : ℕ) (ha : a ≤ 75) (d : ℤ) (hd : 0 ≤ d) (h : ℕ) (hp : 0 < h) (hl : h ≤ 32) :
    ∃ j, 1 ≤ j ∧ j ≤ 73 ∧ dSeq a d j = (h:ℤ) := by
  have he : hit a (min 44 d.toNat) = true :=
    List.all_eq_true.mp (cert a ha) _ (List.mem_range.mpr (by omega))
  rw [hit,beq_iff_eq] at he
  have hv := congrArg (fun z : ℕ => z.testBit (h-1)) he
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,
    decide_eq_true (show h-1 < 32 by omega),Bool.true_and,Nat.testBit_shiftRight] at hv
  obtain ⟨j,hj,hu,eq⟩ := sound 72 (initial a d hd) le_rfl (by omega) hv
  exact ⟨j,hj,hu,by omega⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check0 : row 0 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check1 : row 1 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check2 : row 2 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check3 : row 3 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check4 : row 4 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check5 : row 5 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check6 : row 6 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check7 : row 7 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check8 : row 8 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check9 : row 9 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check10 : row 10 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check11 : row 11 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check12 : row 12 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check13 : row 13 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check14 : row 14 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check15 : row 15 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check16 : row 16 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check17 : row 17 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check18 : row 18 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check19 : row 19 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check20 : row 20 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check21 : row 21 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check22 : row 22 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check23 : row 23 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check24 : row 24 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check25 : row 25 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check26 : row 26 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check27 : row 27 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check28 : row 28 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check29 : row 29 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check30 : row 30 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check31 : row 31 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check32 : row 32 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check33 : row 33 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check34 : row 34 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check35 : row 35 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check36 : row 36 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check37 : row 37 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check38 : row 38 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check39 : row 39 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check40 : row 40 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check41 : row 41 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check42 : row 42 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check43 : row 43 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check44 : row 44 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check45 : row 45 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check46 : row 46 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check47 : row 47 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check48 : row 48 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check49 : row 49 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check50 : row 50 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check51 : row 51 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check52 : row 52 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check53 : row 53 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check54 : row 54 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check55 : row 55 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check56 : row 56 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check57 : row 57 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check58 : row 58 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check59 : row 59 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check60 : row 60 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check61 : row 61 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check62 : row 62 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check63 : row 63 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check64 : row 64 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check65 : row 65 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check66 : row 66 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check67 : row 67 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check68 : row 68 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check69 : row 69 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check70 : row 70 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check71 : row 71 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check72 : row 72 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check73 : row 73 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check74 : row 74 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem check75 : row 75 = true := by decide +kernel

private theorem checked (a : ℕ) (ha : a ≤ 75) : row a = true := by
  interval_cases a
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63
  · exact check64
  · exact check65
  · exact check66
  · exact check67
  · exact check68
  · exact check69
  · exact check70
  · exact check71
  · exact check72
  · exact check73
  · exact check74
  · exact check75

end OMA.P_A257912_finite

open OMA.P_A257912_finite in
theorem OMA.solution : OMA.R_oeis_a257912_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  exact small checked

