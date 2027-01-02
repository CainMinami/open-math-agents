import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1

/-!
A direct segmented sieve on the progression 21000 + 162*i + 61.
A word gives each prime and the inverse of 162 modulo that prime.
Masks for the 2358 primes between 5 and 20999 account for all possible
divisors below 21000, since the progression avoids two and three.
The span of a mask is 400000 progression indices.

Adapted from the wheel sieve by @para1lel and @ksepehr in
proofs/OeisA238902.conjecture_1.R1.H1.R2.H3.lean, with the initial mask
and column lemmas of @Eloitor in PR #263289.
The geometric series identity below and the initial mask argument draw
on the certificate by @Dolcruz for conjecture 2, which credits work
from Neal Patel's refutation of A262995,
https://github.com/thatnealpatel/proofs, file
Proofs/Sorry/NumberComplexity/A262995Refutation.lean at commit
e0c9810910fd2faa896326257d0a7b95216756cc, used under the MIT License:

  MIT License

  Copyright (c) 2026 Neal Patel

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the 'Software'), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.

(Double quotes in the license notice are written as single quotes because this
repository forbids the double-quote character.)
-/

namespace LaneSieve
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/OeisA238902.conjecture_2.R1.H1.lean (via LTS Wiki)
theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    have hsm := congrArg (fun z : ℤ => (q : ℤ) * z) hs
    nlinarith only [hsm]
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

theorem stripe {d : ℕ} (hd : 0 < d) (L i : ℕ) (hi : i < d * L) :
    (((2^d)^L - 1) / (2^d - 1)).testBit i = true ↔ d ∣ i := by
  induction L generalizing i with
  | zero => simp at hi
  | succ L ih =>
    have h : 2 ≤ 2^d := (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) hd)
    rw [geo_succ h, Nat.testBit_two_pow_mul_add _ (show 1 < 2^d by omega)]
    rw [Nat.mul_succ] at hi
    split_ifs with hs
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e.symm ▸ dvd_zero d, fun dv => Nat.eq_zero_of_dvd_of_lt dv hs⟩
    · rw [ih _ (by omega)]
      exact ⟨fun dv => by simpa [Nat.sub_add_cancel (by omega : d ≤ i)] using Nat.dvd_add dv (dvd_refl d),
         fun dv => Nat.dvd_sub dv (dvd_refl d)⟩

/-- Sieve the entire initial interval with one bit per integer. Each stripe begins at 2d. -/
theorem bit_sieve (N : ℕ) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d)
    {i : ℕ} (hi : i < N) :
    (ds.foldl (fun B d =>
      let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^N-1) ^^^ 3)).testBit i = true ↔ i.Prime := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d) (B : ℕ) :
      (l.foldl (fun B d =>
        let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
        B ^^^ (B &&& M)) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ l, ¬ (2*d ≤ i ∧ d ∣ i) := by
    induction l generalizing B with
    | nil => simp
    | cons d l ih =>
      have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (hl d List.mem_cons_self)
      have bound := Nat.lt_mul_div_succ N hd
      have hm : ((((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)).testBit i = true ↔
          2*d ≤ i ∧ d ∣ i := by
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, stripe hd _ _ (by omega)]
        have dv : d ∣ 2*d := dvd_mul_left _ _
        exact ⟨fun ⟨a,b⟩ => ⟨a, by simpa [Nat.sub_add_cancel a] using Nat.dvd_add b dv⟩,
          fun ⟨a,b⟩ => ⟨a, Nat.dvd_sub b dv⟩⟩
      rw [List.foldl_cons, ih (fun e he => hl e (List.mem_cons_of_mem d he)),
        List.forall_mem_cons, ← hm, Nat.testBit_xor, Nat.testBit_land]
      cases B.testBit i <;> simp
      grind
  rw [aux ds hds]
  have hinit : ((2^N-1) ^^^ 3).testBit i = true ↔ 2 ≤ i := by
    rw [show (3:ℕ) = 2^2-1 by decide, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_xor, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega
  rw [hinit]
  constructor
  · rintro ⟨h2, hn⟩
    by_contra hc
    have hp := Nat.minFac_prime (show i ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < i by omega) hc
    rw [sq] at hs
    exact hn _ (hall _ hp (hs.trans_lt hi))
      ⟨(Nat.mul_le_mul_right _ hp.two_le).trans hs, Nat.minFac_dvd i⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h, dv⟩
    have := hds d hd
    rcases hp.eq_one_or_self_of_dvd d dv with e | e <;> omega


/-- Count a column of bits. Base 65536 is one modulo 65535, and the column
    is short enough that reduction modulo 65535 loses no information. -/
theorem column (L : ℕ) (hl : L < 65535) (x : ℕ) :
    (x &&& (((2^16)^L - 1) / (2^16 - 1))) % 65535 =
      Nat.count (fun i => x.testBit (16*i) = true) L := by
  induction L generalizing x with
  | zero => simp
  | succ L ih =>
    have step : x &&& (((2^16)^(L+1) - 1) / (2^16 - 1)) =
        2^16 * ((x / 2^16) &&& (((2^16)^L - 1) / (2^16 - 1))) + x%2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [geo_succ (by decide : 2 ≤ (2:ℕ)^16), Nat.testBit_land,
        Nat.testBit_two_pow_mul_add _ (by decide : 1 < 2^16),
        Nat.testBit_two_pow_mul_add _ (show x%2 < 2^16 by omega)]
      split_ifs with h
      · by_cases hi : i = 0
        · subst i
          simp [Nat.testBit_zero]
        · have hz : Nat.testBit 1 i = false := Bool.eq_false_iff.mpr
            (fun ht => hi (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht))
          rw [hz, Bool.and_false]
          rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e, hz]
      · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
    rw [step, Nat.count_succ']
    simp only [Nat.mul_succ, Nat.add_comm (16 * _ : ℕ) 16]
    have h := ih (by omega) (x / 2^16)
    simp only [Nat.testBit_div_two_pow, Nat.add_comm (16 * _ : ℕ) 16] at h
    have hc := Nat.count_le (n := L) (fun i => x.testBit (16 + 16*i) = true)
    simp only [Nat.mul_zero, Nat.testBit_zero, decide_eq_true_iff]
    rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp only [e, ↓reduceIte, zero_ne_one] <;> omega

theorem columns (x L : ℕ) (hl : L < 65535) :
    (((List.range 16).map (fun r => ((x >>> r) &&& (((2^16)^L - 1) / (2^16 - 1))) % 65535))).sum =
      Nat.count (fun i => x.testBit i = true) (16*L) := by
  simp only [column L hl, Nat.testBit_shiftRight]
  have aux (n : ℕ) :
      ((List.range n).map (fun r => Nat.count (fun i => x.testBit (r + 16*i) = true) L)).sum =
        ∑ r ∈ range n, Nat.count (fun i => x.testBit (r + 16*i) = true) L := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  rw [aux]
  clear aux hl
  induction L with
  | zero => simp
  | succ L ih =>
    simp only [Nat.count_succ (fun i => x.testBit (_ + 16*i) = true) L, sum_add_distrib, ih]
    rw [Nat.mul_succ, Nat.count_add, Nat.count_eq_card_filter_range _ 16, sum_boole, Nat.cast_id]
    congr 2
    exact filter_congr fun i _ => by rw [Nat.add_comm i]



private abbrev rough (x : ℕ) := 21000 ≤ x.minFac
namespace Wheel
/-- Double the number of repeats at every step. -/
def bands (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let x := bands d k
    x ||| (x <<< (d <<< k))

def stripeFor (n d : ℕ) := bands d ((n/d+1).log2+1)

theorem bands_bit {d : ℕ} (hd : 0 < d) (k j : ℕ) :
    (bands d k).testBit j = true ↔ j < d*2^k ∧ d ∣ j := by
  induction k generalizing j with
  | zero =>
    rw [bands,Nat.testBit_one_eq_true_iff_self_eq_zero,pow_zero,mul_one]
    exact ⟨fun e => e.symm ▸ ⟨hd,dvd_zero _⟩,fun h => Nat.eq_zero_of_dvd_of_lt h.2 h.1⟩
  | succ k ih =>
    rw [bands,Nat.testBit_or, Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_iff,Nat.shiftLeft_eq,ih,ih,pow_succ,← mul_assoc]
    have hdv : d ∣ d*2^k := dvd_mul_right _ _
    constructor
    · rintro (⟨a,b⟩|⟨a,b,c⟩)
      · exact ⟨by omega,b⟩
      · exact ⟨by omega,by simpa [Nat.sub_add_cancel a] using Nat.dvd_add c hdv⟩
    · rintro ⟨a,b⟩
      by_cases h : j < d*2^k
      · exact Or.inl ⟨h,b⟩
      · exact Or.inr ⟨by omega,by omega,Nat.dvd_sub b hdv⟩

lemma stripeFor_bit {d S x : ℕ} (hd : 0 < d) (hx : x < S+d) :
    (stripeFor S d).testBit x = true ↔ d ∣ x := by
  rw [stripeFor,bands_bit hd,and_iff_right_iff_imp]
  intro
  have h := Nat.lt_log2_self (n:=S/d+1)
  have h' := Nat.mul_le_mul_left d h
  rw [Nat.mul_succ,Nat.mul_succ] at h'
  exact hx.trans_le (by have := Nat.lt_mul_div_succ S hd; rw [Nat.mul_succ] at this; omega)

/-- A word stores a prime and the inverse of the stride modulo that prime. -/
def composites (ps : List ℕ) (a S r : ℕ) : ℕ :=
  ps.foldl (fun (B c : ℕ) =>
    let p := c%65536
    let v := c/65536
    let M := stripeFor S p >>> ((a + r*v)%p)
    B ||| M) 0

def correct (ps : List ℕ) (D : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → 5 ≤ p → p < D → ∃ c ∈ ps, p=c%65536) ∧
  (∀ c ∈ ps, 5 ≤ c%65536 ∧ c%65536 < D ∧ 162*(c/65536) ≡ 1 [MOD c%65536])

lemma progression {p v : ℕ} (he : 162*v ≡ 1 [MOD p]) (a r i : ℕ) :
    p ∣ (a+r*v)%p+i ↔ p ∣ 162*(a+i)+r := by
  have m : p ∣ (a+r*v)%p+i ↔ p ∣ a+r*v+i := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod,Nat.dvd_iff_mod_eq_zero]
  rw [m]
  have hm : 162*(a+r*v+i) ≡ 162*(a+i)+r [MOD p] := by
    convert (he.mul_left r).add_left (162*(a+i)) using 1 <;> ring
  have hn : (162*(a+i)+r)*v ≡ a+r*v+i [MOD p] := by
    convert (he.mul_left (a+i)).add_right (r*v) using 1 <;> ring
  constructor
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right h 162)))
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (hn.symm.trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left h v)))

lemma nonsmall {a i r p : ℕ} (hr : r%6=1 ∨ r%6=5) (hp : Nat.Prime p)
    (hd : p ∣ 162*(a+i)+r) : 5 ≤ p := by
  have := hp.two_le
  have h : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  by_contra! e
  have h' : p = 2 ∨ p = 3 := by omega
  rcases h' with rfl|rfl <;> omega

theorem comp_spec {ps : List ℕ} {a S i r : ℕ} (hc : correct ps 21000)
    (ha : 21000 ≤ r)
    (hr : r%6=1 ∨ r%6=5) (hi : i < S) :
    (composites ps a S r).testBit i = false ↔ rough (162*(a+i)+r) := by
  have aux (l : List ℕ) (hl : ∀ c ∈ l, 5 ≤ c%65536 ∧ c%65536 < 21000 ∧
      162*(c/65536) ≡ 1 [MOD c%65536]) (B : ℕ) :
      (l.foldl (fun (B c : ℕ) =>
        let p := c%65536
        let v := c/65536
        let M := stripeFor S p >>> ((a + r*v)%p)
        B ||| M) B).testBit i = false ↔
      B.testBit i = false ∧ ∀ c ∈ l, ¬ c%65536 ∣ 162*(a+i)+r := by
    induction l generalizing B with
    | nil => simp
    | cons c l ih =>
      obtain ⟨h5,_,he⟩ := hl c List.mem_cons_self
      have hp : 0 < c % 65536 := by omega
      have hs := Nat.mod_lt (a+r*(c/65536)) hp
      have hit : ((stripeFor S (c%65536)) >>> ((a+r*(c/65536))%(c%65536))).testBit i = true ↔
          c%65536 ∣ 162*(a+i)+r := by
        rw [Nat.testBit_shiftRight,stripeFor_bit hp (by omega),progression he]
      rw [List.foldl_cons,ih (by exact fun z hz => hl z (List.mem_cons_of_mem c hz)),
        List.forall_mem_cons,Nat.testBit_or,Bool.or_eq_false_iff,← hit]
      simp [and_assoc]
  unfold composites
  rw [aux ps hc.2, Nat.zero_testBit,eq_self,true_and]
  constructor
  · intro hn
    unfold rough
    by_contra! h
    have hlow : 2 ≤ 162*(a+i)+r := by omega
    have hp := Nat.minFac_prime (show 162*(a+i)+r ≠ 1 by omega)
    have hdiv := Nat.minFac_dvd (162*(a+i)+r)

    obtain ⟨c,hm,he⟩ := hc.1 _ hp (nonsmall hr hp hdiv) h
    exact hn c hm (he ▸ hdiv)
  · intro h c hm hv
    obtain ⟨h5,hD,_⟩ := hc.2 c hm
    exact hD.not_ge (h.trans (Nat.minFac_le_of_dvd (by omega) hv))

def primeBits (ps : List ℕ) (a S r : ℕ) : ℕ :=
  let m := 2^S-1
  m ^^^ (m &&& composites ps a S r)

lemma bits_spec {ps : List ℕ} {a S i r : ℕ} (hc : correct ps 21000)
    (ha : 21000 ≤ r)
    (hr : r%6=1 ∨ r%6=5) (hi : i < S) :
    (primeBits ps a S r).testBit i = true ↔ rough (162*(a+i)+r) := by
  simp only [primeBits,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_two_pow_sub_one,
    decide_eq_true hi,Bool.true_and,Bool.true_xor,Bool.not_eq_true']
  exact comp_spec hc ha hr hi
def pop (b n : ℕ) : ℕ :=
  let x := b % 2^n
  let L := n/16+1
  let mask := ((2^16)^L - 1) / (2^16 - 1)
  ((List.range 16).map (fun r => ((x >>> r) &&& mask) % 65535)).sum

lemma pop_spec {b n S : ℕ} {p : ℕ → Prop} [DecidablePred p] (hS : S ≤ 1000000)
    (hn : n ≤ S) (hb : ∀ i < S, b.testBit i = true ↔ p i) :
    pop b n = Nat.count p n := by
  unfold pop
  rw [columns _ _ (by omega),Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,Nat.testBit_mod_two_pow,
    Bool.and_eq_true,decide_eq_true_iff]
  by_cases hi : i < n
  · rw [hb i (hi.trans_le hn)]
    simp [hi,show i < 16*(n/16+1) by omega]
  · simp [hi]

def hits (ps : List ℕ) : ℕ := ps.foldl (fun m c => m ||| (1 <<< (c%65536))) 12

lemma hits_spec {ps : List ℕ} {i : ℕ} (hi : 5 ≤ i)
    (hv : (hits ps).testBit i=true) : ∃ c ∈ ps, i=c%65536 := by
  have aux (l : List ℕ) (m : ℕ) (h : (l.foldl (fun m c => m ||| (1 <<< (c%65536))) m).testBit i=true) :
      m.testBit i=true ∨ ∃ c ∈ l, i=c%65536 := by
    induction l generalizing m with
    | nil => exact Or.inl h
    | cons c l ih =>
      rcases ih _ h with hm|⟨j,hj,he⟩
      · rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
          decide_eq_true_iff,Nat.testBit_one_eq_true_iff_self_eq_zero] at hm
        rcases hm with hm|⟨h₁,h₂⟩
        · exact Or.inl hm
        · exact Or.inr ⟨c,List.mem_cons_self,by omega⟩
      · exact Or.inr ⟨j,List.mem_cons_of_mem c hj,he⟩
  apply (aux ps 12 hv).resolve_left
  have hl : 12 < 2^i := lt_of_lt_of_le (by decide : 12 < 2^5)
    (Nat.pow_le_pow_right (by decide) hi)
  rw [Nat.testBit_eq_false_of_lt hl]
  decide

def basic (D : ℕ) : ℕ :=
  (List.range' 2 254).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)

lemma supply_ok {ps : List ℕ} {D : ℕ} (hl : D ≤ 65536) (hp : basic D = hits ps)
    (hv : ps.all (fun c => decide (5 ≤ c%65536 ∧ c%65536 < D ∧
      162*(c/65536) % (c%65536) = 1)) = true) : correct ps D := by
  constructor
  · intro p h h5 hD
    apply hits_spec h5
    rw [← hp]
    unfold basic
    apply (bit_sieve D (List.range' 2 254) _ _ hD).mpr h
    · intro q hq hsq
      have ht := hq.two_le
      have hx : q < 256 := by nlinarith
      exact List.mem_range'.mpr ⟨q-2, by omega, by omega⟩
    · intro q hq
      obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hq
      omega
  · intro c hc
    obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true (List.all_eq_true.mp hv c hc)
    exact ⟨h₁,h₂,h₃.trans (Nat.mod_eq_of_lt (by omega : 1 < c%65536)).symm⟩

/-- Field zero is least significant. The width is measured in bits. -/
def unpack (data width i : ℕ) := (data >>> (width*i)) % 2^width

def supplyList (data n : ℕ) := (List.range n).map (unpack data 32)

private def ds := supplyList 0x331a51f73d3751f54f5c51e326ea51df3c1b51d327e351cb17b851c1038851b930e451a7512251a3008151a11db751974900518f068b518929be5179159e517123a0514924a051471b92513511885125128851230381511709825111448b510d3387510b0b815107207e50fb477150ef486f50ed2f6f50e3187350d5365b50c92d5750b70e6f50a14e22509f1b5b5093116550834a025077087150711d4150534ccf50470671504538f7503f2918503534f250290279501d41c4501b240e50030e524fff4d854ffd172b4fdb21064fd908604fcf007e4fbb1ffc4fb70c4c4faf474d4fa94c344fa518114f9134874f8735814f8505664f8102744f7b2ba74f753b534f6d1de64f6722cb4f630f2c4f49111f4f3f084f4f2d32524f25007d4f1945c44f0946bc4f0738114efb14f24ee940ba4ed72c464ed131214ecd22844ec125694eb5495b4eb319be4eaf26584ea111f44e9b20804e9548434e91083e4e8b42674e854dfd4e7945354e67064a4e5f3d674e53281f4e4f05504e3d026a4e3740354e3530bc4e2b23334e1d0dfb4e194bae4e171a7f4e0b0eee4e0510d94dfb11cf4df9035e4ded31844de14d5c4dd742c34dcf0c014dc93bf44db33ce84db105454d9b02654d952b904d8d139e4d831d2f4d8119544d6b38da4d6510b64d591ffa4d5141554d41007a4d331ef84d2f1c1a4d290be84d2706304d1b3c694d0f3e484d0533cd4cfd02604cf33f2b4cf12ff24ce713754ce147964ccd0ae04c994c1a4c931eb74c8d44784c7f06234c7936454c73171c4c6714464c61052f4c57280d4c5529ea4c4b0da44c3324354c2d37ec4c2135164c1b10704c1516114c0f1f744c0d03494c0708ea4c010ac94bf74b794bf141224be91ba44be50bb64be342f94bdf43e74bdd48924bd93b6b4bcb141b4bbf32054bbb05244bb527b84bb33e214bad18b54b8524cd4b7715e24b6d03424b652fe84b591e354b491b694b4343564b3b2c184b3126804b253cbf4b1f05194b1302514b0d3d9c4b0b29384b070d6a4aef489d4aed0e534adb247e4ad544c54ac5033b4ac32cb94ab12bb94a8f39834a893a6d4a8716894a813c3c4a7d024c4a6b378b4a5d1bfe4a57453a4a45184b4a410e344a3944304a2307c74a1d2c584a0f3f814a03390649e739ee49e525da49e1165849df31ac49d31bc149b50d3049ab0e1549972eb349732bf7496d48f549691d72496341a34955388949451627493d136f49372664492b2913491f3699491920eb490d22b44903359948f7239148ef152648e50a5648cd0b3948b938f048a115f6489b3ab348972d2f48791fbe486d20a2486b17ac485b1890485935224855108248474271483d3d0d48313de0481d1a4248193f9f481305c8480b2a3d4807378f480124e147fb306547ed3b0347e1277b47dd1f7747cb458c47c3221a47bf0db847b1105d47a5031847990a2847892ad44787471247831caf477d3f1047713ff0476f37f2475d12ee47512f18474d2ff8474b280247392c6547351204472f1f3047290cbc4723174247170d99470f0f584705414746f92a7346e5007046df19cc46d50aee46d33e8146cf43ba46c905ae46c7392a46b12f8b46a939f9469d11db468d1a90468b0c9f46814452467f2180467b41b04679146a465d09fa46452a124643006f463d1c2d463919914633431f462705a14625153246132e42460904c1460324bb4601267045f7274c45f5343c45ef1f7e45e3213345d930ac45c7143b45bb075045af082c45ad09e345a30abc458f28c1457f3154457d3675457704b645612617455526f14553118945491f35454116a3453132cf452b3f88451302fc45112be24505448e44fb006d44f930e144db351e44d7124244c904ab44bf241144bd2ad144ad334a44ab19d944a51e1444a1166e448f2fca448302f5446f39d7446543ed44591b6a44533a9e44510a8a444b3d1b4445057a443f2803443b371e44292d014423021a44172a6c440b32d144090c2b43f93f5443f1163943ed170f43eb31e143e72f5943e13e5e43cf07f343c7099e43bd006b43b53a1343af0a7143a93bb643a534244393229c438d146e438b2a0743690c0e43573ebd434f0e8643390f5a4337137f4333070c432707e043252aad431f1ae8430f0a58430733a742f111c142e32cfd42dd021042d3258542cb31df42c50bf142b52e77429d0e6342971350429102e0428906fb428507cd42832a46427d420a42733a9842613f7d425b26e642552f154253359542433656422f252a42293166422310bc421f1cf84219159a4207166a4205202c41f90f1041f3132141ef02d941e71a6641cb3a0941bf3ad741bd054641b7337b41ab2268419318a8417b1cb141771f18416b156541652d95415907a7413f372a413b09424135270a41330a0d412105394115262841113230410b32fc41092aea40f92bb640f7354c40eb307440df106a40db2f8e40bd2d2440b70dfa40b11abe40a902cb40a326a9409119e440872dbc406d327d406713794061340c405d234f404524194043280e403f1ced40313e30402b3bca402514fb40212f17401b06b73ffd09143ff13f863feb00653fe909db3fdd3d113fd3256a3fcd13483fbf21693fad1bdc3f910b603f8b158e3f7d2ea03f7912653f671a383f6502bd3f5f076e3f5936463f4117083f3d09c23f3b37cd3f3704483f0d21143f0b23633eff1b953eef3cf63ee73a9c3ee115573edb2e293ed70e573ec912363ec519f53ec339b63ebf02b63ebd06953eb919213ea12c633e8731003e8132833e7701ed3e6533383e632e903e571d973e410be73e332b603e2f0d6e3e2912073e2339213e1d347d3e1127753e0f25253e093da33e0536af3df328d33dcf04323dc932b33dc122ad3dbb2e173db5173a3daf1b073dab396e3d9d14e93d970bc83d910e0d3d85388c3d7b02a83d7906733d7507353d7333f43d6f2b7d3d432f423d3f12843d37317d3d3328683d2d01e33d21322e3d1f21923d1b22523d1916fd3d0d0aec3d0313f23cf72cc43cf111a93cdf192c3cdd07223cd108a13cc700603cbf161c3cb504de3ca71f0b3c9728bb3c89041c3c852d253c7116c03c6b1b373c651cb03c5b147b3c532c4d3c4f0d053c43029a3c3526403c293bc03c1f338f3c1709453c1135023c0d23303c012a973bff1eb83bf504113be31f6b3be120e03bd7254b3bd10f223bcb1aee3bc31c633bb937a93bb72bd63bad299c3ba71d163ba50d9e3b9f114b3b9b32593b8923a13b81005e3b7b15a63b7122d13b5f2dcb3b591e653b5327e13b45309f3b392c333b2d19eb3b231aa53b2139483b1b13533b111cc73b030d793afd36383af306e93aeb25723ae5085c3ae1179b3ad509133acd2d4e3ab70f923aa926bc3aa50ed03a8738ab3a7913d63a6d0b2d3a6728ba3a630d543a5b35a33a51061e3a4b31ee3a3108fa3a2b33553a2704aa3a1f2cd13a152d873a1326513a031e6c39fb208b39ef241c39eb0ea739e51a1339dd12e939cd1c2939bf0c7939bb17dd39b3350e39af06c339a724a439a1227e399b005b39951719399114f5398b337a3983049d397d21b43979115e396b03e5395b2030394d158f39411916393d354d392f1368392929fa39250aef39231bda391d30353901243d38ff323738e332e938e1366838dd215538d7285838d52c8938cf112d38c92de838c51dc238b7235238a7198138991ae2388f2767387d106038711757386f05eb38652fac385f21bc385737fa3853304d384b147f384731a8384120f6383527e538330ee638211eca380b22ed3805193837f70a0437f3363737f10ab137df0c1037d5334f37c9165637ab2fc237a9089637a32add378d0ebb377f03c43775295d37610e03375d359a374f33883749121537452895373f2e9a371b2f37370714093703087d3701349736f72b0c36e9109a36e31cc336d101b136cd0dda36bb149b36b909ca36af34fd36ad0c76368f0fd3368b3617366d0056366b13ce366130a53659045c36531fd9364f268c364d0e65363b23cf36372479363503ae36311e693623185d361119ae3607325a36050ba735ef164b35e705a735dd223a35d52e2135c3139335bf084b35bd301435b71b7a35a12b59359b0e3a359903a3358f1c19358d1e0e35812159357d27f2357b0d883577176c35711814356f196135651a00355130fb35410596353b21d335331fd7352d1358351d2edd351725a635091b2734ff239f34f11d0d34e113e434d3097334c911e734bb19b134af0f4634a50246349d062b3497216c34911f76348b151134810435346d1ebc3469286c34632a5334570de43455019d344527003437110c341b11b0341909f734132450340f158234012fd133fd2bed33f1075f33eb2dbf33d3042833cb27ef33c10fa533b922c533ad019833a32a6333a131ec3383187a337f10d7337925cb33731913336b0b1b3367153f335f2f3c335b1eb433470051334107e733352dd0332f30f5332b1dfe3325037733071ca232f9260e32f3132d32ed165032e9255432d109b932cf236e32cb18c432c9023132b7055232b32adb32ad073132a70050329f2b6a32992d3f328d2793327b19db32770f4332750d63326f214d326b1a7032632959325d1ba93259106d323522fd32290e8a321d2e123217022a32151fd0320931b031ff2adf31f72c1231ed267831db198831d5217e31c7036131c31efb31b112b331a908e2319f1793319910d431910b4e317f0223317305cc316d1f6931671d913161310f315d2b83314b2f24314503f4314325fb313927c4312d2077312703563121284f31190c693109157b310308c530fd2f7830fb109d30ef221b30e50a8f30df143330d7021c30d105b930cb294030c71d3030bf004d30b92af430a92e8930a32616309518e23091200c30851971307d017f30791b3630710c40306708a8305b2edb305916f930550b04303b0dfd303705a630291e9b30231180300d2dee3001220e2ff925012ff50e7f2fed0cb72fe703402fdd191c2fdb1a452fd11adb2fcf11fc2fc316ac2fb3102f2fab091e2fa5282e2f831e342f8106be2f7d004b2f7528b32f6f219b2f5725182f51183c2f4d0e4e2f4b0c8c2f451f362f411d672f2923382f27165f2f110f642f0b0ff82f09228a2f0502072eeb04ec2ee7004a2ed328282ecd29472ec329d92ec11b652eb724072eb125b82ea50c612ea31f5d2e9d18722e9701702e9322bf2e8511822e7f14f12e7916122e6f169b2e5b0a032e57271c2e3f06902e391bac2e372dea2e3312872e2d071f2e2529482e1f03b32e19241a2e0d0dec2e0725352e030c362e010b9c2ddf08342dd30efa2dc70f8a2dc509e02db50a702db329ff2da9055a2da126932d9d27122d8920422d710dbb2d6524b22d6125312d4d18e12d491c382d4311082d3b21252d1f08a22d1d296a2d0705472cff2ca82cef12052ce910592ce306ed2ce128262cdb1fcf2ccf22902ccb1e162cb703092cb301612cad21542c9f14162c9329812c870f1c2c811f042c77125e2c6925812c591c312c57101e2c4127952c392a4c2c3519e92c2f169d2c231d1f2c17171e2c0f24272c0920db2bfd0b212bf913432bf32a902beb14de2be70a012bcd04972bbd00452ba911832ba525712ba3267c2b9927042b97198a2b8d23292b7b02f32b6f16c92b6d01572b6910512b5513842b4f07c02b4b0e262b3f0eae2b3d1e222b3315102b310c852b271b632b1306a22afb29162af1192b2aeb219f2ae30cf72add02e82acd231d2ac51aa42abb1fe92ab90df12a9d1f492a9709312a8b09b72a8911952a8323e62a7306062a6d19662a6b00432a65245b2a5f255e2a55287b2a4f1c622a2f014d2a2517a82a1d0aa62a1313f72a01080729f3147229ed090e29e90c2729e3046429d704e829d5004229c310c029bf035829ab186d29a7201f29a11551299b1b73298f15ca2987014829831ef729750f9a296f12a9296907692965268e295d08eb2947110f293f28e229230041292124402911180e29051d1d29030c6428f71b0828ed218e28df167228db16f228d9197528d5277f28c1135d28bd25f728bb0bc9289f01c12897284128810ebc2875033e28671caa28611f25285d1fa3285b209a28511b1b2849013e283f2109283d1e052831072f282126e2281f1310281b0d9b281307aa280d1385280708a5280304af27ef17e227e3062527d1033127c5175027c11f2427b90c0227b3201727af1aae27a70139279d2084279b163c27950712277f24c927770ce827731cf6276d078b276b08fe275f242d275501b32753049c274d0fbc273721a427351e2b27191ea52717156726f5184626ef06f526dd243226d51c7f26cb076c26c912e726c3239826b3040f26ad1720269f265e269b0e0b268f24d92683031726811b51267b0ba0266f0a322669195c2665012f2659150e26531c9a264b113c263f06d8263b122926351c082629074d26270fc0261501a5260f03fe260b2027260525bd25f9003c25f7243e25e11ade25d9135f25cf0b6f25cd029025bd14b525b1177c25ab107d259f10f3259d246e259711dc25930c49258d1a2925810f7d25732003254f0d95254b215a254302fd253d1d2825311e0b2527137725191e7025131ba825070def250110aa24fb069e24f723d124f519b824df11fa24dd07f624d9086a24d721d924cd019724cb045024c5053724bb247b24b50eb824af20c924a102f0249b1d882485181b247f188d247d027a24791475246b16b224670db2245f21d6244d1aa3244306f024411947243d0190242905202419159c24171eed240b058f240502e323f9198523f31bba23ef1d0523e317b023dd12cd23d5141a23c9164d23c5090c23bf229723b110f523ad0baa23a707b023950a51238f03ba23830e36236b0576236321d2235914b72353191223510aab234502642335127823330116232f1351232913bf232710a8230b20a823090be32303110d22f70a2222ed018222e503a922e11d7a22db1eaa22bd213722b70a7a22a31bff229f0930229d1223229112f822871364228519c4227f0f1a22750f862273201122670b40226307d6224f09f3224b1cf12239147922310036222b1d4c22250c6e22211e1b221b13f9220f1a432209116d2203090521fb16d921f5024e21f11bd721e9129f21e5194b21dd0cbe21d7100e21c70b0b21c1178321b5106f21b3074721af017421a11c682197155a21950d732185052b217d200121730a18215f1af9215b08da21590243214f0107214912ae21410c812135171221130724210d016d20ff037620fb04ad20ef13b720ed003420e70d3220e3194920c519af20c31a7620b915ff20b1112420ab11ed20a105d320890aa1207d17d9207707672069096620650d6520631dc6205f148c20510496204d201420471cd220330295202d12dc202916d320271074201d09b6201b152e201111941fff08161ff30e621feb05b61fe70f271fe106171fd3015f1fbb03b81fb514251faf1f731fa51b201f9d0b821f9904e01f971c411f9116601f8510211f7b19701f75107a1f6707ed1f510db71f4b0e191f490a371f391c9c1f1b1a441f0f13be1f0d00311f010c6f1efd0b471ef71bb01eef15ed1ee318321edd14b81ecb02171ec710251ec500f31ec110e21ebb0b8d1ead1daf1ea10a621e9505d91e8f0ee41e8903921e7119bb1e6d1ac11e4f1b1f1e4d1cfa1e4917551e3d08031e2f13ed1e2b020c1e2510e71e1712c01e130b501e0b0d291e07055f1e011bf01df909cd1df506d31de10c591ddb1b721dd7043a1dc5197f1db70ad11db31c5f1da702611da515071d9f17341d990f281d9513821d8913de1d8700e91d7d18341d7b108c1d75125b1d710b131d690d3e1d631c751d5d09981d53059b1d4b06521d4106ae1d3f0c161d391add1d3504231d2311711d21002e1d1b19fd1d09165b1cf90ed51cf301f61ce107491cc90da61cb71ac21cb513fb1ca50df71ca3084c1c9902ff1c8d03591c8b040c1c8118691c7316361c5508901c4f16e11c4b12ac1c450ed11c3d0f7e1c3311911c2d150a1c2b07201c271b3b1c191a2b1c1314981c09081d1bf701351bef1bad1bd9002c1bd717de1bd118db1bc5023a1bbf07571ba701e01b9d0f251b910a5c1b830c0d1b7f0d0c1b73094f1b6b053e1b65063f1b5907ee1b55191e1b4f03331b4711541b41104e1b3b1b0c1b370ae91b3117531b2f17f61b25184a1b23072c1b05122a1aff01d51afb16201af306ce1ae304ce1ad71a011ad518fd1acf09181ac905c61ab90b0a1ab118891aad01271aab02cc1aa7002a1a9309aa1a8904181a8719581a7d02201a7b0d891a6b07fd1a69159b1a510e731a4d09e21a3f04b11a350c721a2f18661a2d13331a2305001a2105a31a1707901a1102bb1a05030d1a03108619fd0a6719ed18bd19db13ea19cf07cc19c70d7d19b500cb19b10e1a19ab0e6a19a9132619a30b3819990b8819970494199312bc19810c6c1979101f195b1929195115b21949093419450ec7193311e219311095191b01b41915065318fd0b3f18f50bd818eb082518e5124518df115518d90c1d18d705ab18d116ca18c7029918c10fb818b90eca18b3002718ad152718a715ba189d1606189b116f188f0c90188513cf187f0680187d107618770cd318710d6818670aaa1855178d184d0b8b184907f0184304a3183b10e418370bce183502d4181d036b181309a4180703b417ff16ec17f501ec17f3127317e9073917e1100917d500bc17cb138717c90ece17bf060117b90a6317b3160a17a50805179f1157179b107317950561178d02c1177b13d8177714111763039b175d0bea17410f9c1733130217270cb617230a64170f1653170910e016f9046516f704f416ed053c16eb097816e5150b16e1026616db02ae16d90e8316d3033d16cf092216c3084816bd145316b501d216af101616a90b97169f05ff16970ee9169305af167509d5166f0a1b166d04031669044616550ae1164f0676164500f6163d0255163912c6163300231625080d161b03691619137e161513c21613151b160f0cec16090fa3160711c315f7105015d7098e15cd151915c50a5715c1071c15bb0ff215b500ef159b02441597123d15910db5158f0022158308a0157f1270157d01b8156b0c8d15670f30156510c1155f0172154900a81543117315410bab153d0d3a15370947152b0989152903c915250a0a151f07291517040815110a43150b04cd15050c8414e714c214e3033714d513e514cb104214bd064414b7057e14b100a314a110ee149f0b92149907bd148d06f214750f04147103e9146f0e3e146b12b71459112b144d0c231445081e143b031e143311d1142f0e4a14210fc3141b009e13ff0af913f90c7013f3050b13ed078013eb134213df128013d9067d13d5044513c3082913bb024f13af1380139f001f139d0721139303051391117e138b12af13870b7013810f08137b0528136d0cd213690d0e13670099135d0aa013570e6c134f074313490872134508ae134311e913370e16132d0d5c132707e61319023c130d0c19130712df12fd0b1112df05b112d10f3412cd014612c109d612bf0f5f12b90a4712b50a8112b30ba612af08d61297064d128f0439127d055c127910f8127300cc12710b00125f0fb91253105c1247017712410e0e1237095212310eb1122b04d212290c341223013b121f0981121d0b41120d033811fb088911f505de11ef036d11e7052d11d7106311d10f0711c50b4b11c302ba11ab0f9511a70fcb11a510de11a10a53119b054f118d0b9111830bc7118109cb116f0d011169068c1163079d115f031b11590cb11147034e114503ef113900be112d02031127001b11150635110b0f061105015d10fd0d1410f30d4810f10dab10e70a7710c9064f10c1078a10bb07ef10b10f8d10af0c3a10a5032f10a3081a109d04cf109306da109101bc108701f010850257107b09dd1079001a107305fa10690c9710510abb103f0aed103d011a10390915102b0c0f1025041510210612101f07a2100f0bc310030b270ffd07cb0ffb06970fef00b00fe902400fd90fba0fd300190fd10f0d0fbb09360fb50b250fb30c4a0fad04bc0fa70ca50fa304260fa1082d0f9503ec0f7f0e5f0f6b050a0f670ab60f5b077c0f5903800f5304710f4f06540f4d00a90f47019a0f430f190f310d020f2905840f2501360f170b9d0f0d0bcb0f0b07b30f070a130ef900760eef0c410eed05980edb06af0ed502a70ed105030ec30a450eb9072d0eb7035b0eb10c5a0e9b02120e950e780e8f0c770e870cca0e7d01290e7508780e710b200e6b03d00e5d097a0e5909a60e570bbc0e4b039a0e3b063a0e35028a0e2f0d310e2704cc0e210a5e0e1d09d40e1705ce0e0901780dff01a40dfd01fb0df305940de70bec0de50c3b0ddb0d3c0dd5011c0dd309cc0dcd0aa30dc90acd0dc70b1c0dbd090f0db7006c0dab07a90da3026d0d8d0d200d8b066e0d870c9a0d85046b0d8102940d7903e40d69087a0d5507f80d4f04d30d3f020b0d3d07ba0d2d09590d2b06ba0d2103f80d1f08cc0d1300e30d0f07260d03074e0d0109b20cfb03480cf705ac0cf102500ceb06210ce50c030ce303b50cc701560cbb017e0cb90abf0cb508130cb304980c9d0b430c950c060c9108e60c8909cf0c83034f0c7708390c7300d80c6d06cd0c6106f30c5f07b40c5b0b6c0c4108810c3105f10c2f03860c2507ac0c1107360c0b0bf40c07045d0bfb0a8e0bf506fc0be909500be106140bdd07f20bcf00cd0bcb09a80bc3074f0bb908c00bb703cc0b9b03f00b9902370b9305a20b8d027e0b89007f0b7b07450b6f0b530b6509c00b5d01c00b570a210b51069d0b4708d10b3f07850b2d00c20b2900580b23063d0b1b08470b1502cd0b110aac0b03080b0af302180af1079f0aed025b0ae7027d0ae500780ad909240acf00110ac1044f0abd01a70ab50a350aab00db0aa908320a9f056e0a9903340a97088d0a9307180a8b05850a8500530a81089e0a7f05c20a7b06850a7502a40a6f04b00a6701dc0a630a0f0a6103620a5705040a49043c0a3d09670a3901320a310a110a2100100a1f018e0a1307b509fd051b09f7030309f502a309ef068d09eb053009e3056909d9044909c701da09ad06bd09a9021509a303f9099b011f098f06100989015a0985081f097701750971086e096b06a7095f0754095904c809550787094f0278094d0622094900a10943052c093506dc092f0252092b04020925041e092308d5091d064c09070466090503b608f9083d08f500f008ef078908e9055108e108cf08dd000e08db07c308cb00b408c3052108bf063408bd070408ad05d108a50486089f0044089b03bb088302c30871019c086901cf085f01e9085d026c085907a80853005c0851012c084104f0083f0709083307340829074c082707c9082300a70821065608150270080f054c0805068a07f704f107ed05ea07eb037407e1016807db074b07d3028e07cf02a607cd05b807c9056a07c301c407bb033007b50115079f048f079d02c0078d012a078b054e077905d70773023f076d04f70761003a07570605075504050751041b074f048c074b01d7074506fe0737054107270379071f02ed071300bd070900fe06fd042e06fb06ec06f702c906f1069306df040406d9054406d3037c06cd01cc06c5007506bb038706b903c006ad01ae06a3027f06a102e6069d04ca0685013f06830488067f0166067900c0066500e7065b064b0655000a06530568064d024a064900f806470599064105f8063d04d9062f0329062b01a10623040b061f0332061704fb06110353060d03c20607029f05fb05c405f3020105e702db05db015505d501b005d1026705cf055405cb004005c904dc05bf05aa05b3024705ad04dd05ab020f05a70508059f007305990346059503f50593044a058f01760581005f0577035d05650205055d02680557052705510181052f04bf052900390527033f051b00b90517030b0515050905110206050b0452050900c60503046904ff047704fd03db04eb03f204e1005404d5002604cf03f104cd02af04c7038d04c1013304bd00d704b1045804a9019304a300e2049d00fd049301e1048b007904810087047f01c504690199046303da045d00590455030f044f035c044902300445014a0443036f043f0021042d0248042702540425010a041b018b041900ba040f01eb040903c1040702ee03fd00c303fb01ee03f500da03f1039503e5006803df027103d7024903d1000603cb018403c7035503b9004c03b3029c03ad02d303a9011903a1025f039701de038f001c038b014e037701830373018d0371009d036d0125035f0277035b00a4035902530355015b03470057033d0061033b02b80337020a03350326032b00050329007b031d02f10313025e0305018a030100ca02f901f402f5003302ef026202e7019602e301c902dd00b802d7014402cf015102c500ee02bd01e202b3009c02ab011802a5026b02a1022f029501a302930187028d000402870102028302260281022d0277016b026b01b6026901d902650137025f01e60259009f0257018f02510134024b013d02410164023b01a9023900d4023300fb022d0104022300b1021d0071020b00770209001601fd003b01f701a601f3012601eb01e401e7019b01df01a201d301bb01cf002501cd010c01c9016001c1008601bb016301b7011e01b1012201af000d01a5015801a300ff01990097019100ae018d017901850165017f007c017b011201750100016f00520167009201610141015d000f015b011d0151002f014b0110013d0072013900300137010f013300d001250091011b0055011900e0011500b3010f00b5010d008a010700d30101008d00fb003d00f1005a00ef006900e9002900e500dc00e3006a00df009b00d3002b00c7002d00c5003800c1004f00bf001300b5001500b3006e00ad006400a700a200a3003f009d00370097001700950085008b000b0089005d00830062007f001e00710048006d0048006b00070067003500650003006100320059003e00530014004f0020004900200047000c0043001d003d0037003b001200350009002f001e002b00140029000800250009001f000c001d000100170002001300020011000b000d0007000b0001000700030005 2358
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem correct_ds : correct ds 21000 := by
  apply supply_ok (by decide) (by decide +kernel) (by decide +kernel)
end Wheel
open Wheel

private abbrev pred (i : ℕ) := rough (21000+162*i+61)
private def count := Nat.count pred

private lemma append (a n : ℕ) :
    count (a+n) = count a + Nat.count (fun i => pred (a+i)) n := by
  unfold count
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ pred (a+n), ih,
      Nat.count_succ (fun i => pred (a+i)) n, Nat.add_assoc]

private def window (a n : ℕ) := pop (primeBits ds a 400000 21061) n

private lemma shift {a n : ℕ} (h : n ≤ 400000) :
    count (a+n) = count a + window a n := by
  rw [append,window]
  congr 1
  symm
  apply pop_spec (S:=400000) (by decide) h
  intro i hi
  have e := bits_spec (a:=a) (r:=21061) correct_ds (by decide) (by decide) hi
  rw [show 162*(a+i)+21061=21000+162*(a+i)+61 by omega] at e
  exact e

private def windows : ℕ := 0x713ef3378e0520f86706f25305ceb5b26244f6bca223c7395adea1dbd4c06a28198d36b77bf24ada57cddb9c06af1ab6d8b9555d1ddaf63d81157f6b73e967584da06e10a53916368d3a1ca1d8bb4e12952d62df677745157bf7d6e90355d6c1128471d72915ec522759678c67433d60bfe9c517957ef808d4ddd5deec41f05155ae788344a555bb8cd777f55622384d7655160d35f29153823559c4e54d0e64291a15294a1aecdd54799688f4395098982fcf153c72b8e91314ebb72b947f53908147192d4db140c7de9d3664a4c32754d8d2075c8ed36038d372f54c489b02caa530f310e93ef4c30e39f590d2dca02e51fd4b2b6922c9bd2b3387752af4a862541d48d28a00e573514a10288c4f2d27b334791eb49bde4fe52c526994799091499a93e4cb3d263b728332b48f718274f7d2097af391f547a67099cb9d1d28900d3b94733021245f51c41747f21d45f2c338516d1742bd1123345b9ea4dc2f5168cba0918f4597b11bc15d1603e53d25945041951cf3d1388fea75cb43df25fec59d0bd2bbf723942642c3448850937891953f42009ec3c8a50725ecf34a141b379464ed505f0c0e91f5417149c8d605056d6157119413a65aa4c05040ede971df40cd0e8d42ad02852f2b52d404a2eea50dd00d1ab252733fe873a04f24ff1f4e3f54b3f86e33ad8b4fcc1ae5d3273eda730a4854fa92eb1b1f13e79b5d3c96cf9918bfb5013e444e3b42ccf8652adf36b3dd92bbfc54cf60ef4eb5953d43fc5f41bcf4bc0c7f2b33d19c231c8b4f2c165f30593c7bb128c55cf17080c129f3c47253dc2c4f01f36032753bddbab7e19cef22fb3530d3bbe2ecf45b4ee281fd92bb3b6aaa4acbbced80ee3b0773b21cd50c6e4ec5d42b31133ae36cbcca9ceae78e076473a9af0084734ea42589704f3a5ce85ec674e800a33b72f39f5b75544e4e68f9fd90e93999b269607ce614c2670c53970dbbbcd34e51f7b7d207392902eacf24e451d34517538eb9a97c63ce385c169213385ce4c3c8b4e14b12c137338021d014fa4dfdfef7f30737e3e4dc4034de757ccd0d7379364c6ce2cdcbcd1b132336f3371445ccdb7c79872bb36d5195acc7cdb05a77918536998c4949ecd8d7cec71c1362c1c5d4becd8613bf52bb360e76154f8cd774091f07d358df3b7d1acd61085f11a5357a439b43f4d5c20afb3e93521e5efd3a4d4609ae514334ca0528c4acd2d9f487059348f7b70477cd1eff367549344b54b7c82cd06b17db06b34112515c6eccf82cabd27933d70d2ec69ccf0f29dd2f333a6c38d553cce74097b17933764a97c29ccd8c035f12133595268d294cd1835fb0ef3332dd69515ccca50fcb097331f9c634b64cbe4ddc31db32efab8ed604cb2635770733299bf24519cc9a806b322d326065714f3cc90edd0f25d3230945e57b4c875f82b2ed31ee1d1fcc3cc76cbc1332331d1c988cabcc721272d28131a28422cd4cc618ac7f1db317cb0784584c51064312e1311e5de44b7cc3e3047925930e61053c704c327abb336530a4622740bcc11d643d3b93034a863483cc03db07d26730061fdec74cbff3bb0d2572ff3a6c7468cbfa96df702b2fce6e11ce1cbecb03490fb2fa04f85c41cbe371b2d0832f7b5f364af4bda3a9211172f5695574714bd1065971ab2f285599428cbc7c894528d2f0386ebd1fcbb31d49f1532e8349f9c74cb9c3f9631392e67ee8244b4b90dc72523b2e15dca5c4bcb80f17731d52df18e92441cb759687f1a32dcd564f41a4b6ece1f918b2da92e8f48acb63836871512d731c7ec634b58495a12dd2d4f13f6c094b48969272c32d196040c764b441a4c70b92d07653ac80cb3b1cdbf42d2cadb9fecc14b26f8e8f1eb2c6680fb5384b1769e952b72c4bfb7750dcb0a21df94c72c1faddec7dcb037984506f2c05146c4a4caefa6f2749d2bb5b1f142acae6d8ff11792b89b18a4bacae02e0631852b6f33dcc3b4ad75f1491a92b54b0d84f34ad0c6a0b1532b3a72f2c27cac17f4870bd2afd4032c3a4abd1d5452392aebb427ccd4ab235e1d0b32aaead5e445caa74cc6f3932a946360c35caa2ea90d0b32a7a39ee47a4a9c659fd1cf2a690edd48eca981784f1192a4efe974344a91930231752a3d9fe8c45ca8d36cc91bd2a2c3114c174a86c6ea12e52a1292f1470ca7e299293dd29d6133c466ca73543ef10729b38243409ca6450efd2bd2988c1eacbdca5dde1f536f296eed27c40ca599944324b29555ebec6eca5337343211294441194794a4cc74f33352921e2de4524a443cfdd0ef29083f115154a3990a5303328ddb7c349bca354a79112b28c43026cfa4a2eedc8932f28b34423ca2ca2aac5ff1ef28a22cfc444ca2448ae91792888c2114ae4a200ef750852877c77fccd4a19b78971d3285e724ac9d4a1367fb51d9283cdab44754a0b0200f2b3282392e1c1aca06cadfd1b5280a43d54854a00769a543527cf5ebdc3549efae80928f27b648e4c88c9eb7accb191279d4173d2d49e53e5211ad278caf76c3449e117e2d271277c06e8c1449d48fe672352749efac53149d06b70f10927393b95459c9cc3e2872072728a1b5c7a49c81201d24f2717e7cecc449c1de78925526d5b81b47049b35d30917f26c5325847c49ab1ff7350526a45221c4cc9a4f50af1f3268b8f59437499ec34b902f2672f1e0c72c99aa994d1132641a39cc37c98e58ab961b2631313847c498a4393313f2620f41bdbdc984242a52ab26004544c2f497e0cf4331525f0049d488c977ec68b13125d786f44aac96dbc8450ed25aeec6c482c969b6bbb42b259ec49348fc965a43b5221258e5a1449c49618a67f26f2575e5e0458c95b76e5b1f32565c5fe4a3c9556a05715f254d7276d0549515765f0eb253d56f654bc94d502170712524fc8454049433c5a369b24fca63cc4a493d27b5b0d524dc52cec53c935124df0cf24cc6138419492f2015d09524ac5eaa45ec9271863b2f324945dbf4d1c9231953b179247438634c84917085f11112454279944f49110e49504d243c3996450490915e291552414812c413c90122ea342323ecbb3147048f934bdb3e323dcefb5473c8f54020d0fb23cd202f41ac8f14c30f10d23bd31e5c5f48eb5649732323a5738e46fc8e7686872b52395c2ae43748e374a1f1a12385fa42c1dc8d9accc71cf235ecec9c7948d5bd70121d232fb3a350648c9f3ecf14923200408c97c8c60ab9f0af23088b53456c8c02826b24d22f8abc742fc8bc3de6709522e16960c7248b46ebf508722c2138ac4548ac972fb231228b98cfc2548a0f3a5b0772274553f444c897484fd26b22554887c92c893680cf0a12245d365493c88f8b38304122271b79c3ec887dcbad12d2217c46648e488400a49051220842154bdc88021c7529321f8c94648cc87c4564145f21e95df5c7f4876864c748b21d26f98c844872b2e2122321c330b0c88486eda81111d21ac192fc0948635afcf05d216f072067dc859dbea70d1215838bec4c485429e65059214921ebc36c8505e45529b2139d504417c84c8b93108b212ab168c09c848c1ec50d9211b6c6bc56c844fba310f9210c73abc51c8413dc1740b20fd73234bfc839a9d931d120df1b31ce24835e41c90ef20d00eaad6ec830396a71df20a30916c38c826df7cb03b2093f36cccf48231ed5d18b207d56dfc46481d770dd099206e647ac884819bb8a30a1205f7e22cb14815fcfcf0dd20506655d84c80e7d5f90c520328949488480ac280328d202388ef474c80700a211112014a15142b48016d3f138f1ff6d4c5c2547f8241331b71fd9155dc4bc7f28e9272811fc2dae4c3147eed654d3391fb4075558447eb2a1250cb1fa55c8846c47e7811510fb1f969aabd16c7e3cc8692291f5b84ef46a47d51001142b1f4cdb33c41c7d1634674f91f3e27524d9c7cdb36eb31f1f2f7ec5c4f47ca09b9d1251f0afb9648a47bf1ce1723f1ef5362c4c2c7bb782070e71ee688d8483c7b7cba731571ed7e9cac7547b427c4f2071eb39524c5247ab15faf11d1ea519e64b4c7a771fd713f1e80a953d6a479e556212631e7215b4432c79ab96c917b1e63abe844b4795504dd7371e4e11234ed4791b374b2271e3f80404f2c78c51ddf15d1e29fd4c441c788b1efd1371e1438abc6fc78348e1105d1e05e6f9c33477faca734311df02b35c50477a3f67921b1de1e2c04d34776b02d71bf1dcc889f45547715538d0ef1dbe193cca5c76db74b51f91da8b02bc4dc768629173df1d9a632fc72c764d34a50951d8534da43ac75f8592b5571d76e590499475bef33128d1d68afc8425c75867ec31291d535fa8553c753134291d31d454e99c06c74f8a68f6fd1d371bbfd8d474a39ae111f1d1aae5d41e4744eac830ad1d0ca6a3c2bc73ddcce30e71cdb57fcc38c7335228b1911cc63085c9dc72fd172918b1cb8563346ec728d9a272f31c9c5eefcc0c72558c430cf1c8e5200445c721d53c905d1c79603bc62c71ae112b0851c64945fd764717674e32bd1c568a7ac6a4713e3b311551c4899eec86c70eb24dd2351c33bd3ace4470b35c6f0d71c1ed848c20c704405c51b51c0a1512ccec700cdcdb3051bfc40f5451c6fd57cc31b71bee77ecc65c6f9dfe4d2a91be095ef486c6f668cff0d11bcbf2e4c69c6f13fced0811bb7320a47146ec15f471fd1ba969c9c7146e8a34e51df1b9ba69d43246e5348ed1111b8e113ac3146e1ca3a31a91b797a6ec1fc6dca68c12851b6bd79546846d9402ff4f71b5e1ab9c0ec6d5ce64132d1b50737848cc6d0b68bd0bb1b3c136045fc6cd52be506d1b2e900f4d446c9ed25f2b11b20f5abc8c46c6855550951b1331eccd546c3158032ed1b05801d477c6bfab43d0431af7db08c7146bc443db23f1aea5cdfc4346b8e76ff0dd1adcc4f4ca346b5838e72611acf5a4645ec6b077c312531abb3938c3ec6ad150772d71aa6c4ff43546a8071e33551a99783544b46a4abb431791a8c0a594c2c69fad0c324f1a77fbcdc5dc69c4ec5b0e11a63dc0f45b4693ea5d11851a42468cd4e468ee93951611a34f1acc78c68b9337b1491a27a195444c6883b9e902d1a1a4c02c39c684e818f6a11a0d0d6c49a4681990192e319ffcb13482467e4504702f19f26604426c6794a86b05719d7e94f414c67453a5317119cab0e7cc7c670ff0c711919bd62e8c6bc66db9fb50cd19b055b8c1c4668c76e3803199c8994ce7c663d109b17f1988a0dfc89465edfca13351974e6bc431c659f3879421195aad135064651b609520b194069ad43dc64e7d20d1671933646a42ec64b3c6290e519265f7a5104647f5c4b43d19195599448c644b44a914f190c4f6143bc6416e21f0f518ff2c8842ec63e2888710318eb9fc043b46395185950718debe8641dc632d80e713318c4eac95acc62f9e09306f18b7ee414d8462c53f8b11f18aae748c0dc62921c2d18b1897a181447c622ae1d11dd187dcb39c65c61dd744514918641cf9c54c615d74f129f18511d89da24612ac81916d18445ffdc31460f846f70b31837a327c52460c4d411527182ad015c7246091e989125181e191744f4605f22d1075180b06e243646012d4b106b17fe3ce746ec5fdf8f3311717f1837646d45faca97312717e4d323c0ac5f79e5df26517cb7ed0c7c45f147edf07117b87c28cda45eaf699b06b17a58202c59c5e7cc30b48f1798e472cb845e4a4795261178c5a7442fc5e1834571ad177fba6ac28c5de5bc9507d17731648c3345db3168f08d1766816bc7845d80ff15123175a031044d45d4f15213b3174d770bcaac5d1cfd7b1d51740eaac41145ceaa8d122b173465e6cb4c5cb864151011727df05c0d45c8682ed13f171b7482c1dc5c54eaab293170f07fbc4445c2353613bf16f621de44945bbfa8d13b716e9bed1442c5b8daf4d09516dd4870c6dc5b5c1c7905d16d0c0a64e8c5b2a4fe107d16c461eb45dc5ae05ec10f116abe6bcc0dc5a96b5f70c9169954b4cb3c5a4cc82f1af168d1e3e42745a1c097f6fb1680e035426c59eb1bb5115166e7e6bc1a459a16b1314f16623c6bc47c5970ab0731b16561132c2245927405b2751643a39ac95458f64fad221163787ffc97458ad33c711d162535924bfc587bff5d37d1618eaa0c8c4584b9f2d1d9160cd01f465c581ae1071471600ba86443457eac26523b15f4ac2349bc57ba10c10a715e881c643e45789dc610d115dc5d08441c57590e0d26d15d03b18444c5710e7a31e315be4c77c1e456e0a56d33915b23542461456b04c453e515a62166474c56506f6f1eb158e308f427c55f13eab1d315765909552455c181c527b156a472a4304559121db063155e502a41cc556176bf3a11552695a48bc55324edd0f51540a105c3cc54eaa7cb0a11534c483440454a387b51131522f712cc145474092334d15170b75c5ac5444539312f150b1f1844a45414bccf08714ff57c144f453e5ee3f2e114f394cf41d453b6a07105114e1dd8642ec536fce971e514d6079e435c5340591107714ca2e7e43d4531164e919714be862942ac52e2bc8d21114b2ddb042d4529d045358114a16813460c526dc43112b1495955bc72c523efba10d114840b05458c51f8e4bd23b147850a2437451c9e96b0fb146ca84441cc519b40e905d146110654a94516cc5990a1145550864814513e2fd334d1449bdcf41c450f863af13114329148c6d450b3510d2e7142706f248ec50851e7725d141b76cc4a7c5056d9db105140a3fd847f4501205e707d13f9269f41744fcd3b0f0ef13ed8d2ac31c4f9f468d12713e210bfc5744f7145e32c313d696b94b844f43755310d13cb3266c6844f15b10908313bfb7c4c3c44ee81c5d08513aeb089c5fc4ea44e1d24113a34f56c1044e6012b90ad1392534eca9c4e32c3033391386f7b1c3b44dee4c5d2031375db8a422c4dc12615077136ab2b84d1c4d93e1f3067135f57dac3bc4d6694bb0591353f3e3c6644d39259b1dd1348a86243e44d0c3b210ad133d61374b844cded0f52d513320d40c4ac4cb17f651851326ac03c6f44c8422451d1131b70af4ca44c5733370fb1310432d52f44c2a9a51255130505854e744be73b5708b12f4394e497c4bbac0fb13712e93435c2dc4b783b7d15112d87e1640a44b4b9bdd1b312cd6497465c4b1f816316712c2417bc3544af2f48f10f12b7302b475c4ac698c30b912a67b2f4c144a83ef2b115129b728f4f6c4a57d4b748112907f25c8a44a2bdd332d51285558dc3ec49ff32970dd127a3b5ad53449d353bb24f126f4a4f4d8449a6fbd312b12644bf256b4494f5d7b041124e673ac25449238c831f112435f3943d448f785dd1f312385e56c3b448cb8c330c512227387c73c487415ff05f121775a756644847df650b5120c8c9b4714481c6b7322f1201a312c40447dbd29f0e911f17ea0471c47b094cf33b11e6adc3601c4785125b1c311dbdbe049844759de8d3fb11cbae624894471929b315311c0e2124e8446ee080119311b60e3ec67446ad5b8517911a08b5bc874466cd91b1031195d957c3244641e24b065118b1043c3bc4616cbb10df11805da6c7e445ebd58b15b11759514408c45c0f01104d116ae81244ec4595faaf4d9116025c2c2ac456bc5c913b1155a747ca3c454136d5139114b095dc1ac45171b3b2ab11406af6405c44ec40471531135cdf2c38c44c23013129112b3bf144944497b0cb0411120af7ac644446d703f01111160e0a4e6c4443437f163110b824146444418ad751171100e12e424c43ee3c5906710f653ac442c43c42da106510ebbf5ac9c4439a0de909710e15790416443704b8f0f510d6e1a3485c434676e909310cc62274764431c7d991df10c1d758cabc42f2887f3bb10b776b4c56442c975fd39310ad2e06c284428b26592db109d79974f34424c338b0ff108dcb2140fc4222c24f0ad10839be3cefc41f9b09d07d10793e8747d441d0168d0a7106ee267c8fc41a7032b29f1064a6ff45c4417e1b5304d105a55e541c441548e9d0e7105001da48e4412b68ef0d71045b72bc62441023a17051103b6b86c08c40d8e39759d103134bbc46440b077a71bd10270be541944087581d13b101cbd6bc5bc405e55f56bd101273b8494c4035ae651ff10085c9cc2dc400cb19f0290ffe085341dc3fe3dbe11510ff3df49c6b43fbaf0df22d0fe99cf3d1843f9229f12ed0fdf774e552c3f69bac70a50fd56f16c1f43f414a971150fcb3ad643a43f18ae610710fc12d38423c3ef039b733f0fb6f61f43ec3ec7808907d0facc11bd0a43e9f2d651930fa2c371c02c3e76e4b51710f98b3c3c8cc3e4eec5d11b0f8eb3ca453c3e2696b708d0f84ab9353c43dfe7faf0870f7aa6e5c86c3dd6ac310710f70b8bdc1743daee0310cf0f61aded4a643d72fdb90cd0f57b49743f43d4af91d0b30f4db8cbca3c3d22e70f1e50f43ce3c45cc3cfb3b330730f39dd5044dc3cd386796a50f300481cf343cac637f0690f261d45c2ec3c84951b1850f175f57c7ec3c4966ab0db0f0d8b2fca643c2255cf1750f03abeb43843bfb041d1e30ef9de0446a43bd3b37508b0eeff930445c3bac19f30710ee618e2c4d43b84d7031730edc64eec3643b5df9b70950ed28daacabc3b36d8ef07d0ec8db4fc51c3b100eb925f0ebf13c3c39c3ae908c53cb0eb562b7ce6c3ac1f3451010eabac19c8343a9b40814fd0ea1ea804a543a74480b0cb0e983f2ec2a43a4da1690d10e8e9a45426c3a26f7c30250e84e1c6c35c3a007d7d0470e7b4d44468439da06051130e6cfb23419439a0957d07d0e636088441c397a2cab1670e59bc01c2a43940895324f0e4b5abe46cc391a47750590e41dc79468c38f3f18507f0e383862c3a438cddacb0f90e2ea1b2424c38a7c8972930e251ab3c83c388159273590e1ba4afc83c385b55c90590e1210e241943835718b11f0e0884274cb4380f05216c50dfef7f7c2f437e9214915b0df59602c35437c338670ff0dec1ba6c49c379d54ab1950de29886456c3777a1e92e10dd9302c4bbc3751ddb32250dcfb7d44214371969b113b0dc1ac93410c36e109f505b0db393d4c0e436bba50342b0daa38534404369657190cb0da0e32040a4367114071c70d97a7cf483c3639775913b0d89b49dc18436145a931750d807337c8c435ef209d2930d771d99c32435c9e8370b30d6dc91d417c35a4ce6703f0d6486235154357fe2010d10d5b64a7c204355a9d7f0390d5213f644b43535f9bb1970d48e361c6d4351118eb09f0d3fb44eca8c34eccb230f70d368f4640dc34c853ed1510d2d85bf461434a3eeb32150d2459e74f6c347f0d4f22d0d1b40a44464345ac4832450d1227f6c09434364f030950d08f7f3c53c3411c98f23b0cfff5aa489c33ed7f071250cf6e844501c33c98a791ef0cedd483c69c33a540631430ce4c0334cbc338116510ef0cdbbd9f49cc335cfcb30230cd2ac9246ac333897dd0790cc999b0c83c3314df310e10cc0a0fcc07c32dec0570d10cb327a5d42432ba59934370caa07f64b24329688dd1370ca12f9fc2cc3272e80b0270c9841fe414c324f3d2b0b50c8f4d16d004322b77870590c866b4849cc32080f0f2870c7d8735436c31e4144326f0c7494b8e0f431c035e51a30c6ba82f4614319cd2850db0c62c206c1c431796daf1bb0c59e5bd5b3c3155d60129b0c4c9fc6438c3120fe8109b0c43e0f4c21c30fe11f308f0c3b2355c31430db03cb05d0c325f18c3bc30b7e55d1470c2988d0c6e4309460275070c20bccfc24c30601eaf1850c13b2014364303d0dbd1fb0c0ada3f45243008a6b93cb0bfdc687409c2fe5d7110710bf51197c3a42fc2c7d116d0bec5620c4dc2fa006bf0350be3b668c0342f7d9eef08f0bdb196d41042f5a9c590ef0bd2626cc5d42f3858d51d10bc9dc4e42942f1646030c30bc1407441642ef37fed3230bb896b846d42ed133053910baffcb842a42eaedda711b0ba78590c2f42e8d18ed1310b9ef77ec1642e6ad1fd0470b96710b434c2e48ab852410b8ddc4c417c2e2643071350b854a3d444c2e03f9bd2a10b7cc4b2c3cc2de1eaa318b0b744a0d4bb42dc06e512450b6be43ac0dc2d9e9c030810b6372dc47042d7ca91503b0b5b024dc8942d5b6e0d1fd0b52a7cec0a42d39e18b3dd0b4a43adc3fc2d18143b0910b41ca93c3442cf6911d04d0b3969abc2642cd4f7471070b3118acc49c2cb3f1d50710b28ce74459c2c925d5122d0b20650ac1342c70d2a717f0b18028ac6042c4f63832150b0fa5c2c1b42c2e485f0230b07731cc1ac2c0d61451c50aff3891c2d42bec5e8b0650af6fae7c0ec2bcb511d0b10aeeae9ec47c2ba9fefd1970ae659f846142b88ea4b1510ade193cc56c2b67db1d0770ad5e37845242b46e5e31210ac572c8c02c2b057ecb0d10abd43b7c0bc2ae4655f0db0ab5040ac23c2ac3ef3519f0aacf55ec8242aa387b511b0aa4d7cb44f42a82e74b08f0a9c9cd7430c2a6215fb0b30a94844bc2bc2a4196ab0c90a8c4f29477c2a20d30119d0a84303f44142a0084df0e90a7c205341e429e016c304f0a740a39455c29c02d0915b0a6c1299c16429a008812ad0a63f1c2422c297fc79d0150a5bed704884295fdabb05f0a53f575cb6c293f7a0116d0a4bdd3a4b7c291f89350470a43ed84c2b428ffa5811310a3bf34c4cb428dfc3b30d50a33fad3453c28bff57d14f0a2c0689c74c28a02ced14f0a24193148bc2880788f30b0a1c38274464286101f108f0a1447c54654284125150ab0a0c4c35cad42821528f0fb0a047196c50c280218a31db09fc9937452427e28aa903b09f4b1db462c27c2ab1d05709ecc0d4c1d427a349ad05f09e4ec89d33c2784272f14709dd25d0c72c2764b7e707b09d53cb2c7dc274562e906109cd660943942725da2303b09c5931ac3942706890f14509bdb9d5c25426e711d32c309b5e3cac40c26c802351a709ae30a0c3d426a96e5103b09a6823e46d4268a8d650d7099ebde3428c266bc39d1cd0996ff9bc53c264cac0f0d1098f5774c234262e2adf4130983ebb8cf4c260056f706f097c440dc79425e1e94318b09749d244be425c319b306b096cfcbcc41c25a4d92d00b096562d0c6dc2586337d0af095dbbe2c0a42567d9070d109562561c1a4254975bf129094e9568c3ac252b46fb3ab09471b5b40cc250d281f40f093f8a47c58424ef17e11310938040449b424d1088d01f09306b2dc64424b2f1cf07d0928fcd4426c2494b29f02b0921725fc1dc2476e2330590919f127cd14245907310e309128e69c1ac243afaf92ed090b0f23c5dc241d622d05909039bd4c44c23ff9f3b11908fc2a75c40c23e1af530a708f4b33b437423c415431d508ed531cc1dc23a6730308108e5f0c647f42388c70909508de85f8c9ac236b051103d08d71d1dc25c234d58db1cd08cfac77c09c233041e718308c868d8421c2312e3ab04108c106dfc68422f58cf50ef08b9c800484c22d8aa3d07b08b28bd2c08422bba44510708ab2bf043ec229e31f305308a3eec243ec228162b9323089cb09e417c22645ed7021089579dc4194224757f51ed088e4505c1e4222ac3b510908871aba4164220e3dd90e5087fff98c04421f1c5110490878ce09468c21d49f1d0b908719a77407c21b821a904d086a796942fc219b7b2d10708634b62c58c217ee495313085c1594c32c216232e70e70851800544f4213794174e5084a5052cee4211b0a2114b08433599c0d420fe88c3043083c1ec5406c20e2221509708350522414c20c61a3d06d082df764420c20a99f7f05f0826e703467c208d65e5149081fdf3245b4207166690710818d18440742055712906b0811dab4540420394fa9023080ac697c04c201d6fd92210803dbabc6742001d02126107fce51f465c1fe5bce102d07f5fb97438c1fc9e6fb1a907ef0128c5541fae39690a507e82159c1441f92a4fb0ef07ddad6cc7b41f69461b0d507d6d80ec5841f4d633703d07cffddbc10c1f323d791cb07c92001c1b41f16bdbd4af07c24bdb40f41efb5fa359707bb6932c3d41edfdcb905b07b48b62479c1ec4634f16107adba31c1c41ea9755b05907a6ef85c50c1e8e291d04d07a02c42415c1e7326790830799689c40941e58253321d0792a814c2641e3cb20f02f078bd4aa42dc1e21d51f07d078511ab4b441e06df7f187077e616fc2241dec4d0b2690777a52bc0a41dd17d351d30770fefc410c1db6b1c118b076a420bc58c1d9bc6010df076394d741f41d811bd509f075ced40c2e41d667d2d2c107564bed43ac1d4bddc11ab074fa42a41f41d3159b30810749142341fc1d17038b10b07427ab1409c1cef8ce328907388fc3c1ec1cd51bff0190731fff0c1941cbaea1506f072b7214c54c1ca0b4e90e10724da0344fc1c866f2914d071e58d7c59c1c6c0c690bf0717bc29c1941c51ab45183071132e540d41c37a2ef219070aa7ffcae41c1dcb2713f070427fcd04c1c03bdcf26b06fda1fec2941be9ab2345d06f72725c7c41bcfe8bb05306f0d08642841bb64dc331506ea592e4d9c1b9c9a1310306e3fa7340f41b82c5c514906dd800844641b694cc103b06d71a1e44bc1b4fde5160506d0ca47c5241b36525104506ca7ab141341b1d140f02f06c4110441a41b037f8135106bdc150412c1aea346d1e906b76a00c5cc1ad109ed34706b1105442ec1ab79afb0bd06aabf7447141a9e3c9f1f306a46fa445b41a8524fd1b9069e201a46941a6c06270730697d94142bc1a531d9b09306919dd642041a39eefd121068b57fac0741a21228b1fd06853057c3241a08187b07d067ef34f42fc19ef45fd0990678b277457419d666f30f506728b54420c19bdb907123066c54a9c56419a514fd1b706663b5f43dc198c65570ab066002a0430c1973d77b1f90659eef8c734195b6a7f0af0653c7a6444c19430f7714f064dbe17c5e4192ac2e937706479d37c084191223313230641768cc4c418f9c61f0a7063b5e3d494418e1293903b06353a95c31c18c8c0e7093062f25bec52418b00a2b125062912ef46dc189833c302906230f30c01c18804d732b3061d171b420c18686ac10bd06171d8c474c1850797910706112006ca0c18389ee50f7060b2772c53c1820ce33357060534f7caac1808b70925105ff3833450c17f12df51cf05f950f0443c17d95f7516105f360b1c1cc17c1daf310305ed85c7454c17aa26af1e905e789e342b4179259591c105e19e834434177abdd905705dbca09453c1763705321505d5ec0f45b4174bec430a305cd1874c4cc17289fb33ad05c73d1fc86417119bdf1f505c181b142a416fa57632f505bbb588c5cc16e32c353bd05b5ef55410c16cc222704305b0178548cc16b4bf9b00f05aa543fc134169dc2791b705a48b9cc2f41686bb8d123059ebdbdc624166fc9e105705990a1b41341658b3a51c10593598dc49c16420cc106b058dadad42ec162b67dd047058801b441a41614b56308705824ee7418415fdfd09083057cb16ec20415e776ed0e305770a32c2e415d0e4af26105716a4f46ec15ba1081063056bab48c34415a3531d05305660a43431c158cf9b11ab05607c02c1dc1576c0f3095055ae35ac1bc15607f0f05f055546cb4b4c1549f837039054fbb90c2dc1533a24f205054a2053c184151d65a321b05449e21444c150738e3077053f1d2ac28c14f10cfb05b05398a11423414db2519233053404a0c59c14c54ab5081052e8e42c46414af06af04705290c7247cc14997dfd04d0523a1a1c3a41483a1eb071051e1fd1c1cc146da4f91fd0518b00fc1e41457d02919305132f3e420c14421adb1b3050dd900c704142cc70522505087449c30c1416e4f7037050306aa41641401509910d04fd9707465413eb7bb328704f83775c61413d66fe929504f2eff5479413c1242102904ed90f94d3c13ab8d730a104e840ae417413961fb312b04e2e53ec20c1380a2af01b04dd8b7bc114136b89ef02d04d843a640c4135677d501104d30d2741dc1341996502b04cdcea84704132c9c9d47304c8845fca241317f74940504c35e4dc2fc1303059105504be1c4ac13412edc62304304b8c8d3c2e412d8bc3b02d04b39919c04412c3f47f16d04ae6c11455412af97b914704a94c91c25c129ad5012f304a41ab34044128629ab24f049efb8e486c1271aa974610499deb043a4125d2f950290494befec11c1248caaf10d048fa67e45ac123449d70e9048a7db3cb041220000b0a70482e2194a0c120160070c7047dc175492411ece06d0b90478b16fc49411d8b6070ed0473b3d8c33c11c47d231c3046e9aea42ac11b052891c704698fa641f4119c3665135046482ab4394118815b94a3045f87d7c11c1173fc9b23f045a8ade48f4116078a1047045598c9c1a4114c59b31f70450932bc0d411387d59203044bac86c6241124ac4f1fd0446bcc844b411111c630950441d74041d410fda55f01d043cf417c1cc10e9d28f14d0437fbe94d4c10d5ec29085043305a1c66c10c2630703b042e2dc7412410af17a33eb042953d7426c109b904d01104247233c1c410880f9b293041f95b2c44c1074b3cf041041ac3f5c1f4106136770ad0415f1b9c0b4104dfed714f041111a042ac103abf45053040c4b0ac4cc1027a31517f0407856ec4e4101495032810402c086c0e4100171810c503fdeeef42f40fee666303703f93875c89c0fdb56a12bf03f47993c4ac0fc86a6508103efb939c9440fb57c3f0bd03eb112a44240fa2d76f07b03e66049476c0f904af921303e1bea14a4c0f7d82e328b03dd0014c2b40f6ac26d47303d85d7cc1c40f583b5f17f03d3b51ac3ac0f4586db0c903cf073e42040f32b93f07703ca5e5646c40f2071e514d03c5d29bc7ec0f0e05630f503c13e51423c0efbb29f02b03bca157415c0ee95c9d0f103b815d846840ed755050cf03b38c5f42a40ec52fbf0ff03aeffa244f40eb2d2652e303aa6d19441c0ea076072e703a5de45428c0e8e5f3f48d03a15b47d16c0e7c4e2f2ef039cd741417c0e6a636130d03985142c0840e58608b0150393e3af43d40e468eff171038f66ca44d40e3488c9151038ae2e448240e2298390a9038677a243a40e10daa50710381fa6f49cc0dfef8ad01b037d825743e40ded353d05b037919fb404c0ddb9aed0a50374b5dcc32c0dca4de710903705fdc40ec0db8c58703f036c054ac1bc0da75ec30830367af9bc2240d95ec4710d03635104cc540d8460030df035eea6641c40d7302210bf035a9b65429c0d61efb10cb035652f4c0bc0d50ccd9065035214f1cb940d3fa2ab0d7034dcc4dc77c0d2e9f4b09703497f4ec20c0d1d774713503454000c09c0d0c44190ad0340f874c1940cfb64a3011033cb425c1240cea595718303387ddd424c0cd98e532090334497a42240cc8c07703503300e56c4a40cb811fd035032be26e46dc0ca721bd0690327af0241fc0c9659f30f303238000c0d40c85d50f16d031f6681cb540c75448117b031b4eddc1d40c64d4f702903172493c2cc0c54773f013031307e045e40c43e1871cb030ee43ec1a40c335e81045030ac54840ac0c22e9f51fd0306b126c2840c1281371a5030293b946540c02571121d02fe9130c2440bf2031f22102fa860bc1c40be20cb304102f68108c69c0bd1dc1701b02f26ea6c3140bc1b5db09502ee6c5745e40bb1be4909b02ea661f404c0ba1c60d03b02e67440c7640b91c99736902e26895c1c40b81af2b1b702de783cc73c0b7222d108102da8d27c1940b62545b08702d6979fc59c0b5290a90f102d2a791c4bc0b42cd3d0c502cebe90c2240b333a9508902cadac0c9ec0b23c8f116702c701fb430c0b14293d03f02c32183c1e40b04a6df0f102bf4351cd7c0af543f104102bb64c1c2ac0ae5c34d0a102b77802c4540ad63c9f03b02b3a65f44d40ac6f27f08d02afcf21454c0ab7b82922702ac0859c1e40aa85a971a702a8290fc13c0a9928810ad02a46029431c0a89cf7d07702a08c5c423c0a7aa77d08f029cceb1c3340a6ba8a7053029903a0457c0a5ca74113b0295426cc6240a4da44711702918917c8ac0a3eb07717b028ddb444b7c0a30197707b028a2936ca340a214c5307d02867374c0cc0a126ce71bb0282bffcc20c0a039723063027f0aad43bc09f4e4511cb027b6731c7f409e656c703b0277bfcf427c09d7bdb318b02741d14c3e409c93f31185027083a043ec09baca1b047026ce846c35409ac5ac90c702694bbf40a4099dec5f1990265aa3141d4098f5bcd0510262142d4d1c0981111b331025e8021cbd40972d7ff06f025af1f649140964954902902575d8c47f4095644691310253ce22433c0948494508b02504f8dc20c093a47a117b024cd28b4234092c49cd155024951cdc24c091e54490450245d57947dc091068c705302426233424c0902b5a9255023ef689405c08f4e665053023b7993c7a408e6f3c305f0237fde942bc08d92105129023493e5c59c08cb63491d902312619423c08bddd3705f022db8efcd1408b0249905d022a5e43c5b408a2a8b906b0226ffa0c19c089514e30dd02239cdfc56c088794892a102203a054454087a2b33035021cdc90c52c086cb92b04502198488c0cc085f6087101021629dc41040851ff9f18f0212ded94ffc0844e2a7165020f9704c45c0837caf90c7020c43074924082a7e4d08f0208f4b9ca64081d4f8d09b0205b19641540810354519102026f0546dc08033c5112901ff3a7c42c407f6512704501fbf3a9c23c07e96dbd1fb01f8ba21467407dc53610b701f57786c95c07cf77f10b301f24b01c0dc07c2acaf04f01ef1145c80c07b5fb070e901ebdd07c0d407a923992ad01e8b376c254079c90f901501e5939145e4078ff6f55d301e2699d46f40783589106d01df45a8c1240776ba1b1db01dc1fd7cb9c076a43ad1bb01d90084c1fc075deacd0a701d5f729c4740751a98314f01d2db1d47dc07454f8913501cfcd0150540739132715301ccbb4dc474072cde8520701c9b960428c0720c0cb06301c6b26a413c0714920915b01c39e26c0cc070871d110d01c09d27c94406fc8daf00d01bd9c515a3406f0541f04d01ba9513440c06e456e702301b79783c07406d884e322f01b4a392445c06cca60302d01b1aa49c08c06c0cd6d36501aeb40c480406b4fd8105101abc021c60c06a92a930ad01a8cae248f4069d2b4d19101a5d480c914069178ff10701a2f31a47240686003f02d01a01856c224067a922713d019d2de342cc066f0755263019a48dbc31406637d510b10197712f40ec065803570ef019497e446a4064cb1272330191bf7a411c06410c5d2b1018ee151c5240635e033053018c10b041a4062a83b308f01893cc4cbe4061f7cc301101867c0b41b4061484c93370183b864c1ec06095a0d1550180ed50c40405fe3b37081017e285fc1d405f301e5141017b5eddc1f405e809e303b0178a485414405dd1b7b12d0175e62542fc05d20bb7089017327aa402405c72b4b12501706bfe423c05bc5e4d031016db3d3ca1c05b163ff057016b01f6c1ac05a6b76d03b0168517f40c4059be74317f0165aa6b4884059150f31b90162f9a3c91c0586ad290a30160561f4854057c2633031015db1a0c22405719d3b1ef015b138144340567117508901587d9cc164055ccee50f10155e748c0d4055259c50a70153491442fc0547f23b1fd0150b39444c4053dabdd1a1014e20b8cd140533686f1b5014b92cdc3fc05291a8b065014902fac13c051ed7f705f01467c0347340514e53510d0143f9a8cc54050ad6811a70141701d413c0500e85f13b013efbf4420c04f6faf907f013c82ccc80c04ed0da70af013a07ecc5ec04e31727099013786dbc09404d918511c301350fee4b8c04cf64b171101329ddbc57404c5bba92b701303465c32404bbe1bf15b012dbf02c1f404b23255047012b5717423c04a8808b3030128f2a8c034049ee7d110101268435c24c049538e308101241ef0c33c048bc1d905f0121c179408c0482658d029011f74c4c31404791de5087011d197d407c046fb58d175011abc1742e404663d87389011865c144cc045ceb6702101160d21461404537a812ab0113b8284384044a4009061011167a6c1fc04411cbb17b010f289fc27c04380c37141010ce136c42c042ee951161010a8e874b9c0425bac904d0108524d434c041cd1010e50106120c411c0413f43103d0103e0a1c4cc040b16f103501019e44414c0402129509f00ff61aa420c03f926930b100fd3423c2ec03f06fef1a100fb0ad6c61403e7ae3116100f8d4fc408c03defba702f00f6a83a410c03d653d109b00f483ecc1f403cdbd9f00b00f253d8c19403c50ea512500f03179c13403bca53912500ee1476c56c03b4160901700ebffa5ca9403abb8d302900e9d709c1b403a3368506d00e7cb62417c039b0f1708300e5b78743fc0392b3e102b00e3a3ac44ac038a5c9901b00e184acc1bc0381f24d0df00df6e8fc2a40379847304300dd539042e403714e3b02f00db528d404403693f8f06700d951eec19403613c6107300d758e841dc03591e5906500d549a4440c0351224f08900d34e2444340349221b04100d14d13c17c0341391b0b900cf523dc27c03395b1b03500cd5b8fc08c03318cb504500cb721dc6e40329e08116500c9823b41f403223c5520900c790f6c1c4031a773103b00c5aac046ac0312cdaf01f00c3c34640fc030b490700900c1dbf9c36403039b5d0bd00bff4a6c32402fbff6f08f00be14ebc7b402f496c502900bc367a40a402ed209714f00ba5834c86c02e59d0f04700b87b3943b402de3b6f09500b6a15c420c02d6ba590a700b4c5aac12c02cf668922700b2f5b0c55c02c841a706f00b13376c04402c127eb1c700af6285c34c02ba048916100ad9a4246a402b2d27900b00abcb9b441402abb60902d00aa0dc7c67402a4bd0905900a84aca4074029db23120500a68ed7437c0296d2e706d00a4d086c09c028fd13709900a3137ac97c0288e6870dd00a1621cc1f402822e49119009fa96642d4027b42c9041009df95ac80402748b652a7009c47a146e4026dca510d1009a99d741440267195701d0098f458432c02606545259009745cac05c0259c63f0670095a131c18c0253459915d0093fdb140ec024cc7ed09b00925e4545240246326f0b90090bbc644d4023fa8a1019008f1d5ec03c02392fc313f008d841dc12c02330149157008bf349c80c022c99cf183008a604e427402264a7d1790088c70741d4022001e907700873823c2040219b87b03b0085acd742f40213aa530b5008425e447bc020d8a490db00829d1dc30402076395215008113f04144020147e9045007f9362456c01fb43cf045007e0e20c11401f547dd12d007c96b7404c01ef705b125007b2542c18c01e9a7e91a30079a4be46bc01e3977305900782d83c39c01ddceb30270076bd44479c01d811ef0bb00754d1a452401d254031490073e036468c01cc9ac303b00727792c2c401c7208109f0071133f41ac01c17ac3229006fac094f1c01bbf21f00d006e4c0742ac01b65ce30f1006ceb88c37c01b0f1cd0f9006b84ddce6c01ab6ba929d006a2c7b40d401a5ef6104f0068cc29405c01a080df0e7006777124264019b1c6300500661fa141240195e0d50390064d1b2c56c0190a29318700637d1a4044018b66ef4d1006231b2c33c01863f8503d0060e6d2c4dc0180fc7303f005f98f3c47c017bc741105005e50c341140176b8d3233005d08c6c31c017199e305b005bc3eec7f4016caa1d05d005a8ba440cc0167b417251005950ea46140162c3411b1005816e7daf4015defaf0410056e036428c01592cf90610055add1c3f40154459109b005474ef428c014f77eb02d00534586c054014ac5d722500521a844bbc014613c51370050eb8741a401415d9d0e3004fc094c2cc013cbcdf1af004e9a5d4314013818af011004d727940a4013389df04f004c5007420c012f0d91093004b38bcc0fc012a9f750d1004a1a8bc1c4012617f50f90048f68447440121b72d0650047da564194011d39890930046c5ba47ac0118fd270530045b591c2740114c2632930044a80d44940110857f03b00439719462c010c4c390790042892c424c01081c6f109004185a642440104020114500407f5c443c00fff551035003f7a2cc1ec00fbe05707b003e74d1481c00f7ba3f095003d6e1b45ec00f3b2f111f003c6cdb41ac00efc3e3021003b769c4cbc00ebeea51ad003a7e7ec0ec00e8063102b00397e83c63400e41aed2ff00388be8c03c00e03a4f08f00379224417c00dc67ef1050036a10bc1bc00d8b30b04d0035b57dc0ec00d4f5911290034c8c1c19400d146d90d70033ddf8421c00cda7b51030032f383461400ca150d0cb0032133f459c00c67c0911100312b11c2cc00c2e7810fb003049b2c15400bf784b023002f6d90431400bbfced065002e9050424c00b894ef1e5002db90e468c00b539a5053002ce139c0a400b1d6c90bd002c0fa0456c00ae989b183002b3cb6419c00ab3185229002a6512c13400a7f7b30c5002999c8c3ec00a4bd0b03f0028cbc3407400a1a56b0330028026c4134009e76fd04900273a43c074009b5fd91e500267628c244009852890bd0025b187c19c009540ef07f0024ee5444fc009233a50bf00242c2341dc008f2baf1cd00236ac4c9d4008c368f01b0022b1ec44ac00894f9d0330021f955c41400866fe30b900214393c9840083a6790590020908f40ec0080e9931e3001fdf83c58c007e1a270b9001f2da44314007b525d185001e7bf045840078982f07b001dce90c32c0075e8810b3001d27b9456400734fe3187001c8053c4840070aa0513b001bd91bc44c006e25bf2bb001b3886c5c4006b961d07d001a971b40c40069281f1530019fcb040740066aaf503500195c0f433400643a030f10018bd7940c40061cb11177001825534164005f7e7b02f00179118428c005d1edd0290016fea0c164005ad32b04d00166ce1432c00587ccf0c10015d5aac2e400564a1f11100154a8cc0ec00540f170b30014bce044dc0051e51b1bd00142e5e4484004fb4f70530013a6b3411c004d8bcb06f0013208a44e4004b7a5720700129eb547240049728b0d100121a74432c00476bcd0ad00119d0ac13400457ac508500112262caec004393090290010a50dc41c0041a9cd0a700102df2420c003fbdc7037000fb11f417c003dd3830a5000f39e442fc003bfdf703d000ec6d74574003a2dd3095000e554c42540038777f1eb000de46c40940036b2d9017000d755ac1ec0034f885097000d08f5c0dc003358430c1000ca0fc40ac0031a9330d1000c33c5c1f400300d430b3000bcfaf42f4002e77850cf000b6cf5c2cc002ce7bd0df000b0803476c002b609d0bb000aa90840e40029e30f08f000a49b3491c0028661910f0009eb8a414c0026f9e10630009926d41dc002590b10cb00093a564134002436cb0cf0008e348c0cc0022e01303500088c4a41cc002186f90dd00083774c14c002037470c50007e346c16c001ef2f9059000796ec432c001dbced037000746dbc1dc001c83170350006fac3c084001b5c710590006b1514144001a30cb0c90006681dc0cc0019141302b0006212241940017fe430830005dd7442440016eacd053000598d5c2840015dea303f0005565642bc0014da8507d0005155ac2fc0013de0d03d0004d7e243140012e43700500049bb4414c0011fbbd0ab00046312c764001115f905f00042950c41c00102fa10230003f115c064000f5b1f0470003bc3d4284000e8483011000386bcc514000dbaf7017000355e1417c000cf1c109b00032440428c000c2d230ef0002f485c0bc000b749d1190002c6284204000ac2eb0f500029c45c56c000a1abb0410002719b414c0009721305900024925c0cc0008d6bb1bb000221d040ec0008392f0950001fa4bc15c0007a5ed0470001d782c4dc000719b90590001b4bd41ac000692c510f0001936640dc00060e570c5000174c44204000595cf05f000156bcc21400051c7d03b00013a14c3a40004af4b01700011e3ac26c000441c506b000103ea45b40003ddef0650000ec4f40ac000380ab0390000d545437c0003248f0b30000bed241e40002d2c304f0000aa66c184000284db077000097fac24c000239ef0a50000859b44740001f6ab06b00007567c07c0001b5e105f0000658dc0a400017b0f02b00005816c11c000146a103500004b3dc0a4000113dd06100003f5540740000e819019000034fac10c0000bff300b00002b9340e400009c9d0af000022f6409400007e0505500001ba4c134000060cd01d00001537c2040000496306f00000fc3403c0000357d01100000ba14134000025bd02f000007d2c01c000018d104d000004d3c07c00000f4700b000002d440440000080f00d0000016640a40000036d0250000007f408c000000f101900000014c0340000001100100000000c00400000001
private def counts : ℕ := 0x7bf84b03dfc2481d3378a0e99bc306ad8628356c314168fe680b47f34059981702ccc0b415b47040ada38203f6c6281fb63140f327b607993da037e8df81bf46f80dc18b606e0c5b036d1b081b68d800d44f9c06a27cb032a213019510940c98764064c3b20325aa80192d5400c158b2060ac5902f8561817c2b0c0bc77a005e3bd002d6eeb016b77540b334320599a1902cabbb81655ddc0b1be8a058df4402b807d015c03e80ad7dcc056bee502b58e2815ac7140ab39fe0559cfe02a6015015300a80a8fef20547f78029e54e814f2a740a62a9a053154d028dde08146ef000a065040503282027e705013f382809ea01404f50080275d37013ae9b009d42e004ea16f0274a6a813a534c09d102004e8810026a2e90135174809a72ea04d3975026969b0134b4d4098d0c404c685f0260fab01307d580977bc404bbde1025ba48012dd23c096255c04b12ad0257d0d012be868095ab5004ad5a702552af812a957809519e204a8cf0025406c812a0360094e94004a74a0024eb9401275c9c091fd72048feb80243d478121ea34090358a0481ac5024018b01200c5408fbf20047df900235c78811ae3c008d2b38046959b0233f178119f8bc08ccd8604666c30232d6381196b1c08c86b00464358022e11e011708ec08b3ee20459f710224a538112529c087451c043a28e02186d4010c369c085ed8e042f6c50215371810a9b8c084dbf40426df70212baf81095d7c0843d480421ea302109b101084d88083fa4c041fd25020edb201076d8c08345bc041a2dd020b5250105a92808279ae0413cd702071bc01038de00819a58040cd290203f5e0101fae8080ba220405d110200cfd810067e407f814a03fc0a201fb40580fda02c07e60ec03f307601f822f80fc117c07ddd6403eeeb201f66b400fb359c07d434403ea1a201f2fa480f97d2407c0e9c03e074c01ee2e280f7171007b602403db01101ecd0880f6684007a5b6803d2db401e7bbd80f3ddec079adb603cd6db01e60b400f305a0079007e03c803f01e2a7780f153bc0787f5a03c3fab01e1a5980f0d2c4077fe8603bff4201def8b80ef7c58077a8be03bd45e01dc9e900ee4f4807711ec03b88f501da9cd00ed4e68076512c03b289501d846a00ec2350075fc6c03afe3601d646200eb2310074d34203a69a101d2f6000e97af8074153003a0a9801d000680e80034073d5ea039eaf101ceaf000e757800735794039abc901cc5ef80e62f74072ee20039770f01ca69d80e534e807285c203942e101c5d5900e2eac4071606e038b03601c2e9280e17490070a57a03852bd01c1f1a80e0f8d406feaee037f57701bf59d00dface806f095603784aa01ba36b00dd1b5806e6468037323401b93dd80dc9eec06e26f2037137901b757d00dbabe806d0a02036850001b3d8580d9ec2c06ccdc003666e001b2e5100d9728006c53a803629d401aec7600d763b006b9d30035ce9801ae23780d711b406b74f8035ba7c01ab4f400d5a7a006abfb20355fd801a87fa00d43fcc069f79c034fbce01a6a0880d350440698028034c01301a470180d2380c068b8460345c2301a291d80d148ec068417e03420be01a0b7400d05b9c068060a0340304019f27b00cf93d4067b562033dab0019d98900cecc440673e560339f2b019ca9d80ce54e8067039e03381cc019b71700cdb8b8066c8ac0336455019ad4180cd6a0c066655003332a7019947500cca3a8066043c033021e019686c80cb43640653fd20329fe80194b0380ca581c064f1240327890019326580c9932c064a2940325148019105b80c882d40641a3e0320d1e01901d000c80e7c063f3f6031f9fb018e99000c74c7c0636bb8031b5da018d61700c6b0b4062e4460317223018a5bc80c52de00624932031249801888de80c446f4061e9e8030f4f3018674900c33a48060ddf40306efa0182e1000c170800606c280303614018164300c0b218060465203023290180cd380c066940601fe40300ff1017f98000bfcc0005facfe02fd67d017e1cc80bf0e6405f619e02fb0cf017cf0e00be786c05f170c02f8b85017bc6200bde30805ecb7602f65bb017a46c80bd236405e7ec602f3f6301791b500bc8da005dd6b602eeb59017502d00ba816805d1b3602e8d9b017422300ba111405cbe8e02e5f47017186e80b8c37405c3c8402e1e4201705cf80b82e7405bdfdc02defee016f36400b79b2005ba83e02dd41f016e0ec80b7076405b4bfe02da5fe016c53a80b629d005af04602d7822016b2e580b5972c05a701a02d380d016976e00b4bb7005a4b9e02d25cf0168e5380b4729c05a027002d0138016608b80b304580595d8802caec30163c0100b1e004058ddee02c6ef60162e5d80b172ec058712802c389401617cb00b0be580583ace02c1d660160a4600b0523005798ba02bcc5d015e1a000af0cfc05750f602ba87a015cb4480ae5a240571a4a02b8d25015bda880aded44056d22c02b6916015b01f80ad80fc0569c8c02b4e46015a2d780ad16b8056205a02b102d015838700ac1c38055fc4a02afe240157a9180abd488055a2ae02ad1550155b3280aad99405548fa02aa47c0154dc680aa6e34055253202a9299015405b00aa02d8054efb602a77da015378100a9bc08054cc4202a66200152a4080a9520405496e002a4b70015212700a9093405472cc02a3966015184180a8c2080543e3802a1f1c0150b3100a85988053f86e029fc37014ec8a00a7644c0539fe0029cff0014dad080a6d68405324ca0299265014c4f680a627b4052f0860297843014b7b480a5bda4052cd7802966ba014aabf00a555f8052996a0294cb4014a1e900a50f4805264f8029327b014908700a484380521fc00290fe0014838300a41c18051c90e028e4860146de900a36f48051a5d8028d2e901460bf00a305f8051722e028b916014583f00a2c1f00514f6e028a7b70144f7080a27b840511b0e0288d87014426280a21310050f8220287c1101439b700a1cdb8050c48202862410142ced80a1676c050915c02848ae0141bc480a0de240504d16028268b0140eec00a0775c0502a9c028154e014020580a0102c04ff6d4027fb69013e407009f203404f6dec027b6f6013d72c809eb96404f4b88027a5c3013ca62009e531004f189e0278c4d013c1d8009e0ec004ef6a00277b4f013b967809dcb3804e910402748820139ffe809cfff404e6f9402737c901397a6809cbd3404e4d6202726b10138f30009c798004e2bda02715ed01386b5809c35ac04df93c026fc9d01364cc009b266004d82c4026c1620135c76009ae3ac04d3f120269f880134ba3809a5d1004d0cbc026865e0133eff0099f7f404cdaea0266d740133299009994c804cb9720265cb801319870098cc3404c55ba0262add013112b0098894c04c34060261a0301308e20098471004c01fe02600fc012f8270097c13404bd0aa025e855012efeb00977f5404b9e2c025cf16012e36080971b0404b4b0e025a587012ceb10096758804b2a300259518012c66e8096337004b08d20258469012be0d0095f06004ae76a02573b4012b1b300958d9804ab6700255b38012a98600954c3004a852602542930129d0d8094e86c04a63d802531ec01294db8094a6dc04a437002521b7012888b00944454049f170024f8b8012741c8093a0dc049c040024e02001263bf80931dfc0497e5e024bf2f0125b978092dcbc0494e7c024a73e0124b7b00925bd80490d5402486a90123f410091fa08048ecbe024765e0122ed1009176880488aba024455c0121e960090f4ac0485a300242d18012127a009093d004819d20240ce7011fe5e008ff2ec047d8e8023ec74011ea40008f51fc0479872023cc38011e21e808f10f0047783c023bc1d011da19008ed0c40475832023ac19011d1fc808e8fe404727c802393e4011c5e4008e2f1c047073a023839c011bde9008def44046e76a02373b5011b5e7808daf3c04698360234c1b011a1f8808d0fc404678680233c340118a30808c518004618d40230c690118245008c1228045f90c022fc840117654008bb2a0045c95e022e4ae0116e4c808b7260045a9a8022d4d30116272808b13940456a7e022b53f011528d808a946c0452aa0022955001136e40089b71c044cba402265d20112b27008959380447d4c0223ea60111b540088da980445dbc0222edd011136d80889b6c0443e120221f0801103aa00881d4c043ff18021ff8c010fbd90087dec8043df9a021efcd010f3f300879f98043bfc2021dfe0010ec0c00876060043a060021d030010e417008720b004371f0021b8f8010d89e8086c4e804352c2021a960010d0db008686d8043337802199bc010c519008628c8042d5ec0216af6010a6058085302c0428900021447e0109a8c0084d45c0425b2a0212d9401092ee808497740423bfa0211dfd0108b19808458cc0421d200210e8f010838800841c40041fe66020ff330107bd30083de98041e00e020f00601074338083a19c041c182020e0c10106c9f008364f4041842e020c2150105d248082e920041651e020b28d010558a8082ac5004137440209ba10103ed30081f698040ebde02075ef01037210081b908040cd8c02066c50102ba600815d300409f840204fc20102414008120a00408136020409b0101c878080e43804062e4020317201014e30080a7180402670020133701005c380802e1c04007d602003eb00ffe30807ff18403fe94401ff4a200ff691807fb48c03fbbda01fdded00fe782007f3c0803f70d201fb86800fd871007ec38003f43dc01fa1ee00fcd42807e6a1403f258e01f92c700fc59c807e2ce003f07ba01f83db00fbe43007df21803eea3c01f751e00fb6d5807db6ac03eccb001f665500f990b007cc85803e559601f2aca00f91b3807c8d9803e37c201f1be100f8a31007c518003e19d001f0ce800f82d4007c16a003dfc8201efe4100f704e807b827403da3fe01ed1ff00f6540007b2a0003d863601ec31a00f5de8807aef4403d68b601eb45b00f5694007ab4a003d4bcc01ea5e400f4450007a227c03d02b801e815b00f3d188079e8c403ce56601e72b200f2a9f007954f803c9be801e4df100f233f007919f803c7ee201e3f7100f1c1d0078e0e403c531801e298b00f11110078887803c35a201e1ad000f09b580784da403c0a7a01e053c00efef28077f78c03bed6401df6b200ef3f500779fa803bc14001de0a000eecb38077659c03ba43a01dd21d00ee1c800770e3c03b789201dbc4900edaa78076d53403b5c1e01dae0f00ecfd600767eac03b311001d988700ec8858076442c03b13b601d89db00ebdb18075ed8803ae82201d741100eb6708075b37c03acb1c01d658e00eab9a80755cd403aa02a01d501500ea4648075231c03a836e01d41b600e9d5e0074eaf003a675801d33ac00e92be007495f003a3c4601d1e2200e8b9280745c9403a1f9001d0fc800e843d807421e8039f4ac01cfa5400e75fc8073afe4039c95e01ce4af00e6ecf0073767803990c401cc86200e56230072b1180393c8401c9e4100e4b8400725c20039204601c902200e44858072242c038e7b801c73dc00e36698071b34c038cb7001c65b700e2f5a80717ad4038af7e01c57bf00e24c50071262803876f401c3b7900e1a310070d1880385a6801c2d3200e1311807098880383e3a01c1f1d00e0c1e807060f003814e401c0a7100e01b980700dc8037f8d801bfc6c00df731806fb98c037c08a01be04500dec9d806f64e4037a50801bd28300de5b6806f2db403788b001bc45800ddeba806ef5d40376ce001bb66f00dd7d2006ebe90037513801ba89c00dcd61806e6b0c03727bc01b93de00dc2ff806e17fc036fe3a01b7f1d00dbc12806de090036e24c01b712500db51d006da8e8036c6c201b636100dae42806d7214036ab9401b55c900da400806d2000036821401b410a00d9d24806ce920036668601b334300d9626806cb1340364ae601b257300d8f3e006c79f003621a601b10d200d84f7006c27b8036061601b030b00d7e1f806bf0fc035eabe01af55d00d7735006bb9a4035cef201ae77800d7047006b8238035b31e01ad98f00d6943006b4a18035979201acbc800d6273006b13980357c2601abe1300d5ba3006add10035611c01ab08e00d54df006aa6f803545c201aa2e000d4e1c806a70e00351d3001a8e9800d43ec806a1f6403501f801a80fc00d39ad0069cd68034d94401a6ca200d32e480699720034bde401a5ef200d2c0d8069606c034959c01a4acd00d2200806910000347a8c01a3d4600d17f18068bf8c03436fa01a1b7c00d06fe806837f40340e7c01a073c00d004400680220033f386019f9c300cf98b0067cc54033d8c6019ec6300cf2d200679690033bda8019ded400cec078067603c033a2d0019d16600ce55180672a8c03387ba019c3db00cde8c0066f45c0335f56019afab00cd12f0066897803337a00199bd000cca93006654980331c8a0198e4500cc3db00661ed80330240019812000cbd3f0065e9f8032da360196d1b00cb337806599b4032b2a2019595000ca94900654a480328adc019456e00c9f780064fbc003263d601931eb00c92618064930803220f0019107700c85010064280803206f4019037a00c7e640063f320031ec8c018f64600c77de8063bef4031d236018e91b00c714800638a34031b7d2018dbe900c6ac0806356040319d9e018cecf00c642d8063216c0318382018c1c100c5a430062d2140315c1c018ae0e00c53c780629e3403127fa01893fd00c46be806235f40310e42018871f00c404c00620260030f3d801879eb00c39c28061ce14030da760186d3b00c302300618114030a6be018535f00c2329006119480307fd60183feb00c16528060b2940303fa00181fcf00c0ca0006064fc030257801812ba00c0620006030fc0300c0a018060500bffc7805ffe3c02ff282017f94100bf970805fcb7c02fd8b8017ec5c00bf2ed805f976c02fbefe017df7f00be972005f4b9002f98ba017cc5d00be2fc805f17e402f7f34017bf9a00bdc98805ee4c402f65a6017b2d300bd648805eb24402f4c14017a60a00bc97c805e4be002f190c0178c8400bbfcf005dfe7802ee628017731300bb659005db2c802eccc4017666200bb019005d80c002eb3b201759d800ba9c0805d4e0002e9a840174d4200ba36e805d1b7002e810a017408500b9d16805ce8b402e679001733c800b96d8005cb6c002e4ea0017275000b9080005c840002e357c0171abe00b8a44005c521802e1c980170e4b00b83fc005c1fdc02e036c01701b600b7db3005bed9802dea42016f52000b776d805bbb6c02dd0e0016e87000b7133805b899402db8ac016dc5600b6b23005b591402da04e016d02700b5ea6805af53402d6e84016b74200b5890805ac48402d5578016aabc00b5250805a928402d3d0a0169e8500b4c2f005a617802d2448016922400b45e3005a2f1802cfeb20167f5900b39980059ccc002cda080166d0400b30600059830002cb50e0165a8700b2a420059521002c9ce40164e7200b243c005921d802c84de016426f00b1b180058d8bc02c6008016300400b14e20058a71002c47b001623d800b0ee20058770c02c2312016118900b05bf00582df402c0adc016056d00affb30057fd9402be696015f34b00af69d0057b4e802bce16015e70b00af07a005783c802bb598015dacb00aea56805752b002b9d46015cea300ae4508057228002b851c015c28e00ade468056f23402b6c82015b63f00ad8258056c12c02b54d2015aa6900ad2310056918402b3c940159e4a00acc318056618802b185c0158c2e00ac31f005618f802b0066015803200abd060055e82c02ae7e201573f100ab7080055b84002ab7e20155bf000aab0b0055585802a8846015442300a9f130054f89802a70ae015385600a99278054c93802a58620152c3000a930b8054985c02a403a015201d00a8d0c0054685802a288e015144600a84338054219c02a04d2015026900a7e3e8053f1f0029e082014f04100a75268053a934029c874014e43900a6f39005379c8029b0f6014d87b00a693d805349ec02998da014cc6d00a635a80531ad402981cc014c0e600a5d788052ebc00296a3c014b51d00a54bf8052a5fc02946ca014a36400a4ece005276700292f6001497b000a49008052480402918380148c1c00a430d00521868029006e014803700a3d278051e93c028dd420146ea100a34720051a384028c618014630b00a2ea280517514028aed2014576900a25d580512eac0288b9401445ca00a1feb8050ff5802874540143a2a00a1a3c8050d1e40285cd00142e6800a14470050a2380284538014229c00a0e718050738c0282dfe01416ff00a08a8805045400280b7801405bc009fd1a004fe8cc027e8c2013f461009f75b804fbad8027d214013e909009f199004f8cc8027bb38013dd9b009e8fe004f47f00279856013cc2b009e070804f03840277640013bb20009dac3004ed6180275f68013afb4009d4ee804ea77402747fa013a3fd009cf17004e78b8027314001398a0009c98c004e4c600271a6c0138d36009c3cd004e1e6402703f601381fb009bb54004ddaa0026e240013711f009b5a9804dad4c026bfd20135fe9009ad0a804d6850026a918013548c009a76a004d3b4c026878001343c00099f05004cf82802670fe013387e0099970804ccb840265a980132d4c00993da804c9ed4026441201322090098e3d004c71e40262d9001316c7009889e004c44f0026178c0130bc60098317804c18bc02600e201300700097d66804beb30025ea84012f54200977c0004bbe00025d3d8012e9ea009721b004b90d8025bd2a012de940096c91804b648c025a6ae012d35500966eb004b37540258580012c2c00095e8e004af4700256f94012b7ca009592f804ac9780254eb6012a75b00950da804a86cc02537fe0129bff0094b4d804a5a6c025224a012912500945cd004a2e680250c220128610009404c004a0260024f64a0127b25009380c0049c060024d5580126aab009327f804993fc024bf400125f9e0092d0600496830024a9200125490009277f80493bfc02492fe012497f00921ec00490f5c0247d1e0123e8e0091c860048e43002466ee012337500916f20048b7900243b280121d930090c118048608c024251a012128d00906a3004835180240fd601207eb009012f80480978023fa18011fd0c008f6500047b280023ce80011e73e008f0ec00478760023b8b8011dc5c008eb7400475ba0023a2ec011d176008e5fd00472fe80238264011c132008dde58046ef280236cdc011b66e008d8840046c4200235796011abca008d3270046993802341ca011a0e5008cb260046593002321ca01190e5008c5c100462e080230c640118632008c06480460324022ec1e011760f008b5bb0045add8022cc98011664b008b078804583c4022b7520115ba9008ab2f8045597c022a1da01150ed008a5ce80452e740228cac0114656008a07a004503d002277260113b930089b270044d93802261ea01130f500895c70044ae340224cce0112667008908c80448464022376e0111bb70088b4680445a3002222ec01111750088610004430800220d7001106b800880c180440608021f876010fc3b0087b858043dc2c021e36c010f1b600876430043b214021ce48010e72400870ec00438760021b940010dc9f0086ba100435d08021a444010d2210086678804333c00218f62010c7b1008614600430a300217aa4010bd510085c0b0042e05802165fc010b2fd00856ec8042b7640215136010a89b00851ad80428d6c0213c540109e2a0084c7b004263d8021276e01093b60084735804239a80211242010892000841fe00420fec020fda80107ed40083cdd0041e6e8020debe0106f5e008351b8041a8d8020bfa40105fd20082d4300416a14020aac20105561008282800414140020969e0104b4f0082318004118c002081d401040ea0081ddb8040eedc0206d4601036a300818c20040c61002059060102c8300813b680409db40204478010223c0080ea70040753802030280101813008097b00404bd40201b540100daa008045e804022f0020070e0100387007ff49003ffa4801ff34c00ff9a6007fa51803fd28c01fdf2600fef92007f537003fa9b801fcaaa00fe555007f015803f80a001fb61600fdb0b007eb06003f583001fa1c600fd0e3007e5e1003f2f0801f8d8600fc6c3007e0d7803f06bc01f795600fbcab007dbca003ede4c01f651200fb287007d6c9803eb64c01f516400fa8b2007d1db803e8edc01f3d3c00f9e9e007ccc7803e663401f28e400f9472007c7d3003e3e9801f151c00f8a8e007c2c6803e163001f013800f809c007bdc3003dee1801eecf400f7679007b8b7803dc5bc01ed8ac00f6c56007b3b4003d9d9c01ec4ee00f6277007aeb2003d758c01eb0ea00f5875007a9c8003d4e4001e9d4000f4ea0007a4d8003d26c001e897a00f44bd0079ff9803cffcc01e765000f3b2800798aa003cc55001e58f400f2c7a00793ce803c9e7401e455800f22ab0078ed2003c769001e316c00f18b600789ec003c4f6001e1e0e00f0f070078516003c28b001e0a1c00f050e0078026803c013001df69c00efb4e0077b38803bd9c401de32200ef1900077400003ba00001dc5ea00ee2f30076f23003b791801db2dc00ed96e0076a40003b520001d9f6e00ecfb70076585803b2c2c01d8c3c00ec61d00760a0003b050001d78a200ebc510075bb1003add8801d655e00eb2af00756ee803ab77001d523600ea91b0075216803a90b401d3eb400e9f5a0074d36003a69b001d2b9a00e95cd007487b803a43dc01d189000e8c4800743ac803a1d6401d054a00e82a50073ef90039f7c801cf23c00e791c0073a218039d10c01cdeca00e6f6500735530039aa9801ccbc200e65e100730880039844001cb86600e5c330072bb780395dbc01ca56c00e52b600726f8803937c401c92a400e49510071ffe8038fff001c769000e3b480071b4b0038da5801c63c800e31e4007168e8038b47401c474200e23a10070f7e80387bf001c347200e1a390070ad30038569801c217200e10b8007060f8038307c01c0e9800e074c007014f00380a7801bfbe400dfdf2006fc8f8037e47801be90a00df485006f7d20037be9001bd5c400deae2006f3108037988401bc30400de182006ee4c8037726401bafee00dd7f6006e99980374cc801b9d4c00dcea6006e4f5803727ac01b8a7600dc53a006e054003702a001b77b000dbbd7006dba18036dd0c01b653000db298006d7018036b80c01b527e00da93e006d256003692ac01b370200d9b81006cb7600365bb001b1b8c00d8dc6006c498003624c001b092400d8492006bffd8035ffec01af6c600d7b62006bb5a8035dad401ae44c00d7226006b6e20035b71001ac96e00d64b6006b019003580c801ab73e00d5b9f006ab8880355c4401aa4d600d526a006a6df003536f801a927000d4938006a2518035128c01a800600d40030069dca8034ee5401a6e6800d373200699598034cacc01a5c4200d2e2100694e30034a71801a4a7600d253b00690640034831c01a387400d1c390068bda80345ed001a268c00d1346006875480343aa401a146600d0a3300682ea0034174c01a030600d01820067e6e0033f370019f08000cf84000679dd0033cee4019de8200cef3f00675628033ab14019cc7400ce63a00670c78033863c019ba0e00cdd060066c520033628c019a87600cd43b00668058033402c019972c00ccb95006638800331c40019856800cc2b40065f1e8032f8f4019739c00cb9ce0065aad8032d56c01961da00cb0ec00656368032b1b4019501800ca80c00651c380328e1c0193e5400c9f2a0064d5280326a9401923aa00c91d500646a200323510019117e00c88bd00642300032117c019005000c80280063df08031ef84018ef1200c7789006398b0031cc58018dd9200c6ec900635240031a91c018cbc800c65e400630c18031860c018ba3a00c5d1d0062c6600316330018a8a400c545200627ec80313f6401896aa00c4b53006237000311b8001884ba00c425d0061f050030f828018738400c39c20061aaa8030d554018622a00c311300614468030a23001848b000c2458006101d003080e801837b400c1bd90060bbc80305de4018264c00c1326006077180303b8c018152e00c0a97006031e803018f401803ee00c01f7005fedc802ff6dc017ea7000bf538005f88a802fc450017d96000becb0005f431802fa18c017bf9000bdfc8005edc1802f6e0c017ae4c00bd726005e963002f4b180179cda00bce6d005e522802f29140178c4e00bc627005e0ee002f076c0177b4e00bbda7005dcb1002ee58801769fa00bb4fd005d872002ec390017597200bacb8005d45f002ea2f8017491e00ba48f005d032802e8194017381a00b9c0d005cbf1002e5f7c017275800b93ac005c7c9002e3e4801716e200b8b71005c3b3802e1d9c017068400b8342005bf79802dfbcc016f57600b7abb005bb47002dda38016e4c000b7260005b713002db898016d42000b6a10005b2ef002d9778016c36400b61b2005aeb8002d75bc016b2a800b5953005aa9b802d54dc016a25a00b512c005a68c002d345c016917400b48ba005a256002d12ac01680e200b406f0059e49002cf24801670b200b38590059a1e002cd0f0016606600b30330059609002cb0400164fe800b27f400591f3802c8f9c0163fb600b1fdb0058dd7802c6ebc0162f5200b17a800589ca002c4e500161f1c00b0f8e00585b9802c2dcc0160e8600b07430058198002c0cbc015fe3200aff190057d82802bec14015ee3800af71c00579a2002bcd10015de7600aef3b005758c002bac60015cdee00ae6f7005716c802b8b64015bde000adef00056d74802b6ba4015adb600ad6db0056965802b4b2c0159d6600aceb30056557002b2ab80158d1800ac68c0056148802b0a400157cb000abe570055d3b802ae9dc0156cc600ab6620055548002aaa400154d4c00aa6a60055156802a8ab40153d2800a9e940054d58002a6ac00152d9000a96c80054965002a4b280151d9e00a8ecc005456f802a2b780150dc200a86e00054160002a0b00014fd8e00a7ec70053d6e0029eb70014ed4c00a76a600539578029cab8014dd9800a6ecb00535788029abc4014ce1c00a670e005318600298c30014bdfe00a5eff0052d9580296cac014aed000a576800529c800294e3c0149f3c00a4f9d00525e080292f040148fc400a47e200521fb00290fd8014803200a40180051e118028f08c014707a00a383c0051a1c8028d0e001460d000a3067005164c8028b264014519a00a28cd005128280289410014425800a212b0050e97802874bc014329e00a194f0050abf002855f401422ee00a117700506cb00283658014134200a09a100502ee00281770014040c00a0206004ff170027f8b8013f46e009fa37004fb268027d934013e50c009f286004f74b8027ba5c013d5be009eadf004f38e80279c70013c67c009e33e004efbe80277df4013b6dc009db6e004ebba00275dd0013a798009d3cc004e80680274034013987e009cc3e004e445802722280138956009c4aa004e06e802703700137a1a009bd0b004dc880026e4400136abc009b55e004d8db8026c6dc0135bd4009ade9004d51b0026a8d80134ccc009a666004d15080268a800133d8e0099ec5004cd7f00266bf40132e58009972c004c9c200264e100131f460098fa3004c5f200262f90013106a0098835004c2338026119c013014c00980a6004be790025f3c4012f26c0097936004b9000025c7fc012dc740096e3a004b5540025aa9c012cdc600966e3004b19700258cb4012bf060095f82004adf000256f80012b07a009583d004aa4400255220012a18000950c0004a68b0025345401292c00094960004a2ca0025165001283d400941ea0049f2e0024f96c012750e0093a870049b728024db940126666009333300497cf8024be7001257d60092beb004941d0024a0e4012490c009248600490618024830c0123a520091d290048cbb802465dc0122b9a00915cd0048923002449180121d420090ea0004858780242c3c0120eda009076d00481f100240f84012006a00900350047e4f8023f278011f1d6008f8ea0047aa18023d508011e374008f1ba004770d0023b868011d51a008ea8d004736b00239b58011c6e0008e3700046ff280237f94011b884008dc420046c4680236234011a9d0008d4e800468a8002345400119b06008cd8300464fc802327e40118d08008c684004616e80230b740117ee0008bf700045df20022ef9001170ce008b8670045a7c0022d3e001162a6008b15300456eb8022b75c01154ba008aa5d004537900229bc801146de008a36f0044fe600227f3001138a00089c500044c6a802263540112ad6008956b00448e80022473c0111c6c0088e36004454f80222a7c0110e2a008871500441bb80220ddc010fffa0087ffd0043e4c8021f264010f25e008792f0043aea8021d754010e4a20087251004375a8021bad4010d6700086b3800433ef80219f7c010c8b8008645c004306c80218364010baa20085d500042cfd002167e8010ad18008568b004298300214c180109f3c0084f9e004247a002123d00108b120084589004210d002108680107d400083ea00041da60020ed300106f9400837ca0041a360020d1b0010619e00830cf00416c30020b61801054500082a28004136280209b14010464e00823270040fe080207f0001038600081c300040c76002063ac0102b2600815930040924802049240101dc80080ee300405bc00202de001010500080824004025e802012f401002f8008017c003ff10801ff88000ff5ac007fad5003fba4001fdd2000fe802007f401003f85a801fc2d400fda96007ed4b003f4f6801fa7b400fcd52007e6a9003f1a9801f8d4c00fc004007e001003ecb5801f65ac00fac4a007d625003e95d001f4ae800f9ed4007cf69003e632801f319400f9232007c919003e2e2001f171000f84d6007c26b003dfaa801efd4c00f77d2007bbe9003dc4f001ee27800f6ade007b56e003d917801ec8bc00f5dde007aeee003d5d3001eae9400f510c007a886003d2a0801e950400f43ea007a1f5003cf67001e7b3800f36ee0079b77003cc19001e60c800f29ba00794dd003c8d5001e46a800f1cb20078e58003c587801e2c3c00f0f8000787c0003c250801e128400f0324007818f003bf20001df8fc00ef62a0077b15003bbee801ddf7000ee96a00774b5003b8c4801dc62400edca40076e52003b593801dac9c00ecfec00767f6003b25b001d92d400ec30c0076186003af2e001d797000eb65a0075b2c003ac01801d600c00ea9ee00754f7003a8d6001d46b000e9d1a0074e8d003a5be001d2df000e9096007484b003a28b801d145c00e7db80073edc0039dc6801cee3000e70aa00738540039aa5801cd52c00e6456007322b0039783801cbc1c00e57aa0072bd40039442801ca21400e4b080072584003912b001c895800e3e640071f320038e08801c704400e319c00718ce0038add001c56e800e259200712c900387ce801c3e7400e191e0070c8e00384b1001c258800e0ca0007064f0038195001c0ca400e002a00700150037e78001bf3b800df3d6006f9ea0037b75001bdba800de7ae006f3d60037866801bc33400ddba4006edd1003755c801baae400dcf38006e79c0037244001b922000dc2fc006e17e0036f31801b798c00db70a006db830036c33801b619c00daadc006d56d003692c801b496400d9ebc006cf5e0036620001b310000d927a006c93d0036320801b18fc00d8696006c34b0036029801b014c00d7a64006bd320035d0f801ae87800d6e48006b7240035a16001ad0b000d625c006b12e003571c001ab8dc00d5688006ab43003541b801aa0dc00d4a7a006a53d0035115801a88ac00d3e9e0069f4f0034e15801a70ac00d324e00699270034b32001a599000d26ce0069367003483b001a41d400d1a9e0068d4f003453a001a29d000d0ef8006877c003423a001a11d000d033400681990033f588019fac400cf7240067b910033c3e8019e1f400ceb42006759f00339638019cb1800cdf7c0066fbe003365d8019b2ec00cd3c400669e2003337c00199bd800cc7d800663ea003307c801983e400cbc400065e200032da700196d3800cb0a600658530032aab0019555800ca4dc006526e00327bc80193de000c99300064c9700324e60019273000c8d9c00646ce00321f280190f9400c81dc00640ed0031f080018f84000c760e0063b060031c048018e02400c6a7c006353d00319378018c9bc00c5ef80062f7c00316548018b2a400c537600629bb003137a80189bd000c4860006242e00310a38018851c00c3cbc0061e5e0030db900186dc800c312a00618940030ae20018570c00c25a600612d200307fd80183fec00c1a6a0060d3400305238018291800c0ee60060773003023e001811f000c036400601b2002ff6c8017fb6400bf7ee005fbf5002fc8e0017e47000bec70005f638002f9a10017cd0800be0fe005f07e002f6dc8017b6e400bd5ce005eae6002f4078017a03c00bca9a005e54d002efcc80177e6400bb93c005dc9e002ecf6801767ac00bae20005d710002ea260017512c00ba2fe005d17f002e76580173b2c00b9830005cc18002e4b08017258000b8d1a005c68d002e1d980170ecc00b81da005c0ed002df0f0016f87800b76c6005bb63002dc470016e23800b6b98005b5cc002d9798016cbcc00b60d2005b069002d6d08016b68400b55c4005aae2002d4180016a0c000b4b44005a5a1002d16a80168b5400b3ffe0059fff002ce928016749400b34e00059a70002cbd800165ec000b2a100059508002c934801649a400b1f640058fb2002c67d001633e800b148c0058a45002c3d000161e8000b099e00584cf002c117801608bc00afeb80057f5c002be580015f2c000af3f600579fb002bbaf8015dd7c00ae98200574c0002b9098015c84c00adee20056f71002b65d0015b2e800ad4360056a1a002b3bd80159dec00ac95e00564ae002b1020015881000abec80055f64002ae638015731c00ab43e0055a1f002abc000155e0000aa99000554c8002a90b0015485800a9eae0054f57002a6448015322400a93d600549eb002a39f00151cf800a896600544b3002a1208015090400a7f480053fa30029e728014f39400a74980053a4c0029bbd0014dde800a69c600534e300299198014c8cc00a5f2e0052f96002966f8014b37c00a54b20052a5900293e000149efc00a4a640052532002915180148a8800a402a00520150028ebf001475f800a35de0051aef0028c250014612800a2b38005159b002897380144b9c00a20b8005105c00286d4801436a400a16340050b1a00284400014220000a0bdc00505ee00281ae80140d7400a018000500bf0027f230013f918009f734004fb9a0027c8d8013e46c009ed06004f68300279f90013cfc8009e2c8004f16400277770013bbb8009d894004ec4a00274e48013a724009ce24004e71200272468013922c009c43a004e21d0026fc080137df8009ba00004dd000026d36001369ac009af86004d7c30026a9300135498009a562004d2b10026821001341080099b9c004cdce00265a800132d3c00991ae004c8d7002631a001318d0009873e004c39f0026084801304200097d44004bea20025e0e8012f0740097332004b9980025b880012dc3c0096930004b498002590a8012c8540095f26004af93002568b8012b45c0095566004aab300254120012a0900094b80004a5c00025058001282c00093c500049e270024de200126f1000932a800499540024b7080125b8400928c000494600024903001248140091f6a0048fb50024696801234b400915a40048ad2002442a001221500090bce00485e700241bb00120dd4009024200481200023f5d8011fae8008f8800047c400023cef0011e770008eece00477670023a720011d390008e518004728c00238048011c024008db820046dc100235a98011ad48008d1b200468d9002333080119984008c822004641100230d080118684008beba0045f5d0022e79001173c8008b4e00045a700022bfd00115fe4008ab42004559f002299b80114cdc008a18200450c1002272e0011397000897f40044bfa00224c8801126400088e5c004472e002227000111380008854000442a00022016801100ac0087ba00043dd00021dc08010ee0400871f000438f80021b538010da9c0086884004344200218f88010c7c40085f640042fb200216a08010b50400855c00042adf00214460010a22c0084c66004263300211f400108fa0008432200421910020f9700107cb800839de0041cef0020d4000106a00008305000418270020af100105784008270e00413870020898001044c00081df40040ef80020654001032a000814a80040a5400204038010201c0080b4e00405a700201bc00100de0008024a0040124001ff6c000ffb5c007f93c003fc9d001fd44800fea1c007f07e003f83f001faf8800fd7c0007e79c003f3ce001f8b5000fc5a4007de3c003ef1d001f675800fb3a8007d576003eabb001f42e000fa16c007cc18003e60b001f1e4800f8f24007c31e003e18f001efa1000f7d08007b9fe003dcff001ed5e800f6af4007b126003d893001eb38000f59c0007a86e003d436001e8ef000f47780079f7e003cfbe001e6ba800f35d00079658003cb2c001e47f800f23fc0078d70003c6b7001e24b800f125400784e8003c274001e01c000f00d80077be6003bdf3001ddde000eeef00077318003b98c001dbb1800edd8c0076a28003b514001d972000ecb8c007614a003b0a5001d735800eb9ac007585e003ac2e001d505000ea8280074fb4003a7da001d2d4800e96a400746f2003a379001d0a3800e851c0073e3c0039f1d001ce80000e740000735c80039ae4001cc55800e62ac0072d36003969b001ca45000e522800724c60039263001c818800e40c00071c140038e0a001c5ff000e2ff800713be00389df001c3dc800e1ee40070b0e0038586001c1b1000e0d8800702880038144001bf9b000dfcd8006fa520037d29001bd89000dec44006f1c800378e4001bb6d800ddb6c006e94600374a3001b943000dca18006e0e00037070001b71d000db8e8006d8640036c32001b50a800da854006cfe400367f2001b2f4000d97a0006c7ac00363d6001b0e5800d872c006bf440035fa2001aec2800d7614006b7020035b81001acb2000d6590006ae920035749001aa9e800d54f4006a656003532b001a87c000d43e00069da00034ed0001a666800d3334006956c0034ab6001a45d000d22e80068d7400346ba001a258000d12c00068518003428a001a03a800d01d40067ccc0033e660019e36800cf1b400674c20033a610019c28000ce1400066c9000336480019a14000cd0a00066454003322a0019818000cc0c00065c880032e44001961c800cb0e0006546e0032a370019411800ca08c0064c660032632001921b800c90dc006443e003221f0019017000c80b80063c5c0031e2e0018e19800c70cc006345e0031a2e0018c15800c60ac0062c6200316310018a1b000c50d8006245200312290018819800c40cc0061c500030e280018618800c30c400614740030a3a0018410000c20780060c7e003063f0018223800c111c00604a800302540018024000c0120005fcea002fe750017e40000bf200005f50a002fa850017c4e000be270005ed3c002f69e0017a5b000bd2d8005e5a4002f2d2001787a000bc3d0005dde4002eef20017675800bb3a8005d5da002eaec0017489000ba448005ce18002e70c00172a4000b9520005c6a8002e35400170bc000b85e0005bf3e002df9e0016eda800b76d4005b786002dbc20016ce9800b674c005afd0002d7e80016b04800b5824005a85a002d42d001691f800b48f8005a0bc002d05e001673c000b39e0005995e002ccaf001655e800b2af40059190002c8c80016375800b1bac00589fe002c4ff0016193800b0c9c005825a002c12d0015fac000afd5c0057b12002bd880015dd5800aeeac00573aa002b9d50015bfa000adfd00056c2a002b6150015a20000ad10000564a4002b2500015833000ac1980055d46002aea20015663000ab31800555d4002aaea001548f000aa4700054e6c002a73600152a9000a9544005471a002a38d00150dd000a86e40053fc20029fe10014f0c800a786400538840029c420014d43800a6a1c005313c002989d0014b68800a5b4400529d400294ea001498d000a4c6800522b8002915c00147bc800a3de40051b560028dab00145e9000a2f4800513e800289f40014416000a20b00050ce60028673001424f800a127800505ba00282dc001408f800a047c004feba0027f5d0013ec78009f63c004f7920027bc90013cff8009e7fc004f08400278420013b4c0009da60004e9b000274d800139888009cc44004e2a8002715400137bf8009bdf8004db960026dcb00135fb8009afdc004d49c0026a4d00134520009a290004cdec00266f6001329d000994e8004c6e6002637300130d8800986c4004bfc80025fe40012f0f8009787c004b8a60025c530012d4d80096a64004b1d000258e80012b9280095c94004aadc002556e00129c580094e2c004a38c00251c5001280c000940600049cf40024e7a00126650009332800496060024b0300124a7000925380048f24002479200122f9000917c40048898002444c001215580090aac0048216002410a0011faa8008fd540047b4e0023da70011e000008f00000474a60023a530011c5f0008e2f80046e14002370a0011ab58008d5ac004677000233b700119068008c83400460f6002307b00117698008bb4c0045a540022d2a00115bc8008ade400453da00229ed001142c8008a1640044d4200226a1001128e0008947000446ae002235700110e080088704004404200220210010f4300087a1400439b00021cd80010d9c80086ce4004334600219a20010bf880085fc40042c9200216490010a530008529400425f600212fb001089a800844d40041f320020f9900106fc000837e000418bc0020c5d001056800082b400041276002093a00103c900081e440040bde00205ef001022c80081164004056200202b1001008f8008047c003fefc001ff7e000fefa0007f7d0003f89e001fc4f000fd618007eb0c003f25a001f92b000fbd28007de94003ec0a001f604000fa410007d208003e5ae001f2d6000f8a10007c508003df5e001efaf000f7138007b89c003d948001eca4000f58a8007ac54003d30a001e985000f3ff00079ff8003ccb0001e658000f26880079340003c6ce001e367000f0ed8007876c003c08e001e046000ef5780077ab8003ba1a001dd0c000edbc80076de4003b3dc001d9ee000ec34800761a4003adee001d6f6000eab9000755c8003a802001d401000e94100074a08003a1e0001d0ef000e7b380073d9c0039bc4001cde2000e6300007318000395b4001cad9000e4b40007259c0038fd8001c7ec000e34380071a1c0038a04001c501000e1c300070e18003843c001c21e000e046000702300037e28001bf14000ded08006f6840037842001bc21000dd5e0006eaf00037284001b942000dbe80006df3c0036cb4001b65a000da6c0006d35400366a8001b354000d8fa0006c7cc0036120001b090000d7850006bc280035b2a001ad95000d61e8006b0f400355aa001aad3000d4bd8006a5ec0035036001a81b000d35900069ac40034a7a001a53d000d1d880068ec400344ae001a256000d078000683c00033f080019f84000cf16800678b400339980019ccc000cdb980066dcc00334120019a09000cc4e800662740032e640019731000caeb0006575800328ee0019477000c98200064c10003234400191a2000c81a000640d00031d640018eb2000c6a28006351400317c00018be0000c54400062a20003122e0018917000c3d200061e900030c900018647000c276000613b0003074e00183a7000c11f800608fc00301e800180f4000bfc80005fe40002fc7e0017e3f000be728005f394002f71c0017b8e000bd1d0005e8e8002f1a200178d1000bbbe8005ddf4002ec5a001762d000ba6b8005d35c002e7080017383000b91c0005c8e0002e1ca00170e5000b7c98005be4c002dc8e0016e47000b67d0005b3e4002d7480016ba4000b5258005a92c002d2040016902000b3d180059e8c002cccc0016663000b28d8005946c002c77c00163bd000b13280058994002c2220016111000afe900057f44002bd3a0015e9d000aead80057568002b82e0015c17000ad5d00056ae8002b2e40015972000ac1100056084002adb200156d9000aac98005564c002a8920015448000a97a00054bc8002a38600151c2000a83e000541e80029e420014f21000a6f000053780002993c0014c9e000a5b380052d9c00294500014a28000a482000524100028f7a00147bd000a33c800519e40028a620014531000a1fd80050fec002857c00142be000a0bf800505fc002808800140440009f8b0004fc580027bd00013de80009e518004f28c00276d20013b690009d158004e8ac002720000139000009be28004df100026d36001369b0009ab98004d5cc0026856001342a00099790004cbc8002635400131aa000983e0004c1f00025e740012f3a00097038004b81c00259be0012cde00095d60004aeac00254d60012a6a00094a28004a51400250260012813000937000049b800024b4a00125a400092318004918c00246880012344000910b8004885c00241de00120ee0008fdf00047ef80023d100011e880008ea28004751400238480011c240008d7e80046bf000233aa00119d50008c5f000462f80022f0600117820008b30800459800022a7000115380008a0b8004505800225d800112eb00088e700044734002214600110a300087bf80043dfc0021ccc0010e6600086a78004353c00218820010c41000859280042c8c00213fa00109fd000847d800423ec0020fe400107f2000836100041b080020b38001059c000824900041248002071a001038d000813c800409e400202c20010161000802600040130001fe66000ff330007f000003f800001f998000fccc0007ddc8003eee4001f524000fa920007cbc8003e5e4001f0ee000f8770007bb50003dda8001ec94000f64a0007aa00003d500001e84c000f426000798f0003cc78001e3f8000f1fc000787c8003c3e4001dfd6000efeb00077710003bb88001db94000edca000765b0003b2d8001d73c000eb9e00075450003aa28001d2ea000e97500074398003a1cc001cebc000e75e00073338003999c001cab8000e55c000722c0003915c001c6bc000e35e000712500038924001c2a8000e154000702400038120001be6c000df360006f16800378b4001ba70000dd380006e1b000370d8001b680000db400006d1e800368f4001b25e000d92f0006c1d800360ec001ae92000d7480006b2000035900001aa90000d5480006a2600035130001a698000d34c0006918000348c0001a270000d1370006821000341040019e90000cf470006729800339480019ac6000cd63000663c800331e400196e2000cb70000654480032a24001930c000c986000643f000321f80018f24000c792000634a80031a540018b36000c59b00062518003128c001875c000c3ae000615900030ac8001839e000c1ce0006074800303a40017fe0000bfef0005f828002fc140017c3a000be1d0005e928002f494001786c000bc360005d9d8002ece800174aa000ba540005cb98002e5cc001711c000b88e0005bce8002de740016d70000b6b70005ae90002d74800169c4000b4e200059fb0002cfd800165ec000b2f6000590e0002c870001626e000b137000582a8002c1540015eba000af5c00057408002ba040015b2c000ad9600056508002b284001577e000abbf00055730002ab980015414000aa0a00054978002a4bc00150c4000a86200053b780029db80014d0c000a68500052ce000296700014980000a4c000051ef80028f7800145ee000a2f6000510b000288540014260000a12f0005032800281900013f260009f930004f5d80027aec0013bec0009df60004e830002741800138680009c340004da880026d4400134fa0009a7d0004cd4000266a000131aa00098d50004bf680025fb40012e4200097210004b1d000258e40012ad6000956b0004a4f00025278001278600093c3000496c00024b6000123fe00091ff000489d000244e800120de000906f00047d100023e880011dc20008ee100047018002380c0011a7a0008d3d0004635800231ac00117540008baa000457600022bb000114500008a2700044a6800225300011126000889200043db80021edc0010dd800086ec0004310800218840010ab20008559000424f80021278001079e00083cf000418380020c1c0010486000824300040be000205f0001015e00080af0003ffc0001ffe0000fe640007f310003f370001f9b8000fb4a0007da50003e6b8001f35c000f84a0007c250003dad8001ed6c000f55e0007aaf0003cf90001e7c8000f25a000792d0003c3b8001e1dc000ef7e00077bf0003b7c0001dbdc000ec78000763c0003ab88001d5c0000e97a00074bd00039ff8001cff8000e68c000734500039428001ca14000e39a00071cc000388c8001c464000e0d4000706900037e10001bf08000de040006f0200037268001b934000db160006d8a00036730001b398000d87c0006c3e00035c50001ae28000d5a40006ad2000350e0001a86c000d2d0000696800034620001a30c000d02e000681500033b280019d94000cd7200066b8000330600019830000cac400065610003255800192ac000c804000640200031a880018d44000c56800062b400031058001882c000c2c00006160000305c000182e0000c02a00060150002fad00017d64000bd7e0005ebe0002f0a80017854000badc0005d6e0002e6a80017354000b86e0005c370002dc900016e48000b5e80005af40002d3080016984000b37a00059bd0002c96800164b0000b10c00058850002bef00015f78000ae78000573a0002b4a00015a50000abf600055fb0002aae80015574000a98400054c20002a16000150b0000a714000538a000298180014c0c000a4bc000525e00028e0000146fc000a256000512b000283e800141f40009fbe0004fde00027a900013d480009d700004eb800027100001387c0009b200004d900002679800133cc00098b60004c5b00025e080012f0400096560004b2b000255100012a88000942a0004a1500024c18001260800091ee00048f70002432800121940008faa00047d400023a100011d080008d8c00046c5000231c000118e00008b6c00045b50002293800114940008928000449400022018001100800086e60004373000217280010b9400084c0000426000020e9000107480008280000414000020628001030c000806000040300001fd88000fec40007e540003f2a0001f548000faa40007c580003e2c0001eda0000f6d00007a4a0003d250001e530000f298000785e0003c2f0001dd50000eea800076520003b280001d560000eab0000744c0003a260001ccc8000e664000724800039240001c558000e2ac000707400038380001bdc8000dee40006e6800037340001b630000db180006c7c000363e0001ae68000d7300006a8e00035470001a6a0000d34c00068c2000346100019f98000cfcc00066ca0003365000197e0000cbf00006500000328000019058000c82c000631c000318e000188a0000c450000614400030a2000181b8000c0d80005f7a0002fbd00017a40000bd200005db60002edb00017390000b9c40005c040002e0100016ca8000b6540005a300002d1800016548000b2a000058760002c3a00015e20000af1000056a80002b5300015758000abac00054fc0002a7e00015090000a848000535a00029ac000149f0000a4f8000519600028cb000142d0000a1680004fda00027ed00013c400009e200004e3a000271d000135b00009ad80004ca8000265400012f4800097a40004afc000257e000129000009480000497800024bc00012310000918000047f600023fa00011cb00008e580004680000233f000116980008b4800044e0000226f000110a80008854000437e00021bf00010b08000858400042000002100000105280008294000409400020490000ff880007fc40003f340001f9a0000f9d80007cec0003dd40001eea0000f4480007a240003c660001e330000ee8800077440003afc0001d7d0000e920000749000039780001cbc0000e36000071b0000383e0001c1f0000de400006f1c00036ea0001b750000d8d00006c64000359a0001acd0000d34800069a4000341e0001a0e0000cdd800066ec00032cc00019660000c8c00006460000318a00018c40000c3f000061f4000305a000182d0000be880005f440002efc000177d0000b9980005ccc0002dd200016e90000b4f00005a780002c9c000164e0000b01000058080002b6200015b10000ab38000559c0002a4400015220000a6e000053700002918000148c0000a240000512000027fa00013fd00009d980004ecc00026cc0001366000099080004c8400025b400012da000094a00004a4c00024b8000125c00009088000484400023b000011d800008c68000463400022a4000115200008878000443c000218800010c40000840800042040002080000104000007ff00003ff80001f940000fca00007c680003e340001e900000f48000078480003c240001d960000eca000074580003a2c0001c8e0000e470000707800038380001bac0000dd500006d0800036840001ac20000d6100006900000348000019cc0000ce60000659000032c800019040000c82000062500003124000181a0000c0d00005ec00002f6000017280000b9400005ab80002d58000163c0000b1e000057700002bb800015720000ab9000054480002a2400014b60000a5a00005128000289400013ea00009f500004e3000027180001336000099b00004b40000259c000126e000093700004838000241c00011ae00008d700004500000228000010e00000870000041d800020ec0001028000081400003f380001f9c0000f7200007b900003c500001e280000eb6000075b000039780001cbc0000e1c000070e000037400001ba00000d7600006bb000034800001a400000cce0000667000031e800018f40000c36000061a00002f9800017c80000b8c00005c500002d18000168c0000b08000058400002ad8000156c0000a66000053300002870000143800009d200004e9000026300001318000094e00004a700002420000121000008c40000462000022100001108000083c000041e00002030000101800007ce00003e700001e880000f40000076400003b200001cd80000e6c00006f8000037c00001ae00000d7000006880000344000019300000c98000060e0000307000017580000bac00005a800002d4000015d80000aec000053e000029f000014180000a0c00004d6000026b0000129000009440000476000023b0000111000008880000422000021100000fc000007e000003c400001e200000e78000073c000037a00001bd00000d38000069c0000324000019100000be000005f000002d8000016b00000ad8000056c000029c000014e00000a100000508000025a000012d000008e00000470000021a000010d000007d000003e800001de00000ef000006e8000037400001a400000d100000638000031c000017000000b80000056000002b0000013e000009f000004a00000250000010a0000085000003b800001dc00000e0000007000000328000019400000ac000005600000270000013800000840000042000001d800000ec000005e000002f0000014000000a000000420000021000000d80000068000002600000130000006800000300000008000000400000008000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def arg (i : ℕ) :=
  let w := (windows >>> (46*(i/2))) % 70368744177664
  let x := w % 17179869184 + i%2 * (w / 17179869184)
  (x+1-21000+100)/162
private def val (i : ℕ) := (counts >>> (29*i)) % 536870912
private def edge (j : ℕ) := j*400000
private def boundary := unpack 0xf8388503dcd0580f62eb903d4a7ac0f4252003cc83800f21c2a03c4614c0f013ec03bc3ba40ee09e303b416fc0ec016f03abf3d40e9f77703a3c9740e7ede5039ba75c0e5e554039380780e3dba0038b5b400e1d224038334e00dfc7b9037b0da00ddbf870372ee540dbb72b036ace640d9af8a0362ac1c0d7a645035a85680d59da0035265cc0d3959b034a44340d18ceb03421fac0cf833a0339fc540cd7b1a0331d9500cb72520329b8bc0c969da032198280c761ec031974940c559a8031158bc0c3515d030937ac0c149e703011b1c0bf42cb02f8fc100bd3b9102f0df080bb340702e8bd5c0b92b5202e09d840b723bf02d881280b51be102d05da80b313aa02c8419c0b10cda02c023980af057702b809940acfe1202afee240aaf81a02a7d6e00a8f229029fbdfc0a6ec110297a2340a4e467028f85440a2de1e02876cd40a0d79f027f51f809ed1440277395c09cca9f026f1d8c09ac4c1026705f4098bf20025eeda4096b8800256d40c094b21d024ebc08092abd90246a680090a6ee023e933008ea1d202367d1408c9d83022e6b0408a9816022657c808892b9021e41900868dda02162b1c0848877020e1a9c082846a0206087c0807fd201fdf66c07e7b8c01f5e40007c766f01edd30807a729601e5c0580786de501ddb1800766a0401d59fc0074670301cd9580072639301c58890070608b01bd798806e5c7401b56da406c59f901ad647806a579501a556fc0685456019d4dbc066516d019542200644f06018d39240624cf6018530b80604ba8017d2ac005e4a3d0175255405c48ae016d1df405a468d016516cc05844fd015d141405644a90155108c05444a5014d10480524405014510fc0504488013d10f404e4518013515d004c4608012d1ae804a46a001251a9c0484676011d1d5c046486c011526280444ae5010d30040424cb70105385c0404f8200fd41d003e521500f54dfc03c553900ed5c5c03a587c00e569680385c3800dd7934036613300d58e2c03465d600cda1cc0326a6800c5b2780306f4c00bdc9cc02e757800b5e49c02c7c9000adffdc02a832c00a619540288a5f009e3930026927800965af00249c0d008e8408022a61d0086a9e8020af87007ed52401ebb8e007709b801cc8cc006f3fa001ad68c006775dc018e45f005faf30016f3b50057f590015061d00503aa0013187a004889d80112ce70040dcdc00f425a00393a3c00d5b450031a26400b7680002a157800994ef0022950c007b706001b2af4005ddbe0013bfd0003feb6000c2d8c00213f7000452f40000000 30
private def pos := unpack 0x15d4ae9574aba55d2ae9574aba55d2ae9574aba55d2ae9574aba15d0ae85742ba15d0ae85742ba15d0ae85742ba15d0ae85742ba15d0ae8573ab9d5ceae7573ab9d5ceae7573ab9d5ceae7573ab9d5ceae7573ab9d5ceae7573ab9d5ceae7573ab9d5ceae7573ab9d5ceae7573ab995caae5572ab955caae55722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c6ae3571ab8d5c6ae25712b895c4ae25712b895c4ae25712b855c2adf56fab7d5beade56f2b795bcade56dab6d5b6adb56d2b695b2ad856c2b615aead556a2b515a2ad05672b35598acb565ab21588ac35602af556cab5559aac1556aa8553aa99542a9b54b2a4d51aa8954229f14eaa6e534a9914b8a55527a90d474a30515a87542aa0b50127d93d09d74e226cd34298f4bd259d2a893f49424491f68e3464a2c112087242b20e102c7f53e99eb4f1276139d1c34db86ac33e191cc225d82cd1564a2a4cb23d908877e34d1618828000 13

private def fits (j : ℕ) :=
  let e := edge j
  let t := pos j
  let b := pos (j+1)
  decide (t ≤ b ∧ boundary (j+1) = boundary j + window e 400000) &&
    (List.range (b-t)).all fun u =>
      let i := t+u
      let x := arg i
      decide (e ≤ x ∧ x ≤ edge (j+1) ∧ val i = boundary j + window e (x-e))

private def Result (j : ℕ) := count (edge j) = boundary j ∧
    ∀ i < pos j, count (arg i) = val i

private theorem start : Result 0 := by
  refine ⟨by decide +kernel, ?_⟩
  intro i hi
  have e : pos 0 = 0 := by decide +kernel
  omega

private lemma advance {j : ℕ} (h : Result j) (ok : fits j = true) : Result (j+1) := by
  have inc : edge (j+1)-edge j = 400000 := by unfold edge; omega
  have rhs : edge j ≤ edge (j+1) := by unfold edge; omega
  have slice (x : ℕ) (l : edge j ≤ x) (u : x ≤ edge (j+1)) :
      count x = boundary j + window (edge j) (x-edge j) := by
    have ht := shift (a:=edge j) (n:=x-edge j) (by omega)
    rw [Nat.add_sub_of_le l,h.1] at ht
    exact ht
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨hl,hs⟩,hv⟩ := ok
  constructor
  · have f := slice _ rhs le_rfl
    rw [inc] at f
    exact f.trans hs.symm
  intro i hi
  by_cases li : i < pos j
  · exact h.2 i li
  have h1 := hv (i-pos j) (List.mem_range.mpr (by clear * - hi li; omega))
  rw [Nat.add_sub_of_le (le_of_not_gt li)] at h1
  obtain ⟨lx,ux,heq⟩ := h1
  exact (slice (arg i) lx ux).trans heq.symm

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem compiled : Result 248 := by
  have h := start
  have h : Result 1 := advance h (by decide +kernel)
  have h : Result 2 := advance h (by decide +kernel)
  have h : Result 3 := advance h (by decide +kernel)
  have h : Result 4 := advance h (by decide +kernel)
  have h : Result 5 := advance h (by decide +kernel)
  have h : Result 6 := advance h (by decide +kernel)
  have h : Result 7 := advance h (by decide +kernel)
  have h : Result 8 := advance h (by decide +kernel)
  have h : Result 9 := advance h (by decide +kernel)
  have h : Result 10 := advance h (by decide +kernel)
  have h : Result 11 := advance h (by decide +kernel)
  have h : Result 12 := advance h (by decide +kernel)
  have h : Result 13 := advance h (by decide +kernel)
  have h : Result 14 := advance h (by decide +kernel)
  have h : Result 15 := advance h (by decide +kernel)
  have h : Result 16 := advance h (by decide +kernel)
  have h : Result 17 := advance h (by decide +kernel)
  have h : Result 18 := advance h (by decide +kernel)
  have h : Result 19 := advance h (by decide +kernel)
  have h : Result 20 := advance h (by decide +kernel)
  have h : Result 21 := advance h (by decide +kernel)
  have h : Result 22 := advance h (by decide +kernel)
  have h : Result 23 := advance h (by decide +kernel)
  have h : Result 24 := advance h (by decide +kernel)
  have h : Result 25 := advance h (by decide +kernel)
  have h : Result 26 := advance h (by decide +kernel)
  have h : Result 27 := advance h (by decide +kernel)
  have h : Result 28 := advance h (by decide +kernel)
  have h : Result 29 := advance h (by decide +kernel)
  have h : Result 30 := advance h (by decide +kernel)
  have h : Result 31 := advance h (by decide +kernel)
  have h : Result 32 := advance h (by decide +kernel)
  have h : Result 33 := advance h (by decide +kernel)
  have h : Result 34 := advance h (by decide +kernel)
  have h : Result 35 := advance h (by decide +kernel)
  have h : Result 36 := advance h (by decide +kernel)
  have h : Result 37 := advance h (by decide +kernel)
  have h : Result 38 := advance h (by decide +kernel)
  have h : Result 39 := advance h (by decide +kernel)
  have h : Result 40 := advance h (by decide +kernel)
  have h : Result 41 := advance h (by decide +kernel)
  have h : Result 42 := advance h (by decide +kernel)
  have h : Result 43 := advance h (by decide +kernel)
  have h : Result 44 := advance h (by decide +kernel)
  have h : Result 45 := advance h (by decide +kernel)
  have h : Result 46 := advance h (by decide +kernel)
  have h : Result 47 := advance h (by decide +kernel)
  have h : Result 48 := advance h (by decide +kernel)
  have h : Result 49 := advance h (by decide +kernel)
  have h : Result 50 := advance h (by decide +kernel)
  have h : Result 51 := advance h (by decide +kernel)
  have h : Result 52 := advance h (by decide +kernel)
  have h : Result 53 := advance h (by decide +kernel)
  have h : Result 54 := advance h (by decide +kernel)
  have h : Result 55 := advance h (by decide +kernel)
  have h : Result 56 := advance h (by decide +kernel)
  have h : Result 57 := advance h (by decide +kernel)
  have h : Result 58 := advance h (by decide +kernel)
  have h : Result 59 := advance h (by decide +kernel)
  have h : Result 60 := advance h (by decide +kernel)
  have h : Result 61 := advance h (by decide +kernel)
  have h : Result 62 := advance h (by decide +kernel)
  have h : Result 63 := advance h (by decide +kernel)
  have h : Result 64 := advance h (by decide +kernel)
  have h : Result 65 := advance h (by decide +kernel)
  have h : Result 66 := advance h (by decide +kernel)
  have h : Result 67 := advance h (by decide +kernel)
  have h : Result 68 := advance h (by decide +kernel)
  have h : Result 69 := advance h (by decide +kernel)
  have h : Result 70 := advance h (by decide +kernel)
  have h : Result 71 := advance h (by decide +kernel)
  have h : Result 72 := advance h (by decide +kernel)
  have h : Result 73 := advance h (by decide +kernel)
  have h : Result 74 := advance h (by decide +kernel)
  have h : Result 75 := advance h (by decide +kernel)
  have h : Result 76 := advance h (by decide +kernel)
  have h : Result 77 := advance h (by decide +kernel)
  have h : Result 78 := advance h (by decide +kernel)
  have h : Result 79 := advance h (by decide +kernel)
  have h : Result 80 := advance h (by decide +kernel)
  have h : Result 81 := advance h (by decide +kernel)
  have h : Result 82 := advance h (by decide +kernel)
  have h : Result 83 := advance h (by decide +kernel)
  have h : Result 84 := advance h (by decide +kernel)
  have h : Result 85 := advance h (by decide +kernel)
  have h : Result 86 := advance h (by decide +kernel)
  have h : Result 87 := advance h (by decide +kernel)
  have h : Result 88 := advance h (by decide +kernel)
  have h : Result 89 := advance h (by decide +kernel)
  have h : Result 90 := advance h (by decide +kernel)
  have h : Result 91 := advance h (by decide +kernel)
  have h : Result 92 := advance h (by decide +kernel)
  have h : Result 93 := advance h (by decide +kernel)
  have h : Result 94 := advance h (by decide +kernel)
  have h : Result 95 := advance h (by decide +kernel)
  have h : Result 96 := advance h (by decide +kernel)
  have h : Result 97 := advance h (by decide +kernel)
  have h : Result 98 := advance h (by decide +kernel)
  have h : Result 99 := advance h (by decide +kernel)
  have h : Result 100 := advance h (by decide +kernel)
  have h : Result 101 := advance h (by decide +kernel)
  have h : Result 102 := advance h (by decide +kernel)
  have h : Result 103 := advance h (by decide +kernel)
  have h : Result 104 := advance h (by decide +kernel)
  have h : Result 105 := advance h (by decide +kernel)
  have h : Result 106 := advance h (by decide +kernel)
  have h : Result 107 := advance h (by decide +kernel)
  have h : Result 108 := advance h (by decide +kernel)
  have h : Result 109 := advance h (by decide +kernel)
  have h : Result 110 := advance h (by decide +kernel)
  have h : Result 111 := advance h (by decide +kernel)
  have h : Result 112 := advance h (by decide +kernel)
  have h : Result 113 := advance h (by decide +kernel)
  have h : Result 114 := advance h (by decide +kernel)
  have h : Result 115 := advance h (by decide +kernel)
  have h : Result 116 := advance h (by decide +kernel)
  have h : Result 117 := advance h (by decide +kernel)
  have h : Result 118 := advance h (by decide +kernel)
  have h : Result 119 := advance h (by decide +kernel)
  have h : Result 120 := advance h (by decide +kernel)
  have h : Result 121 := advance h (by decide +kernel)
  have h : Result 122 := advance h (by decide +kernel)
  have h : Result 123 := advance h (by decide +kernel)
  have h : Result 124 := advance h (by decide +kernel)
  have h : Result 125 := advance h (by decide +kernel)
  have h : Result 126 := advance h (by decide +kernel)
  have h : Result 127 := advance h (by decide +kernel)
  have h : Result 128 := advance h (by decide +kernel)
  have h : Result 129 := advance h (by decide +kernel)
  have h : Result 130 := advance h (by decide +kernel)
  have h : Result 131 := advance h (by decide +kernel)
  have h : Result 132 := advance h (by decide +kernel)
  have h : Result 133 := advance h (by decide +kernel)
  have h : Result 134 := advance h (by decide +kernel)
  have h : Result 135 := advance h (by decide +kernel)
  have h : Result 136 := advance h (by decide +kernel)
  have h : Result 137 := advance h (by decide +kernel)
  have h : Result 138 := advance h (by decide +kernel)
  have h : Result 139 := advance h (by decide +kernel)
  have h : Result 140 := advance h (by decide +kernel)
  have h : Result 141 := advance h (by decide +kernel)
  have h : Result 142 := advance h (by decide +kernel)
  have h : Result 143 := advance h (by decide +kernel)
  have h : Result 144 := advance h (by decide +kernel)
  have h : Result 145 := advance h (by decide +kernel)
  have h : Result 146 := advance h (by decide +kernel)
  have h : Result 147 := advance h (by decide +kernel)
  have h : Result 148 := advance h (by decide +kernel)
  have h : Result 149 := advance h (by decide +kernel)
  have h : Result 150 := advance h (by decide +kernel)
  have h : Result 151 := advance h (by decide +kernel)
  have h : Result 152 := advance h (by decide +kernel)
  have h : Result 153 := advance h (by decide +kernel)
  have h : Result 154 := advance h (by decide +kernel)
  have h : Result 155 := advance h (by decide +kernel)
  have h : Result 156 := advance h (by decide +kernel)
  have h : Result 157 := advance h (by decide +kernel)
  have h : Result 158 := advance h (by decide +kernel)
  have h : Result 159 := advance h (by decide +kernel)
  have h : Result 160 := advance h (by decide +kernel)
  have h : Result 161 := advance h (by decide +kernel)
  have h : Result 162 := advance h (by decide +kernel)
  have h : Result 163 := advance h (by decide +kernel)
  have h : Result 164 := advance h (by decide +kernel)
  have h : Result 165 := advance h (by decide +kernel)
  have h : Result 166 := advance h (by decide +kernel)
  have h : Result 167 := advance h (by decide +kernel)
  have h : Result 168 := advance h (by decide +kernel)
  have h : Result 169 := advance h (by decide +kernel)
  have h : Result 170 := advance h (by decide +kernel)
  have h : Result 171 := advance h (by decide +kernel)
  have h : Result 172 := advance h (by decide +kernel)
  have h : Result 173 := advance h (by decide +kernel)
  have h : Result 174 := advance h (by decide +kernel)
  have h : Result 175 := advance h (by decide +kernel)
  have h : Result 176 := advance h (by decide +kernel)
  have h : Result 177 := advance h (by decide +kernel)
  have h : Result 178 := advance h (by decide +kernel)
  have h : Result 179 := advance h (by decide +kernel)
  have h : Result 180 := advance h (by decide +kernel)
  have h : Result 181 := advance h (by decide +kernel)
  have h : Result 182 := advance h (by decide +kernel)
  have h : Result 183 := advance h (by decide +kernel)
  have h : Result 184 := advance h (by decide +kernel)
  have h : Result 185 := advance h (by decide +kernel)
  have h : Result 186 := advance h (by decide +kernel)
  have h : Result 187 := advance h (by decide +kernel)
  have h : Result 188 := advance h (by decide +kernel)
  have h : Result 189 := advance h (by decide +kernel)
  have h : Result 190 := advance h (by decide +kernel)
  have h : Result 191 := advance h (by decide +kernel)
  have h : Result 192 := advance h (by decide +kernel)
  have h : Result 193 := advance h (by decide +kernel)
  have h : Result 194 := advance h (by decide +kernel)
  have h : Result 195 := advance h (by decide +kernel)
  have h : Result 196 := advance h (by decide +kernel)
  have h : Result 197 := advance h (by decide +kernel)
  have h : Result 198 := advance h (by decide +kernel)
  have h : Result 199 := advance h (by decide +kernel)
  have h : Result 200 := advance h (by decide +kernel)
  have h : Result 201 := advance h (by decide +kernel)
  have h : Result 202 := advance h (by decide +kernel)
  have h : Result 203 := advance h (by decide +kernel)
  have h : Result 204 := advance h (by decide +kernel)
  have h : Result 205 := advance h (by decide +kernel)
  have h : Result 206 := advance h (by decide +kernel)
  have h : Result 207 := advance h (by decide +kernel)
  have h : Result 208 := advance h (by decide +kernel)
  have h : Result 209 := advance h (by decide +kernel)
  have h : Result 210 := advance h (by decide +kernel)
  have h : Result 211 := advance h (by decide +kernel)
  have h : Result 212 := advance h (by decide +kernel)
  have h : Result 213 := advance h (by decide +kernel)
  have h : Result 214 := advance h (by decide +kernel)
  have h : Result 215 := advance h (by decide +kernel)
  have h : Result 216 := advance h (by decide +kernel)
  have h : Result 217 := advance h (by decide +kernel)
  have h : Result 218 := advance h (by decide +kernel)
  have h : Result 219 := advance h (by decide +kernel)
  have h : Result 220 := advance h (by decide +kernel)
  have h : Result 221 := advance h (by decide +kernel)
  have h : Result 222 := advance h (by decide +kernel)
  have h : Result 223 := advance h (by decide +kernel)
  have h : Result 224 := advance h (by decide +kernel)
  have h : Result 225 := advance h (by decide +kernel)
  have h : Result 226 := advance h (by decide +kernel)
  have h : Result 227 := advance h (by decide +kernel)
  have h : Result 228 := advance h (by decide +kernel)
  have h : Result 229 := advance h (by decide +kernel)
  have h : Result 230 := advance h (by decide +kernel)
  have h : Result 231 := advance h (by decide +kernel)
  have h : Result 232 := advance h (by decide +kernel)
  have h : Result 233 := advance h (by decide +kernel)
  have h : Result 234 := advance h (by decide +kernel)
  have h : Result 235 := advance h (by decide +kernel)
  have h : Result 236 := advance h (by decide +kernel)
  have h : Result 237 := advance h (by decide +kernel)
  have h : Result 238 := advance h (by decide +kernel)
  have h : Result 239 := advance h (by decide +kernel)
  have h : Result 240 := advance h (by decide +kernel)
  have h : Result 241 := advance h (by decide +kernel)
  have h : Result 242 := advance h (by decide +kernel)
  have h : Result 243 := advance h (by decide +kernel)
  have h : Result 244 := advance h (by decide +kernel)
  have h : Result 245 := advance h (by decide +kernel)
  have h : Result 246 := advance h (by decide +kernel)
  have h : Result 247 := advance h (by decide +kernel)
  have h : Result 248 := advance h (by decide +kernel)
  exact h

end LaneSieve

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.windows,
      Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.table61]
  intro i hi e he
  have f : LaneSieve.pos 248 = 5588 := by decide +kernel
  have h := LaneSieve.compiled.2 (2*i+e) (by omega)
  simp only [LaneSieve.arg, show (2*i+e)/2=i by omega,show (2*i+e)%2=e by omega] at h
  exact h
