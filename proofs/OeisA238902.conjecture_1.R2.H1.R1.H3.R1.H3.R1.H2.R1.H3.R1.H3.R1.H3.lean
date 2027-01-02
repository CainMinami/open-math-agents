import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1

/-!
A direct segmented sieve on the progression 21000 + 162*i + 79.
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

private abbrev pred (i : ℕ) := rough (21000+162*i+79)
private def count := Nat.count pred

private lemma append (a n : ℕ) :
    count (a+n) = count a + Nat.count (fun i => pred (a+i)) n := by
  unfold count
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ pred (a+n), ih,
      Nat.count_succ (fun i => pred (a+i)) n, Nat.add_assoc]

private def window (a n : ℕ) := pop (primeBits ds a 400000 21079) n

private lemma shift {a n : ℕ} (h : n ≤ 400000) :
    count (a+n) = count a + window a n := by
  rw [append,window]
  congr 1
  symm
  apply pop_spec (S:=400000) (by decide) h
  intro i hi
  have e := bits_spec (a:=a) (r:=21079) correct_ds (by decide) (by decide) hi
  rw [show 162*(a+i)+21079=21000+162*(a+i)+79 by omega] at e
  exact e

private def windows : ℕ := 0x713ef3378e0520f86706f25305ceb5b26244f6bca223c7395adea1dbd4c06a28198d36b77bf24ada57cddb9c06af1ab6d8b9555d1ddaf63d81157f6b73e967584da06e10a53916368d3a1ca1d8bb4e12952d62df677745157bf7d6e90355d6c1128471d72915ec522759678c67433d60bfe9c517957ef808d4ddd5deec41f05155ae788344a555bb8cd777f55622384d7655160d35f29153823559c4e54d0e64291a15294a1aecdd54799688f4395098982fcf153c72b8e91314ebb72b947f53908147192d4db140c7de9d3664a4c32754d8d2075c8ed36038d372f54c489b02caa530f310e93ef4c30e39f590d2dca02e51fd4b2b6922c9bd2b3387752af4a862541d48d28a00e573514a10288c4f2d27b334791eb49bde4fe52c526994799091499a93e4cb3d263b728332b48f718274f7d2097af391f547a67099cb9d1d28900d3b94733021245f51c41747f21d45f2c338516d1742bd1123345b9ea4dc2f5168cba0918f4597b11bc15d1603e53d25945041951cf3d1388fea75cb43df25fec59d0bd2bbf723942642c3448850937891953f42009ec3c8a50725ecf34a141b379464ed505f0c0e91f5417149c8d605056d6157119413a65aa4c05040ede971df40cd0e8d42ad02852f2b52d404a2eea50dd00d1ab252733fe873a04f24ff1f4e3f54b3f86e33ad8b4fcc1ae5d3273eda730a4854fa92eb1b1f13e79b5d3c96cf9918bfb5013e444e3b42ccf8652adf36b3dd92bbfc54cf60ef4eb5953d43fc5f41bcf4bc0c7f2b33d19c231c8b4f2c165f30593c7bb128c55cf17080c129f3c47253dc2c4f01f36032753bddbab7e19cef22fb3530d3bbe2ecf45b4ee281fd92bb3b6aaa4acbbced80ee3b0773b21cd50c6e4ec5d42b31133ae36cbcca9ceae78e076473a9af0084734ea42589704f3a5ce85ec674e800a33b72f39f5b75544e4e68f9fd90e93999b269607ce614c2670c53970dbbbcd34e51f7b7d207392902eacf24e451d34517538eb9a97c63ce385c169213385ce4c3c8b4e14b12c137338021d014fa4dfdfef7f30737e3e4dc4034de757ccd0d7379364c6ce2cdcbcd1b132336f3371445ccdb7c79872bb36d5195acc7cdb05a77918536998c4949ecd8d7cec71c1362c1c5d4becd8613bf52bb360e76154f8cd774091f07d358df3b7d1acd61085f11a5357a439b43f4d5c20afb3e93521e5efd3a4d4609ae514334ca0528c4acd2d9f487059348f7b70477cd1eff367549344b54b7c82cd06b17db06b34112515c6eccf82cabd27933d70d2ec69ccf0f29dd2f333a6c38d553cce74097b17933764a97c29ccd8c035f12133595268d294cd1835fb0ef3332dd69515ccca50fcb097331f9c634b64cbe4ddc31db32efab8ed604cb2635770733299bf24519cc9a806b322d326065714f3cc90edd0f25d3230945e57b4c875f82b2ed31ee1d1fcc3cc76cbc1332331d1c988cabcc721272d28131a28422cd4cc618ac7f1db317cb0784584c51064312e1311e5de44b7cc3e3047925930e61053c704c327abb336530a4622740bcc11d643d3b93034a863483cc03db07d26730061fdec74cbff3bb0d2572ff3a6c7468cbfa96df702b2fce6e11ce1cbecb03490fb2fa04f85c41cbe371b2d0832f7b5f364af4bda3a9211172f5695574714bd1065971ab2f285599428cbc7c894528d2f0386ebd1fcbb31d49f1532e8349f9c74cb9c3f9631392e67ee8244b4b90dc72523b2e15dca5c4bcb80f17731d52df18e92441cb759687f1a32dcd564f41a4b6ece1f918b2da92e8f48acb63836871512d731c7ec634b58495a12dd2d4f13f6c094b48969272c32d196040c764b441a4c70b92d07653ac80cb3b1cdbf42d2cadb9fecc14b26f8e8f1eb2c6680fb5384b1769e952b72c4bfb7750dcb0a21df94c72c1faddec7dcb037984506f2c05146c4a4caefa6f2749d2bb5b1f142acae6d8ff11792b89b18a4bacae02e0631852b6f33dcc3b4ad75f1491a92b54b0d84f34ad0c6a0b1532b3a72f2c27cac17f4870bd2afd4032c3a4abd1d5452392aebb427ccd4ab235e1d0b32aaead5e445caa74cc6f3932a946360c35caa2ea90d0b32a7a39ee47a4a9c659fd1cf2a690edd48eca981784f1192a4efe974344a91930231752a3d9fe8c45ca8d36cc91bd2a2c3114c174a86c6ea12e52a1292f1470ca7e299293dd29d6133c466ca73543ef10729b38243409ca6450efd2bd2988c1eacbdca5dde1f536f296eed27c40ca599944324b29555ebec6eca5337343211294441194794a4cc74f33352921e2de4524a443cfdd0ef29083f115154a3990a5303328ddb7c349bca354a79112b28c43026cfa4a2eedc8932f28b34423ca2ca2aac5ff1ef28a22cfc444ca2448ae91792888c2114ae4a200ef750852877c77fccd4a19b78971d3285e724ac9d4a1367fb51d9283cdab44754a0b0200f2b3282392e1c1aca06cadfd1b5280a43d54854a00769a543527cf5ebdc3549efae80928f27b648e4c88c9eb7accb191279d4173d2d49e53e5211ad278caf76c3449e117e2d271277c06e8c1449d48fe672352749efac53149d06b70f10927393b95459c9cc3e2872072728a1b5c7a49c81201d24f2717e7cecc449c1de78925526d5b81b47049b35d30917f26c5325847c49ab1ff7350526a45221c4cc9a4f50af1f3268b8f59437499ec34b902f2672f1e0c72c99aa994d1132641a39cc37c98e58ab961b2631313847c498a4393313f2620f41bdbdc984242a52ab26004544c2f497e0cf4331525f0049d488c977ec68b13125d786f44aac96dbc8450ed25aeec6c482c969b6bbb42b259ec49348fc965a43b5221258e5a1449c49618a67f26f2575e5e0458c95b76e5b1f32565c5fe4a3c9556a05715f254d7276d0549515765f0eb253d56f654bc94d502170712524fc8454049433c5a369b24fca63cc4a493d27b5b0d524dc52cec53c935124df0cf24cc6138419492f2015d09524ac5eaa45ec9271863b2f324945dbf4d1c9231953b179247438634c84917085f11112454279944f49110e49504d243c3996450490915e291552414812c413c90122ea342323ecbb3147048f934bdb3e323dcefb5473c8f54020d0fb23cd202f41ac8f14c30f10d23bd31e5c5f48eb5649732323a5738e46fc8e7686872b52395c2ae43748e374a1f1a12385fa42c1dc8d9accc71cf235ecec9c7948d5bd70121d232fb3a350648c9f3ecf14923200408c97c8c60ab9f0af23088b53456c8c02826b24d22f8abc742fc8bc3de6709522e16960c7248b46ebf508722c2138ac4548ac972fb231228b98cfc2548a0f3a5b0772274553f444c897484fd26b22554887c92c893680cf0a12245d365493c88f8b38304122271b79c3ec887dcbad12d2217c46648e488400a49051220842154bdc88021c7529321f8c94648cc87c4564145f21e95df5c7f4876864c748b21d26f98c844872b2e2122321c330b0c88486eda81111d21ac192fc0948635afcf05d216f072067dc859dbea70d1215838bec4c485429e65059214921ebc36c8505e45529b2139d504417c84c8b93108b212ab168c09c848c1ec50d9211b6c6bc56c844fba310f9210c73abc51c8413dc1740b20fd73234bfc839a9d931d120df1b31ce24835e41c90ef20d00eaad6ec830396a71df20a30916c38c826df7cb03b2093f36cccf48231ed5d18b207d56dfc46481d770dd099206e647ac884819bb8a30a1205f7e22cb14815fcfcf0dd20506655d84c80e7d5f90c520328949488480ac280328d202388ef474c80700a211112014a15142b48016d3f138f1ff6d4c5c2547f8241331b71fd9155dc4bc7f28e9272811fc2dae4c3147eed654d3391fb4075558447eb2a1250cb1fa55c8846c47e7811510fb1f969aabd16c7e3cc8692291f5b84ef46a47d51001142b1f4cdb33c41c7d1634674f91f3e27524d9c7cdb36eb31f1f2f7ec5c4f47ca09b9d1251f0afb9648a47bf1ce1723f1ef5362c4c2c7bb782070e71ee688d8483c7b7cba731571ed7e9cac7547b427c4f2071eb39524c5247ab15faf11d1ea519e64b4c7a771fd713f1e80a953d6a479e556212631e7215b4432c79ab96c917b1e63abe844b4795504dd7371e4e11234ed4791b374b2271e3f80404f2c78c51ddf15d1e29fd4c441c788b1efd1371e1438abc6fc78348e1105d1e05e6f9c33477faca734311df02b35c50477a3f67921b1de1e2c04d34776b02d71bf1dcc889f45547715538d0ef1dbe193cca5c76db74b51f91da8b02bc4dc768629173df1d9a632fc72c764d34a50951d8534da43ac75f8592b5571d76e590499475bef33128d1d68afc8425c75867ec31291d535fa8553c753134291d31d454e99c06c74f8a68f6fd1d371bbfd8d474a39ae111f1d1aae5d41e4744eac830ad1d0ca6a3c2bc73ddcce30e71cdb57fcc38c7335228b1911cc63085c9dc72fd172918b1cb8563346ec728d9a272f31c9c5eefcc0c72558c430cf1c8e5200445c721d53c905d1c79603bc62c71ae112b0851c64945fd764717674e32bd1c568a7ac6a4713e3b311551c4899eec86c70eb24dd2351c33bd3ace4470b35c6f0d71c1ed848c20c704405c51b51c0a1512ccec700cdcdb3051bfc40f5451c6fd57cc31b71bee77ecc65c6f9dfe4d2a91be095ef486c6f668cff0d11bcbf2e4c69c6f13fced0811bb7320a47146ec15f471fd1ba969c9c7146e8a34e51df1b9ba69d43246e5348ed1111b8e113ac3146e1ca3a31a91b797a6ec1fc6dca68c12851b6bd79546846d9402ff4f71b5e1ab9c0ec6d5ce64132d1b50737848cc6d0b68bd0bb1b3c136045fc6cd52be506d1b2e900f4d446c9ed25f2b11b20f5abc8c46c6855550951b1331eccd546c3158032ed1b05801d477c6bfab43d0431af7db08c7146bc443db23f1aea5cdfc4346b8e76ff0dd1adcc4f4ca346b5838e72611acf5a4645ec6b077c312531abb3938c3ec6ad150772d71aa6c4ff43546a8071e33551a99783544b46a4abb431791a8c0a594c2c69fad0c324f1a77fbcdc5dc69c4ec5b0e11a63dc0f45b4693ea5d11851a42468cd4e468ee93951611a34f1acc78c68b9337b1491a27a195444c6883b9e902d1a1a4c02c39c684e818f6a11a0d0d6c49a4681990192e319ffcb13482467e4504702f19f26604426c6794a86b05719d7e94f414c67453a5317119cab0e7cc7c670ff0c711919bd62e8c6bc66db9fb50cd19b055b8c1c4668c76e3803199c8994ce7c663d109b17f1988a0dfc89465edfca13351974e6bc431c659f3879421195aad135064651b609520b194069ad43dc64e7d20d1671933646a42ec64b3c6290e519265f7a5104647f5c4b43d19195599448c644b44a914f190c4f6143bc6416e21f0f518ff2c8842ec63e2888710318eb9fc043b46395185950718debe8641dc632d80e713318c4eac95acc62f9e09306f18b7ee414d8462c53f8b11f18aae748c0dc62921c2d18b1897a181447c622ae1d11dd187dcb39c65c61dd744514918641cf9c54c615d74f129f18511d89da24612ac81916d18445ffdc31460f846f70b31837a327c52460c4d411527182ad015c7246091e989125181e191744f4605f22d1075180b06e243646012d4b106b17fe3ce746ec5fdf8f3311717f1837646d45faca97312717e4d323c0ac5f79e5df26517cb7ed0c7c45f147edf07117b87c28cda45eaf699b06b17a58202c59c5e7cc30b48f1798e472cb845e4a4795261178c5a7442fc5e1834571ad177fba6ac28c5de5bc9507d17731648c3345db3168f08d1766816bc7845d80ff15123175a031044d45d4f15213b3174d770bcaac5d1cfd7b1d51740eaac41145ceaa8d122b173465e6cb4c5cb864151011727df05c0d45c8682ed13f171b7482c1dc5c54eaab293170f07fbc4445c2353613bf16f621de44945bbfa8d13b716e9bed1442c5b8daf4d09516dd4870c6dc5b5c1c7905d16d0c0a64e8c5b2a4fe107d16c461eb45dc5ae05ec10f116abe6bcc0dc5a96b5f70c9169954b4cb3c5a4cc82f1af168d1e3e42745a1c097f6fb1680e035426c59eb1bb5115166e7e6bc1a459a16b1314f16623c6bc47c5970ab0731b16561132c2245927405b2751643a39ac95458f64fad221163787ffc97458ad33c711d162535924bfc587bff5d37d1618eaa0c8c4584b9f2d1d9160cd01f465c581ae1071471600ba86443457eac26523b15f4ac2349bc57ba10c10a715e881c643e45789dc610d115dc5d08441c57590e0d26d15d03b18444c5710e7a31e315be4c77c1e456e0a56d33915b23542461456b04c453e515a62166474c56506f6f1eb158e308f427c55f13eab1d315765909552455c181c527b156a472a4304559121db063155e502a41cc556176bf3a11552695a48bc55324edd0f51540a105c3cc54eaa7cb0a11534c483440454a387b51131522f712cc145474092334d15170b75c5ac5444539312f150b1f1844a45414bccf08714ff57c144f453e5ee3f2e114f394cf41d453b6a07105114e1dd8642ec536fce971e514d6079e435c5340591107714ca2e7e43d4531164e919714be862942ac52e2bc8d21114b2ddb042d4529d045358114a16813460c526dc43112b1495955bc72c523efba10d114840b05458c51f8e4bd23b147850a2437451c9e96b0fb146ca84441cc519b40e905d146110654a94516cc5990a1145550864814513e2fd334d1449bdcf41c450f863af13114329148c6d450b3510d2e7142706f248ec50851e7725d141b76cc4a7c5056d9db105140a3fd847f4501205e707d13f9269f41744fcd3b0f0ef13ed8d2ac31c4f9f468d12713e210bfc5744f7145e32c313d696b94b844f43755310d13cb3266c6844f15b10908313bfb7c4c3c44ee81c5d08513aeb089c5fc4ea44e1d24113a34f56c1044e6012b90ad1392534eca9c4e32c3033391386f7b1c3b44dee4c5d2031375db8a422c4dc12615077136ab2b84d1c4d93e1f3067135f57dac3bc4d6694bb0591353f3e3c6644d39259b1dd1348a86243e44d0c3b210ad133d61374b844cded0f52d513320d40c4ac4cb17f651851326ac03c6f44c8422451d1131b70af4ca44c5733370fb1310432d52f44c2a9a51255130505854e744be73b5708b12f4394e497c4bbac0fb13712e93435c2dc4b783b7d15112d87e1640a44b4b9bdd1b312cd6497465c4b1f816316712c2417bc3544af2f48f10f12b7302b475c4ac698c30b912a67b2f4c144a83ef2b115129b728f4f6c4a57d4b748112907f25c8a44a2bdd332d51285558dc3ec49ff32970dd127a3b5ad53449d353bb24f126f4a4f4d8449a6fbd312b12644bf256b4494f5d7b041124e673ac25449238c831f112435f3943d448f785dd1f312385e56c3b448cb8c330c512227387c73c487415ff05f121775a756644847df650b5120c8c9b4714481c6b7322f1201a312c40447dbd29f0e911f17ea0471c47b094cf33b11e6adc3601c4785125b1c311dbdbe049844759de8d3fb11cbae624894471929b315311c0e2124e8446ee080119311b60e3ec67446ad5b8517911a08b5bc874466cd91b1031195d957c3244641e24b065118b1043c3bc4616cbb10df11805da6c7e445ebd58b15b11759514408c45c0f01104d116ae81244ec4595faaf4d9116025c2c2ac456bc5c913b1155a747ca3c454136d5139114b095dc1ac45171b3b2ab11406af6405c44ec40471531135cdf2c38c44c23013129112b3bf144944497b0cb0411120af7ac644446d703f01111160e0a4e6c4443437f163110b824146444418ad751171100e12e424c43ee3c5906710f653ac442c43c42da106510ebbf5ac9c4439a0de909710e15790416443704b8f0f510d6e1a3485c434676e909310cc62274764431c7d991df10c1d758cabc42f2887f3bb10b776b4c56442c975fd39310ad2e06c284428b26592db109d79974f34424c338b0ff108dcb2140fc4222c24f0ad10839be3cefc41f9b09d07d10793e8747d441d0168d0a7106ee267c8fc41a7032b29f1064a6ff45c4417e1b5304d105a55e541c441548e9d0e7105001da48e4412b68ef0d71045b72bc62441023a17051103b6b86c08c40d8e39759d103134bbc46440b077a71bd10270be541944087581d13b101cbd6bc5bc405e55f56bd101273b8494c4035ae651ff10085c9cc2dc400cb19f0290ffe085341dc3fe3dbe11510ff3df49c6b43fbaf0df22d0fe99cf3d1843f9229f12ed0fdf774e552c3f69bac70a50fd56f16c1f43f414a971150fcb3ad643a43f18ae610710fc12d38423c3ef039b733f0fb6f61f43ec3ec7808907d0facc11bd0a43e9f2d651930fa2c371c02c3e76e4b51710f98b3c3c8cc3e4eec5d11b0f8eb3ca453c3e2696b708d0f84ab9353c43dfe7faf0870f7aa6e5c86c3dd6ac310710f70b8bdc1743daee0310cf0f61aded4a643d72fdb90cd0f57b49743f43d4af91d0b30f4db8cbca3c3d22e70f1e50f43ce3c45cc3cfb3b330730f39dd5044dc3cd386796a50f300481cf343cac637f0690f261d45c2ec3c84951b1850f175f57c7ec3c4966ab0db0f0d8b2fca643c2255cf1750f03abeb43843bfb041d1e30ef9de0446a43bd3b37508b0eeff930445c3bac19f30710ee618e2c4d43b84d7031730edc64eec3643b5df9b70950ed28daacabc3b36d8ef07d0ec8db4fc51c3b100eb925f0ebf13c3c39c3ae908c53cb0eb562b7ce6c3ac1f3451010eabac19c8343a9b40814fd0ea1ea804a543a74480b0cb0e983f2ec2a43a4da1690d10e8e9a45426c3a26f7c30250e84e1c6c35c3a007d7d0470e7b4d44468439da06051130e6cfb23419439a0957d07d0e636088441c397a2cab1670e59bc01c2a43940895324f0e4b5abe46cc391a47750590e41dc79468c38f3f18507f0e383862c3a438cddacb0f90e2ea1b2424c38a7c8972930e251ab3c83c388159273590e1ba4afc83c385b55c90590e1210e241943835718b11f0e0884274cb4380f05216c50dfef7f7c2f437e9214915b0df59602c35437c338670ff0dec1ba6c49c379d54ab1950de29886456c3777a1e92e10dd9302c4bbc3751ddb32250dcfb7d44214371969b113b0dc1ac93410c36e109f505b0db393d4c0e436bba50342b0daa38534404369657190cb0da0e32040a4367114071c70d97a7cf483c3639775913b0d89b49dc18436145a931750d807337c8c435ef209d2930d771d99c32435c9e8370b30d6dc91d417c35a4ce6703f0d6486235154357fe2010d10d5b64a7c204355a9d7f0390d5213f644b43535f9bb1970d48e361c6d4351118eb09f0d3fb44eca8c34eccb230f70d368f4640dc34c853ed1510d2d85bf461434a3eeb32150d2459e74f6c347f0d4f22d0d1b40a44464345ac4832450d1227f6c09434364f030950d08f7f3c53c3411c98f23b0cfff5aa489c33ed7f071250cf6e844501c33c98a791ef0cedd483c69c33a540631430ce4c0334cbc338116510ef0cdbbd9f49cc335cfcb30230cd2ac9246ac333897dd0790cc999b0c83c3314df310e10cc0a0fcc07c32dec0570d10cb327a5d42432ba59934370caa07f64b24329688dd1370ca12f9fc2cc3272e80b0270c9841fe414c324f3d2b0b50c8f4d16d004322b77870590c866b4849cc32080f0f2870c7d8735436c31e4144326f0c7494b8e0f431c035e51a30c6ba82f4614319cd2850db0c62c206c1c431796daf1bb0c59e5bd5b3c3155d60129b0c4c9fc6438c3120fe8109b0c43e0f4c21c30fe11f308f0c3b2355c31430db03cb05d0c325f18c3bc30b7e55d1470c2988d0c6e4309460275070c20bccfc24c30601eaf1850c13b2014364303d0dbd1fb0c0ada3f45243008a6b93cb0bfdc687409c2fe5d7110710bf51197c3a42fc2c7d116d0bec5620c4dc2fa006bf0350be3b668c0342f7d9eef08f0bdb196d41042f5a9c590ef0bd2626cc5d42f3858d51d10bc9dc4e42942f1646030c30bc1407441642ef37fed3230bb896b846d42ed133053910baffcb842a42eaedda711b0ba78590c2f42e8d18ed1310b9ef77ec1642e6ad1fd0470b96710b434c2e48ab852410b8ddc4c417c2e2643071350b854a3d444c2e03f9bd2a10b7cc4b2c3cc2de1eaa318b0b744a0d4bb42dc06e512450b6be43ac0dc2d9e9c030810b6372dc47042d7ca91503b0b5b024dc8942d5b6e0d1fd0b52a7cec0a42d39e18b3dd0b4a43adc3fc2d18143b0910b41ca93c3442cf6911d04d0b3969abc2642cd4f7471070b3118acc49c2cb3f1d50710b28ce74459c2c925d5122d0b20650ac1342c70d2a717f0b18028ac6042c4f63832150b0fa5c2c1b42c2e485f0230b07731cc1ac2c0d61451c50aff3891c2d42bec5e8b0650af6fae7c0ec2bcb511d0b10aeeae9ec47c2ba9fefd1970ae659f846142b88ea4b1510ade193cc56c2b67db1d0770ad5e37845242b46e5e31210ac572c8c02c2b057ecb0d10abd43b7c0bc2ae4655f0db0ab5040ac23c2ac3ef3519f0aacf55ec8242aa387b511b0aa4d7cb44f42a82e74b08f0a9c9cd7430c2a6215fb0b30a94844bc2bc2a4196ab0c90a8c4f29477c2a20d30119d0a84303f44142a0084df0e90a7c205341e429e016c304f0a740a39455c29c02d0915b0a6c1299c16429a008812ad0a63f1c2422c297fc79d0150a5bed704884295fdabb05f0a53f575cb6c293f7a0116d0a4bdd3a4b7c291f89350470a43ed84c2b428ffa5811310a3bf34c4cb428dfc3b30d50a33fad3453c28bff57d14f0a2c0689c74c28a02ced14f0a24193148bc2880788f30b0a1c38274464286101f108f0a1447c54654284125150ab0a0c4c35cad42821528f0fb0a047196c50c280218a31db09fc9937452427e28aa903b09f4b1db462c27c2ab1d05709ecc0d4c1d427a349ad05f09e4ec89d33c2784272f14709dd25d0c72c2764b7e707b09d53cb2c7dc274562e906109cd660943942725da2303b09c5931ac3942706890f14509bdb9d5c25426e711d32c309b5e3cac40c26c802351a709ae30a0c3d426a96e5103b09a6823e46d4268a8d650d7099ebde3428c266bc39d1cd0996ff9bc53c264cac0f0d1098f5774c234262e2adf4130983ebb8cf4c260056f706f097c440dc79425e1e94318b09749d244be425c319b306b096cfcbcc41c25a4d92d00b096562d0c6dc2586337d0af095dbbe2c0a42567d9070d109562561c1a4254975bf129094e9568c3ac252b46fb3ab09471b5b40cc250d281f40f093f8a47c58424ef17e11310938040449b424d1088d01f09306b2dc64424b2f1cf07d0928fcd4426c2494b29f02b0921725fc1dc2476e2330590919f127cd14245907310e309128e69c1ac243afaf92ed090b0f23c5dc241d622d05909039bd4c44c23ff9f3b11908fc2a75c40c23e1af530a708f4b33b437423c415431d508ed531cc1dc23a6730308108e5f0c647f42388c70909508de85f8c9ac236b051103d08d71d1dc25c234d58db1cd08cfac77c09c233041e718308c868d8421c2312e3ab04108c106dfc68422f58cf50ef08b9c800484c22d8aa3d07b08b28bd2c08422bba44510708ab2bf043ec229e31f305308a3eec243ec228162b9323089cb09e417c22645ed7021089579dc4194224757f51ed088e4505c1e4222ac3b510908871aba4164220e3dd90e5087fff98c04421f1c5110490878ce09468c21d49f1d0b908719a77407c21b821a904d086a796942fc219b7b2d10708634b62c58c217ee495313085c1594c32c216232e70e70851800544f4213794174e5084a5052cee4211b0a2114b08433599c0d420fe88c3043083c1ec5406c20e2221509708350522414c20c61a3d06d082df764420c20a99f7f05f0826e703467c208d65e5149081fdf3245b4207166690710818d18440742055712906b0811dab4540420394fa9023080ac697c04c201d6fd92210803dbabc6742001d02126107fce51f465c1fe5bce102d07f5fb97438c1fc9e6fb1a907ef0128c5541fae39690a507e82159c1441f92a4fb0ef07ddad6cc7b41f69461b0d507d6d80ec5841f4d633703d07cffddbc10c1f323d791cb07c92001c1b41f16bdbd4af07c24bdb40f41efb5fa359707bb6932c3d41edfdcb905b07b48b62479c1ec4634f16107adba31c1c41ea9755b05907a6ef85c50c1e8e291d04d07a02c42415c1e7326790830799689c40941e58253321d0792a814c2641e3cb20f02f078bd4aa42dc1e21d51f07d078511ab4b441e06df7f187077e616fc2241dec4d0b2690777a52bc0a41dd17d351d30770fefc410c1db6b1c118b076a420bc58c1d9bc6010df076394d741f41d811bd509f075ced40c2e41d667d2d2c107564bed43ac1d4bddc11ab074fa42a41f41d3159b30810749142341fc1d17038b10b07427ab1409c1cef8ce328907388fc3c1ec1cd51bff0190731fff0c1941cbaea1506f072b7214c54c1ca0b4e90e10724da0344fc1c866f2914d071e58d7c59c1c6c0c690bf0717bc29c1941c51ab45183071132e540d41c37a2ef219070aa7ffcae41c1dcb2713f070427fcd04c1c03bdcf26b06fda1fec2941be9ab2345d06f72725c7c41bcfe8bb05306f0d08642841bb64dc331506ea592e4d9c1b9c9a1310306e3fa7340f41b82c5c514906dd800844641b694cc103b06d71a1e44bc1b4fde5160506d0ca47c5241b36525104506ca7ab141341b1d140f02f06c4110441a41b037f8135106bdc150412c1aea346d1e906b76a00c5cc1ad109ed34706b1105442ec1ab79afb0bd06aabf7447141a9e3c9f1f306a46fa445b41a8524fd1b9069e201a46941a6c06270730697d94142bc1a531d9b09306919dd642041a39eefd121068b57fac0741a21228b1fd06853057c3241a08187b07d067ef34f42fc19ef45fd0990678b277457419d666f30f506728b54420c19bdb907123066c54a9c56419a514fd1b706663b5f43dc198c65570ab066002a0430c1973d77b1f90659eef8c734195b6a7f0af0653c7a6444c19430f7714f064dbe17c5e4192ac2e937706479d37c084191223313230641768cc4c418f9c61f0a7063b5e3d494418e1293903b06353a95c31c18c8c0e7093062f25bec52418b00a2b125062912ef46dc189833c302906230f30c01c18804d732b3061d171b420c18686ac10bd06171d8c474c1850797910706112006ca0c18389ee50f7060b2772c53c1820ce33357060534f7caac1808b70925105ff3833450c17f12df51cf05f950f0443c17d95f7516105f360b1c1cc17c1daf310305ed85c7454c17aa26af1e905e789e342b4179259591c105e19e834434177abdd905705dbca09453c1763705321505d5ec0f45b4174bec430a305cd1874c4cc17289fb33ad05c73d1fc86417119bdf1f505c181b142a416fa57632f505bbb588c5cc16e32c353bd05b5ef55410c16cc222704305b0178548cc16b4bf9b00f05aa543fc134169dc2791b705a48b9cc2f41686bb8d123059ebdbdc624166fc9e105705990a1b41341658b3a51c10593598dc49c16420cc106b058dadad42ec162b67dd047058801b441a41614b56308705824ee7418415fdfd09083057cb16ec20415e776ed0e305770a32c2e415d0e4af26105716a4f46ec15ba1081063056bab48c34415a3531d05305660a43431c158cf9b11ab05607c02c1dc1576c0f3095055ae35ac1bc15607f0f05f055546cb4b4c1549f837039054fbb90c2dc1533a24f205054a2053c184151d65a321b05449e21444c150738e3077053f1d2ac28c14f10cfb05b05398a11423414db2519233053404a0c59c14c54ab5081052e8e42c46414af06af04705290c7247cc14997dfd04d0523a1a1c3a41483a1eb071051e1fd1c1cc146da4f91fd0518b00fc1e41457d02919305132f3e420c14421adb1b3050dd900c704142cc70522505087449c30c1416e4f7037050306aa41641401509910d04fd9707465413eb7bb328704f83775c61413d66fe929504f2eff5479413c1242102904ed90f94d3c13ab8d730a104e840ae417413961fb312b04e2e53ec20c1380a2af01b04dd8b7bc114136b89ef02d04d843a640c4135677d501104d30d2741dc1341996502b04cdcea84704132c9c9d47304c8845fca241317f74940504c35e4dc2fc1303059105504be1c4ac13412edc62304304b8c8d3c2e412d8bc3b02d04b39919c04412c3f47f16d04ae6c11455412af97b914704a94c91c25c129ad5012f304a41ab34044128629ab24f049efb8e486c1271aa974610499deb043a4125d2f950290494befec11c1248caaf10d048fa67e45ac123449d70e9048a7db3cb041220000b0a70482e2194a0c120160070c7047dc175492411ece06d0b90478b16fc49411d8b6070ed0473b3d8c33c11c47d231c3046e9aea42ac11b052891c704698fa641f4119c3665135046482ab4394118815b94a3045f87d7c11c1173fc9b23f045a8ade48f4116078a1047045598c9c1a4114c59b31f70450932bc0d411387d59203044bac86c6241124ac4f1fd0446bcc844b411111c630950441d74041d410fda55f01d043cf417c1cc10e9d28f14d0437fbe94d4c10d5ec29085043305a1c66c10c2630703b042e2dc7412410af17a33eb042953d7426c109b904d01104247233c1c410880f9b293041f95b2c44c1074b3cf041041ac3f5c1f4106136770ad0415f1b9c0b4104dfed714f041111a042ac103abf45053040c4b0ac4cc1027a31517f0407856ec4e4101495032810402c086c0e4100171810c503fdeeef42f40fee666303703f93875c89c0fdb56a12bf03f47993c4ac0fc86a6508103efb939c9440fb57c3f0bd03eb112a44240fa2d76f07b03e66049476c0f904af921303e1bea14a4c0f7d82e328b03dd0014c2b40f6ac26d47303d85d7cc1c40f583b5f17f03d3b51ac3ac0f4586db0c903cf073e42040f32b93f07703ca5e5646c40f2071e514d03c5d29bc7ec0f0e05630f503c13e51423c0efbb29f02b03bca157415c0ee95c9d0f103b815d846840ed755050cf03b38c5f42a40ec52fbf0ff03aeffa244f40eb2d2652e303aa6d19441c0ea076072e703a5de45428c0e8e5f3f48d03a15b47d16c0e7c4e2f2ef039cd741417c0e6a636130d03985142c0840e58608b0150393e3af43d40e468eff171038f66ca44d40e3488c9151038ae2e448240e2298390a9038677a243a40e10daa50710381fa6f49cc0dfef8ad01b037d825743e40ded353d05b037919fb404c0ddb9aed0a50374b5dcc32c0dca4de710903705fdc40ec0db8c58703f036c054ac1bc0da75ec30830367af9bc2240d95ec4710d03635104cc540d8460030df035eea6641c40d7302210bf035a9b65429c0d61efb10cb035652f4c0bc0d50ccd9065035214f1cb940d3fa2ab0d7034dcc4dc77c0d2e9f4b09703497f4ec20c0d1d774713503454000c09c0d0c44190ad0340f874c1940cfb64a3011033cb425c1240cea595718303387ddd424c0cd98e532090334497a42240cc8c07703503300e56c4a40cb811fd035032be26e46dc0ca721bd0690327af0241fc0c9659f30f303238000c0d40c85d50f16d031f6681cb540c75448117b031b4eddc1d40c64d4f702903172493c2cc0c54773f013031307e045e40c43e1871cb030ee43ec1a40c335e81045030ac54840ac0c22e9f51fd0306b126c2840c1281371a5030293b946540c02571121d02fe9130c2440bf2031f22102fa860bc1c40be20cb304102f68108c69c0bd1dc1701b02f26ea6c3140bc1b5db09502ee6c5745e40bb1be4909b02ea661f404c0ba1c60d03b02e67440c7640b91c99736902e26895c1c40b81af2b1b702de783cc73c0b7222d108102da8d27c1940b62545b08702d6979fc59c0b5290a90f102d2a791c4bc0b42cd3d0c502cebe90c2240b333a9508902cadac0c9ec0b23c8f116702c701fb430c0b14293d03f02c32183c1e40b04a6df0f102bf4351cd7c0af543f104102bb64c1c2ac0ae5c34d0a102b77802c4540ad63c9f03b02b3a65f44d40ac6f27f08d02afcf21454c0ab7b82922702ac0859c1e40aa85a971a702a8290fc13c0a9928810ad02a46029431c0a89cf7d07702a08c5c423c0a7aa77d08f029cceb1c3340a6ba8a7053029903a0457c0a5ca74113b0295426cc6240a4da44711702918917c8ac0a3eb07717b028ddb444b7c0a30197707b028a2936ca340a214c5307d02867374c0cc0a126ce71bb0282bffcc20c0a039723063027f0aad43bc09f4e4511cb027b6731c7f409e656c703b0277bfcf427c09d7bdb318b02741d14c3e409c93f31185027083a043ec09baca1b047026ce846c35409ac5ac90c702694bbf40a4099dec5f1990265aa3141d4098f5bcd0510262142d4d1c0981111b331025e8021cbd40972d7ff06f025af1f649140964954902902575d8c47f4095644691310253ce22433c0948494508b02504f8dc20c093a47a117b024cd28b4234092c49cd155024951cdc24c091e54490450245d57947dc091068c705302426233424c0902b5a9255023ef689405c08f4e665053023b7993c7a408e6f3c305f0237fde942bc08d92105129023493e5c59c08cb63491d902312619423c08bddd3705f022db8efcd1408b0249905d022a5e43c5b408a2a8b906b0226ffa0c19c089514e30dd02239cdfc56c088794892a102203a054454087a2b33035021cdc90c52c086cb92b04502198488c0cc085f6087101021629dc41040851ff9f18f0212ded94ffc0844e2a7165020f9704c45c0837caf90c7020c43074924082a7e4d08f0208f4b9ca64081d4f8d09b0205b19641540810354519102026f0546dc08033c5112901ff3a7c42c407f6512704501fbf3a9c23c07e96dbd1fb01f8ba21467407dc53610b701f57786c95c07cf77f10b301f24b01c0dc07c2acaf04f01ef1145c80c07b5fb070e901ebdd07c0d407a923992ad01e8b376c254079c90f901501e5939145e4078ff6f55d301e2699d46f40783589106d01df45a8c1240776ba1b1db01dc1fd7cb9c076a43ad1bb01d90084c1fc075deacd0a701d5f729c4740751a98314f01d2db1d47dc07454f8913501cfcd0150540739132715301ccbb4dc474072cde8520701c9b960428c0720c0cb06301c6b26a413c0714920915b01c39e26c0cc070871d110d01c09d27c94406fc8daf00d01bd9c515a3406f0541f04d01ba9513440c06e456e702301b79783c07406d884e322f01b4a392445c06cca60302d01b1aa49c08c06c0cd6d36501aeb40c480406b4fd8105101abc021c60c06a92a930ad01a8cae248f4069d2b4d19101a5d480c914069178ff10701a2f31a47240686003f02d01a01856c224067a922713d019d2de342cc066f0755263019a48dbc31406637d510b10197712f40ec065803570ef019497e446a4064cb1272330191bf7a411c06410c5d2b1018ee151c5240635e033053018c10b041a4062a83b308f01893cc4cbe4061f7cc301101867c0b41b4061484c93370183b864c1ec06095a0d1550180ed50c40405fe3b37081017e285fc1d405f301e5141017b5eddc1f405e809e303b0178a485414405dd1b7b12d0175e62542fc05d20bb7089017327aa402405c72b4b12501706bfe423c05bc5e4d031016db3d3ca1c05b163ff057016b01f6c1ac05a6b76d03b0168517f40c4059be74317f0165aa6b4884059150f31b90162f9a3c91c0586ad290a30160561f4854057c2633031015db1a0c22405719d3b1ef015b138144340567117508901587d9cc164055ccee50f10155e748c0d4055259c50a70153491442fc0547f23b1fd0150b39444c4053dabdd1a1014e20b8cd140533686f1b5014b92cdc3fc05291a8b065014902fac13c051ed7f705f01467c0347340514e53510d0143f9a8cc54050ad6811a70141701d413c0500e85f13b013efbf4420c04f6faf907f013c82ccc80c04ed0da70af013a07ecc5ec04e31727099013786dbc09404d918511c301350fee4b8c04cf64b171101329ddbc57404c5bba92b701303465c32404bbe1bf15b012dbf02c1f404b23255047012b5717423c04a8808b3030128f2a8c034049ee7d110101268435c24c049538e308101241ef0c33c048bc1d905f0121c179408c0482658d029011f74c4c31404791de5087011d197d407c046fb58d175011abc1742e404663d87389011865c144cc045ceb6702101160d21461404537a812ab0113b8284384044a4009061011167a6c1fc04411cbb17b010f289fc27c04380c37141010ce136c42c042ee951161010a8e874b9c0425bac904d0108524d434c041cd1010e50106120c411c0413f43103d0103e0a1c4cc040b16f103501019e44414c0402129509f00ff61aa420c03f926930b100fd3423c2ec03f06fef1a100fb0ad6c61403e7ae3116100f8d4fc408c03defba702f00f6a83a410c03d653d109b00f483ecc1f403cdbd9f00b00f253d8c19403c50ea512500f03179c13403bca53912500ee1476c56c03b4160901700ebffa5ca9403abb8d302900e9d709c1b403a3368506d00e7cb62417c039b0f1708300e5b78743fc0392b3e102b00e3a3ac44ac038a5c9901b00e184acc1bc0381f24d0df00df6e8fc2a40379847304300dd539042e403714e3b02f00db528d404403693f8f06700d951eec19403613c6107300d758e841dc03591e5906500d549a4440c0351224f08900d34e2444340349221b04100d14d13c17c0341391b0b900cf523dc27c03395b1b03500cd5b8fc08c03318cb504500cb721dc6e40329e08116500c9823b41f403223c5520900c790f6c1c4031a773103b00c5aac046ac0312cdaf01f00c3c34640fc030b490700900c1dbf9c36403039b5d0bd00bff4a6c32402fbff6f08f00be14ebc7b402f496c502900bc367a40a402ed209714f00ba5834c86c02e59d0f04700b87b3943b402de3b6f09500b6a15c420c02d6ba590a700b4c5aac12c02cf668922700b2f5b0c55c02c841a706f00b13376c04402c127eb1c700af6285c34c02ba048916100ad9a4246a402b2d27900b00abcb9b441402abb60902d00aa0dc7c67402a4bd0905900a84aca4074029db23120500a68ed7437c0296d2e706d00a4d086c09c028fd13709900a3137ac97c0288e6870dd00a1621cc1f402822e49119009fa96642d4027b42c9041009df95ac80402748b652a7009c47a146e4026dca510d1009a99d741440267195701d0098f458432c02606545259009745cac05c0259c63f0670095a131c18c0253459915d0093fdb140ec024cc7ed09b00925e4545240246326f0b90090bbc644d4023fa8a1019008f1d5ec03c02392fc313f008d841dc12c02330149157008bf349c80c022c99cf183008a604e427402264a7d1790088c70741d4022001e907700873823c2040219b87b03b0085acd742f40213aa530b5008425e447bc020d8a490db00829d1dc30402076395215008113f04144020147e9045007f9362456c01fb43cf045007e0e20c11401f547dd12d007c96b7404c01ef705b125007b2542c18c01e9a7e91a30079a4be46bc01e3977305900782d83c39c01ddceb30270076bd44479c01d811ef0bb00754d1a452401d254031490073e036468c01cc9ac303b00727792c2c401c7208109f0071133f41ac01c17ac3229006fac094f1c01bbf21f00d006e4c0742ac01b65ce30f1006ceb88c37c01b0f1cd0f9006b84ddce6c01ab6ba929d006a2c7b40d401a5ef6104f0068cc29405c01a080df0e7006777124264019b1c6300500661fa141240195e0d50390064d1b2c56c0190a29318700637d1a4044018b66ef4d1006231b2c33c01863f8503d0060e6d2c4dc0180fc7303f005f98f3c47c017bc741105005e50c341140176b8d3233005d08c6c31c017199e305b005bc3eec7f4016caa1d05d005a8ba440cc0167b417251005950ea46140162c3411b1005816e7daf4015defaf0410056e036428c01592cf90610055add1c3f40154459109b005474ef428c014f77eb02d00534586c054014ac5d722500521a844bbc014613c51370050eb8741a401415d9d0e3004fc094c2cc013cbcdf1af004e9a5d4314013818af011004d727940a4013389df04f004c5007420c012f0d91093004b38bcc0fc012a9f750d1004a1a8bc1c4012617f50f90048f68447440121b72d0650047da564194011d39890930046c5ba47ac0118fd270530045b591c2740114c2632930044a80d44940110857f03b00439719462c010c4c390790042892c424c01081c6f109004185a642440104020114500407f5c443c00fff551035003f7a2cc1ec00fbe05707b003e74d1481c00f7ba3f095003d6e1b45ec00f3b2f111f003c6cdb41ac00efc3e3021003b769c4cbc00ebeea51ad003a7e7ec0ec00e8063102b00397e83c63400e41aed2ff00388be8c03c00e03a4f08f00379224417c00dc67ef1050036a10bc1bc00d8b30b04d0035b57dc0ec00d4f5911290034c8c1c19400d146d90d70033ddf8421c00cda7b51030032f383461400ca150d0cb0032133f459c00c67c0911100312b11c2cc00c2e7810fb003049b2c15400bf784b023002f6d90431400bbfced065002e9050424c00b894ef1e5002db90e468c00b539a5053002ce139c0a400b1d6c90bd002c0fa0456c00ae989b183002b3cb6419c00ab3185229002a6512c13400a7f7b30c5002999c8c3ec00a4bd0b03f0028cbc3407400a1a56b0330028026c4134009e76fd04900273a43c074009b5fd91e500267628c244009852890bd0025b187c19c009540ef07f0024ee5444fc009233a50bf00242c2341dc008f2baf1cd00236ac4c9d4008c368f01b0022b1ec44ac00894f9d0330021f955c41400866fe30b900214393c9840083a6790590020908f40ec0080e9931e3001fdf83c58c007e1a270b9001f2da44314007b525d185001e7bf045840078982f07b001dce90c32c0075e8810b3001d27b9456400734fe3187001c8053c4840070aa0513b001bd91bc44c006e25bf2bb001b3886c5c4006b961d07d001a971b40c40069281f1530019fcb040740066aaf503500195c0f433400643a030f10018bd7940c40061cb11177001825534164005f7e7b02f00179118428c005d1edd0290016fea0c164005ad32b04d00166ce1432c00587ccf0c10015d5aac2e400564a1f11100154a8cc0ec00540f170b30014bce044dc0051e51b1bd00142e5e4484004fb4f70530013a6b3411c004d8bcb06f0013208a44e4004b7a5720700129eb547240049728b0d100121a74432c00476bcd0ad00119d0ac13400457ac508500112262caec004393090290010a50dc41c0041a9cd0a700102df2420c003fbdc7037000fb11f417c003dd3830a5000f39e442fc003bfdf703d000ec6d74574003a2dd3095000e554c42540038777f1eb000de46c40940036b2d9017000d755ac1ec0034f885097000d08f5c0dc003358430c1000ca0fc40ac0031a9330d1000c33c5c1f400300d430b3000bcfaf42f4002e77850cf000b6cf5c2cc002ce7bd0df000b0803476c002b609d0bb000aa90840e40029e30f08f000a49b3491c0028661910f0009eb8a414c0026f9e10630009926d41dc002590b10cb00093a564134002436cb0cf0008e348c0cc0022e01303500088c4a41cc002186f90dd00083774c14c002037470c50007e346c16c001ef2f9059000796ec432c001dbced037000746dbc1dc001c83170350006fac3c084001b5c710590006b1514144001a30cb0c90006681dc0cc0019141302b0006212241940017fe430830005dd7442440016eacd053000598d5c2840015dea303f0005565642bc0014da8507d0005155ac2fc0013de0d03d0004d7e243140012e43700500049bb4414c0011fbbd0ab00046312c764001115f905f00042950c41c00102fa10230003f115c064000f5b1f0470003bc3d4284000e8483011000386bcc514000dbaf7017000355e1417c000cf1c109b00032440428c000c2d230ef0002f485c0bc000b749d1190002c6284204000ac2eb0f500029c45c56c000a1abb0410002719b414c0009721305900024925c0cc0008d6bb1bb000221d040ec0008392f0950001fa4bc15c0007a5ed0470001d782c4dc000719b90590001b4bd41ac000692c510f0001936640dc00060e570c5000174c44204000595cf05f000156bcc21400051c7d03b00013a14c3a40004af4b01700011e3ac26c000441c506b000103ea45b40003ddef0650000ec4f40ac000380ab0390000d545437c0003248f0b30000bed241e40002d2c304f0000aa66c184000284db077000097fac24c000239ef0a50000859b44740001f6ab06b00007567c07c0001b5e105f0000658dc0a400017b0f02b00005816c11c000146a103500004b3dc0a4000113dd06100003f5540740000e819019000034fac10c0000bff300b00002b9340e400009c9d0af000022f6409400007e0505500001ba4c134000060cd01d00001537c2040000496306f00000fc3403c0000357d01100000ba14134000025bd02f000007d2c01c000018d104d000004d3c07c00000f4700b000002d440440000080f00d0000016640a40000036d0250000007f408c000000f101900000014c0340000001100100000000c00400000001
private def counts : ℕ := 0x7bf5e203dfaf081d32c580e9962b06ad5bb8356addc168f9220b47c91059974c02ccba6015b43ce0ada1e703f6a2401fb51200f31f420798fa1037e73a01bf39cc0dc127006e0937036cff581b67fac0d4476206a23af032a076019503a80c981a2064c0d0032592b0192c9580c15414060aa0a02f8464817c23240bc72c605e396202d6f22016b79080b336280599b1302cac0e016560700b1bfda058dfed02b8080015c04000ad7dda056beed02b58d1815ac6840ab3b340559d9802a5ffc0152ffdc0a8fe920547f49029e4f0014f27800a629da05314ed028dd840146ec200a0648e0503247027e6ca813f365409ea02a04f50150275d1c013ae8dc09d434604ea1a00274aa1813a550809d113404e8899026a2850135142409a712604d389202696348134b19c098cd5c04c66ac0260e9281307490097772404bbb91025b92d812dc96c09621ee04b10f40257c21812be108095a77204ad3b802551a5012a8d24095163204a8b170253f788129fbc4094e5c004a72e0024eae081275704091fa1a048fd0d0243c648121e32009033f004819f802400fa012007cc08fbd1a047de8d0235b39011ad9c808d263c046931d0233dd58119eeac08cc77a04663bd0232bfa01195fcc08c81220464091022dfef8116ff7c08b39de0459cef0224913011248940874052043a029021855f810c2af8085e71c042f38d02151fb010a8fd0084d6560426b2b0212a488109523c08436f40421b7902108098108404c083f302041f980020ebbd01075de80833d6e0419eb7020b31a810598cc082726a04139350206fd081037e7c08191ce040c8e60203d6e8101eb70080b280040593f0200b1b010058c807f7a5203fbd2701fb24280fd921007e5aa403f2d5201f807a00fc03d007dd64a03eeb2401f64d380fb269407d3a8803e9d4401f2ddc80f96edc07c06e003e037001ee0fb00f707d807b58a203dac5101ecafe80f657f007a527a03d293d01e79b200f3cd90079a5be03cd2df01e5ea200f2f50c078f82203c7c1101e285500f142a8078768003c3b3d01e182780f0c13c077f57803bfabb01ded5d80ef6aec077a01c03bd00d01dc7e000ee3f0007709c803b84e301da7ec80ed3f640764a6803b253401d82af00ec1574075f4fc03afa7d01d62aa00eb1550074cbde03a65ef01d2dae00e96d640740e6e03a073701cfe5d00e7f2e8073cf62039e7af01ce93b80e749dc073505c039a82e01cc44f80e6227c072e76603973b101ca4c280e526140727e340393f1a01c5b8a80e2dc5407159a2038acd101c2d0180e168080709f580384fab01c1d9f00e0ecf406fe574037f2ba01bf43500dfa1a806f0322037819001ba1fd00dd0fe406e5e940372f4a01b928c00dc945806e21ce03710e701b741600dba0b006d03e003681f001b3be680d9df3406cc6b4036635a01b2c8c80d9646406c4d0a036268401aeaaf80d7557c06b961a035cb0c01ae06e00d7037006b6d88035b6c301ab31000d5988006ab8640355c3101a85ea00d42f50069efbe034f7de01a67dd00d33ee8069777e034bbbf01a44fd80d227ec068b07e034583f01a271b80d138dc06839200341c8f01a094480d04a1c067fd3a033fe9d019f07480cf83a0067ae0a033d702019d79780cebcb806736e00339b70019c8ab00ce4558066fb520337da7019b53080cda984066c10e0336087019ab3900cd59c80665e400332f1e019929280cc9490065fc4a032fe23019669300cb349806538040329c02019491080ca4884064e97803274bc019309f00c984f40649bd20324de80190eb780c875b8064141a0320a0d019003c00c801e0063edc4031f6e1018e7ed80c73f6806365d2031b2e8018d49780c6a4bc062de360316f1b018a41700c520b4062435203121a9018873b80c439dc061e30e030f187018659900c32cc4060d81a0306c0d0182c6b80c16354060654403032a201814a180c0a5080603fda0301fec0180b3980c059cc06019d20300ce8017f81c00bfc0e005fa7d602fd3e8017e09380bf049c05f5c9002fae48017cdd180be6e8c05f119002f88c8017baea80bdd75405ec65802f632c017a35400bd1aa005e7a9402f3d4a017905c00bc82dc05dd07c02ee83d0174ea400ba752005d15b002e8ad801740cd00ba066805cb86a02e5c3501716d900b8b6c405c364402e1b21017042400b8212005bd8f802dec7c016f19580b78cac05ba17802dd0bc016df2180b6f90805b44c802da264016c37e00b61bf005ae8dc02d746e016b0fb80b587dc05a684a02d3425016957f80b4abf805a43c002d21df0168c5e00b462ec059fa5e02cfd2f0165e9180b2f48805955a002caacf0163a4a00b1d250058d73e02c6b9e0162cb480b165a00586a5a02c352d016160700b0b038058340202c1a01016086800b0433c057924a02bc924015e00300af00140574a6802ba534015c97880ae4bc005713c002b89df015bbf480addfa4056cbe602b65f3015ae8d00ad7468056970002b4b7e015a14780ad0a3805619ea02b0cf5015820c80ac1064055f67802afb3c015791d00abc8e80559d1402ace8a01559cf80aace7c055438602aa1c30154c7780aa63b8055200402a90020153f1700a9f8b8054eaca02a7564015366300a9b318054c7de02a63ef015292780a9493c054923c02a491e015202d80a9016c0546ec202a3761015174980a8ba4c0543a2802a1d140150a3300a85198053f370029f9b8014eb5280a75a940539b56029cdab014d9b980a6cdcc053203a029901d014c3ab00a61d58052eb8402975c0014b68380a5b418052c8c0029645f014a97f00a54bf4052949a0294a4d014a0c200a5060c052606602930320148f6380a47b180521a6e0290d36014822100a41108051c3cc028e1e60146c9e00a364f0051a10e028d0870145f8a80a2fc500516d04028b68001456ea80a2b7540514a28028a5130144e3280a2719005116820288b41014417b80a20bdc050f4120287a0801438a180a1c50c050c036028601b0142bb380a15d9c0508c4e02846260141a8480a0d424050480e02824070140db180a06d8c05026100281308014010380a0081c04ff302027f980013e2fd809f17ec04f6a02027b501013d642009eb20804f4834027a418013c984809e4c2404f15000278a7e013c100809e080004ef30e0277987013b86d009dc36404e8cb202746590139ee8809cf74404e6b0e0273586013967a009cb3cc04e491202724890138e01009c700804e276802713b401385af009c2d7804df4ee026fa7701363b5809b1dac04d7da6026bed10135b30809ad98004d3a5c0269d2e0134a6a009a534c04d082402684120133dd28099ee9404cd5f80266afc013316180998b0c04cb4bc0265a5e01318598098c2c804c50680262834013100f8098807c04c2f6002617b001307d700983eb804bfdf8025fefb012f73d8097b9e404bcc4a025e625012eefb809777d804b9b04025cd82012e28d8097146c04b47d8025a3eb012cde100966f0404b276402593b2012c5bf80962dfc04b062a0258315012bd790095ebc804ae5240257291012b1010095880404ab316025598b012a8aa8095455404a81a802540d30129c3e8094e1f404a60f40253078012942f0094a17804a4040025201d01287db80943edc049eea0024f750012736700939b30049bce4024de7201262ee809317740497b86024bdc20125ad28092d6940494aa6024a5520124a78009253c004909a602484d30123e4b0091f254048e93e024749d0122e3a009171cc04887d602443ea0121de90090ef4404857c40242be201211cd00908e6804816760240b3b011fd87808fec38047d60c023eb06011e95d808f4ae80479596023cacb011e15d808f0ae80477516023ba8a011d94c808eca64047554c023aaa6011d130008e897c04724fc023927e011c536808e29b0047051c023828e011bd51808dea88046e52c0237295011b543008daa1404694dc0234a6e011a143008d0a1804675060233a82011894e808c4a7004615080230a830118144808c0a24045f542022faa00117564008bab20045c532022e2990116d39808b69cc045a540022d2a00116161808b0b0c0456582022b2c10115173808a8b9804525ba02292dd01135b58089adac044c710022638801129df00894ef804477ee0223bf701119fa0088cfc804458760222c3a011122080889104044393c0221c9e01102ae80881574043fb60021fdb0010fae90087d744043dbc2021ede1010f30400879820043bc92021de48010eb4300875a100439d9e021cecf010e37f80871bf80436efe021b77f010d7d58086beac0434fda021a7ec010d018008680c004330900219848010c45c008622e0042d37c02169be010a58000852c00042869a02143490109a098084d04c04258c60212c63010925f008492f804239fe0211cff0108aa0808455000421b060210d8301082e100841704041fbb2020fdd90107b100083d87c041dcca020ee65010737b00839bd4041bef6020df7b0106bf300835f9404181f6020c0fb0105cb38082e59c0416398020b1cb01055208082a90004136200209b0f0103e7a0081f3cc040eb06020758301036f88081b7c4040cc6802066330102b8280815c140409e960204f4b01023cd80811e6c040800402040020101c3e0080e1f0040617c02030be010148e8080a47404024d00201265010055500802aa80400610020030700ffdd0807fee8403fe7d001ff3e700ff63c807fb1e403fbaac01fdd5600fe714007f389803f6f5201fb7a900fd80f007ec07003f41e401fa0f200fccb0007e658003f239e01f91cf00fc51b807e28d803f059601f82ca00fbdcc007dee6003ee85001f742800fb643007db21403eca3c01f651d00f9879007cc3c803e534801f29a400f9104807c881c03e357801f1abc00f89a3807c4d1403e17fa01f0bfc00f823c807c11e403df9ea01efcf500f6fc4007b7e2003da10601ed08300f649c807b24e403d836201ec1af00f5d23007ae91803d65a801eb2d400f55bd007aade803d482a01ea41400f4361007a1b0403cff0a01e7f8500f3c1e8079e0f403ce1dc01e70ee00f29cb80794e5c03c988201e4c4100f22660079133003c7b0c01e3d8600f1b160078d8b003c4f0601e278300f1037007881b403c327e01e193f00f08e98078474803c072e01e039700efe230077f11403be9da01df4ec00ef3138077989c03bbe0601ddf0300eebe400775f2003ba10801dd08300ee0e08077070003b751601dba8b00ed98a0076cc5003b57fa01dabfc00eced7007676b403b2cb801d965c00ec79900763cc803b0fbc01d87de00ebcab0075e55803ae42201d721000eb56f0075ab7403ac79201d63c700eaacb8075565c03a9c5601d4e2b00ea38700751c3803a7f7e01d3fbf00e9c438074e21c03a62e601d317300e918b00748c5803a37ce01d1be700e8a830074541803a1baa01d0dd500e834c80741a5c039f06a01cf83200e74ed0073a764039c53601ce29b00e6dc580736e2c0398c3a01cc61d00e54c98072a64803936f401c9b7a00e4a1c007250e00391aa401c8d5200e432500721928038e25e01c712f00e350a0071a84c038c62001c631000e2dfa80716fd4038a98401c54c200e234b00711a58038710801c388400e18c20070c61003854f801c2a7c00e11b680708db003838aa01c1c5500e0a8a807054540380ec401c076100e0034807001a0037f30c01bf98600df5d7806faebc037bb8001bddc000deb49006f5a480379f2a01bcf9500de44d006f2264037837001bc1b700ddd5e806eeaf4037677e01bb3bf00dd67e806eb3f00374bc801ba5e400dcc10806e608003721f201b90f700dc185006e0c28036f8e001b7c7000dbaab806dd55c036dca001b6e5000db3c3006d9e14036c12201b609100dad06806d6834036a60201b530100da28e006d146c0367cac01b3e5600d9bb1006cdd84036616201b30af00d94eb806ca75c03645b601b22db00d8e0a006c704c0361c6201b0e3100d83a3006c1d1403600e401b007100d7cdc806be6e4035e5c401af2e200d7609806bb048035ca0601ae50300d6f1e006b78ec035aef201ad77900d6853006b429403593a001ac9ce00d618a006b0c50035786601abc3200d5aad806ad5680355d6201aaeb000d53de006a9ef0035423a01aa11d00d4d28806a6944035191001a8c8800d42f4806a17a0034fe0001a7f0000d389e0069c4ec034d54401a6aa200d320d00699064034baa001a5d5000d2b5500695aa803492c801a496400d216880690b4403477bc01a3bde00d17390068b9c403434a001a1a4f00d0652806832900340bfc01a05fc00cffa70067fd38033f13c019f89e00cf9100067c87c033d6c6019eb6300cf25280679294033bb7e019ddbf00ceb9e00675cec033a0b8019d05b00ce4e78067273c0338606019c30300cde400066f2000335ecc019af6600cd1008066880403337160199b8b00cca6e006653700331bd60198dea00cc38f80661c7c0330116019808b00cbcf80065e7c0032d9300196c9800cb2e980659744032b0be019585f00ca8f28065479403288f0019447700c9efb0064f7d803261ae01930d600c91d580648eac0321f760190fba00c84aa8064255403205b601902db00c7e208063f104031eba0018f5d000c77a20063bd0c031d17a018e8bb00c711b806388d4031b74c018dba600c6a83006354140319cd4018ce6a00c63df80631efc031827e018c13e00c5a360062d1ac0315bde018adee00c53bb80629dd403127b601893db00c46b2006235900310d9e01886cd00c402680620134030f332018799900c399e0061ccf0030d98c0186cc600c2fee00617f70030a5d401852ea00c231b006118d80307f740183fb800c16078060b03c0303e040181f0100c0c630060631803024b0018125700c0609006030480300b18018058c00bff8d805ffc6c02ff0d8017f86b00bf8fc005fc7e002fd73e017eb9e00bf28f805f947c02fbdb8017dedc00be909805f484c02f972a017cb9500be2a5005f152802f7e2c017bf1500bdc5f005ee2f802f6474017b23a00bd5ee805eaf7402f4ad0017a56800bc91f805e48f402f17b00178bd800bbf9e805dfcf402ee4fc017727d00bb60f005db07802ecb5201765a900bafba005d7dd002eb25c017592e00ba97c805d4be402e997a0174cbd00ba32c805d196402e8022017401100b9cc8805ce64402e668a017334500b9688005cb44002e4dba01726dc00b9060805c830402e34c20171a6100b8a09805c504802e1b980170dcc00b839c805c1ce402e01cc01700e600b7d60805beb0402de8e6016f47300b7721805bb90c02dcff2016e7f900b70ee805b877002db722016db9100b6ab5805b55ac02d9e9c016cf4e00b5e47005af23802d6c80016b64000b5803005ac01002d5380016a9bf00b51c5805a8e2802d3a7e0169d3e00b4b7a805a5bd402d21e401690f000b455e005a2af002cfca60167e5300b39240059c92002cd8100166c0800b2fbb00597dd802cb286016594200b299400594ca002c9a3a0164d1d00b237380591b9402c81b201640d900b1a590058d2c802c5d200162e9000b143b8058a1d802c4474016223a00b0e060058703002c1f9c0160fce00b04d6805826b402c0738016039c00afebd0057f5e002be24a015f12500af5800057ac0002bc996015e4ca00aef4d00577a6802bb13e015d89f00ae93b805749d802b98ce015cc6600ae3278057193c02b80bc015c05e00add188056e8c402b682a015b41500ad7070056b83402b5040015a82000ad0ee8056877402b37aa0159bd500acaed8056576402b13c801589e400ac1f800560fc002afbc00157de000abbf20055df9002ae37401571ba00ab5f90055afc002ab3e601559f200aaa028055501402a8482015424100a9e208054f10402a6c76015363a00a98098054c04c02a544c0152a2600a92100054908002a3c7c0151e3e00a8c128054609002a24ac015125400a833b805419dc02a012e015009700a7d520053ea90029ddaa014eed500a745d0053a2e8029c524014e29100a6e4c0053725c029ad36014d69a00a68640053432002995dc014caee00a62858053142c0297e60014bf3000a5c990052e4c402966d6014b36b00a53cc80529e64029437a014a1bc00a4de100526f080292c02014960100a480a00524050029148e0148a4700a423300521194028fd5e0147eaf00a3c5f8051e2f4028d9e60146cf200a339600519cac028c2a6014615300a2db280516d94028ab20014559000a24f9805127cc0288824014441200a1f0e8050f8700287094014384800a194c8050ca6402859500142ca700a136a80509b54028420c014210600a0d9100506c880282a6c014153600a07be80503df4028079001403c8009fc1e004fe0f0027e520013f290009f66b804fb35c027ce5c013e72e009f0a3004f8514027b71a013db8c009e832804f41940279524013ca92009df99804efccc0277284013b942009d9ae804ecd740275bc2013ade1009d40f804ea07c02744b4013a259009ce43804e72180272d7a01396bd009c895004e44a802716cc0138b65009c2d3004e1698027002a0138014009ba81804dd40c026dee20136f71009b4db004da6d8026bcd40135e6a009ac53004d6298026a63e013531f009a6b2804d359402683bc01341de0099e10004cf0800266d260133693009987e804cc3f4026568c0132b4600992d6004c96b00263fc00131fe00098d23004c691802629a401314d10098783004c3c1802612a8013095300981cb804c0e5c025fc00012fe000097c4b804be258025e61c012f30d00976b7004bb5b8025cf7c012e7be0097112004b888c025b8fe012dc7f0096b71804b5b8c025a2ac012d15400965f0804b2f800258134012c09a0095d86004aec300256b0a012b58500957f7804abfbc02549b4012a4da0094f96804a7cb4025330c01299860094a01004a50080251d360128e9a009447e004a23f0025076401283b20093f168049f8b4024f14001278a000936db0049b6d4024d0320126819009315680498ab0024ba400125d1f0092bcc00495e5c024a4a40125251009265c804932e00248e88012474300920d7004906b802478f40123c790091b7f8048dbf8024630a012318400916010048b00802437d60121bea0090b3e804859f402421e601210f300905ba80482dd00240c2801206130090054804802a4023f68c011fb46008f5530047aa98023caaa011e555008efe680477f34023b496011da4a008ea71004753880239ed0011cf68008e4f3004727980237ed8011bf6c008dd020046e80c023692a011b495008d7988046bcc00235378011a9bb008d232804691900233dc60119ee2008ca15004650a80231db80118edb008c4bc804625e40230860011842f008bf698045fb48022e83c011741e008b4958045a4ac022c7d601163ea008af4b00457a58022b2700115938008a9e400454f200229cdc0114e6d008a495004524a8022876e01143b70089f328044f99402271f401138fa00899da8044ced40225c6a0112e3400894828044a41002247a401123d20088f6280447b1402232de011196e0088a1b004450d80221dfc0110efe00884e98044274802208c401104620087f8e0043fc70021f3f4010f9fa0087a5b0043d2d0021deb2010ef5800875210043a908021c9ee010e4f70086fcf00437e78021b504010da820086aa500435528021a01c010d00e008654e80432a740218ad0010c5680086015004300a802175f2010baf90085af00042d780021614a010b0a200855d58042aeac0214ce4010a67200850a28042851002138200109c100084b8100425c08021239a01091cd00846498042324c0210ec2010875f008412f00420974020faac0107d560083c1e8041e0f0020dbc20106de100834430041a210020bc9a0105e4d0082c9c004164e0020a8520105429008278800413c4002093fa01049fc00822638041131c0207f500103fa70081d508040ea800206b22010358f008183b8040c1dc02056940102b4a008130d00409868020420801021040080df680406fb40202d6a01016b500808cd0040466802019160100c8b00803cd80401e6c02004dc010026e007feb6003ff5a401ff0bc00ff85e007f9b5803fcdac01fdcc000fee60007f4bb803fa5dc01fc8de00fe46f007efa3803f7d0801fb4aa00fda53007eaa6803f553401fa02a00fd014007e588003f2c4001f8c4000fc61f007e080803f040401f77e400fbbf2007db7c803edbe001f645800fb22b007d688803eb44401f503800fa81c007d194003e8ca001f3c2e00f9e16007cc8d803e646c01f282200f9411007c79b003e3cd401f145200f8a29007c288003e143c01f002400f8012007bd8f803dec7c01eeca000f764f007b8c6003dc63001ed8ee00f6c77007b3b5803d9dac01ec52600f6293007aeda803d76d001eb17c00f58bd007a9f0003d4f8001e9e1200f4f07007a50e803d287001e8a7200f4538007a024003d011c01e76b200f3b5900798b1003cc58401e594a00f2ca400793d8803c9ec001e459800f22cc0078eea003c775001e31ac00f18d500789f6803c4fb001e1dc400f0ee20078514803c28a401e0a6600f05320078031803c018801df6b600efb5a0077b33003bd99801de2e600ef17200773dd803b9ee801dc57c00ee2be0076f04003b782001db20e00ed9070076a19003b50c401d9eaa00ecf550076552003b2a8c01d8b9e00ec5cf0076078803b03c401d780200ebc000075b93003adc9801d648a00eb24500756b6803ab5b401d512000ea89000751db803a8edc01d3dcc00e9ee50074d16003a68b001d2a6c00e95350074835003a41a801d17ac00e8bd50074380803a1c0401d045000e82250073eaf0039f57801cf10400e788200739d70039ceb001cde0000e6f00007351c8039a8e401ccace00e65670073059803982cc01cb7e200e5bf10072b8300395c1801ca4c400e526200726d20039369001c922200e49110071fc80038fe4001c75c400e3ae20071b028038d81401c62c200e3161007164c8038b26401c467c00e233e0070f4400387a2001c33aa00e19d40070a9d803854ec01c211c00e108e00706050038302801c0e9e00e074f007014480380a2401bfb8e00dfdc7006fc7b0037e3d801be8e000df470006f7d28037be9401bd5d000deae8006f30f0037987801bc2be00de15f006ee490037724801bafc600dd7e1006e9a300374d1801b9d5c00dceae006e4ff003727f401b8a7600dc53b006e04e8037027401b77b400dbbda006db988036dcc401b653200db298006d6f48036b7a001b52b600da95a006d25c803692e001b36f200d9b79006cb6f00365b7801b1b4200d8da1006c4858036242c01b08d800d846c006bffb0035ffd001af6a000d7b50006bb4f8035da7c01ae42200d7211006b6bb8035b5dc01ac85400d6428006afd500357ea401ab63600d5b1b006ab4b00355a5401aa3c400d51e2006a6ba803535cc01a91c400d48e2006a216003510ac01a7f9a00d3fcd0069d9c8034ece401a6db200d36d9006992d0034c96401a5b6c00d2db600694958034a4ac01a492000d248f0068ff200347f9001a36d000d1b670068b6c80345b6001a24a400d125200686f5803437ac01a130a00d098500682810034140801a012200d00910067dfc0033efe0019ef0400cf782006797f0033cbf4019dd3800cee9c00675168033a8ac019cb4a00ce5a5006709300338498019b96200cdcb00066c17003360b8019a78c00cd3c600667b300333d9801995d200ccae600663240033191c01983d800cc1ec0065eb88032f5c001971d200cb8e80065a428032d214019604600cb02200655da8032aed40194e7e00ca73f006515f00328af80193ca600c9e520064ce88032674401921d800c90ec006463a003231d0019101c00c880d00641ce80320e74018fe6800c7f340063d778031ebbc018ed1a00c768d006392a0031c950018dbc800c6de300634b50031a5a8018c9d800c64ea006304700318238018b89600c5c4b0062bfe80315ff4018a6f000c5377006278500313c2401894e400c4a70006231a803118d401883b200c41d90061ed30030f69801872dc00c396e0061a928030d49401861d000c30e6006140d8030a06c018478a00c23c50060fca80307e54018368200c1b410060b7e80305bf4018256200c12b1006073280303994018143200c0a1800602d9003016c401802dc00c016d005fea2802ff510017e96400bf4b2005f836002fc1b0017d84000bec20005f3f4002f9f9c017beb200bdf59005ed86802f6c30017ada800bd6d4005e942802f4a140179c7800bce3b005e4ed002f27680178b4400bc5a2005e0ae802f05740177a4800bbd24005dc7d002ee3e8017693600bb49b005d83b802ec1d8017586600bac32005d401802ea000017479600ba3cb005cfbb002e7dd8017369200b9b48005cb93002e5c9801725ba00b92dd005c74e802e3a7401714da00b8a6d005c335002e19a4017048600b8243005befc002df7dc016f3c600b79e3005bad7802dd6bc016e2dc00b716e005b6ae802db574016d27a00b693d005b289002d9448016c1bc00b60de005ae5d002d72e8016b0c600b5862005aa22002d5110016a06e00b5036005a606002d302c0168fe600b47f3005a1d7002d0eb80167f0200b3f800059dc4002cee200166ee000b376f00599a4802ccd240165e9e00b2f4f00595a3002cad140164e3e00b271e0059177002c8bb40163dc000b1ee00058d65802c6b2c0162d6600b16b20058966802c4b340161da600b0ed3005855b002c2ad80160d2c00b06950058137802c09bc015fcbc00afe5e0057d25802be92c015ec9400af64a005792c002bc95c015dcb600aee5b0057520802ba904015cc7000ae6380057119002b88c8015bc5e00ade2e0056d0f002b6874015abea00ad5f500568ef002b47740159ba600acdd300564e1802b270c0158b4e00ac5a700560d0802b06840157b6200abdb10055cdc802ae6e40156b4000ab5a000554e1802aa7080154bbe00aa5df00550f0002a87800153bb800a9ddc0054ce2002a67100152bfa00a95fd005490b002a48540151c6e00a8e360054527802a293c0150cbc00a865e0054133002a0998014fcca00a7e650053d3d8029e9ec014ece800a767400539328029c994014dce200a6e7100535400029a9fc014ccdc00a666e005314180298a0c014bd1000a5e880052d5800296ac0014ad5e00a56af005297380294b9c0149e0000a4f00005258c80292c600148e4000a4720005219400290c9c0147eba00a3f5d0051dbc8028ede40146f0600a378200519c60028ce300145f6600a2fb200515f68028afb40144fee00a27f7005120900289048014406600a20320050e340028719c014311a00a188d0050a4f00285278014217200a10b800506718028338801411f600a08fa005029e002814f0014030600a0183004fee20027f70c013f390009f9c8004faea0027d750013e3de009f1ef004f7140027b8a0013d490009ea48004f3338027999c013c53e009e29f004ef6780277b3c013b5c4009dae2004eb8500275c28013a67c009d33e004e7b300273d98013970e009cb87004e3dd80271eec013877c009c3bc004dfeb8026ff5c0137826009bc13004dc1f8026e0f801368b8009b45c004d8450026c2280135946009aca3004d4570026a2b4013498e009a4c7004d08e802684740133aa20099d51004ccd38026669c0132bfc00995fe004c928002649400131d4e0098ea7004c55c00262ae00130e3a009871d004c1b380260d9c012ff5a0097fac004be020025f010012f0a60097853004b87f8025c3f4012daaa0096d54004b4c80025a640012cb8e00965c7004b10880258844012bcd40095e69004ad6100256b08012ae420095721004a9b900254dc80129f760094fba004a6048025302401290a00094850004a259802512cc012822200941100049ebf8024f5fc012737600939ba0049b1e0024d8e801264f20093279004976a8024bb54012564a0092b2300493be80249df401247b600923da00490088024804401238e80091c740048c62002463100122a28009151400488cc802446640121be60090df30048520802429040120d4800906a3004818300240c18011fef8008ff7c0047df90023efc8011f0e0008f86f0047a618023d30c011e290008f14800476c38023b618011d3da008e9ec004732d00239964011c5a0008e2cf0046f9800237cc0011b734008db9a0046c0a00236050011a8f8008d47b0046874002343a00119aac008cd5600464eb002327580118c7e008c63f004615400230a9c0117e60008bf300045dc78022ee3c0116fec008b7f60045a2f8022d17c011619e008b0cd004569d8022b4e80115352008a9a8004531d802298ec0114524008a2920044f8900227c48011373c0089b9e0044bfa00225fd00112940008949f00448888022443c0111b360088d9b0044518002228c00110d080088684004419880220cc4010ff940087fca0043e2b8021f15c010f22000879100043ad40021d6a0010e454008722a004374b0021ba58010d6420086b2100433df80219efc010c898008644c004306e00218370010baea0085d750042d0480216824010ad4a00856a5004299200214c880109f940084fca004247f002123f80108b1e008458f004210f8021087c0107d5c0083eae0041da58020ed2c0106f7400837ba0041a2a0020d15001061ca00830e500416d70020b6b8010549e0082a4f004136c80209b6001046c40082362004100080208004010396c0081cb40040cb9802065cc0102c220081611004095800204abc0101ea60080f5300405eb80202f5c01010da008086b004027b002013d8010035800801ac003ff1d801ff8ec00ff5fa007fafd003fbcd001fde6400fe864007f431003f869801fc34c00fdaf8007ed7c003f513001fa89400fcdaa007e6d5003f1c3801f8e1c00fc06c007e036003ecb9001f65c400fac64007d631003e977801f4bbc00f9efc007cf7e003e61c801f30e400f91f0007c8f8003e2d4801f16a000f84de007c26f003df9e001efcec00f781a007bc0d003dc73801ee39800f6b08007b584003d929801ec94c00f5e1a007af0c003d5e2801eaf1400f510e007a886003d298001e94c000f43de007a1ef003cf55801e7aac00f370e0079b87003cc20801e610400f2a1e007950f003c8ed801e476800f1cea0078e75003c592001e2c9000f0fe200787f1003c24d001e126400f02ec0078175003bf1d801df8ec00ef61c0077b0e003bbdc801ddee400ee95200774a9003b8b3001dc59800edc860076e43003b57f801dabfc00ecfc600767e2003b25a001d92d000ec31a007618d003af3e001d79f000eb6cc0075b65003ac09001d604800ea9bc00754dd003a8df001d46f800e9d2c0074e96003a5b7001d2db800e90a80074854003a29c801d14e400e7dbc0073ede0039dd6801ceeb400e710200738810039aa4001cd52000e64640073232003977c801cbbe400e57be0072bde0039459801ca2cc00e4b0c00725850039131801c898c00e3ea40071f520038e18001c70c000e321000719080038b0f801c587c00e260c007130600387f6801c3fb400e19980070ccb00384cd801c266c00e0d10007068800381c2001c0e1000e00e600700730037ea6001bf52c00df4b0006fa570037bb2801bdd9400de8c2006f46100378a2801bc51400ddc8e006ee4700375a3001bad1800dd092006e8490037293001b949800dc41e006e20f0036f78801b7bc400db7f8006dbfc0036c6e001b636c00dab96006d5cb0036976801b4bb400d9fae006cfd7003666b801b335c00d93a2006c9d10036363801b1b1800d879e006c3cf0036059001b02c800d7b4a006bda40035d56001aeab000d6f46006b7a30035a56801ad2b400d6334006b1990035756801abab000d577e006abbf003545e801aa2f000d4bb2006a5d7003515d801a8aec00d3fc20069fe10034e6e001a737000d338e00699c70034b57801a5abc00d279600693cb0034877001a43b800d1bee0068df60034580801a2c0400d0fcc00687e60034272001a139000d03c200681e10033f7c0019fbdc00cf7fe0067bff0033c828019e41400cec8e006764700339ad0019cd6800ce0aa006705500336af8019b57c00cd5220066a9100333d380199e9c00cc94600664a300330da001986d000cbdc40065ee20032e060019703000cb23400659190032b100019587800ca69a006534d00328220019410800c9ab40064d5900325280019294000c8ed0006476800322448019122400c835200641a90031f6b8018fb5c00c77a00063bd00031c860018e43000c6c5e006362e00319a28018cd1400c60d0006306800316cb0018b65000c557c0062abe00313ea80189f5400c4a4c006252500311228018891400c3e920061f480030e2d8018716c00c3318006198c0030b4e80185a7400c276600613b2003086b0018435400c1bf80060dfc003059400182c9c00c10c0006086000302bc801815e400c057400602ba002fff48017ffa400bfa2c005fd16002fd1f8017e8f800bee9e005f74f002fa378017d1bc00be34a005f1a5002f7748017bba400bd826005ec13002f4a50017a52800bcd02005e681002f075001783a800bbc78005de3c002edc380176e1c00bb15a005d8ac002eafa001757cc00ba66a005d335002e82f0017417400b9b18005cd8c002e57500172ba000b907a005c83d002e2be001715f000b858e005c2c6002dff68016ffb400b7a14005bd0a002dd278016e93c00b6f00005b780002da548016d2a400b63da005b1ec002d7920016bc9000b5896005ac4a002d4c30016a61400b4d74005a6ba002d20a8016905400b42d4005a169002cf4700167a3800b37d40059be9002cc8f8016647c00b2cbc005965d002c9e280164f1400b21fc00590fe002c72a0016395000b170e0058b87002c4708016238000b0c500058628002c1b380160d9c00b015000580a8002befb8015f7dc00af6820057b41002bc4f8015e27800aebd400575ea002b9978015ccbc00ae118005708c002b6f18015b78c00ad66a0056b34002b4480015a24000acba800565d4002b19b80158cdc00ac118005608b002aef5801577ac00ab68e0055b47002ac690015634800aac520055629002a9cf00154e7800aa1b000550d8002a70b0015385800a97100054b87002a46c8015236400a8c56005462a002a1c380150e1800a81d200540e90029f278014f93c00a77700053bb80029c7e8014e3f400a6cb2005365900299d40014cea000a61fa00530fc002972f0014b97400a578c0052bc600294990014a4c800a4d34005269a00291fc00148fe000a42de005216f0028f6900147b4800a38840051c420028ccb0014665400a2dc000516df0028a2a0014515000a236a00511b4002878f00143c7800a19240050c9200284fc001427e000a0eb6005075900282658014132800a043a005021d0027fd38013fe9c009f9f8004fcfb0027d440013ea20009efde004f7ef0027ab58013d5a8009e594004f2ca00278260013c130009db5a004edad002759b8013acdc009d172004e8b9002730e80139870009c750004e3a700270a300138514009bd34004de990026e0500137028009b2f6004d97b0026b6a80135b54009a872004d43800268de001346f00099e84004cf4200266648013332400994c4004ca6200263e480131f240098aa2004c551002617080130b8400980bc004c05e0025ef80012f7c000976a4004bb520025c728012e3900096c96004b64b00259f18012cf8c00962ec004b17600257850012bc28009590c004ac86002550e8012a8740094f6a004a7b5002517080128b84009411a004a08d0024ef5801277ac00937000049b7f0024c89801264480092d36004969b0024a18801250c400923a600491d300247b880123dc400919d60048ceb0024539001229c8009101e004880e00242d20012168c009064a004832400240420012020c008fc2a0047e150023dcc8011ee64008f23a004791d0023b4f8011da7c008e866004743300238d80011c6bc008dea40046f5200236828011b414008d52c0046a9600234210011a108008cbf200465f900231c300118e18008c25e004612f0022f6480117b24008b87a0045c3d0022ce200116710008aea400457510022a7280115394008a57e00452be002282b001141580089bec0044df600225c480112e2400892460044923002236a80111b5400888be004445f00220fe001107f00087f260043f930021e9a0010f4d000875b60043adb0021c4b0010e2580086c7e004363f00219ec0010cf60008630a004318500217960010bcb000859700042cb8002152f8010a97c0085038004281c00212df001096f800846ec00423760021077801083bc0083d4e0041ea70020e2d8010716c00833f600419fb0020bd700105eb40082ab6004155b002098300104c18008217800410bc002074480103a2400818600040c3000204f0801027840080f4400407a200202a70010153000806240040312002005b001002d4007fd22003fe90001fe14800ff0a4007f3ae003f9d7001fbd4000fde9c007eaa2003f551001f98a000fcc4c007e154003f0aa001f727000fb934007d820003ec10001f4f3800fa79c007cf2c003e796001f2b4800f95a4007c648003e324001f073000f8398007bd50003dea8001ee3b800f71dc007b486003da43001ec06000f6030007ab9c003d5cd001e9d1000f4e80007a2c4003d160001e791800f3c880079a04003cd02001e560000f2afc007911a003c88d001e32d800f1968007881c003c40d001e0f9800f07cc0077faa003bfd5001dec0000ef5fc00776be003bb5f001dc97800ee4bc0076dcc003b6e6001da56800ed2b400764d6003b26a001d819000ec0c40075bd8003adec001d5f2800eaf94007533e003a99f001d3c2800e9e100074aa8003a554001d18c000e8c600074216003a10b001cf7f000e7bf800739980039ccc001cd4f800e6a7c00731340039899001cb28800e59440072876003943b001c907000e48380071ff20038ff9001c6e4000e372000717400038ba0001c4c9000e26480070ed40038768001c291000e1488007060e0038306001c073800e039c006fde20037ef1001be6d000df368006f57a0037abd001bc52000de290006ed040037681001ba33800dd19c006e494003724a001b812000dc090006dc1c0036e0e001b604800db024006d3ac00369d6001b3dd000d9ee8006cb38003659c001b1c4000d8e20006c2f20036179001afb8000d7dbc006ba820035d41001ad94800d6ca4006b218003590c001ab70000d5b80006a9f000354f8001a977000d4bb8006a19000350c7001a76e800d3b7400699b20034cd8001a55b000d2ad8006914000348a0001a342800d1a1000688f00034477001a13e000d09f00068076003403b0019f14000cf8a0006786a0033c350019d12800ce894006704600338230019b0b800cd8580066838003341c0019908800cc844006601c003300e001970c800cb864006580e0032c07001950c000ca8600065006003280300192fd000c97e400647ea00323f50019106800c8834006406800320340018f1f000c78f800638740031c3a0018d15000c68a8006308a00318450018b32800c599400628b200314590018931000c498800620e000310700018741000c3a0800618f00030c780018530000c298000610aa00308550018327000c193800608dc003046e0018136800c09b4006010000300800017f46000bfa30005f938002fc9b0017d50000bea80005f178002f8bc0017b63800bdb1c005e9a0002f4d0001796c000bcb60005e1be002f0df001777a800bbbd4005da02002ed000017587800bac3c005d1fe002e8ff0017389000b9c44005ca20002e50f0017191000b8c88005c28c002e1460016fad000b7d68005baf4002dd790016dca000b6e50005b34c002d9a60016be1800b5f0c005abda002d5ed00169f8800b4fc4005a400002d2000016810000b40800059cb0002ce58001662a000b315000594e6002ca730016445000b22280058d70002c6b7001626b000b135800585e8002c2f4001607a800b03d40057e3e002bf1e0015e9d000af4e80057716002bb8a0015cd4000ae6a00056f64002b7b20015af1800ad78c00567ee002b3f6001590a800ac854005607c002b03e0015735000ab9a8005590c002ac86001555c000aaae000551a0002a8d0001537a000a9bd00054a14002a50a00151a1000a8d080054302002a1800014fcb800a7e5c0053b9e0029dcf0014dfe800a6ff4005344a0029a250014c2c000a61600052d34002969a0014a64000a532000525d800292ec001489b000a44d80051ef40028f7a00146cf000a367800517880028bc400144ff000a27f800510720028837001432f800a19780050938002849a001416a000a0b50005020400281000013f9b8009fcdc004faca0027d650013dd30009ee98004f3ca00279e50013c100009e080004ecae00276570013a428009d210004e59e00272cf00138700009c380004de1c0026f0e00136a88009b544004d70a0026b8500134d90009a6c4004cfec00267f6001332200099910004c8fc002647e001315e00098af0004c218002610c0012f9e80097cf4004babc0025d5e0012dcc80096e64004b39600259cb0012c0f00096078004acdc002566e0012a56000952b0004a5b400252da0012899800944cc0049f000024f8000126f5000937a800498440024c220012535800929ac004916600248b3001238080091c040048a72002453900121b900090dc8004839400241ca0012016800900b40047cfe0023e7f0011e678008f33c00476400023b200011cb60008e5b00046f8800237c20011b0f0008d8780046900002348000119688008cb440046232002311900117b08008bd840045b8a0022dc4001160a0008b05000454ce0022a6700114608008a3000044e54002272800112bd000895e800447b000223d8001110f8008887c0044114002208a0010f7880087bc40043a7e0021d3f0010dd000086e8000434180021a0c0010c3e000861f00042de800216f40010ab4800855a000427c800213e4001092100084904004215000210a8001078b00083c580041af80020d7c00105f180082f8c00414900020a480010456800822ac0040dfa00206fc00102ad00081568004078c00203c6001011c800808e40040136002009a000ff7d8007fbe8003facc001fd65000fde78007ef3c003f452001fa29000fc500007e280003ee0a001f705000fac20007d610003e7f0001f3f7000f9330007c998003e1f4001f0fa000f7af8007bd7c003db90001edc7000f61a0007b0d0003d54e001eaa7000f4918007a488003cf28001e794000f30400079820003c924001e492000f18680078c34003c322001e18f000effc80077fe0003bcda001de6d000ee6e00077370003b6cc001db66000ecf200076790003b0c4001d862000eb6e00075b70003aab4001d55a000e9f700074fb4003a4f2001d279000e87c800743e40039ed4001cf69000e6eb8007375c00398b0001cc56000e57500072ba40039282001c941000e3e480071f200038ca6001c651000e2620007131000386c0001c35f000e0eb0007075800380b0001c058000df6e8006fb700037ac6001bd63000ddf60006efb000374be001ba5f000dc790006e3c80036ee0001b770000dafc0006d7e000368b8001b45c000d97f0006cbf800362ea001b175000d8028006c0100035cf4001ae7a000d6878006b43c003575c001abae000d52d8006a96c00351dc001a8ee000d3bc00069ddc0034c36001a61b000d253000692980034672001a339000d0ea8006875400340ca001a065000cf7500067ba40033b160019d8a000ce1f000670f800335820019ac1000ccae800665740032fee00197f7000cb4380065a1c0032a460019523000c9e400064f2000324cc0019266000c877800643bc0031f0e0018f84000c70a0006385000319560018cab000c59f80062cfc00313a000189d0000c441800622080030e2c0018715000c2e28006171000308a20018451000c17180060b8c003030e0018186000c016800600b4002fd9e0017ecf000beb20005f58c002f8300017c18000bd5f0005eaf8002f2be001795f000bc118005e08c002ed9600176cb000bab88005d5c4002e8060017403000b9618005cb0c002e2ee0017177000b80b0005c054002dd820016ec0000b6ac0005b55c002d80e0016c07000b5520005aa90002d27e001693f000b3fc00059fe0002cd6200166b0000b2ae80059574002c8300016417000b16780058b3c002c338001619c000b02e0005816c002be1a0015f0d000aee000057700002b8c40015c62000ad8d80056c6c002b3ae00159d7000ac458005622c002ae54001572a000aaf5800557ac002a93a001549d000a9a680054d30002a418001520b000a862800543140029ef60014f7b000a71a000538d000299e80014cf4000a5d780052ebc00294ae0014a57000a490800524840028f7600147bb000a33c000519e00028a8c0014546000a2060005103000285d000142e8000a0cf8005067800280fc001407e0009fa10004fd080027bf60013dfb0009e6c0004f36000277200013b900009d278004e938002723e001391f0009bee8004df6c0026d4600136a30009aad0004d5680026820001341000099678004cb3400263320013199000982d8004c16c0025e480012f2400097040004b81c00259a80012cd400095d48004aea400254e80012a74000949f0004a4f80025038001281b000937300049b980024b6400125b2000924100049208002469c001234e0009116800488b4002420800121030008fee80047f700023d560011eaa0008ebf000475f8002388c0011c450008d9100046c8800233e200119f10008c61000463080022f36001179b0008b3f000459f80022aae00115570008a138004509c002260c001130600088fc800447e400221d200110e900087e400043f200021d4a0010ea500086c38004361c00218d60010c6b00085a380042d18002141e0010a0f000847c000423e00020fc600107e2000836780041b3c0020b6e00105b700082498004124c00206e6001037300081278004093c002024200101210007ffc8003ffe4001fdc4000fee20007eec8003f764001f998000fccc0007dda0003eed0001f55c000faae0007cc80003e640001f0fa000f87d0007bb58003ddac001ecb2000f6590007aa80003d540001e852000f42900079908003cc84001e400000f1ff00078738003c39c001dfa2000efd000077638003bb1c001db56000edaa00076558003b2ac001d728000eb9300075510003aa88001d34c000e9a600074440003a220001cedc000e76e00073298003994c001ca7a000e53d000721e000390f0001c668000e3340007118000388bc001c270000e1380007014000380a0001be48000df240006f17800378bc001ba40000dd200006e1b800370dc001b656000db2b0006d0f8003687c001b23a000d91d0006c1300036098001ae4a000d7250006b15800358ac001aa2e000d5170006a0f00035078001a640000d320000691f000348f8001a284000d142000681d000340e80019e8c000cf460006722800339140019a84000cd42000661d000330e40019692000cb48000652b0003295800192ba000c95d0006430800321840018eec000c775000633a800319d00018af4000c57a0006239000311c80018720000c390000614f00030a78001834e000c1a70006057000302b80017f76000bfbb0005f668002fb340017bc6000bde20005e760002f3b0001782a000bc150005d928002ec940017484000ba420005caf0002e57800170f4000b87a0005bc50002de280016d1c000b68e0005ad58002d6ac0016990000b4c700059e98002cf4c00165dc000b2ed00059030002c8180016236000b11b000581a8002c0d40015eb4000af5a000573a8002b9d00015b02000ad8100056500002b2800015762000abb1000555e8002aaf400153f4000a9fa00054898002a44c0015084000a84100053b180029d8c0014d06000a68300052d6800296b40014982000a4c100051f500028fa80014620000a3100005117000288b80014288000a1440005045000282240013f5a0009fad0004f6500027b280013bf00009df80004e918002748c00138860009c430004dbb80026ddc00135440009aa20004ce480026724001320600099030004c0d8002606c0012e74000973a0004b39000259c40012b3000095980004a6a0002535000127fc00093fc000499180024c8c00124a4000925200048c18002460c001216e00090b700047f180023f8c0011e2c0008f160004718800238c40011ab60008d5a000464f0002327800117980008bcb000457f00022bf8001146c0008a3600044b4800225a4001115000088a800043f800021fbc0010e4800087230004330800219840010b28000859400042698002134c0010810000840800041aa00020d500010538000829b00040ef0002077800101fc00080fe000402300020118000feec0007f760003f550001faa8000fbea0007df50003e9c8001f4e0000f8b00007c570003dcb8001ee5c000f59a0007acd0003d090001e848000f298000794c0003c408001e204000ef8c00077c60003b808001dc04000ec8800076430003ac00001d600000e99200074c90003a0a8001d050000e6b4000735a00039508001ca84000e3ce00071e600038970001c4b8000e0c6000706300037d50001bea8000ddea0006ef500037258001b928000db300006d9800036730001b398000d8760006c3a00035c68001ae34000d5c00006ae0000351f0001a8f0000d3080006984000346d0001a368000d084000683e00033c580019e2c000cdbe00066df000332100019908000cb36000659b0003278800193c0000c888000644400031ce00018e70000c5da00062ed00031240001891c000c32800061920003076000183b0000c074000603a0002fcf80017e7c000bdf80005efc0002f2680017934000bb4a0005da50002e7d800173ec000b8a40005c520002dd600016eb0000b6120005b090002d36800169b4000b3a200059d10002c9c000164e0000b14200058a10002bf980015fcc000aece00057660002b6400015b20000ac7e000563e0002ad280015694000aa0800055030002a340001519c000a7ac00053d6000299e80014cf0000a57000052b8000290d8001486c000a3120005189000287e800143f4000a0c0000505f00027e400013f1c0009e640004f32000274b80013a5c0009c040004e0100026b8800135c400099d20004ce9000262680013134000977c0004bbc000259280012c9400095000004a7f00024f00001277c00092c20004961000246d00012364000909e000484f00023e280011f100008e4e0004727000234680011a340008c0e000460600022bb800115d800089d200044e900022290001114800087ae00043d700021a100010d08000857a00042bd000211e000108f0000836200041b10002092000104900008118000408c0001fff0000fff80007ef40003f7a0001f7a0000fbd00007cf80003e7c0001efa8000f7d40007ae20003d700001e6f0000f37800078c60003c630001df48000efa400076e80003b740001d748000eba400074ca0003a650001cf00000e78000072be000395e0001c718000e38800070bc000385e0001bee0000df700006ed4000376a0001b788000dbc40006ce000036700001af90000d7c80006ae400035720001a7d8000d3ec000690000034800001a000000d0000006708000338400019860000cc2c000654000032a000019148000c8a4000637a00031bd00018ab8000c55c00061d600030eb00018378000c1bc0005ffc0002ffe00017c38000be1c0005e260002f1300017510000ba880005c500002e2800016de0000b6ec0005a9c0002d4e00016708000b38000058e40002c7200016040000b02000057420002ba1000159b8000acdc000558e0002ac600015360000a9b000053fe00029fe00014c48000a62400052460002923000145e0000a2ec000509a000284d00013ed00009f680004ec60002761000137f00009bf80004d30000269800013138000989c0004b9000025c800012b40000959c0004a1a000250c000124f800092780004872000243900011e800008f4000046f8000237c000118980008c48000456c00022b5000112e8000897400043f600021fb00010c9000086480004286000214300010720000839000041100002087000100e800080700003f820001fc10000fb500007da40003e340001f1a0000f5c00007ae00003cb60001e5b0000f00800078040003b580001dac0000ea90000754800039e20001cf10000e4d8000726c00038920001c490000df680006fb4000372a0001b950000d9c80006ce400035d40001aea0000d4700006a3400034840001a410000cf7800067b8000332400019920000ca48000652400031e600018f30000c520000629000030aa00018540000c00000060000002f6c00017b60000bb680005db40002e3000017180000b6700005b380002d0600016830000b19000058c40002bce00015e70000acc000056600002a8600015430000a77000053b8000295a00014ad0000a318000518c0002834000141a00009eb80004f5c0002718000138b00009a500004d2400026000001300000095f00004af800024ee0001277000091d000048e800023e000011f000008d8000046c000022de000116f000089c000044dc00021e400010f200008530000429800020d4000106a00008138000409c0001fc80000fe400007d100003e880001ec00000f60000078d00003c680001db80000edb000075000003a800001cca0000e650000710800038840001bc40000de200006d4800036a40001ad40000d6a0000694800034a400019e20000cf1000065c000032e000019020000c8100006228000311400018120000c0900005e900002f4800017260000b9300005af00002d7800016580000b2c000057580002bac00015780000abc000054980002a4c00014c20000a6100005130000289800013f400009fa00004e58000272c0001338000099c00004b5800025ac0001274000093a00004818000240c00011a800008d400004510000228800010ec000087600004220000210c000102a000081400003f680001fb40000f7c00007be00003c700001e380000ed20000769000039e80001cf00000e2a0000715000037380001b9c0000d7600006bb000034900001a480000cd200006690000323000019140000c36000061a00002fb800017d80000ba000005d000002d7000016b80000b1c000058e00002b1000015880000a80000054000002900000148000009fe00004fe000027000001380000097600004bb000024d0000126800008f20000479000022e80001170000087a000043d000020e0000106c00007f600003fb00001eb00000f54000077a00003bd00001cf00000e780000708000038400001b480000da400006900000348000019600000ca80000618000030c000017900000bc800005ba00002dd000016080000b04000055600002ab000014880000a4400004ee0000277000012f00000978000049400002490000118800008c00000432000021800001038000081c00003e800001f400000f080000784000039000001c700000d8000006c0000033a000019d00000c40000062000002ec000017600000b100000588000029a000014d000009e800004f4000024c0000125000008b00000458000020a0000105000007c000003e000001d400000ea000006e00000370000019400000ca000005c800002e4000015600000ab000004e800002740000120000009000000418000020c00000f200000790000037000001b800000c60000063000002b8000015c000009e000004f000002280000114000007a000003d000001c800000e4000006600000330000015800000ac00000460000023000000d8000006c000002e000001700000078000003c0000010000000800000008000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def arg (i : ℕ) :=
  let w := (windows >>> (46*(i/2))) % 70368744177664
  let x := w % 17179869184 + i%2 * (w / 17179869184)
  (x+1-21000+82)/162
private def val (i : ℕ) := (counts >>> (29*i)) % 536870912
private def edge (j : ℕ) := j*400000
private def boundary := unpack 0xf833c503dcb8540f6298e03d494d00f420cf03cc70500f216d003c44af80f00e0603bc25300ee04da03b401400ebfbb703abdcdc0e9f1dc03a3b6d40e7e939039b96340e5e02003936e5c0e3d60c038b48f00e1ce59038326940dfc53e037b04f80ddbc1d0372db500dbb1bc036ab5740d9a959036293f00d7a0a1035a70bc0d59831035250e00d39022034a2db40d186c1034209740cf7e410339e7dc0cd76060331c8f40cb6de50329a9280c966b6032189540c75daf031966400c554ff0311447c0c34d88030929a00c145f8030108940bf3e4402f8e9540bd36db02f0cbe80bb2ef502e8ad6c0b9285702e091f40b720be02d874bc0b5196002d0544c0b311e702c8390c0b10a2d02c01a800af036b02b803080acfd4b02afe6080aaf59702a7c7880a8eede029fac6c0a6e755029791e40a4e03e028f752c0a2d952028757dc0a0d402027f413c09eccdd027728a009cc5d7026f0db809abfcf0266f5d8098bb54025ee2a0096b5820256cccc094afc6024eb408092aa1302469d94090a45a023e81d808e9d9c02366d1c08c9838022e57f408a942a022643740888db2021e2b900868829021618f8084842b020e07740827f7b0205f6340807c5601fde72c07e763101f5cd5c07c717201edbce407a6d8f01e5ae9c0786a4d01dda39c07666f601d59338074630e01cd84840725f0501c576200705c1a01bd6bb006e594f01b55dac06c55f001ad510806a530801a54694068506f019d3ec80664e2e019536680644d0d018d2f0c0624a5d0185269c060495c017d253c05e481a01751e4005c4720016d1c4805a475d016519b40584604015d13d8056444f01551090054439b014d0f68052437501450d4805043c4013d11b404e446e013512b404c440d012d118804a453e012514740484570011d179404645bb01151d640444832010d234804249b3010529a80404ba900fd33a803e4e6600f53dcc03c50ed00ed4cd803a550d00e55aec038591e00dd6e8c0365db900d57ee0034623100cd926403266cf00c5a7140306c6000bdbeb802e727f00b5d5b402c791700adf28402a807b00a60f980288826009e32500269038009655d00249a0e008e7d5c022a3d20086a3a8020aee4007ed21801eb9f60077027001cc68a006f344c01ad49c006771dc018e3f0005fac18016f3130057ed84015043200503324013166a004882440112a590040d8a400f42cb0039391400d5acb00319e8800b75a1002a13c000993c5002291c8007b726001b2cf8005df360013c4c4004008f000c36ac00214c9000453440000000 30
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

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.windows,
      Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.table79]
  intro i hi e he
  have f : LaneSieve.pos 248 = 5588 := by decide +kernel
  have h := LaneSieve.compiled.2 (2*i+e) (by omega)
  simp only [LaneSieve.arg, show (2*i+e)/2=i by omega,show (2*i+e)%2=e by omega] at h
  exact h
