import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1

/-!
A direct segmented sieve on the progression 21000 + 162*i + 85.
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

private abbrev pred (i : ℕ) := rough (21000+162*i+85)
private def count := Nat.count pred

private lemma append (a n : ℕ) :
    count (a+n) = count a + Nat.count (fun i => pred (a+i)) n := by
  unfold count
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ pred (a+n), ih,
      Nat.count_succ (fun i => pred (a+i)) n, Nat.add_assoc]

private def window (a n : ℕ) := pop (primeBits ds a 400000 21085) n

private lemma shift {a n : ℕ} (h : n ≤ 400000) :
    count (a+n) = count a + window a n := by
  rw [append,window]
  congr 1
  symm
  apply pop_spec (S:=400000) (by decide) h
  intro i hi
  have e := bits_spec (a:=a) (r:=21085) correct_ds (by decide) (by decide) hi
  rw [show 162*(a+i)+21085=21000+162*(a+i)+85 by omega] at e
  exact e

private def windows : ℕ := 0x713ef3378e0520f86706f25305ceb5b26244f6bca223c7395adea1dbd4c06a28198d36b77bf24ada57cddb9c06af1ab6d8b9555d1ddaf63d81157f6b73e967584da06e10a53916368d3a1ca1d8bb4e12952d62df677745157bf7d6e90355d6c1128471d72915ec522759678c67433d60bfe9c517957ef808d4ddd5deec41f05155ae788344a555bb8cd777f55622384d7655160d35f29153823559c4e54d0e64291a15294a1aecdd54799688f4395098982fcf153c72b8e91314ebb72b947f53908147192d4db140c7de9d3664a4c32754d8d2075c8ed36038d372f54c489b02caa530f310e93ef4c30e39f590d2dca02e51fd4b2b6922c9bd2b3387752af4a862541d48d28a00e573514a10288c4f2d27b334791eb49bde4fe52c526994799091499a93e4cb3d263b728332b48f718274f7d2097af391f547a67099cb9d1d28900d3b94733021245f51c41747f21d45f2c338516d1742bd1123345b9ea4dc2f5168cba0918f4597b11bc15d1603e53d25945041951cf3d1388fea75cb43df25fec59d0bd2bbf723942642c3448850937891953f42009ec3c8a50725ecf34a141b379464ed505f0c0e91f5417149c8d605056d6157119413a65aa4c05040ede971df40cd0e8d42ad02852f2b52d404a2eea50dd00d1ab252733fe873a04f24ff1f4e3f54b3f86e33ad8b4fcc1ae5d3273eda730a4854fa92eb1b1f13e79b5d3c96cf9918bfb5013e444e3b42ccf8652adf36b3dd92bbfc54cf60ef4eb5953d43fc5f41bcf4bc0c7f2b33d19c231c8b4f2c165f30593c7bb128c55cf17080c129f3c47253dc2c4f01f36032753bddbab7e19cef22fb3530d3bbe2ecf45b4ee281fd92bb3b6aaa4acbbced80ee3b0773b21cd50c6e4ec5d42b31133ae36cbcca9ceae78e076473a9af0084734ea42589704f3a5ce85ec674e800a33b72f39f5b75544e4e68f9fd90e93999b269607ce614c2670c53970dbbbcd34e51f7b7d207392902eacf24e451d34517538eb9a97c63ce385c169213385ce4c3c8b4e14b12c137338021d014fa4dfdfef7f30737e3e4dc4034de757ccd0d7379364c6ce2cdcbcd1b132336f3371445ccdb7c79872bb36d5195acc7cdb05a77918536998c4949ecd8d7cec71c1362c1c5d4becd8613bf52bb360e76154f8cd774091f07d358df3b7d1acd61085f11a5357a439b43f4d5c20afb3e93521e5efd3a4d4609ae514334ca0528c4acd2d9f487059348f7b70477cd1eff367549344b54b7c82cd06b17db06b34112515c6eccf82cabd27933d70d2ec69ccf0f29dd2f333a6c38d553cce74097b17933764a97c29ccd8c035f12133595268d294cd1835fb0ef3332dd69515ccca50fcb097331f9c634b64cbe4ddc31db32efab8ed604cb2635770733299bf24519cc9a806b322d326065714f3cc90edd0f25d3230945e57b4c875f82b2ed31ee1d1fcc3cc76cbc1332331d1c988cabcc721272d28131a28422cd4cc618ac7f1db317cb0784584c51064312e1311e5de44b7cc3e3047925930e61053c704c327abb336530a4622740bcc11d643d3b93034a863483cc03db07d26730061fdec74cbff3bb0d2572ff3a6c7468cbfa96df702b2fce6e11ce1cbecb03490fb2fa04f85c41cbe371b2d0832f7b5f364af4bda3a9211172f5695574714bd1065971ab2f285599428cbc7c894528d2f0386ebd1fcbb31d49f1532e8349f9c74cb9c3f9631392e67ee8244b4b90dc72523b2e15dca5c4bcb80f17731d52df18e92441cb759687f1a32dcd564f41a4b6ece1f918b2da92e8f48acb63836871512d731c7ec634b58495a12dd2d4f13f6c094b48969272c32d196040c764b441a4c70b92d07653ac80cb3b1cdbf42d2cadb9fecc14b26f8e8f1eb2c6680fb5384b1769e952b72c4bfb7750dcb0a21df94c72c1faddec7dcb037984506f2c05146c4a4caefa6f2749d2bb5b1f142acae6d8ff11792b89b18a4bacae02e0631852b6f33dcc3b4ad75f1491a92b54b0d84f34ad0c6a0b1532b3a72f2c27cac17f4870bd2afd4032c3a4abd1d5452392aebb427ccd4ab235e1d0b32aaead5e445caa74cc6f3932a946360c35caa2ea90d0b32a7a39ee47a4a9c659fd1cf2a690edd48eca981784f1192a4efe974344a91930231752a3d9fe8c45ca8d36cc91bd2a2c3114c174a86c6ea12e52a1292f1470ca7e299293dd29d6133c466ca73543ef10729b38243409ca6450efd2bd2988c1eacbdca5dde1f536f296eed27c40ca599944324b29555ebec6eca5337343211294441194794a4cc74f33352921e2de4524a443cfdd0ef29083f115154a3990a5303328ddb7c349bca354a79112b28c43026cfa4a2eedc8932f28b34423ca2ca2aac5ff1ef28a22cfc444ca2448ae91792888c2114ae4a200ef750852877c77fccd4a19b78971d3285e724ac9d4a1367fb51d9283cdab44754a0b0200f2b3282392e1c1aca06cadfd1b5280a43d54854a00769a543527cf5ebdc3549efae80928f27b648e4c88c9eb7accb191279d4173d2d49e53e5211ad278caf76c3449e117e2d271277c06e8c1449d48fe672352749efac53149d06b70f10927393b95459c9cc3e2872072728a1b5c7a49c81201d24f2717e7cecc449c1de78925526d5b81b47049b35d30917f26c5325847c49ab1ff7350526a45221c4cc9a4f50af1f3268b8f59437499ec34b902f2672f1e0c72c99aa994d1132641a39cc37c98e58ab961b2631313847c498a4393313f2620f41bdbdc984242a52ab26004544c2f497e0cf4331525f0049d488c977ec68b13125d786f44aac96dbc8450ed25aeec6c482c969b6bbb42b259ec49348fc965a43b5221258e5a1449c49618a67f26f2575e5e0458c95b76e5b1f32565c5fe4a3c9556a05715f254d7276d0549515765f0eb253d56f654bc94d502170712524fc8454049433c5a369b24fca63cc4a493d27b5b0d524dc52cec53c935124df0cf24cc6138419492f2015d09524ac5eaa45ec9271863b2f324945dbf4d1c9231953b179247438634c84917085f11112454279944f49110e49504d243c3996450490915e291552414812c413c90122ea342323ecbb3147048f934bdb3e323dcefb5473c8f54020d0fb23cd202f41ac8f14c30f10d23bd31e5c5f48eb5649732323a5738e46fc8e7686872b52395c2ae43748e374a1f1a12385fa42c1dc8d9accc71cf235ecec9c7948d5bd70121d232fb3a350648c9f3ecf14923200408c97c8c60ab9f0af23088b53456c8c02826b24d22f8abc742fc8bc3de6709522e16960c7248b46ebf508722c2138ac4548ac972fb231228b98cfc2548a0f3a5b0772274553f444c897484fd26b22554887c92c893680cf0a12245d365493c88f8b38304122271b79c3ec887dcbad12d2217c46648e488400a49051220842154bdc88021c7529321f8c94648cc87c4564145f21e95df5c7f4876864c748b21d26f98c844872b2e2122321c330b0c88486eda81111d21ac192fc0948635afcf05d216f072067dc859dbea70d1215838bec4c485429e65059214921ebc36c8505e45529b2139d504417c84c8b93108b212ab168c09c848c1ec50d9211b6c6bc56c844fba310f9210c73abc51c8413dc1740b20fd73234bfc839a9d931d120df1b31ce24835e41c90ef20d00eaad6ec830396a71df20a30916c38c826df7cb03b2093f36cccf48231ed5d18b207d56dfc46481d770dd099206e647ac884819bb8a30a1205f7e22cb14815fcfcf0dd20506655d84c80e7d5f90c520328949488480ac280328d202388ef474c80700a211112014a15142b48016d3f138f1ff6d4c5c2547f8241331b71fd9155dc4bc7f28e9272811fc2dae4c3147eed654d3391fb4075558447eb2a1250cb1fa55c8846c47e7811510fb1f969aabd16c7e3cc8692291f5b84ef46a47d51001142b1f4cdb33c41c7d1634674f91f3e27524d9c7cdb36eb31f1f2f7ec5c4f47ca09b9d1251f0afb9648a47bf1ce1723f1ef5362c4c2c7bb782070e71ee688d8483c7b7cba731571ed7e9cac7547b427c4f2071eb39524c5247ab15faf11d1ea519e64b4c7a771fd713f1e80a953d6a479e556212631e7215b4432c79ab96c917b1e63abe844b4795504dd7371e4e11234ed4791b374b2271e3f80404f2c78c51ddf15d1e29fd4c441c788b1efd1371e1438abc6fc78348e1105d1e05e6f9c33477faca734311df02b35c50477a3f67921b1de1e2c04d34776b02d71bf1dcc889f45547715538d0ef1dbe193cca5c76db74b51f91da8b02bc4dc768629173df1d9a632fc72c764d34a50951d8534da43ac75f8592b5571d76e590499475bef33128d1d68afc8425c75867ec31291d535fa8553c753134291d31d454e99c06c74f8a68f6fd1d371bbfd8d474a39ae111f1d1aae5d41e4744eac830ad1d0ca6a3c2bc73ddcce30e71cdb57fcc38c7335228b1911cc63085c9dc72fd172918b1cb8563346ec728d9a272f31c9c5eefcc0c72558c430cf1c8e5200445c721d53c905d1c79603bc62c71ae112b0851c64945fd764717674e32bd1c568a7ac6a4713e3b311551c4899eec86c70eb24dd2351c33bd3ace4470b35c6f0d71c1ed848c20c704405c51b51c0a1512ccec700cdcdb3051bfc40f5451c6fd57cc31b71bee77ecc65c6f9dfe4d2a91be095ef486c6f668cff0d11bcbf2e4c69c6f13fced0811bb7320a47146ec15f471fd1ba969c9c7146e8a34e51df1b9ba69d43246e5348ed1111b8e113ac3146e1ca3a31a91b797a6ec1fc6dca68c12851b6bd79546846d9402ff4f71b5e1ab9c0ec6d5ce64132d1b50737848cc6d0b68bd0bb1b3c136045fc6cd52be506d1b2e900f4d446c9ed25f2b11b20f5abc8c46c6855550951b1331eccd546c3158032ed1b05801d477c6bfab43d0431af7db08c7146bc443db23f1aea5cdfc4346b8e76ff0dd1adcc4f4ca346b5838e72611acf5a4645ec6b077c312531abb3938c3ec6ad150772d71aa6c4ff43546a8071e33551a99783544b46a4abb431791a8c0a594c2c69fad0c324f1a77fbcdc5dc69c4ec5b0e11a63dc0f45b4693ea5d11851a42468cd4e468ee93951611a34f1acc78c68b9337b1491a27a195444c6883b9e902d1a1a4c02c39c684e818f6a11a0d0d6c49a4681990192e319ffcb13482467e4504702f19f26604426c6794a86b05719d7e94f414c67453a5317119cab0e7cc7c670ff0c711919bd62e8c6bc66db9fb50cd19b055b8c1c4668c76e3803199c8994ce7c663d109b17f1988a0dfc89465edfca13351974e6bc431c659f3879421195aad135064651b609520b194069ad43dc64e7d20d1671933646a42ec64b3c6290e519265f7a5104647f5c4b43d19195599448c644b44a914f190c4f6143bc6416e21f0f518ff2c8842ec63e2888710318eb9fc043b46395185950718debe8641dc632d80e713318c4eac95acc62f9e09306f18b7ee414d8462c53f8b11f18aae748c0dc62921c2d18b1897a181447c622ae1d11dd187dcb39c65c61dd744514918641cf9c54c615d74f129f18511d89da24612ac81916d18445ffdc31460f846f70b31837a327c52460c4d411527182ad015c7246091e989125181e191744f4605f22d1075180b06e243646012d4b106b17fe3ce746ec5fdf8f3311717f1837646d45faca97312717e4d323c0ac5f79e5df26517cb7ed0c7c45f147edf07117b87c28cda45eaf699b06b17a58202c59c5e7cc30b48f1798e472cb845e4a4795261178c5a7442fc5e1834571ad177fba6ac28c5de5bc9507d17731648c3345db3168f08d1766816bc7845d80ff15123175a031044d45d4f15213b3174d770bcaac5d1cfd7b1d51740eaac41145ceaa8d122b173465e6cb4c5cb864151011727df05c0d45c8682ed13f171b7482c1dc5c54eaab293170f07fbc4445c2353613bf16f621de44945bbfa8d13b716e9bed1442c5b8daf4d09516dd4870c6dc5b5c1c7905d16d0c0a64e8c5b2a4fe107d16c461eb45dc5ae05ec10f116abe6bcc0dc5a96b5f70c9169954b4cb3c5a4cc82f1af168d1e3e42745a1c097f6fb1680e035426c59eb1bb5115166e7e6bc1a459a16b1314f16623c6bc47c5970ab0731b16561132c2245927405b2751643a39ac95458f64fad221163787ffc97458ad33c711d162535924bfc587bff5d37d1618eaa0c8c4584b9f2d1d9160cd01f465c581ae1071471600ba86443457eac26523b15f4ac2349bc57ba10c10a715e881c643e45789dc610d115dc5d08441c57590e0d26d15d03b18444c5710e7a31e315be4c77c1e456e0a56d33915b23542461456b04c453e515a62166474c56506f6f1eb158e308f427c55f13eab1d315765909552455c181c527b156a472a4304559121db063155e502a41cc556176bf3a11552695a48bc55324edd0f51540a105c3cc54eaa7cb0a11534c483440454a387b51131522f712cc145474092334d15170b75c5ac5444539312f150b1f1844a45414bccf08714ff57c144f453e5ee3f2e114f394cf41d453b6a07105114e1dd8642ec536fce971e514d6079e435c5340591107714ca2e7e43d4531164e919714be862942ac52e2bc8d21114b2ddb042d4529d045358114a16813460c526dc43112b1495955bc72c523efba10d114840b05458c51f8e4bd23b147850a2437451c9e96b0fb146ca84441cc519b40e905d146110654a94516cc5990a1145550864814513e2fd334d1449bdcf41c450f863af13114329148c6d450b3510d2e7142706f248ec50851e7725d141b76cc4a7c5056d9db105140a3fd847f4501205e707d13f9269f41744fcd3b0f0ef13ed8d2ac31c4f9f468d12713e210bfc5744f7145e32c313d696b94b844f43755310d13cb3266c6844f15b10908313bfb7c4c3c44ee81c5d08513aeb089c5fc4ea44e1d24113a34f56c1044e6012b90ad1392534eca9c4e32c3033391386f7b1c3b44dee4c5d2031375db8a422c4dc12615077136ab2b84d1c4d93e1f3067135f57dac3bc4d6694bb0591353f3e3c6644d39259b1dd1348a86243e44d0c3b210ad133d61374b844cded0f52d513320d40c4ac4cb17f651851326ac03c6f44c8422451d1131b70af4ca44c5733370fb1310432d52f44c2a9a51255130505854e744be73b5708b12f4394e497c4bbac0fb13712e93435c2dc4b783b7d15112d87e1640a44b4b9bdd1b312cd6497465c4b1f816316712c2417bc3544af2f48f10f12b7302b475c4ac698c30b912a67b2f4c144a83ef2b115129b728f4f6c4a57d4b748112907f25c8a44a2bdd332d51285558dc3ec49ff32970dd127a3b5ad53449d353bb24f126f4a4f4d8449a6fbd312b12644bf256b4494f5d7b041124e673ac25449238c831f112435f3943d448f785dd1f312385e56c3b448cb8c330c512227387c73c487415ff05f121775a756644847df650b5120c8c9b4714481c6b7322f1201a312c40447dbd29f0e911f17ea0471c47b094cf33b11e6adc3601c4785125b1c311dbdbe049844759de8d3fb11cbae624894471929b315311c0e2124e8446ee080119311b60e3ec67446ad5b8517911a08b5bc874466cd91b1031195d957c3244641e24b065118b1043c3bc4616cbb10df11805da6c7e445ebd58b15b11759514408c45c0f01104d116ae81244ec4595faaf4d9116025c2c2ac456bc5c913b1155a747ca3c454136d5139114b095dc1ac45171b3b2ab11406af6405c44ec40471531135cdf2c38c44c23013129112b3bf144944497b0cb0411120af7ac644446d703f01111160e0a4e6c4443437f163110b824146444418ad751171100e12e424c43ee3c5906710f653ac442c43c42da106510ebbf5ac9c4439a0de909710e15790416443704b8f0f510d6e1a3485c434676e909310cc62274764431c7d991df10c1d758cabc42f2887f3bb10b776b4c56442c975fd39310ad2e06c284428b26592db109d79974f34424c338b0ff108dcb2140fc4222c24f0ad10839be3cefc41f9b09d07d10793e8747d441d0168d0a7106ee267c8fc41a7032b29f1064a6ff45c4417e1b5304d105a55e541c441548e9d0e7105001da48e4412b68ef0d71045b72bc62441023a17051103b6b86c08c40d8e39759d103134bbc46440b077a71bd10270be541944087581d13b101cbd6bc5bc405e55f56bd101273b8494c4035ae651ff10085c9cc2dc400cb19f0290ffe085341dc3fe3dbe11510ff3df49c6b43fbaf0df22d0fe99cf3d1843f9229f12ed0fdf774e552c3f69bac70a50fd56f16c1f43f414a971150fcb3ad643a43f18ae610710fc12d38423c3ef039b733f0fb6f61f43ec3ec7808907d0facc11bd0a43e9f2d651930fa2c371c02c3e76e4b51710f98b3c3c8cc3e4eec5d11b0f8eb3ca453c3e2696b708d0f84ab9353c43dfe7faf0870f7aa6e5c86c3dd6ac310710f70b8bdc1743daee0310cf0f61aded4a643d72fdb90cd0f57b49743f43d4af91d0b30f4db8cbca3c3d22e70f1e50f43ce3c45cc3cfb3b330730f39dd5044dc3cd386796a50f300481cf343cac637f0690f261d45c2ec3c84951b1850f175f57c7ec3c4966ab0db0f0d8b2fca643c2255cf1750f03abeb43843bfb041d1e30ef9de0446a43bd3b37508b0eeff930445c3bac19f30710ee618e2c4d43b84d7031730edc64eec3643b5df9b70950ed28daacabc3b36d8ef07d0ec8db4fc51c3b100eb925f0ebf13c3c39c3ae908c53cb0eb562b7ce6c3ac1f3451010eabac19c8343a9b40814fd0ea1ea804a543a74480b0cb0e983f2ec2a43a4da1690d10e8e9a45426c3a26f7c30250e84e1c6c35c3a007d7d0470e7b4d44468439da06051130e6cfb23419439a0957d07d0e636088441c397a2cab1670e59bc01c2a43940895324f0e4b5abe46cc391a47750590e41dc79468c38f3f18507f0e383862c3a438cddacb0f90e2ea1b2424c38a7c8972930e251ab3c83c388159273590e1ba4afc83c385b55c90590e1210e241943835718b11f0e0884274cb4380f05216c50dfef7f7c2f437e9214915b0df59602c35437c338670ff0dec1ba6c49c379d54ab1950de29886456c3777a1e92e10dd9302c4bbc3751ddb32250dcfb7d44214371969b113b0dc1ac93410c36e109f505b0db393d4c0e436bba50342b0daa38534404369657190cb0da0e32040a4367114071c70d97a7cf483c3639775913b0d89b49dc18436145a931750d807337c8c435ef209d2930d771d99c32435c9e8370b30d6dc91d417c35a4ce6703f0d6486235154357fe2010d10d5b64a7c204355a9d7f0390d5213f644b43535f9bb1970d48e361c6d4351118eb09f0d3fb44eca8c34eccb230f70d368f4640dc34c853ed1510d2d85bf461434a3eeb32150d2459e74f6c347f0d4f22d0d1b40a44464345ac4832450d1227f6c09434364f030950d08f7f3c53c3411c98f23b0cfff5aa489c33ed7f071250cf6e844501c33c98a791ef0cedd483c69c33a540631430ce4c0334cbc338116510ef0cdbbd9f49cc335cfcb30230cd2ac9246ac333897dd0790cc999b0c83c3314df310e10cc0a0fcc07c32dec0570d10cb327a5d42432ba59934370caa07f64b24329688dd1370ca12f9fc2cc3272e80b0270c9841fe414c324f3d2b0b50c8f4d16d004322b77870590c866b4849cc32080f0f2870c7d8735436c31e4144326f0c7494b8e0f431c035e51a30c6ba82f4614319cd2850db0c62c206c1c431796daf1bb0c59e5bd5b3c3155d60129b0c4c9fc6438c3120fe8109b0c43e0f4c21c30fe11f308f0c3b2355c31430db03cb05d0c325f18c3bc30b7e55d1470c2988d0c6e4309460275070c20bccfc24c30601eaf1850c13b2014364303d0dbd1fb0c0ada3f45243008a6b93cb0bfdc687409c2fe5d7110710bf51197c3a42fc2c7d116d0bec5620c4dc2fa006bf0350be3b668c0342f7d9eef08f0bdb196d41042f5a9c590ef0bd2626cc5d42f3858d51d10bc9dc4e42942f1646030c30bc1407441642ef37fed3230bb896b846d42ed133053910baffcb842a42eaedda711b0ba78590c2f42e8d18ed1310b9ef77ec1642e6ad1fd0470b96710b434c2e48ab852410b8ddc4c417c2e2643071350b854a3d444c2e03f9bd2a10b7cc4b2c3cc2de1eaa318b0b744a0d4bb42dc06e512450b6be43ac0dc2d9e9c030810b6372dc47042d7ca91503b0b5b024dc8942d5b6e0d1fd0b52a7cec0a42d39e18b3dd0b4a43adc3fc2d18143b0910b41ca93c3442cf6911d04d0b3969abc2642cd4f7471070b3118acc49c2cb3f1d50710b28ce74459c2c925d5122d0b20650ac1342c70d2a717f0b18028ac6042c4f63832150b0fa5c2c1b42c2e485f0230b07731cc1ac2c0d61451c50aff3891c2d42bec5e8b0650af6fae7c0ec2bcb511d0b10aeeae9ec47c2ba9fefd1970ae659f846142b88ea4b1510ade193cc56c2b67db1d0770ad5e37845242b46e5e31210ac572c8c02c2b057ecb0d10abd43b7c0bc2ae4655f0db0ab5040ac23c2ac3ef3519f0aacf55ec8242aa387b511b0aa4d7cb44f42a82e74b08f0a9c9cd7430c2a6215fb0b30a94844bc2bc2a4196ab0c90a8c4f29477c2a20d30119d0a84303f44142a0084df0e90a7c205341e429e016c304f0a740a39455c29c02d0915b0a6c1299c16429a008812ad0a63f1c2422c297fc79d0150a5bed704884295fdabb05f0a53f575cb6c293f7a0116d0a4bdd3a4b7c291f89350470a43ed84c2b428ffa5811310a3bf34c4cb428dfc3b30d50a33fad3453c28bff57d14f0a2c0689c74c28a02ced14f0a24193148bc2880788f30b0a1c38274464286101f108f0a1447c54654284125150ab0a0c4c35cad42821528f0fb0a047196c50c280218a31db09fc9937452427e28aa903b09f4b1db462c27c2ab1d05709ecc0d4c1d427a349ad05f09e4ec89d33c2784272f14709dd25d0c72c2764b7e707b09d53cb2c7dc274562e906109cd660943942725da2303b09c5931ac3942706890f14509bdb9d5c25426e711d32c309b5e3cac40c26c802351a709ae30a0c3d426a96e5103b09a6823e46d4268a8d650d7099ebde3428c266bc39d1cd0996ff9bc53c264cac0f0d1098f5774c234262e2adf4130983ebb8cf4c260056f706f097c440dc79425e1e94318b09749d244be425c319b306b096cfcbcc41c25a4d92d00b096562d0c6dc2586337d0af095dbbe2c0a42567d9070d109562561c1a4254975bf129094e9568c3ac252b46fb3ab09471b5b40cc250d281f40f093f8a47c58424ef17e11310938040449b424d1088d01f09306b2dc64424b2f1cf07d0928fcd4426c2494b29f02b0921725fc1dc2476e2330590919f127cd14245907310e309128e69c1ac243afaf92ed090b0f23c5dc241d622d05909039bd4c44c23ff9f3b11908fc2a75c40c23e1af530a708f4b33b437423c415431d508ed531cc1dc23a6730308108e5f0c647f42388c70909508de85f8c9ac236b051103d08d71d1dc25c234d58db1cd08cfac77c09c233041e718308c868d8421c2312e3ab04108c106dfc68422f58cf50ef08b9c800484c22d8aa3d07b08b28bd2c08422bba44510708ab2bf043ec229e31f305308a3eec243ec228162b9323089cb09e417c22645ed7021089579dc4194224757f51ed088e4505c1e4222ac3b510908871aba4164220e3dd90e5087fff98c04421f1c5110490878ce09468c21d49f1d0b908719a77407c21b821a904d086a796942fc219b7b2d10708634b62c58c217ee495313085c1594c32c216232e70e70851800544f4213794174e5084a5052cee4211b0a2114b08433599c0d420fe88c3043083c1ec5406c20e2221509708350522414c20c61a3d06d082df764420c20a99f7f05f0826e703467c208d65e5149081fdf3245b4207166690710818d18440742055712906b0811dab4540420394fa9023080ac697c04c201d6fd92210803dbabc6742001d02126107fce51f465c1fe5bce102d07f5fb97438c1fc9e6fb1a907ef0128c5541fae39690a507e82159c1441f92a4fb0ef07ddad6cc7b41f69461b0d507d6d80ec5841f4d633703d07cffddbc10c1f323d791cb07c92001c1b41f16bdbd4af07c24bdb40f41efb5fa359707bb6932c3d41edfdcb905b07b48b62479c1ec4634f16107adba31c1c41ea9755b05907a6ef85c50c1e8e291d04d07a02c42415c1e7326790830799689c40941e58253321d0792a814c2641e3cb20f02f078bd4aa42dc1e21d51f07d078511ab4b441e06df7f187077e616fc2241dec4d0b2690777a52bc0a41dd17d351d30770fefc410c1db6b1c118b076a420bc58c1d9bc6010df076394d741f41d811bd509f075ced40c2e41d667d2d2c107564bed43ac1d4bddc11ab074fa42a41f41d3159b30810749142341fc1d17038b10b07427ab1409c1cef8ce328907388fc3c1ec1cd51bff0190731fff0c1941cbaea1506f072b7214c54c1ca0b4e90e10724da0344fc1c866f2914d071e58d7c59c1c6c0c690bf0717bc29c1941c51ab45183071132e540d41c37a2ef219070aa7ffcae41c1dcb2713f070427fcd04c1c03bdcf26b06fda1fec2941be9ab2345d06f72725c7c41bcfe8bb05306f0d08642841bb64dc331506ea592e4d9c1b9c9a1310306e3fa7340f41b82c5c514906dd800844641b694cc103b06d71a1e44bc1b4fde5160506d0ca47c5241b36525104506ca7ab141341b1d140f02f06c4110441a41b037f8135106bdc150412c1aea346d1e906b76a00c5cc1ad109ed34706b1105442ec1ab79afb0bd06aabf7447141a9e3c9f1f306a46fa445b41a8524fd1b9069e201a46941a6c06270730697d94142bc1a531d9b09306919dd642041a39eefd121068b57fac0741a21228b1fd06853057c3241a08187b07d067ef34f42fc19ef45fd0990678b277457419d666f30f506728b54420c19bdb907123066c54a9c56419a514fd1b706663b5f43dc198c65570ab066002a0430c1973d77b1f90659eef8c734195b6a7f0af0653c7a6444c19430f7714f064dbe17c5e4192ac2e937706479d37c084191223313230641768cc4c418f9c61f0a7063b5e3d494418e1293903b06353a95c31c18c8c0e7093062f25bec52418b00a2b125062912ef46dc189833c302906230f30c01c18804d732b3061d171b420c18686ac10bd06171d8c474c1850797910706112006ca0c18389ee50f7060b2772c53c1820ce33357060534f7caac1808b70925105ff3833450c17f12df51cf05f950f0443c17d95f7516105f360b1c1cc17c1daf310305ed85c7454c17aa26af1e905e789e342b4179259591c105e19e834434177abdd905705dbca09453c1763705321505d5ec0f45b4174bec430a305cd1874c4cc17289fb33ad05c73d1fc86417119bdf1f505c181b142a416fa57632f505bbb588c5cc16e32c353bd05b5ef55410c16cc222704305b0178548cc16b4bf9b00f05aa543fc134169dc2791b705a48b9cc2f41686bb8d123059ebdbdc624166fc9e105705990a1b41341658b3a51c10593598dc49c16420cc106b058dadad42ec162b67dd047058801b441a41614b56308705824ee7418415fdfd09083057cb16ec20415e776ed0e305770a32c2e415d0e4af26105716a4f46ec15ba1081063056bab48c34415a3531d05305660a43431c158cf9b11ab05607c02c1dc1576c0f3095055ae35ac1bc15607f0f05f055546cb4b4c1549f837039054fbb90c2dc1533a24f205054a2053c184151d65a321b05449e21444c150738e3077053f1d2ac28c14f10cfb05b05398a11423414db2519233053404a0c59c14c54ab5081052e8e42c46414af06af04705290c7247cc14997dfd04d0523a1a1c3a41483a1eb071051e1fd1c1cc146da4f91fd0518b00fc1e41457d02919305132f3e420c14421adb1b3050dd900c704142cc70522505087449c30c1416e4f7037050306aa41641401509910d04fd9707465413eb7bb328704f83775c61413d66fe929504f2eff5479413c1242102904ed90f94d3c13ab8d730a104e840ae417413961fb312b04e2e53ec20c1380a2af01b04dd8b7bc114136b89ef02d04d843a640c4135677d501104d30d2741dc1341996502b04cdcea84704132c9c9d47304c8845fca241317f74940504c35e4dc2fc1303059105504be1c4ac13412edc62304304b8c8d3c2e412d8bc3b02d04b39919c04412c3f47f16d04ae6c11455412af97b914704a94c91c25c129ad5012f304a41ab34044128629ab24f049efb8e486c1271aa974610499deb043a4125d2f950290494befec11c1248caaf10d048fa67e45ac123449d70e9048a7db3cb041220000b0a70482e2194a0c120160070c7047dc175492411ece06d0b90478b16fc49411d8b6070ed0473b3d8c33c11c47d231c3046e9aea42ac11b052891c704698fa641f4119c3665135046482ab4394118815b94a3045f87d7c11c1173fc9b23f045a8ade48f4116078a1047045598c9c1a4114c59b31f70450932bc0d411387d59203044bac86c6241124ac4f1fd0446bcc844b411111c630950441d74041d410fda55f01d043cf417c1cc10e9d28f14d0437fbe94d4c10d5ec29085043305a1c66c10c2630703b042e2dc7412410af17a33eb042953d7426c109b904d01104247233c1c410880f9b293041f95b2c44c1074b3cf041041ac3f5c1f4106136770ad0415f1b9c0b4104dfed714f041111a042ac103abf45053040c4b0ac4cc1027a31517f0407856ec4e4101495032810402c086c0e4100171810c503fdeeef42f40fee666303703f93875c89c0fdb56a12bf03f47993c4ac0fc86a6508103efb939c9440fb57c3f0bd03eb112a44240fa2d76f07b03e66049476c0f904af921303e1bea14a4c0f7d82e328b03dd0014c2b40f6ac26d47303d85d7cc1c40f583b5f17f03d3b51ac3ac0f4586db0c903cf073e42040f32b93f07703ca5e5646c40f2071e514d03c5d29bc7ec0f0e05630f503c13e51423c0efbb29f02b03bca157415c0ee95c9d0f103b815d846840ed755050cf03b38c5f42a40ec52fbf0ff03aeffa244f40eb2d2652e303aa6d19441c0ea076072e703a5de45428c0e8e5f3f48d03a15b47d16c0e7c4e2f2ef039cd741417c0e6a636130d03985142c0840e58608b0150393e3af43d40e468eff171038f66ca44d40e3488c9151038ae2e448240e2298390a9038677a243a40e10daa50710381fa6f49cc0dfef8ad01b037d825743e40ded353d05b037919fb404c0ddb9aed0a50374b5dcc32c0dca4de710903705fdc40ec0db8c58703f036c054ac1bc0da75ec30830367af9bc2240d95ec4710d03635104cc540d8460030df035eea6641c40d7302210bf035a9b65429c0d61efb10cb035652f4c0bc0d50ccd9065035214f1cb940d3fa2ab0d7034dcc4dc77c0d2e9f4b09703497f4ec20c0d1d774713503454000c09c0d0c44190ad0340f874c1940cfb64a3011033cb425c1240cea595718303387ddd424c0cd98e532090334497a42240cc8c07703503300e56c4a40cb811fd035032be26e46dc0ca721bd0690327af0241fc0c9659f30f303238000c0d40c85d50f16d031f6681cb540c75448117b031b4eddc1d40c64d4f702903172493c2cc0c54773f013031307e045e40c43e1871cb030ee43ec1a40c335e81045030ac54840ac0c22e9f51fd0306b126c2840c1281371a5030293b946540c02571121d02fe9130c2440bf2031f22102fa860bc1c40be20cb304102f68108c69c0bd1dc1701b02f26ea6c3140bc1b5db09502ee6c5745e40bb1be4909b02ea661f404c0ba1c60d03b02e67440c7640b91c99736902e26895c1c40b81af2b1b702de783cc73c0b7222d108102da8d27c1940b62545b08702d6979fc59c0b5290a90f102d2a791c4bc0b42cd3d0c502cebe90c2240b333a9508902cadac0c9ec0b23c8f116702c701fb430c0b14293d03f02c32183c1e40b04a6df0f102bf4351cd7c0af543f104102bb64c1c2ac0ae5c34d0a102b77802c4540ad63c9f03b02b3a65f44d40ac6f27f08d02afcf21454c0ab7b82922702ac0859c1e40aa85a971a702a8290fc13c0a9928810ad02a46029431c0a89cf7d07702a08c5c423c0a7aa77d08f029cceb1c3340a6ba8a7053029903a0457c0a5ca74113b0295426cc6240a4da44711702918917c8ac0a3eb07717b028ddb444b7c0a30197707b028a2936ca340a214c5307d02867374c0cc0a126ce71bb0282bffcc20c0a039723063027f0aad43bc09f4e4511cb027b6731c7f409e656c703b0277bfcf427c09d7bdb318b02741d14c3e409c93f31185027083a043ec09baca1b047026ce846c35409ac5ac90c702694bbf40a4099dec5f1990265aa3141d4098f5bcd0510262142d4d1c0981111b331025e8021cbd40972d7ff06f025af1f649140964954902902575d8c47f4095644691310253ce22433c0948494508b02504f8dc20c093a47a117b024cd28b4234092c49cd155024951cdc24c091e54490450245d57947dc091068c705302426233424c0902b5a9255023ef689405c08f4e665053023b7993c7a408e6f3c305f0237fde942bc08d92105129023493e5c59c08cb63491d902312619423c08bddd3705f022db8efcd1408b0249905d022a5e43c5b408a2a8b906b0226ffa0c19c089514e30dd02239cdfc56c088794892a102203a054454087a2b33035021cdc90c52c086cb92b04502198488c0cc085f6087101021629dc41040851ff9f18f0212ded94ffc0844e2a7165020f9704c45c0837caf90c7020c43074924082a7e4d08f0208f4b9ca64081d4f8d09b0205b19641540810354519102026f0546dc08033c5112901ff3a7c42c407f6512704501fbf3a9c23c07e96dbd1fb01f8ba21467407dc53610b701f57786c95c07cf77f10b301f24b01c0dc07c2acaf04f01ef1145c80c07b5fb070e901ebdd07c0d407a923992ad01e8b376c254079c90f901501e5939145e4078ff6f55d301e2699d46f40783589106d01df45a8c1240776ba1b1db01dc1fd7cb9c076a43ad1bb01d90084c1fc075deacd0a701d5f729c4740751a98314f01d2db1d47dc07454f8913501cfcd0150540739132715301ccbb4dc474072cde8520701c9b960428c0720c0cb06301c6b26a413c0714920915b01c39e26c0cc070871d110d01c09d27c94406fc8daf00d01bd9c515a3406f0541f04d01ba9513440c06e456e702301b79783c07406d884e322f01b4a392445c06cca60302d01b1aa49c08c06c0cd6d36501aeb40c480406b4fd8105101abc021c60c06a92a930ad01a8cae248f4069d2b4d19101a5d480c914069178ff10701a2f31a47240686003f02d01a01856c224067a922713d019d2de342cc066f0755263019a48dbc31406637d510b10197712f40ec065803570ef019497e446a4064cb1272330191bf7a411c06410c5d2b1018ee151c5240635e033053018c10b041a4062a83b308f01893cc4cbe4061f7cc301101867c0b41b4061484c93370183b864c1ec06095a0d1550180ed50c40405fe3b37081017e285fc1d405f301e5141017b5eddc1f405e809e303b0178a485414405dd1b7b12d0175e62542fc05d20bb7089017327aa402405c72b4b12501706bfe423c05bc5e4d031016db3d3ca1c05b163ff057016b01f6c1ac05a6b76d03b0168517f40c4059be74317f0165aa6b4884059150f31b90162f9a3c91c0586ad290a30160561f4854057c2633031015db1a0c22405719d3b1ef015b138144340567117508901587d9cc164055ccee50f10155e748c0d4055259c50a70153491442fc0547f23b1fd0150b39444c4053dabdd1a1014e20b8cd140533686f1b5014b92cdc3fc05291a8b065014902fac13c051ed7f705f01467c0347340514e53510d0143f9a8cc54050ad6811a70141701d413c0500e85f13b013efbf4420c04f6faf907f013c82ccc80c04ed0da70af013a07ecc5ec04e31727099013786dbc09404d918511c301350fee4b8c04cf64b171101329ddbc57404c5bba92b701303465c32404bbe1bf15b012dbf02c1f404b23255047012b5717423c04a8808b3030128f2a8c034049ee7d110101268435c24c049538e308101241ef0c33c048bc1d905f0121c179408c0482658d029011f74c4c31404791de5087011d197d407c046fb58d175011abc1742e404663d87389011865c144cc045ceb6702101160d21461404537a812ab0113b8284384044a4009061011167a6c1fc04411cbb17b010f289fc27c04380c37141010ce136c42c042ee951161010a8e874b9c0425bac904d0108524d434c041cd1010e50106120c411c0413f43103d0103e0a1c4cc040b16f103501019e44414c0402129509f00ff61aa420c03f926930b100fd3423c2ec03f06fef1a100fb0ad6c61403e7ae3116100f8d4fc408c03defba702f00f6a83a410c03d653d109b00f483ecc1f403cdbd9f00b00f253d8c19403c50ea512500f03179c13403bca53912500ee1476c56c03b4160901700ebffa5ca9403abb8d302900e9d709c1b403a3368506d00e7cb62417c039b0f1708300e5b78743fc0392b3e102b00e3a3ac44ac038a5c9901b00e184acc1bc0381f24d0df00df6e8fc2a40379847304300dd539042e403714e3b02f00db528d404403693f8f06700d951eec19403613c6107300d758e841dc03591e5906500d549a4440c0351224f08900d34e2444340349221b04100d14d13c17c0341391b0b900cf523dc27c03395b1b03500cd5b8fc08c03318cb504500cb721dc6e40329e08116500c9823b41f403223c5520900c790f6c1c4031a773103b00c5aac046ac0312cdaf01f00c3c34640fc030b490700900c1dbf9c36403039b5d0bd00bff4a6c32402fbff6f08f00be14ebc7b402f496c502900bc367a40a402ed209714f00ba5834c86c02e59d0f04700b87b3943b402de3b6f09500b6a15c420c02d6ba590a700b4c5aac12c02cf668922700b2f5b0c55c02c841a706f00b13376c04402c127eb1c700af6285c34c02ba048916100ad9a4246a402b2d27900b00abcb9b441402abb60902d00aa0dc7c67402a4bd0905900a84aca4074029db23120500a68ed7437c0296d2e706d00a4d086c09c028fd13709900a3137ac97c0288e6870dd00a1621cc1f402822e49119009fa96642d4027b42c9041009df95ac80402748b652a7009c47a146e4026dca510d1009a99d741440267195701d0098f458432c02606545259009745cac05c0259c63f0670095a131c18c0253459915d0093fdb140ec024cc7ed09b00925e4545240246326f0b90090bbc644d4023fa8a1019008f1d5ec03c02392fc313f008d841dc12c02330149157008bf349c80c022c99cf183008a604e427402264a7d1790088c70741d4022001e907700873823c2040219b87b03b0085acd742f40213aa530b5008425e447bc020d8a490db00829d1dc30402076395215008113f04144020147e9045007f9362456c01fb43cf045007e0e20c11401f547dd12d007c96b7404c01ef705b125007b2542c18c01e9a7e91a30079a4be46bc01e3977305900782d83c39c01ddceb30270076bd44479c01d811ef0bb00754d1a452401d254031490073e036468c01cc9ac303b00727792c2c401c7208109f0071133f41ac01c17ac3229006fac094f1c01bbf21f00d006e4c0742ac01b65ce30f1006ceb88c37c01b0f1cd0f9006b84ddce6c01ab6ba929d006a2c7b40d401a5ef6104f0068cc29405c01a080df0e7006777124264019b1c6300500661fa141240195e0d50390064d1b2c56c0190a29318700637d1a4044018b66ef4d1006231b2c33c01863f8503d0060e6d2c4dc0180fc7303f005f98f3c47c017bc741105005e50c341140176b8d3233005d08c6c31c017199e305b005bc3eec7f4016caa1d05d005a8ba440cc0167b417251005950ea46140162c3411b1005816e7daf4015defaf0410056e036428c01592cf90610055add1c3f40154459109b005474ef428c014f77eb02d00534586c054014ac5d722500521a844bbc014613c51370050eb8741a401415d9d0e3004fc094c2cc013cbcdf1af004e9a5d4314013818af011004d727940a4013389df04f004c5007420c012f0d91093004b38bcc0fc012a9f750d1004a1a8bc1c4012617f50f90048f68447440121b72d0650047da564194011d39890930046c5ba47ac0118fd270530045b591c2740114c2632930044a80d44940110857f03b00439719462c010c4c390790042892c424c01081c6f109004185a642440104020114500407f5c443c00fff551035003f7a2cc1ec00fbe05707b003e74d1481c00f7ba3f095003d6e1b45ec00f3b2f111f003c6cdb41ac00efc3e3021003b769c4cbc00ebeea51ad003a7e7ec0ec00e8063102b00397e83c63400e41aed2ff00388be8c03c00e03a4f08f00379224417c00dc67ef1050036a10bc1bc00d8b30b04d0035b57dc0ec00d4f5911290034c8c1c19400d146d90d70033ddf8421c00cda7b51030032f383461400ca150d0cb0032133f459c00c67c0911100312b11c2cc00c2e7810fb003049b2c15400bf784b023002f6d90431400bbfced065002e9050424c00b894ef1e5002db90e468c00b539a5053002ce139c0a400b1d6c90bd002c0fa0456c00ae989b183002b3cb6419c00ab3185229002a6512c13400a7f7b30c5002999c8c3ec00a4bd0b03f0028cbc3407400a1a56b0330028026c4134009e76fd04900273a43c074009b5fd91e500267628c244009852890bd0025b187c19c009540ef07f0024ee5444fc009233a50bf00242c2341dc008f2baf1cd00236ac4c9d4008c368f01b0022b1ec44ac00894f9d0330021f955c41400866fe30b900214393c9840083a6790590020908f40ec0080e9931e3001fdf83c58c007e1a270b9001f2da44314007b525d185001e7bf045840078982f07b001dce90c32c0075e8810b3001d27b9456400734fe3187001c8053c4840070aa0513b001bd91bc44c006e25bf2bb001b3886c5c4006b961d07d001a971b40c40069281f1530019fcb040740066aaf503500195c0f433400643a030f10018bd7940c40061cb11177001825534164005f7e7b02f00179118428c005d1edd0290016fea0c164005ad32b04d00166ce1432c00587ccf0c10015d5aac2e400564a1f11100154a8cc0ec00540f170b30014bce044dc0051e51b1bd00142e5e4484004fb4f70530013a6b3411c004d8bcb06f0013208a44e4004b7a5720700129eb547240049728b0d100121a74432c00476bcd0ad00119d0ac13400457ac508500112262caec004393090290010a50dc41c0041a9cd0a700102df2420c003fbdc7037000fb11f417c003dd3830a5000f39e442fc003bfdf703d000ec6d74574003a2dd3095000e554c42540038777f1eb000de46c40940036b2d9017000d755ac1ec0034f885097000d08f5c0dc003358430c1000ca0fc40ac0031a9330d1000c33c5c1f400300d430b3000bcfaf42f4002e77850cf000b6cf5c2cc002ce7bd0df000b0803476c002b609d0bb000aa90840e40029e30f08f000a49b3491c0028661910f0009eb8a414c0026f9e10630009926d41dc002590b10cb00093a564134002436cb0cf0008e348c0cc0022e01303500088c4a41cc002186f90dd00083774c14c002037470c50007e346c16c001ef2f9059000796ec432c001dbced037000746dbc1dc001c83170350006fac3c084001b5c710590006b1514144001a30cb0c90006681dc0cc0019141302b0006212241940017fe430830005dd7442440016eacd053000598d5c2840015dea303f0005565642bc0014da8507d0005155ac2fc0013de0d03d0004d7e243140012e43700500049bb4414c0011fbbd0ab00046312c764001115f905f00042950c41c00102fa10230003f115c064000f5b1f0470003bc3d4284000e8483011000386bcc514000dbaf7017000355e1417c000cf1c109b00032440428c000c2d230ef0002f485c0bc000b749d1190002c6284204000ac2eb0f500029c45c56c000a1abb0410002719b414c0009721305900024925c0cc0008d6bb1bb000221d040ec0008392f0950001fa4bc15c0007a5ed0470001d782c4dc000719b90590001b4bd41ac000692c510f0001936640dc00060e570c5000174c44204000595cf05f000156bcc21400051c7d03b00013a14c3a40004af4b01700011e3ac26c000441c506b000103ea45b40003ddef0650000ec4f40ac000380ab0390000d545437c0003248f0b30000bed241e40002d2c304f0000aa66c184000284db077000097fac24c000239ef0a50000859b44740001f6ab06b00007567c07c0001b5e105f0000658dc0a400017b0f02b00005816c11c000146a103500004b3dc0a4000113dd06100003f5540740000e819019000034fac10c0000bff300b00002b9340e400009c9d0af000022f6409400007e0505500001ba4c134000060cd01d00001537c2040000496306f00000fc3403c0000357d01100000ba14134000025bd02f000007d2c01c000018d104d000004d3c07c00000f4700b000002d440440000080f00d0000016640a40000036d0250000007f408c000000f101900000014c0340000001100100000000c00400000001
private def counts : ℕ := 0x7bf5bb83dfadd81d32c7c0e9963e06ad6860356b428168f7800b47bc005996d482ccb6a415b414c0ada0a503f6a7801fb53c00f325b207992d7037e81a81bf40d00dc16ba06e0b5c036d0f381b687980d44cea06a2672032a14081950a040c984ce064c2670325a0e0192d0680c1574c060aba502f8569017c2b480bc769e05e3b4e02d6f11016b78880b3352e0599a9602cabaf01655d780b1beea058df7402b8086815c04340ad7e5a056bf2d02b58ec815ac75c0ab3c9e0559e4e02a601d015300e80a8ff360547f9b029e51e014f28ec0a62a480531523028dd9b8146ecd80a065c405032e0027e738013f39c009ea27004f51380275d4d813aea6009d42f804ea17c0274a8c013a545809d108004e8840026a2650135132409a712804d389402696148134b0a0098ce3204c67170260ef6813077b0097782204bbc10025b97c012dcbe009623aa04b11d30257c98812be4c0095a91204ad488025521c812a90e009517f004a8bf70253fdd0129fee4094e71804a738b024eb5681275ab0091fd00048fe7f0243d4d8121ea6c090373a0481b9b02401d901200ec408fbffe047dfff0235c88811ae44408d2be004695ee0233f130119f89408ccd4a04666a40232d5d01196ae408c869e046434f022e13c011709dc08b3f1e0459f8c0224a280112513c087459a043a2cd02186d4010c369c085ed42042f69f0215367810a9b34084dbce0426de70212baa01095d4c0843c300421e18021099181084c88083f904041fc82020ed1f810768fc0834446041a223020b4e98105a74808279100413c87020714f81038a7408197ec040cbf60203efd8101f7ec080b9260405c930200cf6810067ac07f818403fc0c101fb3ee00fd9f7007e606e03f303601f820c00fc105c07ddc6c03eee3501f668000fb340007d415a03ea0ad01f2f4e80f97a6c07c0bfc03e05fe01ee23f00f711f807b5de003daef001ecc7700f663b407a593203d2c9801e7b2380f3d91c079ab8a03cd5c501e600880f3003c078fd5603c7eab01e29a980f14d4c0787b6403c3db001e196600f0cb28077fb2803bfd9301dee7a00ef73cc077a4b403bd25801dc90280ee48140770e8c03b874501da91300ed48980764e4a03b272401d83a780ec1d38075f8c203afc6101d63b900eb1dc8074cffc03a67fd01d2e9680e974a4074119003a08c801cff1c80e7f8e4073d1e8039e8f201cea0a00e750500735408039aa0401cc51c80e628e4072ea1c039750c01ca57200e52b90072802a039401501c5c2580e2e1280715c68038ae3301c2dbc80e16de4070a1d003850e701c1e0180e0f00c06fe73c037f39e01bf4ab80dfa55c06f0542037829e01ba28000dd140006e60d0037306701b931600dc98b006e23a003711d001b746780dba33c06d05c203682e101b3c6600d9e33006cc89e036644f01b2d0780d9683c06c4eb2036275701aeb0b00d7585806b9828035cc1201ae10b00d7085806b704a035b82401ab3b400d59d9c06ababa0355d5b01a866d80d43368069f1e4034f8f201a689380d3449c0697a04034bd0101a45b580d22da0068b2d4034596901a27c200d13e100683b8a0341dc501a0a0a80d05050068001e034000f019f13180cf898c067b10e033d885019d88100cec4080673a4c0339d26019c9a380ce4d1c066ff200337f90019b5ee80cdaf70066c3b003361d7019abf880cd5fc406661080333083019937000cc9b80065ff36032ff9b019674400cb3a200653ab80329d5a01949dc00ca4ee0064ecce0327666019316f80c98b740649eca0324f650190f7280c87b9406416de0320b6d01900e480c80724063ef86031f7c1018e87380c7439c06367e0031b3ef018d51d80c6a8ec062e04e0317027018a4ac00c5255406245a603122d201887ec00c43f5c061e5b6030f2da018666880c33344060dbba0306ddd0182d6780c16b38060699003034c7018158f00c0ac78060435e03021af0180c2980c0614c0601da20300ed1017f8fb00bfc7d805faadc02fd56d017e16180bf0b0c05f5f9402fafc9017ce8780be743c05f143602f8a1a017bb9900bddcc805ec8e602f6473017a40080bd200405e7d4602f3ea3017915180bc8a8c05dd41002eea070174f9680ba7cb405d18fc02e8c7d017419d80ba0ce805cbb5e02e5daf017179600b8bcac05c396602e1cb301704ed80b8276c05bdbd402dedea016f25a00b792cc05ba42a02dd214016dfe980b6ff4805b47b002da3d7016c41e80b620f005aebca02d75e4016b1bb00b58dd405a6bfc02d35fe016967400b4b39805a475c02d23ac0168d4a80b46a54059fd7802cfebc0165f6b00b2fb50059590402cac810163b0880b1d844058da6202c6d300162d7280b16b940586daa02c36d501616ec00b0b760058376a02c1bb5016095f00b04af8057952e02bca97015e0be80af05f40574cf202ba679015ca3780ae51bc05716da02b8b6c015bcd700ade6b4056cf4402b67a2015af5b80ad7ad805699c402b4ce1015a20500ad10240561d5802b0eac01582d900ac16c8055f95a02afcad01579ec80abcf64055a15802ad0aa0155af280aad794055482a02aa4150154d7a00aa6bcc05523f202a91f9015400f00aa0078054ee9202a7749015373c00a9b9dc054cb5e02a65af0152a0d00a9506805496ae02a4b57015214c00a90a60054732002a3990015185a80a8c2d40543e6002a1f300150b3580a859a8053f7fc029fbfe014ec5b00a762d40539f90029cfc7014dab700a6d5b80532516029928b014c4e080a62704052f04e0297827014b7a680a5bd30052cd34029669a014aab780a555bc05298fc0294c7e014a1da80a50ed005264ac0293256014906180a4830c0521f360290f9b014835f80a41af8051c7e8028e3f40146da600a36d30051a536028d29a014608580a3042c05170d2028b86801457eb00a2bf580514e20028a7100144f3880a279c40511a0e0288d07014424700a21238050f7740287bba014398b80a1cc5c050c3dc02861ee0142c8f00a16474050904a02848250141b8580a0dc2c0504c3c028261e0140ec300a0761805029a802814d401401bf80a00dfc04ff5d8027faec013e3d5809f1ea404f6dbc027b6de013d72b009eb95804f4b60027a5b0013ca73009e539804f18f00278c77013c20a009e105004ef7220277b91013b992809dcc9404e918c02748c6013a029809d014c04e6f9802737ca01397bc009cbde004e4e2e02727160138f52809c7a9404e2bd802715ec01386c1809c360404df8f8026fc7b01364e9809b274804d82a4026c1510135c61009ae30804d3ee20269f710134b82809a5c1004d0c1e026860f0133eba0099f5cc04cd9040266c82013321c809990e404cb7700265bb701319390098c9c804c54720262a3901310e30098871004c3320026198f01308b00098457c04c01340260099012f80e0097c07004bd00a025e805012efe200977f0804b9e5c025cf2d012e36600971b3004b4b66025a5b2012ceca8096765404b2a8a0259544012c6868096342c04b097202584b8012be1b0095f0d404ae7ce02573e6012b1a880958d4404ab6060255b03012a95880954ac404a84cc02542650129d008094e80404a63dc02531ee01294e18094a70804a4306025217f012886c80944360049f0b4024f85901273f800939fc0049bf8c024dfc6012638b80931c5c0497de8024bef30125b6d0092db680494d74024a6ba0124b4a00925a500490c4002486200123f100091f874048ec3c024761e0122ebe809175f4048896802444b30121e610090f30404859280242c94012123200909190048188a0240c45011fe19008ff0c8047d8ba023ec5d011e9f6808f4fb404797cc023cbe5011e1f0808f0f84047777e023bbbe011d9e7008ecf3804757b4023abda011d1f8008e8fbc047278e02393c7011c5d1808e2e88047075602383ab011bde7008def38046e6e80237374011b5b4008dada0046973e0234b9f011a1bd808d0dec04676f00233b7701189cb008c4e5404617180230b8b01181db008c0ed8045f774022fbba011760b008bb058045c81a022e40c0116e02008b7010045a842022d421011621e808b10f0045687e022b43f011520d008a906804527f802293fc01136518089b28c044c9c202264e10112a8e808954740447b560223dab0111ad98088d6cc0445bd00222de801112f0008897800443c560221e2a011034d80881a6c043fdc0021fee0010fb7c0087dbdc043de74021ef39010f3ad80879d6c043be88021df44010ebb780875dbc0439fc2021cfe0010e4070087203404370dc021b86d010d8508086c280043522a021a915010d0af8086857c04332ac0219956010c50c80862864042d6500216b28010a6228085311404288fc021447b0109ab00084d5800425b280212d9401092fd008497e80423c880211e440108b5980845acc0421e060210f0301083c480841e24041ff76020ffbb0107bf20083df90041e094020f04a010745a0083a2d0041c23a020e11d0106cb5808365a80418548020c2a30105d8a0082ec5004166a4020b35101055e78082af3c041396e0209cb60103f270081f938040ecee0207677010375b0081bad4040ce6802067330102bb280815d900409fe20204ff101024318081218c040819a02040cc0101ca88080e54404063f802031fc01015300080a980040274802013a3010060480803024040090e020048500ffe95807ff4a803feafa01ff57b00ff70e807fb87403fbe4401fdf2200fe81d007f40e803f726401fb93200fd8e9007ec74803f45d601fa2eb00fcdb9807e6dc403f272e01f939600fc61b007e30d403f099801f84ca00fbeb0807df58403eebae01f75d600fb724007db92003ecd9c01f66cc00f9946007cca2c03e563e01f2b1f00f91ca007c8e4c03e38b001f1c5800f8a8b807c545403e1b2801f0d9400f830f007c187403dfdba01efedd00f70c9007b864803da5cc01ed2e500f65dc007b2ee003d88f601ec47800f5e93807af49c03d6af601eb57b00f5711807ab88403d4d6e01ea6b700f44a5807a252803d045601e822b00f3d808079ec0003ce73c01e739e00f2b040079582003c9d3801e4e9b00f239200791c9003c7fd401e3fea00f1c4c8078e26403c53f401e29fa00f116980788b4403c36ca01e1b6400f0a100078507c03c0ba801e05d400eff3d8077f9ec03bee3c01df71e00ef4178077a0bc03bc24201de12100eece00077670003ba4aa01dd25400ee1c700770e3403b789201dbc4900eda8c8076d46403b5bfc01dadfe00ecfd000767e7c03b30ca01d986500ec8828076441003b137c01d89be00ebdcc0075ee5c03ae8e001d746f00eb68d0075b46003acbf801d65fc00eabcd80755e6c03aa0da01d506d00ea4948075249c03a83d801d41eb00e9d650074eb2403a67d401d33ea00e92a80074954003a3c2801d1e1100e8b8000745bfc03a1f9601d0fcb00e84508074227c039f4ae01cfa5400e760b8073b05c039c9e801ce4f400e6ee38073771c03990b001cc85800e55f80072afbc0393b8a01c9dc500e4b5180725a880391f7a01c8fbc00e444c80722264038e72601c739300e36540071b2a0038cae401c657100e2f16007178b0038ae5e01c572f00e24700071238003875d801c3aec00e19ef0070cf7803859f801c2cfb00e12ea807097500383d9a01c1ecc00e0bdb80705edc038131801c098b00e013b007009d0037f72801bfb9400df6d2006fb690037bf7a01bdfbd00dec73006f6394037a43401bd21a00de582006f2c10037881401bc40a00dde7e806ef3f00376b8401bb5c200dd773806ebb9c0374fc401ba7e000dcd08806e6840037260a01b930400dc290006e1480036fc1401b7e0a00dbb7f806ddbf8036dfe401b6ff200db47d806da3e8036c48601b624300dadba006d6dd0036a91c01b548d00da371806d1b880367fce01b3fe700d9c73006ce398036642401b321100d9591006cac80036482601b241300d8e90806c74800361e9601b0f4b00d8437806c21bc036030201b018100d7d4f006bea78035e74801af3a300d766a806bb350035cbea01ae5f500d6f98006b7cc0035b09201ad84800d68bc806b45e0035957601acabb00d61ef006b0f7803579ec01abcf400d5b22806ad9140355f2601aaf9200d5471006aa388035444601aa22200d4dae006a6d700351b9201a8dc900d4389006a1c48035003001a801800d39358069c9a0034d7b201a6bd900d329d806994ec034bca401a5e5200d2bd780695eb8034942601a4a1100d21b380690d9c034794201a3ca000d17860068bc30034356c01a1ab600d0690006834800340d4c01a06a500d000080680004033f294019f94a00cf9480067ca3c033d7c0019ebdf00cf2a900679548033bd5a019dead00cec1100676084033a31c019d18e00ce57900672bc80338842019c42000cdea80066f540033603e019b01f00cd15f00668af8033385a0199c2d00ccad7806656bc0331e140198f0a00cc44080662204033039201981c900cbda80065ed3c032dc640196e3200cb3d180659e8c032b4c00195a6000ca9c400654e200328c22019461000c9fb80064fdbc032649a019324c00c927b806493d4032226e019113700c855880642ac4032087e019043f00c7ede8063f6f4031ee7c018f73d00c78588063c2c4031d472018ea3900c71d980638ec4031ba42018dd2100c6b3f006359f00319fde018cfef00c64c38063261c03185c0018c2e000c5afe8062d7f40315ed4018af6900c54798062a3c80312b3e018959f00c478c00623c60031116201888af00c411f806208fc030f7300187b9800c3a8c8061d464030ddb80186edc00c30c78061863c030a92e018549700c23f480611fa40308304018418200c17310060b9880304300018218000c0d9b00606cd803029a401814d100c075900603ac80301078018083c00c00ee0060077002ff6ba017fb5d00bfa76005fd3b002fdccc017ee6500bf40b005fa05802fc36e017e1b600bea8b005f545802f9d56017ceaa00be41a805f20d002f834c017c1a600bdd9f005eecf802f69d0017b4e800bd74d005eba6802f5012017a80900bcab4005e55a002f1ddc0178eee00bc11b805e08dc02eeb26017759300bb7a1805dbd0c02ed1fc01768fe00bb157805d8ab802eb89e0175c4f00baaf3805d579802e9f5c0174fae00ba49c005d24e002e856001742b000b9e25805cf12c02e6bb201735d800b97c5805cbe2c02e5270017293800b916e005c8b7002e396e0171cb700b8b2c005c596002e2048017102400b84e4805c272402e06ea017037500b7ea4805bf52002dedcc016f6e500b7855005bc2a802dd4e0016ea7000b7230805b918402dbc2a016de1500b6bf9005b5fc802da380016d1bf00b5f6f005afb7802d7166016b8b300b593c005ac9dc02d583e016ac1f00b52f6005a97b002d3f780169fbb00b4cd0805a668402d26ce016936700b4698805a34c402d021e016810f00b3a7c0059d3dc02cdd920166ec900b313c005989e002cb8840165c4100b2b240059592002c9fe00164ff000b24f20059278c02c87f401643f900b1bcf8058de7802c62da016316d00b15998058accc02c4a86016254300b0f8600587c2c02c254801612a400b062b0058315802c0ca6016065300b00308058018402be852015f42900af6f98057b7c802bcf6c015e7b600af0ce0057867002bb6de015db6e00aeaa18057550802b9e98015cf4c00ae4a38057251802b864c015c32500ade940056f4a002b6e1e015b70e00ad87e8056c3f002b5608015ab0400ad2700056938002b3db40159eda00acc7d005663e402b19a40158cd200ac37300561b9402b01a401580d200abd680055eb3802ae91a015748d00ab7630055bb1402ab9da0155ced00aab6180555b0c02a898401544c200a9f520054fa8c02a71aa01538d400a995a8054cad002a596a0152cb400a936100549b0802a41e201520f000a8d7780546bbc02a2a08015150200a8497005424b402a063c015031e00a7e9f0053f4f8029e28e014f14700a75ae8053ad74029cad4014e56a00a6fc200537e10029b34e014d9a700a69c000534e000299b08014cd8400a63de00531ef0029838e014c1c700a5df48052ef980296bee014b5f700a551c0052a8dc0294864014a43200a4f108052788402930c4014986200a493a805249d402919420148ca100a436580521b2c0290216014810b00a3da28051ed10028dfa80146fd300a35020051a810028c80c014640600a2f19005178c4028b0fe014587e00a267e805133f40288e96014474b00a209e805104f402876b20143b5900a1acf8050d67c0285fca0142fe500a150b8050a85c028488e014244600a0f39005079c8028318601418c200a096900504b480280ed00140768009fdee804fef70027ebd6013f5eb009f810004fc078027d4b4013ea5a009f23b004f91d4027bd54013deaa009e9a1804f4d0c0279b50013cda6009e11b804f08dc02778a4013bc52009db52004eda8c02761ec013b0f6009d5a7804ead380274b02013a581009cfe7004e7f3802734020139a00009ca3a004e51d00271d640138eb2009c47b004e23d8027069c013834d009bc03004de018026e4ae0137257009b65d804db2e4026c2f6013617b009adff804d6ffc026acec0135674009a859804d42cc0268a7a013453d0099faf804cfd74026734801339a400999fb004ccfd80265c520132e280099445004ca228026456a01322b50098e7d004c73e80262ed0013176700988fa804c47d402618c40130c62009835f804c1afc026022001301100097db2004bed88025eb68012f5b40097805804bc02c025d51a012ea8d0097281804b9408025bee0012df6f0096cf9804b67cc025a8ee012d475009676a004b3b4c0258762012c3b10095efd804af7ec02570e2012b8710095971804acb8c0254f90012a7c7009512a004a894c02539c80129ce40094ba3004a5d14025233a012919b0094600004a30000250cca0128665009407c804a03e4024f6f60127b7b009383c8049c1e4024d6320126b1800932dd804996ec024c06c01260350092d5f00496af4024aa62012553000927d880493ec002493b201249d900922318049118c0247e200123f0f0091cc30048e61802467fa01233fd00917370048b9b40243bfc0121dfb0090c440048622002425f801212fc00906ce00483670024106e0120837009016500480b28023fab6011fd5b008f6938047b49c023cf98011e7cb008f116004788b0023b9a6011dcd1008ebc780475e3c023a440011d21f008e65c804732e4023841c011c20e008de6e8046f3740236efe011b77f008d9058046c8240235970011acb6008d3a400469d1c02343ba011a1dc008cba780465d3402324100119208008c641004632080230e1a011870c008c0d180460684022ee5a011772d008b6438045b214022ce56011672b008b0ce00458670022b8ac0115c55008ab8680455c34022a38e01151c7008a62c004531600228dc001146e0008a0d30045069802278ee0113c770089b968044dcb402263d001131e7008964c0044b25c0224ed6011276b0089120804489040223a140111d090088bcc80445e6002224d4011126a008869a804434d00220fb001107d8008814f80440a7c021fabc010fd5e0087c140043e0a0021e628010f31400876ee0043b770021d0ea010e875008719700438cb8021bc26010de120086c6f00436378021a754010d3aa008672d8043396c02191f4010c8fa00861d900430ec80217cb2010be590085c988042e4c402167e2010b3f000857758042bbac0215338010a99c008523d004291e80213e7a0109f3d0084d000042680002129bc01094de00847cc80423e6402114ce0108a6700842a20042150c021000c01080050083d608041eb00020e0d4010706a00835958041acac020c20001060ff0082dd700416eb8020ad6201056b100828c900414648020996a0104cb500823c180411e0c02084e801042740081e958040f4ac0207068010383400819908040cc840205c240102e1200814680040a340020474001023a00080f4d80407a6c02032c201019610080a34804051a00201e800100f400080516804028b00200a5c010052e00800220040010801ff64400ffb22007fb0a003fd84801fe1ea00ff0f5007f5f8803fafc001fcdfa00fe6fd007f0fd003f87dc01fba1e00fdd0f007ec16803f60b401fa5e400fd2f2007e6fa803f37d401f91de00fc8ee007e1e2803f0f1001f7d7000fbeb8007dcc1803ee60801f691000fb487007d7af003ebd7801f546400faa30007d2a6803e953401f409800fa04c007cd9c003e6ce001f2c7e00f963f007c8af003e457801f18aa00f8c55007c398803e1cc001f04b800f825b007bea5003df52801ef0ac00f7856007b9b8003dcdc001edca400f6e52007b4a9003da54801ec88000f643f007afa8003d7d4001eb48e00f5a47007aaa2803d551401ea10800f5084007a5ce003d2e6c01e8d6000f46ae007a0e9003d074401e79fa00f3cfd0079971803ccb8c01e5be600f2df3007949c003ca4e001e48b600f245b0078faa003c7d5001e34be00f1a5f0078ad3003c569801e217c00f10be00785f4003c2f9c01e0e1400f070a007811e003c08e401dfab600efd5a0077c33003be19801de6fa00ef37d00774de003ba6f001dc9ba00ee4dd0077022803b811401db6c400edb620076b23003b591401da30800ed1840076650803b328001d8f9200ec7c9007616e003b0b7001d7bfe00ebdfe0075c8e003ae47001d68c800eb46400757cb803abe5c01d553400eaa9a00752dd803a96ec01d41d600ea0eb0074e07803a703c01d2e5800e972b0074934003a49a001d1b3e00e8d9f007446b003a235401d07fa00e83fc0073f988039fcc001cf4ea00e7a740073ac80039d64001ce14a00e70a500735fb0039afd401cce4200e6721007314980398a4401cbbb000e5dd70072c928039649401ca93c00e549e00727f480393fa401c966800e4b3400720e70039073801c79de00e3cef0071c1b0038e0d801c66d800e336c00717438038ba1c01c499200e24c800710028038801401c363800e1b1b0070b35803859ac01c235a00e11ac007068c8038346401c10e400e087200701d380380e9c01bfdd200dfee9006fd140037e89c01beaec00df576006f8750037c3a001bd87c00dec3d006f3cc00379e6001bc5d400de2e9006ef0a8037785001bb2b800dd95c006ea55003752a001ba01c00dd00e006e5b300372d9801b8d5400dc6aa006e1060037083001b7a8c00dbd46006dc458036e22c01b678c00db3c6006d7950036bca801b54fc00daa7c006d2fc803697e001b39d400d9cea006cc278036613c01b1dc400d8ee2006c5208036290401b0b4e00d85a7006c0860036042c01af8d600d7c6b006bbcf8035de7c01ae62e00d7317006b74d0035ba6801aca9600d6549006b06d8035836c01ab86a00d5c35006abdb80355ed801aa63400d531a006a74280353a1001a93ce00d49e6006a29b003514d801a81a400d40d20069e1b8034f0dc01a6f5c00d37ac006999a0034ccd001a5cec00d2e7600695088034a84401a4aee00d257700690910034848401a391800d1c8c0068c018034600c01a274400d13a1006878500343c2801a154c00d0aa60068317803418bc01a038000d01be0067e9a8033f4d0019f14600cf8a10067a268033d134019df7c00cefbe00675a20033ad0c019cde800ce6f40067137003389b8019bc0400cde020066cc480336620019a9c200cd4e10066836003341b001997f600ccbfa00663c280331e14019865000cc3280065f600032faf801974ea00cba750065afc0032d7e0019631e00cb18f00656970032b4b8019512c00ca8950065212003290900193fc200c9fe10064db600326db0019253800c929c006470d00323868019132c00c8995006429180321488019015400c80a80063e120031f090018ef8a00c77c500639b88031cdc4018de3400c6f1a00635640031ab20018cccc00c6664006310080318804018bb1a00c5d8d0062cb280316590018a9de00c54ee006285b003142d4018984c00c4c2300623e600311f3001886d000c43660061f9e0030fcf001875ba00c3add0061b3e0030d9f0018642800c321200614aa8030a54c01849f600c24fb006105c003082dc01838e000c1c700060c118030608c01827be00c13df00607c580303e2c018162e00c0b16006035b80301adc018050e00c0287005ff27002ff938017eb9e00bf5cf005f8c7802fc638017daa600bed53005f47d802fa3ec017c0fc00be07e005ee34002f719c017b06000bd830005e9ed002f4f680179f2c00bcf96005e5a1002f2d080178e4400bc722005e179002f0bc80177d7e00bbebf005dd3a802ee9d40176c3000bb618005d8f2802ec7900175b4e00bada7005d4c6002ea6300174a8800ba544005d08d002e846801739dc00b9ced005cc5e802e62f4017295400b94a9005c828802e414001717e000b8bf0005c3f9802e1fcc017078600b83c3005bfae002dfd70016f69400b7b4a005bb78802ddbc4016e58000b72c0005b73f802db9f8016d4ac00b6a56005b318802d98c4016c3f400b61fa005aee8802d7744016b32200b5990005aabc002d55dc016a2f800b517c005a6b0002d3578016929800b494b005a291802d148c016823800b411c0059e7d802cf3ec016720000b39000059a6d802cd36c01661b400b30da0059669002cb34801651aa00b28d50059260002c9300016417400b20ba0058e4c002c7260016312800b18940058a39802c51cc016210000b10800058632802c3190016106200b0831005821c802c10e0016001800b000c0057e08002bf040015efd600af7eb00579ed002bcf68015dfd200aefe900575e3802baf1c015cf5400ae7aa00571d5002b8ea4015bf2c00adf960056dcc802b6e64015af1000ad78700569d4002b4ea00159f7400acfba00565d8802b2ebc0158f6800ac7b300561cc002b0e5c0157f2800abf930055dd0002aee800156eb400ab75900555aa002aad4c0154e6800aa73400551a6802a8d340153e9800a9f4c0054daf002a6d780152e9800a974c00549a4802a4d240151ea200a8f5100545bb002a2dd80150f0400a878200541b7002a0db8014fefe00a7f7f0053dc80029ee40014ef0800a778400539b78029cdbc014defa00a6f7d00535d40029aea0014cf6200a67b100531eb00298f58014bfd400a5fea0052dfc00296fe0014b01a00a580d0052a1b802950dc014a08600a50420052618802930c0014907600a483b005222e00291170014811a00a408d0051e670028f338014714800a38a40051a5e0028d2f001461b200a30d700516820028b410014522a00a291500512a30028951801442aa00a21540050eb8802875c4014330000a197f0050ada002856cc01423a600a11d1005070080283804014145e00a0a2f005034280281a14014056200a02b1004ff788027fbc4013f660009fb30004fbad8027dd6c013e6c0009f360004f7c30027be18013d768009ebb4004f3ea00279f4c013c82c009e415004f0338027819c013b92e009dc97004ec56802762b4013a97c009d4be004e889002744480139a88009cd43004e4b6802725b40138b06009c582004e0df002706f80137bba009bddd004dcf60026e7b00136c44009b622004d92e0026c9700135d26009ae93004d5590026aac40134da6009a6d3004d18c80268c640133ea80099f54004cdc800266e400132fc400997e2004ca208026510401320f8009907c004c657802632bc013121c009890e004c2a38026151c013034400981a2004bef30025f794012f4560097a2b004b9598025cac8012dde80096ef4004b5968025acb4012cef6009677b004b1de80258ef0012c0060096001004ae2f8025717c012b14600958a2004aa75002553a8012a27a009513d004a6cd0025366801293ce00949e7004a31f802518fc01284d200942690049f600024fafc01276160093b0a0049bc68024de2801267b000933d800498248024c12401259560092cab00494848024a4200124ade009256f00490d2002486900123c640091e310048d4d00246a680122de800916f400489a780244d3c0121ef60090f7b00485ea00242f5001210860090843004825b002412d8012022200901110047ec68023f62c011f394008f9ca0047b1d0023d8e8011e554008f2aa004778f8023bc7c011d6f0008eb7700473f380239f9c011c8ba008e45d00470658023832c011ba70008dd380046ccc80236664011abf6008d5fb0046936802349b40119d74008ceb9004659080232c840118ee2008c77100461f880230fc401180c4008c0620045e6d0022f36801172ac008b9560045ae90022d7480116470008b23800457550022baa801156a2008ab5000453da00229ed00114888008a44400450460022822c0113a1c0089d0e0044cd0802266840112c58008962b004495800224abc0111e5e0088f2f00445da00222ed00111076008883b004425c002212e0011027200881390043ef78021f7bc010f4ca0087a650043b728021db90010e710008738800437fb0021bfd4010d8d60086c6b00434728021a394010cae6008657300430f280218794010bcde0085e6f0042d6980216b4c010aeea008577500429ff00214ff4010a136008509b00424ee802127740108c78008463c004217280210b940107f4a0083fa20041e0f8020f07c010716800838b40041a9f0020d4f801063c000831e0004173d0020b9e801056280082b1300413ce00209e70010485e008242f004105f002082f80103a9e0081d4f0040d04002068200102d280081693004099480204ca40101f9e0080fcf004063b802031dc010121c008090c00402cf8020167c0100494008024a003ff84001ffc2000ff760007fbb0003fc13001fe09400fe98c007f4c6003f8b0001fc58000fdbda007edec003f553001faa9800fce8a007e744003f1fd801f8fec00fc15e007e0af003ecfd001f67e400fad8a007d6c5003e9b6801f4db400fa046007d023003e66e801f337400f9316007c98b003e321801f190c00f85f8007c2fc003dfd2001efe8c00f7892007bc49003dc82001ee40c00f6b70007b5b8003d930801ec98000f5e30007af18003d5da801eaed400f50da007a86d003d29f001e94f800f43dc007a1ed003cf4f801e7a7c00f36de0079b6f003cc10801e608400f299c00794ce003c8d2001e468c00f1c860078e43003c58e001e2c7000f0f9400787ca003c242001e121000f02aa0078153003bf13001df89800ef5e80077af4003bbce801dde7400ee9300077498003b8a4001dc52000edc460076e23003b56a001dab5000ecf14007678a003b234001d91a000ec28c0076146003af0f801d787c00eb60c0075b06003abf3801d5f9c00ea96a00754b5003a8ba001d45c800e9cc80074e64003a5a1801d2d0c00e900c0074806003a270001d138000e7d000073e800039dae001ced7000e701a007380d0039a7b801cd3dc00e639600731cb0039758801cbac400e56f40072b7a0039427801ca13c00e4a6000725300039103801c881800e3e060071f020038df6001c6fac00e31b800718dc0038ad1801c568c00e253c007129e00387c8001c3e4000e18c20070c6100384ac801c256400e0c8c0070645003818e801c0c7000e000400700020037e77001bf3b400df3a8006f9d30037b5a001bdacc00de752006f3a9003784b001bc25800ddb20006ed8f0037542801baa1000dcea4006e752003722e801b917400dc2da006e16c0036f2e001b797000db6a6006db530036c31001b618800daac8006d563003692f001b497800d9ea4006cf52003661f001b30f800d927a006c93d0036325801b192800d8664006c3320036018801b00c000d7a62006bd310035d04001ae81c00d6dfc006b6fd00359f8801acfc400d61f0006b0f800356fa801ab7d000d5606006ab0300353fa801a9fd400d4a46006a522003511a801a88d400d3e860069f430034e1b001a70d800d3258006992c0034b22001a591000d26860069343003481d801a40e800d1aa80068d540034537801a29bc00d0efe006877f0034245001a122800d030800681830033f4c8019fa6400cf7440067ba20033c598019e2cc00ceb9800675cc003396a8019cb5000cdfba0066fdc003367c8019b3e400cd4060066a03003338200199c1000cc878006643c00330a38019851c00cbca20065e510032dbb80196ddc00cb12a00658940032aca8019565400ca51e006528f00327e100193f0800c99dc0064cee003250d8019286c00c8e1c006470b003220d0019106800c824000641200031f268018f93400c76920063b490031c390018e1c800c6b08006358400319558018caac00c5f920062fc9003167a0018b3d000c54500062a28003139880189cc400c48c6006246300310c78018863c00c3d780061ebb0030deb80186f5c00c31f200618f90030b0b8018585c00c264a006132500308308018418400c1aee0060d77003055780182abc00c0fb400607d9003027a801813d400c047c006023e002ffb58017fda800bf924005fc92002fcd48017e6a400bedc6005f6e3002fa078017d03c00be264005f132002f7300017b98000bd71e005eb8f002f4538017a29c00bcbb6005e5db002f01b001780d800bbab8005dd5c002ed4b00176a5800bafba005d7dd002ea838017541c00ba458005d22c002e7b800173dbc00b9916005cc8a002e4f30017279400b8df8005c6fc002e21b001710d800b82d0005c167002df488016fa4400b775a005bbad002dc740016e39800b6c6e005b637002d9a68016cd3000b6122005b091002d6d48016b6a400b5612005ab09002d4260016a12c00b4b20005a590002d16500168b2800b4022005a011002ce9c001674e000b35320059a99002cbdf80165ef800b2a660059533002c94380164a1c00b1fc00058fdf002c6880016344000b14960058a4b002c3dd80161eec00b09b400584da002c11b001608d800aff2a0057f94002be678015f33c00af4200057a10002bbb70015ddb800ae95600574ab002b9030015c81800adee00056f70002b65e0015b2f000ad3fc00569fe002b3a980159d4c00ac94e00564a7002b0ee8015877000abed40055f6a002ae610015730800ab40c0055a05002abc080155e0400aa9b000554d8002a917001548b800a9f260054f93002a679801533c800a94b80054a5c002a3d300151e9800a89f400544f9002a1280015094000a7f5e0053fae0029e770014f3b800a74820053a410029bc18014de0c00a69f400534fa00299390014c9c000a5fa20052fd1002968e8014b47400a54fc0052a7d00293f800149fbc00a4aa40052551002915400148a9c00a405400520280028ed00014768000a36360051b1b0028c3a001461d000a2bb800515dc00289a680144d3400a216c00510b60028714801438a400a174a0050ba40028476801423b400a0cb2005065900281e180140f0c00a0278005013c0027f5d0013fae8009f856004fc2b0027cd58013e6ac009ee20004f7100027a460013d230009e3fe004f1ff00277c50013be28009d9e6004ecf3002753d8013a9ec009cfc8004e7e300272a800139540009c5d2004e2e7002702e8013816c009bb96004ddcb0026d9f80136cf8009b186004d8c30026b2000135900009a74c004d3a60026887001344380099d0e004ce8700265fd00132fe8009932e004c997002639700131cb80098956004c4ab002610c0013085c0097f28004bf940025e8a0012f44c009751e004ba8f0025c0a8012e0500096af0004b57800259750012cba800960ee004b077002570a8012b8540095734004ab9a002548a8012a4540094d1a004a68d00250e6001287300093ea00049f500024e6a8012735400934dc0049a6d0024c05001260240092b4000495a0002499800124cc0009211c004908d00247068012383400917520048ba90024499801224cc0090d5c00486ae00242278012113c00903de00481ef0023fb70011fdb0008fa200047d100023d580011eabc008f06800478340023ad38011d69c008e66c004733500238528011c28c008dcc40046e6200235f68011afb4008d338004699b002339a00119cc8008c9a000464cf002312f00118978008bfec0045ff60022ecf00117678008b6300045b180022c55001162a8008ac8c004564500229e780114f3c008a2d8004516b002278e00113c7000899800044cc0002252b801129540088ff000447f800222cb0011165800886680044334002206f001103740087d1c0043e8e0021e138010f09c008737400439ba0021bb68010ddb40086a04004350200219510010ca880086090004304800216fc0010b7e000857600042bb000214bc0010a5e00084e520042729002127a001093cc0084536004229b0021017801080bc0083be80041df40020ddf80106efc00832d8004196a0020b9580105cac00829c000414df002094480104a2400820700041038002070380103818008174a0040ba400204b7801025bc0080e66004073200202690010134800804ec00402750020017801000b8007fbde003fdef001fdca000fee48007f29e003f94f001fb72800fdb90007e90a003f485001f911800fc88c007dff0003eff8001f6d6800fb6b4007d6ec003eb75001f4a2000fa510007ce0a003e705001f266000f9330007c50a003e285001f018000f80c0007bc00003de00001ede2800f6f14007b31c003d98d001eba3000f5d14007aa2e003d517001e96d800f4b6c007a168003d0b4001e73a000f39c80079828003cc14001e4f3000f27900078f38003c79b001e2bc000f15e0007866e003c336001e07f000f03f80077d88003bec4001de37000ef1b0007745c003ba2e001dbf2000edf900076b4e003b5a7001d9ba000ecdd00076258003b12c001d788000ebc4000759d0003ace8001d568800eab440075156003a8a9001d335000e99a80074836003a41b001d0ff800e87fc0073fa20039fd1001ced1000e768800736c40039b62001cca2000e65100072e420039721001ca78800e53c0007258400392c1001c84e000e426c0071cd20038e69001c628800e314000714380038a1c001c401800e200c0070ba800385d2001c1dc800e0ee4007035a00381ad001bfcb800dfe5c006fad80037d6c001bda1000ded08006f24a0037925001bb86800ddc34006e9e400374f2001b96c000dcb60006e17800370bb001b745800dba28006d8f00036c78001b53d000da9e8006d0a00036850001b324800d9920006c86e0036436001b0ff800d87fc006bfec0035ff6001aef4800d779c006b7980035bcc001ace2000d670c006af4400357a2001aac6800d5634006a75000353a8001a8b4000d45a00069e880034f43001a69e800d34f000696640034b32001a48b800d24580068e2a0034715001a291000d148400686320034318001a093000d04980067e020033f010019e7b000cf3d800675bc0033ade0019c65800ce32c0066d8c00336c50019a5f800cd2fc006654a00332a50019842800cc2140065cee0032e770019639000cb1c400654d60032a6a0019438800ca1c00064cfe003267f0019244000c9220006451a003228d0019045800c82280063d540031eaa0018e50800c7284006354c0031aa60018c50800c62840062d4e00316a70018a5f000c52f8006259600312cb001885c800c42e40061dc00030ee0001866d000c336800616060030b030018476800c23b00060dbc00306de001826f800c137c00605ec00302f50018083000c0418005fe10002ff080017e88000bf440005f632002fb190017c92800be494005ee66002f7320017a9b000bd4d8005e672002f3390017899800bc4cc005de7a002ef3d00176aa800bb554005d6b6002eb5b00174b6000ba5b0005cef2002e77900172c1000b9608005c744002e3a000170e0800b8704005bf88002dfc40016ed6800b76b4005b7aa002dbd50016cee000b6770005afca002d7e50016af7000b57b4005a84c002d4250016916800b48b0005a086002d0430016730800b397c0059902002cc81001654a800b2a50005915a002c8ad001636b800b1b5c00589da002c4ed001618c800b0c640058270002c1370015f9f800afcfc0057ae0002bd700015dcf000aee780057364002b9b10015be4000adf1c0056bd0002b5e800159fb000acfd4005643c002b21d001581a800ac0d40055ca6002ae53001563a000ab1d0005553c002aa9e001545c800aa2e40054dd6002a6eb0015297000a94b800546a0002a35000150ba000a85d00053f540029faa0014eed000a776800538080029c040014d1c000a68e000530d000298680014b53800a5a98005298400294c1001497e800a4bf40052250002912800147a1800a3d0c0051acc0028d6600145c0800a2e00005133c002899e00143ed000a1f680050c3e002861e001422b000a1154005051400282880014064800a0324004fde80027ef40013e9a8009f4d4004f6d60027b6b0013cd50009e6a4004efe200277f10013b1e8009d8f4004e928002749400139650009cb28004e22e002711700137b08009bd84004db600026db000135f68009afb4004d4560026a2a00134360009a1b0004cd8200266c1001328b00099458004c6c4002636200130db800986dc004bfce0025fe60012f0f80097878004b8d00025c680012d5a80096ad4004b1f600258fa0012ba680095d30004ab2c002559600129ea00094f50004a42e0025216001282e800941700049d420024ea0001267d800933ec00496400024b2000124c4000926200048f7400247ba00123070009183400488d20024468001215180090a8c00481ae00240d70011f928008fc940047ad00023d680011de80008ef4000474140023a0a0011c3b0008e1d40046d9a00236cb0011a8d0008d46800466f2002337800118ec8008c764004607a002303d00117488008ba4400459c20022ce000115960008acb0004532a002299500113f180089f8c0044c96002264b0011258800892c4004460e002230700110b2800885940043fa00021fd00010f19000878c400439100021c870010d7900086bc8004328600219420010bd880085ec40042c2c00216160010a34000851a0004257a00212bd001088b000844580041ef40020f7a00106f6800837b400418840020c42001055700082ab8004120e002090700103bc00081de00040ba600205d1001021a800810d4004056c00202b60010097000804b4003ff46001ffa3000ff000007f800003f8e4001fc72000fd700007eb80003f26a001f935000fbe30007df18003ec74001f639000fa508007d284003e63e001f31d000f8c70007c638003e034001f019000f7510007ba88003da24001ed12000f5be0007adf0003d3d8001e9ec000f4330007a198003cdd0001e6e8000f2ac80079564003c7be001e3df000f11f000788f8003c13c001e09b000ef8380077c1c003bb0c001dd86000ee0480077024003b522001da91000ec8700076438003af26001d793000eb078007583c003a91c001d48e000e97e80074bf0003a312001d189000e7fb00073fd80039cf0001ce78000e6700007338000396b8001cb5b000e4f30007279800390da001c86d000e38100071c080038b2a001c595000e213000710980038566001c2b3000e09f800704f40037fa8001bfd4000df200006f90000379a2001bcd1000ddae0006ed7000373d8001b9ec000dc440006e2200036e06001b703000dac80006d6400036814001b40a000d9570006cab40036266001b132000d7ea0006bf500035cae001ae57000d6748006b3a000356de001ab6f000d5010006a8080035142001a8a1000d39b00069cd80034b78001a5bc000d2260006913000345a4001a2d1000d0ba000685d00034024001a012000cf5280067a940033a500019d28000cddd00066ee8003348c0019a46000cc76000663b00032eea0019775000cb098006584c003296200194b1000c9a480064d2400323de00191ef000c837000641b80031e0a0018f05000c6cb8006365c00318900018c48000c57700062bb80031316001898b000c40b8006205c0030d7200186b9000c2a88006154000308120018409000c14f80060a7c003027e001813f000bfe70005ff38002fcfc0017e7e000be8c8005f460002f7820017bc1000bd3c0005e9e0002f22a0017915000bbdf8005defc002ece20017671000ba890005d448002e77400173ba000b92d0005c964002e20a0017105000b7d58005beac002dcb60016e5b000b6880005b43c002d75a0016bac000b5230005a918002d1d600168ea000b3d200059e90002cca00016650000b28600059430002c77c00163bd000b134800589a0002c258001612c000afe180057f0c002bcf60015e7b000aea400057520002b8200015c0e000ad6600056b30002b2f40015979000ac15000560a8002adba00156dd000aac500055624002a89e001544e000a98480054c18002a3bc00151dd000a84f8005427c0029e840014f41000a6f8800537c000299740014cba000a5bf00052df800294700014a37000a4840005241c0028fb600147db000a34c80051a640028a860014543000a2088005104400285bc00142de000a0d9800506cc00280d200140690009fa18004fd0c0027c1a0013e0d0009e668004f334002772a0013b950009d278004e93c002720e00139070009be20004df080026d0600136820009aa60004d5300026846001342300099798004cbc8002637800131bc000983f8004c1fc0025e880012f44000970b0004b85400259c20012ce100095e00004af0000254f80012a7b00094a48004a524002501e001280f000936f00049b740024b4600125a30009239800491cc00246b4001235a000910e0004887000241e200120f10008fe680047f340023d700011eb70008ebf800475f8002388e0011c470008d9200046c9000233f800119fb0008c6f8004637c0022f4600117a30008b4380045a180022ac800115640008a258004512c0022650001132800088fe000447ec002219e00110cf00087d680043eb40021d160010e8b00086b08004358400218980010c4c000859300042c98002140e0010a06000846d8004236c0020f9c00107ce000835880041ac40020b08001058400082330004119800206900010348000811100040888002022600101120007fff8003fffc001fdf4000fefa0007ee80003f740001f97a000fcbd0007dd50003eea8001f514000fa8a0007caf8003e57c001f0aa000f8550007b950003dca8001ec34000f61a0007a898003d44c001e7f8000f3fc000797e0003cbec001e3c2000f1e000078680003c340001df78000efbc000775b0003bad8001db3e000ed9f00076480003b240001d6e8000eb74000752c8003a964001d2ac000e95500074278003a13c001ce98000e74c000732400039920001ca6e000e53700072138003909c001c64c000e326000710d8003886c001c22c000e116000700d00038068001be3c000df1d0006f18800378c0001ba56000dd2b0006e0a00037050001b622000db110006d0680036834001b224000d9120006c0d8003606c001ae3e000d71e0006b1080035884001aa2c000d5160006a060003502c001a618000d30c000690e00034870001a258000d12c000681b000340d40019e74000cf3a0006723000339140019a94000cd4a00066278003313c00196b6000cb5b000652e8003297400192ce000c9670006439800321cc0018f02000c781000634600031a300018b26000c591000624a80031254001872c000c396000615100030a880018380000c1c0000606c000303600017fd0000bfe80005f7c8002fbe00017c16000be0b0005e850002f4280017852000bc290005da18002ed0800174a8000ba530005cb80002e5c00017112000b8890005bce0002de6c0016d86000b6c30005af18002d78c0016a08000b5040005a088002d03c0016638000b31c000591b8002c8dc00162b4000b15a00058400002c2000015ef8000af7c00057490002ba480015b52000ada900056600002b30000157b2000abd9000557a8002abd00015418000aa0c00054928002a4940015074000a83a00053a800029d3c0014cc4000a66200052c200029610001493e000a49f00051e180028f0800145e8000a2f4000510c000288600014288000a143000503e000281f00013f340009f9a0004f5c80027ae00013bb60009ddb0004e7f800273fc00138360009c1b0004da580026d2c00134f60009a7b0004cd080026684001318c00098c60004bf500025fa40012e2c00097160004b240002591c0012adc000956e0004a4800025240001278200093c1000497980024bc80012432000921900048a680024530001211e000908f00047e080023f000011dce0008ee7000470a000238500011a8e0008d4700046408002320400117720008bb9000457680022bb400114660008a3200044b4000225a00011138000889c00043e200021f100010dec00086f6000431d000218e80010b0e0008587000425c800212e400107d600083ea000419b00020cd400104e2000827100040d5000206a800101e000080f0000401e000200f0000fef40007f7a0003f590001fac8000fbda0007dec0003e8f0001f478000f8960007c4b0003dc58001ee2c000f5880007ac40003cfd8001e7ec000f26400079320003c418001e20c000ef7a00077bd0003b878001dc3c000ecac00076550003ac90001d644000e9c800074e40003a178001d0b4000e6f6000737b000395f8001cafc000e424000721100038b78001c5bc000e15600070aa00038018001c00c000de920006f49000374b0001ba58000db9a0006dcd000368c8001b464000d8dc0006c6d00035e30001af18000d6320006b1900035378001a9bc000d36400069b100034860001a430000d0c0000685e00033d980019ecc000ce0a0006705000332700019938000cb36000659a0003276000193b0000c876000643b00031c800018e40000c5d200062e900031278001893c000c336000619b00030738001839c000c07e000603f0002fc680017e30000bdf20005ef80002f2b00017958000bb660005db30002e8480017424000b8de0005c6f0002de480016f24000b65e0005b2f0002d4a80016a50000b3ec00059f60002cb000016580000b18200058c10002c0780016038000aed200057690002b5e80015af4000ac34000561a0002ac400015620000a9e200054f00002a278001513c000a76c00053b6000299180014c8c000a510000528700028f18001478c000a2a800051530002858800142c4000a03e000501f00027c900013e480009df60004efb0002735000139a80009b980004dcc000269c000134e0000994c0004ca6000260e0001307000096f40004b79000257080012b8400094900004a4700024d9800126cc0009242000492100024478001223c0009020000480d00023c380011e1c0008de600046f300023298001194c0008b8800045c40002299000114c8000893a000449d000220a80011054000872e0004396000218b00010c580008516000428b00021008001080400082ea00041750002077000103b800080c000040600001fec0000ff600007e8a0003f440001f608000fb040007c9a0003e4c0001edf8000f6f80007a7c0003d3d0001e5b8000f2d8000786e0003c370001dd90000eec800076740003b3a0001d608000eb0400074860003a430001cdc0000e6e00007278000393c0001c608000e3040007094000384a0001be58000df2c0006e96000374b0001b698000db4c0006cbe000365f0001af48000d7a00006abc000355e0001a768000d3b000068e4000347200019fb8000cfd800066ee0003377000197d8000cbec0006508000328400019010000c80800063100003188000188f8000c47c000616000030b0000181b8000c0dc0005f960002fca00017aa8000bd540005dce0002ee700017380000b9bc0005c000002e0000016c70000b6340005a3c0002d1e00016568000b2b400058780002c3c00015e38000af1c00056cc0002b6500015798000abcc000550c0002a86000150d0000a864000534200029a1000149a8000a4d4000519e00028cf000142f8000a1780004fe600027f200013cf00009e780004e720002739000136980009b4c0004ce0000267000012fe800097f40004b2c0002596000129a000094c8000498a00024c500012318000918c00047ee00023f600011cd00008e64000466a0002335000116a80008b5400044f6000227b000110b8000885c000437c00021be00010af0000857800041f000020f8000105080008284000408000020400000ff280007f940003f2c0001f960000f9f00007cf40003dc00001ee00000f4000007a000003c500001e280000ee78000773c0003aec0001d760000e8d00007464000396e0001cb60000e3280007194000382e0001c170000ddd80006eec00036d00001b680000d9180006c8c00035960001acb0000d3b800069dc00034520001a290000ce50000672400032e400019720000c9100006488000319a00018cd0000c3e000061f0000305c000182d0000bed80005f6c0002f16000178a0000b9a00005cd00002dda00016ed0000b5200005a900002ca800016540000b01000058080002b6600015b20000ab5000055a40002a3000015170000a698000534c000290600014830000a230000511400027f800013fc00009d600004eb000026c40001362000099280004c9400025be00012df000094e00004a7000024900001248000090400004820000237e00011bf00008bf000045f40002274000113a0000879000043c8000215c00010ae00008318000418c0002048000102300007f000003f800001f3c0000f9e00007b380003d9c0001e400000f1f000076e80003b740001d400000e9f0000732000039900001c640000e3200006f7800037bc0001b640000db200006bf000035f80001a880000d44000068a8000345400019be0000cdf0000656000032b000018de0000c6f000061a800030d400017f80000bfc00005df00002ef800017160000b8b00005ab80002d5c00016520000b29000057400002ba000015700000ab8000054280002a1400014a20000a51000050c8000286400013cc00009e600004da800026d4000130e000098700004ac0000256000012500000928000047f000023f4000119800008cc00004510000228800010dc000086e000041d000020e8000101e000080f00003f280001f940000f6600007b300003c580001e2c0000eb00000758000039780001cbc0000e040000701000036a80001b540000d5c00006ae000034200001a100000cce000066700003240000191c0000c48000062400002fb800017dc0000ba000005cf00002db800016dc0000b26000059300002b5000015a80000a860000543000028d8000146c00009f600004fb00002698000134c000096600004b300002480000124000008dc000046e000022600001130000085c000042e00002048000102400007da00003ed00001e980000f4c000076400003b000001cd00000e6800006f2000037900001b100000d88000068e0000347000019480000ca4000061a000030d000017800000bbc00005b400002da000016000000b00000053c000029e000014280000a1400004da000026d000012c00000960000048800002440000118000008bc0000436000021b00001020000081000003d200001e900000e900000748000037a00001bd00000d4000006a0000032a000019500000be000005f000002d4000016900000ad0000056800002900000148000009b800004d800002480000124000008a8000045400002080000104000007b000003d800001d000000e7000006d00000364000018c00000c5000005c000002e0000015e00000af000004f8000027c0000126000009300000448000022400001020000081000003b800001dc00000d4000006a00000318000018c00000ae000005600000270000013800000840000042000001e000000f0000006200000310000015000000a800000420000021000000c800000640000024000001200000058000002c000000c000000600000008000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def arg (i : ℕ) :=
  let w := (windows >>> (46*(i/2))) % 70368744177664
  let x := w % 17179869184 + i%2 * (w / 17179869184)
  (x+1-21000+76)/162
private def val (i : ℕ) := (counts >>> (29*i)) % 536870912
private def edge (j : ℕ) := j*400000
private def boundary := unpack 0xf8338a03dcbb340f629a303d493f00f4209403cc6fac0f217e403c44c580f00ea103bc25280ee04bb03b3fed00ebfb1903abd99c0e9f26603a3b5c00e7e97b039b92bc0e5e00703936b9c0e3d68e038b47540e1cc88038323bc0dfc3bc037afed00ddbbb20372dbc40dbb2ce036aba900d9aaa303629ad80d7a29a035a77a80d5995c035255700d390a1034a30040d187e503420ec40cf7fd70339f05c0cd77960331ced40cb70070329ad500c967ad03218f400c75fa803196cac0c556ea03114b000c34e4f03092c0c0c1467703010e380bf3f8402f8ed700bd379102f0cd240bb2fd502e8ae780b927a302e08edc0b71fe102d872740b5187502d050080b310f402c834040b10a6202c018f00af031702b7fe680acfc1c02afe1000aaf55c02a7c93c0a8eeb5029fad740a6e7e002978f500a4df6f028f72c00a2d9e4028756380a0d2d0027f3e0809ecce20277258c09cc6a4026f106009ac1a40266f9a4098bb1e025edecc096b3db0256c400094ae93024eae14092a89f02469530090a2a6023e7e3c08e9d0902366a2008c97bf022e554408a92f0022642b00888deb021e300c086895102161dcc0848547020e0c4408280d90205f9000807bed01fde3f807e77d401f5d7dc07c754e01edcbb807a713001e5bcc40786cc701ddaa88076697601d59d6c074657c01cd914007261de01c57eac0705ebe01bd746c06e5b8501b5671c06c58f701ad5d0406a556001a553180685376019d47a4066506b01953cf40644e7a018d375c0624c1b01852ea00604b25017d2ad005e49e30175245805c48b3016d1f1405a471a016517b00584663015d155005644c4015511cc05444a9014d0fb805243b201450e9405044ab013d15dc04e4492013511a404c44ae012d148804a46040125188004846f0011d21840464853011524500444ab3010d2f0c0424c69010537640404f3600fd414c03e516600f54a6803c539600ed569003a56db00e55fec0385a9100dd71980365e8a00d583ac034637a00cd9834032687400c5ab140306e3700bdc40802e745c00b5dbec02c7a9200adf91002a828600a6193002889fd009e39d0026924600965c380249bb5008e838c022a51a0086a880020b067007ed84401ebcda007709e801cc8bf006f3dc801ad58100677550018e57f005fb744016f58e0057f93001506c10050406c013190200488bdc0112dfa0040e32400f44450039423800d5be80031a3ec00b76e5002a183c00995bd00229808007b75d001b2a94005de720013c1fc0040003000c30b400213bd0004539c0000000 30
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

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.windows,
      Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.table85]
  intro i hi e he
  have f : LaneSieve.pos 248 = 5588 := by decide +kernel
  have h := LaneSieve.compiled.2 (2*i+e) (by omega)
  simp only [LaneSieve.arg, show (2*i+e)/2=i by omega,show (2*i+e)%2=e by omega] at h
  exact h
