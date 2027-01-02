import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1

/-!
A direct segmented sieve on the progression 21000 + 162*i + 133.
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

private abbrev pred (i : ℕ) := rough (21000+162*i+133)
private def count := Nat.count pred

private lemma append (a n : ℕ) :
    count (a+n) = count a + Nat.count (fun i => pred (a+i)) n := by
  unfold count
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ pred (a+n), ih,
      Nat.count_succ (fun i => pred (a+i)) n, Nat.add_assoc]

private def window (a n : ℕ) := pop (primeBits ds a 400000 21133) n

private lemma shift {a n : ℕ} (h : n ≤ 400000) :
    count (a+n) = count a + window a n := by
  rw [append,window]
  congr 1
  symm
  apply pop_spec (S:=400000) (by decide) h
  intro i hi
  have e := bits_spec (a:=a) (r:=21133) correct_ds (by decide) (by decide) hi
  rw [show 162*(a+i)+21133=21000+162*(a+i)+133 by omega] at e
  exact e

private def windows : ℕ := 0x713ef3378e0520f86706f25305ceb5b26244f6bca223c7395adea1dbd4c06a28198d36b77bf24ada57cddb9c06af1ab6d8b9555d1ddaf63d81157f6b73e967584da06e10a53916368d3a1ca1d8bb4e12952d62df677745157bf7d6e90355d6c1128471d72915ec522759678c67433d60bfe9c517957ef808d4ddd5deec41f05155ae788344a555bb8cd777f55622384d7655160d35f29153823559c4e54d0e64291a15294a1aecdd54799688f4395098982fcf153c72b8e91314ebb72b947f53908147192d4db140c7de9d3664a4c32754d8d2075c8ed36038d372f54c489b02caa530f310e93ef4c30e39f590d2dca02e51fd4b2b6922c9bd2b3387752af4a862541d48d28a00e573514a10288c4f2d27b334791eb49bde4fe52c526994799091499a93e4cb3d263b728332b48f718274f7d2097af391f547a67099cb9d1d28900d3b94733021245f51c41747f21d45f2c338516d1742bd1123345b9ea4dc2f5168cba0918f4597b11bc15d1603e53d25945041951cf3d1388fea75cb43df25fec59d0bd2bbf723942642c3448850937891953f42009ec3c8a50725ecf34a141b379464ed505f0c0e91f5417149c8d605056d6157119413a65aa4c05040ede971df40cd0e8d42ad02852f2b52d404a2eea50dd00d1ab252733fe873a04f24ff1f4e3f54b3f86e33ad8b4fcc1ae5d3273eda730a4854fa92eb1b1f13e79b5d3c96cf9918bfb5013e444e3b42ccf8652adf36b3dd92bbfc54cf60ef4eb5953d43fc5f41bcf4bc0c7f2b33d19c231c8b4f2c165f30593c7bb128c55cf17080c129f3c47253dc2c4f01f36032753bddbab7e19cef22fb3530d3bbe2ecf45b4ee281fd92bb3b6aaa4acbbced80ee3b0773b21cd50c6e4ec5d42b31133ae36cbcca9ceae78e076473a9af0084734ea42589704f3a5ce85ec674e800a33b72f39f5b75544e4e68f9fd90e93999b269607ce614c2670c53970dbbbcd34e51f7b7d207392902eacf24e451d34517538eb9a97c63ce385c169213385ce4c3c8b4e14b12c137338021d014fa4dfdfef7f30737e3e4dc4034de757ccd0d7379364c6ce2cdcbcd1b132336f3371445ccdb7c79872bb36d5195acc7cdb05a77918536998c4949ecd8d7cec71c1362c1c5d4becd8613bf52bb360e76154f8cd774091f07d358df3b7d1acd61085f11a5357a439b43f4d5c20afb3e93521e5efd3a4d4609ae514334ca0528c4acd2d9f487059348f7b70477cd1eff367549344b54b7c82cd06b17db06b34112515c6eccf82cabd27933d70d2ec69ccf0f29dd2f333a6c38d553cce74097b17933764a97c29ccd8c035f12133595268d294cd1835fb0ef3332dd69515ccca50fcb097331f9c634b64cbe4ddc31db32efab8ed604cb2635770733299bf24519cc9a806b322d326065714f3cc90edd0f25d3230945e57b4c875f82b2ed31ee1d1fcc3cc76cbc1332331d1c988cabcc721272d28131a28422cd4cc618ac7f1db317cb0784584c51064312e1311e5de44b7cc3e3047925930e61053c704c327abb336530a4622740bcc11d643d3b93034a863483cc03db07d26730061fdec74cbff3bb0d2572ff3a6c7468cbfa96df702b2fce6e11ce1cbecb03490fb2fa04f85c41cbe371b2d0832f7b5f364af4bda3a9211172f5695574714bd1065971ab2f285599428cbc7c894528d2f0386ebd1fcbb31d49f1532e8349f9c74cb9c3f9631392e67ee8244b4b90dc72523b2e15dca5c4bcb80f17731d52df18e92441cb759687f1a32dcd564f41a4b6ece1f918b2da92e8f48acb63836871512d731c7ec634b58495a12dd2d4f13f6c094b48969272c32d196040c764b441a4c70b92d07653ac80cb3b1cdbf42d2cadb9fecc14b26f8e8f1eb2c6680fb5384b1769e952b72c4bfb7750dcb0a21df94c72c1faddec7dcb037984506f2c05146c4a4caefa6f2749d2bb5b1f142acae6d8ff11792b89b18a4bacae02e0631852b6f33dcc3b4ad75f1491a92b54b0d84f34ad0c6a0b1532b3a72f2c27cac17f4870bd2afd4032c3a4abd1d5452392aebb427ccd4ab235e1d0b32aaead5e445caa74cc6f3932a946360c35caa2ea90d0b32a7a39ee47a4a9c659fd1cf2a690edd48eca981784f1192a4efe974344a91930231752a3d9fe8c45ca8d36cc91bd2a2c3114c174a86c6ea12e52a1292f1470ca7e299293dd29d6133c466ca73543ef10729b38243409ca6450efd2bd2988c1eacbdca5dde1f536f296eed27c40ca599944324b29555ebec6eca5337343211294441194794a4cc74f33352921e2de4524a443cfdd0ef29083f115154a3990a5303328ddb7c349bca354a79112b28c43026cfa4a2eedc8932f28b34423ca2ca2aac5ff1ef28a22cfc444ca2448ae91792888c2114ae4a200ef750852877c77fccd4a19b78971d3285e724ac9d4a1367fb51d9283cdab44754a0b0200f2b3282392e1c1aca06cadfd1b5280a43d54854a00769a543527cf5ebdc3549efae80928f27b648e4c88c9eb7accb191279d4173d2d49e53e5211ad278caf76c3449e117e2d271277c06e8c1449d48fe672352749efac53149d06b70f10927393b95459c9cc3e2872072728a1b5c7a49c81201d24f2717e7cecc449c1de78925526d5b81b47049b35d30917f26c5325847c49ab1ff7350526a45221c4cc9a4f50af1f3268b8f59437499ec34b902f2672f1e0c72c99aa994d1132641a39cc37c98e58ab961b2631313847c498a4393313f2620f41bdbdc984242a52ab26004544c2f497e0cf4331525f0049d488c977ec68b13125d786f44aac96dbc8450ed25aeec6c482c969b6bbb42b259ec49348fc965a43b5221258e5a1449c49618a67f26f2575e5e0458c95b76e5b1f32565c5fe4a3c9556a05715f254d7276d0549515765f0eb253d56f654bc94d502170712524fc8454049433c5a369b24fca63cc4a493d27b5b0d524dc52cec53c935124df0cf24cc6138419492f2015d09524ac5eaa45ec9271863b2f324945dbf4d1c9231953b179247438634c84917085f11112454279944f49110e49504d243c3996450490915e291552414812c413c90122ea342323ecbb3147048f934bdb3e323dcefb5473c8f54020d0fb23cd202f41ac8f14c30f10d23bd31e5c5f48eb5649732323a5738e46fc8e7686872b52395c2ae43748e374a1f1a12385fa42c1dc8d9accc71cf235ecec9c7948d5bd70121d232fb3a350648c9f3ecf14923200408c97c8c60ab9f0af23088b53456c8c02826b24d22f8abc742fc8bc3de6709522e16960c7248b46ebf508722c2138ac4548ac972fb231228b98cfc2548a0f3a5b0772274553f444c897484fd26b22554887c92c893680cf0a12245d365493c88f8b38304122271b79c3ec887dcbad12d2217c46648e488400a49051220842154bdc88021c7529321f8c94648cc87c4564145f21e95df5c7f4876864c748b21d26f98c844872b2e2122321c330b0c88486eda81111d21ac192fc0948635afcf05d216f072067dc859dbea70d1215838bec4c485429e65059214921ebc36c8505e45529b2139d504417c84c8b93108b212ab168c09c848c1ec50d9211b6c6bc56c844fba310f9210c73abc51c8413dc1740b20fd73234bfc839a9d931d120df1b31ce24835e41c90ef20d00eaad6ec830396a71df20a30916c38c826df7cb03b2093f36cccf48231ed5d18b207d56dfc46481d770dd099206e647ac884819bb8a30a1205f7e22cb14815fcfcf0dd20506655d84c80e7d5f90c520328949488480ac280328d202388ef474c80700a211112014a15142b48016d3f138f1ff6d4c5c2547f8241331b71fd9155dc4bc7f28e9272811fc2dae4c3147eed654d3391fb4075558447eb2a1250cb1fa55c8846c47e7811510fb1f969aabd16c7e3cc8692291f5b84ef46a47d51001142b1f4cdb33c41c7d1634674f91f3e27524d9c7cdb36eb31f1f2f7ec5c4f47ca09b9d1251f0afb9648a47bf1ce1723f1ef5362c4c2c7bb782070e71ee688d8483c7b7cba731571ed7e9cac7547b427c4f2071eb39524c5247ab15faf11d1ea519e64b4c7a771fd713f1e80a953d6a479e556212631e7215b4432c79ab96c917b1e63abe844b4795504dd7371e4e11234ed4791b374b2271e3f80404f2c78c51ddf15d1e29fd4c441c788b1efd1371e1438abc6fc78348e1105d1e05e6f9c33477faca734311df02b35c50477a3f67921b1de1e2c04d34776b02d71bf1dcc889f45547715538d0ef1dbe193cca5c76db74b51f91da8b02bc4dc768629173df1d9a632fc72c764d34a50951d8534da43ac75f8592b5571d76e590499475bef33128d1d68afc8425c75867ec31291d535fa8553c753134291d31d454e99c06c74f8a68f6fd1d371bbfd8d474a39ae111f1d1aae5d41e4744eac830ad1d0ca6a3c2bc73ddcce30e71cdb57fcc38c7335228b1911cc63085c9dc72fd172918b1cb8563346ec728d9a272f31c9c5eefcc0c72558c430cf1c8e5200445c721d53c905d1c79603bc62c71ae112b0851c64945fd764717674e32bd1c568a7ac6a4713e3b311551c4899eec86c70eb24dd2351c33bd3ace4470b35c6f0d71c1ed848c20c704405c51b51c0a1512ccec700cdcdb3051bfc40f5451c6fd57cc31b71bee77ecc65c6f9dfe4d2a91be095ef486c6f668cff0d11bcbf2e4c69c6f13fced0811bb7320a47146ec15f471fd1ba969c9c7146e8a34e51df1b9ba69d43246e5348ed1111b8e113ac3146e1ca3a31a91b797a6ec1fc6dca68c12851b6bd79546846d9402ff4f71b5e1ab9c0ec6d5ce64132d1b50737848cc6d0b68bd0bb1b3c136045fc6cd52be506d1b2e900f4d446c9ed25f2b11b20f5abc8c46c6855550951b1331eccd546c3158032ed1b05801d477c6bfab43d0431af7db08c7146bc443db23f1aea5cdfc4346b8e76ff0dd1adcc4f4ca346b5838e72611acf5a4645ec6b077c312531abb3938c3ec6ad150772d71aa6c4ff43546a8071e33551a99783544b46a4abb431791a8c0a594c2c69fad0c324f1a77fbcdc5dc69c4ec5b0e11a63dc0f45b4693ea5d11851a42468cd4e468ee93951611a34f1acc78c68b9337b1491a27a195444c6883b9e902d1a1a4c02c39c684e818f6a11a0d0d6c49a4681990192e319ffcb13482467e4504702f19f26604426c6794a86b05719d7e94f414c67453a5317119cab0e7cc7c670ff0c711919bd62e8c6bc66db9fb50cd19b055b8c1c4668c76e3803199c8994ce7c663d109b17f1988a0dfc89465edfca13351974e6bc431c659f3879421195aad135064651b609520b194069ad43dc64e7d20d1671933646a42ec64b3c6290e519265f7a5104647f5c4b43d19195599448c644b44a914f190c4f6143bc6416e21f0f518ff2c8842ec63e2888710318eb9fc043b46395185950718debe8641dc632d80e713318c4eac95acc62f9e09306f18b7ee414d8462c53f8b11f18aae748c0dc62921c2d18b1897a181447c622ae1d11dd187dcb39c65c61dd744514918641cf9c54c615d74f129f18511d89da24612ac81916d18445ffdc31460f846f70b31837a327c52460c4d411527182ad015c7246091e989125181e191744f4605f22d1075180b06e243646012d4b106b17fe3ce746ec5fdf8f3311717f1837646d45faca97312717e4d323c0ac5f79e5df26517cb7ed0c7c45f147edf07117b87c28cda45eaf699b06b17a58202c59c5e7cc30b48f1798e472cb845e4a4795261178c5a7442fc5e1834571ad177fba6ac28c5de5bc9507d17731648c3345db3168f08d1766816bc7845d80ff15123175a031044d45d4f15213b3174d770bcaac5d1cfd7b1d51740eaac41145ceaa8d122b173465e6cb4c5cb864151011727df05c0d45c8682ed13f171b7482c1dc5c54eaab293170f07fbc4445c2353613bf16f621de44945bbfa8d13b716e9bed1442c5b8daf4d09516dd4870c6dc5b5c1c7905d16d0c0a64e8c5b2a4fe107d16c461eb45dc5ae05ec10f116abe6bcc0dc5a96b5f70c9169954b4cb3c5a4cc82f1af168d1e3e42745a1c097f6fb1680e035426c59eb1bb5115166e7e6bc1a459a16b1314f16623c6bc47c5970ab0731b16561132c2245927405b2751643a39ac95458f64fad221163787ffc97458ad33c711d162535924bfc587bff5d37d1618eaa0c8c4584b9f2d1d9160cd01f465c581ae1071471600ba86443457eac26523b15f4ac2349bc57ba10c10a715e881c643e45789dc610d115dc5d08441c57590e0d26d15d03b18444c5710e7a31e315be4c77c1e456e0a56d33915b23542461456b04c453e515a62166474c56506f6f1eb158e308f427c55f13eab1d315765909552455c181c527b156a472a4304559121db063155e502a41cc556176bf3a11552695a48bc55324edd0f51540a105c3cc54eaa7cb0a11534c483440454a387b51131522f712cc145474092334d15170b75c5ac5444539312f150b1f1844a45414bccf08714ff57c144f453e5ee3f2e114f394cf41d453b6a07105114e1dd8642ec536fce971e514d6079e435c5340591107714ca2e7e43d4531164e919714be862942ac52e2bc8d21114b2ddb042d4529d045358114a16813460c526dc43112b1495955bc72c523efba10d114840b05458c51f8e4bd23b147850a2437451c9e96b0fb146ca84441cc519b40e905d146110654a94516cc5990a1145550864814513e2fd334d1449bdcf41c450f863af13114329148c6d450b3510d2e7142706f248ec50851e7725d141b76cc4a7c5056d9db105140a3fd847f4501205e707d13f9269f41744fcd3b0f0ef13ed8d2ac31c4f9f468d12713e210bfc5744f7145e32c313d696b94b844f43755310d13cb3266c6844f15b10908313bfb7c4c3c44ee81c5d08513aeb089c5fc4ea44e1d24113a34f56c1044e6012b90ad1392534eca9c4e32c3033391386f7b1c3b44dee4c5d2031375db8a422c4dc12615077136ab2b84d1c4d93e1f3067135f57dac3bc4d6694bb0591353f3e3c6644d39259b1dd1348a86243e44d0c3b210ad133d61374b844cded0f52d513320d40c4ac4cb17f651851326ac03c6f44c8422451d1131b70af4ca44c5733370fb1310432d52f44c2a9a51255130505854e744be73b5708b12f4394e497c4bbac0fb13712e93435c2dc4b783b7d15112d87e1640a44b4b9bdd1b312cd6497465c4b1f816316712c2417bc3544af2f48f10f12b7302b475c4ac698c30b912a67b2f4c144a83ef2b115129b728f4f6c4a57d4b748112907f25c8a44a2bdd332d51285558dc3ec49ff32970dd127a3b5ad53449d353bb24f126f4a4f4d8449a6fbd312b12644bf256b4494f5d7b041124e673ac25449238c831f112435f3943d448f785dd1f312385e56c3b448cb8c330c512227387c73c487415ff05f121775a756644847df650b5120c8c9b4714481c6b7322f1201a312c40447dbd29f0e911f17ea0471c47b094cf33b11e6adc3601c4785125b1c311dbdbe049844759de8d3fb11cbae624894471929b315311c0e2124e8446ee080119311b60e3ec67446ad5b8517911a08b5bc874466cd91b1031195d957c3244641e24b065118b1043c3bc4616cbb10df11805da6c7e445ebd58b15b11759514408c45c0f01104d116ae81244ec4595faaf4d9116025c2c2ac456bc5c913b1155a747ca3c454136d5139114b095dc1ac45171b3b2ab11406af6405c44ec40471531135cdf2c38c44c23013129112b3bf144944497b0cb0411120af7ac644446d703f01111160e0a4e6c4443437f163110b824146444418ad751171100e12e424c43ee3c5906710f653ac442c43c42da106510ebbf5ac9c4439a0de909710e15790416443704b8f0f510d6e1a3485c434676e909310cc62274764431c7d991df10c1d758cabc42f2887f3bb10b776b4c56442c975fd39310ad2e06c284428b26592db109d79974f34424c338b0ff108dcb2140fc4222c24f0ad10839be3cefc41f9b09d07d10793e8747d441d0168d0a7106ee267c8fc41a7032b29f1064a6ff45c4417e1b5304d105a55e541c441548e9d0e7105001da48e4412b68ef0d71045b72bc62441023a17051103b6b86c08c40d8e39759d103134bbc46440b077a71bd10270be541944087581d13b101cbd6bc5bc405e55f56bd101273b8494c4035ae651ff10085c9cc2dc400cb19f0290ffe085341dc3fe3dbe11510ff3df49c6b43fbaf0df22d0fe99cf3d1843f9229f12ed0fdf774e552c3f69bac70a50fd56f16c1f43f414a971150fcb3ad643a43f18ae610710fc12d38423c3ef039b733f0fb6f61f43ec3ec7808907d0facc11bd0a43e9f2d651930fa2c371c02c3e76e4b51710f98b3c3c8cc3e4eec5d11b0f8eb3ca453c3e2696b708d0f84ab9353c43dfe7faf0870f7aa6e5c86c3dd6ac310710f70b8bdc1743daee0310cf0f61aded4a643d72fdb90cd0f57b49743f43d4af91d0b30f4db8cbca3c3d22e70f1e50f43ce3c45cc3cfb3b330730f39dd5044dc3cd386796a50f300481cf343cac637f0690f261d45c2ec3c84951b1850f175f57c7ec3c4966ab0db0f0d8b2fca643c2255cf1750f03abeb43843bfb041d1e30ef9de0446a43bd3b37508b0eeff930445c3bac19f30710ee618e2c4d43b84d7031730edc64eec3643b5df9b70950ed28daacabc3b36d8ef07d0ec8db4fc51c3b100eb925f0ebf13c3c39c3ae908c53cb0eb562b7ce6c3ac1f3451010eabac19c8343a9b40814fd0ea1ea804a543a74480b0cb0e983f2ec2a43a4da1690d10e8e9a45426c3a26f7c30250e84e1c6c35c3a007d7d0470e7b4d44468439da06051130e6cfb23419439a0957d07d0e636088441c397a2cab1670e59bc01c2a43940895324f0e4b5abe46cc391a47750590e41dc79468c38f3f18507f0e383862c3a438cddacb0f90e2ea1b2424c38a7c8972930e251ab3c83c388159273590e1ba4afc83c385b55c90590e1210e241943835718b11f0e0884274cb4380f05216c50dfef7f7c2f437e9214915b0df59602c35437c338670ff0dec1ba6c49c379d54ab1950de29886456c3777a1e92e10dd9302c4bbc3751ddb32250dcfb7d44214371969b113b0dc1ac93410c36e109f505b0db393d4c0e436bba50342b0daa38534404369657190cb0da0e32040a4367114071c70d97a7cf483c3639775913b0d89b49dc18436145a931750d807337c8c435ef209d2930d771d99c32435c9e8370b30d6dc91d417c35a4ce6703f0d6486235154357fe2010d10d5b64a7c204355a9d7f0390d5213f644b43535f9bb1970d48e361c6d4351118eb09f0d3fb44eca8c34eccb230f70d368f4640dc34c853ed1510d2d85bf461434a3eeb32150d2459e74f6c347f0d4f22d0d1b40a44464345ac4832450d1227f6c09434364f030950d08f7f3c53c3411c98f23b0cfff5aa489c33ed7f071250cf6e844501c33c98a791ef0cedd483c69c33a540631430ce4c0334cbc338116510ef0cdbbd9f49cc335cfcb30230cd2ac9246ac333897dd0790cc999b0c83c3314df310e10cc0a0fcc07c32dec0570d10cb327a5d42432ba59934370caa07f64b24329688dd1370ca12f9fc2cc3272e80b0270c9841fe414c324f3d2b0b50c8f4d16d004322b77870590c866b4849cc32080f0f2870c7d8735436c31e4144326f0c7494b8e0f431c035e51a30c6ba82f4614319cd2850db0c62c206c1c431796daf1bb0c59e5bd5b3c3155d60129b0c4c9fc6438c3120fe8109b0c43e0f4c21c30fe11f308f0c3b2355c31430db03cb05d0c325f18c3bc30b7e55d1470c2988d0c6e4309460275070c20bccfc24c30601eaf1850c13b2014364303d0dbd1fb0c0ada3f45243008a6b93cb0bfdc687409c2fe5d7110710bf51197c3a42fc2c7d116d0bec5620c4dc2fa006bf0350be3b668c0342f7d9eef08f0bdb196d41042f5a9c590ef0bd2626cc5d42f3858d51d10bc9dc4e42942f1646030c30bc1407441642ef37fed3230bb896b846d42ed133053910baffcb842a42eaedda711b0ba78590c2f42e8d18ed1310b9ef77ec1642e6ad1fd0470b96710b434c2e48ab852410b8ddc4c417c2e2643071350b854a3d444c2e03f9bd2a10b7cc4b2c3cc2de1eaa318b0b744a0d4bb42dc06e512450b6be43ac0dc2d9e9c030810b6372dc47042d7ca91503b0b5b024dc8942d5b6e0d1fd0b52a7cec0a42d39e18b3dd0b4a43adc3fc2d18143b0910b41ca93c3442cf6911d04d0b3969abc2642cd4f7471070b3118acc49c2cb3f1d50710b28ce74459c2c925d5122d0b20650ac1342c70d2a717f0b18028ac6042c4f63832150b0fa5c2c1b42c2e485f0230b07731cc1ac2c0d61451c50aff3891c2d42bec5e8b0650af6fae7c0ec2bcb511d0b10aeeae9ec47c2ba9fefd1970ae659f846142b88ea4b1510ade193cc56c2b67db1d0770ad5e37845242b46e5e31210ac572c8c02c2b057ecb0d10abd43b7c0bc2ae4655f0db0ab5040ac23c2ac3ef3519f0aacf55ec8242aa387b511b0aa4d7cb44f42a82e74b08f0a9c9cd7430c2a6215fb0b30a94844bc2bc2a4196ab0c90a8c4f29477c2a20d30119d0a84303f44142a0084df0e90a7c205341e429e016c304f0a740a39455c29c02d0915b0a6c1299c16429a008812ad0a63f1c2422c297fc79d0150a5bed704884295fdabb05f0a53f575cb6c293f7a0116d0a4bdd3a4b7c291f89350470a43ed84c2b428ffa5811310a3bf34c4cb428dfc3b30d50a33fad3453c28bff57d14f0a2c0689c74c28a02ced14f0a24193148bc2880788f30b0a1c38274464286101f108f0a1447c54654284125150ab0a0c4c35cad42821528f0fb0a047196c50c280218a31db09fc9937452427e28aa903b09f4b1db462c27c2ab1d05709ecc0d4c1d427a349ad05f09e4ec89d33c2784272f14709dd25d0c72c2764b7e707b09d53cb2c7dc274562e906109cd660943942725da2303b09c5931ac3942706890f14509bdb9d5c25426e711d32c309b5e3cac40c26c802351a709ae30a0c3d426a96e5103b09a6823e46d4268a8d650d7099ebde3428c266bc39d1cd0996ff9bc53c264cac0f0d1098f5774c234262e2adf4130983ebb8cf4c260056f706f097c440dc79425e1e94318b09749d244be425c319b306b096cfcbcc41c25a4d92d00b096562d0c6dc2586337d0af095dbbe2c0a42567d9070d109562561c1a4254975bf129094e9568c3ac252b46fb3ab09471b5b40cc250d281f40f093f8a47c58424ef17e11310938040449b424d1088d01f09306b2dc64424b2f1cf07d0928fcd4426c2494b29f02b0921725fc1dc2476e2330590919f127cd14245907310e309128e69c1ac243afaf92ed090b0f23c5dc241d622d05909039bd4c44c23ff9f3b11908fc2a75c40c23e1af530a708f4b33b437423c415431d508ed531cc1dc23a6730308108e5f0c647f42388c70909508de85f8c9ac236b051103d08d71d1dc25c234d58db1cd08cfac77c09c233041e718308c868d8421c2312e3ab04108c106dfc68422f58cf50ef08b9c800484c22d8aa3d07b08b28bd2c08422bba44510708ab2bf043ec229e31f305308a3eec243ec228162b9323089cb09e417c22645ed7021089579dc4194224757f51ed088e4505c1e4222ac3b510908871aba4164220e3dd90e5087fff98c04421f1c5110490878ce09468c21d49f1d0b908719a77407c21b821a904d086a796942fc219b7b2d10708634b62c58c217ee495313085c1594c32c216232e70e70851800544f4213794174e5084a5052cee4211b0a2114b08433599c0d420fe88c3043083c1ec5406c20e2221509708350522414c20c61a3d06d082df764420c20a99f7f05f0826e703467c208d65e5149081fdf3245b4207166690710818d18440742055712906b0811dab4540420394fa9023080ac697c04c201d6fd92210803dbabc6742001d02126107fce51f465c1fe5bce102d07f5fb97438c1fc9e6fb1a907ef0128c5541fae39690a507e82159c1441f92a4fb0ef07ddad6cc7b41f69461b0d507d6d80ec5841f4d633703d07cffddbc10c1f323d791cb07c92001c1b41f16bdbd4af07c24bdb40f41efb5fa359707bb6932c3d41edfdcb905b07b48b62479c1ec4634f16107adba31c1c41ea9755b05907a6ef85c50c1e8e291d04d07a02c42415c1e7326790830799689c40941e58253321d0792a814c2641e3cb20f02f078bd4aa42dc1e21d51f07d078511ab4b441e06df7f187077e616fc2241dec4d0b2690777a52bc0a41dd17d351d30770fefc410c1db6b1c118b076a420bc58c1d9bc6010df076394d741f41d811bd509f075ced40c2e41d667d2d2c107564bed43ac1d4bddc11ab074fa42a41f41d3159b30810749142341fc1d17038b10b07427ab1409c1cef8ce328907388fc3c1ec1cd51bff0190731fff0c1941cbaea1506f072b7214c54c1ca0b4e90e10724da0344fc1c866f2914d071e58d7c59c1c6c0c690bf0717bc29c1941c51ab45183071132e540d41c37a2ef219070aa7ffcae41c1dcb2713f070427fcd04c1c03bdcf26b06fda1fec2941be9ab2345d06f72725c7c41bcfe8bb05306f0d08642841bb64dc331506ea592e4d9c1b9c9a1310306e3fa7340f41b82c5c514906dd800844641b694cc103b06d71a1e44bc1b4fde5160506d0ca47c5241b36525104506ca7ab141341b1d140f02f06c4110441a41b037f8135106bdc150412c1aea346d1e906b76a00c5cc1ad109ed34706b1105442ec1ab79afb0bd06aabf7447141a9e3c9f1f306a46fa445b41a8524fd1b9069e201a46941a6c06270730697d94142bc1a531d9b09306919dd642041a39eefd121068b57fac0741a21228b1fd06853057c3241a08187b07d067ef34f42fc19ef45fd0990678b277457419d666f30f506728b54420c19bdb907123066c54a9c56419a514fd1b706663b5f43dc198c65570ab066002a0430c1973d77b1f90659eef8c734195b6a7f0af0653c7a6444c19430f7714f064dbe17c5e4192ac2e937706479d37c084191223313230641768cc4c418f9c61f0a7063b5e3d494418e1293903b06353a95c31c18c8c0e7093062f25bec52418b00a2b125062912ef46dc189833c302906230f30c01c18804d732b3061d171b420c18686ac10bd06171d8c474c1850797910706112006ca0c18389ee50f7060b2772c53c1820ce33357060534f7caac1808b70925105ff3833450c17f12df51cf05f950f0443c17d95f7516105f360b1c1cc17c1daf310305ed85c7454c17aa26af1e905e789e342b4179259591c105e19e834434177abdd905705dbca09453c1763705321505d5ec0f45b4174bec430a305cd1874c4cc17289fb33ad05c73d1fc86417119bdf1f505c181b142a416fa57632f505bbb588c5cc16e32c353bd05b5ef55410c16cc222704305b0178548cc16b4bf9b00f05aa543fc134169dc2791b705a48b9cc2f41686bb8d123059ebdbdc624166fc9e105705990a1b41341658b3a51c10593598dc49c16420cc106b058dadad42ec162b67dd047058801b441a41614b56308705824ee7418415fdfd09083057cb16ec20415e776ed0e305770a32c2e415d0e4af26105716a4f46ec15ba1081063056bab48c34415a3531d05305660a43431c158cf9b11ab05607c02c1dc1576c0f3095055ae35ac1bc15607f0f05f055546cb4b4c1549f837039054fbb90c2dc1533a24f205054a2053c184151d65a321b05449e21444c150738e3077053f1d2ac28c14f10cfb05b05398a11423414db2519233053404a0c59c14c54ab5081052e8e42c46414af06af04705290c7247cc14997dfd04d0523a1a1c3a41483a1eb071051e1fd1c1cc146da4f91fd0518b00fc1e41457d02919305132f3e420c14421adb1b3050dd900c704142cc70522505087449c30c1416e4f7037050306aa41641401509910d04fd9707465413eb7bb328704f83775c61413d66fe929504f2eff5479413c1242102904ed90f94d3c13ab8d730a104e840ae417413961fb312b04e2e53ec20c1380a2af01b04dd8b7bc114136b89ef02d04d843a640c4135677d501104d30d2741dc1341996502b04cdcea84704132c9c9d47304c8845fca241317f74940504c35e4dc2fc1303059105504be1c4ac13412edc62304304b8c8d3c2e412d8bc3b02d04b39919c04412c3f47f16d04ae6c11455412af97b914704a94c91c25c129ad5012f304a41ab34044128629ab24f049efb8e486c1271aa974610499deb043a4125d2f950290494befec11c1248caaf10d048fa67e45ac123449d70e9048a7db3cb041220000b0a70482e2194a0c120160070c7047dc175492411ece06d0b90478b16fc49411d8b6070ed0473b3d8c33c11c47d231c3046e9aea42ac11b052891c704698fa641f4119c3665135046482ab4394118815b94a3045f87d7c11c1173fc9b23f045a8ade48f4116078a1047045598c9c1a4114c59b31f70450932bc0d411387d59203044bac86c6241124ac4f1fd0446bcc844b411111c630950441d74041d410fda55f01d043cf417c1cc10e9d28f14d0437fbe94d4c10d5ec29085043305a1c66c10c2630703b042e2dc7412410af17a33eb042953d7426c109b904d01104247233c1c410880f9b293041f95b2c44c1074b3cf041041ac3f5c1f4106136770ad0415f1b9c0b4104dfed714f041111a042ac103abf45053040c4b0ac4cc1027a31517f0407856ec4e4101495032810402c086c0e4100171810c503fdeeef42f40fee666303703f93875c89c0fdb56a12bf03f47993c4ac0fc86a6508103efb939c9440fb57c3f0bd03eb112a44240fa2d76f07b03e66049476c0f904af921303e1bea14a4c0f7d82e328b03dd0014c2b40f6ac26d47303d85d7cc1c40f583b5f17f03d3b51ac3ac0f4586db0c903cf073e42040f32b93f07703ca5e5646c40f2071e514d03c5d29bc7ec0f0e05630f503c13e51423c0efbb29f02b03bca157415c0ee95c9d0f103b815d846840ed755050cf03b38c5f42a40ec52fbf0ff03aeffa244f40eb2d2652e303aa6d19441c0ea076072e703a5de45428c0e8e5f3f48d03a15b47d16c0e7c4e2f2ef039cd741417c0e6a636130d03985142c0840e58608b0150393e3af43d40e468eff171038f66ca44d40e3488c9151038ae2e448240e2298390a9038677a243a40e10daa50710381fa6f49cc0dfef8ad01b037d825743e40ded353d05b037919fb404c0ddb9aed0a50374b5dcc32c0dca4de710903705fdc40ec0db8c58703f036c054ac1bc0da75ec30830367af9bc2240d95ec4710d03635104cc540d8460030df035eea6641c40d7302210bf035a9b65429c0d61efb10cb035652f4c0bc0d50ccd9065035214f1cb940d3fa2ab0d7034dcc4dc77c0d2e9f4b09703497f4ec20c0d1d774713503454000c09c0d0c44190ad0340f874c1940cfb64a3011033cb425c1240cea595718303387ddd424c0cd98e532090334497a42240cc8c07703503300e56c4a40cb811fd035032be26e46dc0ca721bd0690327af0241fc0c9659f30f303238000c0d40c85d50f16d031f6681cb540c75448117b031b4eddc1d40c64d4f702903172493c2cc0c54773f013031307e045e40c43e1871cb030ee43ec1a40c335e81045030ac54840ac0c22e9f51fd0306b126c2840c1281371a5030293b946540c02571121d02fe9130c2440bf2031f22102fa860bc1c40be20cb304102f68108c69c0bd1dc1701b02f26ea6c3140bc1b5db09502ee6c5745e40bb1be4909b02ea661f404c0ba1c60d03b02e67440c7640b91c99736902e26895c1c40b81af2b1b702de783cc73c0b7222d108102da8d27c1940b62545b08702d6979fc59c0b5290a90f102d2a791c4bc0b42cd3d0c502cebe90c2240b333a9508902cadac0c9ec0b23c8f116702c701fb430c0b14293d03f02c32183c1e40b04a6df0f102bf4351cd7c0af543f104102bb64c1c2ac0ae5c34d0a102b77802c4540ad63c9f03b02b3a65f44d40ac6f27f08d02afcf21454c0ab7b82922702ac0859c1e40aa85a971a702a8290fc13c0a9928810ad02a46029431c0a89cf7d07702a08c5c423c0a7aa77d08f029cceb1c3340a6ba8a7053029903a0457c0a5ca74113b0295426cc6240a4da44711702918917c8ac0a3eb07717b028ddb444b7c0a30197707b028a2936ca340a214c5307d02867374c0cc0a126ce71bb0282bffcc20c0a039723063027f0aad43bc09f4e4511cb027b6731c7f409e656c703b0277bfcf427c09d7bdb318b02741d14c3e409c93f31185027083a043ec09baca1b047026ce846c35409ac5ac90c702694bbf40a4099dec5f1990265aa3141d4098f5bcd0510262142d4d1c0981111b331025e8021cbd40972d7ff06f025af1f649140964954902902575d8c47f4095644691310253ce22433c0948494508b02504f8dc20c093a47a117b024cd28b4234092c49cd155024951cdc24c091e54490450245d57947dc091068c705302426233424c0902b5a9255023ef689405c08f4e665053023b7993c7a408e6f3c305f0237fde942bc08d92105129023493e5c59c08cb63491d902312619423c08bddd3705f022db8efcd1408b0249905d022a5e43c5b408a2a8b906b0226ffa0c19c089514e30dd02239cdfc56c088794892a102203a054454087a2b33035021cdc90c52c086cb92b04502198488c0cc085f6087101021629dc41040851ff9f18f0212ded94ffc0844e2a7165020f9704c45c0837caf90c7020c43074924082a7e4d08f0208f4b9ca64081d4f8d09b0205b19641540810354519102026f0546dc08033c5112901ff3a7c42c407f6512704501fbf3a9c23c07e96dbd1fb01f8ba21467407dc53610b701f57786c95c07cf77f10b301f24b01c0dc07c2acaf04f01ef1145c80c07b5fb070e901ebdd07c0d407a923992ad01e8b376c254079c90f901501e5939145e4078ff6f55d301e2699d46f40783589106d01df45a8c1240776ba1b1db01dc1fd7cb9c076a43ad1bb01d90084c1fc075deacd0a701d5f729c4740751a98314f01d2db1d47dc07454f8913501cfcd0150540739132715301ccbb4dc474072cde8520701c9b960428c0720c0cb06301c6b26a413c0714920915b01c39e26c0cc070871d110d01c09d27c94406fc8daf00d01bd9c515a3406f0541f04d01ba9513440c06e456e702301b79783c07406d884e322f01b4a392445c06cca60302d01b1aa49c08c06c0cd6d36501aeb40c480406b4fd8105101abc021c60c06a92a930ad01a8cae248f4069d2b4d19101a5d480c914069178ff10701a2f31a47240686003f02d01a01856c224067a922713d019d2de342cc066f0755263019a48dbc31406637d510b10197712f40ec065803570ef019497e446a4064cb1272330191bf7a411c06410c5d2b1018ee151c5240635e033053018c10b041a4062a83b308f01893cc4cbe4061f7cc301101867c0b41b4061484c93370183b864c1ec06095a0d1550180ed50c40405fe3b37081017e285fc1d405f301e5141017b5eddc1f405e809e303b0178a485414405dd1b7b12d0175e62542fc05d20bb7089017327aa402405c72b4b12501706bfe423c05bc5e4d031016db3d3ca1c05b163ff057016b01f6c1ac05a6b76d03b0168517f40c4059be74317f0165aa6b4884059150f31b90162f9a3c91c0586ad290a30160561f4854057c2633031015db1a0c22405719d3b1ef015b138144340567117508901587d9cc164055ccee50f10155e748c0d4055259c50a70153491442fc0547f23b1fd0150b39444c4053dabdd1a1014e20b8cd140533686f1b5014b92cdc3fc05291a8b065014902fac13c051ed7f705f01467c0347340514e53510d0143f9a8cc54050ad6811a70141701d413c0500e85f13b013efbf4420c04f6faf907f013c82ccc80c04ed0da70af013a07ecc5ec04e31727099013786dbc09404d918511c301350fee4b8c04cf64b171101329ddbc57404c5bba92b701303465c32404bbe1bf15b012dbf02c1f404b23255047012b5717423c04a8808b3030128f2a8c034049ee7d110101268435c24c049538e308101241ef0c33c048bc1d905f0121c179408c0482658d029011f74c4c31404791de5087011d197d407c046fb58d175011abc1742e404663d87389011865c144cc045ceb6702101160d21461404537a812ab0113b8284384044a4009061011167a6c1fc04411cbb17b010f289fc27c04380c37141010ce136c42c042ee951161010a8e874b9c0425bac904d0108524d434c041cd1010e50106120c411c0413f43103d0103e0a1c4cc040b16f103501019e44414c0402129509f00ff61aa420c03f926930b100fd3423c2ec03f06fef1a100fb0ad6c61403e7ae3116100f8d4fc408c03defba702f00f6a83a410c03d653d109b00f483ecc1f403cdbd9f00b00f253d8c19403c50ea512500f03179c13403bca53912500ee1476c56c03b4160901700ebffa5ca9403abb8d302900e9d709c1b403a3368506d00e7cb62417c039b0f1708300e5b78743fc0392b3e102b00e3a3ac44ac038a5c9901b00e184acc1bc0381f24d0df00df6e8fc2a40379847304300dd539042e403714e3b02f00db528d404403693f8f06700d951eec19403613c6107300d758e841dc03591e5906500d549a4440c0351224f08900d34e2444340349221b04100d14d13c17c0341391b0b900cf523dc27c03395b1b03500cd5b8fc08c03318cb504500cb721dc6e40329e08116500c9823b41f403223c5520900c790f6c1c4031a773103b00c5aac046ac0312cdaf01f00c3c34640fc030b490700900c1dbf9c36403039b5d0bd00bff4a6c32402fbff6f08f00be14ebc7b402f496c502900bc367a40a402ed209714f00ba5834c86c02e59d0f04700b87b3943b402de3b6f09500b6a15c420c02d6ba590a700b4c5aac12c02cf668922700b2f5b0c55c02c841a706f00b13376c04402c127eb1c700af6285c34c02ba048916100ad9a4246a402b2d27900b00abcb9b441402abb60902d00aa0dc7c67402a4bd0905900a84aca4074029db23120500a68ed7437c0296d2e706d00a4d086c09c028fd13709900a3137ac97c0288e6870dd00a1621cc1f402822e49119009fa96642d4027b42c9041009df95ac80402748b652a7009c47a146e4026dca510d1009a99d741440267195701d0098f458432c02606545259009745cac05c0259c63f0670095a131c18c0253459915d0093fdb140ec024cc7ed09b00925e4545240246326f0b90090bbc644d4023fa8a1019008f1d5ec03c02392fc313f008d841dc12c02330149157008bf349c80c022c99cf183008a604e427402264a7d1790088c70741d4022001e907700873823c2040219b87b03b0085acd742f40213aa530b5008425e447bc020d8a490db00829d1dc30402076395215008113f04144020147e9045007f9362456c01fb43cf045007e0e20c11401f547dd12d007c96b7404c01ef705b125007b2542c18c01e9a7e91a30079a4be46bc01e3977305900782d83c39c01ddceb30270076bd44479c01d811ef0bb00754d1a452401d254031490073e036468c01cc9ac303b00727792c2c401c7208109f0071133f41ac01c17ac3229006fac094f1c01bbf21f00d006e4c0742ac01b65ce30f1006ceb88c37c01b0f1cd0f9006b84ddce6c01ab6ba929d006a2c7b40d401a5ef6104f0068cc29405c01a080df0e7006777124264019b1c6300500661fa141240195e0d50390064d1b2c56c0190a29318700637d1a4044018b66ef4d1006231b2c33c01863f8503d0060e6d2c4dc0180fc7303f005f98f3c47c017bc741105005e50c341140176b8d3233005d08c6c31c017199e305b005bc3eec7f4016caa1d05d005a8ba440cc0167b417251005950ea46140162c3411b1005816e7daf4015defaf0410056e036428c01592cf90610055add1c3f40154459109b005474ef428c014f77eb02d00534586c054014ac5d722500521a844bbc014613c51370050eb8741a401415d9d0e3004fc094c2cc013cbcdf1af004e9a5d4314013818af011004d727940a4013389df04f004c5007420c012f0d91093004b38bcc0fc012a9f750d1004a1a8bc1c4012617f50f90048f68447440121b72d0650047da564194011d39890930046c5ba47ac0118fd270530045b591c2740114c2632930044a80d44940110857f03b00439719462c010c4c390790042892c424c01081c6f109004185a642440104020114500407f5c443c00fff551035003f7a2cc1ec00fbe05707b003e74d1481c00f7ba3f095003d6e1b45ec00f3b2f111f003c6cdb41ac00efc3e3021003b769c4cbc00ebeea51ad003a7e7ec0ec00e8063102b00397e83c63400e41aed2ff00388be8c03c00e03a4f08f00379224417c00dc67ef1050036a10bc1bc00d8b30b04d0035b57dc0ec00d4f5911290034c8c1c19400d146d90d70033ddf8421c00cda7b51030032f383461400ca150d0cb0032133f459c00c67c0911100312b11c2cc00c2e7810fb003049b2c15400bf784b023002f6d90431400bbfced065002e9050424c00b894ef1e5002db90e468c00b539a5053002ce139c0a400b1d6c90bd002c0fa0456c00ae989b183002b3cb6419c00ab3185229002a6512c13400a7f7b30c5002999c8c3ec00a4bd0b03f0028cbc3407400a1a56b0330028026c4134009e76fd04900273a43c074009b5fd91e500267628c244009852890bd0025b187c19c009540ef07f0024ee5444fc009233a50bf00242c2341dc008f2baf1cd00236ac4c9d4008c368f01b0022b1ec44ac00894f9d0330021f955c41400866fe30b900214393c9840083a6790590020908f40ec0080e9931e3001fdf83c58c007e1a270b9001f2da44314007b525d185001e7bf045840078982f07b001dce90c32c0075e8810b3001d27b9456400734fe3187001c8053c4840070aa0513b001bd91bc44c006e25bf2bb001b3886c5c4006b961d07d001a971b40c40069281f1530019fcb040740066aaf503500195c0f433400643a030f10018bd7940c40061cb11177001825534164005f7e7b02f00179118428c005d1edd0290016fea0c164005ad32b04d00166ce1432c00587ccf0c10015d5aac2e400564a1f11100154a8cc0ec00540f170b30014bce044dc0051e51b1bd00142e5e4484004fb4f70530013a6b3411c004d8bcb06f0013208a44e4004b7a5720700129eb547240049728b0d100121a74432c00476bcd0ad00119d0ac13400457ac508500112262caec004393090290010a50dc41c0041a9cd0a700102df2420c003fbdc7037000fb11f417c003dd3830a5000f39e442fc003bfdf703d000ec6d74574003a2dd3095000e554c42540038777f1eb000de46c40940036b2d9017000d755ac1ec0034f885097000d08f5c0dc003358430c1000ca0fc40ac0031a9330d1000c33c5c1f400300d430b3000bcfaf42f4002e77850cf000b6cf5c2cc002ce7bd0df000b0803476c002b609d0bb000aa90840e40029e30f08f000a49b3491c0028661910f0009eb8a414c0026f9e10630009926d41dc002590b10cb00093a564134002436cb0cf0008e348c0cc0022e01303500088c4a41cc002186f90dd00083774c14c002037470c50007e346c16c001ef2f9059000796ec432c001dbced037000746dbc1dc001c83170350006fac3c084001b5c710590006b1514144001a30cb0c90006681dc0cc0019141302b0006212241940017fe430830005dd7442440016eacd053000598d5c2840015dea303f0005565642bc0014da8507d0005155ac2fc0013de0d03d0004d7e243140012e43700500049bb4414c0011fbbd0ab00046312c764001115f905f00042950c41c00102fa10230003f115c064000f5b1f0470003bc3d4284000e8483011000386bcc514000dbaf7017000355e1417c000cf1c109b00032440428c000c2d230ef0002f485c0bc000b749d1190002c6284204000ac2eb0f500029c45c56c000a1abb0410002719b414c0009721305900024925c0cc0008d6bb1bb000221d040ec0008392f0950001fa4bc15c0007a5ed0470001d782c4dc000719b90590001b4bd41ac000692c510f0001936640dc00060e570c5000174c44204000595cf05f000156bcc21400051c7d03b00013a14c3a40004af4b01700011e3ac26c000441c506b000103ea45b40003ddef0650000ec4f40ac000380ab0390000d545437c0003248f0b30000bed241e40002d2c304f0000aa66c184000284db077000097fac24c000239ef0a50000859b44740001f6ab06b00007567c07c0001b5e105f0000658dc0a400017b0f02b00005816c11c000146a103500004b3dc0a4000113dd06100003f5540740000e819019000034fac10c0000bff300b00002b9340e400009c9d0af000022f6409400007e0505500001ba4c134000060cd01d00001537c2040000496306f00000fc3403c0000357d01100000ba14134000025bd02f000007d2c01c000018d104d000004d3c07c00000f4700b000002d440440000080f00d0000016640a40000036d0250000007f408c000000f101900000014c0340000001100100000000c00400000001
private def counts : ℕ := 0x7bf6a483dfb5201d32f300e9979706ad67c8356b3e0168feb80b47f5c059987b02ccc3d815b45c00ada2e003f6d3f01fb69ec0f32bc007995e0037e97781bf4bbc0dc1efe06e0f7e036d2fd81b697e80d4558e06a2ac7032a36501951b240c98c52064c6270325bec0192df540c15be2060adf002f85e8817c2f440bc78c205e3c6102d6f8d816b7c6c0b335fa0599afd02cac51016562880b1c132058e09902b8111015c08880ad8120056c09002b59ba815acdd40ab3ffa0559ffc02a6113015308980a902a20548151029e604814f30240a630ae0531857028df148146f89c0a0694605034a2027e80f013f407809ea3d404f51e90275e0d013af06009d461e04ea30d0274b4b813a5a5c09d13ee04e89f7026a37c81351be009a757004d3ab802697360134b9ac098d47e04c6a3c0261060013083000977d8c04bbec6025bac0012dd600096288604b14430257dc8012bee38095ae4204ad7210255347812a9a380951c5004a8e280254100012a0800094eb8e04a75c6024ec74812763a409201fc04900fe0243ea30121f5180903b5a0481dac02402d48120169c08fc37e047e1bd0235d86811aec3008d302c04698160234061011a030408cd26404669320232ea78119753408c8b300464598022e294011714a008b44d2045a2670224b2301125914087487a043a43d02187c9810c3e4c085f0f2042f8780215426010aa130084ddc40426ee20212c340109619c0843f0c0421f850210a17010850b8083fb46041fda2020edf301076f9808347e0041a3ef020b5b98105adcc0827ce80413e740207209010390480819baa040cdd40203fe78101ff3c080bc220405e0f0200dba81006dd007f84bc03fc25e01fb4e580fda72807e64a003f325001f82c780fc163407dded403eef6a01f675100fb3a8807d44ee03ea27701f305c00f982dc07c11b803e08dc01ee37a00f71bcc07b629203db14901ecdad80f66d6c07a5d6a03d2eb501e7c2000f3e100079aeea03cd77401e60fd00f307e807902c203c816101e2ace00f15670078804e03c402501e1a9b80f0d4d0077ff2603bff9301defb980ef7dc8077a96003bd4af01dca4100ee5208077133e03b899f01daa1380ed509807652f603b297b01d84ab80ec2558075fd1c03afe8e01d64c980eb264c074d3bc03a69de01d2fae00e97d6c074161a03a0b0d01d004000e80200073d6a8039eb5201ceb2200e759100735882039ac3f01cc64800e6323c072ef5803977ab01ca6ac00e5356007285b003942d801c5d9080e2ec84071614e038b0a701c2f0900e17844070a716038538a01c1f8f00e0fc7406fee96037f74b01bf69b80dfb4dc06f0d0c037868601ba46a00dd234c06e6864037343201b94fa80dca7d006e2b6a03715b501b765e80dbb2f406d0ce6036867301b3e2f00d9f17806cd062036683101b2f0b00d9785806c57020362b7f01aecf100d7678406b9fea035cff201ae2d500d716a806b76fa035bb7d01ab57e80d5abf406ac20e035610701a884b00d44258069f8d0034fc6801a6a5580d352ac0698100034c07f01a474980d23a44068ba520345d2801a299380d14c9c0684298034214b01a0bb700d05db4068076003403af019f2fc00cf97e0067b7ee033dbf5019da1600ced0b0067402a033a014019cb2100ce590006704c80338262019b74980cdba4c066c95e03364af019ad5800cd6ac006665e203332f101994a300cca518066043c033021e01968a500cb452806540b4032a0590194b4b80ca5a5c064f278032793b01932b780c995bc064a36403251b1019109b80c884dc0641b5c0320dae019022780c81138063f516031fa8b018ea0400c7501c0636e80031b73e018d6ba80c6b5cc062e70e0317387018a66700c533340624c5e031262d018898200c44c10061ec50030f62801867e580c33f2c060e1cc03070e60182ed800c176b80606f8203037c0018172000c0b9000604a0603025030180db200c06d90060238003011bf017fa9b80bfd4dc05fb18002fd8bf017e30a00bf185005f65ea02fb2f5017d00b80be805c05f1a1802f8d0b017bd4480bdea2405ecef802f677c017a59200bd2c8c05e838202f41c101792de00bc96f005ddae402eed71017513080ba898005d1f8a02e8fc5017434a80ba1a5405cc25202e6129017197000b8cb8005c403802e201b01706b400b8359c05be3cc02df1e6016f45680b7a2b405bab5a02dd5ad016e19d00b70ce805b4e9602da74b016c5ef00b62f7805af36602d79b2016b39380b59c9c05a721e02d390f01697f000b4bf7c05a4d9602d26ca0168ec580b4762c05a03dc02d01ec01660f880b307bc0595f8802cafc30163cc300b1e618058e0fc02c707d0162f1f80b178fc058747402c3a38016189b80b0c4d80583db202c1ed90160ae700b057380579b5202bcda9015e25300af1290057531802ba98c015cba200ae5d0c0571c2402b8e11015be1a00adf0cc056d43202b6a19015b09400ad84a00569e8202b4f41015a32880ad1944056212a02b109501583df80ac1efc055fd6402afeb20157adb00abd6d8055a46a02ad2350155bdb00aaded80554b9a02aa5cd0154e6680aa733405527c002a93e001540fe80aa07f4054f2b802a795b015385a80a9c2d4054cfe202a67f10152b2c80a959640549b0c02a4d86015225b00a912d805477b202a3bd8015198080a8cc04054439802a21cc0150c9300a86490053fc52029fe29014ed7700a76bb4053a36c029d1b6014dbaa00a6dd5005328e00299470014c5e600a62f30052f4a20297a4f014b8d280a5c690052d1e802968f4014abde00a55ef00529e3e0294f1e014a30800a5184005268b6029345b014916800a48b3c05222c20291161014843480a421a4051cbc0028e5e00146e9400a374a0051a916028d48b014619180a30c8c05174d6028ba6b01458eb00a2c750051522e028a915014504d80a2826c0511dec0288ef6014434100a21a08050fc2c0287e150143ac080a1d604050c85a028642c0142dc200a16e1005095160284a8a0141cd400a0e69c0505138028289b014100280a0800c0502ee60281773014030700a0183804ffab8027fd5c013e4fb809f27d804f726e027b937013d84b009ec25804f504c027a826013cb94009e5ca004f1dd20278ee8013c34a009e1a5004efc520277e29013bad0009dd67c04e95ca0274ae5013a13e809d09f404e744e0273a2701398bd809cc5ec04e51dc02728ee0139044009c821c04e2fe002717f001387a8009c3d4004dfd66026feb30136645809b322804d883c026c41d0135df4809aefa404d4506026a2820134d1e009a68f004d12da026896d0134097009a04b404ce0b8026705c013341b0099a0d804cbf0a0265f830131b028098d81004c5b600262db0013129d009894e004c39a20261cd10130a400098520004c07e202603ef012f9b48097cda404bd654025eb2a012f16b80978b5c04ba48c025d246012e5110097288804b5150025a8a8012d0510096828804b30b8025985c012c8058096402404b0fc802587e4012bfbc8095fde404aeea00257750012b34c00959a6004abd160255e8b012ab34009559a004a8c0c02546060129ed08094f68404a6aee025357701296930094b49804a4a14025250a0128a4b00945258049f888024fc4101275db0093aed0049c71a024e38d012657580932bac04985ba024c2dd0125d7b0092ebd804955d4024aaea0124d4c00926a6004914420248a210124120009208fc048f4740247a3901230d08091868404892920244947012207b009103d804861b002430d701214418090a20c048209a024104d011ffff808ffff8047e008023f004011ebfb808f5fd40479f80023cfbf011e3cd808f1e5c0477f16023bf8a011dbd3008ede940475f3e023af9e011d3c5008e9e280472ebc023975e011c7b2008e3d900470f2a0238795011bfc9808dfe4c046ef100237788011b7c9808dbe4c0469ff20234ff9011a3fa808d1fd4046802c02340150118c1d808c60ec046204802310220118409808c204c046001a023000d011781f808bc0fc045d07e022e83e0117022808b8114045b0ec022d876011643a808b21d40457176022b8ba0115473008aa398045320002298fe01138fc8089c7e0044d4240226a120112d2a0089695004485de02242ef0111d720088eb9004466420223321011159a0088acd0044471c022238e01106050088302804408b6022045b010fe3f0087f1f8043e8e6021f472010f64a8087b254043c8f2021e478010ee4380877218043a974021d4ba010e663008733180437ae4021bd71010dad50086d6a80435be6021adf3010d31c008698dc0433cd40219e6a010c76400863b20042df700216fb8010a85e808542f4042921602149060109cd48084e6a4042643e021321e01095458084aa2804245c802122e40108dab80846d5c042272a0211395010860100843008042088e02104470107e290083f148041ea0e020f50701076ad0083b568041cb66020e5b20106f1b008378d00418e64020c7310105fb48082fda40416fac020b7d601058440082c2200414286020a141010416a80820b54040f6240207b1201039b60081cdb0040d7ba0206bdd0102e4700817234040a9aa02054d501026ad008135680408b5e02045af0101f0f8080f87c0406cc6020366201017610080bb080402fe802017f40100841008042080401226020091101000ca8080065403ff40001ffa0000ff95d007fcae803fc70001fe38000fea3c807f51dc03f7b1a01fbd8d00fdaf7007ed7b803f4ddc01fa6ed00fcfbc007e7ddc03f2fb401f97da00fc849007e424803f122401f891000fc0cd007e066803ef45e01f7a2d00fb957007dcab803ed66001f6b3000f9b84007cdc2003e5f4601f2fa200f9415007ca0a403e41ac01f20d600f8cad007c656803e23b001f11d700f8536007c29b003e062601f031300f72bc807b95e403dad8601ed6c200f67bf807b3df803d8fe801ec7f200f6051007b028403d72ae01eb95700f5904807ac82403d553a01eaa9d00f46ad807a356803d0c2801e861400f3f750079fba803cef1801e778a00f2cf28079679003ca4ee01e527600f258280792c1403c877e01e43bf00f1e1b0078f0d403c5b1801e2d8b00f132e0078996c03c3e0401e1f0200f0bc080785e0003c11d001e08e700f00c20078061003bf48401dfa4100ef5da0077aed003bc90a01de48500eee8e8077747403babd601dd5eb00ee3a280771d0c03b804a01dc02400edc728076e39003b636e01db1b700ed1a100768d0803b383c01d9c1d00eca58007652c003b1b1e01d8d8e00ebfba8075fdd003af04e01d782700eb8748075c39c03ad36201d69b000eadc200756e1003aa88801d544400ea6810075340403a8bb601d45db00e9f6e0074fb7003a6f0c01d378600e94828074a41403a437401d21b800e8d5400746a9c03a26de01d136f00e8637007431b8039fc0e01cfe0600e77d90073bec8039d14001ce8a000e70b6807385b4039991801ccc8b00e57fd8072bfec03943c201ca1e000e4d5c00726ae0039277e01c93be00e465000723280038eeea01c777500e38360071c1ac038d23201c691600e30fa007187d0038b5f001c5af800e267f007133f80387e7c01c3f3e00e1c230070e11803862cc01c316400e15290070a94803846b201c235900e0e32807071900381d6001c0eb000e03ad00701d6403800be01c005f00df92f006fc978037c8f801be47c00deec0806f7604037acf201bd67700de7c3006f3e18037913601bc89a00de0d8806f06c4037755401bbaa900dd9d1006ece84037591a01bac8b00dcf55806e7aa80372f0a01b978500dc4c3006e2618037055601b82ab00dbdd8806deec0036e99e01b74cf00db6ee806db774036ce1e01b670f00db012006d8090036b25201b592900da5a9006d2d4403688fc01b447d00d9eda006cf6c80366dca01b36e400d97f8806cbfbc03651a201b28d100d9104806c882003628c401b146200d86cb806c365c0360da001b06d000d800d806c006c035f1fc01af8fc00d7915006bc8a8035d64e01aeb2400d721e806b90f4035bad201add6800d6b59006b5ac00359fa201acfd100d6490806b2484035846a01ac23400d5db7006aedb8035693601ab49b00d56de806ab6f00354e0401aa70000d501e806a80f0035255e01a92af00d45fd006a2fe803509a001a84d000d3bb40069dd98034e17c01a70be00d350a8069a850034c66a01a633500d2e37006971b40349daa01a4ed400d240500692024034828401a414200d19e60068cf300343ec201a1f6100d08d280684690034161001a0b0800d022b00681154033fb1e019fd8f00cfb700067db7c033df96019efca00cf4a28067a514033c53a019e29c00cee0100677004033aa8e019d54700ce74d80673a6c0338ffa019c7fd00ce099806704cc033679e019b3ce00cd34400669a1c0333fd20199fe900ccca2806665140332528019929300cc5ff00662ff40330aa0019855000cbf670065fb38032e2ba019715d00cb55f0065aaf4032baa20195d5100cab5a00655ad00329326019499200ca17200650b8c0326bd401935ea00c944d8064a268032295201914a800c8724006439200320fae01907d700c80a500640528031f592018fac900c7a108063d080031dac8018ed6300c737280639b90031c074018e03a00c6cc58063662c031a5fa018d2fc00c662f006331740318b70018c5b800c5c4b0062e254031649c018b24e00c55e68062af340313058018982c00c48ee00624770031168e0188b4400c426480621324030fc0e0187e0600c3bba8061ddd4030e21c018710e00c321c006190e0030aedc018576d00c254d80612a680308848018442300c18730060c398030482e018241700c0ee8806077400302f1a018178a00c08888060444403015460180aa300c02260060112c02ffb9c017fdce00bfb9e805fdcf402fe1d0017f0e800bf554805faaa402fc8aa017e45500bebad005f5d6802fa206017d10300be548005f2a4002f884c017c42500bdedb005ef6d802f6e8a017b74400bd860005ec30002f5480017aa4000bcb85005e5c2402f2124017909200bc1f2805e0f9402eee52017772800bb852805dc29402ed4fe0176a7e00bb213805d909402ebbb40175dda00babd4005d5e9c02ea290017514800ba57c005d2be002e896a01744b500b9f30005cf98002e6fca01737e500b98d7805cc6bc02e57040172b8200b92a2805c951402e3e620171f3100b8c6d805c636c02e255a01712ad00b8625805c312402e0bfc01705fe00b7fd2005bfe8c02df29c016f94e00b7992805bcc9402dd9ce016ece700b735a805b9acc02dc0d4016e06a00b6d29805b694402da806016d40300b60ba805b05d002d768e016bb4600b5a7c005ad3dc02d5db0016aed800b5450005aa28002d44a4016a25200b4dfd005a6fe802d2be601695f300b47df805a3efc02d0654016832a00b3b8b0059dc5802ce16e01670b700b3236005991b002cbcd40165e6900b2c248059612402ca43c016521d00b260f0059307402c8c30016461800b1cdd0058e6e802c676a01633b500b16be0058b5f002c4eb2016275900b109e005884ec02c29a601614d300b075880583ac002c118001608c000b015380580a9c02becf8015f67c00af8370057c1b802bd484015ea4100af20e0057907002bbc44015de2100aebfe00575ff002ba3a8015d1d300ae5e500572f2802b8b70015c5b700adfda8056fed402b7332015b99900ad9cf8056ce7c02b5b42015ada100ad3d280569e9402b4336015a19b00acdc000566e0002b1eb60158f5a00ac4a40056252002b064c015832600abeab8055f55802aee7e015773f00ab8a70055c52c02abe4a0155f2300aac9c805564e402a8eee015477700aa0bb805505d802a76d00153b6600a9aa40054d51802a5e620152f3100a94a30054a51802a46c8015236400a8ec80054763c02a2f6601517b200a85cb00542e5802a0b3e015059f00a7ff20053ff90029e7e4014f3f200a77138053b89c029d0b0014e85800a713300538990029b8a2014dc5100a6b4100535a04029a19e014d0cf00a657f00532bf80298a24014c51200a5f988052fcc0029728a014b94500a56a00052b5000294eee014a77700a50d100528684029374c0149ba600a4af3005257980292026014901300a45308052298402908fc014847e00a3f558051faac028e61a014730d00a36b10051b580028cea2014675100a30bd005185e8028b7080145b8300a27ec80513f6402893fe01449ff00a221d805110e40287cbc0143e5d00a1c3f0050e1f8028655401432aa00a166c8050b3640284e32014271900a10808050840402836660141b3200a0ab100505580028139e01409cf009ff1f004ff8f4027f0f6013f87a009f94b804fca58027da1e013ed0e009f3a0004f9cfc027c2ec013e176009eaf5804f57ac027a05a013d02d009e273004f13980277e24013bf12009dc9f004ee4f802766ee013b377009d6cc004eb6600274fb8013a7dc009d11b804e88d802738e80139c74009cb65804e5b2c02721da01390ec009c5b8804e2dc40270bac01385d6009bd3e004de9f0026e9cc01374e5009b787004dbc34026c736013639b009aedd804d76ec026b060013582f009a93c804d49e40268e100134707009a0b0004d058002677900133bc70099b15004cd8a802660e60133072009955d804caaec0264a0401325010098fa9804c7d4c026339401319ca0098a21804c51080261dcc0130ee60098498004c24c0026072801303930097f00004bf7fc025f0dc012f86d0097958004bcac0025da04012ed0100973c0804b9e04025c3c2012e1e00096e2d804b716c025ad88012d6c30096892004b44900258c20012c60f009603f004b01f802575d2012bae80095ab0004ad58002554aa012aa550095273004a93980253ed00129f680094cea804a675402528c601294630094762004a3b1002512a0012895000941e4804a0f24024fc760127e3b00939a08049cd04024db660126db300934268049a134024c58a01262c40092ed080497680024b03a012581b00929288049494002499b20124cd9009239700491cb4024838e01241c60091e2b0048f1580246dce01236e600918c90048c648024425401221290090ddd00486ee80242c500121628009084880484244024167e0120b3d00902e18048170c024005c012002e008f8018047c008023d514011ea8a008f28b8047945c023bf60011dfb0008ed1d804768e8023a96c011d4b6008e7a500473d240238972011c4b9008dfad8046fd6c02373f4011b9f9008da550046d2a00235eb4011af56008d4f68046a7b40234950011a4a7008cd0d00466860023295201194a9008c7ac80463d6402313f201189f8008c2538046129c022f38401179c2008b7878045bc3c022d35601169ab008b22500459128022bddc0115eee008acc18045660c022a80a0115405008a75500453aa8022928e0114947008a1f880450fc40227d220113e910089cad8044e56c0226836011341b00897518044ba8c02252bc011295e00892138044909c0223dca0111ee50088cdd804466ec022295a01114ad00887b300443d9802213ee01109f7008825d004412e8021fef6010ff7b0087d1d0043e8e8021e9f2010f4f900877ec8043bf64021d54c010eaa500872a880439544021c02c010e0150086d6200436b10021ab14010d58a0086826004341300219620010cb1000862de804316f402180d4010c06a0085d958042ecac0216c08010b60400858800042c4000215758010abac008532f00429978021425e010a12f0084e01004270040212d8801096c400848cd8042466802118c40108c61008439400421c9c021042001082100083e830041f414020e5ae01072d700836c30041b618020c61001063080082ede804176f0020b14e01058a700829d100414e880209c860104e41008249200412490020882001044100081f7c0040fbe002073ae01039d70081a610040d3040205f7e0102fbf008153f8040a9fc0204adc010256e0081034804081a402036860101b430080b118040588c0202210010110800805ed00402f680200d6601006b300800e58040072801ff96200ffcb1007fbd8803fdec401fe53c00ff29e007f6ba003fb5cc01fd0e000fe870007f1b4003f8d9801fbcce00fde67007ecb2803f659401fa8c400fd462007e7a0803f3d0401f948800fca44007e29d803f14ec01f809600fc04a007dd8d003eec6801f6c3000fb618007d889803ec44c01f584000fac20007d390003e9c7c01f43e600fa1f3007ce74003e73a001f2f9600f97cb007c967803e4b3c01f1b8e00f8dc7007c45b803e22dc01f075000f83a7007bf5d003dfae801ef34e00f79a5007ba5c803dd2e401edf9600f6fcb007b57d003dabe401ecbfa00f65fc007b086803d843401eb82800f5c14007ab9d003d5ce801ea47e00f523d007a69f003d34f801e90c600f4863007a1a3003d0d1801e7c9600f3e4b0079a38003cd1c001e5f0a00f2f840079542003caa1001e4b4e00f25a7007905d003c82e801e376400f1bb10078b65003c5b2401e23da00f11ec007867e003c33f001e0fc600f07e3007819a003c0cc801dfd0c00efe860077cc0803be60401de94600ef4a3007757d003babe801dcc2a00ee61500770a8003b854001db8ea00edc750076bc9803b5e4c01da5a600ed2d300766fb803b37dc01d91c200ec8e00076206003b103001d7e5000ebf280075d2c803ae96401d6af400eb579007585a803ac2d401d57a600eabd20075372803a9b9401d43ee00ea1f70074eaf003a757401d314600e98a200749e4803a4f2401d1de000e8ef000744f6003a27ac01d09e800e84f30074009803a004c01cf6c400e7b610073b480039da3801ce3a600e71d2007369c8039b4e401cd0d800e686c00731d680398eb401cbd6800e5eb40072cdf803966fc01ca9e200e54f1007281e003940ec01c979200e4bc9007212e8039097401c7afa00e3d7d0071c608038e30401c67f000e33f800717a48038bd2001c4bc400e25e2007108e0038847001c389c00e1c4e0070bc280385e1401c253000e129800706ed8038376c01c123200e09190070239803811cc01bffb600dffda006fd7b8037ebd801bec9a00df64c006f8d68037c6b001bd9fc00decfe006f42b0037a15401bc74400de3a2006ef7600377bac01bb44c00dda26006eabf003755f401ba1a200dd0d0006e61e803730f401b8ee000dc770006e16100370b0401b7bf600dbdfb006dcba0036e5d001b697c00db4be006d8140036c0a001b56f400dab7a006d38180369c0c01b3b6200d9db1006cc738036639c01b1f6800d8fb4006c58880362c4401b0cd800d866c006c0e80036073c01afa9000d7d48006bc508035e28401ae7f400d73fa006b7c30035be1801acc8e00d6647006b0c40035862001aba0400d5d01006ac38803561c401aa78000d53bf006a79680353cb001a951e00d4a8f006a2fe803517f401a833c00d419e0069e920034f49001a713a00d389c0069a018034d00801a5e9600d2f4b00695728034ab9401a4cbc00d265e00690df003486f801a3a8800d1d440068c600034630001a282c00d141600687bf80343dfc01a162400d0b12006835280341a9001a045600d022b0067eda0033f6c8019f27c00cf93e0067a488033d240019e01800cf00c00675dd0033aee8019ce9c00ce74e006717b00338bd8019bcf000cde780066d098033684c019aaf600cd57a006689c803344e401999c200ccce0006643b803321d8019881000cc4080065fce0032fe70019767400cbb390065b598032dacc01964c800cb26200656f80032b7c001952ee00ca977006527300329398019414e00ca0a60064e1a803270d4019271c00c938e006479280323c94019153600c8a9b0064315003218a001903d400c81e80063ebe8031f5f0018f26400c79320063a738031d39c018e10c00c708600636118031b08c018cfb000c67d700631b180318d8c018be5e00c5f2e0062d6780316b3c018acc400c566200629098031484c0189b8000c4dbd00624b0803125840188a1a00c450d006204a80310250018789c00c3c4e0061be10030df0801866d400c3369006155e8030aaf40184cd200c266900611098030884c0183b6a00c1db50060cc2003066100182ac000c1560006088700304438018198400c0cc2006042280302114018081e00c040f005ffdc802ffee0017ee9c00bf74e005f98a002fcc4c017dd3400bee9a005f524002fa91c017c3c800be1e4005eec2002f7608017b2cc00bd966005ea80002f5400017a15e00bd0af005e631002f3188017902c00bc815005e1f5002f0fa80177f4600bbfa3005ddbc802eede40176e2000bb710005d969002ecb480175d2400bae91005d529002ea9480174c4400ba622005d0fe002e87f00173b4200b9da1005ccc1002e66000172a5800b952b005c887802e443801719de00b8cef005c465802e232c01708fe00b847f005c029802e014c016f81a00b7c0d005bbfe002ddfec016e7b800b73dc005b7d6802dbeb4016d73800b6b9c005b3b8002d9dbc016c69400b6349005af98002d7cc0016b5c400b5ae2005ab64002d5b20016a56200b52b0005a756802d3ab4016951600b4a8b005a339002d19c801684a200b42500059f1f802cf8fc016744200b3a210059afc802cd7e401663a000b31d000596d3002cb69401652fc00b297d00592b0002c9580016427200b21380058e9f802c74fc016326200b19310058aa6802c553401622a800b1154005869f802c34fc01611d800b08ec0058262002c1310016013a00b009d0057e3f002bf1f8015f0b000af8580057a18802bd0bc015e03400af01a00575fa002bafd0015d01600ae80b005720b002b9058015bffc00adffe0056e00802b7004015b01e00ad80e0056a05002b50280159fd600acfea00565ff002b2ff40158fd600ac7eb00561fe802b0ff0015800000ac0000055df7002aefb80156f7400ab7ba00555d6002aaeac0154fa000aa7d000551d9002a8ec80153f7400a9fba0054de2002a6f100152fca00a97e500549f0002a4f800151f9400a8fca00545e6802a2f340150ffe00a87ff00541f3002a0f98014ff8600a7fc30053dfa0029efcc014f00400a78020053a0b8029d05c014e02e00a701600536160029b0b0014d0ac00a685500532338029919c014c10000a60800052e4b00297258014b17c00a58bd0052a6500295324014a1a000a50d0005267b002933d0014920200a4900005229080291484014822600a41110051e908028f484014727800a393c0051aab0028d55801462ac00a315500516af8028b57c01452f200a297900512d8802896c4014433800a219b0050ee50028772801433ce00a19e70050b0c0028585c014246a00a12340050739802839cc014153000a0a97005036d80281b6c01405a800a02d3004ff758027fbac013f630009fb17004fb950027dca8013e6a4009f351004f7d18027be88013d7e8009ebf4004f4248027a120013c8ba009e45d004f05080278284013b982009dcc1004ec74002763a0013aa2c009d516004e8a8802745440139b28009cd92004e4ee002727700138c32009c619004e11d002708e80137ca2009be51004dd4e0026ea700136d9e009b6ce004d9780026cbc00135e7a009af3c004d5c08026ae040134f28009a794004d1e700268f380133fb20099fd8004ce110026708801330de009986f004ca58802652c401321f200990f9004c6a18026350c01312f4009897a004c2c680261634013038200981c1004bf0b8025f85c012f4de0097a6f004b97b8025cbdc012deaa0096f54004b5d50025aea4012d0080096803004b21f802590f8012c118009608c004ae6a80257354012b22e0095917004aab300255598012a3320095198004a6fc802537e401294760094a3b004a34e00251a6c012861000943080049fab0024fd5801277380093b9c0049bf40024df9c01268620093431004984a8024c25001259aa0092cd4004949e8024a4f40124b2e009259700490f18024878c0123ce40091e710048d5e80246af40122e1c009170e00489af80244d7c0121fa00090fd0004860d8024306c012110a009088400482910024148801202f200901790047ef40023f79c011f45c008fa2d0047b5d0023dae8011e65a008f32d00477be8023bdf0011d792008ebc900474180023a0c0011c944008e4a20047078802383c4011baa4008dd520046cd8802366c4011ac22008d611004694880234a400119dee008cef600465ad00232d640118f2c008c796004620c0023105c0118126008c0930045e800022f400011728e008b9470045ae90022d74801164d4008b26a00457768022bbb4011571c008ab8e004540e0022a070011492a008a4940045075002283a80113aa00089d500044cf1002267880112cd8008966c004498500224c240111f480088fa40044619802230cc011119a00888cd00442ae0022157001103e600881f30043f3b0021f9d4010f63a0087b1d0043bdd0021dee8010e8ac008745600438770021c3b8010daaa0086d5400434ed0021a768010ccee0086677004316f00218b78010be8c0085f460042de200216f10010b0dc008586e0042a7c802153dc010a32a0085195004255c80212ae40108eb0008475800421dd00210ee8010808e00840460041e788020f3c0010731e008398f0041b140020d8a0010655200832a900417958020bca8010578e0082bc700414310020a18801049d400824ea00410ba802085d40103c0e0081e070040d4b00206a580102ea8008175400409f100204f88010216000810b0004069f002034f801013b600809da004034100201a0801006700080338003ffe0001fff0000ff8e0007fc70003fc80801fe40000feb3a007f59d003f924001fc92000fddf2007eef8003f5e5001faf2800fd0ee007e877003f296801f94b000fc3ea007e1f5003eda3001f6d1400fafee007d7f6003ea4d001f526400fa2c6007d163003e719001f38c800f95c4007cae2003e3c3801f1e1400f8840007c420003e07f001f03f800f7b46007bda3003dd2b801ee95800f6e46007b722003d9ee001ecf7000f6150007b0a7003d6b9801eb5cc00f549c007aa4e003d37e801e9bf400f4772007a3b8003d042801e821400f3a460079d23003cce4801e672000f2d2e0079697003c99e001e4cec00f1fb00078fd8003c640801e320400f12a80078953003c300001e180000f056800782b3003bfb4801dfda400ef8920077c49003bc77801de3b800eeb38007759c003b939801dc9cc00ede6c0076f36003b5f9801dafc800ed1300076898003b2ac001d956000ec4440076221003af72001d7b9000eb75a0075bad003ac4d801d626800eab0c0075585003a928801d494400e9e4a0074f25003a603801d301c00e917400748ba003a2d3001d169800e7e800073f400039e0e001cf06800e71c400738e20039adf001cd6f800e6530007329800397c3801cbe1c00e58d20072c6900394a1001ca50800e4c2000726100039173001c8b9800e3f720071fb90038e4f801c727c00e329e007194f0038b2e001c596c00e2694007134a0038813801c409800e1a340070d1900384fc001c27e000e0e28007071300381f2001c0f8c00e017400700ba0037ed3001bf68c00df4f2006fa790037ba8801bdd4400de87e006f43f0037894001bc49800ddc3c006ee1d003757a001babd000dcf8e006e7c70037273001b939800dc390006e1c80036f58801b7ac400db75c006dbad0036c5d801b62e000dab56006d5aa003695d801b4aec00d9f2e006cf970036636001b31b000d929a006c94d0036330801b198000d8682006c341003602f001b017800d7ac0006bd600035d2a801ae94400d6eae006b7570035a2a001ad15000d6280006b13f0035721001ab90800d5680006ab3f0035417801aa0bc00d4a42006a5210035108801a884400d3e480069f240034e10001a708000d328400699420034b16001a58b000d268400693420034828801a414400d1a6e0068d36003451e801a28f400d0ed4006876a0034225001a112800d02ac00681550033f308019f98400cf6fa0067b7d0033c4e8019e27400cebb600675db00339810019cc0800cdfe00066ff000336730019b39800cd3ee00669f7003338380199c1800cc82e006641600330910019848800cbc800065e400032d9c80196ce000cb096006584b0032ab6001955a800ca4e0006527000327d100193e7c00c99720064cb800324f20019279000c8e00006470000321ff80190ffc00c8234006411a0031f050018f82800c762a0063b140031c2b0018e15800c6aca006356500319440018ca2000c5f4a0062fa500316610018b30800c53f000629f8003139c80189ce400c4888006244200310a18018850800c3cfe0061e7e0030dcc00186e6000c316a00618b50030afa801857d400c2640006131f00308328018419000c1b0e0060d87003055500182aa800c0f9600607ca0030275801813a800c04700060238002ffad8017fd6c00bf8e0005fc70002fcd10017e68800bedbc005f6de002fa098017d04800be298005f14b002f73d8017b9ec00bd76a005ebb4002f4740017a3a000bcc82005e641002f04b0017825800bbb6c005ddb6002ed7c00176be000bb082005d841002eabe801755f400ba5a6005d2d3002e80b0017405800b9ad0005cd68002e55800172abc00b8fd4005c7ea002e2848017142400b845e005c22e002dfbb0016fdd800b793a005bc9d002dced0016e76400b6e16005b70b002da208016d10400b632e005b197002d7628016bb1400b57f4005abfa002d49f8016a4fc00b4cf8005a67b002d1e300168f1800b4264005a132002cf4380167a1c00b37800059bc0002cc7a801663d400b2cd8005966c002c9d680164eb400b21ee00590f7002c71f001638f400b17260058b93002c4688016234400b0c120058609002c1b680160db000b019400580c9002bf120015f89000af6f20057b78002bc638015e31c00aec5c005762e002b9c90015ce4400ae1b400570da002b7058015b82c00ad6b60056b5b002b4500015a28000acbb200565d9002b19e80158cf000ac1240056092002aefc001577d800ab6600055b30002ac54801562a400aabbc00555de002a99e00154cf000aa1300055097002a6f6001537b000a96a40054b52002a45c001522e000a8bf800545fb002a1a200150d1000a818e00540c70029f108014f88400a771e0053b8f0029c750014e3a800a6c74005363a00299ce0014ce7000a61ea00530f5002971f0014b8f800a571e0052b8f002947a0014a3d000a4ce6005267300291e500148f2800a421c005210e0028f3f001479f800a37dc0051bed0028ca90014654800a2d4600516a300289f500144fa800a22e2005116f002876a00143b5000a18640050c3000284c68014263400a0e28005071400282460014123000a03aa00501d50027fa18013fd0c009f91c004fc8e0027cf80013e7c0009eec4004f7620027a688013d344009e49a004f24c00277ef0013bf78009dad6004ed6b00275660013ab30009d074004e83a00272dd801396ec009c690004e347002705d801382e8009bc48004de240026dcd80136e6c009b208004d9040026b4580135a2c009a7fa004d3fd00268c58013462c0099e18004cf0c002664a801332540099416004ca0b00263c300131e140098a1a004c50d002614500130a240097fee004bff70025ec20012f60c009762c004bb160025c440012e21c0096be8004b5f300259bf0012cdf800961ec004b0f600257490012ba48009581a004ac0d00254c38012a61c0094e1c004a70e00251058012882c0093f1e0049f8f0024e8400127420009351e0049a8e0024c0d8012606c0092b5200495a900249a080124d04009212e00490960024719001238c400917900048bc800244a3801225180090dba00486dd002422b8012115c00903b600481da0023faf0011fd78008f9e20047cf10023d500011ea78008f0a400478510023aed0011d768008e6bc004735e00238748011c3a4008dd280046e9400236218011b10c008d3b800469dc00233c080119e04008ca160046509002315200118a90008c07a004603d0022ee300117718008b6ee0045b770022c94001164a0008ad8200456c00022a2700115138008a3ea00451f500227c500113e280089a700044d38002256a80112b5400890e0004487000223120011189000887a400443d200220b9001105c80087e640043f320021e718010f38c00874d20043a690021c068010e0300086b4000435a000219990010ccc400861bc00430dd00217498010ba4c00858680042c3400214ef8010a77c0084f5a00427ad00212a70010953000845c800422e4002103a001081d00083c940041e4a0020df900106fc8008335e00419ae0020bb580105da40082a140041509002095500104aa800820b200410590020719001038c800817ce0040be600204c4801026240080e940040749002027c001013e0008052e0040297002001a801000d4007fbd8003fdeb001fdd1800fee88007f2e2003f971001fb8c800fdc64007e99e003f4cf001f93b800fc9dc007e046003f023001f6f7000fb7b8007d75e003ebaf001f4b4800fa5a4007ce6c003e736001f279000f93c4007c55a003e2ad001f024800f8124007bc22003de11001edf2000f6f8c007b358003d9ac001ebb9000f5dc8007aa80003d540001e984000f4c1c007a138003d09c001e728800f39440079836003cc1b001e4e9800f27480078f56003c7ab001e2be000f15e80078696003c34b001e08d000f04680077de8003bef4001de5e800ef2f00077508003ba84001dc33800ee19c0076c10003b608001d9ef000ecf780076308003b184001d7a4800ebd240075a32003ad19001d573800eab9c0075180003a8c0001d34a000e9a500074890003a448001d10a800e88540073fe80039ff4001cee0800e7704007371c0039b8e001ccab800e655c0072e880039744001ca92000e549000725fc00392fe001c86a000e43500071d720038eb9001c652800e329400714b00038a58001c427000e21380070c2c0038613001c1fb000e0fd8007037a00381bd001bfda000dfecc006fb180037d8c001bdb1000ded88006f2a40037952001bb98800ddcc4006ea300037516001b977000dcbb8006e1b000370d7001b759000dbac8006d92c0036c96001b53d800da9e8006d0840036842001b324000d9920006c8520036429001b108000d8840006bfd00035fe8001aef3000d7798006b7840035bc2001acd7800d66bc006af7400357ba001aada000d56d0006a75000353a8001a8c3000d46180069ef80034f7c001a6a5000d3528006968c0034b46001a4a2000d250c0068e78003473c001a2a5800d152c0068660003432f001a09e000d04f00067e400033f200019e8e800cf47400676340033b190019c90800ce4840066e3200337190019a82800cd41000665fe00332ff0019870000cc3800065dbe0032edf0019673800cb39c00655ba0032add0019455800ca2ac0064d8800326c30019258800c92c4006455400322aa001905a800c82d00063d640031eb20018e5b000c72d800635780031abb0018c5e800c62f40062d6000316b00018a61000c5308006256e00312b7001884f000c42780061d740030eba001865a000c32d0006157a0030abd001845d800c22ec0060d9a00306cd001826d800c136c00605fc00302fe0018085000c0428005fe1e002ff0f0017e90000bf480005f63e002fb1f0017c98800be4c4005ee8a002f7440017aa9800bd54c005e6d8002f36c00178bd800bc5ec005df0a002ef8400176d0800bb680005d75c002ebae00174eb000ba758005cfae002e7d700172eb000b9758005c7bc002e3dc00170ff000b87f8005bff4002dffa0016f09800b7848005b878002dc3c0016d2f000b6978005b0ec002d8760016b47800b5a3c005a950002d4a80016963000b4b14005a18a002d0c40016770000b3b8000599d8002ccec0016572800b2b94005921a002c90d0016397800b1cb80058a9a002c54d00161af800b0d7c005830c002c1860015fdb000afed80057ba2002bdd00015df0000aef7c00573f8002b9fc0015c0e800ae0740056c6c002b6360015a39000ad1c80056548002b2a3001586d800ac36c0055e00002aefe0015689000ab4480055670002ab3800154af800aa5780054f12002a78900152e8000a973c00547d6002a3eb001510d800a886c005406e002a0370014f37000a79b800539500029ca80014d72800a6b9400531e400298f20014b9d000a5ce80052ad4002956a00149d4800a4ea4005236e00291b600147f1000a3f880051c300028e18001461c000a30e000514e40028a710014456000a22b00050da400286d20014288800a143c005069a002834d00140c4800a0624004ff760027fbb0013eeb8009f75c004f8080027c040013d210009e908004f11c002788e0013b5e8009daf4004ea12002750900139aa8009cd54004e33a002719d00137e70009bf38004dc400026e2000136340009b1a0004d55a0026aac00134790009a3c8004ceae002675700132cc00099660004c7b800263dc001310f8009887c004c0ba002605d0012f5180097a88004b9b60025cdb0012d9500096ca4004b2c600259630012bd400095e9c004abf800255fc0012a1c800950e4004a4ea002527400128698009434c0049e320024f1900126a58009352c00497140024b8a00124f8800927c40049076002483b001234300091a1800489a200244d1001218c00090c6000482ee00241770011fde8008fef40047c0a0023e050011e2f0008f17400475660023ab30011c8e0008e46c0046ef200237780011adb0008d6d800468080023403001192e0008c970004618400230c200117938008bc9c0045ad60022d6b00115db0008aed4004543e0022a1f00114440008a2200044dba00226dd001129f800894fc004473c002239e00110ff800887fc00440de002206f0010f6c00087b600043a600021d300010dc300086e1400433d800219ec0010c1f800860fc0042d1000216880010a6680085334004266c002133500108d20008468c00420020021001001072a0008394c00419ba0020cdd001059e00082cf0004134800209a300104028008200c0040cca0020664001026100081308004063c002031e00100be800805f0003ffbc001ffdd000ff2b0007f958003f97c001fcbe000fd9f8007ecfc003f340001f99f000fbfb8007dfdc003ecd4001f66a000fa670007d334003e690001f347000f8d50007c6a8003e06a001f035000f7620007bb10003da76001ed3b000f5de0007aef0003d49a001ea4c000f4618007a30c003ce5c001e72e000f2d8000796bc003c83c001e41b000f14f00078a78003c216001e10a000efbe80077df4003bbc8001dde4000ee34800771a4003b5a0001dad0000ecaa80076550003af86001d7c3000eb2280075914003a96e001d4b7000e99400074c9c003a320001d18f000e8018007400c0039d10001ce87000e68d00073468003971c001cb8e000e511000728880039140001c8a0000e39b80071cdc0038b56001c5ab000e21b800710dc0038566001c2b3000e09d000704e80037f72001bfb8000df148006f8a40037986001bcc3000dda08006ed0400373a2001b9d1000dc2d0006e1680036dd2001b6e9000dab10006d58800367b6001b3db000d9310006c98800361de001b0ef000d7c08006be040035c38001ae1c000d65c0006b2e000356b0001ab56000d4e78006a73c00350fa001a87d000d38900069c480034b72001a5b9000d21e000690f00034592001a2c8000d09f000684f80033fb40019fda000cf338006799c00339fa0019cfd000cdc880066e44003345c0019a2e000cc61000663080032e7c001973e000caf28006579400328e40019472000c97d80064bec003234400191a2000c81c000640e00031dbc0018ede000c6b8800635c4003180c0018c05000c54c80062a6000312600018930000c3e880061f440030cf8001867a000c28b00061458003077400183b9000c1298006094c00301e200180f1000bfbb0005fdd8002fc620017e31000be648005f324002f6de0017b6f000bd088005e844002f15e00178ae000bbb30005dd94002ec320017619000ba5e8005d2f0002e6a80017354000b8f98005c7cc002e15600170ab000b7af8005bd7c002dc120016e08000b65b8005b2dc002d6ce0016b67000b5098005a84c002d16c00168b6000b3c000059e00002cc6e0016637000b279800593cc002c7320016398000b12600058930002c1f200160f9000afe280057f0c002bce00015e70000ae9a000574d0002b7be0015bdf000ad4c00056a60002b2880015944000abf900055fc8002ad7200156b9000aab9000555c4002a85a001542c000a97400054b94002a33a001519d000a83e800541f00029e5a0014f2d000a6f5800537a400299280014c94000a5b880052dc400294720014a38000a47f000523f80028f8400147c2000a34080051a040028a7e001453f000a1fa00050fd0002857c00142be000a0bf000505f80028080001403f0009f810004fc080027bae0013dd70009e4d8004f26c00276d40013b6a0009d058004e82c00271a600138d30009bd68004deb00026cf4001367a0009a950004d4a800267f800133fc00099608004cb0000262f8001317b000982f8004c17c0025e4a0012f2500096fc8004b7e400259800012cc000095bf8004adfc00254820012a4100094810004a4040024fac00127d6000935700049ab80024b100012588000922380049118002465e001232f000910400048820002419800120cb0008fc700047e380023cc80011e640008e9b000474d800238180011c0c0008d7980046bcc00233b200119d90008c61000463040022f0e00117870008b36800459b40022a8400115420008a15800450ac0022620001131000088fe000447f000221ea00110f500087e080043f040021d300010e9800086b8000435c000218c00010c60000859f00042cf8002144a0010a250008478000423c00020fb200107d8000835780041abc0020b4e00105a700082470004123800206ec0010376000812e8004097400202aa0010155000801f000400f8001fe3e000ff1f0007efc8003f7e4001f9aa000fcd50007ddc0003eee0001f534000fa9a0007cc28003e614001f0f4000f87a0007bbc8003dde4001ecc0000f6600007aaf8003d57c001e8c8000f46400079a68003cd34001e484000f24200078970003c4b8001e038000f01b00077830003bc18001dbba000eddd00076698003b34c001d790000ebc8000755b8003aadc001d34a000e9a400074518003a28c001cf3a000e79d000735580039aac001cb3e000e59f00072518003928c001c76a000e3b5000715280038a90001c344000e1a20007058000382bc001bf50000dfa80006f5a80037ad4001bb58000ddac0006e5300037298001b73a000db9d0006d5280036a94001b31e000d98f0006c4700036238001af36000d79a0006b5000035a80001ab4a000d5a40006a4500035228001a716000d38b000694a00034a50001a308000d18300068458003422c0019f1a000cf8d000674880033a440019b1e000cd8f0006647000332380019748000cba4000655d80032ae8001937e000c9bf000646a000323500018fe0000c7ef000637e80031bf00018c00000c6000006281000314080018814000c40a000618780030c3c0018454000c2290006095800304ac0018088000c0440005fad8002fd680017cc6000be630005eb00002f58000178de000bc6f0005dbc0002ede0001750a000ba850005ccb0002e658001714a000b8a50005bd30002de980016d58000b6ac0005ae60002d73000169e0000b4ef0005a028002d00c001663e000b31f00059148002c8a4001628e000b14700058308002c1840015f08000af8300057528002ba940015b76000adbb000566f0002b37800157f6000abfb00055848002ac20001546c000aa3600054ad8002a56c00150f4000a87a00053c480029e240014d44000a6a200052e70002973800149bc000a4de000520280029014001465e000a32f000512e8002897400142e6000a1730005046800282300013f3c0009f9e0004f6800027b400013bec0009df60004e918002748c00138a60009c530004dbe80026df4001352c0009a950004cdc000266e000131c200098e10004c0a800260540012e8200097400004b2b000259580012b16000958b0004a5e000252f000127c800093e4000498880024c440012470000923800048b8800245c40012138000909c00047e280023f100011df20008ef90004713000238940011aba0008d5d00046498002324c001179c0008bcd000458080022c0400114840008a4200044be000225f0001115c00088ae00043ed80021f680010e220008710000432b8002195c0010b16000858b000425f800212f800107f000083f8000418e00020c7000104b0000825600040c90002064800101a200080d100040080002003c000fe980007f4b0003f3a8001f9d4000fb7e0007dbf0003e808001f404000f86a0007c350003dc30001ee18000f5860007ac30003d038001e81c000f29a000794d0003c458001e22c000efa400077d20003b8a0001dc50000ec94000764a0003ac98001d64c000e9c200074e10003a0c0001d05c000e6a6000735200039508001ca84000e3fe00071ff00038a08001c500000e11a000708c00037e70001bf34000de100006f0800037270001b930000db1c0006d8d000366c8001b364000d85e0006c2e00035bd8001adec000d5b00006ad8000351a8001a8d0000d2f20006978000346d0001a368000d066000683100033c480019e24000cdc000066df0003314000198a0000cb040006582000326c00019360000c86a000643500031ca00018e50000c5e200062f1000312380018918000c33c000619e0003078800183c4000c09200060490002fd400017ea0000be140005f0a0002f35000179a4000bb8e0005dc70002e8a80017454000b8e60005c730002de300016f18000b6360005b1b0002d4200016a10000b3ce00059e70002ca480016524000b11c000588e0002bf700015fb8000aea0000574f0002b5780015abc000ac2200056110002ab7000155b8000a9a600054d30002a2000015100000a738000539c000298700014c34000a4d2000526900028e38001471c000a2600005130000284d8001426c000a006000500200027b580013da80009da20004ed0000271e000138f00009b300004d9800026838001341800098f80004c7b00025ef00012f7800096a60004b53000255b00012ad800094320004a1800024c78001263c000920000048ff000243a000121d00008fd400047e900023ac00011d600008d9000046c80002318000118c00008b4c00045a5000229400011498000892a000449500021ff80010ffc00086e40004372000216f80010b7c00084bc000425e00020e98001074800082a20004151000206380010318000807000040380001fd90000fec40007e560003f2b0001f518000fa8c0007c400003e1f0001ece0000f6700007a300003d180001e478000f23c00078240003c110001dcb0000ee58000763c0003b1e0001d4d8000ea6c000743a0003a1c0001ccf0000e678000724000039200001c508000e280000705c000382e0001bd18000de8c0006e58000372c0001b588000dac00006c7200036390001add8000d6e80006a7000035380001a660000d33000068aa000345500019eb0000cf5800066b2000335900019728000cb9400064f8000327c00019030000c81800063300003198000188e8000c474000614600030a300018158000c0ac0005f820002fc100017a58000bd2c0005d9e0002ecf000172a8000b9540005bb20002dd900016b50000b5a400059d80002cec000163f0000b1f8000582e0002c1600015d48000aea4000566e0002b3700015630000ab1800054c00002a6000014f98000a7cc000532a000299400014980000a4c0000519c00028ce00014338000a1980004fea00027f500013c580009e2c0004e4c0002726000135900009ac80004c9c000264e00012f6000097b00004b120002589000129080009484000497800024bb000122e8000917400047ea00023f400011c780008e380004676000233a000116b00008b5800044c60002262000110100008808000434c00021a600010a30000851800041c800020e40001041000082080004036000201b0000fdb80007edc0003ebc0001f5e0000f8000007c000003d540001eaa0000f24800079240003bdc0001dee0000ecf000076780003aa20001d510000e7a000073d0000392a0001c950000e1e800070f400037de0001bef0000dcd00006e6800036940001b4a0000d7980006bc8000353c0001a9e0000d240000691c00033f800019fb0000ccc8000666400032a800019540000c7a000063d0000314e00018a60000c2c80006160000300a00018030000bd800005ebc0002eba000175d0000b8980005c4c0002d7e00016bf0000b3e000059f00002c5e000162e0000af0000057800002b2800015940000aa60000553000029fc00014fe0000a54800052a400028aa00014550000a0480005024000279400013c900009c000004e000002676000133a000097780004bbc000255600012ab0000931800049880002434000121a00008ea000047500002332000119900008ac000045600002238000111c000086b8000435c000211c000108e000082880004144000203a000101d00007ee80003f740001f3c0000f9e00007b380003d9c0001e580000f2c000077580003bac0001d600000eaf0000738000039c00001c660000e3300006fe800037f40001b860000dc300006c6800036340001ab60000d5b000068c0000346000019ba0000cdd00006530000329400018de0000c6e000061a000030d000018000000c0000005e200002f0c000171a0000b8d00005b200002d90000165c0000b2e000057e00002bf000015820000ac1000054980002a4c00014ba0000a5d00005120000289000013f400009fa00004e2000027100001330000099800004af8000257c00012480000924000047b000023d8000118e00008c7000044c0000226000010e20000871000041e800020f40001020000081000003ef80001f7c0000f6a00007b500003c500001e280000ec60000763000039e00001cf00000e2a0000715000037380001b9c0000d7a00006bd000034e00001a700000cf000006770000328000019400000c52000062800002ff800017fc0000b9c00005ce00002d7000016b40000b16000058b00002b9000015c40000a9e000054f0000295000014a80000a040000502000026d80001368000096400004b200002488000124400008c800004640000223000011140000854000042a00002038000101c00007e200003f100001e880000f44000076c00003b500001ca00000e5000006f2000037900001ac00000d60000067e000033f000019400000c98000061a000030d000017680000bb000005a800002d4000015c00000ae0000053c000029e000014300000a1800004d00000268000012a00000950000047a000023d00001138000089c0000428000021400000ff000007f800003d400001e900000ec80000764000038400001c200000d6000006b00000326000019300000c08000060000002e0000017000000b200000590000029e000014f00000a100000508000025a000012d000008e800004740000216000010a000007c800003e400001d800000ec000007100000388000019a00000cd000006180000308000016000000b000000520000028c000012c000009600000448000022400001020000081000003b800001dc00000d8000006c000002f0000017800000a4000005200000250000012800000820000041000001c000000e0000005e000002f0000014800000a000000440000022000000c0000006000000280000014000000680000034000000c000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def arg (i : ℕ) :=
  let w := (windows >>> (46*(i/2))) % 70368744177664
  let x := w % 17179869184 + i%2 * (w / 17179869184)
  (x+1-21000+28)/162
private def val (i : ℕ) := (counts >>> (29*i)) % 536870912
private def edge (j : ℕ) := j*400000
private def boundary := unpack 0xf8356003dcc2080f62c6203d49e500f421f403cc772c0f2194c03c44fb40f00f0103bc2a200ee065c03b408240ebfcf203abe1c80e9f3a103a3b78c0e7e959039b90bc0e5dfa003936f280e3d715038b4af00e1cd72038323a00dfc575037b01740ddbc8a0372dfc00dbb459036ac0200d9aa7a036297cc0d7a1ce035a75b40d599920352561c0d3919d034a34b80d189470342160c0cf821b0339f82c0cd79950331d6880cb71e10329b7100c969810321933c0c760b0031970200c557fd031154100c350c5030934c40c148fb030114380bf40b402f8f4e80bd39cb02f0d7080bb30e802e8b3d80b9290b02e095400b7218f02d8776c0b51a5202d060900b3145202c8419c0b10d3a02c027c40af064102b807800acfe0f02afe8c40aaf6dd02a7d08c0a8f049029fb5600a6ea4b02979a5c0a4e331028f81380a2dcd6028766880a0d696027f4b2809ed0910277368c09ccafe026f1d4c09ac41e02670378098bd8a025eea5c096b7490256ce0c094b02c024eb5c4092ab050246a11c090a61d023e8db008ea0a302367ae008c9c20022e668808a96e1022655c808893c0021e45a80868f80021634440848a79020e2338082863202060fd4080816d01fdfbd007e7d2601f5ec2407c788d01edd6bc07a73dc01e5c6b80786fad01ddb6740766c2f01d5a73c07467ea01cd975c072643c01c589e407060dd01bd7fb006e5f1701b5770c06c5b9301ad691406a59e701a56048068576c019d5898066550401954d3c0645240018d442c062501201853af40604d4e017d30e005e4b3b017529f805c497d016d230005a47b301651cfc05846b0015d1970056462b01551a280544603014d1b4c05246e4014519f00504650013d179804e45e401351a7004c47a3012d205c04a486f012523a80484955011d274c0464ab701152eb40444cd6010d35300424dcd01053e0004050af00fd494c03e539900f5534c03c55ee00ed5ebc03a58fa00e56abc0385d3800dd813c03662a600d592f8034674300cda3080326b0100c5b954030714300bdd09c02e778a00b5ea7402c7df000ae038802a845a00a621640288c08009e43ac02695b2009668b40249fa7008e91d4022a9d50086bbec020b4ef007ee8f801ec055007718d801cccec006f4fc401ada840067852c018e8a1005fc128016f7dc00580260015093900504ae80131b670048988801130000040e9c800f45d20039438400d5cac0031a9e000b77e8002a19d0009961f00229978007b898001b2b48005debc0013c32c004000a000c2fc80021438000452fc0000000 30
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

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H4 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H4
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.windows,
      Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.table133]
  intro i hi e he
  have f : LaneSieve.pos 248 = 5588 := by decide +kernel
  have h := LaneSieve.compiled.2 (2*i+e) (by omega)
  simp only [LaneSieve.arg, show (2*i+e)/2=i by omega,show (2*i+e)%2=e by omega] at h
  exact h
