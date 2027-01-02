import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
A direct segmented sieve on the progression 21000 + 162*i + 1.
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

private abbrev pred (i : ℕ) := rough (21000+162*i+1)
private def count := Nat.count pred

private lemma append (a n : ℕ) :
    count (a+n) = count a + Nat.count (fun i => pred (a+i)) n := by
  unfold count
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ pred (a+n), ih,
      Nat.count_succ (fun i => pred (a+i)) n, Nat.add_assoc]

private def window (a n : ℕ) := pop (primeBits ds a 400000 21001) n

private lemma shift {a n : ℕ} (h : n ≤ 400000) :
    count (a+n) = count a + window a n := by
  rw [append,window]
  congr 1
  symm
  apply pop_spec (S:=400000) (by decide) h
  intro i hi
  have e := bits_spec (a:=a) (r:=21001) correct_ds (by decide) (by decide) hi
  rw [show 162*(a+i)+21001=21000+162*(a+i)+1 by omega] at e
  exact e

private def windows : ℕ := 0x713ef3378e0520f86706f25305ceb5b26244f6bca223c7395adea1dbd4c06a28198d36b77bf24ada57cddb9c06af1ab6d8b9555d1ddaf63d81157f6b73e967584da06e10a53916368d3a1ca1d8bb4e12952d62df677745157bf7d6e90355d6c1128471d72915ec522759678c67433d60bfe9c517957ef808d4ddd5deec41f05155ae788344a555bb8cd777f55622384d7655160d35f29153823559c4e54d0e64291a15294a1aecdd54799688f4395098982fcf153c72b8e91314ebb72b947f53908147192d4db140c7de9d3664a4c32754d8d2075c8ed36038d372f54c489b02caa530f310e93ef4c30e39f590d2dca02e51fd4b2b6922c9bd2b3387752af4a862541d48d28a00e573514a10288c4f2d27b334791eb49bde4fe52c526994799091499a93e4cb3d263b728332b48f718274f7d2097af391f547a67099cb9d1d28900d3b94733021245f51c41747f21d45f2c338516d1742bd1123345b9ea4dc2f5168cba0918f4597b11bc15d1603e53d25945041951cf3d1388fea75cb43df25fec59d0bd2bbf723942642c3448850937891953f42009ec3c8a50725ecf34a141b379464ed505f0c0e91f5417149c8d605056d6157119413a65aa4c05040ede971df40cd0e8d42ad02852f2b52d404a2eea50dd00d1ab252733fe873a04f24ff1f4e3f54b3f86e33ad8b4fcc1ae5d3273eda730a4854fa92eb1b1f13e79b5d3c96cf9918bfb5013e444e3b42ccf8652adf36b3dd92bbfc54cf60ef4eb5953d43fc5f41bcf4bc0c7f2b33d19c231c8b4f2c165f30593c7bb128c55cf17080c129f3c47253dc2c4f01f36032753bddbab7e19cef22fb3530d3bbe2ecf45b4ee281fd92bb3b6aaa4acbbced80ee3b0773b21cd50c6e4ec5d42b31133ae36cbcca9ceae78e076473a9af0084734ea42589704f3a5ce85ec674e800a33b72f39f5b75544e4e68f9fd90e93999b269607ce614c2670c53970dbbbcd34e51f7b7d207392902eacf24e451d34517538eb9a97c63ce385c169213385ce4c3c8b4e14b12c137338021d014fa4dfdfef7f30737e3e4dc4034de757ccd0d7379364c6ce2cdcbcd1b132336f3371445ccdb7c79872bb36d5195acc7cdb05a77918536998c4949ecd8d7cec71c1362c1c5d4becd8613bf52bb360e76154f8cd774091f07d358df3b7d1acd61085f11a5357a439b43f4d5c20afb3e93521e5efd3a4d4609ae514334ca0528c4acd2d9f487059348f7b70477cd1eff367549344b54b7c82cd06b17db06b34112515c6eccf82cabd27933d70d2ec69ccf0f29dd2f333a6c38d553cce74097b17933764a97c29ccd8c035f12133595268d294cd1835fb0ef3332dd69515ccca50fcb097331f9c634b64cbe4ddc31db32efab8ed604cb2635770733299bf24519cc9a806b322d326065714f3cc90edd0f25d3230945e57b4c875f82b2ed31ee1d1fcc3cc76cbc1332331d1c988cabcc721272d28131a28422cd4cc618ac7f1db317cb0784584c51064312e1311e5de44b7cc3e3047925930e61053c704c327abb336530a4622740bcc11d643d3b93034a863483cc03db07d26730061fdec74cbff3bb0d2572ff3a6c7468cbfa96df702b2fce6e11ce1cbecb03490fb2fa04f85c41cbe371b2d0832f7b5f364af4bda3a9211172f5695574714bd1065971ab2f285599428cbc7c894528d2f0386ebd1fcbb31d49f1532e8349f9c74cb9c3f9631392e67ee8244b4b90dc72523b2e15dca5c4bcb80f17731d52df18e92441cb759687f1a32dcd564f41a4b6ece1f918b2da92e8f48acb63836871512d731c7ec634b58495a12dd2d4f13f6c094b48969272c32d196040c764b441a4c70b92d07653ac80cb3b1cdbf42d2cadb9fecc14b26f8e8f1eb2c6680fb5384b1769e952b72c4bfb7750dcb0a21df94c72c1faddec7dcb037984506f2c05146c4a4caefa6f2749d2bb5b1f142acae6d8ff11792b89b18a4bacae02e0631852b6f33dcc3b4ad75f1491a92b54b0d84f34ad0c6a0b1532b3a72f2c27cac17f4870bd2afd4032c3a4abd1d5452392aebb427ccd4ab235e1d0b32aaead5e445caa74cc6f3932a946360c35caa2ea90d0b32a7a39ee47a4a9c659fd1cf2a690edd48eca981784f1192a4efe974344a91930231752a3d9fe8c45ca8d36cc91bd2a2c3114c174a86c6ea12e52a1292f1470ca7e299293dd29d6133c466ca73543ef10729b38243409ca6450efd2bd2988c1eacbdca5dde1f536f296eed27c40ca599944324b29555ebec6eca5337343211294441194794a4cc74f33352921e2de4524a443cfdd0ef29083f115154a3990a5303328ddb7c349bca354a79112b28c43026cfa4a2eedc8932f28b34423ca2ca2aac5ff1ef28a22cfc444ca2448ae91792888c2114ae4a200ef750852877c77fccd4a19b78971d3285e724ac9d4a1367fb51d9283cdab44754a0b0200f2b3282392e1c1aca06cadfd1b5280a43d54854a00769a543527cf5ebdc3549efae80928f27b648e4c88c9eb7accb191279d4173d2d49e53e5211ad278caf76c3449e117e2d271277c06e8c1449d48fe672352749efac53149d06b70f10927393b95459c9cc3e2872072728a1b5c7a49c81201d24f2717e7cecc449c1de78925526d5b81b47049b35d30917f26c5325847c49ab1ff7350526a45221c4cc9a4f50af1f3268b8f59437499ec34b902f2672f1e0c72c99aa994d1132641a39cc37c98e58ab961b2631313847c498a4393313f2620f41bdbdc984242a52ab26004544c2f497e0cf4331525f0049d488c977ec68b13125d786f44aac96dbc8450ed25aeec6c482c969b6bbb42b259ec49348fc965a43b5221258e5a1449c49618a67f26f2575e5e0458c95b76e5b1f32565c5fe4a3c9556a05715f254d7276d0549515765f0eb253d56f654bc94d502170712524fc8454049433c5a369b24fca63cc4a493d27b5b0d524dc52cec53c935124df0cf24cc6138419492f2015d09524ac5eaa45ec9271863b2f324945dbf4d1c9231953b179247438634c84917085f11112454279944f49110e49504d243c3996450490915e291552414812c413c90122ea342323ecbb3147048f934bdb3e323dcefb5473c8f54020d0fb23cd202f41ac8f14c30f10d23bd31e5c5f48eb5649732323a5738e46fc8e7686872b52395c2ae43748e374a1f1a12385fa42c1dc8d9accc71cf235ecec9c7948d5bd70121d232fb3a350648c9f3ecf14923200408c97c8c60ab9f0af23088b53456c8c02826b24d22f8abc742fc8bc3de6709522e16960c7248b46ebf508722c2138ac4548ac972fb231228b98cfc2548a0f3a5b0772274553f444c897484fd26b22554887c92c893680cf0a12245d365493c88f8b38304122271b79c3ec887dcbad12d2217c46648e488400a49051220842154bdc88021c7529321f8c94648cc87c4564145f21e95df5c7f4876864c748b21d26f98c844872b2e2122321c330b0c88486eda81111d21ac192fc0948635afcf05d216f072067dc859dbea70d1215838bec4c485429e65059214921ebc36c8505e45529b2139d504417c84c8b93108b212ab168c09c848c1ec50d9211b6c6bc56c844fba310f9210c73abc51c8413dc1740b20fd73234bfc839a9d931d120df1b31ce24835e41c90ef20d00eaad6ec830396a71df20a30916c38c826df7cb03b2093f36cccf48231ed5d18b207d56dfc46481d770dd099206e647ac884819bb8a30a1205f7e22cb14815fcfcf0dd20506655d84c80e7d5f90c520328949488480ac280328d202388ef474c80700a211112014a15142b48016d3f138f1ff6d4c5c2547f8241331b71fd9155dc4bc7f28e9272811fc2dae4c3147eed654d3391fb4075558447eb2a1250cb1fa55c8846c47e7811510fb1f969aabd16c7e3cc8692291f5b84ef46a47d51001142b1f4cdb33c41c7d1634674f91f3e27524d9c7cdb36eb31f1f2f7ec5c4f47ca09b9d1251f0afb9648a47bf1ce1723f1ef5362c4c2c7bb782070e71ee688d8483c7b7cba731571ed7e9cac7547b427c4f2071eb39524c5247ab15faf11d1ea519e64b4c7a771fd713f1e80a953d6a479e556212631e7215b4432c79ab96c917b1e63abe844b4795504dd7371e4e11234ed4791b374b2271e3f80404f2c78c51ddf15d1e29fd4c441c788b1efd1371e1438abc6fc78348e1105d1e05e6f9c33477faca734311df02b35c50477a3f67921b1de1e2c04d34776b02d71bf1dcc889f45547715538d0ef1dbe193cca5c76db74b51f91da8b02bc4dc768629173df1d9a632fc72c764d34a50951d8534da43ac75f8592b5571d76e590499475bef33128d1d68afc8425c75867ec31291d535fa8553c753134291d31d454e99c06c74f8a68f6fd1d371bbfd8d474a39ae111f1d1aae5d41e4744eac830ad1d0ca6a3c2bc73ddcce30e71cdb57fcc38c7335228b1911cc63085c9dc72fd172918b1cb8563346ec728d9a272f31c9c5eefcc0c72558c430cf1c8e5200445c721d53c905d1c79603bc62c71ae112b0851c64945fd764717674e32bd1c568a7ac6a4713e3b311551c4899eec86c70eb24dd2351c33bd3ace4470b35c6f0d71c1ed848c20c704405c51b51c0a1512ccec700cdcdb3051bfc40f5451c6fd57cc31b71bee77ecc65c6f9dfe4d2a91be095ef486c6f668cff0d11bcbf2e4c69c6f13fced0811bb7320a47146ec15f471fd1ba969c9c7146e8a34e51df1b9ba69d43246e5348ed1111b8e113ac3146e1ca3a31a91b797a6ec1fc6dca68c12851b6bd79546846d9402ff4f71b5e1ab9c0ec6d5ce64132d1b50737848cc6d0b68bd0bb1b3c136045fc6cd52be506d1b2e900f4d446c9ed25f2b11b20f5abc8c46c6855550951b1331eccd546c3158032ed1b05801d477c6bfab43d0431af7db08c7146bc443db23f1aea5cdfc4346b8e76ff0dd1adcc4f4ca346b5838e72611acf5a4645ec6b077c312531abb3938c3ec6ad150772d71aa6c4ff43546a8071e33551a99783544b46a4abb431791a8c0a594c2c69fad0c324f1a77fbcdc5dc69c4ec5b0e11a63dc0f45b4693ea5d11851a42468cd4e468ee93951611a34f1acc78c68b9337b1491a27a195444c6883b9e902d1a1a4c02c39c684e818f6a11a0d0d6c49a4681990192e319ffcb13482467e4504702f19f26604426c6794a86b05719d7e94f414c67453a5317119cab0e7cc7c670ff0c711919bd62e8c6bc66db9fb50cd19b055b8c1c4668c76e3803199c8994ce7c663d109b17f1988a0dfc89465edfca13351974e6bc431c659f3879421195aad135064651b609520b194069ad43dc64e7d20d1671933646a42ec64b3c6290e519265f7a5104647f5c4b43d19195599448c644b44a914f190c4f6143bc6416e21f0f518ff2c8842ec63e2888710318eb9fc043b46395185950718debe8641dc632d80e713318c4eac95acc62f9e09306f18b7ee414d8462c53f8b11f18aae748c0dc62921c2d18b1897a181447c622ae1d11dd187dcb39c65c61dd744514918641cf9c54c615d74f129f18511d89da24612ac81916d18445ffdc31460f846f70b31837a327c52460c4d411527182ad015c7246091e989125181e191744f4605f22d1075180b06e243646012d4b106b17fe3ce746ec5fdf8f3311717f1837646d45faca97312717e4d323c0ac5f79e5df26517cb7ed0c7c45f147edf07117b87c28cda45eaf699b06b17a58202c59c5e7cc30b48f1798e472cb845e4a4795261178c5a7442fc5e1834571ad177fba6ac28c5de5bc9507d17731648c3345db3168f08d1766816bc7845d80ff15123175a031044d45d4f15213b3174d770bcaac5d1cfd7b1d51740eaac41145ceaa8d122b173465e6cb4c5cb864151011727df05c0d45c8682ed13f171b7482c1dc5c54eaab293170f07fbc4445c2353613bf16f621de44945bbfa8d13b716e9bed1442c5b8daf4d09516dd4870c6dc5b5c1c7905d16d0c0a64e8c5b2a4fe107d16c461eb45dc5ae05ec10f116abe6bcc0dc5a96b5f70c9169954b4cb3c5a4cc82f1af168d1e3e42745a1c097f6fb1680e035426c59eb1bb5115166e7e6bc1a459a16b1314f16623c6bc47c5970ab0731b16561132c2245927405b2751643a39ac95458f64fad221163787ffc97458ad33c711d162535924bfc587bff5d37d1618eaa0c8c4584b9f2d1d9160cd01f465c581ae1071471600ba86443457eac26523b15f4ac2349bc57ba10c10a715e881c643e45789dc610d115dc5d08441c57590e0d26d15d03b18444c5710e7a31e315be4c77c1e456e0a56d33915b23542461456b04c453e515a62166474c56506f6f1eb158e308f427c55f13eab1d315765909552455c181c527b156a472a4304559121db063155e502a41cc556176bf3a11552695a48bc55324edd0f51540a105c3cc54eaa7cb0a11534c483440454a387b51131522f712cc145474092334d15170b75c5ac5444539312f150b1f1844a45414bccf08714ff57c144f453e5ee3f2e114f394cf41d453b6a07105114e1dd8642ec536fce971e514d6079e435c5340591107714ca2e7e43d4531164e919714be862942ac52e2bc8d21114b2ddb042d4529d045358114a16813460c526dc43112b1495955bc72c523efba10d114840b05458c51f8e4bd23b147850a2437451c9e96b0fb146ca84441cc519b40e905d146110654a94516cc5990a1145550864814513e2fd334d1449bdcf41c450f863af13114329148c6d450b3510d2e7142706f248ec50851e7725d141b76cc4a7c5056d9db105140a3fd847f4501205e707d13f9269f41744fcd3b0f0ef13ed8d2ac31c4f9f468d12713e210bfc5744f7145e32c313d696b94b844f43755310d13cb3266c6844f15b10908313bfb7c4c3c44ee81c5d08513aeb089c5fc4ea44e1d24113a34f56c1044e6012b90ad1392534eca9c4e32c3033391386f7b1c3b44dee4c5d2031375db8a422c4dc12615077136ab2b84d1c4d93e1f3067135f57dac3bc4d6694bb0591353f3e3c6644d39259b1dd1348a86243e44d0c3b210ad133d61374b844cded0f52d513320d40c4ac4cb17f651851326ac03c6f44c8422451d1131b70af4ca44c5733370fb1310432d52f44c2a9a51255130505854e744be73b5708b12f4394e497c4bbac0fb13712e93435c2dc4b783b7d15112d87e1640a44b4b9bdd1b312cd6497465c4b1f816316712c2417bc3544af2f48f10f12b7302b475c4ac698c30b912a67b2f4c144a83ef2b115129b728f4f6c4a57d4b748112907f25c8a44a2bdd332d51285558dc3ec49ff32970dd127a3b5ad53449d353bb24f126f4a4f4d8449a6fbd312b12644bf256b4494f5d7b041124e673ac25449238c831f112435f3943d448f785dd1f312385e56c3b448cb8c330c512227387c73c487415ff05f121775a756644847df650b5120c8c9b4714481c6b7322f1201a312c40447dbd29f0e911f17ea0471c47b094cf33b11e6adc3601c4785125b1c311dbdbe049844759de8d3fb11cbae624894471929b315311c0e2124e8446ee080119311b60e3ec67446ad5b8517911a08b5bc874466cd91b1031195d957c3244641e24b065118b1043c3bc4616cbb10df11805da6c7e445ebd58b15b11759514408c45c0f01104d116ae81244ec4595faaf4d9116025c2c2ac456bc5c913b1155a747ca3c454136d5139114b095dc1ac45171b3b2ab11406af6405c44ec40471531135cdf2c38c44c23013129112b3bf144944497b0cb0411120af7ac644446d703f01111160e0a4e6c4443437f163110b824146444418ad751171100e12e424c43ee3c5906710f653ac442c43c42da106510ebbf5ac9c4439a0de909710e15790416443704b8f0f510d6e1a3485c434676e909310cc62274764431c7d991df10c1d758cabc42f2887f3bb10b776b4c56442c975fd39310ad2e06c284428b26592db109d79974f34424c338b0ff108dcb2140fc4222c24f0ad10839be3cefc41f9b09d07d10793e8747d441d0168d0a7106ee267c8fc41a7032b29f1064a6ff45c4417e1b5304d105a55e541c441548e9d0e7105001da48e4412b68ef0d71045b72bc62441023a17051103b6b86c08c40d8e39759d103134bbc46440b077a71bd10270be541944087581d13b101cbd6bc5bc405e55f56bd101273b8494c4035ae651ff10085c9cc2dc400cb19f0290ffe085341dc3fe3dbe11510ff3df49c6b43fbaf0df22d0fe99cf3d1843f9229f12ed0fdf774e552c3f69bac70a50fd56f16c1f43f414a971150fcb3ad643a43f18ae610710fc12d38423c3ef039b733f0fb6f61f43ec3ec7808907d0facc11bd0a43e9f2d651930fa2c371c02c3e76e4b51710f98b3c3c8cc3e4eec5d11b0f8eb3ca453c3e2696b708d0f84ab9353c43dfe7faf0870f7aa6e5c86c3dd6ac310710f70b8bdc1743daee0310cf0f61aded4a643d72fdb90cd0f57b49743f43d4af91d0b30f4db8cbca3c3d22e70f1e50f43ce3c45cc3cfb3b330730f39dd5044dc3cd386796a50f300481cf343cac637f0690f261d45c2ec3c84951b1850f175f57c7ec3c4966ab0db0f0d8b2fca643c2255cf1750f03abeb43843bfb041d1e30ef9de0446a43bd3b37508b0eeff930445c3bac19f30710ee618e2c4d43b84d7031730edc64eec3643b5df9b70950ed28daacabc3b36d8ef07d0ec8db4fc51c3b100eb925f0ebf13c3c39c3ae908c53cb0eb562b7ce6c3ac1f3451010eabac19c8343a9b40814fd0ea1ea804a543a74480b0cb0e983f2ec2a43a4da1690d10e8e9a45426c3a26f7c30250e84e1c6c35c3a007d7d0470e7b4d44468439da06051130e6cfb23419439a0957d07d0e636088441c397a2cab1670e59bc01c2a43940895324f0e4b5abe46cc391a47750590e41dc79468c38f3f18507f0e383862c3a438cddacb0f90e2ea1b2424c38a7c8972930e251ab3c83c388159273590e1ba4afc83c385b55c90590e1210e241943835718b11f0e0884274cb4380f05216c50dfef7f7c2f437e9214915b0df59602c35437c338670ff0dec1ba6c49c379d54ab1950de29886456c3777a1e92e10dd9302c4bbc3751ddb32250dcfb7d44214371969b113b0dc1ac93410c36e109f505b0db393d4c0e436bba50342b0daa38534404369657190cb0da0e32040a4367114071c70d97a7cf483c3639775913b0d89b49dc18436145a931750d807337c8c435ef209d2930d771d99c32435c9e8370b30d6dc91d417c35a4ce6703f0d6486235154357fe2010d10d5b64a7c204355a9d7f0390d5213f644b43535f9bb1970d48e361c6d4351118eb09f0d3fb44eca8c34eccb230f70d368f4640dc34c853ed1510d2d85bf461434a3eeb32150d2459e74f6c347f0d4f22d0d1b40a44464345ac4832450d1227f6c09434364f030950d08f7f3c53c3411c98f23b0cfff5aa489c33ed7f071250cf6e844501c33c98a791ef0cedd483c69c33a540631430ce4c0334cbc338116510ef0cdbbd9f49cc335cfcb30230cd2ac9246ac333897dd0790cc999b0c83c3314df310e10cc0a0fcc07c32dec0570d10cb327a5d42432ba59934370caa07f64b24329688dd1370ca12f9fc2cc3272e80b0270c9841fe414c324f3d2b0b50c8f4d16d004322b77870590c866b4849cc32080f0f2870c7d8735436c31e4144326f0c7494b8e0f431c035e51a30c6ba82f4614319cd2850db0c62c206c1c431796daf1bb0c59e5bd5b3c3155d60129b0c4c9fc6438c3120fe8109b0c43e0f4c21c30fe11f308f0c3b2355c31430db03cb05d0c325f18c3bc30b7e55d1470c2988d0c6e4309460275070c20bccfc24c30601eaf1850c13b2014364303d0dbd1fb0c0ada3f45243008a6b93cb0bfdc687409c2fe5d7110710bf51197c3a42fc2c7d116d0bec5620c4dc2fa006bf0350be3b668c0342f7d9eef08f0bdb196d41042f5a9c590ef0bd2626cc5d42f3858d51d10bc9dc4e42942f1646030c30bc1407441642ef37fed3230bb896b846d42ed133053910baffcb842a42eaedda711b0ba78590c2f42e8d18ed1310b9ef77ec1642e6ad1fd0470b96710b434c2e48ab852410b8ddc4c417c2e2643071350b854a3d444c2e03f9bd2a10b7cc4b2c3cc2de1eaa318b0b744a0d4bb42dc06e512450b6be43ac0dc2d9e9c030810b6372dc47042d7ca91503b0b5b024dc8942d5b6e0d1fd0b52a7cec0a42d39e18b3dd0b4a43adc3fc2d18143b0910b41ca93c3442cf6911d04d0b3969abc2642cd4f7471070b3118acc49c2cb3f1d50710b28ce74459c2c925d5122d0b20650ac1342c70d2a717f0b18028ac6042c4f63832150b0fa5c2c1b42c2e485f0230b07731cc1ac2c0d61451c50aff3891c2d42bec5e8b0650af6fae7c0ec2bcb511d0b10aeeae9ec47c2ba9fefd1970ae659f846142b88ea4b1510ade193cc56c2b67db1d0770ad5e37845242b46e5e31210ac572c8c02c2b057ecb0d10abd43b7c0bc2ae4655f0db0ab5040ac23c2ac3ef3519f0aacf55ec8242aa387b511b0aa4d7cb44f42a82e74b08f0a9c9cd7430c2a6215fb0b30a94844bc2bc2a4196ab0c90a8c4f29477c2a20d30119d0a84303f44142a0084df0e90a7c205341e429e016c304f0a740a39455c29c02d0915b0a6c1299c16429a008812ad0a63f1c2422c297fc79d0150a5bed704884295fdabb05f0a53f575cb6c293f7a0116d0a4bdd3a4b7c291f89350470a43ed84c2b428ffa5811310a3bf34c4cb428dfc3b30d50a33fad3453c28bff57d14f0a2c0689c74c28a02ced14f0a24193148bc2880788f30b0a1c38274464286101f108f0a1447c54654284125150ab0a0c4c35cad42821528f0fb0a047196c50c280218a31db09fc9937452427e28aa903b09f4b1db462c27c2ab1d05709ecc0d4c1d427a349ad05f09e4ec89d33c2784272f14709dd25d0c72c2764b7e707b09d53cb2c7dc274562e906109cd660943942725da2303b09c5931ac3942706890f14509bdb9d5c25426e711d32c309b5e3cac40c26c802351a709ae30a0c3d426a96e5103b09a6823e46d4268a8d650d7099ebde3428c266bc39d1cd0996ff9bc53c264cac0f0d1098f5774c234262e2adf4130983ebb8cf4c260056f706f097c440dc79425e1e94318b09749d244be425c319b306b096cfcbcc41c25a4d92d00b096562d0c6dc2586337d0af095dbbe2c0a42567d9070d109562561c1a4254975bf129094e9568c3ac252b46fb3ab09471b5b40cc250d281f40f093f8a47c58424ef17e11310938040449b424d1088d01f09306b2dc64424b2f1cf07d0928fcd4426c2494b29f02b0921725fc1dc2476e2330590919f127cd14245907310e309128e69c1ac243afaf92ed090b0f23c5dc241d622d05909039bd4c44c23ff9f3b11908fc2a75c40c23e1af530a708f4b33b437423c415431d508ed531cc1dc23a6730308108e5f0c647f42388c70909508de85f8c9ac236b051103d08d71d1dc25c234d58db1cd08cfac77c09c233041e718308c868d8421c2312e3ab04108c106dfc68422f58cf50ef08b9c800484c22d8aa3d07b08b28bd2c08422bba44510708ab2bf043ec229e31f305308a3eec243ec228162b9323089cb09e417c22645ed7021089579dc4194224757f51ed088e4505c1e4222ac3b510908871aba4164220e3dd90e5087fff98c04421f1c5110490878ce09468c21d49f1d0b908719a77407c21b821a904d086a796942fc219b7b2d10708634b62c58c217ee495313085c1594c32c216232e70e70851800544f4213794174e5084a5052cee4211b0a2114b08433599c0d420fe88c3043083c1ec5406c20e2221509708350522414c20c61a3d06d082df764420c20a99f7f05f0826e703467c208d65e5149081fdf3245b4207166690710818d18440742055712906b0811dab4540420394fa9023080ac697c04c201d6fd92210803dbabc6742001d02126107fce51f465c1fe5bce102d07f5fb97438c1fc9e6fb1a907ef0128c5541fae39690a507e82159c1441f92a4fb0ef07ddad6cc7b41f69461b0d507d6d80ec5841f4d633703d07cffddbc10c1f323d791cb07c92001c1b41f16bdbd4af07c24bdb40f41efb5fa359707bb6932c3d41edfdcb905b07b48b62479c1ec4634f16107adba31c1c41ea9755b05907a6ef85c50c1e8e291d04d07a02c42415c1e7326790830799689c40941e58253321d0792a814c2641e3cb20f02f078bd4aa42dc1e21d51f07d078511ab4b441e06df7f187077e616fc2241dec4d0b2690777a52bc0a41dd17d351d30770fefc410c1db6b1c118b076a420bc58c1d9bc6010df076394d741f41d811bd509f075ced40c2e41d667d2d2c107564bed43ac1d4bddc11ab074fa42a41f41d3159b30810749142341fc1d17038b10b07427ab1409c1cef8ce328907388fc3c1ec1cd51bff0190731fff0c1941cbaea1506f072b7214c54c1ca0b4e90e10724da0344fc1c866f2914d071e58d7c59c1c6c0c690bf0717bc29c1941c51ab45183071132e540d41c37a2ef219070aa7ffcae41c1dcb2713f070427fcd04c1c03bdcf26b06fda1fec2941be9ab2345d06f72725c7c41bcfe8bb05306f0d08642841bb64dc331506ea592e4d9c1b9c9a1310306e3fa7340f41b82c5c514906dd800844641b694cc103b06d71a1e44bc1b4fde5160506d0ca47c5241b36525104506ca7ab141341b1d140f02f06c4110441a41b037f8135106bdc150412c1aea346d1e906b76a00c5cc1ad109ed34706b1105442ec1ab79afb0bd06aabf7447141a9e3c9f1f306a46fa445b41a8524fd1b9069e201a46941a6c06270730697d94142bc1a531d9b09306919dd642041a39eefd121068b57fac0741a21228b1fd06853057c3241a08187b07d067ef34f42fc19ef45fd0990678b277457419d666f30f506728b54420c19bdb907123066c54a9c56419a514fd1b706663b5f43dc198c65570ab066002a0430c1973d77b1f90659eef8c734195b6a7f0af0653c7a6444c19430f7714f064dbe17c5e4192ac2e937706479d37c084191223313230641768cc4c418f9c61f0a7063b5e3d494418e1293903b06353a95c31c18c8c0e7093062f25bec52418b00a2b125062912ef46dc189833c302906230f30c01c18804d732b3061d171b420c18686ac10bd06171d8c474c1850797910706112006ca0c18389ee50f7060b2772c53c1820ce33357060534f7caac1808b70925105ff3833450c17f12df51cf05f950f0443c17d95f7516105f360b1c1cc17c1daf310305ed85c7454c17aa26af1e905e789e342b4179259591c105e19e834434177abdd905705dbca09453c1763705321505d5ec0f45b4174bec430a305cd1874c4cc17289fb33ad05c73d1fc86417119bdf1f505c181b142a416fa57632f505bbb588c5cc16e32c353bd05b5ef55410c16cc222704305b0178548cc16b4bf9b00f05aa543fc134169dc2791b705a48b9cc2f41686bb8d123059ebdbdc624166fc9e105705990a1b41341658b3a51c10593598dc49c16420cc106b058dadad42ec162b67dd047058801b441a41614b56308705824ee7418415fdfd09083057cb16ec20415e776ed0e305770a32c2e415d0e4af26105716a4f46ec15ba1081063056bab48c34415a3531d05305660a43431c158cf9b11ab05607c02c1dc1576c0f3095055ae35ac1bc15607f0f05f055546cb4b4c1549f837039054fbb90c2dc1533a24f205054a2053c184151d65a321b05449e21444c150738e3077053f1d2ac28c14f10cfb05b05398a11423414db2519233053404a0c59c14c54ab5081052e8e42c46414af06af04705290c7247cc14997dfd04d0523a1a1c3a41483a1eb071051e1fd1c1cc146da4f91fd0518b00fc1e41457d02919305132f3e420c14421adb1b3050dd900c704142cc70522505087449c30c1416e4f7037050306aa41641401509910d04fd9707465413eb7bb328704f83775c61413d66fe929504f2eff5479413c1242102904ed90f94d3c13ab8d730a104e840ae417413961fb312b04e2e53ec20c1380a2af01b04dd8b7bc114136b89ef02d04d843a640c4135677d501104d30d2741dc1341996502b04cdcea84704132c9c9d47304c8845fca241317f74940504c35e4dc2fc1303059105504be1c4ac13412edc62304304b8c8d3c2e412d8bc3b02d04b39919c04412c3f47f16d04ae6c11455412af97b914704a94c91c25c129ad5012f304a41ab34044128629ab24f049efb8e486c1271aa974610499deb043a4125d2f950290494befec11c1248caaf10d048fa67e45ac123449d70e9048a7db3cb041220000b0a70482e2194a0c120160070c7047dc175492411ece06d0b90478b16fc49411d8b6070ed0473b3d8c33c11c47d231c3046e9aea42ac11b052891c704698fa641f4119c3665135046482ab4394118815b94a3045f87d7c11c1173fc9b23f045a8ade48f4116078a1047045598c9c1a4114c59b31f70450932bc0d411387d59203044bac86c6241124ac4f1fd0446bcc844b411111c630950441d74041d410fda55f01d043cf417c1cc10e9d28f14d0437fbe94d4c10d5ec29085043305a1c66c10c2630703b042e2dc7412410af17a33eb042953d7426c109b904d01104247233c1c410880f9b293041f95b2c44c1074b3cf041041ac3f5c1f4106136770ad0415f1b9c0b4104dfed714f041111a042ac103abf45053040c4b0ac4cc1027a31517f0407856ec4e4101495032810402c086c0e4100171810c503fdeeef42f40fee666303703f93875c89c0fdb56a12bf03f47993c4ac0fc86a6508103efb939c9440fb57c3f0bd03eb112a44240fa2d76f07b03e66049476c0f904af921303e1bea14a4c0f7d82e328b03dd0014c2b40f6ac26d47303d85d7cc1c40f583b5f17f03d3b51ac3ac0f4586db0c903cf073e42040f32b93f07703ca5e5646c40f2071e514d03c5d29bc7ec0f0e05630f503c13e51423c0efbb29f02b03bca157415c0ee95c9d0f103b815d846840ed755050cf03b38c5f42a40ec52fbf0ff03aeffa244f40eb2d2652e303aa6d19441c0ea076072e703a5de45428c0e8e5f3f48d03a15b47d16c0e7c4e2f2ef039cd741417c0e6a636130d03985142c0840e58608b0150393e3af43d40e468eff171038f66ca44d40e3488c9151038ae2e448240e2298390a9038677a243a40e10daa50710381fa6f49cc0dfef8ad01b037d825743e40ded353d05b037919fb404c0ddb9aed0a50374b5dcc32c0dca4de710903705fdc40ec0db8c58703f036c054ac1bc0da75ec30830367af9bc2240d95ec4710d03635104cc540d8460030df035eea6641c40d7302210bf035a9b65429c0d61efb10cb035652f4c0bc0d50ccd9065035214f1cb940d3fa2ab0d7034dcc4dc77c0d2e9f4b09703497f4ec20c0d1d774713503454000c09c0d0c44190ad0340f874c1940cfb64a3011033cb425c1240cea595718303387ddd424c0cd98e532090334497a42240cc8c07703503300e56c4a40cb811fd035032be26e46dc0ca721bd0690327af0241fc0c9659f30f303238000c0d40c85d50f16d031f6681cb540c75448117b031b4eddc1d40c64d4f702903172493c2cc0c54773f013031307e045e40c43e1871cb030ee43ec1a40c335e81045030ac54840ac0c22e9f51fd0306b126c2840c1281371a5030293b946540c02571121d02fe9130c2440bf2031f22102fa860bc1c40be20cb304102f68108c69c0bd1dc1701b02f26ea6c3140bc1b5db09502ee6c5745e40bb1be4909b02ea661f404c0ba1c60d03b02e67440c7640b91c99736902e26895c1c40b81af2b1b702de783cc73c0b7222d108102da8d27c1940b62545b08702d6979fc59c0b5290a90f102d2a791c4bc0b42cd3d0c502cebe90c2240b333a9508902cadac0c9ec0b23c8f116702c701fb430c0b14293d03f02c32183c1e40b04a6df0f102bf4351cd7c0af543f104102bb64c1c2ac0ae5c34d0a102b77802c4540ad63c9f03b02b3a65f44d40ac6f27f08d02afcf21454c0ab7b82922702ac0859c1e40aa85a971a702a8290fc13c0a9928810ad02a46029431c0a89cf7d07702a08c5c423c0a7aa77d08f029cceb1c3340a6ba8a7053029903a0457c0a5ca74113b0295426cc6240a4da44711702918917c8ac0a3eb07717b028ddb444b7c0a30197707b028a2936ca340a214c5307d02867374c0cc0a126ce71bb0282bffcc20c0a039723063027f0aad43bc09f4e4511cb027b6731c7f409e656c703b0277bfcf427c09d7bdb318b02741d14c3e409c93f31185027083a043ec09baca1b047026ce846c35409ac5ac90c702694bbf40a4099dec5f1990265aa3141d4098f5bcd0510262142d4d1c0981111b331025e8021cbd40972d7ff06f025af1f649140964954902902575d8c47f4095644691310253ce22433c0948494508b02504f8dc20c093a47a117b024cd28b4234092c49cd155024951cdc24c091e54490450245d57947dc091068c705302426233424c0902b5a9255023ef689405c08f4e665053023b7993c7a408e6f3c305f0237fde942bc08d92105129023493e5c59c08cb63491d902312619423c08bddd3705f022db8efcd1408b0249905d022a5e43c5b408a2a8b906b0226ffa0c19c089514e30dd02239cdfc56c088794892a102203a054454087a2b33035021cdc90c52c086cb92b04502198488c0cc085f6087101021629dc41040851ff9f18f0212ded94ffc0844e2a7165020f9704c45c0837caf90c7020c43074924082a7e4d08f0208f4b9ca64081d4f8d09b0205b19641540810354519102026f0546dc08033c5112901ff3a7c42c407f6512704501fbf3a9c23c07e96dbd1fb01f8ba21467407dc53610b701f57786c95c07cf77f10b301f24b01c0dc07c2acaf04f01ef1145c80c07b5fb070e901ebdd07c0d407a923992ad01e8b376c254079c90f901501e5939145e4078ff6f55d301e2699d46f40783589106d01df45a8c1240776ba1b1db01dc1fd7cb9c076a43ad1bb01d90084c1fc075deacd0a701d5f729c4740751a98314f01d2db1d47dc07454f8913501cfcd0150540739132715301ccbb4dc474072cde8520701c9b960428c0720c0cb06301c6b26a413c0714920915b01c39e26c0cc070871d110d01c09d27c94406fc8daf00d01bd9c515a3406f0541f04d01ba9513440c06e456e702301b79783c07406d884e322f01b4a392445c06cca60302d01b1aa49c08c06c0cd6d36501aeb40c480406b4fd8105101abc021c60c06a92a930ad01a8cae248f4069d2b4d19101a5d480c914069178ff10701a2f31a47240686003f02d01a01856c224067a922713d019d2de342cc066f0755263019a48dbc31406637d510b10197712f40ec065803570ef019497e446a4064cb1272330191bf7a411c06410c5d2b1018ee151c5240635e033053018c10b041a4062a83b308f01893cc4cbe4061f7cc301101867c0b41b4061484c93370183b864c1ec06095a0d1550180ed50c40405fe3b37081017e285fc1d405f301e5141017b5eddc1f405e809e303b0178a485414405dd1b7b12d0175e62542fc05d20bb7089017327aa402405c72b4b12501706bfe423c05bc5e4d031016db3d3ca1c05b163ff057016b01f6c1ac05a6b76d03b0168517f40c4059be74317f0165aa6b4884059150f31b90162f9a3c91c0586ad290a30160561f4854057c2633031015db1a0c22405719d3b1ef015b138144340567117508901587d9cc164055ccee50f10155e748c0d4055259c50a70153491442fc0547f23b1fd0150b39444c4053dabdd1a1014e20b8cd140533686f1b5014b92cdc3fc05291a8b065014902fac13c051ed7f705f01467c0347340514e53510d0143f9a8cc54050ad6811a70141701d413c0500e85f13b013efbf4420c04f6faf907f013c82ccc80c04ed0da70af013a07ecc5ec04e31727099013786dbc09404d918511c301350fee4b8c04cf64b171101329ddbc57404c5bba92b701303465c32404bbe1bf15b012dbf02c1f404b23255047012b5717423c04a8808b3030128f2a8c034049ee7d110101268435c24c049538e308101241ef0c33c048bc1d905f0121c179408c0482658d029011f74c4c31404791de5087011d197d407c046fb58d175011abc1742e404663d87389011865c144cc045ceb6702101160d21461404537a812ab0113b8284384044a4009061011167a6c1fc04411cbb17b010f289fc27c04380c37141010ce136c42c042ee951161010a8e874b9c0425bac904d0108524d434c041cd1010e50106120c411c0413f43103d0103e0a1c4cc040b16f103501019e44414c0402129509f00ff61aa420c03f926930b100fd3423c2ec03f06fef1a100fb0ad6c61403e7ae3116100f8d4fc408c03defba702f00f6a83a410c03d653d109b00f483ecc1f403cdbd9f00b00f253d8c19403c50ea512500f03179c13403bca53912500ee1476c56c03b4160901700ebffa5ca9403abb8d302900e9d709c1b403a3368506d00e7cb62417c039b0f1708300e5b78743fc0392b3e102b00e3a3ac44ac038a5c9901b00e184acc1bc0381f24d0df00df6e8fc2a40379847304300dd539042e403714e3b02f00db528d404403693f8f06700d951eec19403613c6107300d758e841dc03591e5906500d549a4440c0351224f08900d34e2444340349221b04100d14d13c17c0341391b0b900cf523dc27c03395b1b03500cd5b8fc08c03318cb504500cb721dc6e40329e08116500c9823b41f403223c5520900c790f6c1c4031a773103b00c5aac046ac0312cdaf01f00c3c34640fc030b490700900c1dbf9c36403039b5d0bd00bff4a6c32402fbff6f08f00be14ebc7b402f496c502900bc367a40a402ed209714f00ba5834c86c02e59d0f04700b87b3943b402de3b6f09500b6a15c420c02d6ba590a700b4c5aac12c02cf668922700b2f5b0c55c02c841a706f00b13376c04402c127eb1c700af6285c34c02ba048916100ad9a4246a402b2d27900b00abcb9b441402abb60902d00aa0dc7c67402a4bd0905900a84aca4074029db23120500a68ed7437c0296d2e706d00a4d086c09c028fd13709900a3137ac97c0288e6870dd00a1621cc1f402822e49119009fa96642d4027b42c9041009df95ac80402748b652a7009c47a146e4026dca510d1009a99d741440267195701d0098f458432c02606545259009745cac05c0259c63f0670095a131c18c0253459915d0093fdb140ec024cc7ed09b00925e4545240246326f0b90090bbc644d4023fa8a1019008f1d5ec03c02392fc313f008d841dc12c02330149157008bf349c80c022c99cf183008a604e427402264a7d1790088c70741d4022001e907700873823c2040219b87b03b0085acd742f40213aa530b5008425e447bc020d8a490db00829d1dc30402076395215008113f04144020147e9045007f9362456c01fb43cf045007e0e20c11401f547dd12d007c96b7404c01ef705b125007b2542c18c01e9a7e91a30079a4be46bc01e3977305900782d83c39c01ddceb30270076bd44479c01d811ef0bb00754d1a452401d254031490073e036468c01cc9ac303b00727792c2c401c7208109f0071133f41ac01c17ac3229006fac094f1c01bbf21f00d006e4c0742ac01b65ce30f1006ceb88c37c01b0f1cd0f9006b84ddce6c01ab6ba929d006a2c7b40d401a5ef6104f0068cc29405c01a080df0e7006777124264019b1c6300500661fa141240195e0d50390064d1b2c56c0190a29318700637d1a4044018b66ef4d1006231b2c33c01863f8503d0060e6d2c4dc0180fc7303f005f98f3c47c017bc741105005e50c341140176b8d3233005d08c6c31c017199e305b005bc3eec7f4016caa1d05d005a8ba440cc0167b417251005950ea46140162c3411b1005816e7daf4015defaf0410056e036428c01592cf90610055add1c3f40154459109b005474ef428c014f77eb02d00534586c054014ac5d722500521a844bbc014613c51370050eb8741a401415d9d0e3004fc094c2cc013cbcdf1af004e9a5d4314013818af011004d727940a4013389df04f004c5007420c012f0d91093004b38bcc0fc012a9f750d1004a1a8bc1c4012617f50f90048f68447440121b72d0650047da564194011d39890930046c5ba47ac0118fd270530045b591c2740114c2632930044a80d44940110857f03b00439719462c010c4c390790042892c424c01081c6f109004185a642440104020114500407f5c443c00fff551035003f7a2cc1ec00fbe05707b003e74d1481c00f7ba3f095003d6e1b45ec00f3b2f111f003c6cdb41ac00efc3e3021003b769c4cbc00ebeea51ad003a7e7ec0ec00e8063102b00397e83c63400e41aed2ff00388be8c03c00e03a4f08f00379224417c00dc67ef1050036a10bc1bc00d8b30b04d0035b57dc0ec00d4f5911290034c8c1c19400d146d90d70033ddf8421c00cda7b51030032f383461400ca150d0cb0032133f459c00c67c0911100312b11c2cc00c2e7810fb003049b2c15400bf784b023002f6d90431400bbfced065002e9050424c00b894ef1e5002db90e468c00b539a5053002ce139c0a400b1d6c90bd002c0fa0456c00ae989b183002b3cb6419c00ab3185229002a6512c13400a7f7b30c5002999c8c3ec00a4bd0b03f0028cbc3407400a1a56b0330028026c4134009e76fd04900273a43c074009b5fd91e500267628c244009852890bd0025b187c19c009540ef07f0024ee5444fc009233a50bf00242c2341dc008f2baf1cd00236ac4c9d4008c368f01b0022b1ec44ac00894f9d0330021f955c41400866fe30b900214393c9840083a6790590020908f40ec0080e9931e3001fdf83c58c007e1a270b9001f2da44314007b525d185001e7bf045840078982f07b001dce90c32c0075e8810b3001d27b9456400734fe3187001c8053c4840070aa0513b001bd91bc44c006e25bf2bb001b3886c5c4006b961d07d001a971b40c40069281f1530019fcb040740066aaf503500195c0f433400643a030f10018bd7940c40061cb11177001825534164005f7e7b02f00179118428c005d1edd0290016fea0c164005ad32b04d00166ce1432c00587ccf0c10015d5aac2e400564a1f11100154a8cc0ec00540f170b30014bce044dc0051e51b1bd00142e5e4484004fb4f70530013a6b3411c004d8bcb06f0013208a44e4004b7a5720700129eb547240049728b0d100121a74432c00476bcd0ad00119d0ac13400457ac508500112262caec004393090290010a50dc41c0041a9cd0a700102df2420c003fbdc7037000fb11f417c003dd3830a5000f39e442fc003bfdf703d000ec6d74574003a2dd3095000e554c42540038777f1eb000de46c40940036b2d9017000d755ac1ec0034f885097000d08f5c0dc003358430c1000ca0fc40ac0031a9330d1000c33c5c1f400300d430b3000bcfaf42f4002e77850cf000b6cf5c2cc002ce7bd0df000b0803476c002b609d0bb000aa90840e40029e30f08f000a49b3491c0028661910f0009eb8a414c0026f9e10630009926d41dc002590b10cb00093a564134002436cb0cf0008e348c0cc0022e01303500088c4a41cc002186f90dd00083774c14c002037470c50007e346c16c001ef2f9059000796ec432c001dbced037000746dbc1dc001c83170350006fac3c084001b5c710590006b1514144001a30cb0c90006681dc0cc0019141302b0006212241940017fe430830005dd7442440016eacd053000598d5c2840015dea303f0005565642bc0014da8507d0005155ac2fc0013de0d03d0004d7e243140012e43700500049bb4414c0011fbbd0ab00046312c764001115f905f00042950c41c00102fa10230003f115c064000f5b1f0470003bc3d4284000e8483011000386bcc514000dbaf7017000355e1417c000cf1c109b00032440428c000c2d230ef0002f485c0bc000b749d1190002c6284204000ac2eb0f500029c45c56c000a1abb0410002719b414c0009721305900024925c0cc0008d6bb1bb000221d040ec0008392f0950001fa4bc15c0007a5ed0470001d782c4dc000719b90590001b4bd41ac000692c510f0001936640dc00060e570c5000174c44204000595cf05f000156bcc21400051c7d03b00013a14c3a40004af4b01700011e3ac26c000441c506b000103ea45b40003ddef0650000ec4f40ac000380ab0390000d545437c0003248f0b30000bed241e40002d2c304f0000aa66c184000284db077000097fac24c000239ef0a50000859b44740001f6ab06b00007567c07c0001b5e105f0000658dc0a400017b0f02b00005816c11c000146a103500004b3dc0a4000113dd06100003f5540740000e819019000034fac10c0000bff300b00002b9340e400009c9d0af000022f6409400007e0505500001ba4c134000060cd01d00001537c2040000496306f00000fc3403c0000357d01100000ba14134000025bd02f000007d2c01c000018d104d000004d3c07c00000f4700b000002d440440000080f00d0000016640a40000036d0250000007f408c000000f101900000014c0340000001100100000000c00400000001
private def counts : ℕ := 0x7bf54d03dfaa5c1d32b140e9958a06ad46f8356a378168f8320b47c1905996c482ccb62015b3fda0ad9fed03f6a2301fb51180f31e960798f49037e69c01bf34dc0dc0fa606e07d2036cf1881b678c40d4462406a23100329f9f0194fcf00c97d28064be94032582f0192c1740c15158060a8ac02f8382817c1c140bc6eaa05e375402d6d45016b6a240b32fda05997ed02caa75816553a40b1b9d4058dcea02b7f61815bfb0c0ad795e056bcaf02b57ba015abdc40ab36660559b3302a5e780152f3bc0a8f8560547c2b029e3dc014f1ee00a626920531348028dca08146e5000a060160503009027e5b9013f2dc809e9c7e04f4e3d0275c03013ae01009d3e1c04e9f0c0274948013a4a3c09d0bb404e85d9026a15581350aac09a6cc604d366302695168134a8b0098c8ea04c64740260d5501306aa8097732004bb98f025b808012dc0400961d8804b0ec20257b09012bd848095a33404ad1990255075012a83a8095110604a88810253e218129f10c094e00c04a7005024e9cd01274e68091f6e0048fb6f0243bce0121de70090318004818bf02400498120024c08fb9f6047dcfb0235b0f011ad87408d25dc04692ee0233dd88119eec008cc7cc04663e60232be701195f3408c8074046403a022df6a0116fb5008b388e0459c4702248ae8112456c0873f000439f7f0218540810c2a04085e764042f3b102151e3810a8f1c084d6ae0426b560212a38010951bc08437160421b8a02108120108408c083f37e041f9bd020ec23010761180833fc60419fe1020b38681059c3008273f804139fc02070080103803c081936a040c9b50203d9c8101ecdc080b35804059a90200b4301005a0807f7b4c03fbda401fb26500fd932807e5a8803f2d4401f805f80fc02fc07dd58403eeac001f64a800fb253c07d3ad003e9d6801f2dca80f96e5407c070403e038201ee12580f7092c07b593803dac9c01ecb7a00f65bc807a549603d2a4b01e7a2080f3d104079a75603cd3ab01e5eea00f2f750078f9dc03c7cee01e28b400f145a0078777403c3bb801e188500f0c428077f64c03bfb2501ded5e80ef6af0077a03003bd01701dc80f80ee407c0770a7e03b853e01da80400ed40200764aae03b255701d82d000ec1680075f60803afb0301d62e000eb1700074ccf003a667701d2dd980e96ec80740fd003a07e801cfecf80e7f678073d0dc039e86d01ce9dc80e74ee40735368039a9b401cc4e100e62708072e908039748301ca55700e52ab80728092039404901c5c0380e2e01c0715b0e038ad8601c2d8700e16c38070a16603850b301c1dfa00e0efcc06fe6d0037f36801bf49700dfa4b406f05f803782fc01ba2c880dd163c06e61d403730ea01b933480dc999806e2422037121001b745f80dba2f806d06d2036836701b3c8e80d9e47406cc9ba03664dc01b2d6680d96b3406c5048036282201aeba200d75d1006b9a84035cd4201ae19900d70cc006b7254035b92a01ab42200d5a10806abca60355e5101a872380d4391c069f414034fa0a01a68e000d347000697baa034bdd501a45f780d22fb0068b4360345a1a01a282700d141380683ce80341e7401a0a3180d0518c068016603400b3019f18b00cf8c50067b1f4033d8f8019d8a380cec51c0673aac0339d56019c9b580ce4dac066ff820337fbf019b60a00cdb050066c4b40336257019ac4000cd6200066623a033311d01993b780cc9dbc06600d0033006701967dc00cb3ee00653cd80329e6a0194a4780ca523c064ee04032770101931b400c98d9c0649f3a0324f9b0190f7b80c87bd806417680320bb2019011300c80894063f0ac031f856018e8ca80c746500636962031b4b0018d57280c6ab94062e19803170cc018a4f700c527b4062469e031234d018880500c44028061e6d2030f368018667480c3339c060db4c0306da60182d3900c169c006069060303483018157e00c0abe80604336030219a0180c1c80c060e40601d1c0300e8d017f8f980bfc7cc05faba002fd5cf017e15300bf0a9805f5f8002fafbf017ce7280be739405f140c02f8a06017bb8f80bddc7c05ec86a02f6435017a3e400bd1f2005e7c6c02f3e3601790fc00bc87e005dd32c02ee9950174f4780ba7a3c05d179402e8bca017413c80ba09e405cbb0c02e5d86017177700b8bbb805c392e02e1c97017051900b828c805bdd2802dee94016f2b400b7959c05ba57c02dd2be016e01880b700c005b492e02da497016c46480b6232405aec7202d7639016b1e300b58f1405a6c1c02d360e016967600b4b3ac05a47d802d23ec0168d7600b46bb0059feea02cff750165f9700b2fcb40595a2402cad110163b3a80b1d9d4058dab402c6d580162d9580b16cac0586dc402c36e001616ce00b0b67005836f202c1b78016093c80b049e4057954c02bcaa5015e0c280af06140574da602ba6d3015ca7f00ae53f8057177802b8bbc015bcfa80ade7d4056d00a02b6804015af8b80ad7c5c0569a0c02b4d06015a22580ad112c0561cdc02b0e6d01582c100ac1608055f93a02afc9d01579d300abce980559fde02acfee0155a9280aad49405546c002aa3600154d3980aa69c805523b202a91d90153fee80a9ff74054ee0602a7702015372b80a9b95c054cb1002a658801529f100a94f88054967802a4b3c015213200a90990054732602a3992015185a80a8c2d40543e4202a1f210150b2300a85910053f83c029fc1d014ec6980a763480539faa029cfd5014daa800a6d54005325260299293014c4f700a627b4052f03e029781e014b7b980a5bdcc052cd9c02966ce014aadb00a556d005299fc0294cfe014a22380a5111c052658802932c401490ab80a4855405220d6029106b01483da00a41ed0051c9fa028e4fd0146e2380a3711c051a6b0028d357014612800a309400517322028b990014588280a2c41405150bc028a85c0144fc680a27e2c0511bf40288df901442b080a21584050f93a0287c9c01439ff00a1cff8050c55802862aa0142d0500a16828050925a028492d0141bf000a0df800504d0c02826860140f0400a078200502af8028157b01401fd00a00fe004ff716027fb8b013e403809f201804f6e00027b700013d71f009eb8f804f4b6c027a5b6013ca61009e530804f18a80278c53013c1eb809e0f5c04ef6ee0277b77013b97f809dcbfc04e9134027489a013a019009d00c804e6fde02737ee0139798009cbcc004e4d6a02726b50138f32009c798c04e2bda02715ed01386be809c35f404df900026fc7f0136515009b28a804d8388026c1c40135cb4809ae5a404d409c026a04e0134c00009a600004d0eb4026875a0133f708099fb8404cdc2e0266e1701332e98099974c04cbab80265d5b01319c88098ce4404c56820262b40013114800988a3c04c34b80261a5c01308ff009847f804c02aa0260154012f8718097c38c04bd130025e897012f0218097810c04b9f18025cf8c012e3a780971d3c04b4c9e025a64d012cf1e009678f004b2c0a0259605012c6e1009636fc04b0b5602585aa012be970095f4b804ae9f602574fb012b24a0095924c04ab8700255c37012a9ef80954f7804a86ca02543650129d820094ec1004a65de02532ee01295630094ab1804a44ca025226301288e680944734049f306024f981012748f0093a470049c21a024e10d0126428009321400498012024c0090125c100092e0800494fce024a7e60124bd280925e940490eee02487770123fba8091fdd0048ee9c024774d0122f4d00917a680488c0202446000121efe0090f7f00485bc60242de201212d6809096b40481ad80240d6b011fec3008ff618047da0c023ed06011ea85008f54240479a4a023cd25011e2a4808f151c0477a50023bd28011da8a808ed4500475a2e023ad17011d26e808e937404729de02394ef011c67b008e33d80470a220238510011be89808df440046ea3a023751d011b692008db4900469aa40234d52011a2ae808d15700467ada0233d6c0118aa8008c55400461ab40230d5a01182b0008c1580045faf0022fd7801176ce808bb674045caae022e5570116e91808b7488045aa6a022d53501162b5808b15ac0456b1a022b58c01152e3808a971c0452c16022960b011374a8089ba54044ccee02266770112b7480895ba40447f100223f880111bca8088de500445f6c0222fb5011140d0088a06804440d4022206a011049f808824fc04403120220189010fcd68087e6b4043e3d6021f1eb010f4f68087a7b4043c482021e241010ed1e008768f0043a4ca021d264010e54f00872a7004375dc021baee010d9978086ccb804356ea021ab75010d1dd80868eec04337a00219bcf010c6298086314c042da680216d34010a732808539940428d4c02146a60109ba60084dd300425f500212fa801093f680849fb4042400c02120060108c2c80846160042212802110930108498808424c404202fe021017f0107cf30083e798041e4d4020f269010756a0083ab50041c69e020e34f0106ddb80836ed804188c0020c4600105e600082f2f80416a74020b53a01056d20082b68c0413ca80209e52010400480820024040f0bc020785e010384f0081c278040d25202069270102cee80816770040a4700205238010254800812a40040862802043140101dbd8080edec040678402033c201016170080b0b80402ae6020157301006f7008037b80400ce4020067200fff73007ffb9803fee9401ff74900ff7e9807fbf4c03fc10401fe08200fe8c2807f461403f75d201fbae900fd9b3807ecd9803f480e01fa40600fce48807e724403f29f801f94fc00fc6cb807e365403f0c2201f861000fbf60007dfb0003eeed201f776900fb7f7007dbfb403ed0da01f686c00f99f2007ccf8c03e58b001f2c5700f9269007c934403e3b2801f1d9400f8b19007c58c403e1d3c01f0e9d00f83a6007c1d2c03dffc401effe200f713e007b89f003da76c01ed3b600f6625807b312403d89aa01ec4d400f5eb1007af58803d6c0e01eb60600f5755007abaa803d4e7201ea73800f44d2807a269003d04dc01e826d00f3d9a0079ecd003ce74a01e73a500f2b16807958b403c9d9401e4ec900f23c800791e3c03c805401e402a00f1c990078e4c803c551401e2a8a00f119100788c8803c373801e1b9a00f0a208078510003c0b9c01e05ce00eff360077f9b003bee6801df73300ef4488077a24403bc28801de14300eed030077681803ba56a01dd2b500ee1ec00770f6003b797c01dbcbd00edabc0076d5dc03b5cb401dae5900ed0018076800403b319601d98cb00ec8ba007645d003b143a01d8a1c00ebdfb8075efdc03ae90401d748200eb69a8075b4d003acbd601d65ea00eabc800755e4003aa07001d503800ea47d007523dc03a838401d41c200e9d3e8074e9f003a669c01d334e00e9279007493c803a3bda01d1deb00e8b7200745b9003a1f6401d0fb200e843a807421d4039f42401cfa0f00e75ec0073af60039c91401ce48900e6ecd00737668039909601cc84b00e56030072b0140393bc201c9de100e4b6080725b040391f4a01c8fa500e445b007222d4038e78c01c73c500e36510071b280038cb1a01c658b00e2f4d00717a68038aed001c576800e24c38071261c038770801c3b8400e1a460070d2300385af401c2d7a00e1318007098c00383e4c01c1f2500e0c0f8070607c038147201c0a3800e018c80700c60037f80c01bfc0500df6ef006fb778037bfca01bdfe500dec78806f63c0037a42001bd20f00de596806f2cb403788d001bc46700ddedf806ef6f80376d8001bb6c000dd7c7806ebe38037510201ba88100dcd5c006e6adc037276601b93b300dc2dc806e16e0036fd9e01b7ece00dbbee806ddf74036e1d401b70ea00db504806da824036c5e401b62f100dae16806d70b4036aa6801b553400da3d0006d1e8003681a001b40d000d9ced006ce76403665c001b32e000d95f0806caf780364a4601b252300d8f32806c799003620e601b107300d84c9006c2644036055001b02a700d7de7806bef3c035e9a801af4d400d770d806bb86c035ce5801ae72c00d7022806b8114035b2b201ad95800d692d806b4968035971e01acb8f00d6254006b12a00357ba001abdd000d5b8e006adc7003560e401ab07200d54c4806aa620035459401aa2c800d4e0d806a706c0351ce601a8e7300d43e0806a1f0403501b201a80d800d398e8069cc70034d91801a6c8c00d32fa806997d4034be3a01a5f1d00d2c36006961b003495c601a4ae100d220f806910780347a8801a3d4300d17c68068be34034372601a1b9300d0708806838440340e9601a074a00d004d00680268033f3fe019f9ff00cf9a90067cd48033d964019ecb200cf2ff806797fc033bec2019df6100cec4500676224033a378019d1bc00ce58680672c300338870019c43700cdeba8066f5d40336094019b04a00cd16600668b3003337ec0199bf600ccaa98066554c0331cea0198e7400cc3df00661ef8033028e019814700cbd620065eb10032daba0196d5d00cb36980659b44032b2c6019596300ca96f00654b780328b5e01945af00c9f798064fbc4032637c01931be00c924900649244032211c019108d00c850d00642864032076601903b300c7e790063f3c8031ecb4018f65a00c77d50063bea8031d29a018e94b00c718300638c18031b906018dc8300c6af6806357b00319eb0018cf5800c6456806322b40318410018c20800c5a688062d3400315d1a018ae8c00c53ec80629f640312918018948c00c470f8062387c0310f4a01887a400c408c80620464030f4ac0187a5500c39e08061cf00030dabe0186d5f00c304680618234030a710018538800c234580611a28030802c018401600c164a8060b254030407a018203d00c0d0500606828030274a01813a300c06a4006035200300de201806f100c00408060020402ff426017fa1300bf9c0005fcdf402fda5a017ed2d00bf351005f9a8802fc0e2017e07100be9d3005f4e9402f9a6e017cd3700be351005f1a8402f808a017c04500bdcf5805ee7a802f66fa017b37b00bd68c005eb46002f4d4c017a6a600bc9cc005e4e6002f1ab60178d5900bc057005e02b802ee810017740600bb6c0805db60402ece4a017672400bb073805d839c02eb4fe0175a7f00baa34005d519c02e9c3e0174e1e00ba3d2805d1e9402e82a0017415000b9d82005cec1002e693a017349d00b972e005cb97002e5010017280800b90e3005c871802e36d40171b6900b8a90805c548402e1df00170ef700b845a005c22d002e048c017024600b7df4805befa402deb70016f5b700b77ba805bbdd402dd264016e93200b7180005b8c0002db966016dcb300b6b38005b59bc02da098016d04b00b5eaf005af57402d6e16016b70b00b586d005ac36802d550a016aa8500b5210005a908002d3ba20169dd100b4bb8005a5dbc02d2278016913c00b459f005a2cf802cfd940167eca00b394d8059ca6802cd8a20166c5100b300c8059806402cb3b001659d700b29c980594e4c02c9b080164d8400b23cb80591e5402c82b8016415c00b1a8e0058d47002c5d8e0162ec700b14518058a28c02c4534016229a00b0e540058729802c205e016102f00b04fa005827cc02c07a401603d100afedc0057f6e002be2c2015f16100af5a80057ad4002bca70015e53600aef9380577c9c02bb274015d93a00ae98d80574c6802b99fc015ccfd00ae37e00571bf002b81d6015c0eb00add790056ebc802b6982015b4bf00ad7550056baa802b5184015a8c200ad15580568aac02b39060159c8200acb38805659c402b14a80158a5400ac2468056123402afce80157e7400abc390055e1bc02ae49c015724e00ab62d8055b16c02ab4f00155a7700aaa480055524002a8536015429b00a9e3d0054f1e802a6d18015368b00a982c0054c16002a54740152a3900a9237805491b802a3cfa0151e7d00a8c438054621802a259e01512cf00a835000541a8002a015401500aa00a7d558053eaa8029ddc0014eee000a74930053a494029c62a014e31500a6e95805374ac029ae8a014d74400a68a70053453802996d2014cb6900a62c6005316300297f46014bfa300a5ce98052e74802967e2014b3f100a54078052a03c0294468014a23300a4e0f005270740292c5e014962f00a4819005240c802914b60148a5b00a425d805212ec028fdba0147edd00a3c8c8051e464028daba0146d5d00a33ba00519dc4028c2ce014616700a2dcb80516e58028abb001455d800a2504805128200288866014443300a1f210050f90402870b4014385a00a19468050ca34028594c0142ca600a137180509b8c028421c014210e00a0da280506d100282b5401415aa00a07fb00503fd402808b40140459009fc3d804fe1ec027e5a6013f2d2009f680804fb400027ce7e013e73f009f0cd004f8668027b790013dbc7009e849004f42480279664013cb30009dfe1804eff0c02773d0013b9e8009d9fb004ecfd80275c72013ae39009d440804ea2000274558013a2ac009ce7f004e73f40272ea2013974f009c8d8004e46bc02717ca0138be5009c31c804e18e40270120013808f009bab3004dd598026df8a0136fc3009b4fd804da7ec026bd940135eca009ac92004d6490026a7260135393009a6ed804d376c02684f201342790099e60804cf3040266e90013374800998c8004cc640026579a0132bcd009931a004c98d002640d001320680098d79804c6bcc0262a8e013154700987da804c3ed0026141c0130a0e0098234004c11a0025fd82012fec00097c6f804be378025e6c2012f36100976d4804bb6a0025cfd8012e7ec0097137804b89b8025b9ca012dce50096bad004b5d68025a3b2012d1d90096634004b31a002582c0012c15f0095ddf804aeefc0256c7a012b63c0095864804ac3240254b94012a5c9009502d004a816802535b80129adc0094aac804a55640251fc00128fe00094519804a28cc025096401284b20093f920049fc90024f35201279a8009372e8049b974024d19201268c9009319080498c80024bb580125daa0092c2100496108024a59a01252cc009269d804934ec0248f6c01247b6009211a004908d002479800123cbf0091b870048dc340246320012319000915fa0048afd002437280121b940090b278048593c024214601210a3009059080482c800240b3a012059c009000980480048023f544011faa1008f52d8047a968023c9f4011e4f9008efb100477d88023b434011da19008ea55804752a80239e4e011cf27008e4e9004727480237e26011bf13008dcd10046e6880236888011b444008d77b8046bbd8023533a011a99a008d2138046909c0233d900119ec8008ca00804650040231d260118e93008c49c804624e402307d401183e7008bf3d0045f9e8022e8040117402008b4920045a488022c7c401163e2008af5200457a90022b2640115932008a9fd00454fe80229d960114ecb008a4bd804525ec022885001144280089f6c8044fb64022731001139880089a160044d0b00225de00112ef000894da0044a6cc02248fa011247d0088f9400447c9c022337601119bb0088a40804452000221ec80110f64008850d8044286c0220a1a011050d0087fd50043fea8021f53e010fa9f0087ab48043d5a4021e000010f000008755e8043aaf4021caf6010e57b008702480438124021b640010db1e0086af9804357c8021a110010d088008658d00432c680218bda010c5ed00860528043029402176b0010bb570085b0c8042d8640216218010b10c00855f50042afa80214d58010a6ac00850b38042859c021385a0109c2d0084b6880425b440212336010919b0084634804231a00210e700108738008410b00420854020f9e60107cf20083be60041df30020dae00106d70008340f8041a078020bbd80105dec0082c5e004162f0020a74e01053a7008274400413a200209284010493f008221f004110f40207e640103f320081d000040e80002069fa01034fc00817f58040bfac02055460102aa200812c380409618020410e01020870080db700406db80202c880101643008088b0040445802018120100c09008036980401b4c020035601001ab007fe73003ff39801fefee00ff7f7007f96f803fcb7801fdb5800fedab007f445003fa22801fc72a00fe394007ef44803f7a1c01fb31800fd98b007ea55003f52a401f9f0800fcf84007e524803f292401f8a8a00fc545007e02f803f017c01f768800fbb44007db13803ed89c01f625000fb127007d610803eb08001f4e9000fa745007d12b803e895c01f3ac400f9d62007cc20003e60fc01f266600f9333007c728803e394401f122000f8910007c211003e108401efe6000f7f30007bd13003de89801eea7c00f753e007b812003dc09001ed61000f6b08007b31a003d98d001ec23c00f611e007ae14003d70a001eae8c00f5746007a924803d492401e9acc00f4d64007a43a003d21d001e86f200f43770079f3f003cf9f801e733800f399c00797d1003cbe8801e554e00f2aa700792df003c96f801e41a000f20d00078def003c6f7801e2de000f16f00078908803c484401e1a6400f0d310078441003c220801e070c00f03850077f5b003bfad401df3ae00ef9d60077a8a003bd44c01de05400ef02a0077339003b99c401dc30400ee1810076e51803b728c01daf8e00ed7c7007697b003b4bd801d9c1600ece0b0076490003b248001d884200ec4210075f9d803afce801d74ee00eba770075ad4003ad6a001d618c00eb0c600755f2803aaf9001d4e0c00ea7050075103003a881801d3a3800e9d1c0074c36803a61b401d271600e938b0074752803a3a9001d139000e89c70074279803a13c401d004c00e80260073dcb0039ee5801cedd400e76e9007390e0039c86401cda3600e6d1b00734390039a1c801cc6f400e637a0072f6800397b4001cb40800e5a040072a8d8039546c01ca0dc00e506e00725d200392e9001c8d8e00e46c70071ebc8038f5e001c714000e38a000719ef0038cf7801c5e1e00e2f0e00715410038aa0801c427600e213b0070e3c003871e001c2fba00e17dc00709a900384d4801c1d4a00e0ea400704ea8038275401c0a2c00e05160070019003800c801bf79600dfbcb006fb878037dc3c01be48c00df244006f6ca0037b65001bd18c00de8c6006f2080037904001bbeec00ddf76006ed6180376b0c01bac2e00dd617006e8a60037452c01b997000dccb7006e40a8037205401b86f000dc377006df790036fbc801b747c00dba3e006dad00036d68001b621c00db10e006d6260036b12c01b4f1600da789006d17600368bac01b334e00d99a6006ca8f8036547c01b17c000d8be0006c38a00361c5001b050600d8283006befb8035f7d801af31c00d798e006ba740035d39c01ae0e800d7074006b5ed0035af6801ac55400d62a9006aef5003577a401ab2d200d5969006aa76003553ac01aa0b800d505b006a5fa80352fcc01a8f1600d478b006a18800350c4001a7d2c00d3e960069d008034e80401a6ac400d3562006987c8034c3e001a58ae00d2c5700693f500349fa801a46b400d235a0068f6800347b4001a346a00d1a350068ad4803456a401a22a200d1151006865e803432f401a105400d082a00681d300340e98019fea000cff500067d540033ea98019ebf200cf5f800678d40033c698019da6a00ced35006746b8033a358019c8c000ce4600066fd600337eac019b69600cdb4a0066b6e00335b6c019a48400cd24200666f20033379001992e400cc97100662890033144401980f200cc0780065dfb0032efd80196f5a00cb7ad006599c8032cce40195dc000caedf00655288032a9440194b8200ca5c100650b6003285b00193a7200c9d390064c51003262880191f9200c8fc900645ad00322d680190dd600c86ea006414680320a28018fc8400c7e420063cf40031e79c018eb2000c7590006389e0031c4f0018d9de00c6cef006342b0031a158018c7ae00c63d50062fc100317e08018b67600c5b3b0062b6a00315b50018a49400c524900626f7003137b4018932e00c4995006229e003114f001881dc00c40ee0061e470030f234018708200c384100619eb8030cf5c0185ed200c2f69006137c00309be0018451e00c228f0060f1a803078d401833ba00c19dc0060ac78030563c018228a00c1145006067a803033d401811a800c08d4006023f803011fc018003200c0018005fe09802ff048017e78600bf3c3005f7c6802fbe34017d65a00beb2d005f373802f9b9c017bcd600bde6b005ecf3802f6798017ab2e00bd597005e8aa802f45540179a2000bcd10005e472802f2394017897000bc4b8005e033802f019c017786a00bbc35005dbfd002edfe8017675e00bb3af005d7c5802ebe2c017568e00bab47005d398802e9cc401745ee00ba2f6005cf5d002e7ae401734c600b9a63005cb20002e58fc01723e200b91f1005c6d4802e36a0017130800b8984005c2af002e1578017024a00b8125005be83002df414016f1a600b78d3005ba46002dd230016e09600b704b005b608802db044016cfaa00b67d4005b1d3802d8e9c016beda00b5f6d005adb5002d6da8016ae6e00b5737005a996002d4cb00169e2400b4f12005a586002d2c300168e1800b470c005a16e802d0b700167d5c00b3eae0059d53002cea980166d1600b368b0059938002cc9bc0165c9400b2e4a005951a002ca8cc0164bf600b25fb00590d4002c86a00163b3200b1d980058cce802c66740162b3200b159900588c7002c46380161b6800b0db400584be002c25f00160af200b057800580a0002c04fc015fa9400afd4a0057caa802be554015ea8400af5420057888802bc444015da0800aed040057481002ba408015ca1e00ae50f0057081802b840c015b9c400adce20056c6d002b6368015a99400ad4ca005685e802b42f4015997000accb80056450802b2280015896c00ac4b5005604b802b025c015793c00abc9e0055c50002ae280015695400ab4aa005544c002aa25c015494000aa4a00055060802a8304015392c00a9c960054c52802a6294015297c00a94bd0054867802a433c015193800a8c9b0054450802a228401508fe00a847f0054057002a02b8014f93e00a7c9f0053c5b8029e2dc014e95a00a74ac00538570029c2b4014d94200a6ca100534598029a2c8014c96400a64b20053055002982a8014b96e00a5cb70052c7200296390014a9fe00a54ff00528a0002945000149aa400a4d5200524b9002925c80148b3a00a459d00520e58029072c0147bc200a3de10051ce58028e7280146bbc00a35de00518f08028c7840145bfa00a2dfc00515148028a8a40144c8a00a26440051135002889a80143d2c00a1e960050d5180286a8c0142dae00a16d7005098180284c0c0141e3000a0f1800505a900282d480140ebe00a075f00501c800280e3c013ff80009ffc0004fde78027ef3c013efc8009f7e4004fa150027d0a4013e09c009f04d004f6368027b1b0013d158009e8ac004f26680279330013c1e2009e0f1004ee9c002774e0013b29a009d94d004ead280275694013a3ce009d1e7004e7118027388c01394aa009ca54004e35200271a9001385ac009c2d6004df840026fc200137638009bb1c004dba38026dd1c0136702009b381004d7f18026bf8c0135836009ac1b004d4258026a12c01348f0009a478004d0520026828c01339cc0099ce6004cc9e002664f00132b280099594004c8e18026470c0131c080098e04004c525002629280130d240098692004c16a80260b54012fe040097f00004bda70025ed38012efb800977db004b83f0025c1f8012d97a0096cbd004b47f0025a3f8012caba009655c004b0d080258684012bbb80095ddc004ad1d802568ec012ad2e0095697004a97c80254be40129eb40094f59004a5d880252ec40128fd000947e8004a22880251144012814800940a40049e8d0024f46401272ee00939770049af98024d7c4012646e009323700497628024bb0801256000092b0000493a800249d3c012474400923a20048ff580247fac01238a20091c510048c55002462a801229ea00914f500488a4802445240121b920090dc90048512802428940120d40009069f004818c00240c60011fe9e008ff4e0047dd60023eeac011f030008f8180047a548023d2a4011e20c008f10600476ab0023b558011d370008e9b8004730980239848011c4fa008e27d0046f6c00237b60011b680008db400046bd580235eac011a814008d40a0046838002341c0011997e008ccbe004649a002324d00118b72008c5b900461118023088c0117d68008beb40045d978022ecbc0116f6e008b7b70045a130022d09801161c0008b0e000456bd8022b5ec01153f0008a9f70045335802299ac01145d6008a2eb0044fae00227d7001137be0089bdf0044c36002261b001129d200894e900448b5002245a80111c0a0088e05004454680222a340110de000886f000441c280220e14010fffe0087ffe0043e378021f1bc010f20200879000043ac48021d624010e4720087239004375a0021bad0010d6640086b3100433d980219ecc010c87c008643e00430638021831c010ba940085d4a0042cf080216780010acb4008565a004296c00214b5c0109ee80084f74004245e002122f00108a72008453900420cf002106700107c560083e2a0041d700020eb800106ed0008376800419fb0020cfd801060ea008307400416868020b4340105338008299c004131280209894010454e00822a70040faf80207d7c01037f20081bf80040c57802062b80102a5a008152d00408e38020471c0101d080080e84004059480202ca40100f4800807a4004022e0020117001002200080110003fedc801ff6e400ff4c0007fa60003fb76001fdbac00fe71e007f38f003f81e001fc0ec00fd9c4007ece2003f4cb001fa65000fcc6a007e635003f172801f8b9400fbefc007df7e003ec6c001f636000faafc007d57e003e91d001f48e800f9dae007ced7003e5c7801f2e3c00f90b6007c85b003e289001f144400f83d2007c1e9003df52801efa8c00f76ac007bb55003dc0f001ee07000f69be007b4df003d8cf001ec67800f5ca0007ae50003d587001eac3800f4f7c007a7be003d23c801e91e400f426c007a135003cf00801e780400f35920079ac9003cbe1801e5f0c00f2936007949b003c8b2801e458c00f1be80078df4003c545001e2a2800f0e900078748003c205801e102c00f019a00780cd003becc001df66000ef4d40077a6a003bb9b801ddcdc00ee8480077424003b87a801dc3d000edb920076dc9003b534001da99c00ece820076741003b1fc001d8fe000ec1b800760dc003aedd001d76e800eb5080075a84003abba801d5dc800ea87e007543f003a88e801d447000e9bfc0074dfe003a567801d2b3c00e8f5a00747ad003a24c001d126000e7c8c0073e460039d8c001cec5800e6f7000737b80039a3d801cd1ec00e62aa00731550039714001cb8a000e560e0072b0600393ee001c9f7000e496e00724b700390bc801c85e400e3c900071e480038d88801c6c4400e2fda00717ed0038a66001c532c00e238000711c0003874e001c3a6c00e16fa0070b7d003843d001c21e400e0ab8007055c0038118001c08c000dfe12006ff090037dfe801beff000df220006f90f0037aff001bd7f800de5d6006f2eb00377f5001bbfa800dd9b6006ecda00374da001ba6d000dcd26006e69300371c3801b8e1c00dc112006e0890036ebe801b75f400db4d8006da6c0036bb4001b5d9800da8ca006d46500368c1801b460c00d9cf6006ce7b00365ba801b2dd400d90ec006c87600362c4001b162000d84dc006c26e0035fae001afd7000d78b4006bc5a0035ca3801ae51c00d6c9c006b64e00359a1001acd0800d606a006b03400356a2001ab51000d547c006aa3d00353a1801a9d0c00d489c006a44e00350a5001a852800d3cd60069e6b0034db7801a6dbc00d311e006988f0034ac5001a562400d254000692a000347d4801a3ea400d19220068c9100344c9001a264800d0d34006869a00341cc801a0e6400d015c00680ae0033eda8019f6d400cf5500067aa80033bcf8019de7c00ce94800674a400338e20019c71000cdda60066ed200335fe8019aff400cd2280066913003332f0019997800cc6da006636d003303d801981ec00cbb4c0065da60032d5c80196ae400caf7c00657be0032a630019531400ca3ec00651f6003279b00193cd800c98b40064c5a00324b5801925ac00c8d1e006468e00321d400190ea000c818c00640c60031eef0018f77800c75b40063ada0031c108018e08400c6a7e006353f003192b8018c95800c5ece0062f6700316468018b23400c537e00629bf003137080189b8400c47f200623f800310858018842c00c3c5c0061e2d0030d9680186cb400c30d8006186c0030abb801855dc00c2512006128900307d680183eb400c19d00060ce700304ff801827f800c0e3a006071c00302218018110c00c02c40060162002ff3f0017f9f800bf764005fbb2002fc5a8017e2d400bec16005f60b002f9938017cc9c00be092005f049002f6ce8017b67400bd592005eac9002f3f880179fc400bca30005e517002efbe00177df000bb944005dca1002ecec8017676000bae0a005d705002ea208017510000ba2fe005d17f002e75100173a8400b978c005cbc6002e4808017240400b8c82005c641002e1af80170d7800b8136005c09a002dee78016f73c00b7614005bb0a002dc1d0016e0e800b6afc005b57e002d9568016cab400b5fde005afef002d6960016b4b000b54c8005aa64002d3de80169ef400b4a16005a50a002d11b801688dc00b3f1c0059f8e002ce6e0016737000b345c0059a2e002cbad00165d6800b292e0059497002c9060016483000b1e9c0058f4e002c659001632c400b13e200589f1002c39d00161ce400b08e00058470002c0c48016062400afd920057ec9002be118015f08c00af3040057982002bb648015db2400ae84c0057426002b8c70015c63400addd60056eeb002b61c8015b0e400ad336005699b002b38000159c0000ac8d4005646a002b0e20015871000abe080055f04002ae36801571b400ab39a00559cd002ab9500155ca800aa8f8005547c002a8f28015479400a9e9c0054f4e002a64a0015325000a94040054a02002a3b200151d9000a895200544a9002a1030015081800a7ec80053f640029e6b8014f35c00a74620053a310029bb98014ddc800a69c000534e000299110014c88800a5ee80052f7400296638014b31c00a54320052a1900293c980149e4c00a49f200524f9002912d8014896c00a3f6a0051fb50028e920014749000a34f00051a780028be080145f0400a2a2e0051517002893c001449dc00a1ff00050ff700286ad0014356800a15960050acb002841a001420d000a0b0c0050585002817b00140bd800a00c000500600027eee0013f770009f66a004fb350027c648013e324009ec54004f62a00279d28013ce94009e23a004f11d00277468013ba34009d7b6004ebdb00274ae8013a574009cdcc004e6e500272340013919c009c3f8004e1fa0026faa80137d54009b9b8004dcdc0026d2400136920009af5c004d7ae0026a838013541c009a4dc004d26e00267f080133f840099aae004cd57002656e80132b740099102004c880002630880131840009870c004c3860026083001304180097d0e004be870025e018012f00c009731c004b98e0025b878012dc3000968c6004b46300258f50012c7a80095f00004af80002568d0012b46800954f4004aa7a00253ff00129ff80094b6e004a5b600250658012832c0093ce20049e710024df180126f8c0093318004998a0024b8380125c1c009291e004948f002490f001248780091f240048f9200246840012342000915640048ab2002441e001220f00090b7800485bc00241a980120d4c00901da00480ed0023f3a0011f9c8008f7e00047bf00023ccb8011e658008ee96004774b0023a690011d348008e476004723b00237f50011bfa8008dafc0046d7e002358a0011ac50008d16600468b2002332b00119958008c7f200463f900230ba001185d0008be2c0045f160022e55801172ac008b48a0045a450022bee80115f70008aae60045571002299e00114cf0008a18200450c1002273c001139dc008985e0044c2f00224f1801127880088f280044794002228f00111478008857a00442bd0022033001101980087bde0043def0021dd10010ee880087278004393c0021b780010dbc000869220043491002191a8010c8d40085f720042fb900216b28010b594008563a0042b1d00214678010a3380084d4200426a1002121d801090e8008439e00421cf0020fad80107d6c0083a2c0041d150020d6300106b1800830fa004187a0020b0f0010587400827c000413e000208ba801045d40081e9e0040f4f002068200103410008157c0040abd0020438001021c00080c72004063900201ff80100ffc008035c00401ae001ffad000ffd68007fa0e003fd07001fd60800feafc007f0fc003f87e001fb0f000fd878007e7d4003f3e9001f8ca000fc650007dea8003ef54001f684000fb41c007d5d8003eaeb001f456000fa2b0007ccae003e656001f210800f9084007c3d0003e1e7001efd2000f7e90007bae6003dd73001eda1000f6d08007b224003d912001eb70800f5b80007a930003d498001e931000f4988007a034003d01a001e6f9800f37c40079732003cb99001e4b9000f25c80078e68003c734001e280800f14040078594003c2c8001e054800f02a00077cf0003be78001de29000ef144007744a003ba25001dc04000ee0200076bb0003b5d8001d9d6800eceb400762d2003b169001d789800ebc4c00759f2003acf8001d55a000eaad00075122003a891001d32a000e9950007481e003a40f001d0e7000e87380073f480039fa4001cec8000e764000736ce0039b67001cc9b800e64dc0072e1c003970e001ca6c800e5360007256600392b3001c846800e42340071cd40038e69001c62b800e315c007145a0038a2d001c40d000e20640070c040038601001c1ed000e0f64007039400381ca001bfd5000dfea4006fb4a0037da5001bdcf000dee78006f3000037980001bbaa000ddd50006ea620037531001b986800dcc34006e1e400370f2001b768800dbb44006d97e0036cbf001b560000dab00006d1300036898001b349800d9a4c006c8fc003647e001b127000d8938006c06e0036037001af14000d78a0006b8260035c13001acee800d676c006afba00357dd001aadd000d56e8006a77400353ba001a8d0000d46800069ee80034f74001a6b6000d35b000696d40034b69001a4a7800d253c0068e94003474a001a299000d14c80068658003432c001a093800d049c0067e360033f1b0019e81800cf40c00675ae0033ad60019c55000ce2a80066d6400336b20019a5c800cd2e000665300033298001983d000cc1e80065ce60032e73001963e800cb1f400654f80032a7c001943b000ca1d40064cec0032675001923d800c91e800644ac0032256001902f000c81780063cf40031e790018e3f800c71fc00634c20031a610018c29800c614c0062cc800316640018a2f800c517c00624cc00312660018827800c413c0061ca60030e530018627800c313c00614d60030a6b001843b000c21d80060cca0030665001823c800c11e4006052400302920018045800c022c005fd32002fe990017e56000bf2b0005f57a002fabc0017c69800be34c005ed9a002f6cb0017a70800bd384005e5e2002f2f10017880800bc404005de4c002ef260017694800bb4a0005d6a4002eb5100174a9800ba54c005cec0002e76000172b2000b9590005c6c8002e36400170b6800b85b4005bf10002df880016ece800b7674005b77a002dbbd0016cd6000b66b0005af76002d7bb0016ae9000b5748005a83c002d41e001691f000b48f8005a07a002d03d0016732000b39900059910002cc88001654c000b2a600059150002c8a8001635e000b1af000589ce002c4e70016187000b0c380058262002c1300015fa4000afd200057ad2002bd690015dcd800aee640057374002b9ba0015bf1000adf880056c0a002b6050015a10800ad0800056470002b238001583a000ac1d00055d14002ae890015650800ab284005557a002aabd0015476000aa3ac0054e46002a723001529c800a94e400546bc002a35e00150cc800a86640053fa20029fd10014efb000a77d800538460029c220014d26800a6934005312800298930014b65000a5b2800529f400294fa001499e000a4cf000522e0002917000147cd800a3e6c0051b960028dcb0014601000a300800514180028a0c001442b000a21580050cd8002866b0014255000a12a400505ee00282f50014096800a04b4004fe9c0027f4d0013ec68009f634004f74e0027ba60013cf50009e7a8004f04000278200013b298009d94c004e932002749900139700009cb80004e246002712300137a88009bd44004db1a0026d8d00135e38009af1c004d4240026a1100134268009a134004cd3a002669d001326c0009935c004c6120026309001309d000984e8004bf040025f820012ee480097724004b81c0025c0e0012d2880096940004b15000258a80012b7a00095bcc004aa5a002552d00129b780094dbc004a37000251b50012800800940040049cac0024e56001264f0009327800495a60024ad20012498800924c40048ede002476f00122dd800916e8004882400244120012137000909b8004817200240b90011f900008fc800047ac80023d640011ddf8008eefc00473ee00239f70011c338008e19c0046d6e00236b70011a7f0008d3f40046692002334900118c70008c6380045fc80022fe4001171e0008b8f0004592c0022c9600115798008abcc00452a8002295400113d900089ec80044bf800225fc001123a800891d0004459e00222cf001109c000884e00043f0a0021f850010ef20008779000438660021c320010d4680086a3400431ea00218f30010bae00085d700042b6000215b00010a0a8008505400424e400212720010860800843000041e500020f2700106d200083690004180c0020c06001053200082990004117000208b8001039180081c880040af6002057a00101f080080f8400404840020242001005d800802e8003fe44001ff21000fec90007f648003f7ec001fbf5000fd3b0007e9d8003f19a001f8cd000fb980007dcc0003eb64001f5b0000fa118007d08c003e538001f29c000f87f8007c3fc003dee6001ef73000f6fb8007b7dc003d8c0001ec60000f5728007ab94003d2ca001e965000f3de80079ef4003cc5e001e62f000f24f00079278003c642001e31f000f0cb8007865c003c016001e00b000ef4380077a1c003ba0c001dd06000edc700076e38003b412001da09000ec4580076228003adfe001d6ff000eac000075600003a7cc001d3e6000e93d000749e0003a1ce001d0e7000e7ab00073d580039b9c001cdcd000e635000731a800395c8001cae4000e4b1800725880038fee001c7f7000e34c00071a600038a16001c50a000e1ce80070e740038448001c223000e04c0007025c0037e30001bf18000ded08006f67c003784c001bc26000dd500006ea800037236001b91a000dbcf8006de7c0036c58001b62b000da5c8006d2dc003665e001b32f000d8dd0006c6e00036094001b049000d7678006bb3c0035aac001ad56000d5f08006af84003551e001aa8e000d4928006a4940034fb4001a7da000d334000699a000349f6001a4fb000d1cf00068e740034482001a240000d0660006832c0033eaa0019f54000cefa000677d000339080019c83000cd9180066c8c003337a00199bd000cc2a800661540032d9e00196cf000cab20006559000328120019409000c94800064a3c00322680019134000c7ec00063f600031ce60018e71000c6928006349400317860018bc2000c52a0006294c00311f600188fb000c3db00061ed80030c96001864a000c276000613ac0030714001838a000c11c000608e0003019a00180cb000bfa80005fd40002fbe60017df3000be420005f210002f6600017b30000bcfd0005e7e8002f12a0017895000bba08005dd04002ebdc00175ee000ba518005d28c002e6a20017351000b9070005c830002e16a00170b4000b7ad8005bd68002dc260016e13000b6608005b300002d6e80016b74000b5180005a8c0002d19e00168cf000b3c900059e44002cc680016632000b26d00059364002c72a0016394000b1260005892c002c22e0016117000afe200057f10002bcd20015e69000ae8980057448002b7740015bba000ad37800569bc002b23a001591c000abea80055f50002ad18001568c000aaa400055520002a8240015410000a96100054b00002a318001518c000a82a0005414c0029e120014f09000a6de000536f000298e20014c71000a59c00052ce000294060014a03000a467800523380028ef6001477b000a31a000518cc00289f400144fa000a1eb00050f5800284fe001427e000a0ab8005055c002802e00140170009f728004fb940027b320013d990009e280004f14000276260013b130009ceb0004e758002712e00138960009bac8004dd640026c4400136210009a6e0004d370002674000133a0000992e8004c96c002623a001311d00097f70004bfb80025d800012ec000096cc8004b66400259080012c8400095a68004ad34002541c0012a0e00094620004a3100024f4200127a1000933d000499e80024a840012542000920c0004905c00245ee00122f700090e38004871c0024120001208f0008fa900047d480023c460011e230008e77000473b800237a00011bd00008d6300046b18002334400119a20008c34000461a00022e94001174a0008b19000458c40022a26001151300089f700044fb800225b000112d800088e480044724002212c001109600087b580043dac0021c6e0010e37000869000043480002181c0010c0e000857000042b80002137200109b9000844d8004226c0020ed200107690008321800419080020a74001053a00082138004109c00205fe00102ff00080fb800407dc00201c600100e30007fe10003ff08001fd58000feac0007ecc0003f660001f90c000fc860007db08003ed84001f47e000fa3f0007c920003e48c001f02e000f8170007b7e0003dbf0001ebd0000f5e80007a6c0003d360001e766000f3b300079520003ca90001e334000f19a00078508003c284001df18000ef8c00077368003b9b4001daa8000ed5400076268003b134001d666000eb3300075148003a8a0001d246000e92200074080003a040001ce52000e7290007316800398b4001ca40000e52000072018003900c001c60a000e30400070fa000387cc001c1b6000e0db0006fe780037f3c001bda2000ded10006ef100037788001b9ae000dcd70006df380036f9c001b5b4000dad80006cec0003675c001b1ca000d8e50006bed00035f68001adb2000d6d90006ae300035718001a96e000d4b700069d480034ea0001a550000d2a800068d8000346c0001a186000d0c300067de00033ef00019d8e000cec700066e0800337040019974000ccb900065f180032f8c00195ca000cae500064fd800327ec0019206000c90300064038003201c0018e24000c71200063120003188c0018a54000c5280006214800310a40018674000c33a00061230003091800182c8000c164000602d000301680017ec8000bf640005f378002f9bc0017aee000bd770005e448002f224001772c000bb960005d550002eaa8001738c000b9c60005c6c8002e3640016fe2000b7f10005b808002dc040016c0e000b6070005a978002d4bc0016882000b43f00059a50002cd2400164cc000b26600058bd0002c5e80016132000b09900057dd0002bee80015dca000aee500056fc0002b7e00015a30000ad1800056208002b10400156ce000ab6700055528002aa94001537e000a9bf00054648002a3200014fb6000a7da000537f00029bf40014c58000a62c00052aa0002955000148fe000a47f00051d180028e8c0014598000a2cc00050f7800287bc0014236000a11a0005022000281100013eae0009f570004f4500027a280013b500009da80004e630002731800137d40009bea0004d8900026c4800134860009a430004cb8800265c40013138000989a0004be000025f000012e0000097000004b16800258b40012ab400095590004a4680025234001277200093b8000497200024b9000124240009212000489f800244fc00120d0000906800047d200023e900011dca0008ee50004706800238340011a8c0008d46000463b000231d800117480008ba3000456680022b3400113f600089fb0004495800224ac00110de000886e00043d680021eb40010dc400086e200043080002183c0010a86000854300042438002121c001078400083c2000417f80020bf40010492000824800040bf800205f8001018200080c1000400280020014000fe920007f490003f448001fa24000fb940007dc80003e7f0001f3f4000f8740007c3a0003dbe8001edf0000f5840007ac20003d008001e804000f28800079440003c470001e238000efaa00077d50003b8f0001dc78000ecd4000766a0003add0001d6e8000e9ee00074f70003a250001d124000e74200073a0000396c8001cb64000e43c000721e00038b58001c5ac000e17200070b900038000001c000000de9a0006f4d00037410001ba04000db7c0006dbe00036808001b404000d8ba0006c5d00035d38001ae98000d5ee0006af700035228001a914000d32a000699500034770001a3b4000d088000684300033cb80019e5c000cdea00066f5000332280019914000cb16000658a0003274800193a4000c87c000643e00031c700018e38000c5cc00062e6000311e800188f0000c34600061a0000307080018380000c06a00060350002fc380017e1c000bd9c0005ece0002f1180017888000bb160005d8b0002e7280017394000b8ac0005c560002ddc80016ee4000b6420005b200002d4200016a10000b3ba00059dd0002ca100016508000b14e00058a70002c0280016010000aeba000575d0002b5000015a80000ac14000560a0002ac500015628000a9e000054f00002a298001514c000a77c00053be000299580014cac000a52e000529700028fd000147e8000a2ca0005164000285d000142e8000a05e000502f00027ce00013e700009e060004f0300027318001398c0009ba60004dd3000269b000134d8000993a0004c9d00026060001303000096de0004b6f000257580012bac00094b20004a5900024e880012744000927e000493f00024618001230c000905c000482d00023c980011e4c0008e0c00047060002337800119b80008bc000045df00022a900011548000898000044c00002218000110bc00087320004399000218600010c2c0008526000429300020ff800107fc00082e800041740002078000103c000080d200040690001ff38000ff9c0007eb80003f5c0001f6b0000fb580007cb40003e5a0001eec0000f75c0007a9c0003d4d0001e670000f334000789a0003c4d0001de48000ef2000076ac0003b560001d6e8000eb7400074ca0003a650001cf20000e79000072c200039610001c6f8000e37400070c000038600001bf38000df9c0006ed8000376c0001b810000dc040006d0200036810001b050000d8280006b18000358c0001a848000d420000692200034910001a088000d04400067340003399000198d0000cc68000655800032ac00019130000c898000636600031b300018a78000c53c00061b600030db00018398000c1cc0005ff80002ffc00017c78000be3c0005e500002f2700017548000baa40005c720002e3900016dd8000b6ec0005a9a0002d4d000166a8000b35400058d40002c6800015f38000af9c00056f20002b7900015880000ac40000554a0002aa500015218000a90c00053ba00029dd00014b78000a5bc000521c000290e00014530000a2980005072000283900013e580009f2c0004ede000276f000138600009c280004d3e000269f000131a000098d00004b9800025cc00012b00000957c00049dc00024ed0001246000092300004838000241c00011de80008ef400046aa0002354000118000008bfc000455800022ab00011290000894800043fe00021ff00010cb80008658000426e000213700010708000838400040ee00020770001002800080140003f6e0001fb70000fad00007d680003dfc0001efe0000f4f00007a780003ca20001e510000efa800077d40003b3a0001d9c0000ea20000751000039ce0001ce70000e478000723c00038720001c390000ded00006f64000370e0001b860000d9480006ca400035ae0001ad60000d3c800069e000034660001a320000cef00006778000331e000198f0000c9e800064f400031e800018f40000c54000062a000030a400018520000c01000060080002f7c00017bd0000bb800005dbc0002e3c000171e0000b6880005b440002cfa000167c0000b1a800058d40002be600015f20000acf000056780002a94000154a0000a8080005404000296000014b00000a3080005184000282c000141600009ec00004f600002714000138900009a780004d3c0002618000130c000096400004b2000024f6000127b000091c800048e400023dc00011ee00008d4000046a000022d0000116800008920000449000021ba00010dd000084a0000425000020ac000105500008060000402c0001fa80000fd300007cc00003e600001ea80000f54000078c00003c600001db40000eda000074e00003a700001cac0000e560000710800038840001be20000df000006d7800036bc0001af40000d7a00006a18000350c0001a140000d0a000066880003344000192a0000c95000062f8000317c000184c0000c2600005fa80002fd400017780000bbb00005bf00002df8000168e0000b47000058700002c3800015be0000adf000055580002aac00014e80000a74000051f000028f8000141c0000a0e00004f280002794000136e00009b700004c080002604000128e0000947000048c0000246000011ce00008e7000045a800022d4000110e0000887000042f00002178000106600008330000404800020240000fac00007d600003d680001eb40000efa000077d00003a880001d440000e520000729000037d00001be80000d9600006cb000034f80001a7c0000cf8000067c0000328800019400000c5200006290000302800018140000bac00005d600002d8800016c40000b26000059300002b5800015ac0000a94000054a00002918000148c00009fe00004fe000026e00001370000096e00004b700002488000124400008de000046f000022600001130000085e000042f00002068000103400007d800003ec00001ea80000f54000076000003b000001c980000e4c00006f8000037c00001af00000d78000067c000033e000019100000c88000060e0000307000017380000b9c000059800002cc000015a00000acc000053a000029c000014000000a0000004cc0000265000012700000938000046c0000236000011000000880000041a000020d00000fd000007e800003c800001e400000e98000074c000037400001b900000d4000006a00000328000019400000bf800005fc00002e0000016f00000b0000005800000294000014a0000099800004cc00002480000124000008b00000458000020a00001050000079800003cc00001cc00000e6000006b8000035c000019400000ca000005d000002e8000015e00000af0000054000002a00000134000009a000004480000224000010000000800000039000001c800000cc0000066000002e8000017400000a6000005300000240000012000000820000041000001e000000f0000006400000320000016000000b0000004a0000025000000e00000070000002800000140000008000000400000014000000a00000020000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def arg (i : ℕ) :=
  let w := (windows >>> (46*(i/2))) % 70368744177664
  let x := w % 17179869184 + i%2 * (w / 17179869184)
  (x+1-21000+160)/162
private def val (i : ℕ) := (counts >>> (29*i)) % 536870912
private def edge (j : ℕ) := j*400000
private def boundary := unpack 0xf832a803dcb62c0f628d803d48f7c0f41f6103cc6dc40f2176003c44b240f00d7b03bc228c0ee03ae03b3fb600ebf9c803abd9b00e9f14103a3b25c0e7e74f039b8c800e5df0603936bdc0e3d679038b45b40e1cda1038322c80dfc3ca037afc080ddb9e20372d58c0dbb0c4036ab1400d9a77903628ab40d79e32035a69340d59591035249740d38dff034a26e00d1852e034203340cf7c6d0339e3280cd75000331c4b40cb6c3d03299fb80c96456032180280c75c5003195e880c553fa03113f3c0c34b7d03091be00c143d30300ffd80bf3bf402f8e0240bd341f02f0c12c0bb2c5602e8a3840b925b502e08a740b71f3002d86b180b5174402d0523c0b3107502c834ac0b10a1f02c017d40af025c02b7fc7c0acfacb02afdda40aaf47e02a7c3fc0a8ed56029fa6f80a6e5fd029789c80a4df7c028f6fec0a2d957028756a80a0d2f2027f3ca409ecb800277232c09cc62c026f0d9809abf4c0266f1e0098b9fb025eddb0096b4450256c92c094af63024eb2c4092aa2102469e1c090a47e023e87f808e9ecf02366ff008c98f9022e5a1c08a9447022645a40888efd021e2d7c08688e40216189c0848367020e04040827f1e0205f4a00807a7f01fde13807e772e01f5d0a407c71af01edbe3807a6d7001e5ae08078696301dd9ea807664fa01d58e70074619101cd806c0725e9301c573bc0705b4201bd661406e57d001b5583406c542401ad4cbc06a524001a5429c0684ecd019d38b80664d57019530200644b2f018d2aa00624904018521d00604838017d1bd805e460e017515c805c4490016d123405a436001650d840584305015d0a68056426c015505600544169014d08900524199014506ec05041f0013d0a4004e41f40135097804c41dd012d092004a429201250c1004843e4011d141c046456f011517b0044475b010d23100424a1501052c880404c1600fd34b003e4e5d00f5415803c51ae00ed4dec03a557f00e55f500385a2800dd74680365f4600d58768034641600cd9994032691e00c5ad980306e0000bdc38402e73f000b5dd1402c7ada00adfa3002a822d00a619e00288ae5009e39ec026936900965ef80249cb1008e8744022a6bb0086b210020b242007edf3401ebd1500770ab401cc8a9006f3e0801ad666006777ac018e4ab005fb254016f4460057ee38015043d0050356001316fd004882440112afb0040d64400f40ed0039313800d591800319a4800b747b002a0ca00099337002292e0007b675001b27c4005ddae0013be44003ff32000c2e50002137f000452700000000 30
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

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.windows,
      Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.table1]
  intro i hi e he
  have f : LaneSieve.pos 248 = 5588 := by decide +kernel
  have h := LaneSieve.compiled.2 (2*i+e) (by omega)
  simp only [LaneSieve.arg, show (2*i+e)/2=i by omega,show (2*i+e)%2=e by omega] at h
  exact h
