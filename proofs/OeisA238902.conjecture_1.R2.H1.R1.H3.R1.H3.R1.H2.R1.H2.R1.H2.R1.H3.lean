import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
A direct segmented sieve on the progression 21000 + 162*i + 55.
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

private abbrev pred (i : ℕ) := rough (21000+162*i+55)
private def count := Nat.count pred

private lemma append (a n : ℕ) :
    count (a+n) = count a + Nat.count (fun i => pred (a+i)) n := by
  unfold count
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ pred (a+n), ih,
      Nat.count_succ (fun i => pred (a+i)) n, Nat.add_assoc]

private def window (a n : ℕ) := pop (primeBits ds a 400000 21055) n

private lemma shift {a n : ℕ} (h : n ≤ 400000) :
    count (a+n) = count a + window a n := by
  rw [append,window]
  congr 1
  symm
  apply pop_spec (S:=400000) (by decide) h
  intro i hi
  have e := bits_spec (a:=a) (r:=21055) correct_ds (by decide) (by decide) hi
  rw [show 162*(a+i)+21055=21000+162*(a+i)+55 by omega] at e
  exact e

private def windows : ℕ := 0x713ef3378e0520f86706f25305ceb5b26244f6bca223c7395adea1dbd4c06a28198d36b77bf24ada57cddb9c06af1ab6d8b9555d1ddaf63d81157f6b73e967584da06e10a53916368d3a1ca1d8bb4e12952d62df677745157bf7d6e90355d6c1128471d72915ec522759678c67433d60bfe9c517957ef808d4ddd5deec41f05155ae788344a555bb8cd777f55622384d7655160d35f29153823559c4e54d0e64291a15294a1aecdd54799688f4395098982fcf153c72b8e91314ebb72b947f53908147192d4db140c7de9d3664a4c32754d8d2075c8ed36038d372f54c489b02caa530f310e93ef4c30e39f590d2dca02e51fd4b2b6922c9bd2b3387752af4a862541d48d28a00e573514a10288c4f2d27b334791eb49bde4fe52c526994799091499a93e4cb3d263b728332b48f718274f7d2097af391f547a67099cb9d1d28900d3b94733021245f51c41747f21d45f2c338516d1742bd1123345b9ea4dc2f5168cba0918f4597b11bc15d1603e53d25945041951cf3d1388fea75cb43df25fec59d0bd2bbf723942642c3448850937891953f42009ec3c8a50725ecf34a141b379464ed505f0c0e91f5417149c8d605056d6157119413a65aa4c05040ede971df40cd0e8d42ad02852f2b52d404a2eea50dd00d1ab252733fe873a04f24ff1f4e3f54b3f86e33ad8b4fcc1ae5d3273eda730a4854fa92eb1b1f13e79b5d3c96cf9918bfb5013e444e3b42ccf8652adf36b3dd92bbfc54cf60ef4eb5953d43fc5f41bcf4bc0c7f2b33d19c231c8b4f2c165f30593c7bb128c55cf17080c129f3c47253dc2c4f01f36032753bddbab7e19cef22fb3530d3bbe2ecf45b4ee281fd92bb3b6aaa4acbbced80ee3b0773b21cd50c6e4ec5d42b31133ae36cbcca9ceae78e076473a9af0084734ea42589704f3a5ce85ec674e800a33b72f39f5b75544e4e68f9fd90e93999b269607ce614c2670c53970dbbbcd34e51f7b7d207392902eacf24e451d34517538eb9a97c63ce385c169213385ce4c3c8b4e14b12c137338021d014fa4dfdfef7f30737e3e4dc4034de757ccd0d7379364c6ce2cdcbcd1b132336f3371445ccdb7c79872bb36d5195acc7cdb05a77918536998c4949ecd8d7cec71c1362c1c5d4becd8613bf52bb360e76154f8cd774091f07d358df3b7d1acd61085f11a5357a439b43f4d5c20afb3e93521e5efd3a4d4609ae514334ca0528c4acd2d9f487059348f7b70477cd1eff367549344b54b7c82cd06b17db06b34112515c6eccf82cabd27933d70d2ec69ccf0f29dd2f333a6c38d553cce74097b17933764a97c29ccd8c035f12133595268d294cd1835fb0ef3332dd69515ccca50fcb097331f9c634b64cbe4ddc31db32efab8ed604cb2635770733299bf24519cc9a806b322d326065714f3cc90edd0f25d3230945e57b4c875f82b2ed31ee1d1fcc3cc76cbc1332331d1c988cabcc721272d28131a28422cd4cc618ac7f1db317cb0784584c51064312e1311e5de44b7cc3e3047925930e61053c704c327abb336530a4622740bcc11d643d3b93034a863483cc03db07d26730061fdec74cbff3bb0d2572ff3a6c7468cbfa96df702b2fce6e11ce1cbecb03490fb2fa04f85c41cbe371b2d0832f7b5f364af4bda3a9211172f5695574714bd1065971ab2f285599428cbc7c894528d2f0386ebd1fcbb31d49f1532e8349f9c74cb9c3f9631392e67ee8244b4b90dc72523b2e15dca5c4bcb80f17731d52df18e92441cb759687f1a32dcd564f41a4b6ece1f918b2da92e8f48acb63836871512d731c7ec634b58495a12dd2d4f13f6c094b48969272c32d196040c764b441a4c70b92d07653ac80cb3b1cdbf42d2cadb9fecc14b26f8e8f1eb2c6680fb5384b1769e952b72c4bfb7750dcb0a21df94c72c1faddec7dcb037984506f2c05146c4a4caefa6f2749d2bb5b1f142acae6d8ff11792b89b18a4bacae02e0631852b6f33dcc3b4ad75f1491a92b54b0d84f34ad0c6a0b1532b3a72f2c27cac17f4870bd2afd4032c3a4abd1d5452392aebb427ccd4ab235e1d0b32aaead5e445caa74cc6f3932a946360c35caa2ea90d0b32a7a39ee47a4a9c659fd1cf2a690edd48eca981784f1192a4efe974344a91930231752a3d9fe8c45ca8d36cc91bd2a2c3114c174a86c6ea12e52a1292f1470ca7e299293dd29d6133c466ca73543ef10729b38243409ca6450efd2bd2988c1eacbdca5dde1f536f296eed27c40ca599944324b29555ebec6eca5337343211294441194794a4cc74f33352921e2de4524a443cfdd0ef29083f115154a3990a5303328ddb7c349bca354a79112b28c43026cfa4a2eedc8932f28b34423ca2ca2aac5ff1ef28a22cfc444ca2448ae91792888c2114ae4a200ef750852877c77fccd4a19b78971d3285e724ac9d4a1367fb51d9283cdab44754a0b0200f2b3282392e1c1aca06cadfd1b5280a43d54854a00769a543527cf5ebdc3549efae80928f27b648e4c88c9eb7accb191279d4173d2d49e53e5211ad278caf76c3449e117e2d271277c06e8c1449d48fe672352749efac53149d06b70f10927393b95459c9cc3e2872072728a1b5c7a49c81201d24f2717e7cecc449c1de78925526d5b81b47049b35d30917f26c5325847c49ab1ff7350526a45221c4cc9a4f50af1f3268b8f59437499ec34b902f2672f1e0c72c99aa994d1132641a39cc37c98e58ab961b2631313847c498a4393313f2620f41bdbdc984242a52ab26004544c2f497e0cf4331525f0049d488c977ec68b13125d786f44aac96dbc8450ed25aeec6c482c969b6bbb42b259ec49348fc965a43b5221258e5a1449c49618a67f26f2575e5e0458c95b76e5b1f32565c5fe4a3c9556a05715f254d7276d0549515765f0eb253d56f654bc94d502170712524fc8454049433c5a369b24fca63cc4a493d27b5b0d524dc52cec53c935124df0cf24cc6138419492f2015d09524ac5eaa45ec9271863b2f324945dbf4d1c9231953b179247438634c84917085f11112454279944f49110e49504d243c3996450490915e291552414812c413c90122ea342323ecbb3147048f934bdb3e323dcefb5473c8f54020d0fb23cd202f41ac8f14c30f10d23bd31e5c5f48eb5649732323a5738e46fc8e7686872b52395c2ae43748e374a1f1a12385fa42c1dc8d9accc71cf235ecec9c7948d5bd70121d232fb3a350648c9f3ecf14923200408c97c8c60ab9f0af23088b53456c8c02826b24d22f8abc742fc8bc3de6709522e16960c7248b46ebf508722c2138ac4548ac972fb231228b98cfc2548a0f3a5b0772274553f444c897484fd26b22554887c92c893680cf0a12245d365493c88f8b38304122271b79c3ec887dcbad12d2217c46648e488400a49051220842154bdc88021c7529321f8c94648cc87c4564145f21e95df5c7f4876864c748b21d26f98c844872b2e2122321c330b0c88486eda81111d21ac192fc0948635afcf05d216f072067dc859dbea70d1215838bec4c485429e65059214921ebc36c8505e45529b2139d504417c84c8b93108b212ab168c09c848c1ec50d9211b6c6bc56c844fba310f9210c73abc51c8413dc1740b20fd73234bfc839a9d931d120df1b31ce24835e41c90ef20d00eaad6ec830396a71df20a30916c38c826df7cb03b2093f36cccf48231ed5d18b207d56dfc46481d770dd099206e647ac884819bb8a30a1205f7e22cb14815fcfcf0dd20506655d84c80e7d5f90c520328949488480ac280328d202388ef474c80700a211112014a15142b48016d3f138f1ff6d4c5c2547f8241331b71fd9155dc4bc7f28e9272811fc2dae4c3147eed654d3391fb4075558447eb2a1250cb1fa55c8846c47e7811510fb1f969aabd16c7e3cc8692291f5b84ef46a47d51001142b1f4cdb33c41c7d1634674f91f3e27524d9c7cdb36eb31f1f2f7ec5c4f47ca09b9d1251f0afb9648a47bf1ce1723f1ef5362c4c2c7bb782070e71ee688d8483c7b7cba731571ed7e9cac7547b427c4f2071eb39524c5247ab15faf11d1ea519e64b4c7a771fd713f1e80a953d6a479e556212631e7215b4432c79ab96c917b1e63abe844b4795504dd7371e4e11234ed4791b374b2271e3f80404f2c78c51ddf15d1e29fd4c441c788b1efd1371e1438abc6fc78348e1105d1e05e6f9c33477faca734311df02b35c50477a3f67921b1de1e2c04d34776b02d71bf1dcc889f45547715538d0ef1dbe193cca5c76db74b51f91da8b02bc4dc768629173df1d9a632fc72c764d34a50951d8534da43ac75f8592b5571d76e590499475bef33128d1d68afc8425c75867ec31291d535fa8553c753134291d31d454e99c06c74f8a68f6fd1d371bbfd8d474a39ae111f1d1aae5d41e4744eac830ad1d0ca6a3c2bc73ddcce30e71cdb57fcc38c7335228b1911cc63085c9dc72fd172918b1cb8563346ec728d9a272f31c9c5eefcc0c72558c430cf1c8e5200445c721d53c905d1c79603bc62c71ae112b0851c64945fd764717674e32bd1c568a7ac6a4713e3b311551c4899eec86c70eb24dd2351c33bd3ace4470b35c6f0d71c1ed848c20c704405c51b51c0a1512ccec700cdcdb3051bfc40f5451c6fd57cc31b71bee77ecc65c6f9dfe4d2a91be095ef486c6f668cff0d11bcbf2e4c69c6f13fced0811bb7320a47146ec15f471fd1ba969c9c7146e8a34e51df1b9ba69d43246e5348ed1111b8e113ac3146e1ca3a31a91b797a6ec1fc6dca68c12851b6bd79546846d9402ff4f71b5e1ab9c0ec6d5ce64132d1b50737848cc6d0b68bd0bb1b3c136045fc6cd52be506d1b2e900f4d446c9ed25f2b11b20f5abc8c46c6855550951b1331eccd546c3158032ed1b05801d477c6bfab43d0431af7db08c7146bc443db23f1aea5cdfc4346b8e76ff0dd1adcc4f4ca346b5838e72611acf5a4645ec6b077c312531abb3938c3ec6ad150772d71aa6c4ff43546a8071e33551a99783544b46a4abb431791a8c0a594c2c69fad0c324f1a77fbcdc5dc69c4ec5b0e11a63dc0f45b4693ea5d11851a42468cd4e468ee93951611a34f1acc78c68b9337b1491a27a195444c6883b9e902d1a1a4c02c39c684e818f6a11a0d0d6c49a4681990192e319ffcb13482467e4504702f19f26604426c6794a86b05719d7e94f414c67453a5317119cab0e7cc7c670ff0c711919bd62e8c6bc66db9fb50cd19b055b8c1c4668c76e3803199c8994ce7c663d109b17f1988a0dfc89465edfca13351974e6bc431c659f3879421195aad135064651b609520b194069ad43dc64e7d20d1671933646a42ec64b3c6290e519265f7a5104647f5c4b43d19195599448c644b44a914f190c4f6143bc6416e21f0f518ff2c8842ec63e2888710318eb9fc043b46395185950718debe8641dc632d80e713318c4eac95acc62f9e09306f18b7ee414d8462c53f8b11f18aae748c0dc62921c2d18b1897a181447c622ae1d11dd187dcb39c65c61dd744514918641cf9c54c615d74f129f18511d89da24612ac81916d18445ffdc31460f846f70b31837a327c52460c4d411527182ad015c7246091e989125181e191744f4605f22d1075180b06e243646012d4b106b17fe3ce746ec5fdf8f3311717f1837646d45faca97312717e4d323c0ac5f79e5df26517cb7ed0c7c45f147edf07117b87c28cda45eaf699b06b17a58202c59c5e7cc30b48f1798e472cb845e4a4795261178c5a7442fc5e1834571ad177fba6ac28c5de5bc9507d17731648c3345db3168f08d1766816bc7845d80ff15123175a031044d45d4f15213b3174d770bcaac5d1cfd7b1d51740eaac41145ceaa8d122b173465e6cb4c5cb864151011727df05c0d45c8682ed13f171b7482c1dc5c54eaab293170f07fbc4445c2353613bf16f621de44945bbfa8d13b716e9bed1442c5b8daf4d09516dd4870c6dc5b5c1c7905d16d0c0a64e8c5b2a4fe107d16c461eb45dc5ae05ec10f116abe6bcc0dc5a96b5f70c9169954b4cb3c5a4cc82f1af168d1e3e42745a1c097f6fb1680e035426c59eb1bb5115166e7e6bc1a459a16b1314f16623c6bc47c5970ab0731b16561132c2245927405b2751643a39ac95458f64fad221163787ffc97458ad33c711d162535924bfc587bff5d37d1618eaa0c8c4584b9f2d1d9160cd01f465c581ae1071471600ba86443457eac26523b15f4ac2349bc57ba10c10a715e881c643e45789dc610d115dc5d08441c57590e0d26d15d03b18444c5710e7a31e315be4c77c1e456e0a56d33915b23542461456b04c453e515a62166474c56506f6f1eb158e308f427c55f13eab1d315765909552455c181c527b156a472a4304559121db063155e502a41cc556176bf3a11552695a48bc55324edd0f51540a105c3cc54eaa7cb0a11534c483440454a387b51131522f712cc145474092334d15170b75c5ac5444539312f150b1f1844a45414bccf08714ff57c144f453e5ee3f2e114f394cf41d453b6a07105114e1dd8642ec536fce971e514d6079e435c5340591107714ca2e7e43d4531164e919714be862942ac52e2bc8d21114b2ddb042d4529d045358114a16813460c526dc43112b1495955bc72c523efba10d114840b05458c51f8e4bd23b147850a2437451c9e96b0fb146ca84441cc519b40e905d146110654a94516cc5990a1145550864814513e2fd334d1449bdcf41c450f863af13114329148c6d450b3510d2e7142706f248ec50851e7725d141b76cc4a7c5056d9db105140a3fd847f4501205e707d13f9269f41744fcd3b0f0ef13ed8d2ac31c4f9f468d12713e210bfc5744f7145e32c313d696b94b844f43755310d13cb3266c6844f15b10908313bfb7c4c3c44ee81c5d08513aeb089c5fc4ea44e1d24113a34f56c1044e6012b90ad1392534eca9c4e32c3033391386f7b1c3b44dee4c5d2031375db8a422c4dc12615077136ab2b84d1c4d93e1f3067135f57dac3bc4d6694bb0591353f3e3c6644d39259b1dd1348a86243e44d0c3b210ad133d61374b844cded0f52d513320d40c4ac4cb17f651851326ac03c6f44c8422451d1131b70af4ca44c5733370fb1310432d52f44c2a9a51255130505854e744be73b5708b12f4394e497c4bbac0fb13712e93435c2dc4b783b7d15112d87e1640a44b4b9bdd1b312cd6497465c4b1f816316712c2417bc3544af2f48f10f12b7302b475c4ac698c30b912a67b2f4c144a83ef2b115129b728f4f6c4a57d4b748112907f25c8a44a2bdd332d51285558dc3ec49ff32970dd127a3b5ad53449d353bb24f126f4a4f4d8449a6fbd312b12644bf256b4494f5d7b041124e673ac25449238c831f112435f3943d448f785dd1f312385e56c3b448cb8c330c512227387c73c487415ff05f121775a756644847df650b5120c8c9b4714481c6b7322f1201a312c40447dbd29f0e911f17ea0471c47b094cf33b11e6adc3601c4785125b1c311dbdbe049844759de8d3fb11cbae624894471929b315311c0e2124e8446ee080119311b60e3ec67446ad5b8517911a08b5bc874466cd91b1031195d957c3244641e24b065118b1043c3bc4616cbb10df11805da6c7e445ebd58b15b11759514408c45c0f01104d116ae81244ec4595faaf4d9116025c2c2ac456bc5c913b1155a747ca3c454136d5139114b095dc1ac45171b3b2ab11406af6405c44ec40471531135cdf2c38c44c23013129112b3bf144944497b0cb0411120af7ac644446d703f01111160e0a4e6c4443437f163110b824146444418ad751171100e12e424c43ee3c5906710f653ac442c43c42da106510ebbf5ac9c4439a0de909710e15790416443704b8f0f510d6e1a3485c434676e909310cc62274764431c7d991df10c1d758cabc42f2887f3bb10b776b4c56442c975fd39310ad2e06c284428b26592db109d79974f34424c338b0ff108dcb2140fc4222c24f0ad10839be3cefc41f9b09d07d10793e8747d441d0168d0a7106ee267c8fc41a7032b29f1064a6ff45c4417e1b5304d105a55e541c441548e9d0e7105001da48e4412b68ef0d71045b72bc62441023a17051103b6b86c08c40d8e39759d103134bbc46440b077a71bd10270be541944087581d13b101cbd6bc5bc405e55f56bd101273b8494c4035ae651ff10085c9cc2dc400cb19f0290ffe085341dc3fe3dbe11510ff3df49c6b43fbaf0df22d0fe99cf3d1843f9229f12ed0fdf774e552c3f69bac70a50fd56f16c1f43f414a971150fcb3ad643a43f18ae610710fc12d38423c3ef039b733f0fb6f61f43ec3ec7808907d0facc11bd0a43e9f2d651930fa2c371c02c3e76e4b51710f98b3c3c8cc3e4eec5d11b0f8eb3ca453c3e2696b708d0f84ab9353c43dfe7faf0870f7aa6e5c86c3dd6ac310710f70b8bdc1743daee0310cf0f61aded4a643d72fdb90cd0f57b49743f43d4af91d0b30f4db8cbca3c3d22e70f1e50f43ce3c45cc3cfb3b330730f39dd5044dc3cd386796a50f300481cf343cac637f0690f261d45c2ec3c84951b1850f175f57c7ec3c4966ab0db0f0d8b2fca643c2255cf1750f03abeb43843bfb041d1e30ef9de0446a43bd3b37508b0eeff930445c3bac19f30710ee618e2c4d43b84d7031730edc64eec3643b5df9b70950ed28daacabc3b36d8ef07d0ec8db4fc51c3b100eb925f0ebf13c3c39c3ae908c53cb0eb562b7ce6c3ac1f3451010eabac19c8343a9b40814fd0ea1ea804a543a74480b0cb0e983f2ec2a43a4da1690d10e8e9a45426c3a26f7c30250e84e1c6c35c3a007d7d0470e7b4d44468439da06051130e6cfb23419439a0957d07d0e636088441c397a2cab1670e59bc01c2a43940895324f0e4b5abe46cc391a47750590e41dc79468c38f3f18507f0e383862c3a438cddacb0f90e2ea1b2424c38a7c8972930e251ab3c83c388159273590e1ba4afc83c385b55c90590e1210e241943835718b11f0e0884274cb4380f05216c50dfef7f7c2f437e9214915b0df59602c35437c338670ff0dec1ba6c49c379d54ab1950de29886456c3777a1e92e10dd9302c4bbc3751ddb32250dcfb7d44214371969b113b0dc1ac93410c36e109f505b0db393d4c0e436bba50342b0daa38534404369657190cb0da0e32040a4367114071c70d97a7cf483c3639775913b0d89b49dc18436145a931750d807337c8c435ef209d2930d771d99c32435c9e8370b30d6dc91d417c35a4ce6703f0d6486235154357fe2010d10d5b64a7c204355a9d7f0390d5213f644b43535f9bb1970d48e361c6d4351118eb09f0d3fb44eca8c34eccb230f70d368f4640dc34c853ed1510d2d85bf461434a3eeb32150d2459e74f6c347f0d4f22d0d1b40a44464345ac4832450d1227f6c09434364f030950d08f7f3c53c3411c98f23b0cfff5aa489c33ed7f071250cf6e844501c33c98a791ef0cedd483c69c33a540631430ce4c0334cbc338116510ef0cdbbd9f49cc335cfcb30230cd2ac9246ac333897dd0790cc999b0c83c3314df310e10cc0a0fcc07c32dec0570d10cb327a5d42432ba59934370caa07f64b24329688dd1370ca12f9fc2cc3272e80b0270c9841fe414c324f3d2b0b50c8f4d16d004322b77870590c866b4849cc32080f0f2870c7d8735436c31e4144326f0c7494b8e0f431c035e51a30c6ba82f4614319cd2850db0c62c206c1c431796daf1bb0c59e5bd5b3c3155d60129b0c4c9fc6438c3120fe8109b0c43e0f4c21c30fe11f308f0c3b2355c31430db03cb05d0c325f18c3bc30b7e55d1470c2988d0c6e4309460275070c20bccfc24c30601eaf1850c13b2014364303d0dbd1fb0c0ada3f45243008a6b93cb0bfdc687409c2fe5d7110710bf51197c3a42fc2c7d116d0bec5620c4dc2fa006bf0350be3b668c0342f7d9eef08f0bdb196d41042f5a9c590ef0bd2626cc5d42f3858d51d10bc9dc4e42942f1646030c30bc1407441642ef37fed3230bb896b846d42ed133053910baffcb842a42eaedda711b0ba78590c2f42e8d18ed1310b9ef77ec1642e6ad1fd0470b96710b434c2e48ab852410b8ddc4c417c2e2643071350b854a3d444c2e03f9bd2a10b7cc4b2c3cc2de1eaa318b0b744a0d4bb42dc06e512450b6be43ac0dc2d9e9c030810b6372dc47042d7ca91503b0b5b024dc8942d5b6e0d1fd0b52a7cec0a42d39e18b3dd0b4a43adc3fc2d18143b0910b41ca93c3442cf6911d04d0b3969abc2642cd4f7471070b3118acc49c2cb3f1d50710b28ce74459c2c925d5122d0b20650ac1342c70d2a717f0b18028ac6042c4f63832150b0fa5c2c1b42c2e485f0230b07731cc1ac2c0d61451c50aff3891c2d42bec5e8b0650af6fae7c0ec2bcb511d0b10aeeae9ec47c2ba9fefd1970ae659f846142b88ea4b1510ade193cc56c2b67db1d0770ad5e37845242b46e5e31210ac572c8c02c2b057ecb0d10abd43b7c0bc2ae4655f0db0ab5040ac23c2ac3ef3519f0aacf55ec8242aa387b511b0aa4d7cb44f42a82e74b08f0a9c9cd7430c2a6215fb0b30a94844bc2bc2a4196ab0c90a8c4f29477c2a20d30119d0a84303f44142a0084df0e90a7c205341e429e016c304f0a740a39455c29c02d0915b0a6c1299c16429a008812ad0a63f1c2422c297fc79d0150a5bed704884295fdabb05f0a53f575cb6c293f7a0116d0a4bdd3a4b7c291f89350470a43ed84c2b428ffa5811310a3bf34c4cb428dfc3b30d50a33fad3453c28bff57d14f0a2c0689c74c28a02ced14f0a24193148bc2880788f30b0a1c38274464286101f108f0a1447c54654284125150ab0a0c4c35cad42821528f0fb0a047196c50c280218a31db09fc9937452427e28aa903b09f4b1db462c27c2ab1d05709ecc0d4c1d427a349ad05f09e4ec89d33c2784272f14709dd25d0c72c2764b7e707b09d53cb2c7dc274562e906109cd660943942725da2303b09c5931ac3942706890f14509bdb9d5c25426e711d32c309b5e3cac40c26c802351a709ae30a0c3d426a96e5103b09a6823e46d4268a8d650d7099ebde3428c266bc39d1cd0996ff9bc53c264cac0f0d1098f5774c234262e2adf4130983ebb8cf4c260056f706f097c440dc79425e1e94318b09749d244be425c319b306b096cfcbcc41c25a4d92d00b096562d0c6dc2586337d0af095dbbe2c0a42567d9070d109562561c1a4254975bf129094e9568c3ac252b46fb3ab09471b5b40cc250d281f40f093f8a47c58424ef17e11310938040449b424d1088d01f09306b2dc64424b2f1cf07d0928fcd4426c2494b29f02b0921725fc1dc2476e2330590919f127cd14245907310e309128e69c1ac243afaf92ed090b0f23c5dc241d622d05909039bd4c44c23ff9f3b11908fc2a75c40c23e1af530a708f4b33b437423c415431d508ed531cc1dc23a6730308108e5f0c647f42388c70909508de85f8c9ac236b051103d08d71d1dc25c234d58db1cd08cfac77c09c233041e718308c868d8421c2312e3ab04108c106dfc68422f58cf50ef08b9c800484c22d8aa3d07b08b28bd2c08422bba44510708ab2bf043ec229e31f305308a3eec243ec228162b9323089cb09e417c22645ed7021089579dc4194224757f51ed088e4505c1e4222ac3b510908871aba4164220e3dd90e5087fff98c04421f1c5110490878ce09468c21d49f1d0b908719a77407c21b821a904d086a796942fc219b7b2d10708634b62c58c217ee495313085c1594c32c216232e70e70851800544f4213794174e5084a5052cee4211b0a2114b08433599c0d420fe88c3043083c1ec5406c20e2221509708350522414c20c61a3d06d082df764420c20a99f7f05f0826e703467c208d65e5149081fdf3245b4207166690710818d18440742055712906b0811dab4540420394fa9023080ac697c04c201d6fd92210803dbabc6742001d02126107fce51f465c1fe5bce102d07f5fb97438c1fc9e6fb1a907ef0128c5541fae39690a507e82159c1441f92a4fb0ef07ddad6cc7b41f69461b0d507d6d80ec5841f4d633703d07cffddbc10c1f323d791cb07c92001c1b41f16bdbd4af07c24bdb40f41efb5fa359707bb6932c3d41edfdcb905b07b48b62479c1ec4634f16107adba31c1c41ea9755b05907a6ef85c50c1e8e291d04d07a02c42415c1e7326790830799689c40941e58253321d0792a814c2641e3cb20f02f078bd4aa42dc1e21d51f07d078511ab4b441e06df7f187077e616fc2241dec4d0b2690777a52bc0a41dd17d351d30770fefc410c1db6b1c118b076a420bc58c1d9bc6010df076394d741f41d811bd509f075ced40c2e41d667d2d2c107564bed43ac1d4bddc11ab074fa42a41f41d3159b30810749142341fc1d17038b10b07427ab1409c1cef8ce328907388fc3c1ec1cd51bff0190731fff0c1941cbaea1506f072b7214c54c1ca0b4e90e10724da0344fc1c866f2914d071e58d7c59c1c6c0c690bf0717bc29c1941c51ab45183071132e540d41c37a2ef219070aa7ffcae41c1dcb2713f070427fcd04c1c03bdcf26b06fda1fec2941be9ab2345d06f72725c7c41bcfe8bb05306f0d08642841bb64dc331506ea592e4d9c1b9c9a1310306e3fa7340f41b82c5c514906dd800844641b694cc103b06d71a1e44bc1b4fde5160506d0ca47c5241b36525104506ca7ab141341b1d140f02f06c4110441a41b037f8135106bdc150412c1aea346d1e906b76a00c5cc1ad109ed34706b1105442ec1ab79afb0bd06aabf7447141a9e3c9f1f306a46fa445b41a8524fd1b9069e201a46941a6c06270730697d94142bc1a531d9b09306919dd642041a39eefd121068b57fac0741a21228b1fd06853057c3241a08187b07d067ef34f42fc19ef45fd0990678b277457419d666f30f506728b54420c19bdb907123066c54a9c56419a514fd1b706663b5f43dc198c65570ab066002a0430c1973d77b1f90659eef8c734195b6a7f0af0653c7a6444c19430f7714f064dbe17c5e4192ac2e937706479d37c084191223313230641768cc4c418f9c61f0a7063b5e3d494418e1293903b06353a95c31c18c8c0e7093062f25bec52418b00a2b125062912ef46dc189833c302906230f30c01c18804d732b3061d171b420c18686ac10bd06171d8c474c1850797910706112006ca0c18389ee50f7060b2772c53c1820ce33357060534f7caac1808b70925105ff3833450c17f12df51cf05f950f0443c17d95f7516105f360b1c1cc17c1daf310305ed85c7454c17aa26af1e905e789e342b4179259591c105e19e834434177abdd905705dbca09453c1763705321505d5ec0f45b4174bec430a305cd1874c4cc17289fb33ad05c73d1fc86417119bdf1f505c181b142a416fa57632f505bbb588c5cc16e32c353bd05b5ef55410c16cc222704305b0178548cc16b4bf9b00f05aa543fc134169dc2791b705a48b9cc2f41686bb8d123059ebdbdc624166fc9e105705990a1b41341658b3a51c10593598dc49c16420cc106b058dadad42ec162b67dd047058801b441a41614b56308705824ee7418415fdfd09083057cb16ec20415e776ed0e305770a32c2e415d0e4af26105716a4f46ec15ba1081063056bab48c34415a3531d05305660a43431c158cf9b11ab05607c02c1dc1576c0f3095055ae35ac1bc15607f0f05f055546cb4b4c1549f837039054fbb90c2dc1533a24f205054a2053c184151d65a321b05449e21444c150738e3077053f1d2ac28c14f10cfb05b05398a11423414db2519233053404a0c59c14c54ab5081052e8e42c46414af06af04705290c7247cc14997dfd04d0523a1a1c3a41483a1eb071051e1fd1c1cc146da4f91fd0518b00fc1e41457d02919305132f3e420c14421adb1b3050dd900c704142cc70522505087449c30c1416e4f7037050306aa41641401509910d04fd9707465413eb7bb328704f83775c61413d66fe929504f2eff5479413c1242102904ed90f94d3c13ab8d730a104e840ae417413961fb312b04e2e53ec20c1380a2af01b04dd8b7bc114136b89ef02d04d843a640c4135677d501104d30d2741dc1341996502b04cdcea84704132c9c9d47304c8845fca241317f74940504c35e4dc2fc1303059105504be1c4ac13412edc62304304b8c8d3c2e412d8bc3b02d04b39919c04412c3f47f16d04ae6c11455412af97b914704a94c91c25c129ad5012f304a41ab34044128629ab24f049efb8e486c1271aa974610499deb043a4125d2f950290494befec11c1248caaf10d048fa67e45ac123449d70e9048a7db3cb041220000b0a70482e2194a0c120160070c7047dc175492411ece06d0b90478b16fc49411d8b6070ed0473b3d8c33c11c47d231c3046e9aea42ac11b052891c704698fa641f4119c3665135046482ab4394118815b94a3045f87d7c11c1173fc9b23f045a8ade48f4116078a1047045598c9c1a4114c59b31f70450932bc0d411387d59203044bac86c6241124ac4f1fd0446bcc844b411111c630950441d74041d410fda55f01d043cf417c1cc10e9d28f14d0437fbe94d4c10d5ec29085043305a1c66c10c2630703b042e2dc7412410af17a33eb042953d7426c109b904d01104247233c1c410880f9b293041f95b2c44c1074b3cf041041ac3f5c1f4106136770ad0415f1b9c0b4104dfed714f041111a042ac103abf45053040c4b0ac4cc1027a31517f0407856ec4e4101495032810402c086c0e4100171810c503fdeeef42f40fee666303703f93875c89c0fdb56a12bf03f47993c4ac0fc86a6508103efb939c9440fb57c3f0bd03eb112a44240fa2d76f07b03e66049476c0f904af921303e1bea14a4c0f7d82e328b03dd0014c2b40f6ac26d47303d85d7cc1c40f583b5f17f03d3b51ac3ac0f4586db0c903cf073e42040f32b93f07703ca5e5646c40f2071e514d03c5d29bc7ec0f0e05630f503c13e51423c0efbb29f02b03bca157415c0ee95c9d0f103b815d846840ed755050cf03b38c5f42a40ec52fbf0ff03aeffa244f40eb2d2652e303aa6d19441c0ea076072e703a5de45428c0e8e5f3f48d03a15b47d16c0e7c4e2f2ef039cd741417c0e6a636130d03985142c0840e58608b0150393e3af43d40e468eff171038f66ca44d40e3488c9151038ae2e448240e2298390a9038677a243a40e10daa50710381fa6f49cc0dfef8ad01b037d825743e40ded353d05b037919fb404c0ddb9aed0a50374b5dcc32c0dca4de710903705fdc40ec0db8c58703f036c054ac1bc0da75ec30830367af9bc2240d95ec4710d03635104cc540d8460030df035eea6641c40d7302210bf035a9b65429c0d61efb10cb035652f4c0bc0d50ccd9065035214f1cb940d3fa2ab0d7034dcc4dc77c0d2e9f4b09703497f4ec20c0d1d774713503454000c09c0d0c44190ad0340f874c1940cfb64a3011033cb425c1240cea595718303387ddd424c0cd98e532090334497a42240cc8c07703503300e56c4a40cb811fd035032be26e46dc0ca721bd0690327af0241fc0c9659f30f303238000c0d40c85d50f16d031f6681cb540c75448117b031b4eddc1d40c64d4f702903172493c2cc0c54773f013031307e045e40c43e1871cb030ee43ec1a40c335e81045030ac54840ac0c22e9f51fd0306b126c2840c1281371a5030293b946540c02571121d02fe9130c2440bf2031f22102fa860bc1c40be20cb304102f68108c69c0bd1dc1701b02f26ea6c3140bc1b5db09502ee6c5745e40bb1be4909b02ea661f404c0ba1c60d03b02e67440c7640b91c99736902e26895c1c40b81af2b1b702de783cc73c0b7222d108102da8d27c1940b62545b08702d6979fc59c0b5290a90f102d2a791c4bc0b42cd3d0c502cebe90c2240b333a9508902cadac0c9ec0b23c8f116702c701fb430c0b14293d03f02c32183c1e40b04a6df0f102bf4351cd7c0af543f104102bb64c1c2ac0ae5c34d0a102b77802c4540ad63c9f03b02b3a65f44d40ac6f27f08d02afcf21454c0ab7b82922702ac0859c1e40aa85a971a702a8290fc13c0a9928810ad02a46029431c0a89cf7d07702a08c5c423c0a7aa77d08f029cceb1c3340a6ba8a7053029903a0457c0a5ca74113b0295426cc6240a4da44711702918917c8ac0a3eb07717b028ddb444b7c0a30197707b028a2936ca340a214c5307d02867374c0cc0a126ce71bb0282bffcc20c0a039723063027f0aad43bc09f4e4511cb027b6731c7f409e656c703b0277bfcf427c09d7bdb318b02741d14c3e409c93f31185027083a043ec09baca1b047026ce846c35409ac5ac90c702694bbf40a4099dec5f1990265aa3141d4098f5bcd0510262142d4d1c0981111b331025e8021cbd40972d7ff06f025af1f649140964954902902575d8c47f4095644691310253ce22433c0948494508b02504f8dc20c093a47a117b024cd28b4234092c49cd155024951cdc24c091e54490450245d57947dc091068c705302426233424c0902b5a9255023ef689405c08f4e665053023b7993c7a408e6f3c305f0237fde942bc08d92105129023493e5c59c08cb63491d902312619423c08bddd3705f022db8efcd1408b0249905d022a5e43c5b408a2a8b906b0226ffa0c19c089514e30dd02239cdfc56c088794892a102203a054454087a2b33035021cdc90c52c086cb92b04502198488c0cc085f6087101021629dc41040851ff9f18f0212ded94ffc0844e2a7165020f9704c45c0837caf90c7020c43074924082a7e4d08f0208f4b9ca64081d4f8d09b0205b19641540810354519102026f0546dc08033c5112901ff3a7c42c407f6512704501fbf3a9c23c07e96dbd1fb01f8ba21467407dc53610b701f57786c95c07cf77f10b301f24b01c0dc07c2acaf04f01ef1145c80c07b5fb070e901ebdd07c0d407a923992ad01e8b376c254079c90f901501e5939145e4078ff6f55d301e2699d46f40783589106d01df45a8c1240776ba1b1db01dc1fd7cb9c076a43ad1bb01d90084c1fc075deacd0a701d5f729c4740751a98314f01d2db1d47dc07454f8913501cfcd0150540739132715301ccbb4dc474072cde8520701c9b960428c0720c0cb06301c6b26a413c0714920915b01c39e26c0cc070871d110d01c09d27c94406fc8daf00d01bd9c515a3406f0541f04d01ba9513440c06e456e702301b79783c07406d884e322f01b4a392445c06cca60302d01b1aa49c08c06c0cd6d36501aeb40c480406b4fd8105101abc021c60c06a92a930ad01a8cae248f4069d2b4d19101a5d480c914069178ff10701a2f31a47240686003f02d01a01856c224067a922713d019d2de342cc066f0755263019a48dbc31406637d510b10197712f40ec065803570ef019497e446a4064cb1272330191bf7a411c06410c5d2b1018ee151c5240635e033053018c10b041a4062a83b308f01893cc4cbe4061f7cc301101867c0b41b4061484c93370183b864c1ec06095a0d1550180ed50c40405fe3b37081017e285fc1d405f301e5141017b5eddc1f405e809e303b0178a485414405dd1b7b12d0175e62542fc05d20bb7089017327aa402405c72b4b12501706bfe423c05bc5e4d031016db3d3ca1c05b163ff057016b01f6c1ac05a6b76d03b0168517f40c4059be74317f0165aa6b4884059150f31b90162f9a3c91c0586ad290a30160561f4854057c2633031015db1a0c22405719d3b1ef015b138144340567117508901587d9cc164055ccee50f10155e748c0d4055259c50a70153491442fc0547f23b1fd0150b39444c4053dabdd1a1014e20b8cd140533686f1b5014b92cdc3fc05291a8b065014902fac13c051ed7f705f01467c0347340514e53510d0143f9a8cc54050ad6811a70141701d413c0500e85f13b013efbf4420c04f6faf907f013c82ccc80c04ed0da70af013a07ecc5ec04e31727099013786dbc09404d918511c301350fee4b8c04cf64b171101329ddbc57404c5bba92b701303465c32404bbe1bf15b012dbf02c1f404b23255047012b5717423c04a8808b3030128f2a8c034049ee7d110101268435c24c049538e308101241ef0c33c048bc1d905f0121c179408c0482658d029011f74c4c31404791de5087011d197d407c046fb58d175011abc1742e404663d87389011865c144cc045ceb6702101160d21461404537a812ab0113b8284384044a4009061011167a6c1fc04411cbb17b010f289fc27c04380c37141010ce136c42c042ee951161010a8e874b9c0425bac904d0108524d434c041cd1010e50106120c411c0413f43103d0103e0a1c4cc040b16f103501019e44414c0402129509f00ff61aa420c03f926930b100fd3423c2ec03f06fef1a100fb0ad6c61403e7ae3116100f8d4fc408c03defba702f00f6a83a410c03d653d109b00f483ecc1f403cdbd9f00b00f253d8c19403c50ea512500f03179c13403bca53912500ee1476c56c03b4160901700ebffa5ca9403abb8d302900e9d709c1b403a3368506d00e7cb62417c039b0f1708300e5b78743fc0392b3e102b00e3a3ac44ac038a5c9901b00e184acc1bc0381f24d0df00df6e8fc2a40379847304300dd539042e403714e3b02f00db528d404403693f8f06700d951eec19403613c6107300d758e841dc03591e5906500d549a4440c0351224f08900d34e2444340349221b04100d14d13c17c0341391b0b900cf523dc27c03395b1b03500cd5b8fc08c03318cb504500cb721dc6e40329e08116500c9823b41f403223c5520900c790f6c1c4031a773103b00c5aac046ac0312cdaf01f00c3c34640fc030b490700900c1dbf9c36403039b5d0bd00bff4a6c32402fbff6f08f00be14ebc7b402f496c502900bc367a40a402ed209714f00ba5834c86c02e59d0f04700b87b3943b402de3b6f09500b6a15c420c02d6ba590a700b4c5aac12c02cf668922700b2f5b0c55c02c841a706f00b13376c04402c127eb1c700af6285c34c02ba048916100ad9a4246a402b2d27900b00abcb9b441402abb60902d00aa0dc7c67402a4bd0905900a84aca4074029db23120500a68ed7437c0296d2e706d00a4d086c09c028fd13709900a3137ac97c0288e6870dd00a1621cc1f402822e49119009fa96642d4027b42c9041009df95ac80402748b652a7009c47a146e4026dca510d1009a99d741440267195701d0098f458432c02606545259009745cac05c0259c63f0670095a131c18c0253459915d0093fdb140ec024cc7ed09b00925e4545240246326f0b90090bbc644d4023fa8a1019008f1d5ec03c02392fc313f008d841dc12c02330149157008bf349c80c022c99cf183008a604e427402264a7d1790088c70741d4022001e907700873823c2040219b87b03b0085acd742f40213aa530b5008425e447bc020d8a490db00829d1dc30402076395215008113f04144020147e9045007f9362456c01fb43cf045007e0e20c11401f547dd12d007c96b7404c01ef705b125007b2542c18c01e9a7e91a30079a4be46bc01e3977305900782d83c39c01ddceb30270076bd44479c01d811ef0bb00754d1a452401d254031490073e036468c01cc9ac303b00727792c2c401c7208109f0071133f41ac01c17ac3229006fac094f1c01bbf21f00d006e4c0742ac01b65ce30f1006ceb88c37c01b0f1cd0f9006b84ddce6c01ab6ba929d006a2c7b40d401a5ef6104f0068cc29405c01a080df0e7006777124264019b1c6300500661fa141240195e0d50390064d1b2c56c0190a29318700637d1a4044018b66ef4d1006231b2c33c01863f8503d0060e6d2c4dc0180fc7303f005f98f3c47c017bc741105005e50c341140176b8d3233005d08c6c31c017199e305b005bc3eec7f4016caa1d05d005a8ba440cc0167b417251005950ea46140162c3411b1005816e7daf4015defaf0410056e036428c01592cf90610055add1c3f40154459109b005474ef428c014f77eb02d00534586c054014ac5d722500521a844bbc014613c51370050eb8741a401415d9d0e3004fc094c2cc013cbcdf1af004e9a5d4314013818af011004d727940a4013389df04f004c5007420c012f0d91093004b38bcc0fc012a9f750d1004a1a8bc1c4012617f50f90048f68447440121b72d0650047da564194011d39890930046c5ba47ac0118fd270530045b591c2740114c2632930044a80d44940110857f03b00439719462c010c4c390790042892c424c01081c6f109004185a642440104020114500407f5c443c00fff551035003f7a2cc1ec00fbe05707b003e74d1481c00f7ba3f095003d6e1b45ec00f3b2f111f003c6cdb41ac00efc3e3021003b769c4cbc00ebeea51ad003a7e7ec0ec00e8063102b00397e83c63400e41aed2ff00388be8c03c00e03a4f08f00379224417c00dc67ef1050036a10bc1bc00d8b30b04d0035b57dc0ec00d4f5911290034c8c1c19400d146d90d70033ddf8421c00cda7b51030032f383461400ca150d0cb0032133f459c00c67c0911100312b11c2cc00c2e7810fb003049b2c15400bf784b023002f6d90431400bbfced065002e9050424c00b894ef1e5002db90e468c00b539a5053002ce139c0a400b1d6c90bd002c0fa0456c00ae989b183002b3cb6419c00ab3185229002a6512c13400a7f7b30c5002999c8c3ec00a4bd0b03f0028cbc3407400a1a56b0330028026c4134009e76fd04900273a43c074009b5fd91e500267628c244009852890bd0025b187c19c009540ef07f0024ee5444fc009233a50bf00242c2341dc008f2baf1cd00236ac4c9d4008c368f01b0022b1ec44ac00894f9d0330021f955c41400866fe30b900214393c9840083a6790590020908f40ec0080e9931e3001fdf83c58c007e1a270b9001f2da44314007b525d185001e7bf045840078982f07b001dce90c32c0075e8810b3001d27b9456400734fe3187001c8053c4840070aa0513b001bd91bc44c006e25bf2bb001b3886c5c4006b961d07d001a971b40c40069281f1530019fcb040740066aaf503500195c0f433400643a030f10018bd7940c40061cb11177001825534164005f7e7b02f00179118428c005d1edd0290016fea0c164005ad32b04d00166ce1432c00587ccf0c10015d5aac2e400564a1f11100154a8cc0ec00540f170b30014bce044dc0051e51b1bd00142e5e4484004fb4f70530013a6b3411c004d8bcb06f0013208a44e4004b7a5720700129eb547240049728b0d100121a74432c00476bcd0ad00119d0ac13400457ac508500112262caec004393090290010a50dc41c0041a9cd0a700102df2420c003fbdc7037000fb11f417c003dd3830a5000f39e442fc003bfdf703d000ec6d74574003a2dd3095000e554c42540038777f1eb000de46c40940036b2d9017000d755ac1ec0034f885097000d08f5c0dc003358430c1000ca0fc40ac0031a9330d1000c33c5c1f400300d430b3000bcfaf42f4002e77850cf000b6cf5c2cc002ce7bd0df000b0803476c002b609d0bb000aa90840e40029e30f08f000a49b3491c0028661910f0009eb8a414c0026f9e10630009926d41dc002590b10cb00093a564134002436cb0cf0008e348c0cc0022e01303500088c4a41cc002186f90dd00083774c14c002037470c50007e346c16c001ef2f9059000796ec432c001dbced037000746dbc1dc001c83170350006fac3c084001b5c710590006b1514144001a30cb0c90006681dc0cc0019141302b0006212241940017fe430830005dd7442440016eacd053000598d5c2840015dea303f0005565642bc0014da8507d0005155ac2fc0013de0d03d0004d7e243140012e43700500049bb4414c0011fbbd0ab00046312c764001115f905f00042950c41c00102fa10230003f115c064000f5b1f0470003bc3d4284000e8483011000386bcc514000dbaf7017000355e1417c000cf1c109b00032440428c000c2d230ef0002f485c0bc000b749d1190002c6284204000ac2eb0f500029c45c56c000a1abb0410002719b414c0009721305900024925c0cc0008d6bb1bb000221d040ec0008392f0950001fa4bc15c0007a5ed0470001d782c4dc000719b90590001b4bd41ac000692c510f0001936640dc00060e570c5000174c44204000595cf05f000156bcc21400051c7d03b00013a14c3a40004af4b01700011e3ac26c000441c506b000103ea45b40003ddef0650000ec4f40ac000380ab0390000d545437c0003248f0b30000bed241e40002d2c304f0000aa66c184000284db077000097fac24c000239ef0a50000859b44740001f6ab06b00007567c07c0001b5e105f0000658dc0a400017b0f02b00005816c11c000146a103500004b3dc0a4000113dd06100003f5540740000e819019000034fac10c0000bff300b00002b9340e400009c9d0af000022f6409400007e0505500001ba4c134000060cd01d00001537c2040000496306f00000fc3403c0000357d01100000ba14134000025bd02f000007d2c01c000018d104d000004d3c07c00000f4700b000002d440440000080f00d0000016640a40000036d0250000007f408c000000f101900000014c0340000001100100000000c00400000001
private def counts : ℕ := 0x7bf76383dfbb141d32d860e996c206ad6708356b384168fcd40b47e69059981682ccc0b015b44f20ada27903f6be601fb5f300f3292a0799493037e8f981bf47c80dc1b7206e0db8036d20f81b690740d4504806a2821032a17781950bb80c9843e064c21e03259ca0192ce4c0c15444060aa2202f84ad817c256c0bc738405e39c002d6e95016b74a80b3311a059988d02caaa8016555400b1b9c0058dce002b7ed3015bf6980ad7742056bba102b5734815ab9980ab36620559b3102a5e370152f1b40a8f7280547b94029e342814f1a140a6237c05311bd028dc618146e30c0a05e1a0502f0d027e542013f2a0c09e9a2a04f4d140275bbc813adddc09d3cf604e9e780274907813a483809d0b1e04e858f026a1a401350d1809a6e4c04d3724026955f8134aafc098cc2e04c66160260e868130743409776ee04bbb77025b932012dc988096220204b10ff0257c12812be08c095a6b604ad3590255162012a8b10095153404a8a980253f338129f998094e4de04a726f024ea95812754ac091f9c2048fce00243ca68121e534090339204819c902400f18120078808fbc16047de0a0235b28011ad94008d26c404693600233dfb0119efd808cc94604664a30232c6f8119637808c8334046419a022e01b011700d408b3ae80459d7402248e1811247080873f560439fab021859f010c2cf8085e754042f3a90215225010a9128084d6c20426b610212a620109530808437d00421be7021084b01084254083f3cc041f9e4020ebe581075f2c0833f5e0419faf020b3b481059da408274640413a3102070080103803c08193a0040c9d00203ddb0101eed8080b4840405a400200b9501005ca407f7dd203fbee901fb37900fd9bc807e5fbe03f2fdf01f81ae80fc0d7407dda9603eed4b01f65fe80fb2ff007d3e9603e9f4a01f2eab00f9755407c0aa403e055201ee19b80f70cd407b5ba203dadd001ecbf780f65fbc07a570603d2b8301e7aa100f3d508079a8ae03cd45701e5f5400f2fa98078fb8203c7dc101e292580f1492c07879a003c3ccd01e18ee80f0c76c077f82203bfc0f01dedd600ef6eb0077a1fe03bd0fe01dc86f00ee43780770c1e03b860f01da83900ed41c40764b6e03b25b701d82eb00ec1754075f66203afb3101d632a00eb1950074cde603a66f301d2e1f00e970ec07410be03a085f01cfed300e7f698073d0b6039e85901ce9c080e74e0407351f4039a8fa01cc49c00e624dc072e812039740901ca4e980e5274c0727eaa0393f5501c5b9680e2dcb007159be038acdf01c2cfc00e167dc0709f6c0384fb601c1d8600e0ec3006fe4a0037f25001bf41f00dfa0f806f028a037814401ba1ce00dd0e7006e5dba0372edd01b924080dc920406e2086037104301b73aa80db9d5006d0244036812201b3b7880d9dbc406cc55203662a701b2c3500d961a406c4b2c036259601aea5e80d752f406b9606035cb0301ae06680d7033406b6dce035b6e601ab33280d5998c06ab8800355c4001a85dd00d42ee8069eed2034f76801a67ca00d33e500697766034bbb201a44c980d22648068afac03457d501a26fd80d137ec068383a0341c1d01a092500d04924067fcc8033fe64019f06600cf832c067ad6a033d6b4019d77180cebb8c067360a0339b05019c89780ce44bc066fb460337da2019b4fb00cda7d4066c05e033602e019ab1000cd58800665dc80332ee4019927d00cc93e8065fbfe032fdfe019665900cb32c806536ec0329b7601948b680ca45b4064e89c032744c019304f00c9827406499e80324cf20190e2c80c8716006412280320914018ffc400c7fe20063ec12031f609018e7bf00c73df806364b0031b257018d45700c6a2b8062dce40316e72018a3f380c51f9406242f6031217a018872600c43930061e35e030f1ae01865c000c32dfc060d87c0306c3e0182ca900c1654006066b8030335b01814e380c0a71806040a803020530180b7300c05b940601a9c0300d4e017f84d00bfc26805fa84402fd41f017e0b180bf058c05f5cf602fae7b017cdaa00be6d5005f10e802f8873017bae280bdd71405ec5c002f62dd017a32f00bd197805e7a5c02f3d2e017907f00bc83f805dd1c202ee8e10174eee00ba777005d162002e8b1001740ec00ba076005cb98202e5cc1017170a80b8b85405c36f002e1b77017046b00b8235805bda7602ded3b016f21000b7907c05ba2fc02dd17e016df9600b6fcb005b46b002da358016c3f600b61fb005aebac02d75d5016b1a700b58d3405a6ade02d356f016963380b4b19805a46c402d23620168d1780b468b8059fd5802cfeac0165f4a00b2fa4c059590602cac820163b3d00b1d9e0058dad402c6d690162daa00b16d4c0586e2e02c3714016171880b0b8c405837d202c1be9016098180b04c0805795ae02bcad6015e0e780af07380574dd402ba6ea015ca6280ae5314057175402b8ba9015bd1b80ade8dc056d05c02b682e015af9e00ad7cec0569a6002b4d30015a22580ad112c0561d9c02b0ece015830600ac1830055fa4202afd200157a2c80abd164055a1ec02ad0f60155b3e80aad9f4055495602aa4aa0154dd880aa6ec4055255a02a92ad015408880aa0440054f03a02a781d01537ae00a9bd70054cc9c02a664c0152a3b80a951dc054973802a4b9c015215800a90ac0054735602a39ab015188080a8c4000543f1c02a1f8e0150b7800a85bbc053f864029fc31014ec8a80a76448053a034029d01a014dad580a6d6ac053256c02992b6014c51600a628b0052f08e0297847014b7dc80a5bee4052ce020296701014aadb80a556d805299ee0294cf6014a22180a51108052659802932cb014908780a4843c05220120291009014838f00a41c74051c946028e4a10146dfa00a36fd0051a6c8028d364014611000a3088005172fa028b97c014588480a2c420051508a028a8450144fbe80a27df40511c4e0288e2601442c000a215fc050f95e0287caf0143a0700a1d038050c55c02862ac0142d0a00a1684c05091ca02848e40141bc800a0de400504d4602826a30140ef680a077b40502a56028152b01401ef80a00f7c04ff6b0027fb58013e41a009f20cc04f6e9a027b74d013d761009ebb0404f4c66027a633013cabe009e55f004f1a220278d0f013c240809e120404ef7e80277bf4013b9b5809dcda804e91e802748f4013a040009d01fc04e7046027382201397d3009cbe9404e4ea402727520138f5f809c7af804e2cba027165c01386f0009c378004dfa56026fd2a0136564009b2b1c04d84a6026c2530135ce4809ae72404d40ee026a0770134c1c809a60e004d0f0802687840133f950099fca804cdcb20266e5901333078099983c04cbb000265d8001319c40098ce2004c565a0262b2d013116f80988b7c04c35200261a8f013091d009848e804c035202601a7012f8828097c41404bd1b2025e8d9012f0538097829c04ba016025d00a012e3dd80971eec04b4d64025a6b1012cf37009679b804b2cb00259656012c6fd009637e804b0b7602585ba012bebe8095f5f004aea020257500012b2498095924804ab8520255c28012aa008095500004a87aa02543d40129dac8094ed6004a6658025332b01295668094ab3404a451c025228d012891a809448d4049f3c0024f9de01274af8093a574049c228024e1140126439009321c80498094024c04a0125c2d8092e16c0495046024a8230124bc280925e140490ee202487710123fb00091fd7c048ee4a02477250122f6080917b040488c76024463a0121f190090f8c80485b460242da201212b6009095b00481a700240d38011fe9f008ff4f8047d998023eccc011ea3b008f51d404798b8023cc5b011e231808f118804778b0023bc56011da1c008ed0e00475840023ac20011d1fe008e8ff0047281c023940d011c5f8008e2fc004707fc02383fe011bdfa808defd4046e7da02373eb011b5fe008daff004698760234c3b011a22f008d117404678a60233c530118a3a808c51d404618e40230c720118247808c123c045f906022fc830117659008bb2c8045c94e022e4a70116e50008b727c045a96c022d4b6011625d008b12e40456976022b4bb011527a808a93d404529c402294e001136f08089b784044cbc402265e20112b32808959940447dc40223ee20111b838088dc180445e400222f2001113a500889d240443ef60221f7a011040d8088206c04400c00220060010fc440087e21c043e14c021f0a5010f4608087a304043c1e6021e0f2010ec8f00876478043a2aa021d154010e4ca008726500437422021ba11010d9128086c88c04354d0021aa68010d15e00868aec043359e0219acf010c59e80862cf4042d7640216bb2010a699808534cc0428b0602145800109b060084d8300425c8a0212e44010934c00849a600423d780211ebc0108b7480845ba00421e4e0210f2701083d900841ec8041ff88020ffc30107c028083e010041e0f6020f07a01074598083a2c8041c216020e10b0106cb9008365c804184dc020c26d0105d648082eb200416614020b30901055b10082ad8804137f60209bf90103f010081f804040ec78020763c01037538081ba9c040cdfe02066fe0102bd900815ec40409ffc0204ffe010243200812190040819002040c80101c8b8080e45c0406290020314801014cd8080a66804025c402012e0010059000802c7c0400716020038b00ffdee007fef6c03fe88c01ff44600ff659807fb2cc03fbbce01fdde700fe780007f3c0003f716601fb8b300fd891007ec48803f444401fa22200fcd5d007e6ae803f265601f932b00fc5d3007e2e9403f08b201f845800fbe7e007df3f003eeac001f756000fb6df807db6f803eccaa01f665500f9911007cc88403e55b801f2adb00f91bd807c8de803e37fa01f1bfd00f8a46807c522803e1a9401f0d4900f82e0807c170403dfcde01efe6f00f7079807b83cc03da45a01ed22d00f656d807b2b6c03d86aa01ec35500f5df6807aefb403d693401eb49900f5698007ab4c003d4be201ea5f100f443e007a21f003d024601e812300f3cf08079e78403ce50c01e728500f2a77007953b403c9aa601e4d5100f22ff007917f803c7d8401e3ec200f1bbb0078ddd803c521001e290800f10d8807886b803c34be01e1a5e00f097600784bb003c091e01e048f00efea10077f50803bebcc01df5e600ef3aa80779d5003bc0a401de05200eec708077638403ba2ae01dd15700ee16a00770b5003b778c01dbbc600eda490076d24803b5a4c01dad2600ecf5f00767af803b2f2001d979000ec8328076419403b123001d891600ebd668075eb3403ae72001d739000eb6380075b1b803aca5001d652800eab6400755b2003a9efc01d4f7e00ea42a8075214c03a81f401d40f900e9ce98074e74c03a656001d32af00e92220074911003a39d201d1ce800e8afd007457e803a1d7001d0eb800e83e000741efc039f28001cf93e00e75738073ab9c039c7f001ce3f800e6e7e007373f00398f0401cc78200e55a00072ad00039399c01c9cce00e4ab9807255cc0391cba01c8e5d00e43b600721db0038e45001c722800e35988071acc4038c8c001c645e00e2ea18071750c038ac4801c562400e23ff00711ff8038743a01c3a1d00e198f8070cc7c03857ec01c2bf400e1291807094880383c7201c1e3900e0b8d00705c68038126401c093200e010f00700874037f6ae01bfb5600df69a006fb4d0037be3201bdf1900dec06006f6030037a27601bd13b00de533806f2998037870a01bc38500dde4b806ef2580376b0001bb58000dd73c006eb9d80374ee801ba77300dccce006e6670037252e01b929700dc254006e12a0036fb5601b7da900dbb68806ddb38036dfc801b6fe300db479806da3cc036c41c01b620e00dada5806d6d2c036a8f801b547c00da353006d1a980367fae01b3fd700d9c7f806ce3f8036640801b320400d9572006cab90036484001b242000d8eb2806c75900361f4c01b0fa600d846c006c2360036042e01b021700d7d9e006becf0035e8a201af45000d76c3006bb610035cd0e01ae68700d6fc3806b7e1c035b11e01ad88e00d68e5806b472c03595ac01acad500d61ff006b0ff40357a0e01abd0700d5b23006ad9180355f1c01aaf8e00d545e006aa2f0035439201aa1c700d4d80006a6bf80351aa201a8d5100d4352006a1a90034ff6201a7fb100d39038069c814034d6a401a6b5200d324e0069926c034bb8401a5dc200d2b8700695c38034933c01a499d00d218d00690c68034785401a3c2a00d176e8068bb7403434fa01a1a7c00d067e806833f00340cc601a066300cffda0067fed0033f1d4019f8ea00cf9140067c8a0033d66e019eb3700cf25000679280033bc1a019de0d00cebb080675d80033a146019d0a200ce4f000672778033862c019c31600cde378066f1bc0335ee6019af7300cd10c80668864033371a0199b8d00cca7b006653d40331c2a0198e1500cc3ba80661dd403301da01980ed00cbd2d8065e96c032da300196d1800cb34880659a38032b1d401958e900ca9240065491c0328a08019450300c9f2c0064f95c03262d4019316a00c921c806490e403220bc019105e00c84df806426fc0320696019034b00c7e6b0063f358031ed06018f68300c77f68063bfb4031d280018e93f00c715700638ab0031b7f2018dbf900c6ab1806355880319d68018ceb300c640300632018031835c018c1ae00c5a398062d1cc0315c10018ae0800c53ca80629e50031287e018943e00c46c7006236380310e2e018871700c403a806201d4030f39e01879cf00c39a90061cd48030d9ea0186cf500c300200618010030a60e018530600c232c006119600307fa20183fd100c16458060b22c0303f5a0181fad00c0cb38060659803025ee01812f500c0653006032980300cb6018065a00bfff0805fff8402ff310017f98800bf993005fcc9002fd96a017ecb500bf331805f998802fc066017e03300be9b5805f4dac02f9a4a017cd2500be34c005f1a6002f80bc017c05d00bdcf4805ee7a402f6708017b38400bd699805eb4cc02f4d4a017a6a500bc9d1805e4e8c02f1aa80178d5400bc041805e020c02ee7d401773ea00bb6bf805db5fc02ece3a017671d00bb072005d839002eb5960175acb00baa3a005d51cc02e9c000174e0000ba3de805d1ef402e82ac017415500b9d81005cec0802e69be01734df00b9738005cb9c002e5062017283000b90f6805c87b402e37500171ba800b8aa0805c54fc02e1dc60170ee300b8456005c22b002e050c017028600b7e13805bf09c02debaa016f5d500b77c6805bbe3402dd266016e93300b7192805b8c9402db9fe016dcff00b6b66805b5b3002da12c016d09600b5ee3805af71802d6f00016b78000b58ac805ac56002d5618016ab0b00b527a805a93d402d3d700169eb800b4c3e805a61f402d2470016923600b4616805a30b402cff8e0167fc700b39c50059ce2802cdab60166d5b00b30880059844002cb6240165b1100b2a820059541002c9de00164ef000b245c005922dc02c856c01642b600b1b2e8058d96c02c6014016300a00b15138058a89c02c4810016240700b0efa805877d002c2324016119200b05b800582dc002c0a96016054a00affb18057fd8c02be608015f30400af6748057b3a402bcd54015e6a900af04d0057825c02bb506015da8200aea39805751cc02b9ca6015ce5300ae42a8057215002b848a015c24500ade0f8056f07802b6bfc015b5fe00ad8018056c00802b53bc015a9de00ad1e400568f2002b3b600159db000acbdd00565ee002b176a0158bb500ac2f40056179c02aff9e0157fcf00abce68055e73402ae76401573b200ab6de8055b6f002ab7940155bca00aaae48055572402a87ba01543dd00a9ee68054f73402a6f6401537b200a98dc8054c6e402a57b40152bda00a92e70054973802a3fea0151ff500a8d138054689c02a289c015144d00a84120054208c02a0470015023800a7e2b8053f15c029e0d2014f06900a75480053aa40029c97a014e4bc00a6f6a80537b54029b1c4014d8e100a697100534b8802999d2014cce900a638480531c200298220014c11000a5d9d8052ecec0296afa014b57d00a54c48052a624029478a014a3c500a4ef9805277cc0293014014980a00a490b8052485c02918820148c4100a433b005219d80290126014809300a3d5f8051eafc028de220146f1100a34a88051a544028c68c014634500a2eb100517588028af4401457a000a25f800512fc00288c2a014461500a202900510148028752a0143a9500a1a640050d3200285d980142ecc00a147a8050a3d40284684014234200a0eac805075640282f7001417b800a08fa805047d40280ce60140673009fd7d804febec027ea64013f532009f7a7004fbd38027d316013e98b009f1e0004f8f00027bc1a013de0c009e95f804f4af80279a08013cd04009e0c4804f062402777d6013bbeb009db22804ed914027612e013b097009d56f804eab7c0274a82013a53f009cfbf804e7dfc027339601399ca009ca09804e504c0271ca80138e54009c44c804e226002705d001382e7009bbb6804dddb4026e39c01371ce009b60d804db06c026c1c801360e4009ad9b004d6cd8026ab280135594009a7ed004d3f6802688dc013446d0099f50804cfa800267214013390900999b8004ccdc00265b560132dab0099409004ca048026449a013224d0098e62804c73140262e32013171900988b8804c45bc02617b80130bdb0098321804c190c026011a013008c0097d74804beba4025eab8012f55c00977b0004bbd80025d38e012e9c60097213804b9098025bd0c012de860096c77004b63b8025a68c012d34500966dd804b36e80258548012c2a30095e8f004af4780256f6e012b7b60095908804ac8440254df0012a6f800950ae004a8570025377c0129bbe0094b2d004a596402521e201290f000945aa804a2d500250bb801285dc0094013804a0094024f55a0127aac00937bb0049bdd8024d3c201269e1009323080499184024be400125f1f0092cd7004966b4024a8800125440009275880493abc024925a012492c00921b880490dc00247c740123e390091c5c0048e2e0024665a012332c00916e38048b71c0243a3a0121d1c0090bd300485e98024248001212400090663804833180240efe012077f009010480480824023f97e011fcbf008f61d0047b0e8023cda0011e6d0008f0a480478524023b7c2011dbde008eb2a80475954023a210011d108008e5d200472e9002381e2011c0f1008ddc18046ee0c0236c74011b639008d85f0046c2f0023568a011ab44008d2f2804697940234106011a082008cad38046569002320be011905f008c57d00462be40230b7401185b9008c0280046013c022eb9801175cb008b58c0045ac5c022cbc401165e0008b04a80458254022b6380115b1c008aaed8045576c022a138011509c008a5a280452d140228be801145f3008a04c0045026002276800113b3f0089afe8044d7f4022615801130ac00895ac8044ad600224c16011260a008907300448398022374e0111ba60088b4500445a2402222bc011115e008860c004430580220d4401106a200880ad8044056c021f83a010fc1d0087b628043db14021e312010f189008762b8043b158021cdf6010e6fb00870d8004386c0021b8d4010dc6a0086b9400435ca0021a394010d1ca00866480043323c0218ec8010c764008610e8043087402179ce010bce70085bd98042decc0216506010b28300856c98042b64c0215084010a842008519200428c8c0213c440109e220084c75004263a4021274601093a20084726004239300211218010890c00841f180420f8c020fdf80107efb0083cdf0041e6f8020df8a0106fc500835460041aa30020c02c01060140082d6000416b00020ab3e010559e0082855004142a802096d20104b68008231a004118d0020822a01041150081e040040f0200206dbe01036dd00818f40040c79c02059ac0102cd500813e100409f08020454201022a10080ebe804075f402030f4010187a00809b000404d800201c960100e4a0080499004024c802007ae01003d7007ff75803ffba801ff3c800ff9e3007fa70803fd38001fdf7200fefb9007f555803faaac01fcaec00fe576007f026803f812401fb6a200fdb51007eb38003f59c001fa2a200fd151007e632003f319001f8ef600fc77b007e12e803f097001f7a6c00fbd36007dc0e803ee07401f665200fb329007d701003eb80801f51f400fa8f8007d20e003e907001f3e0800f9f04007ccfe003e67f001f29fa00f94fd007c7fe003e3ff001f15d400f8ae9007c2ea003e174c01f01a600f80d3007bdd3003dee9801eed5a00f76ad007b8e5803dc72801ed97200f6cb9007b3d5803d9eac01ec52800f6294007aed5803d76ac01eb16000f58af007a9e6803d4f3401e9db000f4ed6007a4eb003d275801e8a5e00f452f007a022003d011001e76b200f3b5900798b9003cc5c801e592000f2c8f00793c7803c9e3c01e455e00f22af0078edb003c76d801e31c000f18e00078a02003c500c01e1e4200f0f200078524003c291c01e0a6400f05310078037803c01b401df75e00efbae0077b4e003bda7001de34400ef1a20077401803ba00801dc5a800ee2d40076ef9003b77c801db23c00ed91d0076a1f003b50f801d9ea600ecf530076543003b2a1801d8b2c00ec5960076048003b024001d77ba00ebbdd0075b74003adba001d643800eb21c007569b003ab4d801d50de00ea86f00751e1803a8f0c01d3dd000e9ee60074d1c003a68dc01d2b3600e959b007485a803a42d001d17a000e8bd00074372003a1b8c01d044000e821f0073eb88039f5c401cf15a00e78ad00739f50039cfa401cde2400e6f1100735350039a9a401ccb9000e65c8007307c803983e401cb84800e5c240072bb700395db801ca57c00e52bd007270c0039386001c931200e498800720040039001c01c76b400e3b5a0071b580038dac001c63b000e31d800716880038b43c01c472000e23900070f6700387b3401c344000e1a200070ac58038562c01c219200e10c900705f900382fc801c0e7800e073c007013c803809e001bfbaa00dfdd5006fc8a0037e44c01be8da00df46c006f7dc8037bee001bd5ea00deaf5006f3278037993c01bc33200de198006ee6d0037736801bb06c00dd835006e9d480374e9c01b9db400dceda006e5288037294001b8b5a00dc5ad006e0720037039001b787c00dbc3d006dbd10036de8401b65fa00db2fd006d73d8036b9ec01b53c400da9e1006d295003694a801b37c200d9be1006cb9800365cbc01b1c6800d8e34006c4d08036268001b0a1600d850b006c02e0036016801af7ec00d7bf6006bb918035dc8c01ae50a00d7285006b7058035b82c01ac9a800d64d4006b01c003580e001ab75e00d5baf006ab9680355cb401aa4fa00d527d006a6f00035377c01a92ba00d495d006a2638035131c01a804000d40200069daf8034ed7c01a6e1000d370800699460034ca3001a5be400d2df200694b88034a5c401a49e800d24f4006902e8034817001a378400d1bc10068ba180345d0c01a260a00d1304006873a003439d001a142e00d0a1700682d8003416bc01a029000d01480067e5b0033f2d8019f09000cf84600679ef0033cf78019de8400cef41006756a8033ab54019cd1000ce688006710000338800019bb3200cdd990066c9180336488019a8e200cd470006681f003340f8019973c00ccb9d006639200331c8c019858a00cc2c50065f278032f93c01973c800cb9e10065abf8032d5fc019620000cb100006563f0032b1f8019501c00ca80d00651bf00328df80193e7200c9f380064d6000326b00019241400c920a00646e000323700019127600c89380064276803213ac01900f800c807c0063e098031f04c018ef2600c779300639a18031cd0c018de0600c6f0300635400031aa00018cc2400c661200630d080318684018ba9400c5d490062c7280316390018a8e200c547100627ff00313ff401896e800c4b72006239400311c9c018858800c42c40061f3a8030f9d4018747a00c3a3d0061af60030d7a8018631a00c318a006146d0030a36401848e400c2471006101e003080f0018381800c1c0c0060bde80305ef401826fc00c137e006079d00303ce801815de00c0aef006035100301a80018048c00c0245005feee802ff76c017eb2400bf592005f8b5002fc5a8017da0600bed02005f44b802fa258017c08600be043005edf7802f6fb8017af9000bd7c8005e9ba002f4dd00179e6e00bcf37005e575002f2ba80178d7a00bc6bd005e151002f0a840177cee00bbe77005dd23002ee9180176bd400bb5ea005d8e2802ec7140175af400bad7a005d49a802ea4d401749ce00ba4e7005d052802e829401738e400b9c72005cc20802e6104017281c00b940d005c7ee002e3f6801716fc00b8b7e005c3c2002e1e1001706b200b8359005bf82002dfc0c016f5e600b7af3005bb75002ddba8016e5ac00b72d6005b757002dbab8016d4ce00b6a67005b31e802d98f4016c40600b6203005aefc802d77e4016b36800b59b3005aacd802d566c016a2de00b516e005a6b9002d35c801692da00b496d005a2af002d1578016828800b41430059e8e002cf470016722c00b39150059a71802cd38801661ce00b30e70059670802cb380016513400b289a0059225802c912c01640be00b205f0058e1a802c70d0016305800b182c0058a19802c50cc016206600b10330058607002c30380160fd200b07e900581e0002c0f00015ff0200aff810057daf002bed6c015ee9000af7470057999802bcccc015de6600aef3300575aa802bad54015ce9800ae74b00571a8002b8d40015bed200adf690056db7002b6db8015aebc00ad75e00569b1802b4d8c0159e9800acf4c0056593802b2c980158e0e00ac7070056183802b0c1c0157e1400abf090055d82802aec140156e0200ab7010055594002aaca00154e3a00aa71d0055184002a8c1c0153ddc00a9eee0054d71002a6b880152e1e00a970f005499f002a4cf80151ea400a8f5100545b6002a2dac0150ee000a877000541b6002a0db0014ff2400a7f910053dc98029ee4c014ef0e00a778700539c28029ce14014dee800a6f7400535cb0029ae58014cf1a00a678d00531cd80298e6c014bf3a00a5f9d0052de200296f10014afd600a57eb0052a0a00295050014a02000a50100052618002930b801490c000a4860005222e0029117001480c000a405f0051e410028f208014713400a38990051a498028d248014616400a30b200516430028b218014513600a289b0051255802892a8014415200a20a70050e5b802872dc01431aa00a18d50050a7e802853f4014226a00a113500506ad00283564014132000a098f00502e50028172801403c400a01e2004ff000027f800013f458009fa2b004fb1e0027d8ec013e51c009f28d004f7618027bb08013d636009eb1a004f39600279cac013c68c009e346004efb980277dcc013b74a009dba5004ebe580275f2c013a816009d40b004e8238027411c01398ee009cc73004e45c802722dc01389f2009c4f9004e095002704a80137a84009bd42004dcb68026e5b40136b36009b59a004d8e18026c70c0135c4a009ae25004d5280026a9400134c90009a648004d14100268a080133d880099ec4004cd7f80266bfc0132e720099739004c9af80264d7c0131f7a0098fbd004c5ee80262f7001310620098831004c240002611f801301a200980d0004be8a8025f454012f2d4009796a004b9018025c808012dca40096e51004b5560025aab0012cdec00966f5004b1a080258d04012bf7e0095fbf004ae1300257098012b0f20095879004aa55002552a8012a20c0095106004a69b802534d80129334009499a004a2f9002517c80128494009424a0049f520024fa9001275da0093aec0049baf0024dd78012678c00933c500498098024c04c01259020092c81004946e8024a3740124a78009253a00490ce802486740123c320091e190048d37002469b40122d9600916cb00489a900244d480121f380090f9c00485f480242fa001210ac00908540048259802412cc012020200901010047ec28023f614011f3f8008f9fb0047b400023da00011e5ce008f2e600477938023bc98011d71c008eb8d00473f200239f90011c8b0008e458004706300238318011ba98008dd4c0046cf7802367bc011ac98008d64c004695f00234af80119e22008cf1000465d500232ea80119070008c8380046256802312b40118266008c1330045edb8022f6dc011742c008ba160045b418022da0c01165b6008b2db00457b38022bd9c01157f0008abf800454488022a24001149f8008a4fc00450b3002285980113ba20089dd10044d26802269340112dde00896ee00449bc00224ddc0111ff40088ffa0044635802231ac011120e008890700442ce80221674011048400882420043f600021fb00010f6b60087b5b0043bf48021dfa4010e8dc008746e004387a0021c3d0010dafc0086d7d00434ff8021a7fc010cd4400866a2004318f80218c7c010bf960085fcb0042e3300217198010b1a400858d20042aa100215504010a3b800851dc004258700212c380108f120084789004220e80211070010817c00840bd0041e9c0020f4dc01073da00839ed0041b380020d9bc01065d600832eb00417b78020bdbc010581a0082c0d004144d0020a2680104a5c008252e00410de802086f40103cac0081e550040d7700206bb80102f0200817810040a1b802050dc01021b200810d900406bf802035fc01013f800809fc004035880201ac401006c4008036200400018020000c00ff9a0007fccf003fcab801fe55c00febf6007f5fb003f946001fca3000fde28007ef14003f5e0801faf0400fd0ca007e864003f293001f949800fc33c007e19d003ed80801f6c0400faff2007d7f9003ea47001f523800fa290007d147003e712801f389400f9584007cac2003e3b5001f1da400f880e007c407003e06f801f037800f7ae2007bd71003dd11001ee88400f6dcc007b6e6003d9bd001ecde800f602e007b016003d680801eb40400f5372007a9b9003d337001e99b800f464c007a326003cff2801e7f9400f39400079ca0003ccb8801e65c400f2c3c007961e003c96a001e4b5000f1eee0078f77003c617801e30bc00f12280078913003c2de801e16f400f05240078292003bfbd001dfde800ef87e0077c3f003bc7e801de3f000eeb7e00775bf003b942001dca1000ede740076f3a003b5fb001dafd800ed18c00768c6003b2c3001d961400ec496007624b003af8c001d7c6000eb7c00075be0003ac54001d62a000eab100075588003a927801d493c00e9e200074f10003a5f7801d2fbc00e916200748b0003a2ce001d166c00e7e8a0073f450039e05801cf02c00e71d000738e80039ada001cd6d000e653e007329f00397b7001cbdb800e58a80072c540039485001ca42800e4c2a00726150039195801c8ca800e3ff80071ffb0038e64001c732000e334600719a30038b4b801c5a5c00e26b200713590038822001c411000e1a680070d34003850b001c285400e0e02007070100381f2801c0f9000e01ba00700dd0037edf801bf6f800df576006faba0037bdb801bdedc00de8fa006f47d00378b6801bc5b000ddcdc006ee6d00375b0801bad8400dd070006e8380037295001b94a800dc414006e20a0036f71801b7b8c00db7d0006dbe70036c71801b638000dabc0006d5e00036971801b4b8c00d9f92006cfc9003666c801b336400d93b2006c9d9003636c801b1b6400d87ba006c3dd0036069001b034800d7b78006bdbb0035d5a001aeacc00d6fa8006b7d40035a67801ad33c00d6370006b1b80035769801abb4800d57aa006abd4003546c801aa36400d4b86006a5c3003514a801a8a5400d3f3c0069f9e0034e4b801a725c00d334600699a30034b49801a5a4c00d275200693a9003485c001a42e000d1b980068dcc0034576801a2bb400d0fc800687e40034278001a13c000d041600682090033f938019fc9c00cf8800067c400033ca98019e54c00ceccc006766600339b90019cdc800ce114006708a00336c98019b64c00cd5700066ab800333e480199f2400cc99e00664cf00330dd001986e400cbdce0065ee70032e0f0019707800cb27400659390032b270019593400ca6a0006535000328258019412c00c9ac00064d5e0032537801929bc00c8eea006477400322478019123c00c835400641a80031f6c0018fb6000c77900063bc80031c738018e39c00c6bf200635f800319878018cc3c00c6068006303400316b18018b58c00c55260062a9300313dd80189ee800c49ec00624f500311110018888400c3e740061f3a0030e240018711c00c32e0006196f0030b4b00185a5800c276a00613b500308718018438c00c1c280060e1400305ad80182d6800c1114006088a00302d20018169000c05c400602e2003000b0018005400bfa94005fd4a002fd370017e9b000bef18005f78c002fa628017d30c00be3ee005f1f7002f77d8017bbec00bd854005ec29002f4c08017a60400bcd4e005e6a6002f07f801783f800bbc56005de2b002edb300176d9400bb144005d8a1002eae40017572000ba5dc005d2ee002e818001740c000b9ace005cd67002e54c80172a6400b8f84005c7c2002e278801713c400b844a005c224002dfcc0016fe6000b79d6005bcea002dd1c0016e8dc00b6ec6005b763002da448016d21c00b6398005b1cc002d7820016bc1000b5858005ac2c002d4c68016a63000b4d94005a6ca002d2040016902000b42b8005a15c002cf4d00167a6800b37e20059bf1002cc96801664b000b2d020059681002c9df00164ef800b22400059120002c7228016391400b17580058bac002c4810016240800b0c500058627002c1b780160dbc00b01260058093002bee48015f72400af6200057b10002bc288015e14400aeb2e0057596002b9808015cc0400ae0b20057059002b6c78015b63c00ad5c00056adf002b40f8015a07c00acab8005655c002b15880158ac000ac05e005602e002aebe801575f000ab5720055ab9002ac18801560c000aaaca0055565002a95b80154adc00a9fdc0054fee002a6a10015350800a95700054ab8002a40b8015205c00a8ae40054571002a15c00150ae000a802e00540170029eb78014f5bc00a75740053aba0029c018014e00c00a6ad6005356b002996d8014cb6800a6046005302300296c50014b62800a55c80052ae300294328014a19000a4b9800525cc002918c80148c6000a40e200520710028ef28014779400a36b00051b580028c628014631400a2c36005161a00289c180144e0c00a21e600510f2002872c0014396000a17860050bc3002847f001423f800a0d02005068000281e700140f3800a027e005013f0027f5b8013fadc009f826004fc120027cb88013e5c4009edae004f6d70027a270013d138009e370004f1b8002779e0013bcf0009d994004ecca00275230013a918009cf90004e7c7002729b801394d4009c55c004e2ae002701b801380d8009bb36004dd9b0026d8900136c48009b0f8004d87c0026afa001357d0009a718004d38c002688c801344640099d4e004cea700266100013307c009936a004c9b5002639c00131ce00098960004c4b0002610c001308600097f04004bf820025e940012f4a00097522004ba910025c120012e0900096b5c004b5ae00259a58012cd2c0096170004b0b800257240012b9200095790004abc800254a58012a52c0094d82004a6c100250d5801286ac0093e900049f470024e718012738800934f00049a770024c04001260200092b36004959b002499e80124cf4009216400490b100247270012393800917dc0048bee00244bf001225f40090e120048709002424280121214009045a004822d0023fe28011ff14008fa900047d480023d608011eb04008f0b8004785c0023aee8011d774008e6dc004736e002387d8011c3ec008dd3a0046e9d002361b8011b0dc008d36c00469b5002339f80119cf8008c9ac00464d6002314980118a4c008c06000460300022edd001176e8008b6b20045b590022c8280116410008ad5600456aa0022a2280115114008a3c200451e100227ca80113e540089a4e0044d27002256380112b1c00890ac004485600222fe001117f0008872e00443960022096801104b40087db60043edb0021e3a8010f1d400874100043a080021bdc8010dee40086a9c004354e002197d0010cbe8008614c00430a600217298010b94c008581e0042c0f00214e90010a7440084eee00427770021296801094b0008459000422c80021045801082280083c6e0041e370020def80106f78008332400419920020b9200105c9000829cc00414e6002094500104a280082058004102c00206ef8010377c00817300040b9800204ad8010256c0080e2a0040715002026a0010135000804ee0040277002000b80100058007fb8a003fdc5001fdc4800fee20007f282003f941001fb6e800fdb70007e938003f49c001f91b800fc8dc007dfe4003eff1001f6e0800fb704007d700003eb80001f499000fa4c8007cdf2003e6f9001f25f000f92f8007c4fc003e27e001f022000f8110007bc0e003de06001ede1000f6f08007b310003d988001eba5000f5d24007aa46003d523001e97c000f4be0007a18e003d0c7001e757800f3ab400798b4003cc59001e507800f28380078fae003c7d7001e2d8000f16b400786ae003c357001e09a800f04d00077e04003bf02001de68800ef33c007752c003ba96001dc48000ee2400076c72003b639001da07000ed03800763c8003b1e3001d7ce000ebe700075ab4003ad58001d599000eacc800751e8003a8f4001d369800e9b4c0074950003a4a8001d134000e89a00074066003a032001cefe800e77f400737dc0039bee001ccf1800e678c0072f9400397c9001cac4800e562400726e80039374001c8a1800e45080071e3e0038f1f001c676800e33b400715940038aca001c466000e23300070d240038692001c23e800e11f00070494003824a001c015000e00a8006fc220037e11001bdf3000def98006f3b200379d9001bbda000dded0006eb340037599001b9bb000dcdd8006e2b8003715b001b799000dbcc8006da500036d28001b595000daca8006d1f200368f8001b379800d9bcc006c9ac00364d6001b159800d8acc006c16c00360b6001af4f000d7a78006b9320035c99001ad43000d6a18006b0ea0035875001ab34000d59a0006a8be003545f001a928800d4944006a080003503f001a711800d388800697da0034bed001a4f4800d27a40068fb000347d8001a2d8800d16c400687340034399001a0cb800d065c0067ef60033f7b0019ec1800cf60800677260033b920019cc3800ce61c0066ed200337690019ab2800cd59400666d6003336b00198b6000cc5b00065ebe0032f5e00196ae000cb56800656be0032b5e00194a3800ca51c0064e6e003273700192a4000c95200064688003234400190a6800c85340063eb60031f5a0018eb5800c75ac00636dc0031b6e0018cab800c655c0062edc003176d0018ac0000c560000626fc003137e00188be000c45ec0061f680030fb400186d1800c368c006172e0030b9600184c4800c261c0060f0c003078600182ce800c1670006074800303a200180e2000c0710005ffa0002ffd00017ee9800bf74c005f7ae002fbd60017cfe000be7f0005f02e002f8170017b04800bd820005e832002f419001790d000bc868005e06c002f0360017720800bb904005d87c002ec3e001752d800ba96c005d0ca002e865001733b800b99dc005c902002e480001714e000b8a70005c14a002e0a50016f5c000b7adc005b9a8002dcd40016d75000b6ba8005b21c002d90e0016b92800b5c94005aa7e002d53f00169b1800b4d8c005a314002d18a00167c8000b3e3c0059b64002cdb200165d8800b2ec400593a0002c9d000163fb000b1fd80058c30002c618001621b800b10dc005848e002c2470016037800b01bc0057d00002be800015e49000af2480057572002bab80015c65800ae32c0056e24002b7100015a98000ad4c000566a6002b35200158b3800ac5980055f38002af9c00156e0000ab70000557c8002abe40015506000aa828005506e002a8370015330800a9984005490e002a487001514e000a8a700054192002a0c80014f7d000a7be80053a4a0029d250014daa000a6d5000532f8002997b0014bdf000a5ef40052bc600295e30014a08800a50440052454002922a001482d800a416c0051cf20028e790014657800a32bc00515b00028ad8001448c800a24640050e9e002874e00142ca800a1650005078a00283c50014107000a083800500a4002804f0013f440009fa20004f96c0027cb60013d7a8009ebcc004f29c002794d0013bc40009de20004ebbc00275de0013a128009d094004e488002724400138370009c1b4004dd500026ea800136758009b3a8004d65a0026b2d00134be8009a5f4004cf6800267b400132f40009979c004c8720026439001314100098a08004c19a00260cc0012f8f80097c7c004ba820025d410012dd400096e9c004b3e000259f00012c2300096118004ad4600256a30012a6900095348004a642002531f00128bb000945d80049f720024fb900126f8800937c4004986a0024c350012539800929cc004917c00248be001238780091c380048ad6002456a00121d700090eb8004842600242130012034800901a40047d820023ec10011e8b0008f45400477020023b810011cee0008e768004707200238380011b3e8008d9f4004698000234c000119848008cc2400462bc002315c00117ca8008be540045be20022df000116250008b12800455360022a9b001147d0008a3e40044eb8002275c00112e28008971400448440022422001114000088a00004419000220c80010f8a80087c540043af60021d7b0010df200086f9000434560021a290010c46000862300042de400216f20010aa880085544004277200213b7001090b00084858004210a0021085001077b80083bdc0041ab60020d5b00105e100082f0800414560020a2b0010440800822000040de400206f200102b280081594004079400203ca001011e800808f4004016600200b2000ff820007fc10003fac4001fd62000fdea8007ef54003f476001fa3b000fc4c8007e264003ee26001f712000fabc0007d5e0003e7d2001f3e8000f92e0007c970003e17a001f0bd000f79a8007bcd0003db4e001eda6000f6128007b094003d506001ea83000f47e8007a3f0003ceec001e776000f2fd800797ec003c8f2001e478000f18080078c04003c2dc001e16b000efea00077f50003bc7a001de3d000ee5e800772f4003b642001db21000ecd20007668c003b04c001d826000eb5080075a84003aa3a001d51d000e9c800074e3c003a404001d202000e848000742400039e46001cf23000e6cb8007365c00397fc001cbfd000e54400072a20003921a001c90d000e3c380071e180038bf6001c5fb000e24d8007126c0038626001c313000e0cd8007066c003804a001c025000df420006fa100037a32001bd19000ddd38006ee98003744c001ba26000dc578006e2bc0036e4a001b725000dad28006d694003684c001b426000d95a0006cad00036292001b149000d7ea8006bf540035cb4001ae5a000d66f0006b37800356ee001ab77000d5038006a81c0035138001a89c000d39a80069cd40034b7a001a5bd000d2220006911000345e6001a2f3000d0c000068600003402c001a016000cf5580067aa80033a800019d40000cdef00066f7800334d60019a6b000cc78000663bc0032f2c0019795000cb0e80065874003295c00194ae000c9a280064d1000323f000191f8000c845000642280031e460018f22000c6e18006370c00318d40018c6a000c58200062c10003135200189a9000c426000621300030de600186f2000c2d2800616900030894001844a000c16d00060b6800303080018184000c00f00060078002fd8e0017ec7000beb90005f5c8002f8280017c13000bd548005eaa0002f2b00017958000bc0a8005e054002ed6600176b3000baab8005d55c002e7ee00173f6000b94d8005ca68002e2800017140000b7ea0005bf4c002dd020016e80000b6948005b4a4002d7a40016bd2000b53e8005a9f0002d2660016933000b3f880059fc4002cd4800166a4000b2af8005957c002c83e001641c000b16380058b18002c2ea0016175000b00a0005804c002bd940015eca000aec700057638002b8780015c3c000ad7800056bc0002b31e001598f000ac1d800560ec002adfe00156ff000aae000055700002a8fc001547d000a99700054cb0002a3da00151ed000a8528005428c0029ea20014f51000a7040005381c002997e0014cbe000a5b380052d9c00294720014a39000a480800524040028f7000147b8000a33d000519e80028a6e0014537000a1fc00050fe0002856a00142b5000a0bc000505e0002807e001403f0009f850004fc280027bc60013de30009e5b8004f2dc00276e60013b730009d210004e908002722c00139160009bee8004df6c0026d36001369b0009aba8004d5d40026864001343100099808004cc04002638a00131c500098400004c2000025eb60012f5b00097168004b8b000259d20012ce900095e10004af0800255120012a8900094a30004a51000250440012821000937c80049be40024b9000125c8000924c0004926000246f6001237b00091278004893c002424e00121270008fef00047f780023d720011eb90008ec98004764c00238f60011c7b0008da100046d0400234280011a140008c78000463c00022f7a00117bd0008b4480045a240022ace00115670008a20000450fc002266a001133400089028004481400221f600110fb00087ea00043f500021d620010eb100086bb000435d800218b80010c5c000859b00042cd400214360010a1b0008487000424380020fb600107da000835e00041af00020b34001059900082498004124c00206e20010371000812b00040958002028800101430008019000400c8001fe2c000ff150007ef30003f798001f9b4000fcda0007ddc0003eee0001f548000faa40007cc68003e634001f10a000f8840007bb50003dda8001ec9c000f64e0007a9a8003d4d4001e856000f42b00079998003cccc001e458000f22c00078848003c424001dfd6000efeb00077760003bbb0001dbd6000edeb00076678003b33c001d78a000ebc500075590003aac8001d350000e9a800074500003a280001cf4c000e7a6000735300039a98001cb62000e5af000725080039284001c722000e391000713a800389d4001c2f8000e17c000704200038210001bed2000df680006f3f000379f8001bb0e000dd870006e3b800371dc001b6c6000db630006d2f00036978001b2b8000d95b0006c2880036144001aeac000d7560006b2880035944001aaa4000d5520006a2c00035160001a67e000d33f000692100034908001a286000d143000681f800340fc0019eb2000cf580006730800339840019aca000cd650006639800331cc00196fa000cb7d000654600032a2c0019314000c98a0006448000322400018f2a000c794000634c00031a5c0018b22000c591000624c00031260001873c000c39e000615d00030ae8001838c000c1c50006067000303380017fa8000bfd40005f7a0002fbcc0017c10000be080005e860002f4300017836000bc1b0005d9c8002ece400174a4000ba510005cb30002e5980017106000b8830005bca0002de500016d4e000b6a70005ae18002d70c00169b2000b4d900059ec8002cf6000165ee000b2f700059148002c8a40016284000b142000582a0002c1500015eda000af6d00057480002ba400015b40000ada000056578002b2bc001578a000abc5000556d8002ab6c00153fc000a9fe00054908002a4840015086000a84300053ae00029d700014cf2000a67800052c8800296440014950000a4a800051e980028f4c00145e2000a2f1000510b00028854001425c000a12e000502b000281580013ede0009f6f0004f4e80027a740013b740009dba0004e74800273a400138140009c0a0004da080026d0400134c80009a640004cc800026640001316600098b30004bec80025f640012e0800097030004b1b000258d80012ad6000956b0004a520002529000127a400093d2000497c80024be40012440000922000048ad00024568001211a000908d00047e380023f180011de80008ef4000470e0002386c0011a8c0008d460004640000231fc001177e0008bbf000457780022bbc001144a0008a2500044aa0002255000110f2000887900043da80021ed00010dd800086eb0004319000218c80010b0200085810004259000212c800107e600083f3000419380020c9c00104c8000826300040d18002068c00101a000080d0000400680020034000fe960007f4a0003f428001fa14000fba20007dcf0003e808001f400000f8860007c430003dc30001ee18000f5a80007ad40003d060001e830000f26600079320003c3e0001e1f0000efa600077d30003b8e0001dc70000ecaa00076550003ad10001d688000e9cc00074e60003a1a0001d0c8000e722000739100039698001cb48000e42c000721600038ae0001c570000e15e00070ae00037f80001bfc0000de840006f4200037490001ba48000dbca0006de500036928001b494000d8f00006c7800035df0001aef8000d61a0006b0d000352e0001a96c000d36000069b000034800001a400000d0a4000684e00033c780019e3c000cdce00066e70003319800198c8000cb0e0006587000326f8001937c000c864000643200031c300018e18000c5c800062e4000311d800188ec000c334000619a0003074800183a4000c08a00060450002fca80017e50000bdfc0005efe0002f2480017924000bb260005d930002e7b800173dc000b8cc0005c660002de200016f10000b6500005b280002d4300016a18000b3be00059de0002ca38001651c000b14800058a40002bff80015ffc000aea800057540002b5900015ac8000ac2a00056150002abc000155e0000a9c400054e10002a2180015108000a75000053a8000298a00014c4c000a4f0000527700028ee00014770000a2840005142000285300014294000a014000500a00027bc00013de00009dce0004ee7000272b8001395c0009b9e0004dcf000269d000134e8000993e0004c9f00026018001300c00096d20004b67000256480012b24000947c0004a3b00024ce0001266c000922000049100002441800122080008ff000047f700023b300011d980008dc200046e10002329000119480008ba800045d400022a980011548000898a00044c5000221080011084000873a000439d000218b00010c58000852a00042950002104000108200008318000418c000207c800103e400080d8000406c0001ff90000ffc80007ed40003f6a0001f718000fb880007cbe0003e5e0001eeb0000f7580007ab60003d5b0001e690000f34800078b00003c580001ded0000ef6800076c20003b600001d708000eb8400074aa0003a550001ced0000e76800072aa00039540001c668000e334000709e000384f0001bee8000df740006eca00037650001b788000dbc00006cf8000367c0001afe8000d7f00006b0200035810001a858000d428000690200034810001a040000d01c000670e0003387000198b0000cc580006534000329a00019130000c898000635a00031ad00018990000c4c8000618c00030c600018270000c1300005fb60002fdb00017b20000bd900005de60002ef300017400000b9fc0005c260002e1300016cf0000b6740005a660002d33000165c0000b2dc000589e0002c4f00015ee8000af7400056da0002b6d000157f8000abfc00055020002a81000150b8000a85c000535400029a900014a28000a51400051ba00028dc00014338000a1980005008000280400013d080009e800004e5a000272d000136880009b440004cd2000266900013058000982c0004b4200025a1000129e800094f400049b400024da000123a000091d0000481e000240e00011d600008eb000046a40002352000117800008bc0000450e00022870001115000088a8000439000021c800010bb000085d4000422400021120001059800082cc00040a800020530000ffb00007fd80003f260001f930000fa100007d080003de00001ef00000f4f00007a780003c880001e440000efb000077d80003b2c0001d960000ea08000750400039bc0001cde0000e3c800071e4000384c0001c260000de980006f4c00037080001b840000d9600006cac000359a0001acd0000d35000069a800034380001a1c0000ce68000673400032e600019720000c8f00006478000318e00018c60000c3b000061d4000305000018280000bea00005f500002f0200017810000b9c80005ce40002de600016f30000b5500005aa40002cae00016540000b05000058280002b8200015c10000ab9800055cc0002a6400015320000a7200005390000293000014980000a28800051440002810000140800009da80004ed400026d00001367000099200004c8c00025a400012d2000094380004a14000248c000124600008fb800047dc000235a00011ad00008b5800045ac000224c00011260000872000043900002138000109c000082c800041640002036000101b00007f100003f880001f420000fa100007af80003d7c0001e400000f20000077100003b880001d560000eab000073b800039d80001c7a0000e3d0000702800038140001b900000dc700006c7000036340001ab20000d5900006918000348c00019ce0000ce70000659800032cc00018f00000c78000061c000030e000018000000c0000005e500002f28000172c0000b9600005ae80002d7000016380000b1c000057200002b9000015760000abb000054280002a1400014a20000a51000050d0000286800013d400009ea00004db000026d80001308000098400004ad0000256800012500000928000048000002400000119800008cc000044f8000227c00010e200008710000424000021200001032000081900003f480001fa00000f7a00007bc00003c780001e3c0000ec60000763000039b00001cd80000e20000070f000037400001ba00000d8000006c0000034c80001a640000cee00006770000328800019440000c4c000062600002fe000017f00000bb400005da00002d9000016c80000b16000058b00002b4000015a00000a7e000053e000028e8000147400009fa00004fd000026c00001360000096800004b4000024d0000126800008e2000047100002288000114400008680000434000020b0000105800007f200003f900001eb80000f5c000077000003b700001cf00000e780000702000038100001b100000d88000068c0000346000019480000ca0000061e000030f000017c80000be400005c200002e1000016180000b0c000055400002aa000014c00000a60000050000002800000132800009940000498000024c000011b800008dc000043a000021d00001030000081800003e400001f200000f000000780000038a00001c400000d7000006b8000033a000019c00000c40000062000002ec000017600000b200000590000029e000014e00000a20000051000002600000130000008f8000047c000021e000010f000007f800003fc00001dc00000ee00000730000039800001a200000d1000006200000310000017000000b80000054800002a40000130000009800000448000022400001060000083000003c800001e400000d8000006c000002e0000017000000ac000005500000270000013800000880000044000001c800000e4000005e000002f0000012800000940000038000001c000000a80000054000001e000000f000000500000028000000c000000600000008000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def arg (i : ℕ) :=
  let w := (windows >>> (46*(i/2))) % 70368744177664
  let x := w % 17179869184 + i%2 * (w / 17179869184)
  (x+1-21000+106)/162
private def val (i : ℕ) := (counts >>> (29*i)) % 536870912
private def edge (j : ℕ) := j*400000
private def boundary := unpack 0xf8369a03dcc9640f62d7103d4a3980f423ed03cc7a780f219eb03c451fc0f00ff903bc2c2c0ee068003b405200ebfcbc03abdce80e9f25b03a3b8f80e7e945039b92d80e5e05903936d580e3d71e038b4bc40e1cea5038327a80dfc5c4037b051c0ddbd080372de700dbb323036abdec0d9aa5d036299a40d7a204035a77d40d59952035253f00d390f3034a31900d1889a034213380cf808e0339f0580cd78190331cfb00cb70020329adbc0c9673103218d7c0c75efc03196bb40c5568b03114ad80c34edb03092f2c0c14850030110fc0bf3fe702f8eecc0bd37be02f0d2500bb313102e8b2c00b928f402e092900b7214a02d875c80b51a2402d05aa80b313b502c83e280b10bf702c021700af048902b803fc0acfe0302afeb9c0aaf6e802a7d0040a8f082029fb2c00a6e966029798c00a4e2b3028f7d9c0a2dc20028762a80a0d501027f46c009ecee00277317409cc9eb026f1bb009ac3dc026702dc098bdf3025eec38096b7cc0256d5ac094b246024ebb08092ab7d0246a354090a57a023e8ac808ea0ba0236781808c9c04022e637008a960f02264f180889154021e3b300868c0a0216232808486a7020e10f4082820d0205ff540807e9f01fdefc407e7a6101f5de5807c75d401edd0e407a72d201e5c3f00786f2f01ddb45c0766b9f01d5a72c07467ee01cd96fc072643901c58b68070607701bd7c9806e5ddd01b56f5806c5aa201ad637806a574e01a557d4068545e019d495406650ae01953e500644e32018d36bc0624bb001852bd406049b6017d266805e48ae0175201405c4786016d190405a454201650fb805842e2015d06f8056419f0155056c0544070014d01dc0524069014504ac050413e013d04fc04e417101350bc804c43fb012d126804a44b4012512980484564011d16c804646b601151cd00444810010d23c40424a1f01052df80404c9e00fd3d0c03e501300f545e803c529500ed4f8403a561900e55c5c038591900dd6c0c0365ce700d57fcc03461b400cd9080032663800c5a4a40306ca000bdbe0c02e72cb00b5daf002c7b0100adfaf402a835a00a61b140288b18009e3c5c02693a9009660640249cab008e839c022a5f20086adb8020b00b007ed5c801ebba5007706e001cc7e0006f3b1801ad5c700677294018e487005fb068016f45e0057f53801505d600503d5401318c2004888e40112cc60040de0c00f42af00393af000d5b5c0031a30800b76dd002a17a400994d000229b84007b873001b2d1c005df220013c0a0003fff0000c333800214b3000453880000000 30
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

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.windows,
      Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.table55]
  intro i hi e he
  have f : LaneSieve.pos 248 = 5588 := by decide +kernel
  have h := LaneSieve.compiled.2 (2*i+e) (by omega)
  simp only [LaneSieve.arg, show (2*i+e)/2=i by omega,show (2*i+e)%2=e by omega] at h
  exact h
