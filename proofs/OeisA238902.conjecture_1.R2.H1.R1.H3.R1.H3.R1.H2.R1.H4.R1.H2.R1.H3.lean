import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1

/-!
A direct segmented sieve on the progression 21000 + 162*i + 67.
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

private abbrev pred (i : ℕ) := rough (21000+162*i+67)
private def count := Nat.count pred

private lemma append (a n : ℕ) :
    count (a+n) = count a + Nat.count (fun i => pred (a+i)) n := by
  unfold count
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ pred (a+n), ih,
      Nat.count_succ (fun i => pred (a+i)) n, Nat.add_assoc]

private def window (a n : ℕ) := pop (primeBits ds a 400000 21067) n

private lemma shift {a n : ℕ} (h : n ≤ 400000) :
    count (a+n) = count a + window a n := by
  rw [append,window]
  congr 1
  symm
  apply pop_spec (S:=400000) (by decide) h
  intro i hi
  have e := bits_spec (a:=a) (r:=21067) correct_ds (by decide) (by decide) hi
  rw [show 162*(a+i)+21067=21000+162*(a+i)+67 by omega] at e
  exact e

private def windows : ℕ := 0x713ef3378e0520f86706f25305ceb5b26244f6bca223c7395adea1dbd4c06a28198d36b77bf24ada57cddb9c06af1ab6d8b9555d1ddaf63d81157f6b73e967584da06e10a53916368d3a1ca1d8bb4e12952d62df677745157bf7d6e90355d6c1128471d72915ec522759678c67433d60bfe9c517957ef808d4ddd5deec41f05155ae788344a555bb8cd777f55622384d7655160d35f29153823559c4e54d0e64291a15294a1aecdd54799688f4395098982fcf153c72b8e91314ebb72b947f53908147192d4db140c7de9d3664a4c32754d8d2075c8ed36038d372f54c489b02caa530f310e93ef4c30e39f590d2dca02e51fd4b2b6922c9bd2b3387752af4a862541d48d28a00e573514a10288c4f2d27b334791eb49bde4fe52c526994799091499a93e4cb3d263b728332b48f718274f7d2097af391f547a67099cb9d1d28900d3b94733021245f51c41747f21d45f2c338516d1742bd1123345b9ea4dc2f5168cba0918f4597b11bc15d1603e53d25945041951cf3d1388fea75cb43df25fec59d0bd2bbf723942642c3448850937891953f42009ec3c8a50725ecf34a141b379464ed505f0c0e91f5417149c8d605056d6157119413a65aa4c05040ede971df40cd0e8d42ad02852f2b52d404a2eea50dd00d1ab252733fe873a04f24ff1f4e3f54b3f86e33ad8b4fcc1ae5d3273eda730a4854fa92eb1b1f13e79b5d3c96cf9918bfb5013e444e3b42ccf8652adf36b3dd92bbfc54cf60ef4eb5953d43fc5f41bcf4bc0c7f2b33d19c231c8b4f2c165f30593c7bb128c55cf17080c129f3c47253dc2c4f01f36032753bddbab7e19cef22fb3530d3bbe2ecf45b4ee281fd92bb3b6aaa4acbbced80ee3b0773b21cd50c6e4ec5d42b31133ae36cbcca9ceae78e076473a9af0084734ea42589704f3a5ce85ec674e800a33b72f39f5b75544e4e68f9fd90e93999b269607ce614c2670c53970dbbbcd34e51f7b7d207392902eacf24e451d34517538eb9a97c63ce385c169213385ce4c3c8b4e14b12c137338021d014fa4dfdfef7f30737e3e4dc4034de757ccd0d7379364c6ce2cdcbcd1b132336f3371445ccdb7c79872bb36d5195acc7cdb05a77918536998c4949ecd8d7cec71c1362c1c5d4becd8613bf52bb360e76154f8cd774091f07d358df3b7d1acd61085f11a5357a439b43f4d5c20afb3e93521e5efd3a4d4609ae514334ca0528c4acd2d9f487059348f7b70477cd1eff367549344b54b7c82cd06b17db06b34112515c6eccf82cabd27933d70d2ec69ccf0f29dd2f333a6c38d553cce74097b17933764a97c29ccd8c035f12133595268d294cd1835fb0ef3332dd69515ccca50fcb097331f9c634b64cbe4ddc31db32efab8ed604cb2635770733299bf24519cc9a806b322d326065714f3cc90edd0f25d3230945e57b4c875f82b2ed31ee1d1fcc3cc76cbc1332331d1c988cabcc721272d28131a28422cd4cc618ac7f1db317cb0784584c51064312e1311e5de44b7cc3e3047925930e61053c704c327abb336530a4622740bcc11d643d3b93034a863483cc03db07d26730061fdec74cbff3bb0d2572ff3a6c7468cbfa96df702b2fce6e11ce1cbecb03490fb2fa04f85c41cbe371b2d0832f7b5f364af4bda3a9211172f5695574714bd1065971ab2f285599428cbc7c894528d2f0386ebd1fcbb31d49f1532e8349f9c74cb9c3f9631392e67ee8244b4b90dc72523b2e15dca5c4bcb80f17731d52df18e92441cb759687f1a32dcd564f41a4b6ece1f918b2da92e8f48acb63836871512d731c7ec634b58495a12dd2d4f13f6c094b48969272c32d196040c764b441a4c70b92d07653ac80cb3b1cdbf42d2cadb9fecc14b26f8e8f1eb2c6680fb5384b1769e952b72c4bfb7750dcb0a21df94c72c1faddec7dcb037984506f2c05146c4a4caefa6f2749d2bb5b1f142acae6d8ff11792b89b18a4bacae02e0631852b6f33dcc3b4ad75f1491a92b54b0d84f34ad0c6a0b1532b3a72f2c27cac17f4870bd2afd4032c3a4abd1d5452392aebb427ccd4ab235e1d0b32aaead5e445caa74cc6f3932a946360c35caa2ea90d0b32a7a39ee47a4a9c659fd1cf2a690edd48eca981784f1192a4efe974344a91930231752a3d9fe8c45ca8d36cc91bd2a2c3114c174a86c6ea12e52a1292f1470ca7e299293dd29d6133c466ca73543ef10729b38243409ca6450efd2bd2988c1eacbdca5dde1f536f296eed27c40ca599944324b29555ebec6eca5337343211294441194794a4cc74f33352921e2de4524a443cfdd0ef29083f115154a3990a5303328ddb7c349bca354a79112b28c43026cfa4a2eedc8932f28b34423ca2ca2aac5ff1ef28a22cfc444ca2448ae91792888c2114ae4a200ef750852877c77fccd4a19b78971d3285e724ac9d4a1367fb51d9283cdab44754a0b0200f2b3282392e1c1aca06cadfd1b5280a43d54854a00769a543527cf5ebdc3549efae80928f27b648e4c88c9eb7accb191279d4173d2d49e53e5211ad278caf76c3449e117e2d271277c06e8c1449d48fe672352749efac53149d06b70f10927393b95459c9cc3e2872072728a1b5c7a49c81201d24f2717e7cecc449c1de78925526d5b81b47049b35d30917f26c5325847c49ab1ff7350526a45221c4cc9a4f50af1f3268b8f59437499ec34b902f2672f1e0c72c99aa994d1132641a39cc37c98e58ab961b2631313847c498a4393313f2620f41bdbdc984242a52ab26004544c2f497e0cf4331525f0049d488c977ec68b13125d786f44aac96dbc8450ed25aeec6c482c969b6bbb42b259ec49348fc965a43b5221258e5a1449c49618a67f26f2575e5e0458c95b76e5b1f32565c5fe4a3c9556a05715f254d7276d0549515765f0eb253d56f654bc94d502170712524fc8454049433c5a369b24fca63cc4a493d27b5b0d524dc52cec53c935124df0cf24cc6138419492f2015d09524ac5eaa45ec9271863b2f324945dbf4d1c9231953b179247438634c84917085f11112454279944f49110e49504d243c3996450490915e291552414812c413c90122ea342323ecbb3147048f934bdb3e323dcefb5473c8f54020d0fb23cd202f41ac8f14c30f10d23bd31e5c5f48eb5649732323a5738e46fc8e7686872b52395c2ae43748e374a1f1a12385fa42c1dc8d9accc71cf235ecec9c7948d5bd70121d232fb3a350648c9f3ecf14923200408c97c8c60ab9f0af23088b53456c8c02826b24d22f8abc742fc8bc3de6709522e16960c7248b46ebf508722c2138ac4548ac972fb231228b98cfc2548a0f3a5b0772274553f444c897484fd26b22554887c92c893680cf0a12245d365493c88f8b38304122271b79c3ec887dcbad12d2217c46648e488400a49051220842154bdc88021c7529321f8c94648cc87c4564145f21e95df5c7f4876864c748b21d26f98c844872b2e2122321c330b0c88486eda81111d21ac192fc0948635afcf05d216f072067dc859dbea70d1215838bec4c485429e65059214921ebc36c8505e45529b2139d504417c84c8b93108b212ab168c09c848c1ec50d9211b6c6bc56c844fba310f9210c73abc51c8413dc1740b20fd73234bfc839a9d931d120df1b31ce24835e41c90ef20d00eaad6ec830396a71df20a30916c38c826df7cb03b2093f36cccf48231ed5d18b207d56dfc46481d770dd099206e647ac884819bb8a30a1205f7e22cb14815fcfcf0dd20506655d84c80e7d5f90c520328949488480ac280328d202388ef474c80700a211112014a15142b48016d3f138f1ff6d4c5c2547f8241331b71fd9155dc4bc7f28e9272811fc2dae4c3147eed654d3391fb4075558447eb2a1250cb1fa55c8846c47e7811510fb1f969aabd16c7e3cc8692291f5b84ef46a47d51001142b1f4cdb33c41c7d1634674f91f3e27524d9c7cdb36eb31f1f2f7ec5c4f47ca09b9d1251f0afb9648a47bf1ce1723f1ef5362c4c2c7bb782070e71ee688d8483c7b7cba731571ed7e9cac7547b427c4f2071eb39524c5247ab15faf11d1ea519e64b4c7a771fd713f1e80a953d6a479e556212631e7215b4432c79ab96c917b1e63abe844b4795504dd7371e4e11234ed4791b374b2271e3f80404f2c78c51ddf15d1e29fd4c441c788b1efd1371e1438abc6fc78348e1105d1e05e6f9c33477faca734311df02b35c50477a3f67921b1de1e2c04d34776b02d71bf1dcc889f45547715538d0ef1dbe193cca5c76db74b51f91da8b02bc4dc768629173df1d9a632fc72c764d34a50951d8534da43ac75f8592b5571d76e590499475bef33128d1d68afc8425c75867ec31291d535fa8553c753134291d31d454e99c06c74f8a68f6fd1d371bbfd8d474a39ae111f1d1aae5d41e4744eac830ad1d0ca6a3c2bc73ddcce30e71cdb57fcc38c7335228b1911cc63085c9dc72fd172918b1cb8563346ec728d9a272f31c9c5eefcc0c72558c430cf1c8e5200445c721d53c905d1c79603bc62c71ae112b0851c64945fd764717674e32bd1c568a7ac6a4713e3b311551c4899eec86c70eb24dd2351c33bd3ace4470b35c6f0d71c1ed848c20c704405c51b51c0a1512ccec700cdcdb3051bfc40f5451c6fd57cc31b71bee77ecc65c6f9dfe4d2a91be095ef486c6f668cff0d11bcbf2e4c69c6f13fced0811bb7320a47146ec15f471fd1ba969c9c7146e8a34e51df1b9ba69d43246e5348ed1111b8e113ac3146e1ca3a31a91b797a6ec1fc6dca68c12851b6bd79546846d9402ff4f71b5e1ab9c0ec6d5ce64132d1b50737848cc6d0b68bd0bb1b3c136045fc6cd52be506d1b2e900f4d446c9ed25f2b11b20f5abc8c46c6855550951b1331eccd546c3158032ed1b05801d477c6bfab43d0431af7db08c7146bc443db23f1aea5cdfc4346b8e76ff0dd1adcc4f4ca346b5838e72611acf5a4645ec6b077c312531abb3938c3ec6ad150772d71aa6c4ff43546a8071e33551a99783544b46a4abb431791a8c0a594c2c69fad0c324f1a77fbcdc5dc69c4ec5b0e11a63dc0f45b4693ea5d11851a42468cd4e468ee93951611a34f1acc78c68b9337b1491a27a195444c6883b9e902d1a1a4c02c39c684e818f6a11a0d0d6c49a4681990192e319ffcb13482467e4504702f19f26604426c6794a86b05719d7e94f414c67453a5317119cab0e7cc7c670ff0c711919bd62e8c6bc66db9fb50cd19b055b8c1c4668c76e3803199c8994ce7c663d109b17f1988a0dfc89465edfca13351974e6bc431c659f3879421195aad135064651b609520b194069ad43dc64e7d20d1671933646a42ec64b3c6290e519265f7a5104647f5c4b43d19195599448c644b44a914f190c4f6143bc6416e21f0f518ff2c8842ec63e2888710318eb9fc043b46395185950718debe8641dc632d80e713318c4eac95acc62f9e09306f18b7ee414d8462c53f8b11f18aae748c0dc62921c2d18b1897a181447c622ae1d11dd187dcb39c65c61dd744514918641cf9c54c615d74f129f18511d89da24612ac81916d18445ffdc31460f846f70b31837a327c52460c4d411527182ad015c7246091e989125181e191744f4605f22d1075180b06e243646012d4b106b17fe3ce746ec5fdf8f3311717f1837646d45faca97312717e4d323c0ac5f79e5df26517cb7ed0c7c45f147edf07117b87c28cda45eaf699b06b17a58202c59c5e7cc30b48f1798e472cb845e4a4795261178c5a7442fc5e1834571ad177fba6ac28c5de5bc9507d17731648c3345db3168f08d1766816bc7845d80ff15123175a031044d45d4f15213b3174d770bcaac5d1cfd7b1d51740eaac41145ceaa8d122b173465e6cb4c5cb864151011727df05c0d45c8682ed13f171b7482c1dc5c54eaab293170f07fbc4445c2353613bf16f621de44945bbfa8d13b716e9bed1442c5b8daf4d09516dd4870c6dc5b5c1c7905d16d0c0a64e8c5b2a4fe107d16c461eb45dc5ae05ec10f116abe6bcc0dc5a96b5f70c9169954b4cb3c5a4cc82f1af168d1e3e42745a1c097f6fb1680e035426c59eb1bb5115166e7e6bc1a459a16b1314f16623c6bc47c5970ab0731b16561132c2245927405b2751643a39ac95458f64fad221163787ffc97458ad33c711d162535924bfc587bff5d37d1618eaa0c8c4584b9f2d1d9160cd01f465c581ae1071471600ba86443457eac26523b15f4ac2349bc57ba10c10a715e881c643e45789dc610d115dc5d08441c57590e0d26d15d03b18444c5710e7a31e315be4c77c1e456e0a56d33915b23542461456b04c453e515a62166474c56506f6f1eb158e308f427c55f13eab1d315765909552455c181c527b156a472a4304559121db063155e502a41cc556176bf3a11552695a48bc55324edd0f51540a105c3cc54eaa7cb0a11534c483440454a387b51131522f712cc145474092334d15170b75c5ac5444539312f150b1f1844a45414bccf08714ff57c144f453e5ee3f2e114f394cf41d453b6a07105114e1dd8642ec536fce971e514d6079e435c5340591107714ca2e7e43d4531164e919714be862942ac52e2bc8d21114b2ddb042d4529d045358114a16813460c526dc43112b1495955bc72c523efba10d114840b05458c51f8e4bd23b147850a2437451c9e96b0fb146ca84441cc519b40e905d146110654a94516cc5990a1145550864814513e2fd334d1449bdcf41c450f863af13114329148c6d450b3510d2e7142706f248ec50851e7725d141b76cc4a7c5056d9db105140a3fd847f4501205e707d13f9269f41744fcd3b0f0ef13ed8d2ac31c4f9f468d12713e210bfc5744f7145e32c313d696b94b844f43755310d13cb3266c6844f15b10908313bfb7c4c3c44ee81c5d08513aeb089c5fc4ea44e1d24113a34f56c1044e6012b90ad1392534eca9c4e32c3033391386f7b1c3b44dee4c5d2031375db8a422c4dc12615077136ab2b84d1c4d93e1f3067135f57dac3bc4d6694bb0591353f3e3c6644d39259b1dd1348a86243e44d0c3b210ad133d61374b844cded0f52d513320d40c4ac4cb17f651851326ac03c6f44c8422451d1131b70af4ca44c5733370fb1310432d52f44c2a9a51255130505854e744be73b5708b12f4394e497c4bbac0fb13712e93435c2dc4b783b7d15112d87e1640a44b4b9bdd1b312cd6497465c4b1f816316712c2417bc3544af2f48f10f12b7302b475c4ac698c30b912a67b2f4c144a83ef2b115129b728f4f6c4a57d4b748112907f25c8a44a2bdd332d51285558dc3ec49ff32970dd127a3b5ad53449d353bb24f126f4a4f4d8449a6fbd312b12644bf256b4494f5d7b041124e673ac25449238c831f112435f3943d448f785dd1f312385e56c3b448cb8c330c512227387c73c487415ff05f121775a756644847df650b5120c8c9b4714481c6b7322f1201a312c40447dbd29f0e911f17ea0471c47b094cf33b11e6adc3601c4785125b1c311dbdbe049844759de8d3fb11cbae624894471929b315311c0e2124e8446ee080119311b60e3ec67446ad5b8517911a08b5bc874466cd91b1031195d957c3244641e24b065118b1043c3bc4616cbb10df11805da6c7e445ebd58b15b11759514408c45c0f01104d116ae81244ec4595faaf4d9116025c2c2ac456bc5c913b1155a747ca3c454136d5139114b095dc1ac45171b3b2ab11406af6405c44ec40471531135cdf2c38c44c23013129112b3bf144944497b0cb0411120af7ac644446d703f01111160e0a4e6c4443437f163110b824146444418ad751171100e12e424c43ee3c5906710f653ac442c43c42da106510ebbf5ac9c4439a0de909710e15790416443704b8f0f510d6e1a3485c434676e909310cc62274764431c7d991df10c1d758cabc42f2887f3bb10b776b4c56442c975fd39310ad2e06c284428b26592db109d79974f34424c338b0ff108dcb2140fc4222c24f0ad10839be3cefc41f9b09d07d10793e8747d441d0168d0a7106ee267c8fc41a7032b29f1064a6ff45c4417e1b5304d105a55e541c441548e9d0e7105001da48e4412b68ef0d71045b72bc62441023a17051103b6b86c08c40d8e39759d103134bbc46440b077a71bd10270be541944087581d13b101cbd6bc5bc405e55f56bd101273b8494c4035ae651ff10085c9cc2dc400cb19f0290ffe085341dc3fe3dbe11510ff3df49c6b43fbaf0df22d0fe99cf3d1843f9229f12ed0fdf774e552c3f69bac70a50fd56f16c1f43f414a971150fcb3ad643a43f18ae610710fc12d38423c3ef039b733f0fb6f61f43ec3ec7808907d0facc11bd0a43e9f2d651930fa2c371c02c3e76e4b51710f98b3c3c8cc3e4eec5d11b0f8eb3ca453c3e2696b708d0f84ab9353c43dfe7faf0870f7aa6e5c86c3dd6ac310710f70b8bdc1743daee0310cf0f61aded4a643d72fdb90cd0f57b49743f43d4af91d0b30f4db8cbca3c3d22e70f1e50f43ce3c45cc3cfb3b330730f39dd5044dc3cd386796a50f300481cf343cac637f0690f261d45c2ec3c84951b1850f175f57c7ec3c4966ab0db0f0d8b2fca643c2255cf1750f03abeb43843bfb041d1e30ef9de0446a43bd3b37508b0eeff930445c3bac19f30710ee618e2c4d43b84d7031730edc64eec3643b5df9b70950ed28daacabc3b36d8ef07d0ec8db4fc51c3b100eb925f0ebf13c3c39c3ae908c53cb0eb562b7ce6c3ac1f3451010eabac19c8343a9b40814fd0ea1ea804a543a74480b0cb0e983f2ec2a43a4da1690d10e8e9a45426c3a26f7c30250e84e1c6c35c3a007d7d0470e7b4d44468439da06051130e6cfb23419439a0957d07d0e636088441c397a2cab1670e59bc01c2a43940895324f0e4b5abe46cc391a47750590e41dc79468c38f3f18507f0e383862c3a438cddacb0f90e2ea1b2424c38a7c8972930e251ab3c83c388159273590e1ba4afc83c385b55c90590e1210e241943835718b11f0e0884274cb4380f05216c50dfef7f7c2f437e9214915b0df59602c35437c338670ff0dec1ba6c49c379d54ab1950de29886456c3777a1e92e10dd9302c4bbc3751ddb32250dcfb7d44214371969b113b0dc1ac93410c36e109f505b0db393d4c0e436bba50342b0daa38534404369657190cb0da0e32040a4367114071c70d97a7cf483c3639775913b0d89b49dc18436145a931750d807337c8c435ef209d2930d771d99c32435c9e8370b30d6dc91d417c35a4ce6703f0d6486235154357fe2010d10d5b64a7c204355a9d7f0390d5213f644b43535f9bb1970d48e361c6d4351118eb09f0d3fb44eca8c34eccb230f70d368f4640dc34c853ed1510d2d85bf461434a3eeb32150d2459e74f6c347f0d4f22d0d1b40a44464345ac4832450d1227f6c09434364f030950d08f7f3c53c3411c98f23b0cfff5aa489c33ed7f071250cf6e844501c33c98a791ef0cedd483c69c33a540631430ce4c0334cbc338116510ef0cdbbd9f49cc335cfcb30230cd2ac9246ac333897dd0790cc999b0c83c3314df310e10cc0a0fcc07c32dec0570d10cb327a5d42432ba59934370caa07f64b24329688dd1370ca12f9fc2cc3272e80b0270c9841fe414c324f3d2b0b50c8f4d16d004322b77870590c866b4849cc32080f0f2870c7d8735436c31e4144326f0c7494b8e0f431c035e51a30c6ba82f4614319cd2850db0c62c206c1c431796daf1bb0c59e5bd5b3c3155d60129b0c4c9fc6438c3120fe8109b0c43e0f4c21c30fe11f308f0c3b2355c31430db03cb05d0c325f18c3bc30b7e55d1470c2988d0c6e4309460275070c20bccfc24c30601eaf1850c13b2014364303d0dbd1fb0c0ada3f45243008a6b93cb0bfdc687409c2fe5d7110710bf51197c3a42fc2c7d116d0bec5620c4dc2fa006bf0350be3b668c0342f7d9eef08f0bdb196d41042f5a9c590ef0bd2626cc5d42f3858d51d10bc9dc4e42942f1646030c30bc1407441642ef37fed3230bb896b846d42ed133053910baffcb842a42eaedda711b0ba78590c2f42e8d18ed1310b9ef77ec1642e6ad1fd0470b96710b434c2e48ab852410b8ddc4c417c2e2643071350b854a3d444c2e03f9bd2a10b7cc4b2c3cc2de1eaa318b0b744a0d4bb42dc06e512450b6be43ac0dc2d9e9c030810b6372dc47042d7ca91503b0b5b024dc8942d5b6e0d1fd0b52a7cec0a42d39e18b3dd0b4a43adc3fc2d18143b0910b41ca93c3442cf6911d04d0b3969abc2642cd4f7471070b3118acc49c2cb3f1d50710b28ce74459c2c925d5122d0b20650ac1342c70d2a717f0b18028ac6042c4f63832150b0fa5c2c1b42c2e485f0230b07731cc1ac2c0d61451c50aff3891c2d42bec5e8b0650af6fae7c0ec2bcb511d0b10aeeae9ec47c2ba9fefd1970ae659f846142b88ea4b1510ade193cc56c2b67db1d0770ad5e37845242b46e5e31210ac572c8c02c2b057ecb0d10abd43b7c0bc2ae4655f0db0ab5040ac23c2ac3ef3519f0aacf55ec8242aa387b511b0aa4d7cb44f42a82e74b08f0a9c9cd7430c2a6215fb0b30a94844bc2bc2a4196ab0c90a8c4f29477c2a20d30119d0a84303f44142a0084df0e90a7c205341e429e016c304f0a740a39455c29c02d0915b0a6c1299c16429a008812ad0a63f1c2422c297fc79d0150a5bed704884295fdabb05f0a53f575cb6c293f7a0116d0a4bdd3a4b7c291f89350470a43ed84c2b428ffa5811310a3bf34c4cb428dfc3b30d50a33fad3453c28bff57d14f0a2c0689c74c28a02ced14f0a24193148bc2880788f30b0a1c38274464286101f108f0a1447c54654284125150ab0a0c4c35cad42821528f0fb0a047196c50c280218a31db09fc9937452427e28aa903b09f4b1db462c27c2ab1d05709ecc0d4c1d427a349ad05f09e4ec89d33c2784272f14709dd25d0c72c2764b7e707b09d53cb2c7dc274562e906109cd660943942725da2303b09c5931ac3942706890f14509bdb9d5c25426e711d32c309b5e3cac40c26c802351a709ae30a0c3d426a96e5103b09a6823e46d4268a8d650d7099ebde3428c266bc39d1cd0996ff9bc53c264cac0f0d1098f5774c234262e2adf4130983ebb8cf4c260056f706f097c440dc79425e1e94318b09749d244be425c319b306b096cfcbcc41c25a4d92d00b096562d0c6dc2586337d0af095dbbe2c0a42567d9070d109562561c1a4254975bf129094e9568c3ac252b46fb3ab09471b5b40cc250d281f40f093f8a47c58424ef17e11310938040449b424d1088d01f09306b2dc64424b2f1cf07d0928fcd4426c2494b29f02b0921725fc1dc2476e2330590919f127cd14245907310e309128e69c1ac243afaf92ed090b0f23c5dc241d622d05909039bd4c44c23ff9f3b11908fc2a75c40c23e1af530a708f4b33b437423c415431d508ed531cc1dc23a6730308108e5f0c647f42388c70909508de85f8c9ac236b051103d08d71d1dc25c234d58db1cd08cfac77c09c233041e718308c868d8421c2312e3ab04108c106dfc68422f58cf50ef08b9c800484c22d8aa3d07b08b28bd2c08422bba44510708ab2bf043ec229e31f305308a3eec243ec228162b9323089cb09e417c22645ed7021089579dc4194224757f51ed088e4505c1e4222ac3b510908871aba4164220e3dd90e5087fff98c04421f1c5110490878ce09468c21d49f1d0b908719a77407c21b821a904d086a796942fc219b7b2d10708634b62c58c217ee495313085c1594c32c216232e70e70851800544f4213794174e5084a5052cee4211b0a2114b08433599c0d420fe88c3043083c1ec5406c20e2221509708350522414c20c61a3d06d082df764420c20a99f7f05f0826e703467c208d65e5149081fdf3245b4207166690710818d18440742055712906b0811dab4540420394fa9023080ac697c04c201d6fd92210803dbabc6742001d02126107fce51f465c1fe5bce102d07f5fb97438c1fc9e6fb1a907ef0128c5541fae39690a507e82159c1441f92a4fb0ef07ddad6cc7b41f69461b0d507d6d80ec5841f4d633703d07cffddbc10c1f323d791cb07c92001c1b41f16bdbd4af07c24bdb40f41efb5fa359707bb6932c3d41edfdcb905b07b48b62479c1ec4634f16107adba31c1c41ea9755b05907a6ef85c50c1e8e291d04d07a02c42415c1e7326790830799689c40941e58253321d0792a814c2641e3cb20f02f078bd4aa42dc1e21d51f07d078511ab4b441e06df7f187077e616fc2241dec4d0b2690777a52bc0a41dd17d351d30770fefc410c1db6b1c118b076a420bc58c1d9bc6010df076394d741f41d811bd509f075ced40c2e41d667d2d2c107564bed43ac1d4bddc11ab074fa42a41f41d3159b30810749142341fc1d17038b10b07427ab1409c1cef8ce328907388fc3c1ec1cd51bff0190731fff0c1941cbaea1506f072b7214c54c1ca0b4e90e10724da0344fc1c866f2914d071e58d7c59c1c6c0c690bf0717bc29c1941c51ab45183071132e540d41c37a2ef219070aa7ffcae41c1dcb2713f070427fcd04c1c03bdcf26b06fda1fec2941be9ab2345d06f72725c7c41bcfe8bb05306f0d08642841bb64dc331506ea592e4d9c1b9c9a1310306e3fa7340f41b82c5c514906dd800844641b694cc103b06d71a1e44bc1b4fde5160506d0ca47c5241b36525104506ca7ab141341b1d140f02f06c4110441a41b037f8135106bdc150412c1aea346d1e906b76a00c5cc1ad109ed34706b1105442ec1ab79afb0bd06aabf7447141a9e3c9f1f306a46fa445b41a8524fd1b9069e201a46941a6c06270730697d94142bc1a531d9b09306919dd642041a39eefd121068b57fac0741a21228b1fd06853057c3241a08187b07d067ef34f42fc19ef45fd0990678b277457419d666f30f506728b54420c19bdb907123066c54a9c56419a514fd1b706663b5f43dc198c65570ab066002a0430c1973d77b1f90659eef8c734195b6a7f0af0653c7a6444c19430f7714f064dbe17c5e4192ac2e937706479d37c084191223313230641768cc4c418f9c61f0a7063b5e3d494418e1293903b06353a95c31c18c8c0e7093062f25bec52418b00a2b125062912ef46dc189833c302906230f30c01c18804d732b3061d171b420c18686ac10bd06171d8c474c1850797910706112006ca0c18389ee50f7060b2772c53c1820ce33357060534f7caac1808b70925105ff3833450c17f12df51cf05f950f0443c17d95f7516105f360b1c1cc17c1daf310305ed85c7454c17aa26af1e905e789e342b4179259591c105e19e834434177abdd905705dbca09453c1763705321505d5ec0f45b4174bec430a305cd1874c4cc17289fb33ad05c73d1fc86417119bdf1f505c181b142a416fa57632f505bbb588c5cc16e32c353bd05b5ef55410c16cc222704305b0178548cc16b4bf9b00f05aa543fc134169dc2791b705a48b9cc2f41686bb8d123059ebdbdc624166fc9e105705990a1b41341658b3a51c10593598dc49c16420cc106b058dadad42ec162b67dd047058801b441a41614b56308705824ee7418415fdfd09083057cb16ec20415e776ed0e305770a32c2e415d0e4af26105716a4f46ec15ba1081063056bab48c34415a3531d05305660a43431c158cf9b11ab05607c02c1dc1576c0f3095055ae35ac1bc15607f0f05f055546cb4b4c1549f837039054fbb90c2dc1533a24f205054a2053c184151d65a321b05449e21444c150738e3077053f1d2ac28c14f10cfb05b05398a11423414db2519233053404a0c59c14c54ab5081052e8e42c46414af06af04705290c7247cc14997dfd04d0523a1a1c3a41483a1eb071051e1fd1c1cc146da4f91fd0518b00fc1e41457d02919305132f3e420c14421adb1b3050dd900c704142cc70522505087449c30c1416e4f7037050306aa41641401509910d04fd9707465413eb7bb328704f83775c61413d66fe929504f2eff5479413c1242102904ed90f94d3c13ab8d730a104e840ae417413961fb312b04e2e53ec20c1380a2af01b04dd8b7bc114136b89ef02d04d843a640c4135677d501104d30d2741dc1341996502b04cdcea84704132c9c9d47304c8845fca241317f74940504c35e4dc2fc1303059105504be1c4ac13412edc62304304b8c8d3c2e412d8bc3b02d04b39919c04412c3f47f16d04ae6c11455412af97b914704a94c91c25c129ad5012f304a41ab34044128629ab24f049efb8e486c1271aa974610499deb043a4125d2f950290494befec11c1248caaf10d048fa67e45ac123449d70e9048a7db3cb041220000b0a70482e2194a0c120160070c7047dc175492411ece06d0b90478b16fc49411d8b6070ed0473b3d8c33c11c47d231c3046e9aea42ac11b052891c704698fa641f4119c3665135046482ab4394118815b94a3045f87d7c11c1173fc9b23f045a8ade48f4116078a1047045598c9c1a4114c59b31f70450932bc0d411387d59203044bac86c6241124ac4f1fd0446bcc844b411111c630950441d74041d410fda55f01d043cf417c1cc10e9d28f14d0437fbe94d4c10d5ec29085043305a1c66c10c2630703b042e2dc7412410af17a33eb042953d7426c109b904d01104247233c1c410880f9b293041f95b2c44c1074b3cf041041ac3f5c1f4106136770ad0415f1b9c0b4104dfed714f041111a042ac103abf45053040c4b0ac4cc1027a31517f0407856ec4e4101495032810402c086c0e4100171810c503fdeeef42f40fee666303703f93875c89c0fdb56a12bf03f47993c4ac0fc86a6508103efb939c9440fb57c3f0bd03eb112a44240fa2d76f07b03e66049476c0f904af921303e1bea14a4c0f7d82e328b03dd0014c2b40f6ac26d47303d85d7cc1c40f583b5f17f03d3b51ac3ac0f4586db0c903cf073e42040f32b93f07703ca5e5646c40f2071e514d03c5d29bc7ec0f0e05630f503c13e51423c0efbb29f02b03bca157415c0ee95c9d0f103b815d846840ed755050cf03b38c5f42a40ec52fbf0ff03aeffa244f40eb2d2652e303aa6d19441c0ea076072e703a5de45428c0e8e5f3f48d03a15b47d16c0e7c4e2f2ef039cd741417c0e6a636130d03985142c0840e58608b0150393e3af43d40e468eff171038f66ca44d40e3488c9151038ae2e448240e2298390a9038677a243a40e10daa50710381fa6f49cc0dfef8ad01b037d825743e40ded353d05b037919fb404c0ddb9aed0a50374b5dcc32c0dca4de710903705fdc40ec0db8c58703f036c054ac1bc0da75ec30830367af9bc2240d95ec4710d03635104cc540d8460030df035eea6641c40d7302210bf035a9b65429c0d61efb10cb035652f4c0bc0d50ccd9065035214f1cb940d3fa2ab0d7034dcc4dc77c0d2e9f4b09703497f4ec20c0d1d774713503454000c09c0d0c44190ad0340f874c1940cfb64a3011033cb425c1240cea595718303387ddd424c0cd98e532090334497a42240cc8c07703503300e56c4a40cb811fd035032be26e46dc0ca721bd0690327af0241fc0c9659f30f303238000c0d40c85d50f16d031f6681cb540c75448117b031b4eddc1d40c64d4f702903172493c2cc0c54773f013031307e045e40c43e1871cb030ee43ec1a40c335e81045030ac54840ac0c22e9f51fd0306b126c2840c1281371a5030293b946540c02571121d02fe9130c2440bf2031f22102fa860bc1c40be20cb304102f68108c69c0bd1dc1701b02f26ea6c3140bc1b5db09502ee6c5745e40bb1be4909b02ea661f404c0ba1c60d03b02e67440c7640b91c99736902e26895c1c40b81af2b1b702de783cc73c0b7222d108102da8d27c1940b62545b08702d6979fc59c0b5290a90f102d2a791c4bc0b42cd3d0c502cebe90c2240b333a9508902cadac0c9ec0b23c8f116702c701fb430c0b14293d03f02c32183c1e40b04a6df0f102bf4351cd7c0af543f104102bb64c1c2ac0ae5c34d0a102b77802c4540ad63c9f03b02b3a65f44d40ac6f27f08d02afcf21454c0ab7b82922702ac0859c1e40aa85a971a702a8290fc13c0a9928810ad02a46029431c0a89cf7d07702a08c5c423c0a7aa77d08f029cceb1c3340a6ba8a7053029903a0457c0a5ca74113b0295426cc6240a4da44711702918917c8ac0a3eb07717b028ddb444b7c0a30197707b028a2936ca340a214c5307d02867374c0cc0a126ce71bb0282bffcc20c0a039723063027f0aad43bc09f4e4511cb027b6731c7f409e656c703b0277bfcf427c09d7bdb318b02741d14c3e409c93f31185027083a043ec09baca1b047026ce846c35409ac5ac90c702694bbf40a4099dec5f1990265aa3141d4098f5bcd0510262142d4d1c0981111b331025e8021cbd40972d7ff06f025af1f649140964954902902575d8c47f4095644691310253ce22433c0948494508b02504f8dc20c093a47a117b024cd28b4234092c49cd155024951cdc24c091e54490450245d57947dc091068c705302426233424c0902b5a9255023ef689405c08f4e665053023b7993c7a408e6f3c305f0237fde942bc08d92105129023493e5c59c08cb63491d902312619423c08bddd3705f022db8efcd1408b0249905d022a5e43c5b408a2a8b906b0226ffa0c19c089514e30dd02239cdfc56c088794892a102203a054454087a2b33035021cdc90c52c086cb92b04502198488c0cc085f6087101021629dc41040851ff9f18f0212ded94ffc0844e2a7165020f9704c45c0837caf90c7020c43074924082a7e4d08f0208f4b9ca64081d4f8d09b0205b19641540810354519102026f0546dc08033c5112901ff3a7c42c407f6512704501fbf3a9c23c07e96dbd1fb01f8ba21467407dc53610b701f57786c95c07cf77f10b301f24b01c0dc07c2acaf04f01ef1145c80c07b5fb070e901ebdd07c0d407a923992ad01e8b376c254079c90f901501e5939145e4078ff6f55d301e2699d46f40783589106d01df45a8c1240776ba1b1db01dc1fd7cb9c076a43ad1bb01d90084c1fc075deacd0a701d5f729c4740751a98314f01d2db1d47dc07454f8913501cfcd0150540739132715301ccbb4dc474072cde8520701c9b960428c0720c0cb06301c6b26a413c0714920915b01c39e26c0cc070871d110d01c09d27c94406fc8daf00d01bd9c515a3406f0541f04d01ba9513440c06e456e702301b79783c07406d884e322f01b4a392445c06cca60302d01b1aa49c08c06c0cd6d36501aeb40c480406b4fd8105101abc021c60c06a92a930ad01a8cae248f4069d2b4d19101a5d480c914069178ff10701a2f31a47240686003f02d01a01856c224067a922713d019d2de342cc066f0755263019a48dbc31406637d510b10197712f40ec065803570ef019497e446a4064cb1272330191bf7a411c06410c5d2b1018ee151c5240635e033053018c10b041a4062a83b308f01893cc4cbe4061f7cc301101867c0b41b4061484c93370183b864c1ec06095a0d1550180ed50c40405fe3b37081017e285fc1d405f301e5141017b5eddc1f405e809e303b0178a485414405dd1b7b12d0175e62542fc05d20bb7089017327aa402405c72b4b12501706bfe423c05bc5e4d031016db3d3ca1c05b163ff057016b01f6c1ac05a6b76d03b0168517f40c4059be74317f0165aa6b4884059150f31b90162f9a3c91c0586ad290a30160561f4854057c2633031015db1a0c22405719d3b1ef015b138144340567117508901587d9cc164055ccee50f10155e748c0d4055259c50a70153491442fc0547f23b1fd0150b39444c4053dabdd1a1014e20b8cd140533686f1b5014b92cdc3fc05291a8b065014902fac13c051ed7f705f01467c0347340514e53510d0143f9a8cc54050ad6811a70141701d413c0500e85f13b013efbf4420c04f6faf907f013c82ccc80c04ed0da70af013a07ecc5ec04e31727099013786dbc09404d918511c301350fee4b8c04cf64b171101329ddbc57404c5bba92b701303465c32404bbe1bf15b012dbf02c1f404b23255047012b5717423c04a8808b3030128f2a8c034049ee7d110101268435c24c049538e308101241ef0c33c048bc1d905f0121c179408c0482658d029011f74c4c31404791de5087011d197d407c046fb58d175011abc1742e404663d87389011865c144cc045ceb6702101160d21461404537a812ab0113b8284384044a4009061011167a6c1fc04411cbb17b010f289fc27c04380c37141010ce136c42c042ee951161010a8e874b9c0425bac904d0108524d434c041cd1010e50106120c411c0413f43103d0103e0a1c4cc040b16f103501019e44414c0402129509f00ff61aa420c03f926930b100fd3423c2ec03f06fef1a100fb0ad6c61403e7ae3116100f8d4fc408c03defba702f00f6a83a410c03d653d109b00f483ecc1f403cdbd9f00b00f253d8c19403c50ea512500f03179c13403bca53912500ee1476c56c03b4160901700ebffa5ca9403abb8d302900e9d709c1b403a3368506d00e7cb62417c039b0f1708300e5b78743fc0392b3e102b00e3a3ac44ac038a5c9901b00e184acc1bc0381f24d0df00df6e8fc2a40379847304300dd539042e403714e3b02f00db528d404403693f8f06700d951eec19403613c6107300d758e841dc03591e5906500d549a4440c0351224f08900d34e2444340349221b04100d14d13c17c0341391b0b900cf523dc27c03395b1b03500cd5b8fc08c03318cb504500cb721dc6e40329e08116500c9823b41f403223c5520900c790f6c1c4031a773103b00c5aac046ac0312cdaf01f00c3c34640fc030b490700900c1dbf9c36403039b5d0bd00bff4a6c32402fbff6f08f00be14ebc7b402f496c502900bc367a40a402ed209714f00ba5834c86c02e59d0f04700b87b3943b402de3b6f09500b6a15c420c02d6ba590a700b4c5aac12c02cf668922700b2f5b0c55c02c841a706f00b13376c04402c127eb1c700af6285c34c02ba048916100ad9a4246a402b2d27900b00abcb9b441402abb60902d00aa0dc7c67402a4bd0905900a84aca4074029db23120500a68ed7437c0296d2e706d00a4d086c09c028fd13709900a3137ac97c0288e6870dd00a1621cc1f402822e49119009fa96642d4027b42c9041009df95ac80402748b652a7009c47a146e4026dca510d1009a99d741440267195701d0098f458432c02606545259009745cac05c0259c63f0670095a131c18c0253459915d0093fdb140ec024cc7ed09b00925e4545240246326f0b90090bbc644d4023fa8a1019008f1d5ec03c02392fc313f008d841dc12c02330149157008bf349c80c022c99cf183008a604e427402264a7d1790088c70741d4022001e907700873823c2040219b87b03b0085acd742f40213aa530b5008425e447bc020d8a490db00829d1dc30402076395215008113f04144020147e9045007f9362456c01fb43cf045007e0e20c11401f547dd12d007c96b7404c01ef705b125007b2542c18c01e9a7e91a30079a4be46bc01e3977305900782d83c39c01ddceb30270076bd44479c01d811ef0bb00754d1a452401d254031490073e036468c01cc9ac303b00727792c2c401c7208109f0071133f41ac01c17ac3229006fac094f1c01bbf21f00d006e4c0742ac01b65ce30f1006ceb88c37c01b0f1cd0f9006b84ddce6c01ab6ba929d006a2c7b40d401a5ef6104f0068cc29405c01a080df0e7006777124264019b1c6300500661fa141240195e0d50390064d1b2c56c0190a29318700637d1a4044018b66ef4d1006231b2c33c01863f8503d0060e6d2c4dc0180fc7303f005f98f3c47c017bc741105005e50c341140176b8d3233005d08c6c31c017199e305b005bc3eec7f4016caa1d05d005a8ba440cc0167b417251005950ea46140162c3411b1005816e7daf4015defaf0410056e036428c01592cf90610055add1c3f40154459109b005474ef428c014f77eb02d00534586c054014ac5d722500521a844bbc014613c51370050eb8741a401415d9d0e3004fc094c2cc013cbcdf1af004e9a5d4314013818af011004d727940a4013389df04f004c5007420c012f0d91093004b38bcc0fc012a9f750d1004a1a8bc1c4012617f50f90048f68447440121b72d0650047da564194011d39890930046c5ba47ac0118fd270530045b591c2740114c2632930044a80d44940110857f03b00439719462c010c4c390790042892c424c01081c6f109004185a642440104020114500407f5c443c00fff551035003f7a2cc1ec00fbe05707b003e74d1481c00f7ba3f095003d6e1b45ec00f3b2f111f003c6cdb41ac00efc3e3021003b769c4cbc00ebeea51ad003a7e7ec0ec00e8063102b00397e83c63400e41aed2ff00388be8c03c00e03a4f08f00379224417c00dc67ef1050036a10bc1bc00d8b30b04d0035b57dc0ec00d4f5911290034c8c1c19400d146d90d70033ddf8421c00cda7b51030032f383461400ca150d0cb0032133f459c00c67c0911100312b11c2cc00c2e7810fb003049b2c15400bf784b023002f6d90431400bbfced065002e9050424c00b894ef1e5002db90e468c00b539a5053002ce139c0a400b1d6c90bd002c0fa0456c00ae989b183002b3cb6419c00ab3185229002a6512c13400a7f7b30c5002999c8c3ec00a4bd0b03f0028cbc3407400a1a56b0330028026c4134009e76fd04900273a43c074009b5fd91e500267628c244009852890bd0025b187c19c009540ef07f0024ee5444fc009233a50bf00242c2341dc008f2baf1cd00236ac4c9d4008c368f01b0022b1ec44ac00894f9d0330021f955c41400866fe30b900214393c9840083a6790590020908f40ec0080e9931e3001fdf83c58c007e1a270b9001f2da44314007b525d185001e7bf045840078982f07b001dce90c32c0075e8810b3001d27b9456400734fe3187001c8053c4840070aa0513b001bd91bc44c006e25bf2bb001b3886c5c4006b961d07d001a971b40c40069281f1530019fcb040740066aaf503500195c0f433400643a030f10018bd7940c40061cb11177001825534164005f7e7b02f00179118428c005d1edd0290016fea0c164005ad32b04d00166ce1432c00587ccf0c10015d5aac2e400564a1f11100154a8cc0ec00540f170b30014bce044dc0051e51b1bd00142e5e4484004fb4f70530013a6b3411c004d8bcb06f0013208a44e4004b7a5720700129eb547240049728b0d100121a74432c00476bcd0ad00119d0ac13400457ac508500112262caec004393090290010a50dc41c0041a9cd0a700102df2420c003fbdc7037000fb11f417c003dd3830a5000f39e442fc003bfdf703d000ec6d74574003a2dd3095000e554c42540038777f1eb000de46c40940036b2d9017000d755ac1ec0034f885097000d08f5c0dc003358430c1000ca0fc40ac0031a9330d1000c33c5c1f400300d430b3000bcfaf42f4002e77850cf000b6cf5c2cc002ce7bd0df000b0803476c002b609d0bb000aa90840e40029e30f08f000a49b3491c0028661910f0009eb8a414c0026f9e10630009926d41dc002590b10cb00093a564134002436cb0cf0008e348c0cc0022e01303500088c4a41cc002186f90dd00083774c14c002037470c50007e346c16c001ef2f9059000796ec432c001dbced037000746dbc1dc001c83170350006fac3c084001b5c710590006b1514144001a30cb0c90006681dc0cc0019141302b0006212241940017fe430830005dd7442440016eacd053000598d5c2840015dea303f0005565642bc0014da8507d0005155ac2fc0013de0d03d0004d7e243140012e43700500049bb4414c0011fbbd0ab00046312c764001115f905f00042950c41c00102fa10230003f115c064000f5b1f0470003bc3d4284000e8483011000386bcc514000dbaf7017000355e1417c000cf1c109b00032440428c000c2d230ef0002f485c0bc000b749d1190002c6284204000ac2eb0f500029c45c56c000a1abb0410002719b414c0009721305900024925c0cc0008d6bb1bb000221d040ec0008392f0950001fa4bc15c0007a5ed0470001d782c4dc000719b90590001b4bd41ac000692c510f0001936640dc00060e570c5000174c44204000595cf05f000156bcc21400051c7d03b00013a14c3a40004af4b01700011e3ac26c000441c506b000103ea45b40003ddef0650000ec4f40ac000380ab0390000d545437c0003248f0b30000bed241e40002d2c304f0000aa66c184000284db077000097fac24c000239ef0a50000859b44740001f6ab06b00007567c07c0001b5e105f0000658dc0a400017b0f02b00005816c11c000146a103500004b3dc0a4000113dd06100003f5540740000e819019000034fac10c0000bff300b00002b9340e400009c9d0af000022f6409400007e0505500001ba4c134000060cd01d00001537c2040000496306f00000fc3403c0000357d01100000ba14134000025bd02f000007d2c01c000018d104d000004d3c07c00000f4700b000002d440440000080f00d0000016640a40000036d0250000007f408c000000f101900000014c0340000001100100000000c00400000001
private def counts : ℕ := 0x7bf64d03dfb2641d330240e9981106ad67a8356b3d0168f8f00b47c7805996aa82ccb55015b3fe00ad9fef03f6b2381fb59180f322ac0799155037e78401bf3c180dc15e606e0af3036d0d981b686c40d44b0a06a2583032a14801950a400c983ba064c1dc03259b98192cdc80c1561a060ab0d02f84f6017c27b00bc74d205e3a6902d6f26016b79280b336740599b3a02cac04816560240b1bed4058df6a02b80e8015c07400ad802e056c01602b5987815acc380ab3d640559eaf02a6039815301cc0a8ff200547f90029e4c2014f260c0a62aee0531576028ddef0146ef740a0650a0503284027e6f1013f378809ea0ac04f50560275d1c813ae8d009d426004ea12e0274a70813a538009d100a04e8805026a2408135120409a709204d384802695fb0134afd0098cd5c04c66ab0260e9e013074f0097772404bbb92025b96c012dcb60096244804b12220257caa012be550095a96e04ad4b50255239812a91c8095185404a8c290254000812a0000094e77c04a73bd024eb6181275b0c091fc16048fe0b0243d5e8121eaf409037720481bb802401fb81200fdc08fbfaa047dfd30235c58811ae2c408d2b3a046959c0233ef98119f7c808cccd6046666b0232d5401196a9c08c86e40464372022e09e811704ec08b3c700459e38022491081124878087415a043a0ad0218600810c3004085e9fc042f4fe02152cb810a9658084d8ec0426c760212b1b010958d00843adc0421d6d021090501084824083f71c041fb8c020eccf8107667c0834230041a118020b46b8105a35c082771c0413b8e0207100010387fc081976a040cbb40203eaf0101f574080b7700405bb80200c3e810061e407f7ed403fbf6801fb38080fd9bfc07e5f3003f2f9601f81be00fc0dec07ddb1c03eed8e01f662a80fb314c07d3fcc03e9fe601f2f0500f9782407c0b8003e05c001ee1fb00f70fcc07b5c2803dae1401ecc1f80f660f807a579a03d2bcd01e7a9e00f3d4f0079a97a03cd4bd01e5f9780f2fcbc078fbd803c7deb01e294c00f14a580787a2e03c3d1601e191900f0c8c4077f96c03bfcb601dee5d00ef72e8077a42003bd20f01dc8f280ee47940770e5203b872801da8ae00ed45700764cc003b266001d837b80ec1bd8075f8ac03afc5501d637800eb1bc0074cf8603a67c301d2e9000e97474074113a03a089d01cff0b00e7f858073d20e039e90501cea2480e751240735434039aa1a01cc51200e62890072e9ba03974dc01ca56980e52b4c07280d6039406b01c5c1100e2e0840715ba2038add101c2d3a00e169cc070a022038500f01c1dc480e0ee2006fe63a037f31d01bf46800dfa34006f0468037823201ba23700dd11b406e5fa60372fd301b92a280dc951006e2282037114001b741500dba0a806d03e203681f101b3bf280d9df9406cc6a6036635301b2c9000d9648006c4d3c036269d01aeaba00d755d006b9672035cb3701ae0a200d7051006b6eac035b75501ab34600d59a2c06ab92a0355c9401a863e00d431f0069f0da034f86c01a685000d342800697948034bca301a456a80d22b4c068b252034592901a27ae00d13d700683be40341df101a0a0580d0502c06800b8034005c019f12e00cf896c067b0d0033d867019d86a00cec3500673a180339d0c019c99180ce4c88066fecc0337f65019b5c980cdae4c066c3a003361d0019abf900cd5fc806660ec0333076019933680cc99b0065fec8032ff63019674e80cb3a700653b720329db801949e800ca4f3c064ecbc032765e019315a00c98acc0649e6c0324f340190f3180c8798c06416500320b2801900ac80c80564063ef20031f790018e88600c7442406367e0031b3ef018d50600c6a830062df980316fcc018a4ae00c52568062462c031231501887e300c43f18061e5a2030f2d1018661400c330a0060db740306dba0182d4d80c16a6806068c20303461018157280c0ab90060431e030218f0180bfb00c05fd80601c620300e31017f8ea00bfc75005faaf002fd577017e14a00bf0a5005f5f8a02fafc5017ce7100be738805f141602f8a0a017bba780bddd3c05ec8ea02f6474017a40500bd202405e7ce602f3e7301790f880bc87c405dd3f802ee9fa0174f6100ba7b0805d183602e8c1a017416980ba0b4c05cbb6002e5db0017175f80b8baf805c38da02e1c6d01704cd80b8266c05bdb7602dedba016f24f80b7927c05ba46002dd230016dfdd80b6fee805b47ea02da3f4016c43c80b621e405aec9e02d764f016b1e780b58f3805a6bf202d35f9016965800b4b2c005a473202d23990168d3180b4698c059fd3402cfe9a0165f9000b2fc7c0595a1e02cad0e0163b4400b1da20058db4e02c6da40162ddb80b16edc0586f2a02c3794016174480b0ba1c05838d402c1c6901609cc80b04e64057978402bcbc2015e15e80af0aec0574f9402ba7ca015cac280ae561405718c002b8c60015bd3100ade988056d0a202b6851015afa500ad7d280569aa602b4d52015a23600ad11b00561ddc02b0eed015830d80ac186c055fa5002afd280157a2c80abd160055a13a02ad09b0155aea00aad75005547e002aa3ef0154d7580aa6bac05523a602a91d3015400d80aa006c054ee5e02a772e015374180a9ba08054cb7602a65ba01529f600a94fb005495c802a4ae4015211400a9089c05471ea02a38f4015181600a8c0b00543dfa02a1efd0150b3a80a859d4053f822029fc11014ec3500a761a40539edc029cf6e014da8980a6d44c05324860299243014c4c480a62620052ef9e02977cf014b79e80a5bcf4052ccde029666f014aa9480a5549c05299180294c8c014a1ec00a50f600526498029324c014902f00a481780521e300290f18014832b00a41958051c792028e3c90146d8e80a36c74051a49a028d24b014607b80a303dc0517110028b88801457fe80a2bff00514e30028a7170144f4680a27a300511abe0288d5f014426a80a21354050f87c0287c3e01439e500a1cf28050c4e802862730142cee00a1676c050915402848aa0141bc480a0de240504cc802826640140ee480a077200502a78028153c014021800a010c004ff736027fb9a013e41e009f20ec04f6e30027b718013d746009eba2804f4c00027a600013ca80009e53fc04f19200278c8f013c207009e103804ef7380277b9c013b996809dccb004e916402748b2013a014009d00a004e6fd002737e60139794009cbca004e4cbe027265e0138ef4809c77a404e2b6402715b2013868e009c347004df916026fc8b0136513009b289804d838a026c1c50135cb0809ae58404d40aa026a0550134bf8009a5fbc04d0e74026873a0133f5a8099fad004cdc300266e1801332f8009997c004cbaf00265d7801319f70098cfb804c57540262ba901311c180988e0804c36920261b49013098f80984c7c04c03c402601e0012f8b10097c58404bd25c025e92d012f058809782c404ba046025d023012e3e900971f4804b4df0025a6f8012cf5a00967ad004b2d1c025968e012c71e009638e404b0c3c025861d012beda0095f6cc04aeaf20257577012b25f809592fc04ab96c0255cb5012aa5c809552e404a887c025443e0129df80094efc004a674602533a201295ac0094ad6004a466c0252336012893e009449f0049f3f0024f9f701274b60093a5b0049c296024e14a012644d0093226804980be024c05f0125c160092e0ac049507c024a83e0124bda00925ecc0490efe024877f0123fa30091fd18048ee7002477370122f4480917a200488bfe02445ff0121efe0090f7f00485ba60242dd301212ce809096740481ae40240d72011feb0008ff580047da86023ed43011ea87008f54380479a14023cd09011e284008f141c04779f6023bcfb011da72808ed39404759ae023acd7011d25d808e92ec047291e023948f011c636808e31ac04708f8023847b011be47808df230046e8e20237471011b62b808db15c046997a0234cbd011a25a808d12d404679d20233ce80118a82808c54140461a140230d080118294808c14a0045fa2a022fd1501176a1808bb50c045ca4a022e5250116e79808b73cc045aa3c022d51d0116292808b14940456b6e022b5b701152d9808a96c80452bb802295dc011376e8089bb74044ce2402267120112ba600895d300447f5e0223fae0111bed0088df64044603c022301d01114200088a10004440f6022207a011048d8088246c044023a022011d010fcbc0087e5dc043e31a021f18c010f4c98087a64c043c382021e1bf010ecf300876798043a444021d221010e5308087298404375ee021baf6010d99b0086ccd404356f8021ab7c010d1e200868f0c04337920219bc9010c62300863118042daf60216d7b010a74c00853a600428db202146d70109bb70084ddb80425f620212fb101094100084a08004240b002120570108c458084622804221a802110d401084938084249c042031202101890107cfa8083e7d4041e4a4020f25201075578083aabc041c640020e3200106dc180836e0c0418896020c44a0105e498082f24c04169a6020b4d2010569d8082b4ec0413bbc0209ddc0103fca0081fe50040f000020780001038448081c224040d27402069390102ce980816748040a4e60205273010256d80812b6c040863002043180101dc78080ee3804067d602033ea010160c8080b0640402aa8020155301006dd008036e80400c0e020060700fff2a807ff95003fed6801ff6b300ff7ac807fbd6403fc08401fe04200fe878007f43bc03f748e01fba4700fd958807ecac403f474201fa3a100fce06807e703403f291e01f948f00fc691807e348803f0b6e01f85b600fbf36007df9b003eee0801f770300fb7d3807dbe9c03ed02201f681000f99df007ccef403e58c801f2c6400f926b807c935c03e3b0801f1d8400f8af6807c57ac03e1d0a01f0e8500f8392807c1c9003dffae01effd700f7111007b888403da72401ed39200f6632007b319003d89aa01ec4d400f5ebd007af5e803d6c0201eb60100f574f007aba7803d4e8001ea74000f4504007a282003d057c01e82bd00f3dc98079ee4c03ce7fc01e73fc00f2b6f00795b7803c9f1401e4f8600f24100079208003c818c01e40c600f1cbc0078e5e003c55c801e2ae400f11d580788eac03c38da01e1c6d00f0a8c0078546003c0d2e01e069600effa18077fd0803beffe01df7ff00ef4ad8077a56c03bc45001de22800eed7480776ba403ba70c01dd38600ee25e807712ec03b7ad801dbd6c00edb178076d8bc03b5e0a01daf0500ed0610076830403b332201d999000ec90e0076487003b156801d8ab400ebe448075f22403aeac001d755f00eb7178075b8b803ace1601d670b00eac530075629803aa2e201d517100ea5028075280c03a85cc01d42e600e9de20074ef1003a690a01d348500e931c007498e003a3e7c01d1f3d00e8c078074603403a213c01d109e00e84b9007425c4039f61001cfb0700e76680073b340039cb6001ce5b000e6f3b807379dc039926801cc93400e56768072b3b00393d4001c9ea000e4bbb00725dd803920b801c905a00e44ae0072256c038e82c01c741500e36680071b340038cb6401c65b100e2f4c80717a64038af1e01c578f00e24c480712624038771001c3b8800e1a470070d2380385ad601c2d6900e131e007098f00383e5c01c1f2e00e0c0b8070605c038141a01c0a0c00e019480700ca0037f86801bfc3200df70f806fb87c037c08801be04300dec9d006f64e8037a49801bd24c00de5a6006f2d2c03788b001bc45800ddeae806ef5740376c9c01bb64d00dd7ac806ebd64037509c01ba84e00dcd4c806e6a64037274001b93a000dc2c3806e161c036fd2201b7e9100dbbbf806dddf8036e11e01b708e00db4d0806da684036c5a801b62d400dae01806d700c036aa7601b553b00da3a5006d1d28036809801b404c00d9cd7006ce6b8036659601b32cb00d95f7006cafb803649e201b24f100d8f19806c78c8036215401b10a900d84e0006c270003605c601b02e200d7e14806bf0a4035eac601af56100d7758806bbabc035cf5a01ae7ad00d7065806b832c035b3ae01ad9d500d697a806b4bd0035985401acc2900d62a1006b15080357c8e01abe4500d5bc2806ade1403561a401ab0d200d54f3006aa798035467e01aa33f00d4e3c806a71e00351e0201a8f0100d4425806a212403502d401a816a00d39d98069cec8034d9ec01a6cf600d331f006998f4034befe01a5f7f00d2c5b806962dc034968c01a4b4600d223a006911d00347b5801a3dac00d17ff8068bffc03437dc01a1bed00d074400683a200340fd201a07e700d009f006804f8033f556019faaa00cf9f48067cfa0033da40019ed2000cf33c006799e0033bf52019dfa800cec878067643c033a4c8019d26300ce5dc00672edc0338a4e019c52700cdf3a8066f9d4033622a019b11500cd1fd00668fe80333ab00199d5700ccb6980665b4c0331ffa0198ffc00cc4a58066252c03305c001982e000cbe350065f1a8032ddd40196eea00cb41c0065a0d8032b5ae0195ad500ca9f900654fc40328d4201946a100ca0130065009403265da01932ed00c92e90064974803223d201911e700c85ad80642d6803209f801904fb00c7f378063f9bc031efde018f7ef00c78a58063c52c031d59a018eacd00c7217806390b8031bb28018dd9400c6b8080635c00031a0ca018d06500c64da006326d00318662018c33100c5b250062d9240315fbc018afde00c54a58062a52c0312b0e018958700c478400623c1803110c4018886200c40f6006207b0030f6f20187b7800c3a6f0061d378030dc800186e4000c30b7806185b8030a8f8018547c00c23ad80611d6403081d601840eb00c16bd0060b5e8030416c01820b600c0d2d8060696403027dc01813eb00c06a9006035480300e20018071000c00518060028c02ff468017fa3200bf9e8005fcf3c02fdae0017ed7000bf38b805f9c5c02fc178017e0bc00bea16005f50b002f9ba2017cdd100be3ae005f1d7002f8198017c0cc00bdd25005ee92802f676e017b3b600bd6a6005eb53002f4db6017a6db00bc9c7005e4e3802f1a520178d2800bc04d805e026c02ee79001773c700bb6bc005db5e002ece38017671b00bb070805d838002eb52c0175a9500baa3a005d51cc02e9c3c0174e1e00ba3ec805d1f6002e82fc017417e00b9da2805ced1402e69ca01734e500b974f005cba7802e50f6017287b00b9116005c88ac02e37ec0171bf600b8acf005c567002e1ef80170f7b00b8482805c241402e05a601702d300b7e45805bf22c02dec76016f63a00b7810805bc08402dd396016e9cb00b71c6005b8e3002dba62016dd3100b6b7f805b5bf802da1b8016d0dc00b5f0b005af85002d6fb6016b7db00b58eb005ac75402d56e0016ab7000b529d005a94e802d3e0c0169f0600b4c64805a632402d256801692b200b4634005a31a002d0010016800700b39e70059cf3802cdb120166d8900b30918059848c02cb5dc0165aed00b2a7c005953e002c9dd40164eea00b24658059232c02c855801642ac00b1b2b8058d95c02c6008016300400b14fc8058a7e002c47dc01623ed00b0ee30058771402c235c01611ae00b05be00582df002c0afc016057e00affca0057fe4c02be6d8015f36c00af69c0057b4e002bce22015e71100af0710057838802bb58a015dac500aea59005752c802b9d7e015cebe00ae4678057233c02b855e015c2af00ade600056f2fc02b6d06015b68300ad84e8056c27402b555a015aaad00ad23e805691f402b3cd80159e6c00acc38805661c002b190a0158c8500ac35600561ab002b00e0015807000abd350055e9a802ae8be015745f00ab7338055b99c02ab8f60155c7b00aab4c00555a5802a88e8015447400a9f390054f9c802a711c015388e00a99380054c9c002a58940152c4a00a932a8054995402a40d0015206800a8d4380546a1802a295e01514ae00a8457005422b802a056601502b300a7e678053f33c029e202014f10000a758e0053ac6c029ca12014e50600a6f8600537c30029b2b0014d95800a69aa00534d4c0299ae8014cd7400a63d680531eb4029836a014c1b500a5de08052eefc0296b9c014b5ce00a550d0052a868029488c014a44500a4f35005279a402930e0014986f00a495000524a80029197a0148cbc00a437400521b9c0290240014812000a3db90051edc8028e002014700000a35238051a918028c8c0014646000a2f35805179a8028b0d0014586800a2669005133480288dfc01446fd00a20a20051050c02876ea0143b7500a1aaf0050d5780285f1c0142f8e00a14e50050a72802847dc01423ec00a0f0c0050786002830ae014185500a094a80504a500280e5c014072e009fdcc804fee64027ebe8013f5f4009f81a004fc0d0027d4ce013ea66009f24a804f9254027bd94013dec9009e99e804f4cf00279acc013cd65009e0f8804f07c402777fe013bbfe009db20804ed90402760ea013b075009d562804eab100274a00013a4ff009cfa3004e7d18027335001399a8009ca13004e50940271c960138e4b009c445004e2228027058c01382c6009bbad004ddd68026e39801371cc009b620004db100026c1b401360da009adaa004d6d50026ab8801355c3009a7f5004d3fa002689d601344eb0099f9e804cfcf402673aa01339d50099a1b804cd0dc0265cf20132e78009945a804ca2d4026464e01323270098ec6804c763402630260131812009892f804c497402619580130cac009837c804c1be402602d8013016c0097dd9004beec4025ebfc012f5fe0097819004bc0c4025d53e012ea9f0097288804b9444025bef2012df790096cfb004b67d8025a8d0012d4680096756004b3ab0025869c012c34c0095eda804af6d4025707c012b83e0095956804acab00254ef2012a77900950f6004a87b002538f60129c7b0094b7d004a5be80252326012919200945e2804a2f140250ce001286700094088004a0440024f7040127b82009381e8049c0f4024d57e0126abf0093297004994b8024bfbc0125fde0092d3c804969dc024a9da01254ec00927b580493dac02493cc01249e6009221b004910d80247da40123ed10091cae0048e57002467ea01233f400917470048ba380243c780121e3a0090c54804862a402426ce0121367009070200483810024112c0120896009019080480c84023fb4c011fda6008f6b50047b5a8023d020011e810008f16500478b28023bac8011dd63008ec0900476048023a55a011d2ad008e68f0047347802384e2011c271008de748046f3a40236f14011b78a008d90d0046c868023596e011acb3008d3b100469d880234410011a208008cba380465d1402323ae01191d5008c630804631840230e2c0118715008c0dc804606e4022ee2e0117717008b63f0045b1f8022ce58011672c008b0fe004587ec022b9360115c9b008ab9e00455cec022a3f801151fc008a64d004532680228eaa0114754008a0f6004507ac02279760113cbb0089ba98044dd4c022643e011321f00896698044b3440224f4801127a300891278044893c02239cc0111ce60088bd080445e8402224c001112600088672804433940220f5801107ac008814500440a28021faa0010fd500087c110043e088021e5ce010f2e700876e28043b714021d0ec010e876008719800438cc0021bbb2010ddd80086c5a004362d0021a684010d342008670a0043384c021912c010c89500861bb00430dd80217c4c010be260085c6e0042e3700216748010b3a300857328042b9940215274010a93a008520d004290680213df20109ef90084cdf004266f802128fe010947f00847a600423d3002114780108a3c008429b004214d8021005201080280083d7f0041ebf8020e11c010708e00835a98041ad4c020c1d001060e70082dd300416e98020ad3a010569d00828b6004145b002098e40104c6f00823ab00411d58020849001042480081e900040f4800207016010380b00819940040cc9c0205c3e0102e1f00814878040a43c02047e001023f00080f6b00407b58020338601019c30080a55004052a40201f140100f8a0080530004029800200a9001005480080019804000c801ff63c00ffb1d007faf4803fd7a401fe19c00ff0ce007f5e8803faf4401fcdb200fe6d8007f0de803f86f001fb98200fdcc1007ebdf003f5ef801fa54400fd2a2007e6ca003f365001f90ee00fc877007e1c2803f0e1001f7d2400fbe92007dcd3803ee69c01f691200fb489007d7c7003ebe3401f553600faa9b007d2d5003e96a401f415400fa0aa007cdd4803e6ea001f2d7000f96b8007c8ed003e476801f193e00f8c9f007c3d7003e1eb401f057c00f82be007bec3803df61c01ef0e400f7871007b9c0803dce0001edcf600f6e7b007b4bc803da5e001ec96200f64b0007afd5803d7eac01eb52800f5a94007aadb003d56d801ea14a00f50a5007a5e4803d2f2401e8dbc00f46de007a0fb803d07dc01e7a0200f3d010079985803ccc2c01e5c4400f2e220079493003ca49801e484600f24230078f99003c7cc801e348600f1a430078aab003c555401e20b800f105c00785b4803c2da401e0d3200f069800780fc003c07d401dfa0c00efd040077c03803be01c01de62400ef31100774cd803ba66801dc90c00ee4860076feb803b7f5c01db63600edb1b0076b25803b592c01da29e00ed14e0076635003b31a801d8f2200ec7900076146003b0a3001d7b3c00ebd9e0075c64803ae32401d680000eb40000757ab803abd5801d54d600eaa6b00752c7803a963c01d417600ea0b90074df2003a6f9001d2e4c00e97250074922803a490c01d1b0800e8d84007445e803a22f401d07c000e83e00073f8a8039fc5001cf4a000e7a500073aae0039d56401ce13800e709c00735e10039af0801cce1600e670b007311d003988e401cbaec00e5d760072c450039622801ca7da00e53ec00727a400393d2001c954200e4aa1007208c8039046401c78e600e3c730071be28038df1401c65b800e32dc00717028038b81401c496000e24b000710020038800c01c36a000e1b500070b37003859b801c236a00e11b500706808038340401c10c800e086400701c580380e2801bfde000dfef0006fd158037e8a001beac400df562006f8698037c34c01bd80000debff006f39900379cc801bc55600de2ab006eefa003777d001bb2a800dd953006ea4b8037525001b9fd000dcfe7006e5b280372d9001b8da600dc6d3006e1100037088001b7a7a00dbd3d006dc480036e24001b678a00db3c4006d7a08036bcfc01b554a00daaa4006d2f8803697c401b39a400d9cd2006cc1e003660f001b1e2400d8f12006c55180362a8801b0c5800d862c006c0bf003605f401af9dc00d7cee006bc218035e10801ae76400d73b2006b78a0035bc5001acbd200d65e9006b0b00035857c01ab96800d5cb4006ac0c0035606001aa6ee00d5376006a76580353b2801a947400d4a3a006a2d20035169001a827e00d413f0069e4f0034f27801a705200d382800699c90034ce4801a5dc000d2ee000695278034a93c01a4bb200d25d900690a70034853801a39e400d1cf10068c330034619801a27d600d13e900687ac00343d6001a15d600d0aeb0068334803419a401a03f600d01fb0067eb08033f584019f1bc00cf8dc0067a438033d218019dffa00ceffd00675ca8033ae50019cdfa00ce6fd006714b80338a5c019bc5e00cde2d0066cdc003366dc019aa7200cd53900668690033434801998a000ccc4f00663e200331f0c01986fa00cc37c0065f7b0032fbd8019752e00cba970065b078032d838019637800cb1bb00656908032b484019512c00ca89500651fb00328fd80193f6200c9faf0064d9500326ca8019252400c9292006470d00323864019135200c89a800642908032148001901b600c80da0063e2e8031f174018f01200c780800639d10031ce88018de7200c6f3900635730031ab98018cd1a00c668b006312500318928018bbda00c5ded0062cbc003165e0018aa2600c5513006285a003142d001898ce00c4c64006240480312020018878000c43c00061fa48030fd2401875c800c3ae40061b458030da2c01864aa00c325200614d20030a68c0184a7c00c253e00610818030840c018393200c1c990060c2280306114018282800c141400607ec00303f60018170200c0b81006038800301c40018058e00c02c7005ff38802ff9c0017eba400bf5d2005f8d4802fc6a4017da8e00bed46005f470802fa384017c0cc00be066005ee1b002f70d8017b00400bd802005e9de002f4ef00179ed600bcf6a005e592802f2c940178dde00bc6ee005e158002f0abc0177d1c00bbe8e005dd22802ee9140176c2a00bb615005d8e3002ec7180175b0400bad82005d4ac002ea5580174a1a00ba50c005d05b802e82dc01738e600b9c72005cc1e802e60f0017283600b941b005c7e4002e3f20017173000b8b97005c3c7802e1e3c017071400b8389005bfab802dfd5c016f63600b7b1b005bb7e802ddbf4016e55c00b72ae005b751002dba88016d4be00b6a5f005b320802d98fc016c3d400b61ea005aeed002d7768016b33000b5998005aab7802d55b8016a29200b5148005a67a002d33cc01691f200b48f9005a269002d1348016814800b40a40059e2c802cf16001670b800b385a0059a2d002cd16401660aa00b3055005961d002cb0e8016504000b282000591e8802c8f400163f6600b1fb30058dcc802c6e640162f0200b178100589b9002c4dc80161ee400b0f7200585ae802c2d740160e2800b0714005817d802c0be4015fd9800afecc0057d60802beb00015ed5e00af6ae0057950002bca7c015dd7600aeebb0057554002baaa0015cd4800ae6a30057160802b8b04015bd4e00adea70056d57802b6abc015ad6c00ad6b6005695f002b4af80159d6a00aceb40056544802b2a240158d0c00ac6860056137802b09bc0157d2e00abe960055d50802aea840156d0000ab6800055532002aa9900154cac00aa6560055128802a89440153c5400a9e2a0054d12802a68940152c7000a9638005492f002a49740151d2400a8e910054546802a2a340150d2a00a86930054131802a098c014fcec00a7e760053d558029eaac014ed8000a76c0005395f8029cafc014dd6800a6eb4005356a0029ab50014cdca00a66e4005317700298bb8014bdda00a5eed0052d8000296c00014adea00a56f5005299180294c8c0149e8a00a4f4400525aa80292d4c0148ee600a477200521ce00290e700147fa600a3fd30051df40028efa00146fd600a37eb0051a048028d02001460a200a304f00516310028b18801450de00a286f005125080289280014413a00a209d0050e638028731c01431a000a18d00050a74802853a4014225400a112a00506b280283594014130e00a098600502d10028168401403a000a01d0004ff038027f81c013f408009fa04004fb1c8027d8e4013e4f4009f27a004f7570027bab8013d5f4009eafa004f38900279c44013c682009e341004efa580277d2c013b6c6009db63004ebdf00275ef8013a7de009d3ef004e8258027412c0139920009cc8f004e457002722b80138986009c4c2004e07d002703e80137a50009bd28004dca18026e50c0136ad0009b567004d8d38026c69c0135b7a009adbd004d4fa0026a7c80134c56009a62b004d12c002689600133cd40099e6a004cd6080266b000132e480099724004c9a780264d3c0131f3a0098f9d004c5f480262fa40131058009882c004c23380261198013018400980c2004be7c8025f3e4012f2ac0097956004b8f58025c7a8012dc6a0096e35004b5458025aa2c012cdaa00966d5004b18880258c44012bebe0095f5f004ade600256f30012b0740095839004aa498025524c012a1a600950d1004a6848025342401292b8009495c004a2d8802516c401283ea00941f50049f340024f9a001275820093ac10049b7b0024dbd80126686009334300497d08024be8001257d60092bea004941d0024a0e8012493e009249f004907d002483e40123af00091d780048cf38024679c0122c880091643004895280244a940121df40090efa00485a180242d0c0120fa400907d20048218002410c001200e200900710047e740023f39c011f244008f9220047ad18023d68c011e414008f20a004773a0023b9d0011d5c0008eae0004739d80239cec011c752008e3a900470140023809c011b934008dc9a0046c99002364c8011ab5a008d5ac00469078023483c0119cc0008ce5f004657080232b840118e82008c74000461e200230f100118090008c0480045e618022f30c011725e008b92f0045ac98022d64c011645c008b22d004576a8022bb5401156dc008ab6c00453ec80229f64011487c008a43e0045064802283240113ad40089d690044cf5802267ac0112c7a008963d004495980224ac80111e840088f4200445f280222f940111094008884a00442648022132001102aa00881550043ef68021f7b4010f4e20087a710043b7c8021dbe4010e700008738000437e58021bf2c010d8a00086c4f004346e0021a370010cac8008656400430f300218798010bc7a0085e3d0042d5e80216af4010aee4008577200429fd80214fe4010a10a008508500424eb002127580108cd20084669004218200210c0c0107f1e0083f8f0041e168020f0b0010719200838c90041ab70020d5b801063e400831f200417498020ba4c01056500082b2800413da80209ed4010488800824440041076802083b40103ac20081d610040cfc802067e40102cea0081675004099580204cac0101fbc0080fde004063e802031f40101248008092300402db802016dc01004d00080268003ff84801ffc2400ff7b4007fbda003fc38001fe1b800fea4c007f526003f8e6001fc73000fdcea007ee75003f586001fac2c00fcf7a007e7bb003f237801f91bc00fc1f2007e0f9003ecf6801f67b400fad88007d6c4003e9a9001f4d4400f9ffc007cffe003e661801f330c00f9302007c981003e31a001f18d000f85ec007c2f5003dfd0801efe8000f7894007bc4a003dc7e801ee3e800f6b82007b5c1003d940801eca0000f5e36007af1a003d5ef801eaf7800f5106007a883003d293801e949c00f43c0007a1e0003cf51801e7a8c00f37220079b91003cc2d801e616c00f2a640079532003c908001e483c00f1d740078eba003c5ca001e2e5000f10a40078852003c28e001e147000f03ca00781e5003bf54801dfaa000ef6ee0077b76003bc15801de0ac00eea600077530003b90e001dc87000eddce0076ee7003b5e4801daf2400ed12e0076896003b2a1001d950800ec438007621c003af7c801d7be400eb7860075bc2003ac3f001d61f400eaa7a007553d003a905001d482800e9dac0074ed6003a5d7801d2ebc00e90e60074873003a2a8801d154400e7df00073ef80039de9001cef4400e715e00738af0039aca001cd65000e652c007329600397bf801cbdfc00e58d00072c6800394a9801ca54c00e4c6c00726360039182801c8c1000e3f860071fc30038e54001c72a000e32ee00719770038b33001c599800e268a0071345003880c801c406000e1a1a0070d0d00384e5801c272c00e0d8800706c200381ce801c0e7000e011000700880037eb6801bf5b000df4ac006fa560037bb0001bdd8000de870006f4380037886801bc43400ddbac006edd60037568801bab4400dcf50006e7a70037257801b92b800dc332006e1990036f4d001b7a6800db75c006dbae0036c57001b62b800dab3c006d59e0036957001b4ab800d9f2e006cf970036653801b329c00d9330006c998003634e801b1a7400d8752006c3a9003604d801b026c00d7ac8006bd630035d2e801ae97400d6ed2006b7690035a34001ad1a000d62a4006b1520035729801ab94800d56c0006ab600035424001aa11c00d4a84006a5420035121001a890800d3eb60069f5b0034e2b001a715800d326200699310034b2e001a596c00d271200693890034853801a429c00d1b440068da2003455e801a2af400d0f8c00687c60034266801a133000d039000681c70033f6d0019fb6800cf7aa0067bd50033c748019e3a000cebc000675e000339818019cc0800ce00c006700500336760019b3b000cd3cc00669e6003338e80199c7000cc85e006642f00330a58019852c00cbc780065e3c0032daf00196d7800cb0f200658790032ab7801955b800ca538006529c00327ca00193e5000c99920064cc900324ee0019277000c8e000064700003220c0019106000c826e00641360031f2a0018f95000c766a0063b350031c3a8018e1d000c6b5800635ac00319690018cb4800c5fd20062fe9003167d0018b3e400c54440062a22003139d80189cec00c4892006244900310b10018858400c3d2e0061e960030dd380186e9c00c31c000618e00030b0a0018584800c2642006132100308250018412800c1ac20060d61003054800182a4000c0f6c00607b500302680018134000c04120060209002ffa10017fd0400bf89a005fc4c002fc980017e4c000becae005f657002f9bf8017cdf800be1b0005f0d8002f70d8017b86c00bd672005eb38002f42f0017a17800bcaec005e576002f0058017802c00bba68005dd33002ed318017698800baf78005d7bb002ea820017541000ba494005d249002e7cc00173e5c00b99d6005cceb002e5080017283c00b8e74005c73a002e237801711bc00b830e005c186002df628016fb1400b77da005bbed002dc8d8016e46800b6cea005b675002d9c48016ce2400b617c005b0bc002d7020016b80c00b569a005ab4d002d4460016a23000b4b96005a5cb002d18500168c2800b40aa005a055002cec60016763000b35960059aca002cc030016601400b2ab20059559002c95180164a8c00b20000059000002c6aa8016355400b152e0058a97002c3fa00161fd000b0a480058524002c11e001608f000aff380057f9c002be7d8015f3ec00af47c0057a3e002bbc10015de0800ae9b800574dc002b91a0015c8d000adf000056f80002b6600015b30000ad3fc00569fe002b3a800159d4000ac9220056491002b0eb8015875800abe180055f0c002ae418015720c00ab39600559cb002abac00155d5c00aa95a00554ad002a8ff801547fc00a9ef60054f7b002a6620015330c00a944a0054a25002a3bd00151de800a89a800544d4002a1218015090c00a7f5a0053fad0029e938014f49c00a752c0053a960029bf28014df9000a6a7c005353e002995c0014cad800a6044005302100296bf8014b5f800a55e60052af300294348014a1a400a4bd200525e9002919c00148cdc00a4118005208b0028efe001477f000a36ca0051b650028c640014631c00a2c74005163a00289c500144e2400a21e800510f400287318014398c00a17c20050be1002849c001424e000a0d4600506a200281fd00140fe800a02c000501600027f6d8013fb6c009f8b0004fc580027cdb8013e6dc009ee3e004f71f0027a508013d280009e412004f20900277cc0013be60009da08004ed04002753d8013a9ec009cfda004e7ed00272ae00139564009c5ec004e2f60027034801381a0009bbb2004ddd80026da300136d18009b168004d8b30026b19001358c8009a732004d3990026884001344200099d0c004ce8600266020013300c0099344004c9a2002639280131c900098982004c4c100261218013090c0097f6a004bfb50025eac0012f55c00975ae004bad60025c328012e18c0096bea004b5f400259b78012cdbc00961ce004b0e700257398012b9cc00957da004abec00254bb0012a5d80094e06004a70200250f3001287980093ede0049f6f0024e720012739000934a20049a510024be800125f400092a900049547002496380124b18009208a004904500246ec8012376400916880048b440024473001223980090d200048690002421100121084009038400481c20023fa68011fd30008f9c60047ce30023d3b8011e9dc008f02e00478170023ad18011d68c008e680004734000238678011c338008dcd40046e6a00236010011b008008d3340046999002339080119c84008c96c00464b6002312f00118978008bff60045ffb0022ed38011769c008b69c0045b4e0022c76801163b4008ad18004568c0022a15801150ac008a3a800451d400227b400113da00089a300044d18002255100112a84008909e004484f00222ef8011177c00886da004436d002208a801104500087d880043ec30021e210010f10800873b400439da0021bd30010de980086aac0043556002197d0010cbe80086128004309300217200010b90000857f20042bf800214dd0010a6e80084e94004274a002127d001093e4008455200422a90021021801081080083be60041df30020dc080106e04008328400419410020b6a80105b50008291e004148e0020924801049240081fe00040ff000206e78010373c00816ee0040b7700204ad001025680080e400040720002026e001013700080520004028f00200218010010c007fbf6003fdfb001fdd5000feea8007f2c8003f964001fb78000fdbc0007e938003f49c001f93a000fc9d0007e06c003f035001f6f7800fb7bc007d7be003ebdf001f4cf800fa678007ceb0003e757001f293800f949c007c588003e2c4001f04e000f8270007bc9e003de4f001ee13000f7098007b3aa003d9d5001ebcb800f5e5c007aada003d56d001e98b800f4c5c007a1a6003d0d3001e74c800f3a6000798b6003cc5b001e512000f288c0078fa4003c7d2001e2d3800f169c00786c6003c362001e099800f04c80077e0a003bf05001de61800ef308007750a003ba85001dc31800ee18c0076c2c003b616001d9eb800ecf580076338003b19c001d7b5000ebda80075a6a003ad35001d579800eabcc0075196003a8cb001d34c000e9a6000748e8003a474001d11f000e88f80074034003a01a001cf10800e788000737ea0039bf5001ccf1800e67880072f8800397c4001cad0000e568000726d6003936a001c8b0000e45800071e760038f3b001c698800e34c400716340038b1a001c486800e24340070dc000386de001c258800e12c4007050a0038285001c033000e0198006fc6e0037e37001be1b800df0dc006f4580037a2c001bbff800ddffc006ebbe00375de001b9ec800dcf64006e37200371b9001b7c6000dbe30006dad40036d6a001b5b6800dadac006d28c0036946001b397800d9cbc006ca020036501001b174800d8ba4006c19a00360cd001af58000d7ac0006b9680035cb4001ad50800d6a84006b0dc003586e001ab25800d592c006a85a003542c001a911000d4888006a0220035010001a702800d381400697b20034bd9001a4ee800d276c0068f9000347c8001a2d8000d16bc006872e0034397001a0c3800d061c0067f0c0033f860019ec4800cf624006770c0033b860019cb9000ce5c80066ee800337740019ab1800cd58800666b0003335800198a6800cc5340065e6e0032f370019694800cb4a400656300032b18001948a000ca44c0064e3c003271d0019288000c943c0064616003230b001908c800c84640063e520031f280018e96800c74b400636380031b1b0018c83000c64180062e4a00317240018a89000c5444006263c003131e0018882000c44100061e280030f14001868b000c345800616040030b010018481000c24040060e0800307040018285000c14280060638003031c0018090800c0484005fe78002ff3c0017eba000bf5d0005f71c002fb8d0017cc0800be604005eeee002f7770017acb000bd658005e710002f38700178c6000bc630005df72002efb700176f1000bb788005d7b8002ebdc0017502000ba810005d030002e818001730e000b9870005c82a002e4150017116800b88b4005c04a002e0250016f1a800b78d4005b8a0002dc500016d29000b6948005b0e6002d8730016b4d800b5a6c005a966002d4b30016961000b4b08005a1b8002d0db0016771000b3b880059a36002cd1b0016594000b2ca00059288002c944001639e800b1cf00058a9c002c54e00161c1800b0e0c005835c002c1ae0015fdd000afee80057bf8002bdfc0015e10000af0800057460002ba300015c23800ae11c0056cee002b6760015a58800ad2c400565b8002b2da0015880000ac4000055e66002af3100156a7800ab53c0055702002ab8100154c2800aa6100054f7a002a7bd0015300800a98040054872002a438001513b800a89dc0054156002a0aa0014f70000a7b800053a5c0029d2e0014db4800a6d9c005333000299980014bdd000a5ee80052bcc00295e60014a0f800a507c00524ca00292650014857000a42b80051db80028edc001467e000a33e8005165a0028b2d00144b0000a25800050f2e002879700142e1000a170800507d400283e90014111000a088800500c600280630013f448009fa24004f99e0027ccf0013d7a8009ebd0004f25c002792e0013bb88009ddc4004eb7c00275bd0013a020009d00c004e4a4002725200138400009c200004dd6a0026eb500136718009b38c004d6220026b1100134ab0009a558004cf2e002679700132fb000997d4004c86c00264360013135800989ac004c14600260a20012f6a80097b54004ba400025d200012da700096d38004b336002599b0012bfd80095fec004aca000256500012a4900095248004a5b400252d90012892000944900049efc0024f7e00126e80009374000498020024c01001253b000929d8004914a00248a5001238200091c100048a9a002454d00121d380090e9c00483d200241e90012017000900b80047d120023e890011e718008f38800476660023b330011cbf8008e5fc0046f9e00237cf0011b1a8008d8d4004691a002348d00119730008cb980046262002313000117c30008be180045b820022dc1001160f0008b07800454e60022a7300114718008a3880044e7e002273f00112d7800896bc004482e00224170011137000889b8004417200220b90010f8300087c180043aa60021d520010ddb00086ed800434520021a290010c46800862300042de200216f10010aaa80085554004277c00213be00109058008482800420d20021069001077000083b800041a8a0020d4500105c600082e3000413f400209f900104338008219c0040db200206d9001029e800814f4004076000203b0001010e0008086c00400e20020070000ff6a8007fb54003fa98001fd4c000fddc0007eee0003f468001fa34000fc450007e228003ee28001f714000fac48007d624003e7f0001f3f7000f93a8007c9d4003e1a4001f0d2000f7ac0007bd60003db6e001edb7000f6168007b0b4003d530001ea98000f4890007a448003cf3a001e79d000f30d80079868003c926001e493000f18b00078c58003c302001e180000effc80077fe0003bcee001de77000ee8000077400003b6e2001db71000ecf280076794003b0ec001d876000eb7d80075bec003aade001d56f000e9ee80074f74003a4ce001d267000e86a000743500039e74001cf3a000e6d6800736b40039888001cc43000e55d80072ae40039272001c938000e3e080071f040038c78001c63b000e2608007130400386a0001c350000e0ec0007076000380d8001c06c000df760006fbb00037aee001bd76000de000006effc00374d8001ba6c000dc800006e4000036f24001b792000db0b0006d8580036904001b482000d98c0006cc580036338001b19b000d8138006c0980035d4a001aea5000d68b0006b4580035760001abaf000d5240006a92000351c8001a8e4000d3bd00069de40034c22001a611000d25100069284003465a001a32d000d0dd000686e80034076001a03b000cf6700067b340033af20019d79000ce0c8006706400335540019aaa000cc9f800664f80032fac00197d6000cb2e8006597400329f200194f9000c9d100064e8800324720019239000c862800643100031ec00018f60000c6f9800637cc00319440018ca2000c59b00062cd800313b400189da000c442800622100030e460018722000c2e00006170000308bc001845e000c18300060c18003037a00181bd000c02b8006015c002fe100017f08000bed30005f698002f88a0017c44000bd7a8005ebd4002f33c001799e000bc1f8005e0f8002edc600176e3000bad10005d688002e87e001743e000b9710005cb88002e3060017183000b8140005c0a0002dd8c0016ec6000b6b80005b5c0002d8160016c0b000b5598005aacc002d28a0016944000b3f800059fc0002cd4800166a3000b29e800594f4002c7c600163e2000b15480058aa4002c2b4001615a000b00d8005806c002bd9e0015ecf000aebd800575ec002b8520015c29000ad7180056b88002b34a00159a5000ac3080056184002ae3c001571e000aaef00055774002a94200154a0000a9ab00054d54002a4420015220000a86f000543780029f2a0014f95000a728000539400029a160014d0a000a5e300052f18002950e0014a87000a4a78005253c0029018001480c000a36900051b480028b280014594000a22d000511680028638001431b000a0f280050794002814800140a40009fb20004fd900027c2e0013e160009e6e8004f37400277460013ba30009d318004e988002725000139270009bfd8004dfe40026d8a00136c50009ac78004d63c002688a001344500099848004cc2000263ae00131d7000984d0004c2680025eca0012f6500097198004b8c800259f60012cfb00095d98004aec800254fa0012a7d000949f8004a4fc0025018001280c000937a80049bd40024b8c00125c500092490004924800246ae0012357000911f800488fc002421e001210f0008ff400047fa00023d9c0011ece0008ed30004769800238c20011c610008d9f80046cf8002342e0011a170008c7e800463f40022fae00117d70008b4f80045a7c0022b1200115890008a238004511c0022640001132000089000004480000221ce00110e700087e280043f140021d2c0010e9600086c40004362000218dc0010c6e000859f80042cf8002142a0010a140008480000424000020fc200107e0000835e80041af40020b7600105bb00082518004128c002071c001038e000814100040a08002029c001014e0008019000400c8001fe1a000ff0d0007ef50003f7a8001f9ae000fcd70007dd08003ee84001f528000fa940007cbe8003e5f4001f0e2000f8710007baf0003dd78001ec82000f6410007a8f8003d47c001e834000f41a00079838003cc1c001e3de000f1ef00078798003c3cc001dfba000efdc000776b0003bb58001db84000edc200076630003b318001d784000ebc100075558003aaac001d31e000e98f00074408003a204001cef8000e77c000733e000399f0001cb04000e582000723b000391d0001c6ce000e367000713100038988001c29e000e14f000702a80038154001beb8000df5c0006f298003794c001ba8a000dd450006e258003712c001b67e000db3f0006d1c000368e0001b276000d93b0006c1d800360ec001ae66000d7330006b1d800358ec001aa72000d5390006a1e000350f0001a65e000d32f00069118003488c001a242000d120000680b000340540019e18000cf0c000670b8003385c0019a54000cd2a000660b00033058001965a000cb2d000651d800328ec0019282000c9410006425800321280018ee0000c7700006332000319900018aee000c577000623b000311d80018704000c382000614a00030a500018350000c1a70006054000302a00017f6e000bfb70005f660002fb2c0017bb4000bdd90005e6e8002f37400177d4000bbea0005d860002ec300017446000ba230005c990002e4c80017082000b8400005bab8002dd5c0016cd0000b6680005abe0002d5f0001692a000b49500059d70002ceb8001657c000b2be00058ec0002c75c00161f2000b0f900058090002c0480015e62000af3100057238002b91c0015ab6000ad5b000563f8002b1fc001574a000aba5000555a0002aacc0015396000a9cb000547a8002a3d40015024000a812000539780029cbc0014c80000a63f00052a70002953800148da000a46d00051c480028e240014560000a2b000050ea8002875400141da000a0ec0005004800280240013e460009f220004f23000279180013ae40009d720004e4e80027274001377a0009bbd0004d7f00026bf8001344c0009a260004ca98002654c001311000098880004bda00025ed00012dca00096e40004b078002583c0012a6400095320004a38800251c400127300009398000495b80024adc00123e800091f4000488e0002447000120aa000905500047c500023e240011d7a0008ebd00046ec0002375c0011a020008d010004615000230a800116d20008b69000455700022ab800113bc00089dd00044858002242c001109c000884e00043c400021e200010d7a00086bc0004300000218000010a80000854000042438002121c001079800083cc000418100020c080010484000824000040c18002060c001016200080b10003ffd8001ffec000fe8a0007f450003f420001fa10000fb880007dc30003e818001f408000f8640007c320003db70001edb8000f55a0007aad0003cfc0001e7e0000f28600079430003c460001e230000efae00077d70003b8a0001dc50000ecd200076690003ad60001d6b0000e9fa00074fd0003a218001d10c000e6f20007379000395b0001cad8000e3ec00071f600038a30001c518000e128000709400037f48001bfa4000de5a0006f2d00037380001b9bc000db600006db0000367e0001b3f0000d8960006c4b00035d60001aeb0000d5f60006afb00035248001a91c000d3260006993000347a0001a3cc000d074000683700033c380019e1c000cdd000066e80003318800198c4000cb120006588000326d8001936c000c864000643200031c880018e44000c5c200062e1000311b800188dc000c30e00061870003074000183a0000c08e00060470002fc980017e4c000bdf20005ef90002f2b00017958000bb640005db20002e8480017424000b8d60005c6b0002de900016f48000b66c0005b360002d4e00016a70000b3fe00059ff0002cae00016570000b15c00058ae0002c0400016020000aed4000576a0002b6380015b1c000ac36000561b0002abe800155f4000a9d600054eb0002a2280015114000a75000053a7000298700014c34000a506000528300028ee00014770000a2920005148000285100014288000a01a000500c00027c280013e140009dd00004ee8000272d8001396c0009b9e0004dcf000269b800134dc000992c0004c9600025fa80012fd400096c60004b62000256380012b1800094760004a3a00024d5000126a40009230000491800024458001222c0009018000480b00023c080011e000008dde00046ef000232e000119700008bbc00045de000229e800114f0000895800044ac000221200011090000873a000439d000218880010c4000084f8000427c00020f8800107c400082b6000415b000206c00010360000809a000404d0001fe60000ff300007ea60003f530001f608000fb040007c820003e410001ee58000f72c0007a760003d3a0001e620000f310000788a0003c450001de10000ef0800076840003b420001d5c8000eae400074660003a330001cd70000e6b8000727000039380001c5f8000e2fc000707e000383f0001bdd0000dee80006e8200037410001b668000db340006c9c000364d0001aef0000d7780006ad4000356a0001a738000d39c00068ee00034770001a050000d0280006716000338b000198b8000cc5c000654c00032a600019198000c8cc000637800031bc000189e0000c4f0000618800030c400018250000c1280005fa80002fd400017ac0000bd600005dd60002eeb000173d8000b9ec0005c220002e1000016ce8000b6740005a4c0002d2600016570000b2b400058880002c4100015e88000af4400056d80002b6c00015808000ac04000551e0002a8f00015150000a8a8000536c00029b600014a60000a53000051d800028ec000143f0000a1f8000502a000281400013d100009e880004e820002741000136900009b480004ce8000267300013060000982c0004b6200025b100012a78000953c00049c800024e4000124180009208000483a000241d00011d880008ec000046a60002352000117900008bc400045280002294000111b000088d400043ae00021d700010bd000085e80004238000211c000105c000082e000040b200020580001000000080000003f560001fab0000fa300007d180003ddc0001eee0000f4680007a340003c760001e3a0000eeb8000775c0003afc0001d7e0000e908000748400039900001cc80000e38800071c400038400001c200000de600006f2c00036d40001b6a0000d9380006c9c00035b60001adb0000d4000006a00000345e0001a2e0000cee00006770000331e000198f0000ca10000650800031e400018f20000c4e800062740003098000184c0000bfd80005fec0002f5c00017ad0000bad80005d680002e1c000170e0000b6080005b040002cd400016690000b0a000058500002ba000015d00000ac18000560c0002a6800015340000a74800053a4000293c000149e0000a2880005144000281a000140c00009e500004f2800026f40001378000099c80004ce400025e000012f0000095400004aa000024aa0001254000090a8000485400023a600011d300008c800004640000229a000114d000088680004430000219000010c80000846000042300002094000104a0000804000040200001f8a0000fc400007c780003e3c0001e960000f4b000078880003c440001daa0000ed4000074c00003a600001cb80000e5c0000710800038840001bca0000de500006d6800036b00001ad60000d6b0000698000034c000019ee0000cf7000065f800032fc00018fe0000c7f00006218000310c00018200000c1000005ec00002f6000017400000ba000005b700002db400016680000b33000058000002c0000015aa0000ad5000055300002a9800014ea0000a75000051f000028f800014140000a0900004eb8000275c000135600009ab00004b9800025cc0001294000094a000048c8000246400011c800008e4000045b800022dc000111e000088f000043080002184000106800008330000403000020140000fa400007d200003d000001e800000f02000078000003a900001d480000e520000728000038280001c140000db600006db000035d00001ae80000d16000068b000032f8000197c0000c6c00006350000306000018300000bc400005e200002dd000016e80000b2c000059600002b7000015b80000a96000054b0000290800014840000a020000500000026e00001370000097200004b9000024a0000125000008e60000473000022a000011480000864000043200002070000103800007e600003f300001eb80000f5c000078200003c100001cf80000e7c00006fe000037f00001b080000d84000068e0000347000019600000cac00006220000311000017a00000bd000005ba00002dd000016200000b10000054e00002a6000014580000a2c00004f00000278000012f8000097c0000494000024a000011a000008cc0000430000021700001000000080000003c400001e200000e800000740000037600001bb00000d38000069c0000324000019200000c00000060000002e6000017200000b20000059000002a8000015300000a000000500000025c000012e000008e800004700000216000010b000007d000003e800001d600000eb000006e80000370000019c00000cd000006080000300000016600000b20000054000002a00000138000009b00000458000022c00001000000080000003b000001d800000d20000069000002f0000017800000aa0000054000002400000120000007e000003f000001b800000dc000005a000002d00000138000009c000003e000001f000000c80000060000002600000130000007000000380000012000000800000010000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def arg (i : ℕ) :=
  let w := (windows >>> (46*(i/2))) % 70368744177664
  let x := w % 17179869184 + i%2 * (w / 17179869184)
  (x+1-21000+94)/162
private def val (i : ℕ) := (counts >>> (29*i)) % 536870912
private def edge (j : ℕ) := j*400000
private def boundary := unpack 0xf834f003dcc0000f62a3b03d497140f4218c03cc76540f2197303c44f840f00efd03bc29700ee052e03b401280ebfb6603abdf740e9f3dc03a3bbcc0e7ea3d039b97300e5e129039370080e3d748038b4cdc0e1ceb80383298c0dfc626037b04f00ddbd0c0372e4f00dbb42b036abd8c0d9aac20362984c0d7a1a3035a757c0d5998b0352540c0d390a5034a31080d1882303420f9c0cf7fe60339ee840cd76ed0331ccac0cb6faa0329abc40c9667803218a640c75e21031966880c55644031148bc0c34dff03092a040c146ee03010a480bf3e7702f8eadc0bd367902f0cce80bb2f0e02e8ac600b9270a02e08ebc0b7201302d873580b518ee02d054540b3105302c8352c0b1096f02c016c80af024a02b7fad40acfb2202afdaec0aaf38302a7c39c0a8ee7a029fab080a6e733029790cc0a4e11b028f77a80a2d9e50287598c0a0d49a027f448409ecdbb0277287009cc6bc026f0f7c09ac1c10266fa7c098bb8b025ee3ac096b6370256cf50094b0c3024eb634092aa3802469c24090a501023e89c408e9ebd0236739c08c99e6022e590008a9477022648400888fde021e37400868ac502161c700848562020e0e78082819a0205fcb40807ccf01fdeb8007e78b301f5d9b407c742d01edc62807a6f8f01e5b6980786c2d01dda9c4076681e01d5976c074643e01cd8974072609701c57ad80705d3801bd701806e5af101b5640c06c576a01ad572c06a54e701a54e380685205019d43a80664fa401953bec0644dec018d34280624bb501852e040604a8c017d26b805e48f00175225c05c4801016d1e6405a477501651abc05845a7015d16480564558015513780544470014d0f500524428014512c8050442c013d11fc04e441a0135109404c4401012d156c04a467a0125180c048471a011d1da0046489101151f5c044487f010d26f40424bac010533140404e6a00fd3dd403e50a600f5478403c52e300ed53d803a56b900e56090038598300dd6f380365dae00d580d4034630600cd9734032685e00c5aa240306e1100bdc46002e740500b5dd5802c7b1400adfc5002a827a00a617b40288a59009e3a740269349009660f80249ce4008e86b0022a6a60086b1c4020b1e5007edc5801ebd2700770e5001cc994006f3f2801ad6fd00677964018e5e9005fb330016f4d60057f61c015067a00503ffc013199c00488cd00112e370040e2b800f445e00393fbc00d5c650031a4dc00b76f3002a13fc00994d8002298c4007b758001b2c1c005de510013c2100040010000c30e800214bd000453ec0000000 30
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

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.windows,
      Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.table67]
  intro i hi e he
  have f : LaneSieve.pos 248 = 5588 := by decide +kernel
  have h := LaneSieve.compiled.2 (2*i+e) (by omega)
  simp only [LaneSieve.arg, show (2*i+e)/2=i by omega,show (2*i+e)%2=e by omega] at h
  exact h
