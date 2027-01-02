import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1

/-!
A direct segmented sieve on the progression 21000 + 162*i + 121.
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

private abbrev pred (i : ℕ) := rough (21000+162*i+121)
private def count := Nat.count pred

private lemma append (a n : ℕ) :
    count (a+n) = count a + Nat.count (fun i => pred (a+i)) n := by
  unfold count
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ pred (a+n), ih,
      Nat.count_succ (fun i => pred (a+i)) n, Nat.add_assoc]

private def window (a n : ℕ) := pop (primeBits ds a 400000 21121) n

private lemma shift {a n : ℕ} (h : n ≤ 400000) :
    count (a+n) = count a + window a n := by
  rw [append,window]
  congr 1
  symm
  apply pop_spec (S:=400000) (by decide) h
  intro i hi
  have e := bits_spec (a:=a) (r:=21121) correct_ds (by decide) (by decide) hi
  rw [show 162*(a+i)+21121=21000+162*(a+i)+121 by omega] at e
  exact e

private def windows : ℕ := 0x713ef3378e0520f86706f25305ceb5b26244f6bca223c7395adea1dbd4c06a28198d36b77bf24ada57cddb9c06af1ab6d8b9555d1ddaf63d81157f6b73e967584da06e10a53916368d3a1ca1d8bb4e12952d62df677745157bf7d6e90355d6c1128471d72915ec522759678c67433d60bfe9c517957ef808d4ddd5deec41f05155ae788344a555bb8cd777f55622384d7655160d35f29153823559c4e54d0e64291a15294a1aecdd54799688f4395098982fcf153c72b8e91314ebb72b947f53908147192d4db140c7de9d3664a4c32754d8d2075c8ed36038d372f54c489b02caa530f310e93ef4c30e39f590d2dca02e51fd4b2b6922c9bd2b3387752af4a862541d48d28a00e573514a10288c4f2d27b334791eb49bde4fe52c526994799091499a93e4cb3d263b728332b48f718274f7d2097af391f547a67099cb9d1d28900d3b94733021245f51c41747f21d45f2c338516d1742bd1123345b9ea4dc2f5168cba0918f4597b11bc15d1603e53d25945041951cf3d1388fea75cb43df25fec59d0bd2bbf723942642c3448850937891953f42009ec3c8a50725ecf34a141b379464ed505f0c0e91f5417149c8d605056d6157119413a65aa4c05040ede971df40cd0e8d42ad02852f2b52d404a2eea50dd00d1ab252733fe873a04f24ff1f4e3f54b3f86e33ad8b4fcc1ae5d3273eda730a4854fa92eb1b1f13e79b5d3c96cf9918bfb5013e444e3b42ccf8652adf36b3dd92bbfc54cf60ef4eb5953d43fc5f41bcf4bc0c7f2b33d19c231c8b4f2c165f30593c7bb128c55cf17080c129f3c47253dc2c4f01f36032753bddbab7e19cef22fb3530d3bbe2ecf45b4ee281fd92bb3b6aaa4acbbced80ee3b0773b21cd50c6e4ec5d42b31133ae36cbcca9ceae78e076473a9af0084734ea42589704f3a5ce85ec674e800a33b72f39f5b75544e4e68f9fd90e93999b269607ce614c2670c53970dbbbcd34e51f7b7d207392902eacf24e451d34517538eb9a97c63ce385c169213385ce4c3c8b4e14b12c137338021d014fa4dfdfef7f30737e3e4dc4034de757ccd0d7379364c6ce2cdcbcd1b132336f3371445ccdb7c79872bb36d5195acc7cdb05a77918536998c4949ecd8d7cec71c1362c1c5d4becd8613bf52bb360e76154f8cd774091f07d358df3b7d1acd61085f11a5357a439b43f4d5c20afb3e93521e5efd3a4d4609ae514334ca0528c4acd2d9f487059348f7b70477cd1eff367549344b54b7c82cd06b17db06b34112515c6eccf82cabd27933d70d2ec69ccf0f29dd2f333a6c38d553cce74097b17933764a97c29ccd8c035f12133595268d294cd1835fb0ef3332dd69515ccca50fcb097331f9c634b64cbe4ddc31db32efab8ed604cb2635770733299bf24519cc9a806b322d326065714f3cc90edd0f25d3230945e57b4c875f82b2ed31ee1d1fcc3cc76cbc1332331d1c988cabcc721272d28131a28422cd4cc618ac7f1db317cb0784584c51064312e1311e5de44b7cc3e3047925930e61053c704c327abb336530a4622740bcc11d643d3b93034a863483cc03db07d26730061fdec74cbff3bb0d2572ff3a6c7468cbfa96df702b2fce6e11ce1cbecb03490fb2fa04f85c41cbe371b2d0832f7b5f364af4bda3a9211172f5695574714bd1065971ab2f285599428cbc7c894528d2f0386ebd1fcbb31d49f1532e8349f9c74cb9c3f9631392e67ee8244b4b90dc72523b2e15dca5c4bcb80f17731d52df18e92441cb759687f1a32dcd564f41a4b6ece1f918b2da92e8f48acb63836871512d731c7ec634b58495a12dd2d4f13f6c094b48969272c32d196040c764b441a4c70b92d07653ac80cb3b1cdbf42d2cadb9fecc14b26f8e8f1eb2c6680fb5384b1769e952b72c4bfb7750dcb0a21df94c72c1faddec7dcb037984506f2c05146c4a4caefa6f2749d2bb5b1f142acae6d8ff11792b89b18a4bacae02e0631852b6f33dcc3b4ad75f1491a92b54b0d84f34ad0c6a0b1532b3a72f2c27cac17f4870bd2afd4032c3a4abd1d5452392aebb427ccd4ab235e1d0b32aaead5e445caa74cc6f3932a946360c35caa2ea90d0b32a7a39ee47a4a9c659fd1cf2a690edd48eca981784f1192a4efe974344a91930231752a3d9fe8c45ca8d36cc91bd2a2c3114c174a86c6ea12e52a1292f1470ca7e299293dd29d6133c466ca73543ef10729b38243409ca6450efd2bd2988c1eacbdca5dde1f536f296eed27c40ca599944324b29555ebec6eca5337343211294441194794a4cc74f33352921e2de4524a443cfdd0ef29083f115154a3990a5303328ddb7c349bca354a79112b28c43026cfa4a2eedc8932f28b34423ca2ca2aac5ff1ef28a22cfc444ca2448ae91792888c2114ae4a200ef750852877c77fccd4a19b78971d3285e724ac9d4a1367fb51d9283cdab44754a0b0200f2b3282392e1c1aca06cadfd1b5280a43d54854a00769a543527cf5ebdc3549efae80928f27b648e4c88c9eb7accb191279d4173d2d49e53e5211ad278caf76c3449e117e2d271277c06e8c1449d48fe672352749efac53149d06b70f10927393b95459c9cc3e2872072728a1b5c7a49c81201d24f2717e7cecc449c1de78925526d5b81b47049b35d30917f26c5325847c49ab1ff7350526a45221c4cc9a4f50af1f3268b8f59437499ec34b902f2672f1e0c72c99aa994d1132641a39cc37c98e58ab961b2631313847c498a4393313f2620f41bdbdc984242a52ab26004544c2f497e0cf4331525f0049d488c977ec68b13125d786f44aac96dbc8450ed25aeec6c482c969b6bbb42b259ec49348fc965a43b5221258e5a1449c49618a67f26f2575e5e0458c95b76e5b1f32565c5fe4a3c9556a05715f254d7276d0549515765f0eb253d56f654bc94d502170712524fc8454049433c5a369b24fca63cc4a493d27b5b0d524dc52cec53c935124df0cf24cc6138419492f2015d09524ac5eaa45ec9271863b2f324945dbf4d1c9231953b179247438634c84917085f11112454279944f49110e49504d243c3996450490915e291552414812c413c90122ea342323ecbb3147048f934bdb3e323dcefb5473c8f54020d0fb23cd202f41ac8f14c30f10d23bd31e5c5f48eb5649732323a5738e46fc8e7686872b52395c2ae43748e374a1f1a12385fa42c1dc8d9accc71cf235ecec9c7948d5bd70121d232fb3a350648c9f3ecf14923200408c97c8c60ab9f0af23088b53456c8c02826b24d22f8abc742fc8bc3de6709522e16960c7248b46ebf508722c2138ac4548ac972fb231228b98cfc2548a0f3a5b0772274553f444c897484fd26b22554887c92c893680cf0a12245d365493c88f8b38304122271b79c3ec887dcbad12d2217c46648e488400a49051220842154bdc88021c7529321f8c94648cc87c4564145f21e95df5c7f4876864c748b21d26f98c844872b2e2122321c330b0c88486eda81111d21ac192fc0948635afcf05d216f072067dc859dbea70d1215838bec4c485429e65059214921ebc36c8505e45529b2139d504417c84c8b93108b212ab168c09c848c1ec50d9211b6c6bc56c844fba310f9210c73abc51c8413dc1740b20fd73234bfc839a9d931d120df1b31ce24835e41c90ef20d00eaad6ec830396a71df20a30916c38c826df7cb03b2093f36cccf48231ed5d18b207d56dfc46481d770dd099206e647ac884819bb8a30a1205f7e22cb14815fcfcf0dd20506655d84c80e7d5f90c520328949488480ac280328d202388ef474c80700a211112014a15142b48016d3f138f1ff6d4c5c2547f8241331b71fd9155dc4bc7f28e9272811fc2dae4c3147eed654d3391fb4075558447eb2a1250cb1fa55c8846c47e7811510fb1f969aabd16c7e3cc8692291f5b84ef46a47d51001142b1f4cdb33c41c7d1634674f91f3e27524d9c7cdb36eb31f1f2f7ec5c4f47ca09b9d1251f0afb9648a47bf1ce1723f1ef5362c4c2c7bb782070e71ee688d8483c7b7cba731571ed7e9cac7547b427c4f2071eb39524c5247ab15faf11d1ea519e64b4c7a771fd713f1e80a953d6a479e556212631e7215b4432c79ab96c917b1e63abe844b4795504dd7371e4e11234ed4791b374b2271e3f80404f2c78c51ddf15d1e29fd4c441c788b1efd1371e1438abc6fc78348e1105d1e05e6f9c33477faca734311df02b35c50477a3f67921b1de1e2c04d34776b02d71bf1dcc889f45547715538d0ef1dbe193cca5c76db74b51f91da8b02bc4dc768629173df1d9a632fc72c764d34a50951d8534da43ac75f8592b5571d76e590499475bef33128d1d68afc8425c75867ec31291d535fa8553c753134291d31d454e99c06c74f8a68f6fd1d371bbfd8d474a39ae111f1d1aae5d41e4744eac830ad1d0ca6a3c2bc73ddcce30e71cdb57fcc38c7335228b1911cc63085c9dc72fd172918b1cb8563346ec728d9a272f31c9c5eefcc0c72558c430cf1c8e5200445c721d53c905d1c79603bc62c71ae112b0851c64945fd764717674e32bd1c568a7ac6a4713e3b311551c4899eec86c70eb24dd2351c33bd3ace4470b35c6f0d71c1ed848c20c704405c51b51c0a1512ccec700cdcdb3051bfc40f5451c6fd57cc31b71bee77ecc65c6f9dfe4d2a91be095ef486c6f668cff0d11bcbf2e4c69c6f13fced0811bb7320a47146ec15f471fd1ba969c9c7146e8a34e51df1b9ba69d43246e5348ed1111b8e113ac3146e1ca3a31a91b797a6ec1fc6dca68c12851b6bd79546846d9402ff4f71b5e1ab9c0ec6d5ce64132d1b50737848cc6d0b68bd0bb1b3c136045fc6cd52be506d1b2e900f4d446c9ed25f2b11b20f5abc8c46c6855550951b1331eccd546c3158032ed1b05801d477c6bfab43d0431af7db08c7146bc443db23f1aea5cdfc4346b8e76ff0dd1adcc4f4ca346b5838e72611acf5a4645ec6b077c312531abb3938c3ec6ad150772d71aa6c4ff43546a8071e33551a99783544b46a4abb431791a8c0a594c2c69fad0c324f1a77fbcdc5dc69c4ec5b0e11a63dc0f45b4693ea5d11851a42468cd4e468ee93951611a34f1acc78c68b9337b1491a27a195444c6883b9e902d1a1a4c02c39c684e818f6a11a0d0d6c49a4681990192e319ffcb13482467e4504702f19f26604426c6794a86b05719d7e94f414c67453a5317119cab0e7cc7c670ff0c711919bd62e8c6bc66db9fb50cd19b055b8c1c4668c76e3803199c8994ce7c663d109b17f1988a0dfc89465edfca13351974e6bc431c659f3879421195aad135064651b609520b194069ad43dc64e7d20d1671933646a42ec64b3c6290e519265f7a5104647f5c4b43d19195599448c644b44a914f190c4f6143bc6416e21f0f518ff2c8842ec63e2888710318eb9fc043b46395185950718debe8641dc632d80e713318c4eac95acc62f9e09306f18b7ee414d8462c53f8b11f18aae748c0dc62921c2d18b1897a181447c622ae1d11dd187dcb39c65c61dd744514918641cf9c54c615d74f129f18511d89da24612ac81916d18445ffdc31460f846f70b31837a327c52460c4d411527182ad015c7246091e989125181e191744f4605f22d1075180b06e243646012d4b106b17fe3ce746ec5fdf8f3311717f1837646d45faca97312717e4d323c0ac5f79e5df26517cb7ed0c7c45f147edf07117b87c28cda45eaf699b06b17a58202c59c5e7cc30b48f1798e472cb845e4a4795261178c5a7442fc5e1834571ad177fba6ac28c5de5bc9507d17731648c3345db3168f08d1766816bc7845d80ff15123175a031044d45d4f15213b3174d770bcaac5d1cfd7b1d51740eaac41145ceaa8d122b173465e6cb4c5cb864151011727df05c0d45c8682ed13f171b7482c1dc5c54eaab293170f07fbc4445c2353613bf16f621de44945bbfa8d13b716e9bed1442c5b8daf4d09516dd4870c6dc5b5c1c7905d16d0c0a64e8c5b2a4fe107d16c461eb45dc5ae05ec10f116abe6bcc0dc5a96b5f70c9169954b4cb3c5a4cc82f1af168d1e3e42745a1c097f6fb1680e035426c59eb1bb5115166e7e6bc1a459a16b1314f16623c6bc47c5970ab0731b16561132c2245927405b2751643a39ac95458f64fad221163787ffc97458ad33c711d162535924bfc587bff5d37d1618eaa0c8c4584b9f2d1d9160cd01f465c581ae1071471600ba86443457eac26523b15f4ac2349bc57ba10c10a715e881c643e45789dc610d115dc5d08441c57590e0d26d15d03b18444c5710e7a31e315be4c77c1e456e0a56d33915b23542461456b04c453e515a62166474c56506f6f1eb158e308f427c55f13eab1d315765909552455c181c527b156a472a4304559121db063155e502a41cc556176bf3a11552695a48bc55324edd0f51540a105c3cc54eaa7cb0a11534c483440454a387b51131522f712cc145474092334d15170b75c5ac5444539312f150b1f1844a45414bccf08714ff57c144f453e5ee3f2e114f394cf41d453b6a07105114e1dd8642ec536fce971e514d6079e435c5340591107714ca2e7e43d4531164e919714be862942ac52e2bc8d21114b2ddb042d4529d045358114a16813460c526dc43112b1495955bc72c523efba10d114840b05458c51f8e4bd23b147850a2437451c9e96b0fb146ca84441cc519b40e905d146110654a94516cc5990a1145550864814513e2fd334d1449bdcf41c450f863af13114329148c6d450b3510d2e7142706f248ec50851e7725d141b76cc4a7c5056d9db105140a3fd847f4501205e707d13f9269f41744fcd3b0f0ef13ed8d2ac31c4f9f468d12713e210bfc5744f7145e32c313d696b94b844f43755310d13cb3266c6844f15b10908313bfb7c4c3c44ee81c5d08513aeb089c5fc4ea44e1d24113a34f56c1044e6012b90ad1392534eca9c4e32c3033391386f7b1c3b44dee4c5d2031375db8a422c4dc12615077136ab2b84d1c4d93e1f3067135f57dac3bc4d6694bb0591353f3e3c6644d39259b1dd1348a86243e44d0c3b210ad133d61374b844cded0f52d513320d40c4ac4cb17f651851326ac03c6f44c8422451d1131b70af4ca44c5733370fb1310432d52f44c2a9a51255130505854e744be73b5708b12f4394e497c4bbac0fb13712e93435c2dc4b783b7d15112d87e1640a44b4b9bdd1b312cd6497465c4b1f816316712c2417bc3544af2f48f10f12b7302b475c4ac698c30b912a67b2f4c144a83ef2b115129b728f4f6c4a57d4b748112907f25c8a44a2bdd332d51285558dc3ec49ff32970dd127a3b5ad53449d353bb24f126f4a4f4d8449a6fbd312b12644bf256b4494f5d7b041124e673ac25449238c831f112435f3943d448f785dd1f312385e56c3b448cb8c330c512227387c73c487415ff05f121775a756644847df650b5120c8c9b4714481c6b7322f1201a312c40447dbd29f0e911f17ea0471c47b094cf33b11e6adc3601c4785125b1c311dbdbe049844759de8d3fb11cbae624894471929b315311c0e2124e8446ee080119311b60e3ec67446ad5b8517911a08b5bc874466cd91b1031195d957c3244641e24b065118b1043c3bc4616cbb10df11805da6c7e445ebd58b15b11759514408c45c0f01104d116ae81244ec4595faaf4d9116025c2c2ac456bc5c913b1155a747ca3c454136d5139114b095dc1ac45171b3b2ab11406af6405c44ec40471531135cdf2c38c44c23013129112b3bf144944497b0cb0411120af7ac644446d703f01111160e0a4e6c4443437f163110b824146444418ad751171100e12e424c43ee3c5906710f653ac442c43c42da106510ebbf5ac9c4439a0de909710e15790416443704b8f0f510d6e1a3485c434676e909310cc62274764431c7d991df10c1d758cabc42f2887f3bb10b776b4c56442c975fd39310ad2e06c284428b26592db109d79974f34424c338b0ff108dcb2140fc4222c24f0ad10839be3cefc41f9b09d07d10793e8747d441d0168d0a7106ee267c8fc41a7032b29f1064a6ff45c4417e1b5304d105a55e541c441548e9d0e7105001da48e4412b68ef0d71045b72bc62441023a17051103b6b86c08c40d8e39759d103134bbc46440b077a71bd10270be541944087581d13b101cbd6bc5bc405e55f56bd101273b8494c4035ae651ff10085c9cc2dc400cb19f0290ffe085341dc3fe3dbe11510ff3df49c6b43fbaf0df22d0fe99cf3d1843f9229f12ed0fdf774e552c3f69bac70a50fd56f16c1f43f414a971150fcb3ad643a43f18ae610710fc12d38423c3ef039b733f0fb6f61f43ec3ec7808907d0facc11bd0a43e9f2d651930fa2c371c02c3e76e4b51710f98b3c3c8cc3e4eec5d11b0f8eb3ca453c3e2696b708d0f84ab9353c43dfe7faf0870f7aa6e5c86c3dd6ac310710f70b8bdc1743daee0310cf0f61aded4a643d72fdb90cd0f57b49743f43d4af91d0b30f4db8cbca3c3d22e70f1e50f43ce3c45cc3cfb3b330730f39dd5044dc3cd386796a50f300481cf343cac637f0690f261d45c2ec3c84951b1850f175f57c7ec3c4966ab0db0f0d8b2fca643c2255cf1750f03abeb43843bfb041d1e30ef9de0446a43bd3b37508b0eeff930445c3bac19f30710ee618e2c4d43b84d7031730edc64eec3643b5df9b70950ed28daacabc3b36d8ef07d0ec8db4fc51c3b100eb925f0ebf13c3c39c3ae908c53cb0eb562b7ce6c3ac1f3451010eabac19c8343a9b40814fd0ea1ea804a543a74480b0cb0e983f2ec2a43a4da1690d10e8e9a45426c3a26f7c30250e84e1c6c35c3a007d7d0470e7b4d44468439da06051130e6cfb23419439a0957d07d0e636088441c397a2cab1670e59bc01c2a43940895324f0e4b5abe46cc391a47750590e41dc79468c38f3f18507f0e383862c3a438cddacb0f90e2ea1b2424c38a7c8972930e251ab3c83c388159273590e1ba4afc83c385b55c90590e1210e241943835718b11f0e0884274cb4380f05216c50dfef7f7c2f437e9214915b0df59602c35437c338670ff0dec1ba6c49c379d54ab1950de29886456c3777a1e92e10dd9302c4bbc3751ddb32250dcfb7d44214371969b113b0dc1ac93410c36e109f505b0db393d4c0e436bba50342b0daa38534404369657190cb0da0e32040a4367114071c70d97a7cf483c3639775913b0d89b49dc18436145a931750d807337c8c435ef209d2930d771d99c32435c9e8370b30d6dc91d417c35a4ce6703f0d6486235154357fe2010d10d5b64a7c204355a9d7f0390d5213f644b43535f9bb1970d48e361c6d4351118eb09f0d3fb44eca8c34eccb230f70d368f4640dc34c853ed1510d2d85bf461434a3eeb32150d2459e74f6c347f0d4f22d0d1b40a44464345ac4832450d1227f6c09434364f030950d08f7f3c53c3411c98f23b0cfff5aa489c33ed7f071250cf6e844501c33c98a791ef0cedd483c69c33a540631430ce4c0334cbc338116510ef0cdbbd9f49cc335cfcb30230cd2ac9246ac333897dd0790cc999b0c83c3314df310e10cc0a0fcc07c32dec0570d10cb327a5d42432ba59934370caa07f64b24329688dd1370ca12f9fc2cc3272e80b0270c9841fe414c324f3d2b0b50c8f4d16d004322b77870590c866b4849cc32080f0f2870c7d8735436c31e4144326f0c7494b8e0f431c035e51a30c6ba82f4614319cd2850db0c62c206c1c431796daf1bb0c59e5bd5b3c3155d60129b0c4c9fc6438c3120fe8109b0c43e0f4c21c30fe11f308f0c3b2355c31430db03cb05d0c325f18c3bc30b7e55d1470c2988d0c6e4309460275070c20bccfc24c30601eaf1850c13b2014364303d0dbd1fb0c0ada3f45243008a6b93cb0bfdc687409c2fe5d7110710bf51197c3a42fc2c7d116d0bec5620c4dc2fa006bf0350be3b668c0342f7d9eef08f0bdb196d41042f5a9c590ef0bd2626cc5d42f3858d51d10bc9dc4e42942f1646030c30bc1407441642ef37fed3230bb896b846d42ed133053910baffcb842a42eaedda711b0ba78590c2f42e8d18ed1310b9ef77ec1642e6ad1fd0470b96710b434c2e48ab852410b8ddc4c417c2e2643071350b854a3d444c2e03f9bd2a10b7cc4b2c3cc2de1eaa318b0b744a0d4bb42dc06e512450b6be43ac0dc2d9e9c030810b6372dc47042d7ca91503b0b5b024dc8942d5b6e0d1fd0b52a7cec0a42d39e18b3dd0b4a43adc3fc2d18143b0910b41ca93c3442cf6911d04d0b3969abc2642cd4f7471070b3118acc49c2cb3f1d50710b28ce74459c2c925d5122d0b20650ac1342c70d2a717f0b18028ac6042c4f63832150b0fa5c2c1b42c2e485f0230b07731cc1ac2c0d61451c50aff3891c2d42bec5e8b0650af6fae7c0ec2bcb511d0b10aeeae9ec47c2ba9fefd1970ae659f846142b88ea4b1510ade193cc56c2b67db1d0770ad5e37845242b46e5e31210ac572c8c02c2b057ecb0d10abd43b7c0bc2ae4655f0db0ab5040ac23c2ac3ef3519f0aacf55ec8242aa387b511b0aa4d7cb44f42a82e74b08f0a9c9cd7430c2a6215fb0b30a94844bc2bc2a4196ab0c90a8c4f29477c2a20d30119d0a84303f44142a0084df0e90a7c205341e429e016c304f0a740a39455c29c02d0915b0a6c1299c16429a008812ad0a63f1c2422c297fc79d0150a5bed704884295fdabb05f0a53f575cb6c293f7a0116d0a4bdd3a4b7c291f89350470a43ed84c2b428ffa5811310a3bf34c4cb428dfc3b30d50a33fad3453c28bff57d14f0a2c0689c74c28a02ced14f0a24193148bc2880788f30b0a1c38274464286101f108f0a1447c54654284125150ab0a0c4c35cad42821528f0fb0a047196c50c280218a31db09fc9937452427e28aa903b09f4b1db462c27c2ab1d05709ecc0d4c1d427a349ad05f09e4ec89d33c2784272f14709dd25d0c72c2764b7e707b09d53cb2c7dc274562e906109cd660943942725da2303b09c5931ac3942706890f14509bdb9d5c25426e711d32c309b5e3cac40c26c802351a709ae30a0c3d426a96e5103b09a6823e46d4268a8d650d7099ebde3428c266bc39d1cd0996ff9bc53c264cac0f0d1098f5774c234262e2adf4130983ebb8cf4c260056f706f097c440dc79425e1e94318b09749d244be425c319b306b096cfcbcc41c25a4d92d00b096562d0c6dc2586337d0af095dbbe2c0a42567d9070d109562561c1a4254975bf129094e9568c3ac252b46fb3ab09471b5b40cc250d281f40f093f8a47c58424ef17e11310938040449b424d1088d01f09306b2dc64424b2f1cf07d0928fcd4426c2494b29f02b0921725fc1dc2476e2330590919f127cd14245907310e309128e69c1ac243afaf92ed090b0f23c5dc241d622d05909039bd4c44c23ff9f3b11908fc2a75c40c23e1af530a708f4b33b437423c415431d508ed531cc1dc23a6730308108e5f0c647f42388c70909508de85f8c9ac236b051103d08d71d1dc25c234d58db1cd08cfac77c09c233041e718308c868d8421c2312e3ab04108c106dfc68422f58cf50ef08b9c800484c22d8aa3d07b08b28bd2c08422bba44510708ab2bf043ec229e31f305308a3eec243ec228162b9323089cb09e417c22645ed7021089579dc4194224757f51ed088e4505c1e4222ac3b510908871aba4164220e3dd90e5087fff98c04421f1c5110490878ce09468c21d49f1d0b908719a77407c21b821a904d086a796942fc219b7b2d10708634b62c58c217ee495313085c1594c32c216232e70e70851800544f4213794174e5084a5052cee4211b0a2114b08433599c0d420fe88c3043083c1ec5406c20e2221509708350522414c20c61a3d06d082df764420c20a99f7f05f0826e703467c208d65e5149081fdf3245b4207166690710818d18440742055712906b0811dab4540420394fa9023080ac697c04c201d6fd92210803dbabc6742001d02126107fce51f465c1fe5bce102d07f5fb97438c1fc9e6fb1a907ef0128c5541fae39690a507e82159c1441f92a4fb0ef07ddad6cc7b41f69461b0d507d6d80ec5841f4d633703d07cffddbc10c1f323d791cb07c92001c1b41f16bdbd4af07c24bdb40f41efb5fa359707bb6932c3d41edfdcb905b07b48b62479c1ec4634f16107adba31c1c41ea9755b05907a6ef85c50c1e8e291d04d07a02c42415c1e7326790830799689c40941e58253321d0792a814c2641e3cb20f02f078bd4aa42dc1e21d51f07d078511ab4b441e06df7f187077e616fc2241dec4d0b2690777a52bc0a41dd17d351d30770fefc410c1db6b1c118b076a420bc58c1d9bc6010df076394d741f41d811bd509f075ced40c2e41d667d2d2c107564bed43ac1d4bddc11ab074fa42a41f41d3159b30810749142341fc1d17038b10b07427ab1409c1cef8ce328907388fc3c1ec1cd51bff0190731fff0c1941cbaea1506f072b7214c54c1ca0b4e90e10724da0344fc1c866f2914d071e58d7c59c1c6c0c690bf0717bc29c1941c51ab45183071132e540d41c37a2ef219070aa7ffcae41c1dcb2713f070427fcd04c1c03bdcf26b06fda1fec2941be9ab2345d06f72725c7c41bcfe8bb05306f0d08642841bb64dc331506ea592e4d9c1b9c9a1310306e3fa7340f41b82c5c514906dd800844641b694cc103b06d71a1e44bc1b4fde5160506d0ca47c5241b36525104506ca7ab141341b1d140f02f06c4110441a41b037f8135106bdc150412c1aea346d1e906b76a00c5cc1ad109ed34706b1105442ec1ab79afb0bd06aabf7447141a9e3c9f1f306a46fa445b41a8524fd1b9069e201a46941a6c06270730697d94142bc1a531d9b09306919dd642041a39eefd121068b57fac0741a21228b1fd06853057c3241a08187b07d067ef34f42fc19ef45fd0990678b277457419d666f30f506728b54420c19bdb907123066c54a9c56419a514fd1b706663b5f43dc198c65570ab066002a0430c1973d77b1f90659eef8c734195b6a7f0af0653c7a6444c19430f7714f064dbe17c5e4192ac2e937706479d37c084191223313230641768cc4c418f9c61f0a7063b5e3d494418e1293903b06353a95c31c18c8c0e7093062f25bec52418b00a2b125062912ef46dc189833c302906230f30c01c18804d732b3061d171b420c18686ac10bd06171d8c474c1850797910706112006ca0c18389ee50f7060b2772c53c1820ce33357060534f7caac1808b70925105ff3833450c17f12df51cf05f950f0443c17d95f7516105f360b1c1cc17c1daf310305ed85c7454c17aa26af1e905e789e342b4179259591c105e19e834434177abdd905705dbca09453c1763705321505d5ec0f45b4174bec430a305cd1874c4cc17289fb33ad05c73d1fc86417119bdf1f505c181b142a416fa57632f505bbb588c5cc16e32c353bd05b5ef55410c16cc222704305b0178548cc16b4bf9b00f05aa543fc134169dc2791b705a48b9cc2f41686bb8d123059ebdbdc624166fc9e105705990a1b41341658b3a51c10593598dc49c16420cc106b058dadad42ec162b67dd047058801b441a41614b56308705824ee7418415fdfd09083057cb16ec20415e776ed0e305770a32c2e415d0e4af26105716a4f46ec15ba1081063056bab48c34415a3531d05305660a43431c158cf9b11ab05607c02c1dc1576c0f3095055ae35ac1bc15607f0f05f055546cb4b4c1549f837039054fbb90c2dc1533a24f205054a2053c184151d65a321b05449e21444c150738e3077053f1d2ac28c14f10cfb05b05398a11423414db2519233053404a0c59c14c54ab5081052e8e42c46414af06af04705290c7247cc14997dfd04d0523a1a1c3a41483a1eb071051e1fd1c1cc146da4f91fd0518b00fc1e41457d02919305132f3e420c14421adb1b3050dd900c704142cc70522505087449c30c1416e4f7037050306aa41641401509910d04fd9707465413eb7bb328704f83775c61413d66fe929504f2eff5479413c1242102904ed90f94d3c13ab8d730a104e840ae417413961fb312b04e2e53ec20c1380a2af01b04dd8b7bc114136b89ef02d04d843a640c4135677d501104d30d2741dc1341996502b04cdcea84704132c9c9d47304c8845fca241317f74940504c35e4dc2fc1303059105504be1c4ac13412edc62304304b8c8d3c2e412d8bc3b02d04b39919c04412c3f47f16d04ae6c11455412af97b914704a94c91c25c129ad5012f304a41ab34044128629ab24f049efb8e486c1271aa974610499deb043a4125d2f950290494befec11c1248caaf10d048fa67e45ac123449d70e9048a7db3cb041220000b0a70482e2194a0c120160070c7047dc175492411ece06d0b90478b16fc49411d8b6070ed0473b3d8c33c11c47d231c3046e9aea42ac11b052891c704698fa641f4119c3665135046482ab4394118815b94a3045f87d7c11c1173fc9b23f045a8ade48f4116078a1047045598c9c1a4114c59b31f70450932bc0d411387d59203044bac86c6241124ac4f1fd0446bcc844b411111c630950441d74041d410fda55f01d043cf417c1cc10e9d28f14d0437fbe94d4c10d5ec29085043305a1c66c10c2630703b042e2dc7412410af17a33eb042953d7426c109b904d01104247233c1c410880f9b293041f95b2c44c1074b3cf041041ac3f5c1f4106136770ad0415f1b9c0b4104dfed714f041111a042ac103abf45053040c4b0ac4cc1027a31517f0407856ec4e4101495032810402c086c0e4100171810c503fdeeef42f40fee666303703f93875c89c0fdb56a12bf03f47993c4ac0fc86a6508103efb939c9440fb57c3f0bd03eb112a44240fa2d76f07b03e66049476c0f904af921303e1bea14a4c0f7d82e328b03dd0014c2b40f6ac26d47303d85d7cc1c40f583b5f17f03d3b51ac3ac0f4586db0c903cf073e42040f32b93f07703ca5e5646c40f2071e514d03c5d29bc7ec0f0e05630f503c13e51423c0efbb29f02b03bca157415c0ee95c9d0f103b815d846840ed755050cf03b38c5f42a40ec52fbf0ff03aeffa244f40eb2d2652e303aa6d19441c0ea076072e703a5de45428c0e8e5f3f48d03a15b47d16c0e7c4e2f2ef039cd741417c0e6a636130d03985142c0840e58608b0150393e3af43d40e468eff171038f66ca44d40e3488c9151038ae2e448240e2298390a9038677a243a40e10daa50710381fa6f49cc0dfef8ad01b037d825743e40ded353d05b037919fb404c0ddb9aed0a50374b5dcc32c0dca4de710903705fdc40ec0db8c58703f036c054ac1bc0da75ec30830367af9bc2240d95ec4710d03635104cc540d8460030df035eea6641c40d7302210bf035a9b65429c0d61efb10cb035652f4c0bc0d50ccd9065035214f1cb940d3fa2ab0d7034dcc4dc77c0d2e9f4b09703497f4ec20c0d1d774713503454000c09c0d0c44190ad0340f874c1940cfb64a3011033cb425c1240cea595718303387ddd424c0cd98e532090334497a42240cc8c07703503300e56c4a40cb811fd035032be26e46dc0ca721bd0690327af0241fc0c9659f30f303238000c0d40c85d50f16d031f6681cb540c75448117b031b4eddc1d40c64d4f702903172493c2cc0c54773f013031307e045e40c43e1871cb030ee43ec1a40c335e81045030ac54840ac0c22e9f51fd0306b126c2840c1281371a5030293b946540c02571121d02fe9130c2440bf2031f22102fa860bc1c40be20cb304102f68108c69c0bd1dc1701b02f26ea6c3140bc1b5db09502ee6c5745e40bb1be4909b02ea661f404c0ba1c60d03b02e67440c7640b91c99736902e26895c1c40b81af2b1b702de783cc73c0b7222d108102da8d27c1940b62545b08702d6979fc59c0b5290a90f102d2a791c4bc0b42cd3d0c502cebe90c2240b333a9508902cadac0c9ec0b23c8f116702c701fb430c0b14293d03f02c32183c1e40b04a6df0f102bf4351cd7c0af543f104102bb64c1c2ac0ae5c34d0a102b77802c4540ad63c9f03b02b3a65f44d40ac6f27f08d02afcf21454c0ab7b82922702ac0859c1e40aa85a971a702a8290fc13c0a9928810ad02a46029431c0a89cf7d07702a08c5c423c0a7aa77d08f029cceb1c3340a6ba8a7053029903a0457c0a5ca74113b0295426cc6240a4da44711702918917c8ac0a3eb07717b028ddb444b7c0a30197707b028a2936ca340a214c5307d02867374c0cc0a126ce71bb0282bffcc20c0a039723063027f0aad43bc09f4e4511cb027b6731c7f409e656c703b0277bfcf427c09d7bdb318b02741d14c3e409c93f31185027083a043ec09baca1b047026ce846c35409ac5ac90c702694bbf40a4099dec5f1990265aa3141d4098f5bcd0510262142d4d1c0981111b331025e8021cbd40972d7ff06f025af1f649140964954902902575d8c47f4095644691310253ce22433c0948494508b02504f8dc20c093a47a117b024cd28b4234092c49cd155024951cdc24c091e54490450245d57947dc091068c705302426233424c0902b5a9255023ef689405c08f4e665053023b7993c7a408e6f3c305f0237fde942bc08d92105129023493e5c59c08cb63491d902312619423c08bddd3705f022db8efcd1408b0249905d022a5e43c5b408a2a8b906b0226ffa0c19c089514e30dd02239cdfc56c088794892a102203a054454087a2b33035021cdc90c52c086cb92b04502198488c0cc085f6087101021629dc41040851ff9f18f0212ded94ffc0844e2a7165020f9704c45c0837caf90c7020c43074924082a7e4d08f0208f4b9ca64081d4f8d09b0205b19641540810354519102026f0546dc08033c5112901ff3a7c42c407f6512704501fbf3a9c23c07e96dbd1fb01f8ba21467407dc53610b701f57786c95c07cf77f10b301f24b01c0dc07c2acaf04f01ef1145c80c07b5fb070e901ebdd07c0d407a923992ad01e8b376c254079c90f901501e5939145e4078ff6f55d301e2699d46f40783589106d01df45a8c1240776ba1b1db01dc1fd7cb9c076a43ad1bb01d90084c1fc075deacd0a701d5f729c4740751a98314f01d2db1d47dc07454f8913501cfcd0150540739132715301ccbb4dc474072cde8520701c9b960428c0720c0cb06301c6b26a413c0714920915b01c39e26c0cc070871d110d01c09d27c94406fc8daf00d01bd9c515a3406f0541f04d01ba9513440c06e456e702301b79783c07406d884e322f01b4a392445c06cca60302d01b1aa49c08c06c0cd6d36501aeb40c480406b4fd8105101abc021c60c06a92a930ad01a8cae248f4069d2b4d19101a5d480c914069178ff10701a2f31a47240686003f02d01a01856c224067a922713d019d2de342cc066f0755263019a48dbc31406637d510b10197712f40ec065803570ef019497e446a4064cb1272330191bf7a411c06410c5d2b1018ee151c5240635e033053018c10b041a4062a83b308f01893cc4cbe4061f7cc301101867c0b41b4061484c93370183b864c1ec06095a0d1550180ed50c40405fe3b37081017e285fc1d405f301e5141017b5eddc1f405e809e303b0178a485414405dd1b7b12d0175e62542fc05d20bb7089017327aa402405c72b4b12501706bfe423c05bc5e4d031016db3d3ca1c05b163ff057016b01f6c1ac05a6b76d03b0168517f40c4059be74317f0165aa6b4884059150f31b90162f9a3c91c0586ad290a30160561f4854057c2633031015db1a0c22405719d3b1ef015b138144340567117508901587d9cc164055ccee50f10155e748c0d4055259c50a70153491442fc0547f23b1fd0150b39444c4053dabdd1a1014e20b8cd140533686f1b5014b92cdc3fc05291a8b065014902fac13c051ed7f705f01467c0347340514e53510d0143f9a8cc54050ad6811a70141701d413c0500e85f13b013efbf4420c04f6faf907f013c82ccc80c04ed0da70af013a07ecc5ec04e31727099013786dbc09404d918511c301350fee4b8c04cf64b171101329ddbc57404c5bba92b701303465c32404bbe1bf15b012dbf02c1f404b23255047012b5717423c04a8808b3030128f2a8c034049ee7d110101268435c24c049538e308101241ef0c33c048bc1d905f0121c179408c0482658d029011f74c4c31404791de5087011d197d407c046fb58d175011abc1742e404663d87389011865c144cc045ceb6702101160d21461404537a812ab0113b8284384044a4009061011167a6c1fc04411cbb17b010f289fc27c04380c37141010ce136c42c042ee951161010a8e874b9c0425bac904d0108524d434c041cd1010e50106120c411c0413f43103d0103e0a1c4cc040b16f103501019e44414c0402129509f00ff61aa420c03f926930b100fd3423c2ec03f06fef1a100fb0ad6c61403e7ae3116100f8d4fc408c03defba702f00f6a83a410c03d653d109b00f483ecc1f403cdbd9f00b00f253d8c19403c50ea512500f03179c13403bca53912500ee1476c56c03b4160901700ebffa5ca9403abb8d302900e9d709c1b403a3368506d00e7cb62417c039b0f1708300e5b78743fc0392b3e102b00e3a3ac44ac038a5c9901b00e184acc1bc0381f24d0df00df6e8fc2a40379847304300dd539042e403714e3b02f00db528d404403693f8f06700d951eec19403613c6107300d758e841dc03591e5906500d549a4440c0351224f08900d34e2444340349221b04100d14d13c17c0341391b0b900cf523dc27c03395b1b03500cd5b8fc08c03318cb504500cb721dc6e40329e08116500c9823b41f403223c5520900c790f6c1c4031a773103b00c5aac046ac0312cdaf01f00c3c34640fc030b490700900c1dbf9c36403039b5d0bd00bff4a6c32402fbff6f08f00be14ebc7b402f496c502900bc367a40a402ed209714f00ba5834c86c02e59d0f04700b87b3943b402de3b6f09500b6a15c420c02d6ba590a700b4c5aac12c02cf668922700b2f5b0c55c02c841a706f00b13376c04402c127eb1c700af6285c34c02ba048916100ad9a4246a402b2d27900b00abcb9b441402abb60902d00aa0dc7c67402a4bd0905900a84aca4074029db23120500a68ed7437c0296d2e706d00a4d086c09c028fd13709900a3137ac97c0288e6870dd00a1621cc1f402822e49119009fa96642d4027b42c9041009df95ac80402748b652a7009c47a146e4026dca510d1009a99d741440267195701d0098f458432c02606545259009745cac05c0259c63f0670095a131c18c0253459915d0093fdb140ec024cc7ed09b00925e4545240246326f0b90090bbc644d4023fa8a1019008f1d5ec03c02392fc313f008d841dc12c02330149157008bf349c80c022c99cf183008a604e427402264a7d1790088c70741d4022001e907700873823c2040219b87b03b0085acd742f40213aa530b5008425e447bc020d8a490db00829d1dc30402076395215008113f04144020147e9045007f9362456c01fb43cf045007e0e20c11401f547dd12d007c96b7404c01ef705b125007b2542c18c01e9a7e91a30079a4be46bc01e3977305900782d83c39c01ddceb30270076bd44479c01d811ef0bb00754d1a452401d254031490073e036468c01cc9ac303b00727792c2c401c7208109f0071133f41ac01c17ac3229006fac094f1c01bbf21f00d006e4c0742ac01b65ce30f1006ceb88c37c01b0f1cd0f9006b84ddce6c01ab6ba929d006a2c7b40d401a5ef6104f0068cc29405c01a080df0e7006777124264019b1c6300500661fa141240195e0d50390064d1b2c56c0190a29318700637d1a4044018b66ef4d1006231b2c33c01863f8503d0060e6d2c4dc0180fc7303f005f98f3c47c017bc741105005e50c341140176b8d3233005d08c6c31c017199e305b005bc3eec7f4016caa1d05d005a8ba440cc0167b417251005950ea46140162c3411b1005816e7daf4015defaf0410056e036428c01592cf90610055add1c3f40154459109b005474ef428c014f77eb02d00534586c054014ac5d722500521a844bbc014613c51370050eb8741a401415d9d0e3004fc094c2cc013cbcdf1af004e9a5d4314013818af011004d727940a4013389df04f004c5007420c012f0d91093004b38bcc0fc012a9f750d1004a1a8bc1c4012617f50f90048f68447440121b72d0650047da564194011d39890930046c5ba47ac0118fd270530045b591c2740114c2632930044a80d44940110857f03b00439719462c010c4c390790042892c424c01081c6f109004185a642440104020114500407f5c443c00fff551035003f7a2cc1ec00fbe05707b003e74d1481c00f7ba3f095003d6e1b45ec00f3b2f111f003c6cdb41ac00efc3e3021003b769c4cbc00ebeea51ad003a7e7ec0ec00e8063102b00397e83c63400e41aed2ff00388be8c03c00e03a4f08f00379224417c00dc67ef1050036a10bc1bc00d8b30b04d0035b57dc0ec00d4f5911290034c8c1c19400d146d90d70033ddf8421c00cda7b51030032f383461400ca150d0cb0032133f459c00c67c0911100312b11c2cc00c2e7810fb003049b2c15400bf784b023002f6d90431400bbfced065002e9050424c00b894ef1e5002db90e468c00b539a5053002ce139c0a400b1d6c90bd002c0fa0456c00ae989b183002b3cb6419c00ab3185229002a6512c13400a7f7b30c5002999c8c3ec00a4bd0b03f0028cbc3407400a1a56b0330028026c4134009e76fd04900273a43c074009b5fd91e500267628c244009852890bd0025b187c19c009540ef07f0024ee5444fc009233a50bf00242c2341dc008f2baf1cd00236ac4c9d4008c368f01b0022b1ec44ac00894f9d0330021f955c41400866fe30b900214393c9840083a6790590020908f40ec0080e9931e3001fdf83c58c007e1a270b9001f2da44314007b525d185001e7bf045840078982f07b001dce90c32c0075e8810b3001d27b9456400734fe3187001c8053c4840070aa0513b001bd91bc44c006e25bf2bb001b3886c5c4006b961d07d001a971b40c40069281f1530019fcb040740066aaf503500195c0f433400643a030f10018bd7940c40061cb11177001825534164005f7e7b02f00179118428c005d1edd0290016fea0c164005ad32b04d00166ce1432c00587ccf0c10015d5aac2e400564a1f11100154a8cc0ec00540f170b30014bce044dc0051e51b1bd00142e5e4484004fb4f70530013a6b3411c004d8bcb06f0013208a44e4004b7a5720700129eb547240049728b0d100121a74432c00476bcd0ad00119d0ac13400457ac508500112262caec004393090290010a50dc41c0041a9cd0a700102df2420c003fbdc7037000fb11f417c003dd3830a5000f39e442fc003bfdf703d000ec6d74574003a2dd3095000e554c42540038777f1eb000de46c40940036b2d9017000d755ac1ec0034f885097000d08f5c0dc003358430c1000ca0fc40ac0031a9330d1000c33c5c1f400300d430b3000bcfaf42f4002e77850cf000b6cf5c2cc002ce7bd0df000b0803476c002b609d0bb000aa90840e40029e30f08f000a49b3491c0028661910f0009eb8a414c0026f9e10630009926d41dc002590b10cb00093a564134002436cb0cf0008e348c0cc0022e01303500088c4a41cc002186f90dd00083774c14c002037470c50007e346c16c001ef2f9059000796ec432c001dbced037000746dbc1dc001c83170350006fac3c084001b5c710590006b1514144001a30cb0c90006681dc0cc0019141302b0006212241940017fe430830005dd7442440016eacd053000598d5c2840015dea303f0005565642bc0014da8507d0005155ac2fc0013de0d03d0004d7e243140012e43700500049bb4414c0011fbbd0ab00046312c764001115f905f00042950c41c00102fa10230003f115c064000f5b1f0470003bc3d4284000e8483011000386bcc514000dbaf7017000355e1417c000cf1c109b00032440428c000c2d230ef0002f485c0bc000b749d1190002c6284204000ac2eb0f500029c45c56c000a1abb0410002719b414c0009721305900024925c0cc0008d6bb1bb000221d040ec0008392f0950001fa4bc15c0007a5ed0470001d782c4dc000719b90590001b4bd41ac000692c510f0001936640dc00060e570c5000174c44204000595cf05f000156bcc21400051c7d03b00013a14c3a40004af4b01700011e3ac26c000441c506b000103ea45b40003ddef0650000ec4f40ac000380ab0390000d545437c0003248f0b30000bed241e40002d2c304f0000aa66c184000284db077000097fac24c000239ef0a50000859b44740001f6ab06b00007567c07c0001b5e105f0000658dc0a400017b0f02b00005816c11c000146a103500004b3dc0a4000113dd06100003f5540740000e819019000034fac10c0000bff300b00002b9340e400009c9d0af000022f6409400007e0505500001ba4c134000060cd01d00001537c2040000496306f00000fc3403c0000357d01100000ba14134000025bd02f000007d2c01c000018d104d000004d3c07c00000f4700b000002d440440000080f00d0000016640a40000036d0250000007f408c000000f101900000014c0340000001100100000000c00400000001
private def counts : ℕ := 0x7bf6fa03dfb7d01d32fd00e997e606ad6340356b19c168f6b20b47b59059969202ccb48c15b40900ada04603f6aa081fb55040f322c2079915f037e72881bf39400dc129006e0948036d03b01b681d40d4493406a2498032a0ed819507640c982f0064c17703259a98192cd440c15592060aac902f84d7017c26b40bc745c05e3a2e02d6ed4816b76a40b333ba05999dd02cab8f81655c780b1bea0058df5002b80b8015c05c00ad7fa0056bfcf02b5937015ac9b00ab3e380559f1b02a6063015303180a8ff440547fa2029e558014f2ac00a62c20053160e028de1a0146f0cc0a065d805032ec027e72f813f397c09e9f8004f4fc00275cf1813ae78809d421e04ea10e0274a58813a52c009d102404e8811026a295813514a009a71bc04d38dc02696378134b1bc098ced204c67690260ef8013077c0097782004bbc0e025b99c812dcce4096247c04b123d0257cea812be754095aa7404ad538025527b812a93d809518a404a8c510254022012a0110094e84204a7421024ebb701275db4091fff8048fffa0243df50121efa8090388a0481c43024024d8120126808fc20e047e1070235cf6011ae7b008d2d6e04696b40233f878119fc3808ccfca04667e50232dfe01196ff008c88dc046446e022e1d781170eb808b4186045a0c20224ab6011255a40874724043a39202186fd810c37e8085edd4042f6e90215376810a9bb0084dc3e0426e1f0212bcb01095e580843d140421e8a021098e01084c70083f8da041fc6b020ed308107698408343b8041a1db020b49c8105a4e4082783a0413c1d020711d010388e808197ca040cbe40203ed98101f6c8080b8700405c350200ca50100652407f805e03fc02e01fb3ea80fd9f4c07e612a03f309401f820d80fc106c07ddc8603eee4301f667d80fb33e807d41e603ea0f201f2f7a80f97bd007c0d9a03e06cc01ee2bb80f715dc07b5fc003dafe001ecd0e80f6687407a5ace03d2d6601e7bb380f3dd9c079ad9203cd6c901e609380f3049c079007803c803c01e2a8b80f154580787ef003c3f7701e1a4b80f0d25c077fe4403bff2101def5f00ef7af8077a7de03bd3ef01dc9bb00ee4dd8077115203b88a901da9f980ed4fcc076528603b294201d847e80ec23f0075fcb003afe5801d647580eb23ac074d29803a694b01d2f4980e97a4407415a603a0ad301d001980e800cc073d6c2039eb5f01ceb3c80e759e40735838039ac1c01cc64d00e63268072ee54039772801ca69700e534b4072857803942bc01c5d5c80e2eae007160f2038b07801c2eac80e17560070a57603852b901c1ef600e0f7b006feb84037f5c201bf5d100dfae8806f08e0037846f01ba35880dd1ac006e63de03731ef01b93dd00dc9ee806e268a037134501b751b00dba8d406d0848036842401b3cf200d9e79006ccb02036658101b2dbd00d96de806c522e036291701aebf200d75f9006b9b60035cdae01ae1cc80d70e6406b72e4035b97201ab43300d5a19406abce40355e7001a873180d43988069f468034fa3401a691100d348880697ba8034bdd401a45d280d22e90068b36803459b401a27ef80d13f780683c300341e1701a0a2100d05108068018403400c2019f19580cf8cac067b1be033d8dd019d8ce00cec6700673bc60339de2019c9f680ce4fb406700d00338067019b66480cdb320066c60003362ff019ac7100cd6388066639003331c7019940200cca00806601bc03300dd019681080cb40840653e040329f000194a7d80ca53ec064ef6403277af019320400c9901c064a15403250a8019100280c8800c064192a0320c95019018680c80c30063f2b4031f95a018e96400c74b200636b5e031b5af018d5f800c6afbc062e3b803171dc018a59d00c52ce806248d0031246701888a600c44528061e942030f4a0018671680c338b0060ddee0306ef70182dd480c16ea00606c0c0303606018163100c0b184060461203023080180cb380c0659c0601f9e0300fcf017f98d00bfcc6805fad6a02fd6b3017e1d780bf0eb805f610c02fb086017ceef00be777805f15cc02f8ae6017bc0680bde03405eca3202f6519017a44d00bd226805e7e6802f3f34017915e00bc8aec05dd45602eea2b0174f9600ba7cb005d18d402e8c6a017417a80ba0bd405cbb1e02e5d8f01717a680b8bd3005c39dc02e1cee017053280b8299005bdcf202dee79016f2b980b795c805ba59e02dd2cf016e03c80b701e405b49ae02da4d7016c4b100b6258405aeda002d76cf016b22c80b5916405a6d4202d36a101696af00b4b57405a48ba02d245c0168d9100b46c88059ffd802cffea016602980b3014c0595bbe02caddf0163b8800b1dc40058dc0e02c6e060162e0800b170400586f6e02c37b5016174d80b0ba68058398c02c1cc601609d300b04e9805797ba02bcbdb015e15380af0a980574fdc02ba7ee015cac100ae5608057188602b8c42015bd3a80ade9d4056d11c02b688e015afbf80ad7df80569bc202b4de1015a27b00ad13d80561f5802b0fac015834a80ac1a54055fb3a02afd9d0157a6c80abd35c055a2ee02ad1770155b7380aadb9c0554a0602aa5020154df900aa6fc4055260a02a9305015408d00aa0468054f0a602a785301537c380a9be18054cd1c02a668e0152a5d80a952e805497b202a4bd9015218700a90c34054744602a3a23015189a00a8c4cc0543fce02a1fe70150b8080a85c00053f8f4029fc7a014ec9a00a764d0053a0ac029d056014dae580a6d72c05325be02992df014c52700a62934052f0f6029787b014b7e680a5bf34052ce200296710014aad400a5569c05299e60294cf2014a21480a510a405265d002932e801490b280a4858c05220080291003014838480a41c24051c7e8028e3f30146da880a36d44051a532028d299014609b00a304d80517138028b89b01457ef80a2bf7c0514e34028a71a0144f3680a279b005119ea0288cf5014423e00a211f0050f7f00287bf701439ad00a1cd68050c41602862090142cca00a1664c05090f6028487a0141bd880a0dec40504dec02826f60140f2900a079480502bae02815d7014024700a0123804ff81c027fc0e013e465009f232004f6fce027b7e7013d7af809ebd7c04f4d82027a6c1013cae3009e571804f1a880278d44013c24e809e127004ef8180277c0c013b9cb009dce5404e91ae02748d7013a023009d011804e6fda02737ec0139790009cbc8004e4d6802726b30138f2b809c795804e2b8a02715c4013868f009c347804df922026fc9001364e4809b272004d82da026c16d0135c73809ae39804d3f960269fcb0134bca809a5e4c04d0d8c02686c60133f408099fa0004cdafe0266d7e01332a40099952004cb9be0265cdf013197d0098cbe804c55500262aa701311150098889c04c33e602619f301308d5009846a404c022c0260114012f81b8097c0dc04bcf8c025e7c6012efaf00977d7804b9da8025ced4012e34d80971a6c04b4b88025a5c4012ced6809676b404b2aae0259557012c69b809634d404b0a1e025850e012be590095f2c804ae8a40257451012b1db00958ed404ab7340255b9a012a9bd80954dec04a860a02543050129d5f8094eafc04a6518025328a01295328094a99404a4468025223401288ba009445d0049f256024f92a012742a8093a154049c024024e01201263b800931dc00497eea024bf750125ba08092dd040494e54024a72a0124b6e00925b700490dd802486ec0123f680091fb3c048ed7002476b60122f17809178bc0488bf202445f90121ed20090f6900485ae20242d7101212a30090951404819e60240cf3011fe6a008ff350047d9da023eced011ea79808f53c804799d8023ccec011e26d008f1368047795e023bcae011da5c008ed2e00475942023aca1011d232808e9194047283a023941d011c61b808e30dc04708d6023846b011be22808df114046e8720237439011b618008db0c004698b20234c59011a21f008d10f8046789a0233c4c0118a3c008c51dc04618d60230c6a011823f008c11f8045f94c022fca5011764f008bb274045c93e022e49e0116e2a008b714c045a92e022d4970116274808b13a40456a52022b5290115281008a94080452a10022950801136c60089b62c044cb5002265a80112b18808958c40447d3c0223e9e0111b5a8088dad40445e160222f0b011138400889c200443e920221f4901103f800881fc004400900220048010fc3c0087e1e0043e0e8021f073010f44b8087a25c043c1ba021e0dd010ec74808763a4043a1fc021d0fd010e49a008724cc04373c0021b9e0010d8fc0086c7e0043547c021aa3e010d14000868a0004335060219a83010c57900862bc8042d8400216c20010a69c008534e00428af802145790109b1b8084d8dc0425d480212ea4010938280849c140423e880211f430108bc900845e400421fa00210fd0010842b00842158042012a02100950107c5b8083e2d8041e28a020f14401074e30083a718041c440020e2200106d320083698c0418698020c34c0105de98082ef440416860020b430010562b8082b15c04139b40209cda0103f520081fa90040ee0c0207706010379d8081bcec040cf8c02067c60102c2700816138040a15402050a801024878081243c040830602041830101d160080e8ac040651e020328f010156e0080ab70040281c020140d01006538080329c0400a16020050b00ffebc807ff5e003feb9e01ff5ce00ff71a007fb8d003fbe5e01fdf2f00fe813007f408c03f727c01fb93e00fd8c9807ec64803f44f801fa27c00fcd9f807e6cfc03f277e01f93bf00fc627007e313403f099c01f84cc00fbeaa007df55003eeb9001f75c800fb720007db90003ecd6201f66b000f9908007cc84003e557c01f2abe00f91ac007c8d5803e37d201f1be900f8a2a807c515003e19fa01f0cfd00f82c6807c162c03dfc2e01efe1600f7042807b821403da35c01ed1ad00f653e007b29ec03d864401ec32200f5dea807aef5003d68fa01eb47d00f568d007ab46403d4bc201ea5e100f443d007a21e403d024201e812100f3ce00079e70003ce4dc01e726b00f2a870079543803c9b7e01e4dbe00f2334007919a003c7e7001e3f3800f1bf38078df9c03c526401e293100f11048078881c03c350001e1a7f00f098d00784c6403c098c01e04c500efe990077f4c403bec0601df60200ef3ae00779d6c03bc07e01de03f00eec6f0077637803ba33001dd19800ee19080770c8403b779201dbbc900eda3d0076d1e403b5a4801dad2300ecf5480767aa003b2f0e01d978600ec8260076413003b11fe01d88fe00ebd4e0075ea7003ae73201d739900eb6188075b0c403aca1401d650a00eab5f00755af803a9f5401d4faa00ea42e8075217003a829c01d414d00e9d060074e83003a65ba01d32dd00e9234007491a003a3ad801d1d6b00e8b1e007458ec03a1e4401d0f2200e840b80742048039f3b801cf9db00e75cd8073ae6c039c93a01ce49d00e6ebd007375e80398ff201cc7f900e55b88072adc40393a4401c9d2200e4af7007257b40391dec01c8ef500e44040072201c038e5e001c72f000e36048071b020038c9e401c64f200e2ee300717718038ad6c01c56b500e242e8071217003874a601c3a5300e19ae8070cd7403858d401c2c6700e12a1007095080383c6601c1e3100e0b9c00705cdc038131a01c098b00e0134007009a0037f70401bfb8200df6a0006fb500037bed201bdf6900dec4d006f6268037a33401bd19a00de54d806f2a68037875e01bc3af00dde59006ef2c40376b0401bb58000dd759006ebac40374f8001ba7bf00dcd01006e6808037261c01b930e00dc26f806e137c036fc4e01b7e2700dbb99006ddcc8036e01801b700c00db48f006da474036c47e01b623f00dadc0006d6e00036a93a01b549d00da377006d1bb4036800c01b400600d9ca9806ce54803664ae01b325700d95a7006cad3403648f601b247b00d8ed6806c76b4036201801b100c00d8493006c2498036044c01b022600d7daa806bed54035e8b801af45c00d76bf006bb5f8035cd6401ae6b200d6fcb006b7e58035b1ac01ad8d400d68e4006b4720035957001acab700d61de806b0ef403579ec01abcf500d5b13006ad8980355f2401aaf9100d5459806aa2cc03543e601aa1f300d4d9e006a6cec0351b0e01a8d8700d4363806a1b1c034ffdc01a7fee00d39128069c88c034d69801a6b4c00d3258006992b4034bb5201a5da900d2b7880695bc4034932201a499100d215b00690ad803477f401a3bfa00d17470068ba38034341601a1a0b00d065e806832f40340bf401a05fa00cff910067fc88033f0cc019f86600cf8da8067c6d4033d61e019eb0f00cf23200679190033bb76019ddbb00ceb8f80675c7c033a0c6019d06200ce4ee80672774033868a019c34500cde3c8066f1e40335e80019af3f00cd0ec8066876403336200199b1000cca40006651fc0331b9c0198dcd00cc3a400661d20033014e01980a700cbd0a8065e854032d9540196ca900cb30d00659860032b18e01958c600ca9060065482c03289de01944ef00c9f2e0064f9680326220019310f00c91e980648f4c0321fca0190fe300c84b38064259c0320610019030800c7e360063f1b0031ec2a018f61500c77ae0063bd70031d192018e8c700c712c00638958031b7a2018dbd100c6aa0806355040319d6a018ceb400c6429006321480318350018c1a800c5a4c8062d2600315c46018ae2300c53c600629e280312814018940a00c46d00062367c0310e4a018872400c405b806202dc030f4300187a1700c39cb8061ce5c030d9da0186ced00c2ffd00617fe8030a606018530300c2314806118a40307f740183fb900c16220060b10c0303ece0181f6700c0c800060640003024e4018126f00c06038060301c0300ba401805d100bffb6005ffdac02ff1ee017f8f600bf950805fca8002fd87c017ec3e00bf2fc805f97e402fbf18017df8b00be960005f4b0002f98d0017cc6800be2e2005f171002f7eb0017bf5700bdc7c005ee3e002f6572017b2b900bd62d005eb16802f4c50017a62800bc987805e4c3c02f19400178ca000bc004805e002402ee6b0017735700bb67c805db3e402ecd1e017668f00bb019005d80c002eb340017599f00ba9bb005d4dd802e9a140174d0a00ba35d805d1aec02e809a017404d00b9d08805ce84402e677601733ba00b96c3805cb61c02e4e7a017273d00b9086005c843002e35740171aba00b8a30805c518402e1c2e0170e1600b83f1805c1f8802e034e01701a700b7daa005bed5002de9ee016f4f700b7766005bbb2c02dd14a016e8a500b7133805b899c02db860016dc3000b6afe805b57f402d9f8e016cfc700b5e90805af48002d6d9a016b6cd00b5850005ac27002d54f0016aa7800b5226005a912c02d3bea0169df500b4bd5805a5eac02d2328016919200b45ad005a2d6802cfe4c0167f2500b39678059cb3c02cd8bc0166c5e00b30040059801c02cb3da01659ec00b29e480594f2002c9bba0164ddd00b23db80591ed802c837401641ba00b1ac40058d62002c5e700162f3800b148f0058a47802c4696016234b00b0e8f0058747002c21ca01610e500b054b80582a5802c0916016048b00aff260057f92c02be3fa015f1fc00af5f30057af9802bcb14015e58a00aefde00577eec02bb35a015d9ac00ae9c900574e4402b9afa015cd7c00ae39f00571cf802b824e015c12700add8f0056ec7802b69bc015b4de00ad7618056bb0c02b5150015a8a800ad14e80568a7402b39320159c9700acb4280565a1402b15380158a9b00ac25f805612fc02afd280157e9400abc500055e27402ae4f6015727900ab6388055b1c002ab4400155a1f00aaa16005550b002a84be015425f00a9e428054f21402a6ce0015366f00a983a0054c1c802a54bc0152a5e00a92260054913002a3cce0151e6700a8c248054612402a24f4015127a00a834980541a4c02a015c01500ad00a7d690053eb44029ddd8014eeeb00a746f0053a378029c642014e32100a6ead00537568029ae5c014d72e00a6899805344cc029969a014cb4d00a62b4005315a00297eb6014bf5b00a5cbf0052e5f4029673a014b39d00a53e880529f4402943da014a1ed00a4e02805270100292be401495f200a48080052404002914e60148a7300a424e00521270028fd040147e8200a3c6a0051e350028da8c0146d4500a33ca00519e48028c34601461a200a2de080516f04028ac1c014560e00a2532805129940288922014449100a1f550050faa8028718601438c300a197d8050cbec0285a720142d3900a13bb80509dd8028434001421a000a0df000506f800282bea01415f300a0817805040b802809040140482009fc7b004fe3d8027e62a013f315009f695804fb4a0027cf1c013e78c009f0de004f86f0027b826013dc13009e855804f42a80279600013caff009dfd6804efeb402773a2013b9d1009da05804ed02c0275cc0013ae60009d448804ea24402745aa013a2d5009ce86004e742c0272e9e013974d009c8e2804e471402718320138c18009c333804e199c027017401380ba009bad7004dd6b8026e0240137012009b52a804da954026be640135f32009acb2004d658c026a7c601353e3009a72d804d396c02685c201342e10099e9e804cf4f00266f7401337ba0099928004cc93c02659320132c99009936f804c9b7c026429a013214d0098dd4004c6ea00262bc801315e40098828804c4144026155c0130aae009827e004c13ec025fe96012ff4b0097cce004be670025e7c4012f3e2009771a804bb8d4025d128012e894009718e804b8c74025bb20012dd8e0096c0c004b6060025a500012d27f009666d004b3364025839a012c1cc0095e24804af1240256d76012b6bb00958a5004ac5280254c2c012a6160095036804a81b402536040129b020094ac8004a56400251ff60128ffa009453e004a29f002509fa01284fc0093fd20049fe90024f4240127a11009377e8049bbf4024d2ac012695600931d980498ecc024bc960125e4a0092c6e8049636c024a6a2012535000926d5004936a402490080124804009214000490a000247a5c0123d2d0091bbc8048dde002463da01231ed00916380048b1c002437f40121bf90090b4780485a3c024222c012111600905c800482e400240c18012060c009004c80480264023f664011fb31008f56f8047ab7c023caea011e575008efee80477f74023b4d0011da67008ea83004754180239f2a011cf94008e50d804728680237f2e011bf97008dd118046e88802369bc011b4de008d7ba8046bdd40235446011aa21008d252004692900233e4c0119f26008ca42004652100231e540118f29008c4f0804627800230936011849a008bf888045fc40022e8ce0117467008b4df8045a6f8022c8b40116459008af7780457bbc022b30c0115986008aa17804550bc0229de00114eef008a4dd804526e802288bc011445e0089f790044fbc4022735c01139ae0089a338044d19c0225e2c0112f1600894de8044a6f402248f001124780088f9180447c8c02233c001119e00088a62804453100221f180110f8c00885220044290802209a801104d40087fdb0043fed4021f4e6010fa730087aa48043d520021dff6010effa008755c8043aae4021cb0e010e5870087017004380b8021b5cc010dae40086ad6804356b4021a0d0010d068008659d00432ce80218bee010c5f70086056004302b002176cc010bb660085b228042d914021623c010b11d00855fe0042aff00214d8e010a6c700850df004286f802139220109c8f0084bb480425da0021244201092200084674804233a00210f9401087ca008415d80420ae8020fb4a0107da50083c318041e184020dbf20106df9008345d0041a2e0020bd020105e7f0082ca880416544020a8b2010545900827b980413dcc02094fa0104a7c00822b8004115c0020808c01040450081d950040eca80206c54010362a00818908040c48402057ce0102be6008137080409b84020439a01021cd0080e638040731c0202f4a01017a40080936804049b40201ad00100d6800804240040212002006720100339007ff0d803ff86801ff25000ff928007fa0f803fd07c01fddc000feee0007f4ed003fa76801fc95200fe4a9007efc9803f7e4801fb4de00fda6f007eab4003f559801fa0be00fd05e007e59e803f2cf401f8c5a00fc62d007e0a5003f052401f788000fbc3f007db97803edcb801f649800fb24b007d69c803eb4dc01f508200fa83f007d1b0003e8d8001f3cb600f9e5b007ccae803e657401f289a00f944c007c7a5003e3d2801f149800f8a4c007c2a6003e152c01f004a00f8025007bdac003ded6001eecb400f7659007b8c1003dc60801ed92c00f6c96007b3c5803d9e2c01ec52800f6294007aeda003d76d001eb12800f5894007a9c6003d4e3001e9d4000f4e9f007a4dd003d26e801e897800f44bb0079ff0803cff8401e75a200f3ad1007988e003cc47001e585600f2c2b0079394803c9ca401e447600f223b0078eb2003c759001e30f800f187c00789d1803c4e8c01e1d4200f0ea000784e1803c270c01e09b800f04dc007800c803c006001df66e00efb370077b1c003bd8e001de2c600ef16300773d8003b9ebc01dc57800ee2bc0076ef7803b77bc01db1fe00ed8ff0076a10003b508001d9e8000ecf400076529803b294801d8b0e00ec586007604f803b027c01d778a00ebbc50075b6a803adb5401d63fc00eb1fe00756a6803ab53401d50c000ea86000751b5803a8dac01d3d3800e9e9b0074ce7003a673801d2a1c00e950e0074817003a40b401d16c600e8b630074348003a1a4001d038000e81be0073e960039f4ac01cf0ee00e787600739e38039cf1801cddec00e6ef600735168039a8b401ccb0000e658000730508039828401cb78c00e5bc60072b7a80395bd401ca46e00e523700726c40039362001c91d000e48e70071f9e8038fcf401c750a00e3a850071aea8038d75401c625a00e312d00716480038b23c01c45f800e22fc0070f0f8038787c01c32f400e19790070a650038532801c201600e100a00705ae80382d7401c0d8800e06c400700ff003807f801bfae400dfd72006fc5a8037e2d001be7b400df3da006f7970037bcb401bd4d200dea69006f2eb8037975801bc23a00de11d006ee34803771a401baf5600dd7aa006e97b80374bd801b9c6800dce34006e4d5803726ac01b89f800dc4fc006e0240037012001b772a00dbb95006db658036db2c01b647800db23c006d6c38036b61c01b51e400da8f1006d21b003690d801b35d000d9ae8006cb36003659ac01b1a0c00d8d06006c43f803621fc01b07ec00d83f6006bfb98035fdc401af58e00d7ac7006bb1d8035d8ec01ae35600d71aa006b6990035b4c801ac7fc00d63fc006afb700357db401ab5b600d5adb006ab248035592401aa39e00d51ce006a68a0035345001a917000d48b8006a20c8035106401a7f5c00d3fae0069d7a8034ebd401a6cd400d366a00698fd0034c7e801a5aac00d2d56006946e8034a37401a48b000d24580068fe600347f3001a363200d1b180068b5480345aa401a24a600d125200686ea8034375401a12f600d097b006827e803413f401a00ca00d00650067de68033ef30019eea000cf74f00679680033cb3c019dcac00cee5600675028033a810019cae600ce573006707300338398019b94e00cdca70066c1c003360e0019a79e00cd3cf00667b180333d8c019962c00ccb14006634800331a40019841200cc2090065eb00032f58001971dc00cb8ed0065a498032d2480195fe200caff100655b80032adc00194e0e00ca707006515380328a9c0193ca600c9e530064ced00326768019224c00c9126006464a0032324c019102600c881200641cd00320e64018fee800c7f730063d850031ec28018ed3a00c769c006391c0031c8e0018dbf000c6df800634c68031a634018ca5c00c652c0063074803183a4018b91000c5c880062c0c00316058018a72800c539400627aa80313d50018963a00c4b1b006236c00311b6001884fa00c427d0061f0d0030f86801873de00c39ef0061aca8030d654018623a00c311c00614288030a14001847f800c23fc0060fcf00307e78018367800c1b3c0060b7100305b88018254800c12a400607210030390801813ac00c09d500602ca80301654018027800c013b005fe84802ff420017e90e00bf487005f825002fc128017d7bc00bebde005f3ce802f9e70017be1800bdf0b005ed4f802f6a78017ad2000bd690005e92b802f495c0179c6000bce30005e4f2002f27900178b3e00bc59f005e0b5802f05ac0177a3200bbd19005dc64802ee32401768a000bb450005d81d002ec0e801757fe00babfe005d3e8002e9f40017476800ba3b4005cfc7002e7e38017366400b9b32005cb7e802e5bf0017254a00b92a5005c72e002e396c01714aa00b8a55005c30f802e187c017040e00b8206005beef802df778016f32200b7990005baba802dd5d4016e28200b7141005b687002db438016d1ba00b68dd005b25b002d92d8016c10600b6082005ae2d002d7168016b06200b5830005aa04002d5020016a02c00b5016005a5f4002d2fa00168f6200b47b1005a1d1002d0e840167ec400b3f610059da9802ced4c0166eac00b3756005999e002cccf00165e6800b2f34005958a802cac500164db800b26dc0059169802c8b4c0163d8400b1ec20058d68802c6b440162d9c00b16ce005895f002c4af80161d7e00b0ebf0058555802c2aac0160d3800b069c0058136802c09b0015fcee00afe770057d35802be9ac015ecc400af6620057918002bc8bc015dc3800aee1c005750d002ba868015cc0e00ae6070057104002b8820015bc0600ade030056cf9002b67c8015abbc00ad5de00568f0002b47800159b6a00acdb400564ca002b264c0158b0000ac58000560bd802b05ec0157b1c00abd8e0055cd8802ae6c40156b2a00ab59400554de802aa6f00154ba600aa5d300550e6802a87300153b6600a9db30054cde002a66f00152b9c00a95cd00548e6802a47340151b8400a8dc200544fa002a27d00150c0e00a86070054108802a0840014fc4200a7e210053d1f0029e8f8014ec6800a7634005391e0029c8f0014dc8400a6e4100535200029a8fc014cc9200a6648005313100298988014bca600a5e520052d3100296988014acf400a567a005296180294b0c0149d6200a4eb1005256200292b100148dd000a46e8005218d80290c6c0147e5800a3f2c0051da28028ed140146e7200a373900519bc0028cde00145f0c00a2f8500515d40028aea00144fe000a27f0005120200289010014401200a20080050e138028709c01430a400a18520050a2f0028517401420ec00a10760050657802832bc014118800a08c4005028200281410014024000a0120004fe9b8027f4dc013f29a009f94d004fabd8027d5ec013e320009f190004f6ed0027b764013d430009ea18004f32800279940013c4b0009e257004ef3a002779d0013b52c009da95004eb5e80275af4013a604009d302004e7a300273d1801396c8009cb64004e3ca00271e500138778009c3bb004dfef8026ff7c013784c009bc26004dc418026e20c013696e009b4b7004d85f8026c2fc01359aa009acd5004d4870026a4340134a38009a51c004d0a8002685400133b120099d88004cced002667680132c620099631004c94180264a0c0131d700098eb7004c58500262c280130ec60098763004c1cb00260e58012ffa60097fd2004be130025f098012f0fe009787f004b8780025c3c0012da700096d36004b4b90025a5c8012cb6a00965b5004b1040025881c012bcec0095e76004ad6f00256b78012ae460095723004a9b400254da00129f820094fc1004a6108025308401290fa009487d004a2638025131c0128214009410a0049ea20024f510012731000939880049afb8024d7d801264a6009325300497418024ba0c012558e0092ac6004939a80249cd401246d400923690048feb80247f5c012387a0091c3c0048c4600246230012298a00914c50048891002444880121b5c0090dae0048515802428ac0120d140090688004817600240bb0011fe90008ff480047dd10023ee84011f02a008f8150047a3a0023d1d0011e1c0008f0e000476948023b4a4011d33c008e99e00472fd002397e8011c4a6008e2530046f5e00237aec011b65c008db2e0046bd400235ea0011a7f6008d3fb004682d00234168011995e008ccad004649e002324f00118b32008c59900460fd002307e40117d4c008bea60045d930022ec980116f46008b7a30045a038022d01c0116116008b08b004568f0022b4780115346008a9a3004530880229844011450c008a2860044f7300227b9801136ea0089b750044bf700225fb8011290600894830044889802244480111b400088d9f004450b002228580110d16008868b004419f00220cf8010ff6e0087fb70043e1b8021f0d8010f1d800878ec0043aba0021d5d0010e438008721c004374f0021ba78010d6400086b2000433d480219ea4010c8640086432004306b00218358010baa60085d520042cdd002166e4010acac0085656004297b00214bd40109ef80084f7c0042469802123480108aa8008455400420f6802107ac0107cce0083e670041d958020eca80106f8a00837c50041a308020d184010622a008311500416cd8020b66c01054a40082a52004135f00209af8010468e00823470040ff600207fb001039040081c820040c9f002064f80102b9a00815cd0040936002049b00101e4e0080f2700405e080202f0401010ca0080865004027c002013e0010038200801c1003ff33801ff99c00ff67e007fb3f003fbe7801fdf3c00fe8ea007f475003f88e801fc47400fdbba007eddc003f52e801fa97400fce2e007e717003f1e9801f8f4c00fc0c8007e064003ecd4001f66a000facac007d656003e981801f4c0c00f9f52007cfa9003e634801f31a400f9224007c912003e2e0001f16fc00f8500007c280003dfa1001efd0400f7814007bc09003dc6b001ee35000f6ae2007b571003d900801ec80400f5d66007aeb3003d5b4001eada000f507c007a83e003d275001e93a800f437a007a1bc003cf30001e798000f361c0079b0e003cbe2801e5f1400f292c0079496003c8a4801e452000f1bde0078def003c55b801e2adc00f0ef00078778003c20c801e106400f01ac00780d6003bed8801df6c400ef53a0077a9d003bbad801ddd6800ee87c007743e003b880801dc40000edbba0076ddd003b55e801daaf400ecf38007679c003b246801d923400ec29c007614e003af19801d78cc00eb6020075b01003abec801d5f6400ea9020075481003a8a7001d453400e9c6c0074e36003a598001d2cc000e90020074801003a274801d13a400e7d8c0073ec60039dd2001cee8c00e70f6007387b0039ab0001cd58000e64a600732530039795001cbca800e58420072c210039475801ca3ac00e4b8c00725c60039140801c8a0400e3e940071f4a0038e17801c70bc00e322000719100038b13801c589c00e25e600712f300387f6001c3fb000e19f80070cfb00384e8801c274400e0d9000706c800381d1801c0e8c00e012600700930037ec1801bf60800df4f6006fa7b0037bb7801bddbc00de8b4006f45a003789a001bc4c800ddc58006ee2c00375a0001bad0000dd03c006e81e0037290801b948400dc458006e22c0036f8b001b7c5800db802006dc000036c71801b638800daba8006d5d30036973801b4b9c00d9f9e006cfcf0036663001b331800d9350006c9a8003634b001b1a5800d86ec006c376003603f001b01f400d7af2006bd790035d3e001ae9ec00d6f02006b7810035a33001ad19800d62cc006b1660035732801ab99400d56c2006ab61003542a001aa15000d4ad4006a56a0035139801a89c800d3ee60069f730034e33001a719800d330200699810034b3c001a59e000d274e00693a7003485d801a42ec00d1b760068dbb0034562001a2b0c00d0fac00687d50034266801a133400d03d800681ec0033f840019fc2000cf7f80067bfb0033c780019e3c000cec3c006761c00339900019cc8000ce094006704a00336a98019b54c00cd4ec0066a7600333d880199ec400cc99000664c800330ed0019876800cbe020065f000032e090019704800cb25e006592f0032b19801958c400ca692006534900328250019412400c9ada0064d6c003252d0019296800c8ee200647710032236001911b000c831e006418f0031f4d0018fa6800c775e0063baf0031c700018e38000c6c4a006362400319a18018cd0c00c609e006304f00316c90018b64800c55640062ab100313ec80189f6000c49a800624d400311020018881000c3e500061f280030e2c0018716000c332400619910030b6880185b4000c282800614140030896001844b000c1c9e0060e4e00305c200182e0800c114200608a100302e38018171800c060e006030700300258018012800bfad0005fd68002fd3e8017e9f400bef28005f794002fa5a8017d2d400be3ca005f1e4002f7830017bc1800bd86a005ec34002f4b28017a59400bcd32005e699002f0648017832400bbc0c005de05002ed9080176c8400bb0ea005d875002ead10017568400ba5c6005d2e2002e819801740c800b9ac4005cd61002e54180172a0c00b8f4c005c7a6002e25d001712e400b83d2005c1e8002df998016fccc00b78d4005bc6a002dcb08016e58400b6d5c005b6ae002d9eb0016cf5400b61ea005b0f5002d7288016b94400b570a005ab84002d46b0016a35400b4c52005a629002d1ba80168dd400b4154005a0aa002cefe801677f400b36aa0059b55002cc4a0016625000b2bdc00595ee002c99700164cb800b20b00059058002c6d10016368400b15c60058ae3002c41b801620d400b0ae40058572002c15100160a8800affd20057fe9002bead8015f56c00af5260057a93002bbf00015df8000aea54005752a002b9358015c9a800adf800056fc0002b67c8015b3e400ad4ee0056a76002b3ee00159f7000aca3a005651d002b13d801589e800abf7e0055fbf002ae860015743000ab4dc0055a6e002abe600155f3000aaa14005550a002a92e0015497000a9f9c0054fce002a68e8015347400a94f80054a7c002a3f280151f9400a8a6e0054537002a14100150a0800a7fa60053fd20029e8a0014f45000a74800053a3f0029bd30014de9800a6a22005351100299380014c9bc00a5fc20052fe100296918014b48c00a552a0052a9500294058014a02800a4af4005257a002916b80148b5c00a409400520490028ed7001476b800a360c0051b060028c2a0014615000a2b7600515bb002899e80144cf400a216400510b1002871e801438f000a173e0050b9f00284860014243000a0cc0005066000281ef80140f7c00a029000501480027f5e8013faf0009f836004fc1b0027cbf8013e5fc009edb8004f6dc0027a2a0013d150009e38a004f1c500277a98013bd4c009d9b6004ecdb002751d8013a8ec009cf4c004e7a6002728d8013946c009c576004e2bb00270128013808c009bb3c004dd9e0026d8680136c34009b10c004d8860026b0400135820009a71a004d38c00268838013441c0099d20004ce90002661c801330e00099388004c9c300263a400131d200098958004c4ac0026111001308840097f32004bf990025e888012f4400097520004ba900025bfe0012dff00096adc004b56e00259758012cbac00960a6004b05300256e90012b74800956ae004ab56002546e0012a3700094d0c004a68500250d4801286a40093e400049f200024e4f0012727800934320049a190024bd600125eb00092ab00049558002496b80124b5c00920c0004906000246fd801237e800917260048b930024498001224c00090d6e00486b700242260012113000903bc00481de0023fb70011fda8008fa200047d100023d560011eaac008f0a200478510023af88011d7c4008e71a004738d00238878011c43c008dd960046ecb00236278011b138008d3d800469eb00233d880119ec4008cab8004655c002318500118c28008c134004609a0022f18801178c4008b7940045bca0022ca700116538008adda00456ec0022a458011522c008a430004521800227ed00113f640089ade0044d6f002257d00112be4008910e004488600223118011188c00887a400443d200220b9001105c80087e5e0043f2e0021e770010f3b8008752c0043a960021c2c8010e1640086bae00435d700219b50010cda400862400043120002175b8010badc00858c20042c6000215068010a8340084f7600427bb00212c680109630008464c00423260021056001082b00083cc00041e600020dfc80106fe40083320004198f0020ba480105d200082a1a004150d002096080104b0400820c0004106000207218010390800817de0040bef00204c9001026480080e8c00407460020279801013cc008056a00402b3002002e80100174007fc2a003fe15001fdda800feed0007f2ea003f975001fb8e800fdc74007e9e6003f4f3001f95c000fcadc007e0cc003f066001f714000fb8a0007d802003ec01001f4de000fa6ec007cf14003e78a001f2a3800f951c007c60a003e305001f064000f8320007bd22003de91001ee2d800f716c007b428003da13001ebed000f5f68007ab40003d5a0001e9ab800f4d5c007a20a003d104001e761800f3b0800798f2003cc79001e51e000f28f0007901c003c80e001e2fb000f17d80078780003c3bf001e0c6000f062c0077eae003bf57001de9b000ef4d000775ee003baf7001dc76000ee3b00076d38003b69c001da38800ed1c4007646c003b236001d7fc000ebfdc0075b8e003adc6001d5d2800eae940075304003a981001d3a3000e9d180074a28003a512001d171000e8b880074178003a0bb001cf45000e7a2800738d20039c69001cd0e000e687000730440039821001cafc800e57e400727ca00393e5001c8da800e46d40071f2e0038f97001c6ba000e35d000716ac0038b55001c498800e24c40070e000038700001c264000e13200070534003829a001c04b800e025c006fd060037e83001be34800df1a0006f47c0037a3e001bc16800de0b4006ec18003760c001b9fa800dcfd4006e39400371c9001b7dc000dbee0006db440036da2001b5ce800dae70006d2bc003695e001b3af800d9d7c006ca7e003653e001b18d800d8c6c006c1fe00360ff001af7b800d7bdc006b98a0035cc4001ad5d000d6ae0006b15800358ac001ab46000d5a30006a90e0035487001a933800d499c006a0ce0035066001a724000d392000698480034c24001a505800d282c006901a003480d001a30e800d187400688300034417001a109800d084c006801200340090019efa800cf7d400677ce0033be70019cfb800ce7dc006700c00338060019af0000cd78000667ba00333dd00198ee800cc7740065f840032fc200196e7000cb73800657640032bb200194dc000ca6e00064f7c00327be00192ee000c976800647bc00323de00190e6000c87300063fb40031fda0018ef0800c778400637a80031bd40018cf0000c67800062fba00317dd0018aea800c575400627d400313e900188ed800c476c0061f9a0030fcd00186e3800c371c00617bc0030bdd00184ed800c27680060fa000307d000182e5800c172c00607c600303e30018116000c08b0006006e00300370017f16000bf8b0005f88a002fc450017d27000be938005f0d4002f8690017b2d000bd968005e8d2002f4680017947000bca38005e156002f0a9001775e000bbae8005d9a0002ecd00017569000bab48005d1c4002e8e20017380000b9c00005ca2e002e5150017192000b8c90005c23e002e11f0016fa3000b7d18005baae002dd570016db9000b6dc8005b31c002d98d0016bca000b5e50005ab52002d5a800169d8800b4ec4005a368002d1b400167f7000b3fb80059c12002ce09001660f800b307c005943c002ca1e0016425000b21280058c9c002c64d0016237000b11b800584ee002c2770016046000b02300057d94002bec80015e6e000af370005762e002bb160015ca4800ae5200056ee2002b76f0015acd800ad66c00567b0002b3d800158ff800ac7fc0056058002b02b001571d800ab8ec00558a6002ac530015543000aaa140055158002a8ac0015364800a9b240054a08002a504001518f000a8c78005426c002a1360014fa8000a7d400053b020029d800014dd4000a6ea000533ec00299f60014c0f800a607c0052cb6002965b0014a50000a5280005257e00292bf001487b000a43d80051e380028f1c00146a3800a351c00516d80028b6c00144d4800a26a40050f9600287c80014308800a184000508aa0028455001413d800a09ec005014000280a00013f6f8009fb7c004fa080027d040013d9c8009ece0004f2d200279680013bc88009de44004eb9800275cb0013a038009d01c004e4a0002725000138468009c234004dd6c0026eb600136838009b41c004d6640026b3200134bb0009a5d8004cf5e00267af00132ff000997f8004c87a002643d001314400098a20004c18200260c10012f8c00097c60004bac20025d610012dd280096e94004b3c800259e40012c16000960ac004ad14002568a0012a5b000952d8004a5e800252f200128a6000945300049f4e0024fa700126f4000937a000498620024c31001254880092a4400491d800248ec001239f00091cf40048b2e002459700121e780090f3c004841e002420f0012024800901240047d440023ea20011e718008f38c00476500023b280011cca0008e64c0046fa400237d10011b110008d88800468f8002347c00119670008cb380046208002310300117b38008bd9c0045b4c0022da500116048008b02400454ce0022a6700114588008a2c40044e0e002270700112b100089588004477800223bc00111100008888000440ec00220760010f6f80087b7c0043a620021d310010dc800086e3c00434040021a020010c35000861a80042d8e00216c70010a96800854b40042716002138900108f28008479400420900021048001075600083aac0041a2a0020d1500105c000082e0000413d800209ec00104280008213c0040d5600206ab001028c8008146400406ea002037500100f38008079c00400a80020052000ff5e8007faec003fa4c001fd26000fdc48007ee24003f40e001fa07000fc390007e1c4003edcc001f6e5000faa68007d534003e770001f3b7000f9268007c934003e188001f0c3000f79b0007bcd4003db5c001edae000f6120007b090003d514001ea89000f4788007a3c4003cebc001e75e000f2ed00079764003c8aa001e455000f15700078ab8003c22c001e114000efc480077e24003bbf6001ddfb000ee2900077148003b5cc001dae6000ecae80076570003afbc001d7de000eb2800075940003a9a6001d4d3000e9a880074d40003a398001d1cb000e825000741240039d9a001cecc000e69a000734d00039754001cbaa000e519800728cc0039144001c8a0000e38f00071c740038b58001c5ac000e217800710bc0038564001c2b2000e0a4800705240037fb4001bfda000df250006f928003799e001bccf000dda90006ed4800373d4001b9ea000dc4c8006e2640036e40001b720000dad20006d68c0036836001b41b000d9500006ca7c0036244001b122000d7da8006bed40035c72001ae39000d6668006b33400356c2001ab60000d4fc0006a7e00035126001a893000d38c80069c5c0034b4c001a5a6000d21f000690f800345c6001a2e3000d0bd800685ec0033fda0019fed000cf3f800679fc0033a500019d27000cde500066f2800334a60019a53000cc77800663bc0032f0e0019786000cb0e00065870003296e00194b7000c9b380064d9c00324100019208000c84c800642640031e500018f26000c6eb0006375800318dc0018c6e000c58300062c18003136c00189b6000c433000621980030de200186f1000c2bd800615ec0030854001842a000c16000060afc00302ac0018155000bff40005ffa0002fd040017e82000be908005f480002f7760017bbb000bd360005e9b0002f2200017910000bbdf0005def8002ecba001765d000ba860005d430002e78800173c4000b9390005c9c4002e2220017111000b7d68005beb4002dcba0016e5c000b6858005b428002d74a0016ba5000b5220005a910002d1d200168e9000b3dd80059eec002cce40016672000b299800594c8002c7dc00163ed000b14c00058a60002c28c0016146000aff780057fbc002bd560015eab000aeab00057558002b8200015c10000ad6a00056b50002b30a0015984000ac18000560c0002adde00156ef000aacd8005566c002a8c20015461000a98d00054c64002a3a800151d3000a849000542480029eb20014f58000a7040005381c00299900014cc8000a5bd00052de800294660014a32000a486000524280028f6800147b4000a336000519b00028a680014534000a1f900050fc8002855800142ab000a0ba800505d400280ac00140560009f958004fcac0027be40013df10009e648004f32400276f60013b7b0009d1a0004e8d000271e400138f20009bdf0004deec0026cf000136780009aa10004d508002683c001341e00099720004cb8c002636600131b3000983b0004c1d80025e9a0012f4d00097100004b88000259c80012ce400095e08004af0400255100012a8800094af0004a578002504e0012826000937b80049bdc0024baa00125d5000924d0004926800246fe001237f000913b800489dc00242ba001215d0009006800480340023dd20011ee90008ed7000476b8002393a0011c9d0008dbb80046ddc00234b60011a5b0008ca1000465040023042001181f0008b7a00045bd00022bb800115dc0008a5f000452f8002272a00113950008938000449bc002229a001114d000880b8004405c0021df00010ef800086e88004374000219660010cb300085ca80042e5400214cc0010a6500084a90004254800210640010831000838100041c080020bd400105ea000826e00041370002075e00103af000814e80040a7400202ea0010175000802680040134001fe5e000ff2f0007f058003f82c001f9da000fcec0007dea8003ef54001f546000faa20007cc48003e624001f112000f8890007bbf8003ddfc001ecd8000f66c0007aaf0003d578001e88a000f44500079a00003cd00001e42a000f215000787f8003c3fc001dfd6000efeb00077790003bbc8001dbc4000ede2000766e8003b374001d7a2000ebd100075608003ab04001d366000e9b300074548003a2a4001cf3a000e79d000735180039a8c001cb18000e58c000723e000391f0001c6fc000e37d000713b000389d8001c2e4000e172000702c80038164001be94000df4a0006f2480037924001ba94000dd4a0006e2400037120001b670000db380006d16000368b0001b242000d9200006c0d8003606c001ae36000d71a0006b0b00035858001aa5a000d52d0006a1180035088001a64e000d327000691280034894001a276000d13b0006813000340980019e44000cf220006710800338800019a3e000cd1f000661b000330d8001968c000cb45000652f8003297c00192dc000c96e0006439000321c80018ed8000c76c000633b000319d80018ad0000c56800062330003119800186da000c36d000613f000309f80018324000c19200060538003029c0017f6a000bfb50005f650002fb280017bc4000bde10005e778002f3bc00177ec000bbf60005d7f8002ebfc0017420000ba100005c9c0002e4e0001709e000b84e0005bae0002dd6c0016cbe000b65f0005ab98002d5c80016918000b48a00059d00002ce80001655e000b2af00058e68002c73000161ca000b0e400058008002c0040015e1c000af0e000570e8002b8740015a84000ad4200056340002b1a000156f6000ab7a00055470002aa380015372000a9b900054660002a3300014fca000a7e4000537f00029bf40014c3c000a61e000529f000294f800148c4000a46200051c880028e400014584000a2c200050f38002879c0014226000a112000501c800280e40013ec60009f630004f4100027a040013b460009da30004e618002730c00137ea0009bf50004d9480026ca400134bc0009a5e0004cbd800265ec001316c00098b50004bec80025f640012df400096fa0004b0c0002585c0012a9e000954f0004a3d800251ec001276200093b1000497700024bb80012446000922300048aa80024554001212c000909600047e880023f440011dfe0008eff000470d000238680011aa60008d53000463f800231fc00117560008bab000457000022b80001144a0008a2500044b100022588001113c000889d00043e880021f440010de200086f0000431b000218d80010afe000857e0004259000212c800107ce00083e7000418f00020c7800104bc000825d00040d30002069800101ae00080d70004014000200a0000fec80007f630003f460001fa2c000fbb00007dd60003e888001f444000f8ac0007c560003dca8001ee54000f5c40007ae20003d0e8001e874000f2b200079590003c510001e288000eff600077fb0003b9c8001dce4000ece200076710003ad98001d6c8000e9d600074eb0003a1c8001d0d8000e6f4000737a00039648001cb24000e426000721300038a98001c54c000e12e000709700037f58001bfac000de6e0006f3700037390001b9c8000db6e0006db6000367c0001b3e0000d8860006c4300035cb8001ae5c000d5c40006ae200035198001a8cc000d2e80006974000346a8001a350000d05a000682b00033bf80019dfc000cda800066d400033138001989c000cad8000656c000326280019314000c828000641400031b480018da4000c59600062cb000311080018884000c3000006180000306480018324000c04a00060250002fbd80017de8000bdaa0005ed50002f1c000178dc000bb160005d8b0002e738001739c000b89e0005c4f0002dd580016eac000b5f60005afb0002d34800169a4000b3a600059d30002c98800164c4000b114000588a0002bf380015f9c000ae8a00057450002b4800015a40000abee00055f70002aae80015574000a98200054c10002a18800150c4000a7240005392000297e00014bf0000a4b4000525900028d9000146c8000a2400005120000283f000141f80009fdc0004fed00027ac00013d600009d700004eb80002719000138c40009b480004da4000268a0001345000099060004c8300025f180012f8c00096a20004b50000256180012b0c00094660004a3300024c680012630000921000049080002445000122280008ffa00047fc00023ba80011dd40008dc400046e200023278001193c0008b9a00045cd00022a78001153c000898000044c00002215800110ac000873a000439d000218680010c340008518000428c00020fc800107e400082d6000416b00020718001038c00080a800040540001fe70000ff380007e980003f4c0001f5a8000fad00007c620003e300001ed30000f6940007a540003d2a0001e530000f294000784c0003c260001dd68000eeb4000766a0003b350001d598000eacc000746e0003a370001cd90000e6c40007276000393b0001c5b8000e2dc000707e000383f0001bde8000def40006e7200037390001b588000dac40006c6000036300001adc0000d6d80006a7000035380001a658000d32c00068ac000345600019ee8000cf7400066a40003352000196d0000cb6800064c4000326200018f38000c79c00062dc000316e000187d8000c3ec0006106000308300018048000c0240005f2e0002f9600017938000bc9c0005d500002ea8000171a0000b8d00005b920002dc900016ad0000b56400059ea0002cf5000163f0000b1f800058340002c1a00015d28000ae9400056700002b3800015668000ab3400054c80002a6400015030000a818000534600029a1000149e0000a4f0000519c00028ce000142f0000a1780004fee00027f700013c800009e400004e440002721000135b80009adc0004ca0000265000012f2800097940004b0a0002585000128a80009454000496200024b100012288000914000047d000023e700011c080008e0400046400002320000116180008b0800044ac0002254000110200008810000435200021a900010a50000852800041ca00020e5000104200008210000405200020290000fde00007ef00003eca0001f650000f7f00007bf40003d6c0001eb60000f2c800079640003c080001e030000ed38000769c0003aa00001d500000e7e000073f000039460001ca30000e2b00007154000380c0001c050000dd400006e9c00036920001b490000d7880006bc400035360001a9b0000d1d000068e400033d200019e90000cc800006640000328600019430000c78800063c0000313a000189c0000c278000613c000300a00018050000bd880005ec40002ed000017670000b8f80005c7c0002d9e00016cf0000b4500005a280002c80000163f0000afa800057d40002b6000015b00000aae800055740002a1c000150e0000a5d000052e800028d4000146a0000a0d8000506800027b600013da00009c900004e48000269a000134d000098100004c08000257400012ba000093b000049d80002472000123900008fb800047dc000236a00011b500008ba000045d00002258000112c0000874000043a00002136000109b000082e8000416c000203a000101d00007ef00003f780001f3c0000f9e00007b100003d880001e380000f1c000077180003b8c0001d4c0000ea60000731000039880001c4e0000e2600006f7000037b80001b540000da800006b5800035ac0001a620000d31000067b000033d4000197a0000cbd000063f800031fc00018a20000c51000060f8000307c00017c80000be400005d380002e9c00016de0000b6f000059e80002cf000015fc0000afe000056400002b20000151e0000a8f000053300002994000146a0000a3500005010000280400013a000009cf00004d18000268c00012e8000097400004a000002500000122600009130000474000023a0000116600008b300004420000221000010b400008590000417800020bc0001010000080800003e880001f440000f4800007a400003b880001dc40000e7c000073d000038580001c280000dda00006ed000036600001b300000d4000006a0000033d000019e80000ca200006510000316000018b00000c0c000060600002ef8000177c0000b7c00005be00002cc000016600000ae6000057300002a8800015440000a56000052b00002848000142400009c800004e3000026280001314000094200004a1000023e000011f000008b6000045b000021f800010fc000083a000041c00002010000100800007c600003e300001e680000f30000076400003b200001ca80000e5400006f4000037a00001af00000d78000067e000033f000019300000c9400006260000313000017d00000be800005bc00002de000016280000b14000055a00002ad000014700000a3800004ea0000274000012d00000968000049000002480000117000008b80000434000021a00001008000080400003d000001e700000eb00000754000037800001bc00000d4800006a4000031e000018f00000bc000005e000002ce000016700000a880000544000027e000013f0000099000004c40000244000012200000878000043c00001fe00000ff0000078000003c000001cc00000e6000006e00000370000019400000c9000005d000002e4000015800000ac000004f8000027c0000126000009300000438000021c00000f4000007a0000037800001bc00000d00000067000002f8000017c00000aa0000055000002680000134000008e0000047000001e000000f0000006400000320000015800000ac00000440000022000000e0000006c000002e0000017000000700000038000000c000000500000010000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def arg (i : ℕ) :=
  let w := (windows >>> (46*(i/2))) % 70368744177664
  let x := w % 17179869184 + i%2 * (w / 17179869184)
  (x+1-21000+40)/162
private def val (i : ℕ) := (counts >>> (29*i)) % 536870912
private def edge (j : ℕ) := j*400000
private def boundary := unpack 0xf835f003dcc4bc0f62bf003d499680f4215603cc72d40f217a403c449940f00e8103bc25500ee04bb03b401c00ebfc0203abdfc00e9f3c003a3bca40e7ea39039b932c0e5dfe703936c280e3d747038b4b500e1cd80038324440dfc4f5037aff540ddbc100372df400dbb351036ab9ac0d9a9a2036298200d7a1d1035a74140d598dc035252740d38ff8034a31680d1885a034210e80cf80140339edbc0cd770a0331c9540cb6e260329a6f40c96612032186ac0c75d7f031968240c55540031143e80c34d58030924a00c14510030102200bf3cdf02f8e2ec0bd350502f0c6180bb2e1102e8a8740b925d202e088700b71dd302d8696c0b5179402d04ec40b3108202c8373c0b10aaa02c01ad80af033f02b7fdb00acfbbb02afe43c0aaf5d302a7c8680a8ee5b029fabf00a6e6b802978cd00a4dfdc028f72940a2d9fb02875d300a0d3a2027f432409ecdb602772b4c09cc817026f136809ac0d50266f680098bb8c025ee180096b5040256c5f0094af18024eb018092a97f02469d88090a46f023e860808ea0240236746008c99c1022e5c6c08a947f022646180888e7b021e32b4086896c02161f1c084850b020e09940827fd30205f8a00807c2801fde78007e77b901f5d3d007c73db01edc6c407a6f3001e5b5500786b5101dda52007667cb01d5975007463d401cd88000725fee01c578fc0705c8001bd6ac406e596901b5613806c568e01ad543806a541101a549780685177019d42700664f56019539a80644dee018d341c0624c6301852b0c06049f4017d27a005e48fb01751ff405c4744016d1af005a46570165163c05845a9015d17c0056455f0155159405444d4014d143c052445d0145130c050449c013d102404e445f0135134404c44c1012d167c04a467501251e640484803011d218004649bc01152ae40444b15010d318c0424cc2010535d80404eb100fd416003e51bc00f54e1803c555c00ed5d6403a586a00e568f00385c6a00dd79200365ff400d5880003463a800cd9c7403269b400c5b2a00306f4d00bdc79802e742000b5df5002c7b8700adfc2802a836700a61b4802889f6009e3d1c026931700965c6c0249be0008e8548022a5f20086ad04020b117007ed81801ebb840077080001cc85b006f3bf001ad5e400677140018e42c005faeb0016f38c0057f0f00150458005036340131781004883a00112b1a0040db4400f4269003938fc00d5a9100319f3800b7567002a126000993f2002291ac007b717001b2ccc005df0d0013c138004002f000c341400214870004559c0000000 30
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

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H4 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H4
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.windows,
      Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.table121]
  intro i hi e he
  have f : LaneSieve.pos 248 = 5588 := by decide +kernel
  have h := LaneSieve.compiled.2 (2*i+e) (by omega)
  simp only [LaneSieve.arg, show (2*i+e)/2=i by omega,show (2*i+e)%2=e by omega] at h
  exact h
