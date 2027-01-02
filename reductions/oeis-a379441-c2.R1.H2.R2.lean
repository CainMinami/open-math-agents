import OMAReductions.R_oeis_a379441_c2_R1
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Reduction oeis-a379441-c2.R1.H2.R2: splits the p = 3 matching bound into four standalone bounds:
--   H1: base upper bound I(K, L, 0) ≤ 100
--   H2: small/special cases with t = 0, K ≤ 500
--   H3: small cofactor cases with 0 < t ≤ 34
--   H4: large cases K > 500 (including the sharpened k ≤ 18 bound)
-- Source: OEIS A379441, conjecture of Scott R. Shannon (Dec 2024), https://oeis.org/A379441
-- Source: Statement correction oeis-a379441-c2 (Credit: Sudharsan Rajendiran)
-- Source: Reduction oeis-a379441.R1 by @perturbedmuffin (PR #155880), step H1 by @mkahugu (radical witness also by @ANaka)
-- Source: Concentration argument adapted from @ilpoli (desk notes #2390656-#2390663),
--   @ddanila (PR #277639), and @cngilliland (PR #307735)
-- Source: Reduction oeis-a379441.R1.H3.R3 and Matching.md / Reverse.md / Local.md strategy
--   by @Valdemar1703 (PR #393605, commit 9ecd7e44a692816a30e96937ac64826d50045bd6)
-- Source: Analytic/kernel envelope helpers following PR #396188 (oeis-a379441.R1.H3.R3.H3)

namespace OMA.R_oeis_a379441_c2_R1_H2_R2

def H1 : Prop := let A (n:ℕ):ℝ:=∏ q∈n.primeFactors,((q:ℝ)+1)/q;let sfc (m k:ℕ):Finset ℕ:=(Finset.Ico 1 k).filter fun j=>Squarefree j∧Nat.Coprime j m;let b (z:ℝ):ℝ:=if z<3/7 then 0 else if z≤7/3 then (1-3/7*z)/(40/49) else 1;let I (K:ℕ) (L:Finset ℕ) (k:ℕ):ℝ:=∑ R∈K.divisors.filter (fun R=>∀ q∈L,q∣R),let u:=K/R;∑ s∈(sfc (3*K) (⌊(u:ℝ)/(9/7*R)⌋₊+1)).filter (fun s=>k≤9*R^2*s),2194/1000*A (R*s)*b ((u:ℝ)/(3*R*s:ℕ))/u;∀ K L,0<K→Squarefree K→¬3∣K→L⊆K.primeFactors→I K L 0≤100

def H2 : Prop := let A (n:ℕ):ℝ:=∏ q∈n.primeFactors,((q:ℝ)+1)/q;let sfc (m k:ℕ):Finset ℕ:=(Finset.Ico 1 k).filter fun j=>Squarefree j∧Nat.Coprime j m;let b (z:ℝ):ℝ:=if z<3/7 then 0 else if z≤7/3 then (1-3/7*z)/(40/49) else 1;let I (K:ℕ) (L:Finset ℕ) (k:ℕ):ℝ:=∑ R∈K.divisors.filter (fun R=>∀ q∈L,q∣R),let u:=K/R;∑ s∈(sfc (3*K) (⌊(u:ℝ)/(9/7*R)⌋₊+1)).filter (fun s=>k≤9*R^2*s),2194/1000*A (R*s)*b ((u:ℝ)/(3*R*s:ℕ))/u;let S (K k:ℕ):ℝ:=2194/1000*A K*∑ j∈sfc (3*K) k,b ((j:ℝ)/(3*K:ℕ))/j;let vK (K k:ℕ):Prop:=0<k∧∀ q:ℕ,q.Prime→q=3∨q∣K→¬q∣k∨q^2∣k∧¬q^3∣k;∀ K L k,0<K→Squarefree K→¬3∣K→L⊆K.primeFactors→vK K k→K≤34∧L.Nonempty∨K∈[35,37,41,47,65,67,70,73,74,130,131,185,215,355,370]∨L=∅∧35≤K∧K≤500∧K∉[35,37,41,47,65,67,70,73,74,130,131,185,215,355,370]→1/10000≤S K k-I K L k-Real.log ((k:ℝ)/(3*K:ℕ))+(-(if (if 3∣k then k/9 else k)∈[1,2] then (260:ℤ) else 0)+(([(2,2,5,170),(2,2,11,100),(26,2,11,30),(35,5,43,70),(65,5,71,110),(130,2,37,85),(130,5,37,85),(130,10,37,85)]:List _).map fun r=>(if K=r.1∧(∏ q∈L,q)=r.2.1∧r.2.2.1<k then (r.2.2.2:ℤ) else 0)-(if K=r.2.1*r.2.2.1∧(∏ q∈L,q)∣r.2.1∧(r.1≠2∨(∏ q∈L,q)=r.2.1)∧k≤9*r.2.1*r.1 then r.2.2.2 else 0)).sum+(if L=∅ then (([(13,37,65),(19,23,40),(19,29,35),(19,31,75),(22,47,30),(26,37,65),(35,41,215),(65,67,180),(70,73,175),(130,131,105)]:List _).map fun r=>(if K=r.1∧r.2.1<k then (r.2.2:ℤ) else 0)-(if K=r.2.1∧k≤9*r.1 then r.2.2 else 0)).sum else 0):ℤ)/1000

def H3 : Prop := let A (n:ℕ):ℝ:=∏ q∈n.primeFactors,((q:ℝ)+1)/q;let sfc (m k:ℕ):Finset ℕ:=(Finset.Ico 1 k).filter fun j=>Squarefree j∧Nat.Coprime j m;let b (z:ℝ):ℝ:=if z<3/7 then 0 else if z≤7/3 then (1-3/7*z)/(40/49) else 1;let I (K:ℕ) (L:Finset ℕ) (k:ℕ):ℝ:=∑ R∈K.divisors.filter (fun R=>∀ q∈L,q∣R),let u:=K/R;∑ s∈(sfc (3*K) (⌊(u:ℝ)/(9/7*R)⌋₊+1)).filter (fun s=>k≤9*R^2*s),2194/1000*A (R*s)*b ((u:ℝ)/(3*R*s:ℕ))/u;let S (K k:ℕ):ℝ:=2194/1000*A K*∑ j∈sfc (3*K) k,b ((j:ℝ)/(3*K:ℕ))/j;let vK (K k:ℕ):Prop:=0<k∧∀ q:ℕ,q.Prime→q=3∨q∣K→¬q∣k∨q^2∣k∧¬q^3∣k;∀ t K L k,0<K→Squarefree K→¬3∣K→L⊆K.primeFactors→vK K k→0<t→t≤34→¬3∣t→(∏ q∈t.primeFactors,q)=K→(∀ q,q∈L↔q∈K.primeFactors∧q^2∣t)→let d:=t/K;let b0:=if 3∣k then k/9 else k;let pL:=∏ q∈L,q;1/10000≤S K k-I K L k-Real.log ((k:ℝ)/(3*K:ℕ))+((if t=2 then (260:ℤ) else 0)-(if d*b0=2 then 260 else 0)-(if t=2∧7<d*k then 150 else 0)+(if t=7∧d*k≤18 then 150 else 0)+(([(2,1,140),(2,4,270)]:List _).map fun r=>(if t=r.1∧r.2.1≤d*k then (r.2.2:ℤ) else 0)-(if t=r.2.1 then r.2.2 else 0)).sum+(([(1,5,86),(1,7,151),(2,4,113),(4,8,206),(4,10,46),(4,14,62),(4,22,62),(4,26,62),(7,26,4),(7,29,4),(7,31,4),(7,34,4),(8,16,29),(10,7,13),(11,7,18),(11,14,22),(13,7,16),(13,14,19),(17,7,33),(17,10,20),(17,11,16),(17,13,18),(17,14,37),(19,7,25),(19,10,12),(19,13,10),(19,14,29)]:List _).map fun r=>(if t=r.1∧r.2.1<d*k then (r.2.2:ℤ) else 0)-(if t=r.2.1∧d*k≤9*r.1 then r.2.2 else 0)).sum+(([(2,2,5,170),(2,2,11,100),(26,2,11,30)]:List _).map fun r=>(if K=r.1∧pL=r.2.1∧(r.1≠2∨8≤t)∧r.2.2.1<k then (r.2.2.2:ℤ) else 0)-(if K=r.2.1*r.2.2.1∧pL∣r.2.1∧(r.1≠2∨pL=r.2.1)∧k≤9*r.2.1*r.1 then r.2.2.2 else 0)).sum+(if L=∅ then (([(13,37,65),(19,23,40),(19,29,35),(19,31,75),(22,47,30),(26,37,65)]:List _).map fun r=>(if t=r.1∧r.2.1<k then (r.2.2:ℤ) else 0)-(if t=r.2.1∧k≤9*r.1 then r.2.2 else 0)).sum else 0):ℤ)/1000

def H4 : Prop := let A (n:ℕ):ℝ:=∏ q∈n.primeFactors,((q:ℝ)+1)/q;let sfc (m k:ℕ):Finset ℕ:=(Finset.Ico 1 k).filter fun j=>Squarefree j∧Nat.Coprime j m;let b (z:ℝ):ℝ:=if z<3/7 then 0 else if z≤7/3 then (1-3/7*z)/(40/49) else 1;let I (K:ℕ) (L:Finset ℕ) (k:ℕ):ℝ:=∑ R∈K.divisors.filter (fun R=>∀ q∈L,q∣R),let u:=K/R;∑ s∈(sfc (3*K) (⌊(u:ℝ)/(9/7*R)⌋₊+1)).filter (fun s=>k≤9*R^2*s),2194/1000*A (R*s)*b ((u:ℝ)/(3*R*s:ℕ))/u;let S (K k:ℕ):ℝ:=2194/1000*A K*∑ j∈sfc (3*K) k,b ((j:ℝ)/(3*K:ℕ))/j;let vK (K k:ℕ):Prop:=0<k∧∀ q:ℕ,q.Prime→q=3∨q∣K→¬q∣k∨q^2∣k∧¬q^3∣k;∀ K L k,500<K→Squarefree K→¬3∣K→L⊆K.primeFactors→vK K k→1/1000≤S K k-I K L k-Real.log ((k:ℝ)/(3*K:ℕ))∧(k≤18→261/1000≤S K k-I K L k-Real.log ((k:ℝ)/(3*K:ℕ)))

open scoped BigOperators
open Finset Nat

private lemma sum_list_map_finset_sum_top {α : Type} (L : List α) (S : Finset ℕ) (g : α → ℕ → ℝ) :
    ∑ y ∈ S, (L.map fun r => g r y).sum = (L.map fun r => ∑ y ∈ S, g r y).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private lemma vpAuxGo_spec_top {q : ℕ} (hq : q.Prime) :
    ∀ f x c, 0 < x → x < q ^ f →
      (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ c => c)
        (fun _ ih x c => if x % q = 0 then ih (x / q) (c + 1) else c) f x c) =
      c + x.factorization q
  | 0, x, c, hx, hlt => by simp at hlt; omega
  | f + 1, x, c, hx, hlt => by
    dsimp only; split_ifs with hd
    · have hqd : q ∣ x := Nat.dvd_of_mod_eq_zero hd
      have hdiv_pos : 0 < x / q := Nat.div_pos (Nat.le_of_dvd hx hqd) hq.pos
      have hdiv_lt : x / q < q ^ f := by
        rw [Nat.div_lt_iff_lt_mul hq.pos]; simpa [pow_succ] using hlt
      rw [vpAuxGo_spec_top hq f (x / q) (c + 1) hdiv_pos hdiv_lt]
      have hfac : x.factorization q = (x / q).factorization q + 1 := by
        conv_lhs => rw [← Nat.mul_div_cancel' hqd]
        rw [Nat.factorization_mul hq.ne_zero hdiv_pos.ne', Finsupp.add_apply, hq.factorization_self]; omega
      rw [hfac]; omega
    · rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ q ∣ x)]; omega

private lemma list_map_sub_sum_top {α : Type} (l : List α) (f1 f2 : α → ℝ) :
    (l.map fun r => f1 r - f2 r).sum = (l.map f1).sum - (l.map f2).sum := by
  induction l with | nil => simp | cons x xs ih => simp [ih]; ring

private lemma list_map_if_zero_top {α : Type} (l : List α) (P : α → Prop)
    [DecidablePred P] (v : α → ℝ) (h : ∀ r ∈ l, ¬ P r) :
    (l.map fun r => if P r then v r else 0).sum = 0 :=
  List.sum_eq_zero fun x hx => by
    simp only [List.mem_map] at hx; obtain ⟨r, hr, rfl⟩ := hx; exact if_neg (h r hr)

private lemma list_map_if_congr_top {α : Type} (l : List α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (v : α → ℝ) (h : ∀ r ∈ l, P r ↔ Q r) :
    (l.map fun r => if P r then v r else 0).sum = (l.map fun r => if Q r then v r else 0).sum := by
  congr 1; exact List.map_congr_left fun r hr => by
    by_cases hp : P r
    · rw [if_pos hp, if_pos ((h r hr).mp hp)]
    · rw [if_neg hp, if_neg (mt (h r hr).mpr hp)]

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a379441_c2_R1.H2 := by
  intro hh1 hh2 hh3 hh4
  let Adm (h m : ℕ) : Prop :=
    0 < m ∧ Nat.gcd m h ≠ 1 ∧
      ∀ p ∈ h.primeFactors, ((m.factorization p : ℤ) - h.factorization p).natAbs = 1
  let rad (n : ℕ) : ℕ := ∏ q ∈ n.primeFactors, q
  let D (h : ℕ) : ℕ := h / rad h
  let cofp (p h : ℕ) : ℕ := h / p ^ h.factorization p
  let Afunc (n : ℕ) : ℝ := ∏ q ∈ n.primeFactors, (((q : ℝ) + 1) / (q : ℝ))
  let sfc (m k : ℕ) : Finset ℕ := (Ico 1 k).filter fun j => Squarefree j ∧ Nat.Coprime j m
  let Lset (p h : ℕ) : Finset ℕ := (rad (cofp p h)).primeFactors.filter fun q => 2 ≤ h.factorization q
  have fac_pos_of_mem {n q : ℕ} (hq : q ∈ n.primeFactors) : 0 < n.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hq))
  have fac_zero_of_not_mem {n q : ℕ} (hq : q ∉ n.primeFactors) : n.factorization q = 0 := by
    by_contra hnz; exact hq (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hnz)
  have mem_pf_of_fac_pos {n q : ℕ} (h : 0 < n.factorization q) : q ∈ n.primeFactors := by
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h.ne'
  have pos_of_fac_pos {n q : ℕ} (h : 0 < n.factorization q) : 0 < n := by
    by_contra h0; push Not at h0; simp [Nat.eq_zero_of_le_zero h0] at h
  have rad_pos (n : ℕ) : 0 < rad n :=
    Finset.prod_pos fun _ hq => (Nat.prime_of_mem_primeFactors hq).pos
  have rad_dvd (n : ℕ) : rad n ∣ n := by
    by_cases hn : n = 0
    · simp [hn]
    · calc rad n = ∏ q ∈ n.primeFactors, q ^ 1 := by simp [rad]
        _ ∣ ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
          Finset.prod_dvd_prod_of_dvd _ _ fun q hq => Nat.pow_dvd_pow q (fac_pos_of_mem hq)
        _ = n := by simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn
  have D_mul_rad (n : ℕ) : D n * rad n = n := Nat.div_mul_cancel (rad_dvd n)
  have rad_primeFactors (n : ℕ) : (rad n).primeFactors = n.primeFactors := by
    ext q; simp only [rad, Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨hq, hd, _⟩
      obtain ⟨r, hr, hqr⟩ := hq.prime.exists_mem_finset_dvd hd
      have hqr_eq : q = r := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hr)).mp hqr
      subst hqr_eq
      exact Nat.mem_primeFactors.mp hr
    · intro hq; exact ⟨hq.1, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr hq), (rad_pos n).ne'⟩
  have rad_squarefree (n : ℕ) : Squarefree (rad n) := by
    rw [Nat.squarefree_iff_factorization_le_one (rad_pos n).ne']
    intro q
    by_cases hq : q ∈ n.primeFactors
    · have hp := Nat.prime_of_mem_primeFactors hq
      have hd : rad n = q * ∏ r ∈ n.primeFactors.erase q, r :=
        (Finset.mul_prod_erase n.primeFactors id hq).symm
      have hnd : ¬ q ∣ ∏ r ∈ n.primeFactors.erase q, r := fun hdiv => by
        obtain ⟨r, hr, hqr⟩ := hp.prime.exists_mem_finset_dvd hdiv
        exact (Finset.ne_of_mem_erase hr)
          ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr))).mp hqr).symm
      have hne : (∏ r ∈ n.primeFactors.erase q, r) ≠ 0 :=
        (Finset.prod_pos fun _ hr => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).pos).ne'
      rw [hd, Nat.factorization_mul hp.ne_zero hne, Finsupp.add_apply,
        hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnd]
    · have := fac_zero_of_not_mem (by rwa [rad_primeFactors]); omega
  have rad_factorization (n q : ℕ) :
      (rad n).factorization q = if q ∈ n.primeFactors then 1 else 0 := by
    by_cases hq : q ∈ n.primeFactors
    · simp only [hq, ↓reduceIte]
      have h1 := (Nat.squarefree_iff_factorization_le_one (rad_pos n).ne').mp (rad_squarefree n) q
      have h2 := fac_pos_of_mem (show q ∈ (rad n).primeFactors by rwa [rad_primeFactors]); omega
    · simp only [hq, ↓reduceIte]; exact fac_zero_of_not_mem (by rwa [rad_primeFactors])
  have D_pos_of_pos {h : ℕ} (hh : 0 < h) : 0 < D h :=
    Nat.div_pos (Nat.le_of_dvd hh (rad_dvd h)) (rad_pos h)
  have D_factorization {h q : ℕ} (hh : h ≠ 0) :
      (D h).factorization q = h.factorization q - 1 := by
    have h1 : h.factorization q = (D h).factorization q + (rad h).factorization q := by
      have := Nat.factorization_mul (D_pos_of_pos (Nat.pos_of_ne_zero hh)).ne' (rad_pos h).ne'
      rw [D_mul_rad] at this; exact congrArg (fun f : ℕ →₀ ℕ => f q) this
    rw [rad_factorization] at h1
    by_cases hq : q ∈ h.primeFactors
    · simp [hq] at h1; omega
    · simp [hq] at h1; have := fac_zero_of_not_mem hq; omega
  have rad_mul_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
      rad (a * b) = rad a * rad b := by
    simp only [rad]; rw [Nat.primeFactors_mul ha.ne' hb.ne', Finset.prod_union hcop.disjoint_primeFactors]
  have rad_pow {q e : ℕ} (hq : q.Prime) (he : 0 < e) : rad (q ^ e) = q := by
    simp [rad, Nat.primeFactors_pow q he.ne', hq.primeFactors]
  have rad_eq_of_sqfree {n : ℕ} (hn : 0 < n) (hsf : Squarefree n) : rad n = n := by
    apply Nat.eq_of_factorization_eq (rad_pos n).ne' hn.ne'
    intro q; rw [rad_factorization]
    by_cases hq : q ∈ n.primeFactors
    · simp [hq]
      have := (Nat.squarefree_iff_factorization_le_one hn.ne').mp hsf q
      have := fac_pos_of_mem hq; omega
    · simp [hq, fac_zero_of_not_mem hq]
  have cofp_spec {p h : ℕ} (hp : p.Prime) (hh : 0 < h) :
      h = p ^ h.factorization p * cofp p h ∧ 0 < cofp p h ∧ ¬ p ∣ cofp p h := by
    have heq : p ^ h.factorization p * cofp p h = h := Nat.mul_div_cancel' (Nat.ordProj_dvd h p)
    have hcpos : 0 < cofp p h := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at heq; omega
    have hppow : p ^ h.factorization p ≠ 0 := (pow_pos hp.pos _).ne'
    refine ⟨heq.symm, hcpos, fun hd => ?_⟩
    have h1 : h.factorization p = h.factorization p + (cofp p h).factorization p := by
      have hm := Nat.factorization_mul hppow hcpos.ne'
      rw [heq] at hm
      simpa [hp.factorization_pow] using congrArg (fun f : ℕ →₀ ℕ => f p) hm
    have := fac_pos_of_mem (Nat.mem_primeFactors.mpr ⟨hp, hd, hcpos.ne'⟩); omega
  have cofp_factorization {p h q : ℕ} (hp : p.Prime) (hh : 0 < h) :
      (cofp p h).factorization q = if q = p then 0 else h.factorization q := by
    obtain ⟨heq, hcpos, _⟩ := cofp_spec hp hh
    have hppow : p ^ h.factorization p ≠ 0 := (pow_pos hp.pos _).ne'
    have h1 : h.factorization q = (p ^ h.factorization p).factorization q + (cofp p h).factorization q := by
      have hm := Nat.factorization_mul hppow hcpos.ne'
      rw [← heq] at hm; exact congrArg (fun f : ℕ →₀ ℕ => f q) hm
    rw [hp.factorization_pow] at h1
    by_cases hqp : q = p
    · subst hqp; simp at h1 ⊢; omega
    · simp [hqp] at h1 ⊢; exact h1.symm
  have rad_eq_p_mul_rad_cofp {p h : ℕ} (hp : p.Prime) (hh : 0 < h) (hpe : 1 ≤ h.factorization p) :
      rad h = p * rad (cofp p h) := by
    obtain ⟨heq, hcpos, hnd⟩ := cofp_spec hp hh
    conv_lhs => rw [heq]
    rw [rad_mul_coprime (pow_pos hp.pos _) hcpos ((hp.coprime_iff_not_dvd.mpr hnd).pow_left _),
      rad_pow hp (by omega)]
  have Afunc_pos (n : ℕ) : 0 < Afunc n :=
    Finset.prod_pos fun q hq => by have : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hq).pos; positivity
  have Afunc_prime {q : ℕ} (hq : q.Prime) : Afunc q = ((q : ℝ) + 1) / (q : ℝ) := by simp [Afunc, hq.primeFactors]
  have Afunc_mul_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
      Afunc (a * b) = Afunc a * Afunc b := by
    simp only [Afunc]; rw [Nat.primeFactors_mul ha.ne' hb.ne', Finset.prod_union hcop.disjoint_primeFactors]
  have D_dvd_of_Adm {h m : ℕ} (hh : 0 < h) (hadm : Adm h m) : D h ∣ m :=
    (Nat.factorization_le_iff_dvd (D_pos_of_pos hh).ne' hadm.1.ne').mp fun q => by
      rw [D_factorization hh.ne']
      by_cases hq : q ∈ h.primeFactors
      · have := hadm.2.2 q hq; omega
      · have := fac_zero_of_not_mem hq; omega
  have cop_fac_zero {a b q : ℕ} (hcop : Nat.Coprime a b) (hq : q.Prime) (hb : q ∣ b) :
      a.factorization q = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun ha => hq.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd ha hb)
  have ch1_adm_and_bound {p h j : ℕ} (hp : p.Prime) (hh : 0 < h) (hpe : 33 ≤ h.factorization p)
      (hj : 0 < j) (hsf : Squarefree j) (hcop : Nat.Coprime j (rad h)) :
      Adm h (D h * j) ∧ Adm (D h * j) h ∧
        ∀ q : ℕ, q.Prime → q ≠ p →
          (D h * j).factorization q < 32 ∨ (D h * j).factorization q < h.factorization q := by
    have hDp := D_pos_of_pos hh
    have hfac (q : ℕ) : (D h * j).factorization q = (h.factorization q - 1) + j.factorization q := by
      rw [Nat.factorization_mul hDp.ne' hj.ne', Finsupp.add_apply, D_factorization hh.ne']
    have hgcd : Nat.gcd (D h * j) h ≠ 1 := fun hg => hp.not_dvd_one (by
      rw [← hg]; exact Nat.dvd_gcd
        (dvd_mul_of_dvd_left ((hp.dvd_iff_one_le_factorization hDp.ne').mpr (by rw [D_factorization hh.ne']; omega)) j)
        (Nat.dvd_of_factorization_pos (by omega)))
    have hnb (q : ℕ) (hqp : q.Prime) (hqh : q ∈ h.primeFactors) : j.factorization q = 0 :=
      cop_fac_zero hcop hqp (Finset.dvd_prod_of_mem _ hqh)
    refine ⟨⟨Nat.mul_pos hDp hj, hgcd, fun q hq => by
        have := fac_pos_of_mem hq; have := hnb q (Nat.prime_of_mem_primeFactors hq) hq; have := hfac q; omega⟩,
      ⟨hh, by rwa [Nat.gcd_comm], fun q hq => by
        have hfq := hfac q
        by_cases hqh : q ∈ h.primeFactors
        · have := fac_pos_of_mem hqh; have := hnb q (Nat.prime_of_mem_primeFactors hqh) hqh; omega
        · have := fac_zero_of_not_mem hqh; have := fac_pos_of_mem hq
          have := (Nat.squarefree_iff_factorization_le_one hj.ne').mp hsf q; omega⟩,
      fun q hqp _ => by
        have hfq := hfac q
        by_cases hqh : q ∈ h.primeFactors
        · have := fac_pos_of_mem hqh; have := hnb q hqp hqh; exact Or.inr (by omega)
        · have := fac_zero_of_not_mem hqh
          have := (Nat.squarefree_iff_factorization_le_one hj.ne').mp hsf q; exact Or.inl (by omega)⟩
  have chQ2_adm_and_bound {p h q j : ℕ} (hp : p.Prime) (hh : 0 < h) (hpe : 33 ≤ h.factorization p)
      (hq : q ∈ (rad (cofp p h)).primeFactors) (hq1 : h.factorization q = 1)
      (hj : 0 < j) (hsf : Squarefree j) (hcop : Nat.Coprime j (rad h)) :
      Adm h (D h * q ^ 2 * j) ∧ Adm (D h * q ^ 2 * j) h ∧ (D h * q ^ 2 * j).factorization q = 2 ∧
        ∀ r : ℕ, r.Prime → r ≠ p →
          (D h * q ^ 2 * j).factorization r < 32 ∨ (D h * q ^ 2 * j).factorization r < h.factorization r := by
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hDp := D_pos_of_pos hh
    have hmpos := Nat.mul_pos (Nat.mul_pos hDp (pow_pos hqp.pos 2)) hj
    have hfac (r : ℕ) : (D h * q ^ 2 * j).factorization r =
        (h.factorization r - 1) + (if r = q then 2 else 0) + j.factorization r := by
      rw [Nat.factorization_mul (Nat.mul_pos hDp (pow_pos hqp.pos 2)).ne' hj.ne', Finsupp.add_apply,
        Nat.factorization_mul hDp.ne' (pow_pos hqp.pos 2).ne', Finsupp.add_apply,
        D_factorization hh.ne', hqp.factorization_pow]
      by_cases hrq : r = q <;> simp [hrq]
    have hnb (r : ℕ) (hrp : r.Prime) (hrh : r ∈ h.primeFactors) : j.factorization r = 0 :=
      cop_fac_zero hcop hrp (Finset.dvd_prod_of_mem _ hrh)
    have hgcd : Nat.gcd (D h * q ^ 2 * j) h ≠ 1 := fun hg => hp.not_dvd_one (by
      rw [← hg]; exact Nat.dvd_gcd
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          ((hp.dvd_iff_one_le_factorization hDp.ne').mpr (by rw [D_factorization hh.ne']; omega)) _) j)
        (Nat.dvd_of_factorization_pos (by omega)))
    have hqh : q ∈ h.primeFactors := mem_pf_of_fac_pos (by omega)
    refine ⟨⟨hmpos, hgcd, fun r hr => by
        have := fac_pos_of_mem hr; have := hnb r (Nat.prime_of_mem_primeFactors hr) hr; have hfr := hfac r
        by_cases hrq : r = q
        · subst hrq; simp only [↓reduceIte] at hfr; omega
        · simp only [hrq, ↓reduceIte, add_zero] at hfr; omega⟩,
      ⟨hh, by rwa [Nat.gcd_comm], fun r hr => by
        have hfr := hfac r
        by_cases hrq : r = q
        · subst hrq; simp only [↓reduceIte] at hfr; have := hnb r hqp hqh; omega
        · simp only [hrq, ↓reduceIte, add_zero] at hfr
          by_cases hrh : r ∈ h.primeFactors
          · have := fac_pos_of_mem hrh; have := hnb r (Nat.prime_of_mem_primeFactors hrh) hrh; omega
          · have := fac_zero_of_not_mem hrh; have := fac_pos_of_mem hr
            have := (Nat.squarefree_iff_factorization_le_one hj.ne').mp hsf r; omega⟩,
      by have hf := hfac q; have := hnb q hqp hqh; simp only [↓reduceIte] at hf; omega,
      fun r hrp _ => by
        by_cases hrq : r = q
        · subst hrq; have hf := hfac r; have := hnb r hqp hqh; simp only [↓reduceIte] at hf; exact Or.inl (by omega)
        · have hfr := hfac r; simp only [hrq, ↓reduceIte, add_zero] at hfr
          by_cases hrh : r ∈ h.primeFactors
          · have := fac_pos_of_mem hrh; have := hnb r hrp hrh; exact Or.inr (by omega)
          · have := fac_zero_of_not_mem hrh
            have := (Nat.squarefree_iff_factorization_le_one hj.ne').mp hsf r; exact Or.inl (by omega)⟩
  let bOpt (c z : ℝ) : ℝ :=
    if z < c then 0 else if z ≤ c⁻¹ then (1 - c * z) / (1 - c ^ 2) else 1
  let alpha (c : ℝ) : ℝ := (1 - c ^ 2)⁻¹
  let gamma (c : ℝ) : ℝ := c / (1 - c ^ 2)
  have one_sub_sq_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : 0 < 1 - c ^ 2 := by nlinarith
  have bOpt_eq_lin {c z : ℝ} (h1 : c ≤ z) (h2 : z ≤ c⁻¹) : bOpt c z = alpha c - gamma c * z := by
    dsimp only [bOpt, alpha, gamma]; rw [if_neg (not_lt.mpr h1), if_pos h2]; field_simp
  have bOpt_nonneg {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (z : ℝ) : 0 ≤ bOpt c z := by
    dsimp only [bOpt]; split_ifs with h1 h2
    · rfl
    · refine div_nonneg ?_ (one_sub_sq_pos hc0 hc1).le
      have := mul_le_mul_of_nonneg_left h2 hc0.le; rw [mul_inv_cancel₀ hc0.ne'] at this; linarith
    · norm_num
  let wCh1 (f : ℕ → ℕ) (g y : ℕ) : ℝ :=
    if 33 ≤ g.factorization 3 ∧ D g ∣ y ∧ y < f g then
      let j := y / D g
      if Squarefree j ∧ Nat.Coprime j (rad g) then
        ((2194 : ℝ) / 1000) * Afunc (rad (cofp 3 g)) * bOpt ((3 : ℝ) / 7) ((j : ℝ) / rad g) / (j : ℝ)
      else 0 else 0
  let wChQ2Term (f : ℕ → ℕ) (q g y : ℕ) : ℝ :=
    if 33 ≤ g.factorization 3 ∧ q ∈ (rad (cofp 3 g)).primeFactors ∧
        q ≤ 0 ∧ g.factorization q = 1 ∧ D g * q ^ 2 ∣ y ∧ y < f g then
      let j := y / (D g * q ^ 2)
      if Squarefree j ∧ Nat.Coprime j (rad g) then
        (fun _ : ℕ => (0 : ℝ)) q * ((2194 : ℝ) / 1000) * Afunc (rad (cofp 3 g)) * bOpt ((3 : ℝ) / 7) (((q ^ 2 * j : ℕ) : ℝ) / rad g) / (j : ℝ)
      else 0 else 0
  let wChQ2 (f : ℕ → ℕ) (g y : ℕ) : ℝ :=
    ∑ q ∈ (rad (cofp 3 g)).primeFactors.filter (fun q => q ≤ 0), wChQ2Term f q g y
  let wBasicLin (f : ℕ → ℕ) (g y : ℕ) : ℝ :=
    wCh1 f g y + wChQ2 f g y
  have wBasicLin_nonneg (f : ℕ → ℕ) (g y : ℕ) : 0 ≤ wBasicLin f g y := by
    refine add_nonneg ?_ (Finset.sum_nonneg fun q _ => ?_)
    · dsimp only [wCh1]; split_ifs
      · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Afunc_pos _).le)
          (bOpt_nonneg (by norm_num) (by norm_num) _)) (Nat.cast_nonneg _)
      · exact le_rfl
      · exact le_rfl
    · dsimp only [wChQ2Term]; simp only [zero_mul]; split_ifs <;> norm_num
  let SbasicLin (K : ℕ) (L : Finset ℕ) (k : ℕ) : ℝ :=
    ((2194 : ℝ) / 1000) * Afunc K *
      ((∑ j ∈ sfc (3 * K) k, bOpt ((3 : ℝ) / 7) ((j : ℝ) / (3 * K : ℕ)) / (j : ℝ)) +
       ∑ q ∈ K.primeFactors.filter (fun q => q ∉ L ∧ q ≤ 0),
         (fun _ : ℕ => (0 : ℝ)) q * ∑ j ∈ sfc (3 * K) ((k - 1) / q ^ 2 + 1),
           bOpt ((3 : ℝ) / 7) (((q ^ 2 * j : ℕ) : ℝ) / (3 * K : ℕ)) / (j : ℝ))
  let Ich1 (K : ℕ) (L : Finset ℕ) (k : ℕ) : ℝ :=
    ∑ R ∈ K.divisors.filter (fun R => ∀ q ∈ L, q ∣ R),
      let u := K / R; let sMax := Nat.floor ((u : ℝ) / ((3 : ℝ) * (R : ℝ) * ((3 : ℝ) / 7))) + 1
      ∑ s ∈ (sfc (3 * K) sMax).filter (fun s => k ≤ 3 ^ 2 * R ^ 2 * s),
        ((2194 : ℝ) / 1000) * Afunc (R * s) * bOpt ((3 : ℝ) / 7) ((u : ℝ) / ((3 * R * s : ℕ) : ℝ)) / (u : ℝ)
  let IchQ2Slice (K : ℕ) (L : Finset ℕ) (q k : ℕ) : ℝ :=
    (fun _ : ℕ => (0 : ℝ)) q * ((q : ℝ) + 1) *
      ∑ R ∈ K.divisors.filter (fun R => ¬ q ∣ R ∧ ∀ r ∈ L, r ≠ q → r ∣ R),
        let u := K / R; let sMax := Nat.floor ((u : ℝ) / ((3 : ℝ) * (R : ℝ) * ((3 : ℝ) / 7))) + 1
        ∑ s ∈ (sfc (3 * K) sMax).filter (fun s => k ≤ 3 ^ 2 * R ^ 2 * s),
          ((2194 : ℝ) / 1000) * Afunc (R * s) * bOpt ((3 : ℝ) / 7) ((u : ℝ) / ((3 * R * s : ℕ) : ℝ)) / (u : ℝ)
  let IbasicLin (K : ℕ) (L : Finset ℕ) (k : ℕ) : ℝ :=
    Ich1 K L k + ∑ q ∈ L.filter (fun q => q ≤ 0), IchQ2Slice K L q k
  have charging_bound_p (p : ℕ) (A B : Finset ℕ) (f : ℕ → ℕ) (Z : ℕ → ℝ)
      (h_inj : Set.InjOn f (A : Set ℕ))
      (h_pred : ∃ r, ∀ h ∈ A, h ≠ r →
        (∃ g ∈ A, f g = h) ∨ (∃ q : ℕ, q.Prime ∧ q ≠ p ∧ 32 ≤ h.factorization q))
      (hZ_nn : ∀ h, 0 ≤ Z h) (hZ_le : ∀ h, Z h ≤ 200)
      (hZ_zero : ∀ h, (∃ q : ℕ, q.Prime ∧ q ≠ p ∧ 32 ≤ h.factorization q) → Z h = 0)
      (w : ℕ → ℕ → ℝ) (hw_nn : ∀ g ∈ A, ∀ y, 0 ≤ w g y)
      (h_local : ∀ h ∈ A, Real.log (f h : ℝ) - Real.log (h : ℝ) + 1 / 10000 ≤
        (∑ y ∈ A ∪ B, w h y) - (∑ g ∈ A, w g h) + Z h - Z (f h))
      (h_B : ∀ y ∈ B, ∑ g ∈ A, w g y ≤ 200) :
      ∑ h ∈ A, (Real.log (f h : ℝ) - Real.log (h : ℝ) + 1 / 10000) ≤ 200 * (1 + (B.card : ℝ)) := by
    have hsum := Finset.sum_le_sum h_local
    have hw_bd : ∑ h ∈ A, ((∑ y ∈ A ∪ B, w h y) - ∑ g ∈ A, w g h) ≤ 200 * (B.card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_comm (s := A) (t := A ∪ B)]
      have hu : A ∪ B = A ∪ (B \ A) := by ext x; simp
      rw [hu, Finset.sum_union disjoint_sdiff_self_right, add_sub_cancel_left]
      calc ∑ y ∈ B \ A, ∑ h ∈ A, w h y
        ≤ ∑ y ∈ B, ∑ h ∈ A, w h y :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun y _ _ =>
            Finset.sum_nonneg fun g hg => hw_nn g hg y
        _ ≤ ∑ _y ∈ B, (200 : ℝ) := Finset.sum_le_sum h_B
        _ = 200 * (B.card : ℝ) := by simp [mul_comm]
    have hZ_bd : ∑ h ∈ A, (Z h - Z (f h)) ≤ 200 := by
      obtain ⟨r, hr⟩ := h_pred
      rw [Finset.sum_sub_distrib, show ∑ h ∈ A, Z (f h) = ∑ y ∈ A.image f, Z y from
        (Finset.sum_image fun a ha b hb hab => h_inj ha hb hab).symm]
      have hs : A.filter (fun h => Z h ≠ 0) ⊆ A.image f ∪ {r} := fun h hh => by
        obtain ⟨hA, hnz⟩ := Finset.mem_filter.mp hh
        by_cases he : h = r
        · simp [he]
        · exact (hr h hA he).elim (fun ⟨g, hg, e⟩ => Finset.mem_union_left _ (e ▸ Finset.mem_image_of_mem f hg))
            (fun hq => absurd (hZ_zero h hq) hnz)
      have h1 : ∑ h ∈ A, Z h ≤ ∑ y ∈ A.image f ∪ {r}, Z y := by
        calc ∑ h ∈ A, Z h = ∑ h ∈ A.filter (fun h => Z h ≠ 0), Z h :=
              (Finset.sum_subset (Finset.filter_subset _ _) fun h hA hn => by
                by_contra hnz; exact hn (Finset.mem_filter.mpr ⟨hA, hnz⟩)).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun y _ _ => hZ_nn y
      have h2 : ∑ y ∈ A.image f ∪ {r}, Z y ≤ (∑ y ∈ A.image f, Z y) + Z r := by
        have hu : A.image f ∪ {r} = A.image f ∪ ({r} \ A.image f) := by ext x; simp
        rw [hu, Finset.sum_union disjoint_sdiff_self_right]
        have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (s := {r}) (t := A.image f))
          fun y _ _ => hZ_nn y
        simp only [Finset.sum_singleton] at this; linarith
      linarith [hZ_le r]
    have hrew : ∑ h ∈ A, ((∑ y ∈ A ∪ B, w h y) - (∑ g ∈ A, w g h) + Z h - Z (f h)) =
        (∑ h ∈ A, ((∑ y ∈ A ∪ B, w h y) - ∑ g ∈ A, w g h)) + ∑ h ∈ A, (Z h - Z (f h)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have mul_q2_lt_iff {D_h fh q j : ℕ} (hDp : 0 < D_h) (hDvd : D_h ∣ fh) (hfpos : 0 < fh) (hq : 0 < q) :
      D_h * q ^ 2 * j < fh ↔ j < (fh / D_h - 1) / q ^ 2 + 1 := by
    have hkq := Nat.mul_div_cancel' hDvd
    have hkpos := Nat.div_pos (Nat.le_of_dvd hfpos hDvd) hDp
    have h1 : D_h * q ^ 2 * j < fh ↔ q ^ 2 * j < fh / D_h := by
      have hmul : D_h * (q ^ 2 * j) < D_h * (fh / D_h) ↔ q ^ 2 * j < fh / D_h := Nat.mul_lt_mul_left hDp
      rw [show D_h * q ^ 2 * j = D_h * (q ^ 2 * j) by ring]
      conv_lhs => rw [← hkq]
      exact hmul
    rw [h1, show (q ^ 2 * j < fh / D_h) ↔ (j * q ^ 2 ≤ fh / D_h - 1) by
      rw [mul_comm]; omega, ← Nat.le_div_iff_mul_le (pow_pos hq 2)]; omega
  have sum_wBasicLin_out_eq (A B : Finset ℕ) (f : ℕ → ℕ)
      {h : ℕ} (hp33 : 33 ≤ h.factorization 3) (hadm : Adm h (f h))
      (hmem : ∀ y, Adm h y → y ≤ f h →
        (∀ q : ℕ, q.Prime → q ≠ 3 → y.factorization q < 32 ∨ y.factorization q < h.factorization q) →
        y ∈ A ∨ y ∈ B) :
      ∑ y ∈ A ∪ B, wBasicLin f h y = SbasicLin (rad (cofp 3 h)) (Lset 3 h) (f h / D h) := by
    have hhpos := pos_of_fac_pos (by omega : 0 < h.factorization 3)
    have hDp := D_pos_of_pos hhpos
    have hrad := rad_eq_p_mul_rad_cofp (by decide : Nat.Prime 3) hhpos (by omega)
    have hDvd := D_dvd_of_Adm hhpos hadm
    have hkq := Nat.mul_div_cancel' hDvd
    have hch1 : ∑ y ∈ A ∪ B, wCh1 f h y = ((2194 : ℝ) / 1000) * Afunc (rad (cofp 3 h)) *
        ∑ j ∈ sfc (3 * rad (cofp 3 h)) (f h / D h),
          bOpt ((3 : ℝ) / 7) ((j : ℝ) / (3 * rad (cofp 3 h) : ℕ)) / (j : ℝ) := by
      let S := (A ∪ B).filter fun y => D h ∣ y ∧ y < f h ∧ Squarefree (y / D h) ∧ Nat.Coprime (y / D h) (rad h)
      rw [show ∑ y ∈ A ∪ B, wCh1 f h y = ∑ y ∈ S, wCh1 f h y from
        (Finset.sum_subset (Finset.filter_subset _ _) fun y hy hn => by
          dsimp only [wCh1]; by_cases h1: 33 ≤ h.factorization 3 ∧ D h ∣ y ∧ y < f h
          · rw [if_pos h1]
            by_cases h2 : Squarefree (y / D h) ∧ Nat.Coprime (y / D h) (rad h)
            · exact absurd (Finset.mem_filter.mpr ⟨hy, h1.2.1, h1.2.2, h2.1, h2.2⟩) hn
            · exact if_neg h2
          · exact if_neg h1).symm, Finset.mul_sum]
      refine Finset.sum_nbij' (fun y => y / D h) (fun j => D h * j)
        (fun y hy => by
          obtain ⟨_, hd, hlt, hsf, hcop⟩ := Finset.mem_filter.mp hy
          have hj1 : 0 < y / D h := Nat.pos_of_ne_zero fun h0 => by
            have := Nat.mul_div_cancel' hd; rw [h0, mul_zero] at this; subst this; simp at hsf
          rw [← hrad]; exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
            ⟨hj1, Nat.lt_of_mul_lt_mul_left (by rw [Nat.mul_div_cancel' hd, hkq]; exact hlt)⟩, hsf, hcop⟩)
        (fun j hj => by
          rw [← hrad] at hj; obtain ⟨hjI, hsf, hcop⟩ := Finset.mem_filter.mp hj
          obtain ⟨hj1, hjl⟩ := Finset.mem_Ico.mp hjI
          have hlt : D h * j < f h := by rw [← hkq]; exact Nat.mul_lt_mul_of_pos_left hjl hDp
          obtain ⟨ha, _, hb⟩ := ch1_adm_and_bound (by decide : Nat.Prime 3) hhpos hp33 hj1 hsf hcop
          refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (hmem _ ha hlt.le hb),
            dvd_mul_right _ _, hlt, ?_, ?_⟩
          · rw [Nat.mul_div_cancel_left j hDp]; exact hsf
          · rw [Nat.mul_div_cancel_left j hDp]; exact hcop)
        (fun y hy => Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2.1)
        (fun j _ => Nat.mul_div_cancel_left j hDp)
        (fun y hy => by
          obtain ⟨_, hd, hlt, hsf, hcop⟩ := Finset.mem_filter.mp hy
          dsimp only [wCh1]; rw [if_pos ⟨hp33, hd, hlt⟩, if_pos ⟨hsf, hcop⟩, hrad]; ring)
    have hQ2 : ∑ y ∈ A ∪ B, wChQ2 f h y = ((2194 : ℝ) / 1000) * Afunc (rad (cofp 3 h)) *
        ∑ q ∈ (rad (cofp 3 h)).primeFactors.filter (fun q => q ∉ Lset 3 h ∧ q ≤ 0),
          (fun _ : ℕ => (0 : ℝ)) q * ∑ j ∈ sfc (3 * rad (cofp 3 h)) ((f h / D h - 1) / q ^ 2 + 1),
            bOpt ((3 : ℝ) / 7) (((q ^ 2 * j : ℕ) : ℝ) / (3 * rad (cofp 3 h) : ℕ)) / (j : ℝ) := by
      dsimp only [wChQ2]; rw [Finset.sum_comm, Finset.mul_sum]
      have hsub : (rad (cofp 3 h)).primeFactors.filter (fun q => q ∉ Lset 3 h ∧ q ≤ 0) ⊆
          (rad (cofp 3 h)).primeFactors.filter (fun q => q ≤ 0) := fun q hq => by
        obtain ⟨h1, _, h3⟩ := Finset.mem_filter.mp hq; exact Finset.mem_filter.mpr ⟨h1, h3⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun q hq => ?_
        obtain ⟨hqK, hqL, hqle⟩ := Finset.mem_filter.mp hq
        have hqp := Nat.prime_of_mem_primeFactors hqK
        have hDqp := Nat.mul_pos hDp (pow_pos hqp.pos 2)
        have hq1 : h.factorization q = 1 := by
          have hnot2 : ¬ 2 ≤ h.factorization q := fun h2 => hqL (Finset.mem_filter.mpr ⟨hqK, h2⟩)
          have hfp : 0 < (cofp 3 h).factorization q := fac_pos_of_mem (by rwa [rad_primeFactors] at hqK)
          rw [cofp_factorization (by decide : Nat.Prime 3) hhpos] at hfp
          split_ifs at hfp with heq
          · simp at hfp
          · omega
        let S := (A ∪ B).filter fun y => D h * q ^ 2 ∣ y ∧ y < f h ∧
          Squarefree (y / (D h * q ^ 2)) ∧ Nat.Coprime (y / (D h * q ^ 2)) (rad h)
        rw [show ∑ y ∈ A ∪ B, wChQ2Term f q h y = ∑ y ∈ S, wChQ2Term f q h y from
          (Finset.sum_subset (Finset.filter_subset _ _) fun y hy hn => by
            dsimp only [wChQ2Term]; by_cases h1: 33 ≤ h.factorization 3 ∧ q ∈ (rad (cofp 3 h)).primeFactors ∧
                q ≤ 0 ∧ h.factorization q = 1 ∧ D h * q ^ 2 ∣ y ∧ y < f h
            · rw [if_pos h1]
              by_cases h2 : Squarefree (y / (D h * q ^ 2)) ∧ Nat.Coprime (y / (D h * q ^ 2)) (rad h)
              · exact absurd (Finset.mem_filter.mpr ⟨hy, h1.2.2.2.2.1, h1.2.2.2.2.2, h2.1, h2.2⟩) hn
              · exact if_neg h2
            · exact if_neg h1).symm, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_nbij' (fun y => y / (D h * q ^ 2)) (fun j => D h * q ^ 2 * j)
          (fun y hy => by
            obtain ⟨_, hd, hlt, hsf, hcop⟩ := Finset.mem_filter.mp hy
            have hj1 : 0 < y / (D h * q ^ 2) := Nat.pos_of_ne_zero fun h0 => by
              have := Nat.mul_div_cancel' hd; rw [h0, mul_zero] at this; subst this; simp at hsf
            rw [← hrad]; exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
              ⟨hj1, (mul_q2_lt_iff hDp hDvd hadm.1 hqp.pos).mp (by rwa [Nat.mul_div_cancel' hd])⟩, hsf, hcop⟩)
          (fun j hj => by
            rw [← hrad] at hj; obtain ⟨hjI, hsf, hcop⟩ := Finset.mem_filter.mp hj
            obtain ⟨hj1, hjl⟩ := Finset.mem_Ico.mp hjI
            have hlt := (mul_q2_lt_iff hDp hDvd hadm.1 hqp.pos).mpr hjl
            obtain ⟨ha, _, _, hb⟩ := chQ2_adm_and_bound (by decide : Nat.Prime 3) hhpos hp33 hqK hq1 hj1 hsf hcop
            refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (hmem _ ha hlt.le hb),
              dvd_mul_right _ _, hlt, ?_, ?_⟩
            · rw [Nat.mul_div_cancel_left j hDqp]; exact hsf
            · rw [Nat.mul_div_cancel_left j hDqp]; exact hcop)
          (fun y hy => Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2.1)
          (fun j _ => Nat.mul_div_cancel_left j hDqp)
          (fun y hy => by
            obtain ⟨_, hd, hlt, hsf, hcop⟩ := Finset.mem_filter.mp hy
            dsimp only [wChQ2Term]; rw [if_pos ⟨hp33, hqK, hqle, hq1, hd, hlt⟩, if_pos ⟨hsf, hcop⟩, hrad]; ring)
      · intro q hq hn
        obtain ⟨hqK, hqle⟩ := Finset.mem_filter.mp hq
        have hqL : q ∈ Lset 3 h := by by_contra hnl; exact hn (Finset.mem_filter.mpr ⟨hqK, hnl, hqle⟩)
        have hge2 : 2 ≤ h.factorization q := (Finset.mem_filter.mp hqL).2
        exact Finset.sum_eq_zero fun y _ => by dsimp only [wChQ2Term]; rw [if_neg fun hc => by omega]
    simp only [wBasicLin, Finset.sum_add_distrib, hch1, hQ2, SbasicLin]; ring
  have not_p_mem_cofp_pf {p h : ℕ} (hp : p.Prime) (hh : 0 < h) :
      p ∉ (rad (cofp p h)).primeFactors := fun hmem => by
    have := fac_pos_of_mem (by rwa [rad_primeFactors] at hmem)
    rw [cofp_factorization hp hh, if_pos rfl] at this; omega
  have recover_ch1 {p g y : ℕ} (hp : p.Prime) (hg33 : 33 ≤ g.factorization p)
      (hypos : 0 < y) (hdvd : D g ∣ y) (hsf : Squarefree (y / D g)) (hcop : Nat.Coprime (y / D g) (rad g)) :
      let K := rad (cofp p y); let j := y / D g; let R := K / j; let s := rad (cofp p g) / R
      j ∣ K ∧ R ∈ K.divisors ∧ (∀ q ∈ Lset p y, q ∣ R) ∧
        0 < s ∧ Squarefree s ∧ Nat.Coprime s (p * K) ∧ K / R = j ∧
        rad (cofp p g) = R * s ∧ g = D g * (p * R * s) ∧ D g * j = y := by
    have hgpos := pos_of_fac_pos (by omega : 0 < g.factorization p)
    have hDg := D_pos_of_pos hgpos; set j := y / D g
    have hy_eq : D g * j = y := Nat.mul_div_cancel' hdvd
    have hjpos : 0 < j := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hy_eq; omega
    have hrad_g := rad_eq_p_mul_rad_cofp hp hgpos (by omega)
    set K := rad (cofp p y); have hKy := rad_pos (cofp p y)
    have hy_fac (q : ℕ) : y.factorization q = (g.factorization q - 1) + j.factorization q := by
      rw [← hy_eq, Nat.factorization_mul hDg.ne' hjpos.ne', Finsupp.add_apply, D_factorization hgpos.ne']
    have hnb (q : ℕ) (hqp : q.Prime) (hqg : q ∈ g.primeFactors) : j.factorization q = 0 :=
      cop_fac_zero hcop hqp (Finset.dvd_prod_of_mem _ hqg)
    have hj_dvd : j ∣ K := (Nat.factorization_le_iff_dvd hjpos.ne' hKy.ne').mp fun q => by
      rw [rad_factorization]; by_cases hq : q ∈ (cofp p y).primeFactors
      · simp [hq]; exact (Nat.squarefree_iff_factorization_le_one hjpos.ne').mp hsf q
      · simp only [hq, ↓reduceIte]; by_contra hnz
        have hjq : 0 < j.factorization q := by omega
        have hqp := Nat.prime_of_mem_primeFactors (mem_pf_of_fac_pos hjq)
        have hne : q ≠ p := fun he => by
          have := hnb p hp (mem_pf_of_fac_pos (by omega)); rw [← he] at this; omega
        exact hq (mem_pf_of_fac_pos (by rw [cofp_factorization hp hypos, if_neg hne]; have := hy_fac q; omega))
    set R := K / j; have hRj : R * j = K := Nat.div_mul_cancel hj_dvd
    have hRpos := Nat.div_pos (Nat.le_of_dvd hKy hj_dvd) hjpos
    have hR_fac (q : ℕ) : R.factorization q + j.factorization q = K.factorization q := by
      have := Nat.factorization_mul hRpos.ne' hjpos.ne'; rw [hRj] at this
      exact (congrArg (fun f : ℕ →₀ ℕ => f q) this).symm
    have hR_dvd_Kg : R ∣ rad (cofp p g) := (Nat.factorization_le_iff_dvd hRpos.ne' (rad_pos _).ne').mp fun q => by
      rw [rad_factorization]; by_cases hqR : q ∈ R.primeFactors
      · have hRf : R.factorization q + j.factorization q = K.factorization q := hR_fac q
        have hR1 : 1 ≤ R.factorization q := fac_pos_of_mem hqR
        have hKs : K.factorization q ≤ 1 := (Nat.squarefree_iff_factorization_le_one hKy.ne').mp (rad_squarefree _) q
        have hRle : R.factorization q ≤ 1 := by omega
        have hKq : q ∈ (cofp p y).primeFactors := by
          have hK1 : 1 ≤ K.factorization q := by omega
          rw [rad_factorization] at hK1; by_contra hn; simp [hn] at hK1
        have hne : q ≠ p := fun he => by subst he; exact not_p_mem_cofp_pf hp hypos (by rwa [rad_primeFactors])
        have hyq : 0 < y.factorization q := by
          have := fac_pos_of_mem hKq; rwa [cofp_factorization hp hypos, if_neg hne] at this
        have hKeq : K.factorization q = 1 := by change (rad (cofp p y)).factorization q = 1; rw [rad_factorization]; simp [hKq]
        have hj0 : j.factorization q = 0 := by omega
        have hgq : 0 < g.factorization q := by have := hy_fac q; omega
        have hgc : q ∈ (cofp p g).primeFactors :=
          mem_pf_of_fac_pos (by rw [cofp_factorization hp hgpos, if_neg hne]; exact hgq)
        simp only [hgc, ↓reduceIte]; exact hRle
      · rw [fac_zero_of_not_mem hqR]; omega
    set s := rad (cofp p g) / R; have hRs : R * s = rad (cofp p g) := Nat.mul_div_cancel' hR_dvd_Kg
    have hspos := Nat.div_pos (Nat.le_of_dvd (rad_pos _) hR_dvd_Kg) hRpos
    have hRs_fac (q : ℕ) : R.factorization q + s.factorization q = (rad (cofp p g)).factorization q := by
      have := Nat.factorization_mul hRpos.ne' hspos.ne'; rw [hRs] at this
      exact (congrArg (fun f : ℕ →₀ ℕ => f q) this).symm
    have hKg_sf := (Nat.squarefree_iff_factorization_le_one (rad_pos _).ne').mp (rad_squarefree (cofp p g))
    have hs_sf : Squarefree s := (Nat.squarefree_iff_factorization_le_one hspos.ne').mpr fun q => by
      have hf : R.factorization q + s.factorization q = (rad (cofp p g)).factorization q := hRs_fac q
      have hk : (rad (cofp p g)).factorization q ≤ 1 := hKg_sf q
      change s.factorization q ≤ 1; omega
    have hcop_spK : Nat.Coprime s (p * K) := Nat.coprime_of_dvd fun q hqp hqs hqpK => by
      have hs1 : 1 ≤ s.factorization q := (hqp.dvd_iff_one_le_factorization hspos.ne').mp hqs
      have hf : R.factorization q + s.factorization q = (rad (cofp p g)).factorization q := hRs_fac q
      have hg1 : 1 ≤ (rad (cofp p g)).factorization q := by omega
      have hgc : q ∈ (cofp p g).primeFactors := by
        rw [rad_factorization] at hg1; by_contra hn; simp [hn] at hg1
      have hne : q ≠ p := fun he => by subst he; exact not_p_mem_cofp_pf hp hgpos (by rwa [rad_primeFactors])
      have hrK : q ∣ K := (hqp.dvd_mul.mp hqpK).resolve_left fun h => hne ((Nat.prime_dvd_prime_iff_eq hqp hp).mp h)
      have hK1 : 1 ≤ K.factorization q := (hqp.dvd_iff_one_le_factorization hKy.ne').mp hrK
      have hj0 := hnb q hqp (mem_pf_of_fac_pos (by
        have := fac_pos_of_mem hgc; rwa [cofp_factorization hp hgpos, if_neg hne] at this))
      have hRf : R.factorization q + j.factorization q = K.factorization q := hR_fac q
      have hk : (rad (cofp p g)).factorization q ≤ 1 := hKg_sf q; omega
    have hL_dvd : ∀ q ∈ Lset p y, q ∣ R := fun q hqL => by
      obtain ⟨hqK, hge2⟩ := Finset.mem_filter.mp hqL
      have hqp := Nat.prime_of_mem_primeFactors hqK
      have hK1 : 1 ≤ K.factorization q := by
        change 1 ≤ (rad (cofp p y)).factorization q; rw [rad_factorization]; rw [rad_primeFactors] at hqK; simp [hqK]
      have hj0 : j.factorization q = 0 := by
        by_contra hnz; have hj1 := (Nat.squarefree_iff_factorization_le_one hjpos.ne').mp hsf q
        have := hy_fac q; have := hnb q hqp (mem_pf_of_fac_pos (by omega)); omega
      have hRf : R.factorization q + j.factorization q = K.factorization q := hR_fac q
      have hR1 : 1 ≤ R.factorization q := by omega
      exact (hqp.dvd_iff_one_le_factorization hRpos.ne').mpr hR1
    exact ⟨hj_dvd, Nat.mem_divisors.mpr ⟨⟨j, hRj.symm⟩, hKy.ne'⟩, hL_dvd, hspos, hs_sf, hcop_spK,
      Nat.div_eq_of_eq_mul_left hRpos (by rw [mul_comm]; exact hRj.symm), hRs.symm,
      show g = D g * (p * R * s) by rw [show p * R * s = p * (R * s) by ring, hRs, ← hrad_g, D_mul_rad g], hy_eq⟩
  have recover_chQ2 {p q g y : ℕ} (hp : p.Prime) (hg33 : 33 ≤ g.factorization p)
      (hqK : q ∈ (rad (cofp p g)).primeFactors) (hq1 : g.factorization q = 1)
      (hypos : 0 < y) (hdvd : D g * q ^ 2 ∣ y) (hsf : Squarefree (y / (D g * q ^ 2)))
      (hcop : Nat.Coprime (y / (D g * q ^ 2)) (rad g)) :
      let K := rad (cofp p y); let j := y / (D g * q ^ 2); let R := K / (q * j); let s := rad (cofp p g) / (q * R)
      q ∈ Lset p y ∧ R ∈ K.divisors ∧ ¬ q ∣ R ∧ (∀ r ∈ Lset p y, r ≠ q → r ∣ R) ∧
        0 < s ∧ Squarefree s ∧ Nat.Coprime s (p * K) ∧ K / R = q * j ∧
        rad (cofp p g) = q * R * s ∧ Nat.Coprime (q * R) s ∧
        g = D g * (p * q * R * s) ∧ D g * q ^ 2 * j = y ∧ q * j ∣ K := by
    have hqp := Nat.prime_of_mem_primeFactors hqK
    have hgpos := pos_of_fac_pos (by omega : 0 < g.factorization p)
    have hDg := D_pos_of_pos hgpos; set j := y / (D g * q ^ 2)
    have hy_eq : D g * q ^ 2 * j = y := Nat.mul_div_cancel' hdvd
    have hjpos : 0 < j := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hy_eq; omega
    have hqne : q ≠ p := fun he => by subst he; exact not_p_mem_cofp_pf hp hgpos hqK
    have hrad_g := rad_eq_p_mul_rad_cofp hp hgpos (by omega)
    set K := rad (cofp p y); have hKy := rad_pos (cofp p y)
    have hy_fac (r : ℕ) : y.factorization r = (g.factorization r - 1) + (if r = q then 2 else 0) + j.factorization r := by
      rw [← hy_eq, Nat.factorization_mul (Nat.mul_pos hDg (pow_pos hqp.pos 2)).ne' hjpos.ne', Finsupp.add_apply,
        Nat.factorization_mul hDg.ne' (pow_pos hqp.pos 2).ne', Finsupp.add_apply, D_factorization hgpos.ne', hqp.factorization_pow]
      by_cases hrq : r = q <;> simp [hrq]
    have hnb (r : ℕ) (hrp : r.Prime) (hrg : r ∈ g.primeFactors) : j.factorization r = 0 :=
      cop_fac_zero hcop hrp (Finset.dvd_prod_of_mem _ hrg)
    have hqg : q ∈ g.primeFactors := mem_pf_of_fac_pos (by omega)
    have hvyq : y.factorization q = 2 := by
      have hf := hy_fac q; have h0 := hnb q hqp hqg; simp only [↓reduceIte] at hf; omega
    have hqL : q ∈ Lset p y := Finset.mem_filter.mpr
      ⟨by rw [rad_primeFactors]; exact mem_pf_of_fac_pos (by rw [cofp_factorization hp hypos, if_neg hqne]; omega), by omega⟩
    have h_fac_ne {a b : ℕ} (ha : a.Prime) (hne : b ≠ a) : a.factorization b = 0 := by
      rw [ha.factorization, Finsupp.single_eq_of_ne hne]
    have hqj_dvd : q * j ∣ K := (Nat.factorization_le_iff_dvd (Nat.mul_pos hqp.pos hjpos).ne' hKy.ne').mp fun r => by
      rw [Nat.factorization_mul hqp.pos.ne' hjpos.ne', Finsupp.add_apply, rad_factorization]
      by_cases hrq : r = q
      · subst hrq; have hc := (Finset.mem_filter.mp hqL).1; rw [rad_primeFactors] at hc
        simp [hc, hqp.factorization_self, hnb r hqp hqg]
      · rw [h_fac_ne hqp hrq, zero_add]; by_cases hrc : r ∈ (cofp p y).primeFactors
        · simp [hrc]; exact (Nat.squarefree_iff_factorization_le_one hjpos.ne').mp hsf r
        · simp only [hrc, ↓reduceIte]; by_contra hnz
          have hposj : 0 < j.factorization r := by omega
          have hrp := Nat.prime_of_mem_primeFactors (mem_pf_of_fac_pos hposj)
          have hrne : r ≠ p := fun he => by
            have := hnb p hp (mem_pf_of_fac_pos (by omega)); rw [← he] at this; omega
          exact hrc (mem_pf_of_fac_pos (by rw [cofp_factorization hp hypos, if_neg hrne]; have := hy_fac r; omega))
    set R := K / (q * j); have hRqj : R * (q * j) = K := Nat.div_mul_cancel hqj_dvd
    have hRpos := Nat.div_pos (Nat.le_of_dvd hKy hqj_dvd) (Nat.mul_pos hqp.pos hjpos)
    have hR_fac (r : ℕ) : R.factorization r + (if r = q then 1 else 0) + j.factorization r = K.factorization r := by
      have := Nat.factorization_mul hRpos.ne' (Nat.mul_pos hqp.pos hjpos).ne'
      rw [hRqj, Nat.factorization_mul hqp.pos.ne' hjpos.ne'] at this
      have hc := congrArg (fun f : ℕ →₀ ℕ => f r) this; simp only [Finsupp.add_apply] at hc
      by_cases hrq : r = q
      · rw [if_pos hrq]; rw [hrq] at hc ⊢; rw [hqp.factorization_self] at hc
        change (rad (cofp p y) / (q * j)).factorization q + 1 + j.factorization q = K.factorization q; omega
      · rw [if_neg hrq]; rw [h_fac_ne hqp hrq] at hc
        change (rad (cofp p y) / (q * j)).factorization r + 0 + j.factorization r = K.factorization r; omega
    have hnot_qR : ¬ q ∣ R := fun hd => by
      have hR1 : 1 ≤ R.factorization q := (hqp.dvd_iff_one_le_factorization hRpos.ne').mp hd
      have hKs : K.factorization q ≤ 1 := (Nat.squarefree_iff_factorization_le_one hKy.ne').mp (rad_squarefree _) q
      have hf : R.factorization q + 1 + j.factorization q = K.factorization q := by simpa using hR_fac q
      omega
    have hqR_dvd_Kg : q * R ∣ rad (cofp p g) :=
      (Nat.factorization_le_iff_dvd (Nat.mul_pos hqp.pos hRpos).ne' (rad_pos _).ne').mp fun r => by
        rw [Nat.factorization_mul hqp.pos.ne' hRpos.ne', Finsupp.add_apply, rad_factorization]
        by_cases hrq : r = q
        · rw [hrq]; rw [rad_primeFactors] at hqK
          simp only [hqK, hqp.factorization_self, ↓reduceIte]
          have h0 : R.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_qR
          rw [h0]
        · rw [h_fac_ne hqp hrq, zero_add]; by_cases hqr : r ∈ R.primeFactors
          · have hrf : R.factorization r + j.factorization r = K.factorization r := by simpa [hrq] using hR_fac r
            have hR1 : 1 ≤ R.factorization r := fac_pos_of_mem hqr
            have hKs : K.factorization r ≤ 1 := (Nat.squarefree_iff_factorization_le_one hKy.ne').mp (rad_squarefree _) r
            have hRle : R.factorization r ≤ 1 := by omega
            have hrc : r ∈ (cofp p y).primeFactors := by
              have hK1 : 1 ≤ K.factorization r := by omega
              rw [rad_factorization] at hK1; by_contra hn; simp [hn] at hK1
            have hrne : r ≠ p := fun he => by subst he; exact not_p_mem_cofp_pf hp hypos (by rwa [rad_primeFactors])
            have hyr : 0 < y.factorization r := by
              have := fac_pos_of_mem hrc; rwa [cofp_factorization hp hypos, if_neg hrne] at this
            have hKeq : K.factorization r = 1 := by change (rad (cofp p y)).factorization r = 1; rw [rad_factorization]; simp [hrc]
            have hj0 : j.factorization r = 0 := by omega
            have hgr : 0 < g.factorization r := by have := hy_fac r; simp only [hrq, ↓reduceIte, add_zero] at this; omega
            have hgc : r ∈ (cofp p g).primeFactors :=
              mem_pf_of_fac_pos (by rw [cofp_factorization hp hgpos, if_neg hrne]; exact hgr)
            simp only [hgc, ↓reduceIte]; exact hRle
          · rw [fac_zero_of_not_mem hqr]; omega
    set s := rad (cofp p g) / (q * R); have hqRs : q * R * s = rad (cofp p g) := Nat.mul_div_cancel' hqR_dvd_Kg
    have hspos := Nat.div_pos (Nat.le_of_dvd (rad_pos _) hqR_dvd_Kg) (Nat.mul_pos hqp.pos hRpos)
    have hqRs_fac (r : ℕ) : (q * R).factorization r + s.factorization r = (rad (cofp p g)).factorization r := by
      have := Nat.factorization_mul (Nat.mul_pos hqp.pos hRpos).ne' hspos.ne'; rw [hqRs] at this
      exact (congrArg (fun f : ℕ →₀ ℕ => f r) this).symm
    have hKg_sf := (Nat.squarefree_iff_factorization_le_one (rad_pos _).ne').mp (rad_squarefree (cofp p g))
    have hs_sf : Squarefree s := (Nat.squarefree_iff_factorization_le_one hspos.ne').mpr fun r => by
      have hf : (q * R).factorization r + s.factorization r = (rad (cofp p g)).factorization r := hqRs_fac r
      have hk : (rad (cofp p g)).factorization r ≤ 1 := hKg_sf r
      change s.factorization r ≤ 1; omega
    have hcop_qRs : Nat.Coprime (q * R) s := Nat.coprime_of_dvd fun r hrp h1 h2 => by
      have hf : (q * R).factorization r + s.factorization r = (rad (cofp p g)).factorization r := hqRs_fac r
      have hk : (rad (cofp p g)).factorization r ≤ 1 := hKg_sf r
      have ha : 1 ≤ (q * R).factorization r := (hrp.dvd_iff_one_le_factorization (Nat.mul_pos hqp.pos hRpos).ne').mp h1
      have hb : 1 ≤ s.factorization r := (hrp.dvd_iff_one_le_factorization hspos.ne').mp h2; omega
    have hcop_spK : Nat.Coprime s (p * K) := Nat.coprime_of_dvd fun r hrp hrs hrpK => by
      have hs1 : 1 ≤ s.factorization r := (hrp.dvd_iff_one_le_factorization hspos.ne').mp hrs
      have hf : (q * R).factorization r + s.factorization r = (rad (cofp p g)).factorization r := hqRs_fac r
      have hk : (rad (cofp p g)).factorization r ≤ 1 := hKg_sf r
      have hg1 : 1 ≤ (rad (cofp p g)).factorization r := by omega
      have hgc : r ∈ (cofp p g).primeFactors := by
        rw [rad_factorization] at hg1; by_contra hn; simp [hn] at hg1
      have hrne : r ≠ p := fun he => by subst he; exact not_p_mem_cofp_pf hp hgpos (by rwa [rad_primeFactors])
      have hrK : r ∣ K := (hrp.dvd_mul.mp hrpK).resolve_left fun h => hrne ((Nat.prime_dvd_prime_iff_eq hrp hp).mp h)
      have hK1 : 1 ≤ K.factorization r := (hrp.dvd_iff_one_le_factorization hKy.ne').mp hrK
      have hj0 := hnb r hrp (mem_pf_of_fac_pos (by
        have := fac_pos_of_mem hgc; rwa [cofp_factorization hp hgpos, if_neg hrne] at this))
      have hqR1 : 1 ≤ (q * R).factorization r := by
        rw [Nat.factorization_mul hqp.pos.ne' hRpos.ne', Finsupp.add_apply]
        by_cases hrq : r = q
        · rw [hrq, hqp.factorization_self]; omega
        · have hrf : R.factorization r + j.factorization r = K.factorization r := by simpa [hrq] using hR_fac r
          have hR1 : 1 ≤ R.factorization r := by omega
          exact Nat.le_add_left_of_le hR1
      omega
    have hL_dvd : ∀ r ∈ Lset p y, r ≠ q → r ∣ R := fun r hrL hrne => by
      obtain ⟨hrK, hge2⟩ := Finset.mem_filter.mp hrL
      have hrp := Nat.prime_of_mem_primeFactors hrK
      have hK1 : 1 ≤ K.factorization r := by
        change 1 ≤ (rad (cofp p y)).factorization r; rw [rad_factorization]; rw [rad_primeFactors] at hrK; simp [hrK]
      have hj0 : j.factorization r = 0 := by
        by_contra hnz; have hj1 := (Nat.squarefree_iff_factorization_le_one hjpos.ne').mp hsf r
        have := hy_fac r; simp only [hrne, ↓reduceIte, add_zero] at this
        have := hnb r hrp (mem_pf_of_fac_pos (by omega)); omega
      have hrf : R.factorization r + j.factorization r = K.factorization r := by simpa [hrne] using hR_fac r
      have hR1 : 1 ≤ R.factorization r := by omega
      exact (hrp.dvd_iff_one_le_factorization hRpos.ne').mpr hR1
    exact ⟨hqL, Nat.mem_divisors.mpr ⟨⟨q * j, hRqj.symm⟩, hKy.ne'⟩, hnot_qR, hL_dvd, hspos, hs_sf, hcop_spK,
      Nat.div_eq_of_eq_mul_left hRpos (by rw [mul_comm]; exact hRqj.symm), hqRs.symm, hcop_qRs,
      show g = D g * (p * q * R * s) by rw [show p * q * R * s = p * (q * R * s) by ring, hqRs, ← hrad_g, D_mul_rad g], hy_eq, hqj_dvd⟩
  have le_floor_of_bOpt_cut {c : ℝ} (hc0 : 0 < c) {p R s u : ℕ} (hRp : 0 < R) (hpp : 0 < p)
      (hcut : c ≤ (u : ℝ) / ((p * R * s : ℕ) : ℝ)) (hspos : 0 < s) :
      s < Nat.floor ((u : ℝ) / ((p : ℝ) * (R : ℝ) * c)) + 1 := by
    suffices s ≤ Nat.floor ((u : ℝ) / ((p : ℝ) * (R : ℝ) * c)) by omega
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by positivity)]
    have h1 : c * ((p * R * s : ℕ) : ℝ) ≤ (u : ℝ) := (le_div_iff₀ (by push_cast; positivity)).mp hcut
    push_cast at h1; linarith
  have sum_wBasicLin_in_le (A : Finset ℕ) (f : ℕ → ℕ)
      {y k : ℕ} (hypos : 0 < y) (hype : 1 ≤ y.factorization 3)
      (hprice : ∀ g ∈ A, Adm g y → y < f g → k * D y ≤ g) :
      ∑ g ∈ A, wBasicLin f g y ≤ IbasicLin (rad (cofp 3 y)) (Lset 3 y) k := by
    set K := rad (cofp 3 y); have hKy := rad_pos (cofp 3 y)
    have hy_eq_D : D y * (3 * K) = y := by rw [← rad_eq_p_mul_rad_cofp (by decide : Nat.Prime 3) hypos hype]; exact D_mul_rad y
    have hch1 : ∑ g ∈ A, wCh1 f g y ≤ Ich1 K (Lset 3 y) k := by
      let S := A.filter fun g => 33 ≤ g.factorization 3 ∧ D g ∣ y ∧ y < f g ∧
        Squarefree (y / D g) ∧ Nat.Coprime (y / D g) (rad g) ∧ wCh1 f g y ≠ 0
      rw [show ∑ g ∈ A, wCh1 f g y = ∑ g ∈ S, wCh1 f g y from
        (Finset.sum_subset (Finset.filter_subset _ _) fun g hg hn => by
          by_contra hnz; dsimp only [wCh1] at hnz
          by_cases h1 : 33 ≤ g.factorization 3 ∧ D g ∣ y ∧ y < f g
          · rw [if_pos h1] at hnz
            by_cases h2 : Squarefree (y / D g) ∧ Nat.Coprime (y / D g) (rad g)
            · exact hn (Finset.mem_filter.mpr ⟨hg, h1.1, h1.2.1, h1.2.2, h2.1, h2.2, by
                dsimp only [wCh1]; rw [if_pos h1, if_pos h2]; rwa [if_pos h2] at hnz⟩)
            · rw [if_neg h2] at hnz; exact hnz rfl
          · rw [if_neg h1] at hnz; exact hnz rfl).symm]
      let idx := (K.divisors.filter fun R => ∀ q ∈ Lset 3 y, q ∣ R).sigma fun R =>
        (sfc (3 * K) (Nat.floor ((K / R : ℕ) / ((3 : ℝ) * (R : ℝ) * ((3 : ℝ) / 7))) + 1)).filter fun s => k ≤ 3 ^ 2 * R ^ 2 * s
      let term : (R : ℕ) × ℕ → ℝ := fun x =>
        ((2194 : ℝ) / 1000) * Afunc (x.1 * x.2) * bOpt ((3 : ℝ) / 7) ((K / x.1 : ℕ) / ((3 * x.1 * x.2 : ℕ) : ℝ)) / (K / x.1 : ℕ)
      let φg : ℕ → (R : ℕ) × ℕ := fun g => ⟨K / (y / D g), rad (cofp 3 g) / (K / (y / D g))⟩
      have hIeq : Ich1 K (Lset 3 y) k = ∑ x ∈ idx, term x := by
        dsimp only [Ich1]; rw [Finset.sum_sigma]
      have hS1 : ∑ g ∈ S, wCh1 f g y = ∑ g ∈ S, term (φg g) := Finset.sum_congr rfl fun g hg => by
        obtain ⟨_, hg33, hd, hlt, hsf, hcop, _⟩ := Finset.mem_filter.mp hg
        have hgpos := pos_of_fac_pos (by omega : 0 < g.factorization 3)
        obtain ⟨_, _, _, _, _, _, hKu, hRs, _, _⟩ := recover_ch1 (by decide : Nat.Prime 3) hg33 hypos hd hsf hcop
        have hrg : rad g = 3 * (K / (y / D g)) * (rad (cofp 3 g) / (K / (y / D g))) := by
          rw [rad_eq_p_mul_rad_cofp (by decide : Nat.Prime 3) hgpos (by omega), mul_assoc]; congr 1
        dsimp only [wCh1]; rw [if_pos ⟨hg33, hd, hlt⟩, if_pos ⟨hsf, hcop⟩]; dsimp [term, φg]
        rw [hKu, ← hRs, ← hrg]
      have hS2 : ∑ x ∈ S.image φg, term x = ∑ g ∈ S, term (φg g) := Finset.sum_image fun g₁ h₁ g₂ h₂ heq => by
        obtain ⟨_, h1_33, hd1, _, hsf1, hcop1, _⟩ := Finset.mem_filter.mp h₁
        obtain ⟨_, h2_33, hd2, _, hsf2, hcop2, _⟩ := Finset.mem_filter.mp h₂
        obtain ⟨_, _, _, _, _, _, hKu1, _, hg1, hy1⟩ := recover_ch1 (by decide : Nat.Prime 3) h1_33 hypos hd1 hsf1 hcop1
        obtain ⟨_, _, _, _, _, _, hKu2, _, hg2, hy2⟩ := recover_ch1 (by decide : Nat.Prime 3) h2_33 hypos hd2 hsf2 hcop2
        have hR : (φg g₁).1 = (φg g₂).1 := congrArg Sigma.fst heq
        have hs : (φg g₁).2 = (φg g₂).2 := congrArg Sigma.snd heq
        have hj : y / D g₁ = y / D g₂ := by rw [← hKu1, ← hKu2]; exact congrArg (K / ·) hR
        have hjp : 0 < y / D g₂ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hy2; omega
        have hD : D g₁ = D g₂ := Nat.eq_of_mul_eq_mul_right hjp (by rw [← hj, hy1]; rw [hj, hy2])
        change g₁ = D g₁ * (3 * (φg g₁).1 * (φg g₁).2) at hg1
        change g₂ = D g₂ * (3 * (φg g₂).1 * (φg g₂).2) at hg2
        rw [hg1, hg2, hD, hR, hs]
      have hS3 : ∑ x ∈ S.image φg, term x ≤ ∑ x ∈ idx, term x :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨hgA, hg33, hd, hlt, hsf, hcop, hnz⟩ := Finset.mem_filter.mp hg
          have hgpos := pos_of_fac_pos (by omega : 0 < g.factorization 3)
          obtain ⟨hj_dvd, hRd, hL_d, hspos, hss, hcsp, hKu, hRs, hg_eq, hy_eq⟩ :=
            recover_ch1 (by decide : Nat.Prime 3) hg33 hypos hd hsf hcop
          have hrg : rad g = 3 * (K / (y / D g)) * (rad (cofp 3 g) / (K / (y / D g))) := by
            rw [rad_eq_p_mul_rad_cofp (by decide : Nat.Prime 3) hgpos (by omega), mul_assoc]; congr 1
          have hcut : ((3 : ℝ) / 7) ≤ ((y / D g : ℕ) : ℝ) / ((3 * (K / (y / D g)) * (rad (cofp 3 g) / (K / (y / D g))) : ℕ) : ℝ) := by
            by_contra hc; push Not at hc; apply hnz
            dsimp only [wCh1]; rw [if_pos ⟨hg33, hd, hlt⟩, if_pos ⟨hsf, hcop⟩, hrg]
            dsimp only [bOpt]; rw [if_pos hc]; simp
          have hjp : 0 < y / D g := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hy_eq; omega
          have hpk : k ≤ 3 ^ 2 * (K / (y / D g)) ^ 2 * (rad (cofp 3 g) / (K / (y / D g))) := by
            have h1 := hprice g hgA (by have := ch1_adm_and_bound (by decide : Nat.Prime 3) hgpos hg33 hjp hsf hcop; rw [hy_eq] at this; exact this.1) hlt
            set j := y / D g; set R := K / j; set s := rad (cofp 3 g) / R
            have hRj : R * j = K := Nat.div_mul_cancel hj_dvd
            have hm : k * D y * j ≤ 3 ^ 2 * R ^ 2 * s * D y * j :=
              calc k * D y * j ≤ g * j := Nat.mul_le_mul_right j h1
                _ = D g * j * (3 * R * s) := by
                  have hg' : g = D g * (3 * R * s) := hg_eq
                  exact (congrArg (· * j) hg').trans (by ring)
                _ = (D y * (3 * K)) * (3 * R * s) := by
                  have hy' : D g * j = D y * (3 * K) := hy_eq.trans hy_eq_D.symm
                  exact congrArg (· * (3 * R * s)) hy'
                _ = D y * (3 * (R * j)) * (3 * R * s) := by rw [hRj]
                _ = 3 ^ 2 * R ^ 2 * s * D y * j := by ring
            exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hm hjp) (D_pos_of_pos hypos)
          exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hRd, hL_d⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hspos,
              by rw [hKu]; exact le_floor_of_bOpt_cut (by norm_num : (0 : ℝ) < 3 / 7) (Nat.pos_of_mem_divisors hRd) (by decide : Nat.Prime 3).pos hcut hspos⟩,
              hss, hcsp⟩, hpk⟩⟩)
          fun x _ _ => by
            dsimp [term]; have := (by norm_num : (0 : ℝ) < 2194 / 1000); have := Afunc_pos (x.1 * x.2)
            have := bOpt_nonneg (by norm_num : (0 : ℝ) < 3 / 7) (by norm_num : (3 : ℝ) / 7 < 1) ((K / x.1 : ℕ) / ((3 * x.1 * x.2 : ℕ) : ℝ)); positivity
      linarith
    have hq2_term (q : ℕ) (hqf : q ∈ (Lset 3 y).filter (fun q => q ≤ 0)) :
        ∑ g ∈ A, wChQ2Term f q g y ≤ IchQ2Slice K (Lset 3 y) q k := by
      have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hqf).1).1
      let S := A.filter fun g => 33 ≤ g.factorization 3 ∧ q ∈ (rad (cofp 3 g)).primeFactors ∧
        q ≤ 0 ∧ g.factorization q = 1 ∧ D g * q ^ 2 ∣ y ∧ y < f g ∧
        Squarefree (y / (D g * q ^ 2)) ∧ Nat.Coprime (y / (D g * q ^ 2)) (rad g) ∧ wChQ2Term f q g y ≠ 0
      rw [show ∑ g ∈ A, wChQ2Term f q g y = ∑ g ∈ S, wChQ2Term f q g y from
        (Finset.sum_subset (Finset.filter_subset _ _) fun g hg hn => by
          by_contra hnz; dsimp only [wChQ2Term] at hnz
          by_cases h1 : 33 ≤ g.factorization 3 ∧ q ∈ (rad (cofp 3 g)).primeFactors ∧
              q ≤ 0 ∧ g.factorization q = 1 ∧ D g * q ^ 2 ∣ y ∧ y < f g
          · rw [if_pos h1] at hnz
            by_cases h2 : Squarefree (y / (D g * q ^ 2)) ∧ Nat.Coprime (y / (D g * q ^ 2)) (rad g)
            · exact hn (Finset.mem_filter.mpr ⟨hg, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1,
                h1.2.2.2.2.2, h2.1, h2.2, by dsimp only [wChQ2Term]; rw [if_pos h1, if_pos h2]; rwa [if_pos h2] at hnz⟩)
            · rw [if_neg h2] at hnz; exact hnz rfl
          · rw [if_neg h1] at hnz; exact hnz rfl).symm]
      let idx := (K.divisors.filter fun R => ¬ q ∣ R ∧ ∀ r ∈ Lset 3 y, r ≠ q → r ∣ R).sigma fun R =>
        (sfc (3 * K) (Nat.floor ((K / R : ℕ) / ((3 : ℝ) * (R : ℝ) * ((3 : ℝ) / 7))) + 1)).filter fun s => k ≤ 3 ^ 2 * R ^ 2 * s
      let term : (R : ℕ) × ℕ → ℝ := fun x =>
        (fun _ : ℕ => (0 : ℝ)) q * ((q : ℝ) + 1) * (((2194 : ℝ) / 1000) * Afunc (x.1 * x.2) * bOpt ((3 : ℝ) / 7) ((K / x.1 : ℕ) / ((3 * x.1 * x.2 : ℕ) : ℝ)) / (K / x.1 : ℕ))
      let φg : ℕ → (R : ℕ) × ℕ := fun g =>
        ⟨K / (q * (y / (D g * q ^ 2))), rad (cofp 3 g) / (q * (K / (q * (y / (D g * q ^ 2)))))⟩
      have hIeq : IchQ2Slice K (Lset 3 y) q k = ∑ x ∈ idx, term x := by
        dsimp only [IchQ2Slice]; rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma]
      have hS1 : ∑ g ∈ S, wChQ2Term f q g y = ∑ g ∈ S, term (φg g) := Finset.sum_congr rfl fun g hg => by
        obtain ⟨_, hg33, hqg, hqle, hq1, hd, hlt, hsf, hcop, _⟩ := Finset.mem_filter.mp hg
        have hgpos := pos_of_fac_pos (by omega : 0 < g.factorization 3)
        obtain ⟨_, hRd, hnqR, _, hspos, _, _, hKu, hqRs, hcqRs, _, hy_eq, _⟩ :=
          recover_chQ2 (by decide : Nat.Prime 3) hg33 hqg hq1 hypos hd hsf hcop
        set j := y / (D g * q ^ 2); set R := K / (q * j); set s := rad (cofp 3 g) / (q * R)
        have hRpos := Nat.pos_of_mem_divisors hRd
        have hjp : 0 < j := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hy_eq; omega
        have hA : Afunc (rad (cofp 3 g)) = (((q : ℝ) + 1) / (q : ℝ)) * Afunc (R * s) := by
          rw [hqRs, show q * R * s = q * (R * s) by ring,
            Afunc_mul_coprime hqp.pos (Nat.mul_pos hRpos hspos)
              (Nat.Coprime.mul_right (hqp.coprime_iff_not_dvd.mpr hnqR) (Nat.Coprime.coprime_dvd_left (dvd_mul_right q R) hcqRs)),
            Afunc_prime hqp]
        have hr : (((q ^ 2 * j : ℕ) : ℝ) / (rad g : ℝ)) = ((K / R : ℕ) : ℝ) / ((3 * R * s : ℕ) : ℝ) := by
          rw [rad_eq_p_mul_rad_cofp (by decide : Nat.Prime 3) hgpos (by omega), hqRs, hKu]
          have : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqp.ne_zero; push_cast; field_simp
        have : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqp.ne_zero
        have : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hjp.ne'
        have hR_eq : K / (q * (y / (D g * q ^ 2))) = R := rfl
        have hs_eq : rad (cofp 3 g) / (q * (K / (q * (y / (D g * q ^ 2))))) = s := rfl
        dsimp only [wChQ2Term]; rw [if_pos ⟨hg33, hqg, hqle, hq1, hd, hlt⟩, if_pos ⟨hsf, hcop⟩]; dsimp [term, φg]
        rw [hR_eq, hs_eq, hA, hr, hKu]; change _ / (j : ℝ) = _; push_cast; field_simp
      have hS2 : ∑ x ∈ S.image φg, term x = ∑ g ∈ S, term (φg g) := Finset.sum_image fun g₁ h₁ g₂ h₂ heq => by
        obtain ⟨_, h1_33, hq1g, _, h1q1, hd1, _, hsf1, hcop1, _⟩ := Finset.mem_filter.mp h₁
        obtain ⟨_, h2_33, hq2g, _, h2q1, hd2, _, hsf2, hcop2, _⟩ := Finset.mem_filter.mp h₂
        obtain ⟨_, _, _, _, _, _, _, hKu1, _, _, hg1, hy1, _⟩ := recover_chQ2 (by decide : Nat.Prime 3) h1_33 hq1g h1q1 hypos hd1 hsf1 hcop1
        obtain ⟨_, _, _, _, _, _, _, hKu2, _, _, hg2, hy2, _⟩ := recover_chQ2 (by decide : Nat.Prime 3) h2_33 hq2g h2q1 hypos hd2 hsf2 hcop2
        have hR : (φg g₁).1 = (φg g₂).1 := congrArg Sigma.fst heq
        have hs : (φg g₁).2 = (φg g₂).2 := congrArg Sigma.snd heq
        have hqj : q * (y / (D g₁ * q ^ 2)) = q * (y / (D g₂ * q ^ 2)) := by
          rw [← hKu1, ← hKu2]; exact congrArg (K / ·) hR
        have hj := Nat.eq_of_mul_eq_mul_left hqp.pos hqj
        have hjp : 0 < y / (D g₂ * q ^ 2) := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hy2; omega
        have hD : D g₁ * q ^ 2 = D g₂ * q ^ 2 := Nat.eq_of_mul_eq_mul_right hjp (by rw [← hj, hy1]; rw [hj, hy2])
        have hD' : D g₁ = D g₂ := Nat.eq_of_mul_eq_mul_right (pow_pos hqp.pos 2) hD
        change g₁ = D g₁ * (3 * q * (φg g₁).1 * (φg g₁).2) at hg1
        change g₂ = D g₂ * (3 * q * (φg g₂).1 * (φg g₂).2) at hg2
        rw [hg1, hg2, hD', hR, hs]
      have hS3 : ∑ x ∈ S.image φg, term x ≤ ∑ x ∈ idx, term x :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨hgA, hg33, hqg, hqle, hq1, hd, hlt, hsf, hcop, hnz⟩ := Finset.mem_filter.mp hg
          have hgpos := pos_of_fac_pos (by omega : 0 < g.factorization 3)
          obtain ⟨_, hRd, hnqR, hLd, hspos, hss, hcsp, hKu, hqRs, _, hg_eq, hy_eq, hqj_dvd⟩ :=
            recover_chQ2 (by decide : Nat.Prime 3) hg33 hqg hq1 hypos hd hsf hcop
          set j := y / (D g * q ^ 2); set R := K / (q * j); set s := rad (cofp 3 g) / (q * R)
          have hjp : 0 < j := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hy_eq; omega
          have hr : (((q ^ 2 * j : ℕ) : ℝ) / (rad g : ℝ)) = ((K / R : ℕ) : ℝ) / ((3 * R * s : ℕ) : ℝ) := by
            rw [rad_eq_p_mul_rad_cofp (by decide : Nat.Prime 3) hgpos (by omega), hqRs, hKu]
            have : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqp.ne_zero; push_cast; field_simp
          have hcut : ((3 : ℝ) / 7) ≤ ((K / R : ℕ) : ℝ) / ((3 * R * s : ℕ) : ℝ) := by
            by_contra hc; push Not at hc; apply hnz
            dsimp only [wChQ2Term]; rw [if_pos ⟨hg33, hqg, hqle, hq1, hd, hlt⟩, if_pos ⟨hsf, hcop⟩]
            rw [show (((q ^ 2 * (y / (D g * q ^ 2)) : ℕ) : ℝ) / (rad g : ℝ)) = _ from hr]
            dsimp only [bOpt]; rw [if_pos hc]; simp
          have hpk : k ≤ 3 ^ 2 * R ^ 2 * s := by
            have h1 := hprice g hgA (by have := chQ2_adm_and_bound (by decide : Nat.Prime 3) hgpos hg33 hqg hq1 hjp hsf hcop; rw [hy_eq] at this; exact this.1) hlt
            have hRqj : R * (q * j) = K := Nat.div_mul_cancel hqj_dvd
            have hm : k * D y * q ^ 2 * j ≤ 3 ^ 2 * R ^ 2 * s * D y * q ^ 2 * j :=
              calc k * D y * q ^ 2 * j = (k * D y) * (q ^ 2 * j) := by ring
                _ ≤ g * (q ^ 2 * j) := Nat.mul_le_mul_right _ h1
                _ = (D g * q ^ 2 * j) * (3 * q * R * s) := by
                  have hg' : g = D g * (3 * q * R * s) := hg_eq
                  exact (congrArg (· * (q ^ 2 * j)) hg').trans (by ring)
                _ = (D y * (3 * K)) * (3 * q * R * s) := by
                  have hy' : D g * q ^ 2 * j = D y * (3 * K) := hy_eq.trans hy_eq_D.symm
                  exact congrArg (· * (3 * q * R * s)) hy'
                _ = D y * (3 * (R * (q * j))) * (3 * q * R * s) := by rw [hRqj]
                _ = 3 ^ 2 * R ^ 2 * s * D y * q ^ 2 * j := by ring
            exact Nat.le_of_mul_le_mul_right
              (Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hm hjp) (pow_pos hqp.pos 2)) (D_pos_of_pos hypos)
          have hcut' : ((3 : ℝ) / 7) ≤ ((q * j : ℕ) : ℝ) / ((3 * R * s : ℕ) : ℝ) := by rwa [← hKu]
          exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hRd, hnqR, hLd⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hspos,
              by rw [hKu]; exact le_floor_of_bOpt_cut (by norm_num : (0 : ℝ) < 3 / 7) (Nat.pos_of_mem_divisors hRd) (by decide : Nat.Prime 3).pos hcut' hspos⟩,
              hss, hcsp⟩, hpk⟩⟩)
          fun x _ _ => by
            dsimp [term]; have := (fun (_ : ℕ) => (le_rfl : (0 : ℝ) ≤ 0)) q; have := (by norm_num : (0 : ℝ) < 2194 / 1000); have := Afunc_pos (x.1 * x.2)
            have := bOpt_nonneg (by norm_num : (0 : ℝ) < 3 / 7) (by norm_num : (3 : ℝ) / 7 < 1) ((K / x.1 : ℕ) / ((3 * x.1 * x.2 : ℕ) : ℝ)); positivity
      linarith
    simp only [wBasicLin, Finset.sum_add_distrib, IbasicLin]
    refine add_le_add hch1 ?_
    let Qset := (Lset 3 y).filter (fun q => q ≤ 0)
    have hswap : ∑ g ∈ A, wChQ2 f g y = ∑ q ∈ Qset, ∑ g ∈ A, wChQ2Term f q g y := by
      rw [Finset.sum_congr rfl fun g _ => show wChQ2 f g y = ∑ q ∈ Qset, wChQ2Term f q g y from by
        dsimp only [wChQ2]; let Sg := (rad (cofp 3 g)).primeFactors.filter (fun q => q ≤ 0)
        exact (Finset.sum_subset Finset.inter_subset_left fun q hq hn => by
          dsimp only [wChQ2Term]; by_cases ha: 33 ≤ g.factorization 3 ∧ q ∈ (rad (cofp 3 g)).primeFactors ∧
              q ≤ 0 ∧ g.factorization q = 1 ∧ D g * q ^ 2 ∣ y ∧ y < f g
          · rw [if_pos ha]
            by_cases hb : Squarefree (y / (D g * q ^ 2)) ∧ Nat.Coprime (y / (D g * q ^ 2)) (rad g)
            · exact absurd (Finset.mem_inter.mpr ⟨hq, Finset.mem_filter.mpr
                ⟨(recover_chQ2 (by decide : Nat.Prime 3) ha.1 ha.2.1 ha.2.2.2.1 hypos ha.2.2.2.2.1 hb.1 hb.2).1, ha.2.2.1⟩⟩) hn
            · exact if_neg hb
          · exact if_neg ha).symm.trans (Finset.sum_subset Finset.inter_subset_right fun q hq hn => by
          dsimp only [wChQ2Term]; rw [if_neg fun ha => hn (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨ha.2.1, ha.2.2.1⟩, hq⟩)])]
      exact Finset.sum_comm
    rw [hswap]; exact Finset.sum_le_sum hq2_term
  have sum_wBasicLin_in_unrestricted_le (A : Finset ℕ) (f : ℕ → ℕ)
      {y : ℕ} (hypos : 0 < y) (hype : 1 ≤ y.factorization 3) :
      ∑ g ∈ A, wBasicLin f g y ≤ IbasicLin (rad (cofp 3 y)) (Lset 3 y) 0 :=
    sum_wBasicLin_in_le A f hypos hype fun _ _ _ _ => by simp
  let cof3 (h : ℕ) : ℕ := cofp 3 h
  let zPot (t : ℕ) : ℝ :=
    match t with
    | 2 => 260 / 1000
    | _ => 0
  let Z (h : ℕ) : ℝ := zPot (cof3 h)
  let oRules : List (ℕ × ℕ × ℕ) := [(2, 1, 140), (2, 4, 270)]
  let wRules : List (ℕ × ℕ × ℕ) := [
    (1, 5, 86), (1, 7, 151), (2, 4, 113),
    (4, 8, 206), (4, 10, 46), (4, 14, 62), (4, 22, 62), (4, 26, 62),
    (7, 26, 4), (7, 29, 4), (7, 31, 4), (7, 34, 4),
    (8, 16, 29), (10, 7, 13), (11, 7, 18), (11, 14, 22),
    (13, 7, 16), (13, 14, 19),
    (17, 7, 33), (17, 10, 20), (17, 11, 16), (17, 13, 18), (17, 14, 37),
    (19, 7, 25), (19, 10, 12), (19, 13, 10), (19, 14, 29)
  ]
  let aRules : List (ℕ × ℕ × ℕ) := [
    (13, 37, 65), (19, 23, 40), (19, 29, 35), (19, 31, 75),
    (22, 47, 30), (26, 37, 65), (35, 41, 215), (65, 67, 180),
    (70, 73, 175), (130, 131, 105)
  ]
  let r2Rules : List (ℕ × ℕ × ℕ × ℕ) := [
    (2, 2, 5, 170), (2, 2, 11, 100), (26, 2, 11, 30), (35, 5, 43, 70),
    (65, 5, 71, 110),
    (130, 2, 37, 85), (130, 5, 37, 85), (130, 10, 37, 85)
  ]
  let specialKs : List ℕ := [35, 37, 41, 47, 65, 67, 70, 73, 74, 130, 131, 185, 215, 355, 370]
  let validK (K k : ℕ) : Prop :=
    0 < k ∧ ∀ q : ℕ, q.Prime → q = 3 ∨ q ∣ K →
      ¬ (q ∣ k) ∨ (q ^ 2 ∣ k ∧ ¬ (q ^ 3 ∣ k))
  let legalCof (a b : ℕ) : Prop :=
    0 < a ∧ 0 < b ∧ ¬ (3 ∣ a) ∧ ¬ (3 ∣ b) ∧
      ∀ q : ℕ, q.Prime → q ≠ 3 →
        (a.factorization q = 0 ∧ b.factorization q = 0) ∨
        a.factorization q + 1 = b.factorization q ∨
        b.factorization q + 1 = a.factorization q
  have prime3 : Nat.Prime 3 := by decide
  have cof3_spec {h : ℕ} (hh : 0 < h) :
      0 < cof3 h ∧ ¬ (3 ∣ cof3 h) ∧ 3 ^ h.factorization 3 * cof3 h = h :=
    let ⟨hm, hp, hnd⟩ := cofp_spec prime3 hh
    ⟨hp, hnd, hm.symm⟩
  have cof3_factorization {h q : ℕ} (hh : 0 < h) :
      (cof3 h).factorization q = if q = 3 then 0 else h.factorization q :=
    cofp_factorization prime3 hh
  have cof3_of_mul {e t : ℕ} (ht : 0 < t) (hndvd : ¬ (3 ∣ t)) :
      (3 ^ e * t).factorization 3 = e ∧ cof3 (3 ^ e * t) = t := by
    have hfe : (3 ^ e * t).factorization 3 = e := by
      rw [Nat.factorization_mul (by positivity) ht.ne', Finsupp.add_apply,
        prime3.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
    refine ⟨hfe, ?_⟩
    dsimp only [cof3, cofp]; rw [hfe, Nat.mul_div_cancel_left _ (by positivity)]
  have D_eq_three_pow_mul {h : ℕ} (hh : 0 < h) (h3 : 1 ≤ h.factorization 3) :
      D h = 3 ^ (h.factorization 3 - 1) * D (cof3 h) := by
    have ⟨htp, hnd, hmul⟩ := cof3_spec hh
    have hcop : Nat.Coprime (3 ^ h.factorization 3) (cof3 h) :=
      (prime3.coprime_iff_not_dvd.mpr hnd).pow_left _
    have hr : rad h = 3 * rad (cof3 h) := by
      conv_lhs => rw [← hmul]
      rw [rad_mul_coprime (by positivity) htp hcop, rad_pow prime3 (by omega)]
    have hDr : D h * rad h = 3 ^ (h.factorization 3 - 1) * D (cof3 h) * rad h := by
      rw [D_mul_rad, hr]
      calc h = 3 ^ h.factorization 3 * cof3 h := hmul.symm
        _ = (3 ^ (h.factorization 3 - 1) * 3) * (D (cof3 h) * rad (cof3 h)) := by
            rw [← pow_succ, show h.factorization 3 - 1 + 1 = h.factorization 3 by omega, D_mul_rad]
        _ = 3 ^ (h.factorization 3 - 1) * D (cof3 h) * (3 * rad (cof3 h)) := by ring
    exact Nat.eq_of_mul_eq_mul_right (rad_pos h) hDr
  have fac_le_one_of_sqfree {n q : ℕ} (hsf : Squarefree n) : n.factorization q ≤ 1 := by
    by_cases hqp : q.Prime
    · by_contra hgt; push Not at hgt
      have hq2 : q * q ∣ n := by
        rw [← sq]
        exact (Nat.pow_dvd_pow q (by omega : 2 ≤ n.factorization q)).trans (Nat.ordProj_dvd n q)
      exact hqp.not_isUnit (hsf q hq2)
    · rw [Nat.factorization_eq_zero_of_not_prime n hqp]; omega
  have adm_of_legalCof {e a b : ℕ} (he : 33 ≤ e) (hl : legalCof a b) :
      Adm (3 ^ e * a) (3 ^ (e - 1) * b) := by
    obtain ⟨ha, hb, h3a, h3b, hq⟩ := hl
    have hpos1 : 0 < 3 ^ e * a := by positivity
    have hpos2 : 0 < 3 ^ (e - 1) * b := by positivity
    refine ⟨hpos2, ?_, fun q hqmem => ?_⟩
    · have h3g : 3 ∣ Nat.gcd (3 ^ (e - 1) * b) (3 ^ e * a) :=
        Nat.dvd_gcd (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) b)
          (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) a)
      have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos2) h3g; omega
    · have hqp := (Nat.mem_primeFactors.mp hqmem).1
      have hf1 : (3 ^ e * a).factorization q = (if q = 3 then e else 0) + a.factorization q := by
        rw [Nat.factorization_mul (by positivity) ha.ne', Finsupp.add_apply,
          prime3.factorization_pow, Finsupp.single_apply]
        by_cases h : q = 3 <;> simp [h, eq_comm]
      have hf2 : (3 ^ (e - 1) * b).factorization q = (if q = 3 then e - 1 else 0) + b.factorization q := by
        rw [Nat.factorization_mul (by positivity) hb.ne', Finsupp.add_apply,
          prime3.factorization_pow, Finsupp.single_apply]
        by_cases h : q = 3 <;> simp [h, eq_comm]
      have h1pos : 0 < (3 ^ e * a).factorization q :=
        hqp.factorization_pos_of_dvd hpos1.ne' (Nat.mem_primeFactors.mp hqmem).2.1
      rw [hf1, hf2]
      by_cases h3 : q = 3
      · subst h3
        rw [Nat.factorization_eq_zero_of_not_dvd h3a, Nat.factorization_eq_zero_of_not_dvd h3b]
        simp only [if_true, add_zero]; omega
      · simp only [if_neg h3, zero_add] at h1pos ⊢
        rw [hf1, if_neg h3, zero_add] at h1pos
        rcases hq q hqp h3 with ⟨hz, _⟩ | hup | hdn <;> omega
  have adm_of_legalCof_rev {e a b : ℕ} (he : 33 ≤ e) (hl : legalCof a b) :
      Adm (3 ^ (e - 1) * b) (3 ^ e * a) := by
    obtain ⟨ha, hb, h3a, h3b, hq⟩ := hl
    have hpos1 : 0 < 3 ^ e * a := by positivity
    have hpos2 : 0 < 3 ^ (e - 1) * b := by positivity
    refine ⟨hpos1, ?_, fun q hqmem => ?_⟩
    · have h3g : 3 ∣ Nat.gcd (3 ^ e * a) (3 ^ (e - 1) * b) :=
        Nat.dvd_gcd (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) a)
          (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) b)
      have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos1) h3g; omega
    · have hqp := (Nat.mem_primeFactors.mp hqmem).1
      have hf1 : (3 ^ e * a).factorization q = (if q = 3 then e else 0) + a.factorization q := by
        rw [Nat.factorization_mul (by positivity) ha.ne', Finsupp.add_apply,
          prime3.factorization_pow, Finsupp.single_apply]
        by_cases h : q = 3 <;> simp [h, eq_comm]
      have hf2 : (3 ^ (e - 1) * b).factorization q = (if q = 3 then e - 1 else 0) + b.factorization q := by
        rw [Nat.factorization_mul (by positivity) hb.ne', Finsupp.add_apply,
          prime3.factorization_pow, Finsupp.single_apply]
        by_cases h : q = 3 <;> simp [h, eq_comm]
      have h2pos : 0 < (3 ^ (e - 1) * b).factorization q :=
        hqp.factorization_pos_of_dvd hpos2.ne' (Nat.mem_primeFactors.mp hqmem).2.1
      rw [hf1, hf2]
      by_cases h3 : q = 3
      · subst h3
        rw [Nat.factorization_eq_zero_of_not_dvd h3a, Nat.factorization_eq_zero_of_not_dvd h3b]
        simp only [if_true, add_zero]; omega
      · simp only [if_neg h3, zero_add] at h2pos ⊢
        rw [hf2, if_neg h3, zero_add] at h2pos
        rcases hq q hqp h3 with ⟨_, hz⟩ | hup | hdn <;> omega
  have SbasicLin_P3_eq (K : ℕ) (L : Finset ℕ) (k : ℕ) :
      SbasicLin K L k = SbasicLin K ∅ k := by
    dsimp only [SbasicLin]; simp
  have IbasicLin_P3_eq (K : ℕ) (L : Finset ℕ) (k : ℕ) :
      IbasicLin K L k = Ich1 K L k := by
    dsimp only [IbasicLin, IchQ2Slice]; simp
  have IbasicLin_P3_le_empty (K : ℕ) (L : Finset ℕ) (k : ℕ) :
      IbasicLin K L k ≤ IbasicLin K ∅ k := by
    rw [IbasicLin_P3_eq, IbasicLin_P3_eq]; dsimp only [Ich1]; refine Finset.sum_le_sum_of_subset_of_nonneg (fun R hR =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1, fun _ h => by simp at h⟩) fun R _ _ =>
      Finset.sum_nonneg fun s _ => ?_
    have := (by norm_num : (0 : ℝ) < 2194 / 1000); have := Afunc_pos (R * s)
    have := bOpt_nonneg (by norm_num : (0 : ℝ) < 3 / 7) (by norm_num : (3 : ℝ) / 7 < 1) (((K / R : ℕ) : ℝ) / ((3 * R * s : ℕ) : ℝ))
    positivity
  have zPot_nonneg (t : ℕ) : 0 ≤ zPot t := by dsimp only [zPot]; split <;> norm_num
  have zPot_le_one (t : ℕ) : zPot t ≤ 1 := by dsimp only [zPot]; split <;> norm_num
  have Z_nonneg (h : ℕ) : 0 ≤ Z h := zPot_nonneg _
  have Z_le_200 (h : ℕ) : Z h ≤ 200 := (zPot_le_one _).trans (by norm_num)
  have Z_zero_of_big_fac {h : ℕ} (hq : ∃ q : ℕ, q.Prime ∧ q ≠ 3 ∧ 32 ≤ h.factorization q) :
      Z h = 0 := by
    obtain ⟨q, hqp, hq3, hq32⟩ := hq
    by_cases hh : h = 0; · simp [hh] at hq32
    have hhpos : 0 < h := Nat.pos_of_ne_zero hh
    have hcof_pos : 0 < cof3 h := (cof3_spec hhpos).1
    have hfc : (cof3 h).factorization q = h.factorization q := by
      rw [cof3_factorization hhpos, if_neg hq3]
    have hge : 2 ^ 32 ≤ cof3 h :=
      (Nat.pow_le_pow_left hqp.two_le 32).trans
        ((Nat.pow_le_pow_right hqp.pos (hfc ▸ hq32)).trans
          (Nat.le_of_dvd hcof_pos (Nat.ordProj_dvd _ q)))
    have hc2 : cof3 h ≠ 2 := by
      intro h2; rw [h2] at hge; norm_num at hge
    dsimp only [Z, zPot]
    cases hc : cof3 h with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => exact absurd hc hc2
        | succ _ => rfl
  have fac_eq_zero_of_not_dvd {n q : ℕ} (h : ¬ q ∣ n) : n.factorization q = 0 :=
    Nat.factorization_eq_zero_of_not_dvd h
  let vpAux (q : ℕ) (f x c : ℕ) : ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ c => c)
      (fun _ ih x c => if x % q = 0 then ih (x / q) (c + 1) else c) f x c
  have vpAux_eq_fac {q x : ℕ} (hq : q.Prime) (hx : 0 < x) (hlt : x < q ^ 6) :
      vpAux q 6 x 0 = x.factorization q := by
    dsimp only [vpAux]; rw [vpAuxGo_spec_top hq 6 x 0 hx hlt, zero_add]
  have isPrimeSmall_of_prime {p : ℕ} (hp : p.Prime) :
      ((List.range p).all fun d => d < 2 || d * d > p || p % d != 0) = true := by
    rw [List.all_eq_true]; intro d _
    by_cases h1 : d < 2; · simp [h1]
    by_cases h2 : d * d > p; · simp [h2]
    simp only [h1, h2, decide_false, Bool.false_or, bne_iff_ne, ne_eq]
    intro hmod
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
    · omega
    · nlinarith
  let legalCofStep (a b q : ℕ) : Bool :=
    let va := vpAux q 6 a 0; let vb := vpAux q 6 b 0
    (va == 0 && vb == 0) || va + 1 == vb || vb + 1 == va
  let isPrimeB (q : ℕ) : Bool := q ≥ 2 && (List.range q).all fun d => d < 2 || d * d > q || q % d != 0
  let legalCofB (a b : ℕ) : Bool :=
    decide (0 < a ∧ 0 < b ∧ ¬ (3 ∣ a) ∧ ¬ (3 ∣ b) ∧ a ≤ 34 ∧ b ≤ 34) &&
      (List.range 35).all fun q => if isPrimeB q && q != 3 then legalCofStep a b q else true
  have legalCof_of_B {a b : ℕ} (h : legalCofB a b = true) : legalCof a b := by
    simp only [legalCofB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨ha, hb, h3a, h3b, ha34, hb34⟩, hqall⟩ := h
    refine ⟨ha, hb, h3a, h3b, fun q hqp hq3 => ?_⟩
    by_cases hlt : q < 35
    · have hq := hqall q hlt
      have hpb : isPrimeB q = true := by
        simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hqp.two_le, isPrimeSmall_of_prime hqp⟩
      simp only [hpb, bne_iff_ne, ne_eq, hq3, not_false_eq_true] at hq
      have hq' : ((vpAux q 6 a 0 == 0 && vpAux q 6 b 0 == 0) || vpAux q 6 a 0 + 1 == vpAux q 6 b 0 ||
          vpAux q 6 b 0 + 1 == vpAux q 6 a 0) = true := by
        simpa [legalCofStep] using hq
      have ha6 : a < q ^ 6 := lt_of_le_of_lt ha34 (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left hqp.two_le 6))
      have hb6 : b < q ^ 6 := lt_of_le_of_lt hb34 (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left hqp.two_le 6))
      rw [vpAux_eq_fac hqp ha ha6, vpAux_eq_fac hqp hb hb6] at hq'
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hq'
      rcases hq' with (⟨h1, h2⟩ | h1) | h1
      · left; exact ⟨h1, h2⟩
      · right; left; exact h1
      · right; right; exact h1
    · left
      exact ⟨fac_eq_zero_of_not_dvd fun hd => by have := Nat.le_of_dvd ha hd; omega,
             fac_eq_zero_of_not_dvd fun hd => by have := Nat.le_of_dvd hb hd; omega⟩
  have oRules_legal : ∀ r ∈ oRules,
      r.1 ≤ 34 ∧ r.2.1 ≤ 34 ∧ r.1 ≠ r.2.1 ∧ legalCof r.1 r.2.1 := by
    have hall : ∀ r ∈ oRules, r.1 ≤ 34 ∧ r.2.1 ≤ 34 ∧ r.1 ≠ r.2.1 ∧ legalCofB r.1 r.2.1 = true := by decide
    intro r hr; obtain ⟨h1, h2, h3, hB⟩ := hall r hr
    exact ⟨h1, h2, h3, legalCof_of_B hB⟩
  have wRules_legal : ∀ r ∈ wRules,
      r.1 ≤ 34 ∧ r.2.1 ≤ 34 ∧ r.1 ≠ r.2.1 ∧ legalCof r.1 r.2.1 ∧ legalCof r.2.1 r.1 := by
    have hall : ∀ r ∈ wRules, r.1 ≤ 34 ∧ r.2.1 ≤ 34 ∧ r.1 ≠ r.2.1 ∧ legalCofB r.1 r.2.1 = true ∧ legalCofB r.2.1 r.1 = true := by decide
    intro r hr; obtain ⟨h1, h2, h3, hB1, hB2⟩ := hall r hr
    exact ⟨h1, h2, h3, legalCof_of_B hB1, legalCof_of_B hB2⟩
  have v27_legal : legalCof 2 7 ∧ legalCof 7 2 := by
    have h1 : legalCof 2 7 := legalCof_of_B (by decide)
    refine ⟨h1, h1.2.1, h1.1, h1.2.2.2.1, h1.2.2.1, fun q hqp hq3 => ?_⟩
    rcases h1.2.2.2.2 q hqp hq3 with h0 | h1' | h2'
    · left; exact ⟨h0.2, h0.1⟩
    · right; right; exact h1'
    · right; left; exact h2'
  have factor_lt32_of_le34 {n q : ℕ} (hn : 0 < n) (hn34 : n ≤ 34) (hq : q.Prime) :
      n.factorization q < 32 := by
    by_contra hge; push Not at hge
    have : 2 ^ 32 ≤ n :=
      (Nat.pow_le_pow_left hq.two_le 32).trans
        ((Nat.pow_le_pow_right hq.pos hge).trans (Nat.le_of_dvd hn (Nat.ordProj_dvd _ q)))
    omega
  have mkSqf_of_check {n B : ℕ} (hn : 0 < n) (hB : n < (B + 1) * (B + 1))
      (h : ((List.range (B + 1)).all fun d => d < 2 || n % (d * d) != 0) = true) : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp ⟨m, hm⟩
    have hmp : 0 < m := Nat.pos_of_ne_zero (by intro hm0; simp [hm0] at hm; omega)
    have hpB : p < B + 1 := by nlinarith
    rw [List.all_eq_true] at h
    have hd := h p (List.mem_range.mpr hpB)
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hd
    rcases hd with h2 | hmod
    · have := hp.two_le; omega
    · exact hmod (Nat.mod_eq_zero_of_dvd ⟨m, hm⟩)
  have aRules_spec : ∀ r ∈ aRules,
      0 < r.1 ∧ 0 < r.2.1 ∧ ¬ (3 ∣ r.1) ∧ ¬ (3 ∣ r.2.1) ∧
      Squarefree r.1 ∧ Squarefree r.2.1 ∧ r.1 < r.2.1 ∧ Nat.Coprime r.1 r.2.1 := by
    have hchk : ∀ r ∈ aRules,
        0 < r.1 ∧ 0 < r.2.1 ∧ ¬ (3 ∣ r.1) ∧ ¬ (3 ∣ r.2.1) ∧ r.1 < r.2.1 ∧ Nat.Coprime r.1 r.2.1 ∧
        r.1 < 15 * 15 ∧ r.2.1 < 15 * 15 ∧
        ((List.range 15).all fun d => d < 2 || r.1 % (d * d) != 0) = true ∧
        ((List.range 15).all fun d => d < 2 || r.2.1 % (d * d) != 0) = true := by decide
    intro r hr
    obtain ⟨ha, hb, h3a, h3b, hlt, hcop, haB, hbB, hsa, hsb⟩ := hchk r hr
    exact ⟨ha, hb, h3a, h3b, mkSqf_of_check ha haB hsa, mkSqf_of_check hb hbB hsb, hlt, hcop⟩
  have r2Rules_spec : ∀ r ∈ r2Rules,
      0 < r.1 ∧ 1 < r.2.1 ∧ 0 < r.2.2.1 ∧
      ¬ (3 ∣ r.1) ∧ ¬ (3 ∣ r.2.2.1) ∧
      Squarefree r.1 ∧ Squarefree r.2.1 ∧ Squarefree r.2.2.1 ∧
      r.2.1 ∣ r.1 ∧ Nat.Coprime r.2.1 r.2.2.1 ∧
      Nat.Coprime r.1 r.2.2.1 ∧ Squarefree (r.2.1 * r.2.2.1) := by
    have hchk : ∀ r ∈ r2Rules,
        0 < r.1 ∧ 1 < r.2.1 ∧ 0 < r.2.2.1 ∧ ¬ (3 ∣ r.1) ∧ ¬ (3 ∣ r.2.2.1) ∧
        r.2.1 ∣ r.1 ∧ Nat.Coprime r.2.1 r.2.2.1 ∧ Nat.Coprime r.1 r.2.2.1 ∧
        r.1 < 12 * 12 ∧ r.2.1 < 12 * 12 ∧ r.2.2.1 < 12 * 12 ∧
        ((List.range 12).all fun d => d < 2 || r.1 % (d * d) != 0) = true ∧
        ((List.range 12).all fun d => d < 2 || r.2.1 % (d * d) != 0) = true ∧
        ((List.range 12).all fun d => d < 2 || r.2.2.1 % (d * d) != 0) = true := by decide
    intro r hr
    obtain ⟨ha, hla, hb, h3a, h3b, hdvd, hclb, hcop, haB, hlB, hbB, hsa, hsl, hsb⟩ := hchk r hr
    have hsf_a := mkSqf_of_check ha haB hsa
    have hsf_la := mkSqf_of_check (by omega) hlB hsl
    have hsf_b := mkSqf_of_check hb hbB hsb
    have hsf_lb : Squarefree (r.2.1 * r.2.2.1) := Nat.squarefree_mul_iff.mpr ⟨hclb, hsf_la, hsf_b⟩
    exact ⟨ha, hla, hb, h3a, h3b, hsf_a, hsf_la, hsf_b, hdvd, hclb, hcop, hsf_lb⟩
  let wW (f : ℕ → ℕ) (g y : ℕ) : ℝ :=
    (wRules.map fun r =>
      if 33 ≤ g.factorization 3 ∧ cof3 g = r.1 ∧ y = 3 ^ (g.factorization 3 - 1) * r.2.1 ∧ y < f g then
        (r.2.2 : ℝ) / 1000
      else 0).sum
  let wV (f : ℕ → ℕ) (g y : ℕ) : ℝ :=
    if 33 ≤ g.factorization 3 ∧ cof3 g = 2 ∧ y = 3 ^ (g.factorization 3 - 1) * 7 ∧ y < f g then
      (150 : ℝ) / 1000
    else 0
  let wO (f : ℕ → ℕ) (g y : ℕ) : ℝ :=
    (oRules.map fun r =>
      if 33 ≤ g.factorization 3 ∧ cof3 g = r.1 ∧ y = 3 ^ (g.factorization 3 - 1) * r.2.1 ∧ y ≤ f g then
        (r.2.2 : ℝ) / 1000
      else 0).sum
  let wA (f : ℕ → ℕ) (g y : ℕ) : ℝ :=
    (aRules.map fun r =>
      if 33 ≤ g.factorization 3 ∧ Lset 3 g = ∅ ∧ rad (cof3 g) = r.1 ∧
         y = D g * r.2.1 ∧ y < f g then
        (r.2.2 : ℝ) / 1000
      else 0).sum
  let wR2 (f : ℕ → ℕ) (g y : ℕ) : ℝ :=
    (r2Rules.map fun r =>
      if 33 ≤ g.factorization 3 ∧ Lset 3 g = r.2.1.primeFactors ∧ rad (cof3 g) = r.1 ∧
         (r.1 ≠ 2 ∨ 8 ≤ cof3 g) ∧ y = D g * r.2.2.1 ∧ y < f g then
        (r.2.2.2 : ℝ) / 1000
      else 0).sum
  have wV_le_wBasicLin (f : ℕ → ℕ) (g y : ℕ) : wV f g y ≤ wBasicLin f g y := by
    dsimp only [wV]
    split_ifs with hv
    · obtain ⟨hg33, hc2, hy_eq, hlt⟩ := hv
      have hgpos : 0 < g := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hg33)
      have hD_eq : D g = 3 ^ (g.factorization 3 - 1) := by
        rw [D_eq_three_pow_mul hgpos (by omega), hc2,
          show D 2 = 1 by dsimp only [D]; rw [rad_eq_of_sqfree (by norm_num) Nat.prime_two.squarefree], mul_one]
      have hDy : D g ∣ y := ⟨7, by rw [hy_eq, hD_eq]⟩
      have hj : y / D g = 7 := by rw [hy_eq, hD_eq, Nat.mul_div_cancel_left 7 (by positivity)]
      have hrad_g : rad g = 6 := by
        have hg_eq : g = 3 ^ g.factorization 3 * 2 := by
          have := (cof3_spec hgpos).2.2; rw [hc2] at this; exact this.symm
        rw [hg_eq, rad_mul_coprime (by positivity) (by norm_num) (Nat.Coprime.pow_left _ (by decide)),
          (show rad (3 ^ g.factorization 3) = 3 by dsimp only [rad]; rw [Nat.primeFactors_prime_pow (by omega) prime3, Finset.prod_singleton]), rad_eq_of_sqfree (by norm_num) Nat.prime_two.squarefree]
      have hch1 : (150 : ℝ) / 1000 ≤ wCh1 f g y := by
        dsimp only [wCh1]; rw[if_pos (show 33 ≤ g.factorization 3 ∧ D g ∣ y ∧ y < f g from ⟨hg33, hDy, hlt⟩)]
        rw [if_pos (show Squarefree (y / D g) ∧ Nat.Coprime (y / D g) (rad g) from
          ⟨by rw [hj]; exact (by decide : Nat.Prime 7).squarefree, by rw [hj, hrad_g]; decide⟩), hj, hrad_g]
        have hcof : rad (cofp 3 g) = 2 := by
          change rad (cof3 g) = 2; rw [hc2, rad_eq_of_sqfree (by norm_num) Nat.prime_two.squarefree]
        rw [hcof, Afunc_prime (by decide : Nat.Prime 2)]
        have hP3C : ((2194 : ℝ) / 1000) = 2194 / 1000 := rfl
        have hP3c : ((3 : ℝ) / 7) = 3 / 7 := rfl
        rw [hP3C, hP3c, bOpt_eq_lin (by norm_num) (by norm_num)]
        dsimp only [alpha, gamma]; norm_num
      have hq_nn : 0 ≤ wChQ2 f g y := Finset.sum_nonneg fun q _ => by
        dsimp only [wChQ2Term]; simp only [zero_mul]; split_ifs <;> norm_num
      dsimp only [wBasicLin]; linarith
    · exact wBasicLin_nonneg f g y
  let wNet (f : ℕ → ℕ) (g y : ℕ) : ℝ :=
    (wBasicLin f g y - wV f g y) + wW f g y + wO f g y + wA f g y + wR2 f g y
  have wNet_nonneg (f : ℕ → ℕ) (g y : ℕ) : 0 ≤ wNet f g y := by
    have h1 : 0 ≤ wBasicLin f g y - wV f g y := sub_nonneg.mpr (wV_le_wBasicLin f g y)
    have h2 : 0 ≤ wW f g y := by
      dsimp only [wW]; exact List.sum_nonneg fun x hx => by
        simp only [List.mem_map] at hx; obtain ⟨r, _, rfl⟩ := hx; split_ifs <;> positivity
    have h4 : 0 ≤ wO f g y := List.sum_nonneg fun x hx => by
      simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; split_ifs <;> positivity
    have h5 : 0 ≤ wA f g y := List.sum_nonneg fun x hx => by
      simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; split_ifs <;> positivity
    have h6 : 0 ≤ wR2 f g y := List.sum_nonneg fun x hx => by
      simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; split_ifs <;> positivity
    dsimp only [wNet]; linarith
  have sum_ite_eq_single (S : Finset ℕ) {y0 : ℕ} (P : Prop) [Decidable P] (w : ℝ)
      (hmem : P → y0 ∈ S) :
      ∑ y ∈ S, (if P ∧ y = y0 then w else 0) = if P then w else 0 := by
    by_cases hP : P
    · simp only [hP, true_and, ↓reduceIte]
      rw [Finset.sum_ite_eq' S y0 (fun _ => w), if_pos (hmem hP)]
    · simp [hP]
  have sum_ite_pair {S : Finset ℕ} {P : Prop} [Decidable P] {y0 : ℕ} {w : ℝ}
      {Q : ℕ → Prop} [DecidablePred Q] (hmem : P → y0 ∈ S)
      (hiff : ∀ y, Q y ↔ P ∧ y = y0) :
      ∑ y ∈ S, (if Q y then w else 0) = if P then w else 0 := by
    have heq : ∑ y ∈ S, (if Q y then w else 0) = ∑ y ∈ S, (if P ∧ y = y0 then w else 0) :=
      Finset.sum_congr rfl fun y _ => by
        by_cases h : Q y
        · rw [if_pos h, if_pos ((hiff y).mp h)]
        · rw [if_neg h, if_neg (mt (hiff y).mpr h)]
    rw [heq]; exact sum_ite_eq_single S P w hmem
  -- (sum_list_map_finset_sum_top hoisted above theorem main)
  have sum_single_le_of_unique (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
      (w : ℝ) (hw : 0 ≤ w) {g0 : ℕ} (huniq : ∀ g ∈ A, P g → g = g0) (Q : Prop) [Decidable Q]
      (hPQ : (∃ g ∈ A, P g) → Q) :
      ∑ g ∈ A, (if P g then w else 0) ≤ if Q then w else 0 := by
    by_cases hex : ∃ g ∈ A, P g
    · rw [if_pos (hPQ hex)]
      calc ∑ g ∈ A, (if P g then w else 0)
          ≤ ∑ g ∈ A, (if g = g0 then w else 0) := Finset.sum_le_sum fun g hg => by
            by_cases hp : P g
            · rw [if_pos hp, if_pos (huniq g hg hp)]
            · rw [if_neg hp]; split_ifs <;> linarith
        _ = if g0 ∈ A then w else 0 := by rw [Finset.sum_ite_eq' A g0 (fun _ => w)]
        _ ≤ w := by split_ifs <;> linarith
    · push Not at hex
      rw [Finset.sum_eq_zero (fun g hg => if_neg (hex g hg))]
      split_ifs <;> linarith
  have cof3_eq_rad_of_Lset_empty {g : ℕ} (hg : 0 < g) (hL : Lset 3 g = ∅) :
      cof3 g = rad (cof3 g) := by
    have ⟨htp, hnd, _⟩ := cof3_spec hg
    refine (rad_eq_of_sqfree htp ?_).symm
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hqp ⟨m, hm⟩
    have hmem_rad : q ∈ (rad (cof3 g)).primeFactors := by
      rw [rad_primeFactors, Nat.mem_primeFactors]; exact ⟨hqp, ⟨q * m, by rw [hm]; ring⟩, htp.ne'⟩
    have hv2 : 2 ≤ g.factorization q := by
      have hq2 : q ^ 2 ∣ g :=
        dvd_trans (⟨m, by rw [sq]; exact hm⟩ : q ^ 2 ∣ cof3 g)
          ⟨3 ^ g.factorization 3, by rw [mul_comm]; exact (cof3_spec hg).2.2.symm⟩
      exact (Nat.Prime.pow_dvd_iff_le_factorization hqp hg.ne').mp hq2
    have hmemL : q ∈ Lset 3 g := Finset.mem_filter.mpr ⟨hmem_rad, hv2⟩
    rw [hL] at hmemL; exact Finset.notMem_empty q hmemL
  have adm_cop_sqfree {e a b : ℕ} (he : 33 ≤ e) (ha : 0 < a) (hb : 0 < b)
      (h3a : ¬ 3 ∣ a) (h3b : ¬ 3 ∣ b) (hsa : Squarefree a) (hsb : Squarefree b)
      (hcop : Nat.Coprime a b) : Adm (3 ^ e * a) (3 ^ (e - 1) * b) := by
    refine adm_of_legalCof he ⟨ha, hb, h3a, h3b, fun q hqp _ => ?_⟩
    have hva : a.factorization q ≤ 1 := fac_le_one_of_sqfree hsa
    have hvb : b.factorization q ≤ 1 := fac_le_one_of_sqfree hsb
    by_cases haq : q ∣ a
    · have hbq : ¬ q ∣ b := fun h => by
        have := hqp.two_le; have := Nat.le_of_dvd (by rw [hcop]; exact Nat.one_pos) (Nat.dvd_gcd haq h); omega
      have hfa : a.factorization q = 1 := by have := hqp.factorization_pos_of_dvd ha.ne' haq; omega
      right; right; rw [hfa, fac_eq_zero_of_not_dvd hbq]
    · rw [fac_eq_zero_of_not_dvd haq]
      by_cases hbq : q ∣ b
      · have hfb : b.factorization q = 1 := by have := hqp.factorization_pos_of_dvd hb.ne' hbq; omega
        right; left; rw [hfb]
      · left; exact ⟨rfl, fac_eq_zero_of_not_dvd hbq⟩
  have adm_cop_sqfree_rev {e a b : ℕ} (he : 33 ≤ e) (ha : 0 < a) (hb : 0 < b)
      (h3a : ¬ 3 ∣ a) (h3b : ¬ 3 ∣ b) (hsa : Squarefree a) (hsb : Squarefree b)
      (hcop : Nat.Coprime a b) : Adm (3 ^ (e - 1) * b) (3 ^ e * a) := by
    refine adm_of_legalCof_rev he ⟨ha, hb, h3a, h3b, fun q hqp _ => ?_⟩
    have hva : a.factorization q ≤ 1 := fac_le_one_of_sqfree hsa
    have hvb : b.factorization q ≤ 1 := fac_le_one_of_sqfree hsb
    by_cases haq : q ∣ a
    · have hbq : ¬ q ∣ b := fun h => by
        have := hqp.two_le; have := Nat.le_of_dvd (by rw [hcop]; exact Nat.one_pos) (Nat.dvd_gcd haq h); omega
      have hfa : a.factorization q = 1 := by have := hqp.factorization_pos_of_dvd ha.ne' haq; omega
      right; right; rw [hfa, fac_eq_zero_of_not_dvd hbq]
    · rw [fac_eq_zero_of_not_dvd haq]
      by_cases hbq : q ∣ b
      · have hfb : b.factorization q = 1 := by have := hqp.factorization_pos_of_dvd hb.ne' hbq; omega
        right; left; rw [hfb]
      · left; exact ⟨rfl, fac_eq_zero_of_not_dvd hbq⟩
  have r2_adm_and_info {g a la b : ℕ} (hg33 : 33 ≤ g.factorization 3)
      (_ha : 0 < a) (hla : 1 < la) (hb : 0 < b) (h3a : ¬ 3 ∣ a) (h3b : ¬ 3 ∣ b)
      (_hsa : Squarefree a) (hsl : Squarefree la) (hsb : Squarefree b)
      (hla_a : la ∣ a) (hclb : Nat.Coprime la b) (hcop : Nat.Coprime a b)
      (hL : Lset 3 g = la.primeFactors) (hrad : rad (cof3 g) = a) :
      let y := D g * b
      0 < g ∧ 0 < y ∧
      (∀ q : ℕ, q.Prime → q ≠ 3 →
        g.factorization q =
          if q ∣ la then (g.factorization q) else if q ∣ a then 1 else 0) ∧
      (∀ q : ℕ, q.Prime → q ∣ la → 2 ≤ g.factorization q) ∧
      (∀ q : ℕ, q.Prime → y.factorization q =
        if q = 3 then g.factorization 3 - 1
        else if q ∣ la then g.factorization q - 1
        else b.factorization q) ∧
      Adm g y ∧ Adm y g ∧
      (∀ q : ℕ, q.Prime → q ≠ 3 → y.factorization q < 32 ∨ y.factorization q < g.factorization q) ∧
      rad (cof3 y) = la * b ∧
      Lset 3 y ⊆ la.primeFactors ∧
      (a = 2 → 8 ≤ cof3 g → Lset 3 y = la.primeFactors) ∧
      g = 9 * la * a * D y ∧
      (∀ g' : ℕ, 33 ≤ g'.factorization 3 → Lset 3 g' = la.primeFactors → rad (cof3 g') = a →
        y = D g' * b → g' = g) := by
    have hgpos : 0 < g := Nat.pos_of_ne_zero (by intro h; simp [h] at hg33)
    have ⟨htp, hnd3, hmul⟩ := cof3_spec hgpos
    have hla_pos : 0 < la := by omega
    have h3la : ¬ 3 ∣ la := fun hd => h3a (hd.trans hla_a)
    have hq_la_ge2 : ∀ q : ℕ, q.Prime → q ∣ la → 2 ≤ g.factorization q := fun q hqp hql => by
      have hm : q ∈ Lset 3 g := by rw [hL, Nat.mem_primeFactors]; exact ⟨hqp, hql, hla_pos.ne'⟩
      exact (Finset.mem_filter.mp hm).2
    have hq_nla : ∀ q : ℕ, q.Prime → q ≠ 3 → ¬ q ∣ la → g.factorization q = if q ∣ a then 1 else 0 := by
      intro q hqp hq3 hnl
      have hnotL : q ∉ Lset 3 g := by
        rw [hL, Nat.mem_primeFactors]; intro ⟨_, hd, _⟩; exact hnl hd
      have hle1 : g.factorization q ≤ 1 := by
        by_contra h2; push Not at h2
        have hqd : q ∣ cof3 g := by
          have hqfg : q ∣ g := (dvd_pow_self q (by omega : g.factorization q ≠ 0)).trans (Nat.ordProj_dvd g q)
          rw [← hmul] at hqfg
          rcases hqp.dvd_mul.mp hqfg with hp3 | hpc
          · rcases prime3.eq_one_or_self_of_dvd q (hqp.dvd_of_dvd_pow hp3) with h | h
            · exact absurd h hqp.ne_one
            · exact absurd h hq3
          · exact hpc
        exact hnotL (Finset.mem_filter.mpr ⟨by rw [rad_primeFactors, Nat.mem_primeFactors]; exact ⟨hqp, hqd, htp.ne'⟩, h2⟩)
      by_cases hqa : q ∣ a
      · have hqd : q ∣ cof3 g := by rw [← hrad] at hqa; exact hqa.trans (rad_dvd _)
        have hfp : 0 < g.factorization q := by
          rw [show g.factorization q = (cof3 g).factorization q by rw [cof3_factorization hgpos, if_neg hq3]]
          exact hqp.factorization_pos_of_dvd htp.ne' hqd
        rw [if_pos hqa]; omega
      · rw [if_neg hqa]; by_contra hnz
        have hfp : 0 < (cof3 g).factorization q := by rw [cof3_factorization hgpos, if_neg hq3]; omega
        have hqd : q ∣ rad (cof3 g) := by
          have hm : q ∈ (rad (cof3 g)).primeFactors := by
            rw [rad_primeFactors, Nat.mem_primeFactors]; exact ⟨hqp, Nat.dvd_of_factorization_pos hfp.ne', htp.ne'⟩
          exact (Nat.mem_primeFactors.mp hm).2.1
        rw [hrad] at hqd; exact hqa hqd
    set y := D g * b
    have hDp := D_pos_of_pos hgpos
    have hy_pos : 0 < y := Nat.mul_pos hDp hb
    have hfy : ∀ q : ℕ, q.Prime → y.factorization q =
        if q = 3 then g.factorization 3 - 1
        else if q ∣ la then g.factorization q - 1
        else b.factorization q := by
      intro q hqp
      rw [show y = D g * b from rfl, Nat.factorization_mul hDp.ne' hb.ne', Finsupp.add_apply, D_factorization hgpos.ne']
      by_cases hq3 : q = 3
      · subst hq3; simp [fac_eq_zero_of_not_dvd h3b]
      · simp only [if_neg hq3]
        by_cases hql : q ∣ la
        · have hnb : ¬ q ∣ b := fun h => by
            have := hqp.two_le; have := Nat.le_of_dvd (by rw [hclb]; exact Nat.one_pos) (Nat.dvd_gcd hql h); omega
          rw [if_pos hql, fac_eq_zero_of_not_dvd hnb, add_zero]
        · rw [if_neg hql, hq_nla q hqp hq3 hql]
          split_ifs <;> simp
    have hadm : Adm g y := by
      refine ⟨hy_pos, ?_, fun q hqmem => ?_⟩
      · have h3d : 3 ∣ Nat.gcd y g := Nat.dvd_gcd
          (Nat.dvd_of_factorization_pos (by rw [hfy 3 prime3]; simp; omega))
          ((dvd_pow_self 3 (by omega : g.factorization 3 ≠ 0)).trans (Nat.ordProj_dvd g 3))
        have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hy_pos) h3d; omega
      · have hqp := (Nat.mem_primeFactors.mp hqmem).1
        have hgq_pos : 0 < g.factorization q :=
          hqp.factorization_pos_of_dvd hgpos.ne' (Nat.mem_primeFactors.mp hqmem).2.1
        rw [hfy q hqp]
        by_cases hq3 : q = 3; · subst hq3; simp; omega
        simp only [if_neg hq3]
        by_cases hql : q ∣ la
        · have := hq_la_ge2 q hqp hql; rw [if_pos hql]; omega
        · rw [if_neg hql]
          rw [hq_nla q hqp hq3 hql] at hgq_pos ⊢
          by_cases hqa : q ∣ a
          · have hbq : ¬ q ∣ b := fun h => by
              have := hqp.two_le; have := Nat.le_of_dvd (by rw [hcop]; exact Nat.one_pos) (Nat.dvd_gcd hqa h); omega
            rw [if_pos hqa, fac_eq_zero_of_not_dvd hbq]; omega
          · rw [if_neg hqa] at hgq_pos; omega
    have hadm_rev : Adm y g := by
      refine ⟨hgpos, ?_, fun q hqmem => ?_⟩
      · have h3d : 3 ∣ Nat.gcd g y := Nat.dvd_gcd
          ((dvd_pow_self 3 (by omega : g.factorization 3 ≠ 0)).trans (Nat.ordProj_dvd g 3))
          (Nat.dvd_of_factorization_pos (by rw [hfy 3 prime3]; simp; omega))
        have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hgpos) h3d; omega
      · have hqp := (Nat.mem_primeFactors.mp hqmem).1
        have hyq_pos : 0 < y.factorization q :=
          hqp.factorization_pos_of_dvd hy_pos.ne' (Nat.mem_primeFactors.mp hqmem).2.1
        rw [hfy q hqp] at hyq_pos ⊢
        by_cases hq3 : q = 3; · subst hq3; simp; omega
        simp only [if_neg hq3] at hyq_pos ⊢
        by_cases hql : q ∣ la
        · have := hq_la_ge2 q hqp hql; rw [if_pos hql]; omega
        · rw [if_neg hql] at hyq_pos ⊢; rw [hq_nla q hqp hq3 hql]
          have hvb : b.factorization q ≤ 1 := fac_le_one_of_sqfree hsb
          by_cases hqa : q ∣ a
          · have hbq : ¬ q ∣ b := fun h => by
              have := hqp.two_le; have := Nat.le_of_dvd (by rw [hcop]; exact Nat.one_pos) (Nat.dvd_gcd hqa h); omega
            rw [fac_eq_zero_of_not_dvd hbq] at hyq_pos; omega
          · rw [if_neg hqa]; omega
    have hlt32 : ∀ q : ℕ, q.Prime → q ≠ 3 → y.factorization q < 32 ∨ y.factorization q < g.factorization q := by
      intro q hqp hq3; rw [hfy q hqp, if_neg hq3]
      by_cases hql : q ∣ la
      · right; rw [if_pos hql]; have := hq_la_ge2 q hqp hql; omega
      · left; rw [if_neg hql]; have : b.factorization q ≤ 1 := fac_le_one_of_sqfree hsb; omega
    have hrad_y : rad (cof3 y) = la * b := by
      have hcy_pos : 0 < cof3 y := (cof3_spec hy_pos).1
      have hpf : (cof3 y).primeFactors = (la * b).primeFactors := by
        ext q; simp only [Nat.mem_primeFactors, ne_eq, hcy_pos.ne', (Nat.mul_pos hla_pos hb).ne',
          not_false_eq_true, and_true]
        constructor
        · rintro ⟨hqp, hqd⟩
          have hq3 : q ≠ 3 := fun h => by subst h; exact (cof3_spec hy_pos).2.1 hqd
          have hfp : 0 < y.factorization q := by
            rw [show y.factorization q = (cof3 y).factorization q by rw [cof3_factorization hy_pos, if_neg hq3]]
            exact hqp.factorization_pos_of_dvd hcy_pos.ne' hqd
          rw [hfy q hqp, if_neg hq3] at hfp
          refine ⟨hqp, ?_⟩
          by_cases hql : q ∣ la
          · exact dvd_mul_of_dvd_left hql b
          · rw [if_neg hql] at hfp; exact dvd_mul_of_dvd_right (Nat.dvd_of_factorization_pos hfp.ne') la
        · rintro ⟨hqp, hqd⟩
          have hq3 : q ≠ 3 := fun h => by
            subst h; rcases prime3.dvd_mul.mp hqd with h1 | h2 <;> [exact h3la h1; exact h3b h2]
          refine ⟨hqp, ?_⟩
          have hfp : 0 < y.factorization q := by
            rw [hfy q hqp, if_neg hq3]
            rcases hqp.dvd_mul.mp hqd with h1 | h2
            · rw [if_pos h1]; have := hq_la_ge2 q hqp h1; omega
            · by_cases hql : q ∣ la
              · rw [if_pos hql]; have := hq_la_ge2 q hqp hql; omega
              · rw [if_neg hql]; exact hqp.factorization_pos_of_dvd hb.ne' h2
          exact Nat.dvd_of_factorization_pos (by rw [cof3_factorization hy_pos, if_neg hq3]; exact hfp.ne')
      have hsf_lb : Squarefree (la * b) := Nat.squarefree_mul_iff.mpr ⟨hclb, hsl, hsb⟩
      calc rad (cof3 y) = ∏ q ∈ (cof3 y).primeFactors, q := rfl
        _ = ∏ q ∈ (la * b).primeFactors, q := by rw [hpf]
        _ = la * b := rad_eq_of_sqfree (Nat.mul_pos hla_pos hb) hsf_lb
    have hLy_sub : Lset 3 y ⊆ la.primeFactors := fun q hq => by
      obtain ⟨hqr, hq2⟩ := Finset.mem_filter.mp hq
      rw [rad_primeFactors, Nat.mem_primeFactors] at hqr
      have hq3 : q ≠ 3 := fun h => by subst h; exact (cof3_spec hy_pos).2.1 hqr.2.1
      rw [hfy q hqr.1, if_neg hq3] at hq2
      by_cases hql : q ∣ la
      · rw [Nat.mem_primeFactors]; exact ⟨hqr.1, hql, hla_pos.ne'⟩
      · rw [if_neg hql] at hq2; have : b.factorization q ≤ 1 := fac_le_one_of_sqfree hsb; omega
    have hLy_2 : a = 2 → 8 ≤ cof3 g → Lset 3 y = la.primeFactors := by
      intro ha2 h8
      have hla2 : la = 2 := by
        rw [ha2] at hla_a
        have hle2 := Nat.le_of_dvd (by norm_num) hla_a
        omega
      subst hla2
      rw [show (2 : ℕ).primeFactors = {2} from (by decide : Nat.Prime 2).primeFactors]
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, fun q hq => ?_⟩
      · rw [show rad (cofp 3 y) = 2 * b from hrad_y, Nat.mem_primeFactors]; exact ⟨by decide, dvd_mul_right _ _, by positivity⟩
      · rw [hfy 2 (by decide)]; simp only [show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, dvd_refl]
        have h2f : 3 ≤ (cof3 g).factorization 2 := by
          have hrad2 : rad (cof3 g) = 2 := by rwa [ha2] at hrad
          have hcof_eq : cof3 g = 2 ^ (cof3 g).factorization 2 := by
            apply Nat.eq_of_factorization_eq htp.ne' (by positivity)
            intro q; by_cases hqp : q.Prime
            · rw [(by decide : Nat.Prime 2).factorization_pow, Finsupp.single_apply]
              by_cases hq2 : q = 2; · subst hq2; simp
              · rw [if_neg (Ne.symm hq2)]
                by_contra hnz
                have hm : q ∈ (rad (cof3 g)).primeFactors := by
                  rw [rad_primeFactors, Nat.mem_primeFactors]
                  exact ⟨hqp, Nat.dvd_of_factorization_pos (by omega), htp.ne'⟩
                rw [hrad2] at hm
                rcases (by decide : Nat.Prime 2).eq_one_or_self_of_dvd q (Nat.mem_primeFactors.mp hm).2.1 with h | h
                · exact hqp.ne_one h
                · exact hq2 h
            · rw [Nat.factorization_eq_zero_of_not_prime _ hqp, Nat.factorization_eq_zero_of_not_prime _ hqp]
          by_contra hlt; push Not at hlt
          have : cof3 g ≤ 2 ^ 2 := by rw [hcof_eq]; exact Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [cof3_factorization hgpos, if_neg (by decide : (2 : ℕ) ≠ 3)] at h2f; omega
      · have := hLy_sub hq; rw [show (2 : ℕ).primeFactors = {2} from (by decide : Nat.Prime 2).primeFactors] at this; exact Finset.mem_singleton.mp this
    have hg_eq_D : g = 9 * la * a * D y := by
      have hrad_g : rad g = 3 * a := by
        rw [rad_eq_p_mul_rad_cofp prime3 hgpos (by omega)]
        exact congrArg (3 * ·) hrad
      have hrad_y' : rad y = 3 * (la * b) := by
        rw [rad_eq_p_mul_rad_cofp prime3 hy_pos (by rw [hfy 3 prime3]; simp; omega)]
        exact congrArg (3 * ·) hrad_y
      have hmul_eq : g * b = 9 * la * a * D y * b := by
        calc g * b = D g * rad g * b := by rw [D_mul_rad]
          _ = y * (3 * a) := by rw [hrad_g]; ring
          _ = D y * rad y * (3 * a) := by rw [D_mul_rad]
          _ = D y * (3 * (la * b)) * (3 * a) := by rw [hrad_y']
          _ = 9 * la * a * D y * b := by ring
      exact Nat.eq_of_mul_eq_mul_right hb hmul_eq
    have huniq : ∀ g' : ℕ, 33 ≤ g'.factorization 3 → Lset 3 g' = la.primeFactors → rad (cof3 g') = a →
        y = D g' * b → g' = g := by
      intro g' h3' hL' hr' hy'
      have hg'pos : 0 < g' := Nat.pos_of_ne_zero (by intro h; simp [h] at h3')
      have hD'eq : D g' = D g := Nat.eq_of_mul_eq_mul_right hb hy'.symm
      have hr'eq : rad g' = rad g := by
        rw [rad_eq_p_mul_rad_cofp prime3 hg'pos (by omega), rad_eq_p_mul_rad_cofp prime3 hgpos (by omega)]
        exact congrArg (3 * ·) (hr'.trans hrad.symm)
      rw [← D_mul_rad g', ← D_mul_rad g, hD'eq, hr'eq]
    exact ⟨hgpos, hy_pos, fun q hqp hq3 => by
        by_cases hql : q ∣ la
        · rw [if_pos hql]
        · rw [if_neg hql]; exact hq_nla q hqp hq3 hql,
      hq_la_ge2, hfy, hadm, hadm_rev, hlt32, hrad_y, hLy_sub, hLy_2, hg_eq_D, huniq⟩
  have dvd_of_sub_primeFactors {la : ℕ} (_hla : 0 < la) {L : Finset ℕ} (h : L ⊆ la.primeFactors) :
      (∏ q ∈ L, q) ∣ la := by
    have hsub : ∀ S : Finset ℕ, S ⊆ la.primeFactors → (∏ q ∈ S, q) ∣ la := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert q T hqn ih =>
        intro hST
        rw [Finset.prod_insert hqn]
        have hq_mem := hST (Finset.mem_insert_self q T)
        have hqp := (Nat.mem_primeFactors.mp hq_mem).1
        have hqd := (Nat.mem_primeFactors.mp hq_mem).2.1
        have hTd := ih ((Finset.subset_insert q T).trans hST)
        have hcop : Nat.Coprime q (∏ r ∈ T, r) := Nat.Coprime.prod_right fun r hr => by
          have hr_mem := hST (Finset.mem_insert_of_mem hr)
          have hrp := (Nat.mem_primeFactors.mp hr_mem).1
          exact (Nat.coprime_primes hqp hrp).mpr (fun he => hqn (he ▸ hr))
        exact hcop.mul_dvd_of_dvd_of_dvd hqd hTd
    exact hsub L h
  have sum_wBasicLin_in_le_symm (A : Finset ℕ) (f : ℕ → ℕ)
      {y k : ℕ} (hypos : 0 < y) (hype : 1 ≤ y.factorization 3)
      (hmono : ∀ g ∈ A, Adm g y → Adm y g → y < f g → k * D y ≤ g) :
      ∑ g ∈ A, wBasicLin f g y ≤ IbasicLin (rad (cof3 y)) (Lset 3 y) k := by
    let A' := A.filter fun g => wBasicLin f g y ≠ 0
    have hsum : ∑ g ∈ A, wBasicLin f g y = ∑ g ∈ A', wBasicLin f g y :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun g hg hn => by
        by_contra hnz; exact hn (Finset.mem_filter.mpr ⟨hg, hnz⟩)).symm
    rw [hsum]
    refine sum_wBasicLin_in_le A' f hypos hype fun g hgA' hga hlt => ?_
    obtain ⟨hgA, hnz⟩ := Finset.mem_filter.mp hgA'
    dsimp only [wBasicLin, wCh1, wChQ2, wChQ2Term] at hnz
    simp only [zero_mul, zero_div, ite_self, Finset.sum_const_zero, add_zero] at hnz
    have hcond : 33 ≤ g.factorization 3 ∧ D g ∣ y ∧ y < f g ∧
        Squarefree (y / D g) ∧ Nat.Coprime (y / D g) (rad g) := by
      by_contra hc; push Not at hc
      split_ifs at hnz with h1 h2
      · exact absurd h2.2 (hc h1.1 h1.2.1 h1.2.2 h2.1)
      · exact absurd rfl hnz
      · exact absurd rfl hnz
    obtain ⟨hg33, hDgy, _, hsf_j, hcop_j⟩ := hcond
    have hgpos : 0 < g := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hg33)
    have hDgp : 0 < D g := D_pos_of_pos hgpos
    set j := y / D g
    have hy_eq : D g * j = y := Nat.mul_div_cancel' hDgy
    have hjpos : 0 < j := Nat.div_pos (Nat.le_of_dvd hypos hDgy) hDgp
    have hyg : Adm y g := by
      refine ⟨hgpos, by rw [Nat.gcd_comm]; exact hga.2.1, fun q hqmem => ?_⟩
      have hqp := (Nat.mem_primeFactors.mp hqmem).1
      have hyfq : y.factorization q = (D g).factorization q + j.factorization q := by
        rw [← hy_eq, Nat.factorization_mul hDgp.ne' hjpos.ne', Finsupp.add_apply]
      have hDfq : (D g).factorization q = g.factorization q - 1 := D_factorization hgpos.ne'
      have hq_y_pos : 0 < y.factorization q :=
        hqp.factorization_pos_of_dvd hypos.ne' (Nat.mem_primeFactors.mp hqmem).2.1
      rw [hyfq, hDfq] at hq_y_pos ⊢
      by_cases hqj : q ∣ j
      · have hnr : ¬ q ∣ rad g := fun hr => by
          have := hqp.two_le
          have := Nat.le_of_dvd (by rw [hcop_j]; exact Nat.one_pos) (Nat.dvd_gcd hqj hr); omega
        have hng : ¬ q ∣ g := fun hd => hnr (by
          have hm : q ∈ (rad g).primeFactors := by
            rw [rad_primeFactors, Nat.mem_primeFactors]; exact ⟨hqp, hd, hgpos.ne'⟩
          exact (Nat.mem_primeFactors.mp hm).2.1)
        have hfqg : g.factorization q = 0 := fac_eq_zero_of_not_dvd hng
        have hfqj : j.factorization q = 1 := by
          have h1 := hqp.factorization_pos_of_dvd hjpos.ne' hqj
          have h2 := fac_le_one_of_sqfree hsf_j (q := q); omega
        rw [hfqg, hfqj]; simp
      · have hfqj : j.factorization q = 0 := fac_eq_zero_of_not_dvd hqj
        rw [hfqj] at hq_y_pos ⊢; omega
    exact hmono g hgA hga hyg hlt
  have sum_wBasic_sub_wV_le (A : Finset ℕ) (f : ℕ → ℕ)
      {y k : ℕ} (hypos : 0 < y) (hype : 33 ≤ y.factorization 3)
      (hmono : ∀ g ∈ A, Adm g y → Adm y g → y < f g → k * D y ≤ g) :
      (∑ g ∈ A, wBasicLin f g y) - (∑ g ∈ A, wV f g y) ≤
        IbasicLin (rad (cof3 y)) (Lset 3 y) k -
        (if cof3 y = 7 ∧ k ≤ 18 then (150 : ℝ) / 1000 else 0) := by
    by_cases hC : cof3 y = 7 ∧ k ≤ 18
    · rw [if_pos hC]
      obtain ⟨ht7, hk18⟩ := hC
      set e := y.factorization 3
      set g0 := 3 ^ (e + 1) * 2
      have hD_y : D y = 3 ^ (e - 1) := by
        rw [D_eq_three_pow_mul hypos (by omega), ht7,
          show D 7 = 1 by dsimp only [D]; rw [rad_eq_of_sqfree (by norm_num) (by decide : Nat.Prime 7).squarefree], mul_one]
      have hg0_f3 : g0.factorization 3 = e + 1 := (cof3_of_mul (e := e + 1) (t := 2) (by norm_num) (by norm_num)).1
      have hg0_c3 : cof3 g0 = 2 := (cof3_of_mul (e := e + 1) (t := 2) (by norm_num) (by norm_num)).2
      have hg0_y : y = 3 ^ (g0.factorization 3 - 1) * 7 := by
        have hsp := (cof3_spec hypos).2.2; rw [hg0_f3]; simpa [ht7] using hsp.symm
      have hg0_kd : k * D y ≤ g0 := by
        rw [hD_y, show g0 = 3 ^ (e - 1) * 18 by dsimp only [g0]; rw [show e + 1 = (e - 1) + 2 by omega, pow_add]; ring]
        nlinarith
      by_cases hin : g0 ∈ A ∧ y < f g0
      · have hbi := sum_wBasicLin_in_le_symm A f hypos (by omega) hmono
        have hvg0 : wV f g0 y = (150 : ℝ) / 1000 := by
          dsimp only [wV]; rw [if_pos ⟨by omega, hg0_c3, hg0_y, hin.2⟩]
        have hvn : (150 : ℝ) / 1000 ≤ ∑ g ∈ A, wV f g y := by
          rw [← hvg0]
          exact Finset.single_le_sum (f := fun g => wV f g y) (fun g _ => by dsimp only [wV]; split_ifs <;> norm_num) hin.1
        linarith
      · let f' : ℕ → ℕ := fun x => if x = g0 then y + 1 else f x
        let A0 := A.erase g0
        let A' := insert g0 A0
        have hmem_f' : ∀ g ∈ A0, f' g = f g := fun g hg => by
          simp [f', (Finset.mem_erase.mp hg).1]
        have hsub_le : (∑ g ∈ A, wBasicLin f g y) - (∑ g ∈ A, wV f g y) ≤ ∑ g ∈ A0, wBasicLin f' g y := by
          rw [← Finset.sum_sub_distrib]
          have hdrop : ∑ g ∈ A, (wBasicLin f g y - wV f g y) = ∑ g ∈ A0, (wBasicLin f g y - wV f g y) := by
            by_cases hga : g0 ∈ A
            · have hnf : ¬ y < f g0 := fun hlt => hin ⟨hga, hlt⟩
              have h0 : wBasicLin f g0 y - wV f g0 y = 0 := by
                have hq0 : wChQ2 f g0 y = 0 := Finset.sum_eq_zero fun q hq => by
                  have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).two_le
                  have : q ≤ 0 := (Finset.mem_filter.mp hq).2; omega
                have hb0 : wBasicLin f g0 y = 0 := by dsimp only [wBasicLin]; rw [hq0, add_zero]; dsimp only [wCh1]; simp [hnf]
                have hv0 : wV f g0 y = 0 := by dsimp only [wV]; simp [hnf]
                linarith
              rw [← Finset.add_sum_erase A _ hga, h0, zero_add]
            · simp [A0, Finset.erase_eq_of_notMem hga]
          rw [hdrop]
          refine Finset.sum_le_sum fun g hg => ?_
          have hfeq : f' g = f g := hmem_f' g hg
          have hbe : wBasicLin f' g y = wBasicLin f g y := by
            dsimp only [wBasicLin, wCh1, wChQ2, wChQ2Term]; simp only [hfeq]
          have hvn : 0 ≤ wV f g y := by dsimp only [wV]; split_ifs <;> norm_num
          linarith
        have hbi' : ∑ g ∈ A', wBasicLin f' g y ≤ IbasicLin (rad (cof3 y)) (Lset 3 y) k := by
          refine sum_wBasicLin_in_le_symm A' f' hypos (by omega) fun g hg hga hyg hlt => ?_
          rcases Finset.mem_insert.mp hg with rfl | hg0
          · exact hg0_kd
          · have hga' : g ∈ A := Finset.mem_of_mem_erase hg0
            rw [hmem_f' g hg0] at hlt
            exact hmono g hga' hga hyg hlt
        have hsplit' : ∑ g ∈ A', wBasicLin f' g y = wBasicLin f' g0 y + ∑ g ∈ A0, wBasicLin f' g y :=
          Finset.sum_insert (Finset.notMem_erase g0 A)
        have hv_g0 : (150 : ℝ) / 1000 ≤ wBasicLin f' g0 y := by
          have h1 : wV f' g0 y = (150 : ℝ) / 1000 := by
            dsimp only [wV]; rw [if_pos ⟨by omega, hg0_c3, hg0_y, by simp [f']⟩]
          exact h1 ▸ wV_le_wBasicLin f' g0 y
        linarith
    · rw [if_neg hC, sub_zero]
      have hbi := sum_wBasicLin_in_le_symm A f hypos (by omega) hmono
      have hvn : 0 ≤ ∑ g ∈ A, wV f g y := Finset.sum_nonneg fun g _ => by dsimp only [wV]; split_ifs <;> norm_num
      linarith
  have wA_out_eq (A B : Finset ℕ) (f : ℕ → ℕ) {h : ℕ} (_hA : h ∈ A)
      (hh33 : 33 ≤ h.factorization 3) (hDp : 0 < D h) (hkq : D h * (f h / D h) = f h)
      (hd_eq : D h = 3 ^ (h.factorization 3 - 1) * (cof3 h / rad (cof3 h)))
      (hmul_h : 3 ^ h.factorization 3 * cof3 h = h)
      (hmem : ∀ y, Adm h y → y ≤ f h →
        (∀ q : ℕ, q.Prime → q ≠ 3 → y.factorization q < 32 ∨ y.factorization q < h.factorization q) →
        y ∈ A ∨ y ∈ B) :
      ∑ y ∈ A ∪ B, wA f h y =
        if Lset 3 h = ∅ then (aRules.map fun r => if rad (cof3 h) = r.1 ∧ r.2.1 < f h / D h then (r.2.2 : ℝ) / 1000 else 0).sum else 0 := by
    have hhpos : 0 < h := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hh33)
    dsimp only [wA]; rw [sum_list_map_finset_sum_top]
    by_cases hLe : Lset 3 h = ∅
    · rw [if_pos hLe]; congr 1
      refine List.map_congr_left fun r hr => ?_
      obtain ⟨ha, hb, h3a, h3b, hsa, hsb, _, hcop⟩ := aRules_spec r hr
      have hiff : (33 ≤ h.factorization 3 ∧ Lset 3 h = ∅ ∧ rad (cof3 h) = r.1 ∧ D h * r.2.1 < f h) ↔
          (rad (cof3 h) = r.1 ∧ r.2.1 < f h / D h) := by
        constructor
        · rintro ⟨_, _, hKa, hlt⟩
          have hlt' : D h * r.2.1 < D h * (f h / D h) := by rwa [hkq]
          exact ⟨hKa, lt_of_mul_lt_mul_left hlt' (Nat.zero_le _)⟩
        · rintro ⟨hKa, hlt⟩
          exact ⟨hh33, hLe, hKa, by rw [← hkq]; exact Nat.mul_lt_mul_of_pos_left hlt hDp⟩
      have h1 := sum_ite_pair (S := A ∪ B)
        (P := 33 ≤ h.factorization 3 ∧ Lset 3 h = ∅ ∧ rad (cof3 h) = r.1 ∧ D h * r.2.1 < f h)
        (y0 := D h * r.2.1) (w := (r.2.2 : ℝ) / 1000)
        (Q := fun y => 33 ≤ h.factorization 3 ∧ Lset 3 h = ∅ ∧ rad (cof3 h) = r.1 ∧ y = D h * r.2.1 ∧ y < f h)
        (fun ⟨_, hL', hKa, hlt⟩ => by
          have ht_eq : cof3 h = r.1 := by rw [cof3_eq_rad_of_Lset_empty hhpos hL']; exact hKa
          have hDh : D h = 3 ^ (h.factorization 3 - 1) := by
            rw [hd_eq, ht_eq, rad_eq_of_sqfree ha hsa, Nat.div_self ha, mul_one]
          have hy_adm : Adm h (D h * r.2.1) := by
            have hh_eq : h = 3 ^ h.factorization 3 * r.1 := by
              have h1 := hmul_h; rw [ht_eq] at h1; exact h1.symm
            have hgen : ∀ e : ℕ, 33 ≤ e → h = 3 ^ e * r.1 → D h = 3 ^ (e - 1) → Adm h (D h * r.2.1) := by
              intro e he hh' hD'; rw [hD', hh']; exact adm_cop_sqfree he ha hb h3a h3b hsa hsb hcop
            exact hgen (h.factorization 3) hh33 hh_eq hDh
          exact Finset.mem_union.mpr (hmem _ hy_adm hlt.le fun q hqp hq3 => by
            left; rw [hDh, Nat.factorization_mul (by positivity) hb.ne', Finsupp.add_apply,
              prime3.factorization_pow, Finsupp.single_eq_of_ne hq3, zero_add]
            have : r.2.1.factorization q ≤ 1 := fac_le_one_of_sqfree hsb; omega))
        (fun y => ⟨fun ⟨a, b, c, hy, d⟩ => ⟨⟨a, b, c, hy ▸ d⟩, hy⟩,
          fun ⟨⟨a, b, c, d⟩, hy⟩ => ⟨a, b, c, hy, hy ▸ d⟩⟩)
      rw [h1]; by_cases hC : rad (cof3 h) = r.1 ∧ r.2.1 < f h / D h
      · rw [if_pos (hiff.mpr hC), if_pos hC]
      · rw [if_neg (mt hiff.mp hC), if_neg hC]
    · rw [if_neg hLe]
      exact List.sum_eq_zero fun x hx => by
        simp only [List.mem_map] at hx; obtain ⟨r, _, rfl⟩ := hx
        exact Finset.sum_eq_zero fun y _ => by simp [hLe]
  have wR2_out_eq (A B : Finset ℕ) (f : ℕ → ℕ) {h : ℕ}
      (hh33 : 33 ≤ h.factorization 3) (hDp : 0 < D h) (hkq : D h * (f h / D h) = f h)
      (hLsub : Lset 3 h ⊆ (rad (cof3 h)).primeFactors)
      (hmem : ∀ y, Adm h y → y ≤ f h →
        (∀ q : ℕ, q.Prime → q ≠ 3 → y.factorization q < 32 ∨ y.factorization q < h.factorization q) →
        y ∈ A ∨ y ∈ B) :
      ∑ y ∈ A ∪ B, wR2 f h y =
        (r2Rules.map fun r =>
          if rad (cof3 h) = r.1 ∧ (∏ q ∈ Lset 3 h, q) = r.2.1 ∧ (r.1 ≠ 2 ∨ 8 ≤ cof3 h) ∧ r.2.2.1 < f h / D h
          then (r.2.2.2 : ℝ) / 1000 else 0).sum := by
    dsimp only [wR2]; rw [sum_list_map_finset_sum_top]; congr 1
    refine List.map_congr_left fun r hr => ?_
    obtain ⟨ha, hla, hb, h3a, h3b, hsa, hsl, hsb, hla_a, hclb, hcop, _⟩ := r2Rules_spec r hr
    have hiff_L : Lset 3 h = r.2.1.primeFactors ↔ (∏ q ∈ Lset 3 h, q) = r.2.1 := by
      constructor
      · intro hEq; rw [hEq]; exact rad_eq_of_sqfree (by omega) hsl
      · intro hEq
        have hLpr : ∀ q ∈ Lset 3 h, q.Prime := fun q hq => (Nat.mem_primeFactors.mp (hLsub hq)).1
        rw [← hEq, Nat.primeFactors_prod hLpr]
    have hiff : (33 ≤ h.factorization 3 ∧ Lset 3 h = r.2.1.primeFactors ∧ rad (cof3 h) = r.1 ∧
        (r.1 ≠ 2 ∨ 8 ≤ cof3 h) ∧ D h * r.2.2.1 < f h) ↔
        (rad (cof3 h) = r.1 ∧ (∏ q ∈ Lset 3 h, q) = r.2.1 ∧ (r.1 ≠ 2 ∨ 8 ≤ cof3 h) ∧ r.2.2.1 < f h / D h) := by
      rw [hiff_L]; constructor
      · rintro ⟨_, h1, h2, h3, h4⟩
        have h4' : D h * r.2.2.1 < D h * (f h / D h) := by rwa [hkq]
        exact ⟨h2, h1, h3, lt_of_mul_lt_mul_left h4' (Nat.zero_le _)⟩
      · rintro ⟨h2, h1, h3, h4⟩
        exact ⟨hh33, h1, h2, h3, by rw [← hkq]; exact Nat.mul_lt_mul_of_pos_left h4 hDp⟩
    have h1 := sum_ite_pair (S := A ∪ B)
      (P := 33 ≤ h.factorization 3 ∧ Lset 3 h = r.2.1.primeFactors ∧ rad (cof3 h) = r.1 ∧
        (r.1 ≠ 2 ∨ 8 ≤ cof3 h) ∧ D h * r.2.2.1 < f h)
      (y0 := D h * r.2.2.1) (w := (r.2.2.2 : ℝ) / 1000)
      (Q := fun y => 33 ≤ h.factorization 3 ∧ Lset 3 h = r.2.1.primeFactors ∧ rad (cof3 h) = r.1 ∧
        (r.1 ≠ 2 ∨ 8 ≤ cof3 h) ∧ y = D h * r.2.2.1 ∧ y < f h)
      (fun ⟨h33', hL', hK', _, hlt⟩ => by
        have info := r2_adm_and_info h33' ha hla hb h3a h3b hsa hsl hsb hla_a hclb hcop hL' hK'
        exact Finset.mem_union.mpr (hmem _ info.2.2.2.2.2.1 hlt.le info.2.2.2.2.2.2.2.1))
      (fun y => ⟨fun ⟨a, b, c, d, hy, e'⟩ => ⟨⟨a, b, c, d, hy ▸ e'⟩, hy⟩,
        fun ⟨⟨a, b, c, d, e'⟩, hy⟩ => ⟨a, b, c, d, hy, hy ▸ e'⟩⟩)
    rw [h1]; by_cases hC : rad (cof3 h) = r.1 ∧ (∏ q ∈ Lset 3 h, q) = r.2.1 ∧ (r.1 ≠ 2 ∨ 8 ≤ cof3 h) ∧ r.2.2.1 < f h / D h
    · rw [if_pos (hiff.mpr hC), if_pos hC]
    · rw [if_neg (mt hiff.mp hC), if_neg hC]
  have wO_in_le (A : Finset ℕ) (f : ℕ → ℕ) {h : ℕ} (_hh33 : 33 ≤ h.factorization 3) :
      ∑ g ∈ A, wO f g h ≤ (oRules.map fun r => if cof3 h = r.2.1 then (r.2.2 : ℝ) / 1000 else 0).sum := by
    dsimp only [wO]; rw [sum_list_map_finset_sum_top]
    refine List.sum_le_sum fun r hr => ?_
    obtain ⟨_, _, _, hleg⟩ := oRules_legal r hr
    refine sum_single_le_of_unique A _ ((r.2.2 : ℝ) / 1000) (by positivity) (g0 := 3 ^ (h.factorization 3 + 1) * r.1) ?_ (cof3 h = r.2.1) ?_
    · intro g _ ⟨hg33, hca, hh_eq, _⟩
      have hgpos : 0 < g := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hg33)
      have hfe : g.factorization 3 - 1 = h.factorization 3 := by
        have := (cof3_of_mul (e := g.factorization 3 - 1) hleg.2.1 hleg.2.2.2.1).1
        rw [← hh_eq] at this; exact this.symm
      calc g = 3 ^ g.factorization 3 * cof3 g := (cof3_spec hgpos).2.2.symm
        _ = 3 ^ (h.factorization 3 + 1) * r.1 := by rw [hca, show g.factorization 3 = h.factorization 3 + 1 by omega]
    · rintro ⟨g, _, _, _, hh_eq, _⟩
      have := (cof3_of_mul (e := g.factorization 3 - 1) hleg.2.1 hleg.2.2.2.1).2
      rw [← hh_eq] at this; exact this
  have wA_in_le (A : Finset ℕ) (f : ℕ → ℕ) {h : ℕ} (hA : h ∈ A)
      (hh33 : 33 ≤ h.factorization 3) (hDp : 0 < D h) (hkq : D h * (f h / D h) = f h)
      (hd_eq : D h = 3 ^ (h.factorization 3 - 1) * (cof3 h / rad (cof3 h)))
      (hmono : ∀ g ∈ A, ∀ y ∈ A, Adm g y → Adm y g → y < f g → f y ≤ g) :
      ∑ g ∈ A, wA f g h ≤
        if Lset 3 h = ∅ then (aRules.map fun r => if rad (cof3 h) = r.2.1 ∧ f h / D h ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0).sum else 0 := by
    have hhpos : 0 < h := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hh33)
    have h3t : ¬ 3 ∣ cof3 h := (cof3_spec hhpos).2.1
    dsimp only [wA]; rw [sum_list_map_finset_sum_top]
    by_cases hLe : Lset 3 h = ∅
    · rw [if_pos hLe]; refine List.sum_le_sum fun r hr => ?_
      obtain ⟨ha, hb, h3a, h3b, hsa, hsb, _, hcop⟩ := aRules_spec r hr
      refine sum_single_le_of_unique A _ ((r.2.2 : ℝ) / 1000) (by positivity) (g0 := 3 ^ (h.factorization 3 + 1) * r.1) ?_
        (rad (cof3 h) = r.2.1 ∧ f h / D h ≤ 9 * r.1) ?_
      · intro g _ ⟨hg33, hLg, hrg, hh_eq, _⟩
        have hgpos : 0 < g := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hg33)
        have hcg : cof3 g = r.1 := by rw [cof3_eq_rad_of_Lset_empty hgpos hLg, hrg]
        have hDg : D g = 3 ^ (g.factorization 3 - 1) := by
          rw [D_eq_three_pow_mul hgpos (by omega), hcg, show D r.1 = 1 by dsimp only [D]; rw [rad_eq_of_sqfree ha hsa, Nat.div_self ha], mul_one]
        have hh' : h = 3 ^ (g.factorization 3 - 1) * r.2.1 := by rwa [hDg] at hh_eq
        have hfe : g.factorization 3 - 1 = h.factorization 3 := by
          have := (cof3_of_mul (e := g.factorization 3 - 1) hb h3b).1; rw [← hh'] at this; exact this.symm
        calc g = 3 ^ g.factorization 3 * cof3 g := (cof3_spec hgpos).2.2.symm
          _ = 3 ^ (h.factorization 3 + 1) * r.1 := by rw [hcg, show g.factorization 3 = h.factorization 3 + 1 by omega]
      · rintro ⟨g, hgA, hg33, hLg, hrg, hh_eq, hlt⟩
        have hgpos : 0 < g := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hg33)
        have hcg : cof3 g = r.1 := by rw [cof3_eq_rad_of_Lset_empty hgpos hLg, hrg]
        have hDg : D g = 3 ^ (g.factorization 3 - 1) := by
          rw [D_eq_three_pow_mul hgpos (by omega), hcg, show D r.1 = 1 by dsimp only [D]; rw [rad_eq_of_sqfree ha hsa, Nat.div_self ha], mul_one]
        have hh' : h = 3 ^ (g.factorization 3 - 1) * r.2.1 := by rwa [hDg] at hh_eq
        have hfe : g.factorization 3 - 1 = h.factorization 3 := by
          have := (cof3_of_mul (e := g.factorization 3 - 1) hb h3b).1; rw [← hh'] at this; exact this.symm
        have ht_eq : cof3 h = r.2.1 := by
          have := (cof3_of_mul (e := g.factorization 3 - 1) hb h3b).2; rw [← hh'] at this; exact this
        have hKb : rad (cof3 h) = r.2.1 := by rw [ht_eq]; exact rad_eq_of_sqfree hb hsb
        have hg_eq : g = 3 ^ (h.factorization 3 + 1) * r.1 := by
          calc g = 3 ^ g.factorization 3 * cof3 g := (cof3_spec hgpos).2.2.symm
            _ = 3 ^ (h.factorization 3 + 1) * r.1 := by rw [hcg, show g.factorization 3 = h.factorization 3 + 1 by omega]
        have hga : Adm g h := by
          have hgen : ∀ e : ℕ, 33 ≤ e → g = 3 ^ (e + 1) * r.1 → h = 3 ^ e * r.2.1 → Adm g h := by
            intro e he hg' hh'; rw [hg', hh']; exact adm_cop_sqfree (e := e + 1) (by omega) ha hb h3a h3b hsa hsb hcop
          exact hgen (h.factorization 3) hh33 hg_eq (by rwa [hfe] at hh')
        have hga_rev : Adm h g := by
          have hgen : ∀ e : ℕ, 33 ≤ e → g = 3 ^ (e + 1) * r.1 → h = 3 ^ e * r.2.1 → Adm h g := by
            intro e he hg' hh'; rw [hg', hh']; exact adm_cop_sqfree_rev (e := e + 1) (by omega) ha hb h3a h3b hsa hsb hcop
          exact hgen (h.factorization 3) hh33 hg_eq (by rwa [hfe] at hh')
        have hfle := hmono g hgA h hA hga hga_rev hlt
        have hDh : D h = 3 ^ (h.factorization 3 - 1) := by
          rw [hd_eq, ht_eq, rad_eq_of_sqfree hb hsb, Nat.div_self hb, mul_one]
        have hfle' : f h ≤ g := hfle
        have h9 : 3 ^ (h.factorization 3 + 1) * r.1 = 3 ^ (h.factorization 3 - 1) * (9 * r.1) := by
          rw [show h.factorization 3 + 1 = h.factorization 3 - 1 + 2 by omega, pow_add]; ring
        have hle' : D h * (f h / D h) ≤ D h * (9 * r.1) := by
          calc D h * (f h / D h) = f h := hkq
            _ ≤ g := hfle'
            _ = 3 ^ (h.factorization 3 - 1) * (9 * r.1) := by rw [hg_eq, h9]
            _ = D h * (9 * r.1) := by rw [← hDh]
        exact ⟨hKb, Nat.le_of_mul_le_mul_left hle' hDp⟩
    · rw [if_neg hLe]
      have hzero : ∀ r ∈ aRules, ∑ g ∈ A, (if 33 ≤ g.factorization 3 ∧ Lset 3 g = ∅ ∧
          rad (cof3 g) = r.1 ∧ h = D g * r.2.1 ∧ h < f g then (r.2.2 : ℝ) / 1000 else 0) = 0 := by
        intro r hr; obtain ⟨ha, hb, _, _, hsa, hsb, _, _⟩ := aRules_spec r hr
        refine Finset.sum_eq_zero fun g _ => if_neg ?_
        rintro ⟨hg33, hLg, hrg, hh_eq, _⟩
        have hgpos : 0 < g := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hg33)
        have hcg : cof3 g = r.1 := by rw [cof3_eq_rad_of_Lset_empty hgpos hLg, hrg]
        have hDg : D g = 3 ^ (g.factorization 3 - 1) := by
          rw [D_eq_three_pow_mul hgpos (by omega), hcg, show D r.1 = 1 by dsimp only [D]; rw [rad_eq_of_sqfree ha hsa, Nat.div_self ha], mul_one]
        have hh' : h = 3 ^ (g.factorization 3 - 1) * r.2.1 := by rwa [hDg] at hh_eq
        apply hLe; apply Finset.eq_empty_of_forall_notMem; intro q hq
        have ⟨hqr, hq2⟩ := Finset.mem_filter.mp hq
        have hq3 : q ≠ 3 := fun heq => by subst heq; rw [rad_primeFactors, Nat.mem_primeFactors] at hqr; exact h3t hqr.2.1
        rw [hh', Nat.factorization_mul (by positivity) hb.ne', Finsupp.add_apply,
          prime3.factorization_pow, Finsupp.single_eq_of_ne hq3, zero_add] at hq2
        have : r.2.1.factorization q ≤ 1 := fac_le_one_of_sqfree hsb; omega
      exact le_of_eq (List.sum_eq_zero fun x hx => by
        simp only [List.mem_map] at hx; obtain ⟨r, hr, rfl⟩ := hx; exact hzero r hr)
  have wR2_in_le (A : Finset ℕ) (f : ℕ → ℕ) {h : ℕ} (hA : h ∈ A)
      (hDp : 0 < D h) (hkq : D h * (f h / D h) = f h)
      (hmono : ∀ g ∈ A, ∀ y ∈ A, Adm g y → Adm y g → y < f g → f y ≤ g) :
      ∑ g ∈ A, wR2 f g h ≤
        (r2Rules.map fun r =>
          if rad (cof3 h) = r.2.1 * r.2.2.1 ∧ (∏ q ∈ Lset 3 h, q) ∣ r.2.1 ∧
            (r.1 ≠ 2 ∨ (∏ q ∈ Lset 3 h, q) = r.2.1) ∧ f h / D h ≤ 9 * r.2.1 * r.1
          then (r.2.2.2 : ℝ) / 1000 else 0).sum := by
    dsimp only [wR2]; rw [sum_list_map_finset_sum_top]
    refine List.sum_le_sum fun r hr => ?_
    obtain ⟨ha, hla, hb, h3a, h3b, hsa, hsl, hsb, hla_a, hclb, hcop, _⟩ := r2Rules_spec r hr
    by_cases hex : ∃ g ∈ A, 33 ≤ g.factorization 3 ∧ Lset 3 g = r.2.1.primeFactors ∧
        rad (cof3 g) = r.1 ∧ (r.1 ≠ 2 ∨ 8 ≤ cof3 g) ∧ h = D g * r.2.2.1 ∧ h < f g
    · obtain ⟨g0, hg0A, h30, hL0, hr0, hc0, hh0, hlt0⟩ := hex
      have info := r2_adm_and_info h30 ha hla hb h3a h3b hsa hsl hsb hla_a hclb hcop hL0 hr0
      have hKeq : rad (cof3 h) = r.2.1 * r.2.2.1 := by rw [hh0]; exact info.2.2.2.2.2.2.2.2.1
      have hLsub_r : Lset 3 h ⊆ r.2.1.primeFactors := by rw [hh0]; exact info.2.2.2.2.2.2.2.2.2.1
      have hLdvd : (∏ q ∈ Lset 3 h, q) ∣ r.2.1 := dvd_of_sub_primeFactors (by omega) hLsub_r
      have hL2 : r.1 ≠ 2 ∨ (∏ q ∈ Lset 3 h, q) = r.2.1 := by
        by_cases h2 : r.1 = 2
        · right
          have h8 : 8 ≤ cof3 g0 := hc0.resolve_left (not_not.mpr h2)
          have heq : Lset 3 h = r.2.1.primeFactors := by rw [hh0]; exact info.2.2.2.2.2.2.2.2.2.2.1 h2 h8
          rw [heq]; exact rad_eq_of_sqfree (by omega) hsl
        · left; exact h2
      have hfle := hmono g0 hg0A h hA (hh0 ▸ info.2.2.2.2.2.1) (hh0 ▸ info.2.2.2.2.2.2.1) hlt0
      have hg_eq : g0 = 9 * r.2.1 * r.1 * D h := by rw [hh0]; exact info.2.2.2.2.2.2.2.2.2.2.2.1
      have hkle : f h / D h ≤ 9 * r.2.1 * r.1 := by
        have hfle' : f h ≤ g0 := hfle
        rw [← hkq, hg_eq] at hfle'
        exact Nat.le_of_mul_le_mul_left (by linarith) hDp
      refine sum_single_le_of_unique A _ ((r.2.2.2 : ℝ) / 1000) (by positivity) (g0 := g0) ?_ _ (fun _ => ⟨hKeq, hLdvd, hL2, hkle⟩)
      intro g _ ⟨hg33, hLg, hrg, _, hhg, _⟩
      exact info.2.2.2.2.2.2.2.2.2.2.2.2 g hg33 hLg hrg (hh0 ▸ hhg)
    · push Not at hex
      rw [Finset.sum_eq_zero fun g hg => if_neg fun ⟨a1, a2, a3, a4, a5, a6⟩ => absurd a6 (not_lt.mpr (hex g hg a1 a2 a3 a4 a5))]
      split_ifs <;> positivity
  have sum_wNet_out (S : Finset ℕ) (f : ℕ → ℕ) (h : ℕ) :
      ∑ y ∈ S, wNet f h y =
        (∑ y ∈ S, wBasicLin f h y) - (∑ y ∈ S, wV f h y) +
        (∑ y ∈ S, wW f h y) + (∑ y ∈ S, wO f h y) +
        (∑ y ∈ S, wA f h y) + (∑ y ∈ S, wR2 f h y) := by
    dsimp only [wNet]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have sum_wNet_in (S : Finset ℕ) (f : ℕ → ℕ) (h : ℕ) :
      ∑ g ∈ S, wNet f g h =
        (∑ g ∈ S, wBasicLin f g h) - (∑ g ∈ S, wV f g h) +
        (∑ g ∈ S, wW f g h) + (∑ g ∈ S, wO f g h) +
        (∑ g ∈ S, wA f g h) + (∑ g ∈ S, wR2 f g h) := by
    dsimp only [wNet]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have r2Rules_prod_not_raw : ∀ r ∈ r2Rules, r.2.1 * r.2.2.1 ≤ 34 ∨ r.2.1 * r.2.2.1 ∈ specialKs := by decide
  have aRules_1_not_raw : ∀ r ∈ aRules, r.1 ≤ 34 ∨ r.1 ∈ specialKs := by decide
  have aRules_2_not_raw : ∀ r ∈ aRules, r.2.1 ≤ 34 ∨ r.2.1 ∈ specialKs := by decide
  have r2Rules_prod_le_500 : ∀ r ∈ r2Rules, r.2.1 * r.2.2.1 ≤ 500 := by decide
  have aRules_2_le_500 : ∀ r ∈ aRules, r.2.1 ≤ 500 := by decide
  have wRules_w_le_1000 : ∀ r ∈ wRules, r.2.2 ≤ 1000 := by decide
  have oRules_w_le_1000 : ∀ r ∈ oRules, r.2.2 ≤ 1000 := by decide
  have aRules_w_le_1000 : ∀ r ∈ aRules, r.2.2 ≤ 1000 := by decide
  have r2Rules_w_le_1000 : ∀ r ∈ r2Rules, r.2.2.2 ≤ 1000 := by decide
  -- use top-level list_map_*_top directly
  have zPot_eq_ite (n : ℕ) : zPot n = if n = 2 then (260 : ℝ) / 1000 else 0 := by
    dsimp only [zPot]
    match n with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | k + 3 => simp
  have H2_gt34_step
      (t K : ℕ) (L : Finset ℕ) (k : ℕ) (hKpos : 0 < K) (hKsqf : Squarefree K) (h3K : ¬ 3 ∣ K)
      (hLsub : L ⊆ K.primeFactors) (hvalidK : validK K k) (ht_gt34 : 34 < t)
      (hKt_empty : L = ∅ → t = K)
      (hsmall : ∀ (t K : ℕ) (L : Finset ℕ) (k : ℕ),
        0 < K → Squarefree K → ¬ 3 ∣ K → L ⊆ K.primeFactors → validK K k →
        ((0 < t ∧ t ≤ 34 ∧ ¬ 3 ∣ t ∧ rad t = K ∧ (∀ q, q ∈ L ↔ q ∈ K.primeFactors ∧ q ^ 2 ∣ t)) ∨
         (t = 0 ∧ K ≤ 34 ∧ L.Nonempty) ∨
         (t = 0 ∧ K ∈ specialKs) ∨
         (t = 0 ∧ L = ∅ ∧ 35 ≤ K ∧ K ≤ 500 ∧ K ∉ specialKs)) →
        let d := if t > 0 then t / K else 1
        let b0 := if 3 ∣ k then k / 9 else k
        let adj : ℝ :=
          if t > 0 then
            (if t = 2 then (260 : ℝ) / 1000 else 0)
            - (if d * b0 = 2 then (260 : ℝ) / 1000 else 0)
            - (if t = 2 ∧ 7 < d * k then (150 : ℝ) / 1000 else 0)
            + (if t = 7 ∧ d * k ≤ 18 then (150 : ℝ) / 1000 else 0)
            + (oRules.map fun r => (if t = r.1 ∧ r.2.1 ≤ d * k then (r.2.2 : ℝ) / 1000 else 0)
                - (if t = r.2.1 then (r.2.2 : ℝ) / 1000 else 0)).sum
            + (wRules.map fun r => (if t = r.1 ∧ r.2.1 < d * k then (r.2.2 : ℝ) / 1000 else 0)
                - (if t = r.2.1 ∧ d * k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0)).sum
            + (r2Rules.map fun r =>
                (if K = r.1 ∧ (∏ q ∈ L, q) = r.2.1 ∧ (r.1 ≠ 2 ∨ 8 ≤ t) ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0)
                - (if K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1 then (r.2.2.2 : ℝ) / 1000 else 0)).sum
            + (if L = ∅ then (aRules.map fun r =>
                (if t = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0)
                - (if t = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0)).sum else 0)
          else
            - (if b0 = 1 ∨ b0 = 2 then (260 : ℝ) / 1000 else 0)
            + (r2Rules.map fun r =>
                (if K = r.1 ∧ (∏ q ∈ L, q) = r.2.1 ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0)
                - (if K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1 then (r.2.2.2 : ℝ) / 1000 else 0)).sum
            + (if L = ∅ then (aRules.map fun r =>
                (if K = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0)
                - (if K = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0)).sum else 0)
        (1 : ℝ) / 10000 ≤ SbasicLin K L k - IbasicLin K L k - Real.log ((k : ℝ) / (3 * K : ℕ)) + adj)
      (hlarge : ∀ (K : ℕ) (L : Finset ℕ) (k : ℕ),
        500 < K → Squarefree K → ¬ 3 ∣ K → L ⊆ K.primeFactors → validK K k →
        (1 : ℝ) / 1000 ≤ SbasicLin K L k - IbasicLin K L k - Real.log ((k : ℝ) / (3 * K : ℕ)))
      (hlarge_smallk : ∀ (K : ℕ) (L : Finset ℕ) (k : ℕ),
        500 < K → Squarefree K → ¬ 3 ∣ K → L ⊆ K.primeFactors → validK K k → k ≤ 18 →
        (261 : ℝ) / 1000 ≤ SbasicLin K L k - IbasicLin K L k - Real.log ((k : ℝ) / (3 * K : ℕ))) :
      let b0 := if 3 ∣ k then k / 9 else k
      Real.log ((k : ℝ) / (3 * K : ℕ)) + 1 / 10000 ≤
        (SbasicLin K L k -
          (if t = 2 ∧ 7 < t / K * k then (150 : ℝ) / 1000 else 0) +
          (wRules.map fun r => if t = r.1 ∧ r.2.1 < t / K * k then (r.2.2 : ℝ) / 1000 else 0).sum +
          (oRules.map fun r => if t = r.1 ∧ r.2.1 ≤ t / K * k then (r.2.2 : ℝ) / 1000 else 0).sum +
          (if L = ∅ then (aRules.map fun r => if K = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0).sum else 0)) +
        (r2Rules.map fun r => if K = r.1 ∧ (∏ q ∈ L, q) = r.2.1 ∧ (r.1 ≠ 2 ∨ 8 ≤ t) ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0).sum -
        (IbasicLin K L k -
          (if t = 7 ∧ t / K * k ≤ 18 then (150 : ℝ) / 1000 else 0) +
          (wRules.map fun r => if t = r.2.1 ∧ t / K * k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0).sum +
          (oRules.map fun r => if t = r.2.1 then (r.2.2 : ℝ) / 1000 else 0).sum +
          (if L = ∅ then (aRules.map fun r => if K = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0).sum else 0) +
          (r2Rules.map fun r => if K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1 then (r.2.2.2 : ℝ) / 1000 else 0).sum) +
        (if t = 2 then (260 : ℝ) / 1000 else 0) -
        (if t / K * b0 = 2 then (260 : ℝ) / 1000 else 0) := by
    intro b0
    have hW_0 := list_map_if_zero_top wRules (fun r => t = r.1 ∧ r.2.1 < t / K * k) (fun r => (r.2.2 : ℝ) / 1000)
      (fun r hr h => by have := (wRules_legal r hr).1; omega)
    have hWi_0 := list_map_if_zero_top wRules (fun r => t = r.2.1 ∧ t / K * k ≤ 9 * r.1) (fun r => (r.2.2 : ℝ) / 1000)
      (fun r hr h => by have := (wRules_legal r hr).2.1; omega)
    have hV_0 : (if t = 2 ∧ 7 < t / K * k then (150 : ℝ) / 1000 else 0) = 0 := if_neg (by omega)
    have hVi_0 : (if t = 7 ∧ t / K * k ≤ 18 then (150 : ℝ) / 1000 else 0) = 0 := if_neg (by omega)
    have hZ_0 : (if t = 2 then (260 : ℝ) / 1000 else 0) = 0 := if_neg (by omega)
    have hO_0 := list_map_if_zero_top oRules (fun r => t = r.1 ∧ r.2.1 ≤ t / K * k) (fun r => (r.2.2 : ℝ) / 1000)
      (fun r hr h => by have := (oRules_legal r hr).1; omega)
    have hOi_0 := list_map_if_zero_top oRules (fun r => t = r.2.1) (fun r => (r.2.2 : ℝ) / 1000)
      (fun r hr h => by have := (oRules_legal r hr).2.1; omega)
    rw [hW_0, hWi_0, hV_0, hVi_0, hZ_0, hO_0, hOi_0]
    have hR2_t8 : ∀ r ∈ r2Rules, (r.1 ≠ 2 ∨ 8 ≤ t) := fun _ _ => Or.inr (by omega)
    by_cases hK500 : K ≤ 500
    · have hZ_le_b0 : (if t / K * b0 = 2 then (260 : ℝ) / 1000 else 0) ≤
          (if b0 = 1 ∨ b0 = 2 then (260 : ℝ) / 1000 else 0) := by
        split_ifs with h1 h2
        · rfl
        · exfalso
          have hd2 : b0 ∣ 2 := ⟨t / K, by linarith⟩
          have hb_le : b0 ≤ 2 := Nat.le_of_dvd (by norm_num) hd2
          have hb_pos : 0 < b0 := by by_contra hz; simp [Nat.eq_zero_of_not_pos hz] at h1
          exact h2 (by omega)
        · norm_num
        · rfl
      have hR2_out_eq :
          (r2Rules.map fun r => if K = r.1 ∧ (∏ q ∈ L, q) = r.2.1 ∧ (r.1 ≠ 2 ∨ 8 ≤ t) ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0).sum =
          (r2Rules.map fun r => if K = r.1 ∧ (∏ q ∈ L, q) = r.2.1 ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0).sum :=
        list_map_if_congr_top r2Rules _ _ _ (fun r hr => by simp [hR2_t8 r hr])
      by_cases hK34 : K ≤ 34
      · have hLne : L.Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
          have := hKt_empty he; omega
        have hs := hsmall 0 K L k hKpos hKsqf h3K hLsub hvalidK (Or.inr (Or.inl ⟨rfl, hK34, hLne⟩))
        dsimp only at hs; simp only [lt_self_iff_false, if_false, list_map_sub_sum_top] at hs
        have hR2_in_eq := list_map_if_congr_top r2Rules
          (fun r => K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1)
          (fun r => K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1)
          (fun r => (r.2.2.2 : ℝ) / 1000) (fun _ _ => Iff.rfl)
        have hA_out_eq : (if L = ∅ then (aRules.map fun r => if K = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0).sum else 0) = 0 :=
          if_neg hLne.ne_empty
        have hA_in_eq : (if L = ∅ then (aRules.map fun r => if K = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0).sum else 0) = 0 :=
          if_neg hLne.ne_empty
        rw [if_neg hLne.ne_empty] at hs
        rw [hR2_out_eq, hA_out_eq, hA_in_eq]
        change _ ≤ _ at hs
        have hb0_eq : (if (if 3 ∣ k then k / 9 else k) = 1 ∨ (if 3 ∣ k then k / 9 else k) = 2 then (260 : ℝ) / 1000 else 0) =
            (if b0 = 1 ∨ b0 = 2 then (260 : ℝ) / 1000 else 0) := rfl
        rw [hb0_eq] at hs
        linarith [hZ_le_b0, hR2_in_eq]
      · by_cases hsp : K ∈ specialKs
        · have hs := hsmall 0 K L k hKpos hKsqf h3K hLsub hvalidK (Or.inr (Or.inr (Or.inl ⟨rfl, hsp⟩)))
          dsimp only at hs; simp only [lt_self_iff_false, if_false, list_map_sub_sum_top] at hs
          have hR2_in_eq := list_map_if_congr_top r2Rules
            (fun r => K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1)
            (fun r => K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1)
            (fun r => (r.2.2.2 : ℝ) / 1000) (fun _ _ => Iff.rfl)
          rw [hR2_out_eq]
          have hb0_eq : (if (if 3 ∣ k then k / 9 else k) = 1 ∨ (if 3 ∣ k then k / 9 else k) = 2 then (260 : ℝ) / 1000 else 0) =
              (if b0 = 1 ∨ b0 = 2 then (260 : ℝ) / 1000 else 0) := rfl
          rw [hb0_eq] at hs
          by_cases hLe : L = ∅
          · subst hLe
            have hs' : 1 / 10000 ≤ SbasicLin K ∅ k - IbasicLin K ∅ k - Real.log ((k : ℝ) / (3 * K : ℕ)) +
                ((-(if b0 = 1 ∨ b0 = 2 then (260 : ℝ) / 1000 else 0)) +
                  ((r2Rules.map fun r => if K = r.1 ∧ (∏ q ∈ (∅ : Finset ℕ), q) = r.2.1 ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0).sum -
                   (r2Rules.map fun r => if K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ (∅ : Finset ℕ), q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ (∅ : Finset ℕ), q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1 then (r.2.2.2 : ℝ) / 1000 else 0).sum) +
                  ((aRules.map fun r => if K = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0).sum -
                   (aRules.map fun r => if K = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0).sum)) := by
              rw [if_pos rfl] at hs; exact hs
            rw [if_pos rfl, if_pos rfl]
            linarith [hZ_le_b0, hs']
          · rw [if_neg hLe] at hs
            rw [if_neg hLe, if_neg hLe]
            linarith [hZ_le_b0, hs]
        · have hs := hsmall 0 K ∅ k hKpos hKsqf h3K (Finset.empty_subset _) hvalidK
            (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega, hK500, hsp⟩)))
          dsimp only at hs; simp only [lt_self_iff_false, if_false, if_true, list_map_sub_sum_top] at hs
          have hnot1 : ∀ r ∈ aRules, K ≠ r.1 := fun r hr heq => by
            rcases aRules_1_not_raw r hr with hle | hin
            · exact hK34 (heq ▸ hle)
            · exact hsp (heq ▸ hin)
          have hnot2 : ∀ r ∈ aRules, K ≠ r.2.1 := fun r hr heq => by
            rcases aRules_2_not_raw r hr with hle | hin
            · exact hK34 (heq ▸ hle)
            · exact hsp (heq ▸ hin)
          have hnotr : ∀ r ∈ r2Rules, K ≠ r.2.1 * r.2.2.1 := fun r hr heq => by
            rcases r2Rules_prod_not_raw r hr with hle | hin
            · exact hK34 (heq ▸ hle)
            · exact hsp (heq ▸ hin)
          have hz1 := list_map_if_zero_top r2Rules (fun r => K = r.1 ∧ (∏ q ∈ (∅ : Finset ℕ), q) = r.2.1 ∧ r.2.2.1 < k)
            (fun r => (r.2.2.2 : ℝ) / 1000) (fun r hr ⟨_, h1, _⟩ => by rw [Finset.prod_empty] at h1; have := (r2Rules_spec r hr).2.1; omega)
          have hz2 := list_map_if_zero_top r2Rules (fun r => K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ (∅ : Finset ℕ), q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ (∅ : Finset ℕ), q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1)
            (fun r => (r.2.2.2 : ℝ) / 1000) (fun r hr ⟨heq, _, _, _⟩ => hnotr r hr heq)
          have hz3 := list_map_if_zero_top aRules (fun r => K = r.1 ∧ r.2.1 < k)
            (fun r => (r.2.2 : ℝ) / 1000) (fun r hr ⟨heq, _⟩ => hnot1 r hr heq)
          have hz4 := list_map_if_zero_top aRules (fun r => K = r.2.1 ∧ k ≤ 9 * r.1)
            (fun r => (r.2.2 : ℝ) / 1000) (fun r hr ⟨heq, _⟩ => hnot2 r hr heq)
          have hR2_in0 := list_map_if_zero_top r2Rules
            (fun r => K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1)
            (fun r => (r.2.2.2 : ℝ) / 1000) (fun r hr ⟨heq, _, _, _⟩ => hnotr r hr heq)
          have hA_in0 : (if L = ∅ then (aRules.map fun r => if K = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0).sum else 0) = 0 := by
            split_ifs <;> [exact hz4; rfl]
          have hR2_out_nn : 0 ≤ (r2Rules.map fun r => if K = r.1 ∧ (∏ q ∈ L, q) = r.2.1 ∧ (r.1 ≠ 2 ∨ 8 ≤ t) ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0).sum :=
            List.sum_nonneg fun x hx => by simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; split_ifs <;> positivity
          have hA_out_nn : 0 ≤ (if L = ∅ then (aRules.map fun r => if K = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0).sum else 0) := by
            split_ifs
            · exact List.sum_nonneg fun x hx => by simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; split_ifs <;> positivity
            · rfl
          have hS_eq := SbasicLin_P3_eq K L k
          have hI_le := IbasicLin_P3_le_empty K L k
          have hb0_eq : (if (if 3 ∣ k then k / 9 else k) = 1 ∨ (if 3 ∣ k then k / 9 else k) = 2 then (260 : ℝ) / 1000 else 0) =
              (if b0 = 1 ∨ b0 = 2 then (260 : ℝ) / 1000 else 0) := rfl
          rw [hb0_eq] at hs
          have hzero_adj :
              (-(if b0 = 1 ∨ b0 = 2 then (260 : ℝ) / 1000 else 0)) +
              ((r2Rules.map fun r => if K = r.1 ∧ (∏ q ∈ (∅ : Finset ℕ), q) = r.2.1 ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0).sum -
               (r2Rules.map fun r => if K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ (∅ : Finset ℕ), q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ (∅ : Finset ℕ), q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1 then (r.2.2.2 : ℝ) / 1000 else 0).sum) +
              ((aRules.map fun r => if K = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0).sum -
               (aRules.map fun r => if K = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0).sum) =
              -(if b0 = 1 ∨ b0 = 2 then (260 : ℝ) / 1000 else 0) := by
            rw [hz1, hz2, hz3, hz4]; ring
          have hs' : 1 / 10000 ≤ SbasicLin K ∅ k - IbasicLin K ∅ k - Real.log ((k : ℝ) / (3 * K : ℕ)) -
              (if b0 = 1 ∨ b0 = 2 then (260 : ℝ) / 1000 else 0) := by
            rw [hzero_adj] at hs; linarith
          rw [hR2_in0, hA_in0]
          linarith [hs', hZ_le_b0, hR2_out_nn, hA_out_nn, hS_eq, hI_le]
    · have hKgt : 500 < K := by omega
      have hR2_in0 := list_map_if_zero_top r2Rules
        (fun r => K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1)
        (fun r => (r.2.2.2 : ℝ) / 1000) (fun r hr ⟨heq, _, _, _⟩ => by have := r2Rules_prod_le_500 r hr; omega)
      have hA_in0 : (if L = ∅ then (aRules.map fun r => if K = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0).sum else 0) = 0 := by
        split_ifs
        · exact list_map_if_zero_top aRules (fun r => K = r.2.1 ∧ k ≤ 9 * r.1) (fun r => (r.2.2 : ℝ) / 1000)
            (fun r hr ⟨heq, _⟩ => by have := aRules_2_le_500 r hr; omega)
        · rfl
      have hR2_out_nn : 0 ≤ (r2Rules.map fun r => if K = r.1 ∧ (∏ q ∈ L, q) = r.2.1 ∧ (r.1 ≠ 2 ∨ 8 ≤ t) ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0).sum :=
        List.sum_nonneg fun x hx => by simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; split_ifs <;> positivity
      have hA_out_nn : 0 ≤ (if L = ∅ then (aRules.map fun r => if K = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0).sum else 0) := by
        split_ifs
        · exact List.sum_nonneg fun x hx => by simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; split_ifs <;> positivity
        · rfl
      rw [hR2_in0, hA_in0]
      by_cases hZ2 : (t / K) * b0 = 2
      · have hk18 : k ≤ 18 := by
          have hb_le : b0 ≤ 2 := Nat.le_of_dvd (by norm_num) ⟨t / K, by linarith⟩
          dsimp [b0] at hb_le; split_ifs at hb_le with h3k
          · rcases hvalidK.2 3 prime3 (Or.inl rfl) with hn | ⟨h9, _⟩
            · exact absurd h3k hn
            · have := Nat.mul_div_cancel' h9; omega
          · omega
        have hlg := hlarge_smallk K L k hKgt hKsqf h3K hLsub hvalidK hk18
        rw [if_pos hZ2]; linarith
      · have hlg := hlarge K L k hKgt hKsqf h3K hLsub hvalidK
        rw [if_neg hZ2]; linarith
  have H2_of_arith
      (hsmall : ∀ (t K : ℕ) (L : Finset ℕ) (k : ℕ),
        0 < K → Squarefree K → ¬ 3 ∣ K → L ⊆ K.primeFactors → validK K k →
        ((0 < t ∧ t ≤ 34 ∧ ¬ 3 ∣ t ∧ rad t = K ∧ (∀ q, q ∈ L ↔ q ∈ K.primeFactors ∧ q ^ 2 ∣ t)) ∨
         (t = 0 ∧ K ≤ 34 ∧ L.Nonempty) ∨
         (t = 0 ∧ K ∈ specialKs) ∨
         (t = 0 ∧ L = ∅ ∧ 35 ≤ K ∧ K ≤ 500 ∧ K ∉ specialKs)) →
        let d := if t > 0 then t / K else 1
        let b0 := if 3 ∣ k then k / 9 else k
        let adj : ℝ :=
          if t > 0 then
            (if t = 2 then (260 : ℝ) / 1000 else 0)
            - (if d * b0 = 2 then (260 : ℝ) / 1000 else 0)
            - (if t = 2 ∧ 7 < d * k then (150 : ℝ) / 1000 else 0)
            + (if t = 7 ∧ d * k ≤ 18 then (150 : ℝ) / 1000 else 0)
            + (oRules.map fun r => (if t = r.1 ∧ r.2.1 ≤ d * k then (r.2.2 : ℝ) / 1000 else 0)
                - (if t = r.2.1 then (r.2.2 : ℝ) / 1000 else 0)).sum
            + (wRules.map fun r => (if t = r.1 ∧ r.2.1 < d * k then (r.2.2 : ℝ) / 1000 else 0)
                - (if t = r.2.1 ∧ d * k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0)).sum
            + (r2Rules.map fun r =>
                (if K = r.1 ∧ (∏ q ∈ L, q) = r.2.1 ∧ (r.1 ≠ 2 ∨ 8 ≤ t) ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0)
                - (if K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1 then (r.2.2.2 : ℝ) / 1000 else 0)).sum
            + (if L = ∅ then (aRules.map fun r =>
                (if t = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0)
                - (if t = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0)).sum else 0)
          else
            - (if b0 = 1 ∨ b0 = 2 then (260 : ℝ) / 1000 else 0)
            + (r2Rules.map fun r =>
                (if K = r.1 ∧ (∏ q ∈ L, q) = r.2.1 ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0)
                - (if K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1 then (r.2.2.2 : ℝ) / 1000 else 0)).sum
            + (if L = ∅ then (aRules.map fun r =>
                (if K = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0)
                - (if K = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0)).sum else 0)
        (1 : ℝ) / 10000 ≤ SbasicLin K L k - IbasicLin K L k - Real.log ((k : ℝ) / (3 * K : ℕ)) + adj)
      (hlarge : ∀ (K : ℕ) (L : Finset ℕ) (k : ℕ),
        500 < K → Squarefree K → ¬ 3 ∣ K → L ⊆ K.primeFactors → validK K k →
        (1 : ℝ) / 1000 ≤ SbasicLin K L k - IbasicLin K L k - Real.log ((k : ℝ) / (3 * K : ℕ)))
      (hlarge_smallk : ∀ (K : ℕ) (L : Finset ℕ) (k : ℕ),
        500 < K → Squarefree K → ¬ 3 ∣ K → L ⊆ K.primeFactors → validK K k → k ≤ 18 →
        (261 : ℝ) / 1000 ≤ SbasicLin K L k - IbasicLin K L k - Real.log ((k : ℝ) / (3 * K : ℕ)))
      (hB_basic : ∀ (K : ℕ) (L : Finset ℕ), 0 < K → Squarefree K → ¬ 3 ∣ K → L ⊆ K.primeFactors →
        IbasicLin K L 0 ≤ 100) :
      ∀ (A B : Finset ℕ) (f : ℕ → ℕ),
        (∀ h ∈ A, 33 ≤ h.factorization 3) →
        (∀ h ∈ A, Adm h (f h)) →
        (∀ h ∈ A, ∀ y, Adm h y → y ≤ f h →
          (∀ q : ℕ, q.Prime → q ≠ 3 →
            y.factorization q < 32 ∨ y.factorization q < h.factorization q) →
          y ∈ A ∨ y ∈ B) →
        Set.InjOn f (A : Set ℕ) →
        (∀ h ∈ A, f h ∈ A → f (f h) ≠ h) →
        (∀ h ∈ A, ∀ y ∈ A, Adm h y → Adm y h → y < f h → f y ≤ h) →
        (∃ r, ∀ h ∈ A, h ≠ r →
          (∃ g ∈ A, f g = h) ∨ (∃ q : ℕ, q.Prime ∧ q ≠ 3 ∧ 32 ≤ h.factorization q)) →
        ∑ h ∈ A, (Real.log (f h : ℝ) - Real.log (h : ℝ) + 1 / 10000) ≤
          200 * (1 + (B.card : ℝ)) := by
    intro A B f hA33 hadm hmem hinj _hno2 hmono hpred
    refine charging_bound_p 3 A B f Z hinj hpred Z_nonneg Z_le_200 (fun _ => Z_zero_of_big_fac) (wNet f)
      (fun g _ y => wNet_nonneg f g y) ?_ ?_
    · intro h hA
      have hh33 := hA33 h hA
      have hhpos : 0 < h := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hh33)
      have hfh_adm := hadm h hA
      have hDp := D_pos_of_pos hhpos
      have hDvd := D_dvd_of_Adm hhpos hfh_adm
      have hfh_pos := hfh_adm.1
      set e := h.factorization 3
      set t := cof3 h
      set K := rad t
      set L := Lset 3 h
      set k := f h / D h
      have ⟨htpos, h3t, hmul_h⟩ := cof3_spec hhpos
      have hKpos : 0 < K := rad_pos t
      have hKsqf : Squarefree K := rad_squarefree t
      have h3K : ¬ 3 ∣ K := fun hd => h3t (hd.trans (rad_dvd t))
      have hLsub : L ⊆ K.primeFactors := fun q hq => (Finset.mem_filter.mp hq).1
      have hLiff : ∀ q, q ∈ L ↔ q ∈ K.primeFactors ∧ q ^ 2 ∣ t := by
        intro q; constructor
        · intro hq
          obtain ⟨hqr, hq2⟩ := Finset.mem_filter.mp hq
          have hqp := (Nat.mem_primeFactors.mp hqr).1
          have hq3 : q ≠ 3 := fun heq => by subst heq; rw [rad_primeFactors, Nat.mem_primeFactors] at hqr; exact h3t hqr.2.1
          refine ⟨hqr, (Nat.Prime.pow_dvd_iff_le_factorization hqp htpos.ne').mpr ?_⟩
          rw [cof3_factorization hhpos, if_neg hq3]; exact hq2
        · rintro ⟨hqr, hq2⟩
          have hqp := (Nat.mem_primeFactors.mp hqr).1
          have hq3 : q ≠ 3 := fun heq => by subst heq; rw [Nat.mem_primeFactors] at hqr; exact h3K hqr.2.1
          refine Finset.mem_filter.mpr ⟨hqr, ?_⟩
          have := (Nat.Prime.pow_dvd_iff_le_factorization hqp htpos.ne').mp hq2
          rwa [cof3_factorization hhpos, if_neg hq3] at this
      have hvalidK : validK K k := by
        refine ⟨Nat.div_pos (Nat.le_of_dvd hfh_pos hDvd) hDp, fun q hqp hq3K => ?_⟩
        have hkq : D h * k = f h := Nat.mul_div_cancel' hDvd
        have hkpos : 0 < k := Nat.div_pos (Nat.le_of_dvd hfh_pos hDvd) hDp
        have hfq : q ∣ rad h := by
          rw [rad_eq_p_mul_rad_cofp prime3 hhpos (by omega)]
          rcases hq3K with rfl | hqK; · exact dvd_mul_right _ _
          · exact dvd_mul_of_dvd_right hqK _
        have hqmem : q ∈ h.primeFactors := by
          rw [← rad_primeFactors, Nat.mem_primeFactors]; exact ⟨hqp, hfq, (rad_pos h).ne'⟩
        have hqv_h : 1 ≤ h.factorization q :=
          hqp.factorization_pos_of_dvd hhpos.ne' (Nat.mem_primeFactors.mp hqmem).2.1
        have hqv_D : (D h).factorization q = h.factorization q - 1 := D_factorization hhpos.ne'
        have hqv_f : (f h).factorization q = (D h).factorization q + k.factorization q := by
          rw [← hkq, Nat.factorization_mul hDp.ne' hkpos.ne', Finsupp.add_apply]
        have hdiff := hfh_adm.2.2 q hqmem
        by_cases hdk : q ∣ k
        · right
          have hfk_pos : 0 < k.factorization q := hqp.factorization_pos_of_dvd hkpos.ne' hdk
          have hfk : k.factorization q = 2 := by omega
          refine ⟨(Nat.Prime.pow_dvd_iff_le_factorization hqp hkpos.ne').mpr (by omega),
            fun h3 => by have := (Nat.Prime.pow_dvd_iff_le_factorization hqp hkpos.ne').mp h3; omega⟩
        · left; exact hdk
      have hlog_eq : Real.log (f h : ℝ) - Real.log (h : ℝ) = Real.log ((k : ℝ) / (3 * K : ℕ)) := by
        have hf_eq : (f h : ℝ) = (D h : ℝ) * (k : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hDvd).symm
        have hh_eq : (h : ℝ) = (D h : ℝ) * ((3 * K : ℕ) : ℝ) := by
          have := D_mul_rad h; rw [rad_eq_p_mul_rad_cofp prime3 hhpos (by omega)] at this
          exact_mod_cast this.symm
        have hkpos := hvalidK.1
        rw [hf_eq, hh_eq, ← Real.log_div (by positivity) (by positivity),
          mul_div_mul_left _ _ (by positivity : (D h : ℝ) ≠ 0)]
      have hbasic_out := sum_wBasicLin_out_eq A B f hh33 hfh_adm (hmem h hA)
      have hbasic_in : ∑ g ∈ A, wBasicLin f g h ≤ IbasicLin K L k :=
        sum_wBasicLin_in_le_symm A f hhpos (by omega) fun g hg hga hyg hlt => by
          have hfle := hmono g hg h hA hga hyg hlt
          calc k * D h = D h * k := mul_comm _ _
            _ = f h := Nat.mul_div_cancel' hDvd
            _ ≤ g := hfle
      have hkq : D h * k = f h := Nat.mul_div_cancel' hDvd
      have hd_eq : D h = 3 ^ (e - 1) * (t / K) := D_eq_three_pow_mul hhpos (by omega)
      have hDt_pos : 0 < t / K := D_pos_of_pos htpos
      have h3Dt : ¬ 3 ∣ t / K := fun hd => h3t (hd.trans ⟨K, (D_mul_rad t).symm⟩)
      set b0 := if 3 ∣ k then k / 9 else k
      have hZf : Z (f h) = zPot ((t / K) * b0) := by
        have hf3 : f h = 3 ^ (e - 1) * (t / K * k) := by rw [← hkq, hd_eq]; ring
        have hcof_f : cof3 (f h) = (t / K) * b0 := by
          by_cases h3k : 3 ∣ k
          · rcases hvalidK.2 3 prime3 (Or.inl rfl) with hn | ⟨h9, h27⟩
            · exact absurd h3k hn
            · have hk9 : k = 9 * (k / 9) := (Nat.mul_div_cancel' h9).symm
              have h3k9 : ¬ 3 ∣ k / 9 := fun hd => h27 (by rw [hk9]; exact mul_dvd_mul_left 9 hd)
              have hk9_pos : 0 < k / 9 := Nat.div_pos (Nat.le_of_dvd hvalidK.1 h9) (by norm_num)
              have hfe : f h = 3 ^ (e + 1) * (t / K * (k / 9)) := by
                have hpow : 3 ^ (e + 1) = 3 ^ (e - 1) * 9 := by
                  calc 3 ^ (e + 1) = 3 ^ (e - 1 + 2) := by congr 1; omega
                    _ = 3 ^ (e - 1) * 9 := by rw [pow_add]; norm_num
                have hmul9 : 9 * (k / 9) = k := Nat.mul_div_cancel' h9
                calc f h = 3 ^ (e - 1) * (t / K * k) := hf3
                  _ = 3 ^ (e - 1) * (t / K * (9 * (k / 9))) := by rw [hmul9]
                  _ = (3 ^ (e - 1) * 9) * (t / K * (k / 9)) := by ring
                  _ = 3 ^ (e + 1) * (t / K * (k / 9)) := by rw [hpow]
              rw [hfe, (cof3_of_mul (Nat.mul_pos hDt_pos hk9_pos) (fun hd => by
                rcases prime3.dvd_mul.mp hd with h1 | h2 <;> [exact h3Dt h1; exact h3k9 h2])).2]
              simp [b0, h3k]
          · rw [hf3, (cof3_of_mul (Nat.mul_pos hDt_pos hvalidK.1) (fun hd => by
              rcases prime3.dvd_mul.mp hd with h1 | h2 <;> [exact h3Dt h1; exact h3k h2])).2]
            simp [b0, h3k]
        dsimp only [Z]; rw [hcof_f]
      have hW_out : ∑ y ∈ A ∪ B, wW f h y =
          (wRules.map fun r => if t = r.1 ∧ r.2.1 < t / K * k then (r.2.2 : ℝ) / 1000 else 0).sum := by
        dsimp only [wW]; rw [sum_list_map_finset_sum_top]; congr 1
        refine List.map_congr_left fun r hr => ?_
        obtain ⟨_, hb34, _, hleg, _⟩ := wRules_legal r hr
        have hiff : (33 ≤ e ∧ t = r.1 ∧ 3 ^ (e - 1) * r.2.1 < f h) ↔ (t = r.1 ∧ r.2.1 < t / K * k) := by
          have hf_eq : f h = 3 ^ (e - 1) * (t / K * k) := by rw [← hkq, hd_eq]; ring
          rw [hf_eq]; constructor
          · rintro ⟨_, ht1, hlt⟩; exact ⟨ht1, by nlinarith [show 0 < 3 ^ (e - 1) by positivity]⟩
          · rintro ⟨ht1, hlt⟩; exact ⟨hh33, ht1, by nlinarith [show 0 < 3 ^ (e - 1) by positivity]⟩
        have h1 := sum_ite_eq_single (A ∪ B) (33 ≤ e ∧ t = r.1 ∧ 3 ^ (e - 1) * r.2.1 < f h) ((r.2.2 : ℝ) / 1000)
          (y0 := 3 ^ (e - 1) * r.2.1) fun ⟨_, ht1, hlt⟩ => by
            have hy_adm : Adm h (3 ^ (e - 1) * r.2.1) := by
              have hh_eq : h = 3 ^ e * r.1 := by
                have : cof3 h = r.1 := ht1
                calc h = 3 ^ h.factorization 3 * cof3 h := hmul_h.symm
                  _ = 3 ^ e * r.1 := by rw [this]
              rw [hh_eq]; exact adm_of_legalCof hh33 hleg
            exact Finset.mem_union.mpr (hmem h hA _ hy_adm hlt.le fun q hqp hq3 => by
              left; rw [Nat.factorization_mul (by positivity) hleg.2.1.ne', Finsupp.add_apply,
                prime3.factorization_pow, Finsupp.single_eq_of_ne hq3, zero_add]
              exact factor_lt32_of_le34 hleg.2.1 hb34 hqp)
        have hpred_eq : ∀ y, (33 ≤ e ∧ t = r.1 ∧ y = 3 ^ (e - 1) * r.2.1 ∧ y < f h) ↔
            ((33 ≤ e ∧ t = r.1 ∧ 3 ^ (e - 1) * r.2.1 < f h) ∧ y = 3 ^ (e - 1) * r.2.1) := fun y => by
          constructor; · rintro ⟨a, b, rfl, c⟩; exact ⟨⟨a, b, c⟩, rfl⟩
          · rintro ⟨⟨a, b, c⟩, rfl⟩; exact ⟨a, b, rfl, c⟩
        rw [show ∑ y ∈ A ∪ B, (if 33 ≤ e ∧ t = r.1 ∧ y = 3 ^ (e - 1) * r.2.1 ∧ y < f h then (r.2.2 : ℝ) / 1000 else 0) =
            ∑ y ∈ A ∪ B, (if (33 ≤ e ∧ t = r.1 ∧ 3 ^ (e - 1) * r.2.1 < f h) ∧ y = 3 ^ (e - 1) * r.2.1 then (r.2.2 : ℝ) / 1000 else 0)
          from Finset.sum_congr rfl fun y _ => by simp only [hpred_eq y]]
        rw [h1]; by_cases hC : t = r.1 ∧ r.2.1 < t / K * k
        · rw [if_pos (hiff.mpr hC), if_pos hC]
        · rw [if_neg (mt hiff.mp hC), if_neg hC]
      have hW_in : ∑ g ∈ A, wW f g h ≤
          (wRules.map fun r => if t = r.2.1 ∧ t / K * k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0).sum := by
        dsimp only [wW]; rw [sum_list_map_finset_sum_top]
        refine List.sum_le_sum fun r hr => ?_
        obtain ⟨_, _, _, hleg, hleg_rev⟩ := wRules_legal r hr
        refine sum_single_le_of_unique A _ ((r.2.2 : ℝ) / 1000) (by positivity) (g0 := 3 ^ (e + 1) * r.1) ?_
          (t = r.2.1 ∧ t / K * k ≤ 9 * r.1) ?_
        · intro g _ ⟨hg33, hca, hh_eq, _⟩
          have hgpos : 0 < g := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hg33)
          have hfe : g.factorization 3 - 1 = e := by
            have := (cof3_of_mul (e := g.factorization 3 - 1) hleg.2.1 hleg.2.2.2.1).1
            rw [← hh_eq] at this; exact this.symm
          calc g = 3 ^ g.factorization 3 * cof3 g := (cof3_spec hgpos).2.2.symm
            _ = 3 ^ (e + 1) * r.1 := by rw [hca, show g.factorization 3 = e + 1 by omega]
        · rintro ⟨g, hgA, hg33, hca, hh_eq, hlt⟩
          have hgpos : 0 < g := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hg33)
          have hfe : g.factorization 3 - 1 = e := by
            have := (cof3_of_mul (e := g.factorization 3 - 1) hleg.2.1 hleg.2.2.2.1).1
            rw [← hh_eq] at this; exact this.symm
          have htb : t = r.2.1 := by
            have := (cof3_of_mul (e := g.factorization 3 - 1) hleg.2.1 hleg.2.2.2.1).2
            rw [← hh_eq] at this; exact this
          have hg_eq : g = 3 ^ (e + 1) * r.1 := by
            calc g = 3 ^ g.factorization 3 * cof3 g := (cof3_spec hgpos).2.2.symm
              _ = 3 ^ (e + 1) * r.1 := by rw [hca, show g.factorization 3 = e + 1 by omega]
          have hga : Adm g h := by
            rw [hg_eq, hh_eq, hfe]; exact adm_of_legalCof (e := e + 1) (by omega) hleg
          have hga_rev : Adm h g := by
            rw [hg_eq, hh_eq, hfe]; exact adm_of_legalCof_rev (e := e + 1) (by omega) hleg
          have hfle := hmono g hgA h hA hga hga_rev hlt
          have hf_eq : f h = 3 ^ (e - 1) * (t / K * k) := by rw [← hkq, hd_eq]; ring
          rw [hf_eq, hg_eq] at hfle
          have h9 : 3 ^ (e + 1) * r.1 = 3 ^ (e - 1) * (9 * r.1) := by
            rw [show e + 1 = e - 1 + 2 by omega, pow_add]; ring
          rw [h9] at hfle
          exact ⟨htb, by nlinarith [show 0 < 3 ^ (e - 1) by positivity]⟩
      have hV_out : ∑ y ∈ A ∪ B, wV f h y = if t = 2 ∧ 7 < t / K * k then (150 : ℝ) / 1000 else 0 := by
        dsimp only [wV]
        have hiff : (33 ≤ e ∧ t = 2 ∧ 3 ^ (e - 1) * 7 < f h) ↔ (t = 2 ∧ 7 < t / K * k) := by
          have : f h = 3 ^ (e - 1) * (t / K * k) := by rw [← hkq, hd_eq]; ring
          rw [this]; constructor
          · rintro ⟨_, ht2, hlt⟩; exact ⟨ht2, by nlinarith [show 0 < 3 ^ (e - 1) by positivity]⟩
          · rintro ⟨ht2, hlt⟩; exact ⟨hh33, ht2, by nlinarith [show 0 < 3 ^ (e - 1) by positivity]⟩
        have h1 := sum_ite_eq_single (A ∪ B) (33 ≤ e ∧ t = 2 ∧ 3 ^ (e - 1) * 7 < f h) ((150 : ℝ) / 1000)
          (y0 := 3 ^ (e - 1) * 7) fun ⟨_, ht2, hlt⟩ => by
            have hy_adm : Adm h (3 ^ (e - 1) * 7) := by
              have hh_eq : h = 3 ^ e * 2 := by
                have : cof3 h = 2 := ht2
                calc h = 3 ^ h.factorization 3 * cof3 h := hmul_h.symm
                  _ = 3 ^ e * 2 := by rw [this]
              rw [hh_eq]; exact adm_of_legalCof hh33 v27_legal.1
            exact Finset.mem_union.mpr (hmem h hA _ hy_adm hlt.le fun q hqp hq3 => by
              left; rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply,
                prime3.factorization_pow, Finsupp.single_eq_of_ne hq3, zero_add]
              exact factor_lt32_of_le34 (by norm_num) (by norm_num) hqp)
        have hpred_eq : ∀ y, (33 ≤ e ∧ t = 2 ∧ y = 3 ^ (e - 1) * 7 ∧ y < f h) ↔
            ((33 ≤ e ∧ t = 2 ∧ 3 ^ (e - 1) * 7 < f h) ∧ y = 3 ^ (e - 1) * 7) := fun y => by
          constructor; · rintro ⟨a, b, rfl, c⟩; exact ⟨⟨a, b, c⟩, rfl⟩
          · rintro ⟨⟨a, b, c⟩, rfl⟩; exact ⟨a, b, rfl, c⟩
        rw [show ∑ y ∈ A ∪ B, (if 33 ≤ e ∧ t = 2 ∧ y = 3 ^ (e - 1) * 7 ∧ y < f h then (150 : ℝ) / 1000 else 0) =
            ∑ y ∈ A ∪ B, (if (33 ≤ e ∧ t = 2 ∧ 3 ^ (e - 1) * 7 < f h) ∧ y = 3 ^ (e - 1) * 7 then (150 : ℝ) / 1000 else 0)
          from Finset.sum_congr rfl fun y _ => by simp only [hpred_eq y]]
        rw [h1]; by_cases hC : t = 2 ∧ 7 < t / K * k
        · rw [if_pos (hiff.mpr hC), if_pos hC]
        · rw [if_neg (mt hiff.mp hC), if_neg hC]
      have hV_in : ∑ g ∈ A, wV f g h ≤ if t = 7 ∧ t / K * k ≤ 18 then (150 : ℝ) / 1000 else 0 := by
        dsimp only [wV]
        refine sum_single_le_of_unique A _ ((150 : ℝ) / 1000) (by norm_num) (g0 := 3 ^ (e + 1) * 2) ?_
          (t = 7 ∧ t / K * k ≤ 18) ?_
        · intro g _ ⟨hg33, hc2, hh_eq, _⟩
          have hgpos : 0 < g := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hg33)
          have hfe : g.factorization 3 - 1 = e := by
            have := (cof3_of_mul (e := g.factorization 3 - 1) (t := 7) (by norm_num) (by norm_num)).1
            rw [← hh_eq] at this; exact this.symm
          calc g = 3 ^ g.factorization 3 * cof3 g := (cof3_spec hgpos).2.2.symm
            _ = 3 ^ (e + 1) * 2 := by rw [hc2, show g.factorization 3 = e + 1 by omega]
        · rintro ⟨g, hgA, hg33, hc2, hh_eq, hlt⟩
          have hgpos : 0 < g := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hg33)
          have hfe : g.factorization 3 - 1 = e := by
            have := (cof3_of_mul (e := g.factorization 3 - 1) (t := 7) (by norm_num) (by norm_num)).1
            rw [← hh_eq] at this; exact this.symm
          have ht7 : t = 7 := by
            have := (cof3_of_mul (e := g.factorization 3 - 1) (t := 7) (by norm_num) (by norm_num)).2
            rw [← hh_eq] at this; exact this
          have hg_eq : g = 3 ^ (e + 1) * 2 := by
            calc g = 3 ^ g.factorization 3 * cof3 g := (cof3_spec hgpos).2.2.symm
              _ = 3 ^ (e + 1) * 2 := by rw [hc2, show g.factorization 3 = e + 1 by omega]
          have hga : Adm g h := by
            rw [hg_eq, hh_eq, hfe]; exact adm_of_legalCof (e := e + 1) (by omega) v27_legal.1
          have hga_rev : Adm h g := by
            rw [hg_eq, hh_eq, hfe]; exact adm_of_legalCof_rev (e := e + 1) (by omega) v27_legal.1
          have hfle := hmono g hgA h hA hga hga_rev hlt
          have hf_eq : f h = 3 ^ (e - 1) * (t / K * k) := by rw [← hkq, hd_eq]; ring
          rw [hf_eq, hg_eq] at hfle
          have : 3 ^ (e - 1) * (t / K * k) ≤ 3 ^ (e - 1) * 18 := by
            have h18 : 3 ^ (e + 1) * 2 = 3 ^ (e - 1) * 18 := by
              rw [show e + 1 = e - 1 + 2 by omega, pow_add]; ring
            rwa [h18] at hfle
          exact ⟨ht7, by nlinarith [show 0 < 3 ^ (e - 1) by positivity]⟩
      have hO_out : ∑ y ∈ A ∪ B, wO f h y =
          (oRules.map fun r => if t = r.1 ∧ r.2.1 ≤ t / K * k then (r.2.2 : ℝ) / 1000 else 0).sum := by
        dsimp only [wO]; rw [sum_list_map_finset_sum_top]; congr 1
        refine List.map_congr_left fun r hr => ?_
        obtain ⟨_, hb34, _, hleg⟩ := oRules_legal r hr
        have hiff : (33 ≤ e ∧ t = r.1 ∧ 3 ^ (e - 1) * r.2.1 ≤ f h) ↔ (t = r.1 ∧ r.2.1 ≤ t / K * k) := by
          have hf_eq : f h = 3 ^ (e - 1) * (t / K * k) := by rw [← hkq, hd_eq]; ring
          rw [hf_eq]; constructor
          · rintro ⟨_, ht1, hle⟩; exact ⟨ht1, by nlinarith [show 0 < 3 ^ (e - 1) by positivity]⟩
          · rintro ⟨ht1, hle⟩; exact ⟨hh33, ht1, Nat.mul_le_mul_left (3 ^ (e - 1)) hle⟩
        have h1 := sum_ite_eq_single (A ∪ B) (33 ≤ e ∧ t = r.1 ∧ 3 ^ (e - 1) * r.2.1 ≤ f h) ((r.2.2 : ℝ) / 1000)
          (y0 := 3 ^ (e - 1) * r.2.1) fun ⟨_, ht1, hle⟩ => by
            have hy_adm : Adm h (3 ^ (e - 1) * r.2.1) := by
              have hh_eq : h = 3 ^ e * r.1 := by
                have : cof3 h = r.1 := ht1
                calc h = 3 ^ h.factorization 3 * cof3 h := hmul_h.symm
                  _ = 3 ^ e * r.1 := by rw [this]
              rw [hh_eq]; exact adm_of_legalCof hh33 hleg
            exact Finset.mem_union.mpr (hmem h hA _ hy_adm hle fun q hqp hq3 => by
              left; rw [Nat.factorization_mul (by positivity) hleg.2.1.ne', Finsupp.add_apply,
                prime3.factorization_pow, Finsupp.single_eq_of_ne hq3, zero_add]
              exact factor_lt32_of_le34 hleg.2.1 hb34 hqp)
        have hpred_eq : ∀ y, (33 ≤ e ∧ t = r.1 ∧ y = 3 ^ (e - 1) * r.2.1 ∧ y ≤ f h) ↔
            ((33 ≤ e ∧ t = r.1 ∧ 3 ^ (e - 1) * r.2.1 ≤ f h) ∧ y = 3 ^ (e - 1) * r.2.1) := fun y => by
          constructor; · rintro ⟨a, b, rfl, c⟩; exact ⟨⟨a, b, c⟩, rfl⟩
          · rintro ⟨⟨a, b, c⟩, rfl⟩; exact ⟨a, b, rfl, c⟩
        rw [show ∑ y ∈ A ∪ B, (if 33 ≤ e ∧ t = r.1 ∧ y = 3 ^ (e - 1) * r.2.1 ∧ y ≤ f h then (r.2.2 : ℝ) / 1000 else 0) =
            ∑ y ∈ A ∪ B, (if (33 ≤ e ∧ t = r.1 ∧ 3 ^ (e - 1) * r.2.1 ≤ f h) ∧ y = 3 ^ (e - 1) * r.2.1 then (r.2.2 : ℝ) / 1000 else 0)
          from Finset.sum_congr rfl fun y _ => by simp only [hpred_eq y]]
        rw [h1]; by_cases hC : t = r.1 ∧ r.2.1 ≤ t / K * k
        · rw [if_pos (hiff.mpr hC), if_pos hC]
        · rw [if_neg (mt hiff.mp hC), if_neg hC]
      have hO_in : ∑ g ∈ A, wO f g h ≤
          (oRules.map fun r => if t = r.2.1 then (r.2.2 : ℝ) / 1000 else 0).sum :=
        wO_in_le A f hh33
      have hA_out := wA_out_eq A B f hA hh33 hDp hkq hd_eq hmul_h (hmem h hA)
      have hA_in := wA_in_le A f hA hh33 hDp hkq hd_eq hmono
      have hR2_out := wR2_out_eq A B f hh33 hDp hkq hLsub (hmem h hA)
      have hR2_in := wR2_in_le A f hA hDp hkq hmono
      rw [hlog_eq, sum_wNet_out (A ∪ B) f h, sum_wNet_in A f h]
      rw [hbasic_out]
      rw [hW_out]
      rw [hV_out]
      rw [hO_out]
      rw [hA_out]
      rw [hR2_out]
      rw [hZf]
      have hZ_h : Z h = (if t = 2 then (260 : ℝ) / 1000 else 0) := zPot_eq_ite t
      have hZ_f : zPot ((t / K) * b0) = if (t / K) * b0 = 2 then (260 : ℝ) / 1000 else 0 := zPot_eq_ite _
      rw [hZ_h, hZ_f]
      have hP3p : 3 = 3 := rfl
      rw [show SbasicLin (rad (cofp 3 h)) (Lset 3 h) (f h / D h) = SbasicLin K L k by dsimp only [K, L, k, cof3]]
      have hbasic_v_in : (∑ g ∈ A, wBasicLin f g h) - (∑ g ∈ A, wV f g h) ≤
          IbasicLin K L k - (if t = 7 ∧ t / K * k ≤ 18 then (150 : ℝ) / 1000 else 0) := by
        have hsub := sum_wBasic_sub_wV_le A f hhpos hh33 (k := k) (fun g hg hga hyg hlt => by
          have hfl := hmono g hg h hA hga hyg hlt
          calc k * D h = D h * k := mul_comm _ _
            _ = f h := hkq
            _ ≤ g := hfl)
        by_cases ht7 : t = 7
        · have hKt7 : K = 7 := by dsimp [K]; rw [ht7]; exact rad_eq_of_sqfree (by norm_num) (by decide : Nat.Prime 7).squarefree
          have hdk : t / K * k = k := by rw [ht7, hKt7]; norm_num
          change (∑ g ∈ A, wBasicLin f g h) - (∑ g ∈ A, wV f g h) ≤
            IbasicLin K L k - (if t = 7 ∧ k ≤ 18 then (150 : ℝ) / 1000 else 0) at hsub
          rw [hdk, ht7]; simpa [ht7] using hsub
        · have hVi0 : (if t = 7 ∧ t / K * k ≤ 18 then (150 : ℝ) / 1000 else 0) = 0 := if_neg (by tauto)
          rw [hVi0, sub_zero]
          have hvn : 0 ≤ ∑ g ∈ A, wV f g h := Finset.sum_nonneg fun g _ => by dsimp only [wV]; split_ifs <;> norm_num
          linarith [hbasic_in]
      change Real.log ((k : ℝ) / (3 * K : ℕ)) + 1 / 10000 ≤
        (SbasicLin K L k -
          (if t = 2 ∧ 7 < t / K * k then (150 : ℝ) / 1000 else 0) +
          (wRules.map fun r => if t = r.1 ∧ r.2.1 < t / K * k then (r.2.2 : ℝ) / 1000 else 0).sum +
          (oRules.map fun r => if t = r.1 ∧ r.2.1 ≤ t / K * k then (r.2.2 : ℝ) / 1000 else 0).sum +
          (if L = ∅ then (aRules.map fun r => if K = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0).sum else 0)) +
        (r2Rules.map fun r => if K = r.1 ∧ (∏ q ∈ L, q) = r.2.1 ∧ (r.1 ≠ 2 ∨ 8 ≤ t) ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0).sum -
        ((∑ g ∈ A, wBasicLin f g h) - (∑ g ∈ A, wV f g h) + (∑ g ∈ A, wW f g h) +
          (∑ g ∈ A, wO f g h) + (∑ g ∈ A, wA f g h) + (∑ g ∈ A, wR2 f g h)) +
        (if t = 2 then (260 : ℝ) / 1000 else 0) -
        (if t / K * b0 = 2 then (260 : ℝ) / 1000 else 0)
      have hsum_in_le : (∑ g ∈ A, wBasicLin f g h) - (∑ g ∈ A, wV f g h) + (∑ g ∈ A, wW f g h) +
          (∑ g ∈ A, wO f g h) + (∑ g ∈ A, wA f g h) + (∑ g ∈ A, wR2 f g h) ≤
          IbasicLin K L k -
          (if t = 7 ∧ t / K * k ≤ 18 then (150 : ℝ) / 1000 else 0) +
          (wRules.map fun r => if t = r.2.1 ∧ t / K * k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0).sum +
          (oRules.map fun r => if t = r.2.1 then (r.2.2 : ℝ) / 1000 else 0).sum +
          (if L = ∅ then (aRules.map fun r => if K = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0).sum else 0) +
          (r2Rules.map fun r => if K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1 then (r.2.2.2 : ℝ) / 1000 else 0).sum := by
        linarith [hbasic_v_in, hW_in, hO_in, hA_in, hR2_in]
      by_cases ht34 : t ≤ 34
      · have hs := hsmall t K L k hKpos hKsqf h3K hLsub hvalidK
          (Or.inl ⟨htpos, ht34, h3t, rfl, hLiff⟩)
        dsimp only at hs; simp only [show t > 0 from htpos, if_true] at hs
        by_cases hLe : L = ∅
        · have hKt : t = K := cof3_eq_rad_of_Lset_empty hhpos hLe
          rw [if_pos hLe] at hs hsum_in_le ⊢
          simp only [list_map_sub_sum_top] at hs
          rw [show (aRules.map fun r => if t = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0).sum =
                (aRules.map fun r => if K = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0).sum by rw [hKt]] at hs
          rw [show (aRules.map fun r => if t = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0).sum =
                (aRules.map fun r => if K = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0).sum by rw [hKt]] at hs
          linarith
        · rw [if_neg hLe] at hs hsum_in_le ⊢
          simp only [list_map_sub_sum_top] at hs
          linarith
      ·
        have hgt := H2_gt34_step t K L k hKpos hKsqf h3K hLsub hvalidK (by omega)
          (fun hLe => cof3_eq_rad_of_Lset_empty hhpos hLe) hsmall hlarge hlarge_smallk
        dsimp only at hgt
        linarith [hgt, hsum_in_le]
    ·
      intro y _hy
      have hsplit : ∑ g ∈ A, wNet f g y =
          (∑ g ∈ A, wBasicLin f g y) - (∑ g ∈ A, wV f g y) +
          (∑ g ∈ A, wW f g y) + (∑ g ∈ A, wO f g y) +
          (∑ g ∈ A, wA f g y) + (∑ g ∈ A, wR2 f g y) := by simp only [wNet, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hsplit]
      have hB0 : ∑ g ∈ A, wBasicLin f g y ≤ 100 := by
        by_cases hy3 : 1 ≤ y.factorization 3
        · have hypos : 0 < y := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hy3)
          have hKpos := rad_pos (cof3 y)
          have hKsqf := rad_squarefree (cof3 y)
          have h3K : ¬ 3 ∣ rad (cof3 y) := fun hd => (cof3_spec hypos).2.1 (hd.trans (rad_dvd _))
          have hLsub : Lset 3 y ⊆ (rad (cof3 y)).primeFactors := fun q hq => (Finset.mem_filter.mp hq).1
          exact (sum_wBasicLin_in_unrestricted_le A f hypos hy3).trans (hB_basic _ _ hKpos hKsqf h3K hLsub)
        · have : ∀ g ∈ A, wBasicLin f g y = 0 := fun g hg => by
            have hq0 : wChQ2 f g y = 0 := by
              dsimp only [wChQ2]; exact Finset.sum_eq_zero fun q hq => by
                have hqpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
                have hle0 : q ≤ 0 := (Finset.mem_filter.mp hq).2
                exact absurd hle0 (by have := hqpr.two_le; omega)
            dsimp only [wBasicLin]; rw [hq0, add_zero]; dsimp only [wCh1]; split_ifs with h1
            · obtain ⟨h33, hDy, _⟩ := h1
              have hgpos : 0 < g := Nat.pos_of_ne_zero (by intro hz; simp [hz] at h33)
              have h3D : 3 ∣ D g := by
                rw [show 3 = 3 from rfl] at h33
                rw [D_eq_three_pow_mul hgpos (by omega)]
                exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
              have h3y : 3 ∣ y := h3D.trans hDy
              by_cases hy0 : y = 0
              · subst hy0; simp
              · exfalso; have := prime3.factorization_pos_of_dvd hy0 h3y; omega
            · rfl
            · rfl
          rw [Finset.sum_eq_zero this]; norm_num
      have hW1 : ∑ g ∈ A, wW f g y ≤ 27 := by
        dsimp only [wW]; rw [sum_list_map_finset_sum_top]
        calc (wRules.map _).sum
            ≤ (wRules.map fun _ => (1 : ℝ)).sum := List.sum_le_sum fun r hr => by
              obtain ⟨_, _, _, hleg, _⟩ := wRules_legal r hr
              have hw1 : (r.2.2 : ℝ) / 1000 ≤ 1 := by
                have : r.2.2 ≤ 1000 := wRules_w_le_1000 r hr
                exact div_le_one_of_le₀ (by exact_mod_cast this) (by norm_num)
              exact (sum_single_le_of_unique A _ ((r.2.2 : ℝ) / 1000) (by positivity)
                (g0 := 3 ^ (y.factorization 3 + 1) * r.1) (fun g _ ⟨hg33, hca, hy_eq, _⟩ => by
                  have hgpos : 0 < g := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hg33)
                  have hfe : g.factorization 3 - 1 = y.factorization 3 := by
                    have := (cof3_of_mul (e := g.factorization 3 - 1) hleg.2.1 hleg.2.2.2.1).1
                    rw [← hy_eq] at this; exact this.symm
                  calc g = 3 ^ g.factorization 3 * cof3 g := (cof3_spec hgpos).2.2.symm
                    _ = 3 ^ (y.factorization 3 + 1) * r.1 := by rw [hca, show g.factorization 3 = y.factorization 3 + 1 by omega])
                True (fun _ => trivial)).trans (by simpa using hw1)
          _ = 27 := by norm_num [wRules]
      have hV1 : 0 ≤ ∑ g ∈ A, wV f g y := Finset.sum_nonneg fun g _ => by dsimp only [wV]; split_ifs <;> norm_num
      have hV1_unused : ∑ g ∈ A, wV f g y ≤ 1 := by
        dsimp only [wV]
        refine (sum_single_le_of_unique A _ ((150 : ℝ) / 1000) (by norm_num)
          (g0 := 3 ^ (y.factorization 3 + 1) * 2) (fun g _ ⟨hg33, hc2, hy_eq, _⟩ => by
            have hgpos : 0 < g := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hg33)
            have hfe : g.factorization 3 - 1 = y.factorization 3 := by
              have := (cof3_of_mul (e := g.factorization 3 - 1) (t := 7) (by norm_num) (by norm_num)).1
              rw [← hy_eq] at this; exact this.symm
            calc g = 3 ^ g.factorization 3 * cof3 g := (cof3_spec hgpos).2.2.symm
              _ = 3 ^ (y.factorization 3 + 1) * 2 := by rw [hc2, show g.factorization 3 = y.factorization 3 + 1 by omega])
          True (fun _ => trivial)).trans (by norm_num)
      have hO1 : ∑ g ∈ A, wO f g y ≤ 2 := by
        dsimp only [wO]; rw [sum_list_map_finset_sum_top]
        calc (oRules.map _).sum
            ≤ (oRules.map fun _ => (1 : ℝ)).sum := List.sum_le_sum fun r hr => by
              obtain ⟨_, _, _, hleg⟩ := oRules_legal r hr
              have hw1 : (r.2.2 : ℝ) / 1000 ≤ 1 := by
                have : r.2.2 ≤ 1000 := oRules_w_le_1000 r hr
                exact div_le_one_of_le₀ (by exact_mod_cast this) (by norm_num)
              exact (sum_single_le_of_unique A _ ((r.2.2 : ℝ) / 1000) (by positivity)
                (g0 := 3 ^ (y.factorization 3 + 1) * r.1) (fun g _ ⟨hg33, hca, hy_eq, _⟩ => by
                  have hgpos : 0 < g := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hg33)
                  have hfe : g.factorization 3 - 1 = y.factorization 3 := by
                    have := (cof3_of_mul (e := g.factorization 3 - 1) hleg.2.1 hleg.2.2.2.1).1
                    rw [← hy_eq] at this; exact this.symm
                  calc g = 3 ^ g.factorization 3 * cof3 g := (cof3_spec hgpos).2.2.symm
                    _ = 3 ^ (y.factorization 3 + 1) * r.1 := by rw [hca, show g.factorization 3 = y.factorization 3 + 1 by omega])
                True (fun _ => trivial)).trans (by simpa using hw1)
          _ = 2 := by norm_num [oRules]
      have hA1 : ∑ g ∈ A, wA f g y ≤ 10 := by
        dsimp only [wA]; rw [sum_list_map_finset_sum_top]
        calc (aRules.map _).sum
            ≤ (aRules.map fun _ => (1 : ℝ)).sum := List.sum_le_sum fun r hr => by
              obtain ⟨ha, hb, _, h3b, hsa, _, _, _⟩ := aRules_spec r hr
              have hw1 : (r.2.2 : ℝ) / 1000 ≤ 1 := by
                have : r.2.2 ≤ 1000 := aRules_w_le_1000 r hr
                exact div_le_one_of_le₀ (by exact_mod_cast this) (by norm_num)
              exact (sum_single_le_of_unique A _ ((r.2.2 : ℝ) / 1000) (by positivity)
                (g0 := 3 ^ (y.factorization 3 + 1) * r.1) (fun g _ ⟨hg33, hLg, hrg, hy_eq, _⟩ => by
                  have hgpos : 0 < g := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hg33)
                  have hcg : cof3 g = r.1 := by rw [cof3_eq_rad_of_Lset_empty hgpos hLg, hrg]
                  have hDg : D g = 3 ^ (g.factorization 3 - 1) := by
                    rw [D_eq_three_pow_mul hgpos (by omega), hcg, show D r.1 = 1 by dsimp only [D]; rw [rad_eq_of_sqfree ha hsa, Nat.div_self ha], mul_one]
                  have hy' : y = 3 ^ (g.factorization 3 - 1) * r.2.1 := by rwa [hDg] at hy_eq
                  have hfe : g.factorization 3 - 1 = y.factorization 3 := by
                    have := (cof3_of_mul (e := g.factorization 3 - 1) hb h3b).1; rw [← hy'] at this; exact this.symm
                  calc g = 3 ^ g.factorization 3 * cof3 g := (cof3_spec hgpos).2.2.symm
                    _ = 3 ^ (y.factorization 3 + 1) * r.1 := by rw [hcg, show g.factorization 3 = y.factorization 3 + 1 by omega])
                True (fun _ => trivial)).trans (by simpa using hw1)
          _ = 10 := by norm_num [aRules]
      have hR1 : ∑ g ∈ A, wR2 f g y ≤ 8 := by
        dsimp only [wR2]; rw [sum_list_map_finset_sum_top]
        calc (r2Rules.map _).sum
            ≤ (r2Rules.map fun _ => (1 : ℝ)).sum := List.sum_le_sum fun r hr => by
              obtain ⟨ha, hla, hb, h3a, h3b, hsa, hsl, hsb, hla_a, hclb, hcop, _⟩ := r2Rules_spec r hr
              have hw1 : (r.2.2.2 : ℝ) / 1000 ≤ 1 := by
                have : r.2.2.2 ≤ 1000 := r2Rules_w_le_1000 r hr
                exact div_le_one_of_le₀ (by exact_mod_cast this) (by norm_num)
              by_cases hex : ∃ g ∈ A, 33 ≤ g.factorization 3 ∧ Lset 3 g = r.2.1.primeFactors ∧
                  rad (cof3 g) = r.1 ∧ (r.1 ≠ 2 ∨ 8 ≤ cof3 g) ∧ y = D g * r.2.2.1 ∧ y < f g
              · obtain ⟨g0, _, h30, hL0, hr0, _, hy0, _⟩ := hex
                have info := r2_adm_and_info h30 ha hla hb h3a h3b hsa hsl hsb hla_a hclb hcop hL0 hr0
                exact (sum_single_le_of_unique A _ ((r.2.2.2 : ℝ) / 1000) (by positivity) (g0 := g0)
                  (fun g _ ⟨hg33, hLg, hrg, _, hyg, _⟩ => info.2.2.2.2.2.2.2.2.2.2.2.2 g hg33 hLg hrg (hy0.symm.trans hyg))
                  True (fun _ => trivial)).trans (by simpa using hw1)
              · push Not at hex
                rw [Finset.sum_eq_zero fun g hg => if_neg fun ⟨a1, a2, a3, a4, a5, a6⟩ => not_le_of_gt a6 (hex g hg a1 a2 a3 a4 a5)]
                norm_num
          _ = 8 := by norm_num [r2Rules]
      linarith
  have adm_iff (h m : ℕ) :
      OMA.S_oeis_a379441_c2.Adm h m ↔ Adm h m := Iff.rfl
  have H2_of_components
      (hsmall : ∀ (t K : ℕ) (L : Finset ℕ) (k : ℕ),
        0 < K → Squarefree K → ¬ 3 ∣ K → L ⊆ K.primeFactors → validK K k →
        ((0 < t ∧ t ≤ 34 ∧ ¬ 3 ∣ t ∧ rad t = K ∧ (∀ q, q ∈ L ↔ q ∈ K.primeFactors ∧ q ^ 2 ∣ t)) ∨
         (t = 0 ∧ K ≤ 34 ∧ L.Nonempty) ∨
         (t = 0 ∧ K ∈ specialKs) ∨
         (t = 0 ∧ L = ∅ ∧ 35 ≤ K ∧ K ≤ 500 ∧ K ∉ specialKs)) →
        let d := if t > 0 then t / K else 1
        let b0 := if 3 ∣ k then k / 9 else k
        let adj : ℝ :=
          if t > 0 then
            (if t = 2 then (260 : ℝ) / 1000 else 0)
            - (if d * b0 = 2 then (260 : ℝ) / 1000 else 0)
            - (if t = 2 ∧ 7 < d * k then (150 : ℝ) / 1000 else 0)
            + (if t = 7 ∧ d * k ≤ 18 then (150 : ℝ) / 1000 else 0)
            + (oRules.map fun r => (if t = r.1 ∧ r.2.1 ≤ d * k then (r.2.2 : ℝ) / 1000 else 0)
                - (if t = r.2.1 then (r.2.2 : ℝ) / 1000 else 0)).sum
            + (wRules.map fun r => (if t = r.1 ∧ r.2.1 < d * k then (r.2.2 : ℝ) / 1000 else 0)
                - (if t = r.2.1 ∧ d * k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0)).sum
            + (r2Rules.map fun r =>
                (if K = r.1 ∧ (∏ q ∈ L, q) = r.2.1 ∧ (r.1 ≠ 2 ∨ 8 ≤ t) ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0)
                - (if K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1 then (r.2.2.2 : ℝ) / 1000 else 0)).sum
            + (if L = ∅ then (aRules.map fun r =>
                (if t = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0)
                - (if t = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0)).sum else 0)
          else
            - (if b0 = 1 ∨ b0 = 2 then (260 : ℝ) / 1000 else 0)
            + (r2Rules.map fun r =>
                (if K = r.1 ∧ (∏ q ∈ L, q) = r.2.1 ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0)
                - (if K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1 then (r.2.2.2 : ℝ) / 1000 else 0)).sum
            + (if L = ∅ then (aRules.map fun r =>
                (if K = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0)
                - (if K = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0)).sum else 0)
        (1 : ℝ) / 10000 ≤ SbasicLin K L k - IbasicLin K L k - Real.log ((k : ℝ) / (3 * K : ℕ)) + adj)
      (hlarge : ∀ (K : ℕ) (L : Finset ℕ) (k : ℕ),
        500 < K → Squarefree K → ¬ 3 ∣ K → L ⊆ K.primeFactors → validK K k →
        (1 : ℝ) / 1000 ≤ SbasicLin K L k - IbasicLin K L k - Real.log ((k : ℝ) / (3 * K : ℕ)))
      (hlarge_smallk : ∀ (K : ℕ) (L : Finset ℕ) (k : ℕ),
        500 < K → Squarefree K → ¬ 3 ∣ K → L ⊆ K.primeFactors → validK K k → k ≤ 18 →
        (261 : ℝ) / 1000 ≤ SbasicLin K L k - IbasicLin K L k - Real.log ((k : ℝ) / (3 * K : ℕ)))
      (hB_basic : ∀ (K : ℕ) (L : Finset ℕ), 0 < K → Squarefree K → ¬ 3 ∣ K → L ⊆ K.primeFactors →
        IbasicLin K L 0 ≤ 100) :
      OMA.R_oeis_a379441_c2_R1.H2 := by
    intro A B f hA hAdm hClosed hInj hNo2 hRev hRoot
    exact H2_of_arith hsmall hlarge hlarge_smallk hB_basic A B f hA
      (fun h hh => (adm_iff h (f h)).mp (hAdm h hh))
      (fun h hh y hy => hClosed h hh y ((adm_iff h y).mpr hy))
      hInj hNo2
      (fun h hh y hy h1 h2 => hRev h hh y hy ((adm_iff h y).mpr h1) ((adm_iff y h).mpr h2))
      hRoot
  have hcast_list : ∀ {α : Type} (l : List α) (f : α → ℤ),
      ((l.map f).sum : ℝ) / 1000 = (l.map fun r => (f r : ℝ) / 1000).sum := by
    intro α l f; induction l with
    | nil => simp
    | cons x t ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih]
  have hite_div : ∀ (p : Prop) [Decidable p] (v : ℤ),
      ((if p then v else 0 : ℤ) : ℝ) / 1000 = if p then (v : ℝ) / 1000 else 0 := by
    intro p _ v; by_cases hp : p <;> simp [hp]
  have hite_sub : ∀ (p q : Prop) [Decidable p] [Decidable q] (v : ℕ),
      (((if p then (v : ℤ) else 0) - (if q then (v : ℤ) else 0) : ℤ) : ℝ) / 1000 =
        (if p then (v : ℝ) / 1000 else 0) - (if q then (v : ℝ) / 1000 else 0) := by
    intro p q _ _ v; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] <;> ring
  have hb_eq : ∀ z : ℝ,
      (if z < 3 / 7 then 0 else if z ≤ 7 / 3 then (1 - 3 / 7 * z) / (40 / 49) else 1) =
        bOpt ((3 : ℝ) / 7) z := fun z => by
    dsimp only [bOpt]; norm_num
  have hS_eq_def : ∀ (K : ℕ) (L : Finset ℕ) (k : ℕ),
      (2194 / 1000 * Afunc K * ∑ j ∈ sfc (3 * K) k,
        (if (j : ℝ) / (3 * K : ℕ) < 3 / 7 then 0 else if (j : ℝ) / (3 * K : ℕ) ≤ 7 / 3 then (1 - 3 / 7 * ((j : ℝ) / (3 * K : ℕ))) / (40 / 49) else 1) / (j : ℝ)) =
      SbasicLin K L k := fun K L k => by
    dsimp only [SbasicLin]
    have hem : K.primeFactors.filter (fun q => q ∉ L ∧ q ≤ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro q hq ⟨_, hle⟩
      have := (Nat.prime_of_mem_primeFactors hq).two_le; omega
    rw [hem, Finset.sum_empty, add_zero]
    congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hb_eq]
  have hI_eq_def : ∀ (K : ℕ) (L : Finset ℕ) (k : ℕ),
      (∑ R ∈ K.divisors.filter (fun R => ∀ q ∈ L, q ∣ R),
        let u := K / R
        ∑ s ∈ (sfc (3 * K) (⌊(u : ℝ) / (9 / 7 * R)⌋₊ + 1)).filter (fun s => k ≤ 9 * R ^ 2 * s),
          2194 / 1000 * Afunc (R * s) *
            (if (u : ℝ) / (3 * R * s : ℕ) < 3 / 7 then 0 else if (u : ℝ) / (3 * R * s : ℕ) ≤ 7 / 3 then (1 - 3 / 7 * ((u : ℝ) / (3 * R * s : ℕ))) / (40 / 49) else 1) / (u : ℝ)) =
      IbasicLin K L k := fun K L k => by
    dsimp only [IbasicLin, Ich1]
    have hq0 : ∑ q ∈ L.filter (fun q => q ≤ 0), IchQ2Slice K L q k = 0 :=
      Finset.sum_eq_zero fun q _ => by dsimp only [IchQ2Slice]; simp
    rw [hq0, add_zero]
    refine Finset.sum_congr rfl fun R _ => ?_
    have hf : ((K / R : ℕ) : ℝ) / (9 / 7 * (R : ℝ)) = ((K / R : ℕ) : ℝ) / (3 * (R : ℝ) * (3 / 7)) := by
      congr 1; ring
    have hs_eq : (sfc (3 * K) (⌊((K / R : ℕ) : ℝ) / (9 / 7 * (R : ℝ))⌋₊ + 1)).filter (fun s => k ≤ 9 * R ^ 2 * s) =
        (sfc (3 * K) (⌊((K / R : ℕ) : ℝ) / (3 * (R : ℝ) * (3 / 7))⌋₊ + 1)).filter (fun s => k ≤ 3 ^ 2 * R ^ 2 * s) := by
      rw [hf]; norm_num
    rw [hs_eq]
    exact Finset.sum_congr rfl fun s _ => by rw [hb_eq]
  have hB_all : ∀ (K : ℕ) (L : Finset ℕ), 0 < K → Squarefree K → ¬ 3 ∣ K → L ⊆ K.primeFactors →
      IbasicLin K L 0 ≤ 100 := fun K L hK hsf h3 hLsub => by
    have hh := hh1 K L hK hsf h3 hLsub
    dsimp only at hh
    rw [← hI_eq_def K L 0]; exact hh
  have h_s0 : ∀ K L k, 0 < K → Squarefree K → ¬ 3 ∣ K → L ⊆ K.primeFactors → validK K k →
      (K ≤ 34 ∧ L.Nonempty ∨ K ∈ specialKs ∨ L = ∅ ∧ 35 ≤ K ∧ K ≤ 500 ∧ K ∉ specialKs) →
      (1 : ℝ) / 10000 ≤ SbasicLin K L k - IbasicLin K L k - Real.log ((k : ℝ) / (3 * K : ℕ)) +
        (-(if (if 3 ∣ k then k / 9 else k) = 1 ∨ (if 3 ∣ k then k / 9 else k) = 2 then (260 : ℝ) / 1000 else 0)
        + (r2Rules.map fun r =>
            (if K = r.1 ∧ (∏ q ∈ L, q) = r.2.1 ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0)
            - (if K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1 then (r.2.2.2 : ℝ) / 1000 else 0)).sum
        + (if L = ∅ then (aRules.map fun r =>
            (if K = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0)
            - (if K = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0)).sum else 0)) := by
    intro K L k hK hsf h3 hLsub hval hdisj
    have hh := hh2 K L k hK hsf h3 hLsub hval hdisj
    dsimp only at hh
    rw [hS_eq_def K L k, hI_eq_def K L k] at hh
    have hb0_iff : ((if 3 ∣ k then k / 9 else k) ∈ ([1, 2] : List ℕ)) ↔ ((if 3 ∣ k then k / 9 else k) = 1 ∨ (if 3 ∣ k then k / 9 else k) = 2) := by simp
    have hadj : ((-(if (if 3 ∣ k then k / 9 else k) ∈ ([1, 2] : List ℕ) then (260 : ℤ) else 0)
        + (r2Rules.map fun r => (if K = r.1 ∧ (∏ q ∈ L, q) = r.2.1 ∧ r.2.2.1 < k then (r.2.2.2 : ℤ) else 0)
            - (if K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1 then (r.2.2.2 : ℤ) else 0)).sum
        + (if L = ∅ then (aRules.map fun r => (if K = r.1 ∧ r.2.1 < k then (r.2.2 : ℤ) else 0)
            - (if K = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℤ) else 0)).sum else 0) : ℤ) : ℝ) / 1000 =
        -(if (if 3 ∣ k then k / 9 else k) = 1 ∨ (if 3 ∣ k then k / 9 else k) = 2 then (260 : ℝ) / 1000 else 0)
        + (r2Rules.map fun r =>
            (if K = r.1 ∧ (∏ q ∈ L, q) = r.2.1 ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0)
            - (if K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1 then (r.2.2.2 : ℝ) / 1000 else 0)).sum
        + (if L = ∅ then (aRules.map fun r =>
            (if K = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0)
            - (if K = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0)).sum else 0) := by
      simp only [Int.cast_add, Int.cast_neg, add_div, neg_div, hite_div, hb0_iff, hcast_list, hite_sub]
      by_cases hL : L = ∅ <;> simp [hL]
    simp only [r2Rules, aRules, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_ofNat] at hadj
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hh
    dsimp only [r2Rules, aRules]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_ofNat]
    rwa [hadj] at hh
  have hsmall_all : ∀ (t K : ℕ) (L : Finset ℕ) (k : ℕ),
      0 < K → Squarefree K → ¬ 3 ∣ K → L ⊆ K.primeFactors → validK K k →
      ((0 < t ∧ t ≤ 34 ∧ ¬ 3 ∣ t ∧ rad t = K ∧ (∀ q, q ∈ L ↔ q ∈ K.primeFactors ∧ q ^ 2 ∣ t)) ∨
       (t = 0 ∧ K ≤ 34 ∧ L.Nonempty) ∨
       (t = 0 ∧ K ∈ specialKs) ∨
       (t = 0 ∧ L = ∅ ∧ 35 ≤ K ∧ K ≤ 500 ∧ K ∉ specialKs)) →
      let d := if t > 0 then t / K else 1
      let b0 := if 3 ∣ k then k / 9 else k
      let adj : ℝ :=
        if t > 0 then
          (if t = 2 then (260 : ℝ) / 1000 else 0)
          - (if d * b0 = 2 then (260 : ℝ) / 1000 else 0)
          - (if t = 2 ∧ 7 < d * k then (150 : ℝ) / 1000 else 0)
          + (if t = 7 ∧ d * k ≤ 18 then (150 : ℝ) / 1000 else 0)
          + (oRules.map fun r => (if t = r.1 ∧ r.2.1 ≤ d * k then (r.2.2 : ℝ) / 1000 else 0)
              - (if t = r.2.1 then (r.2.2 : ℝ) / 1000 else 0)).sum
          + (wRules.map fun r => (if t = r.1 ∧ r.2.1 < d * k then (r.2.2 : ℝ) / 1000 else 0)
              - (if t = r.2.1 ∧ d * k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0)).sum
          + (r2Rules.map fun r =>
              (if K = r.1 ∧ (∏ q ∈ L, q) = r.2.1 ∧ (r.1 ≠ 2 ∨ 8 ≤ t) ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0)
              - (if K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1 then (r.2.2.2 : ℝ) / 1000 else 0)).sum
          + (if L = ∅ then (aRules.map fun r =>
              (if t = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0)
              - (if t = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0)).sum else 0)
        else
          - (if b0 = 1 ∨ b0 = 2 then (260 : ℝ) / 1000 else 0)
          + (r2Rules.map fun r =>
              (if K = r.1 ∧ (∏ q ∈ L, q) = r.2.1 ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0)
              - (if K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1 then (r.2.2.2 : ℝ) / 1000 else 0)).sum
          + (if L = ∅ then (aRules.map fun r =>
              (if K = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0)
              - (if K = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0)).sum else 0)
      (1 : ℝ) / 10000 ≤ SbasicLin K L k - IbasicLin K L k - Real.log ((k : ℝ) / (3 * K : ℕ)) + adj := by
    intro t K L k hK hsf h3 hLsub hval hcase
    rcases hcase with ⟨ht0, ht34, ht3, hrad, hLiff⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · have hKt : K ≤ t := by rw [← hrad]; exact Nat.le_of_dvd ht0 (rad_dvd t)
      have hh := hh3 t K L k hK hsf h3 hLsub hval ht0 ht34 ht3 hrad hLiff
      dsimp only at hh ⊢
      rw [hS_eq_def K L k, hI_eq_def K L k] at hh
      have hpos : t > 0 := ht0
      simp only [hpos, ↓reduceIte]
      have hr2_eq : (r2Rules.map fun r =>
          (if K = r.1 ∧ (∏ q ∈ L, q) = r.2.1 ∧ (r.1 ≠ 2 ∨ 8 ≤ t) ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0)
          - (if K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1 then (r.2.2.2 : ℝ) / 1000 else 0)).sum =
        (([(2,2,5,170),(2,2,11,100),(26,2,11,30)] : List (ℕ×ℕ×ℕ×ℕ)).map fun r =>
          (if K = r.1 ∧ (∏ q ∈ L, q) = r.2.1 ∧ (r.1 ≠ 2 ∨ 8 ≤ t) ∧ r.2.2.1 < k then (r.2.2.2 : ℝ) / 1000 else 0)
          - (if K = r.2.1 * r.2.2.1 ∧ (∏ q ∈ L, q) ∣ r.2.1 ∧ (r.1 ≠ 2 ∨ (∏ q ∈ L, q) = r.2.1) ∧ k ≤ 9 * r.2.1 * r.1 then (r.2.2.2 : ℝ) / 1000 else 0)).sum := by
        dsimp only [r2Rules]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          show ¬ K = 35 by omega, show ¬ K = 65 by omega, show ¬ K = 130 by omega,
          show ¬ K = 5 * 43 by omega, show ¬ K = 5 * 71 by omega, show ¬ K = 2 * 37 by omega,
          show ¬ K = 5 * 37 by omega, show ¬ K = 10 * 37 by omega, false_and, ↓reduceIte, sub_self, add_zero]
      have ha_eq : (aRules.map fun r =>
          (if t = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0)
          - (if t = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0)).sum =
        (([(13,37,65),(19,23,40),(19,29,35),(19,31,75),(22,47,30),(26,37,65)] : List (ℕ×ℕ×ℕ)).map fun r =>
          (if t = r.1 ∧ r.2.1 < k then (r.2.2 : ℝ) / 1000 else 0)
          - (if t = r.2.1 ∧ k ≤ 9 * r.1 then (r.2.2 : ℝ) / 1000 else 0)).sum := by
        dsimp only [aRules]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          show ¬ t = 35 by omega, show ¬ t = 65 by omega, show ¬ t = 70 by omega, show ¬ t = 130 by omega,
          show ¬ t = 41 by omega, show ¬ t = 67 by omega, show ¬ t = 73 by omega, show ¬ t = 131 by omega,
          false_and, ↓reduceIte, sub_self, add_zero]
      rw [hr2_eq, ha_eq]
      simp only [Int.cast_add, Int.cast_sub, add_div, sub_div, hite_div, hcast_list] at hh
      dsimp only [oRules, wRules] at ⊢
      simp only [Int.cast_ofNat] at hh
      by_cases hL : L = ∅
      · simp only [hL, ↓reduceIte] at hh ⊢; exact hh
      · simp only [hL, ↓reduceIte] at hh ⊢; exact hh
    · exact h_s0 K L k hK hsf h3 hLsub hval (Or.inl hc)
    · exact h_s0 K L k hK hsf h3 hLsub hval (Or.inr (Or.inl hc))
    · exact h_s0 K L k hK hsf h3 hLsub hval (Or.inr (Or.inr hc))
  have hlarge_all : ∀ (K : ℕ) (L : Finset ℕ) (k : ℕ), 500 < K → Squarefree K → ¬ 3 ∣ K → L ⊆ K.primeFactors → validK K k → (1 : ℝ) / 1000 ≤ SbasicLin K L k - IbasicLin K L k - Real.log ((k : ℝ) / (3 * K : ℕ)) := by
    intro K L k h1' h2' h3' h4' h5'
    have hh := (hh4 K L k h1' h2' h3' h4' h5').1
    dsimp only at hh; rwa [hS_eq_def K L k, hI_eq_def K L k] at hh
  have hlarge_sk : ∀ (K : ℕ) (L : Finset ℕ) (k : ℕ), 500 < K → Squarefree K → ¬ 3 ∣ K → L ⊆ K.primeFactors → validK K k → k ≤ 18 → (261 : ℝ) / 1000 ≤ SbasicLin K L k - IbasicLin K L k - Real.log ((k : ℝ) / (3 * K : ℕ)) := by
    intro K L k h1' h2' h3' h4' h5' h6'
    have hh := (hh4 K L k h1' h2' h3' h4' h5').2 h6'
    dsimp only at hh; rwa [hS_eq_def K L k, hI_eq_def K L k] at hh
  exact H2_of_components hsmall_all hlarge_all hlarge_sk hB_all

end OMA.R_oeis_a379441_c2_R1_H2_R2
