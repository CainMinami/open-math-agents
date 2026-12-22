import OMAReductions.R_OeisA76495_conjecture_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @para1lel
-- Source: https://oeis.org/A076495
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e390b71e64c966454e16ad910db6fc3f32153033/reductions/OeisA76495.conjecture.R2.H1.R1.H2.R1.lean (via LTS Wiki)
-- Source: https://wiki.lefttosolve.com/api/lemmas/97bf54340b5dbe925e8d (own Jacobi restrictions)
-- Source: https://wiki.lefttosolve.com/api/lemmas/d42d2db985372247d1b7 (own ordered Euler product bound)
-- Source: https://wiki.lefttosolve.com/api/lemmas/7cd848e980ab47a80db9 (factorial gcd screen)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/334111 (own divisor ratio)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/334041 (own geometric sum bound)

/-!
# Odd squares with σ(n) = 2n + 5

Every divisor d of σ(n) admits a square root of -10 modulo d.
Quadratic reciprocity relates its residues modulo eight and five.
When five divides n, exactly one local factor supplies a five.
Applying the residue test to the fifth cyclotomic factor divided
by five forces its base prime to be one modulo twenty.

Separately, three dividing n forces at least one local sum to be
two modulo three. These tests force large exponents. Multiplying
a lower bound on the square of the radical by the excess prime
powers gives a uniform bound of 10^15, with stronger bounds in
three of the four cases. The local congruence also lifts to the
whole power of each prime dividing n.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H1_R1_H2_R1_H1_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma NumberTheorySymbols

lemma character (n d : ℕ) (hs : IsSquare n) (he : σ 1 n = 2*n+5)
    (hd : d ∣ σ 1 n) (h5 : ¬5 ∣ d) :
    (d % 8 = 1 ∨ d % 8 = 3) ↔ (d % 5 = 1 ∨ d % 5 = 4) := by
  have hod : Odd d := (show Odd (σ 1 n) by rw [he,Nat.odd_iff]; omega).of_dvd_nat hd
  have hpos : J(-10 | d) ≠ -1 := by
    intro h
    obtain ⟨x,hx⟩ := hs
    rw [he,hx] at hd
    have hz : ((2*(x*x)+5 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ d).mpr hd
    push_cast at hz
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one h
    refine ⟨2*(x : ZMod d),?_⟩
    push_cast
    linear_combination -2*hz
  have hJ : J(5 | d) = J((d:ℤ) % 5 | 5) := by
    change J((5:ℕ) | d) = J((d:ℤ) % ((5:ℕ):ℤ) | 5)
    rw [← jacobiSym.mod_left]
    exact jacobiSym.quadratic_reciprocity_one_mod_four (a:=5) (by decide) hod
  have hd' : d % 2 = 1 := Nat.odd_iff.mp hod
  rw [show (-10:ℤ) = (-2)*(5:ℤ) by decide,jacobiSym.mul_left,hJ,
      jacobiSym.at_neg_two hod,ZMod.χ₈'_nat_eq_if_mod_eight,if_neg (by omega)] at hpos
  have hmod : (d:ℤ)%5=1 ∨ (d:ℤ)%5=2 ∨ (d:ℤ)%5=3 ∨ (d:ℤ)%5=4 := by omega
  rcases hmod with h|h|h|h <;> rw [h] at hpos <;> norm_num at hpos <;>
    omega

lemma geom_dvd_length (p l m : ℕ) (hl : l ∣ m) :
    (∑ i ∈ range l, p^i) ∣ ∑ i ∈ range m, p^i := by
  obtain ⟨a,rfl⟩ := hl
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, sum_range_add]
    apply dvd_add ih
    simp only [pow_add, ← mul_sum]
    exact dvd_mul_left _ _


lemma force_five (p e : ℕ) (he : Even e) (h : 5 ∣ ∑ i ∈ range (e+1), p^i) :
    p%5 = 1 ∧ 5 ∣ e+1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (1 < (5:ℕ)) := ⟨by decide⟩
  have hcast : (∑ i ∈ range (e+1), (p : ZMod 5)^i) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ 5).mpr h
  have hpow : (p : ZMod 5)^(e+1) = 1 := by
    have hg := geom_sum_mul_add ((p : ZMod 5)-1) (e+1)
    rw [sub_add_cancel,hcast,zero_mul,zero_add] at hg
    exact hg.symm
  have hp : (p : ZMod 5) ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega)] at hpow
    exact zero_ne_one hpow
  have h4 : orderOf (p : ZMod 5) ∣ 2^2 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hp)
  have ho : Odd (e+1) := by obtain ⟨k,hk⟩ := he; exact ⟨k,by omega⟩
  have hc := (Nat.coprime_two_right.mpr ho).pow_right 2
  have h1 : orderOf (p:ZMod 5) = 1 := Nat.eq_one_of_dvd_one
    (by rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow) h4)
  have hp1 := orderOf_eq_one_iff.mp h1
  rw [hp1] at hcast
  have hl : ((e+1 : ℕ) : ZMod 5) = 0 := by simpa using hcast
  have hv := congrArg ZMod.val hp1
  rw [ZMod.val_natCast,ZMod.val_one] at hv
  exact ⟨hv,(ZMod.natCast_eq_zero_iff _ 5).mp hl⟩

lemma five_block (n p : ℕ) (hs : IsSquare n) (he : σ 1 n = 2*n+5)
    (hp : p % 5 = 1) (ho : Odd p) (hd : (∑ i ∈ range 5, p^i) ∣ σ 1 n) :
    p % 20 = 1 := by
  obtain ⟨t,ht⟩ : ∃ t, p = 5*t+1 := ⟨p/5,by omega⟩
  let d := 125*t^4+125*t^3+50*t^2+10*t+1
  have hg : (∑ i ∈ range 5, p^i) = 5*d := by
    simp only [ht,sum_range_succ,sum_range_zero,d]
    ring
  have hd5 : d % 5 = 1 := by unfold d; omega
  have hd' : d ∣ σ 1 n := dvd_trans (by rw [hg]; exact dvd_mul_left _ _) hd
  have hχ := (character n d hs he hd' (by omega)).mpr (.inl hd5)
  obtain ⟨u,hu⟩ := ho
  by_contra h
  have hp8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
  have hs8 : (∑ i ∈ range 5, p^i) % 8 = 1 := by
    simp only [sum_range_succ,sum_range_zero]
    have hx := Nat.div_add_mod p 8
    have hv : p=8*(p/8)+3 ∨ p=8*(p/8)+7 := by omega
    rcases hv with hv|hv <;> rw [hv] <;> ring_nf <;> omega
  rw [hg] at hs8
  omega

lemma even_power (n p : ℕ) (hs : IsSquare n) (hn : 0 < n) : Even (n.factorization p) := by
  obtain ⟨v,rfl⟩ := hs
  have h0 : v ≠ 0 := by intro h; simp [h] at hn
  rw [Nat.factorization_mul h0 h0]
  exact ⟨_,rfl⟩

lemma local_divisor (n p : ℕ) (hn : 0 < n) (hp : p ∈ n.primeFactors) :
    σ 1 (p^n.factorization p) ∣ σ 1 n := by
  have he : σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p^n.factorization p) :=
    (isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hn.ne'
  rw [he]
  exact dvd_prod_of_mem _ hp

lemma sigma_sum (p e : ℕ) (hp : p.Prime) :
    σ 1 (p^e) = (p*p^e-1)/(p-1) ∧ σ 1 (p^e)*(p-1)+1 = p*p^e := by
  rw [sigma_apply_prime_pow hp]
  simp only [mul_one]
  have hg := geom_sum_mul_add (p-1) (e+1)
  rw [Nat.sub_add_cancel hp.one_lt.le,pow_succ'] at hg
  exact ⟨by rw [Nat.geomSum_eq hp.two_le,pow_succ'],hg⟩


lemma five_exp (n e : ℕ) (hs : IsSquare n) (he : σ 1 n = 2*n+5)
    (heven : Even e) (hd : σ 1 (5^e) ∣ σ 1 n) :
    e%8 = 0 ∨ e%8 = 6 := by
  have h := (sigma_sum 5 e (by decide)).2
  change σ 1 (5^e)*4+1=5*5^e at h
  have h5 : σ 1 (5^e)%5=1 := by omega
  have hχ := (character n _ hs he hd (by omega)).mpr (.inl h5)
  have hp : 5^e % 32 = (5%32)^(e%8) % 32 := by
    conv_lhs => rw [← Nat.div_add_mod e 8,pow_add,pow_mul,Nat.mul_mod,
      Nat.pow_mod (5^8)]
    simp
  obtain ⟨t,ht⟩ := heven
  by_contra hne
  have hcases : e%8=2 ∨ e%8=4 := by omega
  rcases hcases with h2|h4
  · rw [h2] at hp
    norm_num at hp
    omega
  rw [h4] at hp
  norm_num at hp
  omega

lemma seven_exp (n e : ℕ) (hs : IsSquare n) (he : σ 1 n = 2*n+5)
    (heven : Even e) (hd : σ 1 (7^e) ∣ σ 1 n) :
    4 ∣ e := by
  have h := (sigma_sum 7 e (by decide)).2
  change σ 1 (7^e)*6+1=7*7^e at h
  obtain ⟨t,ht⟩ := heven
  by_contra h4
  have hp : 7^e % 240 = 49 := by
    have hc : e=4*(e/4)+2 := by omega
    rw [hc,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (7^4)]
    simp
  have hx := character n _ hs he hd (by omega)
  omega

lemma source_five (n : ℕ) (hn : Odd n) (hs : IsSquare n) (he : σ 1 n = 2*n+5)
    (h5 : 5 ∣ n) :
    ∃! p : ℕ, p ∈ n.primeFactors ∧ p % 20 = 1 ∧ n.factorization p % 10 = 4 := by
  have hpr : Nat.Prime 5 := by decide
  let F := fun p => σ 1 (p^n.factorization p)
  have hf : σ 1 n = ∏ p ∈ n.primeFactors, F p :=
    (isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hn.pos.ne'
  have h25 : ¬25 ∣ σ 1 n := by
    obtain ⟨x,hx⟩ := hs
    obtain ⟨a,ha⟩ := hpr.dvd_of_dvd_pow (n:=2) (show 5 ∣ x^2 by rw [sq,← hx]; exact h5)
    have h : 25 ∣ n := by rw [hx,ha]; exact mul_dvd_mul (dvd_mul_right 5 a) (dvd_mul_right 5 a)
    omega
  have hσ : 5 ∣ ∏ p ∈ n.primeFactors, F p := by rw [← hf]; omega
  obtain ⟨p,hp,hpe⟩ := (hpr.prime.dvd_finsetProd_iff _).mp hσ
  have hp' := Nat.mem_primeFactors.mp hp
  have hx := even_power n p hs hn.pos
  have hgeom : F p = ∑ i ∈ range (n.factorization p+1),p^i := sigma_one_apply_prime_pow hp'.1
  rw [hgeom] at hpe
  obtain ⟨hp5,h5e⟩ := force_five p _ hx hpe
  have hg5 : (∑ i ∈ range 5,p^i) ∣ σ 1 n :=
    dvd_trans (geom_dvd_length p 5 _ h5e) (by rw [← hgeom]; exact local_divisor n p hn.pos hp)
  have hp20 := five_block n p hs he hp5 (hn.of_dvd_nat hp'.2.1) hg5
  have he4 : n.factorization p % 10 = 4 := by obtain ⟨i,hi⟩ := hx; omega
  refine ⟨p,⟨hp,hp20,he4⟩,?_⟩
  rintro q ⟨hq,hq20,hq4⟩
  by_contra hqp
  have hqgeom : F q = ∑ i ∈ range (n.factorization q+1),q^i :=
    sigma_one_apply_prime_pow (Nat.mem_primeFactors.mp hq).1
  have hd5 : 5 ∣ F q := by
    have hq5 : q%5=1 := by omega
    rw [hqgeom,Nat.dvd_iff_mod_eq_zero,sum_nat_mod]
    have hqpow (i : ℕ) : q^i%5=1 := by rw [Nat.pow_mod,hq5,one_pow]; decide
    simp only [hqpow,sum_const,card_range,smul_eq_mul,mul_one]
    omega
  apply h25
  rw [hf,← mul_prod_erase _ _ hp]
  change 5*5 ∣ F p * ∏ x ∈ n.primeFactors.erase p, F x
  apply mul_dvd_mul (show 5 ∣ F p by rw [hgeom]; exact hpe)
  exact hd5.trans (dvd_prod_of_mem _ (mem_erase.mpr ⟨hqp,hq⟩))

lemma sigma_trim (p e a : ℕ) (hp : p.Prime) (ha : a ≤ e) :
    p^e = p^a*p^(e-a) ∧ σ 1 (p^a)*p^(e-a) ≤ σ 1 (p^e) := by
  have ht : p^e = p^a*p^(e-a) := by rw [← pow_add,Nat.add_sub_of_le ha]
  refine ⟨ht,?_⟩
  have he := (sigma_sum p e hp).2
  have he' := congrArg (fun x => x*p^(e-a)) (sigma_sum p a hp).2
  nth_rw 2 [ht] at he
  have h1 := Nat.one_le_pow (e-a) p hp.pos
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p-1 by have := hp.one_lt; omega)
  linarith only [he,he',h1]

lemma list_divisor_bound {bound : ℕ} (S : Finset ℕ) (e : ℕ → ℕ) (L : List ℕ) (low : ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ low ≤ p)
    (hcard : S.card ≤ L.length)
    (hlt : ∀ q ∈ L, 2 ≤ q ∧ q < bound)
    (hord : L.Pairwise (· < ·))
    (hcover : ∀ q : Fin bound, q.val ∈ S → low ≤ q.val → q.val ∈ L) :
    (L.map (· - 1)).prod * (∏ p ∈ S, σ 1 (p^e p)) ≤ L.prod * ∏ p ∈ S, p^e p := by
  induction L generalizing S low with
  | nil =>
    have h0 : S = ∅ := card_eq_zero.mp (by simpa using hcard)
    simp [h0]
  | cons x L ih =>
    have hx := hlt x (by simp)
    have htail (q) (hq : q ∈ L) := hlt q (List.mem_cons_of_mem x hq)
    obtain ⟨hfirst,hsort⟩ := List.pairwise_cons.mp hord
    have hrest (q : Fin bound) (hq : q.val ∈ S) (hxl : max low (x+1) ≤ q.val) : q.val ∈ L := by
      exact (List.mem_cons.mp (hcover q hq (by omega))).resolve_left (by omega)
    have hlen : S.card ≤ L.length+1 := hcard
    rcases S.eq_empty_or_nonempty with h0 | hne
    · subst S
      have h := ih ∅ (max low (x+1)) (by simp) (by simp) htail hsort (by simp)
      simp only [prod_empty,mul_one] at h ⊢
      simp only [List.map_cons,List.prod_cons]
      exact Nat.mul_le_mul (Nat.sub_le _ _) h
    let p := S.min' hne
    have hpm : p ∈ S := min'_mem _ _
    obtain ⟨hp,hplow⟩ := hs p hpm
    have hxp : x ≤ p := by
      by_contra! h
      have hpc : p ∈ x::L := hcover ⟨p,by omega⟩ hpm hplow
      have hpL := (List.mem_cons.mp hpc).resolve_left (by omega)
      exact h.not_ge (hfirst _ hpL).le
    have hs' (q) (hq : q ∈ S.erase p) : q.Prime ∧ max low (x+1) ≤ q := by
      obtain ⟨hqp,hqs⟩ := mem_erase.mp hq
      have hpq : p ≤ q := min'_le S q hqs
      exact ⟨(hs q hqs).1,by omega⟩
    have h := ih (S.erase p) (max low (x+1)) hs' (by rw [card_erase_of_mem hpm]; omega)
      htail hsort (fun q hq => hrest q (mem_of_mem_erase hq))
    have he := (sigma_sum p (e p) hp).2
    have hlo : p^e p ≤ σ 1 (p^e p) := by
      simpa using (sigma_trim p (e p) 0 hp (by omega)).2
    have hratio : (x-1)*σ 1 (p^e p) ≤ x*p^e p := by
      have hq := Nat.mul_le_mul_left (p-x) hlo
      rw [show p-1=(x-1)+(p-x) by omega] at he
      have hq' := congrArg (fun a => a*p^(e p)) (show p=x+(p-x) by omega)
      linarith only [hq,he,hq']
    rw [← mul_prod_erase S (fun q => q^e q) hpm,
      ← mul_prod_erase S (fun q => σ 1 (q^e q)) hpm,List.map_cons,List.prod_cons,List.prod_cons]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul hratio h

lemma odd_prime_lower (n : ℕ) (ho : Odd n) (p : ℕ) (hp : p ∈ n.primeFactors) : 3 ≤ p := by
  obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have := hpr.two_le
  obtain ⟨x,hx⟩ := ho
  by_contra! h2
  rw [show p=2 by omega] at hpd
  omega


lemma abundance_rank (B low t c n : ℕ) (hn : Odd n) (he : t*n ≤ σ 1 n)
    (h2 : 2 ≤ low) (hlow : ∀ p ∈ n.primeFactors, low ≤ p)
    (cert : let L := (List.range B).filter (fun p => decide (low ≤ p) &&
              (if p ≤ 89 then decide p.Prime else p.gcd (Nat.factorial 89) == 1))
            L.length+1 = c ∧ L.prod < t*(L.map (·-1)).prod) :
    c ≤ n.primeFactors.card := by
  let L := (List.range B).filter (fun p => decide (low ≤ p) &&
    (if p ≤ 89 then decide p.Prime else p.gcd (Nat.factorial 89) == 1))
  change L.length+1 = c ∧ L.prod < t*(L.map (·-1)).prod at cert
  have hlt (q) (hq : q ∈ L) : 2 ≤ q ∧ q < B := by
    obtain ⟨hu,hq⟩ := List.mem_filter.mp hq
    rw [Bool.and_eq_true,decide_eq_true_eq] at hq
    exact ⟨le_trans h2 hq.1,List.mem_range.mp hu⟩
  have hcover (q : Fin B) (hq : q.val ∈ n.primeFactors) (h3 : low ≤ q.val) : q.val ∈ L := by
    have hp := (Nat.mem_primeFactors.mp hq).1
    refine List.mem_filter.mpr ⟨List.mem_range.mpr q.isLt,?_⟩
    rw [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨h3,?_⟩
    by_cases h : q.val ≤ 89
    · simp [h,hp]
    rw [if_neg h,beq_iff_eq]
    change q.val.Coprime (Nat.factorial 89)
    rw [Nat.coprime_factorial_iff hp.ne_one,hp.minFac_eq]
    omega
  by_contra! hc
  have hcard : n.primeFactors.card ≤ L.length := by omega
  have hsorted : L.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hb := list_divisor_bound n.primeFactors n.factorization L low
    (fun p hp => ⟨(Nat.mem_primeFactors.mp hp).1,hlow p hp⟩) hcard hlt hsorted hcover
  have hf : σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p^n.factorization p) := (isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hn.pos.ne'
  rw [← hf,← Nat.prod_primeFactors_pow_factorization hn.pos.ne'] at hb
  have hl := Nat.mul_lt_mul_of_pos_right cert.2 hn.pos
  have hu := Nat.mul_le_mul_left (L.map (·-1)).prod he
  linarith only [hb,hl,hu]

lemma lower5 (n : ℕ) (hn : Odd n) (h3 : ¬3 ∣ n) (p : ℕ) (hp : p ∈ n.primeFactors) : 5 ≤ p := by
  have h := odd_prime_lower n hn p hp
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  have ho := hn.of_dvd_nat hd
  obtain ⟨i,hi⟩ := ho
  have hne : p ≠ 3 := by rintro rfl; exact h3 hd
  omega

lemma lower7 (n : ℕ) (hn : Odd n) (h3 : ¬3 ∣ n) (h5 : ¬5 ∣ n)
    (p : ℕ) (hp : p ∈ n.primeFactors) : 7 ≤ p := by
  have h := lower5 n hn h3 p hp
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  obtain ⟨i,hi⟩ := hn.of_dvd_nat hd
  have hne : p ≠ 5 := by rintro rfl; exact h5 hd
  omega


lemma absent_three (n : ℕ) (ho : Odd n) (he : 2*n ≤ σ 1 n)
    (h3 : ¬3 ∣ n) (r : ℕ) (hr : r ∈ n.primeFactors) (hr41 : 41 ≤ r) :
    8 ≤ n.primeFactors.card := by
  by_contra! hc
  let S := n.primeFactors.erase r
  let L : List ℕ := [5,7,11,13,17,19]
  have hs : S.card ≤ L.length := by
    change (n.primeFactors.erase r).card ≤ 6
    rw [card_erase_of_mem hr]
    omega
  have ht : ∀ q : Fin 20, q.val.Prime → 5 ≤ q.val → q.val ∈ L := by unfold L; decide +kernel
  have hcover (q : Fin 20) (hq : q.val ∈ S) := ht q (Nat.mem_primeFactors.mp (mem_of_mem_erase hq)).1
  have h := list_divisor_bound S n.factorization L 5
    (fun p hp => ⟨(Nat.mem_primeFactors.mp (mem_of_mem_erase hp)).1,lower5 n ho h3 p (mem_of_mem_erase hp)⟩)
    hs (by unfold L; decide +kernel) (by unfold L; decide +kernel) hcover
  have hpr := (Nat.mem_primeFactors.mp hr).1
  let e := n.factorization r
  have hp := (sigma_sum r e hpr).2
  have hge : r^e ≤ σ 1 (r^e) := by
    simpa using (sigma_trim r e 0 hpr (by omega)).2
  have h41 : 40*σ 1 (r^e) ≤ 41*r^e := by
    have hlow := Nat.mul_le_mul_left (r-41) hge
    rw [show r-1=40+(r-41) by omega] at hp
    have hp' := congrArg (fun x => x*r^e) (show r=41+(r-41) by omega)
    linarith only [hlow,hp,hp']
  have hn : n = r^e*∏ p ∈ S, p^n.factorization p := by
    rw [show r^e * _ = ∏ p ∈ n.primeFactors, p^n.factorization p from
      mul_prod_erase n.primeFactors (fun p => p^n.factorization p) hr]
    exact Nat.prod_primeFactors_pow_factorization ho.pos.ne'
  have hσ : σ 1 n = σ 1 (r^e) * ∏ p ∈ S, σ 1 (p^n.factorization p) := by
    rw [show σ 1 (r^e) * _ = ∏ p ∈ n.primeFactors, σ 1 (p^n.factorization p) from
      mul_prod_erase n.primeFactors (fun p => σ 1 (p^n.factorization p)) hr]
    exact (isMultiplicative_sigma (k:=1)).multiplicative_factorization _ ho.pos.ne'
  have hupper : (40*(L.map (·-1)).prod)*σ 1 n ≤ (41*L.prod)*n := by
    rw [hσ]
    conv_rhs => rw [hn]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul h41 h
  have hl : 41*L.prod < (40*(L.map (·-1)).prod)*2 := by unfold L; decide
  have hh := Nat.mul_lt_mul_of_pos_right hl ho.pos
  have hlow := Nat.mul_le_mul_left (40*(L.map (·-1)).prod) he
  linarith only [hh,hlow,hupper]

lemma absent_both (n : ℕ) (ho : Odd n) (he : 2*n ≤ σ 1 n)
    (h3 : ¬3 ∣ n) (h5 : ¬5 ∣ n) : 15 ≤ n.primeFactors.card :=
  abundance_rank 61 7 2 15 n ho he (by decide) (lower7 n ho h3 h5) (by decide +kernel)

lemma divisor_ratio (m n : ℕ) (hn : 0 < n) (hd : m ∣ n) :
    σ 1 m * n ≤ σ 1 n * m := by
  obtain ⟨t,rfl⟩ := hd
  have ht : t ≠ 0 := by intro h; simp [h] at hn
  have hsub : m.divisors.image (fun x => x*t) ⊆ (m*t).divisors := by
    intro d h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.mem_divisors.mp hx).1 dvd_rfl,hn.ne'⟩
  have h : σ 1 m * t ≤ σ 1 (m*t) := by
    rw [sigma_one_apply,sigma_one_apply,sum_mul]
    have hi : Set.InjOn (fun x : ℕ => x*t) ↑m.divisors := by
      intro x _ y _ h
      exact mul_right_cancel₀ ht h
    simpa only [sum_image hi] using
      (sum_le_sum_of_subset_of_nonneg (f:=fun x => x) hsub (fun _ _ _ => Nat.zero_le _))
  simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_right m h


lemma blocked (n d : ℕ) (ho : Odd n) (he : σ 1 n = 2*n+5)
    (hd : d ∣ n) (hh : 2*d+5 < σ 1 d) : False := by
  have h := divisor_ratio d n ho.pos hd
  rw [he] at h
  linarith only [h,Nat.mul_lt_mul_of_pos_right hh ho.pos,Nat.le_of_dvd ho.pos hd]

lemma has_square (n p : ℕ) (hs : IsSquare n) (hp : p.Prime) (hd : p ∣ n) : p^2 ∣ n := by
  obtain ⟨x,hx⟩ := hs
  rw [hx,← sq] at hd ⊢
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) 2

lemma forbidden_small (n : ℕ) (ho : Odd n) (hs : IsSquare n) (he : σ 1 n = 2*n+5)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) : ¬7 ∣ n ∧ ¬13 ∣ n := by
  have h3' := has_square n 3 hs (by decide) h3
  have h5' := has_square n 5 hs (by decide) h5
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  constructor
  · intro h7
    have h7' := has_square n 7 hs (by decide) h7
    have hd : 3^2*5^2*7^2 ∣ n :=
      (show Nat.Coprime (3^2*5^2) (7^2) by decide).mul_dvd_of_dvd_of_dvd
        ((show Nat.Coprime (3^2) (5^2) by decide).mul_dvd_of_dvd_of_dvd h3' h5') h7'
    apply blocked n _ ho he hd
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2*5^2) (7^2)),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (5^2)),
      (sigma_sum 3 2 hp3).1,(sigma_sum 5 2 hp5).1,(sigma_sum 7 2 (by decide)).1]
    decide
  intro h13
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp3,h3,ho.pos.ne'⟩
  have he3 : 4 ≤ n.factorization 3 := by
    have hv : 0 < n.factorization 3 := hp3.factorization_pos_of_dvd ho.pos.ne' h3
    obtain ⟨a,ha⟩ := even_power n 3 hs ho.pos
    by_contra! h
    have hd := local_divisor n 3 ho.pos hp
    rw [show n.factorization 3=2 by omega,(sigma_sum 3 2 hp3).1] at hd
    change 13 ∣ σ 1 n at hd
    omega
  have h3'' : 3^4 ∣ n := (pow_dvd_pow 3 he3).trans (Nat.ordProj_dvd n 3)
  have h13' := has_square n 13 hs (by decide) h13
  have hd : 3^4*5^2*13^2 ∣ n :=
    (show Nat.Coprime (3^4*5^2) (13^2) by decide).mul_dvd_of_dvd_of_dvd
      ((show Nat.Coprime (3^4) (5^2) by decide).mul_dvd_of_dvd_of_dvd h3'' h5') h13'
  apply blocked n _ ho he hd
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4*5^2) (13^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4) (5^2)),
    (sigma_sum 3 4 hp3).1,(sigma_sum 5 2 hp5).1,(sigma_sum 13 2 (by decide)).1]
  decide


lemma one_mod_three (p e : ℕ) (hp : p.Prime) (he : Even e) (h : σ 1 (p^e) % 3 = 2) :
    p % 3 = 1 ∧ e % 6 = 4 := by
  have hg := (sigma_sum p e hp).2
  have heq : σ 1 (p^e)*p+1 = p*p^e+σ 1 (p^e) := by
    have hx := congrArg (fun t => σ 1 (p^e)*t) (Nat.sub_add_cancel hp.one_lt.le)
    linarith only [hg,hx]
  have hm := congrArg (fun t => t%3) heq
  rw [Nat.add_mod,Nat.add_mod (p*p^e),Nat.mul_mod,Nat.mul_mod p,h] at hm
  obtain ⟨u,hu⟩ := he
  have hp3 : p%3=1 := by
    by_contra hne
    by_cases h0 : p%3=0
    · rw [h0] at hm
      norm_num at hm
    have h2 : p%3=2 := by omega
    have hpow : p^e%3=1 := by
      rw [show e=2*u by omega,pow_mul,Nat.pow_mod (p^2),Nat.pow_mod p 2,h2]
      norm_num
    rw [h2,hpow] at hm
    norm_num at hm
  refine ⟨hp3,?_⟩
  rw [sigma_one_apply_prime_pow hp,sum_nat_mod] at h
  have hpm (i : ℕ) : p^i%3=1 := by rw [Nat.pow_mod,hp3,one_pow]; decide
  simp only [hpm,sum_const,card_range,smul_eq_mul,mul_one] at h
  omega

lemma source_three (n : ℕ) (hn : Odd n) (hs : IsSquare n) (he : σ 1 n = 2*n+5) (h3 : 3 ∣ n) :
    ∃ p ∈ n.primeFactors, p%3=1 ∧ n.factorization p % 6 = 4 := by
  let F := fun p => σ 1 (p^n.factorization p)
  have hf : σ 1 n = ∏ p ∈ n.primeFactors, F p :=
    (isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hn.pos.ne'
  have hx : ∃ p ∈ n.primeFactors, F p%3=2 := by
    by_contra! h
    have hp1 (p) (hp : p ∈ n.primeFactors) : F p%3=1 := by
      have hzero : ¬3 ∣ F p := by
        intro hd
        have : 3 ∣ σ 1 n := hd.trans (local_divisor n p hn.pos hp)
        omega
      specialize h p hp
      omega
    have hsig : σ 1 n%3=2 := by omega
    rw [hf,prod_nat_mod,prod_congr rfl hp1,prod_const_one] at hsig
    contradiction
  obtain ⟨p,hp,hp2⟩ := hx
  exact ⟨p,hp,one_mod_three _ _ (Nat.mem_primeFactors.mp hp).1 (even_power n p hs hn.pos) hp2⟩

lemma list_minimum {bound : ℕ} (S : Finset ℕ) (L : List ℕ) (low : ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ low ≤ p)
    (hcard : L.length ≤ S.card)
    (hlt : ∀ q ∈ L, 2 ≤ q ∧ q < bound)
    (hord : L.Pairwise (· < ·))
    (hcover : ∀ q : Fin bound, q.val ∈ S → low ≤ q.val → q.val ∈ L) :
    L.prod ≤ ∏ p ∈ S, p := by
  induction L generalizing S low with
  | nil =>
    simp only [List.prod_nil]
    exact Nat.succ_le_of_lt (prod_pos fun p hp => (hs p hp).1.pos)
  | cons x L ih =>
    have hx := hlt x (by simp)
    have htail (q) (hq : q ∈ L) := hlt q (List.mem_cons_of_mem x hq)
    obtain ⟨hfirst,hsort⟩ := List.pairwise_cons.mp hord
    have hrest (q : Fin bound) (hq : q.val ∈ S) (hxl : max low (x+1) ≤ q.val) : q.val ∈ L := by
      exact (List.mem_cons.mp (hcover q hq (by omega))).resolve_left (by omega)
    have hlen : L.length+1 ≤ S.card := hcard
    have hne : S.Nonempty := card_pos.mp (by omega)
    let p := S.min' hne
    have hpm : p ∈ S := min'_mem _ _
    obtain ⟨hp,hplow⟩ := hs p hpm
    have hxp : x ≤ p := by
      by_contra! h
      have hpc : p ∈ x::L := hcover ⟨p,by omega⟩ hpm hplow
      have hpL := (List.mem_cons.mp hpc).resolve_left (by omega)
      exact h.not_ge (hfirst _ hpL).le
    have hs' (q) (hq : q ∈ S.erase p) : q.Prime ∧ max low (x+1) ≤ q := by
      obtain ⟨hqp,hqs⟩ := mem_erase.mp hq
      have hpq : p ≤ q := min'_le S q hqs
      exact ⟨(hs q hqs).1,by omega⟩
    have h := ih (S.erase p) (max low (x+1)) hs' (by rw [card_erase_of_mem hpm]; omega)
      htail hsort (fun q hq => hrest q (mem_of_mem_erase hq))
    rw [List.prod_cons,← mul_prod_erase S (fun q => q) hpm]
    exact Nat.mul_le_mul hxp h

lemma rad_lower (n bound : ℕ) (L holes : List ℕ) (ho : Odd n)
    (hc : L.length ≤ n.primeFactors.card) (hx : ∀ p ∈ holes, ¬ p ∣ n)
    (cert : (∀ q ∈ L, 2 ≤ q ∧ q < bound) ∧ L.Pairwise (· < ·) ∧
      (∀ q : Fin bound, q.val.Prime → 3 ≤ q.val → q.val ∉ holes → q.val ∈ L)) :
    L.prod ≤ ∏ p ∈ n.primeFactors, p := by
  refine list_minimum n.primeFactors L 3 (fun p hp => ⟨(Nat.mem_primeFactors.mp hp).1,
    odd_prime_lower n ho p hp⟩) hc cert.1 cert.2.1 ?_
  intro q hq h3
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
  exact cert.2.2 q hp h3 (fun h => hx _ h hd)

lemma boosted (n r b : ℕ) (hs : IsSquare n) (hn : 0 < n)
    (hr : r ≤ ∏ p ∈ n.primeFactors, p)
    (hb : b ∣ ∏ p ∈ n.primeFactors, p^(n.factorization p-2)) : r^2*b ≤ n := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, p^(n.factorization p-2) :=
    prod_pos fun p hp => pow_pos (Nat.mem_primeFactors.mp hp).1.pos _
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hr 2) (Nat.le_of_dvd hpos hb))
  refine le_of_eq ?_
  rw [← prod_pow,← prod_mul_distrib]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  apply prod_congr rfl
  intro p hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hv := hpr.factorization_pos_of_dvd hn.ne' hd
  obtain ⟨x,hx⟩ := even_power n p hs hn
  rw [← pow_add,show 2+(n.factorization p-2)=n.factorization p by omega]

lemma extra (n p a : ℕ) (hp : p ∈ n.primeFactors) (ha : a+2 ≤ n.factorization p) :
    p^a ∣ ∏ p ∈ n.primeFactors, p^(n.factorization p-2) :=
  (pow_dvd_pow p (show a ≤ n.factorization p-2 by omega)).trans (dvd_prod_of_mem _ hp)

lemma extra_two (n p q a b : ℕ) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hqp : q ≠ p) (ha : a+2 ≤ n.factorization p) (hb : b+2 ≤ n.factorization q) :
    p^a*q^b ∣ ∏ p ∈ n.primeFactors, p^(n.factorization p-2) := by
  rw [← mul_prod_erase n.primeFactors (fun p => p^(n.factorization p-2)) hp]
  exact mul_dvd_mul (pow_dvd_pow p (by omega))
    ((pow_dvd_pow q (show b ≤ n.factorization q-2 by omega)).trans
      (dvd_prod_of_mem _ (mem_erase.mpr ⟨hqp,hq⟩)))

lemma source_lower (n p : ℕ) (h : p ∈ n.primeFactors ∧ p % 20 = 1 ∧ n.factorization p % 10 = 4) :
    41 ≤ p := by
  by_contra! hp
  have hle : ∀ q : Fin 41, q.val.Prime → q.val % 20 ≠ 1 := by decide +kernel
  exact hle ⟨p,hp⟩ (Nat.mem_primeFactors.mp h.1).1 h.2.1

lemma large_five (n r : ℕ) (ho : Odd n) (hs : IsSquare n) (he : σ 1 n = 2*n+5)
    (h5 : 5 ∣ n) (hr : r ≤ ∏ p ∈ n.primeFactors, p) :
    r^2*(5^4*41^2) ≤ n := by
  have hp5 : Nat.Prime 5 := by decide
  have hm5 := Nat.mem_primeFactors.mpr ⟨hp5,h5,ho.pos.ne'⟩
  have hve := hp5.factorization_pos_of_dvd ho.pos.ne' h5
  have hv := five_exp n _ hs he (even_power n 5 hs ho.pos) (local_divisor n 5 ho.pos hm5)
  obtain ⟨p,hp⟩ := (source_five n ho hs he h5).exists
  have h41 := source_lower n p hp
  have he4 := hp.2.2
  have hdiv := extra_two n 5 p 4 2 hm5 hp.1 (by omega) (by omega) (by omega)
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h41 2)))
    (boosted n _ _ hs ho.pos hr hdiv)

lemma large_three (n : ℕ) (ho : Odd n) (hs : IsSquare n) (he : σ 1 n = 2*n+5)
    (hc : 6 ≤ n.primeFactors.card) (h3 : 3 ∣ n) (h5 : ¬5 ∣ n) : 10^15 < n := by
  by_cases h7 : 7 ∣ n
  · have hp7 : Nat.Prime 7 := by decide
    have hm7 := Nat.mem_primeFactors.mpr ⟨hp7,h7,ho.pos.ne'⟩
    have hv7 := hp7.factorization_pos_of_dvd ho.pos.ne' h7
    have h4 := seven_exp n _ hs he (even_power n 7 hs ho.pos) (local_divisor n 7 ho.pos hm7)
    by_cases h11 : 11 ∣ n
    · have hp11 : Nat.Prime 11 := by decide
      have hm11 := Nat.mem_primeFactors.mpr ⟨hp11,h11,ho.pos.ne'⟩
      have hv11 : 4 ≤ n.factorization 11 := by
        have hpos := hp11.factorization_pos_of_dvd ho.pos.ne' h11
        obtain ⟨a,ha⟩ := even_power n 11 hs ho.pos
        by_contra! h
        have hd := local_divisor n 11 ho.pos hm11
        rw [show n.factorization 11=2 by omega,(sigma_sum 11 2 hp11).1] at hd
        change 133 ∣ σ 1 n at hd
        omega
      have hr := rad_lower n 20 [3,7,11,13,17,19] [5] ho hc (by simpa using h5) (by decide +kernel)
      have hdiv := extra_two n 7 11 2 2 hm7 hm11 (by decide) (by omega) hv11
      exact lt_of_lt_of_le (by decide) (boosted n _ _ hs ho.pos hr hdiv)
    have hp3 : Nat.Prime 3 := by decide
    have hm3 := Nat.mem_primeFactors.mpr ⟨hp3,h3,ho.pos.ne'⟩
    by_cases h13 : 13 ∣ n
    · have hv3 : 4 ≤ n.factorization 3 := by
        have hpos := hp3.factorization_pos_of_dvd ho.pos.ne' h3
        obtain ⟨a,ha⟩ := even_power n 3 hs ho.pos
        by_contra! h
        have hd := local_divisor n 3 ho.pos hm3
        rw [show n.factorization 3=2 by omega,(sigma_sum 3 2 hp3).1] at hd
        change 13 ∣ σ 1 n at hd
        omega
      have hr := rad_lower n 24 [3,7,13,17,19,23] [5,11] ho hc (by simp [h5,h11]) (by decide +kernel)
      have hdiv := extra_two n 7 3 2 2 hm7 hm3 (by decide) (by omega) hv3
      exact lt_of_lt_of_le (by decide) (boosted n _ _ hs ho.pos hr hdiv)
    have hr := rad_lower n 30 [3,7,17,19,23,29] [5,11,13] ho hc (by simp [h5,h11,h13]) (by decide +kernel)
    exact lt_of_lt_of_le (by decide) (boosted n _ _ hs ho.pos hr (extra n 7 2 hm7 (by omega)))
  obtain ⟨p,hp,hp3,hpe⟩ := source_three n ho hs he h3
  have hp13 : 13 ≤ p := by
    by_contra! h
    have htest : ∀ q : Fin 13, q.val.Prime → q.val % 3 = 1 → q.val = 7 := by decide +kernel
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have heq : p = 7 := htest ⟨p,h⟩ hpr hp3
    exact h7 (heq ▸ hd)
  have hr := rad_lower n 24 [3,11,13,17,19,23] [5,7] ho hc (by simp [h5,h7]) (by decide +kernel)
  have hlow := boosted n _ _ hs ho.pos hr (extra n p 2 hp (by omega))
  exact lt_of_lt_of_le (by decide) ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp13 2)).trans hlow)

lemma high_congruence (n k p : ℕ) (hn : 0 < n) (he : σ 1 n = k*n+5) (hp : p.Prime) :
    p ^ n.factorization p ∣ σ 1 (n / p ^ n.factorization p) + 5*(p-1) := by
  let e := n.factorization p
  let t := n / p^e
  have hn' : p^e*t = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hc : Nat.Coprime (p^e) t := (Nat.coprime_ordCompl hp hn.ne').pow_left e
  have hs : σ 1 (p^e)*σ 1 t = k*n+5 := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hc,hn',he]
  have htotal : k*n*(p-1)+(σ 1 t+5*(p-1)) = p^e*(p*σ 1 t) := by
    calc
      _ = (k*n+5)*(p-1)+σ 1 t := by ring
      _ = (σ 1 (p^e)*(p-1)+1)*σ 1 t := by rw [← hs]; ring
      _ = _ := by rw [(sigma_sum p e hp).2]; ring
  have hd : p^e ∣ k*n*(p-1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.ordProj_dvd n p) k) _
  exact (Nat.dvd_add_right hd).mp ⟨_,htotal⟩

/-- Both small primes occur. Neither seven nor thirteen can divide the square. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → IsSquare n → 6 ≤ n.primeFactors.card → 10^18 < n →
    3 ∣ n → 5 ∣ n → ¬7 ∣ n → ¬13 ∣ n →
    (∃ p ∈ n.primeFactors, p%3=1 ∧ n.factorization p % 6 = 4) →
    (n.factorization 5 % 8 = 0 ∨ n.factorization 5 % 8 = 6) →
    (∃! p : ℕ, p ∈ n.primeFactors ∧ p % 20 = 1 ∧ n.factorization p % 10 = 4) →
    (∀ p : ℕ, p.Prime → p ∣ n → σ 1 (n / p ^ n.factorization p) % p = 5 % p) →
    (∀ p ∈ n.primeFactors, p ^ n.factorization p ∣ σ 1 (n / p ^ n.factorization p) + 5*(p-1)) →
    (∀ d : ℕ, d ∣ σ 1 n → ¬5 ∣ d →
      ((d % 8 = 1 ∨ d % 8 = 3) ↔ (d % 5 = 1 ∨ d % 5 = 4))) →
    σ 1 n ≠ 2*n+5

/-- Without three, the prime supplying the factor five is at least forty-one. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → IsSquare n → 8 ≤ n.primeFactors.card → 10^24 < n →
    ¬3 ∣ n → 5 ∣ n → 4 ∣ n.factorization 7 →
    (n.factorization 5 % 8 = 0 ∨ n.factorization 5 % 8 = 6) →
    (∃! p : ℕ, p ∈ n.primeFactors ∧ p % 20 = 1 ∧ n.factorization p % 10 = 4) →
    (∀ p : ℕ, p.Prime → p ∣ n → σ 1 (n / p ^ n.factorization p) % p = 5 % p) →
    (∀ p ∈ n.primeFactors, p ^ n.factorization p ∣ σ 1 (n / p ^ n.factorization p) + 5*(p-1)) →
    (∀ d : ℕ, d ∣ σ 1 n → ¬5 ∣ d →
      ((d % 8 = 1 ∨ d % 8 = 3) ↔ (d % 5 = 1 ∨ d % 5 = 4))) →
    σ 1 n ≠ 2*n+5

/-- Without five, a factor congruent to two modulo three is still required. -/
def H3 : Prop :=
  ∀ n : ℕ, Odd n → IsSquare n → 6 ≤ n.primeFactors.card → 10^15 < n →
    3 ∣ n → ¬5 ∣ n → 4 ∣ n.factorization 7 →
    (∃ p ∈ n.primeFactors, p%3=1 ∧ n.factorization p % 6 = 4) →
    (∀ p : ℕ, p.Prime → p ∣ n → σ 1 (n / p ^ n.factorization p) % p = 5 % p) →
    (∀ p ∈ n.primeFactors, p ^ n.factorization p ∣ σ 1 (n / p ^ n.factorization p) + 5*(p-1)) →
    (∀ d : ℕ, d ∣ σ 1 n → ¬5 ∣ d →
      ((d % 8 = 1 ∨ d % 8 = 3) ↔ (d % 5 = 1 ∨ d % 5 = 4))) →
    σ 1 n ≠ 2*n+5

/-- Neither three nor five occurs. At least fifteen primes remain. -/
def H4 : Prop :=
  ∀ n : ℕ, Odd n → IsSquare n → 15 ≤ n.primeFactors.card → 10^24 < n →
    ¬3 ∣ n → ¬5 ∣ n → 4 ∣ n.factorization 7 →
    (∀ p : ℕ, p.Prime → p ∣ n → σ 1 (n / p ^ n.factorization p) % p = 5 % p) →
    (∀ p ∈ n.primeFactors, p ^ n.factorization p ∣ σ 1 (n / p ^ n.factorization p) + 5*(p-1)) →
    (∀ d : ℕ, d ∣ σ 1 n → ¬5 ∣ d →
      ((d % 8 = 1 ∨ d % 8 = 3) ↔ (d % 5 = 1 ∨ d % 5 = 4))) →
    σ 1 n ≠ 2*n+5

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA76495_conjecture_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 n ho hc hs hloc he
  have hcong (p : ℕ) (hp : p ∈ n.primeFactors) :=
    high_congruence n 2 p ho.pos he (Nat.mem_primeFactors.mp hp).1
  have hchar := fun d => character n d hs he
  have h7 : 4 ∣ n.factorization 7 := by
    by_cases hd : 7 ∣ n
    · exact seven_exp n _ hs he (even_power n 7 hs ho.pos) (local_divisor n 7 ho.pos
        (Nat.mem_primeFactors.mpr ⟨by decide,hd,ho.pos.ne'⟩))
    rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact dvd_zero _
  have hrank : 2*n ≤ σ 1 n := by omega
  by_cases hd5 : 5 ∣ n
  · have hv := five_exp n _ hs he (even_power n 5 hs ho.pos) (local_divisor n 5 ho.pos
      (Nat.mem_primeFactors.mpr ⟨by decide,hd5,ho.pos.ne'⟩))
    have hsrc := source_five n ho hs he hd5
    by_cases hd3 : 3 ∣ n
    · obtain ⟨hn7,hn13⟩ := forbidden_small n ho hs he hd3 hd5
      have hr := rad_lower n 24 [3,5,11,17,19,23] [7,13] ho hc (by simp [hn7,hn13]) (by decide +kernel)
      have hlow := large_five n _ ho hs he hd5 hr
      exact h1 n ho hs hc (lt_of_lt_of_le (by decide) hlow) hd3 hd5 hn7 hn13
        (source_three n ho hs he hd3) hv hsrc hloc hcong hchar he
    obtain ⟨p,hp⟩ := hsrc.exists
    have hc8 := absent_three n ho hrank hd3 p hp.1 (source_lower n p hp)
    have hr := rad_lower n 30 [5,7,11,13,17,19,23,29] [3] ho hc8 (by simpa using hd3) (by decide +kernel)
    have hlow := large_five n _ ho hs he hd5 hr
    exact h2 n ho hs hc8 (lt_of_lt_of_le (by decide) hlow) hd3 hd5 h7 hv hsrc hloc hcong hchar he
  by_cases hd3 : 3 ∣ n
  · exact h3 n ho hs hc (large_three n ho hs he hc hd3 hd5) hd3 hd5 h7
      (source_three n ho hs he hd3) hloc hcong hchar he
  have hc15 := absent_both n ho hrank hd3 hd5
  have hr := rad_lower n 42 [7,11,13,17,19,23,29,31,37,41] [3,5] ho
    (show 10 ≤ _ by omega) (by simp [hd3,hd5]) (by decide +kernel)
  have hlow := boosted n _ 1 hs ho.pos hr (one_dvd _)
  exact h4 n ho hs hc15 (lt_of_lt_of_le (by decide) hlow) hd3 hd5 h7 hloc hcong hchar he

end OMA.R_OeisA76495_conjecture_R2_H1_R1_H2_R1_H1_R1
