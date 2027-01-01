import FormalConjectures.OEIS.«229232»
import Mathlib

/-! Circular orderings of the nonzero elements of a finite field with primitive adjacent
products shifted by +1. The large-field graph argument follows Xin-Qi Luo and Yue-Feng She
(arXiv:2610.06289). We check concrete cycles or reflection certificates in every remaining
field order. For a prior computational classification including other shifts, see
https://evidencepress.org/releases/sun-circular-primitive-permutation/. -/

open Fintype renaming card → fCd, bijective_iff_injective_and_card → fBI, ofFinite → fF
open Nat renaming prime_of_mem_primeFactors → primeF, card_eq_fintype_card → nCf, mod_eq_of_lt → nML, dvd_of_mem_primeFactors → dvdF, mod_lt → nMT, cast_sub → castS, mod_eq_zero_of_dvd → nMZ, le_of_dvd → nLD, cast_one → nC1, Prime → nPr, card → nCd
open Bool renaming and_eq_true → bAT
open Function renaming Injective → InjF
open List renaming mem_cons_of_mem → lMC, getD_eq_getElem → getE, mem_of_mem_tail → lMT, mem_cons_self → lMS, mem_append → lMA
open Prod renaming fst → fstP
open Real renaming sqrt → sqR, sqrt_nonneg → sqN
open Finset renaming mem_univ → inU, sum_add_distrib → sumA, mul_sum → mSum, sum_congr → sumC, sum_comm → sumW
open Equiv renaming ofBijective → ofB
open Units renaming mk0 → uM
open Fin renaming ext → extF
open Or renaming inr → inR, inl → inL

namespace SunCorrelation
open Finset

/-- The off-diagonal character correlation used in the large-field edge estimate. -/
lemma offDiag {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ)
    (hne : χ ≠ 1) {u v : F} (huv : u ≠ v) :
    ∑ x : F, χ (x-u) * star (χ (x-v)) = -1 := by
  classical
  let d := v-u
  have hd : d ≠ 0 := sub_ne_zero.mpr huv.symm
  have hχd : χ d ≠ 0 := χ.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr hd)
  have hχ1 : χ (-1) ≠ 0 := χ.apply_ne_zero_iff.mpr (by simp)
  let e : F ≃ F := (Equiv.mulLeft₀ d hd).trans (Equiv.addLeft u)
  rw [← e.sum_comp (fun x : F => χ (x-u) * star (χ (x-v)))]
  have term (t : F) : χ (e t-u)*star (χ (e t-v)) =
      χ⁻¹ (-1) * (χ t * χ⁻¹ (1-t)) := by
    change χ (u+d*t-u)*star (χ (u+d*t-v)) = _
    have H : u+d*t-v = (-1)*d*(1-t) := by dsimp [d]; ring
    rw [H, add_sub_cancel_left, MulChar.star_apply']
    simp only [map_mul, MulChar.inv_apply_eq_inv']
    field_simp
  simp_rw [term]
  rw [← mSum]
  change χ⁻¹ (-1) * jacobiSum χ χ⁻¹ = -1
  rw [jacobiSum_nontrivial_inv hne,MulChar.inv_apply_eq_inv']
  field_simp

/-- Diagonal entry of the same correlation matrix. -/
lemma diag {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (u : F) :
    ∑ x : F, χ (x-u) * star (χ (x-u)) = (fCd F : ℂ)-1 := by
  classical
  have aux (x : F) : χ (x-u) * star (χ (x-u)) = if x=u then 0 else 1 := by
    split_ifs with h
    · simp [h,χ.map_zero]
    · rw [MulChar.star_apply',MulChar.inv_apply_eq_inv',mul_inv_cancel₀]
      exact χ.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h))
  simp_rw [aux]
  have diff (x : F) : (if x=u then (0:ℂ) else 1) = 1 - (if x=u then 1 else 0) := by
    by_cases h : x=u <;> simp [h]
  simp_rw [diff]
  simp [Finset.sum_sub_distrib]
end SunCorrelation

namespace SunCorrelation
open Finset
lemma moment {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (hne : χ ≠ 1)
    (w : F → ℂ) :
    (∑ x : F, (∑ u : F, w u * χ (x-u)) * star (∑ v : F, w v * χ (x-v))) +
      (∑ u : F, w u) * star (∑ v : F, w v) =
    (fCd F : ℂ) * ∑ u : F, w u * star (w u) := by
  classical
  have entry (u v : F) : (∑ x : F, χ (x-u) * star (χ (x-v))) + 1 =
      if u=v then (fCd F : ℂ) else 0 := by
    by_cases h : u=v
    · subst v; rw [diag]; simp
    · rw [offDiag χ hne h]; simp [h]
  have exchange (f : F → F → F → ℂ) :
      (∑ x, ∑ u, ∑ v, f x u v) = ∑ u, ∑ v, ∑ x, f x u v := by
    rw [sumW]; apply sumC rfl; intro u _; rw [sumW]
  simp only [star_sum,star_mul',Finset.sum_mul,mSum]
  rw [exchange,← sumA]
  apply sumC rfl
  intro u _
  rw [← sumA]
  calc
    _ = ∑ v : F, (w v*star (w u))*((∑ x : F, χ (x-v)*star (χ (x-u)))+1) := by
      apply sumC rfl
      intro v _
      rw [mul_add,mSum,mul_one]
      congr 1
      apply sumC rfl
      intro x _
      ring
    _ = _ := by simp_rw [entry]; simp [mul_ite]; ring
end SunCorrelation

namespace SunCorrelation
open Finset
lemma translate_bound {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (hne : χ ≠ 1)
    (w : F → ℂ) (X : Finset F) :
    ‖∑ x ∈ X, ∑ u : F, w u * χ (x-u)‖ ^ 2 ≤
      X.card * ((fCd F : ℝ) * ∑ u : F, ‖w u‖^2) := by
  classical
  let row (x : F) := ∑ u : F, w u * χ (x-u)
  have absSq (z : ℂ) : z * star z = ((‖z‖^2 : ℝ) : ℂ) := by
    simpa only [RCLike.star_def,Complex.ofReal_pow] using Complex.mul_conj' z
  have hm := moment χ hne w
  change (∑ x, row x * star (row x)) + _ = _ at hm
  simp_rw [absSq] at hm
  have realEq : (∑ x : F, ‖row x‖^2) + ‖∑ u : F, w u‖^2 =
      (fCd F : ℝ)*(∑ u : F, ‖w u‖^2) := by exact_mod_cast hm
  have sub : (∑ x ∈ X, ‖row x‖^2) ≤ ∑ x : F, ‖row x‖^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun _ _ _ => sq_nonneg _)
  change ‖∑ x ∈ X, row x‖^2 ≤ _
  calc
    _ ≤ (∑ x ∈ X, ‖row x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2
    _ ≤ (X.card : ℝ)*(∑ x ∈ X, ‖row x‖^2) := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖∑ u : F, w u‖]) (by positivity)
end SunCorrelation

namespace SunCorrelation
open Finset
lemma product_bound {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (hne : χ ≠ 1)
    (X Y : Finset F) (hY : 0 ∉ Y) :
    ‖∑ x ∈ X, ∑ y ∈ Y, χ (x*y+1)‖^2 ≤
      (X.card : ℝ)*((fCd F : ℝ)*Y.card) := by
  classical
  let w (u : F) : ℂ := if -u⁻¹∈Y then χ (-u⁻¹) else 0
  let e : F ≃ F := ⟨fun u => -u⁻¹, fun u => -u⁻¹, by intro u; simp, by intro u; simp⟩
  have row (x : F) : (∑ u : F, w u * χ (x-u)) = ∑ y ∈ Y, χ (x*y+1) := by
    rw [← e.sum_comp (fun u : F => w u * χ (x-u))]
    calc
      _ = ∑ y : F, if y∈Y then χ (x*y+1) else 0 := by
        apply sum_congr rfl; intro y _
        change w (-y⁻¹) * χ (x-(-y⁻¹)) = _
        by_cases hy : y∈Y
        · have hy0 : y ≠ 0 := by rintro rfl; exact hY hy
          simp only [w, inv_neg, inv_inv, neg_neg, if_pos hy,← map_mul]
          congr 1
          rw [sub_neg_eq_add,mul_add,mul_inv_cancel₀ hy0,mul_comm]
        · simp [w,hy]
      _ = _ := by simp
  have mass : (∑ u : F, ‖w u‖^2) = (Y.card : ℝ) := by
    rw [← e.sum_comp (fun u : F => ‖w u‖^2)]
    calc
      _ = ∑ y : F, if y∈Y then (1:ℝ) else 0 := by
        apply sum_congr rfl; intro y _
        change ‖w (-y⁻¹)‖^2 = _
        by_cases hy : y∈Y
        · have hy0 : y ≠ 0 := by rintro rfl; exact hY hy
          have H : ‖χ y‖=1 := Complex.norm_eq_one_of_mem_rootsOfUnity
            (χ.apply_mem_rootsOfUnity (uM y hy0))
          simp [w,hy,H]
        · simp [w,hy]
      _ = _ := by simp
  simpa only [row,mass] using translate_bound χ hne w X
end SunCorrelation

namespace SunCorrelation
open Finset
lemma principal {F : Type*} [Field F] [Fintype F] (X Y : Finset F)
    (hX : 0 ∉ X) [DecidableEq F] :
    (∑ x ∈ X, ∑ y ∈ Y, (1 : MulChar F ℂ) (x*y+1)) =
      (X.card:ℂ)*Y.card - (X.filter (fun x => -x⁻¹∈Y)).card := by
  classical
  have single (x : F) (hx : x∈X) (y : F) :
      (1 : MulChar F ℂ) (x*y+1) = 1 - (if y= -x⁻¹ then 1 else 0) := by
    have hx0 : x ≠ 0 := by rintro rfl; exact hX hx
    by_cases he : y= -x⁻¹
    · subst y; simp [hx0, MulChar.map_zero]
    · have hn : x*y+1 ≠ 0 := by intro h; apply he; field_simp; linear_combination h
      simp [he,MulChar.one_apply,isUnit_iff_ne_zero,hn]
  calc
    _ = ∑ x ∈ X, ∑ y ∈ Y, (1-(if y= -x⁻¹ then 1 else 0) : ℂ) :=
      sum_congr rfl (fun x hx => sum_congr rfl (fun y _ => single x hx y))
    _ = _ := by simp [sum_sub_distrib, Finset.sum_boole]
end SunCorrelation

namespace SunEdges
open Finset
variable {F : Type*} [Field F] [Fintype F]

noncomputable def hits (n : ℕ) (X Y : Finset F) : ℕ := by
  classical exact ∑ x ∈ X, (Y.filter (fun y => orderOf (x*y+1)=n)).card

/-- Count ordered pairs using a generator-indicator expansion on nonzero elements.
The principal term counts every pair except those with xy=−1. -/
lemma estimate [DecidableEq F] {ι : Type*} (T : Finset ι) (ψ : ι → MulChar F ℂ)
    (c : ℂ) (weight : ι → ℂ) (n : ℕ) (hn : n ≠ 0)
    (nontriv : ∀ i∈T, ψ i ≠ 1)
    (expansion : ∀ z : F, z ≠ 0 →
      (if orderOf z = n then (1:ℂ) else 0) = c + ∑ i ∈ T, weight i * ψ i z)
    (X Y : Finset F) (hX : 0∉X) (hY : 0∉Y) :
    ‖(hits n X Y : ℂ) -
      c*((X.card:ℂ)*Y.card - (X.filter (fun x => -x⁻¹∈Y)).card)‖ ≤
      (∑ i ∈ T, ‖weight i‖) *
        sqR ((X.card:ℝ)*((fCd F:ℝ)*Y.card)) := by
  classical
  have allz (z : F) : (if orderOf z = n then (1:ℂ) else 0) =
      c * (1 : MulChar F ℂ) z + ∑ i ∈ T, weight i * ψ i z := by
    by_cases h : z=0
    · subst z; simp [orderOf_zero,hn.symm,MulChar.map_zero]
    · rw [expansion z h,MulChar.one_apply (isUnit_iff_ne_zero.mpr h),mul_one]
  let s (i : ι) := ∑ x ∈ X, ∑ y ∈ Y, ψ i (x*y+1)
  have count : (hits n X Y : ℂ) =
      ∑ x ∈ X, ∑ y ∈ Y, (if orderOf (x*y+1)=n then 1 else 0) := by
    simp [hits, Finset.sum_boole]
  have ident : (hits n X Y : ℂ) =
      c*((X.card:ℂ)*Y.card-(X.filter (fun x => -x⁻¹∈Y)).card) +
      ∑ i ∈ T, weight i*s i := by
    rw [count,← SunCorrelation.principal X Y hX]
    simp_rw [allz,sumA]
    congr 1
    · simp [mSum]
    · calc
        _ = ∑ x ∈ X, ∑ i ∈ T, ∑ y ∈ Y, weight i * ψ i (x*y+1) := by
          apply sum_congr rfl; intro x _; rw [sumW]
        _ = _ := by rw [sumW]; simp [s, mSum]
  rw [ident,add_sub_cancel_left]
  calc
    _ ≤ ∑ i ∈ T, ‖weight i*s i‖ := norm_sum_le .. 
    _ ≤ ∑ i ∈ T, ‖weight i‖ * sqR ((X.card:ℝ)*((fCd F:ℝ)*Y.card)) := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.le_sqrt_of_sq_le
      exact SunCorrelation.product_bound (ψ i) (nontriv i hi) X Y hY
    _ = _ := (Finset.sum_mul ..).symm
end SunEdges

namespace SunEdges
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma empty_rectangle {ι : Type*} (T : Finset ι) (ψ : ι → MulChar F ℂ)
    (c : ℝ) (hc : 0<c) (weight : ι → ℂ) (n : ℕ) (hn : n≠0)
    (nontriv : ∀ i∈T, ψ i ≠ 1)
    (expansion : ∀ z : F, z ≠ 0 →
      (if orderOf z = n then (1:ℂ) else 0) = (c:ℂ) + ∑ i ∈ T, weight i * ψ i z)
    (X Y : Finset F) (hX : 0∉X) (hY : 0∉Y) (empty : hits n X Y=0) :
    sqR ((X.card:ℝ)*Y.card) ≤ 1 +
      (∑ i ∈ T, ‖weight i‖)/c * sqR (fCd F) := by
  classical
  let bad := X.filter (fun x => -x⁻¹∈Y)
  let t := sqR ((X.card:ℝ)*Y.card)
  let L := ∑ i∈T, ‖weight i‖
  have hx : bad.card ≤ X.card := card_filter_le ..
  have hy : bad.card ≤ Y.card := card_le_card_of_injOn (fun x : F => -x⁻¹)
    (fun _ ha => (mem_filter.mp ha).2) (neg_injective.comp inv_injective).injOn
  have hb : (bad.card:ℝ) ≤ t := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show bad.card^2 ≤ X.card*Y.card by simpa [sq] using Nat.mul_le_mul hx hy)
  have ht : 0 ≤ t := sqN _
  have ht2 : t^2 = (X.card:ℝ)*Y.card := Real.sq_sqrt (by positivity)
  have h0 := estimate T ψ c weight n hn nontriv expansion X Y hX hY
  rw [empty,Nat.cast_zero,zero_sub,norm_neg] at h0
  have H : c*((X.card:ℝ)*Y.card-bad.card) ≤ L*(sqR (fCd F)*t) := by
    calc
      _ ≤ |c*((X.card:ℝ)*Y.card-bad.card)| := le_abs_self _
      _ = ‖(c:ℂ)*((X.card:ℂ)*Y.card-(bad.card:ℂ))‖ := by
        norm_cast
      _ ≤ _ := by
        convert h0 using 1
        rw [show (X.card:ℝ)*((fCd F:ℝ)*Y.card) =
            (fCd F:ℝ)*((X.card:ℝ)*Y.card) by ring,Real.sqrt_mul (by positivity)]
  change t ≤ 1+L/c*sqR (fCd F)
  by_cases h : t=0
  · rw [h]; have hl : 0 ≤ L := sum_nonneg (fun _ _ => norm_nonneg _)
    positivity
  have ht' : 0<t := lt_of_le_of_ne ht (Ne.symm h)
  rw [← ht2] at H
  have lower := mul_le_mul_of_nonneg_left hb hc.le
  have fin : c*t ≤ c+L*sqR (fCd F) := by
    apply le_of_mul_le_mul_right (a := t) _ ht'
    nlinarith only [H,lower]
  field_simp [hc.ne']
  linarith
end SunEdges

namespace SunRamanujan
open Finset
abbrev P (n : ℕ) := {p // p ∈ n.primeFactors}
abbrev Digits (n : ℕ) := (p : P n) → Fin p.val
def zeroDigit (n : ℕ) : Digits n := fun p => ⟨0, Nat.pos_of_mem_primeFactors p.property⟩
def frequency {n : ℕ} (a : Digits n) : ℕ := ∑ p, (n/p.val)*(a p).val
def weight (p j : ℕ) : ℚ := (if j = 0 then 1 else 0) - (p : ℚ)⁻¹
def coeff {n : ℕ} (a : Digits n) : ℚ := ∏ p, weight p.val (a p).val
def density (n : ℕ) : ℚ := (n.totient : ℚ)/n

lemma coeff_zero {n : ℕ} (hn : 0 < n) : coeff (zeroDigit n) = density n := by
  have h := Nat.totient_eq_mul_prod_factors n
  have h₀ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [coeff, zeroDigit, weight, if_true, density]
  rw [h, mul_div_cancel_left₀ _ h₀]
  exact Finset.prod_attach n.primeFactors (fun p : ℕ => 1 - (p : ℚ)⁻¹)

lemma sum_abs_weight {p : ℕ} (hp : nPr p) :
    ∑ j : Fin p, |weight p j.val| = 2*(1-(p : ℚ)⁻¹) := by
  have h₂ : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have h₀ : (0 : ℚ) < p := by linarith
  let z : Fin p := ⟨0,hp.pos⟩
  have hw (j : Fin p) : |weight p j.val| =
      (if j = z then 1-2*(p : ℚ)⁻¹ else 0) + (p : ℚ)⁻¹ := by
    by_cases he : j = z
    · subst j
      have hi : (p : ℚ)⁻¹ ≤ 1 := (inv_le_one₀ h₀).mpr (by linarith)
      simp [z, weight,abs_of_nonneg (sub_nonneg.mpr hi)]
      ring
    · have hj : j.val ≠ 0 := fun h => he (extF h)
      simp [weight,he,hj,abs_of_nonneg (inv_nonneg.mpr h₀.le)]
  simp_rw [hw]
  simp [sumA, h₀.ne']
  ring

lemma sum_abs_coeff {n : ℕ} (hn : 0 < n) :
    ∑ a : Digits n, |coeff a| = density n * 2^n.primeFactors.card := by
  classical
  simp only [coeff, Finset.abs_prod]
  rw [← Fintype.prod_sum (fun (p : P n) (j : Fin p.val) => |weight p.val j.val|)]
  simp_rw [fun (p : P n) => sum_abs_weight (primeF p.property)]
  rw [Finset.prod_mul_distrib, ← coeff_zero hn]
  simp [coeff,weight,zeroDigit,mul_comm]

lemma frequency_injective {n : ℕ} (hn : 0 < n) :
    InjF (fun a : Digits n => (frequency a : ZMod n)) := by
  classical
  intro a b h
  funext p
  let m := ∏ q ∈ (Finset.univ.erase p), q.val
  have hpq : p.val.Coprime m := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact (Nat.coprime_primes (primeF p.property)
      (primeF q.property)).mpr (fun he =>
        (Finset.mem_erase.mp hq).1 (Subtype.ext he.symm))
  have hmul (c : Digits n) :
      ((frequency c : ZMod n) * m) = ((n/p.val*(c p).val*m : ℕ) : ZMod n) := by
    simp only [frequency, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single p]
    · push_cast
      rfl
    · intro q _ hq
      have hqm : q.val ∣ m := Finset.dvd_prod_of_mem (fun q : P n => q.val)
        (Finset.mem_erase.mpr ⟨hq,inU q⟩)
      obtain ⟨k,hk⟩ := hqm
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      use (c q).val*k
      rw [hk, show n/q.val*(c q).val*(q.val*k) = (n/q.val*q.val)*((c q).val*k) by ring,
        Nat.div_mul_cancel (dvdF q.property)]
    · simp
  have he := (hmul a).symm.trans ((congrArg (fun x : ZMod n => x*(m : ZMod n)) h).trans (hmul b))
  rw [ZMod.natCast_eq_natCast_iff, Nat.mul_assoc,Nat.mul_assoc] at he
  have hd := dvdF p.property
  have hm : n/p.val*p.val = n := Nat.div_mul_cancel hd
  have hc : n/p.val ≠ 0 := by intro hz; rw [hz,zero_mul] at hm; omega
  have ht : (a p).val*m ≡ (b p).val*m [MOD p.val] :=
    Nat.ModEq.mul_left_cancel' hc (hm.symm ▸ he : _ ≡ _ [MOD n/p.val*p.val])
  exact extF (by simpa [Nat.ModEq, nML (a p).isLt, nML (b p).isLt]
    using Nat.ModEq.cancel_right_of_coprime hpq ht)

lemma local_sum {p : ℕ} (hp : nPr p) (z : ℂ) (hz : z^p=1) :
    ∑ j : Fin p, (weight p j.val : ℂ) * z^j.val = if z=1 then 0 else 1 := by
  classical
  let j₀ : Fin p := ⟨0,hp.pos⟩
  have hterm (j : Fin p) : (weight p j.val : ℂ) * z^j.val =
      (if j = j₀ then 1 else 0) - (p : ℂ)⁻¹*z^j.val := by
    by_cases he : j = j₀
    · subst j; simp [j₀,weight]
    · have hj : j.val ≠ 0 := fun h => he (extF h)
      simp [weight,he,hj]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← mSum, Fin.sum_univ_eq_sum_range]
  by_cases he : z=1
  · subst z
    have hp₀ : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    simp [hp₀]
  · have hg := geom_sum_mul z p
    rw [hz,sub_self,mul_eq_zero] at hg
    simp [he, hg.resolve_right (sub_ne_zero.mpr he)]

lemma expansion {G : Type*} [Monoid G] (χ : G →* ℂ) (hχ : InjF χ)
    (x : G) {n : ℕ} (hn : 0<n) (hx : x^n=1) :
    (if orderOf x=n then (1:ℂ) else 0) =
    ∑ a : Digits n, (coeff a : ℂ) * χ x ^ frequency a := by
  classical
  have hfactor (p : P n) : (χ x ^ (n/p.val)) ^ p.val = 1 := by
    rw [← pow_mul,Nat.div_mul_cancel (dvdF p.property),← map_pow,hx,map_one]
  have hl (p : P n) : (∑ j : Fin p.val, (weight p.val j.val : ℂ) *
      (χ x ^ (n/p.val))^j.val) = (if χ x^(n/p.val)=1 then 0 else 1) :=
    local_sum (primeF p.property) _ (hfactor p)
  have he (a : Digits n) : (coeff a : ℂ) * χ x ^ frequency a =
      ∏ p, ((weight p.val (a p).val : ℂ) * (χ x^(n/p.val))^(a p).val) := by
    simp only [coeff,frequency,Rat.cast_prod,Finset.prod_mul_distrib,← pow_mul, Finset.prod_pow_eq_pow_sum]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun (p : P n) (j : Fin p.val) =>
    (weight p.val j.val : ℂ)*(χ x^(n/p.val))^j.val)]
  simp_rw [hl]
  by_cases ho : orderOf x = n
  · rw [if_pos ho]
    symm
    apply Finset.prod_eq_one
    intro p _
    have hp := primeF p.property
    have ht : χ x^(n/p.val) ≠ 1 := by
      intro h
      rw [← map_pow] at h
      have hd := orderOf_dvd_of_pow_eq_one (hχ (h.trans χ.map_one.symm))
      rw [ho] at hd
      exact (Nat.div_lt_self hn hp.one_lt).not_ge
        (nLD (Nat.div_pos (nLD hn (dvdF p.property)) hp.pos) hd)
    simp [ht]
  · rw [if_neg ho]
    symm
    by_contra h
    apply ho
    apply orderOf_eq_of_pow_and_pow_div_prime hn hx
    intro q hq hqd hpow
    let p : P n := ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hqd,hn.ne'⟩⟩
    have hz : χ x^(n/p.val) = 1 := by rw [← map_pow,show p.val=q from rfl,hpow,map_one]
    exact h (Finset.prod_eq_zero (inU p) (if_pos hz))

def nonzeroDigits (n : ℕ) : Finset (Digits n) := Finset.univ.erase (zeroDigit n)

lemma sum_abs_nonzero {n : ℕ} (hn : 0<n) :
    ∑ a ∈ nonzeroDigits n, |coeff a| = density n * (2^n.primeFactors.card-1) := by
  have h := Finset.sum_erase_add Finset.univ (fun a : Digits n => |coeff a|)
    (inU (zeroDigit n))
  rw [sum_abs_coeff hn, coeff_zero hn, abs_of_nonneg (show 0 ≤ density n by unfold density; positivity)] at h
  unfold nonzeroDigits
  linarith

lemma finite_field_expansion (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∃ χ : MulChar F ℂ,
      (∀ a ∈ nonzeroDigits (fCd Fˣ), χ ^ frequency a ≠ 1) ∧
      ∀ z : F, z ≠ 0 →
      (if orderOf z = fCd Fˣ then (1:ℂ) else 0) =
        (density (fCd Fˣ) : ℂ) +
        ∑ a ∈ nonzeroDigits (fCd Fˣ), (coeff a : ℂ) * (χ ^ frequency a) z := by
  classical
  let n := fCd Fˣ
  have hn : 0<n := Fintype.card_pos
  let _ : NeZero n := ⟨hn.ne'⟩
  let e : Fˣ ≃* rootsOfUnity n ℂ := mulEquivOfCyclicCardEq
    ((nCf).trans (Complex.card_rootsOfUnity n).symm)
  let c : Fˣ →* ℂ := (Units.coeHom ℂ).comp ((rootsOfUnity n ℂ).subtype.comp e.toMonoidHom)
  have hc : InjF c := Units.val_injective.comp (Subtype.val_injective.comp e.injective)
  let χ := MulChar.ofUnitHom c.toHomUnits
  have he (x : Fˣ) (k : ℕ) : (χ^k) (x:F) = c x ^ k := by
    simp only [χ,MulChar.pow_apply_coe,MulChar.ofUnitHom_coe, MonoidHom.coe_toHomUnits]
  have hz₀ : frequency (zeroDigit n) = 0 := by simp [frequency,zeroDigit]
  refine ⟨χ,?_,?_⟩
  · intro a ha h
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have ho : orderOf g = n := (orderOf_eq_card_of_forall_mem_zpowers hg).trans nCf
    have hh : c g ^ frequency a = 1 := by rw [← he, h, MulChar.one_apply_coe]
    have hd := orderOf_dvd_of_pow_eq_one (hc (by rw [map_pow,hh,map_one] : c (g^frequency a)=c 1))
    rw [ho] at hd
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    exact (Finset.mem_erase.mp ha).1 (frequency_injective hn (by change (frequency a : ZMod n) = (frequency (zeroDigit n) : ZMod n); simpa [hz₀] using hzero))
  · intro z hz
    let u := uM z hz
    have hs := expansion c hc u hn (show u^n=1 from pow_card_eq_one)
    rw [← Finset.add_sum_erase _ _ (inU (zeroDigit n)), coeff_zero hn, hz₀, pow_zero, mul_one] at hs
    change (if orderOf (u:F) = n then (1:ℂ) else 0) = (density n : ℂ) + _
    rw [orderOf_units]
    simpa only [nonzeroDigits,he,show z=(u:F) from rfl] using hs

end SunRamanujan

namespace SunBridge
open Finset SunRamanujan

lemma empty_size {F : Type*} [Field F] [Fintype F] [DecidableEq F] (X Y : Finset F)
    (hX : 0∉X) (hY : 0∉Y) (he : SunEdges.hits (fCd Fˣ) X Y=0) :
    sqR ((X.card:ℝ)*Y.card) ≤ 1+
        ((2:ℝ)^(fCd Fˣ).primeFactors.card-1)*sqR (fCd F) := by
  let n := fCd Fˣ
  have hn : 0<n := Fintype.card_pos
  obtain ⟨χ,hnon,hexp⟩ := finite_field_expansion F
  have hc : 0 < density n := div_pos (by exact_mod_cast Nat.totient_pos.mpr hn) (by exact_mod_cast hn)
  have hexp' (z:F) (hz:z≠0) : (if orderOf z=n then (1:ℂ) else 0) =
      ((density n : ℝ):ℂ) + ∑ a ∈ nonzeroDigits n, (coeff a:ℂ)*(χ^frequency a) z := by
    simpa only [Complex.ofReal_ratCast] using hexp z hz
  have H := SunEdges.empty_rectangle (nonzeroDigits n) (fun a => χ^frequency a)
      (density n : ℝ) (by exact_mod_cast hc) (fun a => (coeff a:ℂ)) n hn.ne' hnon hexp' X Y hX hY he
  have mass : (∑ a ∈ nonzeroDigits n, ‖(coeff a : ℂ)‖) =
      (density n : ℝ)*((2:ℝ)^n.primeFactors.card-1) := by
    simp only [Complex.norm_ratCast]
    exact_mod_cast sum_abs_nonzero hn
  rw [mass,mul_div_cancel_left₀ _ (show (density n : ℝ) ≠ 0 by exact_mod_cast hc.ne')] at H
  exact H
end SunBridge

namespace SunGraph
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def graph (F : Type*) [Field F] [Fintype F] [DecidableEq F] : SimpleGraph Fˣ where
  Adj x y := x ≠ y ∧ IsPrimitiveRoot ((x : F)*(y : F)+1) (fCd Fˣ)
  symm := ⟨by intro x y h; exact ⟨h.1.symm,by simpa only [mul_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance : DecidableRel (graph F).Adj := Classical.decRel _

lemma degree_lower (x : Fˣ) (hn : 2 < fCd Fˣ) :
    (fCd Fˣ).totient ≤ (graph F).degree x + 1 := by
  classical
  let n := fCd Fˣ
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hg' : IsPrimitiveRoot (g:F) n := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    simpa only [orderOf_units,n,nCf] using hg
  let T := primitiveRoots n F
  have hroot (w : T) : IsPrimitiveRoot (w:F) n :=
    (mem_primitiveRoots (by dsimp [n]; omega) : _ ↔ _).mp w.property
  have notneg (w : T) : (w:F)-1 ≠ 0 := by
    intro he
    have eq : (w:F) = 1 := by linear_combination he
    exact (hroot w).pow_ne_one_of_pos_of_lt (by decide : (2:ℕ)≠0) hn (by rw [eq]; ring)
  let f (w : T) : Fˣ := uM ((w:F)-1) (notneg w) / x
  have invert (w : T) : (x:F)*(f w:F)+1 = (w:F) := by
    simp only [f,Units.val_div_eq_div_val,Units.val_mk0]
    field_simp; ring
  have inject : InjF f := by
    intro a b eq
    exact Subtype.ext <| (invert a).symm.trans ((congrArg (fun y : Fˣ => (x:F)*(y:F)+1) eq).trans (invert b))
  have inc : T.attach.image f ⊆ insert x ((graph F).neighborFinset x) := by
    intro y hy
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    by_cases eq : x=f w
    · simp [← eq]
    · apply mem_insert_of_mem
      rw [SimpleGraph.mem_neighborFinset]
      exact ⟨eq,by rw [invert]; exact hroot w⟩
  have H := Finset.card_le_card inc
  rw [card_image_of_injective _ inject,card_attach,card_insert_of_notMem (by simp),
    SimpleGraph.card_neighborFinset_eq_degree] at H
  simpa [T,hg'.card_primitiveRoots,n] using H
end SunGraph

namespace SunExpansion
open Finset SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

/-- Two large disjoint vertex sets must have a crossing edge. -/
def crosses (M : ℕ) : Prop := ∀ A B : Finset V, Disjoint A B → M < A.card → M < B.card →
    ∃ a∈A, ∃ b∈B, G.Adj a b

lemma independent_bound {M : ℕ} (he : crosses G M) (S : Finset V)
    (hi : G.IsIndepSet (S : Set V)) : S.card ≤ 2*M+1 := by
  classical
  by_contra! hs
  obtain ⟨A,hAS,hA⟩ := Finset.exists_subset_card_eq (s := S) (show M+1 ≤ S.card by omega)
  have hB : (S \ A).card = S.card-A.card := card_sdiff_of_subset hAS
  have hd : Disjoint A (S \ A) := disjoint_sdiff_self_right
  obtain ⟨a,ha,b,hb,hab⟩ := he A _ hd (by omega) (by omega)
  exact hi (hAS ha) (mem_sdiff.mp hb).1 hab.ne hab

variable [Fintype V] [DecidableRel G.Adj]

lemma connected_after {M k : ℕ} (he : crosses G M)
    (hdegree : ∀ v, M+k ≤ G.degree v+1) (T : Set V) (hT : T.ncard < k) :
    (G.induce Tᶜ).Preconnected := by
  classical
  intro x y
  by_contra bad
  let closed (v : V) := insert v (G.neighborFinset v) \ T.toFinset
  have large (v : V) : M < (closed v).card := by
    have ratio := Finset.card_le_card_sdiff_add_card (s := insert v (G.neighborFinset v)) (t := T.toFinset)
    have hv := hdegree v
    rw [card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree] at ratio
    have ht' : T.toFinset.card = T.ncard := (Set.ncard_eq_toFinset_card' T).symm
    change M < ((insert v (G.neighborFinset v)) \ T.toFinset).card
    omega
  have outside {v a : V} (ha : a ∈ closed v) : a ∈ Tᶜ := by
    simpa using (mem_sdiff.mp ha).2
  have near (v : ↥(Tᶜ : Set V)) {a : V} (ha : a ∈ closed v.val) :
      (G.induce Tᶜ).Reachable v ⟨a,outside ha⟩ := by
    rcases mem_insert.mp (mem_sdiff.mp ha).1 with rfl | h
    · exact Reachable.refl _
    · exact (show (G.induce Tᶜ).Adj v ⟨a,outside ha⟩ from
        (G.mem_neighborFinset v.val a).mp h).reachable
  have hd : Disjoint (closed x.val) (closed y.val) := by
    rw [Finset.disjoint_left]; intro a ha hb
    exact bad ((near x ha).trans (near y hb).symm)
  obtain ⟨a,ha,b,hb,hab⟩ := he _ _ hd (large _) (large _)
  exact bad ((near x ha).trans ((show (G.induce Tᶜ).Adj ⟨a,outside ha⟩ ⟨b,outside hb⟩ from hab).reachable.trans
    (near y hb).symm))
end SunExpansion

namespace SunFieldGraph
open Finset
variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]
noncomputable def budget : ℝ :=
  1+((2:ℝ)^(fCd Fˣ).primeFactors.card-1)*sqR (fCd F)

lemma crossing : SunExpansion.crosses (SunGraph.graph F) ⌊budget F⌋₊ := by
  classical
  intro A B hdis hA hB
  by_contra! noedge
  let emb : Fˣ ↪ F := ⟨Units.val,Units.val_injective⟩
  let X := A.map emb
  let Y := B.map emb
  have nz (U : Finset Fˣ) : (0:F)∉U.map emb := by
    intro mem
    obtain ⟨u,_,hu⟩ := mem_map.mp mem
    exact u.ne_zero hu
  have he : SunEdges.hits (fCd Fˣ) X Y = 0 := by
    unfold SunEdges.hits
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro y hy gen
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    have ne : a≠b := by rintro rfl; exact (Finset.disjoint_left.mp hdis ha hb)
    exact noedge a ha b hb ⟨ne, IsPrimitiveRoot.iff_orderOf.mpr gen⟩
  have H := SunBridge.empty_size X Y (nz A) (nz B) he
  change sqR ((X.card:ℝ)*Y.card) ≤ budget F at H
  have h0 : 0≤budget F := by
    dsimp [budget]
    have h : 1≤(2:ℝ)^(fCd Fˣ).primeFactors.card := one_le_pow₀ (by norm_num)
    positivity
  have ha := Nat.lt_of_floor_lt hA
  have hb := Nat.lt_of_floor_lt hB
  have bigger : budget F * budget F < (A.card:ℝ)*B.card :=
    (mul_le_mul_of_nonneg_right ha.le h0).trans_lt (mul_lt_mul_of_pos_left hb (h0.trans_lt ha))
  simp only [X,Y,card_map] at H
  have hs := Real.sq_sqrt (show 0≤(A.card:ℝ)*B.card by positivity)
  nlinarith [sq_le_sq' (by linarith [sqN ((A.card:ℝ)*B.card)]) H]

lemma parameters (hn : 2 < fCd Fˣ)
    (hnum : 3*⌊budget F⌋₊+1 ≤ (fCd Fˣ).totient) :
    (∀ S : Finset Fˣ, (SunGraph.graph F).IsIndepSet (S:Set Fˣ) →
       S.card ≤ 2*⌊budget F⌋₊+1) ∧
    (∀ T : Set Fˣ, T.ncard < 2*⌊budget F⌋₊+1 →
       ((SunGraph.graph F).induce Tᶜ).Preconnected) := by
  constructor
  · exact SunExpansion.independent_bound _ (crossing F)
  · apply SunExpansion.connected_after _ (crossing F)
    intro v
    have H := SunGraph.degree_lower v hn
    omega
end SunFieldGraph

namespace SunHamilton
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {a a' b b' : V}

/-- If two attachment successors are adjacent, an external ear reroutes a cycle
through all the original vertices and strictly increases its length. -/
lemma successor_chord_extends
    (aa : G.Adj a a') (bb : G.Adj b b') (p : G.Walk a' b) (q : G.Walk b' a)
    (hc : (Walk.cons aa (p.append (Walk.cons bb q))).IsCycle)
    (ear : G.Walk a b) (he : ear.IsPath) (hl : 1 < ear.length)
    (outside : ∀ x ∈ ear.support, x ∈ p.support ∨ x ∈ q.support → x = a ∨ x = b)
    (chord : G.Adj a' b') :
    ∃ c : G.Walk b b, c.IsCycle ∧
      (Walk.cons aa (p.append (Walk.cons bb q))).length < c.length ∧
      ∀ x ∈ (Walk.cons aa (p.append (Walk.cons bb q))).support, x ∈ c.support := by
  let r := p.reverse.append (Walk.cons chord q)
  have old : (p.support ++ q.support).Nodup := by
    have h := ((Walk.cons_isCycle_iff _ _).mp hc).1.support_nodup
    simpa [Walk.support_append] using h
  obtain ⟨hp,hq,hd⟩ := List.nodup_append'.mp old
  have rs : r.support = p.support.reverse ++ q.support := by simp [r, Walk.support_append]
  have hr : r.IsPath := by
    rw [Walk.isPath_def, rs, List.nodup_append']
    exact ⟨by simpa using hp, hq, fun x hx hy => hd (by simpa using hx) hy⟩
  have source_avoided {v w : V} {t : G.Walk v w} (ht : t.IsPath) : v ∉ t.support.tail := by
    have H := ht.support_nodup
    rw [← t.cons_tail_support, List.nodup_cons] at H
    exact H.1
  refine ⟨r.append ear, hr.isCycle_append he ?_ (inR hl), ?_, ?_⟩
  · intro x hx hy
    have hx' := lMT hx
    have hy' := lMT hy
    rw [rs] at hx'
    have both : x ∈ p.support ∨ x ∈ q.support := by simpa using hx'
    rcases outside x hy' both with rfl | rfl
    · exact source_avoided he hy
    · exact source_avoided hr hx
  · simp [r]; omega
  · intro x hx
    apply Walk.support_subset_support_append_left r ear
    rw [rs, lMA, List.mem_reverse]
    simp [Walk.support_append] at hx
    rcases hx with rfl | h | h
    · exact inR q.end_mem_support
    · exact inL h
    · exact inR h
/-- An external ear replaces one edge when its endpoints are consecutive. -/
lemma edge_ear_extends (aa : G.Adj a a') (p : G.Walk a' a)
    (hc : (Walk.cons aa p).IsCycle) (ear : G.Walk a a') (he : ear.IsPath)
    (hl : 1 < ear.length) (outside : ∀ x ∈ ear.support, x ∈ p.support → x = a ∨ x = a') :
    (p.append ear).IsCycle ∧ (Walk.cons aa p).length < (p.append ear).length ∧
      ∀ x ∈ (Walk.cons aa p).support, x ∈ (p.append ear).support := by
  have hp := ((Walk.cons_isCycle_iff _ _).mp hc).1
  have avoid {v w : V} {t : G.Walk v w} (ht : t.IsPath) : v ∉ t.support.tail := by
    have H := ht.support_nodup
    rw [← t.cons_tail_support, List.nodup_cons] at H
    exact H.1
  refine ⟨hp.isCycle_append he ?_ (inR hl), by simp; omega, ?_⟩
  · intro x hx hy
    rcases outside x (lMT hy) (lMT hx) with rfl | rfl
    · exact avoid he hy
    · exact avoid hp hx
  · intro x hx
    apply Walk.support_subset_support_append_left p ear
    rcases List.mem_cons.mp hx with rfl | hx
    · exact p.end_mem_support
    · exact hx

/-- The successors of two distinct attachments of one exterior component
cannot be adjacent on a longest cycle, given the exterior connecting ear. -/
lemma longest_successors_nonadjacent
    (aa : G.Adj a a') (bb : G.Adj b b') (p : G.Walk a' b) (q : G.Walk b' a)
    (hc : (Walk.cons aa (p.append (Walk.cons bb q))).IsCycle)
    (maximal : ∀ (v : V) (w : G.Walk v v), w.IsCycle →
      w.length ≤ (Walk.cons aa (p.append (Walk.cons bb q))).length)
    (ear : G.Walk a b) (he : ear.IsPath) (hl : 1 < ear.length)
    (outside : ∀ x ∈ ear.support, x ∈ p.support ∨ x ∈ q.support → x = a ∨ x = b) :
    ¬ G.Adj a' b' := by
  intro chord
  obtain ⟨c,hc',hlen,_⟩ := successor_chord_extends aa bb p q hc ear he hl outside chord
  exact (not_lt_of_ge (maximal _ c hc')) hlen

/-- Consecutive vertices of a longest cycle cannot be joined by an external ear. -/
lemma longest_no_consecutive_ear (aa : G.Adj a a') (p : G.Walk a' a)
    (hc : (Walk.cons aa p).IsCycle)
    (maximal : ∀ (v : V) (w : G.Walk v v), w.IsCycle → w.length ≤ (Walk.cons aa p).length)
    (ear : G.Walk a a') (he : ear.IsPath) (hl : 1 < ear.length)
    (outside : ∀ x ∈ ear.support, x ∈ p.support → x = a ∨ x = a') : False := by
  obtain ⟨hcy,hlt,_⟩ := edge_ear_extends aa p hc ear he hl outside
  exact (not_lt_of_ge (maximal _ _ hcy)) hlt

end SunHamilton

namespace SunHamilton
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {S : Set V}

/-- Deleting fewer than k vertices leaves the induced graph preconnected. -/
def survivesDeletion (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ T : Set V, T.ncard < k → (G.induce Tᶜ).Preconnected

/-- Vertices of S with a neighbor in a given component of the complement. -/
def attachments (C : (G.induce Sᶜ).ConnectedComponent) : Set V :=
  {v | v ∈ S ∧ ∃ x : ↥(Sᶜ : Set V), x ∈ C.supp ∧ G.Adj v x}

private theorem closed_walk {W : Type*} {H : SimpleGraph W} {P : W → Prop}
    (step : ∀ x y, H.Adj x y → P x → P y) {x y : W} (p : H.Walk x y) :
    P x → P y := by
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun hx => ih (step _ _ h hx)

/-- Deleting the attachment set separates its exterior component from any
unattached vertex of S. This applies to arbitrary vertex sets S. -/
lemma card_attachments_or_full {k : ℕ} (hk : survivesDeletion G k)
    (C : (G.induce Sᶜ).ConnectedComponent) :
    k ≤ (attachments C).ncard ∨ S ⊆ attachments C := by
  classical
  by_contra! bad
  obtain ⟨v,hv,hn⟩ := Set.not_subset.mp bad.2
  let T := attachments C
  obtain ⟨x,hx⟩ := C.nonempty_supp
  have xT : x.val ∉ T := fun h => x.property h.1
  let P : ↥(Tᶜ : Set V) → Prop := fun y => ∃ h : y.val ∈ Sᶜ, (⟨y.val,h⟩ : ↥(Sᶜ : Set V)) ∈ C.supp
  have step (y z : ↥(Tᶜ : Set V)) (hyz : (G.induce Tᶜ).Adj y z) : P y → P z := by
    change G.Adj y.val z.val at hyz
    rintro ⟨hy,hC⟩
    have hz : z.val ∉ S := by
      intro h
      exact z.property ⟨h, ⟨⟨y.val,hy⟩,hC, hyz.symm⟩⟩
    exact ⟨hz, (C.mem_supp_congr_adj (v := ⟨y.val,hy⟩) (w := ⟨z.val,hz⟩) (show (G.induce Sᶜ).Adj ⟨y.val,hy⟩ ⟨z.val,hz⟩ from hyz)).mp hC⟩
  obtain ⟨p⟩ := hk T bad.1 ⟨x.val,xT⟩ ⟨v,hn⟩
  obtain ⟨h,_⟩ := closed_walk step p (show P ⟨x.val,xT⟩ from ⟨x.property,hx⟩)
  exact h hv

/-- Two distinct attachments are connected by a simple ear whose internal
vertices are outside S, even if they have the same exterior neighbor. -/
lemma ear_of_attachments (C : (G.induce Sᶜ).ConnectedComponent) {a b : V}
    (ha : a ∈ attachments C) (hb : b ∈ attachments C) (hab : a ≠ b) :
    ∃ p : G.Walk a b, p.IsPath ∧ 1 < p.length ∧
      ∀ x ∈ p.support, x ∈ S → x = a ∨ x = b := by
  obtain ⟨aS,x,hx,hax⟩ := ha
  obtain ⟨bS,y,hy,hby⟩ := hb
  have hxy : (G.induce Sᶜ).Reachable x y :=
    ConnectedComponent.exact ((C.mem_supp_iff _).mp hx |>.trans ((C.mem_supp_iff _).mp hy).symm)
  obtain ⟨t,ht⟩ := hxy.exists_isPath
  let f := Embedding.induce (G := G) Sᶜ
  let s : G.Walk x.val y.val := t.map f.toHom
  have hs : s.IsPath := (Walk.isPath_map_iff_of_injective (f := f.toHom) (p := t) f.injective).mpr ht
  have out (v : V) (hv : v ∈ s.support) : v ∉ S := by
    rw [show s.support = t.support.map f from Walk.support_map _ _] at hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact u.property
  let p := (Walk.cons hax s).concat hby.symm
  refine ⟨p, ?_, ?_, ?_⟩
  · apply (Walk.concat_isPath_iff _).mpr
    refine ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hs,fun h => out _ h aS⟩, ?_⟩
    exact fun h => (List.mem_cons.mp h).elim hab.symm (fun h => out _ h bS)
  · dsimp only [p]; rw [Walk.length_concat, Walk.length_cons]; omega
  · intro z hz hzS
    dsimp only [p] at hz
    rw [Walk.support_concat, Walk.support_cons] at hz
    simp only [lMA, List.mem_cons] at hz
    grind

/-- Every exterior component of a longest cycle has at least k attachments.
If every cycle vertex were an attachment, its first edge would admit an exterior ear. -/
lemma longest_cycle_attachment_bound {k : ℕ} (hk : survivesDeletion G k)
    {v : V} (w : G.Walk v v) (hc : w.IsCycle)
    (hm : ∀ (z : V) (u : G.Walk z z), u.IsCycle → u.length ≤ w.length)
    (C : (G.induce {x | x ∈ w.support}ᶜ).ConnectedComponent) :
    k ≤ (attachments C).ncard := by
  rcases card_attachments_or_full hk C with h | h
  · exact h
  cases w with
  | nil => exact (Walk.not_isCycle_nil hc).elim
  | cons aa p =>
    have ha := h (show v ∈ (Walk.cons aa p).support from (Walk.cons aa p).start_mem_support)
    have hb := h (show _ ∈ (Walk.cons aa p).support from lMC _ p.start_mem_support)
    obtain ⟨ear,he,hl,hout⟩ := ear_of_attachments C ha hb aa.ne
    exact False.elim (longest_no_consecutive_ear aa p hc hm ear he hl
      (fun x hx hxp => hout x hx (lMC _ hxp)))

end SunHamilton

namespace SunHamilton
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {v a b : V}

private theorem root_at_first (c : G.Walk a a) (hc : c.IsCycle)
    (ab : G.Adj a b) (hd : (⟨⟨a,b⟩,ab⟩ : G.Dart) ∈ c.darts) :
    ∃ tail : G.Walk b a, c = Walk.cons ab tail := by
  cases c with
  | nil => exact (Walk.not_isCycle_nil hc).elim
  | cons h t =>
    have H := hc.nodup_dropLast_support
    rw [← Walk.map_fst_darts] at H
    have eq := List.inj_on_of_nodup_map H lMS hd rfl
    have he := congrArg (fun D : G.Dart => D.snd) eq
    subst_vars
    exact ⟨_, rfl⟩

/-- Rotating at either of two darts splits a simple cycle into its two intervening arcs. -/
lemma two_dart_arcs [DecidableEq V] (w : G.Walk v v) (hc : w.IsCycle)
    (d e : G.Dart) (hd : d ∈ w.darts) (he : e ∈ w.darts) (hne : d.fst ≠ e.fst) :
    ∃ (p : G.Walk d.snd e.fst) (q : G.Walk e.snd d.fst),
      w.rotate d.fst (w.dart_fst_mem_support_of_mem_darts hd) =
        Walk.cons d.adj (p.append (Walk.cons e.adj q)) := by
  let s := w.rotate d.fst (w.dart_fst_mem_support_of_mem_darts hd)
  have mem (x : G.Dart) : x ∈ s.darts ↔ x ∈ w.darts := (w.rotate_darts _ _).mem_iff
  obtain ⟨t,ht⟩ := root_at_first s (hc.rotate _) d.adj ((mem d).mpr hd)
  have he' := (mem e).mpr he
  rw [ht, Walk.darts_cons, List.mem_cons] at he'
  rcases he' with h | h
  · exact (hne (congrArg (fun D : G.Dart => D.fst) h).symm).elim
  obtain ⟨p,q,hpq⟩ := (Walk.isSubwalk_toWalk_adj_iff_mem_darts t).mpr h
  refine ⟨p,q,?_⟩
  change s = _
  rw [ht,hpq,← Walk.append_assoc]
  rfl

section Longest
variable [DecidableEq V] (w : G.Walk v v) (hc : w.IsCycle)
  (hm : ∀ (z : V) (u : G.Walk z z), u.IsCycle → u.length ≤ w.length)
  (C : (G.induce {x | x ∈ w.support}ᶜ).ConnectedComponent)

include hc hm
lemma successor_not_attachment (d : G.Dart) (hd : d ∈ w.darts)
    (ha : d.fst ∈ attachments C) : d.snd ∉ attachments C := by
  intro hb
  obtain ⟨ear,he,hl,hout⟩ := ear_of_attachments C ha hb d.adj.ne
  let s := w.rotate d.fst ha.1
  obtain ⟨p,hp⟩ := root_at_first s (hc.rotate _) d.adj ((w.rotate_darts _ _).mem_iff.mpr hd)
  apply longest_no_consecutive_ear d.adj p (hp ▸ hc.rotate _) _ ear he hl
  · intro x hx hxp
    apply hout _ hx
    apply (w.mem_support_rotate_iff _ _).mp
    rw [show w.rotate d.fst ha.1 = _ from hp]
    exact lMC _ hxp
  · intro z u hu
    rw [← hp]
    simpa [s] using hm z u hu

lemma successor_pair_nonadjacent (d e : G.Dart) (hd : d ∈ w.darts) (he : e ∈ w.darts)
    (ha : d.fst ∈ attachments C) (hb : e.fst ∈ attachments C) (hne : d.fst ≠ e.fst) :
    ¬ G.Adj d.snd e.snd := by
  obtain ⟨p,q,hs⟩ := two_dart_arcs w hc d e hd he hne
  obtain ⟨ear,he',hl,hout⟩ := ear_of_attachments C ha hb hne
  apply longest_successors_nonadjacent d.adj e.adj p q (hs ▸ hc.rotate _) _ ear he' hl
  · intro x hx hxp
    apply hout _ hx
    apply (w.mem_support_rotate_iff _ _).mp
    rw [hs]
    simp [Walk.support_append]
    tauto
  · intro z u hu
    rw [← hs, Walk.length_rotate]
    exact hm z u hu

include C
/-- A nonspanning longest cycle forces an independent set of at least k+1 vertices. -/
lemma indepNum_gt_of_external [Fintype V] {k : ℕ} (hk : survivesDeletion G k) :
    k < G.indepNum := by
  classical
  have starting (x : V) (hx : x ∈ w.support) : ∃ d ∈ w.darts, d.fst = x := by
    have h : x ∈ w.support.dropLast := by
      by_cases hv : x = v
      · rw [hv, ← w.support_dropLast hc.not_nil]
        exact w.dropLast.start_mem_support
      · rw [← w.map_fst_darts_append, lMA, List.mem_singleton] at hx
        rw [← w.map_fst_darts]
        exact hx.resolve_right hv
    rw [← w.map_fst_darts, List.mem_map] at h
    exact h
  have dart_exists (a : attachments C) := starting a.val a.property.1
  choose d hd hfst using dart_exists
  let f (x : attachments C) := (d x).snd
  have hinj : InjF f := by
    intro x y h
    have H := hc.2
    rw [← w.map_snd_darts] at H
    have eq := List.inj_on_of_nodup_map H (hd x) (hd y) h
    exact Subtype.ext ((hfst x).symm.trans (eq ▸ hfst y))
  let T := Finset.univ.image f
  obtain ⟨x,hx⟩ := C.nonempty_supp
  have inS (z : attachments C) : f z ∈ w.support := w.dart_snd_mem_support_of_mem_darts (hd z)
  have xT : x.val ∉ T := by
    intro h
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp h
    exact x.property (hz ▸ inS z)
  have nonadj (z : attachments C) : ¬ G.Adj x.val (f z) := by
    intro h
    have hA := z.property
    rw [← hfst z] at hA
    exact successor_not_attachment w hc hm C _ (hd z) hA ⟨inS z,x,hx,h.symm⟩
  have pairwise (i j : attachments C) (h : f i ≠ f j) : ¬ G.Adj (f i) (f j) := by
    apply successor_pair_nonadjacent w hc hm C _ _ (hd i) (hd j)
    · rw [hfst i]; exact i.property
    · rw [hfst j]; exact j.property
    · rw [hfst i, hfst j]
      exact fun e => h (congrArg f (Subtype.ext e))
  have indep : G.IsIndepSet (insert x.val T : Finset V) := by
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl | hu <;> rcases Finset.mem_insert.mp hv with rfl | hv
    · exact (huv rfl).elim
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      exact nonadj j
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      exact fun h => nonadj i h.symm
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      exact pairwise i j huv
  have lower := indep.card_le_indepNum
  rw [Finset.card_insert_of_notMem xT, show T.card = fCd (attachments C) from
    (Finset.card_image_of_injective _ hinj).trans Finset.card_univ] at lower
  have count := longest_cycle_attachment_bound hk w hc hm C
  rw [← Nat.card_coe_set_eq, nCf] at count
  omega

end Longest
private theorem exists_cycle_of_survives [Fintype V] {k : ℕ}
    (hcard : 2 < fCd V) (h2 : 2 ≤ k) (hk : survivesDeletion G k) :
    ∃ (z : V) (w : G.Walk z z), w.IsCycle := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_contra! h
  have pre : G.Preconnected := by
    intro x y
    have hh := hk ∅ (by simp; omega) ⟨x,by simp⟩ ⟨y, by simp⟩
    exact hh.map (Embedding.induce (G := G) _).toHom
  have tree : G.IsTree := ⟨⟨pre⟩, fun _ w => h _ w⟩
  obtain ⟨x,hx⟩ := tree.exists_vert_degree_one_of_nontrivial
  obtain ⟨y,hxy,unique⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
  have third : ∃ z : V, z ≠ x ∧ z ≠ y := by
    obtain ⟨i,j,l,hij,hil,hjl⟩ := Fintype.two_lt_card_iff.mp hcard
    by_contra! no
    have ni := no i
    have nj := no j
    have nl := no l
    by_cases i = x <;> by_cases j = x <;> by_cases l = x <;> grind
  obtain ⟨z,hzx,hzy⟩ := third
  let T : Set V := {y}
  have xT : x ∈ Tᶜ := hxy.ne
  have zT : z ∈ Tᶜ := hzy
  obtain ⟨t,ht⟩ := (hk T (by simp [T]; omega) ⟨x,xT⟩ ⟨z,zT⟩).nonempty_neighborSet_left
    (fun e => hzx (congrArg Subtype.val e).symm)
  exact t.property (show t.val = y from unique _ ht)

lemma chvatal_erdos [Fintype V] [DecidableEq V] {k : ℕ} (hcard : 2 < fCd V)
    (h2 : 2 ≤ k) (hk : survivesDeletion G k) (hi : G.indepNum ≤ k) : G.IsHamiltonian := by
  classical
  obtain ⟨a,c,hc⟩ := exists_cycle_of_survives hcard h2 hk
  let L : Set ℕ := {n | ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = n}
  have finite : L.Finite := Set.Finite.subset (Set.finite_le_nat G.edgeFinset.card)
    (fun n ⟨_,_,hw,hn⟩ => hn ▸ hw.isTrail.length_le_card_edgeFinset)
  obtain ⟨_,⟨⟨v,w,hw,rfl⟩,maximal⟩⟩ := finite.exists_maximal ⟨c.length,a,c,hc,rfl⟩
  have hm (z : V) (u : G.Walk z z) (hu : u.IsCycle) : u.length ≤ w.length := by
    have hh := maximal (show u.length ∈ L from ⟨z,u,hu,rfl⟩)
    omega
  have all (x : V) : x ∈ w.support := by
    by_contra hx
    let S : Set V := {y | y ∈ w.support}
    let C := (G.induce Sᶜ).connectedComponentMk ⟨x,hx⟩
    exact (not_lt_of_ge hi) (indepNum_gt_of_external w hw hm C hk)
  intro _
  refine ⟨v,w,hw,hw.isPath_tail.isHamiltonian_of_mem ?_⟩
  intro x
  rw [w.support_tail_of_not_nil hw.not_nil]
  rcases (w.mem_support_iff.mp (all x)) with rfl | h
  · exact w.end_mem_tail_support hw.not_nil
  · exact h

end SunHamilton
namespace SunFieldGraph
variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]
lemma hamiltonian (hn : 2 < fCd Fˣ)
    (hnum : 3*⌊budget F⌋₊+1 ≤ (fCd Fˣ).totient) :
    (SunGraph.graph F).IsHamiltonian := by
  classical
  obtain ⟨ind,conn⟩ := parameters F hn hnum
  have hW : 1 ≤ (2:ℝ)^(fCd Fˣ).primeFactors.card := one_le_pow₀ (by norm_num)
  have hB : 1 ≤ budget F := by
    unfold budget
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hW) (sqN _))
  have hM : 1 ≤ ⌊budget F⌋₊ := Nat.le_floor (by simpa using hB)
  apply SunHamilton.chvatal_erdos hn (k := 2*⌊budget F⌋₊+1) (by omega) conn
  obtain ⟨S,hS⟩ := (SunGraph.graph F).exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  exact ind S hS.isIndepSet
end SunFieldGraph

namespace SunHamilton
open SimpleGraph

/-- Index the vertices of a Hamiltonian graph in their order on a cycle. -/
lemma cycle_index {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hn : 1 < fCd V) (hG : G.IsHamiltonian) :
    ∃ a : Fin (fCd V) ≃ V, ∀ i : Fin (fCd V),
      G.Adj (a i) (a ⟨(i.val + 1) % fCd V, nMT _ (by omega)⟩) := by
  obtain ⟨v,w,hw⟩ := hG hn.ne'
  have hl := hw.length_eq
  let f (i : Fin (fCd V)) := w.getVert i.val
  have hinj : InjF f := by
    intro i j hij
    apply extF
    apply hw.isCycle.getVert_injOn' _ _ hij
    · change i.val ≤ w.length - 1
      have := i.isLt
      omega
    · change j.val ≤ w.length - 1
      have := j.isLt
      omega
  refine ⟨ofB f ((fBI f).mpr ⟨hinj,by simp⟩), ?_⟩
  intro i
  change G.Adj (w.getVert i.val) (w.getVert ((i.val + 1) % fCd V))
  have hi := i.isLt
  have ha := w.adj_getVert_succ (i := i.val) (by omega)
  by_cases h : i.val + 1 = fCd V
  · rw [h, Nat.mod_self, w.getVert_zero]
    rwa [h.trans hl.symm, w.getVert_length] at ha
  · rwa [nML (by omega)]

end SunHamilton

namespace SunGraph

lemma conjecture_of_hamiltonian (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : fCd F > 7) (hG : (graph F).IsHamiltonian) :
    let m := fCd F - 1
    ∃ a : Fin m ≃ Fˣ, ∀ i : Fin m,
      IsPrimitiveRoot
        ((a i : F) * (a ⟨(i.val + 1) % m, nMT _ (by omega)⟩ : F) + 1) m := by
  let P (n : ℕ) := ∃ a : Fin n ≃ Fˣ, ∀ i : Fin n, IsPrimitiveRoot
    ((a i : F) * (a ⟨(i.val + 1) % n, nMT _ (by have := i.isLt; omega)⟩ : F) + 1) n
  change P (fCd F - 1)
  rw [← Fintype.card_units]
  obtain ⟨a,ha⟩ := SunHamilton.cycle_index (graph F) (by rw [Fintype.card_units]; omega) hG
  exact ⟨a,fun i => (ha i).2⟩

end SunGraph

/-
Kernel-checkable batch replay for prime field orders, offset +1.

For a prime `q = 2d+1`, a certificate is `(q, A, r, ps)` where `ps` lists the primes dividing `q-1`.
The cycle `1, A, r, A/r, r^2, A/r^2, ...` has neighbour products `A` and `A*r` alternately, so it
suffices that `A` is a non-square, `r` generates the squares, and `A+1`, `A*r+1` are primitive
roots. The checker works on `ℕ` literals only. Primality of `q` follows from Lucas' criterion
applied to `A+1`, whose order is `q-1`.
-/

namespace SunBatchPrime

/-- Alternately traverse the subgroup generated by r and its coset A times that subgroup. -/
def vertex {G : Type*} [CommGroup G] (A r : G) {d : ℕ} (i : Fin (2*d)) : G :=
  if i.val % 2 = 0 then r ^ (i.val / 2) else A / r ^ (i.val / 2)

lemma cycle {F : Type*} [Field F] [Fintype Fˣ] {d : ℕ} (hd : 0 < d)
    (hc : fCd Fˣ = 2*d) (A r : Fˣ) (hr : IsPrimitiveRoot r d)
    (hcoset : ∀ k : ℕ, A ≠ r^k)
    (hA : IsPrimitiveRoot ((A : F) + 1) (2*d))
    (hB : IsPrimitiveRoot (((A*r : Fˣ) : F) + 1) (2*d)) :
    ∃ a : Fin (2*d) ≃ Fˣ, ∀ i : Fin (2*d),
      IsPrimitiveRoot ((a i : F) *
        (a ⟨(i.val + 1) % (2*d), nMT _ (by omega)⟩ : F) + 1) (2*d) := by
  have sep (i j : ℕ) : r^i ≠ A/r^j := by
    intro h
    exact hcoset (i+j) (by rw [pow_add]; rw [h]; simp)
  have inj : InjF (vertex A r (d := d)) := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    unfold vertex at h
    split at h <;> split at h
    · have := hr.pow_inj (by omega) (by omega) h
      exact extF (by omega)
    · exact (sep _ _ h).elim
    · exact (sep _ _ h.symm).elim
    · have he : r ^ (i.val / 2) = r ^ (j.val / 2) := by simpa using h
      have := hr.pow_inj (by omega) (by omega) he
      exact extF (by omega)
  let a := ofB (vertex A r (d := d))
    ((fBI _).mpr ⟨inj, by simp [hc]⟩)
  refine ⟨a, ?_⟩
  intro i
  let j : Fin (2*d) := ⟨(i.val+1)%(2*d), nMT _ (by omega)⟩
  change IsPrimitiveRoot (((vertex A r i : Fˣ) : F) * ((vertex A r j : Fˣ) : F) + 1) _
  rw [← Units.val_mul]
  have hi := i.isLt
  by_cases hlast : i.val+1 = 2*d
  · have hj : j.val = 0 := by simp [j, hlast]
    have ho : i.val % 2 ≠ 0 := by omega
    have he : i.val/2+1 = d := by omega
    have hpow : r^(i.val/2)*r=1 := by rw [← pow_succ, he]; exact hr.pow_eq_one
    have hprod : vertex A r i * vertex A r j = A*r := by
      simp [vertex, ho, hj]
      grind [div_eq_mul_inv, mul_eq_one_iff_inv_eq]
    rwa [hprod]
  · have hji : j.val=i.val+1 := nML (by omega)
    by_cases he : i.val%2=0
    · have ho : j.val%2≠0 := by omega
      have hdiv : j.val/2=i.val/2 := by omega
      have hp : vertex A r i * vertex A r j = A := by simp [vertex,he,ho,hdiv]
      rwa [hp]
    · have ho : j.val%2=0 := by omega
      have hdiv : j.val/2=i.val/2+1 := by omega
      have hp : vertex A r i * vertex A r j = A*r := by
        simp [vertex,he,ho,hdiv,pow_succ,← mul_assoc]
      rwa [hp]

/- Nat-level arithmetic -/

/-- Binary exponentiation; arguments are fuel, base, exponent, accumulator. -/
def powAux (q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f+1, b, e, acc =>
    if e = 0 then acc
    else powAux q f (b*b % q) (e/2) (if e % 2 = 1 then acc*b % q else acc)

lemma powAux_spec (q : ℕ) :
    ∀ f b e acc, e < 2^f → powAux q f b e acc % q = acc * b^e % q := by
  intro f
  induction f with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this
    simp [powAux]
  | succ f ih =>
    intro b e acc he
    unfold powAux
    by_cases h0 : e = 0
    · simp [h0]
    · rw [if_neg h0, ih _ _ _ (by rw [pow_succ] at he; omega)]
      change _ ≡ _ [MOD q]
      have hb : (b*b % q)^(e/2) ≡ b^(2*(e/2)) [MOD q] := by
        rw [pow_mul, pow_two]
        exact (Nat.mod_modEq _ _).pow _
      by_cases h1 : e % 2 = 1
      · rw [if_pos h1]
        have he2 : e = 2*(e/2) + 1 := by omega
        calc acc*b % q * (b*b % q)^(e/2) ≡ acc*b * b^(2*(e/2)) [MOD q] :=
              (Nat.mod_modEq _ _).mul hb
          _ = acc * b^(2*(e/2)+1) := by ring
          _ = acc * b^e := by rw [← he2]
      · rw [if_neg h1]
        have he2 : e = 2*(e/2) := by omega
        calc acc * (b*b % q)^(e/2) ≡ acc * b^(2*(e/2)) [MOD q] := (Nat.ModEq.refl _).mul hb
          _ = acc * b^e := by rw [← he2]

def powMod (a e q : ℕ) : ℕ := powAux q 64 a e 1 % q

lemma powMod_eq {a e q : ℕ} (he : e < 2^64) : powMod a e q = a^e % q := by
  rw [powMod, powAux_spec q 64 a e 1 he, one_mul]

lemma powMod_eq_one_iff {a e q : ℕ} (hq : 1 < q) (he : e < 2^64) :
    powMod a e q = 1 ↔ ((a : ℕ) : ZMod q)^e = 1 := by
  rw [powMod_eq he, ← Nat.cast_pow, ← nC1 (R := ZMod q), ZMod.natCast_eq_natCast_iff',
    nML hq]

/-- Trial division from `k` upwards; arguments are fuel and `k`. -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, k => if p < k*k then true else if p % k = 0 then false else noDiv p f (k+1)

lemma noDiv_sound (p : ℕ) :
    ∀ f k, noDiv p f k = true → ∀ m, k ≤ m → m*m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro k h; simp [noDiv] at h
  | succ f ih =>
    intro k h m hkm hmp hdvd
    unfold noDiv at h
    by_cases h1 : p < k*k
    · have := Nat.mul_le_mul hkm hkm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : p % k = 0
      · simp [h2] at h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
        · exact h2 (nMZ hdvd)
        · exact ih _ h m hlt hmp hdvd

def primeB (p : ℕ) : Bool := decide (2 ≤ p) && noDiv p p 2

lemma primeB_sound {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, bAT, decide_eq_true_eq] at h
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1, fun m hm hs =>
    noDiv_sound p p 2 h.2 m hm (Nat.le_sqrt.mp hs)⟩

/-- `x` has order `n` modulo `q`, tested on the primes in `ps`. -/
def orderB (q x n : ℕ) (ps : List ℕ) : Bool :=
  decide (powMod x n q = 1) &&
    ps.all (fun p => decide (n % p ≠ 0) || decide (powMod x (n/p) q ≠ 1))

/-- Certificate check for the prime `q`, coset representative `A`, generator of squares `r`,
and the list `ps` of all primes dividing `q-1`. -/
def check (q A r : ℕ) (ps : List ℕ) : Bool :=
  decide (3 < q) && decide (q < 2^64) && decide ((q-1) % 2 = 0) &&
    ps.all primeB && decide (ps.prod ^ 64 % (q-1) = 0) &&
    decide (powMod A ((q-1)/2) q ≠ 1) &&
    orderB q r ((q-1)/2) ps &&
    orderB q (A+1) (q-1) ps &&
    orderB q (A*r+1) (q-1) ps

/-- The conclusion: `q` is prime and the units of `ZMod q` have a cyclic ordering in which
every product of neighbours, plus one, is a primitive root. -/
def Good (q : ℕ) : Prop :=
  q.Prime ∧ ∃ h : 0 < q-1, ∃ a : Fin (q-1) ≃ (ZMod q)ˣ, ∀ i : Fin (q-1),
    IsPrimitiveRoot ((a i : ZMod q) *
      (a ⟨(i.val + 1) % (q-1), nMT _ h⟩ : ZMod q) + 1) (q-1)

lemma mem_of_prime_dvd {ps : List ℕ} {n p : ℕ} (hps : ∀ x ∈ ps, x.Prime)
    (hn : ps.prod ^ 64 % n = 0) (hp : p.Prime) (hpn : p ∣ n) : p ∈ ps := by
  have h1 : p ∣ ps.prod := hp.dvd_of_dvd_pow (hpn.trans (Nat.dvd_of_mod_eq_zero hn))
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).mp h1
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hps a ha)).mp hpa]

lemma orderB_sound {q x n : ℕ} {ps : List ℕ} (hq : 1 < q) (hn' : n < 2^64)
    (hps : ∀ p, p.Prime → p ∣ n → p ∈ ps) (h : orderB q x n ps = true) :
    ((x : ℕ) : ZMod q)^n = 1 ∧ ∀ p, p.Prime → p ∣ n → ((x : ℕ) : ZMod q)^(n/p) ≠ 1 := by
  simp only [orderB, bAT, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  refine ⟨(powMod_eq_one_iff hq hn').mp h.1, fun p hp hpn hx => ?_⟩
  rcases h.2 p (hps p hp hpn) with h1 | h1
  · exact h1 (nMZ hpn)
  · exact h1 ((powMod_eq_one_iff hq (lt_of_le_of_lt (Nat.div_le_self _ _) hn')).mpr hx)

lemma isPrimitiveRoot_of {M : Type*} [CommMonoid M] {x : M} {n : ℕ} (hn : 0 < n)
    (h : x^n = 1 ∧ ∀ p, p.Prime → p ∣ n → x^(n/p) ≠ 1) : IsPrimitiveRoot x n :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_of_pow_and_pow_div_prime hn h.1 h.2)

lemma check_sound {q A r : ℕ} {ps : List ℕ} (h : check q A r ps = true) : Good q := by
  simp only [check, bAT, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hq3, hq64⟩, heven⟩, hprime⟩, hprod⟩, hAd⟩, hr⟩, hA⟩, hB⟩ := h
  have hq1 : 1 < q := by omega
  obtain ⟨d, hd⟩ : ∃ d, q - 1 = 2*d := ⟨(q-1)/2, by omega⟩
  have hdpos : 0 < d := by omega
  have hdiv : (q-1)/2 = d := by omega
  rw [hdiv] at hAd hr
  have hps : ∀ p, p.Prime → p ∣ q-1 → p ∈ ps := fun p hp hpn =>
    mem_of_prime_dvd (fun x hx => primeB_sound (hprime x hx)) hprod hp hpn
  have hpsd : ∀ p, p.Prime → p ∣ d → p ∈ ps := fun p hp hpd =>
    hps p hp (hd ▸ Dvd.dvd.mul_left hpd 2)
  have oA := orderB_sound hq1 (by omega) hps hA
  have oB := orderB_sound hq1 (by omega) hps hB
  have or := orderB_sound hq1 (by omega) hpsd hr
  have hqp : q.Prime := lucas_primality q _ oA.1 oA.2
  refine ⟨hqp, by omega, ?_⟩
  have : Fact q.Prime := ⟨hqp⟩
  have hAd' : ((A : ℕ) : ZMod q)^d ≠ 1 := fun hx =>
    hAd ((powMod_eq_one_iff hq1 (by omega)).mpr hx)
  have hr0 : ((r : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    have := or.1
    rw [h0, zero_pow hdpos.ne'] at this
    exact zero_ne_one this
  have hA0 : ((A : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    have h2 := oA.2 2 Nat.prime_two (by omega)
    simp [h0] at h2
  let A' : (ZMod q)ˣ := uM _ hA0
  let r' : (ZMod q)ˣ := uM _ hr0
  have key : ∀ n, n = 2*d → ∀ h : 0 < n, ∃ a : Fin n ≃ (ZMod q)ˣ, ∀ i : Fin n,
      IsPrimitiveRoot ((a i : ZMod q) *
        (a ⟨(i.val + 1) % n, nMT _ h⟩ : ZMod q) + 1) n := by
    rintro n rfl _
    refine cycle hdpos ?_ A' r' ?_ ?_ ?_ ?_
    · rw [ZMod.card_units_eq_totient, Nat.totient_prime hqp, hd]
    · exact IsPrimitiveRoot.coe_units_iff.mp (isPrimitiveRoot_of hdpos or)
    · intro k he
      apply hAd'
      have : ((A : ℕ) : ZMod q) = ((r : ℕ) : ZMod q)^k := by
        have := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) he
        simpa [A', r'] using this
      rw [this, ← pow_mul, Nat.mul_comm, pow_mul, or.1, one_pow]
    · have := isPrimitiveRoot_of (x := ((A + 1 : ℕ) : ZMod q)) (n := q-1) (by omega) oA
      rw [hd] at this
      convert this using 1
      simp [A']
    · have := isPrimitiveRoot_of (x := ((A*r + 1 : ℕ) : ZMod q)) (n := q-1) (by omega) oB
      rw [hd] at this
      convert this using 1
      simp [A', r']
  exact key (q-1) hd (by omega)

/-- A batch of certificates `(q, A, r, ps)`. -/
abbrev CertTable := List (ℕ × ℕ × ℕ × List ℕ)

def checkAll (l : CertTable) : Bool :=
  l.all (fun c => check c.1 c.2.1 c.2.2.1 c.2.2.2)

lemma checkAll_sound (l : CertTable) (h : checkAll l = true := by decide +kernel) :
    ∀ q ∈ l.map (·.1), Good q := by
  intro q hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
  exact check_sound (List.all_eq_true.mp h c hc)

end SunBatchPrime

namespace SunBatchPrime

-- Each row stores the quotient of q - 1 by the product of its listed factors.
-- Recover q before passing the row to the same certificate checker.
-- The check requires a+1 to generate the units. Its square then generates
-- the subgroup of squares. Choose a so that a*(a+1)^2+1 is primitive too.
-- We retain the explicit tuple for 11. The checker still tests all three orders.
def unpackRow (u a : ℕ) (ps : List ℕ) := (u * ps.prod + 1, a, (a+1)^2, ps)

-- The letter identifies the common prefix. The final digit counts the remaining entries.
def rA1 (u a x : ℕ) :=
  unpackRow u a [2, x]

def rA2 (u a x y : ℕ) :=
  unpackRow u a [2, x, y]

def rA3 (u a x y z : ℕ) :=
  unpackRow u a [2, x, y, z]

def rB1 (u a x : ℕ) :=
  unpackRow u a [2, 3, x]

def rB2 (u a x y : ℕ) :=
  unpackRow u a [2, 3, x, y]

def rB3 (u a x y z : ℕ) :=
  unpackRow u a [2, 3, x, y, z]

def rB4 (u a x y z t : ℕ) :=
  unpackRow u a [2, 3, x, y, z, t]

def rC1 (u a x : ℕ) :=
  unpackRow u a [2, 3, 11, x]

def rC2 (u a x y : ℕ) :=
  unpackRow u a [2, 3, 11, x, y]

def rD1 (u a x : ℕ) :=
  unpackRow u a [2, 3, 13, x]

def rE1 (u a x : ℕ) :=
  unpackRow u a [2, 3, 5, x]

def rE2 (u a x y : ℕ) :=
  unpackRow u a [2, 3, 5, x, y]

def rE4 (u a x y z t : ℕ) :=
  unpackRow u a [2, 3, 5, x, y, z, t]

def rF1 (u a x : ℕ) :=
  unpackRow u a [2, 3, 5, 11, x]

def rF2 (u a x y : ℕ) :=
  unpackRow u a [2, 3, 5, 11, x, y]

def rG1 (u a x : ℕ) :=
  unpackRow u a [2, 3, 5, 13, x]

def rG2 (u a x y : ℕ) :=
  unpackRow u a [2, 3, 5, 13, x, y]

def rH1 (u a x : ℕ) :=
  unpackRow u a [2, 3, 5, 17, x]

def rI1 (u a x : ℕ) :=
  unpackRow u a [2, 3, 5, 7, x]

def rI2 (u a x y : ℕ) :=
  unpackRow u a [2, 3, 5, 7, x, y]

def rJ1 (u a x : ℕ) :=
  unpackRow u a [2, 3, 5, 7, 11, x]

def rJ2 (u a x y : ℕ) :=
  unpackRow u a [2, 3, 5, 7, 11, x, y]

def rJ3 (u a x y z : ℕ) :=
  unpackRow u a [2, 3, 5, 7, 11, x, y, z]

def rK1 (u a x : ℕ) :=
  unpackRow u a [2, 3, 5, 7, 13, x]

def rL1 (u a x : ℕ) :=
  unpackRow u a [2, 3, 7, x]

def rL2 (u a x y : ℕ) :=
  unpackRow u a [2, 3, 7, x, y]

def rM1 (u a x : ℕ) :=
  unpackRow u a [2, 3, 7, 11, x]

def rN1 (u a x : ℕ) :=
  unpackRow u a [2, 3, 7, 11, 13, x]

def rO2 (u a x y : ℕ) :=
  unpackRow u a [2, 5, x, y]

def rO3 (u a x y z : ℕ) :=
  unpackRow u a [2, 5, x, y, z]

-- Specialize the most frequent row constructors at their common multiplier.
-- The prefixes s, d and t indicate multipliers 1, 2 and 3 respectively.
abbrev sA2 := rA2 1
abbrev sB1 := rB1 1
abbrev dB1 := rB1 2
abbrev sB2 := rB2 1
abbrev sE1 := rE1 1
abbrev dE1 := rE1 2
abbrev tE1 := rE1 3
abbrev sE2 := rE2 1
abbrev sE4 := rE4 1
abbrev sF1 := rF1 1
abbrev sF2 := rF2 1
abbrev sG2 := rG2 1
abbrev sI1 := rI1 1
abbrev dI1 := rI1 2
abbrev tI1 := rI1 3
abbrev sI2 := rI2 1
abbrev dI2 := rI2 2
abbrev sJ2 := rJ2 1
abbrev sL1 := rL1 1
abbrev sL2 := rL2 1
abbrev sO2 := rO2 1

def certs0 : CertTable := [
  (11,6,3,[2,5]),
  (17,5,2,[2]),
  rA1 3 12 3,
  rA1 1 10 11,
  rA1 2 2 7,
  sB1 23 5,
  rA1 6 18 3,
  rA1 4 14 5,
  sB1 2 7,
  rA1 1 22 23,
  rA1 2 2 13,
  rA1 1 10 29,
  dB1 6 5,
  sB1 11 11,
  sA2 41 5 7,
  rA1 12 39 3,
  sB1 28 13,
  rA1 1 5 41,
  rA1 4 6 11,
  rA1 16 38 3,
  rA1 10 60 5,
  sB1 5 17,
  rA1 1 5 53,
  rA1 18 13 3,
  rA1 8 5 7,
  rB1 3 54 7,
  sA2 22 5 13,
  rA1 4 12 17,
  sB1 2 23,
  rA1 2 12 37,
  rB1 5 13 5,
  dB1 5 13,
  rA1 27 2 3,
  rA1 1 34 83,
  rA1 2 2 43,
  rA1 1 7 89,
  rB1 6 40 5,
  sA2 21 5 19,
  rA1 32 40 3,
  rA1 14 20 7,
  rB1 3 37 11,
  sE1 74 7,
  sB1 10 37,
  rA1 1 13 113,
  dB1 6 19,
  rA1 4 21 29,
  sA2 13 7 17,
  rB1 8 33 5,
  rA1 25 18 5,
  rA1 1 19 131,
  rA1 2 2 67,
  rB1 9 75 5,
  dB1 5 23,
  rA2 4 23 5 7,
  sB1 19 47,
  rA1 2 2 73,
  rB1 3 74 17,
  sA2 22 5 31,
  rB1 4 14 13,
  rA1 2 2 79,
  sE1 10 11,
  rB1 8 30 7,
  dB1 6 29,
  rA1 16 12 11,
  sB1 38 61,
  dB1 53 31,
  rB1 9 12 7,
  rB1 6 45 11,
  rA1 40 12 5,
  rB1 4 28 17,
  sA2 18 11 19,
  dE1 13 7,
  sA2 42 5 43,
  rA1 72 14 3,
  sB1 30 73,
  sA2 6 13 17,
  rA1 32 12 7,
  rB1 4 40 19,
  rA2 2 7 5 23,
  sL1 52 11,
  rA1 81 13 3,
  rA2 7 18 5 7,
  sB1 41 83,
  rA2 4 27 5 13,
  rB1 3 20 29,
  rB1 18 13 5,
  sL1 22 13,
  sE1 2 19,
  rA1 96 20 3,
  sA2 22 13 23,
  rB1 20 28 5,
  sB1 23 101,
  rB1 6 14 17,
  rA2 4 23 7 11,
  sB1 14 103,
  tE1 6 7,
  sB1 13 107,
  sA2 10 17 19,
  sA2 31 7 47,
  dE1 181 11]

def orders0 := certs0.map fstP

lemma good0 : ∀ q ∈ orders0, Good q :=
  checkAll_sound certs0

def certs1 : CertTable := [
  rB1 16 10 7,
  sA2 5 11 31,
  sE1 118 23,
  rA2 10 14 5 7,
  dB1 37 59,
  rB1 11 38 11,
  dB1 6 61,
  rB1 3 2 41,
  sA2 13 7 53,
  rB1 25 14 5,
  rB1 18 14 7,
  rA2 4 11 5 19,
  sB1 21 131,
  rB1 27 17 5,
  rA2 2 13 5 41,
  sB1 6 137,
  sA2 5 7 59,
  rB1 6 46 23,
  dB1 28 71,
  rC1 1 72 13,
  dB1 13 73,
  rA2 8 14 5 11,
  rB1 21 58 7,
  sB1 28 151,
  sO2 83 7 13,
  rB1 9 14 17,
  rB1 12 44 13,
  rA2 2 2 5 47,
  sA2 20 11 43,
  rA2 4 19 7 17,
  sL1 6 23,
  sA2 30 5 97,
  tE1 56 11,
  dB1 6 83,
  rB1 24 33 7,
  rA2 2 27 11 23,
  dE1 39 17,
  sA2 41 5 103,
  rB1 4 10 43,
  sB1 21 173,
  rE1 5 76 7,
  rA2 2 21 5 53,
  rB1 3 5 59,
  dB1 10 89,
  sB1 11 181,
  sA2 17 5 109,
  rL1 2 41 13,
  sA2 13 19 29,
  rB1 6 17 31,
  rC1 1 85 17,
  rB1 4 37 47,
  rA2 5 51 5 23,
  sA2 5 7 83,
  tE1 11 13,
  rA2 2 42 5 59,
  rB1 40 33 5,
  dB1 50 101,
  sA2 37 13 47,
  sE1 83 41,
  dB1 6 103,
  rB1 16 55 13,
  sA2 10 17 37,
  rA2 2 26 11 29,
  rB1 3 12 71,
  rA2 4 11 7 23,
  sE1 56 43,
  rA2 10 26 5 13,
  sL1 19 31,
  rE1 4 34 11,
  rD1 1 23 17,
  rA2 8 11 5 17,
  dE1 41 23,
  sB1 66 233,
  rB1 3 40 79,
  sA2 5 23 31,
  rL1 2 32 17,
  sB1 20 241,
  rA2 5 6 5 29,
  rB1 22 34 11,
  rE1 7 29 7,
  rA2 4 21 5 37,
  rD1 1 66 19,
  rB1 8 13 31,
  sA2 18 7 107,
  sA2 22 5 151,
  tE1 32 17,
  sB1 11 257,
  rB1 6 18 43,
  sA2 37 19 41,
  rB1 9 23 29,
  sA2 32 5 157,
  sB1 32 263,
  sA2 28 7 113,
  rL1 2 33 19,
  sA2 29 11 73,
  rB1 4 34 67,
  rA2 2 11 13 31,
  rB1 54 66 5,
  sB1 13 271,
  rB1 12 21 23]

def orders1 := certs1.map fstP

lemma good1 : ∀ q ∈ orders1, Good q :=
  checkAll_sound certs1

def certs2 : CertTable := [
  sB1 27 277,
  rA2 7 20 7 17,
  dB1 32 139,
  rB1 6 6 47,
  sB1 46 283,
  rA2 2 2 7 61,
  rA2 4 6 5 43,
  sL1 74 41,
  dE1 17 29,
  rB1 3 12 97,
  rB1 4 14 73,
  sB1 66 293,
  rB1 8 19 37,
  rB1 27 12 11,
  sA2 20 19 47,
  dB1 32 149,
  rB1 60 38 5,
  sA2 40 5 181,
  sE1 13 61,
  sA2 30 13 71,
  dE1 18 31,
  sB1 12 311,
  sO2 22 11 17,
  rB1 24 45 13,
  rA2 2 11 7 67,
  sB1 12 313,
  rA2 10 14 5 19,
  sA2 13 5 193,
  rL1 2 45 23,
  rE1 5 77 13,
  rA2 2 7 17 29,
  sA2 22 23 43,
  sB1 2 331,
  rB1 4 44 83,
  rB1 9 28 37,
  rA3 1 50 7 11 13,
  sE1 2 67,
  rB1 48 34 7,
  rB1 26 17 13,
  rB1 18 58 19,
  rA2 2 14 11 47,
  rA2 16 54 5 13,
  sB1 38 347,
  sA2 13 7 149,
  rB1 12 55 29,
  sA2 51 5 211,
  rB1 32 13 11,
  rA2 8 21 7 19,
  sE1 46 71,
  rB1 4 68 89,
  rA2 2 2 5 107,
  rL1 3 23 17,
  rB1 72 37 5,
  rB1 33 78 11,
  sB1 66 367,
  rA2 2 11 7 79,
  dE1 10 37,
  sB1 30 373,
  rB1 75 27 5,
  rB1 54 13 7,
  rE1 4 78 19,
  rB1 3 20 127,
  dB1 41 191,
  rA2 4 54 7 41,
  sI1 27 11,
  sA2 7 7 167,
  rE1 6 72 13,
  sB2 71 17 23,
  rA2 5 101 5 47,
  sE1 33 79,
  rB1 36 19 11,
  rO2 2 12 7 17,
  sB1 39 397,
  dB1 40 199,
  sA2 18 5 241,
  sA2 10 7 173,
  rL1 2 5 29,
  rA2 4 30 5 61,
  rB1 3 19 137,
  rB1 4 30 103,
  rB1 3 5 139,
  rE1 12 22 7,
  sO2 6 11 23,
  rB1 9 17 47,
  rA2 14 2 7 13,
  rE1 5 60 17,
  rB1 6 5 71,
  sO2 42 7 37,
  rB1 4 30 109,
  rA2 2 7 5 131,
  rB1 63 53 7,
  sB1 32 443,
  sE1 14 89,
  dB1 6 223,
  rB1 3 47 149,
  rB1 64 38 7,
  rC1 1 2 41,
  sA2 55 5 271,
  rB1 4 33 113,
  rB1 3 41 151]

def orders2 := certs2.map fstP

lemma good2 : ∀ q ∈ orders2, Good q :=
  checkAll_sound certs2

def certs3 : CertTable := [
  sI1 27 13,
  rA2 2 12 5 137,
  dB1 18 229,
  sB1 28 461,
  tE1 33 31,
  dB1 53 233,
  rA2 40 11 5 7,
  sB1 29 467,
  rB1 8 19 59,
  rE1 5 62 19,
  rL1 4 73 17,
  rO2 2 27 11 13,
  rD1 1 23 37,
  rA3 1 19 7 11 19,
  rB1 12 20 41,
  rE1 9 12 11,
  rB1 100 77 5,
  sO2 21 7 43,
  sB1 11 503,
  rC1 2 21 23,
  rA2 16 6 5 19,
  rB1 4 33 127,
  rE1 6 73 17,
  sL1 17 73,
  rB1 27 52 19,
  rL1 2 10 37,
  rE1 8 33 13,
  sB2 2 17 31,
  rB1 48 56 11,
  dE1 6 53,
  rB1 9 41 59,
  sO2 43 11 29,
  rB1 8 39 67,
  rO2 2 14 7 23,
  dB1 13 269,
  rA2 25 40 5 13,
  dB1 17 271,
  rB1 3 17 181,
  sE1 13 109,
  rE1 10 18 11,
  sB2 34 19 29,
  rB1 24 10 23,
  sL1 30 79,
  tE1 55 37,
  sB1 13 557,
  rE1 16 77 7,
  dB1 43 281,
  sE1 58 113,
  rC1 4 29 13,
  sB1 5 577,
  rB1 34 61 17,
  rC1 1 10 53,
  rE1 9 82 13,
  dB1 6 293,
  rB1 84 51 7,
  dE1 38 59,
  rB1 3 11 197,
  sB1 29 593,
  sI1 87 17,
  rB1 3 20 199,
  sB1 6 601,
  rL1 2 14 43,
  rE1 11 60 11,
  rB1 6 14 101,
  sB1 20 607,
  rB1 36 14 17,
  tE1 75 41,
  rL1 8 90 11,
  rB1 6 32 103,
  rB1 27 10 23,
  dB1 66 311,
  sL1 28 89,
  rB1 4 22 157,
  rB1 8 46 79,
  rL1 7 5 13,
  sB1 40 641,
  rO2 5 53 7 11,
  rB1 6 57 107,
  rB2 2 45 17 19,
  rL1 3 17 31,
  sO2 117 17 23,
  sB1 42 653,
  sE1 50 131,
  rB1 9 39 73,
  sB1 53 661,
  sB2 22 23 29,
  dE1 23 67,
  rC1 1 11 61,
  rB1 135 14 5,
  rB1 52 61 13,
  rC1 2 54 31,
  sE1 53 137,
  rB1 16 93 43,
  rL1 9 61 11,
  rB1 24 21 29,
  rE1 20 22 7,
  sB2 46 19 37,
  tE1 96 47,
  sL1 32 101,
  dE1 6 71]

def orders3 := certs3.map fstP

lemma good3 : ∀ q ∈ orders3, Good q :=
  checkAll_sound certs3

def certs4 : CertTable := [
  sO2 13 7 61,
  sL1 47 103,
  rB1 66 17 11,
  rO2 2 2 13 17,
  rC1 1 153 67,
  rE1 4 42 37,
  rD1 3 5 19,
  rA3 1 5 7 17 19,
  rE1 8 51 19,
  rE1 9 47 17,
  rD1 1 2 59,
  dI1 51 11,
  rE1 5 39 31,
  rL1 3 67 37,
  sO2 7 7 67,
  rD1 1 37 61,
  rL1 6 52 19,
  rB1 160 42 5,
  sI1 46 23,
  rB1 162 28 5,
  sB2 37 19 43,
  sO2 23 17 29,
  rE1 15 12 11,
  rL1 2 42 59,
  rL1 7 46 17,
  sE1 14 167,
  rE1 10 32 17,
  sB2 28 23 37,
  rL1 3 96 41,
  sO2 10 11 47,
  rL1 4 203 31,
  rD1 1 21 67,
  rA3 2 29 7 11 17,
  rA3 1 70 7 13 29,
  rE1 16 34 11,
  sB2 5 17 53,
  rC1 2 17 41,
  rL1 3 2 43,
  sE1 59 181,
  rC1 1 41 83,
  sL1 39 131,
  rE1 8 83 23,
  sO2 46 7 79,
  rE1 6 17 31,
  sO2 76 13 43,
  rE1 4 62 47,
  sB2 76 23 41,
  rE1 10 23 19,
  rO2 2 2 7 41,
  rC1 3 11 29,
  sE1 6 193,
  dE1 17 97,
  sL1 11 139,
  rE1 15 103 13,
  rE1 28 155 7,
  rL1 3 11 47,
  rO2 2 17 13 23,
  rM1 1 22 13,
  sB2 18 19 53,
  rC1 4 38 23,
  sI1 18 29,
  rE1 12 38 17,
  rL1 2 19 73,
  rE1 5 29 41,
  rD1 1 2 79,
  rE1 9 18 23,
  rL1 4 22 37,
  sF1 76 19,
  rE1 30 22 7,
  sL1 6 151,
  rE1 4 57 53,
  rD1 2 6 41,
  dE1 29 107,
  rL1 9 2 17,
  rE1 5 27 43,
  rL1 14 30 11,
  sO2 6 11 59,
  rL1 12 79 13,
  tE1 2 73,
  rO2 2 21 7 47,
  rL1 2 37 79,
  rE1 6 10 37,
  rL1 3 14 53,
  sE1 38 223,
  rD1 2 31 43,
  rC1 6 6 17,
  rL1 7 30 23,
  dE1 38 113,
  sO2 43 7 97,
  rE1 12 66 19,
  sE1 14 229,
  sB2 18 31 37,
  rA3 2 21 7 13 19,
  rE1 8 61 29,
  sO2 18 17 41,
  sE1 29 233,
  rC1 2 17 53,
  rB2 3 29 17 23,
  rB2 2 17 19 31,
  rO2 5 28 11 13]

def orders4 := certs4.map fstP

lemma good4 : ∀ q ∈ orders4, Good q :=
  checkAll_sound certs4

def certs5 : CertTable := [
  rD1 4 19 23,
  sO2 21 7 103,
  sB2 31 17 71,
  rL1 6 18 29,
  rE1 4 66 61,
  rD1 2 5 47,
  rE1 35 6 7,
  rL1 16 89 11,
  rG1 1 58 19,
  rC1 1 2 113,
  rL1 2 13 89,
  rO2 4 13 11 17,
  rO2 2 17 13 29,
  rB2 2 6 17 37,
  rE1 36 38 7,
  sF1 21 23,
  sL1 30 181,
  dE1 67 127,
  sB2 6 19 67,
  rL1 3 5 61,
  rC1 9 2 13,
  rE1 6 30 43,
  rB2 4 70 17 19,
  rC1 2 29 59,
  rB2 3 2 19 23,
  rD1 1 11 101,
  rE1 5 54 53,
  rA3 4 74 7 11 13,
  tE1 55 89,
  rC1 2 17 61,
  sB2 22 17 79,
  rE1 16 22 17,
  sO2 6 19 43,
  sB2 2 29 47,
  tI1 33 13,
  dE1 17 137,
  rD1 2 17 53,
  sE1 56 277,
  rL1 18 23 11,
  sB2 13 23 61,
  sE1 11 281,
  rL1 3 12 67,
  rE1 6 54 47,
  sB2 50 17 83,
  rE1 4 43 71,
  rL1 7 39 29,
  rF1 2 73 13,
  rC1 1 6 131,
  rO2 4 29 7 31,
  tE1 74 97,
  rL1 16 30 13,
  rO2 2 47 19 23,
  rE1 4 114 73,
  rM1 1 27 19,
  rA3 1 20 7 17 37,
  rE1 42 90 7,
  sL1 5 211,
  rA3 1 23 11 13 31,
  rD1 6 21 19,
  rA3 2 32 7 11 29,
  dE1 37 149,
  rG1 1 91 23,
  sB2 53 19 79,
  sO2 7 17 53,
  rC1 1 11 137,
  rD1 4 33 29,
  tE1 2 101,
  sB2 5 37 41,
  rC1 6 70 23,
  rE1 5 53 61,
  rL1 2 17 109,
  rE1 18 10 17,
  rL1 3 14 73,
  rI1 4 61 11,
  sL2 2 13 17,
  rO2 7 21 7 19,
  rB2 2 23 19 41,
  sE1 14 313,
  dE1 21 157,
  sO2 21 23 41,
  rC1 11 21 13,
  rO2 2 73 11 43,
  sB2 5 19 83,
  sO2 32 13 73,
  sE1 74 317,
  rO2 8 21 7 17,
  sB2 20 37 43,
  sL1 11 229,
  tE1 83 107,
  dI1 39 23,
  rC1 4 82 37,
  dE1 18 163,
  sL1 72 233,
  sO2 91 11 89,
  tE1 34 109,
  rL1 18 10 13,
  sB2 10 31 53,
  sI1 185 47,
  rE1 30 110 11,
  rD1 1 31 127]

def orders5 := certs5.map fstP

lemma good5 : ∀ q ∈ orders5, Good q :=
  checkAll_sound certs5

def certs6 : CertTable := [
  sE1 38 331,
  rO2 2 10 7 71,
  rC1 1 38 151,
  sL1 27 239,
  rC1 9 10 17,
  sE1 29 337,
  rE1 26 23 13,
  rO2 5 22 7 29,
  sB2 44 29 59,
  sO2 34 13 79,
  sB2 40 17 101,
  rE1 8 58 43,
  rL1 6 17 41,
  rC1 2 21 79,
  rD1 2 55 67,
  rL1 3 34 83,
  rE1 50 17 7,
  rE1 27 47 13,
  rM1 1 71 23,
  rE1 5 66 71,
  rD1 1 5 137,
  tI1 14 17,
  rA3 1 6 7 13 59,
  sE1 13 359,
  rO2 14 87 7 11,
  rB2 2 53 29 31,
  rE1 19 47 19,
  rL1 6 5 43,
  rA3 1 10 11 17 29,
  dE1 18 181,
  rE1 33 14 11,
  sB2 6 23 79,
  rA3 2 26 7 17 23,
  rC1 2 13 83,
  sL1 10 263,
  sB2 39 19 97,
  rE1 9 61 41,
  sB2 21 17 109,
  sI1 2 53,
  rE1 12 38 31,
  rL1 14 13 19,
  rA3 1 6 7 11 73,
  rL1 4 34 67,
  rC1 9 10 19,
  sL1 12 269,
  rG1 1 23 29,
  rB2 2 6 23 41,
  rC1 4 46 43,
  sL1 6 271,
  sO2 29 7 163,
  rL1 21 70 13,
  sO2 78 31 37,
  sE1 27 383,
  sB2 5 17 113,
  rI1 5 62 11,
  rL1 12 44 23,
  rO2 2 39 7 83,
  rL1 2 32 139,
  rE1 30 23 13,
  rL1 9 13 31,
  rH1 1 11 23,
  sB2 5 19 103,
  rD1 1 11 151,
  dE1 53 197,
  rO2 13 140 7 13,
  rB2 4 44 17 29,
  sL1 13 283,
  dE1 10 199,
  tI1 101 19,
  rB2 3 33 23 29,
  rB2 2 46 17 59,
  rO2 4 21 7 43,
  sO2 77 17 71,
  sF1 10 37,
  rE1 24 13 17,
  rC1 6 5 31,
  rE1 10 22 41,
  rC1 11 13 17,
  rA3 4 5 7 13 17,
  sI1 28 59,
  rC1 4 56 47,
  rE1 18 6 23,
  rL1 8 39 37,
  rE1 5 17 83,
  rA3 1 55 7 19 47,
  tE1 30 139,
  rL1 2 5 149,
  rF1 2 17 19,
  rB2 3 2 17 41,
  rE1 60 43 7,
  sO2 67 13 97,
  sO2 28 7 181,
  sB2 10 29 73,
  rE1 8 194 53,
  rC1 1 10 193,
  rE1 6 29 71,
  rE1 4 42 107,
  rL1 18 14 17,
  rA3 1 5 7 13 71,
  rB2 2 34 23 47]

def orders6 := certs6.map fstP

lemma good6 : ∀ q ∈ orders6, Good q :=
  checkAll_sound certs6

def certs7 : CertTable := [
  rL1 3 37 103,
  rC1 1 18 197,
  sL1 104 311,
  sB2 10 37 59,
  sL1 29 313,
  rB2 3 60 17 43,
  sE1 10 439,
  rC1 3 17 67,
  sE1 17 443,
  sO2 30 31 43,
  rD1 9 17 19,
  dE1 71 223,
  rM1 1 27 29,
  tE1 107 149,
  rD1 4 10 43,
  rO2 2 14 11 61,
  rE1 64 66 7,
  rA3 2 21 7 13 37,
  sL2 10 17 19,
  tE1 12 151,
  rC1 2 5 103,
  rB2 2 6 17 67,
  rE1 24 22 19,
  rL1 2 5 163,
  sE1 11 457,
  rC1 16 46 13,
  rO2 2 27 13 53,
  rD1 3 5 59,
  sE1 30 461,
  sL1 27 331,
  rE1 16 126 29,
  sO2 28 7 199,
  rD1 1 2 179,
  sE1 38 467,
  rL1 2 23 167,
  sI1 85 67,
  rL1 26 34 13,
  rE1 6 30 79,
  rE1 25 17 19,
  rI1 4 78 17,
  rM1 1 11 31,
  dE1 17 239,
  rC1 2 22 109,
  sO2 13 11 131,
  rG1 1 111 37,
  rL1 8 123 43,
  dE1 39 241,
  sB2 23 19 127,
  rL1 2 77 173,
  rE1 5 21 97,
  rO2 16 41 7 13,
  rO2 2 2 17 43,
  rB2 2 32 23 53,
  rC1 6 14 37,
  sE1 69 491,
  rO2 2 7 11 67,
  sB2 93 23 107,
  sO2 6 7 211,
  rG1 2 127 19,
  sL1 19 353,
  rE1 45 174 11,
  rL1 6 29 59,
  sB2 30 47 53,
  rO2 5 61 13 23,
  rC1 1 10 227,
  tE1 55 167,
  dE1 32 251,
  sE1 32 503,
  rE1 72 86 7,
  sB2 57 17 149,
  rE1 4 77 127,
  sE1 67 509,
  rB2 2 38 19 67,
  rL1 28 118 13,
  rC1 8 93 29,
  rB2 3 53 23 37,
  sI1 22 73,
  rL1 6 43 61,
  rE1 27 29 19,
  rO2 20 23 7 11,
  sB2 13 31 83,
  rE1 5 32 103,
  sF1 12 47,
  dI1 13 37,
  rL1 7 23 53,
  rE1 40 67 13,
  sB2 22 19 137,
  rC1 3 20 79,
  rE1 18 10 29,
  sL1 2 373,
  rD1 3 22 67,
  rO2 11 30 11 13,
  rB2 6 45 19 23,
  sB2 11 43 61,
  rE1 10 32 53,
  rC1 1 19 241,
  rD1 12 69 17,
  sL1 6 379,
  rG1 1 33 41,
  rD1 2 29 103]

def orders7 := certs7.map fstP

lemma good7 : ∀ q ∈ orders7, Good q :=
  checkAll_sound certs7

def certs8 : CertTable := [
  sL1 95 383,
  tE1 27 179,
  dE1 6 269,
  rB2 3 61 29 31,
  rB2 2 6 19 71,
  sE1 47 541,
  sL1 34 389,
  rC1 8 37 31,
  rI1 6 32 13,
  sE1 61 547,
  rO2 5 21 7 47,
  rE1 24 28 23,
  rC1 1 11 251,
  rL1 36 38 11,
  rE1 15 2 37,
  rO2 14 10 7 17,
  rD1 2 5 107,
  rC1 11 2 23,
  rB2 4 70 17 41,
  rE1 18 33 31,
  rL1 21 14 19,
  rF1 3 11 17,
  sL1 2 401,
  sO2 61 7 241,
  sB2 6 29 97,
  rE1 12 61 47,
  sL2 27 13 31,
  rC1 1 42 257,
  dE1 57 283,
  sB2 2 19 149,
  rE1 81 67 7,
  rC1 6 149 43,
  rE1 8 69 71,
  rL1 14 14 29,
  rL1 24 19 17,
  tE1 47 191,
  sB2 32 47 61,
  rD1 13 47 17,
  rO3 1 6 7 13 19,
  rC1 2 20 131,
  rD1 6 53 37,
  rE1 34 22 17,
  rC1 1 93 263,
  rL1 18 31 23,
  rE1 20 21 29,
  sI1 69 83,
  rB2 9 127 17 19,
  sB2 27 41 71,
  sF1 11 53,
  sB2 12 37 79,
  rE1 45 6 13,
  dE1 37 293,
  sL1 74 419,
  rC1 3 5 89,
  sL1 70 421,
  rD1 1 28 227,
  rB2 6 18 17 29,
  rE1 16 114 37,
  sE1 14 593,
  rI1 5 140 17,
  rD1 1 69 229,
  rE1 4 102 149,
  tE1 21 199,
  sB2 19 29 103,
  sB2 29 41 73,
  sE1 2 599,
  rL1 4 19 107,
  rB2 2 14 19 79,
  sB2 38 31 97,
  dI1 10 43,
  rD1 8 10 29,
  rE1 4 62 151,
  rB2 3 75 19 53,
  rO2 7 10 7 37,
  rE1 6 30 101,
  sE1 60 607,
  rC1 12 19 23,
  rL1 14 17 31,
  rE1 10 34 61,
  rL1 4 29 109,
  rL1 6 41 73,
  sB2 20 37 83,
  sL1 23 439,
  rE1 15 67 41,
  rI1 8 38 11,
  rB2 2 6 23 67,
  rE1 6 32 103,
  sB2 10 19 163,
  dE1 30 311,
  rC1 1 21 283,
  sI1 62 89,
  sB2 46 31 101,
  sL1 2 449,
  rB2 6 20 17 31,
  rE1 5 127 127,
  rL1 2 39 227,
  rE1 12 83 53,
  rF1 2 34 29,
  sB2 23 23 139,
  rC1 3 53 97]

def orders8 := certs8.map fstP

lemma good8 : ∀ q ∈ orders8, Good q :=
  checkAll_sound certs8

def certs9 : CertTable := [
  sE1 22 641,
  rL1 2 31 229,
  rD1 13 2 19,
  rC1 4 30 73,
  rH1 2 33 19,
  rD1 3 38 83,
  sL1 55 463,
  sF1 54 59,
  sB2 27 17 191,
  rL1 16 33 29,
  rE1 50 53 13,
  tI1 41 31,
  rB2 2 14 23 71,
  rB2 4 122 19 43,
  rE1 16 67 41,
  sB2 20 17 193,
  rL1 7 66 67,
  rB2 2 17 31 53,
  rE1 60 38 11,
  rD1 2 5 127,
  dE1 30 331,
  rM1 1 11 43,
  rG1 3 2 17,
  rL1 28 29 17,
  sE2 103 23 29,
  rO3 2 17 7 11 13,
  rD1 1 21 257,
  tE1 27 223,
  rE1 10 128 67,
  rB2 2 30 23 73,
  rE1 96 52 7,
  rL1 21 44 23,
  rE1 6 28 113,
  rD1 9 59 29,
  sB2 6 19 179,
  tE1 11 227,
  rE1 36 87 19,
  rE1 5 29 137,
  rC1 24 20 13,
  tE1 14 229,
  rE1 16 68 43,
  sL2 50 17 29,
  sE1 32 691,
  rL2 2 70 13 19,
  rC1 4 45 79,
  sL1 54 499,
  rD1 1 6 269,
  rE1 100 439 7,
  sE1 38 701,
  rE1 54 30 13,
  rE1 64 138 11,
  rD1 1 32 271,
  rC1 3 17 107,
  sI1 2 101,
  rC2 1 59 17 19,
  sL1 67 509,
  sE2 29 23 31,
  rE1 4 34 179,
  rC1 2 6 163,
  rD1 12 33 23,
  rL1 2 77 257,
  rC1 8 56 41,
  rE1 38 6 19,
  rL1 12 78 43,
  rE1 25 14 29,
  rL1 14 18 37,
  rL1 3 6 173,
  rI1 8 22 13,
  rE1 12 68 61,
  sE1 12 733,
  rD1 6 33 47,
  rE1 105 2 7,
  rL1 2 17 263,
  sF1 46 67,
  sE1 59 739,
  sE1 10 743,
  rL1 9 5 59,
  dE1 97 373,
  rF1 4 94 17,
  sE1 67 751,
  rD1 17 10 17,
  rC1 18 53 19,
  rG1 2 40 29,
  rL1 49 11 11,
  rE1 5 52 151,
  dE1 17 379,
  rL1 3 6 181,
  rE1 6 22 127,
  rE1 4 87 191,
  rG1 1 146 59,
  rL1 4 45 137,
  rL1 9 39 61,
  sE1 21 769,
  tE1 17 257,
  sL2 54 19 29,
  rC1 27 27 13,
  rL1 7 2 79,
  rE1 25 58 31,
  rL1 2 29 277,
  tI1 134 37]

def orders9 := certs9.map fstP

lemma good9 : ∀ q ∈ orders9, Good q :=
  checkAll_sound certs9

def certs10 : CertTable := [
  sE2 21 19 41,
  sF1 11 71,
  rM1 3 11 17,
  rE1 6 6 131,
  tE1 6 263,
  rL1 12 76 47,
  rE1 72 141 11,
  rL1 2 14 283,
  rC1 19 68 19,
  rL1 8 19 71,
  rD1 18 30 17,
  sL1 28 569,
  sE1 38 797,
  rH1 1 32 47,
  dE1 66 401,
  sF1 12 73,
  rL1 14 30 41,
  rE1 12 94 67,
  rI1 5 33 23,
  rG1 2 50 31,
  tE1 11 271,
  rF1 2 6 37,
  rE1 48 193 17,
  rI1 9 68 13,
  sE1 29 821,
  sE1 27 823,
  dI1 30 59,
  rE1 36 28 23,
  sL1 11 593,
  rL1 4 43 149,
  rE1 27 6 31,
  rL2 2 53 13 23,
  sE1 11 839,
  dE1 21 421,
  rE1 4 151 211,
  rI1 11 135 11,
  tE1 74 283,
  rL1 32 33 19,
  rE1 12 109 71,
  rL1 21 18 29,
  dI1 39 61,
  rF1 6 95 13,
  sE1 2 859,
  rE1 20 41 43,
  rL1 56 46 11,
  rE1 5 38 173,
  dE1 41 433,
  rI1 4 163 31,
  rL1 27 22 23,
  rE1 8 52 109,
  rL1 48 220 13,
  rE1 125 38 7,
  tE1 51 293,
  sE1 51 881,
  rE1 24 66 37,
  rE1 10 21 89,
  rE1 81 58 11,
  rE1 6 46 149,
  rE1 128 22 7,
  rH1 1 11 53,
  rF1 2 21 41,
  tI1 42 43,
  sE1 32 907,
  rE1 4 51 227,
  rM1 1 51 59,
  rE1 9 75 101,
  rE1 48 91 19,
  rE1 4 28 229,
  rE1 54 39 17,
  tE1 27 307,
  rG1 1 38 71,
  rE1 25 53 37,
  rL2 3 107 13 17,
  rE1 30 53 31,
  rE1 4 65 233,
  rF1 5 43 17,
  rE1 72 93 13,
  sE1 12 937,
  rM1 1 6 61,
  rE1 20 21 47,
  rO3 1 7 7 13 31,
  rE1 135 29 7,
  rL1 52 44 13,
  sE1 11 947,
  rE1 18 28 53,
  rF1 3 30 29,
  sI1 18 137,
  rC2 1 66 19 23,
  rC2 2 5 13 17,
  sI1 6 139,
  rE1 75 59 13,
  rE1 140 151 7,
  sL2 23 19 37,
  rL1 64 58 11,
  rH1 2 32 29,
  tI1 46 47,
  rG1 4 70 19,
  sE2 11 23 43,
  rE1 32 183 31,
  sL2 41 23 31]

def orders10 := certs10.map fstP

lemma good10 : ∀ q ∈ orders10, Good q :=
  checkAll_sound certs10

def certs11 : CertTable := [
  rH1 1 56 59,
  sE2 106 19 53,
  rE1 144 106 7,
  dI1 29 73,
  sL2 6 17 43,
  rE1 54 66 19,
  rE1 147 29 7,
  rO3 2 21 7 13 17,
  rE1 45 75 23,
  rI1 4 82 37,
  rL2 3 2 13 19,
  rG1 2 21 41,
  sE2 21 29 37,
  rI1 14 17 11,
  rG1 1 10 83,
  sL2 13 19 41,
  rM1 1 103 71,
  sI1 114 157,
  rG1 5 60 17,
  dI1 69 79,
  sF1 2 101,
  tI1 29 53,
  rE1 160 138 7,
  rI1 7 32 23,
  rG1 3 106 29,
  rH1 1 2 67,
  sI1 12 163,
  rO3 1 55 7 17 29,
  rI1 15 37 11,
  rF1 2 18 53,
  rE1 168 58 7,
  sF1 22 107,
  rI1 13 37 13,
  rO3 1 43 11 17 19,
  sE2 42 29 41,
  rI1 9 33 19,
  rM1 6 23 13,
  rO3 1 22 7 11 47,
  rI1 6 32 29,
  sE2 13 23 53,
  sL2 27 13 67,
  rL2 2 50 19 23,
  tI1 2 59,
  sL2 67 19 47,
  sI1 22 179,
  rG1 1 57 97,
  rF1 5 14 23,
  sI1 97 181,
  (38039,34,3,[2,7,11,13,19]),
  rF1 4 153 29,
  tI1 6 61,
  rF1 9 39 13,
  sL2 45 13 71,
  rI1 5 17 37,
  sL2 6 23 41,
  rM1 2 54 43,
  rI1 10 53 19,
  sI1 27 191,
  sE2 12 19 71,
  sI1 27 193,
  rF1 3 37 41,
  rL2 3 2 17 19,
  rO3 1 67 7 19 31,
  rG1 2 22 53,
  rL2 2 18 17 29,
  sL2 2 23 43,
  sE2 82 19 73,
  sF1 47 127,
  rM1 7 27 13,
  rE2 2 10 19 37,
  rH1 1 11 83,
  rF1 3 18 43,
  rI1 12 92 17,
  rF1 10 6 13,
  rM1 3 11 31,
  rB3 1 2 13 19 29,
  rI1 5 32 41,
  dI1 42 103,
  rG1 3 2 37,
  sE2 65 31 47,
  rC2 3 11 13 17,
  rJ1 1 67 19,
  rG1 1 54 113,
  rF1 2 53 67,
  rL2 2 87 17 31,
  rH1 3 13 29,
  rL2 2 79 13 41,
  rG1 5 18 23,
  sL2 23 13 83,
  sL2 12 23 47,
  rF1 6 21 23,
  rB3 1 47 13 19 31,
  rG1 2 33 59,
  rC2 1 21 19 37,
  rK1 1 103 17,
  rM1 1 11 101,
  rO3 1 21 7 23 29,
  sI1 51 223,
  rF1 2 90 71,
  rL2 2 71 13 43]

def orders11 := certs11.map fstP

lemma good11 : ∀ q ∈ orders11, Good q :=
  checkAll_sound certs11

def certs12 : CertTable := [
  rC2 1 10 23 31,
  rH1 3 12 31,
  rG1 2 29 61,
  rO3 2 13 7 11 31,
  rI1 12 123 19,
  rM1 8 93 13,
  sI1 39 229,
  rC2 1 10 17 43,
  sL2 6 19 61,
  rC2 3 19 13 19,
  rM1 2 5 53,
  sE2 12 23 71,
  sF1 117 149,
  rO3 1 6 7 19 37,
  rL2 2 98 19 31,
  rG1 1 10 127,
  sF1 11 151,
  sL2 32 29 41,
  rO3 5 6 7 11 13,
  rG1 3 173 43,
  rM1 1 28 109,
  rI1 22 30 11,
  rE2 2 29 23 37,
  rF1 5 62 31,
  sL2 14 23 53,
  rI1 4 67 61,
  rM1 3 17 37,
  rF1 12 84 13,
  rH1 1 12 101,
  rC2 2 37 17 23,
  rK1 1 111 19,
  rB3 1 67 13 23 29,
  rI1 8 85 31,
  tI1 58 83,
  rO3 4 42 7 11 17,
  sI1 34 251,
  rL2 2 14 17 37,
  sL2 38 13 97,
  rC2 2 78 13 31,
  rI1 15 11 17,
  rM1 4 19 29,
  sF1 54 163,
  rC2 1 18 19 43,
  rF1 4 117 41,
  rI1 6 78 43,
  rB3 1 39 13 17 41,
  rM1 2 52 59,
  rI1 20 133 13,
  rM1 7 43 17,
  dI1 10 131,
  sL2 43 13 101,
  sE2 11 19 97,
  rG1 2 17 71,
  rI1 24 92 11,
  rO3 1 22 7 13 61,
  rO3 1 87 7 17 47,
  sL2 68 31 43,
  rF1 10 21 17,
  rC2 1 5 23 37,
  sL2 33 13 103,
  rF1 9 11 19,
  rH1 3 97 37,
  sL2 10 19 71,
  sE2 2 31 61,
  rM1 3 31 41,
  sI1 6 271,
  rG1 2 29 73,
  rO3 1 42 7 19 43,
  sE2 11 23 83,
  rI1 21 62 13,
  rC2 1 44 13 67,
  sE2 12 19 101,
  rI1 25 74 11,
  rG1 1 53 149,
  sI1 66 277,
  rF1 3 74 59,
  rL2 2 98 17 41,
  rO3 1 61 11 13 41,
  sE2 107 19 103,
  rF1 2 30 89,
  (58787,5,4,[2,7,13,17,19]),
  sE2 93 37 53,
  sI1 41 281,
  rL2 2 14 19 37,
  rI1 6 51 47,
  sL2 79 17 83,
  rG1 8 166 19,
  rE2 2 17 23 43,
  rC2 1 19 17 53,
  rG1 9 38 17,
  rI1 7 113 41,
  rL2 3 54 13 37,
  rO3 1 18 11 19 29,
  sE2 14 43 47,
  rB3 1 17 13 19 41,
  rI1 10 22 29,
  rC2 1 75 13 71,
  rF1 5 34 37,
  rG1 1 6 157,
  rF1 6 22 31]

def orders12 := certs12.map fstP

lemma good12 : ∀ q ∈ orders12, Good q :=
  checkAll_sound certs12

def certs13 : CertTable := [
  rM1 2 17 67,
  rG1 3 14 53,
  rL2 3 14 17 29,
  sE2 50 19 109,
  sE2 27 31 67,
  rB3 1 22 13 17 47,
  dI1 18 149,
  rF1 10 17 19,
  rH1 3 65 41,
  rK1 1 30 23,
  sF1 59 191,
  rI1 7 40 43,
  rH1 4 41 31,
  rL2 4 10 13 29,
  dI1 32 151,
  rC2 2 6 13 37,
  sF1 60 193,
  rB3 1 42 13 19 43,
  rI1 16 61 19,
  rO3 1 23 13 17 29,
  rE2 3 40 23 31,
  rE2 2 61 29 37,
  tI1 115 103,
  sF1 27 197,
  rI1 10 23 31,
  rL2 2 46 19 41,
  rI1 24 101 13,
  rE2 5 23 19 23,
  sI1 82 313,
  rM1 11 46 13,
  rO3 2 21 7 11 43,
  rG1 10 126 17,
  rI1 4 67 79,
  rL2 3 27 17 31,
  rO3 1 84 7 13 73,
  rC2 1 21 19 53,
  sI1 97 317,
  sE2 12 23 97,
  rO3 1 29 11 13 47,
  rE2 2 10 19 59,
  tI1 27 107,
  rM1 2 65 73,
  rF1 5 10 41,
  rC2 1 5 13 79,
  sE2 59 31 73,
  rF1 9 108 23,
  sE2 27 43 53,
  rC2 1 29 17 61,
  rO3 1 10 7 11 89,
  rE2 2 18 31 37,
  rI1 8 91 41,
  rG1 3 23 59,
  rO3 1 52 11 17 37,
  sL2 27 17 97,
  rL2 3 2 19 29,
  sE2 135 23 101,
  rM1 1 28 151,
  rI1 9 41 37,
  rE2 3 30 19 41,
  rB3 1 30 13 29 31,
  dI1 13 167,
  rI1 5 73 67,
  rH1 6 29 23,
  rF1 2 68 107,
  rM1 9 19 17,
  rO3 4 41 7 11 23,
  rH1 1 32 139,
  rF1 5 47 43,
  rI1 26 30 13,
  sL2 5 19 89,
  tI1 75 113,
  rE2 2 33 29 41,
  rC2 1 31 23 47,
  sL2 27 13 131,
  rB3 1 11 17 19 37,
  rG1 8 87 23,
  rI1 18 10 19,
  rF1 2 41 109,
  rM1 12 92 13,
  sE2 39 29 83,
  rF1 3 11 73,
  rH1 2 95 71,
  dI1 129 173,
  rB3 1 6 17 23 31,
  rC2 2 17 19 29,
  sI1 37 347,
  sF2 59 13 17,
  rM1 2 18 79,
  sL2 13 37 47,
  rE2 2 6 23 53,
  sI1 37 349,
  rL2 4 29 19 23,
  rM1 3 42 53,
  sE2 75 31 79,
  rH1 5 104 29,
  sL2 19 41 43,
  rG1 10 78 19,
  sI1 17 353,
  rL2 8 43 13 17,
  rM1 7 5 23]

def orders13 := certs13.map fstP

lemma good13 : ∀ q ∈ orders13, Good q :=
  checkAll_sound certs13

def certs14 : CertTable := [
  rI1 5 11 71,
  sE2 13 47 53,
  rI1 4 207 89,
  rE2 2 10 29 43,
  rL2 2 31 19 47,
  dI1 158 179,
  sE2 13 23 109,
  rM1 1 12 163,
  sI1 27 359,
  sF1 55 229,
  rB3 3 37 13 17 19,
  rC2 1 10 31 37,
  rH1 1 101 149,
  rB3 1 165 19 23 29,
  rI1 33 59 11,
  rE2 2 34 31 41,
  rI1 28 131 13,
  rF1 8 163 29,
  rI1 5 98 73,
  sL2 12 31 59,
  rG1 1 57 197,
  rO3 2 22 7 19 29,
  sE2 56 31 83,
  rO3 5 70 7 13 17,
  rC2 3 37 17 23,
  sE2 78 29 89,
  rI1 9 2 41,
  rH1 8 83 19,
  rF1 5 46 47,
  rG1 1 17 199,
  rM1 13 56 13,
  rI1 12 37 31,
  rJ1 2 40 17,
  sE2 115 43 61,
  rG1 2 159 101,
  sE2 21 19 139,
  sL2 40 31 61,
  sF1 42 241,
  rG1 12 228 17,
  rI1 20 65 19,
  rH1 1 53 157,
  dI1 22 191,
  rG1 2 32 103,
  sL2 73 19 101,
  sL2 2 17 113,
  rL2 4 206 13 37,
  rE2 3 30 29 31,
  sE2 101 37 73,
  rO3 1 18 7 19 61,
  rF1 6 22 41,
  rB3 1 2 19 23 31,
  rE2 2 10 23 59,
  rI1 30 30 13,
  rF1 3 11 83,
  rM1 2 66 89,
  tI1 98 131,
  rE2 5 22 19 29,
  rM1 1 140 179,
  rG1 3 60 71,
  rL2 2 14 23 43,
  rE2 2 6 19 73,
  rC2 1 41 13 97,
  rH1 4 186 41,
  rI1 21 27 19,
  rE2 2 51 23 61,
  sI1 22 401,
  rB3 1 11 13 23 47,
  sE2 103 29 97,
  rI1 6 37 67,
  rL2 2 10 19 53,
  rK1 1 14 31,
  sF1 50 257,
  rE2 3 66 23 41,
  rM1 8 208 23,
  rG1 2 6 109,
  rG1 3 89 73,
  rM1 6 14 31,
  sE2 32 47 61,
  rF1 9 2 29,
  rL2 2 30 13 79,
  tI1 27 137,
  rF1 2 29 131,
  rM1 4 19 47,
  rO3 1 7 7 11 113,
  rI1 5 119 83,
  rH1 9 77 19,
  rE2 2 18 31 47,
  rC2 6 20 13 17,
  sE2 12 23 127,
  sE2 12 37 79,
  rH1 4 92 43,
  sI1 13 419,
  sI1 28 421,
  rH1 6 40 29,
  sF1 10 269,
  rB3 1 56 13 17 67,
  rI1 8 131 53,
  sF1 38 271,
  sE2 2 19 157,
  rC2 1 2 23 59]

def orders14 := certs14.map fstP

lemma good14 : ∀ q ∈ orders14, Good q :=
  checkAll_sound certs14

def certs15 : CertTable := [
  sE2 2 29 103,
  rI1 7 66 61,
  rL2 3 6 23 31,
  rC2 1 53 29 47,
  rH1 3 42 59,
  rB3 1 11 13 19 61,
  rG1 8 91 29,
  sI1 34 431,
  rE2 3 37 19 53,
  sL2 75 17 127,
  sI1 91 433,
  rF1 12 85 23,
  rI1 14 10 31,
  sL2 11 13 167,
  rH1 1 32 179,
  sF1 14 277,
  sE2 12 43 71,
  rO3 7 55 7 11 17,
  sI2 72 19 23,
  rC2 1 10 13 107,
  rM1 1 2 199,
  rG1 4 139 59,
  rL2 3 27 17 43,
  rE2 2 40 29 53,
  rH1 1 27 181,
  rI1 40 172 11,
  rG1 3 11 79,
  rE2 2 34 23 67,
  rL2 4 46 19 29,
  rK1 2 151 17,
  rM1 3 5 67,
  rI1 12 46 37,
  rE2 4 77 19 41,
  rC2 1 20 13 109,
  sL2 22 23 97,
  rM1 7 12 29,
  sE2 85 53 59,
  tI1 33 149,
  rL2 4 65 13 43,
  rC2 2 42 23 31,
  sI1 51 449,
  rH1 5 30 37,
  sE2 21 23 137,
  rE2 2 32 19 83,
  rB3 1 2 13 23 53,
  tI1 42 151,
  sE2 41 19 167,
  rC2 3 110 13 37,
  rE2 2 51 37 43,
  rF1 10 40 29,
  sE2 30 31 103,
  rH1 4 61 47,
  sE2 77 23 139,
  sI1 42 457,
  rM1 16 141 13,
  dI1 29 229,
  sL2 74 29 79,
  rG1 13 162 19,
  rC2 2 20 17 43,
  rI1 20 33 23,
  rL2 3 2 13 59,
  rB3 1 53 13 17 73,
  rI1 42 41 11,
  sE2 33 41 79,
  sI1 177 463,
  rI1 16 73 29,
  rI1 15 43 31,
  rC2 6 22 13 19,
  dI1 23 233,
  rE2 4 103 19 43,
  rM1 3 5 71,
  rI1 7 102 67,
  rL2 6 32 17 23,
  rM1 2 22 107,
  tI1 33 157,
  rL2 4 10 19 31,
  rB3 1 14 13 31 41,
  rE2 6 88 19 29,
  rC2 4 34 13 29,
  rF1 2 88 151,
  rC2 1 27 17 89,
  rL2 2 13 29 41,
  rI1 28 123 17,
  rF1 3 59 101,
  sI1 29 479,
  rG1 6 88 43,
  rE2 2 53 23 73,
  rF1 18 18 17,
  dI1 17 241,
  sL2 19 19 127,
  sL2 59 41 59,
  rI1 44 78 11,
  sE2 12 19 179,
  rN1 1 10 17,
  rE2 4 56 23 37,
  rG1 2 10 131,
  rB3 3 2 13 19 23,
  rF1 10 6 31,
  rL2 2 50 23 53,
  rI1 8 152 61]

def orders15 := certs15.map fstP

lemma good15 : ∀ q ∈ orders15, Good q :=
  checkAll_sound certs15

def certs16 : CertTable := [
  sE2 17 23 149,
  rC2 2 21 19 41,
  sL2 39 31 79,
  sE2 38 47 73,
  sE2 18 19 181,
  rE2 3 96 31 37,
  sF1 55 313,
  rI1 45 28 11,
  rB3 2 5 13 23 29,
  sL2 47 37 67,
  rI1 16 133 31,
  rF1 4 142 79,
  sL2 107 13 191,
  rE2 3 11 19 61,
  rC2 3 47 17 31,
  rH1 5 96 41,
  sL2 33 47 53,
  rC2 2 53 13 61,
  rG1 1 46 269,
  tI1 87 167,
  rM1 12 52 19,
  sL2 27 13 193,
  rL2 4 89 17 37,
  rG1 1 10 271,
  rJ1 2 128 23,
  sE2 21 53 67,
  sF2 70 17 19,
  rI1 4 114 127,
  rG1 2 141 137,
  sE2 30 43 83,
  rI1 30 13 17,
  rL2 3 50 23 37,
  rF1 25 50 13,
  sL2 65 13 197,
  rF1 2 105 163,
  rG1 12 85 23,
  rM1 1 12 233,
  sE2 149 37 97,
  rE2 4 208 29 31,
  dI1 72 257,
  sE2 32 59 61,
  rM1 18 31 13,
  rG1 2 17 139,
  rL2 8 115 17 19,
  rJ1 1 2 47,
  rH1 3 29 71,
  rC2 1 11 13 127,
  tI1 87 173,
  rH1 2 89 107,
  sL2 12 23 113,
  rI1 40 262 13,
  sE2 51 41 89,
  rI1 18 10 29,
  rE2 2 51 31 59,
  sI1 29 523,
  rF1 9 40 37,
  rF1 2 18 167,
  rM1 1 89 239,
  sE2 69 29 127,
  rE2 2 73 19 97,
  rI1 48 253 11,
  sL2 32 19 139,
  rI1 23 22 23,
  sF1 43 337,
  rI1 10 70 53,
  rI1 28 68 19,
  rF1 3 11 113,
  rL2 2 46 31 43,
  sE2 93 37 101,
  sE2 60 19 197,
  tI1 75 179,
  rL2 9 6 13 23,
  rE2 4 139 23 41,
  rH1 1 2 223,
  rL2 2 55 23 59,
  tI1 13 181,
  rI1 5 22 109,
  rL2 2 58 29 47,
  rE2 3 41 19 67,
  rM1 8 46 31,
  rI1 42 53 13,
  rH1 1 22 227,
  rF1 27 53 13,
  rM1 1 19 251,
  rI1 7 27 79,
  dI1 92 277,
  sF1 27 353,
  rC2 8 41 13 17,
  rH1 1 53 229,
  rJ1 3 112 17,
  rE2 9 75 19 23,
  rG1 3 74 101,
  sF1 42 359,
  rE2 4 21 23 43,
  rL2 3 22 23 41,
  rH1 1 30 233,
  dI1 52 283,
  sL2 11 19 149,
  rF1 19 2 19,
  sE2 37 29 137]

def orders16 := certs16.map fstP

lemma good16 : ∀ q ∈ orders16, Good q :=
  checkAll_sound certs16

def certs17 : CertTable := [
  sE2 11 41 97,
  rM1 7 10 37,
  rI1 30 53 19,
  rH1 5 42 47,
  rE2 3 43 31 43,
  rJ1 4 37 13,
  tI1 89 191,
  rG1 3 107 103,
  rH1 3 27 79,
  sI1 107 577,
  rG1 1 11 311,
  rF1 16 104 23,
  rM1 1 74 263,
  tI1 14 193,
  rI1 7 28 83,
  rE2 3 42 23 59,
  sE2 18 61 67,
  rF1 12 114 31,
  sF1 17 373,
  rL2 2 41 13 113,
  rG1 1 23 317,
  rM1 4 103 67,
  rG1 6 55 53,
  sE2 23 41 101,
  rL2 12 142 13 19,
  rI1 35 118 17,
  sE2 58 43 97,
  tI1 34 199,
  rF1 3 10 127,
  sI1 6 599,
  rM1 21 6 13,
  sI1 28 601,
  rE2 3 107 23 61,
  rI1 14 70 43,
  rH1 8 28 31,
  rE2 6 54 19 37,
  rI1 9 12 67,
  sE2 12 41 103,
  rI1 55 62 11,
  rI1 6 55 101,
  rI1 32 155 19,
  rF1 9 47 43,
  rG1 8 66 41,
  rK1 1 37 47,
  rE2 6 18 23 31,
  rM1 2 22 139,
  rI1 36 61 17,
  rE2 4 84 29 37,
  dI1 53 307,
  rI1 56 142 11,
  sE2 60 29 149,
  rF1 2 53 197,
  rI1 20 133 31,
  rG1 2 67 167,
  rI1 27 12 23,
  sE2 75 19 229,
  dI1 43 311,
  rG1 5 11 67,
  rE2 2 128 37 59,
  sF1 14 397,
  rI1 48 46 13,
  rH1 1 60 257,
  rE2 10 84 19 23,
  sE2 2 29 151,
  rG1 1 29 337,
  rH1 6 30 43,
  rJ1 3 70 19,
  rE2 8 207 19 29,
  sF1 66 401,
  sI1 12 631,
  rF1 6 30 67,
  rI1 8 184 79,
  rF1 4 102 101,
  rI1 5 27 127,
  rM1 17 22 17,
  rJ1 2 101 29,
  rG1 8 151 43,
  rI1 9 14 71,
  rE2 5 13 29 31,
  rH1 5 27 53,
  rI1 28 37 23,
  rF1 10 66 41,
  dI2 39 17 19,
  rG1 12 163 29,
  rG1 1 42 349,
  rI1 50 43 13,
  rF1 18 66 23,
  rI1 21 60 31,
  rF1 5 59 83,
  sI1 43 653,
  rH1 1 12 269,
  rI1 6 32 109,
  rF1 22 6 19,
  rN1 1 115 23,
  rI1 14 10 47,
  rG1 5 2 71,
  rG1 4 42 89,
  dI1 82 331,
  rF1 9 28 47,
  rI1 18 55 37]

def orders17 := certs17.map fstP

lemma good17 : ∀ q ∈ orders17, Good q :=
  checkAll_sound certs17

def certs18 : CertTable := [
  rF1 8 148 53,
  sI2 150 23 29,
  rE2 6 78 19 41,
  rI1 4 117 167,
  rM1 16 203 19,
  rH1 12 62 23,
  rG1 2 23 181,
  rF1 4 115 107,
  rI1 52 33 13,
  sF1 51 431,
  rI1 6 13 113,
  rI1 7 12 97,
  rF1 15 6 29,
  rF1 4 41 109,
  tI1 53 229,
  rI1 16 158 43,
  rF1 6 6 73,
  rI1 63 10 11,
  rF2 2 154 13 17,
  rI1 24 92 29,
  sF1 22 443,
  rF1 12 227 37,
  dI1 55 349,
  rG1 13 42 29,
  sI1 57 701,
  rG1 20 93 19,
  rI1 7 52 101,
  sI1 2 709,
  rI1 10 29 71,
  rF1 4 85 113,
  rI1 8 163 89,
  sI2 18 23 31,
  rJ1 5 11 13,
  tI1 12 239,
  sI1 27 719,
  rF1 27 110 17,
  rI1 4 155 181,
  rI1 66 30 11,
  sI1 14 727,
  sI2 57 17 43,
  rI1 18 10 41,
  sI1 29 739,
  rI1 14 71 53,
  rI1 24 65 31,
  rJ1 4 116 17,
  rI1 7 75 107,
  rK1 2 55 29,
  rI1 5 29 151,
  sF2 11 13 37,
  sI1 10 761,
  rI1 7 43 109,
  rI1 4 172 191,
  rI1 45 59 17,
  dI1 37 383,
  rK1 1 110 59,
  tI1 27 257,
  sF2 50 17 29,
  rI1 25 6 31,
  rF2 2 21 13 19,
  rI1 21 47 37,
  rJ1 1 17 71,
  rI1 27 12 29,
  rI1 10 101 79,
  rF1 39 28 13,
  rI1 9 18 89,
  rJ1 1 37 73,
  sI2 98 19 43,
  rI1 64 264 13,
  rI1 49 90 17,
  sF2 27 13 41,
  rI1 29 78 29,
  rI1 50 30 17,
  rJ1 6 97 13,
  rK1 4 173 17,
  rN1 1 19 31,
  rI1 81 6 11,
  sI2 12 19 47,
  sI2 74 29 31,
  rJ1 2 138 41,
  sG2 107 17 29,
  sF2 11 19 31,
  rF2 2 17 13 23,
  sI2 6 23 41,
  rJ1 3 39 29,
  rK1 2 55 37,
  dI2 58 17 29,
  rK1 4 138 19,
  sI2 11 17 59,
  rF2 2 102 17 19,
  rJ1 3 52 31,
  sG2 39 19 29,
  sI2 10 17 61,
  rJ1 5 2 19,
  rJ1 1 54 97,
  sI2 47 23 47,
  sF2 10 13 53,
  sG2 145 19 31,
  rK1 5 32 17,
  rK1 2 17 43,
  rJ1 6 41 17]

def orders18 := certs18.map fstP

lemma good18 : ∀ q ∈ orders18, Good q :=
  checkAll_sound certs18

def certs19 : CertTable := [
  rK1 1 43 89,
  sI2 74 19 61,
  rJ1 2 18 53,
  rN1 1 27 41,
  dI2 61 19 31,
  rF2 2 34 13 29,
  rJ1 1 113 109,
  rG2 2 53 17 19,
  rF2 2 6 17 23,
  rJ1 1 28 113,
  rK1 1 131 97,
  rJ1 4 118 29,
  rB4 1 2 7 13 17 29,
  rJ1 9 6 13,
  rJ1 2 159 59,
  sG2 73 19 37,
  rN1 2 37 23,
  sG2 66 23 31,
  rK1 1 46 103,
  rJ1 3 75 41,
  sG2 37 17 43,
  rK1 2 96 53,
  sI2 67 19 73,
  rF2 4 151 13 17,
  rF2 3 74 13 23,
  rJ1 3 82 43,
  rJ1 10 183 13,
  rG2 2 30 17 23,
  sI2 32 31 47,
  rK1 1 32 113,
  rJ1 2 22 67,
  rI2 3 51 17 29,
  rJ1 8 277 17,
  rJ1 1 102 137,
  rK1 4 68 29,
  sI2 41 17 89,
  rN1 1 60 53,
  rJ1 6 17 23,
  rJ1 1 42 139,
  sI2 59 29 53,
  rK1 7 27 17,
  rJ1 11 59 13,
  sI2 39 19 83,
  rI2 3 27 17 31,
  (336491,10,5,[2,5,7,11,19,23]),
  rJ1 2 128 73,
  rI2 5 76 17 19,
  sF2 155 17 61,
  rN1 3 19 19,
  dI2 40 19 43,
  rK1 1 27 127,
  rI2 3 18 19 29,
  rF2 2 62 17 31,
  rJ1 1 17 151,
  rJ1 8 136 19,
  sG2 42 17 53,
  sF2 2 29 37,
  sI2 112 19 89,
  (355811,7,4,[2,5,7,13,17,23]),
  sF2 2 23 47,
  dI2 162 23 37,
  rJ1 5 28 31,
  rB4 1 2 5 17 19 37,
  sI2 6 29 59,
  rB4 1 23 7 13 23 29,
  sI2 191 17 103,
  sG2 2 23 41,
  rI2 3 62 19 31,
  rK1 8 133 17,
  sI2 97 29 61,
  rF2 3 53 13 29,
  rJ1 1 89 163,
  dI2 41 29 31,
  rG2 3 53 17 19,
  rB4 1 45 7 13 17 41,
  sI2 14 17 107,
  rB4 1 75 7 13 19 37,
  rJ1 1 17 167,
  sI2 13 19 97,
  rB4 1 10 7 13 23 31,
  rJ1 13 14 13,
  rK1 5 2 29,
  dI2 86 23 41,
  sF2 69 17 71,
  rK1 2 76 73,
  rN1 1 65 67,
  sI2 73 19 101,
  rF2 2 6 13 47,
  sG2 75 17 61,
  sI2 34 41 47,
  rI2 6 129 17 19,
  (410411,7,4,[2,5,7,11,13,41]),
  rI2 5 13 17 23,
  rB4 1 19 7 11 19 47,
  rF2 2 23 17 37,
  dI2 55 23 43,
  rB4 1 19 7 11 17 53,
  rK1 9 86 17,
  sG2 56 29 37,
  rJ1 14 17 13]

def orders19 := certs19.map fstP

lemma good19 : ∀ q ∈ orders19, Good q :=
  checkAll_sound certs19

def certs20 : CertTable := [
  (424271,21,9,[2,5,7,11,19,29]),
  rN1 1 65 71,
  sI2 87 19 107,
  rB4 2 96 7 13 17 23,
  rJ1 5 13 37,
  rJ1 6 13 31,
  sI2 70 29 71,
  rF2 3 22 19 23,
  sF2 56 13 101,
  rB4 1 74 5 17 23 37,
  dI2 90 17 61,
  sI2 41 31 67,
  sG2 172 19 59,
  rN1 1 23 73,
  sF2 28 31 43,
  rF2 2 51 23 29,
  rB4 2 32 5 17 19 23,
  sG2 56 31 37,
  rJ1 2 117 97,
  rJ1 15 58 13,
  rK1 2 87 83,
  dI2 33 23 47,
  rB4 1 29 5 17 19 47,
  rN1 4 69 19,
  sF2 14 19 73,
  sF2 30 13 107,
  rG2 2 89 19 31,
  rJ1 1 2 199,
  rI2 3 98 17 43,
  rI2 4 158 19 29,
  rB4 1 44 7 11 17 59,
  sG2 66 29 41,
  rJ1 3 69 67,
  rB4 1 77 7 13 23 37,
  sF2 185 17 83,
  sF2 39 13 109,
  sI2 23 17 131,
  rK1 4 37 43,
  sG2 61 17 71,
  rJ1 12 157 17,
  sI2 18 37 61,
  rI2 7 2 17 19,
  rJ1 9 206 23,
  rK1 3 10 59,
  sG2 53 17 73,
  rK1 2 66 89,
  sG2 39 29 43,
  dI2 73 19 61,
  rB4 2 13 7 11 17 31,
  sI2 13 23 101,
  rF2 6 46 13 19,
  rI2 3 51 19 41,
  rF2 5 76 13 23,
  rJ1 2 58 107,
  rI2 4 141 19 31,
  sI2 51 17 139,
  sG2 33 19 67,
  sI2 181 23 103,
  rB4 1 6 7 11 23 47,
  rK1 3 115 61,
  rJ1 7 47 31,
  rK1 8 58 23,
  rK1 5 57 37,
  sI2 192 19 127,
  dI2 33 17 71,
  rK1 6 159 31,
  sF2 10 23 67,
  rJ1 6 71 37,
  rI2 3 82 19 43,
  rN1 2 45 43,
  sI2 2 23 107,
  sF2 84 19 83,
  rJ1 2 114 113,
  rN1 3 2 29,
  dI2 85 29 43,
  sG2 2 17 79,
  rJ1 12 58 19,
  rF2 3 53 13 41,
  rJ1 1 116 229,
  sG2 21 29 47,
  rB4 1 79 7 19 23 29,
  sI2 33 43 59,
  rF2 5 38 17 19,
  dI2 23 31 41,
  dI2 50 19 67,
  rK1 1 59 197,
  rB4 2 92 7 13 17 29,
  rJ1 18 56 13,
  rB4 3 19 7 11 17 23,
  rG2 2 29 17 41,
  sF2 18 17 97,
  rJ1 4 68 59,
  sI2 6 23 113,
  sI2 12 19 137,
  sG2 41 23 61,
  rJ1 3 37 79,
  rB4 1 27 7 13 17 59,
  rB4 1 59 7 11 29 41,
  rI2 6 38 19 23,
  sI2 117 43 61]

def orders20 := certs20.map fstP

lemma good20 : ∀ q ∈ orders20, Good q :=
  checkAll_sound certs20

def certs21 : CertTable := [
  rB4 1 30 5 17 23 47,
  rK1 2 78 101,
  sI2 6 37 71,
  rJ1 1 43 239,
  rN1 4 227 23,
  rI2 5 28 17 31,
  rF2 3 2 13 43,
  rB4 2 181 11 13 17 19,
  sI2 62 19 139,
  rI2 4 67 23 29,
  sI2 108 17 157,
  rB4 2 30 5 17 19 29,
  rI2 3 150 19 47,
  dI2 29 17 79,
  rK1 9 28 23,
  rI2 3 38 17 53,
  sG2 30 31 47,
  rG2 2 71 17 43,
  dI2 23 29 47,
  rJ1 8 163 31,
  rB4 1 6 7 11 17 73,
  sF2 96 37 47,
  rK1 1 14 211,
  sF2 140 17 103,
  rB4 2 5 7 11 17 37,
  rK1 3 108 71,
  dI2 37 19 73,
  rB4 1 32 5 17 31 37,
  sG2 78 19 79,
  rJ1 2 23 127,
  rK1 5 119 43,
  sF2 2 13 137,
  sG2 92 17 89,
  rB4 1 2 5 17 19 61,
  dI2 32 17 83,
  rI2 3 39 23 41,
  sI2 130 19 149,
  rK1 2 41 109,
  rJ1 6 70 43,
  sF2 2 23 79,
  rJ1 20 177 13,
  rJ1 2 126 131,
  rN1 1 5 101,
  rJ1 1 12 263,
  sF2 11 19 97,
  rN1 6 60 17,
  rI2 4 93 17 43,
  sG2 6 19 83,
  rB4 1 17 5 19 23 47,
  rN1 1 74 103,
  rK1 1 28 227,
  rB4 1 73 5 23 29 31,
  sG2 11 37 43,
  rF2 5 66 13 29,
  rI2 3 86 23 43,
  rG2 2 42 17 47,
  sF2 22 31 61,
  rK1 1 103 229,
  rJ1 1 17 271,
  rF2 2 69 13 73,
  sI2 82 29 103,
  rK1 10 40 23,
  sI2 54 31 97,
  rJ1 2 41 137,
  sF2 12 19 101,
  sF2 47 17 113,
  dI2 55 17 89,
  sF2 55 13 149,
  sG2 39 31 53,
  sI2 38 43 71,
  rK1 5 219 47,
  rJ1 9 2 31,
  rG2 3 41 19 29,
  sI2 14 37 83,
  rK1 3 28 79,
  sF2 40 37 53,
  rF2 4 69 17 29,
  rF2 8 85 13 19,
  rF2 2 46 23 43,
  rI2 3 56 17 61,
  rF2 9 103 13 17,
  sI2 11 53 59,
  rK1 1 131 241,
  rJ1 15 6 19,
  rJ1 22 153 13,
  rF2 2 50 19 53,
  dI2 18 37 43,
  rB4 3 2 5 17 19 23,
  rJ1 10 52 29,
  rI2 4 185 17 47,
  rK1 6 58 41,
  sF2 6 23 89,
  rK1 8 76 31,
  rJ1 5 107 59,
  rK1 1 57 251,
  rG2 3 34 19 31,
  sI2 14 19 173,
  sI2 11 37 89,
  dI2 32 17 97,
  rK1 2 200 127]

def orders21 := certs21.map fstP

lemma good21 : ∀ q ∈ orders21, Good q :=
  checkAll_sound certs21

def certs22 : CertTable := [
  rI2 6 53 19 29,
  rF2 4 94 17 31,
  sF2 30 13 163,
  rJ1 3 128 101,
  rK1 1 10 257,
  rF2 4 70 13 41,
  rJ1 5 27 61,
  dI2 46 23 73,
  rF2 3 54 23 31,
  rK1 7 68 37,
  dI2 17 19 89,
  rK1 9 32 29,
  rI2 4 197 23 37,
  rJ1 1 34 311,
  dI2 39 29 59,
  sI2 60 23 149,
  rF2 5 75 19 23,
  dI2 88 17 101,
  rI2 3 28 31 37,
  rJ1 1 29 313,
  rK1 5 71 53,
  rJ1 2 38 157,
  rK1 14 41 19,
  rK1 3 140 89,
  rF2 10 6 13 17,
  sI2 89 23 151,
  rI2 5 27 17 41,
  rJ1 1 14 317,
  rF2 9 41 13 19,
  dI2 22 17 103,
  rI2 5 13 19 37,
  dI2 53 41 43,
  dI2 98 29 61,
  rK1 2 41 137,
  rI2 4 52 19 47,
  rJ1 3 65 109,
  rK1 2 43 139,
  rI2 3 71 17 71,
  rK1 9 11 31,
  dI2 153 23 79,
  rJ1 1 34 331,
  rK1 1 138 281,
  rI2 5 28 17 43,
  rJ1 9 108 37,
  rK1 1 58 283,
  rI2 7 98 17 31,
  rK1 15 90 19,
  rJ1 11 108 31,
  rK1 17 93 17,
  rJ1 18 23 19,
  rJ1 8 237 43,
  rJ1 15 23 23,
  rK1 4 355 73,
  rK1 1 74 293,
  rJ1 1 11 347,
  rF2 11 21 13 17,
  rK1 8 46 37,
  rI2 12 122 17 19,
  rJ1 1 11 353,
  rK1 13 27 23,
  rJ1 5 28 71,
  rI2 10 40 17 23,
  rJ1 4 57 89,
  rJ1 21 29 17,
  rJ1 28 355 13,
  rJ1 16 155 23,
  rJ1 9 12 41,
  rJ1 7 42 53,
  rJ1 12 67 31,
  sJ2 55 13 29,
  sJ2 40 17 23,
  sJ2 43 13 31,
  rJ1 32 347 13,
  sJ2 54 17 29,
  sE4 75 7 13 19 23,
  sJ2 34 13 41,
  sJ2 43 19 29,
  sJ2 14 19 31,
  rJ2 2 150 13 23,
  sJ2 11 13 47,
  sJ2 6 17 37,
  rJ2 2 22 17 19,
  sE4 22 7 13 19 29,
  sJ2 130 19 37,
  sJ2 53 23 31,
  rJ2 2 151 13 29,
  rJ2 2 156 17 23,
  sJ2 43 13 61,
  rJ2 2 78 13 31,
  (1939939,10,4,[2,3,7,11,13,17,19]),
  sE4 12 7 17 19 29,
  sJ2 10 13 67,
  sJ2 30 17 53,
  sE4 61 11 13 17 29,
  rE4 2 29 7 13 17 23,
  sE4 47 7 13 17 47,
  sE4 2 7 13 19 43,
  rJ2 3 6 17 19,
  rJ2 2 154 17 29,
  rJ2 4 277 13 19]

def orders22 := certs22.map fstP

lemma good22 : ∀ q ∈ orders22, Good q :=
  checkAll_sound certs22

def certs23 : CertTable := [
  sE4 28 7 13 23 37,
  (2348347,2,9,[2,3,7,11,13,17,23]),
  sJ2 118 13 79,
  sE4 70 7 17 23 29,
  sE4 43 7 13 19 47,
  sE4 58 7 13 17 53,
  sJ2 88 29 37,
  sE4 264 7 13 23 41,
  rJ2 2 37 13 43,
  (2624623,5,57,[2,3,7,11,13,19,23]),
  sJ2 66 17 67,
  rE4 3 34 7 13 17 19,
  sE4 2 7 19 23 29,
  sJ2 60 13 89,
  sJ2 141 19 61,
  rE4 2 57 7 13 17 29,
  sE4 32 7 13 23 43,
  sE4 6 7 13 17 59,
  rJ2 4 122 13 23,
  rE4 2 6 11 13 17 19,
  sE4 32 7 13 17 61,
  sJ2 11 17 73,
  sE4 6 13 17 19 23,
  sE4 2 7 17 19 43,
  sJ2 54 19 67,
  rJ2 4 262 17 19,
  sE4 66 11 13 17 41,
  sE4 22 7 17 23 37,
  sE4 38 11 17 19 29,
  sJ2 12 17 79,
  sE4 194 7 13 17 67,
  sE4 140 7 13 31 37,
  sJ2 47 23 59,
  sE4 55 7 13 19 61,
  sE4 101 7 17 29 31,
  sE4 11 7 13 29 41,
  sE4 172 7 13 17 71,
  sE4 11 11 17 19 31,
  sE4 118 7 13 23 53,
  rJ2 3 27 13 37,
  rE4 2 76 11 13 17 23,
  sJ2 38 31 47,
  sE4 22 7 17 23 41,
  rJ2 2 262 17 43,
  sE4 62 7 13 17 73,
  sE4 74 7 13 29 43,
  rJ2 5 122 13 23,
  rJ2 4 257 13 29,
  sE4 28 7 17 23 43,
  sJ2 173 29 53,
  sJ2 59 23 67,
  rJ2 2 97 19 41,
  rJ2 2 41 13 61,
  sJ2 27 37 43,
  rJ2 3 103 13 41,
  rJ2 4 68 13 31,
  rJ2 5 51 17 19,
  rE4 2 78 7 13 17 41,
  sJ2 74 13 127,
  rJ2 3 14 19 29,
  rJ2 3 47 13 43,
  rJ2 7 75 13 19,
  rJ2 2 29 13 67,
  rJ2 4 118 19 23,
  rJ2 8 327 13 17,
  rJ3 1 11 13 19 23,
  rJ3 1 56 13 17 29,
  rJ3 1 86 13 19 29,
  rJ3 1 96 17 19 23,
  rJ3 1 6 13 17 37]

def orders23 := certs23.map fstP

lemma good23 : ∀ q ∈ orders23, Good q :=
  checkAll_sound certs23

end SunBatchPrime

namespace SunBatchPrime

/-- The prime orders of the reduced exceptional set (13 excluded). -/
def primeOrders : List ℕ :=
  orders0 ++ orders1 ++ orders2 ++ orders3 ++ orders4 ++ orders5 ++ orders6 ++ orders7 ++ orders8 ++ orders9 ++ orders10 ++ orders11 ++ orders12 ++ orders13 ++ orders14 ++ orders15 ++ orders16 ++ orders17 ++ orders18 ++ orders19 ++ orders20 ++ orders21 ++ orders22 ++ orders23

private theorem appendGood {p : ℕ → Prop} {s t : List ℕ}
    (a : ∀ q ∈ s, p q) (b : ∀ q ∈ t, p q) : ∀ q ∈ s ++ t, p q :=
  List.forall_mem_append.2 ⟨a,b⟩

set_option maxHeartbeats 4000000 in
lemma primeOrders_good : ∀ q ∈ primeOrders, Good q :=
  appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood (appendGood good0 good1) good2) good3) good4) good5) good6) good7) good8) good9) good10) good11) good12) good13) good14) good15) good16) good17) good18) good19) good20) good21) good22) good23

end SunBatchPrime

/- The order 13 has no reflection certificate for the offset +1; use an explicit cycle. -/
namespace SunBatchPrime

def nums13 : Fin 12 → ℕ := ![1,5,2,3,9,4,8,12,7,10,11,6]

def next13 (i : Fin 12) : Fin 12 := ⟨(i.val + 1) % 12, nMT _ (by norm_num)⟩

def unit13 (i : Fin 12) : (ZMod 13)ˣ :=
  ZMod.unitOfCoprime (nums13 i) ((by decide : ∀ j : Fin 12, (nums13 j).Coprime 13) i)

def value13 (i : Fin 12) : ZMod 13 := nums13 i * (nums13 (next13 i) : ZMod 13) + 1

lemma good_thirteen : Good 13 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hinj : InjF unit13 := by
    intro i j h
    exact (by decide : ∀ i j : Fin 12, (nums13 i : ZMod 13) = (nums13 j : ZMod 13) → i = j) i j
      (congrArg (fun x : (ZMod 13)ˣ => (x : ZMod 13)) h)
  have hc : fCd (Fin 12) = fCd (ZMod 13)ˣ := by
    rw [Fintype.card_fin, ZMod.card_units_eq_totient]; decide
  refine ⟨ofB unit13
    ((fBI unit13).mpr ⟨hinj, hc⟩), ?_⟩
  intro i
  change IsPrimitiveRoot (value13 i) 12
  apply IsPrimitiveRoot.mk_of_lt _ (by decide)
  · exact (by decide : ∀ j : Fin 12, (value13 j)^12 = 1) i
  · intro l hl hk
    exact (by decide : ∀ j r : Fin 12, 0 < r.val → (value13 j)^r.val ≠ 1) i ⟨l, hk⟩ hl

end SunBatchPrime

namespace SunFinish
def Circle (F : Type*) [Field F] (m : ℕ) : Prop :=
  ∃ a : Fin m ≃ Fˣ, ∀ i : Fin m,
    IsPrimitiveRoot ((a i : F) * (a ⟨(i.val+1)%m,nMT _ (by have := i.isLt; omega)⟩ : F) + 1) m

lemma transport {K F : Type*} [Field K] [Field F] {m : ℕ}
    (e : K ≃+* F) (h : Circle K m) : Circle F m := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a.trans (Units.mapEquiv e.toMulEquiv).toEquiv, ?_⟩
  intro i
  change IsPrimitiveRoot (e (a i : K) * e (a _ : K) + 1) m
  simpa using (ha i).map_of_injective e.injective

lemma of_prime_certificate (F : Type*) [Field F] [Fintype F] {q : ℕ}
    (hc : fCd F = q) (h : SunBatchPrime.Good q) : Circle F (fCd F-1) := by
  obtain ⟨hq, _, a, ha⟩ := h
  let : Fact q.Prime := ⟨hq⟩
  rw [hc]
  exact transport (FiniteField.ringEquivOfCardEq ((ZMod.card q).trans hc.symm)) ⟨a,ha⟩

end SunFinish

namespace SunBatchExtension.SunOddReflection

/-- Alternately traverse the subgroup generated by r and its coset A times that subgroup. -/
def vertex {G : Type*} [CommGroup G] (A r : G) {d : ℕ} (i : Fin (2*d)) : G :=
  if i.val % 2 = 0 then r ^ (i.val / 2) else A / r ^ (i.val / 2)

lemma cycle {F : Type*} [Field F] [Fintype Fˣ] {d : ℕ} (hd : 0 < d)
    (hc : fCd Fˣ = 2*d) (A r : Fˣ) (hr : IsPrimitiveRoot r d)
    (hcoset : ∀ k : ℕ, A ≠ r^k)
    (hA : IsPrimitiveRoot ((A : F) + 1) (2*d))
    (hB : IsPrimitiveRoot (((A*r : Fˣ) : F) + 1) (2*d)) :
    ∃ a : Fin (2*d) ≃ Fˣ, ∀ i : Fin (2*d),
      IsPrimitiveRoot ((a i : F) *
        (a ⟨(i.val + 1) % (2*d), nMT _ (by omega)⟩ : F) + 1) (2*d) := by
  have sep (i j : ℕ) : r^i ≠ A/r^j := by
    intro h
    exact hcoset (i+j) (by rw [pow_add]; rw [h]; simp)
  have inj : InjF (vertex A r (d := d)) := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    unfold vertex at h
    split at h <;> split at h
    · have := hr.pow_inj (by omega) (by omega) h
      exact extF (by omega)
    · exact (sep _ _ h).elim
    · exact (sep _ _ h.symm).elim
    · have he : r ^ (i.val / 2) = r ^ (j.val / 2) := by simpa using h
      have := hr.pow_inj (by omega) (by omega) he
      exact extF (by omega)
  let a := ofB (vertex A r (d := d))
    ((fBI _).mpr ⟨inj, by simp [hc]⟩)
  refine ⟨a, ?_⟩
  intro i
  let j : Fin (2*d) := ⟨(i.val+1)%(2*d), nMT _ (by omega)⟩
  change IsPrimitiveRoot (((vertex A r i : Fˣ) : F) * ((vertex A r j : Fˣ) : F) + 1) _
  rw [← Units.val_mul]
  have hi := i.isLt
  by_cases hlast : i.val+1 = 2*d
  · have hj : j.val = 0 := by simp [j, hlast]
    have ho : i.val % 2 ≠ 0 := by omega
    have he : i.val/2+1 = d := by omega
    have hpow : r^(i.val/2)*r=1 := by rw [← pow_succ, he]; exact hr.pow_eq_one
    have hprod : vertex A r i * vertex A r j = A*r := by
      simp [vertex, ho, hj]
      grind [div_eq_mul_inv, mul_eq_one_iff_inv_eq]
    rwa [hprod]
  · have hji : j.val=i.val+1 := nML (by omega)
    by_cases he : i.val%2=0
    · have ho : j.val%2≠0 := by omega
      have hdiv : j.val/2=i.val/2 := by omega
      have hp : vertex A r i * vertex A r j = A := by simp [vertex,he,ho,hdiv]
      rwa [hp]
    · have ho : j.val%2=0 := by omega
      have hdiv : j.val/2=i.val/2+1 := by omega
      have hp : vertex A r i * vertex A r j = A*r := by
        simp [vertex,he,ho,hdiv,pow_succ,← mul_assoc]
      rwa [hp]

end SunBatchExtension.SunOddReflection

namespace SunBatchExtension.SunOddLength
/-- The path 0,1,-1,2,-2,...,h,-h in a cyclic group of order 2h+1. -/
def slot (h : ℕ) (i : Fin (2*h+1)) : Fin (2*h+1) :=
  if h0 : i.val=0 then 0
  else if h1 : i.val%2=1 then ⟨(i.val+1)/2,by omega⟩
  else ⟨2*h+1-i.val/2,by omega⟩

lemma slot_inj (h : ℕ) : InjF (slot h) := by
  intro i j he
  have he' := congrArg Fin.val he
  apply extF
  dsimp [slot] at he'
  split at he' <;> split at he' <;> simp_all <;>
    (repeat' split at he') <;> simp_all <;> omega

lemma neighbor (h : ℕ) (i : Fin (2*h+1)) (hi : i.val+1<2*h+1) :
    ((slot h i).val + (slot h ⟨i.val+1, hi⟩).val) % (2*h+1) = if i.val%2=0 then 1 else 0 := by
  dsimp [slot]
  split_ifs <;> simp_all <;> first | (subst i; simp_all) | omega | (rw [Nat.mod_eq_sub_mod (by omega)]; rw [nML (by omega)]; omega)

lemma endpoints (h : ℕ) : (slot h 0).val=0 ∧
    (2*(slot h ⟨2*h,by omega⟩).val) % (2*h+1) = 1 % (2*h+1) := by
  constructor
  · simp [slot]
  · by_cases hh : h=0
    · subst h; decide
    · simp [slot, hh]
      rw [show 2*(2*h+1-h) = 1+(2*h+1) by omega, Nat.add_mod_right]
end SunBatchExtension.SunOddLength

namespace SunBatchExtension.SunEvenReflection
open SunOddLength

lemma cycle {F : Type*} [Field F] [CharP F 2] [Fintype Fˣ]
    {h : ℕ} (hh : 0 < h) (hc : fCd Fˣ = 2*h+1)
    (A B : Fˣ) (hr : IsPrimitiveRoot (B/A) (2*h+1))
    (hA : IsPrimitiveRoot ((A : F) + 1) (2*h+1))
    (hB : IsPrimitiveRoot ((B : F) + 1) (2*h+1))
    (hAB : IsPrimitiveRoot (((A*B : Fˣ) : F) + 1) (2*h+1)) :
    ∃ a : Fin (2*h+1) ≃ Fˣ, ∀ i : Fin (2*h+1),
      IsPrimitiveRoot ((a i : F) *
        (a ⟨(i.val+1)%(2*h+1),nMT _ (by omega)⟩ : F) + 1) (2*h+1) := by
  let r := B/A
  let s := A^(h+1)
  have hs : s*s=A := by
    dsimp [s]
    rw [← pow_add, show h+1+(h+1)= (2*h+1)+1 by omega, pow_succ, ← hc,
      pow_card_eq_one, one_mul]
  have hmod (z : ℕ) : r^(z%(2*h+1)) = r^z := by
    rw [hr.eq_orderOf]; exact pow_mod_orderOf r z
  let v (i : Fin (2*h+1)) := s*r^(slot h i).val
  have inj : InjF v := by
    intro i j eq
    have hpow : r^(slot h i).val = r^(slot h j).val := mul_left_cancel eq
    exact slot_inj h (extF (hr.pow_inj (slot h i).isLt (slot h j).isLt hpow))
  let a := ofB v ((fBI _).mpr ⟨inj,by simp [hc]⟩)
  refine ⟨a,?_⟩
  intro i
  let j : Fin (2*h+1) := ⟨(i.val+1)%(2*h+1),nMT _ (by omega)⟩
  change IsPrimitiveRoot (((v i : Fˣ) : F)*((v j : Fˣ) : F) + 1) _
  rw [← Units.val_mul]
  have hp : v i * v j = A*r^((slot h i).val+(slot h j).val) := by
    dsimp [v]; rw [pow_add,← hs]; ac_rfl
  by_cases hi : i.val+1 < 2*h+1
  · have hj : j=⟨i.val+1,hi⟩ := extF (nML hi)
    rw [hp, ← hmod, hj, neighbor h i hi]
    split
    · simpa [r] using hB
    · simpa using hA
  · have hi' : i=⟨2*h,by omega⟩ := extF (show i.val=2*h by omega)
    have hj : j=0 := by apply extF; simp [j,show i.val+1=2*h+1 by omega]
    let c := v i*v j
    have hc2 : c^2 = A*B := by
      dsimp [c]; rw [hp,hj, (endpoints h).1, add_zero, mul_pow, ← pow_mul, mul_comm _ 2,
        ← hmod,hi',(endpoints h).2,nML (by omega),pow_one]
      dsimp [r]; simp [sq,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
    apply IsPrimitiveRoot.of_map_of_injective (f := frobenius F 2) _ (frobenius_inj F 2)
    change IsPrimitiveRoot (frobenius F 2 ((c : F) + 1)) _
    rwa [map_add, map_one, frobenius_def, ← Units.val_pow_eq_pow_val, hc2]
end SunBatchExtension.SunEvenReflection

/-
Kernel-checkable replay for prime-power field orders `q = p^k`, `k ≥ 1`.

Elements of `F_p[x]/(x^k - c(x))` are coefficient lists over `ℕ` (low degree first); `c` is the
list with `x^k = Σ c_i x^i`. All arithmetic is structural recursion on lists with GMP-accelerated
`ℕ` operations, so `decide +kernel` evaluates it. Nothing about `c` is assumed: the quotient ring
`AdjoinRoot (X^k - c)` has `p^k` elements and the certificate exhibits an element of order
`p^k - 1` in it, which forces it to be a field. Uniqueness of finite fields then transports the
cyclic ordering to every field of that cardinality.
-/

namespace SunBatchExtension

open Polynomial

universe u

/- ### Coefficient-list arithmetic -/

def addL (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => ((x + y) % p) :: addL p a b

def smulL (p x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: b => (x * y % p) :: smulL p x b

def mulL (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: a, b => addL p (smulL p x b) (0 :: mulL p a b)

/-- One reduction step: replace `l = lo + x^k * hi` by `lo + c * hi`. -/
def red1 (p k : ℕ) (c l : List ℕ) : List ℕ := addL p (l.take k) (mulL p c (l.drop k))

/-- Identity on lists; forces the kernel to evaluate every entry to a literal. -/
def strict : List ℕ → List ℕ
  | [] => []
  | 0 :: t => 0 :: strict t
  | (m+1) :: t => (m+1) :: strict t

lemma strict_eq (l : List ℕ) : strict l = l := by
  induction l with
  | nil => rfl
  | cons x t ih => cases x <;> simp [strict, ih]

/-- Multiplication modulo `x^k - c`. -/
def mulR (p k : ℕ) (c a b : List ℕ) : List ℕ := strict ((red1 p k c)^[k-1] (mulL p a b))

/-- Binary exponentiation; the first numeric argument is fuel. -/
def powL (p k : ℕ) (c x : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => [1]
  | f+1, e =>
    if e = 0 then [1]
    else if e % 2 = 1 then
      mulR p k c (mulR p k c (powL p k c x f (e/2)) (powL p k c x f (e/2))) x
    else mulR p k c (powL p k c x f (e/2)) (powL p k c x f (e/2))

def addOne (p : ℕ) (l : List ℕ) : List ℕ := addL p l [1]

def oneL (k : ℕ) : List ℕ := 1 :: List.replicate (k-1) 0

def zeroL (k : ℕ) : List ℕ := List.replicate k 0

/-- Canonical form: exactly `k` coefficients, each below `p`. -/
def normB (p k : ℕ) (l : List ℕ) : Bool := (l.length == k) && l.all (fun x => decide (x < p))

def notOneB (p k : ℕ) (l : List ℕ) : Bool := normB p k l && (l != oneL k)

/-- `x` has multiplicative order `n`, tested on the primes in `ps`. -/
def orderB (p k : ℕ) (c x : List ℕ) (n : ℕ) (ps : List ℕ) : Bool :=
  (powL p k c x 64 n == oneL k) &&
    ps.all (fun q => decide (n % q ≠ 0) || notOneB p k (powL p k c x 64 (n/q)))

/- ### Evaluation in a commutative ring of characteristic `p` -/

def ev {S : Type*} [CommRing S] (α : S) : List ℕ → S
  | [] => 0
  | x :: l => (x : S) + α * ev α l

lemma cast_mod {S : Type*} [CommRing S] {p : ℕ} (hp : (p : S) = 0) (n : ℕ) :
    ((n % p : ℕ) : S) = n := by
  conv_rhs => rw [← Nat.div_add_mod n p]
  push_cast
  rw [hp]; simp

lemma ev_addL {S : Type*} [CommRing S] (α : S) {p : ℕ} (hp : (p : S) = 0) (a b : List ℕ) :
    ev α (addL p a b) = ev α a + ev α b := by
  induction a generalizing b with
  | nil => simp [addL, ev]
  | cons x a ih =>
    cases b with
    | nil => simp [addL, ev]
    | cons y b =>
      simp only [addL, ev, ih, cast_mod hp]
      push_cast; ring

lemma ev_smulL {S : Type*} [CommRing S] (α : S) {p : ℕ} (hp : (p : S) = 0) (x : ℕ)
    (b : List ℕ) : ev α (smulL p x b) = x * ev α b := by
  induction b with
  | nil => simp [smulL, ev]
  | cons y b ih =>
    simp only [smulL, ev, ih, cast_mod hp]
    push_cast; ring

lemma ev_mulL {S : Type*} [CommRing S] (α : S) {p : ℕ} (hp : (p : S) = 0) (a b : List ℕ) :
    ev α (mulL p a b) = ev α a * ev α b := by
  induction a with
  | nil => simp [mulL, ev]
  | cons x a ih =>
    simp only [mulL, ev_addL α hp, ev_smulL α hp, ev, ih]
    push_cast; ring

lemma ev_take_drop {S : Type*} [CommRing S] (α : S) (k : ℕ) (l : List ℕ) :
    ev α (l.take k) + α^k * ev α (l.drop k) = ev α l := by
  induction k generalizing l with
  | zero => simp [ev]
  | succ k ih =>
    cases l with
    | nil => simp [ev]
    | cons x l =>
      simp only [List.take_succ_cons, List.drop_succ_cons, ev]
      rw [← ih l]; ring

lemma ev_red1 {S : Type*} [CommRing S] (α : S) {p k : ℕ} {c : List ℕ} (hp : (p : S) = 0)
    (hc : ev α c = α^k) (l : List ℕ) : ev α (red1 p k c l) = ev α l := by
  rw [red1, ev_addL α hp, ev_mulL α hp, hc, ev_take_drop]

lemma ev_iter {S : Type*} [CommRing S] (α : S) {p k : ℕ} {c : List ℕ} (hp : (p : S) = 0)
    (hc : ev α c = α^k) (m : ℕ) (l : List ℕ) : ev α ((red1 p k c)^[m] l) = ev α l := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ih, ev_red1 α hp hc]

lemma ev_mulR {S : Type*} [CommRing S] (α : S) {p k : ℕ} {c : List ℕ} (hp : (p : S) = 0)
    (hc : ev α c = α^k) (a b : List ℕ) : ev α (mulR p k c a b) = ev α a * ev α b := by
  rw [mulR, strict_eq, ev_iter α hp hc, ev_mulL α hp]

lemma ev_powL {S : Type*} [CommRing S] (α : S) {p k : ℕ} {c : List ℕ} (hp : (p : S) = 0)
    (hc : ev α c = α^k) (x : List ℕ) :
    ∀ f e, e < 2^f → ev α (powL p k c x f e) = ev α x ^ e := by
  intro f
  induction f with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst this
    simp [powL, ev]
  | succ f ih =>
    intro e he
    rw [powL]
    by_cases h0 : e = 0
    · simp [h0, ev]
    · have hlt : e/2 < 2^f := by rw [pow_succ] at he; omega
      rw [if_neg h0]
      by_cases h1 : e % 2 = 1
      · rw [if_pos h1, ev_mulR α hp hc, ev_mulR α hp hc, ih _ hlt, ← pow_add, ← pow_succ]
        congr 1; omega
      · rw [if_neg h1, ev_mulR α hp hc, ih _ hlt, ← pow_add]
        congr 1; omega

lemma ev_addOne {S : Type*} [CommRing S] (α : S) {p : ℕ} (hp : (p : S) = 0)
    (l : List ℕ) : ev α (addOne p l) = ev α l + 1 := by
  simp [addOne, ev_addL α hp, ev]

lemma ev_replicate {S : Type*} [CommRing S] (α : S) (m : ℕ) :
    ev α (List.replicate m 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ev, ih]

lemma ev_oneL {S : Type*} [CommRing S] (α : S) (k : ℕ) : ev α (oneL k) = 1 := by
  simp [oneL, ev, ev_replicate]

lemma normB_oneL {p k : ℕ} (hp : 1 < p) (hk : 0 < k) : normB p k (oneL k) = true := by
  simp only [normB, oneL, bAT, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.length_cons, List.length_replicate, List.mem_cons, List.mem_replicate]
  refine ⟨by omega, ?_⟩
  rintro x (rfl | ⟨-, rfl⟩) <;> omega

lemma normB_zeroL {p k : ℕ} (hp : 0 < p) : normB p k (zeroL k) = true := by
  simp only [normB, zeroL, bAT, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.length_replicate, List.mem_replicate, true_and]
  rintro x ⟨-, rfl⟩
  exact hp

lemma orderB_sound {S : Type*} [CommRing S] (α : S) {p k : ℕ} {c : List ℕ}
    (hp : (p : S) = 0) (hc : ev α c = α^k)
    (hone : ∀ l, normB p k l = true → ev α l = 1 → l = oneL k)
    {x : List ℕ} {n : ℕ} {ps : List ℕ} (hn : 0 < n) (hn' : n < 2^64)
    (hps : ∀ q, q.Prime → q ∣ n → q ∈ ps) (h : orderB p k c x n ps = true) :
    IsPrimitiveRoot (ev α x) n := by
  simp only [orderB, notOneB, bAT, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
  refine IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_of_pow_and_pow_div_prime hn ?_ ?_)
  · rw [← ev_powL α hp hc x 64 n hn', h.1, ev_oneL]
  · intro q hq hqn hx
    rcases h.2 q (hps q hq hqn) with h1 | ⟨h1, h2⟩
    · exact h1 (nMZ hqn)
    · refine h2 (hone _ h1 ?_)
      rw [ev_powL α hp hc x 64 _ (lt_of_le_of_lt (Nat.div_le_self _ _) hn')]
      exact hx

/- ### Trial-division primality -/

/-- Trial division from `k` upwards; arguments are fuel and `k`. -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, k => if p < k*k then true else if p % k = 0 then false else noDiv p f (k+1)

lemma noDiv_sound (p : ℕ) :
    ∀ f k, noDiv p f k = true → ∀ m, k ≤ m → m*m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro k h; simp [noDiv] at h
  | succ f ih =>
    intro k h m hkm hmp hdvd
    unfold noDiv at h
    by_cases h1 : p < k*k
    · have := Nat.mul_le_mul hkm hkm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : p % k = 0
      · simp [h2] at h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
        · exact h2 (nMZ hdvd)
        · exact ih _ h m hlt hmp hdvd

def primeB (p : ℕ) : Bool := decide (2 ≤ p) && noDiv p p 2

lemma primeB_sound {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, bAT, decide_eq_true_eq] at h
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1, fun m hm hs =>
    noDiv_sound p p 2 h.2 m hm (Nat.le_sqrt.mp hs)⟩

lemma mem_of_prime_dvd {ps : List ℕ} {n q : ℕ} (hps : ∀ x ∈ ps, x.Prime)
    (hn : ps.prod ^ 64 % n = 0) (hq : q.Prime) (hqn : q ∣ n) : q ∈ ps := by
  have h1 : q ∣ ps.prod := hq.dvd_of_dvd_pow (hqn.trans (Nat.dvd_of_mod_eq_zero hn))
  obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).mp h1
  rwa [(Nat.prime_dvd_prime_iff_eq hq (hps a ha)).mp hqa]

/- ### The quotient ring is a field -/

lemma isField_of_primitive {R : Type*} [CommRing R] [Finite R] {x : R} {n : ℕ}
    (hcard : nCd R = n + 1) (hn : 0 < n) (hx : IsPrimitiveRoot x n) : IsField R := by
  classical
  have : Fintype R := fF R
  have : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hunit : ∀ i, i < n → x^i * x^(n-i) = 1 := fun i hi => by
    rw [← pow_add, Nat.add_sub_cancel' hi.le, hx.pow_eq_one]
  let T : Finset R := (Finset.range n).image (fun i => x^i)
  have hT : T.card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact hx.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
  have hsub : T ⊆ Finset.univ.erase 0 := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_erase.mpr ⟨fun h0 => ?_, inU _⟩
    have := hunit i (Finset.mem_range.mp hi)
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hEq : T = Finset.univ.erase 0 := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_erase_of_mem (inU _), Finset.card_univ,
      ← nCf, hcard, hT]
    simp)
  refine ⟨exists_pair_ne R, mul_comm, fun {a} ha => ?_⟩
  have : a ∈ T := by rw [hEq]; exact Finset.mem_erase.mpr ⟨ha, inU _⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp this
  exact ⟨_, hunit i (Finset.mem_range.mp hi)⟩

lemma coeff_ev (p : ℕ) (l : List ℕ) (i : ℕ) :
    (ev (X : (ZMod p)[X]) l).coeff i = ((l.getD i 0 : ℕ) : ZMod p) := by
  induction l generalizing i with
  | nil => simp [ev]
  | cons x l ih =>
    cases i with
    | zero => simp [ev, coeff_natCast_ite]
    | succ i => simp [ev, coeff_natCast_ite, ih]

lemma degree_ev_lt (p : ℕ) {k : ℕ} (l : List ℕ) (hl : l.length ≤ k) :
    (ev (X : (ZMod p)[X]) l).degree < k := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_ev, List.getD_eq_default _ _ (hl.trans hm), Nat.cast_zero]

lemma ev_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) (l : List ℕ) :
    φ (ev a l) = ev (φ a) l := by
  induction l with
  | nil => simp [ev]
  | cons x l ih => simp [ev, ih]

/-- A field of `p^k` elements with a root `α` of `x^k - c` over which coefficient lists in
canonical form are faithful. -/
structure Model (p k : ℕ) (c : List ℕ) (K : Type) [Field K] (α : K) : Prop where
  finite : Finite K
  hp : (p : K) = 0
  hc : ev α c = α^k
  card : nCd K = p^k
  inj : ∀ l l', normB p k l = true → normB p k l' = true → ev α l = ev α l' → l = l'

lemma Model.one {p k : ℕ} {c : List ℕ} {K : Type} [Field K] {α : K} (M : Model p k c K α)
    (hp : 1 < p) (hk : 0 < k) : ∀ l, normB p k l = true → ev α l = 1 → l = oneL k :=
  fun l hl h1 => M.inj l (oneL k) hl (normB_oneL hp hk) (by rw [h1, ev_oneL])

lemma exists_model {p k : ℕ} {c : List ℕ} (hp : p.Prime) (hk : 0 < k) (hck : c.length = k)
    (x ps : List ℕ) {n : ℕ} (hn : p^k = n + 1) (hn0 : 0 < n) (hn' : n < 2^64)
    (hps : ∀ q, q.Prime → q ∣ n → q ∈ ps) (h : orderB p k c x n ps = true) :
    ∃ (K : Type) (_ : Field K) (α : K), Model p k c K α := by
  have : Fact p.Prime := ⟨hp⟩
  let f : (ZMod p)[X] := X^k - ev (X : (ZMod p)[X]) c
  have hdeg : (ev (X : (ZMod p)[X]) c).degree < k := degree_ev_lt p c hck.le
  have hmonic : f.Monic := monic_X_pow_sub hdeg
  have hfdeg : f.degree = k := by
    change (X^k - ev (X : (ZMod p)[X]) c).degree = (k : WithBot ℕ)
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  let α : AdjoinRoot f := AdjoinRoot.root f
  have hpS : ((p : ℕ) : AdjoinRoot f) = 0 := by
    rw [← map_natCast (AdjoinRoot.of f), ZMod.natCast_self, map_zero]
  have hmk : ∀ l, ev α l = AdjoinRoot.mk f (ev X l) := fun l => by
    rw [ev_map, AdjoinRoot.mk_X]
  have hcS : ev α c = α^k := by
    have h0 : AdjoinRoot.mk f (X^k - ev (X : (ZMod p)[X]) c) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, ← hmk, sub_eq_zero] at h0
    exact h0.symm
  have hinj : ∀ l l', normB p k l = true → normB p k l' = true → ev α l = ev α l' → l = l' := by
    intro l l' hl hl' h
    simp only [normB, bAT, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
      at hl hl'
    rw [hmk, hmk, AdjoinRoot.mk_eq_mk] at h
    have hlt : (ev X l - ev X l' : (ZMod p)[X]).degree < f.degree := by
      rw [hfdeg]
      exact (degree_sub_le _ _).trans_lt
        (max_lt (degree_ev_lt p l hl.1.le) (degree_ev_lt p l' hl'.1.le))
    have hz := eq_zero_of_dvd_of_degree_lt h hlt
    apply List.ext_getElem (hl.1.trans hl'.1.symm)
    intro i h1 h2
    have hco := congrArg (fun g => Polynomial.coeff g i) hz
    simp only [coeff_sub, coeff_ev, coeff_zero, sub_eq_zero] at hco
    rw [getE _ _ h1, getE _ _ h2, ZMod.natCast_eq_natCast_iff',
      nML (hl.2 _ (List.getElem_mem h1)),
      nML (hl'.2 _ (List.getElem_mem h2))] at hco
    exact hco
  let pb := AdjoinRoot.powerBasis' hmonic
  have hdim : pb.dim = k := natDegree_eq_of_degree_eq_some hfdeg
  let e := pb.basis.equivFun
  have : Finite (AdjoinRoot f) := Finite.of_equiv _ e.toEquiv.symm
  have hcard : nCd (AdjoinRoot f) = p^k := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin, hdim]
  have hone : ∀ l, normB p k l = true → ev α l = 1 → l = oneL k :=
    fun l hl h1 => hinj l (oneL k) hl (normB_oneL hp.one_lt hk) (by rw [h1, ev_oneL])
  have hprim := orderB_sound α hpS hcS hone hn0 hn' hps h
  have hF : IsField (AdjoinRoot f) := isField_of_primitive (by rw [hcard, hn]) hn0 hprim
  let : Field (AdjoinRoot f) := hF.toField
  exact ⟨AdjoinRoot f, inferInstance, α, ⟨inferInstance, hpS, hcS, hcard, hinj⟩⟩

/- ### Conclusions -/

/-- The units of `F` have a cyclic ordering of length `n` in which every product of neighbours,
plus one, is a primitive `n`-th root of unity. -/
def Good (F : Type*) [Field F] (n : ℕ) : Prop :=
  ∃ h : 0 < n, ∃ a : Fin n ≃ Fˣ, ∀ i : Fin n,
    IsPrimitiveRoot ((a i : F) * (a ⟨(i.val + 1) % n, nMT _ h⟩ : F) + 1) n

lemma Good.transport {K F : Type*} [Field K] [Field F] (e : K ≃+* F) {n : ℕ}
    (h : Good K n) : Good F n := by
  obtain ⟨hn, a, ha⟩ := h
  refine ⟨hn, a.trans (Units.mapEquiv e.toMulEquiv).toEquiv, fun i => ?_⟩
  have := (ha i).map_of_injective e.injective
  simpa using this

/-- Every field with `q` elements is `Good` with cycle length `q-1`. -/
def GoodOrder (q : ℕ) : Prop :=
  ∀ (F : Type u) [Field F] [Fintype F], fCd F = q → Good F (q-1)

lemma goodOrder_of_model {q : ℕ} {K : Type} [Field K] [Finite K] (hcard : nCd K = q)
    (h : Good K (q-1)) : GoodOrder.{u} q := by
  intro F _ _ hF
  have := fF K
  exact h.transport (FiniteField.ringEquivOfCardEq
    (by rw [← nCf, hcard, hF]))

/-- Shared side conditions: `p` prime, modulus of degree `k`, `ps` contains every prime
dividing `p^k - 1`. -/
def baseB (p k : ℕ) (c ps : List ℕ) : Bool :=
  primeB p && decide (0 < k) && (c.length == k) && decide (p^k < 2^64) && decide (3 < p^k) &&
    ps.all primeB && decide (ps.prod ^ 64 % (p^k-1) = 0)

lemma baseB_sound {p k : ℕ} {c ps : List ℕ} (h : baseB p k c ps = true) :
    p.Prime ∧ 0 < k ∧ c.length = k ∧ p^k < 2^64 ∧ 3 < p^k ∧
      ∀ q, q.Prime → q ∣ p^k-1 → q ∈ ps := by
  simp only [baseB, bAT, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hp, hk⟩, hck⟩, h64⟩, h3⟩, hprime⟩, hprod⟩ := h
  exact ⟨primeB_sound hp, hk, hck, h64, h3, fun q hq hqn =>
    mem_of_prime_dvd (fun x hx => primeB_sound (hprime x hx)) hprod hq hqn⟩

lemma not_primitive_one {K : Type*} [Field K] {n : ℕ} (hn : 2 < n) :
    ¬ IsPrimitiveRoot (1 : K) n := fun h => by
  have := nLD (by norm_num) (h.dvd_of_pow_eq_one 2 (by simp))
  omega

/- ### Odd characteristic: reflection certificate -/

/-- `a` is a non-square, `r = b/a` generates the squares, and `a+1`, `b+1` are primitive. -/
def checkOdd (p k : ℕ) (c a r b ps : List ℕ) : Bool :=
  baseB p k c ps && decide ((p^k-1) % 2 = 0) &&
    (mulR p k c a r == b) &&
    notOneB p k (powL p k c a 64 ((p^k-1)/2)) &&
    orderB p k c r ((p^k-1)/2) ps &&
    orderB p k c (addOne p a) (p^k-1) ps &&
    orderB p k c (addOne p b) (p^k-1) ps

lemma checkOdd_sound {p k : ℕ} {c a r b ps : List ℕ} (h : checkOdd p k c a r b ps = true) :
    GoodOrder.{u} (p^k) := by
  simp only [checkOdd, bAT, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hbase, heven⟩, hab⟩, hAd⟩, hr⟩, hA⟩, hB⟩ := h
  obtain ⟨hp, hk, hck, h64, h3, hps⟩ := baseB_sound hbase
  obtain ⟨d, hd⟩ : ∃ d, p^k - 1 = 2*d := ⟨(p^k-1)/2, by omega⟩
  have hdiv : (p^k-1)/2 = d := by omega
  rw [hdiv] at hAd hr
  have hpsd : ∀ q, q.Prime → q ∣ d → q ∈ ps := fun q hq hqd =>
    hps q hq (hd ▸ Dvd.dvd.mul_left hqd 2)
  obtain ⟨K, _, α, M⟩ := exists_model hp hk hck (addOne p a) ps (n := p^k-1)
    (by omega) (by omega) (by omega) hps hA
  have := M.finite
  have hone := M.one hp.one_lt hk
  have pA := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps hA
  have pB := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps hB
  have pr := orderB_sound α M.hp M.hc hone (n := d) (by omega) (by omega) hpsd hr
  rw [ev_addOne α M.hp] at pA pB
  have hmul : ev α a * ev α r = ev α b := by rw [← ev_mulR α M.hp M.hc, hab]
  simp only [notOneB, bAT, bne_iff_ne] at hAd
  have hAd' : ev α a ^ d ≠ 1 := fun hx =>
    hAd.2 (hone _ hAd.1 (by rw [ev_powL α M.hp M.hc a 64 d (by omega)]; exact hx))
  have hA0 : ev α a ≠ 0 := by
    intro h0
    rw [h0, zero_add] at pA
    exact not_primitive_one (by omega) pA
  have hr0 : ev α r ≠ 0 := by
    intro h0
    have := pr.pow_eq_one
    rw [h0, zero_pow (by omega)] at this
    exact zero_ne_one this
  refine goodOrder_of_model M.card ?_
  let A' : Kˣ := uM _ hA0
  let r' : Kˣ := uM _ hr0
  have : Fintype Kˣ := fF _
  have key : ∀ m, m = 2*d → Good K m := by
    rintro m rfl
    refine ⟨by omega, ?_⟩
    refine SunOddReflection.cycle (by omega) ?_ A' r' ?_ ?_ ?_ ?_
    · rw [← nCf, Nat.card_units, M.card]; omega
    · exact IsPrimitiveRoot.coe_units_iff.mp pr
    · intro j he
      apply hAd'
      have : ev α a = ev α r ^ j := by
        simpa [A', r'] using congrArg (fun u : Kˣ => (u : K)) he
      rw [this, ← pow_mul, Nat.mul_comm, pow_mul, pr.pow_eq_one, one_pow]
    · rw [← hd]; exact pA
    · rw [← hd]; simpa [A', r', hmul] using pB
  exact key _ hd

/- ### Characteristic two: reflection certificate -/

/-- `r = b/a`, and `r`, `a+1`, `b+1`, `ab+1` are all primitive. -/
def checkEven (k : ℕ) (c a r b ps : List ℕ) : Bool :=
  baseB 2 k c ps &&
    (mulR 2 k c a r == b) &&
    orderB 2 k c r (2^k-1) ps &&
    orderB 2 k c (addOne 2 a) (2^k-1) ps &&
    orderB 2 k c (addOne 2 b) (2^k-1) ps &&
    orderB 2 k c (addOne 2 (mulR 2 k c a b)) (2^k-1) ps

lemma checkEven_sound {k : ℕ} {c a r b ps : List ℕ} (h : checkEven k c a r b ps = true) :
    GoodOrder.{u} (2^k) := by
  simp only [checkEven, bAT, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hbase, hab⟩, hr⟩, hA⟩, hB⟩, hAB⟩ := h
  obtain ⟨hp, hk, hck, h64, h3, hps⟩ := baseB_sound hbase
  obtain ⟨m, hm⟩ : ∃ m, 2^k - 1 = 2*m + 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    have : 0 < 2^j := by positivity
    exact ⟨2^j - 1, by rw [pow_succ]; omega⟩
  obtain ⟨K, _, α, M⟩ := exists_model hp hk hck (addOne 2 a) ps (n := 2^k-1)
    (by omega) (by omega) (by omega) hps hA
  have := M.finite
  have hone := M.one hp.one_lt hk
  have pA := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps hA
  have pB := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps hB
  have pr := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps hr
  have pAB := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps hAB
  rw [ev_addOne α M.hp] at pA pB pAB
  rw [ev_mulR α M.hp M.hc] at pAB
  have hmul : ev α a * ev α r = ev α b := by rw [← ev_mulR α M.hp M.hc, hab]
  have hA0 : ev α a ≠ 0 := by
    intro h0
    rw [h0, zero_add] at pA
    exact not_primitive_one (by omega) pA
  have hr0 : ev α r ≠ 0 := by
    intro h0
    have := pr.pow_eq_one
    rw [h0, zero_pow (by omega)] at this
    exact zero_ne_one this
  refine goodOrder_of_model M.card ?_
  let A' : Kˣ := uM _ hA0
  let r' : Kˣ := uM _ hr0
  have : Fintype Kˣ := fF _
  have : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr M.hp
  have key : ∀ n, n = 2*m + 1 → Good K n := by
    rintro n rfl
    refine ⟨by omega, ?_⟩
    refine SunEvenReflection.cycle (by omega) ?_ A' (A' * r') ?_ ?_ ?_ ?_
    · rw [← nCf, Nat.card_units, M.card]; omega
    · rw [mul_div_cancel_left, ← hm]
      exact IsPrimitiveRoot.coe_units_iff.mp pr
    · rw [← hm]; exact pA
    · rw [← hm]; simpa [A', r', hmul] using pB
    · rw [← hm]; simpa [A', r', hmul] using pAB
  exact key _ hm

/- ### Explicit Hamiltonian cycle -/

/-- `L` lists all nonzero elements once and every cyclic neighbour product plus one is
primitive. -/
def checkCycle (p k : ℕ) (c : List ℕ) (L : List (List ℕ)) (ps : List ℕ) : Bool :=
  baseB p k c ps && (L.length == p^k-1) && L.all (normB p k) && L.all (· != zeroL k) &&
    decide L.Nodup &&
    (List.range (p^k-1)).all (fun i =>
      orderB p k c (addOne p (mulR p k c (L.getD i []) (L.getD ((i+1) % (p^k-1)) [])))
        (p^k-1) ps)

lemma checkCycle_sound {p k : ℕ} {c : List ℕ} {L : List (List ℕ)} {ps : List ℕ}
    (h : checkCycle p k c L ps = true) : GoodOrder.{u} (p^k) := by
  simp only [checkCycle, bAT, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hbase, hlen⟩, hnorm⟩, hnz⟩, hnodup⟩, hedge⟩ := h
  obtain ⟨hp, hk, hck, h64, h3, hps⟩ := baseB_sound hbase
  obtain ⟨K, _, α, M⟩ := exists_model hp hk hck _ ps (n := p^k-1)
    (by omega) (by omega) (by omega) hps (hedge 0 (by omega))
  have := M.finite
  have hone := M.one hp.one_lt hk
  have hmem : ∀ i, i < p^k-1 → L.getD i [] ∈ L := fun i hi => by
    rw [getE _ _ (by omega)]
    exact List.getElem_mem _
  have h0 : ∀ i : Fin (p^k-1), ev α (L.getD i.val []) ≠ 0 := by
    intro i hz
    refine hnz _ (hmem i.val i.isLt) (M.inj _ _ (hnorm _ (hmem i.val i.isLt))
      (normB_zeroL hp.pos) ?_)
    rw [hz, zeroL, ev_replicate]
  let v : Fin (p^k-1) → Kˣ := fun i => uM _ (h0 i)
  have : Fintype Kˣ := fF _
  have hinj : InjF v := by
    intro i j hij
    have h1 : ev α (L.getD i.val []) = ev α (L.getD j.val []) :=
      congrArg (fun u : Kˣ => (u : K)) hij
    have h2 := M.inj _ _ (hnorm _ (hmem i.val i.isLt)) (hnorm _ (hmem j.val j.isLt)) h1
    rw [getE _ _ (by omega), getE _ _ (by omega)] at h2
    exact extF ((hnodup.getElem_inj_iff).mp h2)
  have hcard : fCd (Fin (p^k-1)) = fCd Kˣ := by
    rw [Fintype.card_fin, ← nCf, Nat.card_units, M.card]
  refine goodOrder_of_model M.card ⟨by omega,
    ofB v ((fBI v).mpr ⟨hinj, hcard⟩), ?_⟩
  intro i
  have := orderB_sound α M.hp M.hc hone (by omega) (by omega) hps (hedge i.val i.isLt)
  rw [ev_addOne α M.hp, ev_mulR α M.hp M.hc] at this
  exact this

/- ### Batches -/

/-- A certificate for one prime-power order. -/
inductive Cert where
  | odd (p k : ℕ) (c a r b ps : List ℕ)
  | even (k : ℕ) (c a r b ps : List ℕ)
  | cycle (p k : ℕ) (c : List ℕ) (L : List (List ℕ)) (ps : List ℕ)

def Cert.order : Cert → ℕ
  | .odd p k _ _ _ _ _ => p^k
  | .even k _ _ _ _ _ => 2^k
  | .cycle p k _ _ _ => p^k

def Cert.check : Cert → Bool
  | .odd p k c a r b ps => checkOdd p k c a r b ps
  | .even k c a r b ps => checkEven k c a r b ps
  | .cycle p k c L ps => checkCycle p k c L ps

lemma Cert.sound : ∀ {x : Cert}, x.check = true → GoodOrder.{u} x.order
  | .odd _ _ _ _ _ _ _, h => checkOdd_sound h
  | .even _ _ _ _ _ _, h => checkEven_sound h
  | .cycle _ _ _ _ _, h => checkCycle_sound h

def checkAll (l : List Cert) : Bool := l.all Cert.check

lemma checkAll_sound {l : List Cert} (h : checkAll l = true) :
    ∀ q ∈ l.map Cert.order, GoodOrder.{u} q := by
  intro q hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  exact Cert.sound (List.all_eq_true.mp h x hx)

end SunBatchExtension

namespace SunBatchExtension

universe u

def certs0 : List Cert := [
  .even 3 [1,1,0] [0,1,0] [0,0,1] [1,1,0] [7],
  .even 6 [1,1,0,0,0,0] [0,1,1,0,0,0] [1,0,1,1,1,1] [0,0,0,1,0,0] [3,7],
  .even 8 [1,0,1,1,1,0,0,0] [1,1,0,0,0,0,0,0] [1,1,0,0,1,1,1,1] [0,0,0,1,0,0,0,0] [3,5,17],
  .odd 3 6 [1,2,0,0,0,0] [2,2,0,0,0,0] [1,0,2,1,2,1] [1,0,1,0,0,0] [2,7,13],
  .odd 41 2 [29,40] [0,1] [25,24] [40,1] [2,3,5,7],
  .odd 59 2 [57,58] [0,1] [52,51] [16,1] [2,3,5,29],
  .odd 83 2 [81,82] [3,1] [23,72] [8,1] [2,3,7,41],
  .odd 113 2 [103,112] [0,1] [90,89] [14,1] [2,3,7,19],
  .odd 149 2 [146,148] [0,1] [146,145] [12,1] [2,3,5,37],
  .odd 239 2 [226,238] [0,1] [70,69] [59,1] [2,3,5,7,17],
  .odd 379 2 [369,378] [16,1] [277,209] [68,1] [2,3,5,7,19],
  .odd 911 2 [874,910] [32,1] [643,185] [66,1] [2,3,5,7,13,19]]

def orders0 : List ℕ := [8,64,256,729,1681,3481,6889,12769,22201,57121,143641,829921]

lemma certs0_ok : checkAll certs0 = true := by decide +kernel

lemma certs0_orders : certs0.map Cert.order = orders0 := by decide +kernel

lemma good0 : ∀ q ∈ orders0, GoodOrder.{u} q :=
  certs0_orders ▸ checkAll_sound certs0_ok

end SunBatchExtension

namespace SunBatchExtension

universe u

def certs1 : List Cert := [
  .odd 3 2 [1,2] [0,1] [1,2] [2,2] [2],
  .odd 3 4 [1,2,0,0] [0,1,0,0] [0,0,1,0] [0,0,0,1] [2,5],
  .odd 17 2 [14,16] [1,2] [16,14] [0,1] [2,3],
  .odd 29 2 [26,28] [7,2] [10,8] [22,2] [2,3,5,7],
  .odd 43 2 [40,42] [1,1] [1,31] [37,1] [2,3,7,11],
  .odd 61 2 [59,60] [0,1] [57,56] [10,1] [2,3,5,31],
  .odd 89 2 [83,88] [52,1] [42,69] [79,1] [2,3,5,11],
  .odd 11 4 [9,10,0,0] [3,3,0,0] [3,7,4,7] [0,9,0,0] [2,3,5,61],
  .odd 151 2 [139,150] [0,1] [50,49] [16,1] [2,3,5,19],
  .odd 281 2 [278,280] [13,1] [237,74] [49,1] [2,3,5,7,47],
  .odd 419 2 [417,418] [0,1] [203,202] [15,1] [2,3,5,7,11,19],
  .odd 1429 2 [1396,1428] [10,1] [176,1092] [20,1] [2,3,5,7,11,13,17]]

def orders1 : List ℕ := [9,81,289,841,1849,3721,7921,14641,22801,78961,175561,2042041]

lemma certs1_ok : checkAll certs1 = true := by decide +kernel

lemma certs1_orders : certs1.map Cert.order = orders1 := by decide +kernel

lemma good1 : ∀ q ∈ orders1, GoodOrder.{u} q :=
  certs1_orders ▸ checkAll_sound certs1_ok

end SunBatchExtension

namespace SunBatchExtension

universe u

def certs2 : List Cert := [
  .even 4 [1,1,0,0] [0,1,0,0] [0,1,0,0] [0,0,1,0] [3,5],
  .odd 11 2 [4,10] [0,1] [3,2] [8,1] [2,3,5],
  .odd 7 3 [5,4,0] [3,2,0] [1,2,1] [6,2,0] [2,3,19],
  .odd 31 2 [19,30] [8,1] [26,23] [25,1] [2,3,5],
  .odd 13 3 [7,12,0] [6,1,0] [4,9,5] [7,1,0] [2,3,61],
  .even 12 [1,1,0,0,1,0,1,0,0,0,0,0] [0,1,0,0,0,0,0,0,0,0,0,0] [0,1,0,0,0,0,0,0,0,0,0,0] [0,0,1,0,0,0,0,0,0,0,0,0] [3,5,7,13],
  .odd 101 2 [98,100] [10,1] [63,38] [11,1] [2,3,5,17],
  .odd 5 6 [3,4,0,0,0,0] [0,1,0,0,0,0] [4,1,0,0,0,4] [2,0,1,0,0,0] [2,3,7,31],
  .odd 13 4 [11,12,12,0] [2,1,0,0] [7,3,4,11] [5,2,0,0] [2,3,5,7,17],
  .odd 307 2 [302,306] [0,1] [61,60] [7,1] [2,3,7,11,17],
  .odd 461 2 [459,460] [6,1] [392,14] [19,1] [2,3,5,7,11,23]]

def orders2 : List ℕ := [16,121,343,961,2197,4096,10201,15625,28561,94249,212521]

lemma certs2_ok : checkAll certs2 = true := by decide +kernel

lemma certs2_orders : certs2.map Cert.order = orders2 := by decide +kernel

lemma good2 : ∀ q ∈ orders2, GoodOrder.{u} q :=
  certs2_orders ▸ checkAll_sound certs2_ok

end SunBatchExtension

namespace SunBatchExtension

universe u

def certs3 : List Cert := [
  .cycle 5 2 [3,4] [[1,0],[0,1],[4,2],[4,3],[1,1],[1,3],[4,0],[0,4],[1,2],[2,3],[3,2],[4,4],[3,1],[2,1],[2,0],[0,3],[4,1],[3,3],[3,0],[0,2],[1,4],[2,2],[2,4],[3,4]] [2,3],
  .odd 5 3 [3,2,0] [0,1,0] [2,0,2] [1,1,0] [2,31],
  .odd 19 2 [17,18] [3,1] [6,7] [4,1] [2,3,5],
  .even 10 [1,0,0,1,0,0,0,0,0,0] [1,1,0,0,0,0,0,0,0,0] [0,1,0,0,0,0,0,0,0,0] [0,1,1,0,0,0,0,0,0,0] [3,11,31],
  .odd 47 2 [34,46] [0,1] [4,3] [8,1] [2,3,23],
  .odd 67 2 [55,66] [27,1] [41,50] [38,1] [2,3,11,17],
  .odd 103 2 [98,102] [0,1] [78,77] [27,1] [2,3,13,17],
  .odd 131 2 [117,130] [0,1] [19,18] [10,1] [2,3,5,11,13],
  .odd 181 2 [163,180] [0,1] [141,140] [14,1] [2,3,5,7,13],
  .odd 311 2 [294,310] [0,1] [257,256] [2,1] [2,3,5,13,31],
  .odd 571 2 [568,570] [9,1] [397,236] [10,1] [2,3,5,11,13,19]]

def orders3 : List ℕ := [25,125,361,1024,2209,4489,10609,17161,32761,96721,326041]

lemma certs3_ok : checkAll certs3 = true := by decide +kernel

lemma certs3_orders : certs3.map Cert.order = orders3 := by decide +kernel

lemma good3 : ∀ q ∈ orders3, GoodOrder.{u} q :=
  certs3_orders ▸ checkAll_sound certs3_ok

end SunBatchExtension

namespace SunBatchExtension

universe u

def certs4 : List Cert := [
  .odd 3 3 [2,1,0] [1,1,0] [1,2,1] [0,1,0] [2,13],
  .odd 13 2 [11,12] [0,1] [1,12] [2,2] [2,3,7],
  .odd 23 2 [16,22] [0,1] [13,12] [8,1] [2,3,11],
  .odd 11 3 [7,10,0] [1,2,0] [4,1,9] [9,2,0] [2,5,7,19],
  .odd 7 4 [2,4,6,0] [4,1,0,0] [4,6,6,2] [6,1,0,0] [2,3,5],
  .odd 71 2 [60,70] [0,1] [52,51] [7,1] [2,3,5,7],
  .odd 109 2 [103,108] [0,1] [34,33] [20,1] [2,3,5,11],
  .odd 137 2 [131,136] [0,1] [114,113] [7,1] [2,3,17,23],
  .odd 211 2 [208,210] [12,1] [77,89] [24,1] [2,3,5,7,53],
  .odd 331 2 [320,330] [0,1] [325,324] [77,1] [2,3,5,11,83],
  .odd 659 2 [649,658] [0,1] [656,655] [40,1] [2,3,5,7,11,47]]

def orders4 : List ℕ := [27,169,529,1331,2401,5041,11881,18769,44521,109561,434281]

lemma certs4_ok : checkAll certs4 = true := by decide +kernel

lemma certs4_orders : certs4.map Cert.order = orders4 := by decide +kernel

lemma good4 : ∀ q ∈ orders4, GoodOrder.{u} q :=
  certs4_orders ▸ checkAll_sound certs4_ok

end SunBatchExtension

namespace SunBatchExtension

universe u

def certs5 : List Cert := [
  .odd 7 2 [4,6] [1,1] [1,3] [6,1] [2,3],
  .odd 3 5 [2,1,0,0,0] [1,1,0,0,0] [1,2,1,2,1] [0,1,0,0,0] [2,11],
  .odd 5 4 [3,3,4,0] [0,1,0,0] [3,3,0,3] [4,2,0,0] [2,3,13],
  .odd 37 2 [32,36] [16,1] [29,8] [17,1] [2,3,19],
  .odd 53 2 [48,52] [0,1] [41,40] [12,1] [2,3,13],
  .odd 79 2 [76,78] [10,1] [20,33] [22,1] [2,3,5,13],
  .odd 23 3 [20,22,0] [1,1,0] [17,15,8] [16,1,0] [2,7,11,79],
  .odd 139 2 [137,138] [0,1] [66,65] [9,1] [2,3,5,7,23],
  .odd 229 2 [223,228] [10,1] [9,50] [19,1] [2,3,5,19,23],
  .odd 349 2 [347,348] [0,1] [346,345] [8,1] [2,3,5,7,29],
  .odd 859 2 [857,858] [0,1] [851,850] [18,1] [2,3,5,11,13,43]]

def orders5 : List ℕ := [49,243,625,1369,2809,6241,12167,19321,52441,121801,737881]

lemma certs5_ok : checkAll certs5 = true := by decide +kernel

lemma certs5_orders : certs5.map Cert.order = orders5 := by decide +kernel

lemma good5 : ∀ q ∈ orders5, GoodOrder.{u} q :=
  certs5_orders ▸ checkAll_sound certs5_ok

end SunBatchExtension

namespace SunBatchExtension

universe u

/-- The nonprime prime-power orders of the reduced exceptional set. -/
def extensionOrders : List ℕ := [8,9,16,25,27,49,64,81,121,125,169,243,256,289,343,361,529,625,729,841,961,1024,1331,1369,1681,1849,2197,2209,2401,2809,3481,3721,4096,4489,5041,6241,6889,7921,10201,10609,11881,12167,12769,14641,15625,17161,18769,19321,22201,22801,28561,32761,44521,52441,57121,78961,94249,96721,109561,121801,143641,175561,212521,326041,434281,737881,829921,2042041]

lemma extensionOrders_perm : extensionOrders.Perm (orders0 ++ orders1 ++ orders2 ++ orders3 ++ orders4 ++ orders5) := by decide +kernel

lemma extensionOrders_good : ∀ q ∈ extensionOrders, GoodOrder.{u} q := by
  intro q h
  have allGood : ∀ x ∈ orders0 ++ orders1 ++ orders2 ++ orders3 ++ orders4 ++ orders5, GoodOrder.{u} x := by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨good0, good1⟩, good2⟩, good3⟩, good4⟩, good5⟩
  exact allGood q (extensionOrders_perm.mem_iff.mp h)

end SunBatchExtension

namespace SunSieve
open Finset

def localFactor (p : ℕ) : ℚ := (p-1 : ℕ)^2 / (4*(p : ℚ))
def smallPart (p : ℕ) : ℚ := (if p=2 then 1/8 else 1) *
  (if p=3 then 1/3 else 1) * (if p=5 then 4/5 else 1)
def step (p e : ℕ) : ℚ := (p:ℚ)^(e-1) * (if p≤5 then 1 else localFactor p)
def cost (n : ℕ) : ℚ := ∏ p ∈ n.primeFactors, step p (n.factorization p)
def ratio (n : ℕ) : ℚ := (n.totient:ℚ)^2 / (4^n.primeFactors.card * n)

lemma local_ge_one {p : ℕ} (hp : p.Prime) (h : 5<p) : 1 ≤ localFactor p := by
  have h7 : 7 ≤ p := by
    by_contra! hh; have : p=6 := by omega
    subst p; exact (by decide : ¬ nPr 6) hp
  have hq : (7:ℚ) ≤ p := by exact_mod_cast h7
  unfold localFactor
  rw [castS (by omega : 1≤p),nC1,le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hq)]

lemma step_ge_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : (p:ℚ)^(e-1) ≤ step p e := by
  unfold step; split_ifs with h
  · simp
  · exact le_mul_of_one_le_right (by positivity) (local_ge_one hp (by omega))

lemma step_ge_one {p : ℕ} (hp : p.Prime) (e : ℕ) : 1 ≤ step p e :=
  (one_le_pow₀ (by exact_mod_cast hp.one_le)).trans (step_ge_pow hp e)

lemma local_split {p : ℕ} (hp : p.Prime) (e : ℕ) :
    smallPart p * step p e = (p:ℚ)^(e-1)*localFactor p := by
  by_cases h : p≤5
  · interval_cases p <;> norm_num [smallPart,step,localFactor] at *
    all_goals ring
  · simp [step,smallPart,h,show p≠2 by omega,show p≠3 by omega,show p≠5 by omega]

lemma min_small (s : Finset ℕ) : (1:ℚ)/30 ≤ ∏ p ∈ s, smallPart p := by
  simp only [smallPart, prod_mul_distrib, prod_ite_eq']
  split_ifs <;> norm_num

lemma ratio_eq {n : ℕ} (hn : n≠0) :
    ratio n = (∏ p ∈ n.primeFactors, smallPart p) * cost n := by
  have hf : (n.totient:ℚ) = ∏ p ∈ n.primeFactors,
      ((p:ℚ)^(n.factorization p-1) * (p-1 : ℕ)) := by
    exact_mod_cast (Nat.totient_eq_prod_factorization hn)
  have hd : (n:ℚ) = ∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn)
  unfold ratio cost
  rw [hf, ← prod_pow]
  nth_rw 1 [hd]
  rw [← Finset.prod_const (s := n.primeFactors) (b := (4:ℚ)), ← prod_mul_distrib,
    ← prod_div_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [local_split (primeF hp)]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ((primeF hp).factorization_pos_of_dvd hn (dvdF hp)).ne'
  rw [hk, Nat.succ_sub_one, pow_succ (p:ℚ) k]
  unfold localFactor
  have h₀ : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne'
  field_simp

lemma cost_lt {n : ℕ} (hn : 0<n) (hbad : n.totient^2 < 16*4^n.primeFactors.card*n) :
    cost n < 480 := by
  have hr : ratio n < 16 := by
    apply (div_lt_iff₀ (show 0 < (4:ℚ)^n.primeFactors.card*n by positivity)).mpr
    exact_mod_cast (by simpa [mul_assoc] using hbad : n.totient^2 < 16*(4^n.primeFactors.card*n))
  rw [ratio_eq hn.ne'] at hr
  have hc : 0 ≤ cost n := Finset.prod_nonneg fun p hp =>
    (step_ge_one (primeF hp) _).trans' (by norm_num)
  nlinarith [mul_nonneg (sub_nonneg.mpr (min_small n.primeFactors)) hc]

lemma step_le_cost {n p : ℕ} (hp : p ∈ n.primeFactors) :
    step p (n.factorization p) ≤ cost n := by
  have hs : {p} ⊆ n.primeFactors := Finset.singleton_subset_iff.mpr hp
  simpa [cost] using Finset.prod_le_prod_of_subset_of_one_le
    (f := fun q => step q (n.factorization q)) hs
    (fun q hq => (show 0 ≤ (1:ℚ) by norm_num).trans
      (step_ge_one (primeF (hs hq)) _))
    (fun q hq _ => step_ge_one (primeF hq) _)

lemma factor_bounds {n p : ℕ} (hp : p ∈ n.primeFactors) (hcost : cost n < 480) :
    p < 1922 ∧ n.factorization p < 10 := by
  have hs := (step_le_cost hp).trans_lt hcost
  have hprime := primeF hp
  have hpow := (step_ge_pow hprime (n.factorization p)).trans_lt hs
  constructor
  · by_contra! hh
    have hq : (1922:ℚ) ≤ p := by exact_mod_cast hh
    have hp0 : 0 < (p:ℚ) := by linarith
    have hge : 480 ≤ localFactor p := by
      unfold localFactor
      rw [castS (by omega : 1≤p),nC1,le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hq)]
    have hle : localFactor p ≤ step p (n.factorization p) := by
      rw [step,if_neg (by omega : ¬p≤5)]
      exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by exact_mod_cast hprime.one_le))
    linarith
  · by_contra! hh
    have h₁ : (2:ℚ)^9 ≤ (p:ℚ)^9 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hprime.two_le) _
    have h₂ : (p:ℚ)^9 ≤ (p:ℚ)^(n.factorization p-1) :=
      pow_le_pow_right₀ (by exact_mod_cast hprime.one_le) (by omega)
    norm_num at h₁
    linarith

def budgetFactor (p e : ℕ) : ℚ := if e=0 then 1 else step p e

def graphM (n : ℕ) : ℕ := 1+Nat.sqrt ((2^n.primeFactors.card-1)^2*(n+1))

lemma floor_graphM (n : ℕ) : ⌊1+((2:ℝ)^n.primeFactors.card-1)*sqR (n+1:ℕ)⌋₊ = graphM n := by
  let w : ℕ := 2^n.primeFactors.card-1
  have hw₁ : 1≤(2:ℕ)^n.primeFactors.card := Nat.one_le_pow _ _ (by decide)
  have hw : (w : ℝ) = (2:ℝ)^n.primeFactors.card-1 := by
    simp [w,castS hw₁]
  rw [← hw, show (w:ℝ)*sqR (n+1:ℕ) = sqR ((w^2*(n+1):ℕ):ℝ) by
    rw [Nat.cast_mul,Nat.cast_pow,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]]
  rw [add_comm,Nat.floor_add_one (by positivity), Real.nat_floor_real_sqrt_eq_nat_sqrt]
  simp [w,graphM,Nat.add_comm]

lemma graph_bad_implies_bad {n : ℕ} (hn : 2≤n) (h : n.totient < 3*graphM n+1) :
    n.totient^2 < 16*4^n.primeFactors.card*n := by
  let W := (2:ℕ)^n.primeFactors.card
  let w := W-1
  let s := Nat.sqrt (w^2*(n+1))
  have hW : 1 ≤ W := Nat.one_le_pow _ _ (by decide)
  have hcast : (w:ℝ) = W-1 := by simp [w,castS hW]
  have hs : (s:ℝ)^2 ≤ (w:ℝ)^2*((n:ℝ)+1) := by exact_mod_cast (Nat.sqrt_le' (w^2*(n+1)))
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hroot := Real.sq_sqrt (show 0≤(n:ℝ) by positivity)
  have hroot₁ : 1 ≤ sqR n := by nlinarith [sqN (n:ℝ)]
  have hh : (3*(s:ℝ))^2 ≤ (4*(w:ℝ)*sqR n)^2 := by
    simp only [mul_pow,hroot]
    nlinarith [mul_nonneg (sq_nonneg (w:ℝ)) (show 0≤7*(n:ℝ)-9 by linarith)]
  have hbound := (sq_le_sq₀ (by positivity) (by positivity)).mp hh
  have hnum : n.totient < 3*s+4 := by change n.totient < 3*(1+s)+1 at h; omega
  have hr : (n.totient:ℝ) < 4*(W:ℝ)*sqR n := by
    have hh' : (n.totient:ℝ) < 3*(s:ℝ)+4 := by exact_mod_cast hnum
    rw [hcast] at hbound
    nlinarith
  have hsq := (sq_lt_sq₀ (by positivity) (by positivity)).mpr hr
  have hWsq : W^2 = 4^n.primeFactors.card := by
    dsimp [W]; rw [← pow_mul,Nat.mul_comm, pow_mul]; norm_num
  simp only [mul_pow,hroot] at hsq
  have hWreal : (W:ℝ)^2 = 4^n.primeFactors.card := by exact_mod_cast hWsq
  rw [hWreal] at hsq
  norm_num at hsq
  exact_mod_cast hsq

def fieldExceptions : Set ℕ := {q | 7<q ∧ (q-1).totient < 3*graphM (q-1)+1 ∧ IsPrimePow q}

lemma fieldExceptions_iff (n : ℕ) : n+1 ∈ fieldExceptions ↔
    7<n+1 ∧ n.totient < 3*graphM n+1 ∧ IsPrimePow (n+1) := by
  simp [fieldExceptions]

end SunSieve

namespace SunSieve
open Finset
/-- Integer numerator and denominator of the relaxed local factor. -/
def up (p e : Nat) : Nat :=
  if e=0 then 1 else p^(e-1)*(if p≤5 then 1 else (p-1)^2)
def down (p e : Nat) : Nat := if e=0 ∨ p≤5 then 1 else 4*p
def phiPart (p e : Nat) : Nat := if e=0 then 1 else p^(e-1)*(p-1)
def wPart (e : Nat) : Nat := if e=0 then 1 else 2

lemma down_pos {p e : Nat} : 0<down p e := by unfold down; split_ifs <;> omega
lemma budget_eq (p e : Nat) : budgetFactor p e = (up p e : ℚ)/(down p e : ℚ) := by
  by_cases he : e=0 <;> by_cases hp : p≤5 <;> simp [budgetFactor,step,localFactor,up,down,he,hp,mul_div_assoc]

lemma cutoff {p q e : Nat} (hp : 5<p) (hle : p≤q) (he : e≠0) :
    ((p-2:ℕ):ℚ)/4 ≤ budgetFactor q e := by
  have hq : ¬q≤5 := by omega
  have hq₀ : 0<(q:ℚ) := by exact_mod_cast (by omega : 0<q)
  have hq₁ : 1≤(q:ℚ) := by exact_mod_cast (by omega : 1≤q)
  have hlocal : ((p-2:ℕ):ℚ)/4 ≤ localFactor q := by
    unfold localFactor
    rw [castS (by omega : 2≤p),castS (by omega : 1≤q),le_div_iff₀ (by positivity)]
    push_cast
    have hle' : (p:ℚ)≤q := by exact_mod_cast hle
    nlinarith [mul_nonneg (sub_nonneg.mpr hle') hq₀.le]
  exact hlocal.trans (by simp only [budgetFactor,he,if_false,step,hq]
                         exact le_mul_of_one_le_left (by unfold localFactor; positivity) (one_le_pow₀ hq₁))

structure Node where
  value : Nat
  phi : Nat
  w : Nat
deriving DecidableEq, Repr

def Node.take (s : Node) (p e : Nat) : Node :=
  ⟨s.value*p^e,s.phi*phiPart p e,s.w*wPart e⟩

def visit (leaf : Node → Bool) : List Nat → Nat → Nat → Node → Bool
  | [], _, _, s => leaf s
  | p::ps, u,v,s =>
    if 5<p ∧ 4*u ≤ (p-2)*v then leaf s else
      (List.range 10).all fun e =>
        if up p e*v < u*down p e then
          visit leaf ps (u*down p e) (v*up p e) (s.take p e)
        else true

def finish (s : Node) (ps : List Nat) (e : Nat → Nat) : Node :=
  ⟨s.value * (ps.map fun q => q^(e q)).prod,
   s.phi * (ps.map fun q => phiPart q (e q)).prod,
   s.w * (ps.map fun q => wPart (e q)).prod⟩

lemma finish_cons (s : Node) (p : Nat) (ps : List Nat) (e : Nat → Nat) :
    finish s (p::ps) e = finish (s.take p (e p)) ps e := by
  simp [finish,Node.take,Nat.mul_assoc]

lemma finish_zero (s : Node) (ps : List Nat) (e : Nat → Nat) (hz : ∀ q∈ps,e q=0) :
    finish s ps e = s := by
  induction ps generalizing s with
  | nil => simp [finish]
  | cons p ps ih =>
    rw [finish_cons,ih _ (fun q hq => hz q (by simp [hq]))]
    simp [Node.take,hz p (by simp),phiPart,wPart]

lemma single_weight (ps : List Nat) (e : Nat → Nat)
    (hpos : ∀ q∈ps,1≤budgetFactor q (e q)) {p : Nat} (hp : p∈ps) :
    budgetFactor p (e p) ≤ (ps.map (fun q => budgetFactor q (e q))).prod := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    have ht : 1 ≤ (ps.map (fun r => budgetFactor r (e r))).prod := by
      apply List.one_le_prod; intro z hz
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz; exact hpos r (by simp [hr])
    simp only [List.map_cons,List.prod_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact le_mul_of_one_le_right (by linarith [hpos p (by simp)]) ht
    · exact (ih (fun r hr => hpos r (by simp [hr])) hp).trans
        (le_mul_of_one_le_left (by linarith) (hpos q (by simp)))

lemma visit_sound (leaf : Node → Bool) (ps : List Nat) (u v : Nat) (s : Node) (e : Nat → Nat)
    (hsort : ps.Pairwise (·≤·)) (hpos : ∀ q∈ps,1≤budgetFactor q (e q))
    (he : ∀ q∈ps,e q<10) (hv : 0<v)
    (hb : (ps.map (fun q => budgetFactor q (e q))).prod * (v:ℚ) < u)
    (hcheck : visit leaf ps u v s = true) : leaf (finish s ps e) = true := by
  induction ps generalizing s u v with
  | nil => simpa [visit,finish] using hcheck
  | cons p ps ih =>
    by_cases hstop : 5<p ∧ 4*u ≤ (p-2)*v
    · have hz : ∀ q∈p::ps,e q=0 := by
        intro q hq
        by_contra hne
        have hle : p≤q := by rcases List.mem_cons.mp hq with rfl | ht; exact le_rfl; exact (List.pairwise_cons.mp hsort).1 q ht
        have hl := (cutoff hstop.1 hle hne).trans (single_weight _ _ hpos hq)
        have hstop' : (4:ℚ)*u ≤ (p-2:ℕ)*(v:ℚ) := by exact_mod_cast hstop.2
        nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0≤(v:ℚ) by positivity)]
      rw [finish_zero _ _ _ hz]
      simpa [visit,hstop] using hcheck
    · simp only [visit,if_neg hstop,List.all_eq_true] at hcheck
      have hw := single_weight _ _ hpos (lMS ..)
      have hw' := (mul_le_mul_of_nonneg_right hw (show 0≤(v:ℚ) by positivity)).trans_lt hb
      rw [budget_eq] at hw'
      have hd : 0<(down p (e p):ℚ) := by exact_mod_cast (@down_pos p (e p))
      have htest : up p (e p)*v < u*down p (e p) := by
        exact_mod_cast ((div_lt_iff₀ hd).mp (by simpa [div_mul_eq_mul_div] using hw' :
          ((up p (e p):ℚ)*v)/down p (e p)<u))
      have hrun := hcheck (e p) (List.mem_range.mpr (he p (by simp)))
      rw [if_pos htest] at hrun
      rw [finish_cons]
      apply ih _ _ _ (List.pairwise_cons.mp hsort).2 (fun q hq => hpos q (by simp [hq]))
        (fun q hq => he q (by simp [hq])) _ _ hrun
      · have hp' := hpos p (by simp)
        rw [budget_eq] at hp'
        have : (0:ℚ)<up p (e p) := (div_pos_iff_of_pos_right hd).mp (by linarith)
        exact Nat.mul_pos hv (by exact_mod_cast this)
      · simp only [List.map_cons,List.prod_cons,budget_eq p (e p)] at hb
        push_cast
        field_simp [hd.ne'] at hb
        linarith only [show (up p (e p):ℚ) * (ps.map (fun q => budgetFactor q (e q))).prod * v <
          u*down p (e p) by linarith only [hb]]

inductive KeyTree where
  | nil
  | node (k : Nat) (l r : KeyTree)
deriving Inhabited

def KeyTree.has : KeyTree → Nat → Bool
  | .nil,_ => false
  | .node k l r,q => if q<k then l.has q else if k<q then r.has q else true

def KeyTree.keys : KeyTree → List Nat
  | .nil => []
  | .node k l r => l.keys ++ k::r.keys

lemma KeyTree.mem_of_has (t : KeyTree) (q : Nat) (h : t.has q) : q∈t.keys := by
  induction t with
  | nil => simp [has] at h
  | node k l r hl hr =>
    simp only [has] at h
    simp only [keys,lMA,List.mem_cons]
    split at h
    · exact inL (hl h)
    · split at h
      · exact inR (inR (hr h))
      · exact inR (inL (by omega))

def seekDiv (q : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | f+1,d => if q%d=0 then d else if q<d*d then 1 else seekDiv q f (d+1)

def splitWitness (q : Nat) : Bool :=
  let d := Nat.gcd q ((seekDiv q 6000 2)^32)
  let c := q/d
  decide (1<d ∧ 1<c ∧ d*c=q ∧ Nat.gcd d c=1)

lemma splitWitness_sound {q : Nat} (hs : splitWitness q) : ¬IsPrimePow q := by
  intro hpow
  let d := Nat.gcd q ((seekDiv q 6000 2)^32)
  let c := q/d
  have hh : 1<d ∧ 1<c ∧ d*c=q ∧ d.Coprime c := of_decide_eq_true hs
  have hd := hh.2.2.2.isPrimePow_dvd_mul hpow
  obtain h|h := hd.mp (hh.2.2.1 ▸ dvd_rfl)
  · have hle := nLD (by omega : 0<d) h
    have hlt : d < d*c := by simpa using Nat.mul_lt_mul_of_pos_left hh.2.1 (by omega : 0<d)
    omega
  · have hle := nLD (by omega : 0<c) h
    have hlt : c < d*c := by simpa using Nat.mul_lt_mul_of_pos_right hh.1 (by omega : 0<c)
    omega

def leafTest (t : KeyTree) (s : Node) : Bool :=
  let q := s.value+1
  let cutoff := (s.phi - 4)/3+1
  decide (q≤7) || (decide (4 ≤ s.phi) && decide ((s.w-1)^2*q < cutoff^2)) || t.has q || splitWitness q

lemma leafTest_sound {t : KeyTree} {n : Nat} (h : leafTest t ⟨n,n.totient,2^n.primeFactors.card⟩)
    (hb : 7<n+1 ∧ n.totient < 3*graphM n+1 ∧ IsPrimePow (n+1)) : n+1 ∈ t.keys := by
  simp only [leafTest,Bool.or_eq_true,bAT,decide_eq_true_eq] at h
  rcases h with ((h|⟨hφ,hs⟩)|h)|h
  · omega
  · have hlt : Nat.sqrt ((2^n.primeFactors.card-1)^2*(n+1)) < (n.totient-4)/3+1 := Nat.sqrt_lt.mpr (by simpa only [← pow_two] using hs)
    unfold graphM at hb
    omega
  · exact t.mem_of_has _ h
  · exact (splitWitness_sound h hb.2.2).elim

end SunSieve

namespace SunSieve
lemma visit_small (p : Nat) (hp : p≤5) (leaf : Node → Bool) (ps : List Nat)
    (u v : Nat) (s : Node)
    (h : ∀ i : Fin 10, up p i.val*v < u*down p i.val →
      visit leaf ps (u*down p i.val) (v*up p i.val) (s.take p i.val)) :
    visit leaf (p::ps) u v s := by
  rw [visit,if_neg (by omega),List.all_eq_true]
  intro i hi
  split_ifs with he
  · exact h ⟨i,List.mem_range.mp hi⟩ he
  · rfl

end SunSieve

open SunSieve
namespace SunSieveLiteral
-- Split at the first key of each certificate block and distribute the extra orders among
-- those blocks. keys_eq checks the ordered list of all 2439 entries against the certificates.
def balanced : Nat → List Nat → KeyTree
  | 0, _ => .nil
  | h+1, xs =>
    let m := xs.length / 2
    match xs[m]? with
    | none => .nil
    | some x => .node x (balanced h (xs.take m)) (balanced h (xs.drop (m+1)))

def weave : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | d+1, x::xs, y::ys => if x < y then x::weave d xs (y::ys) else y::weave d (x::xs) ys

open SunBatchPrime in
def table : KeyTree :=
  (.node 47059
    (.node 9931
      (.node 2731
        (.node 673
          (balanced 8 (weave 170 orders0 [8,9,13,16,25,27,49,64,81,121,125,169,243,256,289,343,361,529,625]))
          (.node 1663
            (balanced 8 (weave 170 orders1.tail [729,841,961,1024,1331,1369]))
            (balanced 8 (weave 170 orders2.tail [1681,1849,2197,2209,2401]))))
        (.node 4271
          (balanced 8 (weave 170 orders3.tail [2809,3481,3721,4096]))
          (.node 7177
            (balanced 8 (weave 170 orders4.tail [4489,5041,6241,6889]))
            (balanced 8 (weave 170 orders5.tail [7921])))))
      (.node 19231
        (.node 12979
          (balanced 8 (weave 170 orders6.tail [10201,10609,11881,12167,12769]))
          (.node 16087
            (balanced 8 (weave 170 orders7.tail [14641,15625]))
            (balanced 8 (weave 170 orders8.tail [17161,18769]))))
        (.node 23371
          (balanced 8 (weave 170 orders9.tail [19321,22201,22801]))
          (.node 30091
            (balanced 8 (weave 170 orders10.tail [28561]))
            (balanced 8 (weave 170 orders11.tail [32761,44521]))))))
    (.node 139921
      (.node 89611
        (.node 61909
          (balanced 8 (weave 170 orders12.tail [52441,57121]))
          (.node 74551
            (balanced 8 orders13.tail)
            (balanced 8 (weave 170 orders14.tail [78961]))))
        (.node 102811
          (balanced 8 (weave 170 orders15.tail [94249,96721]))
          (.node 119311
            (balanced 8 (weave 170 orders16.tail [109561]))
            (balanced 8 (weave 170 orders17.tail [121801])))))
      (.node 551311
        (.node 242971
          (balanced 8 (weave 170 orders18.tail [143641,175561,212521]))
          (.node 424271
            (balanced 8 (weave 170 orders19.tail [326041]))
            (balanced 8 (weave 170 orders20.tail [434281]))))
        (.node 694261
          (balanced 8 orders21.tail)
          (.node 2323231
            (balanced 8 (weave 170 orders22.tail [737881,829921,2042041]))
            (balanced 8 orders23.tail))))))


def rest : List Nat := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913]
def primes := 2::3::5::rest
end SunSieveLiteral

open SunSieve Finset
namespace SunSieveLiteral
def divisorsToTry : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43]
def primeScreen (n : Nat) := decide (2≤n) && divisorsToTry.all fun d => decide (n=d ∨ n%d ≠ 0)

lemma primeScreen_of_prime {p : Nat} (hp : p.Prime) : primeScreen p := by
  simp only [primeScreen,bAT,decide_eq_true_eq,List.all_eq_true]
  refine ⟨hp.two_le,?_⟩
  intro d hd
  by_cases h : p=d
  · exact inL h
  · refine inR fun hm => ?_
    have hh : divisorsToTry.all (fun d => decide (1<d)) = true := by decide
    have hd' : 1<d := of_decide_eq_true (List.all_eq_true.mp hh d hd)
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with he|he <;> omega

lemma quick_primes : primes = (List.range 1922).filter primeScreen := by decide +kernel
lemma prime_contains (p : Nat) (h : p<1922) (hp : p.Prime) : p∈primes := by
  rw [quick_primes]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr h,primeScreen_of_prime hp⟩

lemma primes_sorted_lt : primes.Pairwise (·<·) := by
  rw [← List.isChain_iff_pairwise]
  decide +kernel
lemma primes_sorted : primes.Pairwise (·≤·) := primes_sorted_lt.imp (fun h => Nat.le_of_lt h)
lemma primes_nodup : primes.Nodup := primes_sorted_lt.imp (fun h => Nat.ne_of_lt h)
end SunSieveLiteral
namespace SunSieve
open Finset
lemma universal_quick_coverage (t : KeyTree) (ps : List Nat)
    (hdu : ps.Nodup) (hcontains : ∀ p, p<1922 → p.Prime → p∈ps) (hsort : ps.Pairwise (·≤·))
    (test : visit (leafTest t) ps 480 1 ⟨1,1,1⟩)
    {n : Nat} (hb : n+1 ∈ fieldExceptions) : n+1 ∈ t.keys := by
  have hfield := (fieldExceptions_iff n).mp hb
  have hn : 0<n := by omega
  have hc := cost_lt hn (graph_bad_implies_bad (by omega) hfield.2.1)
  have hsub : n.primeFactors ⊆ ps.toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (hcontains p (factor_bounds hp hc).1 (primeF hp))
  have hz {p : Nat} (h : p ∉ n.primeFactors) : n.factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (show p ∉ n.factorization.support from h)
  have hpos {p : Nat} (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 :=
    ((primeF hp).factorization_pos_of_dvd hn.ne' (dvdF hp)).ne'
  have reduce (f : Nat → Nat → Nat) (h₀ : ∀ q, f q 0=1) :
      (ps.map (fun p => f p (n.factorization p))).prod =
      ∏ p ∈ n.primeFactors,f p (n.factorization p) := by
    rw [← List.prod_toFinset _ hdu,← Finset.prod_subset hsub (fun x _ hx => by rw [hz hx,h₀])]
  have result := visit_sound (leafTest t) ps 480 1 ⟨1,1,1⟩ (fun p => n.factorization p) hsort
    (fun p _ => by
      by_cases hp : p ∈ n.primeFactors
      · simp [budgetFactor,hpos hp,step_ge_one (primeF hp)]
      · simp [budgetFactor,hz hp])
    (fun p hp => by by_cases h : p∈n.primeFactors; exact (factor_bounds h hc).2; simp [hz h])
    (by decide) (by
      simp only [nC1,mul_one,Nat.cast_ofNat]
      rw [← List.prod_toFinset _ hdu, ← Finset.prod_subset hsub (fun x _ hx => by simp [budgetFactor,hz hx])]
      convert hc using 1
      unfold cost; apply prod_congr rfl; intro p hp; simp [budgetFactor,hpos hp]) test
  have hv := reduce (fun p e => p^e) (by simp)
  have hφ := reduce phiPart (by simp [phiPart])
  have hw := reduce (fun _ e => wPart e) (by simp [wPart])
  rw [← Nat.prod_primeFactors_pow_factorization hn.ne'] at hv
  have hφ' : (ps.map (fun p => phiPart p (n.factorization p))).prod = n.totient := by
    rw [hφ,Nat.totient_eq_prod_factorization hn.ne',Nat.prod_factorization_eq_prod_primeFactors]
    apply prod_congr rfl; intro p hp; simp [phiPart,hpos hp]
  have hw' : (ps.map (fun p => wPart (n.factorization p))).prod = 2^n.primeFactors.card := by
    rw [hw,← Finset.prod_const (s:=n.primeFactors) (b:=2)]
    apply prod_congr rfl; intro p hp; simp [wPart,hpos hp]
  apply leafTest_sound _ hfield
  simpa only [finish,one_mul,hv,hφ',hw'] using result

end SunSieve

open SunSieve
namespace SunSieveLiteral

def gone {α : Sort _} {P : Prop} (hP : P) (hn : ¬ P := by decide) : α := False.elim (hn hP)
end SunSieveLiteral

open SunSieve
namespace SunSieveLiteral
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b0 : visit (leafTest table) (3::5::rest) 480 1 ⟨1,1,1⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b1 : visit (leafTest table) (3::5::rest) 480 1 ⟨2,1,2⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b2 : visit (leafTest table) (3::5::rest) 480 2 ⟨4,2,2⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b3 : visit (leafTest table) (3::5::rest) 480 4 ⟨8,4,2⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b4 : visit (leafTest table) (3::5::rest) 480 8 ⟨16,8,2⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b5 : visit (leafTest table) (3::5::rest) 480 16 ⟨32,16,2⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b6 : visit (leafTest table) (3::5::rest) 480 32 ⟨64,32,2⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b7 : visit (leafTest table) (3::5::rest) 480 64 ⟨128,64,2⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b8 : visit (leafTest table) (3::5::rest) 480 128 ⟨256,128,2⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma b9 : visit (leafTest table) (3::5::rest) 480 256 ⟨512,256,2⟩ = true := by
  apply visit_small 3 (by decide)
  intro i hi
  fin_cases i
  all_goals first | exact gone hi (by decide) | decide +kernel
lemma b : visit (leafTest table) (2::3::5::rest) 480 1 ⟨1,1,1⟩ = true := by
  apply visit_small 2 (by decide)
  intro i hi
  fin_cases i
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
end SunSieveLiteral

namespace SunSieveLiteral
open SunSieve
lemma coverage {n : Nat} (h : n+1 ∈ fieldExceptions) : n+1 ∈ table.keys :=
  universal_quick_coverage table primes primes_nodup prime_contains primes_sorted b h
end SunSieveLiteral

open SunSieve
namespace SunSieveLiteral
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
lemma keys_eq : table.keys = weave 2439 SunBatchPrime.primeOrders (weave 69 SunBatchExtension.extensionOrders [13]) := by decide +kernel

lemma mem_weave (d : Nat) (xs ys : List Nat) {q : Nat} (hq : q ∈ weave d xs ys) : q ∈ xs ∨ q ∈ ys := by
  induction d generalizing xs ys with
  | zero => simp [weave] at hq
  | succ d ih =>
    cases xs with
    | nil => exact inR hq
    | cons x xs =>
      cases ys with
      | nil => exact inL hq
      | cons y ys =>
        rw [weave] at hq
        split at hq
        · rcases List.mem_cons.mp hq with rfl|h
          · exact inL lMS
          · exact (ih _ _ h).imp_left (lMC _)
        · rcases List.mem_cons.mp hq with rfl|h
          · exact inR lMS
          · exact (ih _ _ h).imp_right (lMC _)

lemma keys_split : ∀ q ∈ table.keys, q ∈ SunBatchPrime.primeOrders ∨ q ∈ SunBatchExtension.extensionOrders ∨ q=13 := by
  intro q h
  rw [keys_eq] at h
  exact (mem_weave _ _ _ h).imp_right fun hx =>
    (mem_weave _ _ _ hx).imp_right List.mem_singleton.mp

lemma fieldOrders {n : Nat} (h : n+1 ∈ SunSieve.fieldExceptions) :
    n+1 ∈ SunBatchPrime.primeOrders ∨ n+1 ∈ SunBatchExtension.extensionOrders ∨ n+1=13 := by
  exact keys_split _ (coverage h)
end SunSieveLiteral

namespace SunFieldGraph
lemma outside_exceptions (F : Type*) [Field F] [Fintype F]
    (hF : fCd F > 7) (hout : fCd F ∉ SunSieve.fieldExceptions) :
    let m := fCd F - 1
    ∃ a : Fin m ≃ Fˣ, ∀ i : Fin m, IsPrimitiveRoot
      ((a i : F) * (a ⟨(i.val + 1) % m, nMT _ (by omega)⟩ : F) + 1) m := by
  classical
  apply SunGraph.conjecture_of_hamiltonian F hF
  have hq : fCd Fˣ + 1 = fCd F := by rw [Fintype.card_units]; omega
  have hb : ⌊budget F⌋₊ = SunSieve.graphM (fCd Fˣ) := by
    unfold budget
    conv_lhs => rw [← hq]
    exact SunSieve.floor_graphM _
  apply hamiltonian F (by omega)
  rw [hb]
  by_contra! bad
  apply hout
  rw [← hq]
  exact (SunSieve.fieldExceptions_iff _).mpr
    ⟨by omega,bad, hq.symm ▸ FiniteField.isPrimePow_card F⟩
end SunFieldGraph

theorem OMA.solution : type_of% @OeisA229232.conjecture_5 := by
  intro F _ _ hF
  classical
  by_cases he : fCd F ∈ SunSieve.fieldExceptions
  · have hq : (fCd F - 1) + 1 = fCd F := by omega
    have h := SunSieveLiteral.fieldOrders (n := fCd F - 1) (hq.symm ▸ he)
    rw [hq] at h
    rcases h with hp | hx | h13
    · exact SunFinish.of_prime_certificate F rfl (SunBatchPrime.primeOrders_good _ hp)
    · obtain ⟨_,a,ha⟩ := SunBatchExtension.extensionOrders_good _ hx F rfl
      exact ⟨a,ha⟩
    · exact SunFinish.of_prime_certificate F h13 SunBatchPrime.good_thirteen
  · exact SunFieldGraph.outside_exceptions F hF he
