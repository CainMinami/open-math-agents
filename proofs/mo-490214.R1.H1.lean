import OMAReductions.R_mo_490214_R1
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.PSeries
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.ZMod
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ComputeDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Common roots of the reduced odd power sums

Write j and l for the original exponents plus one. Reflection in 1/2 expresses
the Bernoulli differences in U = X(X-1). Removing U² gives the two polynomials P.
A common irreducible factor of these polynomials would have all its conjugates
among the common roots. The proof uses two embeddings to bound this set.

* Over the complex numbers, translation and the cosine expansion show l < 64j.
  Roots rational in U are excluded separately.
* Over the algebraic closure of the 2-adics we count the possible common roots
  of negative and positive valuation by dominant terms and divided differences.
  The remaining quadratic factors in a finite list are excluded modulo small primes.
* For units, compare the two summands in Raabe's formula near multiplicative lifts
  of the residue classes. The fractional distances are excluded by a finite
  expansion. At integral distance the two residues must be the roots of X²+X+1.
  A secant calculation gives uniqueness up to reflection.

The assembly is in FH.full_descent, FH.finish and FH.unit_claim.
-/

noncomputable section
namespace FH
open Polynomial OMA.S_mo_490214 OMA.R_mo_490214_R1

def U : ℚ[X] := X*(X-1)
def F (n : ℕ) : ℚ[X] := C 2 * (Polynomial.bernoulli n - C (_root_.bernoulli n))

private lemma decompose (p : ℚ[X]) :
    ∃ a b : ℚ[X], p = a.comp U + X * b.comp U := by
  induction p using Polynomial.induction_on with
  | C c => exact ⟨C c,0,by simp⟩
  | add p q ip iq =>
    obtain ⟨a,b,rfl⟩ := ip
    obtain ⟨c,d,rfl⟩ := iq
    exact ⟨a+c,b+d,by simp only [add_comp]; ring⟩
  | monomial n c ih =>
    obtain ⟨a,b,h⟩ := ih
    refine ⟨X*b,a+b,?_⟩
    rw [pow_succ,←mul_assoc,h,mul_comp,X_comp,add_comp]
    unfold U
    ring

lemma invariant (p : ℚ[X]) (hp : p.comp (1-X) = p) : ∃ a : ℚ[X], p = a.comp U := by
  obtain ⟨a,b,h⟩ := decompose p
  have hu : U.comp (1-X) = U := by simp only [U,mul_comp,X_comp,sub_comp,one_comp]; ring
  rw [h,add_comp,mul_comp,X_comp,comp_assoc,comp_assoc,hu] at hp
  have e : (1-X-X) * b.comp U = 0 := by linear_combination hp
  have hn : (1-X-X : ℚ[X]) ≠ 0 := by
    intro he
    have hh := congrArg (eval (0 : ℚ)) he
    norm_num at hh
  exact ⟨a,by rw [h,(mul_eq_zero.mp e).resolve_left hn,mul_zero,add_zero]⟩

lemma f_zero (n : ℕ) : (F n).eval 0 = 0 := by simp [F,bernoulli_eval_zero]

lemma f_reflect {n : ℕ} (he : Even n) : (F n).comp (1-X) = F n := by
  simp only [F,mul_comp,sub_comp,C_comp,bernoulli_comp_one_sub_X,he.neg_one_pow,one_mul]

lemma f_coeff {n i : ℕ} (hi : i ≠ 0) (h : i ≤ n) :
    (F n).coeff i = 2 * (_root_.bernoulli (n-i) * n.choose i) := by
  rw [F,coeff_C_mul,coeff_sub,coeff_C,if_neg hi,sub_zero,coeff_bernoulli,if_pos h]

lemma f_rep {n : ℕ} (hn : 6 ≤ n) (he : Even n) :
    ∃ p : ℚ[X], F n = U ^ 2 * p.comp U ∧ p.eval 0 ≠ 0 := by
  obtain ⟨a,ha⟩ := invariant _ (f_reflect he)
  have hu : U.eval 0 = 0 := by simp [U]
  have h0 := f_zero n
  rw [ha,eval_comp,hu,←coeff_zero_eq_eval_zero] at h0
  obtain ⟨b,rfl⟩ := X_dvd_iff.mpr h0
  rw [mul_comp,X_comp] at ha
  have h1 := f_coeff (i:=1) (by decide) (show 1 ≤ n by omega)
  have hod : Odd (n-1) := by obtain ⟨k,hk⟩ := he; exact ⟨k-1,by omega⟩
  rw [bernoulli_eq_zero_of_odd hod (by omega),zero_mul,mul_zero,ha,U,mul_assoc,
    coeff_X_mul _ 0,coeff_zero_eq_eval_zero,eval_mul,eval_sub,eval_X,eval_one,
    eval_comp,show (X*(X-1) : ℚ[X]).eval 0 = 0 from hu] at h1
  have hb : b.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; simpa using h1
  obtain ⟨p,rfl⟩ := X_dvd_iff.mpr hb
  rw [mul_comp,X_comp,←mul_assoc,←pow_two] at ha
  refine ⟨p,ha,?_⟩
  intro hp
  have h2 := f_coeff (i:=2) (by decide) (show 2 ≤ n by omega)
  rw [ha,U,mul_pow,mul_assoc,coeff_X_pow_mul _ 2 0,coeff_zero_eq_eval_zero,eval_mul,eval_comp,
    show (X*(X-1) : ℚ[X]).eval 0 = 0 from hu,hp,mul_zero] at h2
  obtain ⟨k,hk⟩ := he
  have hn' : _root_.bernoulli (n-2) ≠ 0 := by
    rw [show n-2=2*(k-1) by omega]
    exact bernoulli_two_mul_ne_zero (by omega)
  exact (mul_ne_zero (by norm_num : (2:ℚ)≠0)
    (mul_ne_zero hn' (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : 2≤n)).ne'))) h2.symm

end FH
end

noncomputable section
namespace FH
open Polynomial OMA.S_mo_490214 OMA.R_mo_490214_R1

def P (n : ℕ) : ℚ[X] :=
  if h : 6 ≤ n ∧ Even n then (f_rep h.1 h.2).choose else 0

theorem spec {n : ℕ} (hn : 6 ≤ n) (he : Even n) :
    F n = U ^ 2 * (P n).comp U ∧ (P n).eval 0 ≠ 0 := by
  rw [P,dif_pos (And.intro hn he)]
  exact (f_rep hn he).choose_spec

lemma quot {m : ℕ} (hm : 3 < m) (he : Even (m+1)) :
    faulhaber m / faulhaber 3 =
      C (2 * ((m+1 : ℕ) : ℚ)⁻¹) * (P (m+1)).comp (X*(X+1)) := by
  have heven := Nat.even_iff.mp he
  have h := congrArg (fun p : ℚ[X] => p.comp (X+1)) (spec (by omega) he).1
  have heval : (Polynomial.bernoulli (m+1)).eval 1 = _root_.bernoulli (m+1) := by
    rw [bernoulli_eval_one,_root_.bernoulli_eq_bernoulli'_of_ne_one (by omega : m+1≠1)]
  have hu : U.comp (X+1) = X*(X+1) := by
    simp only [U,mul_comp,X_comp,sub_comp,one_comp]; ring
  simp only [F,mul_comp,pow_comp,sub_comp,C_comp,comp_assoc,hu] at h
  have hn : faulhaber 3 ≠ 0 := by
    intro h0
    have eh := congrArg (eval (1 : ℚ)) h0
    norm_num [faulhaber_three] at eh
  symm
  apply EuclideanDomain.eq_div_of_mul_eq_left hn
  rw [faulhaber_three,faulhaber,heval,map_mul]
  have hc : C (1/4:ℚ) * C 2 * C 2 = 1 := by rw [←map_mul,←map_mul];norm_num
  linear_combination (C (1/4:ℚ) * C 2 * C ((m+1:ℕ):ℚ)⁻¹) * (-h) +
    C ((m+1:ℕ):ℚ)⁻¹ * ((Polynomial.bernoulli (m+1)).comp (X+1) -
      C (_root_.bernoulli (m+1))) * hc

lemma c_coprime (m : ℕ) (p : ℚ[X]) :
    IsCoprime (C (2 * ((m+1:ℕ):ℚ)⁻¹)) p := by
  have h : (2 * ((m+1:ℕ):ℚ)⁻¹) ≠ 0 := by positivity
  exact ⟨C ((2 * ((m+1:ℕ):ℚ)⁻¹)⁻¹),0, by rw [zero_mul,add_zero,←map_mul,inv_mul_cancel₀ h,map_one]⟩

variable {K : Type*} [Field K] [CharZero K]
def Common (j l : ℕ) (u : K) : Prop :=
  ∃ x, x * (x-1) = u ∧ u ≠ 0 ∧ aeval x (F j) = 0 ∧ aeval x (F l) = 0

lemma common_of_dvd [IsAlgClosed K] {j l : ℕ} (hj : 6 ≤ j) (hl : j < l)
    (ej : Even j) (el : Even l) {g : ℚ[X]} (gj : g ∣ P j) (gl : g ∣ P l)
    {u : K} (hu : aeval u g = 0) : Common j l u := by
  have hz {p : ℚ[X]} (h : g ∣ p) : aeval u p = 0 := by
    have hp := aeval_dvd u h
    rwa [hu,zero_dvd_iff] at hp
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (1+4*u) (n:=2) (by decide)
  let x := (v+1)/2
  have hx : x*(x-1) = u := by unfold x; linear_combination hv / 4
  have hu' : aeval x U = u := by simp [U,hx]
  refine ⟨x,hx,?_,?_,?_⟩
  · intro h
    have he := hz gj
    rw [h,aeval_def,←map_zero (algebraMap ℚ K),eval₂_hom] at he
    exact (spec hj ej).2 ((algebraMap ℚ K).injective he)
  · rw [(spec hj ej).1,map_mul,aeval_comp,hu',hz gj,mul_zero]
  · rw [(spec (by omega) el).1,map_mul,aeval_comp,hu',hz gl,mul_zero]

abbrev L := PadicAlgCl 2

end FH
end

/- The telescoping tail estimate and the cosine subtraction below adapt the accepted
   proof of mo-490214.R1.H3, section H3QuadraticFourier, at ef0ed722. -/
noncomputable section
namespace FH
open scoped Nat Real
open Set Polynomial Finset
private theorem telescope (N : ℕ) :
    ∑ i ∈ Finset.range N, (1/((i : ℝ)+1)-1/((i : ℝ)+2)) =
      1 - 1/((N : ℝ)+1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    have h : (N : ℝ)+1+1 = (N : ℝ)+2 := by ring
    rw [h]
    ring
private theorem reciprocal_square_bound (i : ℕ) :
    1/((i : ℝ)+2)^2 ≤ 1/((i : ℝ)+1)-1/((i : ℝ)+2) := by
  have h1 : (0 : ℝ) < (i : ℝ)+1 := by positivity
  have h2 : (0 : ℝ) < (i : ℝ)+2 := by positivity
  have he : 1/((i : ℝ)+1)-1/((i : ℝ)+2) = 1/(((i : ℝ)+1)*((i : ℝ)+2)) := by
    field_simp [h1.ne', h2.ne']
    ring
  rw [he]
  exact div_le_div_of_nonneg_left zero_le_one (mul_pos h1 h2) (by nlinarith)
theorem square_tail : (∑' i : ℕ, 1/((i : ℝ)+2)^2) ≤ 1 := by
  refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) (fun N => ?_)
  calc
    _ ≤ ∑ i ∈ Finset.range N, (1/((i : ℝ)+1)-1/((i : ℝ)+2)) :=
      Finset.sum_le_sum (fun i _ => reciprocal_square_bound i)
    _ = 1 - 1/((N : ℝ)+1) := telescope N
    _ ≤ 1 := sub_le_self _ (by positivity)
theorem pi_lt_four_from_zeta : π < 4 := by
  let a : ℕ → ℝ := fun n => 1/(n : ℝ)^2
  have ha : HasSum a (π^2/6) := hasSum_zeta_two
  have hsplit := ha.summable.sum_add_tsum_nat_add 2
  have he : (∑ n ∈ Finset.range 2, a n) = 1 := by norm_num [Finset.sum_range_succ,a]
  rw [he,ha.tsum_eq] at hsplit
  have htail : (∑' i : ℕ, a (i+2)) ≤ 1 := by simpa [a,Nat.cast_add] using square_tail
  nlinarith [Real.pi_pos]
theorem pi3 : 3 < π := by
  have hs := hasSum_zeta_two
  have h := hs.summable.sum_le_tsum (Finset.range 8) (fun n _ => by positivity)
  rw [hs.tsum_eq] at h
  norm_num [Finset.sum_range_succ] at h
  nlinarith [Real.pi_pos]

theorem zeta_tail (n : ℕ) (hn : 2 ≤ n) :
    (∑' i : ℕ, 1/((i : ℝ)+2)^n) ≤ 4/2^n := by
  have hsum : Summable (fun i : ℕ => 1/((i:ℝ)+2)^2) := by
    simpa [Nat.cast_add] using (summable_nat_add_iff 2).mpr hasSum_zeta_two.summable
  refine le_trans ?_ (show (4/2^n)*(∑' i : ℕ, 1/((i : ℝ)+2)^2) ≤ 4/2^n from
    mul_le_of_le_one_right (by positivity) square_tail)
  rw [← tsum_mul_left]
  refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) (fun k =>
    (sum_le_sum ?_).trans ((hsum.mul_left _).sum_le_tsum _ (fun i _ => by positivity)))
  intro i _
  have hi : (2:ℝ) ≤ (i:ℝ)+2 := by simp
  have h := pow_le_pow_left₀ (by norm_num) hi (n-2)
  have h' := mul_le_mul_of_nonneg_right h (sq_nonneg ((i:ℝ)+2))
  rw [←pow_add,Nat.sub_add_cancel hn] at h'
  have hn2 : (2:ℝ)^n = 4*2^(n-2) := by rw [←show 2^2=(4:ℝ) by norm_num,←pow_add,Nat.add_sub_of_le hn]
  rw [hn2]
  field_simp
  linarith

private lemma sine_multiples (z : ℝ) (j : ℕ) :
    |Real.sin (j*z)| ≤ j*|Real.sin z| := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add,add_mul,one_mul]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

lemma one_cos (y : ℝ) : 1-Real.cos (2*π*y) = 2*Real.sin (π*y)^2 := by
  rw [mul_assoc,Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (π*y)]

def N (n : ℕ) : ℝ := (2*π)^n/2/(Nat.factorial n:ℝ)
lemma npos (n : ℕ) : 0 < N n := by unfold N; positivity

set_option maxHeartbeats 800000 in
lemma fourier_range {n : ℕ} (hn : 6 ≤ n) (he : Even n) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    let d := 1-Real.cos (2*π*t)
    d ≤ N n * |bernoulliFun n t - bernoulliFun n 0| ∧
    N n * |bernoulliFun n t - bernoulliFun n 0| ≤ 2*d := by
  let d := 1-Real.cos (2*π*t)
  have hd : 0 ≤ d := sub_nonneg.mpr (Real.cos_le_one _)
  let f : ℕ → ℝ := fun j => 1/(j:ℝ)^n*(1-Real.cos (2*π*j*t))
  have hs : HasSum f ((-1:ℝ)^(n/2+1)*N n*(bernoulliFun n 0-bernoulliFun n t)) := by
    have eh : f = (fun j : ℕ => 1/(j:ℝ)^n*Real.cos (2*π*j*0) -
        1/(j:ℝ)^n*Real.cos (2*π*j*t)) := by
      funext j
      dsimp [f]
      simp only [mul_zero,Real.cos_zero,mul_one]
      ring
    rw [eh]
    have hk : n = 2*(n/2) := by have := Nat.even_iff.mp he; omega
    have ht' := (hasSum_one_div_nat_pow_mul_cos (k:=n/2) (by omega) (show (0:ℝ)∈Icc (0:ℝ) 1 by simp)).sub
      (hasSum_one_div_nat_pow_mul_cos (k:=n/2) (by omega) ht)
    rw [←hk] at ht'
    convert! ht' using 1
    unfold N bernoulliFun
    ring
  have hf (i : ℕ) : 0 ≤ f i := mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))
  have hf1 : f 1 = d := by simp [f,d]
  have h0 : f 0 = 0 := by simp [f]
  have hlow : d ≤ ∑' i, f i := hf1 ▸ hs.summable.le_tsum 1 (fun i _ => hf i)
  have habs : N n * |bernoulliFun n t - bernoulliFun n 0| = ∑' i, f i := by
    conv_rhs => rw [←abs_of_nonneg (hd.trans hlow),hs.tsum_eq,abs_mul,abs_mul,abs_neg_one_pow,one_mul,
      abs_of_pos (npos _),abs_sub_comm]
  have htail : (∑' i, f (i+2)) ≤ d := by
    refine Real.tsum_le_of_sum_range_le (fun _ => hf _) (fun k => ?_)
    have hsum : Summable (fun i : ℕ => 1/((i:ℝ)+2)^2) := by
      simpa [Nat.cast_add] using (summable_nat_add_iff 2).mpr hasSum_zeta_two.summable
    refine (sum_le_sum ?_).trans (((hsum.mul_right d).sum_le_tsum _ (fun _ _ => by positivity)).trans ?_)
    · intro i _
      have ha : (1-Real.cos (2*π*((i:ℝ)+2)*t)) ≤ ((i:ℝ)+2)^2*d := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (sine_multiples (π*t) (i+2)) 2
        rw [mul_pow, sq_abs,sq_abs] at h
        push_cast at h
        unfold d
        rw [show 2*π*((i:ℝ)+2)*t = 2*π*(((i:ℝ)+2)*t) by ring,one_cos,one_cos,
          show π*(((i:ℝ)+2)*t) = ((i:ℝ)+2)*(π*t) by ring]
        linarith
      dsimp [f]; push_cast
      have hp : ((i:ℝ)+2)^4 ≤ ((i:ℝ)+2)^n := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) i]) (by omega)
      refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hp hd]
    · rw [tsum_mul_right]
      exact mul_le_of_le_one_left hd square_tail
  have hspl := hs.summable.sum_add_tsum_nat_add 2
  rw [show ∑ i ∈ Finset.range 2, f i = d by norm_num [Finset.sum_range_succ,h0,hf1]] at hspl
  exact ⟨habs.symm ▸ hlow,by rw [habs];change _ ≤ 2*d;linarith⟩

end FH
end

noncomputable section
namespace FH
open Polynomial Finset
open scoped Nat Real

lemma fac_bound (n : ℕ) :
    (n ! : ℝ) ≤ (((n:ℝ)+1)/2)^n := by
  let f (i : ℕ) : ℝ := (i:ℝ)+1
  have hh : (n ! : ℝ) = ∏ i ∈ range n, f i := by
    rw [Nat.factorial_eq_prod_range_add_one]; push_cast; rfl
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ (0 : ℕ))).mp
  rw [pow_two,hh]
  conv_lhs => lhs; rw [←prod_range_reflect f]
  rw [←prod_mul_distrib,←pow_mul,Nat.mul_comm,pow_mul,←card_range n,←prod_const]
  simp only [card_range]
  apply prod_le_prod
  · intro i _; unfold f; positivity
  intro i hi
  have hi' := mem_range.mp hi
  dsimp [f]
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  nlinarith [sq_nonneg ((n:ℝ)-1-2*i)]

def c (n : ℕ) : ℝ := (2*π)^n/(2*((n-1)!:ℝ))
lemma cp (n : ℕ) : 0 < c n := by unfold c; positivity
lemma cN {n : ℕ} (hn : 1 ≤ n) : c n = N n*n := by
  have h : (n ! : ℝ) = (n:ℝ)*((n-1)!:ℝ) := by
    have he := Nat.factorial_succ (n-1)
    rw [Nat.sub_add_cancel hn] at he
    exact_mod_cast he
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold c N
  rw [h]
  field_simp

lemma c_succ {n : ℕ} (hn : 1 ≤ n) : c (n+1) * n = c n * (2*π) := by
  have h := Nat.factorial_succ (n-1)
  rw [Nat.sub_add_cancel hn] at h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold c
  rw [Nat.add_sub_cancel,h,Nat.cast_mul,pow_succ]
  field_simp

variable {K : Type*} [Field K] [CharZero K]
def sums (n k : ℕ) (t : K) := ∑ i ∈ range k, (t+i)^(n-1)

lemma translate (n k : ℕ) (t : K) :
    aeval (t+k) (Polynomial.bernoulli n) = aeval t (Polynomial.bernoulli n) + n*sums n k t := by
  induction k with
  | zero => simp [sums]
  | succ k ih =>
    have h := congrArg (aeval (t+k)) (Polynomial.bernoulli_comp_one_add_X n)
    simp only [aeval_comp,map_add,map_one,aeval_X,map_mul,map_pow,map_natCast,nsmul_eq_mul] at h
    rw [Nat.cast_succ,←add_assoc,add_comm (t+(k:K)),h,ih]
    simp only [sums,sum_range_succ]
    ring

lemma translate_root {n k : ℕ} {t : K} (h : aeval (t+k) (F n) = 0) :
    aeval t (Polynomial.bernoulli n) - (_root_.bernoulli n:K) = -(n:K)*sums n k t := by
  rw [F,map_mul,map_sub,aeval_C,aeval_C,translate] at h
  rw [map_ofNat,eq_ratCast (algebraMap ℚ K)] at h
  linear_combination h / 2

lemma reflect {n : ℕ} (he : Even n) {x : K} (h : aeval x (F n) = 0) :
    aeval (1-x) (F n) = 0 := by
  have e := congrArg (aeval x) (f_reflect he)
  rwa [aeval_comp,map_sub,map_one,aeval_X,h] at e

lemma real_sum {n k : ℕ} {t : ℝ} (hn : 6 ≤ n) (he : Even n) (ht : 0 ≤ t) (ht' : t < 1)
    (h : aeval (t+k) (F n) = 0) :
    let d := 1-Real.cos (2*π*t)
    d ≤ c n*sums n k t ∧ c n*sums n k t ≤ 2*d := by
  have hh : bernoulliFun n t - bernoulliFun n 0 = -(n:ℝ)*sums n k t := by
    unfold bernoulliFun
    rw [eval_zero_map,bernoulli_eval_zero,←eval₂_eq_eval_map]
    exact translate_root h
  have H := fourier_range hn he t ⟨ht,ht'.le⟩
  have hs : 0 ≤ sums n k t := sum_nonneg (fun i _ => by positivity)
  simp only [hh,neg_mul,abs_neg,abs_of_nonneg (show 0 ≤ (n:ℝ)*sums n k t by positivity),
    ← mul_assoc,←cN (by omega : 1 ≤ n)] at H
  exact H

end FH
end

noncomputable section
namespace FH
open Polynomial Finset
open scoped Nat Real

lemma small_real {n : ℕ} (hn : 6 ≤ n) {z : ℝ} (hz : 0 ≤ z)
    (hs : c n * z^(n-1) ≤ 4) : 2*π*z < 3/5*(n:ℝ) := by
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have nn : 1 ≤ n := by omega
  have ff := fac_bound (n-1)
  rw [Nat.cast_sub nn, Nat.cast_one, sub_add_cancel] at ff
  unfold c at hs
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hs
  have hw : (2*π*z)^(n-1)*(2*π) ≤ 8*((n:ℝ)/2)^(n-1) := by
    rw [mul_pow,mul_right_comm,←pow_succ,Nat.sub_add_cancel nn]
    linarith
  have hf : (4/3:ℝ) < (6/5:ℝ)^(n-1) := by
    exact lt_of_lt_of_le (by norm_num : (4/3:ℝ) < (6/5:ℝ)^5)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (show n-1 ≠ 0 by omega)).mp
  rw [show 3/5*(n:ℝ) = 6/5*((n:ℝ)/2) by ring,mul_pow (6/5:ℝ)]
  refine lt_of_le_of_lt (b:=(4/3:ℝ)*((n:ℝ)/2)^(n-1)) ?_
    (mul_lt_mul_of_pos_right hf (by positivity))
  nlinarith [mul_nonneg (show 0 ≤ (2*π*z)^(n-1) by positivity) (sub_nonneg.mpr pi3.le)]

lemma c_steps {j l : ℕ} (hj : 0 < j) (hl : j ≤ l) {z r : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r)
    (hb : 2*π*z ≤ r*j) : c l * z^(l-j) ≤ c j * r^(l-j) := by
  induction l, hl using Nat.le_induction with
  | base => simp
  | succ l h ih =>
    have hp : 0 < (l:ℝ) := by exact_mod_cast (by omega : 0 < l)
    have hstep : c (l+1)*z ≤ c l*r := by
      apply (mul_le_mul_iff_left₀ hp).mp
      rw [mul_right_comm,c_succ (by omega),mul_assoc,mul_assoc (c l) r]
      exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ l by exact_mod_cast h) hr))
        (cp _).le
    rw [Nat.succ_sub h,pow_succ,pow_succ,←mul_assoc,←mul_assoc]
    calc
      _ = c (l+1)*z*z^(l-j) := by ring
      _ ≤ c l*r*z^(l-j) := mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = c l*z^(l-j)*r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ih hr

lemma real_pair (j l : ℕ) (hj : 6 ≤ j) (hl : j < l) (ej : Even j) (el : Even l)
    {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1)
    (rj : aeval x (F j) = 0) (rl : aeval x (F l) = 0) : False := by
  let k := ⌊x⌋₊
  let t := x-(k:ℝ)
  have ht : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hx.le)
  have ht' : t < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
  have hxk : t+k=x := sub_add_cancel ..
  rw [←hxk] at rj rl
  let d := 1-Real.cos (2*π*t)
  have hjb := real_sum hj ej ht ht' rj
  have hlb := real_sum (by omega) el ht ht' rl
  change d ≤ _ ∧ _ ≤ 2*d at hjb hlb
  have hzero : d = 0 → t = 0 := by
    intro hd
    by_contra h
    have pos := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_of_le_of_ne ht (Ne.symm h)))
      (mul_lt_of_lt_one_right Real.pi_pos ht')
    unfold d at hd
    rw [one_cos] at hd
    nlinarith
  have hk : 0 < k := by
    by_contra! h
    have he : k=0 := by omega
    have hn : d ≤ 0 := by simpa [he,sums] using hjb.1
    have ht0 := hzero (le_antisymm hn (sub_nonneg.mpr (Real.cos_le_one _)))
    rw [he,ht0,Nat.cast_zero] at hxk
    linarith
  let z := t+((k-1:ℕ):ℝ)
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : 0 < z := by
    by_contra! h
    have hkk : z = x-1 := by unfold z;rw [Nat.cast_sub hk,Nat.cast_one]; linarith
    have hkx : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    exact hx1 (by linarith)
  have hs : z^(j-1) ≤ sums j k t :=
    single_le_sum (f:=fun i : ℕ => (t+i)^(j-1)) (fun _ _ => by positivity)
      (mem_range.mpr (by omega : k-1<k))
  have hs' := mul_le_mul_of_nonneg_left hs (cp j).le
  have hd : 0 < d := by
    have hp := mul_pos (cp j) (pow_pos hz' (j-1))
    linarith [hjb.2]
  have hb := small_real hj hz (hs'.trans (hjb.2.trans (by unfold d;linarith [Real.neg_one_le_cos (2*π*t)])))
  have hc := c_steps (by omega) hl.le hz (by norm_num : (0:ℝ) ≤ 3/5) hb.le
  have hsum : sums l k t ≤ z^(l-j) * sums j k t := by
    unfold sums
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [show l-1=l-j+(j-1) by omega,pow_add]
    have hi' := mem_range.mp hi
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (by exact_mod_cast (by omega : i≤k-1)) _) _) (by positivity)
  have gap : 2 ≤ l-j := by have := Nat.even_iff.mp ej; have := Nat.even_iff.mp el; omega
  have hle : (3/5:ℝ)^(l-j) ≤ (3/5:ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) gap
  have hsp : 0 ≤ sums j k t := (pow_nonneg hz _).trans hs
  have hh : d ≤ (3/5:ℝ)^2 * (2*d) := calc
    _ ≤ c l * sums l k t := hlb.1
    _ ≤ c l * (z^(l-j) * sums j k t) := mul_le_mul_of_nonneg_left hsum (cp l).le
    _ = c l * z^(l-j) * sums j k t := by ring
    _ ≤ c j * (3/5:ℝ)^2 * sums j k t := mul_le_mul_of_nonneg_right
      (hc.trans (mul_le_mul_of_nonneg_left hle (cp j).le)) hsp
    _ = (3/5:ℝ)^2 * (c j * sums j k t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hjb.2 (by norm_num)
  linarith

end FH
end

/- Taylor expansion and half-value formula adapted from the accepted H3 proof,
   section H3.QuadPadic, lines 8093–8158. -/
noncomputable section
namespace FH
open Polynomial Finset
open scoped Nat Real
set_option maxHeartbeats 1500000 in
private theorem hasse_bernoulli (m k : ℕ) :
    hasseDeriv k (Polynomial.bernoulli m) = C (m.choose k : ℚ) * Polynomial.bernoulli (m-k) := by
  ext j
  rw [hasseDeriv_coeff, coeff_C_mul, coeff_bernoulli, coeff_bernoulli]
  by_cases hkm : k ≤ m
  · by_cases hj : j+k ≤ m
    · have hj' : j ≤ m-k := by omega
      rw [if_pos hj, if_pos hj', show m-(j+k)=m-k-j by omega]
      have he := Nat.choose_mul (n := m) (k := j+k) (s := k) (by omega)
      rw [show j+k-k=j by omega] at he
      have hh := congrArg (fun z : ℕ => (z : ℚ)) he
      push_cast at hh
      linear_combination (_root_.bernoulli (m-k-j))*hh
    · rw [if_neg hj, if_neg (show ¬ j≤m-k by omega), mul_zero, mul_zero]
  · have hk' : m < k := by omega
    rw [Nat.choose_eq_zero_of_lt hk', if_neg (show ¬ j+k≤m by omega)]
    simp
set_option maxHeartbeats 1500000 in
private theorem taylor_bernoulli_sum (m : ℕ) (r : ℚ) :
    (Polynomial.bernoulli m).taylor r =
      ∑ j ∈ range (m+1), monomial j ((m.choose j : ℚ) * (Polynomial.bernoulli (m-j)).eval r) := by
  classical
  ext j
  rw [taylor_coeff, hasse_bernoulli, eval_mul, eval_C, finsetSum_coeff]
  by_cases hj : j ≤ m
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k hk hkj
      simp [coeff_monomial, hkj]
    · intro hn
      exfalso
      apply hn
      exact Finset.mem_range.mpr (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < j), Nat.cast_zero, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hne : j ≠ k := by omega
    simp [coeff_monomial, Ne.symm hne]
set_option maxHeartbeats 1500000 in
private noncomputable def halfB (k : ℕ) : ℚ :=
  (Polynomial.bernoulli k).eval (1/2)
set_option maxHeartbeats 1500000 in
private theorem halfB_eq (k : ℕ) :
    halfB k = (2 / (2 : ℚ)^k - 1) * _root_.bernoulli k := by
  have h := bernoulliFun_eval_half k
  unfold bernoulliFun at h
  rw [← eval₂_eq_eval_map] at h
  have hc : (2 : ℝ)⁻¹ = algebraMap ℚ ℝ ((1 : ℚ)/2) := by norm_num
  rw [hc, eval₂_hom] at h
  change ((halfB k : ℚ) : ℝ) = _ at h
  apply Rat.cast_injective (α := ℝ)
  push_cast
  exact h
set_option maxHeartbeats 1500000 in
private theorem halfB_odd_eq_zero {k : ℕ} (hk : Odd k) : halfB k=0 := by
  rw [halfB_eq]
  by_cases h : k=1
  · subst k
    norm_num
  · rw [bernoulli_eq_zero_of_odd hk (by
      obtain ⟨i, hi⟩ := hk
      omega), mul_zero]

lemma sign_B {k : ℕ} (hk : k ≠ 0) :
    (-1:ℚ)^k * _root_.bernoulli (2*k) < 0 := by
  have hs := hasSum_zeta_nat hk
  have h := hs.summable.le_tsum 1 (fun i _ => by positivity)
  rw [hs.tsum_eq] at h
  have hn : 0 < (-1:ℝ)^(k+1)*2^(2*k-1)*π^(2*k)*(_root_.bernoulli (2*k):ℝ) /
      ((2*k)!:ℝ) := lt_of_lt_of_le (by norm_num) h
  rw [pow_succ,show (-1:ℝ)^k * (-1) * 2^(2*k-1)*π^(2*k)*(_root_.bernoulli (2*k):ℝ) /
      ((2*k)!:ℝ) = -((-1:ℝ)^k*(_root_.bernoulli (2*k):ℝ))*(2^(2*k-1)*π^(2*k)/((2*k)!:ℝ)) by ring] at hn
  have ht := pos_of_mul_pos_left hn (by positivity)
  rw [neg_pos] at ht
  exact_mod_cast ht

lemma sign_half (k : ℕ) : 0 ≤ (-1:ℚ)^k * halfB (2*k) := by
  rw [halfB_eq]
  by_cases h : k=0
  · subst k;norm_num [_root_.bernoulli_zero]
  have hp : (2:ℚ) ≤ 2^(2*k) := le_self_pow₀ (by norm_num) (by omega)
  have hs : 2/(2:ℚ)^(2*k)-1 ≤ 0 := sub_nonpos.mpr ((div_le_one (by positivity)).mpr hp)
  rw [mul_left_comm]
  exact mul_nonneg_of_nonpos_of_nonpos hs (sign_B h).le

lemma midpoint {k : ℕ} (hk : k ≠ 0) (z : ℂ) (t : ℝ) (ht : t ≤ 0) (hz : z^2 = (t:ℂ))
    (h : aeval (z+1/2) (F (2*k)) = 0) : False := by
  let m := 2*k
  let f (i : ℕ) : ℝ := (m.choose i:ℝ)*(halfB (m-i):ℝ)*t^(i/2)
  have hh : (∑ i ∈ range (m+1), f i) = (_root_.bernoulli m:ℝ) := by
    have hc : aeval (z+1/2) (Polynomial.bernoulli m) = (_root_.bernoulli m:ℂ) := by
      change aeval (z+1/2) (F m) = 0 at h
      rw [F,map_mul,map_sub,aeval_C,aeval_C,map_ofNat,eq_ratCast (algebraMap ℚ ℂ)] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))
    have ha := congrArg (aeval z) (taylor_bernoulli_sum m (1/2))
    rw [taylor_apply,aeval_comp,map_add,aeval_X,aeval_C,map_div₀,map_one,map_ofNat,hc,map_sum] at ha
    apply Complex.ofReal_injective
    rw [Complex.ofReal_ratCast,ha,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i hi
    rw [aeval_monomial]
    change (f i:ℂ) = (algebraMap ℚ ℂ) ((m.choose i:ℚ)*halfB (m-i))*z^i
    dsimp [f]
    rw [eq_ratCast (algebraMap ℚ ℂ)]
    push_cast
    rcases Nat.even_or_odd i with he|ho
    · rw [←hz,←pow_mul,Nat.mul_div_cancel' (even_iff_two_dvd.mp he)]
    · have hm := mem_range.mp hi
      obtain ⟨a,ha'⟩ := ho
      have hodd : Odd (m-i) := ⟨k-a-1,by unfold m at *;omega⟩
      rw [halfB_odd_eq_zero hodd]
      simp
  have hs : 0 ≤ (-1:ℝ)^k * ∑ i ∈ range (m+1), f i := by
    rw [mul_sum]
    apply sum_nonneg
    intro i hi
    have hi' := mem_range.mp hi
    dsimp [f]
    rcases Nat.even_or_odd i with he|ho
    · obtain ⟨a,ha⟩ := he
      have hk' : k = (k-a)+a := by unfold m at *;omega
      have hb : 0 ≤ (-1:ℝ)^(k-a)*(halfB (m-i):ℝ) := by
        rw [show m-i=2*(k-a) by unfold m at *;omega]
        exact_mod_cast sign_half (k-a)
      rw [show i/2=a by omega,show (-1:ℝ)^k=(-1)^(k-a)*(-1)^a by rw [←pow_add,←hk']]
      have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (m.choose i))
        (mul_nonneg hb (pow_nonneg (neg_nonneg.mpr ht) a))
      rw [neg_eq_neg_one_mul t,mul_pow] at hn
      convert hn using 1
      ring
    · obtain ⟨a,ha⟩ := ho
      rw [halfB_odd_eq_zero (show Odd (m-i) from ⟨k-a-1,by unfold m at *;omega⟩)]
      simp
  rw [hh] at hs
  exact (not_lt.mpr hs) (by exact_mod_cast sign_B hk)

theorem no_rational (j l : ℕ) (hj : 6 ≤ j) (hl : j < l) (ej : Even j) (el : Even l)
    (u : ℚ) : ¬ Common j l (algebraMap ℚ ℂ u) := by
  rintro ⟨x,hx,h0,rj,rl⟩
  have hn : x*(x-1) ≠ 0 := hx ▸ h0
  have hi := congrArg Complex.im hx
  rw [eq_ratCast (algebraMap ℚ ℂ),Complex.ratCast_im,Complex.mul_im,Complex.sub_im,
    Complex.sub_re,Complex.one_re,Complex.one_im] at hi
  have hf : x.im*(2*x.re-1) = 0 := by linear_combination hi
  rcases mul_eq_zero.mp hf with he|he
  · have he' : x = algebraMap ℝ ℂ x.re := by apply Complex.ext <;> simp [he]
    have lift {n : ℕ} (h : aeval x (F n) = 0) : aeval x.re (F n) = 0 := by
      conv_lhs at h => arg 1; rw [he']
      rw [aeval_algebraMap_apply] at h
      exact (map_eq_zero_iff _ (algebraMap ℝ ℂ).injective).mp h
    have hz : x.re ≠ 0 ∧ x.re ≠ 1 := by
      constructor
      · intro e;apply hn;rw [he',e,map_zero,zero_mul]
      · intro e;apply hn;rw [he',e,map_one,sub_self,mul_zero]
    by_cases hp : 0 < x.re
    · exact real_pair j l hj hl ej el hp hz.2 (lift rj) (lift rl)
    exact real_pair j l hj hl ej el (show 0<1-x.re by linarith) (by intro e;apply hz.1;linarith)
      (reflect ej (lift rj)) (reflect el (lift rl))
  · obtain ⟨k,hk⟩ := ej
    rw [show j = 2*k by omega] at rj
    refine midpoint (k:=k) (by omega) (x-1/2) (-(x.im^2)) (by nlinarith) ?_ (by simpa using rj)
    rw [pow_two]
    apply Complex.ext <;> norm_num [Complex.mul_im,Complex.mul_re,pow_two] <;> rw [show x.re = 1/2 by linarith] <;> ring

end FH
end

noncomputable section
namespace FH
open Polynomial Finset
open scoped Nat Real

def b (i : ℕ) : ℝ := N i * (_root_.bernoulli i:ℝ)
def sgn (i : ℕ) : ℝ := if Even i then -(-1:ℝ)^(i/2) else 0

lemma sgn_norm (i : ℕ) : |sgn i| ≤ 1 := by unfold sgn; split <;> simp

lemma b_bounds (i : ℕ) : |b i| ≤ 2 ∧ |b i - sgn i| ≤ 4 / 2^i := by
  by_cases hi : i=0
  · subst i;norm_num [b,N,sgn,_root_.bernoulli_zero]
  by_cases hi' : i=1
  · subst i
    norm_num [b,N,sgn,_root_.bernoulli_one,abs_mul,abs_of_pos Real.pi_pos]
    all_goals nlinarith [pi_lt_four_from_zeta,Real.pi_pos]
  rcases Nat.even_or_odd i with he|ho
  · obtain ⟨k,he⟩ := he
    rw [←two_mul] at he
    have he' : sgn i = (-1:ℝ)^(k+1) := by
      unfold sgn
      rw [if_pos (show Even i from ⟨k,by omega⟩),show i/2=k by omega,pow_succ];ring
    let a := fun m : ℕ => 1/(m:ℝ)^i
    have ht : HasSum a (sgn i * b i) := by
      have h := hasSum_zeta_nat (k:=k) (by omega)
      rw [←he] at h
      rw [he',b,N,mul_pow]
      have hp : (2:ℝ)^i = 2^(i-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
      rw [hp]
      convert! h using 1
      ring
    have hh := ht.summable.sum_add_tsum_nat_add 2
    rw [ht.tsum_eq,show ∑ m ∈ range 2, a m = 1 by norm_num [a,Finset.sum_range_succ,hi]] at hh
    have hh' : 0 ≤ ∑' m : ℕ, a (m+2) := tsum_nonneg (fun _ => by unfold a;positivity)
    have hu : (∑' m : ℕ, a (m+2)) ≤ 4 / 2^i := by simpa [a] using zeta_tail i (by omega)
    have hu' : 4 / (2:ℝ)^i ≤ 1 := (div_le_one (by positivity)).mpr
      (by rw [show (4:ℝ)=2^2 by norm_num]; exact pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega : 2 ≤ i))
    have hsg : |sgn i| = 1 := by rw [he',abs_neg_one_pow]
    have hsq : sgn i * sgn i = 1 := by rw [←sq,←sq_abs,hsg];norm_num
    constructor
    · rw [←one_mul |b i|,←hsg,←abs_mul,abs_of_nonneg (by linarith : 0 ≤ sgn i*b i)];linarith
    · rw [←one_mul |b i-sgn i|,←hsg,←abs_mul,mul_sub,hsq,abs_of_nonneg (by linarith : 0 ≤ sgn i*b i-1)]
      linarith
  · rw [b,bernoulli_eq_zero_of_odd ho (by omega),sgn,if_neg (Nat.not_even_iff_odd.mpr ho)]
    norm_num
    positivity

lemma cast_fac {n i : ℕ} (hi : i ≤ n) :
    (n.choose i:ℝ)*(i !:ℝ)*((n-i)!:ℝ) = (n !:ℝ) := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi

lemma coeff_scale {n i : ℕ} (hi : i ≤ n) :
    N n * ((_root_.bernoulli (n-i):ℝ)*n.choose i) = b (n-i)*(2*π)^i/(i !:ℝ) := by
  have hn := cast_fac hi
  unfold b N
  rw [show (2*π)^n = (2*π)^(n-i)*(2*π)^i by rw [←pow_add,Nat.sub_add_cancel hi]]
  field_simp
  linear_combination ((_root_.bernoulli (n-i):ℝ))*hn

lemma bern_bound (i : ℕ) : |(_root_.bernoulli i : ℝ)| * 6^i ≤ 4*(i !:ℝ) := by
  have h := (b_bounds i).1
  rw [b,abs_mul,abs_of_pos (npos i),N,div_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
  have hle : (6:ℝ)^i ≤ (2*π)^i := pow_le_pow_left₀ (by norm_num) (by linarith [pi3]) _
  linarith [mul_le_mul_of_nonneg_left hle (abs_nonneg (_root_.bernoulli i:ℝ))]

end FH
end

noncomputable section
namespace FH
open Polynomial Finset
open scoped Nat Real

lemma root_sum {K : Type*} [Field K] [CharZero K] {n : ℕ} {x : K} (h : aeval x (F n) = 0) :
    ∑ i ∈ range n, (_root_.bernoulli i:K) * n.choose i * x^(n-i) = 0 := by
  rw [F,map_mul,map_sub,aeval_C,aeval_C,map_ofNat] at h
  have hh := (mul_eq_zero.mp h).resolve_left (by norm_num)
  simpa [Polynomial.bernoulli,Finset.sum_range_succ,aeval_monomial] using hh

lemma choose_fac {n i : ℕ} : (i ! : ℝ)*n.choose i ≤ (n:ℝ)^i := by
  exact_mod_cast (show i ! * n.choose i ≤ n^i by rw [←Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n i)

lemma large_term {z : ℂ} {n i : ℕ} (hz : (n:ℝ) ≤ ‖z‖) (hi : i ≤ n) :
    ‖(_root_.bernoulli i:ℂ)*n.choose i*z^(n-i)‖ ≤ 4*‖z‖^n*(1/6)^i := by
  rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow,←Complex.ofReal_ratCast,
    Complex.norm_real,Real.norm_eq_abs,div_pow,one_pow,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_right (bern_bound i) (Nat.cast_nonneg (α:=ℝ) (n.choose i))
  have hk := (choose_fac (n:=n) (i:=i)).trans (pow_le_pow_left₀ (by positivity) hz _)
  have hw : |(_root_.bernoulli i:ℝ)| *n.choose i*6^i ≤ 4*‖z‖^i := by linarith
  have hg := mul_le_mul_of_nonneg_right hw (pow_nonneg (norm_nonneg z) (n-i))
  rw [mul_assoc 4,←pow_add,Nat.add_sub_of_le hi] at hg
  linarith

lemma root_bound {n : ℕ} (hn : 6 ≤ n) {x : ℂ} (h : aeval x (F n) = 0) : ‖x‖ < n := by
  by_contra! he
  let f (i : ℕ) := (_root_.bernoulli i:ℂ) * n.choose i * x^(n-i)
  have hf : ∑ i ∈ range n, f i = 0 := root_sum h
  have h0 : f 0 = x^n := by simp [f,_root_.bernoulli_zero]
  have hsum : (∑ i ∈ (range n).erase 0, f i) = -x^n := by
    rw [←sum_erase_add _ f (mem_range.mpr (by omega : 0<n)),h0] at hf
    exact eq_neg_of_add_eq_zero_left hf
  have hg : ∑ i ∈ (range n).erase 0, (1/6:ℝ)^i ≤ 1/5 := by
    have hs := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/6) (by norm_num)
    have hb := hs.summable.sum_le_tsum (range n) (fun _ _ => by positivity)
    rw [hs.tsum_eq,←sum_erase_add _ _ (mem_range.mpr (by omega : 0<n)),pow_zero] at hb
    linarith
  have hpos : 0 < ‖x‖ := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < n)) he
  have hh := (norm_sum_le _ f).trans (sum_le_sum (s:=(range n).erase 0)
    (fun i hi => large_term he (mem_range.mp (mem_erase.mp hi).2).le))
  rw [hsum,norm_neg,norm_pow,←mul_sum] at hh
  nlinarith [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 4*‖x‖^n),
    pow_pos hpos n]

end FH
end

noncomputable section
namespace FH
open Polynomial Finset
open scoped Nat Real

def G (n : ℕ) (x : ℂ) := (N n:ℂ)*(aeval x (Polynomial.bernoulli n) - (_root_.bernoulli n:ℂ))
def w (x : ℂ) := ((2*π:ℝ):ℂ)*x
def bc (n i : ℕ) : ℝ := if i ≤ n then b (n-i) else 0
def sc (n i : ℕ) : ℝ := sgn n * (if Even i then (-1:ℝ)^(i/2) else 0)
def term (z : ℂ) (a : ℕ → ℝ) (i : ℕ) : ℂ := a i * z^i/(i !:ℂ)

lemma sc_eq {n i : ℕ} (he : Even n) (hi : i ≤ n) : sc n i = sgn (n-i) := by
  have h := Nat.even_iff.mp he
  by_cases hei : Even i
  · have h' := Nat.even_iff.mp hei
    have hni : Even (n-i) := Nat.even_iff.mpr (by omega)
    unfold sc sgn
    rw [if_pos hei,if_pos he,if_pos hni,neg_mul,←pow_add,
      show n/2+i/2 = (n-i)/2 + 2*(i/2) by omega,pow_add,pow_mul]
    norm_num
  · have hi' := Nat.even_iff.not.mp hei
    have hni : ¬Even (n-i) := Nat.even_iff.not.mpr (by omega)
    simp [sc,sgn,hei,hni]

lemma bc_bound (n i : ℕ) : |bc n i| ≤ 2 := by
  unfold bc;split
  · exact (b_bounds _).1
  · norm_num

lemma bc_error {n : ℕ} (he : Even n) (i : ℕ) : |bc n i-sc n i| ≤ 4/2^n * 2^i := by
  unfold bc
  split
  next h =>
    rw [sc_eq he h]
    apply le_trans (b_bounds _).2
    rw [show (2:ℝ)^n = 2^(n-i)*2^i by rw [←pow_add,Nat.sub_add_cancel h]]
    exact le_of_eq (by field_simp)
  next h =>
    have hi : (2:ℝ)^n ≤ 2^i := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : |sc n i| ≤ 1 := by
      unfold sc
      split
      · rw [abs_mul,abs_neg_one_pow,mul_one];exact sgn_norm _
      · norm_num
    rw [zero_sub,abs_neg,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2:ℝ)^n),show 0 < (2:ℝ)^i by positivity]

lemma norm_w (x : ℂ) : ‖w x‖ = 2*π*‖x‖ := by
  rw [w,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

lemma series_B (n : ℕ) (x : ℂ) : HasSum (term (w x) (bc n)) ((N n:ℂ)*aeval x (Polynomial.bernoulli n)) := by
  rw [Polynomial.bernoulli_def,map_sum,mul_sum]
  convert! hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional ℕ) (s:=range (n+1)) (f:=term (w x) (bc n))
    (by intro i hi; simp [term,bc,show ¬ i ≤ n by simp at hi;omega]) using 1
  apply sum_congr rfl
  intro i hi
  have h := mem_range_succ_iff.mp hi
  rw [aeval_monomial,eq_ratCast (algebraMap ℚ ℂ),term,bc,if_pos h,w,mul_pow]
  have hh := congrArg Complex.ofReal (coeff_scale h)
  push_cast at hh ⊢
  linear_combination x^i * hh

lemma series_G {n : ℕ} (hn : 6 ≤ n) (he : Even n) (x : ℂ) :
    HasSum (fun i : ℕ => term (w x) (bc n) (i+2)) (G n x) := by
  have h := series_B n x
  have ho : Odd (n-1) := by obtain ⟨k,h⟩ := he; exact ⟨k-1,by omega⟩
  have hh : b (n-1) = 0 := by rw [b,bernoulli_eq_zero_of_odd ho (by omega)];simp
  have hs : ∑ i ∈ range 2, term (w x) (bc n) i = (N n:ℂ) * (_root_.bernoulli n:ℂ) := by
    simp [sum_range_succ,term,bc,show 1≤n by omega,hh]
    simp [b]
  rw [hasSum_nat_add_iff,hs,G]
  convert! h using 1
  ring

lemma series_cos (n : ℕ) (z : ℂ) :
    HasSum (fun i : ℕ => term z (sc n) (i+2)) ((sgn n:ℂ) * (Complex.cos z-1)) := by
  have he : HasSum (fun i : ℕ => term z (sc n) (2*i)) ((sgn n:ℂ)*Complex.cos z) := by
    convert! (Complex.hasSum_cos z).mul_left (sgn n:ℂ) using 1
    funext i
    simp [term,sc,show Even (2*i) from ⟨i,by omega⟩]
    ring
  have ho : HasSum (fun i : ℕ => term z (sc n) (2*i+1)) 0 := by
    simp [term,sc]
  have h := HasSum.even_add_odd (f:=term z (sc n)) he ho
  rw [hasSum_nat_add_iff]
  have ht : ∑ i ∈ range 2, term z (sc n) i = (sgn n:ℂ) := by norm_num [sum_range_succ,term,sc]
  rw [ht]
  convert! h using 1
  ring

lemma G_root {n k : ℕ} (hn : 6 ≤ n) {x : ℂ} (h : aeval (x+k) (F n) = 0) :
    ‖G n x‖ = c n*‖sums n k x‖ := by
  rw [G,translate_root h,norm_mul,norm_mul,norm_neg,Complex.norm_real,
    Real.norm_of_nonneg (npos n).le,Complex.norm_natCast,←mul_assoc,←cN (by omega)]

end FH
end

noncomputable section
namespace FH
open Polynomial Finset
open scoped Nat Real

lemma majorant {z u : ℂ} {a : ℕ → ℝ} {B D : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ D)
    (ha : ∀ i, |a i| ≤ B*D^i) (h : HasSum (fun i => term z a (i+2)) u) :
    ‖u‖ ≤ B*(D*‖z‖)^2 * Real.exp (D*‖z‖) := by
  rw [Real.exp_eq_exp_ℝ]
  apply h.norm_le_of_bounded ((NormedSpace.expSeries_div_hasSum_exp (D*‖z‖)).mul_left _)
  intro i
  rw [term,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (ha (i+2))
    (pow_nonneg (norm_nonneg z) _)) (by positivity)).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity : (0:ℝ) < (i !:ℝ))
    (by exact_mod_cast (Nat.factorial_le (by omega : i ≤ i+2)))).trans ?_
  exact le_of_eq (by rw [pow_add,pow_add];ring)

lemma G_bound {n : ℕ} (hn : 6 ≤ n) (he : Even n) (x : ℂ) :
    ‖G n x‖ ≤ 2*‖w x‖^2 * Real.exp ‖w x‖ := by
  simpa only [one_mul] using majorant (B:=2) (D:=1) (by norm_num) (by norm_num)
    (fun i => by simpa using bc_bound n i) (series_G hn he x)

lemma G_error {n : ℕ} (hn : 6 ≤ n) (he : Even n) (x : ℂ) :
    ‖G n x - (sgn n:ℂ) * (Complex.cos (w x)-1)‖ ≤ 4/2^n*(2*‖w x‖)^2*Real.exp (2*‖w x‖) := by
  apply majorant (a:=fun i => bc n i-sc n i) (by positivity) (by norm_num) (bc_error he)
  exact ((series_G hn he x).sub (series_cos n (w x))).congr_fun
    (fun i => by simp only [term,Complex.ofReal_sub,sub_mul,sub_div])

lemma norm_sin_sq (z : ℂ) :
    ‖Complex.sin z‖^2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [Complex.sin_eq,←Complex.ofReal_sin,←Complex.ofReal_cos,←Complex.ofReal_cosh,
    ←Complex.ofReal_sinh,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,
    Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_add,add_zero,sub_zero,mul_one]
  linear_combination Real.sinh z.im ^ 2 * Real.sin_sq_add_cos_sq z.re +
    Real.sin z.re ^ 2 * Real.cosh_sq_sub_sinh_sq z.im

lemma strip (x : ℂ) (hx : |x.re| ≤ 1/2) :
    8*‖x‖^2 ≤ ‖Complex.cos (w x)-1‖ := by
  have ha : |π*x.re| ≤ π/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have hs : 2*|x.re| ≤ |Real.sin (π*x.re)| := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos] : |π*x.re| ≤ π)]
    refine le_trans (le_of_eq ?_) (Real.mul_le_sin (abs_nonneg _) ha)
    rw [abs_mul,abs_of_pos Real.pi_pos]
    field_simp
  have hi : 2*|x.im| ≤ |Real.sinh (π*x.im)| := by
    rw [Real.abs_sinh]
    refine le_trans ?_ (Real.self_le_sinh_iff.mpr (abs_nonneg _))
    rw [abs_mul,abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_right (by linarith [pi3]) (abs_nonneg _)
  have h : Complex.cos (w x) - 1 = -2*Complex.sin ((π:ℂ)*x)^2 := by
    rw [w,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_assoc,Complex.cos_two_mul']
    linear_combination Complex.sin_sq_add_cos_sq ((π:ℂ)*x)
  rw [h,norm_mul,norm_neg,Complex.norm_ofNat,norm_pow,norm_sin_sq,Complex.sq_norm,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,zero_mul,sub_zero,add_zero]
  have hh := pow_le_pow_left₀ (by positivity) hs 2
  have hh' := pow_le_pow_left₀ (by positivity) hi 2
  rw [mul_pow,sq_abs,sq_abs] at hh hh'
  linarith

end FH
end

noncomputable section
namespace FH
open Polynomial Finset
open scoped Nat Real

lemma e_bound {j l : ℕ} (hj : 6 ≤ j) (hl : 64*j ≤ l) {y : ℝ} (hy : y ≤ 16*j) :
    1024 * Real.exp y ≤ 2^l := by
  have h : Real.exp y ≤ Real.exp 1 ^ (16*j) := by
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  calc
    _ ≤ 2^10 * ((2:ℝ)^2)^(16*j) := by
      rw [show (1024:ℝ)=2^10 by norm_num]
      exact mul_le_mul_of_nonneg_left (h.trans (pow_le_pow_left₀ (Real.exp_pos _).le
        (by linarith [Real.exp_one_lt_three]) _)) (by positivity)
    _ ≤ _ := by rw [←pow_mul,←pow_add];exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma G_big {j l : ℕ} (hj : 6 ≤ j) (hl : 64*j ≤ l) (el : Even l)
    {x : ℂ} (hx : |x.re| ≤ 1/2) (hjx : ‖x‖ ≤ j) : 7*‖x‖^2 ≤ ‖G l x‖ := by
  have hw : 2*‖w x‖ ≤ 16*‖x‖ := by
    rw [norm_w]
    nlinarith [mul_le_mul_of_nonneg_right pi_lt_four_from_zeta.le (norm_nonneg x)]
  have h := e_bound hj hl (show 2*‖w x‖ ≤ 16*j by linarith)
  have ht : 4/2^l*(2*‖w x‖)^2*Real.exp (2*‖w x‖) ≤ ‖x‖^2 := by
    have hh := pow_le_pow_left₀ (by positivity) hw 2
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hh (Real.exp_pos (2*‖w x‖)).le,
      mul_le_mul_of_nonneg_left h (sq_nonneg ‖x‖)]
  have he := (G_error (by omega) el x).trans ht
  have hn := norm_le_norm_add_norm_sub (G l x) ((sgn l:ℂ) * (Complex.cos (w x)-1))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,sgn,if_pos el,abs_neg,abs_neg_one_pow,one_mul] at hn
  rw [sgn,if_pos el] at he
  linarith [strip x hx]

lemma G_small {j : ℕ} (hj : 6 ≤ j) (ej : Even j) {x : ℂ} (hx : (j:ℝ)*‖x‖ ≤ 1/16) :
    ‖G j x‖ ≤ 256*‖x‖^2 := by
  have hj' : (6:ℝ) ≤ j := by exact_mod_cast hj
  have hw : ‖w x‖ ≤ 8*‖x‖ := by
    rw [norm_w]
    nlinarith [mul_le_mul_of_nonneg_right pi_lt_four_from_zeta.le (norm_nonneg x)]
  have hw' : ‖w x‖ ≤ 1/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hj' (norm_nonneg x)]
  have h : Real.exp ‖w x‖ ≤ 2 :=
    (Real.exp_le_exp.mpr hw').trans ((Real.exp_bound_div_one_sub_of_interval
      (by norm_num) (by norm_num)).trans (by norm_num))
  refine (G_bound hj ej x).trans ?_
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hw 2,
    mul_le_mul_of_nonneg_left h (sq_nonneg ‖w x‖)]

lemma fac_stirling {j a : ℕ} (hj : 6 ≤ j) (ha : 60*j ≤ a) :
    (2*π)^a * (j:ℝ)^a * 2^a ≤ (a ! : ℝ) := by
  have hp : (6:ℝ) ≤ j := by exact_mod_cast hj
  have h : 60*(j:ℝ) ≤ a := by exact_mod_cast ha
  rw [←mul_pow,←mul_pow]
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) (le_trans
    (le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr ?_))
    (Stirling.le_factorial_stirling a))
  · rw [le_div_iff₀ (Real.exp_pos _)]
    have h1 : 2*π*j*2 ≤ 16*(j:ℝ) := by nlinarith [pi_lt_four_from_zeta]
    nlinarith [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le
      (by positivity : 0 ≤ 2*π*j*2)]
  · nlinarith [pi3]

lemma c_gap {j l : ℕ} (hj : 6 ≤ j) (hl : 64*j ≤ l) :
    c l * (j:ℝ)^(l-j) * 2^(l-j) ≤ c j := by
  have hf : ((j-1)!:ℝ) * ((l-j)!:ℝ) ≤ ((l-1)!:ℝ) := by
    have h := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add (j-1) (l-j))
    rw [show j-1+(l-j)=l-1 by omega] at h
    exact_mod_cast h
  have hb := fac_stirling hj (show 60*j ≤ l-j by omega)
  unfold c
  rw [show (2*π)^l=(2*π)^j*(2*π)^(l-j) by rw [←pow_add,Nat.add_sub_of_le (by omega)]]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ((j-1)!:ℝ))]

lemma c_large {j l : ℕ} (hj : 6 ≤ j) (hl : 64*j ≤ l) :
    c l * (j:ℝ)^(l-1) * 2^(l-1) ≤ 4 := by
  have hb := fac_stirling hj (show 60*j ≤ l-1 by omega)
  unfold c
  rw [show (2*π)^l=(2*π)*(2*π)^(l-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega)]]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hb Real.pi_pos.le,
    mul_le_mul_of_nonneg_right pi_lt_four_from_zeta.le (by positivity : 0 ≤ ((l-1)!:ℝ))]

end FH
end

noncomputable section
namespace FH
open Polynomial Finset
open scoped Nat Real

lemma power_change {n : ℕ} {x : ℂ} (hx : n*‖x‖ ≤ 1/16) {i : ℕ} (hi : 1 ≤ i) :
    ‖(x+i)^n-(i:ℂ)^n‖ ≤ 2*n*‖x‖*(i:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hx
    have h := ih (by linarith [norm_nonneg x])
    have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
    have hb := norm_le_norm_add_norm_sub ((i:ℂ)^n) ((x+i)^n)
    rw [norm_pow (i:ℂ),Complex.norm_natCast,norm_sub_rev] at hb
    have hc : ‖(x+i)^n‖ ≤ 2*(i:ℝ)^n := by
      nlinarith [mul_le_mul_of_nonneg_right
        (show 2*n*‖x‖ ≤ 1 by linarith [norm_nonneg x]) (show 0 ≤ (i:ℝ)^n by positivity)]
    rw [pow_succ,pow_succ,Nat.cast_succ,pow_succ,
      show (x+i)^n*(x+i)-(i:ℂ)^n*i = ((x+i)^n-(i:ℂ)^n)*i+(x+i)^n*x by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_natCast]
    have hd : ‖(x+i)^n‖ ≤ 2*(i:ℝ)^n*i :=
      hc.trans (le_mul_of_one_le_right (by positivity) hi')
    linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) i),
      mul_le_mul_of_nonneg_right hd (norm_nonneg x)]

set_option maxHeartbeats 600000 in
lemma powers_sector {j k : ℕ} (hj : 6 ≤ j) {x : ℂ} (hx : (j:ℝ)*‖x‖ ≤ 1/16) :
    (∑ i ∈ range k, ‖(x+i)^(j-1)‖) ≤ 4 * ‖sums j k x‖ := by
  rcases k with _|_|k
  · simp [sums]
  · simp [sums]; linarith [pow_nonneg (norm_nonneg x) (j-1)]
  let f (i : ℕ) := (x+i)^(j-1)
  let g (i : ℕ) := (i:ℝ)^(j-1)
  let S := (range (k+2)).erase 0
  have hn : ((j-1:ℕ):ℝ)*‖x‖ ≤ 1/16 := le_trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.sub_le j 1) (norm_nonneg _)) hx
  have hd (i : ℕ) (hi : i ∈ S) : 2 * ‖f i‖ ≤ 3 * (f i).re := by
    have h := power_change hn (show 1 ≤ i from Nat.one_le_iff_ne_zero.mpr (mem_erase.mp hi).1)
    have h' : ‖f i - (g i : ℂ)‖ ≤ g i/8 := by
      rw [show (g i:ℂ)=(i:ℂ)^(j-1) by simp [g]]
      refine h.trans ?_
      dsimp [g]
      linarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ (i:ℝ)^(j-1) by positivity)]
    have hr := Complex.re_le_norm ((g i:ℂ) - f i)
    rw [Complex.sub_re,Complex.ofReal_re,norm_sub_rev] at hr
    have ha := norm_sub_norm_le (f i) (g i:ℂ)
    rw [Complex.norm_of_nonneg (show 0 ≤ g i by unfold g;positivity)] at ha
    linarith [show 0 ≤ g i by unfold g; positivity]
  have hs : 2 * (∑ i ∈ S, ‖f i‖) ≤ 3 * ∑ i ∈ S, (f i).re := by
    rw [mul_sum,mul_sum]
    exact sum_le_sum hd
  have hb : 7/8 ≤ ∑ i ∈ S, (f i).re := by
    have h1 := power_change hn (le_refl 1)
    have he := Complex.re_le_norm ((1:ℂ)^(j-1)-f 1)
    rw [norm_sub_rev] at he
    simp only [Nat.cast_one,one_pow,mul_one] at h1
    simp only [f,Nat.cast_one,one_pow,Complex.sub_re,Complex.one_re] at he
    have hp : 7/8 ≤ (f 1).re := by simp only [f,Nat.cast_one];linarith
    exact hp.trans (single_le_sum (f:=fun i => (f i).re)
      (fun i hi => by linarith [hd i hi,norm_nonneg (f i)]) (by simp [S]))
  have ht : ‖f 0‖ ≤ 1/16 := by
    have hy : ‖x‖ ≤ 1/16 := (le_mul_of_one_le_left (norm_nonneg x)
      (by exact_mod_cast (by omega : 1 ≤ j) : (1:ℝ) ≤ j)).trans hx
    simp only [f,Nat.cast_zero,add_zero,norm_pow]
    exact (pow_le_pow_of_le_one (norm_nonneg _) (by linarith) (by omega : 1≤j-1)).trans (by simpa using hy)
  have hr := Complex.re_le_norm (∑ i ∈ range (k+2), f i)
  have h0 := Complex.re_le_norm (-f 0)
  rw [Complex.neg_re,norm_neg] at h0
  rw [Complex.re_sum,←sum_erase_add _ _ (mem_range.mpr (by omega : 0<k+2))] at hr
  change ∑ i ∈ range (k+2), ‖f i‖ ≤ 4 * ‖∑ i ∈ range (k+2), f i‖
  rw [←sum_erase_add _ (fun i => ‖f i‖) (mem_range.mpr (by omega : 0<k+2))]
  dsimp [S] at hs hb
  linarith

end FH
end

noncomputable section
namespace FH
open Polynomial Finset
open scoped Nat Real

lemma nearest {j : ℕ} {x : ℂ} (hx : 1/2 ≤ x.re) (hb : ‖x‖ < j) :
    ∃ k : ℕ, ∃ y : ℂ, x = y+k ∧ |y.re| ≤ 1/2 ∧ k ≤ j ∧
      ∀ i : ℕ, i ≤ k → ‖y+i‖ ≤ j := by
  let k := ⌊x.re+1/2⌋₊
  let y := x-(k:ℂ)
  have h1 : (k:ℝ) ≤ x.re+1/2 := Nat.floor_le (by linarith)
  have h2 : x.re+1/2 < k+1 := Nat.lt_floor_add_one _
  have hy : y.re = x.re-(k:ℝ) := by simp [y]
  have hh := Complex.re_le_norm x
  have hk : (k:ℝ) < (j:ℝ)+1 := by linarith
  refine ⟨k,y,by simp [y],abs_le.mpr ⟨by linarith,by linarith⟩,
    Nat.le_of_lt_succ (by exact_mod_cast hk),?_⟩
  intro i hi
  have hir : (i:ℝ) ≤ k := by exact_mod_cast hi
  apply le_trans _ hb.le
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)).mp
  have ha : |(y+i).re| ≤ x.re := by
    rw [Complex.add_re,Complex.natCast_re,abs_le];constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hi' : (y+i).im=x.im := by simp [y]
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,hi']
  nlinarith [sq_le_sq.mpr (ha.trans (le_abs_self _))]

lemma sum_big {x : ℂ} {k j l : ℕ} (hj : 6 ≤ j) (hl : j < l)
    (h : ∀ i : ℕ, i ≤ k → ‖x+i‖ ≤ j) :
    ‖sums l k x‖ ≤ (k:ℝ)*(j:ℝ)^(l-1) ∧
    ‖sums l k x‖ ≤ (j:ℝ)^(l-j)*∑ i ∈ range k, ‖(x+i)^(j-1)‖ := by
  constructor
  · refine (norm_sum_le ..).trans ?_
    have hw : ∑ _i ∈ range k, (j:ℝ)^(l-1) = (k:ℝ)*(j:ℝ)^(l-1) := by simp
    rw [←hw]
    apply sum_le_sum
    intro i hi
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h i (mem_range.mp hi).le) _
  · refine (norm_sum_le ..).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [norm_pow,norm_pow]
    rw [show l-1=l-j+(j-1) by omega,pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (h i (mem_range.mp hi).le) _) (by positivity)

lemma tiny {j l : ℕ} (hj : 6 ≤ j) (hl : 64*j ≤ l) {y : ℝ} (hy : 0 ≤ y)
    (h : 7*y^2 * 2^(l-1) ≤ 4*j) : j*y ≤ 1/16 := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have ht : (j:ℝ) ≤ 2^j := by exact_mod_cast Nat.lt_two_pow_self.le
  have hw : 1024 * (j:ℝ)^3 ≤ 2^(l-1) := calc
    _ ≤ 2^10 * ((2:ℝ)^j)^3 := by
      rw [show (1024:ℝ)=2^10 by norm_num]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ht 3) (by positivity)
    _ ≤ _ := by rw [←pow_mul,←pow_add];exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (2:ℕ) ≠ 0)).mp
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 7*y^2)]

lemma separated {j l : ℕ} (hj : 6 ≤ j) (hl : 64*j ≤ l) (ej : Even j) (el : Even l)
    {x : ℂ} (hx : 1/2 ≤ x.re) (hne : x ≠ 1)
    (rj : aeval x (F j) = 0) (rl : aeval x (F l) = 0) : False := by
  obtain ⟨k,y,he,hy,hk,hb⟩ := nearest hx (root_bound hj rj)
  have hy' : ‖y‖ ≤ j := by simpa using hb 0 (by omega)
  have hy0 : y ≠ 0 := by
    intro h
    rw [h,zero_add] at he
    have he' : x = algebraMap ℝ ℂ (k:ℝ) := by simpa using he
    have hp : 0 < (k:ℝ) := by rw [he,Complex.natCast_re] at hx;linarith
    have h1 : (k:ℝ) ≠ 1 := fun hh => hne (he'.trans (by rw [hh,map_one]))
    rw [he',aeval_algebraMap_apply,map_eq_zero_iff _ (algebraMap ℝ ℂ).injective] at rj rl
    exact real_pair _ _ hj (by omega) ej el hp h1 rj rl
  rw [he] at rj rl
  have ha := G_big hj hl el hy hy'
  have hl' : j < l := by omega
  have hs := sum_big hj hl' hb
  rw [G_root (by omega) rl] at ha
  have hp : (j:ℝ)*‖y‖ ≤ 1/16 := by
    apply tiny hj hl (norm_nonneg _)
    have hi := (ha.trans (mul_le_mul_of_nonneg_left hs.1 (cp l).le))
    have hk' : (k:ℝ) ≤ j := by exact_mod_cast hk
    linarith [mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (2:ℝ)^(l-1)),
      mul_le_mul_of_nonneg_left (c_large hj hl) (Nat.cast_nonneg (α:=ℝ) k)]
  have hm := G_small hj ej hp
  rw [G_root hj rj] at hm
  have hs' := hs.2.trans (mul_le_mul_of_nonneg_left (powers_sector (k:=k) hj hp) (by positivity))
  have hi := ha.trans (mul_le_mul_of_nonneg_left hs' (cp l).le)
  have he' : (1024:ℝ) ≤ 2^(l-j) := by
    rw [show (1024:ℝ)=2^10 by norm_num];exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (2:ℝ)^(l-j)),
    mul_le_mul_of_nonneg_right (c_gap hj hl) (norm_nonneg (sums j k y)),
    mul_le_mul_of_nonneg_left he' (sq_nonneg ‖y‖),sq_pos_of_pos (norm_pos_iff.mpr hy0)]

theorem large (j l : ℕ) (hj : 6 ≤ j) (_hl : j < l) (ej : Even j) (el : Even l)
    (u : ℂ) (h : Common j l u) : l < 64*j := by
  obtain ⟨x,rfl,h0,rj,rl⟩ := h
  by_contra! h
  by_cases hx : 1/2 ≤ x.re
  · exact separated hj h ej el hx (by intro hh;apply h0;rw [hh,sub_self,mul_zero]) rj rl
  · exact separated hj h ej el (x:=1-x)
      (by rw [Complex.sub_re,Complex.one_re];linarith)
      (by intro hh;apply h0;rw [show x=0 by linear_combination -hh,zero_mul])
      (reflect ej rj) (reflect el rl)

end FH
end

namespace FH.Small
open Polynomial Finset
open scoped nonZeroDivisors

abbrev Rows := List ℤ
noncomputable def poly (R : Type*) [CommRing R] : Rows → R[X]
  | [] => 0
  | a::v => C (a:R) + X * poly R v

def ev (x : ℤ) : Rows → ℤ
  | [] => 0
  | a::v => a+x*ev x v

def psum (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => psum n k + (k:ℤ)^(n-1)

def valOK (n D : ℕ) (v : Rows) (k : ℕ) : Bool :=
  let u := (k:ℤ)*(k-1:ℤ)
  u^2*ev u v == 2*D*n*psum n k

variable {R S : Type*} [CommRing R] [CommRing S]
lemma map_poly (f : R →+* S) (v : Rows) : (poly R v).map f = poly S v := by
  induction v with
  | nil => simp [poly]
  | cons a v ih => simp [poly,ih]

lemma ev_poly (x : ℤ) (v : Rows) : (poly ℚ v).eval (x:ℚ) = (ev x v:ℚ) := by
  induction v with
  | nil => simp [poly,ev]
  | cons a v ih => simp [poly,ev,ih]

lemma psum_cast (n k : ℕ) : (psum n k:ℚ) = sums n k (0:ℚ) := by
  induction k with
  | zero => simp [psum,sums]
  | succ k ih => simp [psum,ih,sums,sum_range_succ]

lemma poly_deg [Nontrivial R] (v : Rows) : (poly R v).natDegree ≤ v.length-1 := by
  induction v with
  | nil => simp [poly]
  | cons a v ih =>
    cases v with
    | nil => simp [poly]
    | cons b v =>
      rw [poly]
      refine (natDegree_add_le ..).trans (max_le ?_ (natDegree_mul_le.trans ?_))
      · simp
      rw [natDegree_X]
      simp only [List.length_cons] at *
      omega

lemma coeff_poly (v : Rows) (n : ℕ) : (poly R v).coeff n = (v[n]?.getD 0:ℤ) := by
  induction v generalizing n with
  | nil => simp [poly]
  | cons a v ih =>
    cases n with
    | zero => simp [poly]
    | succ n => rw [poly,coeff_add,coeff_C,if_neg (by omega),coeff_X_mul,ih,zero_add];rfl

lemma degreeF (n : ℕ) : (F n).natDegree ≤ n := by
  unfold F
  refine (natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans (max_le ?_ (by simp)))
  rw [Polynomial.bernoulli_def]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_monomial_le _).trans (mem_range_succ_iff.mp hi)

lemma f_eval (n k : ℕ) : (F n).eval (k:ℚ) = (2:ℚ)*n*psum n k := by
  have h := translate n k (0:ℚ)
  rw [zero_add] at h
  change (Polynomial.bernoulli n).eval (k:ℚ) = (Polynomial.bernoulli n).eval 0 + (n:ℚ)*sums n k 0 at h
  rw [bernoulli_eval_zero] at h
  rw [F,eval_mul,eval_C,eval_sub,eval_C,h,psum_cast]
  ring

set_option maxHeartbeats 800000 in
lemma interpolate {n D : ℕ} (hn : 6 ≤ n) (he : Even n) {v : Rows} (hlen : 2*v.length+2 ≤ n)
    (ht : (List.range (n+1)).all (valOK n D v) = true) :
    poly ℚ v = C (D:ℚ) * P n := by
  have hu : U.natDegree = 2 := by
    have hh : (X-1:ℚ[X]) ≠ 0 := by intro h; have := congrArg (eval (0:ℚ)) h;norm_num at this
    rw [U,natDegree_mul X_ne_zero hh,natDegree_X,←C_1,natDegree_X_sub_C]
  have hz : U ≠ 0 := by intro h;simp [h] at hu
  have ha : U^2 * (poly ℚ v).comp U = C (D:ℚ)*F n := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f:=fun i : Fin (n+1) => (i.val:ℚ))
      (fun _ _ h => Fin.ext (Nat.cast_injective (R:=ℚ) h))
    · intro i
      have hi := List.all_eq_true.mp ht i.val (List.mem_range.mpr i.isLt)
      simp only [valOK,beq_iff_eq] at hi
      let u := (i.val:ℤ)*(i.val-1:ℤ)
      have hc := congrArg (fun z : ℤ => (z:ℚ)) hi
      change ((u^2*ev u v:ℤ):ℚ) = ((2*D*n*psum n i.val:ℤ):ℚ) at hc
      have ei : U.eval (i.val:ℚ) = (u:ℚ) := by simp [U,u]
      rw [eval_mul,eval_pow,eval_comp,ei,ev_poly,eval_mul,eval_C,f_eval]
      push_cast at hc
      linear_combination hc
    · rw [Fintype.card_fin, Nat.lt_succ_iff]
      apply max_le _ ((natDegree_C_mul_le ..).trans (degreeF n))
      apply natDegree_mul_le.trans
      rw [natDegree_pow,hu,natDegree_comp,hu]
      have := poly_deg (R:=ℚ) v
      omega
  rw [(spec hn he).1,mul_left_comm,←C_comp (p:=U) (a:=(D:ℚ)),←mul_comp] at ha
  have hb := mul_left_cancel₀ (pow_ne_zero 2 hz) ha
  have hc := comp_eq_zero_iff.mp (show (poly ℚ v - C (D:ℚ)*P n).comp U=0 by rw [sub_comp,hb,sub_self])
  exact sub_eq_zero.mp (hc.resolve_right (fun h => by rw [h.2,natDegree_C] at hu;omega))

end FH.Small

/-! ## Small prime certificates for possible quadratic factors -/

namespace FH.Small
open Polynomial IsLocalization
open scoped nonZeroDivisors

lemma lift_divisor {g : ℚ[X]} {f : ℤ[X]} (hg : g ∣ f.map (algebraMap ℤ ℚ)) :
    ∃ h : ℤ[X], h ∣ f ∧ h.natDegree = g.natDegree := by
  let h := integerNormalization ℤ⁰ g
  obtain ⟨b,hb,he⟩ := integerNormalization_spec ℤ⁰ g
  have hb' : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hq : (b:ℚ) ≠ 0 := by exact_mod_cast hb'
  have hu : IsUnit (C (b:ℚ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hq)
  have hh : h.map (algebraMap ℤ ℚ) = C (b:ℚ)*g := by
    rw [show h.map (algebraMap ℤ ℚ) = b • g from he,zsmul_eq_mul,map_intCast]
  refine ⟨h.primPart,?_,?_⟩
  · apply (isPrimitive_primPart h).dvd_of_fraction_map_dvd_fraction_map (K:=ℚ)
    refine (map_dvd (mapRingHom (algebraMap ℤ ℚ)) (primPart_dvd h)).trans ?_
    change h.map (algebraMap ℤ ℚ) ∣ _
    rw [hh]
    simpa only [one_mul] using mul_dvd_mul (hu.dvd : C (b:ℚ) ∣ (1:ℚ[X])) hg
  · rw [natDegree_primPart,←natDegree_map_eq_of_injective (f:=algebraMap ℤ ℚ) (Int.cast_injective (α:=ℚ)) h]
    rw [hh,natDegree_C_mul hq]

lemma reduce {g : ℚ[X]} (hg : g.natDegree=2) {v : Rows}
    (hd : g ∣ poly ℚ v) (p : ℕ) [Fact p.Prime]
    (hl : (v[v.length-1]?.getD 0) % (p:ℤ) ≠ 0) :
    ∃ f : (ZMod p)[X], Irreducible f ∧ f ∣ poly (ZMod p) v ∧ f ∣ X^(p^2)-X := by
  let rho := Int.castRingHom (ZMod p)
  have hn : (poly (ZMod p) v).coeff (v.length-1) ≠ 0 := by
    rw [coeff_poly,Ne,CharP.intCast_eq_zero_iff (ZMod p) p,Int.dvd_iff_emod_eq_zero]
    exact hl
  have hne : poly (ZMod p) v ≠ 0 := by intro h;simp [h] at hn
  obtain ⟨h,hf,hh⟩ := lift_divisor (f:=poly ℤ v) (g:=g) (by rw [map_poly]; exact hd)
  obtain ⟨q,hq⟩ := hf
  have hq' : poly (ZMod p) v = h.map rho * q.map rho := by rw [←map_poly rho,hq,Polynomial.map_mul]
  have ht : (h.map rho).natDegree = 2 := by
    have hn' := natDegree_eq_of_le_of_coeff_ne_zero (poly_deg v) hn
    rw [hq'] at hn' hne
    have hm := mul_ne_zero_iff.mp hne
    rw [natDegree_mul hm.1 hm.2] at hn'
    have hpp := poly_deg (R:=ℤ) v
    rw [hq,natDegree_mul (by intro e;simp [e] at hm) (by intro e;simp [e] at hm)] at hpp
    have hu := natDegree_map_le (p:=q) (f:=rho)
    have hv := natDegree_map_le (p:=h) (f:=rho)
    omega
  obtain ⟨f,hi,hfd⟩ := exists_irreducible_of_natDegree_ne_zero (show (h.map rho).natDegree ≠ 0 by omega)
  have hu := natDegree_le_of_dvd hfd (by intro e;rw [e,natDegree_zero] at ht;omega)
  have hp := hi.natDegree_pos
  refine ⟨f,hi,hfd.trans (by rw [hq'];exact dvd_mul_right _ _),?_⟩
  have e := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=2)
  rw [Nat.card_zmod] at e
  apply e.mp
  rcases show f.natDegree=1 ∨ f.natDegree=2 by omega with h|h <;> simp [h]

end FH.Small

namespace FH.Small
open Polynomial

def plus : Rows → Rows → Rows
  | [], b => b
  | a::as, [] => a::as
  | a::as, b::bs => (a+b)::plus as bs

def times : Rows → Rows → Rows
  | [], _ => []
  | a::as, b => plus (b.map (a*·)) (0::times as b)

def diff (a b : Rows) := plus a (b.map (-1*·))

def eqp (p : ℕ) (a b : Rows) : Bool := (diff a b).all (fun i => i % (p:ℤ) == 0)

variable {R : Type*} [CommRing R]

lemma pl (a b : Rows) : poly R (plus a b) = poly R a + poly R b := by
  induction a generalizing b with
  | nil => simp [plus,poly]
  | cons x a ih =>
    cases b with
    | nil => simp [plus,poly]
    | cons y b =>
      rw [plus,poly,poly,poly,ih,Int.cast_add,map_add];ring

lemma scale (x : ℤ) (a : Rows) : poly R (a.map (x*·)) = C (x:R) * poly R a := by
  induction a with
  | nil => simp [poly]
  | cons y a ih =>
    rw [List.map_cons,poly,poly,ih,Int.cast_mul,map_mul];ring

lemma tm (a b : Rows) : poly R (times a b) = poly R a * poly R b := by
  induction a with
  | nil => simp [times,poly]
  | cons x a ih => rw [times,pl,scale,poly,poly,ih,Int.cast_zero,map_zero];ring

lemma df (a b : Rows) : poly R (diff a b) = poly R a - poly R b := by
  rw [diff,pl,scale];simp [sub_eq_add_neg]

lemma zero (p : ℕ) (a : Rows) (ha : a.all (fun i => i % (p:ℤ) == 0) = true) :
    poly (ZMod p) a = 0 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at ha
    have hx := (CharP.intCast_eq_zero_iff (ZMod p) p x).mpr (Int.dvd_iff_emod_eq_zero.mpr ha.1)
    rw [poly,hx,map_zero,ih ha.2,mul_zero,zero_add]

lemma eqp_sound {p : ℕ} {a b : Rows} (h : eqp p a b = true) :
    poly (ZMod p) a = poly (ZMod p) b := by
  have hz := zero p (diff a b) h
  rwa [df,sub_eq_zero] at hz

abbrev Step := Bool × Rows × Rows

def go (p : ℕ) (f u v : Rows) (m : ℕ) (r : Rows) : List Step → Bool
  | [] => (m == p^2) && eqp p (plus (times u (diff r [0,1])) (times v f)) [1]
  | (b,h,s)::t => eqp p (if b then 0::times r r else times r r) (plus (times h f) s)
      && go p f u v (2*m+b.toNat) s t

set_option maxHeartbeats 600000 in
lemma binary {p : ℕ} [Fact p.Prime] {f u v : Rows} {g : (ZMod p)[X]} (gi : Irreducible g)
    (gf : g ∣ poly (ZMod p) f) (gp : g ∣ X^(p^2)-X) (m : ℕ) (r : Rows) (t : List Step)
    (h : go p f u v m r t = true) (hr : g ∣ X^m - poly (ZMod p) r) : False := by
  induction t generalizing m r with
  | nil =>
    simp only [go,Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1] at hr
    have hd := dvd_sub gp hr
    rw [sub_sub_sub_cancel_left] at hd
    have e := eqp_sound h.2
    rw [pl,tm,tm,df] at e
    have h1 : poly (ZMod p) [1] = 1 := by simp [poly]
    have hx : poly (ZMod p) [0,1] = X := by simp [poly]
    rw [h1,hx] at e
    apply gi.not_isUnit
    rw [isUnit_iff_dvd_one,←e]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right gf _)
  | cons step t ih =>
    obtain ⟨b,h',s⟩ := step
    simp only [go,Bool.and_eq_true] at h
    have e := eqp_sound h.1
    rw [pl,tm] at e
    apply ih _ _ h.2
    have hs := dvd_mul_of_dvd_right gf (poly (ZMod p) h')
    have ht := dvd_mul_of_dvd_left hr (X^m + poly (ZMod p) r)
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte,tm,Bool.toNat_false,add_zero] at e ⊢
      rw [Nat.mul_comm,pow_mul]
      rw [show (X^m)^2-poly (ZMod p) s =
        (X^m-poly (ZMod p) r)*(X^m+poly (ZMod p) r)+poly (ZMod p) h'*poly (ZMod p) f
        by linear_combination e]
      exact dvd_add ht hs
    · simp only [↓reduceIte,poly,Int.cast_zero,map_zero,zero_add,tm,Bool.toNat_true] at e ⊢
      rw [Nat.mul_comm,pow_add,pow_mul,pow_one]
      rw [show (X^m)^2*X-poly (ZMod p) s =
        (X^m-poly (ZMod p) r)*(X^m+poly (ZMod p) r)*X+poly (ZMod p) h'*poly (ZMod p) f
        by linear_combination e]
      exact dvd_add (dvd_mul_of_dvd_left ht X) hs

def test (n D p : ℕ) (f u v : Rows) (t : List Step) : Bool :=
  decide (2*f.length+2 ≤ n) && (List.range (n+1)).all (valOK n D f) &&
    (f[f.length-1]?.getD 0 % (p:ℤ) != 0) && go p f u v 0 [1] t

theorem cert (n D p : ℕ) (f u v : Rows) (t : List Step) (hn : 6 ≤ n) (he : Even n)
    (hp : p.Prime) (ok : test n D p f u v t = true) :
    ∀ g : ℚ[X], g ∣ P n → g.natDegree = 2 → False := by
  intro g h hd
  have : Fact p.Prime := ⟨hp⟩
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
  have hi := interpolate hn he ok.1.1.1 ok.1.1.2
  obtain ⟨q,hq,hf,hg⟩ := reduce hd (v:=f) (by rw [hi];exact dvd_mul_of_dvd_right h _) p ok.1.2
  exact binary hq hf hg _ _ _ ok.2 (by simp [poly])

end FH.Small

namespace FH.Small
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem row12 : ∀ g : ℚ[X], g ∣ P 12 → g.natDegree = 2 → False :=
  cert 12 1 17
    [10,-20,17,-8,2]
    [12,15,4,13] [0,10,9]
    [ (true,[],[0,1]),
      (false,[],[0,0,1]),
      (false,[9],[12,10,0,4]),
      (true,[1,15,15,8],[7,14,16,5]),
      (false,[4,11,4],[9,13,5,1]),
      (false,[11,7,9],[5,10,3,8]),
      (false,[4,16,15],[2,3,11,13]),
      (false,[9,5,8],[16,6,5,10]),
      (true,[16,10,12,16],[10,0,0,13]) ]
    (by decide) (by decide) (by decide) (by decide +kernel)
end FH.Small

namespace FH.Small
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem row14 : ∀ g : ℚ[X], g ∣ P 14 → g.natDegree = 2 → False :=
  cert 14 15 19
    [-691,1382,-1180,574,-175,30]
    [14,13,0,6,15] [1,17,15,4]
    [ (true,[],[0,1]),
      (false,[],[0,0,1]),
      (true,[7],[11,16,14,10,9]),
      (true,[8,8,3,17,16],[18,8,11,17,16]),
      (false,[6,13,5,6],[5,10,2,2,12]),
      (true,[4,12,2,3,1],[9,15,11,7,16]),
      (false,[11,4,7,6],[6,11,1,3,7]),
      (false,[17,10,18,1],[3,2,1,12,11]),
      (true,[9,15,4,9,11],[6,7,0,11,11]) ]
    (by decide) (by decide) (by decide) (by decide +kernel)
end FH.Small

namespace FH.Small
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem row16 : ∀ g : ℚ[X], g ∣ P 16 → g.natDegree = 2 → False :=
  cert 16 3 53
    [840,-1680,1436,-704,224,-48,6]
    [9,13,21,49,24,34] [1,46,44,49,36]
    [ (true,[],[0,1]),
      (false,[],[0,0,1]),
      (true,[],[0,0,0,0,0,1]),
      (false,[9,23,28,19,9],[19,40,23,42,24,19]),
      (true,[39,38,46,26,15,16],[47,41,25,9,44,40]),
      (true,[41,34,12,10,17,37],[10,23,21,18,21,5]),
      (true,[18,32,24,50,33,13],[38,15,50,15,33]),
      (true,[6,43,27,49],[48,49,2,44,15,37]),
      (true,[39,7,37,15,14,25],[47,40,29,21,34,50]),
      (false,[37,17,28,31,28],[14,18,12,6,28,10]),
      (false,[23,7,5,50,52],[9,33,49,11,34,14]),
      (true,[20,6,44,23,49,15],[1,21,8,25,12,3]) ]
    (by decide) (by decide) (by decide) (by decide +kernel)
end FH.Small

namespace FH.Small
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem row18 : ∀ g : ℚ[X], g ∣ P 18 → g.natDegree = 2 → False :=
  cert 18 5 23
    [-10851,21702,-18555,9114,-2930,660,-105,10]
    [4,11,17,19,5,18,10] [12,22,15,11,20,15]
    [ (true,[],[0,1]),
      (false,[],[0,0,1]),
      (false,[],[0,0,0,0,1]),
      (false,[16,7],[12,10,20,0,10,14,4]),
      (false,[8,5,6,9,5,20],[12,19,0,15,21,14,4]),
      (true,[2,12,0,17,4,5,20],[13,12,12,8,19,5,10]),
      (false,[3,8,8,13,0,10],[16,3,18,8,17,5,8]),
      (false,[5,1,11,22,20,11],[1,3,4,6,20,12,2]),
      (false,[18,10,19,10,9,5],[3,21,6,8,20,0,16]),
      (true,[11,17,8,6,10,2,21],[14,11,6,14,6,15,8]) ]
    (by decide) (by decide) (by decide) (by decide +kernel)
end FH.Small

namespace FH.Small
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem row20 : ∀ g : ℚ[X], g ∣ P 20 → g.natDegree = 2 → False :=
  cert 20 21 59
    [438670,-877340,750167,-368648,118818,-27096,4557,-560,42]
    [3,4,22,39,3,17,8,38] [14,37,44,4,22,24,7]
    [ (true,[],[0,1]),
      (true,[],[0,0,0,1]),
      (false,[],[0,0,0,0,0,0,1]),
      (true,[58,6,21,10,5,52],[5,19,55,16,10,44,39]),
      (true,[56,1,45,24,42,32],[15,49,39,31,14,34,32,4]),
      (false,[54,24,25,27,38,58,6],[14,2,56,27,12,3,27,43]),
      (false,[13,1,32,39,4,12,37],[13,4,4,33,44,10,21,30]),
      (true,[3,23,36,43,4,48,46,13],[44,25,31,19,39,30,58,27]),
      (true,[16,38,46,47,56,39,11,30],[38,18,42,34,20,46,22,21]),
      (false,[55,40,3,31,24,44,40],[48,7,53,25,50,52,47,14]),
      (false,[14,42,54,22,54,28,44],[51,12,52,9,48,46,22]),
      (true,[40,58,42,55,52,34],[36,56,13,20,35,36,24,14]) ]
    (by decide) (by decide) (by decide) (by decide +kernel)
end FH.Small

namespace FH.Small
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem row22 : ∀ g : ℚ[X], g ∣ P 22 → g.natDegree = 2 → False :=
  cert 22 15 29
    [-3666831,7333662,-6270730,3081934,-993965,227370,-38775,5060,-495,30]
    [18,12,4,14,20,25,22,23,10] [15,25,5,13,15,26,21,18]
    [ (true,[],[0,1]),
      (true,[],[0,0,0,1]),
      (false,[],[0,0,0,0,0,0,1]),
      (true,[13,12,19,2,1],[24,21,19,2,13,14,3,21,11]),
      (false,[17,8,8,28,20,18,8,5],[14,3,7,23,21,11,14,22,4]),
      (false,[15,14,4,8,9,5,5,16],[14,21,10,24,14,13,20,3,17]),
      (true,[19,25,12,12,24,9,4,13,28],[15,27,16,2,8,25,8,21,16]),
      (false,[5,8,3,2,13,3,24,24],[0,1,6,20,19,16,4,16,1]),
      (false,[28,2,17,6,3,28,5,1],[16,23,23,17,27,16,28,27,10]),
      (true,[11,12,23,13,17,7,6,15,13],[27,10,20,6,28,11,3,1,4]) ]
    (by decide) (by decide) (by decide) (by decide +kernel)
end FH.Small

namespace FH.Small
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem row24 : ∀ g : ℚ[X], g ∣ P 24 → g.natDegree = 2 → False :=
  cert 24 15 67
    [51270780,-102541560,87679674,-43094016,13900616,-3182232,544599,-72160,7524,-600,30]
    [31,44,24,33,22,37,37,37,64,28] [5,42,18,29,41,4,49,63,6]
    [ (true,[],[0,1]),
      (false,[],[0,0,1]),
      (false,[],[0,0,0,0,1]),
      (false,[],[0,0,0,0,0,0,0,0,1]),
      (true,[66,58,37,64,5,55,23,38],[35,44,8,41,16,61,10,30,65,49]),
      (true,[6,18,42,31,65,5,45,28,4,51],[58,10,49,16,40,59,16,46,45,62]),
      (false,[42,21,33,49,32,1,44,24,12],[18,15,20,42,62,6,11,18,1,49]),
      (false,[29,32,12,57,56,23,44,54,51],[46,43,40,57,16,7,9,27,65,6]),
      (false,[25,14,11,55,36,39,23,50,28],[35,57,9,12,4,19,37,50,12,7]),
      (true,[10,66,6,58,5,24,46,39,7,53],[52,17,58,27,44,43,36,16,45,20]),
      (false,[56,34,54,29,6,50,51,14,58],[7,9,1,49,17,58,18,46,13,42]),
      (false,[51,3,56,10,38,27,20,60,32],[6,40,61,63,39,43,66,51,7,41]),
      (true,[34,65,21,19,2,54,35,43,41,27],[16,7,12,44,39,58,24,39,45,51]) ]
    (by decide) (by decide) (by decide) (by decide +kernel)
end FH.Small

namespace FH.Small
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem row28 : ∀ g : ℚ[X], g ∣ P 28 → g.natDegree = 2 → False :=
  cert 28 1 37
    [1077690978,-2155381956,1842993525,-905828232,292202946,-66909456,11463390,-1526304,162448,-14092,1001,-56,2]
    [13,5,23,25,18,11,26,35,24,5,23,28] [35,9,32,29,14,30,12,10,29,20,11]
    [ (true,[],[0,1]),
      (false,[],[0,0,1]),
      (true,[],[0,0,0,0,0,1]),
      (false,[],[0,0,0,0,0,0,0,0,0,0,1]),
      (true,[16,32,7,30,9,14,4,3,14,19],[36,0,30,28,27,22,2,31,8,32,36,8]),
      (false,[8,6,18,3,27,28,23,22,21,0,32],[19,33,28,27,22,20,9,22,11,0,34,13]),
      (true,[30,6,34,16,32,16,22,11,8,30,33,29],[12,36,15,15,7,18,22,22,7,7,14,10]),
      (true,[23,21,7,8,31,13,23,9,7,22,23,13],[24,23,12,13,20,22,16,16,4,32,32,9]),
      (false,[20,33,30,23,2,0,0,19,5,16,22],[29,6,17,7,7,14,8,12,21,24,5,35]),
      (false,[22,8,26,13,18,16,22,2,11,9,2],[21,8,33,28,5,8,12,28,16,36,16,16]),
      (true,[10,30,19,0,16,21,5,20,16,19,29,17],[4,1,27,5,25,20,19,33,4,20,3,23]) ]
    (by decide) (by decide) (by decide) (by decide +kernel)
end FH.Small

namespace FH.Small
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem row36 : ∀ g : ℚ[X], g ∣ P 36 → g.natDegree = 2 → False :=
  cert 36 1 41
    [541314450257070,-1082628900514140,925719090764223,-454989661514472,146771490574522,-33608691359304,5758498256439,-766971424208,81745647918,-7133439768,519169562,-31992912,1689324,-76976,3009,-96,2]
    [15,26,2,21,27,16,7,12,26,24,23,39,4,16,23,2] [1,27,1,37,30,5,11,33,28,13,30,2,27,23,28]
    [ (true,[],[0,1]),
      (true,[],[0,0,0,1]),
      (false,[],[0,0,0,0,0,0,1]),
      (true,[],[0,0,0,0,0,0,0,0,0,0,0,0,0,1]),
      (false,[40,15,40,33,36,3,24,28,0,24,21],[26,9,6,14,34,19,24,35,25,1,19,30,35,25,27,15]),
      (false,[39,12,39,5,19,0,22,36,23,30,37,28,28,24,10],[31,11,2,22,17,24,22,18,0,29,40,26,28,25,2,20]),
      (true,[28,20,30,6,39,21,14,17,21,18,33,4,31,3,5,36],[10,11,13,23,4,38,1,13,29,24,16,19,1,11,33,10]),
      (false,[4,17,1,37,28,6,35,9,16,40,15,26,33,24,9],[37,27,11,12,4,36,34,7,12,26,19,37,38,36,33,22]),
      (false,[23,38,29,30,17,17,15,1,5,36,30,24,2,1,37],[33,33,9,30,35,20,4,37,23,30,15,13,5,25,6,17]),
      (false,[32,32,14,32,36,39,31,23,35,21,35,30,9,27,1],[11,17,6,13,13,8,2,12,28,30,2,39,36,27,17,30]),
      (true,[9,7,6,25,16,16,35,37,25,2,39,1,26,35,11,40],[12,38,33,38,21,24,32,35,39,7,23,30,28,38,3,13]) ]
    (by decide) (by decide) (by decide) (by decide +kernel)
end FH.Small

namespace FH.Small
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem row44 : ∀ g : ℚ[X], g ∣ P 44 → g.natDegree = 2 → False :=
  cert 44 105 61
    [167210740830987788296010,-334421481661975576592020,285952416282920641318593,-140545220145755835498312,45337363605418872144402,-10381645306637443157664,1778787011450646907556,-236916031817134345984,25251217469156206220,-2203570713674778084,160391257883813411,-9887956434838216,523013236514622,-23998410171792,964332930687,-34209230048,1078058366,-30247140,747593,-15400,210]
    [3,25,6,12,43,55,56,9,9,30,40,29,56,19,5,5,55,28,35,22] [46,45,57,17,24,47,44,25,55,2,12,23,8,53,51,22,41,8,49]
    [ (true,[],[0,1]),
      (true,[],[0,0,0,1]),
      (true,[],[0,0,0,0,0,0,0,1]),
      (false,[],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]),
      (true,[16,21,40,1,58,55,59,6,11,52],[13,33,35,35,39,60,36,35,33,7,37,0,17,43,15,14,56,27,28,22]),
      (false,[33,3,29,13,7,23,24,39,57,12,41,4,10,17,50,18,50,31,36],[9,10,34,30,34,23,15,52,36,5,0,34,51,41,12,40,35,12,56,27]),
      (false,[38,24,3,58,7,60,34,25,58,32,39,33,4,35,14,46,44,18,27],[28,31,39,26,38,53,44,44,56,46,14,37,45,12,3,16,60,18,49,3]),
      (false,[60,48,22,4,17,56,4,57,17,23,15,49,19,41,47,42,44,15,41],[55,0,14,4,1,34,31,38,29,45,49,14,5,22,40,33,48,4,18,21]),
      (true,[21,30,14,48,17,5,48,14,39,44,9,11,5,28,55,57,57,7,60,57],[59,11,35,51,52,53,6,52,31,42,6,37,39,39,35,48,57,10,48,45]),
      (false,[49,17,15,8,42,38,51,49,5,35,38,58,52,27,3,47,29,48,14],[40,16,1,47,9,37,24,55,37,8,14,8,22,28,34,41,3,26,8,3]),
      (false,[15,60,16,51,31,15,53,44,13,39,34,4,37,20,20,4,5,33,41],[30,31,8,49,34,28,9,19,59,54,36,33,18,60,28,13,60,46,12,6]),
      (true,[22,43,14,32,11,18,54,9,34,30,22,2,38,39,0,27,23,50,15,42],[56,49,19,25,46,36,34,28,46,56,18,15,27,20,59,6,48,1,15,48]) ]
    (by decide) (by decide) (by decide) (by decide +kernel)
end FH.Small

namespace FH.Small
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem row52 : ∀ g : ℚ[X], g ∣ P 52 → g.natDegree = 2 → False :=
  cert 52 33 61
    [656445854149671613529745198150,-1312891708299343227059490396300,1122608973684198258442811885155,-551760769838763352592776351720,177988113866179358466798298330,-40756879546235658644273813400,6983267671410311599649416965,-930099030104067639529462320,99132731572811563478701850,-8650909787228443300046000,629673846247473981875636,-38818810109413462603552,2053294859986740191800,-94217888624630435104,3786415527693876814,-134384855277931456,4243086408021472,-119961534027940,3054401463421,-70384994680,1473175990,-27999400,476905,-6864,66]
    [33,0,41,8,0,9,29,50,40,58,4,13,23,49,32,18,34,17,32,15,29,41,32,11] [24,45,1,0,43,51,8,11,15,48,11,23,47,18,50,39,48,10,22,12,30,42,9]
    [ (true,[],[0,1]),
      (true,[],[0,0,0,1]),
      (true,[],[0,0,0,0,0,0,0,1]),
      (false,[],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]),
      (true,[6,8,26,45,33,49],[50,48,55,19,47,40,52,34,45,24,3,26,8,25,3,12,37,47,54,37,59,54,14,53]),
      (false,[7,6,57,18,41,27,38,38,30,8,12,9,43,6,29,45,6,50,15,56,27,42,25],[37,16,16,29,57,51,60,24,23,36,4,23,35,6,40,51,14,12,26,10,21,34,42,2]),
      (false,[57,43,27,49,7,51,1,31,43,34,21,37,20,49,18,11,20,49,59,9,4,7,13],[14,23,59,40,18,16,1,14,35,15,27,11,31,23,19,53,22,8,43,57,58,23,38,17]),
      (false,[34,60,21,36,25,43,34,23,9,41,20,18,39,42,38,3,59,32,44,44,15,11,9],[32,8,50,14,18,39,46,0,17,2,18,14,60,8,39,24,19,36,4,2,6,10,50,51]),
      (true,[15,5,40,25,27,34,16,39,38,17,38,34,20,43,28,60,8,28,2,51,4,20,50,20],[3,43,10,30,20,60,16,54,3,56,57,21,51,46,24,52,47,59,13,56,33,27,57,49]),
      (false,[7,48,21,33,49,21,28,7,14,27,39,12,52,43,20,33,54,12,11,36,30,1,41],[47,33,14,48,31,24,17,15,5,11,18,48,45,8,17,53,48,31,37,14,32,19,55,35]),
      (false,[41,3,17,20,56,24,37,35,51,16,20,1,5,56,47,22,44,58,33,29,46,20,1],[9,24,2,20,34,51,20,37,48,0,15,48,46,14,31,46,48,3,57,57,11,44,15,59]),
      (true,[36,49,50,0,33,13,57,6,30,29,52,15,34,0,31,26,42,58,17,29,57,52,59,13],[56,52,45,38,54,32,17,31,33,43,26,26,3,20,31,49,28,21,36,38,2,13,20,7]) ]
    (by decide) (by decide) (by decide) (by decide +kernel)
end FH.Small

/- Raabe duplication and recurrence adapted from the merged H2 and H3 proofs
   of MO 490214 at ef0ed722, H3 lines 104–226. -/
section
noncomputable section
open Polynomial Finset
namespace FH
private def halfDiff (n : ℕ) : ℚ[X] :=
  C ((2 : ℚ)^n) *
    ((Polynomial.bernoulli n).comp (C (1/2) * X) +
      (Polynomial.bernoulli n).comp (C (1/2) * (1+X))) -
    C 2 * Polynomial.bernoulli n
private lemma halfDiff_eval_shift (n : ℕ) (x : ℚ) :
    (halfDiff n).eval (1+x) = (halfDiff n).eval x := by
  cases n with
  | zero => simp [halfDiff]
  | succ n =>
    simp only [halfDiff, eval_sub, eval_mul, eval_C, eval_add, eval_comp, eval_X, eval_one]
    rw [show (1/2:ℚ)*(1+(1+x)) = 1+(1/2)*x by ring,
      bernoulli_eval_one_add (n+1) ((1/2)*x), bernoulli_eval_one_add (n+1) x,
      Nat.add_sub_cancel]
    have hpow : (2:ℚ)^(n+1) * ((1/2:ℚ)*x)^n = 2*x^n := by
      rw [pow_succ, mul_pow, show (1/2:ℚ) = (2:ℚ)⁻¹ by norm_num, inv_pow]
      field_simp
    linear_combination ((n+1:ℕ):ℚ) * hpow
private lemma halfDiff_constant (n : ℕ) : halfDiff n = C ((halfDiff n).eval 0) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  intro x hx
  obtain ⟨k, rfl⟩ := hx
  simp only [Set.mem_ofPred_eq, eval_C]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_comm (k:ℚ) 1, halfDiff_eval_shift, ih]
private lemma halfDiff_derivative (n : ℕ) :
    (halfDiff (n+1)).derivative = (n+1:ℚ[X]) * halfDiff n := by
  simp only [halfDiff, derivative_sub, derivative_C_mul, derivative_add, derivative_comp,
    derivative_bernoulli_add_one, derivative_X, derivative_one, zero_add,
    mul_comp, one_comp, natCast_comp, add_comp, mul_one, pow_succ]
  have hc : C ((2:ℚ)^n * 2) * C (1/2) = C ((2:ℚ)^n) := by
    rw [← map_mul]
    congr 1
    ring
  linear_combination ((n+1:ℚ[X]) *
    ((Polynomial.bernoulli n).comp (C (1/2) * X) +
      (Polynomial.bernoulli n).comp (C (1/2) * (1+X)))) * hc
theorem bernoulli_duplication (n : ℕ) :
    C (2 : ℚ) * Polynomial.bernoulli n =
    C ((2 : ℚ)^n) *
      ((Polynomial.bernoulli n).comp (C (1/2) * X) +
        (Polynomial.bernoulli n).comp (C (1/2) * (1+X))) := by
  have h := halfDiff_derivative n
  rw [halfDiff_constant (n+1), derivative_C] at h
  have hn : (n+1 : ℚ[X]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rcases mul_eq_zero.mp h.symm with hn' | hz
  · exact False.elim (hn hn')
  · exact (sub_eq_zero.mp hz).symm
end FH
end
end

/- Expansion. -/
section
noncomputable section
open Polynomial Finset
namespace FH
theorem bernoulli_scaled_half (n : ℕ) (p : ℚ[X]) :
    C ((2 : ℚ)^n) * (Polynomial.bernoulli n).comp (C (1/2) * p) =
      ∑ k ∈ range (n+1),
        C ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * p^(n-k) := by
  rw [Polynomial.bernoulli, Polynomial.sum_comp, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow]
  simp only [← mul_assoc, ← map_mul]
  suffices h : (2:ℚ)^n * _root_.bernoulli k * (n.choose k : ℚ) * (1/2)^(n-k) =
      (2:ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ) by rw [h]
  have kn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hpow : (2:ℚ)^n * (1/2)^(n-k) = 2^k := by
    nth_rw 1 [← Nat.sub_add_cancel kn]
    rw [pow_add, show (1/2:ℚ) = (2:ℚ)⁻¹ by norm_num, inv_pow]
    field_simp
  linear_combination (_root_.bernoulli k * (n.choose k : ℚ)) * hpow
theorem bernoulli_duplication_sum (n : ℕ) :
    C (2 : ℚ) * Polynomial.bernoulli n =
      (∑ k ∈ range (n+1),
        C ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * X^(n-k)) +
      ∑ k ∈ range (n+1),
        C ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * (1+X)^(n-k) := by
  rw [bernoulli_duplication, mul_add, bernoulli_scaled_half, bernoulli_scaled_half]
theorem bernoulli_duplication_aeval (n : ℕ) {A : Type*} [CommRing A] [Algebra ℚ A] (y : A) :
    algebraMap ℚ A 2 * aeval y (Polynomial.bernoulli n) =
      (∑ k ∈ range (n+1),
        algebraMap ℚ A ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * y^(n-k)) +
      ∑ k ∈ range (n+1),
        algebraMap ℚ A ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * (1+y)^(n-k) := by
  simpa only [map_mul, map_add, map_pow, map_sum, aeval_C, aeval_X, map_one]
    using congrArg (fun p : ℚ[X] => aeval y p) (bernoulli_duplication_sum n)
end FH
end
end

/- Recurrence. -/
section
noncomputable section
open Polynomial Finset
namespace FH
theorem scaledBernoulli_recurrence (n : ℕ) :
    (1-(2:ℚ)^n) * (2*_root_.bernoulli n) =
      ∑ k ∈ range n, (2:ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ) := by
  have h := congrArg (Polynomial.eval 0) (bernoulli_duplication_sum n)
  simp only [eval_mul, eval_C, bernoulli_eval_zero, eval_add, eval_finsetSum, eval_pow, eval_X,
    eval_one, add_zero, one_pow, mul_one] at h
  rw [sum_range_succ _ n, sum_range_succ _ n] at h
  have hz : (∑ k ∈ range n,
      (2:ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ) * 0^(n-k)) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [zero_pow (Nat.sub_ne_zero_of_lt (mem_range.mp hk)), mul_zero]
  rw [hz] at h
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, zero_add] at h
  linear_combination h
end FH
end
end

namespace FH
open Polynomial

def listed (j : ℕ) : Prop :=
  j=12 ∨ j=14 ∨ j=16 ∨ j=18 ∨ j=20 ∨ j=22 ∨ j=24 ∨ j=28 ∨ j=36 ∨ j=44 ∨ j=52

lemma list_exclude {j : ℕ} (h : listed j) (g : ℚ[X]) (hd : g ∣ P j) (he : g.natDegree=2) : False := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Small.row12 _ hd he
  · exact Small.row14 _ hd he
  · exact Small.row16 _ hd he
  · exact Small.row18 _ hd he
  · exact Small.row20 _ hd he
  · exact Small.row22 _ hd he
  · exact Small.row24 _ hd he
  · exact Small.row28 _ hd he
  · exact Small.row36 _ hd he
  · exact Small.row44 _ hd he
  · exact Small.row52 _ hd he

lemma gap_val {j s : ℕ} (hj : 12 ≤ j) (hs : 2^s < 63*j) : s ≤ j-3 := by
  have hw : 63*j < 2^(j-2) := by
    clear hs
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [show j+1-2=j-2+1 by omega,pow_succ]
      omega
  have := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp (hs.trans hw)
  omega

lemma gap_small {j s : ℕ} (hs : 2^s < 63*j) (h : j/4-2 ≤ s) : j < 64 := by
  by_contra! hj
  have hw (r : ℕ) (hr : 16 ≤ r) : 63*(4*r+3) < 2^(r-2) := by
    induction r, hr using Nat.le_induction with
    | base => decide
    | succ r hr ih =>
      rw [show r+1-2=r-2+1 by omega,pow_succ]
      omega
  have ht := hw (j/4) (by omega)
  have hm : 2^(j/4-2) ≤ 2^s := Nat.pow_le_pow_right (by decide) h
  omega

end FH

/-! ## Valuation estimates over the algebraic closure of the 2-adics -/

noncomputable section
namespace FH
open Finset

/- The inequalities include zero. Exact weights always imply nonvanishing. -/
def wt (a : ℝ) : ℝ := (2:ℝ)^(-a)
def V (x : L) (a : ℝ) : Prop := ‖x‖ ≤ wt a
def S (x : L) (a : ℝ) : Prop := ‖x‖ < wt a
def E (x : L) (a : ℝ) : Prop := ‖x‖ = wt a

variable {a b c : ℝ} {x y z : L}
lemma wp (a : ℝ) : 0 < wt a := Real.rpow_pos_of_pos (by norm_num) _
lemma wa (a b : ℝ) : wt (a+b) = wt a * wt b := by
  simp only [wt,neg_add,Real.rpow_add (by norm_num : (0:ℝ)<2)]
lemma ws (a b : ℝ) : wt (a-b) = wt a / wt b := by
  unfold wt;rw [show -(a-b) = -a - -b by ring,Real.rpow_sub (by norm_num : (0:ℝ)<2)]
lemma wn (a : ℝ) (n : ℕ) : wt (n*a) = wt a ^ n := by
  unfold wt; rw [show -((n:ℝ)*a) = -a*n by ring,Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
lemma wl : wt a ≤ wt b ↔ b ≤ a := by
  rw [wt,wt,Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2),neg_le_neg_iff]
lemma wlt : wt a < wt b ↔ b < a := by
  rw [wt,wt,Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ)<2),neg_lt_neg_iff]
@[simp] lemma w0 : wt 0 = 1 := by simp [wt]
@[simp] lemma w1 : wt 1 = 1/2 := by norm_num [wt]

lemma S.v (h : S x a) : V x a := le_of_lt h
lemma E.v (h : E x a) : V x a := le_of_eq h
lemma E.ne (h : E x a) : x ≠ 0 := norm_pos_iff.mp ((wp _).trans_eq (Eq.symm h))
lemma E.le (h : E x a) (hv : V x b) : b ≤ a := wl.mp ((Eq.symm h).trans_le hv)
lemma E.lt (h : E x a) (hv : S x b) : b < a := wlt.mp ((Eq.symm h).trans_lt hv)
lemma E.eq (h : E x a) (h' : E x b) : a = b := le_antisymm (h'.le h.v) (h.le h'.v)
lemma V.mono (h : V x a) (hab : b ≤ a) : V x b := le_trans h (wl.mpr hab)
lemma V.gt (h : V x a) (hab : b < a) : S x b := lt_of_le_of_lt h (wlt.mpr hab)
lemma S.mono (h : S x a) (hab : b ≤ a) : S x b := lt_of_lt_of_le h (wl.mpr hab)
lemma V.exact (h : V x a) (hs : ¬S x a) : E x a := (le_antisymm h (not_lt.mp hs))
lemma V.cases (h : V x a) : E x a ∨ S x a := (le_iff_eq_or_lt).mp h
lemma S.zero (a : ℝ) : S 0 a := by simpa [S] using wp a
lemma V.zero (a : ℝ) : V 0 a := (S.zero _).v
lemma e1 : E 1 0 := by simp [E]
lemma v1 : V 1 0 := e1.v
lemma e2 : E 2 1 := by
  have h := congrArg (fun t : NNReal => (t:ℝ)) (PadicAlgCl.valuation_p 2)
  simpa [E,PadicAlgCl.valuation_coe] using h
lemma E.mul (h : E x a) (k : E y b) : E (x*y) (a+b) := by
  rw [E,norm_mul,wa,show ‖x‖=_ from h,show ‖y‖=_ from k]
lemma E.div (h : E x a) (k : E y b) : E (x/y) (a-b) := by
  rw [E,norm_div,ws,show ‖x‖=_ from h,show ‖y‖=_ from k]
lemma E.inv (h : E x a) : E x⁻¹ (-a) := by simpa using e1.div h
lemma E.pow (h : E x a) (n : ℕ) : E (x^n) (n*a) := by
  rw [E,norm_pow,wn,show ‖x‖=_ from h]
lemma V.mul (h : V x a) (k : V y b) : V (x*y) (a+b) := by
  rw [V,norm_mul,wa];exact mul_le_mul h k (norm_nonneg _) (wp _).le
lemma V.pow (h : V x a) (n : ℕ) : V (x^n) (n*a) := by
  rw [V,norm_pow,wn];exact pow_le_pow_left₀ (norm_nonneg _) h _
lemma V.div (h : V x a) (k : E y b) : V (x/y) (a-b) := by
  rw [V,norm_div,ws,show ‖y‖=_ from k];exact div_le_div_of_nonneg_right h (wp _).le
lemma S.div (h : S x a) (k : E y b) : S (x/y) (a-b) := by
  rw [S,norm_div,ws,show ‖y‖=_ from k];exact div_lt_div_of_pos_right h (wp _)
lemma S.mul (h : S x a) (k : V y b) : S (x*y) (a+b) := by
  rw [S,norm_mul,wa]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left k (norm_nonneg _)) (mul_lt_mul_of_pos_right h (wp _))
lemma V.smul (h : V x a) (k : S y b) : S (x*y) (a+b) := by rw [mul_comm,add_comm];exact k.mul h
lemma E.neg (h : E x a) : E (-x) a := by rwa [E,norm_neg]
lemma V.neg (h : V x a) : V (-x) a := by rwa [V,norm_neg]
lemma S.neg (h : S x a) : S (-x) a := by rwa [S,norm_neg]
lemma V.add (h : V x a) (k : V y a) : V (x+y) a :=
  le_trans (PadicAlgCl.isNonarchimedean 2 x y) (max_le h k)
lemma V.sub (h : V x a) (k : V y a) : V (x-y) a := by rw [sub_eq_add_neg];exact h.add k.neg
lemma S.add (h : S x a) (k : S y a) : S (x+y) a :=
  lt_of_le_of_lt (PadicAlgCl.isNonarchimedean 2 x y) (max_lt h k)
lemma S.sub (h : S x a) (k : S y a) : S (x-y) a := by rw [sub_eq_add_neg];exact h.add k.neg
lemma E.congr (h : E x a) (k : S (y-x) a) : E y a := by
  have hh : y = y-x+x := by ring
  refine (show V y a by rw [hh];exact k.v.add h.v).exact ?_
  intro ht
  have he : S x a := by simpa using ht.sub k
  exact lt_irrefl _ (h.lt he)
lemma E.add (h : E x a) (k : S y a) : E (x+y) a := h.congr (by simpa)
lemma E.sub (h : E x a) (k : S y a) : E (x-y) a := by rw [sub_eq_add_neg];exact h.add k.neg

lemma V.sum {ι : Type*} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, V (f i) a) : V (∑ i ∈ s, f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact V.zero _
  | @insert i s hi ih => rw [sum_insert hi]; exact (h _ (mem_insert_self ..)).add (ih (fun j hj => h _ (mem_insert_of_mem hj)))
lemma S.sum {ι : Type*} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, S (f i) a) : S (∑ i ∈ s, f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact S.zero _
  | @insert i s hi ih => rw [sum_insert hi]; exact (h _ (mem_insert_self ..)).add (ih (fun j hj => h _ (mem_insert_of_mem hj)))
lemma E.sum {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → L} {i : ι}
    (hi : i ∈ s) (h : E (f i) a) (hs : ∀ j ∈ s, j ≠ i → S (f j) a) :
    E (∑ j ∈ s, f j) a := by
  rw [←sum_erase_add _ _ hi,add_comm]
  exact h.add (S.sum _ (fun j hj => hs j (mem_erase.mp hj).2 (mem_erase.mp hj).1))
end FH
end

noncomputable section
namespace FH

abbrev v (n : ℕ) := padicValNat 2 n
variable {a b i j n : ℕ}

lemma pow_le (hn : n ≠ 0) : 2^v n ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd

lemma split2 (hn : n ≠ 0) : ∃ d, n=2^v n*d ∧ Odd d := by
  obtain ⟨d, hd⟩ := (pow_padicValNat_dvd : 2^v n ∣ n)
  refine ⟨d,hd,?_⟩
  by_contra h
  have he : 2 ∣ d := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h)
  exact pow_succ_padicValNat_not_dvd (p:=2) hn
    (by rw [pow_succ];exact (Nat.mul_dvd_mul_left (2^v n) he).trans (dvd_of_eq hd.symm))

lemma v_pos (hn : n ≠ 0) (he : Even n) : 1 ≤ v n :=
  one_le_padicValNat_of_dvd hn (even_iff_two_dvd.mp he)

lemma v_lt (hn : n ≠ 0) : v n < n := Nat.lt_two_pow_self.trans_le (pow_le hn)

lemma v_half (hn : n ≠ 0) : 2*v n ≤ n := by
  have h (r : ℕ) : 2*r ≤ 2^r := by
    induction r with
    | zero => decide
    | succ r ih =>
      rw [pow_succ]
      by_cases hr : r=0
      · subst r;decide
      omega
  exact (h _).trans (pow_le hn)

lemma vnat (n : ℕ) : V (n:L) 0 := by
  induction n with
  | zero => rw [Nat.cast_zero];exact V.zero _
  | succ n ih => rw [Nat.cast_succ];exact ih.add v1
lemma vInt (n : ℤ) : V (n:L) 0 := by
  cases n with
  | ofNat n => simpa using vnat n
  | negSucc n => simpa using (vnat (n+1)).neg
lemma eodd {n : ℕ} (h : Odd n) : E (n:L) 0 := by
  obtain ⟨m, rfl⟩ := h
  push_cast
  rw [add_comm]
  exact e1.add ((e2.v.mul (vnat m)).gt (by norm_num))
lemma enat (hn : n ≠ 0) : E (n:L) (v n:ℝ) := by
  obtain ⟨d,h,hd⟩ := split2 hn
  have e : (n:L) = 2^v n * d := by exact_mod_cast h
  rw [e]
  simpa using (e2.pow (v n)).mul (eodd hd)
lemma evDvd (h : 2^a ∣ n) : V (n:L) a := by
  obtain ⟨d,rfl⟩ := h
  push_cast
  simpa using (e2.v.pow a).mul (vnat d)
lemma evenV (h : Even n) : V (n:L) 1 := by
  simpa using evDvd (n:=n) (a:=1) (by simpa only [pow_one] using even_iff_two_dvd.mp h)
lemma chooseBound (hi : i ≠ 0) (hn : n ≠ 0) :
    V (n.choose i:L) ((v n:ℝ)-v i) := by
  have h := Nat.add_one_mul_choose_eq (n-1) (i-1)
  rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)] at h
  have h' : (n.choose i:L) = n * ((n-1).choose (i-1):L) / i := by
    apply (eq_div_iff (enat hi).ne).mpr
    exact_mod_cast (by simpa [mul_comm] using h.symm : n.choose i*i=n*(n-1).choose (i-1))
  rw [h']
  simpa using ((enat hn).v.mul (vnat ((n-1).choose (i-1)))).div (enat hi)
end FH
end

noncomputable section
namespace FH
open Finset
variable {a b : ℝ} {x y z : L}
lemma wt_exists (h : x ≠ 0) : ∃ a, E x a := by
  refine ⟨-(Real.log ‖x‖/Real.log 2),?_⟩
  rw [E,wt,neg_neg,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',Real.exp_log (norm_pos_iff.mpr h)]
lemma wt_pos (h : x ≠ 0) (hs : S x 0) : ∃ a, 0 < a ∧ E x a := by
  obtain ⟨a,ha⟩ := wt_exists h
  exact ⟨a,ha.lt hs,ha⟩
lemma E.cast (h : E x a) (e : a = b) : E x b := e ▸ h
lemma V.congr (h : V x a) (k : V (y-x) a) : V y a := by simpa using k.add h
lemma S.congr (h : S x a) (k : S (y-x) a) : S y a := by simpa using k.add h
lemma E.revsub (h : E x a) (k : S y a) : E (y-x) a := by simpa using (h.sub k).neg
lemma V.rev (h : V (x-y) a) : V (y-x) a := by simpa using h.neg
lemma S.rev (h : S (x-y) a) : S (y-x) a := by simpa using h.neg
lemma V.trans (h : V (x-y) a) (k : V (y-z) a) : V (x-z) a := by
  simpa only [sub_add_sub_cancel] using h.add k
lemma S.trans (h : S (x-y) a) (k : S (y-z) a) : S (x-z) a := by
  simpa only [sub_add_sub_cancel] using h.add k
lemma V.mul0 (h : V x a) (k : V y 0) : V (x*y) a := by simpa using h.mul k
lemma V.lmul (h : V x a) (k : V y 0) : V (y*x) a := by simpa using k.mul h
lemma S.mul0 (h : S x a) (k : V y 0) : S (x*y) a := by simpa using h.mul k
lemma S.lmul (h : S x a) (k : V y 0) : S (y*x) a := by simpa using k.smul h
lemma E.mul0 (h : E x a) (k : E y 0) : E (x*y) a := by simpa using h.mul k
lemma E.lmul (h : E x a) (k : E y 0) : E (y*x) a := by simpa using k.mul h
lemma V.div0 (h : V x a) (k : E y 0) : V (x/y) a := by simpa using h.div k
lemma E.div0 (h : E x a) (k : E y 0) : E (x/y) a := by simpa using h.div k
lemma V.p0 (h : V x 0) (i : ℕ) : V (x^i) 0 := by simpa using h.pow i
lemma E.p0 (h : E x 0) (i : ℕ) : E (x^i) 0 := by simpa using h.pow i
lemma E.i0 (h : E x 0) : E x⁻¹ 0 := by simpa using h.inv
lemma V.change_pow (h : V (x-y) a) (hx : V x 0) (hy : V y 0) (i : ℕ) :
    V (x^i-y^i) a := by
  induction i with
  | zero => rw [pow_zero,pow_zero,sub_self];exact .zero _
  | succ i ih =>
    rw [pow_succ,pow_succ,show x^i*x-y^i*y = (x^i-y^i)*x + y^i*(x-y) by ring]
    exact (ih.mul0 hx).add (h.lmul (hy.p0 _))

lemma E.minimum {x y : L} {s a b : ℝ} (hx : E x a) (hy : E y b)
    (hd : E (x-y) s) : (a = b ∧ a ≤ s) ∨ (a = s ∧ a ≤ b) ∨ (b = s ∧ b ≤ a) := by
  rcases lt_trichotomy a b with h|h|h
  · exact .inr (.inl ⟨(hx.sub (hy.v.gt h)).eq hd,h.le⟩)
  · subst b;exact .inl ⟨rfl,hd.le (hx.v.sub hy.v)⟩
  · exact .inr (.inr ⟨(hy.revsub (hx.v.gt h)).eq hd,h.le⟩)

lemma choose_small {n i : ℕ} (hn : n ≠ 0) (hi : 0 < i) (hb : i < 2^v n) :
    Even (n.choose i) := by
  have ht : v i < v n := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    ((pow_le hi.ne').trans_lt hb)
  by_contra h
  have e := eodd (Nat.not_even_iff_odd.mp h)
  have hh := e.le (chooseBound hi.ne' hn)
  have : (v i:ℝ) < v n := by exact_mod_cast ht
  linarith

lemma chooseExact {n i : ℕ} (hn : n ≠ 0) (hi : 0 < i) (hb : i ≤ 2^v n) :
    E (n.choose i:L) ((v n:ℝ)-v i) := by
  have ho (k : ℕ) (hk : k < 2^v n) : Odd ((n-1).choose k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := choose_small hn (Nat.succ_pos k) hk
      have hl : n.choose (k+1)=(n-1).choose k+(n-1).choose (k+1) := by
        convert! Nat.choose_succ_succ (n-1) k using 2
        omega
      rw [hl,Nat.even_iff] at he
      have ht := Nat.odd_iff.mp (ih (by omega))
      exact Nat.odd_iff.mpr (by omega)
  have h := Nat.add_one_mul_choose_eq (n-1) (i-1)
  rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)] at h
  have h' : (n.choose i:L) = n * ((n-1).choose (i-1):L) / i := by
    apply (eq_div_iff (enat hi.ne').ne).mpr
    exact_mod_cast h.symm
  rw [h']
  exact ((enat hn).mul0 (eodd (ho _ (by omega)))).div (enat hi.ne')

end FH
end

/-! ## Raabe summands and normalized coefficients -/

noncomputable section
namespace FH
open Polynomial Finset
open scoped Nat

def sb (i : ℕ) : L := 2*(_root_.bernoulli i:L)
def wb (i : ℕ) : L := 2^i*(_root_.bernoulli i:L)
def Tc (n i : ℕ) : L := wb i * n.choose i
def T (n : ℕ) (x : L) := ∑ i ∈ range (n+1), Tc n i * x^(n-i)
def LL (n : ℕ) (z : L) := ∑ i ∈ range (n+1), Tc n i * z^i

lemma wb_succ (i : ℕ) : wb (i+1) = 2^i*sb i.succ := by
  rw [wb,sb,pow_succ,mul_assoc]
@[simp] lemma wb_zero : wb 0 = 1 := by simp [wb,_root_.bernoulli_zero]
@[simp] lemma wb_one : wb 1 = -1 := by norm_num [wb,_root_.bernoulli_one]
@[simp] lemma sb_zero : sb 0 = 2 := by simp [sb,_root_.bernoulli_zero]
@[simp] lemma sb_one : sb 1 = -1 := by norm_num [sb,_root_.bernoulli_one]
@[simp] lemma tc_zero (n : ℕ) : Tc n 0 = 1 := by simp [Tc]
@[simp] lemma tc_one (n : ℕ) : Tc n 1 = -(n:L) := by simp [Tc]

lemma raabe (n : ℕ) (x : L) : 2 * aeval x (Polynomial.bernoulli n) = T n x + T n (x+1) := by
  simpa only [map_ofNat,eq_ratCast,map_mul,map_pow,map_natCast,T,Tc,wb,add_comm x]
    using bernoulli_duplication_aeval n x
lemma raabe_zero (n : ℕ) : T n 0 + T n 1 = sb n := by
  have h := raabe n 0
  rw [zero_add,aeval_def,←map_zero (algebraMap ℚ L),eval₂_hom,bernoulli_eval_zero,
    eq_ratCast (algebraMap ℚ L)] at h
  rw [map_zero] at h
  exact h.symm
lemma f_root (n : ℕ) (x : L) : aeval x (F n) = 0 ↔ T n x + T n (x+1) = sb n := by
  rw [F,map_mul,map_sub,aeval_C,aeval_C,map_ofNat,mul_sub,raabe,eq_ratCast (algebraMap ℚ L),
    sub_eq_zero,sb]
lemma T_zero (n : ℕ) : T n 0 = wb n := by
  rw [T,sum_range_succ]
  have h : (∑ i ∈ range n, Tc n i * (0:L)^(n-i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [zero_pow (Nat.sub_ne_zero_of_lt (mem_range.mp hi)),mul_zero]
  rw [h];simp [Tc]
lemma T_unit (n : ℕ) {x : L} (h : x ≠ 0) : T n x = x^n * LL n x⁻¹ := by
  rw [LL,T,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : x^n = x^(n-i)*x^i := by rw [←pow_add,Nat.sub_add_cancel (mem_range_succ_iff.mp hi)]
  rw [he,inv_pow]
  field_simp
lemma T_one (n : ℕ) : T n 1 = LL n 1 := by simp [T_unit _ one_ne_zero]
lemma sb_rec (n : ℕ) :
    (1-(2:L)^n)*sb n = ∑ i ∈ range n, Tc n i := by
  have h := congrArg (algebraMap ℚ L) (scaledBernoulli_recurrence n)
  simpa only [sb,Tc,wb,map_mul,map_sum,map_pow,map_sub,map_one,map_ofNat,map_natCast,eq_ratCast] using h

lemma Vsum2 {n : ℕ} (hn : 2 ≤ n) {f : ℕ → L} {a : ℝ} (h : ∀ i, 2 ≤ i → i < n → V (f i) a) :
    V ((∑ i ∈ range n, f i) - (f 0+f 1)) a := by
  rw [←sum_range_add_sum_Ico f hn,add_comm,add_sub_assoc]
  simpa [sum_range_succ] using (V.sum (a:=a) (f:=f) (Ico 2 n)
    (fun i hi => h i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2))

lemma sb_all (n : ℕ) : V (sb n) 0 ∧ (2 ≤ n → Even n → V (sb n-1) 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · have h := Vsum2 (f:=Tc n) (a:=1) hn (by
        intro i hi hin
        cases i with
        | zero => omega
        | succ i =>
          rw [Tc,wb_succ]
          exact (((e2.v.pow i).mul0 (ih _ hin).1).mul0 (vnat _)).mono
            (by simpa using (show (1:ℝ) ≤ i by exact_mod_cast (by omega : 1 ≤ i))))
      rw [←sb_rec,tc_zero,tc_one] at h
      have hw : V ((2:L)^n) 1 := (e2.v.pow n).mono
        (by simpa using (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)))
      have hx := e1.sub (hw.gt (by norm_num))
      have hb : V (sb n) 0 := by
        have hh := (h.mono (by norm_num : (0:ℝ)≤1)).add (v1.add (vnat n).neg)
        rw [sub_add_cancel] at hh
        simpa only [zero_sub,neg_zero,mul_div_cancel_left₀ _ hx.ne] using hh.div hx
      refine ⟨hb,fun _ he => ?_⟩
      have hh := (h.add (hw.mul0 hb)).sub (evenV he)
      convert! hh using 1
      ring
    · rcases show n=0 ∨ n=1 by omega with rfl|rfl
      · rw [sb_zero];exact ⟨e2.v.mono (by norm_num),by omega⟩
      · rw [sb_one];exact ⟨v1.neg,by omega⟩

lemma vsb (n : ℕ) : V (sb n) 0 := (sb_all n).1
lemma esb {n : ℕ} (hn : 2 ≤ n) (he : Even n) : E (sb n) 0 :=
  e1.congr (((sb_all n).2 hn he).gt (by norm_num))
lemma vwb {i : ℕ} (hi : i ≠ 0) : V (wb i) ((i:ℝ)-1) := by
  cases i with
  | zero => contradiction
  | succ i => rw [wb_succ];simpa using (e2.v.pow i).mul0 (vsb _)
lemma ewb {n : ℕ} (hn : 2 ≤ n) (he : Even n) : E (wb n) ((n:ℝ)-1) := by
  cases n with
  | zero => omega
  | succ i => rw [wb_succ];simpa using (e2.pow i).mul0 (esb hn he)
lemma vtc (n i : ℕ) : V (Tc n i) 0 := by
  cases i with
  | zero => rw [tc_zero];exact v1
  | succ i =>
    rw [Tc,wb_succ]
    exact ((e2.v.mono (by norm_num : (0:ℝ) ≤ 1)).p0 i).mul0 (vsb _) |>.mul0 (vnat _)
lemma vtc' {n i : ℕ} (hn : n ≠ 0) (hi : i ≠ 0) :
    V (Tc n i) ((i:ℝ)-1+(v n-v i:ℝ)) := (vwb hi).mul (chooseBound hi hn)

end FH
end

noncomputable section
namespace FH
open Finset
open scoped Nat

def fall (y : L) : ℕ → L
  | 0 => 1
  | i+1 => fall y i * (y-↑(i+1:ℕ))

lemma fall_cast {n : ℕ} (hn : n ≠ 0) (i : ℕ) :
    fall n i = ((n-1).descFactorial i : L) := by
  induction i with
  | zero => simp [fall]
  | succ i ih =>
    rw [fall,ih,Nat.descFactorial_succ,Nat.cast_mul]
    by_cases hi : i ≤ n-1
    · rw [Nat.cast_sub hi,Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_succ]
      ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hi),Nat.cast_zero,zero_mul,mul_zero]

lemma choose_fall {n : ℕ} (hn : n ≠ 0) (i : ℕ) :
    (n.choose (i+1):L) = n * fall n i / ((i+1)!:L) := by
  rw [fall_cast hn, Nat.descFactorial_eq_factorial_mul_choose,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul]
  have hh := Nat.add_one_mul_choose_eq (n-1) i
  rw [Nat.sub_add_cancel (by omega)] at hh
  have h : (n:L) * ((n-1).choose i:L) = (n.choose (i+1):L)*↑(i+1:ℕ) := by exact_mod_cast hh
  apply (eq_div_iff (mul_ne_zero (enat (Nat.succ_ne_zero i)).ne (enat (Nat.factorial_pos i).ne').ne)).mpr
  linear_combination - (i !:L)*h

lemma fall_val {x : L} (hx : V x 1) (k : ℕ) : V (fall x k) ((k/2:ℕ):ℝ) := by
  induction k with
  | zero => simpa [fall] using v1
  | succ k ih =>
    rw [fall]
    by_cases h : Even (k+1)
    · have h' := Nat.even_iff.mp h
      rw [show (k+1)/2=k/2+1 by omega,Nat.cast_add,Nat.cast_one]
      simpa using ih.mul (hx.sub (evenV h))
    · have h' := Nat.even_iff.not.mp h
      rw [show (k+1)/2=k/2 by omega]
      exact ih.mul0 ((hx.mono (by norm_num : (0:ℝ)≤1)).sub (vnat _))

lemma fall_change {x y : L} {a : ℝ} (hx : V x 1) (hy : V y 1) (h : V (x-y) a) (k : ℕ) :
    V (fall x k - fall y k) (a+((k/2-1:ℕ):ℝ)) := by
  induction k with
  | zero => rw [fall,fall,sub_self];exact V.zero _
  | succ k ih =>
    rw [fall,fall,show fall x k * (x-↑(k+1:ℕ)) - fall y k * (y-↑(k+1:ℕ)) =
      (fall x k-fall y k)*(x-↑(k+1:ℕ)) + (x-y)*fall y k by ring]
    apply V.add
    · by_cases h' : Even (k+1)
      · apply (ih.mul (hx.sub (evenV h'))).mono
        have := Nat.even_iff.mp h'
        rw [add_assoc]
        exact add_le_add_right (by exact_mod_cast (show (k+1)/2-1≤k/2-1+1 by omega)) _
      · have := Nat.even_iff.not.mp h'
        rw [show (k+1)/2=k/2 by omega]
        exact ih.mul0 ((hx.mono (by norm_num : (0:ℝ)≤1)).sub (vnat _))
    · exact (h.mul (fall_val hy k)).mono (add_le_add_right (by exact_mod_cast (show (k+1)/2-1≤k/2 by omega)) _)

def wfac (i : ℕ) : L := wb (i+1) / ((i+1)!:L)
lemma vwfac (i : ℕ) : V (wfac i) 0 := by
  have h := padicValNat_factorial_lt_of_ne_zero 2 (by omega : i+1≠0)
  have h' : (v ((i+1)!):ℝ) ≤ i := by exact_mod_cast (show padicValNat 2 ((i+1)!) ≤ i by omega)
  apply ((vwb (by omega : i+1 ≠ 0)).div (enat (Nat.factorial_pos (i+1)).ne')).mono
  push_cast
  linarith

def fc (y : L) (i : ℕ) := wfac i * fall y i
lemma tc_fc {n : ℕ} (hn : n ≠ 0) (i : ℕ) : Tc n (i+1) = n * fc n i := by
  rw [Tc,choose_fall hn,fc,wfac]
  ring
lemma vfc {x : L} (hx : V x 1) (i : ℕ) : V (fc x i) ((i/2:ℕ):ℝ) :=
  (fall_val hx i).lmul (vwfac i)
lemma vfc_change {x y : L} {a : ℝ} (hx : V x 1) (hy : V y 1) (h : V (x-y) a) (i : ℕ) :
    V (fc x i-fc y i) (a+((i/2-1:ℕ):ℝ)) := by
  rw [fc,fc,←mul_sub]
  exact (fall_change hx hy h i).lmul (vwfac i)
lemma fc_vanish {n i : ℕ} (hn : n ≠ 0) (hi : n ≤ i) : fc n i = 0 := by
  rw [fc,fall_cast hn,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,mul_zero]

end FH
end

noncomputable section
namespace FH
open Finset

structure Pair (d a : ℝ) (x y : L) : Prop where
  l : V x a
  r : V y a
  sub : V (x-y) (a+d)

namespace Pair
variable {d a b : ℝ} {x y z w : L}

lemma of_const (h : V x a) : Pair d a x x := ⟨h,h,by rw [sub_self];exact V.zero _⟩
lemma zero (d a : ℝ) : Pair d a 0 0 := of_const (V.zero _)
lemma mono (h : Pair d a x y) (ha : b ≤ a) : Pair d b x y :=
  ⟨h.l.mono ha,h.r.mono ha,h.sub.mono (by linarith)⟩
lemma mul (h : Pair d a x y) (k : Pair d b z w) : Pair d (a+b) (x*z) (y*w) := by
  refine ⟨h.l.mul k.l,h.r.mul k.r,?_⟩
  rw [show x*z-y*w=(x-y)*z+y*(z-w) by ring]
  exact ((h.sub.mul k.l).mono (by linarith)).add ((h.r.mul k.sub).mono (by linarith))
lemma pow (h : Pair d a x y) (i : ℕ) : Pair d (i*a) (x^i) (y^i) := by
  induction i with
  | zero => simp only [pow_zero,Nat.cast_zero,zero_mul];exact of_const v1
  | succ i ih => rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul];exact ih.mul h
lemma add (h : Pair d a x y) (k : Pair d a z w) : Pair d a (x+z) (y+w) := by
  refine ⟨h.l.add k.l,h.r.add k.r,?_⟩
  rw [show (x+z)-(y+w) = (x-y)+(z-w) by ring]
  exact h.sub.add k.sub
lemma diff (h : Pair d a x y) (k : Pair d a z w) : Pair d a (x-z) (y-w) := by
  refine ⟨h.l.sub k.l,h.r.sub k.r,?_⟩
  rw [show (x-z)-(y-w) = (x-y)-(z-w) by ring]
  exact h.sub.sub k.sub
lemma inv (h : Pair d 0 x y) (hx : E x 0) (hy : E y 0) : Pair d 0 x⁻¹ y⁻¹ := by
  refine ⟨hx.i0.v,hy.i0.v,?_⟩
  rw [show x⁻¹-y⁻¹ = (y-x)/(x*y) by field_simp [hx.ne,hy.ne]]
  exact h.sub.rev.div0 (hx.mul0 hy)
lemma div (h : Pair d a x y) (hz : E z b) : Pair d (a-b) (x/z) (y/z) := by
  refine ⟨h.l.div hz,h.r.div hz,?_⟩
  rw [←sub_div]
  exact (h.sub.div hz).mono (by linarith)
lemma sum {ι : Type*} (s : Finset ι) {f g : ι → L} (h : ∀ i ∈ s, Pair d a (f i) (g i)) :
    Pair d a (∑ i ∈ s,f i) (∑ i ∈ s,g i) := by
  refine ⟨V.sum s (fun i hi => (h i hi).l),V.sum s (fun i hi => (h i hi).r),?_⟩
  rw [←sum_sub_distrib]
  exact V.sum s fun i hi => (h i hi).sub
lemma diff_pow (h : Pair d a x y) (k : Pair d a z w) (hh : Pair d b (x-z) (y-w)) (i : ℕ) :
    Pair d (b+i*a) (x^(i+1)-z^(i+1)) (y^(i+1)-w^(i+1)) := by
  induction i with
  | zero => simpa using hh
  | succ i ih =>
    have he (x z : L) : x^(i+1+1)-z^(i+1+1) =
        (x^(i+1)-z^(i+1))*x + (x-z)*z^(i+1) := by rw [pow_succ x (i+1),pow_succ z (i+1)];ring
    rw [he,he]
    exact ((ih.mul h).mono (by push_cast;linarith)).add (hh.mul (k.pow _))
end Pair
end FH
end

noncomputable section
namespace FH
open Finset

def fp (n : ℕ) (x : L) := ∑ i ∈ range n, fc n i*x^(i+1)

variable {j l n : ℕ} {x y : L} {a d : ℝ}

@[simp] lemma fc_zero (t : L) : fc t 0 = -1 := by simp [fc,wfac,fall]
lemma fp_long (hn : n ≠ 0) {m : ℕ} (hm : n ≤ m) :
    fp n x = ∑ i ∈ range m, fc n i*x^(i+1) := by
  rw [fp,←sum_range_add_sum_Ico _ hm]
  have hz : ∑ i ∈ Ico n m, fc n i*x^(i+1) = 0 :=
    sum_eq_zero (fun i hi => by rw [fc_vanish hn (mem_Ico.mp hi).1,zero_mul])
  rw [hz,add_zero]
lemma LL_fp (hn : n ≠ 0) (x : L) : LL n x = 1+n*fp n x := by
  rw [LL,sum_range_succ',tc_zero,pow_zero,one_mul,add_comm,fp,mul_sum]
  exact congrArg (1+·) (sum_congr rfl (fun i _ => by rw [tc_fc hn,mul_assoc]))
lemma fp_pair (en : Even n) (h : Pair d a x y) (ha : 0 ≤ a) : Pair d a (fp n x) (fp n y) := by
  apply Pair.sum
  intro i _
  exact ((Pair.of_const (vfc (evenV en) i)).mul (h.pow (i+1))).mono
    (by push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) (i/2),Nat.cast_nonneg (α:=ℝ) i])

lemma fp_v (en : Even n) (hx : V x 0) : V (fp n x) 0 :=
  (fp_pair en (Pair.of_const (d:=0) hx) le_rfl).l
lemma LL_exact (hn : n ≠ 0) (en : Even n) (hx : V x 0) : E (LL n x) 0 := by
  rw [LL_fp hn]
  exact e1.add (((evenV en).mul0 (fp_v en hx)).gt (by norm_num))
lemma fd_pair (hj : 0 < j) (hjl : j < l) (ej : Even j) (el : Even l) (ha : 0 ≤ a)
    (h : Pair d a x y) :
    Pair d ((v (l-j):ℝ)+2*a) (fp l x - fp j x) (fp l y - fp j y) := by
  rw [fp_long (x:=x) hj.ne' hjl.le,fp_long (x:=y) hj.ne' hjl.le,fp,fp,←sum_sub_distrib,←sum_sub_distrib]
  apply Pair.sum
  intro i _
  rw [←sub_mul,←sub_mul]
  cases i with
  | zero => simp only [fc_zero,sub_self,zero_mul];exact .zero _ _
  | succ i =>
    have hz : V ((l:L)-j) (v (l-j):ℝ) := by
      simpa only [Nat.cast_sub hjl.le] using (enat (by omega : l-j≠0)).v
    have hc := vfc_change (evenV el) (evenV ej) hz (i+1)
    apply ((Pair.of_const hc).mul (h.pow _)).mono
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) ((i+1)/2-1),Nat.cast_nonneg (α:=ℝ) i]

lemma fp_close (hn : 2 ≤ n) (en : Even n) (hx : V x 0) :
    V (fp n x - ((-x) + fc n 1*x^2)) 1 := by
  have h := Vsum2 (f:=fun i => fc n i*x^(i+1)) (a:=1) hn (by
    intro i hi _
    exact ((vfc (evenV en) i).mul0 (hx.p0 _)).mono (by exact_mod_cast (by omega : 1 ≤ i/2)))
  simpa only [fp,fc_zero,zero_add,pow_one,neg_one_mul] using h

lemma fp_diff (hn : 2 ≤ n) (en : Even n) (hx : V x 0) (hy : V y 0)
    (hd : E (x-y) d) (hs : S (x+y) 0) : E (fp n x-fp n y) d := by
  apply hd.neg.congr
  rw [show (fp n x - fp n y) - -(x-y) =
      ∑ i ∈ range n, (fc n i*x^(i+1)-fc n i*y^(i+1)) - -(x-y) by rw [sum_sub_distrib,fp,fp]]
  have he := Vsum2 (f:=fun i => fc n i*x^(i+1)-fc n i*y^(i+1)) (a:=d+1) hn (by
    intro i hi _
    rw [←mul_sub]
    apply ((vfc (evenV en) i).mul (hd.v.change_pow hx hy _)).mono
    have hh : (1:ℝ) ≤ ((i/2:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ i/2)
    linarith)
  have ht : S (fc n 1*x^2-fc n 1*y^2) d := by
    rw [←mul_sub,sq_sub_sq,mul_comm (x+y)]
    exact ((hd.v.smul hs).mono (by linarith : d ≤ d+0)).lmul ((vfc (evenV en) 1).mono (by norm_num))
  have hu := (he.gt (by linarith : d<d+1)).add ht
  simp only [fc_zero,zero_add,pow_one,neg_one_mul] at hu
  convert! hu using 1
  ring
end FH
end

noncomputable section
namespace FH
open Finset
open scoped Nat

def bin (x y : L) (i : ℕ) := x^i * fall y i / ((i+1)!:L)
def bp (x y z : L) (m : ℕ) := ∑ i ∈ range m, bin x y i * z^(i+1)
lemma bin_power (x z : L) {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    (1+x*z)^n = 1+x*n*bp x n z m := by
  rw [add_comm,add_pow,sum_range_succ',bp,←sum_range_add_sum_Ico _ hm]
  have h : ∑ i ∈ Ico n m, bin x n i * z^(i+1) = 0 := by
    apply sum_eq_zero
    intro i hi
    have := (mem_Ico.mp hi).1
    rw [bin,fall_cast hn.ne',Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),
      Nat.cast_zero,mul_zero,zero_div,zero_mul]
  rw [h,add_zero,mul_sum,add_comm]
  congr 1
  · simp
  · apply sum_congr rfl
    intro i _
    rw [choose_fall hn.ne',one_pow,bin,mul_pow,pow_succ x]
    ring

@[simp] lemma bin0 (x y : L) : bin x y 0 = 1 := by simp [bin,fall]
lemma bin1 (x y : L) : bin x y 1 = x*(y-1)/2 := by norm_num [bin,fall,Nat.factorial]

variable {a b d s : ℝ} {x y u w : L} {i n j l : ℕ}

lemma fac_val (i : ℕ) : (v ((i+1)!):ℝ) ≤ i := by
  have := padicValNat_factorial_lt_of_ne_zero 2 (by omega : i+1≠0)
  exact_mod_cast (show padicValNat 2 ((i+1)!) ≤ i by omega)
lemma efac (i : ℕ) : E ((i+1)!:L) (v ((i+1)!):ℝ) :=
  enat (Nat.factorial_pos _).ne'
lemma vbin (hx : V x 1) (hy : V y 1) (i : ℕ) : V (bin x y i) ((i/2:ℕ):ℝ) := by
  apply (((hx.pow i).mul (fall_val hy i)).div (efac i)).mono
  linarith [fac_val i]

lemma pow_change (hx : V x a) (hy : V y a) (h : V (x-y) s) {i : ℕ} (hi : 1 ≤ i) :
    V (x^i-y^i) (s+(i-1:ℝ)*a) := by
  cases i with
  | zero => omega
  | succ i =>
    have hh := Pair.diff_pow (d:=0) (Pair.of_const hx) (Pair.of_const hy) (Pair.of_const h) i
    simpa using hh.l

lemma bin_change (hx : V x 1) (hy : V y 1) (h : V (x-y) s) (hi : 2 ≤ i) :
    V (bin x y i-bin y x i) s := by
  rw [bin,bin,←sub_div,show x^i*fall y i-y^i*fall x i =
    (x^i-y^i)*fall y i+y^i*(fall y i-fall x i) by ring]
  have ha : (1:ℝ) ≤ ((i/2:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ i/2)
  have hb := Nat.cast_nonneg (α:=ℝ) (i/2-1)
  have ht : V ((x^i-y^i)*fall y i+y^i*(fall y i-fall x i)) (s+i) :=
    (((pow_change hx hy h (by omega : 1≤ i)).mul (fall_val hy i)).mono (by linarith)).add
      (((hy.pow i).mul (fall_change hy hx h.rev i)).mono (by linarith))
  exact (ht.div (efac i)).mono (by linarith [fac_val i])

lemma bp_pair (hx : V x 1) (hy : V y 1) (ha : 0 ≤ a) (h : Pair d a u w) (m : ℕ) :
    Pair d a (bp x y u m) (bp x y w m) := by
  apply Pair.sum
  intro i _
  apply ((Pair.of_const (vbin hx hy i)).mul (h.pow (i+1))).mono
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) (i/2)]

def Xi (j l : ℕ) (z : L) := bp l j (fp l z) l - bp j l (fp j z) l
lemma LL_cross {j l : ℕ} (hj : 0 < j) (hl : j < l) (z : L) :
    LL l z ^ j - LL j z ^ l = j*(l:L)*Xi j l z := by
  rw [LL_fp hj.ne',LL_fp (by omega : l ≠ 0),bin_power _ _ hj hl.le,
    bin_power _ _ (show 0 < l by omega) le_rfl,Xi]
  ring
lemma delta (hl : j < l) : E ((l:L)-j) (v (l-j):ℝ) := by
  simpa only [Nat.cast_sub hl.le] using enat (by omega : l-j≠0)

end FH
end

noncomputable section
namespace FH
open Finset

variable {a d s : ℝ} {x y u w : L} {j l : ℕ}

def remainder (j l : ℕ) (z : L) := Xi j l z + ((l:L)-j)/2 * fp j z^2

lemma rem_eq (hl : 2 ≤ l) (j : ℕ) (z : L) :
    remainder j l z = (fp l z-fp j z) +
      bin l j 1*(fp l z^2-fp j z^2) +
      ∑ i ∈ Ico 2 l, ((bin l j i-bin j l i)*fp j z^(i+1) +
        bin l j i * (fp l z^(i+1)-fp j z^(i+1))) := by
  have h (x y t : L) : bp x y t l = t+bin x y 1*t^2+∑ i ∈ Ico 2 l, bin x y i*t^(i+1) := by
    rw [bp,←sum_range_add_sum_Ico _ hl]
    simp [sum_range_succ]
  have hs : (∑ i ∈ Ico 2 l, ((bin l j i-bin j l i)*fp j z^(i+1) +
        bin l j i * (fp l z^(i+1)-fp j z^(i+1)))) =
      ∑ i ∈ Ico 2 l, bin l j i * fp l z^(i+1) - ∑ i ∈ Ico 2 l, bin j l i * fp j z^(i+1) := by
    rw [←sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [remainder,Xi,h,h,hs,bin1,bin1]
  ring

set_option maxHeartbeats 500000 in
lemma rem_pair (hj : 0 < j) (hl : j < l) (ej : Even j) (el : Even l)
    (ha : 0 ≤ a) (h : Pair d a x y) :
    Pair d ((v (l-j):ℝ)+2*a) (remainder j l x) (remainder j l y) := by
  have hp := fd_pair hj hl ej el ha h
  have h1 := fp_pair ej h ha
  have h2 := fp_pair el h ha
  have hi (i : ℕ) :
      Pair d ((v (l-j):ℝ)+2*a) (bin l j i*(fp l x^(i+1)-fp j x^(i+1)))
        (bin l j i*(fp l y^(i+1)-fp j y^(i+1))) := by
    apply ((Pair.of_const (vbin (evenV el) (evenV ej) i)).mul (h2.diff_pow h1 hp i)).mono
    linarith [Nat.cast_nonneg (α:=ℝ) (i/2),mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) ha]
  rw [rem_eq (by omega),rem_eq (by omega)]
  apply Pair.add (hp.add (hi 1))
  apply Pair.sum
  intro i hmi
  have hit := (mem_Ico.mp hmi).1
  apply Pair.add _ (hi i)
  apply ((Pair.of_const (bin_change (evenV el) (evenV ej) (delta hl).v hit)).mul (h1.pow (i+1))).mono
  have hte : (2:ℝ) ≤ i := by exact_mod_cast hit
  push_cast
  nlinarith

lemma ll_diff (hj : 0 < j) (ej : Even j) (ha : 0 ≤ a) (h : Pair d a x y) (l : ℕ) :
    V (LL j x^l-LL j y^l) (1+(a+d)) := by
  have hx := LL_exact hj.ne' ej (h.l.mono ha)
  have hy := LL_exact hj.ne' ej (h.r.mono ha)
  apply V.change_pow _ hx.v hy.v
  rw [LL_fp hj.ne',LL_fp hj.ne',add_sub_add_left_eq_sub,←mul_sub]
  exact (evenV ej).mul (fp_pair ej h ha).sub

lemma xi_val (hj : 0 < j) (hl : j < l) (ej : Even j) (el : Even l)
    (ha : 0 ≤ a) (h : Pair d a x y) :
    V (Xi j l y) (v (l-j)-1+2*a:ℝ) := by
  have hw := (rem_pair hj hl ej el ha h).r
  unfold remainder at hw
  have hh := ((delta hl).div e2).v.mul ((fp_pair ej h ha).r.pow 2)
  have hv := (hw.mono (by linarith : (v (l-j):ℝ)-1+2*a ≤ (v (l-j):ℝ)+2*a)).sub
    (hh.mono (by push_cast;linarith))
  simpa using hv

lemma xi_diff (hj : 0 < j) (hl : j < l) (ej : Even j) (el : Even l)
    (ha : 0 ≤ a) (hd : d < 1) (h : Pair d a x y)
    (hf : E (fp j x-fp j y) (a+d)) (hg : E (fp j x+fp j y) (a+d)) :
    E (Xi j l x-Xi j l y) ((v (l-j):ℝ)-1+2*(a+d)) := by
  have ht := (rem_pair hj hl ej el ha h).sub
  have hh := (((delta hl).div e2).mul (hg.mul hf)).neg
  rw [←sq_sub_sq] at hh
  apply (hh.cast (by ring : (v (l-j):ℝ)-1+(a+d+(a+d))=(v (l-j):ℝ)-1+2*(a+d))).congr
  unfold remainder at ht
  convert! ht.gt (by linarith : (v (l-j):ℝ)-1+2*(a+d)<(v (l-j):ℝ)+2*a+d) using 1
  ring

end FH
end

noncomputable section
namespace FH

variable {a d : ℝ} {x y u w R T' : L} {j l : ℕ}

def tail (m n : ℕ) (r : L) := (1-(1-r)^m) / ((m:L)*n)

lemma xi_cross (hj : 0 < j) (hl : j < l) (ej : Even j) (el : Even l)
    (ha : 0 ≤ a) (hd : d < 1) (h : Pair d a x y)
    (hf : E (fp j x-fp j y) (a+d)) (hg : E (fp j x+fp j y) (a+d)) :
    E (Xi j l x*LL j y^l-Xi j l y*LL j x^l) ((v (l-j):ℝ)-1+2*(a+d)) := by
  have e := xi_diff hj hl ej el ha hd h hf hg
  have u := LL_exact hj.ne' ej (h.r.mono ha)
  apply (e.mul0 (u.p0 l)).congr
  rw [show _ - _ = Xi j l y * (LL j y^l-LL j x^l) from
    (by ring : Xi j l x*LL j y^l-Xi j l y*LL j x^l -
      (Xi j l x-Xi j l y)*LL j y^l = Xi j l y*(LL j y^l-LL j x^l))]
  exact ((xi_val hj hl ej el ha h).mul (ll_diff hj ej ha h l).rev).gt (by linarith)

lemma cross_id (hj : 0 < j) (hl : j < l)
    (hj' : u^j * LL j y = w*LL j x*(1-R)) (hl' : u^l * LL l y = w*LL l x*(1-T'))
    (hwj : w^j=1) (hwl : w^l=1) :
    (Xi j l x*LL j y^l-Xi j l y*LL j x^l)*(1-T')^j =
      (LL j x^l * LL l y^j) * (tail j l T' - tail l j R) := by
  have ha := congrArg (· ^ l) hj'
  have hb := congrArg (· ^ j) hl'
  simp only [mul_pow,hwj,hwl,one_mul,←pow_mul] at ha hb
  rw [Nat.mul_comm j l] at ha
  have h : LL l x^j*LL j y^l*(1-T')^j = LL j x^l*LL l y^j*(1-R)^l := by
    linear_combination LL l y^j*ha - LL j y^l*hb
  have hn : (j:L) ≠ 0 := (enat hj.ne').ne
  have hm : (l:L) ≠ 0 := (enat (by omega : l≠0)).ne
  unfold tail
  field_simp
  linear_combination h - (LL j y^l*(1-T')^j)*LL_cross hj hl x +
    (LL j x^l*(1-T')^j)*LL_cross hj hl y

lemma cross (hj : 2 ≤ j) (hl : j < l) (ej : Even j) (el : Even l)
    (ha : 0 ≤ a) (hd : d < 1) (h : Pair d a x y) (he : E (x-y) (a+d)) (hs : S (x+y) 0)
    (hj' : u^j * LL j y = w*LL j x*(1-R)) (hl' : u^l * LL l y = w*LL l x*(1-T'))
    (hwj : w^j=1) (hwl : w^l=1) (ht : S T' 0) :
    E (tail j l T' - tail l j R) ((v (l-j):ℝ)-1+2*(a+d)) := by
  have hf := fp_diff hj ej (h.l.mono ha) (h.r.mono ha) he hs
  have hg : E (fp j x+fp j y) (a+d) := by
    apply hf.congr
    rw [show fp j x+fp j y-(fp j x-fp j y)=2*fp j y by ring]
    exact (e2.v.mul (fp_pair ej h ha).r).gt (by linarith)
  have hb := (xi_cross (by omega) hl ej el ha hd h hf hg).mul0 ((e1.sub ht).p0 j)
  rw [cross_id (by omega) hl hj' hl' hwj hwl] at hb
  have ht1 := (LL_exact (by omega : j≠0) ej (h.l.mono ha)).p0 l
  have ht2 := (LL_exact (by omega : l≠0) el (h.r.mono ha)).p0 j
  have hc := ht1.mul0 ht2
  simpa only [mul_div_cancel_left₀ _ hc.ne] using hb.div0 hc

end FH
end

noncomputable section
namespace FH
open Finset
variable {a b : ℝ} {x y : L} {m n : ℕ}

lemma bp_close (hm : 0 < m) (em : Even m) (hx : V x b) (hb : 1 ≤ b) :
    V (bp x m 1 m - 1) (b-1) := by
  rw [bp,←sum_erase_add _ _ (mem_range.mpr hm),bin0,one_pow,mul_one,add_sub_cancel_right]
  apply V.sum
  intro i hi
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by have := (mem_erase.mp hi).1;omega)
  rw [one_pow,mul_one]
  apply (((hx.pow i).mul (fall_val (evenV em) i)).div (efac i)).mono
  nlinarith [fac_val i,Nat.cast_nonneg (α:=ℝ) (i/2)]

lemma tail_eq (hm : 0 < m) (hn : 0 < n) (x : L) :
    tail m n x = x/n * bp (-x) m 1 m := by
  have h := bin_power (-x) 1 hm le_rfl
  rw [mul_one,←sub_eq_add_neg] at h
  rw [tail,h]
  field_simp [(enat hm.ne').ne,(enat hn.ne').ne]
  ring

lemma tail_val (hm : 0 < m) (em : Even m) (hn : 0 < n) (hx : E x b) (hb : 1 < b) :
    E (tail m n x) (b-v n) := by
  rw [tail_eq hm hn]
  exact (hx.div (enat hn.ne')).mul0 (e1.congr ((bp_close hm em hx.neg.v hb.le).gt (by linarith)))

lemma tail_error (hm : 0 < m) (em : Even m) (hn : 0 < n) (hx : E x b) (hb : 1 < b) :
    V (tail m n x - x/n) (b-v n+(b-1)) := by
  rw [tail_eq hm hn,←mul_sub_one]
  exact (hx.div (enat hn.ne')).v.mul (bp_close hm em hx.neg.v hb.le)

lemma fp_one {n : ℕ} (hn : 2 ≤ n) (en : Even n) : V (fp n 1) 1 := by
  have h : fc n 1 = ((n:L)-1)/3 := by
    norm_num [fc,wfac,wb,fall,_root_.bernoulli_two,Nat.factorial]
    ring
  have hu := fp_close hn en v1
  rw [h,one_pow,mul_one] at hu
  have he : E (3:L) 0 := by simpa using eodd (n:=3) (by decide)
  have hf : V (-(1:L)+((n:L)-1)/3) 1 := by
    rw [show -(1:L)+((n:L)-1)/3=((n:L)-2^2)/3 by ring]
    exact ((evenV en).sub ((e2.v.pow 2).mono (by norm_num))).div0 he
  simpa using hu.add hf

end FH
end

/-! ## Negative valuations -/

noncomputable section
namespace FH
open Polynomial Finset

def rev (n : ℕ) (t : L) (i : ℕ) := sb i * n.choose i * t^i

lemma rev_sum {n : ℕ} {x : L} (hx : x ≠ 0) (hr : aeval x (F n) = 0) :
    ∑ i ∈ range n, rev n x⁻¹ i = 0 := by
  rw [←mul_zero (2*x⁻¹^n),←root_sum hr,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [rev,sb,show x⁻¹^n = x⁻¹^i*x⁻¹^(n-i) by rw [←pow_add,Nat.add_sub_of_le (mem_range.mp hi).le],
    inv_pow,inv_pow]
  field_simp

lemma q_even {n : ℕ} (hn : 0 < n) (en : Even n) : Even (2^v n) :=
  even_iff_two_dvd.mpr (dvd_pow_self 2 (Nat.ne_of_gt (v_pos hn.ne' en)))

lemma q_lb {n : ℕ} (hn : 0 < n) (en : Even n) : 2 ≤ 2^v n :=
  le_self_pow₀ (by decide) (Nat.ne_of_gt (v_pos hn.ne' en))

lemma rev_shape {n : ℕ} (hn : 6 ≤ n) (en : Even n) {x : L} (hx : x ≠ 0)
    (ht : S x⁻¹ 0) (hr : aeval x (F n) = 0) :
    2^v n < n ∧ E x⁻¹ (1/((2^v n:ℕ):ℝ)) := by
  obtain ⟨d,hd,h⟩ := wt_pos (inv_ne_zero hx) ht
  let q := 2^v n
  have hq : 2 ≤ q := q_lb (by omega) en
  have hp : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hv : ∑ i ∈ (range n).erase 0, rev n x⁻¹ i = -2 := by
    have hz := rev_sum hx hr
    rw [←sum_erase_add _ _ (mem_range.mpr (by omega : 0<n)),rev,sb_zero] at hz
    simpa using eq_neg_of_add_eq_zero_left hz
  have hh : E (∑ i ∈ (range n).erase 0, rev n x⁻¹ i) 1 := by rw [hv];exact e2.neg
  have hs (i : ℕ) (h0 : i ≠ 0) (hi : i < q) : S (rev n x⁻¹ i) 1 := by
    have hb := evenV (choose_small (by omega : n ≠ 0) (by omega : 0< i) hi)
    exact (((hb.lmul (vsb i)).mul (h.v.pow i))).gt (by
      have : (0:ℝ) < i := by exact_mod_cast (by omega : 0 < i)
      nlinarith)
  have hqn : q < n := by
    by_contra! he
    exact (lt_irrefl _ (hh.lt (S.sum _ (fun i hi =>
      hs i (mem_erase.mp hi).1 ((mem_range.mp (mem_erase.mp hi).2).trans_le he)))))
  have hsmall : (q:ℝ)*d ≤ 1 := by
    by_contra! he
    apply lt_irrefl (1:ℝ)
    apply hh.lt
    apply S.sum
    intro i hi
    rcases lt_or_ge i q with he'|he'
    · exact hs _ (mem_erase.mp hi).1 he'
    · have hqi : (q:ℝ) ≤ i := by exact_mod_cast he'
      exact ((h.v.pow i).lmul ((vsb i).mul0 (vnat _))).gt
        (by nlinarith [mul_le_mul_of_nonneg_right hqi hd.le])
  have hqv : v q = v n := padicValNat.prime_pow _
  have hq0 : E (n.choose q:L) 0 := by
    have h1 := chooseExact (by omega : n≠0) (by omega : 0<q) (le_refl q)
    rw [hqv,sub_self] at h1
    exact h1
  have eq : E (rev n x⁻¹ q) (q*d) := (h.pow q).lmul ((esb hq (q_even (by omega) en)).mul0 hq0)
  have he : E (∑ i ∈ (range n).erase 0, rev n x⁻¹ i) (q*d) := by
    apply E.sum (mem_erase.mpr ⟨by omega,mem_range.mpr hqn⟩) eq
    intro i hi he
    rcases lt_or_gt_of_ne he with hl|hl
    · exact (hs _ (mem_erase.mp hi).1 hl).mono hsmall
    have hiq : (q:ℝ) < i := by exact_mod_cast hl
    exact ((h.v.pow i).lmul ((vsb i).mul0 (vnat _))).gt (by nlinarith)
  exact ⟨hqn,h.cast ((eq_div_iff hp.ne').mpr ((mul_comm _ _).trans (he.eq hh)))⟩

end FH
end

noncomputable section
namespace FH
open Polynomial
variable {x : L} {j l n : ℕ} {d : ℝ}

def bigR (n : ℕ) (t : L) := sb n * t^n / LL n t

lemma bigR_eq (hn : 2 ≤ n) (en : Even n) (hx : x ≠ 0) (ht : S x⁻¹ 0)
    (hr : aeval x (F n) = 0) :
    (1+x⁻¹)^n * LL n (x+1)⁻¹ = (-1)*LL n x⁻¹*(1-bigR n x⁻¹) := by
  have hu : 1+x⁻¹ = (x+1)*x⁻¹ := by field_simp
  have hp : x+1 ≠ 0 := by
    intro h
    exact (e1.add ht).ne (by rw [hu,h,zero_mul])
  have hm := (LL_exact (by omega : n ≠ 0) en ht.v).ne
  rw [f_root,T_unit _ hx,T_unit _ hp] at hr
  rw [hu,bigR,←hr,mul_pow,inv_pow]
  rw [neg_one_mul,neg_mul,mul_sub,mul_div_cancel₀ _ hm]
  field_simp
  ring

lemma outer_cross (hj : 6 ≤ j) (hl : j < l) (ej : Even j) (el : Even l) (hx : x ≠ 0)
    (rj : aeval x (F j) = 0) (rl : aeval x (F l) = 0) (hv : v j = v l)
    (hd : 0 < d) (hd' : d < 1) (hdj : 1 < j*d) (h : E x⁻¹ d) :
    (v (l-j):ℝ)-1+2*(d+d) = j*d-v j := by
  have ht := h.v.gt hd
  have hu := e1.add ht
  have hy : (x+1)⁻¹ = x⁻¹/(1+x⁻¹) := by
    rw [show 1+x⁻¹ = (x+1)*x⁻¹ by field_simp,mul_comm (x+1),div_mul_eq_div_div,
      div_self (inv_ne_zero hx),one_div]
  have he : E (x+1)⁻¹ d := by rw [hy]; exact h.div0 hu
  have hh : E (x⁻¹-(x+1)⁻¹) (d+d) := by
    rw [hy,show x⁻¹-x⁻¹/(1+x⁻¹) = x⁻¹*x⁻¹/(1+x⁻¹) by rw [sub_div' hu.ne];ring]
    exact (h.mul h).div0 hu
  have hb (k : ℕ) (hk : 2 ≤ k) (ek : Even k) : E (bigR k x⁻¹) (k*d) :=
    ((h.pow k).lmul (esb hk ek)).div0 (LL_exact (by omega) ek ht.v)
  have hbl := hb l (by omega) el
  have hlj : (j:ℝ)*d < l*d := mul_lt_mul_of_pos_right (by exact_mod_cast hl) hd
  have hc := cross (by omega : 2 ≤ j) hl ej el hd.le hd' ⟨h.v,he.v,hh.v⟩ hh
    (ht.add (he.v.gt hd)) (bigR_eq (by omega) ej hx ht rj) (bigR_eq (by omega) el hx ht rl)
    ej.neg_one_pow el.neg_one_pow (hbl.v.gt (by linarith))
  have hm := tail_val (by omega : 0 < l) el (by omega : 0 < j) (hb j (by omega) ej) hdj
  have hn := tail_val (by omega : 0 < j) ej (by omega : 0 < l) hbl (hdj.trans hlj)
  rw [←hv] at hn
  exact hc.eq (hm.revsub (hn.v.gt (by linarith)))

end FH
end

noncomputable section
namespace FH
open Polynomial
variable {j l n r : ℕ} {d : ℝ}

lemma gap_lt (hj : j < l) (h : l < 64*j) : 2^v (l-j) < 63*j :=
  (pow_le (by omega : l-j≠0)).trans_lt (by omega)

lemma gap_E (hj : j < l) : E ((l:L)-j) (v (l-j):ℝ) := by
  rw [←Nat.cast_sub hj.le]
  exact enat (by omega)

lemma gap_same (hj : 0 < j) (hl : j < l) (he : v j = v l) :
    v j + 1 ≤ v (l-j) := by
  obtain ⟨d,hd,od⟩ := split2 hj.ne'
  obtain ⟨e,he',oe⟩ := split2 (by omega : l≠0)
  rw [←he] at he'
  have hp : Even (e-d) := by
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at od oe
    omega
  have hx := (enat (by omega : l-j≠0)).le (evDvd (a:=v j+1) (by
    conv_rhs => rw [hd,he',←Nat.mul_sub]
    rw [pow_succ]
    exact Nat.mul_dvd_mul_left _ (even_iff_two_dvd.mp hp)))
  exact_mod_cast hx

lemma gap_diff (hj : 0 < j) (hl : j < l) (hv : v j < v l) :
    v (l-j) = v j := by
  exact_mod_cast (gap_E hl).eq ((enat hj.ne').revsub ((enat (by omega : l ≠ 0)).v.gt
    (by exact_mod_cast hv)))

lemma slope_eq {i k : ℕ} (h : 1/((2^i:ℕ):ℝ) = 1/((2^k:ℕ):ℝ)) : i = k := by
  simp only [one_div,inv_inj,Nat.cast_inj] at h
  exact (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective h

lemma split_dyadic (hn : 0 < n) (hr : r ≤ v n) :
    n = 2^r*(n/2^r) ∧ v (n/2^r) + r = v n := by
  have hd : 2^r ∣ n := (pow_dvd_pow 2 hr).trans pow_padicValNat_dvd
  have he := Nat.mul_div_cancel' hd
  refine ⟨he.symm,?_⟩
  have hp : n/2^r ≠ 0 := by intro h;rw [h,mul_zero] at he;omega
  have h := padicValNat.mul (p:=2) (by positivity : (2:ℕ)^r≠0) hp
  rw [he,padicValNat.prime_pow] at h
  exact (add_comm _ _).trans h.symm

lemma ratio_val (hn : 0 < n) (hr : r ≤ v n) :
    (n:ℝ)*(1/((2^r:ℕ):ℝ)) = (n/2^r:ℕ) := by
  rw [←mul_div_assoc,mul_one,div_eq_iff (by positivity),mul_comm,←Nat.cast_mul]
  exact congrArg _ (split_dyadic hn hr).1

lemma ceil_s (hs : 2^r < 63*j) (hj : j < 64) : r ≤ 11 := by
  by_contra! h
  have : 4096 ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide : 0<2) (show 12≤r by omega)
  omega

end FH
end

noncomputable section
namespace FH
open Polynomial
variable {j l a s : ℕ}

def Out (j s : ℕ) : Prop :=
  (v j=1 ∧ ((j=10 ∧ s=3) ∨ j=14 ∨ j=18 ∨ j=22)) ∨
  (v j=2 ∧ ((j=20 ∧ s=3) ∨ j=28 ∨ j=36 ∨ j=44 ∨ j=52))

lemma out_arith (hj : 6 ≤ j) (ej : Even j) (hs : 2^s < 63*j) (hg : v j + 1 ≤ s)
    (h : (s:ℝ)-1+2*(1/((2^v j:ℕ):ℝ)+1/((2^v j:ℕ):ℝ)) =
      (j/2^v j:ℕ)-(v j:ℝ)) : Out j s := by
  have ha := v_pos (by omega) ej
  obtain ⟨d,hd,⟨k,hk⟩⟩ := split2 (by omega : j ≠ 0)
  rw [hk] at hd
  have hu : v j ≤ 2 := by
    by_contra! hn
    have hp : (8:ℝ) ≤ ((2^v j:ℕ):ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ v j by omega)
    have hq := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8) hp
    have ht : (s:ℝ)+v j-1 < (j/2^v j:ℕ) := by linarith [show (0:ℝ)<1/((2^v j:ℕ):ℝ) by positivity]
    have ht' : (j/2^v j:ℕ) < (s:ℝ)+v j := by linarith
    have hb : s+v j < j/2^v j+1 := by exact_mod_cast (show (s:ℝ)+v j < (j/2^v j:ℕ)+1 by linarith)
    have hc : j/2^v j < s+v j := by exact_mod_cast ht'
    omega
  rcases (by omega : v j = 1 ∨ v j = 2) with he|he
  · refine .inl ⟨he,?_⟩
    rw [he] at h hd
    norm_num at h hd
    have ht : s+2=j/2 := by exact_mod_cast (show (s:ℝ)+2=(j/2:ℕ) by linarith)
    have hu := ceil_s hs (gap_small hs (by omega))
    have hm : s ≠ 11 := by intro e;rw [e] at hs;norm_num at hs;omega
    omega
  · refine .inr ⟨he,?_⟩
    rw [he] at h hd
    norm_num at h hd
    have ht : s+2=j/4 := by exact_mod_cast (show (s:ℝ)+2=(j/4:ℕ) by linarith)
    have hu := ceil_s hs (gap_small hs (by omega))
    omega

lemma out_shape (hj : 6 ≤ j) (hl : j < l) (ej : Even j) (el : Even l) (hl' : l < 64*j)
    {x : L} (hx : x ≠ 0) (ht : S x⁻¹ 0) (rj : aeval x (F j) = 0) (rl : aeval x (F l) = 0) :
    Out j (v (l-j)) := by
  obtain ⟨hq,h⟩ := rev_shape hj ej hx ht rj
  obtain ⟨_,h'⟩ := rev_shape (by omega) el hx ht rl
  have hv := slope_eq (h.eq h')
  have he := outer_cross hj hl ej el hx rj rl hv (by positivity)
    ((div_lt_one (by positivity)).mpr (by exact_mod_cast (q_lb (by omega) ej : 2 ≤ 2^v j)))
    (by rw [←mul_div_assoc,mul_one,one_lt_div (by positivity)];exact_mod_cast hq) h
  rw [ratio_val (by omega : 0 < j) le_rfl] at he
  exact out_arith hj ej (gap_lt hl hl') (gap_same (by omega) hl hv) he

end FH
end

noncomputable section
namespace FH
open Polynomial Finset

lemma strassmann {s : Finset L} {d : ℕ} {p : L[X]} {a : ℝ}
    (he : E (p.coeff d) a) (hs : ∀ k, d < k → S (p.coeff k) a)
    (hr : ∀ z ∈ s, V z 0 ∧ p.eval z = 0) : s.card ≤ d := by
  classical
  induction s using Finset.induction_on generalizing d p with
  | empty => simp
  | @insert z s hz ih =>
    obtain ⟨hv,hz'⟩ := hr z (mem_insert_self ..)
    obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr hz')
    have hq (k : ℕ) (hk : d ≤ k) : S (q.coeff k) a := by
      by_cases hm : k ≤ q.natDegree+1
      · revert hk
        induction hm using Nat.decreasingInduction with
        | self =>
          rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          exact fun _ => S.zero _
        | of_succ i _ ih' =>
          intro hi
          have hh := hs (i+1) (by omega)
          rw [coeff_X_sub_C_mul] at hh
          simpa using hh.add ((ih' (by omega)).lmul hv)
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact S.zero _
    cases d with
    | zero =>
      rw [sub_mul,coeff_sub,coeff_X_mul_zero,coeff_C_mul,zero_sub] at he
      exact False.elim ((lt_irrefl a) (he.lt ((hq 0 le_rfl).lmul hv).neg))
    | succ d =>
      rw [coeff_X_sub_C_mul] at he
      have hqd : E (q.coeff d) a := he.congr (by simpa using (hq _ le_rfl).lmul hv)
      rw [card_insert_of_notMem hz]
      apply Nat.succ_le_succ
      refine ih hqd (fun k hk => hq k hk) fun w hw => ?_
      obtain ⟨h1,h2⟩ := hr w (mem_insert_of_mem hw)
      rw [eval_mul,eval_sub,eval_X,eval_C] at h2
      exact ⟨h1,(mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr
        (by intro e;exact hz (e ▸ hw)))⟩

lemma count_series {ι : Type*} {s : Finset ι} {y : ι → L} {t : L} (ht : t ≠ 0)
    {n d : ℕ} {a : ℝ} {f : ℕ → L}
    (hd : d < n) (he : E (f d * t^d) a)
    (hs : ∀ k, d < k → k < n → S (f k * t^k) a)
    (hy : ∀ z ∈ s, V (y z/t) 0 ∧ ∑ i ∈ range n, f i * (y z)^i = 0)
    (hi : Set.InjOn y s) : s.card ≤ d := by
  classical
  let p := ∑ i ∈ range n, monomial i (f i * t^i)
  have hp (i : ℕ) : p.coeff i = if i<n then f i*t^i else 0 := by
    simp [p,coeff_monomial]
  let g := fun z => y z/t
  rw [←card_image_of_injOn (f:=g)
    (show Set.InjOn g s from fun x hx z hz h => hi hx hz ((div_left_inj' ht).mp h))]
  refine strassmann (p:=p) (a:=a) (by rw [hp,if_pos hd];exact he) ?_ ?_
  · intro k hk
    rw [hp]
    split
    · exact hs k hk ‹_›
    · exact S.zero _
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  obtain ⟨hv,h0⟩ := hy w hw
  refine ⟨hv,?_⟩
  rw [←h0]
  unfold p
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro i _
  unfold g
  rw [eval_monomial,div_pow]
  field_simp

end FH
end

noncomputable section
namespace FH
open Polynomial Finset

variable {j : ℕ} {x : L}

def Outside (j : ℕ) (u : L) : Prop :=
  ∃ x : L, x*(x-1) = u ∧ x ≠ 0 ∧ S x⁻¹ 0 ∧ aeval x (F j) = 0

lemma count_outside (hj : 6 ≤ j) (ej : Even j) {s : Finset L}
    (h : ∀ z ∈ s, Outside j z) : s.card * 2 ≤ 2^v j := by
  classical
  rcases s.eq_empty_or_nonempty with e|⟨u,hu⟩
  · simp [e]
  unfold Outside at h
  choose! x hx hn ht hr using h
  let q := 2^v j
  let d := 1/(q:ℝ)
  have hq : 2 ≤ q := q_lb (by omega) ej
  have hp : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < 1 := (div_lt_one hp).mpr (by exact_mod_cast hq)
  have hu' (z : L) (hz : z ∈ s) : E (x z) (-d) := by
    simpa only [inv_inv] using (rev_shape hj ej (hn z hz) (ht z hz) (hr z hz)).2.inv
  have hne (z : L) (hz : z ∈ s) : 1-x z ≠ x z := by
    intro he
    have he' : 2*x z=1 := by linear_combination -he
    have hv := e2.mul (hu' z hz)
    rw [he'] at hv
    linarith [hv.eq e1]
  let y := fun z : L × Bool => if z.2 then x z.1 else 1-x z.1
  let r := s ×ˢ (univ : Finset Bool)
  have hf (z : L × Bool) (hz : z ∈ r) :
      y z*(y z-1) = z.1 ∧ E (y z) (-d) ∧ aeval (y z) (F j) = 0 := by
    have hm := (mem_product.mp hz).1
    unfold y
    split
    · exact ⟨hx _ hm,hu' _ hm,hr _ hm⟩
    exact ⟨by linear_combination hx _ hm,(hu' _ hm).revsub (v1.gt (by linarith)),reflect ej (hr _ hm)⟩
  obtain ⟨hqn,he⟩ := rev_shape hj ej (hn u hu) (ht u hu) (hr u hu)
  have he' : E (x u)⁻¹ d := he
  have hh : E (j.choose q:L) 0 := by
    have hz := chooseExact (by omega : j≠0) (by omega : 0 < q) (le_refl q)
    rw [show v q = v j from padicValNat.prime_pow _,sub_self] at hz
    exact hz
  have hdq : (q:ℝ)*d=1 := by unfold d; field_simp
  have hv : E (sb q * j.choose q * (x u)⁻¹^q) 1 :=
    ((he'.pow q).lmul ((esb hq (q_even (by omega) ej)).mul0 hh)).cast hdq
  rw [show s.card*2 = r.card by simp [r]]
  refine count_series (n:=j) (d:=q) (y:=fun z => (y z)⁻¹) (f:=fun i => sb i*j.choose i)
    he'.ne hqn hv ?_ ?_ ?_
  · intro k hk _
    have hqk : (q:ℝ)<k := by exact_mod_cast hk
    exact ((he'.v.pow k).lmul ((vsb k).mul0 (vnat _))).gt (by nlinarith)
  · intro z hz
    obtain ⟨_,hz',hm⟩ := hf z hz
    refine ⟨(hz'.inv.v.div he').mono (by linarith), rev_sum hz'.ne hm⟩
  · rintro ⟨z,i⟩ hz ⟨w,k⟩ hw heq
    have hh' := (hf _ hz).1
    have ha : y (z,i) = y (w,k) := inv_inj.mp heq
    rw [ha,(hf _ hw).1] at hh'
    change w=z at hh'
    subst w
    have hn' := hne z (mem_product.mp hz).1
    cases i <;> cases k
    · rfl
    · exact (hn' (by simpa [y] using ha)).elim
    · exact (hn' (by simpa [y] using ha.symm)).elim
    · rfl

end FH
end

/-! ## Positive valuations -/

noncomputable section
namespace FH
open Polynomial Finset
variable {n r k : ℕ} {d : ℝ}

def vertex (n r : ℕ) : Prop := 1 ≤ r ∧ r ≤ v n ∧ 2^r < n
def cost (n r : ℕ) (d : ℝ) := (v n:ℝ) - r + ((2^r:ℕ):ℝ)*d

lemma pivot (hn : 6 ≤ n) (en : Even n) (d : ℝ) :
    ∃ r, vertex n r ∧ (r=1 ∨ ((2^r:ℕ):ℝ)*d < 2) ∧
      (vertex n (r+1) → 1 ≤ ((2^r:ℕ):ℝ)*d) := by
  classical
  let P := fun r => vertex n r ∧ (r=1 ∨ ((2^r:ℕ):ℝ)*d < 2)
  have h : P 1 := ⟨⟨le_rfl,v_pos (by omega) en,by norm_num;omega⟩,.inl rfl⟩
  let r := Nat.findGreatest P (v n)
  have hr : P r := Nat.findGreatest_spec h.1.2.1 h
  refine ⟨r,hr.1,hr.2,fun hv => ?_⟩
  by_contra! he
  have hs : P (r+1) := ⟨hv,.inr (by rw [pow_succ];push_cast at *;linarith)⟩
  exact (Nat.not_succ_le_self r) (Nat.le_findGreatest hv.2.1 hs)

lemma dyad_lower (hk : 2 ≤ k) (hv : v k < r) (hd : 0 < d)
    (hl : r=1 ∨ ((2^r:ℕ):ℝ)*d < 2) :
    ((2^r:ℕ):ℝ)*d - r < (k:ℝ)*d-v k := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hm : (v k:ℝ)+1 ≤ r := by exact_mod_cast (by omega : v k + 1 ≤ r)
  rcases hl with rfl|hl
  · rw [show v k = 0 by omega];norm_num;nlinarith
  by_cases he : v k + 1 = r
  · have hq : ((2^r:ℕ):ℝ) ≤ k*2 := by
      exact_mod_cast (by rw [←he,pow_succ];gcongr;exact pow_le (by omega) : 2^r ≤ k*2)
    nlinarith
  have ht : (v k:ℝ)+2 ≤ r := by exact_mod_cast (by omega : v k + 2 ≤ r)
  nlinarith

lemma two_pow_linear (r : ℕ) : r+1 ≤ 2^r ∧ (2 ≤ r → r+1 < 2^r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ];omega

lemma dyad_upper (hk : 0 < k) (hv : r < v k) (hd : 0 < d)
    (hl : 1 ≤ ((2^r:ℕ):ℝ)*d) :
    ((2^r:ℕ):ℝ)*d - r ≤ (k:ℝ)*d-v k ∧
    (((2^r:ℕ):ℝ)*d - r = (k:ℝ)*d-v k → k = 2^(r+1) ∧ ((2^r:ℕ):ℝ)*d = 1) := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hv.le
  have hp := pow_le hk.ne'
  rw [hm,pow_add] at hp
  have hq : 2^r*(m+1) ≤ k := (Nat.mul_le_mul_left _ (two_pow_linear m).1).trans hp
  have ht : ((2^r:ℕ):ℝ)*(m+1) ≤ k := by exact_mod_cast hq
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  rw [hm,Nat.cast_add]
  have h1 := mul_le_mul_of_nonneg_right ht hd.le
  have h2 := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ (m:ℝ))
  refine ⟨by linarith,fun he => ?_⟩
  have hz : ((2^r:ℕ):ℝ)*d=1 := by
    by_contra h
    linarith [mul_lt_mul_of_pos_left (hl.lt_of_ne (Ne.symm h)) (by linarith : 0 < (m:ℝ))]
  have he' : 2^r*(m+1)=k := by
    by_contra hn
    have : ((2^r:ℕ):ℝ)*(m+1)<k := by exact_mod_cast hq.lt_of_ne hn
    linarith [mul_lt_mul_of_pos_right this hd]
  have hm1 : m=1 := by
    by_contra hn
    have := Nat.mul_lt_mul_of_pos_left ((two_pow_linear m).2 (by omega))
      (by positivity : 0 < 2^r)
    omega
  exact ⟨by rw [pow_succ,←he',hm1],hz⟩

end FH
end

noncomputable section
namespace FH
open Polynomial Finset
variable {n k r : ℕ} {x : L} {d : ℝ}

def fwd (n k : ℕ) := sb (n-k) * (n.choose k:L)
def ft (n : ℕ) (x : L) (k : ℕ) := fwd n k * x^k

lemma fwd_sum (hn : 6 ≤ n) (en : Even n) (hr : aeval x (F n) = 0) :
    ∑ k ∈ Ico 2 (n+1), ft n x k = 0 := by
  have h : ∑ k ∈ range n, ft n x (k+1) = 0 := by
    rw [←sum_range_reflect,←mul_zero 2,←root_sum hr,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hl := mem_range.mp hk
    rw [ft,show n-1-k+1=n-k by omega,fwd,Nat.choose_symm hl.le,Nat.sub_sub_self hl.le,sb]
    ring
  have hb : ft n x 1 = 0 := by
    have he : Odd (n-1) := by
      rw [Nat.odd_iff];have := Nat.even_iff.mp en;omega
    simp [ft,fwd,sb,_root_.bernoulli_eq_zero_of_odd he (by omega)]
  have ht := sum_range_add_sum_Ico (ft n x) (show 2≤n+1 by omega)
  rw [sum_range_succ' _ n,h,zero_add,sum_range_succ _ 1,hb,add_zero,sum_range_one] at ht
  exact add_left_cancel (ht.trans (add_zero _).symm)

lemma ft_bound (hn : 0 < n) (hk : 0 < k) (hx : E x d) :
    V (ft n x k) ((v n:ℝ)-v k+k*d) :=
  ((chooseBound hk.ne' hn.ne').lmul (vsb _)).mul (hx.pow k).v

lemma ft_v0 (n k : ℕ) (hx : E x d) : V (ft n x k) (k*d) :=
  (hx.v.pow k).lmul ((vsb _).mul0 (vnat _))

lemma vertex_info (en : Even n) (hr : vertex n r) :
    2 ≤ n-2^r ∧ Even (n-2^r) ∧ E (n.choose (2^r):L) ((v n:ℝ)-r) := by
  obtain ⟨ha,hb,hc⟩ := hr
  have he : Even (n-2^r) := (Nat.even_sub hc.le).mpr
    (iff_of_true en (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : r≠0))))
  refine ⟨by have := Nat.even_iff.mp he;omega,he,?_⟩
  have h := chooseExact ((show 0 < 2^r by positivity).trans hc).ne' (by positivity : 0 < 2^r)
    (Nat.pow_le_pow_right (by decide) hb)
  rwa [show v (2^r) = r from padicValNat.prime_pow _] at h

lemma ft_vertex (en : Even n) (hr : vertex n r) (hx : E x d) :
    E (ft n x (2^r)) (cost n r d) := by
  obtain ⟨hn,he,h⟩ := vertex_info en hr
  exact (h.lmul (esb hn he)).mul (hx.pow _)

lemma ft_top (n : ℕ) (hx : E x d) : E (ft n x n) (1+n*d) := by
  simpa only [ft,fwd,Nat.sub_self,sb_zero,Nat.choose_self,Nat.cast_one,mul_one]
    using e2.mul (hx.pow n)

end FH
end

noncomputable section
namespace FH
open Polynomial Finset
variable {n k r : ℕ} {x : L} {d : ℝ}

lemma ft_next (hn : 6 ≤ n) (hd : 0 < d) (hx : E x d) (hr : vertex n r)
    (hl : r=1 ∨ ((2^r:ℕ):ℝ)*d < 2) (hu : vertex n (r+1) → 1 ≤ ((2^r:ℕ):ℝ)*d)
    (hk : k ∈ Ico 2 (n+1)) (he : k ≠ 2^r) (hs : ¬S (ft n x k) (cost n r d)) :
    vertex n (r+1) ∧ k = 2^(r+1) ∧ ((2^r:ℕ):ℝ)*d = 1 := by
  obtain ⟨h2,hk'⟩ := mem_Ico.mp hk
  have hb := ft_bound (by omega : 0 < n) (by omega : 0 < k) hx
  have hw : (k:ℝ)*d-v k ≤ ((2^r:ℕ):ℝ)*d-r := by
    by_contra! h
    exact hs (hb.gt (by unfold cost;linarith))
  rcases lt_trichotomy (v k) r with hh|hh|hh
  · exact (not_lt.mpr hw (dyad_lower h2 hh hd hl)).elim
  · have hp := pow_le (by omega : k ≠ 0)
    rw [hh] at hp hw
    have h : ((2^r:ℕ):ℝ) < k := by exact_mod_cast hp.lt_of_ne he.symm
    linarith [mul_lt_mul_of_pos_right h hd]
  have hp : 2^(r+1) ≤ k := (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans
    (pow_le (by omega))
  have hm : ((2^r:ℕ):ℝ) < k := by
    exact_mod_cast ((Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self r)).trans_le hp)
  have hmd := mul_lt_mul_of_pos_right hm hd
  obtain ⟨ha,hb',hc⟩ := hr
  have ht : r < v n := by
    by_contra! h
    exact hs ((ft_v0 n k hx).gt (by unfold cost;rw [show v n=r by omega];linarith))
  have hv : vertex n (r+1) := by
    refine ⟨by omega,ht,?_⟩
    by_contra! h
    have hp' : 2^v n ≤ 2^(r+1) := (pow_le (by omega : n≠0)).trans h
    have hf := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hp'
    have hk0 : k=n := by omega
    subst k
    exact hs ((ft_top n hx).v.gt (by
      unfold cost
      rw [show v n=r+1 by omega,Nat.cast_add,Nat.cast_one]
      linarith))
  have hz := dyad_upper (by omega : 0 < k) hh hd (hu hv)
  exact ⟨hv,hz.2 (le_antisymm hz.1 hw)⟩

lemma inner_shape (hn : 6 ≤ n) (en : Even n) (hd : 0 < d) (hx : E x d)
    (hr : aeval x (F n) = 0) :
    ∃ r, vertex n r ∧ vertex n (r+1) ∧ d = 1/((2^r:ℕ):ℝ) ∧
      S (ft n x (2^r) + ft n x (2^(r+1))) (cost n r d) := by
  obtain ⟨r,hv,hl,hu⟩ := pivot hn en d
  have hp : 2^r ∈ Ico 2 (n+1) := mem_Ico.mpr
    ⟨le_self_pow₀ (by decide) (by have := hv.1;omega),Nat.lt_succ_of_lt hv.2.2⟩
  have he := fwd_sum hn en hr
  have hex : ∃ k ∈ (Ico 2 (n+1)).erase (2^r), ¬S (ft n x k) (cost n r d) := by
    by_contra! hh
    have h := E.sum hp (ft_vertex en hv hx) (fun i hi hne => hh _ (mem_erase.mpr ⟨hne,hi⟩))
    exact h.ne he
  obtain ⟨k,hk,hs⟩ := hex
  obtain ⟨hne,hk'⟩ := mem_erase.mp hk
  obtain ⟨ht,rfl,hq⟩ := ft_next hn hd hx hv hl hu hk' hne hs
  refine ⟨r,hv,ht,(eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans hq),?_⟩
  have hm : S (∑ i ∈ ((Ico 2 (n+1)).erase (2^r)).erase (2^(r+1)), ft n x i)
      (cost n r d) := by
    apply S.sum
    intro i hi
    obtain ⟨h1,hi⟩ := mem_erase.mp hi
    obtain ⟨h2,hi⟩ := mem_erase.mp hi
    exact Classical.byContradiction fun h => h1 (ft_next hn hd hx hv hl hu hi h2 h).2.1
  rw [sum_erase_eq_sub hk,sum_erase_eq_sub hp,he,zero_sub,sub_eq_add_neg,←neg_add] at hm
  simpa using hm.neg

end FH
end

noncomputable section
namespace FH
open Polynomial Finset
variable {n k r : ℕ} {x : L} {d : ℝ}

lemma two_pow (i : ℕ) : E ((2:L)^i) (i:ℝ) := by simpa using e2.pow i
lemma odd_close (h : Odd k) : V ((k:L)-1) 1 := by
  obtain ⟨m,rfl⟩ := h
  push_cast
  rw [add_sub_cancel_right]
  exact e2.v.mul0 (vnat m)

lemma digit_nat (h : E (k:L) (r:ℝ)) : V ((k:L)-2^r) ((r:ℝ)+1) := by
  have hk : k ≠ 0 := by exact_mod_cast h.ne
  have hv : v k=r := by exact_mod_cast (enat hk).eq h
  obtain ⟨m,hm,ho⟩ := split2 hk
  rw [hv] at hm
  rw [hm,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,←mul_sub_one]
  exact (two_pow r).v.mul (odd_close ho)

lemma ft_approx (en : Even n) (hr : vertex n r) (hx : E x d) :
    S (ft n x (2^r)-2^(v n-r)*x^(2^r)) (cost n r d) := by
  obtain ⟨ha,hb,hc⟩ := vertex_info en hr
  rw [←Nat.cast_sub hr.2.1] at hc
  have hv := digit_nat hc
  have hu := ((sb_all _).2 ha hb).mul hc.v
  rw [add_comm] at hu
  have hw := hu.add hv
  rw [sub_mul,one_mul,sub_add_sub_cancel] at hw
  rw [ft,fwd,←sub_mul]
  exact (hw.mul (hx.pow _).v).gt (by unfold cost;rw [Nat.cast_sub hr.2.1];linarith)

lemma inner_lead (en : Even n) (hr : vertex n r) (hr' : vertex n (r+1)) (hx : E x d)
    (hq : ((2^r:ℕ):ℝ)*d=1) (hs : S (ft n x (2^r)+ft n x (2^(r+1))) (cost n r d)) :
    S (x^(2^r)+2) 1 := by
  have ha := ft_approx en hr hx
  have hb := ft_approx en hr' hx
  rw [show cost n (r+1) d=cost n r d by
    unfold cost
    rw [pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    linarith] at hb
  have hh := hs.sub (ha.add hb)
  have hv := hr'.2.1
  have hm : S (2^(v n-(r+1))*x^(2^r)*(x^(2^r)+2)) (cost n r d) := by
    convert! hh using 1
    rw [show v n-r = v n-(r+1)+1 by omega,pow_succ (2:L),pow_succ 2 r,
      pow_mul]
    ring
  have he := (two_pow (v n-(r+1))).mul (hx.pow (2^r))
  have hh' := hm.div he
  rw [mul_div_cancel_left₀ _ he.ne] at hh'
  exact hh'.mono (by unfold cost;rw [Nat.cast_sub hv,Nat.cast_add,Nat.cast_one];linarith)

end FH
end

noncomputable section
namespace FH
open Polynomial Finset
variable {n k r : ℕ} {x : L} {d : ℝ}

def smallR (n : ℕ) (x : L) := (T n x - wb n) / LL n 1

lemma T_error (hn : 0 < n) (hd : 0 < d) (hd' : d ≤ 1/2) (hx : E x d) :
    V (T n x - wb n - x^n) (n*d+v n-2*d) := by
  have he : T n x - wb n = ∑ i ∈ range n, Tc n i * x^(n-i) := by
    rw [T,sum_range_succ]
    simp [Tc]
  rw [he,←sum_erase_add _ _ (mem_range.mpr hn),tc_zero,one_mul,Nat.sub_zero,
    add_sub_cancel_right]
  apply V.sum
  intro i hi
  obtain ⟨h0,hi⟩ := mem_erase.mp hi
  have hil := (mem_range.mp hi).le
  apply ((vtc' hn.ne' h0).mul (hx.v.pow _)).mono
  rw [Nat.cast_sub hil]
  by_cases e : i=1
  · subst i
    rw [show v 1 = 0 by simp [v],Nat.cast_zero,Nat.cast_one]
    linarith
  have h2 : (2:ℝ) ≤ i := by exact_mod_cast (by omega : 2 ≤ i)
  have h3 : (2:ℝ)*v i ≤ i := by exact_mod_cast v_half h0
  nlinarith

lemma smallR_error (hn : 0 < n) (en : Even n) (hd : 0 < d) (hd' : d ≤ 1/2) (hx : E x d) :
    V (smallR n x - x^n) (n*d+v n-2*d) := by
  have he := LL_exact hn.ne' en v1
  have hf : V (LL n 1 - 1) (v n:ℝ) := by
    rw [LL_fp hn.ne',add_sub_cancel_left]
    exact (enat hn.ne').v.mul0 (fp_v en v1)
  have hg := (T_error hn hd hd' hx).sub (((hx.v.pow n).mul hf).mono (by linarith))
  rw [smallR,div_sub' he.ne]
  convert! hg.div0 he using 2
  ring

lemma smallR_val (hn : 0 < n) (en : Even n) (hv : 2 ≤ v n)
    (hd : 0 < d) (hd' : d ≤ 1/2) (hx : E x d) : E (smallR n x) (n*d) :=
  (hx.pow n).congr ((smallR_error hn en hd hd' hx).gt (by
    have : (2:ℝ) ≤ v n := by exact_mod_cast hv
    linarith))

lemma smallR_eq (hn : 0 < n) (en : Even n) (hx : S x 0) (hr : aeval x (F n) = 0) :
    (1+x)^n * LL n (1+x)⁻¹ = 1*LL n 1*(1-smallR n x) := by
  have hu := e1.add hx
  rw [f_root,add_comm x,T_unit _ hu.ne,←raabe_zero,T_zero,T_one] at hr
  rw [one_mul,smallR,mul_sub,mul_one,mul_div_cancel₀ _ (LL_exact hn.ne' en v1).ne]
  linear_combination hr

lemma smallR_cross {j l : ℕ} (hj : 6 ≤ j) (hl : j < l) (ej : Even j) (el : Even l)
    (hd : 0 < d) (hd' : d ≤ 1/2) (hx : E x d) (rj : aeval x (F j) = 0)
    (rl : aeval x (F l) = 0) (hv : 2 ≤ v l) :
    E (tail j l (smallR l x)-tail l j (smallR j x)) ((v (l-j):ℝ)-1+2*d) := by
  have ht := hx.v.gt hd
  have hu := e1.add ht
  have he : E (1-(1+x)⁻¹) (0+d) := by
    rw [zero_add,show 1-(1+x)⁻¹=x/(1+x) by rw [←one_div,sub_div' hu.ne];ring]
    exact hx.div0 hu
  have hs : S (1+(1+x)⁻¹) 0 := by
    rw [show 1+(1+x)⁻¹=2-(1-(1+x)⁻¹) by ring]
    exact (e2.v.gt (by norm_num)).sub (he.v.gt (by linarith))
  have hlt := smallR_val (by omega : 0 < l) el hv hd hd' hx
  have hc := cross (by omega : 2 ≤ j) hl ej el le_rfl (by linarith : d < 1)
    ⟨v1,hu.i0.v,he.v⟩ he hs (smallR_eq (by omega : 0 < j) ej ht rj)
    (smallR_eq (by omega : 0 < l) el ht rl) (one_pow _) (one_pow _)
    (hlt.v.gt (by have : (0:ℝ)<l := by exact_mod_cast (by omega : 0 < l)
                  positivity))
  simpa only [zero_add] using hc

end FH
end

noncomputable section
namespace FH
variable {j l n r s : ℕ}

def InSmall (j s : ℕ) : Prop :=
  2 ≤ v j ∧ ((j=12 ∧ s=4) ∨ (j=16 ∧ s=4) ∨ (j=20 ∧ s=8) ∨ (j=24 ∧ s=9))

lemma four_le_pow {m : ℕ} (h : 4 ≤ m) : 4*m ≤ 2^m := by
  induction m,h using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ];omega

lemma v_quarter (h : 12 ≤ n) : 4*v n ≤ n := by
  rcases le_or_gt 4 (v n) with hv|hv
  · exact (four_le_pow hv).trans (pow_le (by omega))
  omega

lemma four_dvd (h : 2 ≤ v n) : 4 ∣ n :=
  (pow_dvd_pow (2:ℕ) h).trans pow_padicValNat_dvd

lemma in_arith (hj : 6 ≤ j) (ha : 2 ≤ v j) (hs : 2^s < 63*j) (hh : 2 ≤ s) (he : s+v j = j/2) :
    InSmall j s := by
  obtain ⟨d,hd,⟨k,hk⟩⟩ := split2 (by omega : j ≠ 0)
  rw [hk] at hd
  have h : j < 64 := by
    by_contra! h
    have := v_quarter (by omega : 12 ≤ j)
    exact (gap_small hs (by omega)).not_ge h
  have hu := ceil_s hs h
  have hm : v j < 6 := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp
    ((pow_le (by omega : j ≠ 0)).trans_lt h)
  have hl (m : ℕ) (h : m ≤ s) := (Nat.pow_le_pow_right (by decide : 0<2) h).trans_lt hs
  have hd4 := four_dvd ha
  have ht : s<11 := by
    by_contra! h'
    have hh' := hl 11 h'
    norm_num at hh'
    omega
  refine ⟨ha,?_⟩
  rcases (by omega : v j=2 ∨ v j=3 ∨ v j=4 ∨ v j=5) with a|a|a|a <;> rw [a] at hd <;> norm_num at hd <;> omega

lemma inner_two (hj : 6 ≤ j) (hl : j < l) (hl' : l < 64*j) (ha : 2 ≤ v j) (hc : 2 ≤ v l)
    (h : ((l/2:ℕ)-(v l:ℝ)=(j/2:ℕ)-(v j:ℝ) ∧ (l/2:ℕ)-(v l:ℝ) ≤ v (l-j)) ∨
         ((l/2:ℕ)-(v l:ℝ)=v (l-j) ∧ (l/2:ℕ)-(v l:ℝ) ≤ (j/2:ℕ)-(v j:ℝ)) ∨
         ((j/2:ℕ)-(v j:ℝ)=v (l-j) ∧ (j/2:ℕ)-(v j:ℝ) ≤ (l/2:ℕ)-(v l:ℝ))) :
    InSmall j (v (l-j)) := by
  have hj4 := four_dvd ha
  have hl4 := four_dvd hc
  have hv : (l/2:ℕ)-(v l:ℝ) > (j/2:ℕ)-(v j:ℝ) ∨ (l/2:ℕ)-(v l:ℝ) > v (l-j) := by
    rcases le_or_gt (v l) (v j) with hh|hh
    · left
      linarith [show ((j/2:ℕ):ℝ) < (l/2:ℕ) by exact_mod_cast (show j/2 < l/2 by omega),show (v l:ℝ) ≤ v j by exact_mod_cast hh]
    · right
      rw [gap_diff (by omega) hl hh]
      have := v_quarter (by omega : 12 ≤ l)
      have : (v j:ℝ)+v l < (l/2:ℕ) := by exact_mod_cast (by omega : v j+v l<l/2)
      linarith
  have h4 : 2 ≤ v (l-j) := by
    exact_mod_cast (enat (by omega : l-j≠0)).le (evDvd (a:=2) (Nat.dvd_sub hl4 hj4))
  apply in_arith hj ha (gap_lt hl hl') h4
  exact_mod_cast (show (v (l-j):ℝ)+v j=(j/2:ℕ) by rcases h with h|h|h <;> rcases hv with h'|h' <;> linarith)

end FH
end

noncomputable section
namespace FH
open Polynomial Finset
variable {n k r : ℕ} {x : L} {d : ℝ}

lemma lift_pow (hn : 0 < n) (hd : 1 < d) (hx : E (x-1) d) :
    E (x^n-1) (d+v n) := by
  have hb : S (bp (x-1) n 1 n - 1) 0 := by
    rw [bp,←sum_erase_add _ _ (mem_range.mpr hn),bin0,one_pow,mul_one,add_sub_cancel_right]
    apply S.sum
    intro i hi
    have hi' : (0:ℝ) < i := by exact_mod_cast (show 0 < i by have := (mem_erase.mp hi).1;omega)
    rw [one_pow,mul_one,bin,fall_cast hn.ne']
    exact (((hx.v.pow i).mul0 (vnat _)).div (efac i)).gt
      (by linarith [fac_val i,mul_lt_mul_of_pos_left hd hi'])
  have he := bin_power (x-1) 1 hn le_rfl
  rw [mul_one,add_sub_cancel] at he
  rw [he,add_sub_cancel_left]
  exact (hx.mul (enat hn.ne')).mul0 (e1.congr hb)

lemma lift_back (hn : 0 < n) (hx : S (x-1) 1) (h : S (x^n-1) (d+v n)) :
    S (x-1) d := by
  by_cases he : x-1=0
  · rw [he];exact S.zero _
  obtain ⟨a,ha⟩ := wt_exists he
  exact ha.v.gt (by linarith [(lift_pow hn (ha.lt hx) ha).lt h])

lemma accum (_hn : 0 < n) (hd : 0 < d) (hx : E x d) :
    S ((1+x)^(2^n)-1-x^(2^n)) 1 := by
  rw [add_comm,add_pow,sum_range_succ,Nat.choose_self,Nat.sub_self,one_pow,
    Nat.cast_one,mul_one,mul_one,add_sub_right_comm,add_sub_cancel_right]
  rw [←sum_erase_add _ _ (mem_range.mpr (by positivity : 0 < 2^n)),Nat.choose_zero_right,
    Nat.cast_one,pow_zero,one_pow,one_mul,one_mul,add_sub_cancel_right]
  apply S.sum
  intro i hi
  obtain ⟨h0,hk⟩ := mem_erase.mp hi
  have hi' : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hb := evenV (choose_small (by positivity : 2^n ≠ 0) (by omega : 0 < i)
    (by rw [show v (2^n)=n from padicValNat.prime_pow _];exact mem_range.mp hk))
  rw [one_pow,mul_one]
  exact ((hx.v.pow i).mul hb).gt (by nlinarith)

lemma deep_pow (hn : 6 ≤ n) (en : Even n) (hr : 3 ≤ r) (hv : r < v n)
    (hb : 3+v (n/2^r) < n/2^r) (hd : 0 < d) (hd' : d ≤ 1/2) (hq : ((2^r:ℕ):ℝ)*d=1)
    (hx : E x d) (hs : S (x^(2^r)+2) 1) (hz : aeval x (F n) = 0) :
    S ((1+x)^(2^r)+1) 3 := by
  obtain ⟨hm,ha⟩ := split_dyadic (by omega : 0 < n) hv.le
  have hu := e1.add (hx.v.gt hd)
  have he : E (1-(1+x)⁻¹) (0+d) := by
    rw [zero_add,show 1-(1+x)⁻¹=x/(1+x) by rw [←one_div,sub_div' hu.ne];ring]
    exact hx.div0 hu
  have hf := (fp_pair en (d:=d) (a:=0) ⟨v1,hu.i0.v,he.v⟩ le_rfl).sub
  have ht := (enat (by omega : n ≠ 0)).v.mul hf
  have hc : V (LL n 1-LL n (1+x)⁻¹) ((v n:ℝ)+(0+d)) := by
    rw [LL_fp (by omega : n≠0),LL_fp (by omega : n≠0),add_sub_add_left_eq_sub,←mul_sub]
    exact ht
  have hn' : (n:ℝ)*d=(n/2^r:ℕ) := by
    conv_lhs => lhs;rw [hm,Nat.cast_mul]
    rw [mul_right_comm,hq,one_mul]
  have hg := smallR_val (by omega : 0 < n) en (by omega) hd hd' hx
  have hw : (3:ℝ)+v (n/2^r)<v n+d := by
    have : 3+v (n/2^r) ≤ v n := by omega
    linarith [show (3:ℝ)+v (n/2^r) ≤ v n by exact_mod_cast this]
  have hh := (hc.gt (show (3:ℝ)+v (n/2^r) < _ by linarith)).sub
    ((hg.v.gt (by rw [hn'];exact_mod_cast hb)).lmul (LL_exact (by omega) en v1).v)
  have hp : S (((1+x)^n-1)*LL n (1+x)⁻¹) (3+v (n/2^r)) := by
    rw [sub_mul,one_mul,smallR_eq (by omega) en (hx.v.gt hd) hz]
    convert! hh using 1
    ring
  have hj := LL_exact (by omega : n ≠ 0) en hu.i0.v
  have hj' := hp.div hj
  rw [mul_div_cancel_right₀ _ hj.ne,sub_zero] at hj'
  have hi : S (-((1+x)^(2^r))-1) 1 := by
    convert! ((accum (by omega : 0 < r) hd hx).add hs).neg using 1
    ring
  have he' : Even (n/2^r) := by
    have hg : 1 ≤ v (n/2^r) := by omega
    exact even_iff_two_dvd.mpr ((dvd_pow_self 2 (by omega : v (n/2^r)≠0)).trans pow_padicValNat_dvd)
  have hneg := lift_back (n:=n/2^r) (d:=3) (by omega) hi (by
    rw [he'.neg_pow,←pow_mul,←hm];exact hj')
  convert! hneg.neg using 1
  ring

end FH
end

noncomputable section
namespace FH
variable {x : L} {r : ℕ} {d : ℝ}

lemma etwo_num (n k : ℕ) (hn : 0 < n) (hv : v n=k) : E (n:L) (k:ℝ) := by
  rw [←hv]
  exact enat hn.ne'

lemma quarter (hx : E x (1/4)) (hg : S ((1+x)^4+1) 3) :
    E (x^8+4) (9/2) := by
  have h8 : E (8:L) 3 := by simpa using etwo_num 8 3 (by decide) (by decide +kernel)
  have h4 : E (4:L) 2 := by simpa using etwo_num 4 2 (by decide) (by decide +kernel)
  have h24 : E (24:L) 3 := by simpa using etwo_num 24 3 (by decide) (by decide +kernel)
  have h32 : E (32:L) 5 := by simpa using etwo_num 32 5 (by decide) (by decide +kernel)
  have h48 : E (48:L) 4 := by simpa using etwo_num 48 4 (by decide) (by decide +kernel)
  have h144 : E (144:L) 4 := by simpa using etwo_num 144 4 (by decide) (by decide +kernel)
  have h96 : E (96:L) 5 := by simpa using etwo_num 96 5 (by decide) (by decide +kernel)
  have h64 : E (64:L) 6 := by simpa using etwo_num 64 6 (by decide) (by decide +kernel)
  have hq : V (((1+x)^4+1)-8*x^3+4*x^2-24*x+32) (5/2) :=
    ((((hg.v.mono (by norm_num)).sub ((h8.mul (hx.pow 3)).v.mono (by norm_num))).add
      ((h4.mul (hx.pow 2)).v.mono (by norm_num))).sub ((h24.mul hx).v.mono
      (by norm_num))).add (h32.v.mono (by norm_num))
  have hh := ((((hg.mul hq).mono (show 9/2 ≤ (3:ℝ)+5/2 by norm_num)).sub
    ((h48.mul (hx.pow 3)).v.gt (by norm_num))).sub
    ((h96.mul hx).v.gt (by norm_num))).sub (h64.v.gt (by norm_num))
  apply ((h144.mul (hx.pow 2)).neg.cast (by norm_num : (4:ℝ)+↑(2:ℕ)*(1/4)=9/2)).congr
  convert! hh using 1
  ring

lemma double_lift (hr : 3 ≤ r) (hd : 0 < d) (hd' : d ≤ 1/8) (hx : E x d) :
    S ((1+2/x)^(2^r)-1) (5/2) := by
  have he := e2.div hx
  have hu : E ((1+2/x)^2-1) (1-d+(1-d)) := by
    rw [show (1+2/x)^2-1 = (2/x)*(2/x)+2*(2/x) by ring]
    exact (he.mul he).add ((e2.mul he).v.gt (by linarith))
  have hh := lift_pow (by positivity : 0 < 2^(r-1)) (by linarith : 1 < 1-d+(1-d)) hu
  rw [show v (2^(r-1)) = r-1 from padicValNat.prime_pow _,←pow_mul,←pow_succ',
    Nat.sub_add_cancel (by omega)] at hh
  exact hh.v.gt (by
    have : (2:ℝ) ≤ ↑(r-1:ℕ) := by exact_mod_cast (by omega : 2 ≤ r-1)
    linarith)

lemma descend_four (hr : 2 ≤ r) (hd : 0 < d) (hx : E x d) (hq : ((2^r:ℕ):ℝ)*d=1)
    (hg : S ((1+x)^(2^r)+1) 3) : E ((x^(2^r))^2+4) (9/2) := by
  induction r,hr using Nat.le_induction generalizing d x with
  | base =>
    norm_num at hq hg ⊢
    rw [←pow_mul]
    exact quarter (hx.cast (by linarith)) hg
  | succ r hr ih =>
    have hd' : d ≤ 1/8 := by
      have hh : (8:ℝ) ≤ ((2^(r+1):ℕ):ℝ) := by
        exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3 ≤ r+1))
      nlinarith
    have hy := hx.mul (hx.congr (by simpa using (e2.v.gt (by linarith : d < 1)) :
      S (2+x-x) d))
    have hq' : ((2^r:ℕ):ℝ)*(d+d)=1 := by rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat] at hq;linarith
    have hg' : S ((1+x*(2+x))^(2^r)+1) 3 := by
      rw [show 1+x*(2+x)=(1+x)^2 by ring,←pow_mul,←pow_succ'];exact hg
    have ht := ih (by linarith) hy hq' hg'
    apply ht.congr
    have he := double_lift (by omega : 3 ≤ r+1) hd hd' hx
    have hp := ((hx.pow _).cast hq).v.pow 2
    have he' := (he.mul hp).neg.mono (show (9:ℝ)/2 ≤ 5/2+↑(2:ℕ)*1 by norm_num)
    rw [show x*(2+x) = x^2*(1+2/x) by field_simp [hx.ne];ring,
      mul_pow,←pow_mul x 2,←pow_succ',mul_pow,←pow_mul (1+2/x),←pow_succ]
    convert! he' using 1
    ring

end FH
end

noncomputable section
namespace FH
variable {x y z : L} {j l n r a b c s t : ℕ} {d : ℝ}

lemma frac_ne (m n : ℕ) (hu : 0 < d) (hu' : d < 1) : (m:ℝ)+d ≠ (n:ℝ) := by
  intro h
  have hm : m<n := by exact_mod_cast (show (m:ℝ)<n by linarith)
  have hh : (m:ℝ)+1≤n := by exact_mod_cast hm
  linarith

lemma frac_ne' (m k n i : ℕ) (hu : 0 < d) (hu' : d < 1) :
    (m:ℝ)-k+d ≠ (n:ℝ)-i := by
  intro h
  apply frac_ne (m+i) (n+k) hu hu'
  push_cast
  linarith

lemma fractional (hd : 0 < d) (hd' : d ≤ 1/8) (q : ℤ) (hy : E y ((b:ℝ)-(a+c)))
    (hx : E x ((s:ℝ)-1+2*d)) (he : E (x-y*q) ((b:ℝ)-a+t+3/2)) : False := by
  have h1 : (s:ℝ)-1+2*d ≠ (b:ℝ)-a+t+3/2 := by
    intro h
    apply frac_ne (b+t+2) (s+a) (show 0 < (1:ℝ)/2-2*d by linarith) (by linarith)
    push_cast
    linarith
  have hq : q ≠ 0 := by
    intro h
    rw [h,Int.cast_zero,mul_zero,sub_zero] at he
    exact h1 (hx.eq he)
  obtain ⟨k,hk⟩ : ∃ k : ℕ, E (q:L) (k:ℝ) := by
    cases q with
    | ofNat i => exact ⟨v i,by simpa using enat (by simpa using hq : i≠0)⟩
    | negSucc i => exact ⟨v (i+1),by simpa using (enat (Nat.succ_ne_zero i)).neg⟩
  have hm := hy.mul hk
  have h2 : (s:ℝ)-1+2*d ≠ (b:ℝ)-(a+c)+k := by
    intro h
    apply frac_ne' s 1 (b+k) (a+c) (show 0 < 2*d by positivity) (by linarith)
    push_cast
    linarith
  have h3 : (b:ℝ)-a+t+3/2 ≠ (b:ℝ)-(a+c)+k := by
    intro h
    apply frac_ne (t+c+1) k (show (0:ℝ)<1/2 by norm_num) (by norm_num)
    push_cast
    linarith
  rcases E.minimum hx hm he with h|h|h
  · exact h2 h.1
  · exact h1 h.1
  · exact h3 h.1.symm

lemma tie_needed (hd : 0 < d) (hd' : d ≤ 1/4)
    (hx : E x ((b:ℝ)-a)) (hy : E y ((c:ℝ)-t))
    (he : E (x-y) ((s:ℝ)-1+2*d)) : b+t = c+a ∧ (b:ℝ)-a ≤ (s:ℝ)-1+2*d := by
  rcases E.minimum hx hy he with h|h|h
  · exact ⟨by exact_mod_cast (show (b:ℝ)+t=c+a by linarith [h.1]),h.2⟩
  · exact (frac_ne' s 1 b a (show 0<2*d by positivity) (by linarith)
      (by push_cast;linarith [h.1])).elim
  · exact (frac_ne' s 1 c t (show 0<2*d by positivity) (by linarith)
      (by push_cast;linarith [h.1])).elim

end FH
end

noncomputable section
namespace FH
open Polynomial
variable {j l n m r b B : ℕ} {x : L} {d : ℝ}

lemma tie_size (hb : 0 < b) (hB : b < B) (hv : 1 ≤ v b)
    (hg : B+v b=b+v B) : v (B-b) = v b ∧ 2*v b+4 ≤ b := by
  have ht := gap_diff hb hB (by omega : v b < v B)
  refine ⟨ht,?_⟩
  have hp := pow_le (by omega : B-b≠0)
  rw [ht] at hp
  have hh := pow_le (by omega : B≠0)
  have h2 : 2 ≤ 2^v b := le_self_pow₀ (by decide) (by omega)
  by_cases h : 4 ≤ v B
  · have := four_le_pow h
    omega
  have : v B=3 := by omega
  rw [this] at hh
  norm_num at hh
  omega

lemma tie_power (hr : 2 ≤ r) (hd : 0 < d) (hx : E x d) (hq : ((2^r:ℕ):ℝ)*d=1)
    (hg : S ((1+x)^(2^r)+1) 3) (hm : 0 < m) (ht : 1 ≤ v m) :
    E (x^(2^r*m)-2^m*(-1)^(m/2)) ((m:ℝ)+v m+3/2) := by
  have ha : E ((-(x^(2^r))^2/4)-1) (5/2) := by
    rw [show (-(x^(2^r))^2/4)-1 = -((x^(2^r))^2+4)/4 by ring]
    have h4 : E (4:L) 2 := by simpa using etwo_num 4 2 (by decide) (by decide +kernel)
    exact ((descend_four hr hd hx hq hg).neg.div h4).cast (by norm_num)
  obtain ⟨he,hv⟩ := split_dyadic hm ht
  rw [pow_one] at he hv
  have hp := lift_pow (by omega : 0 < m/2) (by norm_num : (1:ℝ)<5/2) ha
  have hk : E (((-1:L)^(m/2))*2^m) (m:ℝ) := (two_pow m).lmul (e1.neg.p0 _)
  have hh := hk.mul hp
  have hu : ((m:ℝ)+(5/2+v (m/2))) = (m:ℝ)+v m+3/2 := by
    linarith [show (v (m/2):ℝ)+1=v m by exact_mod_cast hv]
  apply E.cast _ hu
  convert! hh using 1
  rw [mul_sub,mul_one,mul_right_comm,←mul_pow,
    show (-1:L)*(-(x^(2^r))^2/4)=(x^(2^r))^2/2^2 by ring,div_pow,←pow_mul (x^(2^r)) 2,←pow_mul (2:L) 2,
    ←he,div_mul_cancel₀ _ (by norm_num : (2:L)^m ≠ 0),pow_mul,mul_comm ((-1:L)^(m/2))]

lemma normalized (hn : 0 < n) (en : Even n) (hv : 2 ≤ v n)
    (hm : 0 < m) (em : Even m) (hd : 0 < d) (hd' : d ≤ 1/8) (hx : E x d)
    (he : (n:ℝ)*d=(b:ℕ)) {t : ℕ} (ha : t+3 ≤ v n) (hb : t+3 ≤ b) :
    S (tail m n (smallR n x)-x^n/n) ((b:ℝ)-v n+t+3/2) := by
  have h1 : (t:ℝ)+3≤v n := by exact_mod_cast ha
  have h2 : (t:ℝ)+3≤b := by exact_mod_cast hb
  have h3 := smallR_val hn en hv hd (by linarith) hx
  rw [he] at h3
  have h4 := tail_error hm em hn h3 (by linarith [Nat.cast_nonneg (α:=ℝ) t])
  have h5 := (smallR_error hn en hd (by linarith) hx).div (enat hn.ne')
  rw [sub_div,he] at h5
  exact (h4.gt (by linarith)).trans (h5.gt (by linarith))

end FH
end

noncomputable section
namespace FH
open Polynomial
variable {j l r b B : ℕ} {x : L} {d : ℝ}

lemma tie_cancel (hj : 6 ≤ j) (hl : j < l) (ej : Even j) (el : Even l)
    (hr : 3 ≤ r) (hd : 0 < d) (hd' : d ≤ 1/8) (hx : E x d) (hq : ((2^r:ℕ):ℝ)*d=1)
    (hg : S ((1+x)^(2^r)+1) 3) (hj' : (j:ℝ)*d=b) (hl' : (l:ℝ)*d=B)
    (hvj : v b+r=v j) (hvl : v B+r=v l) (ht : 1 ≤ v b)
    (hb : 2*v b+4 ≤ b) (hB : b < B) (hδ : v (B-b) = v b) (hm : B+v j=b+v l)
    (he : E (tail j l (smallR l x)-tail l j (smallR j x)) ((v (l-j):ℝ)-1+2*d)) : False := by
  have hj0 : 0 < j := by omega
  have hl0 : 0 < l := by omega
  have hδ' : ((B:ℝ)-v l) = (b:ℝ)-v j := by
    linarith [show (B:ℝ)+v j=b+v l by exact_mod_cast hm]
  have hj₁ := normalized hj0 ej (by omega) hl0 el hd hd' hx hj' (t:=v b) (by omega) (by omega)
  have hl₁ := normalized hl0 el (by omega) hj0 ej hd hd' hx hl' (t:=v b) (by omega) (by omega)
  rw [hδ'] at hl₁
  have hh := hl₁.sub hj₁
  rw [sub_sub_sub_comm] at hh
  let m := B-b
  let z : ℤ := (j:ℤ)*2^m*(-1)^(m/2)-l
  let y := x^j/((j:L)*l)
  have hy : E y ((b:ℝ)-(v j+v l)) :=
    ((hx.pow j).cast hj').div ((enat hj0.ne').mul (enat hl0.ne'))
  refine fractional (t:=v b) hd hd' z hy he ?_
  have hp := tie_power (by omega : 2 ≤ r) hd hx hq hg (by unfold m;omega : 0 < m)
    (by unfold m;omega)
  have hδ0 : v m=v b := hδ
  rw [hδ0] at hp
  have hδ1 : (m:ℝ)+v j=v l := by exact_mod_cast (show m+v j=v l by unfold m;omega)
  have ht₁ : E (x^l/l-x^j/j-y*z) ((b:ℝ)-v j+v b+3/2) := by
    have hl₂ : l=j+2^r*m := by
      have h₁ : (m:ℝ) = (B:ℝ)-b := Nat.cast_sub hB.le
      have : (l:ℝ)*d=↑(j+2^r*m:ℕ)*d := by
        rw [Nat.cast_add,Nat.cast_mul]
        linear_combination hl' - hj' - h₁ - (m:ℝ)*hq
      exact_mod_cast mul_right_cancel₀ hd.ne' this
    have hw := (hy.mul (enat hj0.ne')).mul hp
    apply E.cast _ (by linarith : (b:ℝ)-(v j+v l)+v j+(m+v b+3/2)=(b:ℝ)-v j+v b+3/2)
    convert! hw using 1
    unfold y z
    push_cast
    rw [show x^l=x^j*x^(2^r*m) by rw [←pow_add,←hl₂]]
    field_simp [(enat hj0.ne').ne,(enat hl0.ne').ne]
    ring
  apply ht₁.congr
  rw [sub_sub_sub_cancel_right]
  exact hh

end FH
end

noncomputable section
namespace FH
open Polynomial
variable {j l n r : ℕ} {x : L} {d : ℝ}

lemma vert_large (hv : vertex n (r+1)) (hd : 0 < d) (hq : ((2^r:ℕ):ℝ)*d=1) :
    1 < n*d := by
  have ht : 2^r < n := (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self r)).trans hv.2.2
  rw [←hq]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast ht) hd

lemma inn_case (hj : 6 ≤ j) (hl : j < l) (ej : Even j) (el : Even l) (hl' : l < 64*j)
    (hx0 : x ≠ 0) (hs : S x 0) (rj : aeval x (F j) = 0) (rl : aeval x (F l) = 0) :
    InSmall j (v (l-j)) ∧ E x (1/2) := by
  obtain ⟨d,hd,hx⟩ := wt_pos hx0 hs
  obtain ⟨r,hr,hvj,hdq,he⟩ := inner_shape hj ej hd hx rj
  obtain ⟨r',_,hvl,hdq',_⟩ := inner_shape (by omega) el hd hx rl
  have heq := slope_eq (hdq.symm.trans hdq')
  subst r'
  have hr0 := hr.1
  have ha := hvj.2.1
  have hc := hvl.2.1
  have hd' : d ≤ 1/2 := by
    rw [hdq]
    exact one_div_le_one_div_of_le (by norm_num) (by
      exact_mod_cast (le_self_pow₀ (by decide : (1:ℕ)≤2) (by omega : r≠0)))
  have hq : ((2^r:ℕ):ℝ)*d=1 := by rw [hdq,mul_one_div_cancel (by positivity)]
  have ht := smallR_cross hj hl ej el hd hd' hx rj rl (by omega)
  have hj0 : 0 < j := by omega
  have hl0 : 0 < l := by omega
  have hbj := tail_val hl0 el hj0 (smallR_val hj0 ej (by omega) hd hd' hx)
    (vert_large hvj hd hq)
  have hbl := tail_val hj0 ej hl0 (smallR_val hl0 el (by omega) hd hd' hx)
    (vert_large hvl hd hq)
  have hj' := ratio_val hj0 hr.2.1
  have hl'' := ratio_val hl0 (show r ≤ v l by omega)
  rw [←hdq] at hj' hl''
  rw [hj'] at hbj
  rw [hl''] at hbl
  by_cases h : r=1
  · subst r
    norm_num at hdq hbj hbl
    rw [show (v (l-j):ℝ)-1+2*d=v (l-j) by linarith] at ht
    exact ⟨inner_two hj hl hl' (by omega) (by omega) (E.minimum hbl hbj ht),hx.cast hdq⟩
  have h4 : d ≤ 1/4 := by
    rw [hdq]
    exact one_div_le_one_div_of_le (by norm_num) (by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤r))
  obtain ⟨hm,hs'⟩ := tie_needed hd h4 hbl hbj ht
  let b := j/2^r
  let B := l/2^r
  have hvj' : v b+r=v j := (split_dyadic hj0 hr.2.1).2
  have hvl' : v B+r=v l := (split_dyadic hl0 (by omega : r ≤ v l)).2
  have hB : b < B := by
    exact_mod_cast (show (b:ℝ)<B by rw [←hj',←hl''];exact mul_lt_mul_of_pos_right (by exact_mod_cast hl) hd)
  change B+v j=b+v l at hm
  have hb : 0 < b := by
    exact_mod_cast (show (0:ℝ)<b by rw [←hj'];positivity)
  obtain ⟨hδ,hsize⟩ := tie_size hb hB (by omega) (by omega)
  rw [gap_diff hj0 hl (by omega)] at hs'
  have h3 : 3 ≤ r := by
    by_contra! hh
    have hbb : 2*v j ≤ b := by omega
    change (B:ℝ)-v l ≤ _ at hs'
    linarith [show (2:ℝ)*v j ≤ b by exact_mod_cast hbb,
      show (B:ℝ)+v j=b+v l by exact_mod_cast hm]
  have h8 : d ≤ 1/8 := by
    rw [hdq]
    exact one_div_le_one_div_of_le (by norm_num) (by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) h3)
  have hg := deep_pow hj ej h3 ha (by change 3+v b<b;omega) hd hd' hq hx
    (inner_lead ej hr hvj hx hq he) rj
  exact (tie_cancel (b:=b) (B:=B) hj hl ej el h3 hd h8 hx hq hg hj' hl'' hvj' hvl' (by omega)
    hsize hB hδ hm ht).elim

end FH
end

noncomputable section
namespace FH
open Polynomial Finset

variable {j : ℕ} {x : L}

def Inside (j : ℕ) (u : L) : Prop :=
  ∃ x : L, x*(x-1) = u ∧ E x (1/2) ∧ aeval x (F j) = 0

lemma fwd_strip (hj : 6 ≤ j) (ej : Even j) (hx : x ≠ 0) (hr : aeval x (F j) = 0) :
    ∑ i ∈ range (j-1), fwd j (i+2)*x^i = 0 := by
  have h := fwd_sum hj ej hr
  rw [sum_Ico_eq_sum_range,show j+1-2=j-1 by omega] at h
  apply mul_right_cancel₀ (pow_ne_zero 2 hx)
  rw [zero_mul,←h,sum_mul]
  exact sum_congr rfl fun i _ => by rw [ft,add_comm 2,mul_assoc,←pow_add]

lemma count_inside (hj : 6 ≤ j) (ej : Even j) (ha : 2 ≤ v j) {s : Finset L}
    (h : ∀ z ∈ s, Inside j z) : s.card ≤ 2 := by
  classical
  rcases s.eq_empty_or_nonempty with e|⟨u,hu⟩
  · simp [e]
  unfold Inside at h
  choose! x hx he hr using h
  have hv := he u hu
  have hp : vertex j 2 := ⟨by decide,ha,by norm_num;omega⟩
  have ht := ft_vertex ej hp hv
  have ht' := ht.div (hv.pow 2)
  rw [ft,show 2^2=2+2 by rfl,pow_add,←mul_assoc,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hv.ne)] at ht'
  refine count_series (n:=j-1) (y:=x) (f:=fun i => fwd j (i+2)) hv.ne (by omega) ht' ?_ ?_ ?_
  · intro i hi hi'
    have hh : S (ft j (x u) (i+2)) (cost j 1 (1/2)) := by
      by_contra hs
      have h1 : vertex j 1 := ⟨by decide,by omega,by norm_num;omega⟩
      have hk : i+2 ∈ Ico 2 (j+1) := mem_Ico.mpr ⟨by omega,by omega⟩
      have hw := ft_next hj (by norm_num) hv h1 (.inl rfl) (by norm_num)
        hk (by norm_num;omega) hs
      have := hw.2.1
      norm_num at this
      omega
    have hz := hh.div (hv.pow 2)
    rw [ft,pow_add,←mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ hv.ne),
      show cost j 1 (1/2)=cost j 2 (1/2) by norm_num [cost]] at hz
    exact hz
  · exact fun z hz => ⟨((he z hz).div hv).v.mono (by norm_num),
      fwd_strip hj ej (he z hz).ne (hr z hz)⟩
  · exact fun z hz w hw heq => (hx z hz).symm.trans (by rw [heq,hx w hw])

end FH
end

/-! ## The index 10 and the prime 677 -/

namespace FH.Small
open Polynomial IsLocalization
open scoped nonZeroDivisors
noncomputable section

local instance : Fact (Nat.Prime 677) := ⟨by decide +kernel⟩

def quad10 (R : Type) [CommRing R] : R[X] :=
  let w := (X:R[X])*(X-1)
  2*w^2-3*w+3

lemma norm_quot (q : ℚ[X]) (hne : q ≠ 0) :
    ∃ h : ℤ[X], h.IsPrimitive ∧ ∃ u : ℚ, u ≠ 0 ∧ h.map (algebraMap ℤ ℚ)=C u*q := by
  let f := integerNormalization ℤ⁰ q
  obtain ⟨b,hb,he⟩ := integerNormalization_spec ℤ⁰ q
  have hb' : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hq : (b:ℚ) ≠ 0 := by exact_mod_cast hb'
  have hh : f.map (algebraMap ℤ ℚ) = C (b:ℚ)*q := by
    rw [show f.map (algebraMap ℤ ℚ) = b • q from he,zsmul_eq_mul,map_intCast]
  have hf : f ≠ 0 := by intro e;rw [e,Polynomial.map_zero] at hh;exact mul_ne_zero (C_ne_zero.mpr hq) hne hh.symm
  have hc : (f.content:ℚ) ≠ 0 := by exact_mod_cast (mt content_eq_zero_iff.mp hf)
  refine ⟨f.primPart,isPrimitive_primPart _,b/(f.content:ℚ),div_ne_zero hq hc,?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr hc)
  rw [←mul_assoc,←map_mul,mul_div_cancel₀ _ hc,←hh]
  conv_rhs => arg 2;rw [eq_C_content_mul_primPart f]
  rw [Polynomial.map_mul,map_C,algebraMap_int_eq,Int.coe_castRingHom]

lemma mod_ne (p : ℤ[X]) (hp : p.IsPrimitive) :
    p.map (Int.castRingHom (ZMod 677)) ≠ 0 := by
  intro e
  have hc : C (677:ℤ) ∣ p := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have h := congrArg (fun f => coeff f i) e
    simpa only [coeff_map,coeff_zero,Int.coe_castRingHom,CharP.intCast_eq_zero_iff (ZMod 677) 677,
      Nat.cast_ofNat] using h
  have := isPrimitive_iff_isUnit_of_C_dvd.mp hp _ hc
  norm_num [Int.isUnit_iff] at this

lemma ten_dvd {g : ℚ[X]} {l : ℕ} (hl : 10 < l) (el : Even l)
    (hg : Irreducible g) (hg' : 2 ≤ g.natDegree) (h10 : g ∣ P 10) (hd : g ∣ P l) :
    quad10 ℚ ∣ F l := by
  have hp : P 10=(X-1)*(2*X^2-3*X+3) := by
    have h := interpolate (n:=10) (D:=1) (v:=[-3,6,-5,2]) (by decide)
      (by decide) (by decide) (by decide +kernel)
    rw [Nat.cast_one,C_1,one_mul] at h
    rw [←h]
    norm_num [poly,map_ofNat]
    ring
  rw [hp] at h10
  rcases hg.prime.dvd_or_dvd h10 with hv|hv
  · rw [←C_1] at hv
    have h := natDegree_le_of_dvd hv (X_sub_C_ne_zero (1:ℚ))
    rw [natDegree_X_sub_C] at h
    omega
  have hn : (2*X^2-3*X+3:ℚ[X]) ≠ 0 := by
    intro h;have := congrArg (eval (0:ℚ)) h;norm_num at this
  have hu : (2*X^2-3*X+3:ℚ[X]).natDegree ≤ 2 := by compute_degree!
  have hq := (associated_of_dvd_of_natDegree_le hv hn (hu.trans hg')).symm.dvd.trans hd
  rw [(spec (by omega : 6≤l) el).1]
  refine dvd_mul_of_dvd_right ?_ _
  obtain ⟨a,ha⟩ := hq
  rw [ha,mul_comp]
  exact dvd_mul_of_dvd_left (by simp [quad10,U,mul_comp,sub_comp,add_comp,pow_comp]) _

end
end FH.Small

namespace FH.Small
open Polynomial

def tests (k : ℕ) : Bool := decide (k ≤ 10) || decide (k%2≠0) ||
  decide ((1 + 2^(k-1) + 3^(k-1) + 4^(k-1) + 5^(k-1) + 6^(k-1) + 7^(k-1) + 8^(k-1)) % 677 ≠ 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma ten_tab : (List.range 640).all tests = true := by decide +kernel

lemma ten_value {l : ℕ} (hl : 10 < l) (el : Even l) (h : l<640) :
    (psum l 9:ZMod 677) ≠ 0 := by
  have hh := List.all_eq_true.mp ten_tab l (List.mem_range.mpr h)
  simp only [tests,Bool.or_eq_true,decide_eq_true_eq,not_le.mpr hl,Nat.even_iff.mp el,
    ne_eq,not_true_eq_false,false_or] at hh
  have hz : psum l 9 = ((1 + 2^(l-1) + 3^(l-1) + 4^(l-1) + 5^(l-1) + 6^(l-1)
      + 7^(l-1) + 8^(l-1):ℕ):ℤ) := by
    norm_num [psum,zero_pow (by omega : l-1≠0)]
  rw [hz,Int.cast_natCast,Ne,CharP.cast_eq_zero_iff (ZMod 677) 677,Nat.dvd_iff_mod_eq_zero]
  exact hh

end FH.Small

namespace FH.Small
open Polynomial
local instance : Fact (Nat.Prime 677) := ⟨by decide +kernel⟩

lemma ten_eval {p : ℤ[X]} {c : ℚ} {l : ℕ}
    (hp : p.map (algebraMap ℤ ℚ)=C c*F l) (k : ℕ) :
    p.eval (k:ℤ)*psum l 9=p.eval 9*psum l k := by
  have he (i : ℕ) : ((p.eval i:ℤ):ℚ)=c*((2:ℚ)*l*psum l i) := by
    have h := eval_map_apply (p:=p) (algebraMap ℤ ℚ) (i:ℤ)
    rw [hp,eval_mul,eval_C,map_natCast,f_eval,eq_intCast (algebraMap ℤ ℚ)] at h
    exact h.symm
  have h : ((p.eval (k:ℤ):ℤ):ℚ)*psum l 9=((p.eval (9:ℕ):ℤ):ℚ)*psum l k := by
    rw [he k,he 9]
    ring
  norm_num only [Nat.cast_ofNat] at h
  exact_mod_cast h

lemma ten_exclude {g : ℚ[X]} {l : ℕ} (hl : 10 < l) (el : Even l) (h : l<640)
    (hg : Irreducible g) (hg' : 2 ≤ g.natDegree) (h10 : g ∣ P 10) (hd : g ∣ P l) : False := by
  obtain ⟨q,hq⟩ := ten_dvd hl el hg hg' h10 hd
  have hf : F l ≠ 0 := by
    intro e
    have hh := f_eval l 2
    rw [e,eval_zero] at hh
    norm_num [psum,zero_pow (by omega : l-1≠0)] at hh
    omega
  have hne : q ≠ 0 := by intro e;rw [e,mul_zero] at hq;exact hf hq
  obtain ⟨a,ha,c,hc,he⟩ := norm_quot q hne
  let p := quad10 ℤ*a
  have hp : p.map (algebraMap ℤ ℚ)=C c*F l := by
    rw [hq,mul_left_comm,←he]
    simp [p,quad10]
  have hdeg : p.natDegree ≤ l := by
    rw [←natDegree_map_eq_of_injective (f:=algebraMap ℤ ℚ) (Int.cast_injective (α:=ℚ)) p,
      hp,natDegree_C_mul hc]
    exact degreeF l
  let rho := Int.castRingHom (ZMod 677)
  have hv : rho (p.eval 9)=0 := by
    rw [show p=quad10 ℤ*a from rfl,eval_mul,map_mul]
    have : rho ((quad10 ℤ).eval 9)=0 := by
      norm_num [quad10,rho]
      decide +kernel
    rw [this,zero_mul]
  have hm : p.map rho ≠ 0 := by
    rw [show p=quad10 ℤ*a from rfl,Polynomial.map_mul]
    refine mul_ne_zero ?_ (mod_ne _ ha)
    intro e
    have := congrArg (eval (0:ZMod 677)) e
    norm_num [quad10,rho] at this
    revert this
    decide +kernel
  apply hm
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Function.injective_id (α:=ZMod 677))
  · intro i
    let k := i.val
    have hi : id i = rho (k:ℤ) := by simp [rho,k]
    rw [hi,eval_map_apply]
    have hh := congrArg rho (ten_eval hp k)
    rw [map_mul,map_mul,hv,zero_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_right (ten_value hl el h)
  · rw [ZMod.card]
    exact (natDegree_map_le.trans hdeg).trans_lt (by omega)

end FH.Small

/-! ## Counting conjugates -/

noncomputable section
namespace FH
open Polynomial Finset

def Regular (j l : ℕ) (u : L) : Prop :=
  ∃ x : L, x*(x-1) = u ∧ E x 0 ∧ E (x-1) 0 ∧ aeval x (F j) = 0 ∧ aeval x (F l) = 0

lemma reg_root {j l : ℕ} {u : L} (hj : 6 ≤ j) (ej : Even j) (h : Regular j l u) :
    E u 0 ∧ aeval u (P j) = 0 := by
  obtain ⟨x,rfl,hx,hy,hr,_⟩ := h
  have hv := hx.mul0 hy
  rw [(spec hj ej).1,map_mul,map_pow,aeval_comp,U,map_mul,aeval_X,map_sub,aeval_X,map_one] at hr
  exact ⟨hv,(mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ hv.ne)⟩

lemma early_reg {j l : ℕ} {u : L} (hj : 6 ≤ j) (ej : Even j) (h : Regular j l u) :
    j ≠ 6 ∧ j ≠ 8 := by
  obtain ⟨he,hr⟩ := reg_root hj ej h
  constructor
  · rintro rfl
    have hf := Small.interpolate (n:=6) (D:=1) (v:=[-1,2]) (by decide) (by decide) (by decide)
      (by decide +kernel)
    rw [Nat.cast_one,C_1,one_mul] at hf
    rw [←hf] at hr
    norm_num [Small.poly] at hr
    have hh := e1.neg.add ((e2.mul0 he).v.gt (by norm_num))
    exact hh.ne hr
  · rintro rfl
    have hf := Small.interpolate (n:=8) (D:=3) (v:=[4,-8,6]) (by decide) (by decide)
      (by decide) (by decide +kernel)
    have hz := congrArg (aeval u) hf
    rw [map_mul,hr,mul_zero] at hz
    norm_num [Small.poly] at hz
    have h4 : E (4:L) 2 := by simpa using etwo_num 4 2 (by decide) (by decide +kernel)
    have h8 : E (8:L) 3 := by simpa using etwo_num 8 3 (by decide) (by decide +kernel)
    have h6 : E (6:L) 1 := by simpa using etwo_num 6 1 (by decide) (by decide +kernel)
    have hm := ((h6.lmul he).add (h8.neg.v.gt (by norm_num))).lmul he
    apply (hm.add (h4.v.gt (by norm_num))).ne
    linear_combination hz

lemma classify_root {j l : ℕ} {u : L} (hj : 6 ≤ j) (hl : j < l) (ej : Even j) (el : Even l)
    (hl' : l < 64*j) (h : Common j l u) : Regular j l u ∨
      (Out j (v (l-j)) ∧ Outside j u) ∨ (InSmall j (v (l-j)) ∧ Inside j u) := by
  obtain ⟨x,hx,hu,rj,rl⟩ := h
  have hx0 : x ≠ 0 := by intro e;rw [e,zero_mul] at hx;exact hu hx.symm
  obtain ⟨d,hd⟩ := wt_exists hx0
  have hi (y : L) (hy : y*(y-1)=u) (hy' : S y 0)
      (hj' : aeval y (F j) = 0) (hl'' : aeval y (F l) = 0) :
      InSmall j (v (l-j)) ∧ Inside j u := by
    have hy0 : y ≠ 0 := by intro e;rw [e,zero_mul] at hy;exact hu hy.symm
    obtain ⟨h1,h2⟩ := inn_case hj hl ej el hl' hy0 hy' hj' hl''
    exact ⟨h1,y,hy,h2,hj'⟩
  rcases lt_trichotomy d 0 with hd'|rfl|hd'
  · have ht := hd.inv.v.gt (by linarith : 0 < -d)
    exact .inr (.inl ⟨out_shape hj hl ej el hl' hx0 ht rj rl,x,hx,hx0,ht,rj⟩)
  · rcases (hd.v.sub v1).cases with he|he
    · exact .inl ⟨x,hx,hd,he,rj,rl⟩
    exact .inr (.inr (hi (1-x) (by linear_combination hx) he.rev (reflect ej rj) (reflect el rl)))
  exact .inr (.inr (hi x hx (hd.v.gt hd') rj rl))

end FH
end

noncomputable section
namespace FH
open Polynomial OMA.S_mo_490214 OMA.R_mo_490214_R1

theorem full_descent (large : ∀ j l, 6 ≤ j → j < l → Even j → Even l →
      ∀ u : ℂ, Common j l u → l < 64*j)
    (realU : ∀ j l, 6 ≤ j → j < l → Even j → Even l →
      ∀ u : ℚ, ¬Common j l (algebraMap ℚ ℂ u))
    (localBound : ∀ j l, 6 ≤ j → j < l → Even j → Even l → l < 64*j →
      ∀ g : ℚ[X], Irreducible g → g ∣ P j → g ∣ P l → 2 ≤ g.natDegree →
        (∀ u ∈ g.rootSet L, Common j l u) → False) : OMA.R_mo_490214_R1.H1 := by
  intro m n hm hmn em en
  have ej : Even (m+1) := ⟨(m+1)/2,by omega⟩
  have el : Even (n+1) := ⟨(n+1)/2,by omega⟩
  rw [quot hm ej,quot (by omega) el]
  apply IsCoprime.mul_left (c_coprime _ _)
  apply IsCoprime.mul_right (c_coprime _ _).symm
  suffices hc : IsCoprime (P (m+1)) (P (n+1)) from hc.map (compRingHom (X*(X+1)))
  have hj : 6 ≤ m+1 := by omega
  have hl : m+1 < n+1 := by omega
  by_contra hc
  have hn : P (m+1) ≠ 0 := fun h => (spec hj ej).2 (by rw [h,eval_zero])
  obtain ⟨g,hg,hd⟩ := WfDvdMonoid.exists_irreducible_factor
    (mt EuclideanDomain.gcd_isUnit_iff.mp hc)
    (ne_zero_of_dvd_ne_zero hn (EuclideanDomain.gcd_dvd_left ..))
  have gj := hd.trans (EuclideanDomain.gcd_dvd_left ..)
  have gl := hd.trans (EuclideanDomain.gcd_dvd_right ..)
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ g hg.degree_pos.ne'
  have hb := large _ _ hj hl ej el u (common_of_dvd hj hl ej el gj gl hu)
  refine localBound _ _ hj hl ej el hb g hg gj gl ?_ fun w hw =>
    common_of_dvd hj hl ej el gj gl ((mem_rootSet_of_ne hg.ne_zero).mp hw)
  by_contra! ht
  have hpos := hg.natDegree_pos
  obtain ⟨r,hr⟩ := exists_root_of_degree_eq_one
    (show g.degree = 1 by rw [degree_eq_natDegree hg.ne_zero,show g.natDegree=1 by omega];rfl)
  apply realU _ _ hj hl ej el r
  apply common_of_dvd hj hl ej el gj gl
  rw [aeval_def,eval₂_hom,IsRoot.def.mp hr,map_zero]

end FH
end

noncomputable section
namespace FH
open Polynomial Finset

def UnitClaim : Prop :=
  ∀ j l : ℕ, 12 ≤ j → j < l → Even j → Even l → l < 64*j →
    ∀ u : L, Regular j l u → v j=1 ∧ ∀ w : L, Regular j l w → u=w

lemma out_excl {j s : ℕ} (h : Out j s) : ¬InSmall j s := by
  unfold InSmall
  unfold Out at h
  omega

lemma local_finite (unit : UnitClaim) {j l : ℕ} (hj : 6 ≤ j) (hl : j < l)
    (ej : Even j) (el : Even l) (hl' : l < 64*j) (hj' : j ≠ 10)
    {s : Finset L} (h : ∀ u ∈ s, Common j l u) (hs : 2 ≤ s.card) :
    listed j ∧ s.card = 2 := by
  classical
  let a := s.filter (Regular j l)
  let b := s.filter (fun u => ¬Regular j l u)
  have hsum : a.card+b.card=s.card := card_filter_add_card_filter_not ..
  have ha (u : L) (hu : u ∈ a) : v j=1 ∧ ∀ w ∈ a, u=w := by
    have hu' := (mem_filter.mp hu).2
    have he := early_reg hj ej hu'
    have h0 := Nat.even_iff.mp ej
    have hh := unit j l (by omega) hl ej el hl' u hu'
    exact ⟨hh.1,fun w hw => hh.2 w (mem_filter.mp hw).2⟩
  have ha1 : a.card ≤ 1 := card_le_one.mpr (fun u hu => (ha u hu).2)
  have ha0 (he : 2 ≤ v j) : a.card=0 := by
    by_contra hn
    obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < a.card)
    have := (ha u hu).1
    omega
  have hb (u : L) (hu : u ∈ b) :
      (Out j (v (l-j)) ∧ Outside j u) ∨ (InSmall j (v (l-j)) ∧ Inside j u) := by
    obtain ⟨hu',hn⟩ := mem_filter.mp hu
    exact (classify_root hj hl ej el hl' (h u hu')).resolve_left hn
  obtain ⟨w,hw⟩ := card_pos.mp (by omega : 0 < b.card)
  rcases hb w hw with ho|hi
  · have he := ho.1
    have hh := count_outside hj ej (s:=b)
      (fun z hz => ((hb z hz).resolve_right (fun h' => out_excl he h'.1)).2)
    unfold Out at he
    unfold listed
    rcases he with h1|h2
    · rw [h1.1] at hh
      norm_num at hh
      omega
    · rw [h2.1] at hh
      norm_num at hh
      have := ha0 (by omega)
      omega
  · have he := hi.1
    have hh := count_inside hj ej he.1 (s:=b)
      (fun z hz => ((hb z hz).resolve_left (fun h' => out_excl h'.1 he)).2)
    have := ha0 he.1
    unfold InSmall at he
    unfold listed
    omega

theorem finish (unit : UnitClaim) : OMA.R_mo_490214_R1.H1 := by
  classical
  apply full_descent large no_rational
  intro j l hj hl ej el hl' g hg gj gl hdeg h
  by_cases he : j=10
  · subst j
    exact Small.ten_exclude hl el (by omega) hg hdeg gj gl
  let s := (g.rootSet L).toFinset
  have hs : s.card = g.natDegree := by
    rw [Set.toFinset_card]
    exact card_rootSet_eq_natDegree hg.separable (IsAlgClosed.splits _)
  obtain ⟨h1,h2⟩ := local_finite unit hj hl ej el hl' he (s:=s)
    (fun z hz => h z (Set.mem_toFinset.mp hz)) (by omega)
  exact list_exclude h1 g gj (by omega)

end FH
end

/-! ## Residues, periodic powers and multiplicative lifts -/

noncomputable section
namespace FH
open IsLocalRing Finset
open scoped NNReal

abbrev O := (Valued.v (R:=L)).valuationSubring
abbrev K := ResidueField O

variable {x y : L}

lemma inO : x ∈ O ↔ V x 0 := by
  change ‖x‖₊ ≤ 1 ↔ ‖x‖ ≤ wt 0
  rw [show wt 0 = 1 by simp [wt]]
  rfl

def R (x : L) : K := by
  classical
  exact if h : x ∈ O then residue O ⟨x,h⟩ else 0

lemma r_eq (x : O) : R x = residue O x := by
  unfold R
  rw [dif_pos x.2]

lemma r_zero (hx : V x 0) : R x = 0 ↔ S x 0 := by
  let a : O := ⟨x,inO.mpr hx⟩
  change R a = 0 ↔ S x 0
  rw [r_eq,residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]
  change ‖x‖₊ < 1 ↔ ‖x‖ < wt 0
  rw [show wt 0 = 1 by simp [wt]]
  rfl

lemma r_add (hx : V x 0) (hy : V y 0) : R (x+y) = R x + R y := by
  let a : O := ⟨x,inO.mpr hx⟩
  let b : O := ⟨y,inO.mpr hy⟩
  change R (a+b : O) = R a + R b
  rw [r_eq,r_eq,r_eq,map_add]

lemma r_sub (hx : V x 0) (hy : V y 0) : R (x-y) = R x - R y := by
  let a : O := ⟨x,inO.mpr hx⟩
  let b : O := ⟨y,inO.mpr hy⟩
  change R (a-b : O) = R a - R b
  rw [r_eq,r_eq,r_eq,map_sub]

lemma r_mul (hx : V x 0) (hy : V y 0) : R (x*y) = R x * R y := by
  let a : O := ⟨x,inO.mpr hx⟩
  let b : O := ⟨y,inO.mpr hy⟩
  change R (a*b : O) = R a * R b
  rw [r_eq,r_eq,r_eq,map_mul]

lemma r_pow (hx : V x 0) (n : ℕ) : R (x^n) = R x ^ n := by
  let a : O := ⟨x,inO.mpr hx⟩
  change R (a^n : O) = R a ^ n
  rw [r_eq,r_eq,map_pow]

@[simp] lemma r0 : R 0 = 0 := (r_zero (V.zero _)).mpr (S.zero _)
@[simp] lemma r1 : R 1 = 1 := by
  change R (1:O)=1
  rw [r_eq,map_one]
@[simp] lemma rn (n : ℕ) : R n = n := by
  change R (n:O) = n
  rw [r_eq,map_natCast]

lemma r_iff (hx : V x 0) (hy : V y 0) : R x = R y ↔ S (x-y) 0 := by
  rw [←r_zero (hx.sub hy),r_sub hx hy,sub_eq_zero]
lemma E.rne (hx : E x 0) : R x ≠ 0 := fun h => lt_irrefl _ (hx.lt ((r_zero hx.v).mp h))
lemma r_unit (hx : V x 0) (hh : R x ≠ 0) : E x 0 := hx.exact (mt (r_zero hx).mpr hh)

instance charK : CharP K 2 := by
  have h : (2:K)=0 := by
    rw [show (2:K)=R 2 by simpa using (rn 2).symm]
    exact (r_zero (e2.v.mono (by norm_num))).mpr (e2.v.gt (by norm_num))
  exact (CharP.charP_iff_prime_eq_zero (R:=K) (by decide : Nat.Prime 2)).mpr (by simpa using h)

lemma r_sum {ι : Type*} {s : Finset ι} {f : ι → L} (h : ∀ i ∈ s, V (f i) 0) :
    R (∑ i ∈ s, f i) = ∑ i ∈ s, R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs := fun j hj => h j (mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi,r_add (h i (mem_insert_self ..)) (V.sum s hs),ih hs]

end FH
end

noncomputable section
namespace FH
open Polynomial Finset
open scoped Padic

lemma square_inj {a b : K} (h : a^2=b^2) : a=b := by
  have : (a-b)^2 = 0 := by grind only
  exact Classical.byContradiction fun he => pow_ne_zero 2 (sub_ne_zero.mpr he) this

lemma frob_inj {a b : K} (n : ℕ) (h : a^(2^n)=b^(2^n)) : a=b := by
  induction n with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ,pow_mul,pow_mul] at h
    exact ih (square_inj h)

lemma orbit {a : K} {s : Finset ℕ} {c : ℕ → K}
    (hs : ∃ i ∈ s, c i ≠ 0) (hc : ∀ i ∈ s, c i ^ 2=c i)
    (ha : ∑ i ∈ s, c i*a^i = 0) : ∃ f : ℕ, 0 < f ∧ a^(2^f)=a := by
  classical
  let p := ∑ i ∈ s, monomial i (c i)
  have hp : p ≠ 0 := by
    obtain ⟨i,hi,hn⟩ := hs
    have he : p.coeff i=c i := by simp [p,coeff_monomial,hi]
    intro h
    rw [h,coeff_zero] at he
    exact hn he.symm
  have hh (n : ℕ) : ∑ i ∈ s, c i*(a^(2^n))^i = 0 := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      have h := congrArg (frobenius K 2) ih
      rw [map_sum,map_zero] at h
      rw [←h]
      refine sum_congr rfl fun i hi => ?_
      rw [map_mul,map_pow,frobenius_def,frobenius_def,hc i hi,pow_succ,pow_mul]
  have := (finite_setOfPred_isRoot hp).to_subtype
  let g : ℕ → {x | p.IsRoot x} := fun n => ⟨a^(2^n),by
    rw [Set.mem_ofPred_eq,IsRoot.def]
    unfold p
    rw [eval_finsetSum]
    simpa only [eval_monomial] using hh n⟩
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite g
  suffices ∀ i j, i<j → g i=g j → ∃ f : ℕ, 0 < f ∧ a^(2^f)=a by
    exact (lt_or_gt_of_ne hne).elim (fun h => this i j h he) (fun h => this j i h he.symm)
  intro i j hij hij'
  refine ⟨j-i,by omega, frob_inj i ?_⟩
  rw [←pow_mul,←pow_add,Nat.sub_add_cancel hij.le]
  exact congrArg Subtype.val hij'.symm

end FH
end

noncomputable section
namespace FH
variable {x y : L} {n m : ℕ} {d : ℝ}

lemma fixed_integral (hn : 0 < n) (hx : x^(2^n)=x) : V x 0 := by
  by_cases h : x=0
  · rw [h];exact V.zero _
  obtain ⟨d,hd⟩ := wt_exists h
  have hh := hd.pow (2^n)
  rw [hx] at hh
  have hp : (1:ℝ)<((2^n:ℕ):ℝ) := by exact_mod_cast one_lt_pow₀ (by decide : (1:ℕ)<2) hn.ne'
  exact hd.v.mono (by nlinarith [hh.eq hd])

lemma fixed_mul {M : Type*} [Monoid M] {u : M} (hu : u^(2^n)=u) (m : ℕ) :
    u^(2^(n*m))=u := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,pow_add,pow_mul,ih,hu]

lemma S.change_pow (h : S (x-y) d) (hx : V x 0) (hy : V y 0) (i : ℕ) :
    S (x^i-y^i) d := by
  induction i with
  | zero => rw [pow_zero,pow_zero,sub_self];exact .zero _
  | succ i ih =>
    rw [pow_succ,pow_succ,show x^i*x-y^i*y = (x^i-y^i)*x + y^i*(x-y) by ring]
    exact (ih.mul0 hx).add (h.lmul (hy.p0 _))

lemma fixed_inj (hn : 0 < n) (hx : x^(2^n)=x) (hy : y^(2^n)=y) (h : R x=R y) : x=y := by
  have hx' := fixed_integral hn hx
  have hy' := fixed_integral hn hy
  have he := (r_iff hx' hy').mp h
  by_contra hh
  obtain ⟨d,hd⟩ := wt_exists (sub_ne_zero.mpr hh)
  have hs : S (x+y) 0 := by
    rw [show x+y=x-y+2*y by ring]
    exact he.add ((e2.v.mul0 hy').gt (by norm_num))
  have hp : S (x^2-y^2) d := by rw [sq_sub_sq, mul_comm];simpa using hd.v.smul hs
  have hz := hp.change_pow (hx'.p0 _) (hy'.p0 _) (2^(n-1))
  rw [←pow_mul,←pow_mul,←pow_succ',Nat.sub_add_cancel hn,hx,hy] at hz
  exact lt_irrefl _ (hd.lt hz)

end FH
end

noncomputable section
namespace FH
open Polynomial Finset
open scoped Padic

@[simp] lemma ri (z : ℤ) : R z = z := by
  change R (z:O) = z
  rw [r_eq,map_intCast]

lemma prime_bit (z : ℤ) : (z:K)^2=z := by
  have h : (2:K)=0 := by simpa using CharP.cast_eq_zero K 2
  have hz : z%2=0 ∨ z%2=1 := by omega
  have hu := congrArg (fun a : ℤ => (a:K)) (Int.emod_add_mul_ediv z 2)
  push_cast at hu
  rcases hz with he|he <;> rw [he] at hu <;> simp [h] at hu <;> rw [←hu] <;> simp

lemma rat_bit (r : ℚ) (hr : V (r:L) 0) : R (r:L)^2 = R (r:L) := by
  have h : (r:L)*r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
  have hh := congrArg R h
  rw [r_mul hr (vnat _),rn,ri] at hh
  have hd : (r.den:K) ≠ 0 := by
    intro e
    rw [e,mul_zero] at hh
    have hn := (CharP.intCast_eq_zero_iff K 2 r.num).mp hh.symm
    have hm := (CharP.cast_eq_zero_iff K 2 _).mp e
    have hu : 2 ∣ r.num.natAbs := Int.natAbs_dvd_natAbs.mpr hn
    have hb := Nat.dvd_gcd hu hm
    rw [r.reduced.gcd_eq_one] at hb
    norm_num at hb
  apply mul_right_cancel₀ hd
  have hi : (r.den:K)^2=r.den := by simpa using prime_bit (r.den:ℤ)
  rw [hh,←prime_bit r.num,←hh,mul_pow,hi]

lemma base_bit (z : ℚ_[2]) (hz : V (algebraMap ℚ_[2] L z) 0) :
    R (algebraMap ℚ_[2] L z)^2=R (algebraMap ℚ_[2] L z) := by
  obtain ⟨r,hr⟩ := Padic.rat_dense 2 z (by norm_num : (0:ℝ)<1)
  have hs : S (algebraMap ℚ_[2] L z - (r:L)) 0 := by
    rw [S,←map_ratCast (algebraMap ℚ_[2] L),←map_sub,PadicAlgCl.norm_extends]
    simpa [wt] using hr
  have hv := hz.congr hs.rev.v
  rw [(r_iff hz hv).mpr hs]
  exact rat_bit r hv

lemma periodic (a : K) : ∃ f : ℕ, 0 < f ∧ a^(2^f)=a := by
  obtain ⟨w,rfl⟩ := IsLocalRing.residue_surjective a
  let x := (w:L)
  have hx : V x 0 := inO.mp w.2
  rw [←r_eq]
  obtain ⟨p,hp,hx'⟩ := Algebra.IsAlgebraic.isAlgebraic (R:=ℚ_[2]) x
  let s := range (p.natDegree+1)
  let c := fun i => algebraMap ℚ_[2] L (p.coeff i)
  have ht : p.natDegree ∈ s := mem_range.mpr (by omega)
  obtain ⟨k,hk,hc⟩ := exists_max_image s (fun i => ‖c i‖) ⟨_,ht⟩
  have he : c p.natDegree ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ_[2] L).injective).mpr
    (leadingCoeff_ne_zero.mpr hp)
  have hd : c k ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr he).trans_le (hc _ ht))
  have hv (i : ℕ) (hi : i ∈ s) : V (c i/c k) 0 := by
    rw [V,norm_div,show wt 0 = 1 by simp [wt],div_le_one (norm_pos_iff.mpr hd)]
    exact hc _ hi
  refine orbit (s:=s) (c:=fun i => R (c i/c k)) ⟨k,hk,by rw [div_self hd,r1];exact one_ne_zero⟩ ?_ ?_
  · intro i hi
    have h := hv i hi
    unfold c at h ⊢
    rw [←map_div₀] at h ⊢
    exact base_bit _ h
  · change ∑ i ∈ s, R (c i/c k)*R x^i = 0
    have hs : ∑ i ∈ s, c i/c k*x^i = 0 := by
      rw [aeval_eq_sum_range] at hx'
      have h := congrArg (fun z => z/c k) hx'
      rw [sum_div,zero_div] at h
      rw [←h]
      exact sum_congr rfl fun i _ => by rw [Algebra.smul_def,div_mul_eq_mul_div]
    rw [←r0,←hs,r_sum (fun i hi => (hv i hi).mul0 (hx.p0 i))]
    exact sum_congr rfl fun i hi => by rw [r_mul (hv i hi) (hx.p0 i),r_pow hx]

end FH
end

noncomputable section
namespace FH
open Polynomial Finset
variable {x y : L} {a b : K} {f : ℕ}

lemma lift_exists (hf : 0 < f) (ha : a^(2^f)=a) :
    ∃ x : L, R x=a ∧ x^(2^f)=x := by
  obtain ⟨w,rfl⟩ := IsLocalRing.residue_surjective a
  rw [←r_eq] at ha ⊢
  let p := (X:L[X])^(2^f)-X
  have hm : p.Monic := monic_X_pow_sub (by
    rw [degree_X]
    exact_mod_cast one_lt_pow₀ (by decide : (1:ℕ)<2) hf.ne')
  have hx : V (w:L) 0 := inO.mp w.2
  have hs : S (p.eval (w:L)) 0 := by
    rw [show p=X^(2^f)-X from rfl,eval_sub,eval_pow,eval_X]
    exact (r_iff (hx.p0 _) hx).mp ((r_pow hx _).trans ha)
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic hm] at hs
  by_contra! hn
  have hp (t : Multiset L) (ht : ∀ y ∈ t, p.IsRoot y) :
      E (t.map (fun z => (w:L)-z)).prod 0 := by
    induction t using Multiset.induction_on with
    | empty => simpa using e1
    | @cons z s ih =>
      have hz := ht z (Multiset.mem_cons_self ..)
      rw [IsRoot.def,show p=X^(2^f)-X from rfl,eval_sub,eval_pow,eval_X,sub_eq_zero] at hz
      have hu := fixed_integral hf hz
      have he := (hx.sub hu).exact (fun h => hn z ((r_iff hu hx).mpr h.rev) hz)
      rw [Multiset.map_cons,Multiset.prod_cons]
      exact he.mul0 (ih fun y hy => ht _ (Multiset.mem_cons_of_mem hy))
  exact lt_irrefl _ ((hp p.roots (fun _ h => (mem_roots hm.ne_zero).mp h)).lt hs)

def Fixed (x : L) : Prop := ∃ f : ℕ, 0 < f ∧ x^(2^f)=x

lemma fixed_lift (a : K) : ∃ x : L, R x=a ∧ Fixed x := by
  obtain ⟨f,hf,ha⟩ := periodic a
  obtain ⟨x,hx,h⟩ := lift_exists hf ha
  exact ⟨x,hx,f,hf,h⟩

def τ (a : K) := (fixed_lift a).choose
@[simp] lemma rt (a : K) : R (τ a) = a := (fixed_lift a).choose_spec.1
lemma tf (a : K) : Fixed (τ a) := (fixed_lift a).choose_spec.2
lemma tv (a : K) : V (τ a) 0 := by
  obtain ⟨_,hn,h⟩ := tf a
  exact fixed_integral hn h
lemma te (ha : a ≠ 0) : E (τ a) 0 := r_unit (tv a) (by rwa [rt])

lemma Fixed.both (hx : Fixed x) (hy : Fixed y) :
    ∃ n : ℕ, 0 < n ∧ x^(2^n)=x ∧ y^(2^n)=y := by
  obtain ⟨n,hn,hx⟩ := hx
  obtain ⟨m,hm,hy⟩ := hy
  exact ⟨n*m,by positivity,fixed_mul hx _,by rw [mul_comm];exact fixed_mul hy _⟩

lemma Fixed.unique (hx : Fixed x) (ha : R x=a) : τ a = x := by
  obtain ⟨n,hn,h1,h2⟩ := (tf a).both hx
  exact fixed_inj hn h1 h2 ((rt _).trans ha.symm)

@[simp] lemma t0 : τ 0=0 := Fixed.unique ⟨1,by decide,by simp⟩ r0
@[simp] lemma t1 : τ 1=1 := Fixed.unique ⟨1,by decide,by simp⟩ r1
lemma tmul (a b : K) : τ (a*b) = τ a*τ b := by
  obtain ⟨n,hn,h1,h2⟩ := (tf a).both (tf b)
  exact Fixed.unique ⟨n,hn,by rw [mul_pow,h1,h2]⟩ (by rw [r_mul (tv _) (tv _),rt,rt])
lemma tpow (a : K) (n : ℕ) : τ (a^n) = (τ a)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,tmul,ih,pow_succ]
lemma tinv (a : K) : τ a⁻¹ = (τ a)⁻¹ := by
  by_cases ha : a=0
  · simp [ha]
  exact eq_inv_of_mul_eq_one_left (by rw [←tmul,inv_mul_cancel₀ ha,t1])
lemma tdiv (a b : K) : τ (a/b) = τ a/τ b := by rw [div_eq_mul_inv,tmul,tinv,div_eq_mul_inv]

lemma lift_gap (a b : K) (h : S (τ a-τ b) 0) : a=b := by
  simpa using (r_iff (tv _) (tv _)).mpr h

end FH
end

noncomputable section
namespace FH
variable {x y z : L} {a b : K} {n : ℕ} {d : ℝ}

lemma sqrt_exists (a : K) : ∃ z : K, z^2=a := by
  obtain ⟨f,hf,h⟩ := periodic a
  exact ⟨a^(2^(f-1)),by rw [←pow_mul,←pow_succ,Nat.sub_add_cancel hf,h]⟩

def sr (a : K) := (sqrt_exists a).choose
@[simp] lemma sr_sq (a : K) : sr a^2=a := (sqrt_exists a).choose_spec
@[simp] lemma sq_sr (a : K) : sr (a^2)=a := square_inj (by rw [sr_sq])
lemma sr_mul (a b : K) : sr (a*b)=sr a*sr b := square_inj (by rw [sr_sq,mul_pow,sr_sq,sr_sq])
lemma sr_add (a b : K) : sr (a+b)=sr a+sr b := by
  apply square_inj
  rw [sr_sq,add_pow_char _ _ 2,sr_sq,sr_sq]

lemma lift_sq (_hx : V x 0) (hy : V y 0) (h : V (x-y) d) (hd : 1 ≤ d) :
    V (x^2-y^2) (d+1) := by
  rw [sq_sub_sq,mul_comm]
  exact h.mul (by rw [show x+y=x-y+2*y by ring]; exact (h.mono hd).add (e2.v.mul0 hy))

lemma mod_frob (hx : V x 0) (hy : V y 0) (hz : V z 0) (n : ℕ) :
    V ((x+y-z)^(2^n)-(x^(2^n)+y^(2^n)-z^(2^n))) 1 := by
  induction n with
  | zero => simpa using V.zero 1
  | succ n ih =>
    let u := x^(2^n)
    let v' := y^(2^n)
    let w := z^(2^n)
    have ht : V (u*v'-(u+v')*w+w^2) 0 :=
      (((hx.p0 _).mul0 (hy.p0 _)).sub (((hx.p0 _).add (hy.p0 _)).mul0 (hz.p0 _))).add
        ((hz.p0 _).p0 2)
    have hu := ih.change_pow (((hx.add hy).sub hz).p0 _)
      (((hx.p0 _).add (hy.p0 _)).sub (hz.p0 _)) 2
    rw [pow_succ,pow_mul,pow_mul,pow_mul,pow_mul]
    convert! hu.add (e2.v.mul0 ht) using 1
    unfold u v' w
    ring

lemma tadd (a b : K) : V (τ a+τ b-τ (a+b)) 1 := by
  obtain ⟨n,hn,ha,hb⟩ := (tf a).both (tf b)
  obtain ⟨m,hm,hc⟩ := tf (a+b)
  have hh := mod_frob (tv a) (tv b) (tv (a+b)) (n*m)
  rw [fixed_mul ha m,fixed_mul hb m,mul_comm n m,fixed_mul hc n] at hh
  have hs : S (τ a+τ b-τ (a+b)) 0 :=
    (r_iff ((tv a).add (tv b)) (tv _)).mp (by rw [r_add (tv _) (tv _),rt,rt,rt])
  by_cases hz : τ a+τ b-τ (a+b)=0
  · rw [hz];exact V.zero _
  obtain ⟨d,hd,he⟩ := wt_pos hz hs
  have hu : (1:ℝ)<((2^(m*n):ℕ):ℝ) := by
    exact_mod_cast one_lt_pow₀ (by decide : (1:ℕ)<2) (by positivity : m*n≠0)
  exact he.v.mono ((he.revsub ((he.v.pow (2^(m*n))).gt (by nlinarith))).le hh)

lemma tcarry (a b : K) : V (τ a+τ b-(τ (a+b)+2*τ (sr (a*b)))) 2 := by
  have h := lift_sq ((tv _).add (tv _)) (tv _) (tadd (sr a) (sr b)) le_rfl
  rw [←sr_add] at h
  have he : V (4*τ (sr (a*b))) 2 := by
    exact (by simpa using etwo_num 4 2 (by decide) (by decide +kernel) : E (4:L) 2).v.mul0 (tv _)
  rw [show (1:ℝ)+1=2 by norm_num] at h
  convert! h.sub he using 1
  rw [add_sq,←tpow,←tpow,←tpow,sr_sq,sr_sq,sr_sq,sr_mul,tmul]
  ring

end FH
end

noncomputable section
namespace FH
variable {a b : K} {x y z : L} {d r : ℝ}

lemma t_one (h : a+b=1) :
    V (τ a+τ b-1-(2*τ (sr (a*b))+4*τ (sr (sr (a*b))))) 3 := by
  have ht := tcarry (sr a) (sr b)
  rw [←sr_add,←sr_mul,h,show sr 1=1 by simpa using sq_sr 1,t1] at ht
  have hh := lift_sq ((tv _).add (tv _)) (v1.add ((e2.v.mul0 (tv _)).mono (by norm_num))) ht
    (by norm_num)
  rw [show (2:ℝ)+1=3 by norm_num] at hh
  convert! hh using 1
  rw [add_sq,add_sq,←tpow,←tpow,mul_pow,←tpow,sr_sq,sr_sq,sr_sq,sr_mul,tmul]
  ring

lemma t_minus (a : K) : V (-τ a-τ a) 1 := by
  rw [show -τ a-τ a= -(2*τ a) by ring]
  exact (e2.v.mul0 (tv a)).neg

lemma tsub (a b : K) : V (τ a-τ b-τ (a-b)) 1 := by
  have h : a-b=a+b := by grind only
  rw [h]
  convert! (tadd a b).add (t_minus b) using 1
  ring

lemma t_approx (hx : V x 0) (h : V (x-τ a) 1) : R x = a :=
  ((r_iff hx (tv a)).mpr (h.gt (by norm_num))).trans (rt a)

lemma t_sep (h : V (x-τ a) 1) (hs : S x 0) : a=0 := by
  have h0 : S (τ a) 0 := by simpa using hs.sub (h.gt (by norm_num))
  simpa using (r_zero (tv _)).mpr h0

lemma V.to_tau (h : V (x-τ a) 1) (ha : S x 0) : V x 1 := by
  simpa [t_sep h ha] using h

lemma t_sum {ι : Type*} (s : Finset ι) (f : ι → K) :
    V ((∑ i ∈ s, τ (f i))-τ (∑ i ∈ s, f i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using V.zero 1
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    convert! ih.add (tadd (f i) (∑ j ∈ s, f j)) using 1
    ring

end FH
end

noncomputable section
namespace FH
open Finset
variable {x y z w : L} {p r d : ℝ} {n h : ℕ}

lemma V.cross_mul (h : V (x-y) p) (k : V (z-w) r) (hz : V z 0) (hy : V y 0)
    (ha : d ≤ p) (hb : d ≤ r) : V (x*z-y*w) d := by
  rw [show x*z-y*w=(x-y)*z+y*(z-w) by ring]
  exact ((h.mul0 hz).mono ha).add ((k.lmul hy).mono hb)

lemma V.simul (h : V (x-y) p) (k : V (z-w) p) : V (x+z-(y+w)) p := by
  rw [add_sub_add_comm]
  exact h.add k

lemma V.simul_sub (h : V (x-y) p) (k : V (z-w) p) : V (x-z-(y-w)) p := by
  rw [sub_sub_sub_comm]
  exact h.sub k

lemma V.scale (h : V (x-y) p) (k : V z r) : V (z*x-z*y) (r+p) := by
  rw [←mul_sub];exact k.mul h
lemma V.scale' (h : V (x-y) p) (k : V z r) : V (x*z-y*z) (p+r) := by
  rw [←sub_mul];exact h.mul k

lemma V.sq_change (h : V (x-y) p) (hx : V x 0) (hp : 1 ≤ p) :
    V (x^2-y^2) (p+1) := lift_sq hx (hx.congr (h.rev.mono (by linarith))) h hp

lemma V.even_change (h : V (x-y) 1) (hx : V x 0) (hy : V y 0) (en : Even n) :
    V (x^n-y^n) 2 := by
  obtain ⟨m,hm⟩ := even_iff_two_dvd.mp en
  rw [hm,pow_mul,pow_mul]
  exact ((h.sq_change hx le_rfl).change_pow (hx.p0 _) (hy.p0 _) m).mono (by norm_num)

lemma sq_shift (hx : V x 0) (hz : V z 0) : V ((x+2*z)^2-x^2) 2 := by
  exact ((show V (x+2*z-x) 1 by simpa using e2.v.mul0 hz).sq_change
    (hx.add ((e2.v.mul0 hz).mono (by norm_num))) le_rfl).mono (by norm_num)

lemma pow_dbl (hx : V x 0) (hz : V z 0) (h : ℕ) :
    V ((x+z)^(2*(2^h))-(x^(2*(2^h))+2*(x^(2^h)*z^(2^h))+z^(2*(2^h)))) 2 := by
  induction h with
  | zero => simpa [pow_one,add_pow_two,mul_assoc] using (V.zero 2)
  | succ h ih =>
    let m := 2*(2^h)
    have hp : V (x^m+2*(x^(2^h)*z^(2^h))+z^m) 0 :=
      ((hx.p0 _).add ((e2.v.mul0 ((hx.p0 _).mul0 (hz.p0 _))).mono (by norm_num))).add (hz.p0 _)
    have hh := ih.change_pow ((hx.add hz).p0 _) hp 2
    have he := sq_shift ((hx.p0 m).add (hz.p0 m)) ((hx.p0 (2^h)).mul0 (hz.p0 (2^h)))
    rw [pow_succ' 2 h,show 2*(2*2^h)=2*2^h*2 by omega]
    convert! hh.add he using 1
    unfold m
    simp only [pow_mul]
    ring

lemma odd_power (hx : V x 0) (hz : V z d) (hd : 0 ≤ d) (hn : Odd n)
    (hp : p ≤ 2*d) (hp' : p ≤ 1+d) :
    V ((x+z)^n-(x^n+x^(n-1)*z)) p := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by intro e;rw [e] at hn;simp at hn)
  have he : (x+z)^n = ∑ i ∈ range (n+1), z^i*x^(n-i)*n.choose i := by
    rw [add_comm,add_pow]
  let f := fun i => z^i*x^(n-i)*n.choose i
  have hh := Vsum2 (f:=f) (a:=p) (n:=n+1) (by omega) (by
    intro i hi _
    have ht : (2:ℝ) ≤ i := by exact_mod_cast hi
    exact (((hz.pow i).mul0 (hx.p0 _)).mul0 (vnat _)).mono (by nlinarith))
  have hu := ((odd_close hn).mul (hz.mul0 (hx.p0 (n-1)))).mono hp'
  change V ((x+z)^n-_) _
  rw [he]
  convert! hh.add hu using 1
  simp only [f,pow_zero,pow_one,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,
    Nat.choose_one_right,one_mul,mul_one]
  ring

end FH
end

/-! ## The two unit disks in the duplication formula -/

noncomputable section
namespace FH
open Polynomial
variable {x y z : L} {a b : K} {h n : ℕ} {p d : ℝ}

def halfQ (n : ℕ) := 2^(v n-1)
def bit (h : ℕ) : K := if h=1 then 1 else 0

structure Scale (n h : ℕ) : Prop where
  equ : h=halfQ n
  even : Even n
  size : 6 ≤ n

lemma Scale.pos (H : Scale n h) : 0 < h := by rw [H.equ,halfQ];positivity
lemma Scale.q (H : Scale n h) : 2*h=2^v n := by
  have := v_pos (by have := H.size;omega) H.even
  rw [H.equ,halfQ,←pow_succ',Nat.sub_add_cancel this]
lemma Scale.odd (H : Scale n h) : ∃ k, n=2*h*k ∧ Odd k := by
  rw [H.q]
  exact split2 (by have := H.size;omega)
lemma Scale.ge (H : Scale n h) : 2*h ≤ n := H.q.trans_le (pow_le (by have := H.size;omega))
lemma Scale.vone (H : Scale n h) : v n=1 ↔ h=1 := by
  have := v_pos (by have := H.size;omega) H.even
  rw [H.equ,halfQ]
  constructor
  · intro e;rw [e];rfl
  · intro e
    have := (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective
      (show 2^(v n-1)=(2:ℕ)^0 from e)
    omega

structure Disk (x z : L) (a : K) : Prop where
  ne : a ≠ 0
  shift : V (x-(τ a+z)) 1
  small : S z 0

lemma Disk.delta (D : Disk x z a) : S (x-τ a) 0 := by
  convert! (D.shift.gt (by norm_num : (0:ℝ)<1)).add D.small using 1
  ring
lemma Disk.unit (D : Disk x z a) : E x 0 := (te D.ne).congr D.delta
lemma Disk.red (D : Disk x z a) : R x=a := ((r_iff D.unit.v (tv _)).mpr D.delta).trans (rt _)
lemma Disk.near (D : Disk x z a) (hz : V z d) (hd : d ≤ 1) : V (x-τ a) d := by
  convert! (D.shift.mono hd).add hz using 1
  ring
lemma Disk.q_exp (D : Disk x z a) (e : h=2^n) :
    V (x^(2*h)-(τ (a^(2*h))+2*(τ (a^h)*z^h)+z^(2*h))) 2 := by
  rw [e,tpow,tpow]
  exact (D.shift.even_change D.unit.v ((tv _).add D.small.v)
    (even_iff_two_dvd.mpr (dvd_mul_right ..))).trans (pow_dbl (tv _) D.small.v _)

lemma Disk.change (D : Disk x z a) (H : Scale n h) (hz : V z d)
    (hp : p ≤ 1) (hp' : p ≤ ↑(2*h:ℕ)*d) : V (x^n-τ (a^n)) p := by
  have hh := D.q_exp (show h=2^(v n-1) from H.equ)
  have he : V (x^(2*h)-τ (a^(2*h))) p := by
    convert! ((hh.mono (by linarith : p ≤ 2)).add ((e2.v.mul0
      ((tv (a^h)).mul0 (D.small.v.p0 h))).mono hp)).add ((hz.pow (2*h)).mono hp') using 1
    ring
  obtain ⟨m,hm,_⟩ := H.odd
  rw [hm,pow_mul x (2*h) m,pow_mul a (2*h) m,tpow (a^(2*h)) m]
  exact he.change_pow (D.unit.v.p0 (2*h)) (tv (a^(2*h))) m

lemma Disk.T_change (D : Disk x z a) (H : Scale n h) (hz : V z d)
    (hp : p ≤ 1) (hp' : p ≤ ↑(2*h:ℕ)*d) : V (T n x-τ (a^n)) p := by
  rw [T_unit _ D.unit.ne,LL_fp (by have := H.size;omega : n ≠ 0)]
  have hv := (((evenV H.even).mul0 (fp_v H.even D.unit.i0.v)).lmul (D.unit.v.p0 n)).mono hp
  convert! hv.add (D.change H hz hp hp') using 1
  ring

lemma LL_diff_one (H : Scale n h) : V (sb n - 1) 2 := by
  have hn := H.size
  rw [←raabe_zero,T_zero,T_one,LL_fp (by omega : n≠0)]
  have h1 := (ewb (by omega) H.even).v.mono
    (by have : (6:ℝ)≤n := by exact_mod_cast hn
        linarith : 2 ≤ (n:ℝ)-1)
  have h2 := (evenV H.even).mul (fp_one (by omega) H.even)
  rw [show (1:ℝ)+1=2 by norm_num] at h2
  convert! h1.add h2 using 1
  ring

lemma both_red (H : Scale n h) (D : Disk x z a) (D' : Disk (x+1) z b)
    (hr : aeval x (F n)=0) : a^n+b^n=1 := by
  have ht {u : L} {c : K} (Du : Disk u z c) :
      V (T n u) 0 ∧ R (T n u)=c^n := by
    rw [T_unit _ Du.unit.ne]
    have he := LL_exact (by have := H.size;omega : n ≠ 0) H.even Du.unit.i0.v
    refine ⟨(Du.unit.v.p0 _).mul0 he.v,?_⟩
    have h1 : R (LL n u⁻¹)=1 := by
      rw [←r1,r_iff he.v v1,LL_fp (by have := H.size;omega : n≠0),add_sub_cancel_left]
      exact ((evenV H.even).mul0 (fp_v H.even Du.unit.i0.v)).gt (by norm_num)
    rw [r_mul (Du.unit.v.p0 _) he.v,r_pow Du.unit.v,Du.red,h1,mul_one]
  rw [f_root] at hr
  rw [←(ht D).2,←(ht D').2,←r_add (ht D).1 (ht D').1,hr,←r1,r_iff (vsb _) v1]
  exact (LL_diff_one H).gt (by norm_num)

end FH
end

noncomputable section
namespace FH
variable {x z : L} {a : K} {h n : ℕ} {p d : ℝ}

lemma q_simple (D : Disk x z a) (H : Scale n h) (hz : V z d) (hd : 0 ≤ d)
    (hp : p ≤ 2) (hl : p ≤ 1+↑(2*h:ℕ)*d) (hl' : p ≤ 2*(↑(2*h:ℕ)*d)) :
    V (x^n-(τ (a^n)+2*(τ (a^n/a^h)*z^h)+τ (a^n/a^(2*h))*z^(2*h))) p := by
  let q := 2*h
  let u := τ (a^q)
  let y := 2*(τ (a^h)*z^h)+z^q
  have hy : V y (min 1 ((q:ℝ)*d)) :=
    ((e2.v.mul0 ((tv (a^h)).mul0 (D.small.v.p0 h))).mono (min_le_left ..)).add
      ((hz.pow q).mono (min_le_right ..))
  have hq : V (x^q-(u+y)) 2 := by
    unfold u y q
    rw [←add_assoc]
    exact D.q_exp (n:=v n-1) H.equ
  obtain ⟨m,hm,ho⟩ := H.odd
  have hz' : 0 ≤ min 1 ((q:ℝ)*d) := le_min (by norm_num) (by positivity)
  have ht := (hq.change_pow (D.unit.v.p0 _) ((tv (a^q)).add (hy.mono hz')) m).mono hp
  have hw := odd_power (tv (a^q)) hy hz' ho
    (p:=p) (by unfold q;rcases le_total 1 (↑(2*h:ℕ)*d) with hv|hv
               · rw [min_eq_left hv];linarith
               · rw [min_eq_right hv];linarith)
    (by unfold q;rw [add_min];exact le_min (by linarith) hl)
  have he : (τ (a^q))^(m-1) = τ (a^n/a^q) := by
    have hm0 : m ≠ 0 := by intro hm';rw [hm',mul_zero] at hm;have := H.size;omega
    rw [←tpow,hm,pow_mul a (2*h) m,pow_sub₀ (a^q) (pow_ne_zero q D.ne) (by omega : 1≤m),pow_one,div_eq_mul_inv]
  have hu : τ (a^n/a^q)*τ (a^h) = τ (a^n/a^h) := by
    rw [←tmul,show a^q=a^h*a^h by rw [show q=h+h by unfold q;omega,pow_add]]
    congr 1
    field_simp [D.ne]
  rw [←pow_mul,show q*m=n from hm.symm] at ht
  rw [he,←tpow,←pow_mul,show q*m=n from hm.symm] at hw
  convert! ht.trans hw using 1
  unfold y q
  rw [mul_add,show τ (a^n/a^(2*h))*(2*(τ (a^h)*z^h))=2*(τ (a^n/a^h)*z^h) by
    rw [←hu];unfold q;ring]
  ring

end FH
end

noncomputable section
namespace FH
variable {x z : L} {a : K} {h n k : ℕ} {p d : ℝ}

lemma suffix_scale (H : Scale n h) (hn : 12 ≤ n) (hneq : n ≠ 2*h) :
    ∃ k, Scale (n-2*h) k ∧ 2*h ≤ k := by
  have hh := H.pos
  have hg := H.ge
  have hv : v (2*h) = v n := by rw [H.q];exact padicValNat.prime_pow _
  have hm := gap_same (by omega : 0 < 2*h) (by omega : 2*h<n) hv
  rw [hv] at hm
  refine ⟨halfQ (n-2*h),⟨rfl,(Nat.even_sub hg).mpr
    (iff_of_true H.even (even_iff_two_dvd.mpr (dvd_mul_right ..))),?_⟩,?_⟩
  · have hu : 2*(2*h) ≤ n-2*h := by
      conv_lhs => rw [H.q,←pow_succ']
      exact (Nat.pow_le_pow_right (by decide) hm).trans (pow_le (by omega))
    omega
  conv_lhs => rw [H.q]
  rw [halfQ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma suffix_pow (D : Disk x z a) (H : Scale n k) (ha : a^n=1) (hz : V z d) (hd : 0 ≤ d)
    (hp : p ≤ 2) (hl : p ≤ 1+(k:ℝ)*d) (hl' : p ≤ 2*(↑(2*k:ℕ)*d)) :
    V (x^n-(1+τ (1/a^(2*k))*z^(2*k))) p := by
  have ht := q_simple D H hz hd hp (by push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) k]) hl'
  rw [ha,t1] at ht
  have hh := (e2.v.mul ((hz.pow k).lmul (tv (1/a^k)))).mono hl
  convert! ht.add hh using 1
  ring

lemma multi_exp (D : Disk x z a) (H : Scale n h) (G : Scale (n-2*h) k)
    (hk : 2*h ≤ k) (ha : a^n=a^(2*h)) (hz : V z d) (hd : 0 ≤ d)
    (hp : p ≤ 2) (hl : p ≤ 1+↑(2*h:ℕ)*d) (hl' : p ≤ 2*(↑(2*k:ℕ)*d)) :
    V (x^n-(τ (a^(2*h))+2*(τ (a^h)*z^h)+z^(2*h)+
      τ (a^(2*h)/a^(2*k))*z^(2*k)+τ (1/a^(2*k))*z^(2*k+2*h))) p := by
  have he : a^(n-2*h)=1 := by
    apply mul_right_cancel₀ (pow_ne_zero (2*h) D.ne)
    rw [←pow_add,Nat.sub_add_cancel H.ge,ha,one_mul]
  have hdk : ↑(2*h:ℕ)*d ≤ (k:ℝ)*d := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hd
  have ht := suffix_pow D G he hz hd hp (by linarith) hl'
  have hq := D.q_exp (show h=2^(v n-1) from H.equ)
  have hv := (tv (a^(2*h))).add (((e2.v.mul0 ((tv (a^h)).mul0
    (D.small.v.p0 h)))).mono (by norm_num))
  have hh := hq.cross_mul ht (D.unit.v.p0 _) (hv.add (D.small.v.p0 _)) hp le_rfl
  rw [←pow_add,Nat.add_sub_of_le H.ge] at hh
  have hk' : (k:ℝ)*d ≤ ↑(2*k:ℕ)*d := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (by omega : k ≤ 2*k)) hd
  have hw := (e2.v.mul (((hz.pow (2*k)).lmul (tv (1/a^(2*k)))).lmul
    ((tv (a^h)).mul0 (D.small.v.p0 h)))).mono (show p≤_ by linarith)
  convert! hh.add hw using 1
  rw [show τ (a^(2*h)/a^(2*k))=τ (a^(2*h))*τ (1/a^(2*k)) by
    rw [←tmul];congr 1;ring,pow_add]
  ring

end FH
end

noncomputable section
namespace FH
variable {x z : L} {a : K} {h n : ℕ} {p d : ℝ}

lemma fp_mod (hn : 2 ≤ n) (en : Even n) (hx : V x 0) :
    V (fp n x-(x+x^2)) 1 := by
  have hh := fp_close hn en v1
  have ha : V (fc n 1-1) 1 := by
    convert! (fp_one hn en).sub hh using 1
    ring
  convert! ((fp_close hn en hx).add (ha.mul0 (hx.p0 2))).sub (e2.v.mul0 hx) using 1
  ring

lemma Disk.inv_shift (D : Disk x z a) (hz : V z d) (hd : d ≤ 1) :
    V (x⁻¹ - (τ (a⁻¹)+τ (1/a^2)*z)) (min 1 (2*d)) := by
  have he := te D.ne
  have hh := ((hz.mul (D.near hz hd)).mono (by linarith [min_le_right (1:ℝ) (2*d)] :
    min 1 (2*d) ≤ d+d)).add ((D.shift.mul0 he.v).mono (min_le_left ..))
  have hh' := hh.add (((e2.v.mul0 he.v).mul0 D.small.v).mono (min_le_left ..))
  have hu := hh'.neg.div0 (D.unit.mul0 (he.p0 2))
  rw [tinv,tdiv,t1,tpow]
  convert! hu using 1
  field_simp [he.ne,D.unit.ne]
  ring

lemma Disk.fp_shift (D : Disk x z a) (H : Scale n h) (hz : V z d)
    (hd : 0 ≤ d) (hd' : d ≤ 1) :
    V (fp n x⁻¹-(τ (a⁻¹)+τ (1/a^2)+τ (1/a^2)*z)) (min 1 (2*d)) := by
  have h0 := H.size
  have h1 := D.inv_shift hz hd'
  have hi : V (x⁻¹-τ a⁻¹) d := by
    convert! (h1.mono (show d ≤ min 1 (2*d) by exact le_min hd' (by linarith))).add
      (hz.lmul (tv (1/a^2))) using 1
    ring
  have ht : V (x⁻¹^2-τ (1/a^2)) (min 1 (2*d)) := by
    rw [one_div,←inv_pow,tpow,sq_sub_sq]
    have hh : V (x⁻¹+τ a⁻¹) d := by
      convert! hi.add ((e2.v.mul0 (tv a⁻¹)).mono hd') using 1
      ring
    exact (hh.mul hi).mono (by linarith [min_le_right (1:ℝ) (2*d)])
  convert! ((fp_mod (by omega : 2 ≤ n) H.even D.unit.i0.v).mono
    (min_le_left (1:ℝ) (2*d))).add (h1.add ht) using 1
  ring

def low (n h : ℕ) (a : K) (z : L) :=
  2*(τ (bit h*(a^n/a+a^n/a^2))+τ (bit h*(a^n/a^2))*z^h)

lemma correction (D : Disk x z a) (H : Scale n h) (hz : V z d) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hp : p ≤ 2) (hl : p ≤ 1+↑(2*h:ℕ)*d) :
    V (T n x-x^n-low n h a z) p := by
  have hn := H.size
  have he : T n x - x^n = n*(x^n*fp n x⁻¹) := by
    rw [T_unit _ D.unit.ne,LL_fp (by omega : n≠0)]
    ring
  rw [he,low,bit]
  split
  next h1 =>
    have hv := H.vone.mpr h1
    have hg := D.fp_shift H hz hd hd'
    have hm := D.change H hz (min_le_left (1:ℝ) (2*d))
      (by rw [h1];norm_num)
    have hi := hm.cross_mul hg (fp_v H.even D.unit.i0.v) (tv _) le_rfl le_rfl
    have hb : V ((n:L)-2) 2 := by
      have h := digit_nat ((enat (by omega : n≠0)).cast
        (show (v n:ℝ)=↑(1:ℕ) by rw [hv]))
      norm_num at h;exact h
    have ht : p ≤ 1+min 1 (2*d) := by
      rw [add_min];rw [h1] at hl;norm_num at hl;exact le_min (by linarith) hl
    have hu := (hb.mul0 ((D.unit.v.p0 n).mul0 (fp_v H.even D.unit.i0.v))).mono hp
    have hw := (e2.v.mul hi).mono ht
    have hh := (e2.v.mul (tadd (a^n/a) (a^n/a^2))).mono (show p ≤ 1+1 by linarith)
    rw [h1,pow_one,one_mul,one_mul]
    convert! (hu.add hw).add hh using 1
    simp only [tdiv,tinv,t1]
    ring
  next h1 =>
    have h2 := v_pos (by omega) H.even
    have hu : 2 ≤ v n := by have := H.vone.not.mpr h1;omega
    rw [zero_mul,zero_mul,t0,zero_mul,add_zero,mul_zero,sub_zero]
    exact ((evDvd (a:=2) (n:=n) (four_dvd hu)).mul0 ((D.unit.v.p0 n).mul0
      (fp_v H.even D.unit.i0.v))).mono (by norm_num;exact hp)

end FH
end

noncomputable section
namespace FH
open Polynomial
variable {a b : K} {x z : L} {h k n j l : ℕ} {p d : ℝ}

def HH (n i : ℕ) (a b : K) := a^n/a^i + b^n/b^i
def pp (n : ℕ) (a b : K) := sr (a^n*b^n)
def JJ (n h : ℕ) (a b : K) := HH n h a b + bit h * HH n (2*h) a b
def CC (n h : ℕ) (a b : K) := pp n a b + bit h * JJ n h a b
def high (n h : ℕ) (a : K) (x z : L) :=
  x^n-(τ (a^n)+2*(τ (a^n/a^h)*z^h))

structure BR (n h : ℕ) (a b : K) (x z : L) : Prop where
  H : Scale n h
  size : 12 ≤ n
  left : Disk x z a
  right : Disk (x+1) z b
  sum : a+b=1
  root : aeval x (F n)=0

lemma BR.weight (D : BR n h a b x z) : a^n+b^n=1 := both_red D.H D.left D.right D.root
lemma BR.pne (D : BR n h a b x z) : pp n a b ≠ 0 := by
  intro e
  have hx := mul_ne_zero (pow_ne_zero n D.left.ne) (pow_ne_zero n D.right.ne)
  rw [pp] at e
  exact hx (by rw [←sr_sq (a^n*b^n),e];simp)

lemma BR.exc (D : BR n h a b x z) (hc : CC n h a b=0) :
    h=1 ∧ JJ n h a b = pp n a b := by
  unfold CC bit at hc
  split at hc
  · exact ⟨‹_›,by grind only⟩
  · rw [zero_mul,add_zero] at hc
    exact (D.pne hc).elim

def auxC (n h : ℕ) (a : K) := bit h * (a^n/a+a^n/a^2)
def auxJ (n h : ℕ) (a : K) := a^n/a^h+bit h * (a^n/a^2)

lemma CC_eq (n h : ℕ) (a b : K) : CC n h a b = pp n a b + (auxC n h a+auxC n h b) := by
  unfold CC JJ auxC HH bit
  by_cases h1 : h=1
  · simp only [h1,if_true,one_mul,mul_one,pow_one];ring
  simp [h1]
lemma JJ_eq (n h : ℕ) (a b : K) : JJ n h a b = auxJ n h a+auxJ n h b := by
  unfold JJ auxJ HH bit
  by_cases h1 : h=1
  · simp only [h1,if_true,one_mul,mul_one,pow_one];ring
  simp [h1]

lemma branch_err (D : Disk x z a) (H : Scale n h) (hz : V z d) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hp : p ≤ 2) (hl : p ≤ 1+↑(2*h:ℕ)*d) :
    V (T n x - (τ (a^n)+2*(τ (auxC n h a)+τ (auxJ n h a)*z^h)+high n h a x z)) p := by
  have ht := (e2.v.mul ((tadd (a^n/a^h) (bit h * (a^n/a^2))).mul0 (D.small.v.p0 h))).mono
    (by linarith : p≤1+1)
  convert! (correction D H hz hd hd' hp hl).add ht using 1
  unfold high low auxC auxJ
  ring

lemma BR.basic (D : BR n h a b x z) (hz : V z d) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hp : p ≤ 2) (hl : p ≤ 1+↑(2*h:ℕ)*d) :
    V (2*(τ (CC n h a b)+τ (JJ n h a b)*z^h)+
      (high n h a x z+high n h b (x+1) z)) p := by
  have ht := (branch_err D.left D.H hz hd hd' hp hl).add
    (branch_err D.right D.H hz hd hd' hp hl)
  rw [show T n (x+1)=sb n-T n x from eq_sub_of_add_eq' ((f_root n x).mp D.root)] at ht
  have hv := (tcarry (a^n) (b^n)).mono hp
  rw [D.weight,t1] at hv
  have he := (tadd (auxC n h a) (auxC n h b)).add
    (tadd (pp n a b) (auxC n h a+auxC n h b))
  have hj := (tadd (auxJ n h a) (auxJ n h b)).mul0 (D.left.small.v.p0 h)
  have hh := (e2.v.mul (he.add hj)).mono (by linarith : p≤1+1)
  rw [CC_eq,JJ_eq]
  convert! (((LL_diff_one D.H).mono hp).sub ht).sub (hv.add hh) using 1
  unfold pp
  ring

end FH
end

noncomputable section
namespace FH
variable {a b A B X Y : K} {x z : L} {h k n i : ℕ}

lemma sum_pow (hs : a+b=1) (i : ℕ) : a^(2^i)+b^(2^i)=1 := by
  rw [←add_pow_char_pow _ _ 2,hs,one_pow]

lemma ratio_zero (hA : A ≠ 0) (hB : B ≠ 0) (hs : A+B=1) (ht : X+Y=1) :
    X/A+Y/B=0 ↔ X=A := by
  field_simp
  grind only

lemma ratio_H1 (hA : A ≠ 0) (hB : B ≠ 0) (hs : A+B=1) (ht : X+Y=1) :
    X/A+Y/B=1+A*B*(X/A^2+Y/B^2) := by
  field_simp
  grind only

lemma ratio_X (hA : A ≠ 0) (hB : B ≠ 0) (hs : A+B=1) (ht : X+Y=1) :
    X=A^2+(A*B)^2*(X/A^2+Y/B^2) := by
  field_simp
  grind only

lemma BR.Hzero (D : BR n h a b x z) (hi : a^i+b^i=1) :
    HH n i a b=0 ↔ a^n=a^i :=
  ratio_zero (pow_ne_zero _ D.left.ne) (pow_ne_zero _ D.right.ne) hi D.weight
lemma BR.Yeq (D : BR n h a b x z) (hi : a^i+b^i=1) (he : a^n=a^i) : b^n=b^i := by
  have := D.weight
  rw [he] at this
  exact add_left_cancel (this.trans hi.symm)

lemma BR.hs (D : BR n h a b x z) : a^h+b^h=1 := by
  rw [D.H.equ,halfQ]
  exact sum_pow D.sum _
lemma BR.qs (D : BR n h a b x z) : a^(2*h)+b^(2*h)=1 := by
  rw [D.H.q]
  exact sum_pow D.sum _
lemma BR.H1 (D : BR n h a b x z) :
    HH n h a b=1+a^h*b^h*HH n (2*h) a b := by
  unfold HH
  rw [Nat.mul_comm 2 h,pow_mul,pow_mul]
  exact ratio_H1 (pow_ne_zero _ D.left.ne) (pow_ne_zero _ D.right.ne) D.hs D.weight
lemma BR.Xeq (D : BR n h a b x z) :
    a^n=(a^h)^2+(a^h*b^h)^2*HH n (2*h) a b := by
  unfold HH
  rw [Nat.mul_comm 2 h,pow_mul,pow_mul]
  exact ratio_X (pow_ne_zero _ D.left.ne) (pow_ne_zero _ D.right.ne) D.hs D.weight
lemma BR.J (D : BR n h a b x z) :
    JJ n h a b = 1+(a^h*b^h + bit h)*HH n (2*h) a b := by rw [JJ,D.H1];ring

lemma BR.Hnext (D : BR n h a b x z) (h0 : HH n (2*h) a b=0) (hk : a^(2*k)+b^(2*k)=1) :
    HH n (2*k+2*h) a b ≠ 0 := by
  have he := (D.Hzero D.qs).mp h0
  have hf := D.Yeq D.qs he
  have ha := pow_ne_zero (2*h) D.left.ne
  have hb := pow_ne_zero (2*h) D.right.ne
  rw [HH,he,hf,pow_add,pow_add,mul_comm (a^(2*k)),mul_comm (b^(2*k)),←div_div,←div_div,
    div_self ha,div_self hb]
  have hk1 := pow_ne_zero (2*k) D.left.ne
  have hk2 := pow_ne_zero (2*k) D.right.ne
  rw [div_add_div _ _ hk1 hk2,one_mul,mul_one,add_comm,hk]
  exact div_ne_zero one_ne_zero (mul_ne_zero hk1 hk2)

end FH
end

noncomputable section
namespace FH
variable {a b : K} {x z : L} {n h k m : ℕ} {p d : ℝ}

lemma hshift {u : K} (hu : u ≠ 0) (h0 : u^n=u^(2*h)) : u^n/u^h=u^h := by
  rw [h0,show 2*h=h+h by omega,pow_add,mul_div_cancel_right₀ _ (pow_ne_zero h hu)]

lemma hshift' {u : K} (hu : u ≠ 0) (h0 : u^n=u^(2*h)) : u^n/u^(2*k+2*h)=1/u^(2*k) := by
  rw [h0,pow_add,mul_comm (u^(2*k)),←div_div,div_self (pow_ne_zero (2*h) hu)]

def bterm (n i : ℕ) (a : K) (z : L) := τ (a^n/a^i)*z^i

lemma high_multi (D : Disk x z a) (H : Scale n h) (G : Scale (n-2*h) k)
    (hk : 2*h ≤ k) (ha : a^n=a^(2*h)) (hz : V z d) (hd : 0 ≤ d)
    (hp : p ≤ 2) (hl : p ≤ 1+↑(2*h:ℕ)*d) (hl' : p ≤ 2*(↑(2*k:ℕ)*d)) :
    V (high n h a x z-(z^(2*h)+bterm n (2*k) a z+bterm n (2*k+2*h) a z)) p := by
  have hh := multi_exp D H G hk ha hz hd hp hl hl'
  rw [high,bterm,bterm,hshift D.ne ha,hshift' D.ne ha,ha]
  convert! hh using 1
  ring

lemma pure_high (D : Disk x z a) (H : Scale n h) (he : n=2*h) :
    V (high n h a x z-z^(2*h)) 2 := by
  rw [high,hshift D.ne (congrArg (a^·) he),he]
  convert! D.q_exp (show h=2^(v n-1) from H.equ) using 1
  ring

lemma BR.not_pure (D : BR n h a b x z) : n ≠ 2*h := by
  intro he
  have hh := D.size
  have hc : CC n h a b ≠ 0 := by
    intro h0
    have := (D.exc h0).1
    omega
  obtain ⟨d,hd,hz⟩ : ∃ d, 0 < d ∧ d ≤ 1 ∧ V z d := by
    by_cases e : z=0
    · exact ⟨1,by norm_num,le_rfl,by rw [e];exact V.zero _⟩
    obtain ⟨d,hd,hz⟩ := wt_pos e D.left.small
    exact ⟨min d 1,lt_min hd (by norm_num),min_le_right ..,hz.v.mono (min_le_left ..)⟩
  have hq : (1:ℝ) < 1+↑(2*h:ℕ)*d := by
    have hp : 0 < (↑(2*h:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < 2*h)
    linarith [mul_pos hp hd]
  have hb := (D.basic hz.2 hd.le hz.1 (min_le_left ..) (min_le_right ..)).gt
    (show (1:ℝ)<min 2 (1+↑(2*h:ℕ)*d) by exact lt_min (by norm_num) hq)
  have hp := ((pure_high D.left D.H he).add (pure_high D.right D.H he)).gt (by norm_num : (1:ℝ)<2)
  have hu := (e2.v.mul (hz.2.pow (2*h))).gt hq
  have ht := (e2.v.mul ((hz.2.pow h).lmul (tv (JJ n h a b)))).gt
    (show (1:ℝ)<1+h*d by
      have h1 : (0:ℝ)<h := by exact_mod_cast D.H.pos
      linarith [mul_pos h1 hd])
  apply lt_irrefl (1:ℝ)
  apply (e2.mul0 (te hc)).lt
  convert! ((hb.sub hp).sub hu).sub ht using 1
  ring

lemma bterm_join (hz : V z d) (i : ℕ) (hp : p ≤ 1+(i:ℝ)*d) :
    V (bterm n i a z+bterm n i b z-τ (HH n i a b)*z^i) p := by
  rw [bterm,bterm,HH,←add_mul,←sub_mul]
  exact ((tadd _ _).mul (hz.pow _)).mono hp

structure Branch (n h m : ℕ) (a b : K) (x z : L) : Prop extends BR n h a b x z where
  nz : HH n m a b ≠ 0
  mode : (m=2*h) ∨ (HH n (2*h) a b=0 ∧ ∃ k, Scale (n-2*h) k ∧ 2*h ≤ k ∧
    (m=2*k ∨ (m=2*k+2*h ∧ HH n (2*k) a b=0)))

lemma BR.branch (D : BR n h a b x z) : ∃ m, Branch n h m a b x z := by
  by_cases e : HH n (2*h) a b=0
  · obtain ⟨k,hk,hq⟩ := suffix_scale D.H D.size D.not_pure
    by_cases h0 : HH n (2*k) a b=0
    · have hs : a^(2*k)+b^(2*k)=1 := by rw [hk.q];exact sum_pow D.sum _
      exact ⟨_,D,D.Hnext e hs,.inr ⟨e,k,hk,hq,.inr ⟨rfl,h0⟩⟩⟩
    exact ⟨_,D,h0,.inr ⟨e,k,hk,hq,.inl rfl⟩⟩
  exact ⟨_,D,e,.inl rfl⟩

end FH
end

noncomputable section
namespace FH
variable {a b : K} {x z : L} {n h k m : ℕ} {p d : ℝ}

lemma Branch.lower (B : Branch n h m a b x z) : 2*h ≤ m := by
  rcases B.mode with e|⟨_,k,_,_,e|⟨e,_⟩⟩ <;> omega
lemma Branch.even_m (B : Branch n h m a b x z) : Even m := by
  rw [Nat.even_iff]
  rcases B.mode with e|⟨_,k,_,_,e|⟨e,_⟩⟩ <;> omega
lemma Branch.jone (B : Branch n h m a b x z) (hm : m ≠ 2*h) : JJ n h a b=1 := by
  rw [B.toBR.J,(B.mode.resolve_left hm).1,mul_zero,add_zero]

lemma Branch.leading (B : Branch n h m a b x z) (hz : V z d) (hd : 0 ≤ d)
    (hp : p ≤ 2) (hl : p ≤ 1+↑(2*h:ℕ)*d) (hm : p ≤ ↑(m+2*h:ℕ)*d) :
    V (high n h a x z+high n h b (x+1) z-τ (HH n m a b)*z^m) p := by
  rcases B.mode with rfl | ⟨h0,k,G,hk,hm'⟩
  · have h2 : p ≤ 2*(↑(2*h:ℕ)*d) := by rw [Nat.cast_add] at hm;linarith
    have ht := (q_simple B.left B.H hz hd hp hl h2).add
      (q_simple B.right B.H hz hd hp hl h2)
    convert! ht.add (bterm_join (n:=n) (a:=a) (b:=b) hz (2*h) hl) using 1
    unfold high bterm
    ring
  have he := (B.toBR.Hzero B.toBR.qs).mp h0
  have hf := B.toBR.Yeq B.toBR.qs he
  have h2 : p ≤ 2*(↑(2*k:ℕ)*d) := by
    have ht : (↑(m+2*h:ℕ):ℝ) ≤ 2*↑(2*k:ℕ) := by
      exact_mod_cast (show m+2*h ≤ 2*(2*k) by rcases hm' with e|⟨e,_⟩ <;> omega)
    linarith [mul_le_mul_of_nonneg_right ht hd]
  have hh := (high_multi B.left B.H G hk he hz hd hp hl h2).add
    (high_multi B.right B.H G hk hf hz hd hp hl h2)
  have hw (i : ℕ) (hi : 2*h ≤ i) : p ≤ 1+(i:ℝ)*d :=
    hl.trans (by gcongr)
  have hu := bterm_join (n:=n) (a:=a) (b:=b) hz (2*k) (hw _ (by omega))
  have hv := bterm_join (n:=n) (a:=a) (b:=b) hz (2*k+2*h) (hw _ (by omega))
  have hz2 := (e2.v.mul (hz.pow (2*h))).mono hl
  rcases hm' with rfl|⟨rfl,ht⟩
  · have hw' := ((hz.pow (2*k+2*h)).lmul (tv (HH n (2*k+2*h) a b))).mono hm
    convert! ((((hh.add hu).add hv).add hz2).add hw') using 1
    ring
  rw [ht,t0,zero_mul,sub_zero] at hu
  convert! (((hh.add hu).add hv).add hz2) using 1
  ring

lemma Branch.expansion (B : Branch n h m a b x z) (hz : V z d) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hp : p ≤ 2) (hl : p ≤ 1+↑(2*h:ℕ)*d) (hm : p ≤ ↑(m+2*h:ℕ)*d) :
    V (2*(τ (CC n h a b)+τ (JJ n h a b)*z^h)+τ (HH n m a b)*z^m) p := by
  convert! (B.toBR.basic hz hd hd' hp hl).sub (B.leading hz hd hp hl hm) using 1
  ring

end FH
end

noncomputable section
namespace FH
variable {a b : K} {x z : L} {n h k m : ℕ} {p d : ℝ}

lemma Branch.integral (B : Branch n h m a b x z) (hz : V z 1) :
    h=1 ∧ CC n h a b=0 ∧ JJ n h a b=pp n a b := by
  have hh : (1:ℝ) ≤ h := by exact_mod_cast B.H.pos
  have hm : (2:ℝ) ≤ m := by exact_mod_cast (show 2≤m by have := B.H.pos;have := B.lower;omega)
  have hv := B.expansion hz (by norm_num) le_rfl (p:=2) le_rfl (by push_cast;linarith)
    (by push_cast;linarith)
  have hj := (e2.v.mul ((hz.pow h).lmul (tv (JJ n h a b)))).mono (by linarith : (2:ℝ) ≤ 1+h*1)
  have hg := ((hz.pow m).lmul (tv (HH n m a b))).mono (by linarith : (2:ℝ) ≤ m*1)
  have hc : V (2*τ (CC n h a b)) 2 := by
    convert! (hv.sub hj).sub hg using 1
    ring
  have he : CC n h a b=0 := by
    by_contra ht
    exact (by norm_num : ¬(2:ℝ)≤1) ((e2.mul0 (te ht)).le hc)
  exact ⟨(B.toBR.exc he).1,he,(B.toBR.exc he).2⟩

lemma Branch.dist (B : Branch n h m a b x z) (hz : E z d) (hd : 0 < d) (hd' : d < 1) :
    (CC n h a b ≠ 0 ∧ (m:ℝ)*d=1) ∨ (CC n h a b=0 ∧ h=1 ∧ (m:ℝ)*d=1+d) := by
  have hh : (1:ℝ) ≤ h := by exact_mod_cast B.H.pos
  have hq : d < ↑(2*h:ℕ)*d := by push_cast;nlinarith
  have hu : (m:ℝ)*d < ↑(m+2*h:ℕ)*d := by rw [Nat.cast_add];linarith
  let t := 2*(τ (CC n h a b)+τ (JJ n h a b)*z^h)
  let u := τ (HH n m a b)*z^m
  have he : E u ((m:ℝ)*d) := (hz.pow m).lmul (te B.nz)
  have H (r : ℝ) (ht : E t r) (hr : r ≤ 1+d) : (m:ℝ)*d=r := by
    let p := min (min 2 (1+↑(2*h:ℕ)*d)) (↑(m+2*h:ℕ)*d)
    have hv : V (t+u) p := B.expansion hz.v hd.le hd'.le
      ((min_le_left ..).trans (min_le_left ..)) ((min_le_left ..).trans (min_le_right ..))
      (min_le_right ..)
    rcases lt_trichotomy ((m:ℝ)*d) r with hl|hl|hl
    · have hs : (m:ℝ)*d < p := lt_min (lt_min (by linarith) (by linarith)) hu
      rw [add_comm] at hv
      exact (hs.not_ge ((he.add (ht.v.gt hl)).le hv)).elim
    · exact hl
    · have hs : r < p := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
      exact (hs.not_ge ((ht.add (he.v.gt hl)).le hv)).elim
  by_cases hc : CC n h a b=0
  · obtain ⟨h1,hj⟩ := B.toBR.exc hc
    refine .inr ⟨hc,h1,H _ ?_ le_rfl⟩
    unfold t
    rw [hc,t0,zero_add,hj,h1,pow_one]
    exact e2.mul (hz.lmul (te B.toBR.pne))
  · refine .inl ⟨hc,H _ ?_ (by linarith)⟩
    exact e2.mul0 ((te hc).add (((hz.v.pow h).lmul (tv _)).gt (by nlinarith)))

end FH
end

noncomputable section
namespace FH
variable {a b : K} {x z : L} {j l h k m i : ℕ} {d : ℝ}

lemma Branch.digit (B : Branch j h m a b x z) (hz : E z d) (hd : 0 < d) (hd' : d < 1)
    (hm : (m:ℝ)*d=1) :
    V (z^m/2-(τ (CC j h a b / HH j m a b)+τ (JJ j h a b / HH j m a b)*z^h))
      (↑(2*h:ℕ)*d) := by
  have hq : ↑(2*h:ℕ)*d ≤ 1 := by
    rw [←hm];exact mul_le_mul_of_nonneg_right (by exact_mod_cast B.lower) hd.le
  have ht := B.expansion hz.v hd.le hd'.le (show 1+↑(2*h:ℕ)*d≤2 by linarith) le_rfl
    (by rw [Nat.cast_add];linarith)
  have h1 := ((tv (CC j h a b)).add ((tv (JJ j h a b)).mul0 (B.left.small.v.p0 h)))
  have he : E (4:L) 2 := by simpa using etwo_num 4 2 (by decide) (by decide +kernel)
  have hh := ht.sub ((he.v.mul0 h1).mono (by linarith))
  have hv := te B.nz
  have hu := (hh.div (e2.mul0 hv)).mono
    (by linarith : ↑(2*h:ℕ)*d ≤ 1+↑(2*h:ℕ)*d-1)
  rw [tdiv,tdiv]
  convert! hu using 1
  field_simp [hv.ne]
  ring

lemma first_match {u v' w y : K} (hz : E z d) (hd : 0 < d) (hh : 0 < h) (hk : h ≤ k)
    (hj : V (x-(τ u+τ v'*z^h)) (↑(2*h:ℕ)*d))
    (hl : V (x-(τ w+τ y*z^k)) (↑(2*k:ℕ)*d)) :
    u=w ∧ (h<k → v'=0) ∧ (h=k → v'=y) := by
  have hm : (0:ℝ) < h := by exact_mod_cast hh
  have hm' : (h:ℝ) ≤ k := by exact_mod_cast hk
  have hp := mul_pos hm hd
  have ht := (hj.gt (by push_cast;linarith : (h:ℝ)*d < ↑(2*h:ℕ)*d)).rev.trans
    (hl.gt (by push_cast;nlinarith : (h:ℝ)*d < ↑(2*k:ℕ)*d))
  have hu : u=w := by
    apply lift_gap
    convert! ((ht.mono hp.le).sub (((hz.v.pow h).lmul (tv v')).gt hp)).add
      (((hz.v.pow k).lmul (tv y)).gt (by nlinarith)) using 1
    ring
  subst w
  rw [add_sub_add_left_eq_sub] at ht
  refine ⟨rfl,fun hlt => ?_,fun he => ?_⟩
  · by_contra he
    have hh' : (h:ℝ)*d < k*d := mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hd
    exact lt_irrefl _ ((((hz.pow h).lmul (te he)).sub
      (((hz.v.pow k).lmul (tv y)).gt hh')).lt ht)
  subst k
  rw [←sub_mul] at ht
  have hv := ht.div (hz.pow h)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero h hz.ne),sub_self] at hv
  exact lift_gap _ _ hv

lemma dist_match (hd : 0 < d) (hd' : d < 1) (B : Branch j h m a b x z)
    (C : Branch l k i a b x z) (hz : E z d) : m=i := by
  have hu := Nat.even_iff.mp B.even_m
  have hv := Nat.even_iff.mp C.even_m
  have ht (u v : ℕ) (h : (u:ℝ)*d=(v:ℝ)*d) : u=v := by exact_mod_cast mul_right_cancel₀ hd.ne' h
  rcases B.dist hz hd hd' with ⟨_,hb⟩|⟨_,_,hb⟩ <;>
    rcases C.dist hz hd hd' with ⟨_,hc⟩|⟨_,_,hc⟩
  · exact ht _ _ (hb.trans hc.symm)
  · have := ht (m+1) i (by push_cast;linarith)
    omega
  · have := ht m (i+1) (by push_cast;linarith)
    omega
  · exact ht _ _ (hb.trans hc.symm)

end FH
end

noncomputable section
namespace FH
variable {a b : K} {x z : L} {j l h k m i : ℕ} {d : ℝ}

lemma ordered_match (B : Branch j h m a b x z) (C : Branch l k m a b x z) (hz : E z d)
    (hd : 0 < d) (hd' : d < 1) (hm : (m:ℝ)*d=1) (hk : h ≤ k) :
    h=k ∧ a^j=a^l := by
  obtain ⟨_,hl,he⟩ := first_match hz hd B.H.pos hk (B.digit hz hd hd' hm) (C.digit hz hd hd' hm)
  have hk' : h=k := by
    by_contra hn
    have hh := C.lower
    have hu := hl (by omega)
    rw [B.jone (by omega)] at hu
    exact div_ne_zero one_ne_zero B.nz hu
  subst k
  refine ⟨rfl,?_⟩
  by_cases h0 : m=2*h
  · subst m
    have h1 := B.nz
    have h2 := C.nz
    have hx := (div_eq_div_iff h1 h2).mp (he rfl)
    rw [B.toBR.J,C.toBR.J] at hx
    rw [B.toBR.Xeq,C.toBR.Xeq]
    have hh : HH l (2*h) a b=HH j (2*h) a b := by linear_combination hx
    rw [hh]
  have hh := (B.toBR.Hzero B.toBR.qs).mp (B.mode.resolve_left h0).1
  have hh' := (C.toBR.Hzero C.toBR.qs).mp (C.mode.resolve_left h0).1
  exact hh.trans hh'.symm

lemma aligned (B : Branch j h m a b x z) (C : Branch l k m a b x z) (hz : E z d)
    (hd : 0 < d) (hd' : d < 1) : h=k ∧ a^j=a^l ∧ b^j=b^l := by
  suffices h0 : h=k ∧ a^j=a^l by
    refine ⟨h0.1,h0.2,?_⟩
    have he := B.toBR.weight
    rw [h0.2] at he
    exact add_left_cancel (he.trans C.toBR.weight.symm)
  rcases B.dist hz hd hd' with ⟨_,hm⟩|⟨_,h1,hm⟩
  · rcases le_total h k with hk|hk
    · exact ordered_match B C hz hd hd' hm hk
    obtain ⟨h',he⟩ := ordered_match C B hz hd hd' hm hk
    exact ⟨h'.symm,he.symm⟩
  have h2 : k=1 := by rcases C.dist hz hd hd' with ⟨_,he⟩|⟨_,he,_⟩ <;> first | assumption | linarith
  subst h
  subst k
  have hh : m≠2*1 := by intro he;rw [he] at hm;norm_num at hm;linarith
  have hj := (B.toBR.Hzero B.toBR.qs).mp (B.mode.resolve_left hh).1
  have hl := (C.toBR.Hzero C.toBR.qs).mp (C.mode.resolve_left hh).1
  exact ⟨rfl,hj.trans hl.symm⟩

lemma suffix_match (B : Branch j h m a b x z) (C : Branch l h m a b x z)
    (hm : m≠2*h) : ∃ k, 2*h ≤ k ∧ Scale (j-2*h) k ∧ Scale (l-2*h) k ∧
      (m=2*k ∨ (m=2*k+2*h ∧ HH j (2*k) a b=0)) := by
  obtain ⟨_,u,hu,h1,he⟩ := B.mode.resolve_left hm
  obtain ⟨_,w,hw,h2,hf⟩ := C.mode.resolve_left hm
  have ho (i r : ℕ) (hi : Scale r i) : 2*h ≤ i → 2*h ∣ i := by
    rw [B.H.q,hi.equ,halfQ]
    exact fun h => pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp h)
  have hv : u=w := by
    have hh := B.H.pos
    obtain ⟨s,hs⟩ := ho _ _ hu h1
    obtain ⟨t,ht⟩ := ho _ _ hw h2
    rcases lt_trichotomy s t with hlt|rfl|hgt
    · have hp : u+2*h ≤ w := by rw [hs,ht,←Nat.mul_succ];exact Nat.mul_le_mul_left _ hlt
      rcases he with e|⟨e,_⟩ <;> rcases hf with f|⟨f,_⟩ <;> omega
    · exact hs.trans ht.symm
    · have hp : w+2*h ≤ u := by rw [hs,ht,←Nat.mul_succ];exact Nat.mul_le_mul_left _ hgt
      rcases he with e|⟨e,_⟩ <;> rcases hf with f|⟨f,_⟩ <;> omega
  subst w
  exact ⟨u,h1,hu,hw,he⟩

end FH
end

noncomputable section
namespace FH
open Polynomial
variable {a b : K} {x z : L} {j l h k m i : ℕ} {d : ℝ}

lemma coeff_gap (hj : 0 < j) (hl : j < l) (ej : Even j) (el : Even l) {t : L} (ht : V t 0) :
    V (LL l t-LL j t) (v (l-j):ℝ) := by
  have hh := (fd_pair hj hl ej el le_rfl (Pair.of_const (d:=0) ht)).l
  rw [mul_zero,add_zero] at hh
  rw [LL_fp (by omega : l ≠ 0),LL_fp hj.ne']
  convert! ((gap_E hl).v.mul0 (fp_v el ht)).add (hh.lmul (vnat j)) using 1
  ring

lemma sb_gap (hj : 12 ≤ j) (hl : j < l) (hl' : l < 64*j) (ej : Even j) (el : Even l) :
    V (sb l-sb j) (v (l-j):ℝ) := by
  have hs : v (l-j) ≤ j-3 := gap_val hj (gap_lt hl hl')
  have hh : (v (l-j):ℝ)+1 ≤ j := by exact_mod_cast (by omega : v (l-j)+1≤j)
  have hh' : (j:ℝ)<l := by exact_mod_cast hl
  rw [←raabe_zero,←raabe_zero,T_zero,T_zero,T_one,T_one,add_sub_add_comm]
  exact (((ewb (by omega) el).v.mono (by linarith)).sub
    ((ewb (by omega) ej).v.mono (by linarith))).add (coeff_gap (by omega) hl ej el v1)

def move (j l : ℕ) (x : L) := T j x*(x^(l-j)-1)
lemma move_err (hj : 0 < j) (hl : j < l) (ej : Even j) (el : Even l) (hx : E x 0) :
    V (T l x - T j x - move j l x) (v (l-j):ℝ) := by
  have he : x^j*x^(l-j)=x^l := by rw [←pow_add,Nat.add_sub_of_le hl.le]
  rw [move,T_unit _ hx.ne,T_unit _ hx.ne]
  convert! (coeff_gap hj hl ej el hx.i0.v).lmul (hx.v.p0 l) using 1
  linear_combination -LL j x⁻¹*he

lemma move_sum (B : BR j h a b x z) (C : BR l h a b x z)
    (hl : j < l) (hl' : l < 64*j) :
    V (move j l x+move j l (x+1)) (v (l-j):ℝ) := by
  have hh {y : L} := move_err (x:=y) (by have := B.size;omega : 0 < j) hl B.H.even C.H.even
  have ht := (hh B.left.unit).add (hh B.right.unit)
  have he := sb_gap B.size hl hl' B.H.even C.H.even
  rw [←(f_root l x).mp C.root,←(f_root j x).mp B.root] at he
  convert! he.sub ht using 1
  ring

lemma gap_factor (B : BR j h a b x z) (hl : j < l)
    (G : Scale (j-2*h) k) (G' : Scale (l-2*h) k) :
    ∃ u : ℕ, 0 < u ∧ l-j=2*k*2*u ∧ v (l-j)=v (j-2*h)+1+v u := by
  have hj := B.H.ge
  have hh := G.size
  have hv : v (j-2*h)=v (l-2*h) := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
    (G.q.symm.trans G'.q)
  have he := gap_same (by omega : 0 < j-2*h) (by omega : j-2*h<l-2*h) hv
  rw [show l-2*h-(j-2*h)=l-j by omega] at he
  obtain ⟨hu,hw⟩ := split_dyadic (by omega : 0 < l-j) he
  rw [pow_succ,←G.q] at hu hw
  exact ⟨_,by by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero] at hu;omega,hu,
    hw.symm.trans (add_comm ..)⟩

end FH
end

noncomputable section
namespace FH
open Finset
variable {a : K} {x z : L} {j l h k m i : ℕ} {d p r u : ℝ}

lemma generic_bp (hm : 0 < m) (hu : 1 ≤ u) (hx : V x u) :
    V (bp x m 1 m-1) (u-1) := by
  rw [bp,←sum_erase_add _ _ (mem_range.mpr hm),bin0,one_pow,mul_one,add_sub_cancel_right]
  apply V.sum
  intro i hi
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by have := (mem_erase.mp hi).1;omega)
  rw [one_pow,mul_one,bin,fall_cast hm.ne']
  exact (((hx.pow i).mul0 (vnat _)).div (efac i)).mono (by nlinarith [fac_val i])

lemma power_approx (hm : 0 < m) (hu : 1 ≤ u) (hx : V (x-1) u) :
    V ((x^m-1)/m-(x-1)) (u+(u-1)) := by
  have ht := bin_power (x-1) 1 hm le_rfl
  rw [mul_one,add_sub_cancel] at ht
  conv_lhs => enter [1,1,1];rw [ht]
  convert! hx.mul (generic_bp hm hu hx) using 1
  field_simp [(enat hm.ne').ne]
  ring

structure CostB (h k : ℕ) (d r u p : ℝ) : Prop where
  eq : r = ↑(2*k:ℕ)*d
  pos : 0 < d
  range : 1/2 < r ∧ r ≤ 4/3
  lead : u = min (1+r) (2*r)
  cap : p ≤ 3
  pr : p ≤ 2*u-1
  pw : p ≤ u+↑(2*h:ℕ)*d
  pe : p ≤ 1+r/2+min 1 r

def inc (a : K) (x : L) (k : ℕ) := x^(2*k)/τ (a^(2*k))-1
def dis (a : K) (z : L) (k : ℕ) := z^(2*k)/τ (a^(2*k))

lemma inc_val (D : Disk x z a) (hk : k=2^i) (hz : V z d)
    (hr : r=↑(2*k:ℕ)*d) (hl : r ≤ 4/3) :
    V (inc a x k-dis a z k) (1+r/2) ∧ V (dis a z k) r ∧ V (inc a x k) r := by
  have hv := te (pow_ne_zero (2*k) D.ne)
  have he := D.q_exp hk
  have hr' : (k:ℝ)*d=r/2 := by rw [hr];push_cast;ring
  have hh := (he.mono (by linarith : 1+r/2 ≤ 2)).add
    ((e2.v.mul ((hz.pow k).lmul (tv (a^k)))).mono (by linarith))
  have hw : V (inc a x k-dis a z k) (1+r/2) := by
    rw [inc,dis]
    convert! hh.div0 hv using 1
    field_simp [hv.ne]
    ring
  have ht : V (dis a z k) r := ((hz.pow _).div0 hv).mono hr.le
  exact ⟨hw,ht,ht.congr (hw.mono (by linarith))⟩

def poly2 (t : L) := 2*t+t^2
lemma inc_square (G : CostB h k d r u p) (D : Disk x z a) (hk : k=2^i) (hz : V z d) :
    V ((x^(2*k)/τ (a^(2*k)))^2-1-poly2 (dis a z k)) p ∧
    V ((x^(2*k)/τ (a^(2*k)))^2-1) u := by
  obtain ⟨he,hv,ht⟩ := inc_val D hk hz G.eq G.range.2
  have hs : V (inc a x k+dis a z k+2) (min 1 r) :=
    ((ht.add hv).mono (min_le_right ..)).add (e2.v.mono (min_le_left ..))
  constructor
  · convert! (he.mul hs).mono G.pe using 1
    unfold inc poly2
    ring
  rw [G.lead]
  convert! ((e2.v.mul ht).mono (min_le_left ..)).add
    ((ht.mul ht).mono (by linarith [min_le_right (1+r) (2*r)] : min (1+r) (2*r) ≤ r+r)) using 1
  unfold inc
  ring

end FH
end

noncomputable section
namespace FH
variable {a b : K} {x z : L} {j l h k m i : ℕ} {d p r u : ℝ}

lemma move_approx (D : Disk x z a) (H : Scale j h) (G : CostB h k d r u p)
    (hz : V z d) (hk : k=2^i) (hw : a^j=a^l) (hl : j<l)
    (hm : 0 < m) (he : l-j=2*k*2*m) :
    V (move j l x/m-τ (a^j)*poly2 (dis a z k)) p := by
  have heq : a^(l-j)=1 := by
    apply mul_right_cancel₀ (pow_ne_zero j D.ne)
    rw [←pow_add,Nat.sub_add_cancel hl.le,one_mul,hw]
  have hd : ((x^(2*k)/τ (a^(2*k)))^2)^m = x^(l-j) := by
    rw [←pow_mul,div_pow,←pow_mul x,←tpow,←pow_mul a,←mul_assoc,←he,heq,t1,div_one]
  obtain ⟨he1,he2⟩ := inc_square G D hk hz
  have hu : 1 ≤ u := by
    rw [G.lead]
    have := G.range.1
    exact le_min (by linarith) (by linarith)
  have hb := power_approx hm hu he2
  rw [hd] at hb
  have hv := he2.congr (hb.mono (by linarith))
  have hp : p ≤ u+(u-1) := by linarith [G.pr]
  have hpu : p ≤ 1+u := by linarith [G.pr,G.cap]
  have h1 := D.T_change H hz (show p-u≤1 by linarith) (by linarith [G.pw])
  have h2 := (hb.mono hp).trans he1
  convert! ((h1.mul hv).mono (show p≤p-u+u by linarith)).add (h2.lmul (tv (a^j))) using 1
  unfold move
  ring

lemma multi_sum (B : BR j h a b x z) (C : BR l h a b x z)
    (hl : j < l) (hl' : l < 64*j) (G : CostB h k d r u p) (hz : V z d)
    (hk : 2*h ≤ k) (Gj : Scale (j-2*h) k) (Gl : Scale (l-2*h) k)
    (ha : a^j=a^l) (hb : b^j=b^l) :
    V (2*(τ (HH j (2*k) a b)*z^(2*k))+τ (HH j (2*(2*k)) a b)*z^(2*(2*k))) p := by
  obtain ⟨m,hm,he,hv⟩ := gap_factor B hl Gj Gl
  have hh := B.H.pos
  have hk' : 2 ≤ v (j-2*h) := by
    have ht : 2^2 ≤ (2:ℕ)^v (j-2*h) := by rw [←Gj.q];norm_num;omega
    exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp ht
  have h3 : p ≤ (v (l-j):ℝ)-v m := by
    have hh' : 3+v m ≤ v (l-j) := by omega
    linarith [G.cap,show (3:ℝ)+v m ≤ v (l-j) by exact_mod_cast hh']
  have h1 := move_approx B.left B.H G hz (show k=2^(v (j-2*h)-1) from Gj.equ) ha hl hm he
  have h2 := move_approx B.right B.H G hz (show k=2^(v (j-2*h)-1) from Gj.equ) hb hl hm he
  have hw := (((move_sum B C hl hl').div (enat hm.ne')).mono h3).sub (h1.add h2)
  have hu : p ≤ 1+u := by
    have ht : 1 ≤ u := by rw [G.lead]; have := G.range.1; exact le_min (by linarith) (by linarith)
    linarith [G.pr,G.cap]
  have hu1 := G.lead.trans_le (min_le_left ..)
  have hu2 := G.lead.trans_le (min_le_right ..)
  have hd := G.eq
  have ht1 := (e2.v.mul ((tadd (a^j/a^(2*k)) (b^j/b^(2*k))).mul
    (hz.pow (2*k)))).mono (by linarith : p ≤ 1+(1+↑(2*k:ℕ)*d))
  have ht2 := ((tadd (a^j/a^(2*(2*k))) (b^j/b^(2*(2*k)))).mul
    (hz.pow (2*(2*k)))).mono (by rw [Nat.cast_mul,Nat.cast_ofNat];linarith : p≤1+↑(2*(2*k):ℕ)*d)
  convert! hw.sub (ht1.add ht2) using 1
  unfold HH poly2 dis
  simp only [tdiv,show 2*(2*k)=(2*k)*2 by omega,pow_mul a (2*k) 2,pow_mul b (2*k) 2,
    pow_mul z (2*k) 2,tpow (a^(2*k)) 2,tpow (b^(2*k)) 2]
  ring

end FH
end

noncomputable section
namespace FH
variable {a b : K} {x z : L} {j l h k m : ℕ} {d r : ℝ}

lemma cost_exists (hh : 0 < h) (hd : 0 < d) (hr : r=↑(2*k:ℕ)*d)
    (hr' : 1/2 < r ∧ r ≤ 4/3) :
    ∃ u p, CostB h k d r u p ∧ u < p := by
  let u := min (1+r) (2*r)
  have h1 : 1 < u := lt_min (by linarith [hr'.1]) (by linarith [hr'.1])
  have h2 : u ≤ 1+r := min_le_left ..
  have h3 : u ≤ 2*r := min_le_right ..
  have ht : 0 < ↑(2*h:ℕ)*d := by positivity
  let p := min (min 3 (2*u-1)) (min (u+↑(2*h:ℕ)*d) (1+r/2+min 1 r))
  refine ⟨u,p,⟨hr,hd,hr',rfl,?_,?_,?_,?_⟩,?_⟩
  · exact (min_le_left ..).trans (min_le_left ..)
  · exact (min_le_left ..).trans (min_le_right ..)
  · exact (min_le_right ..).trans (min_le_left ..)
  · exact (min_le_right ..).trans (min_le_right ..)
  unfold p
  rw [add_min (1+r/2)]
  exact lt_min (lt_min (by linarith [hr'.2]) (by linarith))
    (lt_min (by linarith) (lt_min (by linarith [hr'.2]) (by linarith [hr'.2])))

lemma multi_range (B : Branch j h m a b x z) (hz : E z d) (hd : 0<d) (hd' : d<1)
    (hk : 2*h ≤ k) (hr : r=↑(2*k:ℕ)*d)
    (hm : m=2*k ∨ (m=2*k+2*h ∧ HH j (2*k) a b=0)) :
    1/2 < r ∧ r ≤ 4/3 ∧ (1<r → m=2*k) ∧ (r<1 → HH j (2*k) a b=0) ∧
      (r=1 → m=2*k) := by
  have hh : (1:ℝ) ≤ h := by exact_mod_cast B.H.pos
  have ht : (2:ℝ)*h ≤ k := by exact_mod_cast hk
  have hs := mul_le_mul_of_nonneg_right ht hd.le
  have hu := mul_le_mul_of_nonneg_right hh hd.le
  rw [Nat.cast_mul,Nat.cast_ofNat] at hr
  rcases hm with rfl|⟨rfl,he⟩ <;>
    rcases B.dist hz hd hd' with ⟨_,hm⟩|⟨_,_,hm⟩ <;> push_cast at hm
  · exact ⟨by linarith,by linarith,fun _ => rfl,by intro h;linarith,fun _ => rfl⟩
  · exact ⟨by linarith,by linarith,fun _ => rfl,by intro h;linarith,fun _ => rfl⟩
  · exact ⟨by linarith,by linarith,by intro h;linarith,fun _ => he,by intro h;linarith⟩
  · exact ⟨by linarith,by linarith,by intro h;linarith,fun _ => he,by intro h;linarith⟩

lemma BR.next_ne (B : BR j h a b x z) (G : Scale (j-2*h) k) (he : HH j (2*k) a b=0) :
    HH j (2*(2*k)) a b≠0 := by
  have hs : a^(2*k)+b^(2*k)=1 := by rw [G.q];exact sum_pow B.sum _
  have hs' : a^(2*(2*k))+b^(2*(2*k))=1 := by rw [G.q,←pow_succ'];exact sum_pow B.sum _
  intro hu
  have hb := (B.Hzero hs).mp he
  have hc := (B.Hzero hs').mp hu
  rw [mul_comm 2 (2*k),pow_mul a (2*k) 2,sq,hb] at hc
  have hd := mul_left_cancel₀ (pow_ne_zero (2*k) B.left.ne) ((mul_one _).trans hc)
  have hm := B.right.ne
  rw [←hd,add_eq_left] at hs
  exact pow_ne_zero _ hm hs

end FH
end

noncomputable section
namespace FH
variable {a b : K} {x z : L} {j l h k m : ℕ} {d r : ℝ}

lemma multi_tie (B : Branch j h m a b x z) (C : Branch l h m a b x z)
    (hl : j < l) (hl' : l < 64*j) (hz : E z d) (hd : 0 < d) (hd' : d < 1)
    (hk : 2*h ≤ k) (Gj : Scale (j-2*h) k) (Gl : Scale (l-2*h) k)
    (hm : m=2*k ∨ (m=2*k+2*h ∧ HH j (2*k) a b=0)) :
    m=2*k ∧ ↑(2*k:ℕ)*d=1 := by
  let r := ↑(2*k:ℕ)*d
  obtain ⟨h1,h2,h3,h4,h5⟩ := multi_range B hz hd hd' hk (r:=r) rfl hm
  obtain ⟨u,p,G,hp⟩ := cost_exists B.H.pos hd (r:=r) rfl ⟨h1,h2⟩
  obtain ⟨_,ha,hb⟩ := aligned B C hz hd hd'
  have ht := (multi_sum B.toBR C.toBR hl hl' G hz.v hk Gj Gl ha hb).gt hp
  have hz1 : E (z^(2*k)) r := hz.pow _
  have hz2 : E (z^(2*(2*k))) (2*r) := (hz.pow _).cast
    (by rw [Nat.cast_mul,Nat.cast_ofNat];unfold r;ring)
  rw [G.lead] at ht
  rcases lt_trichotomy r 1 with h|h|h
  · rw [min_eq_right (by linarith : 2*r≤1+r),h4 h,t0,zero_mul,mul_zero,zero_add] at ht
    exact (lt_irrefl _ ((hz2.lmul (te (B.toBR.next_ne Gj (h4 h)))).lt ht)).elim
  · exact ⟨h5 h,h⟩
  · rw [min_eq_left (by linarith : 1+r≤2*r)] at ht
    have hn := B.nz
    rw [h3 h] at hn
    have hv := (e2.mul (hz1.lmul (te hn))).add
      ((hz2.v.lmul (tv (HH j (2*(2*k)) a b))).gt (by linarith))
    exact (lt_irrefl _ (hv.lt ht)).elim

lemma no_multi (B : Branch j h m a b x z) (C : Branch l h m a b x z)
    (hl : j < l) (hl' : l < 64*j) (hz : E z d) (hd : 0 < d) (hd' : d < 1) :
    m=2*h := by
  by_contra hn
  obtain ⟨k,hk,Gj,Gl,hm⟩ := suffix_match B C hn
  obtain ⟨rfl,hv⟩ := multi_tie B C hl hl' hz hd hd' hk Gj Gl hm
  obtain ⟨_,ha,hb⟩ := aligned B C hz hd hd'
  have hq : ↑(2*h:ℕ)*d ≤ 1/2 := by
    have he : (↑(2*h:ℕ):ℝ) ≤ k := by exact_mod_cast hk
    rw [Nat.cast_mul,Nat.cast_ofNat] at hv
    linarith [mul_le_mul_of_nonneg_right he hd.le]
  let t := ↑(2*h:ℕ)*d
  have hc : CostB h k d 1 2 (2+t) := by
    unfold t
    exact ⟨hv.symm,hd,by norm_num,by norm_num,by linarith,by linarith,le_rfl,
      by rw [min_self];linarith⟩
  have ht := multi_sum B.toBR C.toBR hl hl' hc hz.v hk Gj Gl ha hb
  let w := z^(2*k)/2
  have he : V (τ (HH j (2*k) a b)+τ (HH j (2*(2*k)) a b)*w) t := by
    have hg : E (2*z^(2*k)) 2 := (e2.mul (hz.pow _)).cast (by linarith)
    convert! (ht.div hg).mono (by linarith : t≤2+t-2) using 1
    rw [mul_comm 2 (2*k),pow_mul z (2*k) 2]
    unfold w
    field_simp [hz.ne]
  have hpos : 0 < t := by unfold t; have := B.H.pos;positivity
  have hne : HH j (2*(2*k)) a b≠0 := by
    intro e
    rw [e,t0,zero_mul,add_zero] at he
    have := (te B.nz).le he
    linarith
  have hu := B.digit hz hd hd' hv
  rw [B.jone hn,one_div] at hu
  let c := HH j (2*(2*k)) a b
  let f := HH j (2*k) a b
  have hw' : V (w-(τ (f/c)+τ 0*z^h)) t := by
    rw [t0,zero_mul,add_zero,tdiv]
    have hs := he.add ((t_minus f).mono (show t≤1 from hq.trans (by norm_num)))
    have he' := te hne
    convert! hs.div0 he' using 1
    unfold c f w
    field_simp [he'.ne]
    ring
  have hs := (first_match hz hd B.H.pos le_rfl hu hw').2.2 rfl
  exact inv_ne_zero B.nz hs

end FH
end

/-! ## Comparison by divided differences -/

noncomputable section
namespace FH
open Finset
variable {x y : L} {d e t : ℕ}

lemma e4 : E (4:L) 2 := by simpa using etwo_num 4 2 (by decide) (by decide +kernel)
lemma e8 : E (8:L) 3 := by simpa using etwo_num 8 3 (by decide) (by decide +kernel)
lemma V.two (h : V x 0) : V (2*x) 1 := e2.v.mul0 h
lemma V.four (h : V x 0) : V (4*x) 2 := e4.v.mul0 h
lemma V.twice (h : V x 1) : V (2*x) 2 := (e2.v.mul h).mono (by norm_num)

lemma four_bp (hx : V x 0) (ht : 0 < t) :
    V (bp 4 t x t - (x+2*((t:L)-1)*x^2)) 2 := by
  have hh := bin_power (4:L) x ht (by omega : t ≤ t+1)
  have hg := bin_power (4:L) x ht le_rfl
  have he := mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:L)≠0) (enat ht.ne').ne)
    (add_left_cancel (hg.symm.trans hh))
  rw [he,bp]
  have hu := Vsum2 (f:=fun i => bin 4 t i*x^(i+1)) (a:=2) (n:=t+1) (by omega) (by
    intro i hi _
    rw [bin,fall_cast ht.ne']
    have hv : (2:ℝ) ≤ i := by exact_mod_cast hi
    exact ((((e4.v.pow i).mul0 (vnat _)).div (efac i)).mul0 (hx.p0 _)).mono
      (by linarith [fac_val i]))
  convert! hu using 1
  rw [bin0,bin1]
  ring

def sqU (x : L) := x+x^2
lemma vsq (hx : V x 0) : V (sqU x) 0 := hx.add (hx.p0 _)
def amp (d : ℕ) (x : L) := (1+2*x)^d
lemma amp_v (d : ℕ) (hx : V x 0) : E (amp d x) 0 :=
  (e1.add (hx.two.gt (by norm_num))).p0 _

lemma amp_id (x : L) (ht : 0 < t) :
    amp (2*t) x = 1+4*t*bp 4 t (sqU x) t := by
  rw [amp,pow_mul,show (1+2*x)^2=1+4*sqU x by unfold sqU;ring,bin_power _ _ ht le_rfl]

lemma amp_half (hx : V x 0) (hd : Odd d) :
    V ((amp d x-1)/2-(x+((d:L)-1)*sqU x)) 2 := by
  obtain ⟨m,rfl⟩ := hd
  by_cases he : m=0
  · subst m;convert! V.zero 2 using 1;norm_num [amp]
  have hm := Nat.pos_of_ne_zero he
  have hh := four_bp (vsq hx) hm
  let b := bp 4 m (sqU x) m
  have hv : V (b-sqU x) 1 := by
    have hg := (((vnat m).sub v1).mul0 ((vsq hx).p0 2)).two
    convert! (hh.mono (by norm_num : (1:ℝ)≤2)).add hg using 1
    unfold b
    ring
  have hb : V b 0 := (vsq hx).congr (hv.mono (by norm_num))
  rw [show amp (2*m+1) x=amp (2*m) x*(1+2*x) by rw [amp,amp,pow_succ],amp_id x hm]
  convert! ((hv.twice.lmul (vnat m)).add (((vnat m).mul0 hx).mul0 hb).four) using 1
  unfold b
  push_cast
  ring

lemma amp_shallow (hx : V x 0) (hd : Odd d) : V (amp d x-(1+2*x)) 2 := by
  have hh := (amp_half hx hd).mono (by norm_num : (1:ℝ)≤2)
  convert! (hh.add ((odd_close hd).mul0 (vsq hx))).twice using 1
  ring

lemma amp_slope (hx : V x 0) (hd : Odd d) (ht : 0 < t) (he : e=d+2*t) :
    V ((amp e x-amp d x)/(2*((e:L)-d))-
      (sqU x+2*(x*sqU x+((t:L)-1)*(sqU x)^2))) 2 := by
  have hm := four_bp (vsq hx) ht
  have hv := (amp_shallow hx hd).cross_mul
    hm ((vsq hx).congr (by
      convert! (hm.mono (by norm_num : (0:ℝ)≤2)).add
        ((((vnat t).sub v1).two.mul0 ((vsq hx).p0 2)).mono (by norm_num)) using 1
      ring))
    (v1.add (hx.two.mono (by norm_num))) le_rfl le_rfl
  have hu : (amp e x-amp d x)/(2*((e:L)-d)) = amp d x*bp 4 t (sqU x) t := by
    have hh : amp e x=amp d x*amp (2*t) x := by rw [he,amp,pow_add];rfl
    rw [hh,amp_id x ht,he]
    push_cast
    rw [add_sub_cancel_left]
    field_simp [(enat ht.ne').ne]
    ring
  rw [hu]
  convert! hv.add ((hx.mul0 ((vnat t).sub v1)).mul0 ((vsq hx).p0 2)).four using 1
  ring

end FH
end

noncomputable section
namespace FH
open Finset
variable {x y z : L} {j l i : ℕ}

lemma wf13 (hi : i=1 ∨ i=3) : V (wfac i-1) 1 := by
  have he : E (3:L) 0 := by simpa using eodd (n:=3) (by decide)
  rcases hi with rfl|rfl
  · convert! e2.v.neg.div0 he using 1
    norm_num [wfac,wb,_root_.bernoulli_two,Nat.factorial]
  · have h := (sb_all 4).2 (by decide) (by decide)
    convert! (h.sub e2.v).div0 he using 1
    norm_num [wfac,show 3+1=4 by decide,wb,sb,Nat.factorial]
    ring

lemma fc2 (x : L) : fc x 2=0 := by
  have he := bernoulli_eq_zero_of_odd (n:=3) (by decide) (by decide)
  norm_num [fc,wfac,wb,he]

lemma fall3 (hx : V x 1) (hy : V y 1) :
    V (x^2+x*y+y^2-6*(x+y)+11-1) 1 := by
  have hx0 := hx.mono (by norm_num : (0:ℝ)≤1)
  have hy0 := hy.mono (by norm_num : (0:ℝ)≤1)
  have he : V (10:L) 1 := by simpa using evenV (n:=10) (by decide)
  have h6 : V (6:L) 0 := by simpa using vnat 6
  convert! ((((hx.mul0 hx0).add (hx.mul0 hy0)).add (hy.mul0 hy0)).sub
    ((hx.add hy).lmul h6)).add he using 1
  ring

lemma fc_sec (hx : V x 1) (hy : V y 1) {s : ℝ} (hh : V (x-y) s)
    (hi : i=1 ∨ i=3) : V (fc x i - fc y i - (x-y)) (s+1) := by
  have h := wf13 hi
  rcases hi with rfl|rfl
  · convert! hh.mul h using 1
    norm_num [fc,fall]
    ring
  · have ht := h.add ((fall3 hx hy).lmul (vwfac 3))
    convert! hh.mul ht using 1
    norm_num [fc,fall]
    ring

lemma fp_sec (hj : 6 ≤ j) (hl : j < l) (ej : Even j) (el : Even l) (hz : V z 0) :
    V (fp l z-fp j z-((l:L)-j)*(z^2+z^4)) ((v (l-j):ℝ)+1) := by
  have hd := (gap_E hl).v
  let f := fun i => fc l i*z^(i+1)-fc j i*z^(i+1)
  have hh : V (∑ i ∈ Ico 4 l, f i) ((v (l-j):ℝ)+1) := by
    apply V.sum
    intro i hi
    have h4 := (mem_Ico.mp hi).1
    unfold f
    rw [←sub_mul]
    exact ((vfc_change (evenV el) (evenV ej) hd i).mul0 (hz.p0 _)).mono
      (add_le_add_right (by exact_mod_cast (by omega : 1 ≤ i/2-1)) _)
  have h1 := (fc_sec (evenV el) (evenV ej) hd (Or.inl (rfl : 1=1))).mul0 (hz.p0 2)
  have h3 := (fc_sec (evenV el) (evenV ej) hd (Or.inr (rfl : 3=3))).mul0 (hz.p0 4)
  rw [fp_long (x:=z) (by omega : j≠0) hl.le,fp,←sum_sub_distrib]
  change V ((∑ i ∈ range l, f i)-_) _
  rw [←sum_range_add_sum_Ico f (show 4≤l by omega)]
  convert! (h1.add h3).add hh using 1
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_one]
  simp only [f,fc_zero,fc2]
  norm_num
  ring

end FH
end

noncomputable section
namespace FH
variable {x y : L} {j l d e h t : ℕ}

def pureD (d e : ℕ) (x : L) :=
  d*((amp e x-amp d x)/(2*((e:L)-d)))-(amp d x-1)/2
def pureP (t : ℕ) (x : L) := (1+2*t)*x^2+2*x^3+2*((t:L)+1)*x^4
def slope (d e : ℕ) (x : L) := (amp e x-amp d x)/(2*((e:L)-d))

lemma pure_digit (hx : V x 0) (hd : Odd d) (ht : 0 < t) (he : e=d+2*t) :
    V (pureD d e x-pureP t x) 2 := by
  let b := x*sqU x+((t:L)-1)*(sqU x)^2
  have hv : V b 0 :=
    (hx.mul0 (vsq hx)).add (((vnat t).sub v1).mul0 ((vsq hx).p0 2))
  have hs := ((amp_slope hx hd ht he).lmul (vnat d)).sub (amp_half hx hd)
  have hh := ((odd_close hd).mul0 hv).twice
  have hu := (((vnat t).sub v1).mul0 (hx.p0 3)).four
  have hw := (hx.p0 4).four
  convert! ((hs.add hh).add hu).sub hw using 1
  unfold pureD pureP b sqU
  ring

lemma slope_mod (hx : V x 0) (hd : Odd d) (ht : 0 < t) (he : e=d+2*t) :
    V (slope d e x-sqU x) 1 := by
  have hv := ((hx.mul0 (vsq hx)).add (((vnat t).sub v1).mul0 ((vsq hx).p0 2))).two
  convert! ((amp_slope hx hd ht he).mono (by norm_num : (1:ℝ)≤2)).add hv using 1
  unfold slope
  ring

structure Jump (j l h d e t : ℕ) : Prop where
  old : j=2*h*d
  new : l=2*h*e
  odd : Odd d
  plus : e=d+2*t
  pos : 0<t
  gap : j<l
  size : 12≤j
  limit : l<64*j
  J : Scale j h
  H : Scale l h

lemma Jump.oe (G : Jump j l h d e t) : Odd e := by
  rw [G.plus,Nat.odd_iff]
  have := Nat.odd_iff.mp G.odd
  omega
lemma Jump.de (G : Jump j l h d e t) : d<e := by have := G.plus;have := G.pos;omega
lemma Jump.delta (G : Jump j l h d e t) : (l:L)-j=2*h*((e:L)-d) := by
  rw [G.old,G.new];push_cast;ring
lemma Jump.weight (G : Jump j l h d e t) :
    (v (l-j):ℝ)=v j+(v (e-d):ℝ) := by
  have he := gap_E G.gap
  rw [G.delta] at he
  have hq : E (2*(h:L)) (v j:ℝ) := by
    have hm := congrArg (fun k : ℕ => (k:L)) G.J.q
    push_cast at hm
    rw [hm];exact two_pow _
  exact he.eq (hq.mul (gap_E G.de))

end FH
end

noncomputable section
namespace FH
variable {x y : L} {j l d e h t : ℕ}

lemma Jump.fp (G : Jump j l h d e t) (hy : V y 0) :
    V ((FH.fp l y-FH.fp j y)/((e:L)-d)-2*h*(y^2+y^4)) 2 := by
  have hh := G.size
  have hs := (fp_sec (by omega : 6 ≤ j) G.gap G.J.even G.H.even hy).div (gap_E G.de)
  rw [G.delta,G.weight] at hs
  have ht : (1:ℝ) ≤ v j := by exact_mod_cast v_pos (by omega) G.J.even
  have hb := hs.mono (by linarith : 2 ≤ (v j:ℝ)+v (e-d)+1-v (e-d))
  convert! hb using 1
  field_simp [(gap_E G.de).ne]

lemma Scale.hbit (H : Scale j h) : V ((h:L)-τ (bit h)) 1 := by
  rw [bit]
  split
  next he => rw [he,t1,Nat.cast_one,sub_self];exact V.zero _
  next he =>
    rw [t0,sub_zero]
    have hv := H.vone.not.mpr he
    have hg := v_pos (by have := H.size;omega) H.even
    rw [H.equ,halfQ]
    exact evenV (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : v j-1≠0)))

def lowP (h : ℕ) (x y : L) := 2*τ (bit h)*(sqU x*sqU y+y^2+y^4)
def lowD (j l h d e : ℕ) (x y : L) := (e:L)*d*h*
  (2*slope d e x*fp l y+amp d x*((fp l y-fp j y)/((e:L)-d)))

lemma extra_digit (G : Jump j l h d e t) (hx : V x 0) (hy : V y 0) :
    V (lowD j l h d e x y - lowP h x y) 2 := by
  let f := y^2+y^4
  let s := τ (bit h)
  have hf : V f 0 := (hy.p0 _).add (hy.p0 _)
  have hs : V s 0 := tv _
  have hc : V ((e:L)*d*h-s) 1 := by
    have hh := ((odd_close G.oe).mul0 (vnat d)).add (odd_close G.odd)
    convert! (hh.mul0 (vnat h)).add G.J.hbit using 1
    unfold s
    ring
  have hu := slope_mod hx G.odd G.pos G.plus
  have hl := G.size
  have hm := G.gap
  have hp := hu.cross_mul (fp_mod (by omega : 2 ≤ l) G.H.even hy)
    (fp_v G.H.even hy) (vsq hx) le_rfl le_rfl
  have hr : V (amp d x-1) 1 := by
    convert! ((amp_shallow hx G.odd).mono (by norm_num : (1:ℝ)≤2)).add hx.two using 1
    ring
  have ha := (G.fp hy).lmul (amp_v d hx).v
  have hd := (hr.mul0 ((vnat h).mul0 hf)).twice
  have hi := (G.J.hbit.mul0 hf).twice
  have hw : V (s*s-s) 1 := by
    unfold s bit
    split <;> simp [V.zero]
  have hv := (((vnat e).mul0 (vnat d)).mul0 (vnat h))
  have hz := (((hp.twice.add ha).add hd).add hi).lmul hv
  have hk := (hc.mul0 (((vsq hx).mul0 (vsq hy)).add (hf.lmul hs))).twice
  convert! (hz.add hk).add (hw.mul0 hf).twice using 1
  unfold lowD lowP f s sqU
  ring

end FH
end

noncomputable section
namespace FH
variable {x y z : L} {a : K} {j l d e h t : ℕ}

def dd (d e : ℕ) (X Y Z : L) :=
  (d*Y-e*X+((e:L)-d)*Z)/(2*((e:L)-d))
def pol (t h : ℕ) (x y : L) := pureP t x+lowP h x y
def arg (h : ℕ) (a : K) (x : L) := inc a x h/2

lemma Jump.ident (G : Jump j l h d e t) (x y z : L) :
    dd d e (z*amp d x*LL j y) (z*amp e x*LL l y) z =
    z*(pureD d e x+lowD j l h d e x y) := by
  have hj := G.size
  have hl := G.gap
  rw [dd,pureD,lowD,slope,LL_fp (by omega : j≠0),LL_fp (by omega : l≠0)]
  rw [show (j:L)=2*h*d by rw [G.old];push_cast;rfl,
      show (l:L)=2*h*e by rw [G.new];push_cast;rfl]
  field_simp [(gap_E G.de).ne]
  ring

lemma Jump.compare (G : Jump j l h d e t) (hx : V x 0) (hy : V y 0) (hz : V z 0) :
    V (dd d e (z*amp d x*LL j y) (z*amp e x*LL l y) z - z*pol t h x y) 2 := by
  rw [G.ident,pol,←mul_sub,add_sub_add_comm]
  exact ((pure_digit hx G.odd G.pos G.plus).add (extra_digit G hx hy)).lmul hz

lemma Jump.one (G : Jump j l h d e t) : V (dd d e (LL j 1) (LL l 1) 1) 2 := by
  have hv := G.compare (V.zero 0) v1 v1
  have hh : V (pol t h 0 1) 2 := by
    convert! (tv (bit h)).four using 1
    unfold pol pureP lowP sqU
    ring
  simpa [amp] using hv.add hh

lemma arg_id (D : Disk x z a) (he : j=2*h*d) :
    τ (a^j)*amp d (arg h a x)*LL j x⁻¹=T j x := by
  have hu : 1+2*arg h a x=x^(2*h)/τ (a^(2*h)) := by rw [arg,inc];ring
  rw [T_unit _ D.unit.ne,amp,hu,div_pow,←tpow,←pow_mul,←pow_mul,←he,
    mul_div_cancel₀ _ (te (pow_ne_zero j D.ne)).ne]

lemma Jump.branch (G : Jump j l h d e t) (D : Disk x z a) (ha : a^j=a^l)
    (hw : V (arg h a x) 0) :
    V (dd d e (T j x) (T l x) (τ (a^j))-τ (a^j)*pol t h (arg h a x) x⁻¹) 2 := by
  have hv := G.compare hw D.unit.i0.v (tv (a^j))
  rw [arg_id D G.old,show τ (a^j)*amp e (arg h a x)*LL l x⁻¹=T l x by rw [ha,arg_id D G.new]] at hv
  exact hv

end FH
end

noncomputable section
namespace FH
open Polynomial
variable {x z : L} {a b : K} {j l d e h t : ℕ}

def carryP (j : ℕ) (a b : K) := (τ (a^j)+τ (b^j)-1)/2
lemma carry_err (B : BR j h a b x z) :
    V (carryP j a b-(τ (pp j a b)+2*τ (sr (pp j a b)))) 2 := by
  convert! ((t_one B.weight).div e2).mono (by norm_num : (2:ℝ) ≤ 3-1) using 1
  unfold pp carryP
  ring

lemma carry_v (B : BR j h a b x z) : E (carryP j a b) 0 := by
  apply (te B.pne).congr
  convert! ((carry_err B).gt (by norm_num : (0:ℝ)<2)).add
    ((tv (sr (pp j a b))).two.gt (by norm_num)) using 1
  ring

lemma make_jump (B : BR j h a b x z) (C : BR l h a b x z) (hl : j<l) (hl' : l<64*j) :
    ∃ d e t, Jump j l h d e t := by
  obtain ⟨d,hj,od⟩ := B.H.odd
  obtain ⟨e,hk,oe⟩ := C.H.odd
  have h : d<e := by
    by_contra! he
    have := Nat.mul_le_mul_left (2*h) he
    omega
  have hd := Nat.odd_iff.mp od
  have he := Nat.odd_iff.mp oe
  exact ⟨d,e,(e-d)/2,hj,hk,od,by omega,by omega,hl,B.size,hl',B.H,C.H⟩

lemma Jump.zero (G : Jump j l h d e t) : V (dd d e (sb j) (sb l) 1) 2 := by
  have hs := gap_val G.size (gap_lt G.gap G.limit)
  have ha := v_pos (by have := G.size;omega) G.J.even
  have hh : (v (l-j):ℝ)+3 ≤ j := by exact_mod_cast (by have := G.size;omega : v (l-j)+3 ≤ j)
  have ht : (1:ℝ) ≤ v j := by exact_mod_cast ha
  have hu : (j:ℝ)<l := by exact_mod_cast G.gap
  have hj := (ewb (by have := G.size;omega) G.J.even).v
  have hl := (ewb (by have := G.size;have := G.gap;omega) G.H.even).v
  have hf := ((hl.mono (by linarith : (j:ℝ)-1 ≤ l-1)).lmul (vnat d)).sub (hj.lmul (vnat e))
  have he := (hf.div (e2.mul (gap_E G.de))).mono
    (show (2:ℝ)≤ (j:ℝ)-1-(1+v (e-d)) by linarith [G.weight])
  rw [←raabe_zero,←raabe_zero,T_zero,T_zero,T_one,T_one]
  convert! G.one.add he using 1
  unfold dd
  ring

def contribution (j h t : ℕ) (a : K) (x : L) :=
  τ (a^j)*pol t h (arg h a x) x⁻¹

lemma Jump.eq8 (G : Jump j l h d e t) (B : BR j h a b x z) (C : BR l h a b x z)
    (ha : a^j=a^l) (hb : b^j=b^l)
    (hw : V (arg h a x) 0) (hv : V (arg h b (x+1)) 0) :
    V (contribution j h t a x+contribution j h t b (x+1)-carryP j a b) 2 := by
  have he := G.zero
  rw [←(f_root j x).mp B.root,←(f_root l x).mp C.root] at he
  have ht := (G.branch B.left ha hw).add (G.branch B.right hb hv)
  convert! he.sub ht using 1
  unfold dd contribution carryP
  have hh := (gap_E G.de).ne
  field_simp
  ring

end FH
end

noncomputable section
namespace FH
variable {Z x y : L} {a b c d : K}

structure Jet (Z x : L) (a b : K) : Prop where
  half : E Z (1/2)
  err : V (x-(τ a+τ b*Z)) 1

namespace Jet

lemma lift (h : E Z (1/2)) (a : K) : Jet Z (τ a) a 0 :=
  ⟨h,by simp [V.zero]⟩
lemma nat (h : E Z (1/2)) (n : ℕ) : Jet Z (n:L) n 0 := by
  induction n with
  | zero => simpa using lift h 0
  | succ n ih =>
    refine ⟨h,?_⟩
    rw [Nat.cast_succ,Nat.cast_succ,t0,zero_mul,add_zero]
    have hh := tadd (n:K) 1
    rw [t1] at hh
    have ht := ih.err
    rw [t0,zero_mul,add_zero] at ht
    convert! ht.add hh using 1
    ring

lemma pos (h : Jet Z x a b) : V Z 0 := h.half.v.mono (by norm_num)
lemma val (h : Jet Z x a b) : V x 0 :=
  ((tv _).add ((tv _).mul0 h.pos)).congr (h.err.mono (by norm_num))
lemma red (h : Jet Z x a b) : R x=a := by
  rw [←rt a,r_iff h.val (tv _)]
  convert! (h.err.gt (by norm_num : (0:ℝ)<1)).add
    ((h.half.v.lmul (tv b)).gt (by norm_num)) using 1
  ring
lemma unique (h : Jet Z x a b) (g : Jet Z x c d) : a=c ∧ b=d := by
  have ha := h.red.symm.trans g.red
  subst c
  refine ⟨rfl,?_⟩
  have he := h.err.rev.trans g.err
  rw [add_sub_add_left_eq_sub,←sub_mul] at he
  have ht := he.div h.half
  rw [mul_div_cancel_right₀ _ h.half.ne] at ht
  exact lift_gap _ _ (ht.gt (by norm_num))

lemma add (h : Jet Z x a b) (g : Jet Z y c d) : Jet Z (x+y) (a+c) (b+d) := by
  refine ⟨h.half,?_⟩
  convert! (h.err.add g.err).add ((tadd a c).add ((tadd b d).mul0 h.pos)) using 1
  ring
lemma mul (h : Jet Z x a b) (g : Jet Z y c d) : Jet Z (x*y) (a*c) (a*d+b*c) := by
  refine ⟨h.half,?_⟩
  have he := h.err.cross_mul g.err g.val ((tv _).add ((tv _).mul0 h.pos)) le_rfl le_rfl
  have hs := ((h.half.v.pow 2).lmul (tv (b*d))).mono
    (by norm_num : (1:ℝ) ≤ ↑(2:ℕ)*(1/2))
  convert! (he.add hs).add ((tadd (a*d) (b*c)).mul0 h.pos) using 1
  simp only [tmul]
  ring
lemma sq (h : Jet Z x a b) : Jet Z (x^2) (a^2) 0 := by
  rw [_root_.sq,_root_.sq,show (0:K)=a*b+b*a by grind only]
  exact h.mul h
lemma fourth (h : Jet Z x a b) : Jet Z (x^4) (a^4) 0 := by
  rw [show 4=2*2 by decide,pow_mul,pow_mul]
  exact h.sq.sq
lemma cube (h : Jet Z x a b) : Jet Z (x^3) (a^3) (a^2*b) := by
  simpa only [pow_succ _ 2,zero_mul,add_zero] using h.sq.mul h
lemma subst (h : Jet Z x a b) (hy : V (y-x) 1) : Jet Z y a b :=
  ⟨h.half,hy.trans h.err⟩
lemma var (h : E Z (1/2)) : Jet Z Z 0 1 := ⟨h,by simp [V.zero]⟩
lemma z_mul (h : Jet Z x a b) : Jet Z (x*Z) 0 a := by
  simpa using h.mul (var h.half)

end Jet
end FH
end

noncomputable section
namespace FH
variable {Z x y : L} {a b c d e f r : K}

structure FourJet (Z x : L) (a b c : K) : Prop where
  half : E Z (1/2)
  err : V (x-(τ a+2*(τ b+τ c*Z))) 2

namespace FourJet
lemma add (h : FourJet Z x a b c) (g : FourJet Z y d e f) :
    FourJet Z (x+y) (a+d) (sr (a*d)+(b+e)) (c+f) := by
  refine ⟨h.half,?_⟩
  have hv := h.half.v.mono (by norm_num : (0:ℝ)≤1/2)
  have ht := ((tadd b e).add (tadd (sr (a*d)) (b+e))).add ((tadd c f).mul0 hv)
  convert! ((h.err.add g.err).add (tcarry a d)).add ht.twice using 1
  ring
lemma weight (h : FourJet Z x a b c) (r : K) : FourJet Z (τ r*x) (r*a) (r*b) (r*c) := by
  refine ⟨h.half,?_⟩
  convert! h.err.lmul (tv r) using 1
  rw [tmul,tmul,tmul]
  ring
lemma plus (h : FourJet Z x a b c) (g : Jet Z y d e) :
    FourJet Z (x+2*y) a (b+d) (c+e) := by
  refine ⟨h.half,?_⟩
  convert! h.err.add ((g.err.add ((tadd b d).add ((tadd c e).mul0 g.pos))).twice) using 1
  ring
lemma red (h : FourJet Z x a b c) : R x=a := by
  have hv := h.half.v.mono (by norm_num : (0:ℝ)≤1/2)
  have he : V (x-τ a) 1 := by
    convert! (h.err.mono (by norm_num : (1:ℝ)≤2)).add
      ((tv b).add ((tv c).mul0 hv)).two using 1
    ring
  exact t_approx ((tv _).congr (he.mono (by norm_num))) he
lemma unique (h : FourJet Z x a b c) (g : FourJet Z y d e f) (he : V (x-y) 2) :
    a=d ∧ b=e ∧ c=f := by
  have hd : FourJet Z x d e f := ⟨h.half,he.trans g.err⟩
  have ha := h.red.symm.trans hd.red
  subst d
  have ht := (h.err.rev.trans hd.err).div e2
  rw [add_sub_add_left_eq_sub,←mul_sub,mul_div_cancel_left₀ _ e2.ne] at ht
  have hx : Jet Z (τ b+τ c*Z) b c := ⟨h.half,by rw [sub_self];exact V.zero _⟩
  exact ⟨rfl,hx.unique ⟨h.half,ht.mono (by norm_num)⟩⟩
end FourJet

lemma Jet.squared (h : Jet Z x a b) (g : Jet Z (Z^2/2) d e) :
    FourJet Z (x^2) (a^2) (b^2*d) (a*b+b^2*e) := by
  refine ⟨h.half,?_⟩
  have hh := (h.err.sq_change h.val le_rfl).mono (by norm_num : (2:ℝ)≤1+1)
  have hg := (g.err.lmul (tv (b^2))).add ((tadd (a*b) (b^2*e)).mul0 h.pos)
  convert! hh.add hg.twice using 1
  simp only [tmul,tpow]
  ring

lemma from_carry {j h : ℕ} {u z : L} (B : BR j h a b u z) (hz : E Z (1/2)) :
    FourJet Z (carryP j a b) (pp j a b) (sr (pp j a b)) 0 :=
  ⟨hz,by rw [t0,zero_mul,add_zero];exact carry_err B⟩
end FH
end

noncomputable section
namespace FH
variable {Z x y z : L} {a b c D k : K} {h t : ℕ}

def Jlow (h : ℕ) (a r : K) := bit h*((a+a^2)*(r+r^2)+r^2+r^4)
def Jlow' (h : ℕ) (a b r : K) := bit h*((a+a^2)*r^2+b*(r+r^2))
def Jmid (t h : ℕ) (a b r D : K) :=
  b^2*D + (t*a^2+a^3+(t+1)*a^4+Jlow h a r)
def Jend (h : ℕ) (a b r k : K) :=
  a*b+b^2*k+(a^2*b+Jlow' h a b r)

lemma Jet.low (hx : Jet Z x a b) {r : K} (hy : h=1 → Jet Z y r (r^2)) :
    Jet Z (τ (bit h)*(sqU x*sqU y+y^2+y^4)) (Jlow h a r) (Jlow' h a b r) := by
  by_cases he : h=1
  · have hd := hy he
    have ht := (Jet.lift hx.half (bit h)).mul
      ((((hx.add hx.sq).mul (hd.add hd.sq)).add hd.sq).add hd.fourth)
    simpa only [zero_mul,add_zero,sqU,Jlow,Jlow'] using ht
  · simp only [Jlow,Jlow',bit,if_neg he,t0,zero_mul]
    simpa using Jet.lift hx.half 0

lemma Jet.poly (hx : Jet Z x a b) {r : K} (hy : h=1 → Jet Z y r (r^2))
    (hg : Jet Z (Z^2/2) D k) (t : ℕ) :
    FourJet Z (pol t h x y) (a^2) (Jmid t h a b r D) (Jend h a b r k) := by
  have ht := Jet.nat hx.half t
  have hj := ((((ht.mul hx.sq).add hx.cube).add
    ((ht.add (Jet.lift hx.half 1)).mul hx.fourth)).add (hx.low hy))
  have hh := (hx.squared hg).plus hj
  simp only [zero_mul,mul_zero,add_zero,zero_add,t1] at hh
  convert! hh using 1
  unfold pol pureP lowP
  ring

lemma arg_expand (A : Disk x z a) (he : h=2^t)
    (hz : E (z^h) (1/2)) (hg : Jet (z^h) ((z^h)^2/2) D k) :
    Jet (z^h) (arg h a x) (D/(a^h)^2) (k/(a^h)^2+1/a^h) := by
  have ha := pow_ne_zero h A.ne
  have hu := A.q_exp he
  rw [mul_comm 2 h,pow_mul a h 2,pow_mul z h 2,pow_mul x h 2] at hu
  have ht := hu.div (e2.mul0 (te (pow_ne_zero 2 ha)))
  have hh := ((Jet.lift hz ((a^h)^2)⁻¹).mul hg).add
    ((Jet.lift hz (a^h)⁻¹).z_mul)
  simp only [mul_comm _ D,mul_comm _ k,mul_zero,add_zero,←div_eq_mul_inv,tinv] at hh
  rw [one_div]
  apply hh.subst
  rw [arg,inc,mul_comm 2 h,pow_mul x h 2,pow_mul a h 2]
  convert! ht.mono (by norm_num : (1:ℝ)≤2-1) using 1
  rw [tpow]
  field_simp [(te ha).ne]
  ring

lemma inv_jet (A : Disk x z a) (hz : E (z^h) (1/2)) (he : h=1) :
    Jet (z^h) x⁻¹ ((a^h)⁻¹) (((a^h)⁻¹)^2) := by
  subst h
  simp only [pow_one] at hz ⊢
  refine ⟨hz,?_⟩
  rw [inv_pow,←one_div (a^2)]
  exact (A.inv_shift hz.v (by norm_num)).mono (by norm_num)

end FH
end

noncomputable section
namespace FH
variable {x z : L} {a b D k : K} {j l d e h t : ℕ} {r : ℝ}

def b0 (D R : K) := D*R^2
def b1 (k R : K) := k*R^2+R
def mid (t h : ℕ) (R D k : K) := Jmid t h (b0 D R) (b1 k R) R D
def last (h : ℕ) (R D k : K) := Jend h (b0 D R) (b1 k R) R k

lemma expand_one (H : Scale j h) (A : Disk x z a) (hz : E (z^h) (1/2))
    (hg : Jet (z^h) ((z^h)^2/2) D k) (t : ℕ) :
    V (arg h a x) 0 ∧ FourJet (z^h) (contribution j h t a x)
      (a^j*(b0 D (a^h)⁻¹)^2) (a^j*mid t h (a^h)⁻¹ D k) (a^j*last h (a^h)⁻¹ D k) := by
  have hh := arg_expand A (show h=2^(v j-1) from H.equ) hz hg
  rw [div_eq_mul_inv,div_eq_mul_inv,one_div,←inv_pow] at hh
  exact ⟨hh.val,(hh.poly (inv_jet A hz) hg t).weight _⟩

structure Raw (h t : ℕ) (X Y R S D k p : K) : Prop where
  top : X*(b0 D R)^2+Y*(b0 D S)^2=p
  lin : X*last h R D k + Y*last h S D k=0
  dig : sr ((X*(b0 D R)^2)*(Y*(b0 D S)^2))+
    (X*mid t h R D k+Y*mid t h S D k)=sr p

lemma get_raw (B : Branch j h (2*h) a b x z) (C : BR l h a b x z)
    (G : Jump j l h d e t) (ha : a^j=a^l) (hb : b^j=b^l)
    (hz : E z r) (hr : 0 < r) (hr' : r < 1) (hm : ↑(2*h:ℕ)*r=1) :
    Raw h t (a^j) (b^j) (a^h)⁻¹ (b^h)⁻¹ (CC j h a b/HH j (2*h) a b)
      (JJ j h a b/HH j (2*h) a b) (pp j a b) := by
  have hd := B.digit hz hr hr' hm
  rw [hm,show z^(2*h)=(z^h)^2 by rw [←pow_mul,mul_comm 2 h]] at hd
  have h1 : E (z^h) (1/2) := (hz.pow _).cast (by push_cast at hm;linarith)
  have he := Jet.mk h1 hd
  obtain ⟨hw,h2⟩ := expand_one B.H B.left h1 he t
  obtain ⟨hv,h3⟩ := expand_one B.H B.right h1 he t
  have hh := G.eq8 B.toBR C ha hb hw hv
  obtain ⟨ht,hc,hl⟩ := (h2.add h3).unique (from_carry B.toBR h1) hh
  exact ⟨ht,hl,hc⟩

lemma simple_dist (B : Branch j h (2*h) a b x z) (hz : E z r)
    (hr : 0 < r) (hr' : r < 1) : CC j h a b ≠ 0 ∧ ↑(2*h:ℕ)*r=1 := by
  rcases B.dist hz hr hr' with h|⟨_,h1,he⟩
  · exact h
  rw [h1] at he
  norm_num at he
  linarith

end FH
end

noncomputable section
namespace FH
variable {X Y r s D k p A B : K} {t h : ℕ}

def moment (X Y r s : K) (i : ℕ) := X*r^i+Y*s^i

def linearE (M : ℕ → K) (D k σ : K) :=
  D*((k+σ)*M 4+M 3)+D^2*((k+σ)*M 6+M 5)+
    σ*(k*(M 4+M 3)+M 3+M 2)+k*(k^2*M 4+M 2)

def middleE (M : ℕ → K) (D k t σ : K) :=
  (k^2*M 4+M 2)*D+t*D^2*M 4+D^3*M 6+(t+1)*D^4*M 8+
    σ*(D*(M 3+M 4)+D^2*(M 5+M 6)+M 2+M 4)

lemma Raw.p0 (H : Raw h t X Y r s D k p) : p=D^2*moment X Y r s 4 := by
  rw [←H.top,b0,b0,moment]
  ring

lemma Raw.lin0 (H : Raw h t X Y r s D k p) :
    linearE (moment X Y r s) D k (bit h) = 0 := by
  have he : linearE (moment X Y r s) D k (bit h) =
      X*last h r D k+Y*last h s D k := by
    unfold linearE moment last Jend Jlow' b0 b1
    grind only
  exact he.trans H.lin

lemma Raw.mid0 (H : Raw h t X Y A⁻¹ B⁻¹ D k p) (he : p^2=X*Y) :
    p*D^2/(A*B)^2+middleE (moment X Y A⁻¹ B⁻¹) D k t (bit h) = sr p := by
  have ht : middleE (moment X Y A⁻¹ B⁻¹) D k t (bit h)=
      X*mid t h A⁻¹ D k+Y*mid t h B⁻¹ D k := by
    unfold middleE moment mid Jmid Jlow b0 b1
    grind only
  rw [ht,←H.dig]
  congr 1
  apply square_inj
  rw [sr_sq,b0,b0,div_pow,mul_pow p,he]
  simp only [div_eq_mul_inv,mul_pow,mul_inv,inv_pow]
  ring

lemma moment_step (ha : A ≠ 0) (hb : B ≠ 0) (hs : A+B=1) (X Y : K) (i : ℕ) :
    A*B*moment X Y A⁻¹ B⁻¹ (i+2)=moment X Y A⁻¹ B⁻¹ (i+1)+moment X Y A⁻¹ B⁻¹ i := by
  have he (r s : K) (hr : r≠0) (ht : r+s=1) :
      r*s*(r⁻¹)^(i+2)=(r⁻¹)^(i+1)+(r⁻¹)^i := by
    rw [pow_add,pow_add _ i 1,pow_one,inv_pow,inv_pow]
    field_simp
    grind only
  have h1 := he A B ha hs
  have h2 := he B A hb ((add_comm _ _).trans hs)
  unfold moment
  linear_combination X*h1+Y*h2

lemma moment2 (X Y A B : K) : moment X Y A⁻¹ B⁻¹ 2=X/A^2+Y/B^2 := by
  simp only [moment,div_eq_mul_inv,inv_pow]
lemma moment1 (X Y A B : K) : moment X Y A⁻¹ B⁻¹ 1=X/A+Y/B := by
  simp only [moment,pow_one,div_eq_mul_inv]

end FH
end

noncomputable section
namespace FH

structure RS (M : ℕ → K) (w D k p σ t : K) : Prop where
  wn : w ≠ 0
  hn : M 2 ≠ 0
  dn : D ≠ 0
  step : ∀ i, w*M (i+2)=M (i+1)+M i
  one : M 1=1+w*M 2
  ps : p^2=w^2+w^2*M 2+w^4*(M 2)^2
  first : p=D*M 2+σ*(M 1+M 2)
  slope : k*M 2=M 1+σ*M 2
  top : p=D^2*M 4
  lin : linearE M D k σ=0
  middle : p*D^2/w^2 + middleE M D k t σ=sr p
  sig : σ=0 ∨ σ=1
  tt : t=0 ∨ t=1

lemma bit_case (h : ℕ) : bit h=0 ∨ bit h=1 := by unfold bit;split <;> simp
lemma nat_case (n : ℕ) : (n:K)=0 ∨ (n:K)=1 := by
  have hh : (n:K)^2=n := by simpa using prime_bit (n:ℤ)
  exact mul_eq_zero.mp (by rw [mul_sub,mul_one,←sq,hh,sub_self] : (n:K)*((n:K)-1)=0)
    |>.imp_right sub_eq_zero.mp

lemma ps_identity {X Y A B H p : K} (he : A+B=1) (hs : X+Y=1) (hp : p^2=X*Y)
    (hx : X=A^2+(A*B)^2*H) :
    p^2=(A*B)^2+(A*B)^2*H+(A*B)^4*H^2 := by grind only

lemma to_rs {x z : L} {a b : K} {j h t : ℕ}
    (B : Branch j h (2*h) a b x z) (hc : CC j h a b ≠ 0)
    (he : Raw h t (a^j) (b^j) (a^h)⁻¹ (b^h)⁻¹ (CC j h a b/HH j (2*h) a b)
      (JJ j h a b/HH j (2*h) a b) (pp j a b)) :
    RS (moment (a^j) (b^j) (a^h)⁻¹ (b^h)⁻¹) (a^h*b^h)
      (CC j h a b/HH j (2*h) a b) (JJ j h a b/HH j (2*h) a b) (pp j a b) (bit h) t := by
  have hs := B.toBR.hs
  have hi : moment (a^j) (b^j) (a^h)⁻¹ (b^h)⁻¹ 2=HH j (2*h) a b := by
    rw [moment2,HH,mul_comm 2 h,pow_mul a h 2,pow_mul b h 2]
  have hu : moment (a^j) (b^j) (a^h)⁻¹ (b^h)⁻¹ 1=HH j h a b := moment1 ..
  have hp : pp j a b ^ 2=a^j*b^j := sr_sq _
  have ha := pow_ne_zero h B.left.ne
  have hb := pow_ne_zero h B.right.ne
  refine ⟨mul_ne_zero ha hb,hi.symm ▸ B.nz,div_ne_zero hc B.nz,moment_step ha hb hs _ _,
    ?_,?_,?_,?_,he.p0,he.lin0,he.mid0 hp,bit_case h,nat_case _⟩
  · rw [hu,hi,B.toBR.H1]
  · rw [hi]
    exact ps_identity hs B.toBR.weight hp B.toBR.Xeq
  · rw [hi,hu,div_mul_cancel₀ _ B.nz,CC,JJ]
    rcases bit_case h with h0|h0 <;> rw [h0] <;> grind only
  · rw [hi,hu,div_mul_cancel₀ _ B.nz,JJ]

end FH
end

noncomputable section
namespace FH
namespace RS
variable {M : ℕ → K} {w D k p σ t z : K}

def T0 (w z : K) := w^2+z^2+z
def J0 (w z σ : K) := w^2*T0 w z+σ*(z+w+1)^2
def N0 (w z σ : K) := (z+1)*J0 w z σ+σ*w^2*(z+w+1)
def V0 (w z σ : K) :=
  let u := z+w+1
  let b := z+w+σ
  w^2*(b^3*(z+1)+b*w^2+σ*(b*(z+1+w*u)+w*u+w^2))
def K0 (w z σ : K) := (J0 w z σ+N0 w z σ)*T0 w z+V0 w z σ

lemma eq3 (H : RS M w D k p σ t) : w*M 3=1+(w+1)*M 2 := by
  have h := H.step 1
  norm_num at h
  rw [h,H.one]
  ring
lemma eq4 (H : RS M w D k p σ t) : w^2*M 4=1+M 2 := by
  have h := H.step 2
  norm_num at h
  have := H.eq3
  grind only
lemma eq5 (H : RS M w D k p σ t) : w^3*M 5=1+w+(w^2+w+1)*M 2 := by
  have h := H.step 3
  norm_num at h
  have := H.eq3
  have := H.eq4
  grind only
lemma eq6 (H : RS M w D k p σ t) : w^4*M 6=1+(w^2+w+1+w)*M 2 := by
  have h := H.step 4
  norm_num at h
  have := H.eq4
  have := H.eq5
  grind only

lemma key (H : RS M w D k p σ t) (hz : z*M 2=1) : k=z+w+σ := by
  apply mul_right_cancel₀ H.hn
  rw [H.slope,H.one]
  linear_combination -hz

lemma pkey (H : RS M w D k p σ t) (hz : z*M 2=1) : z*p=D+σ*(z+w+1) := by
  rw [H.first,H.one]
  linear_combination (D+σ*(w+1))*hz

lemma jkey (H : RS M w D k p σ t) (hz : z*M 2=1) : J0 w z σ=D^2 := by
  have hp := H.pkey hz
  have he : (z*p)^2=w^2*T0 w z := by
    rw [mul_pow,H.ps,T0]
    grind only
  rw [hp] at he
  unfold J0
  rcases H.sig with h|h <;> grind only
lemma nkey (H : RS M w D k p σ t) (hz : z*M 2=1) : N0 w z σ=w^2*D := by
  have he : w^2*(z*p)=D^2*(z+1) := by
    rw [H.top]
    linear_combination D^2*z*H.eq4 + D^2*hz
  rw [H.pkey hz] at he
  rw [N0,H.jkey hz]
  grind only

lemma kkey (H : RS M w D k p σ t) (hz : z*M 2=1) : K0 w z σ=0 := by
  have hA : w^4*z*((k+σ)*M 4+M 3)=w^2*T0 w z := by
    have := H.eq3
    have := H.eq4
    rw [H.key hz,T0]
    grind only
  have hB : w^4*z*((k+σ)*M 6+M 5)=T0 w z := by
    have := H.eq5
    have := H.eq6
    rw [H.key hz,T0]
    grind only
  have hC : w^4*z*(σ*(k*(M 4+M 3)+M 3+M 2)+k*(k^2*M 4+M 2))=V0 w z σ := by
    have e3 : w*z*M 3=z+w+1 := by linear_combination z*H.eq3+(w+1)*hz
    have e4 : w^2*z*M 4=z+1 := by linear_combination z*H.eq4+hz
    unfold V0
    dsimp only
    rw [←H.key hz]
    linear_combination w^2*(k^3+σ*k)*e4 + w^3*σ*(k+1)*e3 + w^4*(σ+k)*hz
  have hl := H.lin
  unfold linearE at hl
  rw [K0,H.jkey hz,H.nkey hz]
  linear_combination w^4*z*hl-D*hA-D^2*hB-hC

end RS
end FH
end

noncomputable section
namespace FH.RS
variable {M : ℕ → K} {w D k p σ t z : K}

def f0 (w z : K) := (1) + (1+w^2)*z + (1)*z^2 + (1)*z^3
def g0 (w z : K) := (w^3+w^4) + (w+w^2)*z + (w)*z^2 + (1)*z^3 + (1)*z^4

set_option maxHeartbeats 1000000 in
lemma cert0 (w z : K) :
    w^2*(z+(w^2)) = ((w^3+w^4+w^5) + (w+w^2+w^4)*z + (w^3)*z^2 + (1+w+w^2)*z^3)*f0 w z +
      ((1+w) + (w^3)*z + (1+w+w^2)*z^2)*g0 w z ∧
    w^2*(1+w+w^3) = ((w^2+w^4+w^6) + (w+w^3+w^4+w^5)*z + (w^2+w^3+w^4)*z^2 + (1+w^3)*z^3)*f0 w z +
      ((1+w^2) + (w^2+w^3+w^4)*z + (1+w^3)*z^2)*g0 w z := by
  unfold f0 g0
  constructor <;> grind only

lemma red0 (hw : w≠0) (hf : f0 w z=0) (hg : g0 w z=0) :
    z=w^2 ∧ 1+w+w^3=0 := by
  obtain ⟨h1,h2⟩ := cert0 w z
  rw [hf,hg,mul_zero,mul_zero,zero_add] at h1 h2
  have h3 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hw)
  exact ⟨by grind only,(mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hw)⟩

def f1 (w z : K) := (1+w^4) + (w^6)*z + (1+w^6+w^8)*z^2 + (1)*z^4 + (1+w^4)*z^6
def g1 (w z : K) := (w^4) + (w^4+w^5+w^6)*z + (1+w^3+w^4)*z^2 + (1+w^3)*z^3 + (1+w^2)*z^4 + (1+w^2)*z^5

set_option maxHeartbeats 1000000 in
lemma cert1 (w z : K) :
    w^10*(z+(1+w+w^2+w^4+w^5+w^6)) = ((w^5+w^7+w^10+w^11+w^12) + (w^6+w^7+w^11+w^12+w^13)*z + (w+w^3+w^4+w^5+w^8+w^9+w^11+w^12)*z^2 + (w^4+w^8+w^9+w^11)*z^3 + (w+w^5+w^8+w^10)*z^4)*f1 w z +
      ((w+w^3+w^5+w^7) + (w+w^3+w^4+w^6+w^7+w^9+w^11+w^14)*z + (w^4+w^5+w^10+w^12+w^13+w^15)*z^2 + (w^4+w^10+w^11+w^13+w^14)*z^3 + (w+w^3+w^4+w^5+w^6+w^7+w^9+w^10+w^12+w^13)*z^4 + (w+w^3+w^5+w^7+w^8+w^12)*z^5)*g1 w z ∧
    w^10*(1+w+w^2+w^5+w^6+w^7+w^8+w^9+w^12) = ((w^4+w^7+w^11+w^12+w^15+w^18) + (w^5+w^6+w^8+w^12+w^13+w^16+w^19)*z + (1+w^4+w^5+w^6+w^7+w^8+w^11+w^12+w^13+w^15+w^16+w^18)*z^2 + (w^4+w^6+w^8+w^9+w^13+w^15+w^16+w^17)*z^3 + (1+w^2+w^3+w^4+w^8+w^11+w^13+w^14+w^15+w^16)*z^4)*f1 w z +
      ((1+w^3+w^4+w^6+w^7+w^11+w^13) + (1+w^3+w^4+w^5+w^9+w^11+w^12+w^16+w^17+w^19+w^20)*z + (w^4+w^5+w^7+w^8+w^10+w^11+w^12+w^13+w^14+w^15+w^16+w^17+w^19+w^20+w^21)*z^2 + (w^6+w^9+w^10+w^11+w^12+w^13+w^14+w^15+w^17+w^18+w^20)*z^3 + (1+w^3+w^4+w^5+w^6+w^8+w^9+w^13+w^14+w^16+w^17+w^19)*z^4 + (1+w^3+w^5+w^6+w^8+w^10+w^11+w^14+w^17+w^18)*z^5)*g1 w z := by
  unfold f1 g1
  constructor <;> grind only

lemma red1 (hw : w≠0) (hf : f1 w z=0) (hg : g1 w z=0) :
    z=1+w+w^2+w^4+w^5+w^6 ∧ 1+w+w^2+w^5+w^6+w^7+w^8+w^9+w^12=0 := by
  obtain ⟨h1,h2⟩ := cert1 w z
  rw [hf,hg,mul_zero,mul_zero,zero_add] at h1 h2
  have h3 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hw)
  exact ⟨by grind only,(mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hw)⟩

lemma reduce_zero (H : RS M w D k p 0 t) (hz : z*M 2=1) : z=w^2 ∧ 1+w+w^3=0 := by
  have hz' : z≠0 := left_ne_zero_of_mul_eq_one hz
  apply red0 H.wn
  · have hn : (z+1)*D=w^2 := by
      have h := H.nkey hz
      rw [N0,H.jkey hz,zero_mul,zero_mul,add_zero] at h
      apply mul_right_cancel₀ H.dn
      linear_combination h
    have hj := H.jkey hz
    rw [J0,zero_mul,add_zero] at hj
    have hh : z*f0 w z=T0 w z*(z+1)^2+w^2 := by unfold f0 T0;grind only
    have ht : w^2*(z*f0 w z)=0 := by
      rw [hh,mul_add,←mul_assoc,hj,←mul_pow,mul_comm D,hn]
      grind only
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ H.wn))).resolve_left hz'
  have he : K0 w z 0=w^2*z*g0 w z := by unfold K0 J0 N0 J0 V0 T0 g0;grind only
  rw [H.kkey hz] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero (pow_ne_zero _ H.wn) hz')

lemma reduce_one (H : RS M w D k p 1 t) (hz : z*M 2=1) :
    z=1+w+w^2+w^4+w^5+w^6 ∧ 1+w+w^2+w^5+w^6+w^7+w^8+w^9+w^12=0 := by
  apply red1 H.wn
  · have he : f1 w z=w^4*J0 w z 1+N0 w z 1^2 := by unfold f1 N0 J0 T0;grind only
    rw [he,H.jkey hz,H.nkey hz]
    grind only
  have he : K0 w z 1=g1 w z := by unfold K0 N0 J0 V0 T0 g1;grind only
  exact he ▸ H.kkey hz

end FH.RS
end

noncomputable section
namespace FH
variable {a b x y w H : K} {d : ℕ}

lemma swap_bad (_ha : a≠0) (_hb : b≠0) (hs : a+b=1) (hw : w=a*b)
    (h3 : 1+w+w^3=0) (hx : x=a^2+w^2*H) (hz : w^2*H=1) (hy : x+y=1)
    (hd : x=(a^d)^2) (he : y=(b^d)^2) : False := by
  have hx' : x=b^2 := by grind only
  have hy' : y=a^2 := by grind only
  have h1 := square_inj (hd.symm.trans hx')
  have h2 := square_inj (he.symm.trans hy')
  have hwd : w^d=w := by rw [hw,mul_pow,h1,h2,mul_comm]
  have h4 : w^4+w^2=w := by grind only
  have hm : (w^2-a)*(w^2-b)=0 := by grind only
  have hw' : (w^2)^d=w^2 := by rw [←pow_mul,mul_comm 2 d,pow_mul,hwd]
  have hn : a≠b := by grind only
  rcases mul_eq_zero.mp hm with h|h
  · rw [sub_eq_zero.mp h,h1] at hw'
    exact hn hw'.symm
  rw [sub_eq_zero.mp h,h2] at hw'
  exact hn hw'

end FH
end

noncomputable section
namespace FH.RS

def r0 (w : K) := 1+w+w^2+w^4+w^5+w^6
def r1 (w : K) := w^4+w^5+w^7+w^8+w^9
def r2 (w : K) := w^2+w^3+w^5+w^7+w^8+w^10
def r3 (w : K) := 1+w+w^3+w^6+w^7+w^9+w^11
def r4 (w : K) := w^2+w^4+w^5+w^6
def r5 (w : K) := 1+w+w^3+w^4+w^7+w^8+w^9+w^11
def r6 (w : K) := w+w^2+w^5+w^6+w^7+w^8+w^10+w^11
def r7 (w : K) := 1+w^2+w^3+w^6+w^7+w^9+w^11
def r8 (w : K) := w+w^2+w^5+w^6+w^9+w^11
def r9 (w : K) := w+w^2+w^5+w^7+w^8+w^11
def r10 (w : K) := w^5+w^6+w^7+w^8
def r11 (w : K) := 1+w+w^2+w^5+w^6+w^7+w^8+w^9+w^12
def r12 (w : K) := w^2+w^3+w^4+w^7+w^8+w^9+w^10
def r13 (w : K) := 1+w+w^2+w^3+w^5+w^6+w^7+w^8+w^10
def r14 (w : K) := 1+w^2+w^4+w^11
def r15 (w : K) := w+w^3+w^4+w^5+w^7+w^11

variable {M : ℕ → K} {w D k p t z : K}

lemma rtable (hw : r11 w=0) :
    r0 w*r1 w=1 ∧ N0 w (r0 w) 1=w^2*r2 w ∧
    r0 w*r3 w=r2 w+1*(r0 w+w+1) ∧ r4 w=r0 w+w+1 ∧
    w*r5 w=1+(w+1)*r1 w ∧ w*r6 w=r5 w+r1 w ∧ w*r7 w=r6 w+r5 w ∧
    w*r8 w=r7 w+r6 w ∧ w*r9 w=r8 w+r7 w ∧ w*r10 w=r9 w+r8 w := by
  unfold r11 at hw
  unfold N0 J0 T0 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> grind only

lemma find_vals (H : RS M w D k p 1 t) (hz : z*M 2=1) :
    r11 w=0 ∧ M 2=r1 w ∧ D=r2 w ∧ p=r3 w ∧ k=r4 w ∧ M 3=r5 w ∧ M 4=r6 w ∧
    M 5=r7 w ∧ M 6=r8 w ∧ M 7=r9 w ∧ M 8=r10 w := by
  obtain ⟨hz',hw⟩ := H.reduce_one hz
  change z=r0 w at hz'
  change r11 w=0 at hw
  subst z
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := rtable hw
  have he := left_ne_zero_of_mul_eq_one hz
  have hm := mul_left_cancel₀ he (hz.trans h1.symm)
  have hd := mul_left_cancel₀ (pow_ne_zero _ H.wn) ((H.nkey hz).symm.trans h2)
  have hp : p=r3 w := mul_left_cancel₀ he (by rw [H.pkey hz,hd,h3])
  have hk := (H.key hz).trans h4.symm
  have h3' : M 3=r5 w := mul_left_cancel₀ H.wn (by rw [H.eq3,hm,h5])
  have h4' : M 4=r6 w := mul_left_cancel₀ H.wn (by rw [H.step 2,h3',hm,h6])
  have h5' : M 5=r7 w := mul_left_cancel₀ H.wn (by rw [H.step 3,h4',h3',h7])
  have h6' : M 6=r8 w := mul_left_cancel₀ H.wn (by rw [H.step 4,h5',h4',h8])
  have h7' : M 7=r9 w := mul_left_cancel₀ H.wn (by rw [H.step 5,h6',h5',h9])
  have h8' : M 8=r10 w := mul_left_cancel₀ H.wn (by rw [H.step 6,h7',h6',h10])
  exact ⟨hw,hm,hd,hp,hk,h3',h4',h5',h6',h7',h8'⟩

end FH.RS
end

noncomputable section
namespace FH.RS
variable {M : ℕ → K} {w D k p t : K}

def rc (w t : K) :=
  r3 w*(r2 w)^2+w^2*((r4 w^2*r6 w+r1 w)*r2 w+t*r2 w^2*r6 w+r2 w^3*r8 w+
    (t+1)*r2 w^4*r10 w+1*(r2 w*(r5 w+r6 w)+r2 w^2*(r7 w+r8 w)+r1 w+r6 w))

set_option maxHeartbeats 1000000 in
lemma rc_eq (hw : r11 w=0) (ht : t=0 ∨ t=1) :
    rc w t=w^2*(r13 w+t*(r12 w+r13 w)) := by
  unfold rc r1 r2 r3 r4 r5 r6 r7 r8 r10 r12 r13
  unfold r11 at hw
  rcases ht with rfl|rfl <;> grind only

lemma rinv (hw : r11 w=0) (ht : t=0 ∨ t=1) :
    r3 w ≠ (r13 w+t*(r12 w+r13 w))^2 := by
  have hh : (r3 w+(r13 w+t*(r12 w+r13 w))^2)*(r15 w+t*(r14 w+r15 w))=1 := by
    unfold r3 r12 r13 r14 r15
    unfold r11 at hw
    rcases ht with rfl|rfl <;> grind only
  intro he
  have hz : r3 w+(r13 w+t*(r12 w+r13 w))^2=0 := by grind only
  exact left_ne_zero_of_mul_eq_one hh hz

lemma no_one (H : RS M w D k p 1 t) : False := by
  obtain ⟨hw,h2,hd,hp,hk,h3,h4,h5,h6,_,h8⟩ := H.find_vals (inv_mul_cancel₀ H.hn)
  have he := H.middle
  rw [middleE,h2,hd,hp,hk,h3,h4,h5,h6,h8] at he
  field_simp [H.wn] at he
  have hh : rc w t=sr (r3 w)*w^2 := by
    unfold rc
    linear_combination he
  rw [rc_eq hw H.tt,mul_comm (sr _)] at hh
  have h := mul_left_cancel₀ (pow_ne_zero _ H.wn) hh
  exact rinv hw H.tt (by rw [h,sr_sq])

end FH.RS
end

noncomputable section
namespace FH
variable {a b : K} {x z : L} {j l h h' m m' : ℕ} {d : ℝ}

lemma simple_bad (B : Branch j h (2*h) a b x z) (C : BR l h a b x z)
    (hl : j<l) (hl' : l<64*j) (ha : a^j=a^l) (hb : b^j=b^l)
    (hz : E z d) (hd : 0<d) (hd' : d<1) : False := by
  obtain ⟨r,s,t,G⟩ := make_jump B.toBR C hl hl'
  obtain ⟨hc,hq⟩ := simple_dist B hz hd hd'
  have hs := to_rs B hc (get_raw B C G ha hb hz hd hd' hq)
  rcases bit_case h with he|he
  · rw [he] at hs
    obtain ⟨h1,h2⟩ := hs.reduce_zero (inv_mul_cancel₀ hs.hn)
    have hm := inv_mul_cancel₀ hs.hn
    rw [h1,moment2,←pow_mul,←pow_mul,mul_comm h 2] at hm
    have hh (u : K) : u^j=((u^h)^r)^2 := by
      rw [G.old,←pow_mul,←pow_mul,show 2*h*r=h*(r*2) by ring]
    exact swap_bad (pow_ne_zero h B.left.ne) (pow_ne_zero h B.right.ne) B.toBR.hs rfl
      h2 B.toBR.Xeq hm B.toBR.weight (hh a) (hh b)
  rw [he] at hs
  exact hs.no_one

lemma both_integral (B : Branch j h m a b x z) (C : Branch l h' m' a b x z)
    (hl : j < l) (hl' : l < 64*j) : V z 1 := by
  by_contra hn
  have h0 : z ≠ 0 := by intro e;rw [e] at hn;exact hn (V.zero _)
  obtain ⟨r,hr,hz⟩ := wt_pos h0 B.left.small
  have he : r<1 := lt_of_not_ge (mt hz.v.mono hn)
  have ht := dist_match hr he B C hz
  subst m'
  obtain ⟨hk,ha,hb⟩ := aligned B C hz hr he
  subst h'
  have hm := no_multi B C hl hl' hz hr he
  subst m
  exact simple_bad B C.toBR hl hl' ha hb hz hr he

end FH
end

/-! ## Integral distance from a multiplicative lift -/

noncomputable section
namespace FH
open Polynomial
variable {x z : L} {a b : K} {j l h n m k t : ℕ}

structure IR (n : ℕ) (a b : K) (x z : L) : Prop extends BR n 1 a b x z where
  near : V z 1
  jp : JJ n 1 a b = pp n a b

lemma mk_ir (B : Branch j h m a b x z) (C : Branch l k n a b x z) (hl : j<l)
    (hl' : l<64*j) : IR j a b x z ∧ IR l a b x z := by
  have hv := both_integral B C hl hl'
  obtain ⟨rfl,_,hj⟩ := B.integral hv
  obtain ⟨rfl,_,hl0⟩ := C.integral hv
  exact ⟨⟨B.toBR,hv,hj⟩,⟨C.toBR,hv,hl0⟩⟩

lemma Disk.arg1 (D : Disk x z a) (hv : V z 1) : V (arg 1 a x) 1 := by
  have hh := (D.near hv le_rfl).sq_change D.unit.v le_rfl
  have ht := te (pow_ne_zero 2 D.ne)
  rw [arg,inc,Nat.mul_one]
  have he := ((hh.div0 (ht.cast rfl)).div e2).mono
    (by norm_num : (1:ℝ) ≤ 1+1-1)
  rw [tpow] at he ⊢
  convert! he using 1
  field_simp [(te D.ne).ne]

lemma low_v {y : L} (t h : ℕ) (hx : V x 1) (hy : V y 0) : V (pol t h x y) 1 := by
  have hv := hx.mono (by norm_num : (0:ℝ)≤1)
  have hf : V (1+2*(t:L)) 0 := v1.add ((vnat t).two.mono (by norm_num))
  have hu : V (pureP t x) 1 :=
    ((((hx.pow 2).mono (by norm_num)).lmul hf).add ((hv.p0 3).two)).add
      (((vnat t).add v1).two.mul0 (hv.p0 _))
  exact hu.add (((tv (bit h)).two).mul0 (((((vsq hv).mul0 (vsq hy)).add
      (hy.p0 2)).add (hy.p0 4))))

lemma IR.different (B : IR j a b x z) (C : IR l a b x z) (hl : j<l) (hl' : l<64*j) :
    a^j ≠ a^l := by
  intro he
  have hw := B.toBR.weight
  rw [he] at hw
  have hf := add_left_cancel (hw.trans C.toBR.weight.symm)
  obtain ⟨d,e,t,G⟩ := make_jump B.toBR C.toBR hl hl'
  have ha := B.left.arg1 B.near
  have hb := B.right.arg1 B.near
  have hh := G.eq8 B.toBR C.toBR he hf (ha.mono (by norm_num)) (hb.mono (by norm_num))
  have hg := ((low_v t 1 ha B.left.unit.i0.v).lmul (tv (a^j))).add
    ((low_v t 1 hb B.right.unit.i0.v).lmul (tv (b^j)))
  have hc : V (carryP j a b) 1 := hg.congr (hh.rev.mono (by norm_num))
  exact (by norm_num : ¬ (1:ℝ)≤0) ((carry_v B.toBR).le hc)

lemma IR.odd (B : IR n a b x z) : ∃ m, n=2*(2*m+1) := by
  obtain ⟨_,he,⟨m,rfl⟩⟩ := B.H.odd
  exact ⟨m,by simpa using he⟩

end FH
end

noncomputable section
namespace FH
open Finset
variable {x y v' r : L} {a : K} {n m : ℕ}

lemma fp_four (hn : 6 ≤ n) (he : n=2*(2*m+1)) (hx : V x 0) :
    V (fp n x-(-x+((n:L)-1)/3*x^2)) 2 := by
  have hen : Even n := even_iff_two_dvd.mpr ⟨_,he⟩
  have hz : V (∑ i ∈ Ico 4 n, fc n i*x^(i+1)) 2 := by
    apply V.sum
    intro i hi
    have := (mem_Ico.mp hi).1
    exact ((vfc (evenV hen) i).mul0 (hx.p0 _)).mono
      (by exact_mod_cast (by omega : 2 ≤ i/2))
  have h1 : fc n 1 = ((n:L)-1)/3 := by
    norm_num [fc,wfac,wb,fall,_root_.bernoulli_two,Nat.factorial]
    ring
  have h3 : V (fc n 3) 2 := by
    have hh : V ((n:L)-↑(1+1:ℕ)) 2 := by
      rw [he];push_cast
      convert! (vnat m).four using 1
      ring
    rw [fc,fall,fall,fall]
    exact ((hh.lmul (v1.mul0 ((vnat _).sub (vnat _)))).mul0
      ((vnat _).sub (vnat _))).lmul (vwfac _)
  rw [fp,←sum_range_add_sum_Ico _ (show 4≤n by omega)]
  convert! hz.add (h3.mul0 (hx.p0 4)) using 1
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_one]
  simp only [fc_zero,h1,fc2]
  norm_num
  ring

lemma LL_eight (hn : 6 ≤ n) (he : n=2*(2*m+1)) (hy : V y 0) :
    V (LL n y-(1+(2+4*((m:L)+1))*(y+y^2))) 3 := by
  have ht : E (3:L) 0 := by simpa using eodd (n:=3) (by decide)
  have hen : Even n := even_iff_two_dvd.mpr ⟨_,he⟩
  have hv := ((evenV hen).mul (fp_four hn he hy)).mono (by norm_num : (3:ℝ)≤1+2)
  have hl : V ((m:L)+1) 0 := (vnat _).add v1
  have hh : V (2*(m:L)^2-2) 0 :=
    (((vnat _).p0 2).two.mono (by norm_num)).sub (e2.v.mono (by norm_num))
  rw [LL_fp (by omega : n≠0)]
  convert! (hv.sub (e8.v.mul0 (hl.mul0 hy))).add
    (e8.v.mul0 ((hh.div0 ht).mul0 (hy.p0 2))) using 1
  rw [he]
  push_cast
  ring

lemma xinv_exp (hy : V y 0) (hr : V r 0) (hv : V v' 0) (he : y*(1+2*v')=r) :
    V (y-r) 1 ∧ V (y-r-2*r*v') 2 := by
  have hh : V (y-r) 1 := by
    rw [←he]
    convert! (hy.mul0 hv).two.neg using 1
    ring
  refine ⟨hh,?_⟩
  convert! ((hh.mul0 hv).twice.neg.sub ((hr.mul0 hv).four)) using 1
  linear_combination he

lemma LL_shift (hn : 6 ≤ n) (he : n=2*(2*m+1)) (hy : V y 0) (hr : V r 0)
    (hv : V v' 0) (hy' : y*(1+2*v')=r) :
    V (LL n y-(1+2*(r+r^2)+4*(((m:L)+1)*(r+r^2)+r*v'))) 3 := by
  obtain ⟨ha,hb⟩ := xinv_exp hy hr hv hy'
  have hc := ha.sq_change hy le_rfl
  norm_num at hc
  have hu := (e2.v.mul (hb.add hc)).mono (by norm_num : (3:ℝ)≤1+2)
  have hh := ha.add (hc.mono (by norm_num))
  have ht := (e4.v.mul (hh.lmul ((vnat m).add v1))).mono (by norm_num : (3:ℝ)≤2+1)
  convert! ((LL_eight hn he hy).add hu).add ht using 1
  ring

end FH
end

noncomputable section
namespace FH
variable {x u : L} {a : K} {n m : ℕ}

lemma amp_even (hx : V x 0) (he : n=2*(2*m+1)) : V (amp n x-(1+4*sqU x)) 3 := by
  have hm : 0 < 2*m+1 := by omega
  have h := four_bp (vsq hx) hm
  have hu := ((((vnat (2*m+1)).sub v1).mul0 ((vsq hx).p0 2))).two
  have hv := (odd_close (show Odd (2*m+1) from ⟨_,rfl⟩)).mul0 (vsq hx)
  have ht := (((h.mono (by norm_num : (1:ℝ)≤2)).add hu).lmul (vnat (2*m+1))).add hv
  rw [he,amp_id x hm]
  convert! (e4.v.mul ht).mono (by norm_num : (3:ℝ)≤2+1) using 1
  ring

lemma T_mul_shift {p q r w : L} (hp : V (p-(1+4*w)) 3) (hv : V w 0)
    (hq : V (q-(1+2*r)) 3) (hr : V r 0) (hq0 : V q 0) :
    V (p*q-(1+2*r+4*w)) 3 := by
  have hh := hp.cross_mul hq hq0 (v1.add (hv.four.mono (by norm_num))) le_rfl le_rfl
  convert! hh.add (e8.v.mul0 (hr.mul0 hv)) using 1
  ring

def Q0 (n : ℕ) (a : K) (x : L) := (T n x-τ (a^n))/2
def adj (m : ℕ) (r u : L) := ((m:L)+1)*(r+r^2)+r*(u*r)+sqU (u*r)

lemma T_digit (hn : 6≤n) (he : n=2*(2*m+1)) (ha : a≠0) (hu : V u 0) (hx : x=τ a+2*u) :
    V (Q0 n a x-(τ (a^n/a)+τ (a^n/a^2)+2*τ (a^n)*adj m (τ a⁻¹) u)) 2 := by
  have ht := te ha
  let r := τ a⁻¹
  have hr : E r 0 := te (inv_ne_zero ha)
  have hv := hu.mul0 hr.v
  have hx0 : E x 0 := hx.symm ▸ ht.add (hu.two.gt (by norm_num))
  have hx1 : x=τ a*(1+2*(u*r)) := by
    unfold r
    rw [hx,tinv]
    field_simp [ht.ne]
  have hy : x⁻¹*(1+2*(u*r))=r := by
    rw [←mul_right_inj' hx0.ne,mul_inv_cancel_left₀ hx0.ne,hx1]
    unfold r
    rw [tinv]
    field_simp [ht.ne]
  let z := ((m:L)+1)*(r+r^2)+r*(u*r)
  have hz : V z 0 := (((vnat _).add v1).mul0 (vsq hr.v)).add (hr.v.mul0 hv)
  have hq : V (LL n x⁻¹-(1+2*(sqU r+2*z))) 3 := by
    convert! LL_shift hn he hx0.i0.v hr.v hv hy using 1
    unfold z sqU
    ring
  have he' : Even n := even_iff_two_dvd.mpr ⟨_,he⟩
  have hd := T_mul_shift (amp_even hv he) (vsq hv) hq ((vsq hr.v).add
    (hz.two.mono (by norm_num))) (LL_exact (by omega) he' hx0.i0.v).v
  have hh := ((hd.lmul (tv (a^n))).div e2).mono (by norm_num : (2:ℝ) ≤ 3-1)
  have hf : T n x=τ (a^n)*amp n (u*r)*LL n x⁻¹ := by
    rw [T_unit _ hx0.ne,tpow,amp,←mul_pow,←hx1]
  rw [Q0,hf,div_eq_mul_inv (a^n) a,div_eq_mul_inv (a^n) (a^2),←inv_pow,tmul,tmul,tpow (a⁻¹) 2]
  convert! hh using 1
  unfold z adj sqU r
  ring

end FH
end

noncomputable section
namespace FH
open Polynomial
variable {x z u v' : L} {a b : K} {n m : ℕ}

def firstH (n : ℕ) (a b : K) := a^n/a+b^n/b
def secondH (n : ℕ) (a b : K) := a^n/a^2+b^n/b^2

lemma IR.p (B : IR n a b x z) : firstH n a b+secondH n a b=pp n a b := by
  simpa [firstH,secondH,JJ,HH,bit] using B.jp

def coeff1 (n : ℕ) (a b : K) :=
  sr (a^n/a*(b^n/b))+sr (a^n/a^2*(b^n/b^2))+sr (firstH n a b*secondH n a b)

def mix (n m : ℕ) (a b : K) (u v' : L) :=
  τ (pp n a b)+τ (sr (pp n a b))+τ (coeff1 n a b)+
    τ (a^n)*adj m (τ a⁻¹) u + τ (b^n)*adj m (τ b⁻¹) v'

lemma Q_sum (B : IR n a b x z) (he : n=2*(2*m+1)) (hu : V u 0) (hv : V v' 0)
    (hx : x=τ a+2*u) (hy : x+1=τ b+2*v') :
    V (Q0 n a x+Q0 n b (x+1)+carryP n a b-2*mix n m a b u v') 2 := by
  have hn := B.size
  have h1 := T_digit (by omega : 6≤n) he B.left.ne hu hx
  have h2 := T_digit (by omega : 6≤n) he B.right.ne hv hy
  have h3 := carry_err B.toBR
  have h4 := tcarry (a^n/a) (b^n/b)
  have h5 := tcarry (a^n/a^2) (b^n/b^2)
  have h6 := tcarry (firstH n a b) (secondH n a b)
  rw [B.p] at h6
  have h7 := ((tadd (sr (a^n/a*(b^n/b))) (sr (a^n/a^2*(b^n/b^2)))).add
    (tadd (sr (a^n/a*(b^n/b))+sr (a^n/a^2*(b^n/b^2))) (sr (firstH n a b*secondH n a b)))).twice
  convert! (((h1.add h2).add h3).add ((h4.add h5).add h6)).add h7 using 1
  unfold mix coeff1 firstH secondH
  ring

lemma IR.digit (B : IR n a b x z) (he : n=2*(2*m+1)) (hu : V u 0) (hv : V v' 0)
    (hx : x=τ a+2*u) (hy : x+1=τ b+2*v') :
    R (mix n m a b u v') = 1 := by
  have hn := B.size
  have hh := T_digit (by omega : 6≤n) he one_ne_zero (V.zero 0) (show 1=τ 1+2*0 by simp)
  have h1 : V ((T n 1-1)/2-2) 2 := by
    convert! hh.add ((vnat m).add v1).four using 1
    simp [Q0,adj,sqU]
    ring
  have h2 := Q_sum B he hu hv hx hy
  have h3 := ((ewb (by omega) B.H.even).v.div e2).mono
    (show (2:ℝ) ≤ (n:ℝ)-1-1 by linarith [show (12:ℝ)≤n by exact_mod_cast hn])
  have hr := (f_root n x).mp B.root
  rw [←raabe_zero,T_zero] at hr
  have h4 : V (2*(mix n m a b u v'-1)) 2 := by
    convert! (h1.add h3).sub h2 using 1
    unfold Q0 carryP
    linear_combination hr/2
  have ht := h4.div e2
  rw [mul_div_cancel_left₀ _ e2.ne] at ht
  rw [←r1,r_iff (v1.congr (ht.mono (by norm_num))) v1]
  exact ht.gt (by norm_num)

end FH
end

noncomputable section
namespace FH
variable {x z u v' : L} {a b : K} {n m : ℕ}

def adjK (m : ℕ) (r u : K) := ((m:K)+1)*(r+r^2)+r*(u*r)+(u*r+(u*r)^2)
lemma adj_red (m : ℕ) (a : K) (hu : V u 0) :
    V (adj m (τ a) u) 0 ∧ R (adj m (τ a) u) = adjK m a (R u) := by
  have hv := hu.mul0 (tv a)
  have hr := (vnat m).add v1
  have hs := (tv a).add ((tv a).p0 2)
  have hm := (hr.mul0 hs).add ((tv a).mul0 hv)
  refine ⟨hm.add (vsq hv),?_⟩
  unfold adj adjK
  rw [r_add hm (vsq hv),r_add (hr.mul0 hs) ((tv _).mul0 hv),r_mul hr hs,r_add (vnat m) v1,
    r_add (tv _) ((tv _).p0 2),r_pow (tv _),r_mul (tv _) hv,sqU,r_add hv (hv.p0 _),
    r_pow hv,r_mul hu (tv _),rn,r1,rt]

lemma mix_red (n m : ℕ) (a b : K) (hu : V u 0) (hv : V v' 0) :
    R (mix n m a b u v') = pp n a b+sr (pp n a b)+coeff1 n a b+
      a^n*adjK m a⁻¹ (R u) + b^n*adjK m b⁻¹ (R v') := by
  obtain ⟨hu',h1⟩ := adj_red m a⁻¹ hu
  obtain ⟨hv',h2⟩ := adj_red m b⁻¹ hv
  have hs := (tv (pp n a b)).add (tv (sr (pp n a b)))
  have hh := hs.add (tv (coeff1 n a b))
  have ht := (tv (a^n)).mul0 hu'
  unfold mix
  rw [r_add (hh.add ht) ((tv _).mul0 hv'),r_add hh ht,r_add hs (tv _),r_add (tv _) (tv _),
    r_mul (tv _) hu',r_mul (tv _) hv',h1,h2,rt,rt,rt,rt,rt]

def shiftK (Y a b : K) := Y*((b⁻¹+b⁻¹^2)*sr a+b⁻¹^2*a)
def constK (n m : ℕ) (a b : K) :=
  1+m*pp n a b+sr (pp n a b)+coeff1 n a b+shiftK (b^n) a b

lemma IR.residue (B : IR n a b x z) (he : n=2*(2*m+1)) :
    constK n m a b+pp n a b*R ((x-τ a)/2)+secondH n a b*R ((x-τ a)/2)^2 = 0 := by
  let u := (x-τ a)/2
  let v' := (x+1-τ b)/2
  have hu : V u 0 := ((B.left.near B.near le_rfl).div e2).mono (by norm_num)
  have hv : V v' 0 := ((B.right.near B.near le_rfl).div e2).mono (by norm_num)
  have hx : x=τ a+2*u := by unfold u;ring
  have hy : x+1=τ b+2*v' := by unfold v';ring
  have hs : a+1=b := by have := B.sum;grind only
  have hc := tcarry a 1
  rw [hs,t1,mul_one] at hc
  have hr : R v'=R u+sr a := by
    rw [←rt (sr a),←r_add hu (tv _),r_iff hv (hu.add (tv _))]
    convert! (hc.div e2).gt (by norm_num : (0:ℝ)<2-1) using 1
    unfold u v'
    ring
  have hh := B.digit he hu hv hx hy
  rw [mix_red n m a b hu hv,hr] at hh
  have hp := B.p
  change constK n m a b+pp n a b*R u+secondH n a b*(R u)^2=0
  unfold firstH secondH at hp
  unfold constK secondH shiftK
  unfold adjK at hh
  simp only [div_eq_mul_inv,←inv_pow] at hp ⊢
  have := sr_sq a
  grind only

end FH
end

noncomputable section
namespace FH
variable {x z : L} {a b w Y H p : K} {n m : ℕ}

def ell (w : K) := w^4+w^2+1
def quad (w H : K) := ell w*H^2+w^2*H+w^2+1
def bi (w : K) := (w+1)^2
def cbase (a w : K) := w*(1+a)+1/w^2
def vv (a w : K) := w+w^3+(w^2+w+1)*a*w+w^2+1+1/w^2
def valG (w : K) := w^3+1/w^4

lemma IR.first (B : IR n a b x z) : firstH n a b=1+a*b*secondH n a b :=
  ratio_H1 B.left.ne B.right.ne B.sum B.toBR.weight
lemma IR.pform (B : IR n a b x z) : pp n a b=1+(a*b+1)*secondH n a b := by
  rw [←B.p,B.first];ring
lemma IR.Xeq (B : IR n a b x z) : a^n=a^2+(a*b)^2*secondH n a b :=
  ratio_X B.left.ne B.right.ne B.sum B.toBR.weight
lemma IR.Yeq (B : IR n a b x z) : b^n=b^2*(1+a^2*secondH n a b) := by
  have h := B.sum
  have hh := B.toBR.weight
  rw [B.Xeq] at hh
  grind only
lemma IR.eq12 (B : IR n a b x z) : quad (a*b) (secondH n a b)=0 := by
  have hh := ps_identity B.sum B.toBR.weight (show pp n a b^2=a^n*b^n from sr_sq _) B.Xeq
  rw [B.pform] at hh
  unfold quad ell
  grind only
lemma IR.peq (B : IR n a b x z) :
    ell (a*b)*pp n a b^2+(a*b)^2*(a*b+1)*pp n a b+(a*b)^3=0 := by
  have hh := B.eq12
  rw [B.pform]
  unfold quad ell at hh
  unfold ell
  grind only

lemma shift_sq (hb : b≠0) (hs : a+b=1) (hy : Y=b^2*(1+a^2*H)) :
    shiftK Y a b^2=(1+a^2*H)^2*a*(a*b) := by
  have hh : shiftK Y a b=(1+a^2*H)*(a*sr a+a) := by
    rw [shiftK,hy]
    field_simp
    grind only
  rw [hh,mul_pow]
  have := sr_sq a
  grind only

lemma c1_sq (n : ℕ) (a b : K) :
    (coeff1 n a b)^2=pp n a b^2/(a*b)+pp n a b^2/(a*b)^2+firstH n a b*secondH n a b := by
  rw [coeff1,pp,sr_sq,add_pow_char _ _ 2,add_pow_char _ _ 2,sr_sq,sr_sq,sr_sq,mul_pow]
  ring

lemma IR.const_sq (B : IR n a b x z) (m : ℕ) :
    constK n m a b ^ 2 = 1 + (m:K)*pp n a b^2 + pp n a b +
      (pp n a b^2/(a*b)+pp n a b^2/(a*b)^2+
        (1+a*b*secondH n a b)*secondH n a b) +
      (1+a^2*secondH n a b)^2*a*(a*b) := by
  rw [constK,add_pow_char _ _ 2,add_pow_char _ _ 2,add_pow_char _ _ 2,
    add_pow_char _ _ 2,one_pow,mul_pow (m:K),sr_sq,c1_sq,B.first,shift_sq B.right.ne B.sum B.Yeq]
  rcases nat_case m with e|e <;> simp [e]

end FH
end

noncomputable section
namespace FH
variable {a b H w p T ε : K} {x z : L} {n m : ℕ}

lemma cbase_sq (hw : w≠0) (ha : a^2+a=w) (hp : p=1+(w+1)*H)
    (hh : quad w H=0) :
    1+p+(p^2/w+p^2/w^2+(1+w*H)*H)+(1+a^2*H)^2*a*w =
      cbase a w+vv a w*H^2 := by
  rw [hp]
  unfold quad ell at hh
  unfold cbase vv
  field_simp
  grind only

lemma gbase (hw : w≠0) (ha : a^2+a=w) :
    vv a w+bi w*cbase a w+(cbase a w)^2=valG w := by
  unfold vv cbase bi valG
  field_simp
  grind only

def relT (H w ε t : K) := t=H^2*(valG w+ε+bi w*t+t^2)

lemma normT {A V0 : K} (hg : V0+bi w*A+A^2=valG w) (he : ε=0 ∨ ε=1)
    (hp : p=1+(w+1)*H) (hx : A+V0*H^2+ε*p^2+p^2*T+H^2*T^2=0) :
    relT H w ε (T+A+ε) := by
  unfold relT
  rw [←hg]
  unfold bi
  rcases he with rfl|rfl <;> grind only

lemma IR.eq13 (B : IR n a b x z) (he : n=2*(2*m+1)) :
    relT (secondH n a b) (a*b) m ((R ((x-τ a)/2))^2+cbase a (a*b)+m) := by
  have hs := B.sum
  have ha : a^2+a=a*b := by grind only
  have hw := mul_ne_zero B.left.ne B.right.ne
  apply normT (gbase hw ha) (nat_case m) B.pform
  have hc := B.const_sq m
  have ht := cbase_sq hw ha B.pform B.eq12
  have hx := B.residue he
  have hr := congrArg (fun u : K => u^2) hx
  rw [add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow (pp n a b),mul_pow (secondH n a b),
    zero_pow (by decide : (2:ℕ)≠0)] at hr
  linear_combination hr - hc - ht

end FH
end

noncomputable section
namespace FH
variable {w H H' p r s ε δ t T : K}

def coord (w H p : K) := w*H/p
def relR (w r : K) := w*r^2+w*r+w^2+1=0

lemma coord_rel (hp : p=1+(w+1)*H) (hn : p≠0) (hh : quad w H=0) :
    relR w (coord w H p) := by
  unfold relR coord
  field_simp
  unfold quad ell at hh
  rw [hp]
  grind only

lemma coord_T (hp : p=1+(w+1)*H) (hn : p≠0) (ht : relT H w ε t) :
    w^2*t=(coord w H p)^2*(valG w+ε+t^2) := by
  unfold coord
  field_simp
  rw [hp]
  unfold relT bi at ht
  grind only

lemma relR_dist (hr : relR w r) (hs : relR w s) (h : r≠s) (hw : w≠0) : r+s=1 := by
  unfold relR at *
  have he : w*(r-s)*(r+s+1)=0 := by linear_combination hr-hs
  have := (mul_eq_zero.mp he).resolve_left (mul_ne_zero hw (sub_ne_zero.mpr h))
  grind only

lemma coord_dist {q : K} (hw : w≠0) (hp : p=1+(w+1)*H) (hq : q=1+(w+1)*H')
    (hp' : p≠0) (hq' : q≠0) (h : H≠H') : coord w H p ≠ coord w H' q := by
  intro he
  rw [coord,coord,div_eq_div_iff hp' hq',hp,hq] at he
  have h1 : w*H=w*H' := by linear_combination he
  exact h (mul_left_cancel₀ hw h1)

lemma same_bit (hw : w≠0) (h : r≠s)
    (he : ε=0 ∨ ε=1)
    (h1 : w^2*t=r^2*(valG w+ε+t^2))
    (h2 : w^2*t=s^2*(valG w+ε+t^2)) :
    1+w^7=0 ∨ 1+w^4+w^7=0 := by
  have hh : valG w+ε+t^2=0 :=
    (mul_eq_zero.mp (show (r^2-s^2)*(valG w+ε+t^2)=0 by rw [sub_mul,←h1,←h2,sub_self])).resolve_left
      (sub_ne_zero.mpr (mt square_inj h))
  have ht : t=0 := by
    rw [hh,mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hw)
  rw [ht,valG] at hh
  field_simp at hh
  rcases he with rfl|rfl
  · exact .inl (by grind only)
  · exact .inr (by grind only)

lemma diff_bit (hw : w≠0) (hr : relR w r) (hs : r+s=1)
    (he : ε=0 ∨ ε=1) (h1 : w^2*t=r^2*(valG w+ε+t^2))
    (h2 : w^2*(t+1)=s^2*(valG w+(ε+1)+(t+1)^2)) :
    1+w^10+w^11+w^14=0 := by
  have h0 : valG w+(ε+1)+(t+1)^2=valG w+ε+t^2 := by grind only
  rw [h0] at h2
  have hf : valG w+ε+t^2=w^2 := by
    have hh : r^2+s^2=1 := by rw [←add_pow_char _ _ 2,hs,one_pow]
    grind only
  have ht : t=r^2 := by
    rw [hf,mul_comm (r^2)] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ hw) h1
  have hu : w^2*(t^2+t)=w^4+1 := by
    unfold relR at hr
    rw [ht]
    grind only
  have hv : (valG w)^2+valG w+w^4+w^2 = (t^2+t)^2 := by
    rcases he with rfl|rfl <;> grind only
  have hh := congrArg (fun x : K => x^2) hu
  rw [mul_pow,←hv,valG] at hh
  field_simp at hh
  clear hr hs h1 h2 h0 hf ht hu hv he hw
  grind only

end FH
end

noncomputable section
namespace FH
variable {x z : L} {a b w p H H' : K} {j l : ℕ}

def ex13 (w : K) := 1+w+w^2+w^3+w^4+w^5+w^6+w^7+w^8+w^9+w^11+w^12+w^13

lemma integral_factors (hne : w≠1)
    (h : (1+w^7=0 ∨ 1+w^4+w^7=0) ∨ 1+w^10+w^11+w^14=0) :
    1+w^2+w^3=0 ∨ 1+w+w^3+w^4+w^5+w^8+w^10=0 ∨ ex13 w=0 := by
  have h0 : 1+w≠0 := by grind only
  rcases h with (h|h)|h
  · have he : (1+w)*(1+w^2+w^3)*(1+w+w^3)=0 := by grind only
    rcases mul_eq_zero.mp he with h1|h1
    · exact .inl ((mul_eq_zero.mp h1).resolve_left h0)
    · exact .inr (.inl (by grind only))
  · exact .inr (.inl (by grind only))
  · right;right
    apply (mul_eq_zero.mp (show (1+w)*ex13 w=0 by unfold ex13;grind only)).resolve_left h0

lemma IR.distinct (B : IR j a b x z) (C : IR l a b x z) (hl : j<l) (hl' : l<64*j) :
    secondH j a b≠secondH l a b := by
  intro he
  exact B.different C hl hl' (by rw [B.Xeq,C.Xeq,he])

lemma IR.factors (B : IR j a b x z) (C : IR l a b x z) (hl : j<l) (hl' : l<64*j)
    (hne : a*b≠1) :
    1+(a*b)^2+(a*b)^3=0 ∨ 1+(a*b)+(a*b)^3+(a*b)^4+(a*b)^5+(a*b)^8+(a*b)^10=0 ∨ ex13 (a*b)=0 := by
  have hw := mul_ne_zero B.left.ne B.right.ne
  have hr := coord_rel B.pform B.toBR.pne B.eq12
  have hs := coord_rel C.pform C.toBR.pne C.eq12
  have hd := coord_dist hw B.pform C.pform B.toBR.pne C.toBR.pne (B.distinct C hl hl')
  obtain ⟨m,hm⟩ := B.odd
  obtain ⟨n,hn⟩ := C.odd
  have h1 := coord_T B.pform B.toBR.pne (B.eq13 hm)
  have h2 := coord_T C.pform C.toBR.pne (C.eq13 hn)
  apply integral_factors hne
  by_cases hmn : (n:K)=m
  · rw [hmn] at h2
    exact .inl (same_bit hw hd (nat_case m) h1 h2)
  · have hf : (n:K)=m+1 := by
      rcases nat_case m with hm|hm <;> rcases nat_case n with hn|hn <;> grind only
    rw [hf,←add_assoc _ (m:K) 1] at h2
    exact .inr (diff_bit hw hr (relR_dist hr hs hd hw) (nat_case m) h1 h2)

end FH
end

noncomputable section
namespace FH
variable {a b w p : K} {j : ℕ}

lemma swap_prod (a b : K) (i k : ℕ) (h : (a^i+b^k)*(b^i+a^k)=0) :
    ((a^j)^i+(b^j)^k)*((b^j)^i+(a^j)^k)=0 := by
  rw [pow_right_comm a j i,pow_right_comm b j k,pow_right_comm b j i,pow_right_comm a j k]
  rcases mul_eq_zero.mp h with h|h
  · rw [show a^i=b^k by grind only]
    grind only
  · rw [show b^i=a^k by grind only]
    grind only

def psi0 (w : K) := 1+w^2+w^4+w^8

lemma psi0_id (hs : a+b=1) :
    psi0 (a*b)=(a^8+b^1)*(b^8+a^1) := by
  have he : b=1+a := by grind only
  rw [he,psi0]
  grind only

lemma psi0_van (hs : a+b=1) (ht : a^j+b^j=1) (hp : p^2=a^j*b^j)
    (hw : 1+(a*b)^2+(a*b)^3=0) : psi0 p=0 := by
  have he : psi0 (a*b)=0 := by
    suffices ∀ w : K, 1+w^2+w^3=0 → psi0 w=0 from this (a*b) hw
    intro w h
    unfold psi0
    grind only
  rw [psi0_id hs] at he
  have hh : psi0 (p^2)=0 := by rw [hp,psi0_id ht];exact swap_prod a b _ _ he
  apply square_inj
  unfold psi0 at hh ⊢
  grind only

set_option maxHeartbeats 1200000 in
lemma psi0_ex (hw : 1+w^2+w^3=0) (hv : psi0 p=0)
    (he : ell w*p^2+w^2*(w+1)*p+w^3=0) : False := by
  unfold ell at he
  unfold psi0 at hv
  grind only

def psi1 (w : K) := 1+w+w^3+w^4+w^5+w^8+w^10

lemma psi1_id (hs : a+b=1) :
    psi1 (a*b)=(a^10+b^9)*(b^10+a^9) := by
  have he : b=1+a := by grind only
  rw [he,psi1]
  grind only

lemma psi1_van (hs : a+b=1) (ht : a^j+b^j=1) (hp : p^2=a^j*b^j)
    (hw : 1+(a*b)+(a*b)^3+(a*b)^4+(a*b)^5+(a*b)^8+(a*b)^10=0) : psi1 p=0 := by
  have he : psi1 (a*b)=0 := by
    exact hw
  rw [psi1_id hs] at he
  have hh : psi1 (p^2)=0 := by rw [hp,psi1_id ht];exact swap_prod a b _ _ he
  apply square_inj
  unfold psi1 at hh ⊢
  grind only

set_option maxHeartbeats 1200000 in
lemma psi1_ex (hw : 1+w+w^3+w^4+w^5+w^8+w^10=0) (hv : psi1 p=0)
    (he : ell w*p^2+w^2*(w+1)*p+w^3=0) : False := by
  unfold ell at he
  unfold psi1 at hv
  grind only

end FH
end

/-! ## The degree-thirteen obstruction and binary power sums -/

noncomputable section
namespace FH
variable {a b w g u v t : K} {n : ℕ}

/-
The remaining possibility has ex13 w = 0. Here w = a*b, a+b = 1.
In this case the two possible values of p are polynomials in w (ex13_split).
Use the power sum of order 2731. It vanishes for the pair (a,b), so must
also vanish for (a^j,b^j). But the latter pair has sum 1 and product p²,
and the two certificates for p² give nonzero power sums.

The binary coefficients below are ordered with the constant term in the
least significant bit. Thus 15359 encodes ex13. Each reduction supplies
the quotient by ex13 and checks the polynomial identity over the integers
with bitwise addition in characteristic two.
-/

/-- A binary chain for the power sums of two elements whose sum is one. -/
def twin (a b : K) (n : ℕ) := a^n+b^n

lemma twin_even (h : twin a b n=u) (e : u^2=t) : twin a b (2*n)=t := by
  rw [←e,←h,twin,twin,add_pow_char _ _ 2,mul_comm 2 n,pow_mul,pow_mul]

lemma twin_odd (hs : a+b=1) (hw : a*b=g)
    (hu : twin a b n=u) (hv : twin a b (n+1)=v) (e : v^2+g*u^2=t) :
    twin a b (2*n+1)=t := by
  rw [←e,←hu,←hv,←hw,twin,twin,twin,add_pow_char _ _ 2,add_pow_char _ _ 2,
    mul_comm 2 n,pow_succ,pow_succ,pow_mul,pow_mul,pow_succ,pow_succ]
  grind only

lemma twin_one (hs : a+b=1) : twin a b 1=1 := by simpa [twin] using hs
lemma twin_two (hs : a+b=1) : twin a b 2=1 := twin_even (twin_one hs) (one_pow 2)

lemma twin_test (h : twin a b 2731=0) (j : ℕ) : twin (a^j) (b^j) 2731=0 := by
  unfold twin at *
  have he := (show ∀ x y : K, x+y=0 → x=y by intro x y hh; grind only) _ _ h
  rw [pow_right_comm a j,pow_right_comm b j,he]
  grind only

end FH
end

noncomputable section
namespace FH
variable {a b p w : K}

lemma ex13_split (hw : ex13 w=0)
    (he : ell w*p^2+w^2*(w+1)*p+w^3=0) :
    p=w+w^3+w^4+w^5+w^9+w^11+w^12 ∨ p=w^7+w^10+w^11+w^12 := by
  unfold ex13 at hw
  unfold ell at he
  have he' : (p+(w+w^3+w^4+w^5+w^9+w^11+w^12))*(p+(w^7+w^10+w^11+w^12))=0 := by grind only
  rcases mul_eq_zero.mp he' with hh|hh
  · left; grind only
  · right; grind only

end FH
end

noncomputable section
namespace FH
namespace Bits
variable {w : K}

/-- Evaluate a characteristic-two polynomial written in binary. -/
def eval (w : K) (i : ℕ) : K :=
  if _h : i=0 then 0 else ((i%2:ℕ):K)+w*eval w (i/2)
termination_by i
decreasing_by omega

lemma eval_zero (w : K) : eval w 0=0 := by rw [eval,dif_pos rfl]

lemma eval_rec (w : K) (i : ℕ) : eval w i=(i:K)+w*eval w (i/2) := by
  by_cases h : i=0
  · simp [h,eval_zero]
  conv => lhs;rw [eval,dif_neg h]
  have h2 : ((i%2:ℕ):K)=(i:K) := by
    have he := congrArg (fun a : ℕ => (a:K)) (Nat.mod_add_div i 2)
    push_cast at he
    grind only
  rw [h2]

lemma eval_one (w : K) : eval w 1=1 := by rw [eval_rec];simp [eval_zero]

lemma eval_dbl (w : K) (i : ℕ) : eval w (2*i)=w*eval w i := by
  rw [eval_rec,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  push_cast
  grind only

lemma eval_xor (w : K) (i j : ℕ) : eval w (i ^^^ j)=eval w i+eval w j := by
  by_cases h : i+j=0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    simp [eval_zero]
  have he : (i ^^^ j)/2=i/2 ^^^ j/2 := by
    apply Nat.eq_of_testBit_eq
    intro b
    simp only [←Nat.shiftRight_one,Nat.testBit_shiftRight,Nat.testBit_xor]
  have hf : ((i ^^^ j : ℕ):K)=(i:K)+j := by
    have ht (k : ℕ) : ((k%2:ℕ):K)=(k:K) := by
      have hh := congrArg (fun a : ℕ => (a:K)) (Nat.mod_add_div k 2)
      push_cast at hh
      grind only
    have hh : (i ^^^ j)%2=(i+j)%2 := by
      have hh := Nat.testBit_xor i j 0
      simp only [Nat.testBit_zero] at hh
      rcases Nat.mod_two_eq_zero_or_one i with e|e <;>
        rcases Nat.mod_two_eq_zero_or_one j with f|f <;>
        rcases Nat.mod_two_eq_zero_or_one (i ^^^ j) with g|g <;>
        simp [e,f,g] at hh <;> omega
    rw [←ht,hh,ht,Nat.cast_add]
  rw [eval_rec w (i ^^^ j),eval_rec w i,eval_rec w j,hf,he,eval_xor w (i/2) (j/2)]
  ring
termination_by i+j
decreasing_by omega

def times : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | k+1,i,j => (if i%2=1 then j else 0) ^^^ (2*times k (i/2) j)

lemma times_spec (w : K) {k i : ℕ} (j : ℕ) (hi : i<2^k) :
    eval w (times k i j)=eval w i*eval w j := by
  induction k generalizing i with
  | zero =>
    have he : i=0 := by simpa using hi
    simp [times,he,eval_zero]
  | succ k ih =>
    rw [pow_succ] at hi
    rw [times,eval_xor,eval_dbl,ih (by omega),eval_rec w i]
    have he : ((i%2:ℕ):K)=(i:K) := by
      have hh := congrArg (fun a : ℕ => (a:K)) (Nat.mod_add_div i 2)
      push_cast at hh
      grind only
    rw [←he]
    rcases Nat.mod_two_eq_zero_or_one i with e|e <;> simp [e,eval_zero] <;> ring

end Bits
end FH
end

noncomputable section
namespace FH.Bits
variable {w a b : K} {i j k n g q : ℕ}

lemma step (w : K) (d e : ℕ) (hd : d/2=e) (c : K) (hc : ((d%2:ℕ):K)=c) :
    eval w d=c+w*eval w e := by
  by_cases hh : d=0
  · subst d
    simp only [Nat.zero_div] at hd
    subst e
    simp only [Nat.zero_mod,Nat.cast_zero] at hc
    simp [←hc,eval_zero]
  conv => lhs;rw [eval,dif_neg hh,hc,hd]

lemma bit_mod (h : ex13 w=0) : eval w 15359=0 := by
  unfold ex13 at h
  rw [step w 15359 7679 rfl 1 (by norm_num),step w 7679 3839 rfl 1 (by norm_num),
    step w 3839 1919 rfl 1 (by norm_num),step w 1919 959 rfl 1 (by norm_num),
    step w 959 479 rfl 1 (by norm_num),step w 479 239 rfl 1 (by norm_num),
    step w 239 119 rfl 1 (by norm_num),step w 119 59 rfl 1 (by norm_num),
    step w 59 29 rfl 1 (by norm_num),step w 29 14 rfl 1 (by norm_num),
    step w 14 7 rfl 0 (by norm_num),step w 7 3 rfl 1 (by norm_num),
    step w 3 1 rfl 1 (by norm_num),eval_one]
  grind only

lemma red (hw : eval w 15359=0) (h : i ^^^ times 14 15359 q = k) :
    eval w i=eval w k := by
  rw [←h,eval_xor,times_spec w _ (by decide : 15359<2^14),hw,zero_mul,add_zero]

lemma step0 (hw : eval w 15359=0) (ha : twin a b n=eval w i)
    (hi : i<2^13) (q : ℕ) (h : times 13 i i ^^^ times 14 15359 q = k) :
    twin a b (2*n)=eval w k := by
  apply twin_even ha
  rw [←red hw h,times_spec w _ hi,pow_two]

lemma step1 (hw : eval w 15359=0) (hs : a+b=1) (hg : a*b=eval w g)
    (ha : twin a b n=eval w i) (hb : twin a b (n+1)=eval w j)
    (hi : i<2^13) (hj : j<2^13) (hh : g<2^13) (q : ℕ)
    (h : (times 13 j j ^^^ times 13 g (times 13 i i)) ^^^ times 14 15359 q = k) :
    twin a b (2*n+1)=eval w k := by
  apply twin_odd hs hg ha hb
  rw [←red hw h,eval_xor,times_spec w _ hj,times_spec w _ hh,times_spec w _ hi,pow_two,pow_two]

lemma inv_cert (hw : eval w 15359=0) (hi : i<2^13) (q j : ℕ)
    (h : times 13 i j ^^^ times 14 15359 q = 1) : eval w i≠0 := by
  have he := red hw h
  rw [times_spec w _ hi,eval_one] at he
  intro hx
  rw [hx,zero_mul] at he
  exact zero_ne_one he

end FH.Bits
end

noncomputable section
namespace FH.Bits
variable {w a b : K} {i j k n g m t : ℕ}

lemma even_step (hw : eval w 15359=0) (ha : twin a b n=eval w i)
    (hi : i<2^13) (q : ℕ) (h : times 13 i i ^^^ times 14 15359 q = k)
    (ht : 2*n=t) : twin a b t=eval w k := by
  subst t
  exact step0 hw ha hi q h

lemma odd_step (hw : eval w 15359=0) (hs : a+b=1) (hg : a*b=eval w g)
    (ha : twin a b n=eval w i) (hb : twin a b m=eval w j)
    (hi : i<2^13) (hj : j<2^13) (hh : g<2^13) (q : ℕ)
    (h : (times 13 j j ^^^ times 13 g (times 13 i i)) ^^^ times 14 15359 q = k)
    (hm : n+1=m) (ht : 2*n+1=t) : twin a b t=eval w k := by
  subst t m
  exact step1 hw hs hg ha hb hi hj hh q h

end FH.Bits
end

noncomputable section
namespace FH
variable {a b p w : K}

namespace Bits
set_option maxHeartbeats 1000000 in
lemma chain0 (hw : eval w 15359=0) (hs : a+b=1) (hg : a*b=eval w 2) :
    twin a b 2731=0 := by
  have h1 : twin a b 1=eval w 1 := (twin_one hs).trans (eval_one w).symm
  have h2 : twin a b 2=eval w 1 := (twin_two hs).trans (eval_one w).symm
  have h3 := odd_step (t:=3) (k:=3)
    hw hs hg h1 h2 (by decide) (by decide) (by decide) 0 (by decide +kernel) rfl rfl
  have h5 := odd_step (t:=5) (k:=7)
    hw hs hg h2 h3 (by decide) (by decide) (by decide) 0 (by decide +kernel) rfl rfl
  have h10 := even_step (t:=10) (k:=21)
    hw h5 (by decide) 0 (by decide +kernel) rfl
  have h6 := even_step (t:=6) (k:=5)
    hw h3 (by decide) 0 (by decide +kernel) rfl
  have h11 := odd_step (t:=11) (k:=59)
    hw hs hg h5 h6 (by decide) (by decide) (by decide) 0 (by decide +kernel) rfl rfl
  have h21 := odd_step (t:=21) (k:=1895)
    hw hs hg h10 h11 (by decide) (by decide) (by decide) 0 (by decide +kernel) rfl rfl
  have h42 := even_step (t:=42) (k:=6064)
    hw h21 (by decide) 239 (by decide +kernel) rfl
  have h22 := even_step (t:=22) (k:=1349)
    hw h11 (by decide) 0 (by decide +kernel) rfl
  have h43 := odd_step (t:=43) (k:=4920)
    hw hs hg h21 h22 (by decide) (by decide) (by decide) 261 (by decide +kernel) rfl rfl
  have h85 := odd_step (t:=85) (k:=6503)
    hw hs hg h42 h43 (by decide) (by decide) (by decide) 5737 (by decide +kernel) rfl rfl
  have h170 := even_step (t:=170) (k:=524)
    hw h85 (by decide) 3627 (by decide +kernel) rfl
  have h86 := even_step (t:=86) (k:=384)
    hw h43 (by decide) 3392 (by decide +kernel) rfl
  have h171 := odd_step (t:=171) (k:=994)
    hw hs hg h85 h86 (by decide) (by decide) (by decide) 7256 (by decide +kernel) rfl rfl
  have h341 := odd_step (t:=341) (k:=5268)
    hw hs hg h170 h171 (by decide) (by decide) (by decide) 80 (by decide +kernel) rfl rfl
  have h682 := even_step (t:=682) (k:=2676)
    hw h341 (by decide) 3500 (by decide +kernel) rfl
  have h342 := even_step (t:=342) (k:=2029)
    hw h171 (by decide) 59 (by decide +kernel) rfl
  have h683 := odd_step (t:=683) (k:=3869)
    hw hs hg h341 h342 (by decide) (by decide) (by decide) 7092 (by decide +kernel) rfl rfl
  have h1365 := odd_step (t:=1365) (k:=2988)
    hw hs hg h682 h683 (by decide) (by decide) (by decide) 1383 (by decide +kernel) rfl rfl
  have h1366 := even_step (t:=1366) (k:=1086)
    hw h683 (by decide) 945 (by decide +kernel) rfl
  have h2731 := odd_step (t:=2731) (k:=0)
    hw hs hg h1365 h1366 (by decide) (by decide) (by decide) 1564 (by decide +kernel) rfl rfl
  exact h2731.trans (eval_zero w)
end Bits

end FH
end

noncomputable section
namespace FH
variable {a b p w : K}

namespace Bits
set_option maxHeartbeats 1000000 in
lemma chain1 (hw : eval w 15359=0) (hs : a+b=1) (hg : a*b=eval w 3253) :
    twin a b 2731≠0 := by
  have h1 : twin a b 1=eval w 1 := (twin_one hs).trans (eval_one w).symm
  have h2 : twin a b 2=eval w 1 := (twin_two hs).trans (eval_one w).symm
  have h3 := odd_step (t:=3) (k:=3252)
    hw hs hg h1 h2 (by decide) (by decide) (by decide) 0 (by decide +kernel) rfl rfl
  have h5 := odd_step (t:=5) (k:=7971)
    hw hs hg h2 h3 (by decide) (by decide) (by decide) 906 (by decide +kernel) rfl rfl
  have h10 := even_step (t:=10) (k:=6722)
    hw h5 (by decide) 3785 (by decide +kernel) rfl
  have h6 := even_step (t:=6) (k:=5014)
    hw h3 (by decide) 906 (by decide +kernel) rfl
  have h11 := odd_step (t:=11) (k:=2733)
    hw hs hg h5 h6 (by decide) (by decide) (by decide) 4915816 (by decide +kernel) rfl rfl
  have h21 := odd_step (t:=21) (k:=717)
    hw hs hg h10 h11 (by decide) (by decide) (by decide) 5164248 (by decide +kernel) rfl rfl
  have h42 := even_step (t:=42) (k:=2115)
    hw h21 (by decide) 54 (by decide +kernel) rfl
  have h22 := even_step (t:=22) (k:=6793)
    hw h11 (by decide) 872 (by decide +kernel) rfl
  have h43 := odd_step (t:=43) (k:=2918)
    hw hs hg h21 h22 (by decide) (by decide) (by decide) 96902 (by decide +kernel) rfl rfl
  have h85 := odd_step (t:=85) (k:=5509)
    hw hs hg h42 h43 (by decide) (by decide) (by decide) 1470480 (by decide +kernel) rfl rfl
  have h170 := even_step (t:=170) (k:=142)
    hw h85 (by decide) 3489 (by decide +kernel) rfl
  have h86 := even_step (t:=86) (k:=3382)
    hw h43 (by decide) 870 (by decide +kernel) rfl
  have h171 := odd_step (t:=171) (k:=795)
    hw hs hg h85 h86 (by decide) (by decide) (by decide) 6031934 (by decide +kernel) rfl rfl
  have h341 := odd_step (t:=341) (k:=6069)
    hw hs hg h170 h171 (by decide) (by decide) (by decide) 5724 (by decide +kernel) rfl rfl
  have h682 := even_step (t:=682) (k:=4509)
    hw h341 (by decide) 3476 (by decide +kernel) rfl
  have h342 := even_step (t:=342) (k:=7853)
    hw h171 (by decide) 56 (by decide +kernel) rfl
  have h683 := odd_step (t:=683) (k:=2479)
    hw hs hg h341 h342 (by decide) (by decide) (by decide) 6119725 (by decide +kernel) rfl rfl
  have h1365 := odd_step (t:=1365) (k:=5381)
    hw hs hg h682 h683 (by decide) (by decide) (by decide) 5871391 (by decide +kernel) rfl rfl
  have h1366 := even_step (t:=1366) (k:=1381)
    hw h683 (by decide) 848 (by decide +kernel) rfl
  have h2731 := odd_step (t:=2731) (k:=262)
    hw hs hg h1365 h1366 (by decide) (by decide) (by decide) 6037270 (by decide +kernel) rfl rfl
  rw [h2731]
  exact inv_cert hw (by decide) 245 5991 (by decide +kernel)
end Bits

end FH
end

noncomputable section
namespace FH
variable {a b p w : K}

namespace Bits
set_option maxHeartbeats 1000000 in
lemma chain2 (hw : eval w 15359=0) (hs : a+b=1) (hg : a*b=eval w 3502) :
    twin a b 2731≠0 := by
  have h1 : twin a b 1=eval w 1 := (twin_one hs).trans (eval_one w).symm
  have h2 : twin a b 2=eval w 1 := (twin_two hs).trans (eval_one w).symm
  have h3 := odd_step (t:=3) (k:=3503)
    hw hs hg h1 h2 (by decide) (by decide) (by decide) 0 (by decide +kernel) rfl rfl
  have h5 := odd_step (t:=5) (k:=5254)
    hw hs hg h2 h3 (by decide) (by decide) (by decide) 903 (by decide +kernel) rfl rfl
  have h10 := even_step (t:=10) (k:=2928)
    hw h5 (by decide) 3500 (by decide +kernel) rfl
  have h6 := even_step (t:=6) (k:=6440)
    hw h3 (by decide) 903 (by decide +kernel) rfl
  have h11 := odd_step (t:=11) (k:=3387)
    hw hs hg h5 h6 (by decide) (by decide) (by decide) 5329765 (by decide +kernel) rfl rfl
  have h21 := odd_step (t:=21) (k:=7155)
    hw hs hg h10 h11 (by decide) (by decide) (by decide) 1311194 (by decide +kernel) rfl rfl
  have h42 := even_step (t:=42) (k:=6926)
    hw h21 (by decide) 3613 (by decide +kernel) rfl
  have h22 := even_step (t:=22) (k:=5177)
    hw h11 (by decide) 900 (by decide +kernel) rfl
  have h43 := odd_step (t:=43) (k:=7749)
    hw hs hg h21 h22 (by decide) (by decide) (by decide) 4198966 (by decide +kernel) rfl rfl
  have h85 := odd_step (t:=85) (k:=1072)
    hw hs hg h42 h43 (by decide) (by decide) (by decide) 4194315 (by decide +kernel) rfl rfl
  have h170 := even_step (t:=170) (k:=6477)
    hw h85 (by decide) 215 (by decide +kernel) rfl
  have h86 := even_step (t:=86) (k:=1453)
    hw h43 (by decide) 3780 (by decide +kernel) rfl
  have h171 := odd_step (t:=171) (k:=5790)
    hw hs hg h85 h86 (by decide) (by decide) (by decide) 344401 (by decide +kernel) rfl rfl
  have h341 := odd_step (t:=341) (k:=118)
    hw hs hg h170 h171 (by decide) (by decide) (by decide) 4281908 (by decide +kernel) rfl rfl
  have h682 := even_step (t:=682) (k:=5396)
    hw h341 (by decide) 0 (by decide +kernel) rfl
  have h342 := even_step (t:=342) (k:=7715)
    hw h171 (by decide) 3481 (by decide +kernel) rfl
  have h683 := odd_step (t:=683) (k:=2081)
    hw hs hg h341 h342 (by decide) (by decide) (by decide) 2692 (by decide +kernel) rfl rfl
  have h1365 := odd_step (t:=1365) (k:=1572)
    hw hs hg h682 h683 (by decide) (by decide) (by decide) 5316431 (by decide +kernel) rfl rfl
  have h1366 := even_step (t:=1366) (k:=715)
    hw h683 (by decide) 862 (by decide +kernel) rfl
  have h2731 := odd_step (t:=2731) (k:=3553)
    hw hs hg h1365 h1366 (by decide) (by decide) (by decide) 266700 (by decide +kernel) rfl rfl
  rw [h2731]
  exact inv_cert hw (by decide) 1763 7584 (by decide +kernel)
end Bits

end FH
end

noncomputable section
namespace FH
variable {a b p w : K}

namespace Bits
lemma bit_root0 (hw : ex13 w=0) : (w+w^3+w^4+w^5+w^9+w^11+w^12)^2=eval w 3253 := by
  rw [step w 3253 1626 rfl 1 (by norm_num),
    step w 1626 813 rfl 0 (by norm_num),
    step w 813 406 rfl 1 (by norm_num),
    step w 406 203 rfl 0 (by norm_num),
    step w 203 101 rfl 1 (by norm_num),
    step w 101 50 rfl 1 (by norm_num),
    step w 50 25 rfl 0 (by norm_num),
    step w 25 12 rfl 1 (by norm_num),
    step w 12 6 rfl 0 (by norm_num),
    step w 6 3 rfl 0 (by norm_num),
    step w 3 1 rfl 1 (by norm_num),eval_one]
  unfold ex13 at hw
  grind only

lemma bit_root1 (hw : ex13 w=0) : (w^7+w^10+w^11+w^12)^2=eval w 3502 := by
  rw [step w 3502 1751 rfl 0 (by norm_num),
    step w 1751 875 rfl 1 (by norm_num),
    step w 875 437 rfl 1 (by norm_num),
    step w 437 218 rfl 1 (by norm_num),
    step w 218 109 rfl 0 (by norm_num),
    step w 109 54 rfl 1 (by norm_num),
    step w 54 27 rfl 0 (by norm_num),
    step w 27 13 rfl 1 (by norm_num),
    step w 13 6 rfl 1 (by norm_num),
    step w 6 3 rfl 0 (by norm_num),
    step w 3 1 rfl 1 (by norm_num),eval_one]
  unfold ex13 at hw
  grind only

lemma ex13_ex {j : ℕ} (hs : a+b=1) (ht : a^j+b^j=1) (hp : p^2=a^j*b^j)
    (hw : ex13 (a*b)=0) (he : ell (a*b)*p^2+(a*b)^2*(a*b+1)*p+(a*b)^3=0) : False := by
  have hm := bit_mod hw
  have h2 : a*b=eval (a*b) 2 := by
    simpa [eval_one] using (eval_dbl (a*b) 1).symm
  have hh := twin_test (chain0 hm hs h2) j
  rcases ex13_split hw he with h|h
  · refine chain1 hm ht ?_ hh
    rw [←hp,h,bit_root0 hw]
  · refine chain2 hm ht ?_ hh
    rw [←hp,h,bit_root1 hw]

end Bits

end FH
end

noncomputable section
namespace FH
variable {x z : L} {a b : K} {j l : ℕ}

lemma IR.prod (B : IR j a b x z) (C : IR l a b x z) (hl : j<l) (hl' : l<64*j) :
    a*b=1 := by
  by_contra hn
  have hp : pp j a b^2=a^j*b^j := sr_sq _
  rcases B.factors C hl hl' hn with he|he|he
  · exact psi0_ex he (psi0_van B.sum B.toBR.weight hp he) B.peq
  · exact psi1_ex he (psi1_van B.sum B.toBR.weight hp he) B.peq
  · exact Bits.ex13_ex B.sum B.toBR.weight hp he B.peq

lemma IR.which (B : IR j a b x z) (C : IR l a b x z) (hl : j<l) (hl' : l<64*j) :
    secondH j a b=0 ∨ secondH l a b=0 := by
  have hf {u : K} (hh : quad (a*b) u=0) : u=0 ∨ u=1 := by
    rw [B.prod C hl hl',quad,ell] at hh
    rcases mul_eq_zero.mp (show u*(u+1)=0 by grind only) with h|h
    · exact .inl h
    · exact .inr (by grind only)
  rcases hf B.eq12 with h|h
  · exact .inl h
  rcases hf C.eq12 with h'|h'
  · exact .inr h'
  exact (B.distinct C hl hl' (h.trans h'.symm)).elim

end FH
end

/-! ## Uniqueness at a fixed residue -/

noncomputable section
namespace FH
open Finset Polynomial
variable {x y z : L} {a b : K} {n m i : ℕ}

def powerSlope (x y : L) : ℕ → L
  | 0 => 0
  | i+1 => x^i + y*powerSlope x y i

lemma powerSlope_spec (x y : L) (i : ℕ) : x^i-y^i=(x-y)*powerSlope x y i := by
  induction i with
  | zero => simp [powerSlope]
  | succ i ih =>
    rw [powerSlope,pow_succ,pow_succ]
    linear_combination y*ih

lemma powerSlope_v (hx : V x 0) (hy : V y 0) (i : ℕ) : V (powerSlope x y i) 0 := by
  induction i with
  | zero => exact V.zero _
  | succ i ih => exact (hx.p0 i).add (hy.mul0 ih)

lemma powerSlope_r (hx : V x 0) (hy : V y 0) (ha : R x=a) (hb : R y=a) (i : ℕ) :
    R (powerSlope x y i)=(i:K)*a^(i-1) := by
  induction i with
  | zero => simp [powerSlope]
  | succ i ih =>
    rw [powerSlope,r_add (hx.p0 i) (hy.mul0 (powerSlope_v hx hy i)),r_mul hy (powerSlope_v hx hy i),
      r_pow hx,ha,hb,ih]
    cases i with
    | zero => simp
    | succ i => simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ];ring

lemma tc_half (hn : n≠0) (he : Even n) (hi : 1 ≤ i) : V (Tc n i/2) 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  rw [tc_fc hn]
  exact (((evenV he).mul (vfc (evenV he) k)).div e2).mono (by simp)

lemma tc_vanish (hn : n≠0) (he : Even n) (hi : 3 ≤ i) : R (Tc n i/2)=0 := by
  apply (r_zero (tc_half hn he (by omega))).mpr
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  rw [tc_fc hn]
  have hh : (0:ℝ)<↑(k/2:ℕ) := by exact_mod_cast (show 0 < k/2 by omega)
  exact (((evenV he).mul (vfc (evenV he) k)).div e2).gt (by linarith)

end FH
end

noncomputable section
namespace FH
open Finset Polynomial
variable {x y : L} {a : K} {n m : ℕ}

def lower (n : ℕ) (x y : L) :=
  ∑ i ∈ Ico 1 (n+1), (Tc n i/2)*powerSlope x y (n-i)

lemma lower_spec (n : ℕ) (x y : L) :
    T n x-T n y=x^n-y^n+2*(x-y)*lower n x y := by
  rw [T,T,←sum_sub_distrib,←sum_range_add_sum_Ico _ (show 1≤n+1 by omega),lower,mul_sum]
  congr 1
  · simp
  refine sum_congr rfl fun i hi => ?_
  rw [←mul_sub,powerSlope_spec]
  ring

lemma lower_v (hn : n≠0) (he : Even n) (hx : V x 0) (hy : V y 0) : V (lower n x y) 0 :=
  V.sum _ fun _ hi => (tc_half hn he (mem_Ico.mp hi).1).mul0 (powerSlope_v hx hy _)

lemma lower_r (hn : n=2*(2*m+1)) (he : Even n)
    (hx : V x 0) (hy : V y 0) (ha : R x=a) (hb : R y=a) :
    R (lower n x y)=a^(n-2) := by
  have hn0 : n≠0 := by omega
  unfold lower
  rw [r_sum (fun _ hi => (tc_half hn0 he (mem_Ico.mp hi).1).mul0 (powerSlope_v hx hy _)),
    sum_eq_single_of_mem 1 (mem_Ico.mpr ⟨le_rfl,by omega⟩)]
  · rw [r_mul (tc_half hn0 he le_rfl) (powerSlope_v hx hy _),powerSlope_r hx hy ha hb,tc_one]
    have hr : R (-(n:L)/2)=1 := by
      rw [show -(n:L)/2=0-↑(2*m+1:ℕ) by rw [hn];push_cast;ring,
        r_sub (V.zero _) (vnat _),r0,rn]
      push_cast
      grind only
    rw [hr,show n-1=2*m*2+1 by omega,show 2*m*2+1-1=n-2 by omega]
    push_cast
    grind only
  · intro i hi hi'
    rw [r_mul (tc_half hn0 he (mem_Ico.mp hi).1) (powerSlope_v hx hy _)]
    have hh := (mem_Ico.mp hi).1
    by_cases h : i=2
    · rw [powerSlope_r hx hy ha hb,h,show n-2=2*(2*m) by omega]
      push_cast
      grind only
    · rw [tc_vanish hn0 he (by omega : 3 ≤ i),zero_mul]

end FH
end

noncomputable section
namespace FH
open Finset Polynomial
variable {x y : L} {a : K} {n m : ℕ}

def midPt (x y : L) := (x+y)/2
def steep (n m : ℕ) (x y : L) :=
  midPt x y*powerSlope (x^2) (y^2) (2*m+1)+lower n x y

lemma steep_spec (hn : n=2*(2*m+1)) (x y : L) :
    T n x-T n y=2*(x-y)*steep n m x y := by
  rw [lower_spec,steep,midPt,hn,pow_mul x,pow_mul y,powerSlope_spec]
  ring

lemma midPt_v (hx : V x 0) (h : V (x-y) 1) : V (midPt x y) 0 := by
  have hh : V (x+y) 1 := by
    convert! (e2.v.mul0 hx).sub h using 1
    ring
  exact (hh.div e2).mono (by norm_num)

lemma steep_v (hn : n≠0) (he : Even n) (m : ℕ)
    (hx : V x 0) (hy : V y 0) (h : V (x-y) 1) : V (steep n m x y) 0 :=
  ((midPt_v hx h).mul0 (powerSlope_v (hx.p0 _) (hy.p0 _) _)).add (lower_v hn he hx hy)

lemma steep_r (hn : n=2*(2*m+1)) (he : Even n)
    (hx : V x 0) (hy : V y 0) (ha : R x=a) (hb : R y=a) (h : V (x-y) 1) :
    R (steep n m x y)=(R (midPt x y)+1)*a^(n-2) := by
  have hu := midPt_v hx h
  have hv := powerSlope_v (hx.p0 2) (hy.p0 2) (2*m+1)
  rw [steep,r_add (hu.mul0 hv) (lower_v (by omega) he hx hy),lower_r hn he hx hy ha hb,
    r_mul hu hv,powerSlope_r (hx.p0 2) (hy.p0 2) (show R (x^2)=a^2 by rw [r_pow hx,ha])
      (by rw [r_pow hy,hb]),←pow_mul,show 2*(2*m+1-1)=n-2 by omega]
  push_cast
  grind only

lemma second_eq {b : K} (hn : 2≤n) (ha : a≠0) (hb : b≠0) (h : secondH n a b=0) :
    a^(n-2)=b^(n-2) := by
  unfold secondH at h
  have h1 : a^n/a^2=a^(n-2) := by
    rw [div_eq_iff (pow_ne_zero _ ha),←pow_add,Nat.sub_add_cancel hn]
  have h2 : b^n/b^2=b^(n-2) := by
    rw [div_eq_iff (pow_ne_zero _ hb),←pow_add,Nat.sub_add_cancel hn]
  rw [h1,h2] at h
  grind only

end FH
end

noncomputable section
namespace FH
open Polynomial
variable {x y z t : L} {a b : K} {n m j l : ℕ}

lemma IR.simple (B : IR n a b x z) (C : IR n a b y t)
    (h0 : secondH n a b=0) : x=y := by
  by_contra hne
  obtain ⟨m,hm⟩ := B.odd
  have hn := B.size
  have he := B.H.even
  have hx := B.left.unit.v
  have hy := C.left.unit.v
  have hx' := B.right.unit.v
  have hy' := C.right.unit.v
  have hd := (B.left.near B.near le_rfl).trans (C.left.near C.near le_rfl).rev
  have hd' : V (x+1-(y+1)) 1 := by simpa
  have hf : steep n m x y+steep n m (x+1) (y+1)=0 := by
    apply (mul_eq_zero.mp (show 2*(x-y)*(steep n m x y+steep n m (x+1) (y+1))=0 by
      have h1 := (f_root n x).mp B.root
      have h2 := (f_root n y).mp C.root
      have h3 := steep_spec hm x y
      have h4 := steep_spec hm (x+1) (y+1)
      linear_combination h1-h2-h3-h4)).resolve_left
    exact mul_ne_zero e2.ne (sub_ne_zero.mpr hne)
  have hr := congrArg R hf
  rw [r_add (steep_v (by omega) he m hx hy hd)
    (steep_v (by omega) he m hx' hy' hd'),steep_r hm he hx hy B.left.red C.left.red hd,
    steep_r hm he hx' hy' B.right.red C.right.red hd',r0,
    show midPt (x+1) (y+1)=midPt x y+1 by unfold midPt;ring,
    r_add (midPt_v hx hd) v1,r1,second_eq (by omega) B.left.ne B.right.ne h0] at hr
  exact pow_ne_zero (n-2) B.right.ne (by grind only)

lemma regular_disk (hx : E x 0) (hx' : E (x-1) 0) :
    Disk x (x-τ (R x)) (R x) ∧ Disk (x+1) (x-τ (R x)) (R x+1) := by
  have hs : S (x-τ (R x)) 0 := (r_iff hx.v (tv _)).mp (rt _).symm
  have hb := hx'.rne
  rw [r_sub hx.v v1,r1] at hb
  refine ⟨⟨hx.rne,by simpa using (V.zero 1),hs⟩,⟨by grind only,?_,hs⟩⟩
  have ht := tadd (R x) 1
  rw [t1] at ht
  convert! ht using 1
  ring

lemma regular_pair (hj : 12≤j) (hl : j<l) (ej : Even j) (el : Even l) (hl' : l<64*j)
    (hx : E x 0) (hx' : E (x-1) 0) (h1 : aeval x (F j)=0) (h2 : aeval x (F l)=0) :
    IR j (R x) (R x+1) x (x-τ (R x)) ∧ IR l (R x) (R x+1) x (x-τ (R x)) := by
  obtain ⟨h,h'⟩ := regular_disk hx hx'
  have hs : R x+(R x+1)=1 := by grind only
  have B : BR j (halfQ j) (R x) (R x+1) x (x-τ (R x)) :=
    ⟨⟨rfl,ej,by omega⟩,hj,h,h',hs,h1⟩
  have C : BR l (halfQ l) (R x) (R x+1) x (x-τ (R x)) :=
    ⟨⟨rfl,el,by omega⟩,by omega,h,h',hs,h2⟩
  obtain ⟨_,b⟩ := B.branch
  obtain ⟨_,c⟩ := C.branch
  exact mk_ir b c hl hl'

end FH
end

noncomputable section
namespace FH
open Polynomial

lemma unit_claim : UnitClaim := by
  rintro j l hj hl ej el hl' _ ⟨x,rfl,hx,hx',h1,h2⟩
  obtain ⟨B,C⟩ := regular_pair hj hl ej el hl' hx hx' h1 h2
  refine ⟨B.H.vone.mpr rfl,?_⟩
  rintro _ ⟨y,rfl,hy,hy',h3,h4⟩
  have unique (t : L) (ht : E t 0) (ht' : E (t-1) 0)
      (ht1 : aeval t (F j)=0) (ht2 : aeval t (F l)=0) (hr : R t=R x) : x=t := by
    obtain ⟨D,E⟩ := regular_pair hj hl ej el hl' ht ht' ht1 ht2
    rw [hr] at D E
    rcases B.which C hl hl' with h|h
    · exact B.simple D h
    · exact C.simple E h
  obtain ⟨D,G⟩ := regular_pair hj hl ej el hl' hy hy' h3 h4
  have hA := B.prod C hl hl'
  have hB := D.prod G hl hl'
  have hh : (R y-R x)*(1-R y-R x)=0 := by grind only
  rcases mul_eq_zero.mp hh with he|he
  · rw [unique y hy hy' h3 h4 (sub_eq_zero.mp he)]
  · have he1 : E (1-y) 0 := by simpa using hy'.neg
    have he2 : E (1-y-1) 0 := by simpa using hy.neg
    have hr : R (1-y)=R x := by rw [r_sub v1 hy.v,r1];exact sub_eq_zero.mp he
    rw [unique (1-y) he1 he2 (reflect ej h3) (reflect el h4) hr]
    ring

end FH
end

/-- The odd–odd coprimality step for the pinned Faulhaber polynomials. -/
theorem OMA.solution : OMA.R_mo_490214_R1.H1 := by
  exact FH.finish FH.unit_claim
