import OMAStatements.S_mo_353541_c2

/- Adapted potential and error lemmas from the parent proof, open-math-agents
proofs/mo-353541.lean. The algorithm and end-to-end analysis follow below. -/
open Finset
open scoped InnerProductSpace BigOperators

namespace ZerothOrderProximal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def potential (F : E → ℝ) (μ : ℝ) (z x v : E) : ℝ :=
  F x - F z + (μ/2)*‖v-z‖^2

def certified (F : E → ℝ) (μ L : ℝ) (y p r e : E) : Prop :=
  ∀ u, F p ≤ F u + ⟪r,y-u⟫_ℝ - ‖r‖^2/(2*L) - (μ/2)*‖u-y‖^2 + ⟪e,u-p⟫_ℝ

def centered (h fp fm : ℝ) : ℝ := (fp-fm)/(2*h)

end

end ZerothOrderProximal

open scoped InnerProductSpace

namespace ZerothOrderProximal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem weighted_norm_square (θ : ℝ) (v y : E) :
    ‖(1-θ) • v+θ • y‖^2 =
      (1-θ)*‖v‖^2+θ*‖y‖^2-θ*(1-θ)*‖v-y‖^2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem potential_step (F : E → ℝ) (μ L θ : ℝ) (hμ : 0<μ) (hL : 0<L)
    (θ0 : 0≤θ) (θ1 : θ≤1) (scale : θ^2*L=μ) (x y v z p r e : E)
    (mix : x = (1+θ) • y-θ • v)
    (primal : p = y-L⁻¹ • r) (hcert : certified F μ L y p r e) :
    let w := (1-θ) • v+θ • y
    let v' := w-(θ/μ) • r
    potential F μ z p v' ≤ (1-θ)*potential F μ z x v - θ*⟪e,v'-z⟫_ℝ := by
  dsimp only
  let w := (1-θ) • v+θ • y
  let v' := w-(θ/μ) • r
  change potential F μ z p v' ≤ (1-θ)*potential F μ z x v - θ*⟪e,v'-z⟫_ℝ
  have coefficient : θ*(θ/μ) = L⁻¹ := by
    field_simp
    nlinarith [scale]
  have mix_z :
      (1-θ) • (y-x)+θ • (y-z) = θ • (w-z) := by
    rw [mix]
    dsimp [w]
    module
  have update_relation : (1-θ) • (x-p) + θ • (z-p) = -(θ • (v'-z)) := by
    calc
      _ = -((1-θ) • (y-x)+θ • (y-z))+(y-p) := by module
      _ = -(θ • (w-z))+L⁻¹ • r := by rw [mix_z, primal]; abel
      _ = _ := by
        dsimp [v']
        simp only [smul_sub, smul_smul, coefficient]
        abel
  have linear_term : (1-θ)*⟪r,y-x⟫_ℝ+θ*⟪r,y-z⟫_ℝ = θ*⟪r,w-z⟫_ℝ := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, mix_z,
      real_inner_smul_right]
  have error_term : (1-θ)*⟪e,x-p⟫_ℝ+θ*⟪e,z-p⟫_ℝ = -θ*⟪e,v'-z⟫_ℝ := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      update_relation, inner_neg_right, real_inner_smul_right]
    ring
  have f_bound :
      F p ≤ (1-θ)*F x+θ*F z + θ*⟪r,w-z⟫_ℝ - ‖r‖^2/(2*L) -
        (μ/2)*((1-θ)*‖x-y‖^2+θ*‖z-y‖^2) - θ*⟪e,v'-z⟫_ℝ := by
    have hs := add_le_add
      (mul_le_mul_of_nonneg_left (hcert x) (sub_nonneg.mpr θ1))
      (mul_le_mul_of_nonneg_left (hcert z) θ0)
    linarith only [hs,linear_term,error_term]
  have w_coord : w-z = (1-θ) • (v-z)+θ • (y-z) := by
    dsimp [w]
    module
  have w_bound : ‖w-z‖^2 =
      (1-θ)*‖v-z‖^2+θ*‖y-z‖^2-θ*(1-θ)*‖v-y‖^2 := by
    have vector : v-z-(y-z) = v-y := by abel
    rw [w_coord, weighted_norm_square, vector]
  have v_coord : v'-z = (w-z)-(θ/μ) • r := by
    dsimp [v']
    abel
  have v_norm : ‖v'-z‖^2 =
      ‖w-z‖^2-2*(θ/μ)*⟪r,w-z⟫_ℝ+(θ/μ)^2*‖r‖^2 := by
    rw [v_coord, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm]
    ring
  have a : (μ/2)*(2*(θ/μ)) = θ := by field_simp
  have b : (μ/2)*(θ/μ)^2 = 1/(2*L) := by
    field_simp
    nlinarith [scale]
  have scaled : (μ/2)*‖v'-z‖^2 =
      (μ/2)*‖w-z‖^2-θ*⟪r,w-z⟫_ℝ+‖r‖^2/(2*L) := by
    rw [v_norm, mul_add, mul_sub, ← mul_assoc, a, ← mul_assoc, b]
    ring
  have neg1 : 0 ≤ (μ/2)*((1-θ)*‖x-y‖^2) :=
    mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr θ1) (sq_nonneg _))
  have neg2 : 0 ≤ (μ/2)*(θ*(1-θ)*‖v-y‖^2) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg θ0 (sub_nonneg.mpr θ1)) (sq_nonneg _))
  rw [potential, potential, scaled, w_bound, norm_sub_rev y z]
  linarith only [f_bound,neg1,neg2]


end

end ZerothOrderProximal

open scoped InnerProductSpace

namespace ZerothOrderProximal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem proximal_model (f regularizer : E → ℝ) (μ L : ℝ) (hL : 0<L) (y p r e gradient subgrad : E)
    (primal : p = y-L⁻¹ • r)
    (balance : gradient+subgrad = r-e)
    (strong : ∀ u, f y + ⟪gradient,u-y⟫_ℝ + (μ/2)*‖u-y‖^2 ≤ f u)
    (smooth : f p ≤ f y + ⟪gradient,p-y⟫_ℝ + (L/2)*‖p-y‖^2)
    (support : ∀ u, regularizer p+⟪subgrad,u-p⟫_ℝ≤regularizer u) :
    certified (fun x => f x+regularizer x) μ L y p r e := by
  intro u
  have interval : (p-y)-(u-y) = p-u := by abel
  have oppose : p-u = -(u-p) := by abel
  have differ : p-u = (y-u) - L⁻¹ • r := by rw [primal]; abel
  have xdiff : p-y = -(L⁻¹ • r) := by rw [primal]; abel
  have linear1 : ⟪gradient,p-y⟫_ℝ-⟪gradient,u-y⟫_ℝ-⟪subgrad,u-p⟫_ℝ =
      ⟪gradient+subgrad,p-u⟫_ℝ := by
    rw [← inner_sub_right, interval, inner_add_left]
    nth_rw 3 [oppose]
    rw [inner_neg_right]
    ring
  have linear2 : ⟪gradient+subgrad,p-u⟫_ℝ =
      ⟪r,y-u⟫_ℝ-L⁻¹*‖r‖^2+⟪e,u-p⟫_ℝ := by
    rw [balance, inner_sub_left, oppose]
    rw [inner_neg_right, inner_neg_right]
    have h : ⟪r,p-u⟫_ℝ = ⟪r,y-u⟫_ℝ-L⁻¹*‖r‖^2 := by
      rw [differ, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [← h, oppose, inner_neg_right]
    ring
  have power : (L/2)*‖p-y‖^2-L⁻¹*‖r‖^2 = -(‖r‖^2/(2*L)) := by
    rw [xdiff,norm_neg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    field_simp
    ring
  change f p + regularizer p ≤ f u + regularizer u + ⟪r,y-u⟫_ℝ -
    ‖r‖^2/(2*L) - (μ/2)*‖u-y‖^2 + ⟪e,u-p⟫_ℝ
  linarith only [smooth,strong u,support u,linear1,linear2,power]


end

end ZerothOrderProximal

open Finset
open scoped BigOperators

namespace ZerothOrderProximal

noncomputable section

theorem finite_difference_error (L h δ f0 fp fm g ηp ηm : ℝ)
    (hpos : 0<h)
    (plusTaylor : |fp-f0-h*g| ≤ L/2*h^2)
    (minusTaylor : |fm-f0+h*g| ≤ L/2*h^2)
    (plusObs : |ηp|≤δ) (minusObs : |ηm|≤δ) :
    |centered h (fp+ηp) (fm+ηm)-g| ≤ L*h/2+δ/h := by
  have expression :
      centered h (fp+ηp) (fm+ηm)-g =
        ((fp-f0-h*g) - (fm-f0+h*g) + (ηp-ηm))/(2*h) := by
    unfold centered
    field_simp
    ring
  rw [expression,abs_div,abs_of_pos (by positivity : 0<2*h)]
  apply (div_le_iff₀ (by positivity : 0<2*h)).2
  have taylorBound : |(fp-f0-h*g) - (fm-f0+h*g)| ≤ L*h^2 := by
    have h := (abs_sub _ _).trans (add_le_add plusTaylor minusTaylor)
    linarith
  have obsBound : |ηp-ηm|≤2*δ :=
    (abs_sub _ _).trans (by linarith [plusObs,minusObs])
  have goalBound := (abs_add_le _ _).trans (add_le_add taylorBound obsBound)
  convert goalBound using 1
  field_simp

theorem coordinate_error {I : Type*} [Fintype I] (errors : I→ℝ) (b : ℝ)
    (h : ∀ i, |errors i|≤b) :
    (∑ i, (errors i)^2) ≤ (Fintype.card I : ℝ)*b^2 := by
  calc
    _ ≤ ∑ _i : I, b^2 := by
      apply sum_le_sum
      intro i _
      have sq := pow_le_pow_left₀ (abs_nonneg (errors i)) (h i) 2
      simpa only [sq_abs] using sq
    _ = _ := by simp [nsmul_eq_mul]

theorem root_response (u a c : ℝ) (a0 : 0≤a) (c0 : 0≤c)
    (h : u^2≤a^2+c*u) : u≤a+c := by
  by_contra! larger
  have ua : a<u := by linarith
  have ua' : a<u-c := by linarith
  have one := mul_lt_mul_of_pos_right ua' (a0.trans_lt ua)
  have two := mul_le_mul_of_nonneg_left ua.le a0
  nlinarith [one,two]

theorem geometric_bound (q C : ℝ) (q0 : 0≤q) (q1 : q<1) (C0 : 0≤C)
    (u : ℕ→ℝ) (h : ∀ k, u (k+1)≤q*u k+C) :
    ∀ k, u k ≤ q^k*u 0 + C/(1-q) := by
  have den : 0<1-q := sub_pos.mpr q1
  have balance : q*(C/(1-q))+C = C/(1-q) := by
    field_simp
    ring
  intro k
  induction k with
  | zero => simpa using div_nonneg C0 den.le
  | succ k ih =>
    calc
      _ ≤ q*u k+C := h k
      _ ≤ q*(q^k*u 0+C/(1-q))+C :=
        add_le_add (mul_le_mul_of_nonneg_left ih q0) le_rfl
      _ = q^k*q*u 0+(q*(C/(1-q))+C) := by ring
      _ = q^(k+1)*u 0+C/(1-q) := by rw [balance,pow_succ]

theorem sqrt_contraction_gap (θ : ℝ) (θ1 : θ≤1) :
    θ/2≤1-Real.sqrt (1-θ) := by
  have h0 : 0≤1-θ/2 := by linarith
  have hs : Real.sqrt (1-θ) ≤ 1-θ/2 := (Real.sqrt_le_iff).2 ⟨h0,by nlinarith [sq_nonneg θ]⟩
  linarith


end

end ZerothOrderProximal

open scoped InnerProductSpace

namespace ZerothOrderProximal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem root_potential_step (F : E → ℝ) (μ L θ : ℝ) (hμ : 0<μ) (hL : 0<L)
    (θ0 : 0≤θ) (θ1 : θ≤1) (scale : θ^2*L=μ) (x y v z p r e : E)
    (minimizer : ∀ u, F z≤F u)
    (mix : x=(1+θ) • y-θ • v) (primal : p=y-L⁻¹ • r)
    (hcert : certified F μ L y p r e) :
    let v' := (1-θ) • v+θ • y-(θ/μ) • r
    Real.sqrt (potential F μ z p v') ≤
      Real.sqrt (1-θ)*Real.sqrt (potential F μ z x v)+Real.sqrt (2/L)*‖e‖ := by
  dsimp only
  let v' := (1-θ) • v+θ • y-(θ/μ) • r
  let P0 := potential F μ z x v
  let P1 := potential F μ z p v'
  change Real.sqrt P1≤Real.sqrt (1-θ)*Real.sqrt P0+Real.sqrt (2/L)*‖e‖
  have nonnegative (u w : E) : 0≤potential F μ z u w := by
    unfold potential
    exact add_nonneg (sub_nonneg.mpr (minimizer u)) (mul_nonneg (by positivity) (sq_nonneg _))
  have p0 : 0≤P0 := nonnegative x v
  have p1 : 0≤P1 := nonnegative p v'
  have raw := potential_step F μ L θ hμ hL θ0 θ1 scale x y v z p r e mix primal hcert
  change P1≤(1-θ)*P0-θ*⟪e,v'-z⟫_ℝ at raw
  have cs : -⟪e,v'-z⟫_ℝ≤‖e‖*‖v'-z‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm e (v'-z))
  have energy : (μ/2)*‖v'-z‖^2≤P1 := by
    dsimp [P1,potential]
    linarith only [minimizer p]
  have relation : θ^2=μ/L := (eq_div_iff hL.ne').2 scale
  have lhs : 0≤θ*‖v'-z‖ := mul_nonneg θ0 (norm_nonneg _)
  have rhs : 0≤Real.sqrt (2/L)*Real.sqrt P1 := by positivity
  have sq : (θ*‖v'-z‖)^2≤(Real.sqrt (2/L)*Real.sqrt P1)^2 := by
    calc
      _ = (2/L)*((μ/2)*‖v'-z‖^2) := by rw [mul_pow,relation]; ring
      _ ≤ (2/L)*P1 := mul_le_mul_of_nonneg_left energy (by positivity)
      _ = _ := by rw [mul_pow,Real.sq_sqrt (by positivity : 0≤2/L),Real.sq_sqrt p1]
  have size : θ*‖v'-z‖≤Real.sqrt (2/L)*Real.sqrt P1 := by
    simpa only [abs_of_nonneg lhs,abs_of_nonneg rhs] using sq_le_sq.mp sq
  have err : -(θ*⟪e,v'-z⟫_ℝ) ≤ (Real.sqrt (2/L)*‖e‖)*Real.sqrt P1 := by
    calc
      _ ≤ θ*(‖e‖*‖v'-z‖) := by simpa only [mul_neg] using mul_le_mul_of_nonneg_left cs θ0
      _ = ‖e‖*(θ*‖v'-z‖) := by ring
      _ ≤ ‖e‖*(Real.sqrt (2/L)*Real.sqrt P1) := mul_le_mul_of_nonneg_left size (norm_nonneg _)
      _ = _ := by ring
  have h :
      (Real.sqrt P1)^2 ≤ (Real.sqrt (1-θ)*Real.sqrt P0)^2+
        (Real.sqrt (2/L)*‖e‖)*Real.sqrt P1 := by
    rw [Real.sq_sqrt p1,mul_pow,Real.sq_sqrt (sub_nonneg.mpr θ1),Real.sq_sqrt p0]
    linarith only [raw,err]
  exact root_response _ _ _ (by positivity) (by positivity) h

theorem trajectory_bound (F : E → ℝ) (μ L θ : ℝ) (hμ : 0<μ) (hL : 0<L)
    (θ0 : 0<θ) (θ1 : θ≤1) (scale : θ^2*L=μ) (z : E) (minimizer : ∀ u, F z≤F u)
    (x v y r error : ℕ→E) (B : ℝ) (B0 : 0≤B) (bounded : ∀ k, ‖error k‖≤B)
    (mix : ∀ k, x k=(1+θ) • y k-θ • v k)
    (primal : ∀ k, x (k+1)=y k-L⁻¹ • r k)
    (auxiliary : ∀ k, v (k+1)=(1-θ) • v k+θ • y k-(θ/μ) • r k)
    (certificate : ∀ k, certified F μ L (y k) (x (k+1)) (r k) (error k)) :
    ∀ k, Real.sqrt (potential F μ z (x k) (v k)) ≤
      (Real.sqrt (1-θ))^k*Real.sqrt (potential F μ z (x 0) (v 0))+
        Real.sqrt (2/L)*B/(1-Real.sqrt (1-θ)) := by
  apply geometric_bound (Real.sqrt (1-θ)) (Real.sqrt (2/L)*B)
    (Real.sqrt_nonneg _) ((Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).2 (by nlinarith)) (by positivity)
  intro k
  have one := root_potential_step F μ L θ hμ hL θ0.le θ1 scale (x k) (y k)
    (v k) z (x (k+1)) (r k) (error k) minimizer (mix k) (primal k) (certificate k)
  dsimp only at one
  rw [← auxiliary k] at one
  exact one.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bounded k) (Real.sqrt_nonneg _)))


end

end ZerothOrderProximal

open OMA.S_mo_353541_c2 ZerothOrderProximal
namespace Analysis353541

variable {n : ℕ}

lemma estimate_bound (f : Space n → ℝ) (y d : Space n) (μ L h : ℝ)
    (hm : 0 < μ) (hl : 0 < L) (hh : 0 < h)
    (models : ∀ u, f y + ⟪d,u-y⟫_ℝ + μ/2 * ‖u-y‖^2 ≤ f u ∧
      f u ≤ f y + ⟪d,u-y⟫_ℝ + L/2 * ‖u-y‖^2) :
    ‖estimate h (f ∘ sample y h) - d‖ ≤ Real.sqrt n * (L*h/2) := by
  have taylor (i : Fin n) (a : ℝ) :
      |f (y + EuclideanSpace.single i a) - f y - a*d i| ≤ L/2*a^2 := by
    obtain ⟨lo,hi⟩ := models (y + EuclideanSpace.single i a)
    have ns : ‖EuclideanSpace.single i a‖^2 = a^2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right]
      simp [sq]
    simp only [add_sub_cancel_left, EuclideanSpace.inner_single_right,
      conj_trivial, ns] at lo hi
    exact abs_le.mpr ⟨by nlinarith [mul_nonneg hl.le (sq_nonneg a), mul_nonneg hm.le (sq_nonneg a)], by linarith⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  have bound := coordinate_error (fun i => (estimate h (f ∘ sample y h) - d) i)
    (L*h/2) (by
      intro i
      have neg := taylor i (-h)
      rw [neg_mul, sub_neg_eq_add, neg_sq] at neg
      have a := finite_difference_error L h 0 (f y) _ _ (d i) 0 0 hh
        (taylor i h) neg (by simp) (by simp)
      simp only [add_zero, zero_div] at a
      exact a)
  simpa only [Fintype.card_fin] using bound

lemma decay (θ D ε : ℝ) (ht : 0 < θ) (ht1 : θ ≤ 1)
    (he : 0 < ε) (hd : ε ≤ D) :
    Real.sqrt (1-θ) ^ rounds θ D ε * Real.sqrt D ≤ Real.sqrt ε / 2 := by
  let k := rounds θ D ε
  have hp : 0 < D := he.trans_le hd
  have hq : Real.sqrt (1-θ) ≤ Real.exp (-(θ/2)) := by
    linarith [sqrt_contraction_gap θ ht1, Real.add_one_le_exp (-(θ/2))]
  have hk : 2 / θ * Real.log (2 * Real.sqrt D / Real.sqrt ε) ≤ (k : ℝ) :=
    Nat.le_ceil _
  have hlog : Real.log (2 * Real.sqrt D / Real.sqrt ε) ≤ (k : ℝ) * (θ/2) := by
    field_simp at hk
    linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity)] at hexp
  calc
    _ ≤ Real.exp (-(θ/2)) ^ k * Real.sqrt D :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hq k)
        (Real.sqrt_nonneg _)
    _ = (Real.exp ((k : ℝ) * (θ/2)))⁻¹ * Real.sqrt D := by
      rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg]
    _ ≤ _ := by
      rw [inv_mul_le_iff₀ (Real.exp_pos _)]
      rw [div_le_iff₀ (Real.sqrt_pos.mpr he)] at hexp
      linarith

end Analysis353541

open Analysis353541
set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_353541_c2.main := by
  intro n hn f g prox μ L D ε hm hml he hd models _conv support z start mini init
  let θ := Real.sqrt (μ/L)
  have hl := hm.trans_le hml
  have ht : 0 < θ := by unfold θ; positivity
  have ht1 : θ ≤ 1 := (Real.sqrt_le_iff).mpr
    ⟨by norm_num, by rw [one_pow]; exact (div_le_one hl).mpr hml⟩
  have scale : θ^2 * L = μ := by
    unfold θ
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hl.ne']
  let q := Real.sqrt (1-θ)
  have gap : 0 < 1-q := lt_of_lt_of_le (half_pos ht) (sqrt_contraction_gap θ ht1)
  let B := Real.sqrt ε / 2 * (1-q) / Real.sqrt (2/L)
  have hb : 0 < B := by unfold B; positivity
  let h := radius n L θ ε
  have hh : 0 < h := by
    change 0 < 2*B/(Real.sqrt n * L)
    positivity
  let s := run f prox μ L θ h start
  let x := fun k => (s k).1.1
  let v := fun k => (s k).1.2
  let y := fun k => extrapolate θ (x k) (v k)
  let a := fun k => estimate h (f ∘ sample (y k) h)
  let r := fun k => L • (y k - x (k+1))
  choose d model using models
  let err := fun k => a k - d (y k)
  have cost (k : ℕ) : (s k).2 = 2*n*k := by
    induction k with
    | zero => simp [s, run]
    | succ k ih =>
      change (s k).2 + Fintype.card (Fin n × Bool) = _
      rw [ih, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      ring
  refine ⟨hh, cost (rounds θ D ε), ?_⟩
  have bounded (k : ℕ) : ‖err k‖ ≤ B := by
    refine (estimate_bound f (y k) (d (y k)) μ L h hm hl hh (model (y k))).trans ?_
    change Real.sqrt n * (L*(2*B/(Real.sqrt n*L))/2) ≤ B
    have hn' : 0 < Real.sqrt n := by positivity
    exact le_of_eq (by field_simp)
  have mix (k : ℕ) : x k = (1+θ) • y k - θ • v k := by
    unfold y extrapolate
    rw [smul_inv_smul₀ (by positivity : (1:ℝ)+θ ≠ 0), add_sub_cancel_right]
  have primal (k : ℕ) : x (k+1) = y k - L⁻¹ • r k := by
    unfold r
    rw [inv_smul_smul₀ hl.ne', sub_sub_cancel]
  have aux (k : ℕ) : v (k+1) = (1-θ) • v k + θ • y k - (θ/μ) • r k := by
    rfl
  let F := fun u => f u + g u
  have cert (k : ℕ) : certified F μ L (y k) (x (k+1)) (r k) (err k) := by
    apply proximal_model f g μ L hl (y k) (x (k+1)) (r k) (err k)
      (d (y k)) (r k - a k) (primal k)
    · unfold err
      abel
    · exact fun u => (model (y k) u).1
    · exact (model (y k) (x (k+1))).2
    · exact support (y k) (a k)
  let K := rounds θ D ε
  have bound := trajectory_bound F μ L θ hm hl ht ht1 scale z mini x v y r err B
    hb.le bounded mix primal aux cert K
  have noise : Real.sqrt (2/L)*B/(1-q) = Real.sqrt ε/2 := by
    have hs : 0 < Real.sqrt (2/L) := by positivity
    unfold B
    field_simp
  have ini : potential F μ z (x 0) (v 0) ≤ D := init
  have final : Real.sqrt (potential F μ z (x K) (v K)) ≤ Real.sqrt ε := by
    refine bound.trans ?_
    change q^K * Real.sqrt (potential F μ z (x 0) (v 0)) +
      Real.sqrt (2/L)*B/(1-q) ≤ _
    rw [noise]
    have first := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ini)
      (pow_nonneg (Real.sqrt_nonneg (1-θ)) K)).trans (decay θ D ε ht ht1 he hd)
    change q^K * Real.sqrt (potential F μ z (x 0) (v 0)) ≤ Real.sqrt ε / 2 at first
    linarith only [first]
  have last := (Real.sqrt_le_iff.mp final).2
  rw [Real.sq_sqrt he.le] at last
  exact (le_add_of_nonneg_right (mul_nonneg (half_pos hm).le (sq_nonneg _))).trans last
