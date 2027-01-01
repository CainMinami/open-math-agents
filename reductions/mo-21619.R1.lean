import OMAStatements.S_mo_21619

-- Reduction mo-21619.R1 of Entire solutions of polynomial ODE's
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_21619_R1

open OMA.S_mo_21619 MvPolynomial

-- D differentiates polynomials along the prescribed system. In both questions
-- A k is the absolute value of the forced k-th Taylor coefficient of f.
-- All quantities in the two estimates are rational.

-- A bound for the location of a finite singularity. The algorithm L
-- only has to give a scale, with no obligation to detect divergence.
def H1 : Prop :=
  ∃ L : Input → ℕ, Computable L ∧ ∀ p : Input, Valid p →
    let D := mkDerivation ℚ (fun i : ℕ => if i = 0 then (1 : MvPolynomial ℕ ℚ)
      else if i < p.1 then X (i+1) else if i = p.1 then polynomial p else 0)
    let A := fun k : ℕ => |eval (fun _ => (0:ℚ)) (D^[k] (X 1)) / (k.factorial:ℚ)|
    ∀ r : ℕ, 0 < r → (∀ M : ℕ, ∃ k : ℕ, (M:ℚ) < A k * (r:ℚ)^k) →
      ∀ M : ℕ, ∃ k : ℕ, (M:ℚ) < A k * ((L p + 1:ℕ):ℚ)^k

-- A local estimate between two fixed scales. The algorithm b need
-- only bound the inner sequence if the outer sequence is bounded.
def H2 : Prop :=
  ∃ b : Input × ℕ → ℕ, Computable b ∧ ∀ (p : Input) (s : ℕ), Valid p → 0 < s →
    let D := mkDerivation ℚ (fun i : ℕ => if i = 0 then (1 : MvPolynomial ℕ ℚ)
      else if i < p.1 then X (i+1) else if i = p.1 then polynomial p else 0)
    let A := fun k : ℕ => |eval (fun _ => (0:ℚ)) (D^[k] (X 1)) / (k.factorial:ℚ)|
    (∃ M : ℕ, ∀ k : ℕ, A k * ((2*s:ℕ):ℚ)^k ≤ (M:ℚ)) →
      ∀ k : ℕ, A k * (s:ℚ)^k ≤ (b (p,s):ℚ)

-- Proof outline
-- * The growth criterion characterizes the actual entire solution. It uses
--   all orders and handles cancellation in the input list before taking norms.
-- * At R = L p + 1, it suffices to bound the scaled coefficients just at R.
--   For an entire solution the interior estimate at 4R supplies an explicit
--   bound on the sum of absolute coefficients of every jet coordinate at R.
-- * To test that bound B, inspect the prefix through degree N, where N is R
--   times a polynomial majorant at B+1. The derivative recurrence then keeps
--   the mass of every prefix below B+1. This one-unit margin is enough.
-- * A word representation of monomials and signed fractions implements
--   the finite test by primitive recursion.

-- Entire realization of prescribed derivatives via Cauchy estimates and a power series.
lemma growth_iff (a : ℕ → ℂ) :
    (∀ R : ℕ, 0 < R → ∃ M : ℕ, ∀ k : ℕ,
      ‖a k / (k.factorial : ℂ)‖ * (R : ℝ)^k ≤ (M : ℝ)) ↔
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ k, iteratedDeriv k f 0 = a k := by
  constructor
  · intro h
    let c := fun k : ℕ => a k / (k.factorial : ℂ)
    let F := FormalMultilinearSeries.ofScalars ℂ c
    have hr : F.radius = ⊤ := by
      apply ENNReal.eq_top_of_forall_nnreal_le
      intro r
      obtain ⟨R,hR⟩ := exists_nat_gt r
      have hp : 0 < R := by exact_mod_cast (lt_of_le_of_lt (show (0 : NNReal) ≤ r from bot_le) hR)
      obtain ⟨M,hM⟩ := h R hp
      apply F.le_radius_of_bound M
      intro k
      dsimp [F]
      rw [FormalMultilinearSeries.ofScalars_norm]
      have hle : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR.le
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.coe_nonneg hle k)
        (norm_nonneg (c k))).trans (hM k)
    have hs := F.hasFPowerSeriesOnBall (by rw [hr]; exact ENNReal.coe_lt_top)
    refine ⟨F.sum, ?_, ?_⟩
    · have hd := hs.differentiableOn
      rwa [hr, Metric.eball_top, differentiableOn_univ] at hd
    · intro k
      rw [iteratedDeriv_eq_iteratedFDeriv, ← hs.factorial_smul 1 k]
      simp only [F, FormalMultilinearSeries.ofScalars_apply_eq, c, smul_eq_mul,
        one_pow, mul_one, nsmul_eq_mul]
      have hn : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      field_simp
  · rintro ⟨f,hf,ha⟩ R hR
    have hr : 0 < (R : ℝ) := by exact_mod_cast hR
    obtain ⟨C,hC⟩ := (isCompact_sphere (0 : ℂ) (R : ℝ)).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    obtain ⟨M,hM⟩ := exists_nat_gt C
    refine ⟨M, fun k => le_trans ?_ hM.le⟩
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr
      hf.diffContOnCl hC
    rw [← ha, norm_div, Complex.norm_natCast, div_mul_eq_mul_div]
    have hn : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    rw [div_le_iff₀ hn, mul_comm C]
    exact (le_div_iff₀ (pow_pos hr k)).mp h

lemma determine {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ k, iteratedDeriv k f 0 = iteratedDeriv k g 0) : f = g := by
  funext z
  have hz : z ∈ Metric.ball (0 : ℂ) (dist z 0 + 1) := Metric.mem_ball.mpr (by linarith)
  rw [← Complex.taylorSeries_eq_on_ball hf.differentiableOn hz,
      ← Complex.taylorSeries_eq_on_ball hg.differentiableOn hz]
  simp_rw [h]

section
variable (D : Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ))
  (E : MvPolynomial ℕ ℚ →+* ℂ)

lemma shift {f : ℂ → ℂ} {q : MvPolynomial ℕ ℚ}
    (h : ∀ k, iteratedDeriv k f 0 = E (D^[k] q)) :
    ∀ k, iteratedDeriv k (deriv f) 0 = E (D^[k] (D q)) := by
  intro k
  simpa only [iteratedDeriv_succ', Function.iterate_succ_apply] using h (k+1)

lemma add_data (q r : MvPolynomial ℕ ℚ) (k : ℕ) :
    D^[k] (q+r) = D^[k] q + D^[k] r := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_add]

-- Induction on the order with both factors variable implements Leibniz
-- without an explicit binomial expansion.
lemma prod_data (k : ℕ) (f g : ℂ → ℂ) (q r : MvPolynomial ℕ ℚ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ i, iteratedDeriv i f 0 = E (D^[i] q))
    (j : ∀ i, iteratedDeriv i g 0 = E (D^[i] r)) :
    iteratedDeriv k (f * g) 0 = E (D^[k] (q*r)) := by
  induction k generalizing f g q r with
  | zero =>
    simp only [iteratedDeriv_zero, Function.iterate_zero_apply, Pi.mul_apply, map_mul]
    exact congrArg₂ (· * ·) (h 0) (j 0)
  | succ k ih =>
    have he : deriv (f*g) = f * deriv g + g * deriv f := by
      funext z
      rw [deriv_mul (hf z) (hg z)]
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
    rw [iteratedDeriv_succ', he,
      iteratedDeriv_add ((hf.mul hg.deriv).analyticAt 0).contDiffAt
        ((hg.mul hf.deriv).analyticAt 0).contDiffAt,
      ih f (deriv g) q (D r) hf hg.deriv h (shift D E j),
      ih g (deriv f) r (D q) hg hf.deriv j (shift D E h),
      Function.iterate_succ_apply, D.leibniz, smul_eq_mul, smul_eq_mul, add_data, map_add]

lemma eval_data (u : ℕ → ℂ → ℂ)
    (hu : ∀ i, Differentiable ℂ (u i))
    (hx : ∀ i k, iteratedDeriv k (u i) 0 = E (D^[k] (X i)))
    (he : ∀ r, E (C r) = algebraMap ℚ ℂ r) (q : MvPolynomial ℕ ℚ) :
    Differentiable ℂ (fun z => eval₂Hom (algebraMap ℚ ℂ) (fun i => u i z) q) ∧
    ∀ k, iteratedDeriv k (fun z => eval₂Hom (algebraMap ℚ ℂ) (fun i => u i z) q) 0 =
      E (D^[k] q) := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    simp only [eval₂Hom_C]
    refine ⟨differentiable_const _, ?_⟩
    intro k
    have hd : D (C r) = 0 := D.map_algebraMap r
    have h0 (i : ℕ) : D^[i] 0 = 0 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih, map_zero]
    cases k with
    | zero => simp [he]
    | succ i => simp [iteratedDeriv_const, Function.iterate_succ_apply, hd, h0]
  | add q r hq hr =>
    simp only [map_add]
    refine ⟨hq.1.add hr.1, fun k => ?_⟩
    exact (iteratedDeriv_add (n := k) (hq.1.analyticAt 0).contDiffAt
      (hr.1.analyticAt 0).contDiffAt).trans (by rw [hq.2, hr.2, add_data, map_add])
  | mul_X q i hq =>
    simp only [map_mul, eval₂Hom_X']
    exact ⟨hq.1.mul (hu i), fun k => prod_data D E k _ _ q (X i) hq.1 (hu i) hq.2 (hx i)⟩
end

section
variable (D : Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ))
  (u : ℕ → ℂ → ℂ)

lemma along (hu : ∀ i, Differentiable ℂ (u i))
    (hx : ∀ i z, deriv (u i) z = eval₂Hom (algebraMap ℚ ℂ) (fun j => u j z) (D (X i)))
    (q : MvPolynomial ℕ ℚ) :
    ∀ z, HasDerivAt (fun t => eval₂Hom (algebraMap ℚ ℂ) (fun i => u i t) q)
      (eval₂Hom (algebraMap ℚ ℂ) (fun i => u i z) (D q)) z := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    have hd : D (C r) = 0 := D.map_algebraMap r
    simp only [eval₂Hom_C, hd, map_zero]
    exact fun z => hasDerivAt_const z _
  | add q r hq hr =>
    simp only [map_add]
    exact fun z => (hq z).add (hr z)
  | mul_X q i hq =>
    intro z
    have h := (hq z).mul (hu i z).hasDerivAt
    rw [hx i z, mul_comm _ (u i z), add_comm] at h
    simpa only [D.leibniz, smul_eq_mul, map_add, map_mul, eval₂Hom_X'] using! h

lemma along_data (hu : ∀ i, Differentiable ℂ (u i))
    (hx : ∀ i z, deriv (u i) z = eval₂Hom (algebraMap ℚ ℂ) (fun j => u j z) (D (X i)))
    (q : MvPolynomial ℕ ℚ) (k : ℕ) :
    iteratedDeriv k (fun z => eval₂Hom (algebraMap ℚ ℂ) (fun i => u i z) q) =
    (fun z => eval₂Hom (algebraMap ℚ ℂ) (fun i => u i z) (D^[k] q)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun z => (along D u hu hx _ z).deriv

lemma shift_iter (E : MvPolynomial ℕ ℚ →+* ℂ) (f : ℂ → ℂ)
    (h : ∀ k, iteratedDeriv k f 0 = E (D^[k] (X 1))) (j k : ℕ) :
    iteratedDeriv k (iteratedDeriv j f) 0 = E (D^[k] (D^[j] (X 1))) := by
  induction j generalizing k with
  | zero => simpa using h k
  | succ j ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply' (f := ⇑D)]
    exact shift D E ih k

lemma before_top (n : ℕ)
    (hv : ∀ i, 0 < i → i < n → D (X i) = X (i+1)) :
    ∀ k, k < n → D^[k] (X 1) = X (k+1) := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), hv _ (by omega) hk]

lemma it_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) :
    Differentiable ℂ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

end

-- The formal data suffice by uniqueness of an entire function from its jet.
-- Conversely, along a solution differentiation acts by D.
lemma data_iff (n : ℕ) (hn : 0 < n) (P : MvPolynomial ℕ ℚ)
    (D : Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ))
    (hd : ∀ i, D (X i) = if i = 0 then 1 else if i < n then X (i+1)
      else if i = n then P else 0)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    (∀ k, iteratedDeriv k f 0 =
      eval₂Hom (algebraMap ℚ ℂ) (fun _ => 0) (D^[k] (X 1))) ↔
    (∀ z : ℂ, iteratedDeriv n f z = eval₂Hom (algebraMap ℚ ℂ)
      (fun i => if i = 0 then z else if i ≤ n then iteratedDeriv (i-1) f z else 0) P) ∧
    ∀ k, k < n → iteratedDeriv k f 0 = 0 := by
  let E := eval₂Hom (algebraMap ℚ ℂ) (fun _ : ℕ => 0)
  let u : ℕ → ℂ → ℂ := fun i z =>
    if i = 0 then z else if i ≤ n then iteratedDeriv (i-1) f z else 0
  have hu : ∀ i, Differentiable ℂ (u i) := by
    intro i
    by_cases h : i = 0
    · simp [u,h]
    by_cases l : i ≤ n
    · simpa [u,h,l] using it_diff hf (i-1)
    · simp [u,h,l,differentiable_const]
  have hb := before_top D n (fun i hi hl => by rw [hd, if_neg hi.ne', if_pos hl])
  have ht : D^[n] (X 1) = P := by
    have hh : n-1+1 = n := by omega
    calc
      _ = D (D^[n-1] (X 1)) := by rw [← Function.iterate_succ_apply' (f := ⇑D), Nat.succ_eq_add_one, hh]
      _ = P := by rw [hb _ (by omega), hh, hd]; simp [hn.ne']
  constructor
  · intro ha
    have hx : ∀ i k, iteratedDeriv k (u i) 0 = E (D^[k] (X i)) := by
      intro i k
      by_cases hz : i = 0
      · subst i
        cases k with
        | zero => simp [E,u]
        | succ k =>
          have h1 : D (1 : MvPolynomial ℕ ℚ) = 0 := D.map_one_eq_zero
          have h0 (l : ℕ) : D^[l] 0 = 0 := by
            induction l with
            | zero => rfl
            | succ l ih => rw [Function.iterate_succ_apply', ih, map_zero]
          rw [iteratedDeriv_succ', Function.iterate_succ_apply, hd, if_pos rfl]
          have hid : deriv (u 0) = fun _ => 1 := by simp [u, deriv_id'']
          rw [hid]
          cases k <;> simp [iteratedDeriv_const, Function.iterate_succ_apply, h1, h0]
      by_cases hil : i ≤ n
      · have h := shift_iter D E f ha (i-1) k
        rw [hb (i-1) (by omega), show i-1+1 = i by omega] at h
        simpa only [u, if_neg hz, if_pos hil] using h
      · have h0 (l : ℕ) : D^[l] 0 = 0 := by
          induction l with
          | zero => rfl
          | succ l ih => rw [Function.iterate_succ_apply', ih, map_zero]
        cases k with
        | zero => simp [E,u,hz,hil]
        | succ k =>
          rw [Function.iterate_succ_apply, hd, if_neg hz, if_neg (by omega), if_neg (by omega)]
          simp [u,hz,hil,h0]
    have hP := eval_data D E u hu hx (eval₂Hom_C _ _) P
    constructor
    · have h := shift_iter D E f ha n
      rw [ht] at h
      exact congrFun (determine (it_diff hf n) hP.1 (fun k => (h k).trans (hP.2 k).symm))
    · intro k hk
      rw [ha,hb k hk,eval₂Hom_X']
  · rintro ⟨he,hz⟩ k
    have hx : ∀ i z,
        deriv (u i) z = eval₂Hom (algebraMap ℚ ℂ) (fun j => u j z) (D (X i)) := by
      intro i z
      rw [hd]
      by_cases h : i = 0
      · simp [u,h]
      by_cases l : i < n
      · have h' : i+1 ≤ n := l
        simp only [u, if_neg h, if_pos l, if_pos l.le, eval₂Hom_X',
          if_neg (Nat.succ_ne_zero i), if_pos h', ← iteratedDeriv_succ,
          Nat.add_sub_cancel, Nat.sub_add_cancel (show 1 ≤ i by omega)]
      by_cases t : i = n
      · subst i
        simpa only [u, if_neg h, if_neg l, if_pos rfl, if_pos le_rfl, if_true, ← iteratedDeriv_succ,
          Nat.sub_add_cancel hn] using he z
      · simp [u,h,l,t,show ¬ i ≤ n by omega]
    have hzero : (fun i => u i 0) = fun _ => (0 : ℂ) := by
      funext i
      unfold u
      split
      · rfl
      split
      · exact hz _ (by omega)
      · rfl
    have h := congrFun (along_data D u hu hx (X 1) k) 0
    rw [hzero] at h
    have hfirst : u 1 = f := by funext z; simp [u, show 1 ≤ n from hn]
    simpa only [eval₂Hom_X', hfirst] using h

lemma eval_congr (p : Input) (hp : Valid p) (x y : ℕ → ℂ) (h : ∀ i, i ≤ p.1 → x i = y i) :
    eval₂Hom (algebraMap ℚ ℂ) x (polynomial p) =
      eval₂Hom (algebraMap ℚ ℂ) y (polynomial p) := by
  unfold polynomial
  simp only [map_list_sum, List.map_map, Function.comp_def, map_mul, eval₂Hom_C,
    map_list_prod, map_pow, eval₂Hom_X']
  congr 1
  apply List.map_congr_left
  intro t ht
  congr 2
  apply List.map_congr_left
  rw [List.forall_mem_zipIdx']
  intro i hi
  rw [(hp.2 t ht).2] at hi
  simp only [h i (by omega)]

lemma criterion (p : Input) (hp : Valid p)
    (D : Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ))
    (hd : ∀ i, D (X i) = if i = 0 then 1 else if i < p.1 then X (i+1)
      else if i = p.1 then polynomial p else 0) :
    HasEntireSolution p ↔
    (∀ R : ℕ, 0 < R → ∃ M : ℕ, ∀ k : ℕ,
      ‖eval₂Hom (algebraMap ℚ ℂ) (fun _ => 0) (D^[k] (X 1)) / (k.factorial : ℂ)‖ *
        (R : ℝ)^k ≤ (M : ℝ)) := by
  rw [growth_iff]
  unfold HasEntireSolution
  apply exists_congr
  intro f
  apply and_congr_right
  intro hf
  rw [data_iff p.1 hp.1 (polynomial p) D hd f hf]
  apply and_congr_left'
  apply forall_congr'
  intro z
  have he : rhs p f z = eval₂Hom (algebraMap ℚ ℂ)
      (fun i => if i = 0 then z else if i ≤ p.1 then iteratedDeriv (i-1) f z else 0)
      (polynomial p) := by
    exact eval_congr p hp (fun i => if i = 0 then z else iteratedDeriv (i-1) f z) _
      (fun i hi => by simp only [if_pos hi])
  rw [he]

section
variable {D : Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ)}
  {E : MvPolynomial ℕ ℚ →+* ℂ} {R : ℕ}
  (a : MvPolynomial ℕ ℚ → ℕ → ℂ)

lemma triangle (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (K : ℕ) :
    (∑ k ∈ Finset.range K, ∑ i ∈ Finset.range (k+1), f i * g (k-i)) ≤
      (∑ i ∈ Finset.range K, f i) * ∑ j ∈ Finset.range K, g j := by
  induction K generalizing f with
  | zero => simp
  | succ K ih =>
    simp_rw [Finset.sum_range_succ' (fun i => f i * g (_ - i))]
    rw [Finset.sum_add_distrib]
    simp only [Nat.sub_zero, ← Finset.mul_sum]
    rw [Finset.sum_range_succ' (fun k => ∑ i ∈ Finset.range k, f (i+1) * g (k-(i+1))),
      Finset.sum_range_succ' f, add_mul]
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.add_sub_add_right]
    apply add_le_add_left
    refine (ih (fun i => f (i+1)) (fun i => hf _)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun i _ => hf _)
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hg _)

-- The scaled coefficients of products obey ordinary convolution.
lemma series_mul
    (h0 : ∀ q, a q 0 = E q)
    (hs : ∀ q (k : ℕ), ((k:ℂ)+1) * a q (k+1) = (R:ℂ) * a (D q) k)
    (ha : ∀ q r k, a (q+r) k = a q k + a r k)
    (q r : MvPolynomial ℕ ℚ) (k : ℕ) :
    a (q*r) k = ∑ i ∈ Finset.range (k+1), a q i * a r (k-i) := by
  induction k generalizing q r with
  | zero => simp [h0]
  | succ k ih =>
    apply mul_left_cancel₀ (show ((k:ℂ)+1) ≠ 0 by exact_mod_cast Nat.succ_ne_zero k)
    rw [hs, D.leibniz, smul_eq_mul, smul_eq_mul, ha, ih q (D r), ih r (D q),
      ← Finset.sum_range_reflect (fun i => a r i * a (D q) (k-i)) (k+1),
      mul_add, Finset.mul_sum, Finset.mul_sum]
    let F := fun i => a q i * a r (k+1-i)
    have h₁ : ∑ i ∈ Finset.range (k+1), (R:ℂ) * (a q i * a (D r) (k-i)) =
        ∑ i ∈ Finset.range (k+1+1), ((k:ℂ)+1-i) * F i := by
      rw [Finset.sum_range_succ (fun i => ((k:ℂ)+1-i) * F i)]
      simp only [Nat.cast_add, Nat.cast_one, sub_self, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      have h : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      dsimp only [F]
      rw [show k+1-i = k-i+1 by omega, mul_left_comm, ← hs, Nat.cast_sub h]
      ring
    have h₂ : ∑ i ∈ Finset.range (k+1),
        (R:ℂ) * (a r (k+1-1-i) * a (D q) (k-(k+1-1-i))) =
        ∑ i ∈ Finset.range (k+1+1), (i:ℂ) * F i := by
      rw [Finset.sum_range_succ' (fun i => (i:ℂ) * F i)]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      have h : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      dsimp only [F]
      rw [Nat.add_sub_cancel, Nat.sub_sub_self h, Nat.add_sub_add_right, mul_left_comm,
        ← hs, Nat.cast_add, Nat.cast_one]
      ring
    rw [h₁,h₂, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [F]
    ring

lemma mass_mul {q r : MvPolynomial ℕ ℚ} (K : ℕ)
    (hm : ∀ k, a (q*r) k = ∑ i ∈ Finset.range (k+1), a q i * a r (k-i)) :
    (∑ k ∈ Finset.range K, ‖a (q*r) k‖) ≤
      (∑ i ∈ Finset.range K, ‖a q i‖) * ∑ j ∈ Finset.range K, ‖a r j‖ := by
  refine le_trans ?_ (triangle (fun i => ‖a q i‖) (fun j => ‖a r j‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) K)
  apply Finset.sum_le_sum
  intro k _
  rw [hm]
  exact (norm_sum_le _ _).trans (by simp only [norm_mul, le_refl])

lemma mass_C
    (h0 : ∀ q, a q 0 = E q)
    (hs : ∀ q (k : ℕ), ((k:ℂ)+1) * a q (k+1) = (R:ℂ) * a (D q) k)
    (ha : ∀ q r k, a (q+r) k = a q k + a r k)
    (K : ℕ) (c : ℚ) :
    (∑ k ∈ Finset.range K, ‖a (C c) k‖) ≤ ‖E (C c)‖ := by
  cases K with
  | zero => simp
  | succ K =>
    rw [Finset.sum_range_succ', h0]
    have hz (k : ℕ) : a 0 k = 0 := by
      simpa using (ha 0 0 k).symm
    have hC (k : ℕ) : a (C c) (k+1) = 0 := by
      apply mul_left_cancel₀ (show ((k:ℂ)+1) ≠ 0 by exact_mod_cast Nat.succ_ne_zero k)
      rw [hs, show D (C c) = 0 from D.map_algebraMap c, hz, mul_zero, mul_zero]
    simp [hC]

lemma mass_poly (p : Input) (hp : Valid p) (B : ℕ)
    (S : MvPolynomial ℕ ℚ → ℝ)
    (hn : ∀ q, 0 ≤ S q)
    (ha : ∀ q r, S (q+r) ≤ S q + S r)
    (hm : ∀ q r, S (q*r) ≤ S q * S r)
    (hc : ∀ c : ℚ, S (C c) ≤ ‖algebraMap ℚ ℂ c‖)
    (hx : ∀ i, S (X i) ≤ (B:ℝ)) :
    S (polynomial p) ≤ ((p.2.map fun t => t.1.natAbs * B ^ t.2.2.sum).sum : ℕ) := by
  have ho : S 1 ≤ 1 := by simpa using hc 1
  have hz : S 0 ≤ 0 := by simpa using hc 0
  have hpow (i m : ℕ) : S (X i ^ m) ≤ (B:ℝ)^m := by
    induction m with
    | zero => simpa using ho
    | succ m ih =>
      rw [pow_succ,pow_succ]
      exact (hm _ _).trans (mul_le_mul ih (hx i) (hn _) (by positivity))
  have hprod (l : List (ℕ × ℕ)) :
      S (l.map fun ei => X ei.2 ^ ei.1).prod ≤ (B:ℝ)^(l.map Prod.fst).sum := by
    induction l with
    | nil => simpa using ho
    | cons t l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
      exact (hm _ _).trans (mul_le_mul (hpow t.2 t.1) ih (hn _) (by positivity))
  have hcoef (x : ℤ) (y : ℕ) (hy : 0 < y) :
      S (C ((x:ℚ) / (y:ℚ))) ≤ (x.natAbs:ℝ) := by
    refine (hc _).trans ?_
    have h : 1 ≤ (y:ℝ) := by exact_mod_cast hy
    rw [map_div₀, map_intCast, map_natCast, norm_div, Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) h).trans (by simp)
  unfold polynomial
  have hh (l : List TermCode) (hl : ∀ t ∈ l, 0 < t.2.1) :
      S (l.map fun t => C ((t.1:ℚ) / (t.2.1:ℚ)) *
        (t.2.2.zipIdx.map fun ei => X ei.2 ^ ei.1).prod).sum ≤
        ((l.map fun t => t.1.natAbs * B ^ t.2.2.sum).sum : ℕ) := by
    induction l with
    | nil => simpa using hz
    | cons t l ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      refine (ha _ _).trans (add_le_add ((hm _ _).trans ?_) (ih (fun u hu => hl u (by simp [hu]))))
      exact mul_le_mul (hcoef _ _ (hl t (by simp))) (by simpa using hprod t.2.2.zipIdx)
        (hn _) (by positivity)
  exact hh _ (fun t ht => (hp.2 t ht).1)

-- At index k+1 the ODE divides by k+1. On the tail this buys a
-- factor at most 1/(N+1) on the entire mass of the right hand side.
lemma prefix_step (v w : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (R N K B : ℕ) (hs : ∀ k : ℕ, ((k:ℝ)+1) * v (k+1) = (R:ℝ) * w k)
    (hN : (R:ℝ) * (∑ k ∈ Finset.range K, w k) ≤ (N:ℝ))
    (hB : ∑ k ∈ Finset.range (N+1), v k ≤ (B:ℝ)) :
    ∑ k ∈ Finset.range (K+1), v k ≤ (B:ℝ)+1 := by
  by_cases h : K ≤ N
  · have hsub := Finset.range_mono (Nat.succ_le_succ h)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hv i)).trans
      (hB.trans (by linarith))
  have hle := le_of_not_ge h
  have ht : ((N:ℝ)+1) * (∑ k ∈ Finset.Ico N K, v (k+1)) ≤ (N:ℝ) := by
    refine le_trans ?_ hN
    rw [Finset.mul_sum, Finset.mul_sum]
    refine le_trans (b := ∑ k ∈ Finset.Ico N K, (R:ℝ) * w k) ?_ ?_
    · apply Finset.sum_le_sum
      intro i hi
      rw [← hs]
      exact mul_le_mul_of_nonneg_right
        (add_le_add_left (Nat.cast_le.mpr (Finset.mem_Ico.mp hi).1) _) (hv _)
    · exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
        (fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (hw i))
  have hv1 : (∑ k ∈ Finset.Ico N K, v (k+1)) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < N+1 by positivity)
    rw [mul_one]
    exact ht.trans (by linarith)
  rw [Finset.sum_range_succ', ← Finset.sum_range_add_sum_Ico (fun i => v (i+1)) hle]
  rw [Finset.sum_range_succ'] at hB
  linarith

-- Bootstrap from B through degree N to B+1 at every degree.
lemma validate_prefix (p : Input) (hp : Valid p) (B R N : ℕ)
    (hN : N = R * (1 + (B+1) +
      (p.2.map fun t => t.1.natAbs * (B+1) ^ t.2.2.sum).sum))
    (hd : ∀ i, D (X i) = if i = 0 then 1 else if i < p.1 then X (i+1)
      else if i = p.1 then polynomial p else 0)
    (h0 : ∀ q, a q 0 = eval₂Hom (algebraMap ℚ ℂ) (fun _ => 0) q)
    (hs : ∀ q (k : ℕ), ((k:ℂ)+1) * a q (k+1) = (R:ℂ) * a (D q) k)
    (ha : ∀ q r k, a (q+r) k = a q k + a r k)
    (test : ∀ i, i ≤ p.1 → (∑ k ∈ Finset.range (N+1), ‖a (X i) k‖) ≤ (B:ℝ)) :
    ∀ K i : ℕ, (∑ k ∈ Finset.range K, ‖a (X i) k‖) ≤ (B:ℝ)+1 := by
  have hzero (k : ℕ) : a 0 k = 0 := by simpa using (ha 0 0 k).symm
  intro K
  induction K with
  | zero => intro i; simp; positivity
  | succ K ih =>
    intro i
    by_cases hl : i ≤ p.1
    case neg =>
      have hz (k : ℕ) : a (X i) k = 0 := by
        cases k with
        | zero => simp [h0]
        | succ k =>
          apply mul_left_cancel₀ (show ((k:ℂ)+1) ≠ 0 by exact_mod_cast Nat.succ_ne_zero k)
          rw [hs, hd, if_neg (by omega), if_neg (by omega), if_neg (by omega), hzero,
            mul_zero, mul_zero]
      simp [hz]; positivity
    let S := fun q => ∑ k ∈ Finset.range K, ‖a q k‖
    have hc (c : ℚ) : S (C c) ≤ ‖algebraMap ℚ ℂ c‖ := by
      simpa only [eval₂Hom_C] using mass_C a h0 hs ha K c
    have hmul (q r) : S (q*r) ≤ S q * S r := by
      exact mass_mul a K (series_mul a h0 hs ha q r)
    have hadd (q r) : S (q+r) ≤ S q + S r := by
      unfold S
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => by rw [ha]; exact norm_add_le _ _
    have hpol := mass_poly p hp (B+1) S (fun _ => Finset.sum_nonneg (by intros; positivity))
      hadd hmul hc (by simpa only [Nat.cast_add, Nat.cast_one] using ih)
    have hD : S (D (X i)) ≤
        ((1 + (B+1) + (p.2.map fun t => t.1.natAbs * (B+1) ^ t.2.2.sum).sum : ℕ) : ℝ) := by
      rw [hd]
      split
      · have ho : S 1 ≤ 1 := by simpa using hc 1
        exact ho.trans (by exact_mod_cast Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_add_right _ _))
      split
      · refine (ih _).trans ?_
        rw [← Nat.cast_add_one]
        exact_mod_cast Nat.le_trans (Nat.le_add_left (B+1) 1) (Nat.le_add_right _ _)
      split
      · exact hpol.trans (by exact_mod_cast Nat.le_add_left _ _)
      · exfalso; omega
    refine prefix_step (fun k => ‖a (X i) k‖) (fun k => ‖a (D (X i)) k‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) R N K B ?_ ?_ (test i hl)
    · intro k
      have h := congrArg norm (hs (X i) k)
      rw [norm_mul, ← Nat.cast_succ, Complex.norm_natCast, norm_mul, Complex.norm_natCast, Nat.cast_succ] at h
      exact h
    · rw [hN, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)
end

lemma finite_implies_bound (p : Input) (hp : Valid p) (R B N : ℕ)
    (hN : N = R * (1 + (B+1) + (p.2.map fun t => t.1.natAbs * (B+1)^t.2.2.sum).sum))
    (D : Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ))
    (hd : ∀ i, D (X i) = if i = 0 then 1 else if i < p.1 then X (i+1)
      else if i = p.1 then polynomial p else 0)
    (T : ℕ → ℕ → ℝ) (ht : T = fun (i k : ℕ) =>
      ‖eval₂Hom (algebraMap ℚ ℂ) (fun _ => 0) (D^[k] (X i)) / (k.factorial : ℂ)‖)
    (htest : ∀ i, i ≤ p.1 → (∑ k ∈ Finset.range (N+1), T i k * (R:ℝ)^k) ≤ (B:ℝ)) :
    ∀ k, T 1 k * (R:ℝ)^k ≤ (B:ℝ)+1 := by
  let E := eval₂Hom (algebraMap ℚ ℂ) (fun _ : ℕ => 0)
  let a := fun (q : MvPolynomial ℕ ℚ) (k : ℕ) =>
    E (D^[k] q) / (k.factorial : ℂ) * (R:ℂ)^k
  have hnorm (i k : ℕ) : ‖a (X i) k‖ = T i k * (R:ℝ)^k := by
    rw [ht]
    simp only [a,E,norm_mul,norm_pow,Complex.norm_natCast]
  have h0 (q : MvPolynomial ℕ ℚ) : a q 0 = E q := by simp [a]
  have hs (q : MvPolynomial ℕ ℚ) (k : ℕ) :
      ((k:ℂ)+1) * a q (k+1) = (R:ℂ) * a (D q) k := by
    have hd1 : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    dsimp only [a]
    rw [Function.iterate_succ_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ]
    field_simp
  have ha (q r : MvPolynomial ℕ ℚ) (k : ℕ) : a (q+r) k = a q k + a r k := by
    simp only [a, add_data, map_add, add_div, add_mul]
  intro k
  have h := validate_prefix a p hp B R N hN hd h0 hs ha (by simp_rw [hnorm]; exact htest) (k+1) 1
  rw [← hnorm]
  exact (Finset.single_le_sum (f := fun j => ‖a (X 1) j‖)
    (fun j _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans h

lemma geometric_mass (u : ℕ → ℝ) (b R : ℕ)
    (hu : ∀ k, u k * (2*(R:ℝ))^k ≤ (b:ℝ)) (K : ℕ) :
    (∑ k ∈ Finset.range K, u k * (R:ℝ)^k) ≤ ((2*b:ℕ):ℝ) := by
  have he : (∑ k ∈ Finset.range K, u k * (R:ℝ)^k) + (b:ℝ) / 2^K * 2 ≤ 2*b := by
    induction K with
    | zero => simp [mul_comm]
    | succ K ih =>
      have hk : u K * (R:ℝ)^K ≤ (b:ℝ) / 2^K := by
        rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm (R:ℝ)]
        exact hu K
      rw [Finset.sum_range_succ, pow_succ]
      rw [div_mul_eq_div_div]
      linarith
  push_cast
  exact le_trans (le_add_of_nonneg_right (by positivity)) he

open Primrec (fst snd const pair nat_add nat_mul nat_div nat_mod nat_sub list_cons list_append)

-- Effectivity of the finite test, starting from the standard integer encoding.
lemma int_parts :
    Primrec Int.natAbs ∧
    ∃ u v : ℤ → ℕ, Primrec u ∧ Primrec v ∧ ∀ z : ℤ, (z:ℝ) = (u z:ℝ) - v z := by
  let e := fun z : ℤ => Encodable.encode z
  have he : Primrec e := Primrec.encode
  have he0 (n : ℕ) : e (Int.ofNat n) = 2*n := rfl
  have he1 (n : ℕ) : e (Int.negSucc n) = 2*n + 1 := rfl
  let w := fun z => (e z + 1) / 2
  have hw : Primrec w := nat_div.comp (nat_add.comp he (const 1)) (const 2)
  have hw' : Primrec Int.natAbs := hw.of_eq (by
    intro z
    cases z with
    | ofNat n => change (e (Int.ofNat n)+1)/2 = n; rw [he0]; omega
    | negSucc n => simp only [w,he1,Int.natAbs_negSucc]; omega)
  have ht : PrimrecPred (fun z => e z % 2 = 0) :=
    Primrec.eq.comp (nat_mod.comp he (const 2)) (const 0)
  refine ⟨hw', _, _, Primrec.ite ht hw' (const 0), Primrec.ite ht (const 0) hw', ?_⟩
  intro z
  cases z with
  | ofNat n => simp only [he0, if_pos (show (2*n)%2 = 0 by omega)]; simp
  | negSucc n =>
    have h : (2*n+1)%2 ≠ 0 := by omega
    simp only [he1,if_neg h,Int.natAbs_negSucc]
    simp [Int.negSucc_eq]

lemma prPow : Primrec₂ (fun n k : ℕ => n^k) := by
  have hp : Primrec (fun x : ℕ × ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun _ b => b * x.1) x.2) :=
    Primrec.nat_rec' (h := fun x z => z.2*x.1) snd (const 1)
      (Primrec₂.mk (nat_mul.comp (snd.comp snd) (fst.comp fst)))
  apply Primrec₂.mk
  refine hp.of_eq ?_
  rintro ⟨n,k⟩
  change Nat.rec (motive := fun _ => ℕ) 1 (fun _ b => b*n) k = n^k
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ]; exact congrArg (· * n) ih

lemma prFact : Primrec Nat.factorial := by
  have h : Primrec (fun k : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun j b => (j+1)*b) k) :=
    Primrec.nat_rec' (h := fun _ z => (z.1+1)*z.2) Primrec.id (const 1)
      (Primrec₂.mk (nat_mul.comp (nat_add.comp (fst.comp snd) (const 1)) (snd.comp snd)))
  refine h.of_eq ?_
  intro k
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg ((k+1) * ·) ih

lemma prSum : Primrec (fun l : List ℕ => l.sum) := by
  have h : Primrec (fun l : List ℕ => l.foldr (· + ·) 0) :=
    Primrec.list_foldr (h := fun _ z => z.1+z.2) Primrec.id (const 0)
      (Primrec₂.mk (nat_add.comp (fst.comp snd) (snd.comp snd)))
  exact h.of_eq fun l => by induction l <;> simp_all

lemma prZip : Primrec (fun l : List ℕ => l.zipIdx) := by
  let step := fun (x : ℕ) (s : List (ℕ × ℕ)) =>
    (x,0) :: s.map (fun t => (t.1,t.2+1))
  have h : Primrec (fun l : List ℕ => l.foldr step []) := by
    apply Primrec.list_foldr (h := fun _ z => step z.1 z.2) Primrec.id (const [])
    apply Primrec₂.mk
    exact list_cons.comp ((fst.comp snd).pair (const 0))
      (Primrec.list_map (g := fun _ (t : ℕ × ℕ) => (t.1,t.2+1)) (snd.comp snd)
        (Primrec₂.mk ((fst.comp snd).pair (nat_add.comp (snd.comp snd) (const 1)))))
  apply h.of_eq
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldr_cons, ih, List.zipIdx_cons, List.zipIdx_succ]

lemma prRep {A : Type} [Primcodable A] : Primrec₂ (@List.replicate A) := by
  apply Primrec₂.mk
  have h : Primrec (fun s : ℕ × A => Nat.rec (motive := fun _ => List A) [] (fun _ l => s.2 :: l) s.1) :=
    Primrec.nat_rec' (h := fun (s : ℕ × A) (z : ℕ × List A) => s.2 :: z.2) fst (const [])
      (Primrec₂.mk (list_cons.comp (snd.comp fst) (snd.comp snd)))
  apply h.of_eq
  rintro ⟨n,x⟩
  change Nat.rec (motive := fun _ => List A) [] (fun _ l => x :: l) n = List.replicate n x
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ]; exact congrArg (x :: ·) ih

-- Represent a rational polynomial by a list of words. Each letter is either
-- a rational scalar or a variable. The product rule differentiates one letter.
lemma pr_map_app {A Z : Type} [Primcodable A] [Primcodable Z]
    {l : Z → List (List A)} {r : Z → List A} (hl : Primrec l) (hr : Primrec r) :
    Primrec fun z => (l z).map (· ++ r z) :=
  Primrec.list_map (g := fun z (m : List A) => m ++ r z) hl
    (Primrec₂.mk (list_append.comp snd (hr.comp fst)))

lemma pr_map_cons {A Z : Type} [Primcodable A] [Primcodable Z]
    {l : Z → List (List A)} {x : Z → A} (hl : Primrec l) (hx : Primrec x) :
    Primrec fun z => (l z).map (x z :: ·) :=
  Primrec.list_map (g := fun z (m : List A) => x z :: m) hl
    (Primrec₂.mk (list_cons.comp (hx.comp fst) snd))

set_option maxHeartbeats 1200000 in
lemma pr_words {A : Type} [Primcodable A] (w : A → MvPolynomial ℕ ℚ)
    (D : Input → Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ))
    (v : Input → A → List (List A)) (hv : Primrec₂ v)
    (hs : ∀ p x, ((v p x).map fun l => (l.map w).prod).sum = D p (w x))
    (x : ℕ → A) (hx : Primrec x) (he : ∀ i, w (x i) = X i) :
    ∃ gen : Input × ℕ × ℕ → List (List A), Primrec gen ∧
      ∀ p i k, ((gen (p,i,k)).map fun l => (l.map w).prod).sum = (D p)^[k] (X i) := by
  let word := fun (l : List A) => (l.map w).prod
  let ev := fun l : List (List A) => (l.map word).sum
  let step := fun (p : Input) (a : A) (l : List A) (s : List (List A)) =>
    ((v p a).map (· ++ l)) ++ (s.map (a :: ·))
  let d := fun (p : Input) (l : List A) =>
    List.rec (motive := fun _ => List (List A)) [] (step p) l
  have pd : Primrec₂ d := by
    apply Primrec₂.mk
    apply Primrec.list_rec (h := fun z s => step z.1 s.1 s.2.1 s.2.2) snd (const [])
    apply Primrec₂.mk
    apply list_append.comp
    · exact pr_map_app (hv.comp (fst.comp fst) (fst.comp snd)) (fst.comp (snd.comp snd))
    · exact pr_map_cons (snd.comp (snd.comp snd)) (fst.comp snd)
  have hw (p : Input) (l : List A) : ev (d p l) = D p (word l) := by
    induction l with
    | nil => simp [ev,d,word]
    | cons a l ih =>
      change ev (step p a l (d p l)) = D p (word (a::l))
      have hv' : ev (v p a) = D p (w a) := hs p a
      have h1 : ∀ m : List A, word (m ++ l) = word m * word l := by
        intro m; simp [word]
      have h2 : ∀ m : List A, word (a::m) = w a * word m := by
        intro m; simp [word]
      unfold ev at *
      simp only [step,List.map_append,List.map_map,Function.comp_def,List.sum_append,h1,h2,
        List.sum_map_mul_left,List.sum_map_mul_right,hv',ih,Derivation.leibniz,smul_eq_mul]
      ring
  let delta := fun p (l : List (List A)) => l.flatMap (d p)
  have pD : Primrec₂ delta := by
    apply Primrec₂.mk
    exact Primrec.list_flatMap (g := fun z l => d z.1 l) snd
      (Primrec₂.mk (pd.comp (fst.comp fst) snd))
  have hD (p : Input) (l : List (List A)) : ev (delta p l) = D p (ev l) := by
    induction l with
    | nil => simp [ev,delta]
    | cons a l ih =>
      have ha := hw p a
      simp only [delta,ev,List.flatMap_cons,List.map_append,List.sum_append,
        List.map_cons,List.sum_cons,map_add] at *
      rw [ha, ih]
  let gen := fun z : Input × ℕ × ℕ => (delta z.1)^[z.2.2] [[x z.2.1]]
  have hgen : Primrec gen := by
    apply Primrec.nat_iterate (h := fun z => delta z.1) (snd.comp snd)
      (list_cons.comp (list_cons.comp (hx.comp (fst.comp snd)) (const [])) (const []))
    exact Primrec₂.mk (pD.comp (fst.comp fst) snd)
  refine ⟨gen,hgen,?_⟩
  intro p i k
  change ev ((delta p)^[k] [[x i]]) = (D p)^[k] (X i)
  induction k with
  | zero => simp [ev,word,he]
  | succ k ih => rw [Function.iterate_succ_apply',hD,ih,Function.iterate_succ_apply']

lemma pr_input_words {A : Type} [Primcodable A] (w : A → MvPolynomial ℕ ℚ)
    (x : ℕ → A) (hx : Primrec x) (he : ∀ i, w (x i) = X i)
    (y : ℤ × ℕ → A) (hy : Primrec y)
    (hc : ∀ t : ℤ × ℕ, w (y t) = C ((t.1:ℚ) / t.2)) :
    ∃ init : Input → List (List A), Primrec init ∧
      ∀ p, ((init p).map fun l => (l.map w).prod).sum = polynomial p := by
  let seq := fun l : List ℕ => l.zipIdx.flatMap (fun t => List.replicate t.1 (x t.2))
  have ps : Primrec seq :=
    Primrec.list_flatMap (g := fun _ (t : ℕ × ℕ) => List.replicate t.1 (x t.2)) prZip
      (Primrec₂.mk (prRep.comp (fst.comp snd) (hx.comp (snd.comp snd))))
  let term := fun t : TermCode => y (t.1,t.2.1) :: seq t.2.2
  have pt : Primrec term :=
    list_cons.comp (hy.comp (fst.pair (fst.comp snd))) (ps.comp (snd.comp snd))
  have hi : Primrec (fun p : Input => p.2.map term) :=
    Primrec.list_map (g := fun _ => term) snd (Primrec₂.mk (pt.comp snd))
  refine ⟨_, hi, ?_⟩
  have hseq (l : List (ℕ × ℕ)) :
      ((l.flatMap fun t => List.replicate t.1 (x t.2)).map w).prod =
        (l.map fun t => X t.2 ^ t.1).prod := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [List.flatMap_cons,List.map_append,List.prod_append,List.map_replicate,
        List.prod_replicate,he,ih,List.map_cons,List.prod_cons]
  intro p
  simp only [List.map_map,Function.comp_def,term,List.map_cons,List.prod_cons,hc,seq,
    hseq,polynomial]

set_option maxHeartbeats 1000000 in
lemma pr_lie (D : Input → Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ))
    (hd : ∀ p i, D p (X i) = if i = 0 then 1 else if i < p.1 then X (i+1)
      else if i = p.1 then polynomial p else 0) :
    let w := fun t : ℕ × ℤ × ℕ => if t.1 = 0 then
        (C ((t.2.1:ℚ) / t.2.2) : MvPolynomial ℕ ℚ) else X (t.1-1)
    ∃ gen : Input × ℕ × ℕ → List (List (ℕ × ℤ × ℕ)), Primrec gen ∧
      ∀ p i k, ((gen (p,i,k)).map fun l => (l.map w).prod).sum = (D p)^[k] (X i) := by
  intro w
  let x := fun i : ℕ => (i+1,(0:ℤ),(1:ℕ))
  have hx : Primrec x := (nat_add.comp Primrec.id (const 1)).pair (const (0,1))
  have he (i : ℕ) : w (x i) = X i := by simp [w,x]
  obtain ⟨init,hi,heval⟩ := pr_input_words w x hx he (fun t => (0,t))
    ((const 0).pair Primrec.id) (by simp [w])
  let V := fun (p : Input) (i : ℕ) => if i = 0 then [[]] else
       if i < p.1 then [[x (i+1)]] else if i = p.1 then init p else []
  have hv : Primrec₂ V := by
    apply Primrec₂.mk
    exact Primrec.ite (Primrec.eq.comp snd (const 0)) (const [[]])
      (Primrec.ite (Primrec.nat_lt.comp snd (fst.comp fst))
        (list_cons.comp (list_cons.comp (hx.comp (nat_add.comp snd (const 1))) (const [])) (const []))
        (Primrec.ite (Primrec.eq.comp snd (fst.comp fst)) (hi.comp fst) (const [])))
  let v := fun (p : Input) (t : ℕ × ℤ × ℕ) => if t.1 = 0 then [] else V p (t.1-1)
  have pv : Primrec₂ v := by
    apply Primrec₂.mk
    exact Primrec.ite (Primrec.eq.comp (fst.comp snd) (const 0)) (const [])
      (hv.comp fst (nat_sub.comp (fst.comp snd) (const 1)))
  refine pr_words w D v pv ?_ x hx he
  intro p t
  by_cases h : t.1 = 0
  · have hc (r : ℚ) : D p (C r) = 0 := (D p).map_algebraMap r
    simp [v,w,h,hc]
  · have hw : w t = X (t.1-1) := by simp [w,h]
    rw [hw, hd]
    simp only [v,if_neg h,V]
    split_ifs <;> simp [he,heval]

-- The triple (u,v,d) denotes (u-v)/(d+1), with natural components.
set_option maxHeartbeats 1000000 in
lemma rational_ops :
    let e := fun a : ℕ × ℕ × ℕ => ((a.1:ℝ)-a.2.1)/(a.2.2+1)
    ∃ add mul : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ),
      Primrec₂ add ∧ Primrec₂ mul ∧ (∀ a b, e (add a b) = e a + e b) ∧
      (∀ a b, e (mul a b) = e a * e b) := by
  intro e
  let D := fun a : ℕ × ℕ × ℕ => a.2.2+1
  let d := fun a b => D a * D b - 1
  let add := fun a b : ℕ × ℕ × ℕ =>
    (a.1 * D b + b.1 * D a, a.2.1 * D b + b.2.1 * D a, d a b)
  let mul := fun a b : ℕ × ℕ × ℕ =>
    (a.1 * b.1 + a.2.1 * b.2.1, a.1 * b.2.1 + a.2.1 * b.1, d a b)
  have pD : Primrec D := nat_add.comp (snd.comp snd) (const 1)
  have pd : Primrec₂ d := Primrec₂.mk
    (nat_sub.comp (nat_mul.comp (pD.comp fst) (pD.comp snd)) (const 1))
  have p : Primrec (fun a : ℕ × ℕ × ℕ => a.2.1) := fst.comp snd
  have hadd : Primrec₂ add := by
    apply Primrec₂.mk
    exact (nat_add.comp (nat_mul.comp (fst.comp fst) (pD.comp snd))
      (nat_mul.comp (fst.comp snd) (pD.comp fst))).pair
        ((nat_add.comp (nat_mul.comp (p.comp fst) (pD.comp snd))
          (nat_mul.comp (p.comp snd) (pD.comp fst))).pair (pd.comp fst snd))
  have hmul : Primrec₂ mul := by
    apply Primrec₂.mk
    exact (nat_add.comp (nat_mul.comp (fst.comp fst) (fst.comp snd))
      (nat_mul.comp (p.comp fst) (p.comp snd))).pair
        ((nat_add.comp (nat_mul.comp (fst.comp fst) (p.comp snd))
          (nat_mul.comp (p.comp fst) (fst.comp snd))).pair (pd.comp fst snd))
  have hd (a b) : (d a b : ℝ)+1 = (a.2.2+1:ℝ)*(b.2.2+1:ℝ) := by
    have h : d a b + 1 = D a * D b := Nat.sub_add_cancel (by unfold D; exact Nat.succ_le_of_lt (by positivity))
    unfold D at h
    exact_mod_cast h
  refine ⟨add,mul,hadd,hmul,?_,?_⟩
  · intro a b
    simp only [e,add,hd,D,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    field_simp
    ring
  · intro a b
    simp only [e,mul,hd,Nat.cast_add,Nat.cast_mul]
    field_simp
    ring

lemma rational_conversions :
    let e := fun a : ℕ × ℕ × ℕ => ((a.1:ℝ)-a.2.1)/(a.2.2+1)
    (∃ pack : ℤ × ℕ → ℕ × ℕ × ℕ, Primrec pack ∧
      ∀ t : ℤ × ℕ, e (pack t) = (t.1:ℝ)/t.2) ∧
    (∃ pos : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ, Primrec pos ∧ ∀ a, e (pos a) = |e a|) ∧
    (∃ le : (ℕ × ℕ × ℕ) → ℕ → Bool, Primrec₂ le ∧
      ∀ a b, le a b = true ↔ e a ≤ (b:ℝ)) := by
  intro e
  obtain ⟨_,u,v,hu,hv,he⟩ := int_parts
  constructor
  · let pack := fun t : ℤ × ℕ => if t.2 = 0 then (0,0,0)
      else (u t.1,v t.1,t.2-1)
    have hp : Primrec pack :=
      Primrec.ite (Primrec.eq.comp snd (const 0)) (const (0,0,0))
        ((hu.comp fst).pair ((hv.comp fst).pair (nat_sub.comp snd (const 1))))
    refine ⟨pack,hp,?_⟩
    intro t
    by_cases ht : t.2 = 0
    · simp [pack,ht,e]
    · simp only [pack,if_neg ht,e,← he,← Nat.cast_add_one,Nat.sub_add_cancel
        (Nat.one_le_iff_ne_zero.mpr ht)]
  constructor
  · let pos := fun a : ℕ × ℕ × ℕ =>
      if a.2.1 ≤ a.1 then a else (a.2.1,a.1,a.2.2)
    have hp : Primrec pos := Primrec.ite (Primrec.nat_le.comp (fst.comp snd) fst)
      Primrec.id ((fst.comp snd).pair (fst.pair (snd.comp snd)))
    refine ⟨pos,hp,?_⟩
    intro a
    unfold pos e
    rw [abs_div,abs_of_pos (show (0:ℝ) < a.2.2+1 by positivity)]
    split
    · rename_i h
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · rename_i h
      rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr (lt_of_not_ge h))),neg_sub]
  · let le := fun (a : ℕ × ℕ × ℕ) (b : ℕ) => decide (a.1 ≤ a.2.1 + b*(a.2.2+1))
    refine ⟨le,Primrec₂.mk ?_,?_⟩
    · exact (Primrec.nat_le.comp (fst.comp fst)
        (nat_add.comp (fst.comp (snd.comp fst))
          (nat_mul.comp snd (nat_add.comp (snd.comp (snd.comp fst)) (const 1))))).decide
    · intro a b
      simp only [le,decide_eq_true_eq,e]
      rw [div_le_iff₀ (by positivity),sub_le_iff_le_add,add_comm ((b:ℝ)*_)]
      norm_cast

lemma pr_fold {A B Y : Type} [Primcodable A] [Primcodable B]
    (e : B → Y) (f : A → B) (pf : Primrec f) (op : B → B → B)
    (po : Primrec₂ op) (b : B) (y : Y) (hy : e b = y)
    (mul : Y → Y → Y) (hm : ∀ b c, e (op b c) = mul (e b) (e c)) :
    ∃ F : List A → B, Primrec F ∧
      ∀ l, e (F l) = l.foldr (fun a s => mul (e (f a)) s) y := by
  let F := fun l : List A => l.foldr (fun a s => op (f a) s) b
  have pF : Primrec F := Primrec.list_foldr
    (h := fun _ (z : A × B) => op (f z.1) z.2) Primrec.id (const b)
    (Primrec₂.mk (po.comp (pf.comp (fst.comp snd)) (snd.comp snd)))
  refine ⟨F,pF,?_⟩
  intro l
  induction l with
  | nil => exact hy
  | cons a l ih =>
    change e (op (f a) (F l)) = mul (e (f a)) _
    rw [hm,ih]

lemma pr_sum {A B : Type} [Primcodable A] [Primcodable B]
    (e : B → ℝ) (f : A → B) (pf : Primrec f) (add : B → B → B)
    (pa : Primrec₂ add) (zero : B) (hz : e zero = 0)
    (ha : ∀ b c, e (add b c) = e b + e c) :
    ∃ F : List A → B, Primrec F ∧ ∀ l, e (F l) = (l.map fun a => e (f a)).sum := by
  obtain ⟨F,pF,hF⟩ := pr_fold e f pf add pa zero 0 hz (· + ·) ha
  refine ⟨F,pF,?_⟩
  intro l
  rw [hF]
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons,ih,List.map_cons,List.sum_cons]

lemma pr_prod {A B : Type} [Primcodable A] [Primcodable B]
    (e : B → ℝ) (f : A → B) (pf : Primrec f) (mul : B → B → B)
    (pm : Primrec₂ mul) (one : B) (ho : e one = 1)
    (hm : ∀ b c, e (mul b c) = e b * e c) :
    ∃ F : List A → B, Primrec F ∧ ∀ l, e (F l) = (l.map fun a => e (f a)).prod := by
  obtain ⟨F,pF,hF⟩ := pr_fold e f pf mul pm one 1 ho (· * ·) hm
  refine ⟨F,pF,?_⟩
  intro l
  rw [hF]
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons,ih,List.map_cons,List.prod_cons]

lemma pr_evaluate :
    let w := fun t : ℕ × ℤ × ℕ => if t.1 = 0 then
        (C ((t.2.1:ℚ) / t.2.2) : MvPolynomial ℕ ℚ) else X (t.1-1)
    let E := eval₂Hom (algebraMap ℚ ℂ) (fun _ : ℕ => 0)
    let e := fun a : ℕ × ℕ × ℕ => ((a.1:ℝ)-a.2.1)/(a.2.2+1)
    ∃ F : List (List (ℕ × ℤ × ℕ)) → ℕ × ℕ × ℕ, Primrec F ∧
      ∀ l, (e (F l) : ℂ) = E ((l.map fun m => (m.map w).prod).sum) := by
  intro w E e
  obtain ⟨add,mul,pa,pm,ha,hm⟩ := rational_ops
  obtain ⟨⟨pack,pp,hp⟩,_⟩ := rational_conversions
  let f := fun t : ℕ × ℤ × ℕ => if t.1 = 0 then pack t.2 else (0,0,0)
  have pf : Primrec f :=
    Primrec.ite (Primrec.eq.comp fst (const 0)) (pp.comp snd) (const (0,0,0))
  have hf (t : ℕ × ℤ × ℕ) : (e (f t):ℂ) = E (w t) := by
    by_cases h : t.1 = 0
    · change ((e (if t.1 = 0 then pack t.2 else (0,0,0))):ℂ) = _
      have he : e (pack t.2) = (t.2.1:ℝ)/t.2.2 := hp _
      simp [w,E,h,he]
    · simp [w,E,h,e,f]
  obtain ⟨P,pP,hP⟩ := pr_prod e f pf mul pm (1,0,0) (by simp [e]) hm
  obtain ⟨F,pF,hF⟩ := pr_sum e P pP add pa (0,0,0) (by simp [e]) ha
  refine ⟨F,pF,?_⟩
  intro l
  change Complex.ofRealHom (e (F l)) = _
  simp only [hF,hP,
    map_list_sum,map_list_prod,List.map_map,Function.comp_def]
  simp only [Complex.ofRealHom_eq_coe,hf]

lemma pr_cost :
    Primrec (fun z : Input × ℕ × ℕ =>
      z.2.1 * (1 + (z.2.2+1) + (z.1.2.map fun t =>
        t.1.natAbs * (z.2.2+1)^t.2.2.sum).sum)) := by
  have h : Primrec (fun z : Input × ℕ × ℕ =>
      z.1.2.map fun t => t.1.natAbs * (z.2.2+1)^t.2.2.sum) := by
    apply Primrec.list_map (g := fun (z : Input × ℕ × ℕ) (t : TermCode) =>
      t.1.natAbs * (z.2.2+1)^t.2.2.sum) (snd.comp fst)
    apply Primrec₂.mk
    exact nat_mul.comp (int_parts.1.comp (fst.comp snd)) (prPow.comp
      (nat_add.comp (snd.comp (snd.comp fst)) (const 1))
      (prSum.comp (snd.comp (snd.comp snd))))
  exact nat_mul.comp (fst.comp snd)
    (nat_add.comp (nat_add.comp (const 1) (nat_add.comp (snd.comp snd) (const 1)))
      (prSum.comp h))

lemma pr_all {Z : Type} [Primcodable Z] (f : Z → ℕ → Bool) (hf : Primrec₂ f)
    (n : Z → ℕ) (hn : Primrec n) :
    ∃ g : Z → Bool, Primrec g ∧ ∀ z, g z = true ↔ ∀ i, i ≤ n z → f z i = true := by
  let F := fun z => ((List.range (n z + 1)).map (f z)).foldr (· && ·) true
  have h : Primrec F := Primrec.list_foldr (h := fun _ (v : Bool × Bool) => v.1 && v.2)
    (Primrec.list_map (g := f) (Primrec.list_range.comp (nat_add.comp hn (const 1))) hf)
    (const true) (Primrec₂.mk (Primrec.and.comp (fst.comp snd) (snd.comp snd)))
  refine ⟨F,h,?_⟩
  intro z
  have hh (l : List ℕ) :
      (l.map (f z)).foldr (· && ·) true = true ↔ ∀ i ∈ l, f z i = true := by
    induction l with
    | nil => simp
    | cons x l ih => simp [ih]
  unfold F
  rw [hh]
  simp

lemma pr_add_range {A Z : Type} [Primcodable A] [Primcodable Z]
    (e : A → ℝ) (f : Z → ℕ → A) (hf : Primrec₂ f)
    (add : A → A → A) (pa : Primrec₂ add) (zero : A) (hz : e zero = 0)
    (ha : ∀ a b, e (add a b) = e a + e b)
    (n : Z → ℕ) (hn : Primrec n) :
    ∃ g : Z → A, Primrec g ∧ ∀ z, e (g z) = ∑ k ∈ Finset.range (n z), e (f z k) := by
  obtain ⟨S,pS,hS⟩ := pr_sum e id Primrec.id add pa zero hz ha
  refine ⟨_, pS.comp (Primrec.list_map (g := f) (Primrec.list_range.comp hn) hf), ?_⟩
  intro z
  rw [hS,List.map_map]
  simpa [Function.comp_def,List.toFinset_range] using (List.sum_toFinset (fun k => e (f z k))
    (List.nodup_range (n := n z))).symm

set_option maxHeartbeats 1000000 in
lemma pr_coeff (D : Input → Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ))
    (hd : ∀ p i, D p (X i) = if i = 0 then 1 else if i < p.1 then X (i+1)
      else if i = p.1 then polynomial p else 0) :
    let E := eval₂Hom (algebraMap ℚ ℂ) (fun _ : ℕ => 0)
    let e := fun a : ℕ × ℕ × ℕ => ((a.1:ℝ)-a.2.1)/(a.2.2+1)
    ∃ g : Input × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ, Primrec g ∧
      ∀ (p : Input) (R i k : ℕ), e (g (p,R,i,k)) =
        ‖E ((D p)^[k] (X i)) / (k.factorial:ℂ)‖ * (R:ℝ)^k := by
  intro E e
  obtain ⟨gen,pg,hg⟩ := pr_lie D hd
  obtain ⟨F,pF,hF⟩ := pr_evaluate
  obtain ⟨_,mul,_,pm,_,hm⟩ := rational_ops
  obtain ⟨_,⟨pos,pp,hp⟩,_⟩ := rational_conversions
  let sc := fun r k : ℕ => (r^k,(0:ℕ),k.factorial-1)
  have ps : Primrec₂ sc := Primrec₂.mk ((prPow.comp fst snd).pair
    ((const 0).pair (nat_sub.comp (prFact.comp snd) (const 1))))
  let g := fun z : Input × ℕ × ℕ × ℕ =>
    mul (pos (F (gen (z.1,z.2.2.1,z.2.2.2)))) (sc z.2.1 z.2.2.2)
  have pr : Primrec g :=
    pm.comp (pp.comp (pF.comp (pg.comp (fst.pair (snd.comp snd)))))
      (ps.comp (fst.comp snd) (snd.comp (snd.comp snd)))
  refine ⟨g,pr,?_⟩
  intro p R i k
  have hE : (e (F (gen (p,i,k))) : ℂ) = E ((D p)^[k] (X i)) := by
    rw [← hg p i k]
    exact hF _
  have hs : e (sc R k) = (R:ℝ)^k / k.factorial := by
    simp only [e,sc,Nat.cast_zero,sub_zero,Nat.cast_pow,← Nat.cast_add_one,
      Nat.sub_add_cancel k.factorial_pos]
  have m : ∀ a b, e (mul a b) = e a * e b := hm
  have s : ∀ a, e (pos a) = |e a| := hp
  simp only [g,m,s,hs,← hE,norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
  ring
-- Finite sums and comparisons use only signed rational arithmetic.
set_option maxHeartbeats 1200000 in
lemma finite_arithmetic :
  ∃ test : Input × ℕ × ℕ → Bool, Computable test ∧
    ∀ (p : Input) (R B : ℕ), Valid p →
    let D := mkDerivation ℚ (fun i : ℕ => if i = 0 then (1 : MvPolynomial ℕ ℚ)
      else if i < p.1 then X (i+1) else if i = p.1 then polynomial p else 0)
    let T := fun (i k : ℕ) =>
      ‖eval₂Hom (algebraMap ℚ ℂ) (fun _ => 0) (D^[k] (X i)) / (k.factorial : ℂ)‖
    let N := R * (1 + (B+1) + (p.2.map fun t => t.1.natAbs * (B+1)^t.2.2.sum).sum)
    (test (p,R,B) = true ↔
      ∀ i : ℕ, i ≤ p.1 → (∑ k ∈ Finset.range (N+1), T i k * (R:ℝ)^k) ≤ (B:ℝ)) := by
  let D := fun p : Input => mkDerivation ℚ (fun i : ℕ => if i = 0 then (1 : MvPolynomial ℕ ℚ)
      else if i < p.1 then X (i+1) else if i = p.1 then polynomial p else 0)
  have hd : ∀ p i, D p (X i) = if i = 0 then 1 else if i < p.1 then X (i+1)
      else if i = p.1 then polynomial p else 0 := fun p i => mkDerivation_X _ _ _
  let e := fun a : ℕ × ℕ × ℕ => ((a.1:ℝ)-a.2.1)/(a.2.2+1)
  obtain ⟨g,pg,hg⟩ := pr_coeff D hd
  obtain ⟨add,_,pa,_,ha,_⟩ := rational_ops
  obtain ⟨_,_,le,pl,hl⟩ := rational_conversions
  let cost := fun z : Input × ℕ × ℕ =>
    z.2.1 * (1 + (z.2.2+1) + (z.1.2.map fun t => t.1.natAbs * (z.2.2+1)^t.2.2.sum).sum)
  have pc : Primrec cost := pr_cost
  let f := fun (z : (Input × ℕ × ℕ) × ℕ) (k : ℕ) => g (z.1.1,z.1.2.1,z.2,k)
  have pf : Primrec₂ f := Primrec₂.mk (pg.comp ((fst.comp (fst.comp fst)).pair
    ((fst.comp (snd.comp (fst.comp fst))).pair ((snd.comp fst).pair snd))))
  obtain ⟨S,pS,hS⟩ := pr_add_range e f pf add pa (0,0,0) (by simp [e]) ha
    (fun z => cost z.1 + 1) (nat_add.comp (pc.comp fst) (const 1))
  let check := fun (z : Input × ℕ × ℕ) (i : ℕ) => le (S (z,i)) z.2.2
  have pch : Primrec₂ check := Primrec₂.mk (pl.comp pS (snd.comp (snd.comp fst)))
  obtain ⟨test,pt,ht⟩ := pr_all check pch (fun z => z.1.1) (fst.comp fst)
  refine ⟨test,pt.to_comp,?_⟩
  intro p R B _
  rw [ht]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  change le (S ((p,R,B),i)) B = true ↔ _
  rw [hl]
  change e (S ((p,R,B),i)) ≤ (B:ℝ) ↔ _
  rw [hS]
  change (∑ k ∈ Finset.range (cost (p,R,B)+1), e (g (p,R,i,k))) ≤ (B:ℝ) ↔ _
  have he (k : ℕ) : e (g (p,R,i,k)) =
      ‖eval₂Hom (algebraMap ℚ ℂ) (fun _ => 0) ((D p)^[k] (X i)) / (k.factorial:ℂ)‖ *
        (R:ℝ)^k := hg p R i k
  simp_rw [he]
  rfl

-- Moving from the first coordinate to a derivative costs a factor n!
-- and a factor of two in the radius. The time coordinate is handled separately.
lemma scale_derivative (n k j R b : ℕ) (hj : j ≤ n) (hr : 0 < R) (z : ℂ)
    (h : ‖z / ((k+j).factorial:ℂ)‖ * (4*(R:ℝ))^(k+j) ≤ (b:ℝ)) :
    ‖z / (k.factorial:ℂ)‖ * (2*(R:ℝ))^k ≤ (b:ℝ)*n.factorial := by
  have hf : (0:ℝ) < (k+j).factorial := by exact_mod_cast (k+j).factorial_pos
  have hg : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hR : 1 ≤ 2*(R:ℝ) := by
    have h' : 1 ≤ (R:ℝ) := by exact_mod_cast hr
    linarith
  have ha : ((k+j).factorial:ℝ) ≤ (2:ℝ)^(k+j)*k.factorial*n.factorial := by
    have hn : (k+j).factorial ≤ 2^(k+j)*k.factorial*n.factorial := by
      rw [← Nat.add_choose_mul_factorial_mul_factorial k j]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
        (Nat.factorial_le hj)
    exact_mod_cast hn
  rw [norm_div,Complex.norm_natCast] at h ⊢
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hg hf]
  calc
    _ ≤ ‖z‖ * (2*(R:ℝ))^(k+j) * ((2:ℝ)^(k+j)*k.factorial*n.factorial) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_add_right k j))
        (norm_nonneg _)) ha hf.le (by positivity)
    _ = _ := by
      rw [show 4*(R:ℝ) = 2 * (2*R) by ring, mul_pow 2 (2*(R:ℝ)) (k+j)]
      ring

lemma all_components (n : ℕ)
    (D : Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ))
    (ht : D (X 0) = 1) (hd : ∀ i, 0 < i → i < n → D (X i) = X (i+1))
    (T : ℕ → ℕ → ℝ) (he : T = fun (i k : ℕ) =>
      ‖eval₂Hom (algebraMap ℚ ℂ) (fun _ => 0) (D^[k] (X i)) / (k.factorial : ℂ)‖) (R b : ℕ) (hr : 0 < R)
    (h : ∀ k, T 1 k * (4*(R:ℝ))^k ≤ (b:ℝ)) :
    ∀ i, i ≤ n → ∀ k, T i k * (2*(R:ℝ))^k ≤ ((2*R + b*n.factorial:ℕ):ℝ) := by
  intro i hi k
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  cases i with
  | zero =>
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have h0 (j : ℕ) : D^[j] 0 = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply',ih,map_zero]
    cases k with
    | zero => simp [he]
    | succ k =>
      cases k with
      | zero => simp [he,ht]
      | succ k =>
        simp [he,Function.iterate_succ_apply,ht,D.map_one_eq_zero,h0]
  | succ j =>
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hh := h (k+j)
    simp only [he,Function.iterate_add_apply (f := ⇑D) (m := k) (n := j), before_top D n hd j hi] at hh
    rw [he]
    exact scale_derivative n k j R b (by omega) hr _ hh

lemma at_origin (q : MvPolynomial ℕ ℚ) :
    eval₂Hom (algebraMap ℚ ℂ) (fun _ => 0) q =
      ((eval (fun _ => (0:ℚ)) q : ℚ) : ℂ) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add q r hq hr => rw [map_add, map_add, hq, hr, Rat.cast_add]
  | mul_X q i _ => simp

lemma norm_rational (q : MvPolynomial ℕ ℚ) (k : ℕ) :
    ‖eval₂Hom (algebraMap ℚ ℂ) (fun _ => 0) q / (k.factorial:ℂ)‖ =
       ((|eval (fun _ => (0:ℚ)) q / (k.factorial:ℚ)| : ℚ) : ℝ) := by
  rw [at_origin]
  have h : (((eval (fun _ => (0:ℚ)) q / (k.factorial:ℚ)) : ℚ) : ℂ) =
      ((eval (fun _ => (0:ℚ)) q):ℂ) / k.factorial := by push_cast; rfl
  rw [← h, Complex.norm_ratCast]
  norm_cast

lemma combine (h1 : H1) (h2 : H2) :
    ∃ decideEntire : Input → Bool,
      Computable decideEntire ∧
      ∀ p : Input, Valid p →
        (decideEntire p = true ↔ HasEntireSolution p) := by
  obtain ⟨L,hl,hL⟩ := h1
  obtain ⟨b,hb,hB⟩ := h2
  obtain ⟨test,htest,ht⟩ := finite_arithmetic
  let radius := fun p => L p + 1
  let budget := fun p => 2*(2*radius p + b (p,4*radius p)*p.1.factorial)
  have cr : Computable radius := Primrec.nat_add.to_comp.comp hl (Computable.const 1)
  have c4 : Computable (fun p => 4*radius p) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 4) cr
  have cf : Computable (fun p : Input => p.1.factorial) := prFact.to_comp.comp Computable.fst
  have cb : Computable budget :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) cr)
        (Primrec.nat_mul.to_comp.comp (hb.comp (Computable.id.pair c4)) cf))
  refine ⟨fun p => test (p,radius p,budget p),
    htest.comp (Computable.id.pair (cr.pair cb)), ?_⟩
  intro p hp
  let D := mkDerivation ℚ (fun i : ℕ => if i = 0 then (1 : MvPolynomial ℕ ℚ)
      else if i < p.1 then X (i+1) else if i = p.1 then polynomial p else 0)
  let T := fun (i k : ℕ) =>
      ‖eval₂Hom (algebraMap ℚ ℂ) (fun _ => 0) (D^[k] (X i)) / (k.factorial : ℂ)‖
  have hd : ∀ i, D (X i) = if i = 0 then 1 else if i < p.1 then X (i+1)
      else if i = p.1 then polynomial p else 0 := fun i => mkDerivation_X _ _ _
  let R := radius p
  let B := budget p
  let N := R * (1 + (B+1) + (p.2.map fun t => t.1.natAbs * (B+1)^t.2.2.sum).sum)
  have hR : 0 < R := Nat.succ_pos _
  have hfinite : test (p,radius p,budget p) = true ↔
      ∀ i, i ≤ p.1 → (∑ k ∈ Finset.range (N+1), T i k * (R:ℝ)^k) ≤ (B:ℝ) :=
    ht p R B hp
  let A := fun k : ℕ => |eval (fun _ => (0:ℚ)) (D^[k] (X 1)) / (k.factorial:ℚ)|
  have rat (r k m : ℕ) : T 1 k * (r:ℝ)^k ≤ (m:ℝ) ↔ A k * (r:ℚ)^k ≤ (m:ℚ) := by
    dsimp only [T,A]
    rw [norm_rational]
    exact_mod_cast (Iff.rfl : A k * (r:ℚ)^k ≤ (m:ℚ) ↔ A k * (r:ℚ)^k ≤ (m:ℚ))
  rw [hfinite, criterion p hp D hd]
  change (∀ i, i ≤ p.1 → (∑ k ∈ Finset.range (N+1), T i k * (R:ℝ)^k) ≤ (B:ℝ)) ↔
      ∀ r : ℕ, 0 < r → ∃ M : ℕ, ∀ k, T 1 k * (r:ℝ)^k ≤ (M:ℝ)
  constructor
  · intro h r hr
    have hsmall := finite_implies_bound p hp R B N rfl D hd T rfl h
    by_contra! hlarge
    have htall : ∀ M : ℕ, ∃ k, (M:ℚ) < A k * (r:ℚ)^k := by
      intro M
      obtain ⟨k,hk⟩ := hlarge M
      exact ⟨k,lt_of_not_ge fun hle => (not_lt.mpr ((rat r k M).mpr hle)) hk⟩
    obtain ⟨k,hk⟩ := hL p hp r hr htall (B+1)
    have hlo := (rat R k (B+1)).mp (by rw [Nat.cast_add_one B]; exact hsmall k)
    exact (not_lt.mpr hlo) hk
  · intro h i hi
    obtain ⟨M,hM⟩ := h (2*(4*R)) (by positivity)
    have hbig : ∃ m : ℕ, ∀ k, A k * ((2*(4*R):ℕ):ℚ)^k ≤ (m:ℚ) :=
      ⟨M, fun k => (rat _ k M).mp (hM k)⟩
    have hmid (k : ℕ) : T 1 k * (4*(R:ℝ))^k ≤ (b (p,4*R):ℝ) := by
      have hle := (rat (4*R) k _).mpr (hB p (4*R) hp (by positivity) hbig k)
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using hle
    have hall := all_components p.1 D (by simp [hd])
      (fun j hj hj' => by simp [hd,hj.ne',hj']) T rfl R _ hR hmid i hi
    exact geometric_mass (T i) _ R hall (N+1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_21619.main := by
  exact combine

end OMA.R_mo_21619_R1
