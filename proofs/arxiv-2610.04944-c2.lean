import OMAStatements.S_arxiv_2610_04944_c2

namespace OMA.P_arxiv_2610_04944_c2

open OMA.S_arxiv_2610_04944_c2
open scoped BigOperators

/-! ### Part 1: Parent scalar potential `Γ(t)` estimates -/

private lemma potential_integrand_cont :
    Continuous (fun u : ℝ => u ^ 2 * (u - 1) / (1 + u ^ 2)) := by
  exact (continuous_pow 2 |>.mul (continuous_id.sub continuous_const)).div
    (continuous_const.add (continuous_pow 2)) (fun u => by positivity)

private lemma hasDerivAt_potential (t : ℝ) :
    HasDerivAt potential (potentialDeriv t) t := by
  unfold potential potentialDeriv
  have h := intervalIntegral.integral_hasDerivAt_right
    (potential_integrand_cont.intervalIntegrable 1 t)
    (potential_integrand_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
    potential_integrand_cont.continuousAt
  simpa using h.const_mul 120

private lemma deriv_potential_eq : deriv potential = potentialDeriv :=
  funext fun t => (hasDerivAt_potential t).deriv

private lemma hasDerivAt_potentialDeriv (t : ℝ) :
    HasDerivAt potentialDeriv
      (120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2)) t := by
  have hd : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun u : ℝ => u ^ 2 * (u - 1)) (2 * t * (t - 1) + t ^ 2 * 1) t := by
    exact ((hasDerivAt_pow 2 t).mul ((hasDerivAt_id t).sub_const 1)).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have hq := (h1.div h2 hd).const_mul 120
  have heq : 120 * (((2 * t * (t - 1) + t ^ 2 * 1) * (1 + t ^ 2) -
      t ^ 2 * (t - 1) * (2 * t)) / (1 + t ^ 2) ^ 2) =
      120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2) := by
    field_simp [hd]; ring
  rw [← heq]
  exact hq

private lemma potentialDeriv_second_bound (t : ℝ) :
    |120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2)| ≤ 360 := by
  have hd : (0 : ℝ) < (1 + t ^ 2) ^ 2 := by positivity
  have h1 : |(1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2| ≤ 2 := by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t - 1), sq_nonneg (t + 1)]
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

private lemma potential_nonneg (t : ℝ) : 0 ≤ potential t := by
  have hmono : ∀ a b : ℝ, a ≤ b →
      (∀ u ∈ Set.Icc a b, 0 ≤ potentialDeriv u) → potential a ≤ potential b := fun a b hab hnn =>
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun u _ => (hasDerivAt_potential u).continuousAt.continuousWithinAt)
      (fun u _ => (hasDerivAt_potential u).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [deriv_potential_eq]; exact hnn u (interior_subset hu))
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hanti : ∀ a b : ℝ, a ≤ b →
      (∀ u ∈ Set.Icc a b, potentialDeriv u ≤ 0) → potential b ≤ potential a := fun a b hab hnp =>
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun u _ => (hasDerivAt_potential u).continuousAt.continuousWithinAt)
      (fun u _ => (hasDerivAt_potential u).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [deriv_potential_eq]; exact hnp u (interior_subset hu))
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have h1 : potential 1 = 0 := by unfold potential; simp
  by_cases ht : 1 ≤ t
  · rw [← h1]
    exact hmono 1 t ht fun u hu => by
      unfold potentialDeriv
      exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (sq_nonneg u) (by linarith [hu.1])) (by positivity))
  · push Not at ht
    rw [← h1]
    exact hanti t 1 ht.le fun u hu => by
      unfold potentialDeriv
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) (by linarith [hu.2])) (by positivity))

private lemma potential_zero_le : potential 0 ≤ 10 := by
  unfold potential
  rw [intervalIntegral.integral_symm]
  have hneg : -∫ u : ℝ in (0 : ℝ)..1, u ^ 2 * (u - 1) / (1 + u ^ 2) =
      ∫ u : ℝ in (0 : ℝ)..1, u ^ 2 * (1 - u) / (1 + u ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun u _ => by ring
  rw [hneg]
  have hle : ∫ u : ℝ in (0 : ℝ)..1, u ^ 2 * (1 - u) / (1 + u ^ 2) ≤
      ∫ u : ℝ in (0 : ℝ)..1, u ^ 2 * (1 - u) :=
    intervalIntegral.integral_mono_on (by norm_num)
      (((continuous_pow 2 |>.mul (continuous_const.sub continuous_id)).div
        (continuous_const.add (continuous_pow 2)) (fun u => (by positivity : (0 : ℝ) < 1 + u ^ 2).ne')).intervalIntegrable 0 1)
      ((continuous_pow 2 |>.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1)
      fun u hu => div_le_self (mul_nonneg (sq_nonneg u) (by linarith [hu.2])) (by nlinarith [sq_nonneg u])
  have heval : ∫ u : ℝ in (0 : ℝ)..1, u ^ 2 * (1 - u) = 1 / 12 := by
    have hfun : (fun u : ℝ => u ^ 2 * (1 - u)) = fun u => u ^ 2 - u ^ 3 := by funext u; ring
    rw [hfun, intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable 0 1) ((continuous_pow 3).intervalIntegrable 0 1),
      integral_pow, integral_pow]
    norm_num
  linarith

private lemma part1_parent :
    potential 1 = 0 ∧ potential 0 ≤ 10 ∧ deriv potential 0 = 0 ∧ deriv potential 1 = 0 ∧
      ∀ t : ℝ, 0 ≤ potential t ∧
        HasDerivAt potential (120 * (t ^ 2 * (t - 1) / (1 + t ^ 2))) t ∧
        HasDerivAt (deriv potential)
          (120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2)) t ∧
        |deriv (deriv potential) t| ≤ 360 := by
  refine ⟨by unfold potential; simp, potential_zero_le, ?_, ?_, fun t => ?_⟩
  · rw [deriv_potential_eq]; unfold potentialDeriv; norm_num
  · rw [deriv_potential_eq]; unfold potentialDeriv; norm_num
  · have h2 := hasDerivAt_potentialDeriv t
    rw [← deriv_potential_eq] at h2
    exact ⟨potential_nonneg t, hasDerivAt_potential t, h2, by rw [h2.deriv]; exact potentialDeriv_second_bound t⟩

private lemma potentialDeriv_lipschitz (a b : ℝ) :
    |potentialDeriv a - potentialDeriv b| ≤ 360 * |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := potentialDeriv)
    (f' := fun t => 120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2))
    (s := Set.univ) (C := 360)
    (fun t _ => (hasDerivAt_potentialDeriv t).hasDerivWithinAt)
    (fun t _ => by simpa [Real.norm_eq_abs] using potentialDeriv_second_bound t)
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using h

/-! ### Part 2: Primal base chain `F_d` (`eq:basechain`, `eq:base`, `Lip(∇F_d) ≤ 365`) -/

private lemma hasDerivAt_baseChain (d : ℕ) (x h : Fin (d + 1) → ℝ) :
    HasDerivAt (fun t : ℝ => baseChain d (fun i => x i + t * h i))
      (∑ i : Fin (d + 1), baseChainGrad d x i * h i) 0 := by
  unfold baseChain
  have hterm0 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (x 0 + t * h 0 - 1) ^ 2)
      ((x 0 - 1) * h 0) 0 := by
    have ha : HasDerivAt (fun t : ℝ => x 0 + t * h 0 - 1) (h 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h 0) |>.const_add (x 0)).sub_const 1
    have h := (ha.pow 2).const_mul (1 / 2 : ℝ)
    exact h.congr_deriv (by norm_num; ring)
  have hsum1 : HasDerivAt
      (fun t : ℝ => (1 / 2 : ℝ) * ∑ j : Fin d, ((x j.castSucc + t * h j.castSucc) - (x j.succ + t * h j.succ)) ^ 2)
      (∑ j : Fin d, (x j.castSucc - x j.succ) * (h j.castSucc - h j.succ)) 0 := by
    have h1 := HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => by
      have ha : HasDerivAt (fun t : ℝ => (x j.castSucc + t * h j.castSucc) - (x j.succ + t * h j.succ))
          (h j.castSucc - h j.succ) 0 := by
        have hp1 := ((hasDerivAt_id (0 : ℝ)).mul_const (h j.castSucc)).const_add (x j.castSucc)
        have hp2 := ((hasDerivAt_id (0 : ℝ)).mul_const (h j.succ)).const_add (x j.succ)
        exact (hp1.sub hp2).congr_deriv (by ring)
      exact ha.pow 2
    refine (h1.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by norm_num; ring
  have hsum2 : HasDerivAt
      (fun t : ℝ => ∑ j : Fin d, potential (x j.castSucc + t * h j.castSucc))
      (∑ j : Fin d, potentialDeriv (x j.castSucc) * h j.castSucc) 0 :=
    HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => by
      have ha : HasDerivAt (fun t : ℝ => x j.castSucc + t * h j.castSucc) (h j.castSucc) (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (h j.castSucc)).const_add (x j.castSucc)).congr_deriv (by ring)
      have hc := (hasDerivAt_potential (x j.castSucc)).comp_of_eq (0 : ℝ) ha (by ring)
      exact hc.congr_deriv (by ring)
  refine ((hterm0.add hsum1).add hsum2).congr_deriv ?_
  simp only [baseChainGrad, add_mul, Finset.sum_add_distrib]
  have hA : ∑ i : Fin (d + 1), (if i.val = 0 then x i - 1 else 0) * h i = (x 0 - 1) * h 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [show i.val ≠ 0 from fun hv => hi (Fin.ext hv)]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hP : ∑ i : Fin (d + 1), (if i.val < d then potentialDeriv (x i) else 0) * h i =
      ∑ j : Fin d, potentialDeriv (x j.castSucc) * h j.castSucc := by
    rw [Fin.sum_univ_castSucc]; simp [Fin.is_lt]
  have hL : ∑ i : Fin (d + 1), (if hp : 0 < i.val then x i - x ⟨i.val - 1, by omega⟩ else 0) * h i =
      ∑ j : Fin d, (x j.succ - x j.castSucc) * h j.succ := by
    rw [Fin.sum_univ_succ]; simp; rfl
  have hR : ∑ i : Fin (d + 1), (if hp : i.val < d then x i - x ⟨i.val + 1, by omega⟩ else 0) * h i =
      ∑ j : Fin d, (x j.castSucc - x j.succ) * h j.castSucc := by
    rw [Fin.sum_univ_castSucc]; simp [Fin.is_lt]; rfl
  rw [hA, hP, hL, hR]
  have hmid : (∑ j : Fin d, (x j.succ - x j.castSucc) * h j.succ) +
      (∑ j : Fin d, (x j.castSucc - x j.succ) * h j.castSucc) =
      ∑ j : Fin d, (x j.castSucc - x j.succ) * (h j.castSucc - h j.succ) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
  linarith

private lemma baseChainGrad_lip (d : ℕ) (x y : Fin (d + 1) → ℝ) :
    ∑ i : Fin (d + 1), (baseChainGrad d x i - baseChainGrad d y i) ^ 2 ≤
      365 ^ 2 * ∑ i : Fin (d + 1), (x i - y i) ^ 2 := by
  let δ : Fin (d + 1) → ℝ := fun i => x i - y i
  let gA : Fin (d + 1) → ℝ := fun i => if i.val = 0 then δ i else 0
  let gL : Fin (d + 1) → ℝ := fun i => if h : 0 < i.val then δ i - δ ⟨i.val - 1, by omega⟩ else 0
  let gR : Fin (d + 1) → ℝ := fun i => if h : i.val < d then δ i - δ ⟨i.val + 1, by omega⟩ else 0
  let gP : Fin (d + 1) → ℝ := fun i => if i.val < d then potentialDeriv (x i) - potentialDeriv (y i) else 0
  have hsplit : ∀ i : Fin (d + 1), baseChainGrad d x i - baseChainGrad d y i = gA i + gL i + gR i + gP i := by
    intro i; simp only [baseChainGrad, gA, gL, gR, gP, δ]
    split_ifs <;> ring
  have hsqA : ∑ i : Fin (d + 1), (gA i) ^ 2 ≤ ∑ i : Fin (d + 1), (δ i) ^ 2 :=
    Finset.sum_le_sum fun i _ => by dsimp [gA]; split_ifs <;> nlinarith [sq_nonneg (δ i)]
  have hsqL : ∑ i : Fin (d + 1), (gL i) ^ 2 ≤ 4 * ∑ i : Fin (d + 1), (δ i) ^ 2 := by
    rw [Fin.sum_univ_succ]
    have h0 : gL 0 = 0 := by dsimp [gL]
    have hred : ∑ j : Fin d, (gL j.succ) ^ 2 = ∑ j : Fin d, (δ j.succ - δ j.castSucc) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by
        simp only [gL, Fin.val_succ, Nat.succ_pos, dite_true, Nat.add_sub_cancel]; rfl
    rw [h0, zero_pow (by decide : 2 ≠ 0), zero_add, hred]
    have h1 : ∑ j : Fin d, (δ j.succ - δ j.castSucc) ^ 2 ≤
        2 * ∑ j : Fin d, (δ j.succ) ^ 2 + 2 * ∑ j : Fin d, (δ j.castSucc) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (δ j.succ + δ j.castSucc)]
    have h2 : ∑ j : Fin d, (δ j.succ) ^ 2 ≤ ∑ i : Fin (d + 1), (δ i) ^ 2 := by
      rw [Fin.sum_univ_succ]; linarith [sq_nonneg (δ 0)]
    have h3 : ∑ j : Fin d, (δ j.castSucc) ^ 2 ≤ ∑ i : Fin (d + 1), (δ i) ^ 2 := by
      rw [Fin.sum_univ_castSucc]; linarith [sq_nonneg (δ (Fin.last d))]
    linarith
  have hsqR : ∑ i : Fin (d + 1), (gR i) ^ 2 ≤ 4 * ∑ i : Fin (d + 1), (δ i) ^ 2 := by
    rw [Fin.sum_univ_castSucc]; simp only [gR, Fin.val_last, lt_self_iff_false, dite_false,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Fin.val_castSucc, Fin.is_lt, dite_true]
    have hred : ∑ j : Fin d, (δ j.castSucc - δ ⟨j.val + 1, by omega⟩) ^ 2 = ∑ j : Fin d, (δ j.castSucc - δ j.succ) ^ 2 :=
      Finset.sum_congr rfl fun j _ => rfl
    rw [hred]
    have h1 : ∑ j : Fin d, (δ j.castSucc - δ j.succ) ^ 2 ≤
        2 * ∑ j : Fin d, (δ j.castSucc) ^ 2 + 2 * ∑ j : Fin d, (δ j.succ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (δ j.castSucc + δ j.succ)]
    have h2 : ∑ j : Fin d, (δ j.succ) ^ 2 ≤ ∑ i : Fin (d + 1), (δ i) ^ 2 := by
      rw [Fin.sum_univ_succ]; linarith [sq_nonneg (δ 0)]
    have h3 : ∑ j : Fin d, (δ j.castSucc) ^ 2 ≤ ∑ i : Fin (d + 1), (δ i) ^ 2 := by
      rw [Fin.sum_univ_castSucc]; linarith [sq_nonneg (δ (Fin.last d))]
    linarith
  have hsqP : ∑ i : Fin (d + 1), (gP i) ^ 2 ≤ 360 ^ 2 * ∑ i : Fin (d + 1), (δ i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp [gP, δ]; split_ifs
    · have hl := potentialDeriv_lipschitz (x i) (y i)
      have h1 : (potentialDeriv (x i) - potentialDeriv (y i)) ^ 2 = |potentialDeriv (x i) - potentialDeriv (y i)| ^ 2 :=
        (sq_abs _).symm
      have h2 : (x i - y i) ^ 2 = |x i - y i| ^ 2 := (sq_abs _).symm
      rw [h1, h2]; nlinarith [abs_nonneg (potentialDeriv (x i) - potentialDeriv (y i)), abs_nonneg (x i - y i)]
    · simp; positivity
  have htri : ∀ (u v : Fin (d + 1) → ℝ) (cu cv : ℝ), 0 ≤ cu → 0 ≤ cv →
      ∑ i, (u i) ^ 2 ≤ cu ^ 2 * ∑ i, (δ i) ^ 2 →
      ∑ i, (v i) ^ 2 ≤ cv ^ 2 * ∑ i, (δ i) ^ 2 →
      ∑ i, (u i + v i) ^ 2 ≤ (cu + cv) ^ 2 * ∑ i, (δ i) ^ 2 := fun u v cu cv hcu hcv hu hv => by
    have hcs : (∑ i, u i * v i) ^ 2 ≤ (∑ i, (u i) ^ 2) * (∑ i, (v i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    have hprod : ∑ i, u i * v i ≤ cu * cv * ∑ i, (δ i) ^ 2 := by
      have hS : 0 ≤ ∑ i, (δ i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hsq : (∑ i, u i * v i) ^ 2 ≤ (cu * cv * ∑ i, (δ i) ^ 2) ^ 2 := by
        nlinarith [mul_le_mul hu hv (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hcu hcv) hS]
    have hexp : ∑ i, (u i + v i) ^ 2 = ∑ i, (u i) ^ 2 + 2 * ∑ i, u i * v i + ∑ i, (v i) ^ 2 := by
      simp_rw [add_sq]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      congr 2; refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hAL := htri gA gL 1 2 (by norm_num) (by norm_num) (by simpa using hsqA) (by linarith)
  have hALR := htri (fun i => gA i + gL i) gR 3 2 (by norm_num) (by norm_num) (by linarith) (by linarith)
  have hALRP := htri (fun i => gA i + gL i + gR i) gP 5 360 (by norm_num) (by norm_num) (by linarith) hsqP
  simp_rw [hsplit]
  linarith

private lemma baseChain_grad_lb (d : ℕ) (hd : 1 ≤ d) (x : Fin (d + 1) → ℝ)
    (hx0 : x ⟨d - 1, by omega⟩ = 0) (hx1 : x ⟨d, by omega⟩ = 0) :
    (1 / 4 : ℝ) ^ 2 < ∑ i : Fin (d + 1), (baseChainGrad d x i) ^ 2 := by
  by_contra hle; push Not at hle
  have hbd : ∀ i : Fin (d + 1), |baseChainGrad d x i| ≤ 1 / 4 := fun i => by
    have hs : (baseChainGrad d x i) ^ 2 ≤ ∑ j : Fin (d + 1), (baseChainGrad d x j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [abs_le]; constructor <;> nlinarith
  let extX : Fin (d + 2) → ℝ := Fin.cons 1 x
  have hext0 : extX 0 = 1 := rfl
  have hextd : extX ⟨d, by omega⟩ = 0 := by
    have heq : (⟨d, by omega⟩ : Fin (d + 2)) = (⟨d - 1, show d - 1 < d + 1 by omega⟩ : Fin (d + 1)).succ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [heq]; exact (Fin.cons_succ (α := fun _ => ℝ) 1 x ⟨d - 1, show d - 1 < d + 1 by omega⟩).trans hx0
  have hextd1 : extX ⟨d + 1, by omega⟩ = 0 := by
    have heq : (⟨d + 1, by omega⟩ : Fin (d + 2)) = (⟨d, show d < d + 1 by omega⟩ : Fin (d + 1)).succ := rfl
    rw [heq]; exact (Fin.cons_succ (α := fun _ => ℝ) 1 x ⟨d, show d < d + 1 by omega⟩).trans hx1
  have hgrad_ext : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ d),
      baseChainGrad d x ⟨j - 1, by omega⟩ =
        2 * extX ⟨j, by omega⟩ - extX ⟨j - 1, by omega⟩ - extX ⟨j + 1, by omega⟩ +
          potentialDeriv (extX ⟨j, by omega⟩) := by
    intro j hj1 hjd
    have hej : extX ⟨j, by omega⟩ = x ⟨j - 1, by omega⟩ := by
      have : (⟨j, by omega⟩ : Fin (d + 2)) = (⟨j - 1, by omega⟩ : Fin (d + 1)).succ := by ext; simp; omega
      rw [this]; rfl
    have hejp : extX ⟨j + 1, by omega⟩ = x ⟨j, by omega⟩ := by
      have : (⟨j + 1, by omega⟩ : Fin (d + 2)) = (⟨j, by omega⟩ : Fin (d + 1)).succ := by ext; simp
      rw [this]; rfl
    simp only [baseChainGrad, show j - 1 < d by omega, dite_true, ↓reduceIte, hej, hejp]
    by_cases hj : j = 1
    · subst hj
      have : extX ⟨1 - 1, by omega⟩ = 1 := hext0
      rw [this]; simp; ring
    · have hj2 : 2 ≤ j := by omega
      have hejm : extX ⟨j - 1, by omega⟩ = x ⟨j - 2, by omega⟩ := by
        have : (⟨j - 1, by omega⟩ : Fin (d + 2)) = (⟨j - 2, by omega⟩ : Fin (d + 1)).succ := by ext; simp; omega
        rw [this]; rfl
      rw [hejm, if_neg (by omega : ¬ j - 1 = 0), dif_pos (by omega : 0 < j - 1)]
      have hidx : (⟨j - 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨j - 2, by omega⟩ := by ext; simp; omega
      have hidx2 : (⟨j - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨j, by omega⟩ := by ext; simp; omega
      rw [hidx, hidx2]; ring
  -- Claim 1: every entry of `extX` is ≥ -1/20
  have hlow : ∀ k : Fin (d + 2), -(1 / 20 : ℝ) ≤ extX k := by
    obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ extX Finset.univ_nonempty
    intro k
    have hmk : extX m ≤ extX k := hm k (Finset.mem_univ k)
    suffices h : -(1 / 20 : ℝ) ≤ extX m by linarith
    by_contra hlt; push Not at hlt
    have hm0 : m.val ≠ 0 := fun hv => by
      have : m = 0 := Fin.ext hv; rw [this, hext0] at hlt; norm_num at hlt
    have hmd : m.val ≠ d := fun hv => by
      have : m = ⟨d, by omega⟩ := Fin.ext hv; rw [this, hextd] at hlt; norm_num at hlt
    have hmd1 : m.val ≠ d + 1 := fun hv => by
      have : m = ⟨d + 1, by omega⟩ := Fin.ext hv; rw [this, hextd1] at hlt; norm_num at hlt
    have h1 : 1 ≤ m.val := by omega
    have h2 : m.val ≤ d - 1 := by omega
    have hge_l : extX m ≤ extX ⟨m.val - 1, by omega⟩ := hm _ (Finset.mem_univ _)
    have hge_r : extX m ≤ extX ⟨m.val + 1, by omega⟩ := hm _ (Finset.mem_univ _)
    have hg := hgrad_ext m.val h1 (by omega)
    have hgb := hbd ⟨m.val - 1, by omega⟩
    rw [hg, abs_le] at hgb
    have hgp : potentialDeriv (extX m) < -(1 / 4 : ℝ) := by
      unfold potentialDeriv
      set t := extX m
      have hden : (0 : ℝ) < 1 + t ^ 2 := by positivity
      have hnum : 480 * t ^ 2 * (t - 1) < -(1 + t ^ 2) := by nlinarith [sq_nonneg t]
      rw [show (120 : ℝ) * (t ^ 2 * (t - 1) / (1 + t ^ 2)) = (480 * t ^ 2 * (t - 1)) / (4 * (1 + t ^ 2)) by field_simp [hden.ne']; ring]
      rw [div_lt_iff₀ (by positivity)]; linarith
    have : m = ⟨m.val, by omega⟩ := rfl
    linarith [hgb.1]
  -- Claim 2: last index j ∈ {0, ..., d - 1} with extX j ≥ 1/2
  let S := (Finset.univ : Finset (Fin (d + 2))).filter fun i => i.val < d ∧ (1 / 2 : ℝ) ≤ extX i
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, show (0 : Fin (d + 2)).val < d by dsimp; omega, by rw [hext0]; norm_num⟩⟩
  let j := S.max' hS_ne
  have hj_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  have hj_lt : j.val < d := hj_mem.2.1
  have hj_ge : (1 / 2 : ℝ) ≤ extX j := hj_mem.2.2
  by_cases hjlast : j.val = d - 1
  · have hg := hgrad_ext d hd le_rfl
    have hgb := hbd ⟨d - 1, by omega⟩
    rw [hg, abs_le] at hgb
    have hj_eq : (⟨d - 1, by omega⟩ : Fin (d + 2)) = j := Fin.ext hjlast.symm
    rw [hextd, hextd1, hj_eq] at hgb
    have hgp0 : potentialDeriv 0 = 0 := by unfold potentialDeriv; norm_num
    rw [hgp0] at hgb
    linarith
  · have hj2 : j.val + 1 < d := by omega
    have hj1_lt : extX ⟨j.val + 1, by omega⟩ < 1 / 2 := by
      by_contra hge; push Not at hge
      have hmem : (⟨j.val + 1, by omega⟩ : Fin (d + 2)) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2, hge⟩
      have hle' := Finset.le_max' S _ hmem
      have : j.val + 1 ≤ j.val := hle'
      omega
    have hj1_lo := hlow ⟨j.val + 1, by omega⟩
    have hj2_lo := hlow ⟨j.val + 2, by omega⟩
    have hg := hgrad_ext (j.val + 1) (by omega) (by omega)
    have hgb := hbd ⟨j.val, by omega⟩
    have hg' : baseChainGrad d x ⟨j.val, by omega⟩ =
        2 * extX ⟨j.val + 1, by omega⟩ - extX j - extX ⟨j.val + 2, by omega⟩ +
          potentialDeriv (extX ⟨j.val + 1, by omega⟩) := by
      have h1 : (⟨j.val + 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨j.val, by omega⟩ := rfl
      have h2 : (⟨j.val + 1 - 1, by omega⟩ : Fin (d + 2)) = j := rfl
      have h3 : (⟨j.val + 1 + 1, by omega⟩ : Fin (d + 2)) = ⟨j.val + 2, by omega⟩ := rfl
      rw [h1, h2, h3] at hg; exact hg
    rw [hg', abs_le] at hgb
    set t := extX ⟨j.val + 1, by omega⟩
    have hgp_ub : potentialDeriv t ≤ -48 * t ^ 2 := by
      unfold potentialDeriv
      have hden : (0 : ℝ) < 1 + t ^ 2 := by positivity
      rw [show (120 : ℝ) * (t ^ 2 * (t - 1) / (1 + t ^ 2)) = 120 * t ^ 2 * (t - 1) / (1 + t ^ 2) by ring,
        div_le_iff₀ hden]
      have hfac : 24 * t ^ 2 * ((2 * t - 1) * (t + 3)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      linarith
    have hquad : 2 * t + potentialDeriv t ≤ 1 / 48 := by
      nlinarith [sq_nonneg (t - 1 / 48)]
    linarith [hgb.1]

private lemma part2_baseChain (d : ℕ) (hd : 1 ≤ d) :
    (∀ x : Fin (d + 1) → ℝ, 0 ≤ baseChain d x) ∧
    baseChain d (fun _ => 1) = 0 ∧
    baseChain d (fun _ => 0) ≤ (1 / 2 : ℝ) + 10 * d ∧
    (∀ x h : Fin (d + 1) → ℝ,
      HasDerivAt (fun t : ℝ => baseChain d (fun i => x i + t * h i))
        (∑ i : Fin (d + 1), baseChainGrad d x i * h i) 0) ∧
    (∀ x y : Fin (d + 1) → ℝ,
      ∑ i : Fin (d + 1), (baseChainGrad d x i - baseChainGrad d y i) ^ 2 ≤
        365 ^ 2 * ∑ i : Fin (d + 1), (x i - y i) ^ 2) ∧
    (∀ x : Fin (d + 1) → ℝ,
      x ⟨d - 1, by omega⟩ = 0 → x ⟨d, by omega⟩ = 0 →
      (1 / 4 : ℝ) ^ 2 < ∑ i : Fin (d + 1), (baseChainGrad d x i) ^ 2) := by
  refine ⟨fun x => ?_, ?_, ?_, hasDerivAt_baseChain d, baseChainGrad_lip d, baseChain_grad_lb d hd⟩
  · unfold baseChain
    have h1 : 0 ≤ (1 / 2 : ℝ) * (x 0 - 1) ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ j : Fin d, (x j.castSucc - x j.succ) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h3 : 0 ≤ ∑ j : Fin d, potential (x j.castSucc) :=
      Finset.sum_nonneg fun j _ => potential_nonneg _
    linarith
  · unfold baseChain; simp [show potential 1 = 0 by unfold potential; simp]
  · unfold baseChain; simp only [zero_sub, neg_sq, one_pow, mul_one, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [potential_zero_le]

/-! ### Part 3: Weighted/unweighted path Laplacian, `eq:bridge`, and `lem:endpoint` -/

private lemma weightedPathLap_quad (m : ℕ) (w : Fin (m - 1) → ℝ) (y : Fin m → ℝ) :
    dotProduct y ((weightedPathLap m w).mulVec y) =
      ∑ k : Fin (m - 1), w k * (y ⟨k.val, by omega⟩ - y ⟨k.val + 1, by omega⟩) ^ 2 := by
  simp only [weightedPathLap, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  let e : Fin m → ℝ := fun i => if i.val = k.val then 1 else if i.val = k.val + 1 then -1 else 0
  have hsum_e : dotProduct e y = y ⟨k.val, by omega⟩ - y ⟨k.val + 1, by omega⟩ := by
    unfold dotProduct
    let a : Fin m := ⟨k.val, by omega⟩
    let b : Fin m := ⟨k.val + 1, by omega⟩
    have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
    have hsub : ∀ i : Fin m, i ≠ a → i ≠ b → e i * y i = 0 := fun i ha hb => by
      have h1 : i.val ≠ k.val := fun h => ha (Fin.ext h)
      have h2 : i.val ≠ k.val + 1 := fun h => hb (Fin.ext h)
      simp [e, h1, h2]
    rw [Finset.sum_eq_add a b hab (fun i _ hi => hsub i hi.1 hi.2)
      (fun h => absurd (Finset.mem_univ a) h) (fun h => absurd (Finset.mem_univ b) h)]
    have hea : e a = 1 := by simp [e, a]
    have heb : e b = -1 := by simp [e, b]
    rw [hea, heb]; ring
  calc dotProduct y ((Matrix.of fun i j => w k * e i * e j).mulVec y)
      = ∑ i : Fin m, y i * ∑ j : Fin m, (w k * e i * e j) * y j := rfl
    _ = ∑ i : Fin m, w k * (e i * y i) * dotProduct e y := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold dotProduct; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = w k * (dotProduct e y) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; unfold dotProduct; ring
    _ = w k * (y ⟨k.val, by omega⟩ - y ⟨k.val + 1, by omega⟩) ^ 2 := by rw [hsum_e]

private lemma weightedPathLap_symm (m : ℕ) (w : Fin (m - 1) → ℝ) :
    (weightedPathLap m w).IsSymm := by
  ext i j
  simp only [weightedPathLap, Matrix.transpose_apply, Matrix.sum_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma weightedPathLap_mulVec (m : ℕ) (w : Fin (m - 1) → ℝ) (v : Fin m → ℝ) (i : Fin m) :
    (weightedPathLap m w).mulVec v i =
      (if h : i.val < m - 1 then w ⟨i.val, h⟩ * (v i - v ⟨i.val + 1, by omega⟩) else 0) +
      (if h : 0 < i.val then w ⟨i.val - 1, by omega⟩ * (v i - v ⟨i.val - 1, by omega⟩) else 0) := by
  simp only [weightedPathLap, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.of_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ k : Fin (m - 1),
      (∑ j : Fin m, w k * (if i.val = k.val then (1 : ℝ) else if i.val = k.val + 1 then -1 else 0) *
        (if j.val = k.val then (1 : ℝ) else if j.val = k.val + 1 then -1 else 0) * v j) =
      (if i.val = k.val then w k * (v ⟨k.val, by omega⟩ - v ⟨k.val + 1, by omega⟩) else 0) +
      (if i.val = k.val + 1 then w k * (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) else 0) := by
    intro k
    let a : Fin m := ⟨k.val, by omega⟩
    let b : Fin m := ⟨k.val + 1, by omega⟩
    have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
    have hzero : ∀ j : Fin m, j ≠ a → j ≠ b →
        w k * (if i.val = k.val then (1 : ℝ) else if i.val = k.val + 1 then -1 else 0) *
          (if j.val = k.val then (1 : ℝ) else if j.val = k.val + 1 then -1 else 0) * v j = 0 := fun j ha hb => by
      simp [show j.val ≠ k.val from fun h => ha (Fin.ext h),
        show j.val ≠ k.val + 1 from fun h => hb (Fin.ext h)]
    rw [Finset.sum_eq_add a b hab (fun j _ hj => hzero j hj.1 hj.2)
      (fun h => absurd (Finset.mem_univ a) h) (fun h => absurd (Finset.mem_univ b) h)]
    by_cases h1 : i.val = k.val
    · simp [h1, a, b]; ring
    · by_cases h2 : i.val = k.val + 1
      · simp [h2, a, b]; ring
      · simp [h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases hi : i.val < m - 1
    · rw [dif_pos hi, Finset.sum_eq_single ⟨i.val, hi⟩]
      · simp
      · intro k _ hk; rw [if_neg (fun hv => hk (Fin.ext hv.symm))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hi]
      exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
  · by_cases hi : 0 < i.val
    · rw [dif_pos hi, Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · have heq : i.val = i.val - 1 + 1 := by omega
        rw [if_pos heq]
        have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
        rw [hidx]
      · intro k _ hk; rw [if_neg (fun hv => hk (Fin.ext (by dsimp; omega)))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hi]
      exact Finset.sum_eq_zero fun k _ => if_neg (by omega)

private lemma cosh_le_one_add_sq_of_nonneg (x : ℝ) (hx : 0 ≤ x) :
    1 + x ^ 2 / 2 ≤ Real.cosh x := by
  let g : ℝ → ℝ := fun t => Real.cosh t - (1 + t ^ 2 / 2)
  have hg' : ∀ t : ℝ, HasDerivAt g (Real.sinh t - t) t := fun t => by
    have h1 := Real.hasDerivAt_cosh t
    have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 2).const_add 1
    exact h1.sub h2
  have hsinh : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht => by
    let f : ℝ → ℝ := fun u => Real.sinh u - u
    have hf' : ∀ u : ℝ, HasDerivAt f (Real.cosh u - 1) u := fun u =>
      (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
    have hmono : f 0 ≤ f t := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun u _ => (hf' u).continuousAt.continuousWithinAt)
      (fun u _ => (hf' u).differentiableAt.differentiableWithinAt)
      (fun u _ => by rw [(hf' u).deriv]; linarith [Real.one_le_cosh u])
      ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    simp only [f, Real.sinh_zero, sub_self] at hmono; linarith
  have hmono : g 0 ≤ g x := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun t _ => (hg' t).continuousAt.continuousWithinAt)
    (fun t _ => (hg' t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hg' t).deriv]; linarith [hsinh t (interior_subset ht).1])
    ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [g, Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero, sub_self] at hmono
  linarith

private lemma cosh_one_lt_two : Real.cosh 1 < 2 := by
  rw [Real.cosh_eq]
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv : Real.exp (-1) < 1 := by rw [Real.exp_neg]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr one_pos)
  linarith

private lemma dualHess_mulVec (m : ℕ) (μ w : ℝ) (z : Fin m → ℝ) (i : Fin m) :
    (dualHess m μ w).mulVec z i = μ * z i + w * (pathLap m).mulVec z i := by
  unfold dualHess
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

private lemma dualHess_isSymm (m : ℕ) (μ w : ℝ) : (dualHess m μ w).IsSymm :=
  (Matrix.isSymm_one.smul μ).add ((weightedPathLap_symm m _).smul w)

private lemma dualHess_mulVec_rev (m : ℕ) (hm : 2 ≤ m) (μ w : ℝ) (z : Fin m → ℝ) (i : Fin m) :
    (dualHess m μ w).mulVec (fun j => z ⟨m - 1 - j.val, by omega⟩) i =
      (dualHess m μ w).mulVec z ⟨m - 1 - i.val, by omega⟩ := by
  rw [dualHess_mulVec, dualHess_mulVec]
  congr 1; congr 1
  rw [pathLap, weightedPathLap_mulVec, weightedPathLap_mulVec]
  simp only [one_mul]
  by_cases h1' : i.val < m - 1 <;> by_cases h2' : 0 < i.val
  · rw [dif_pos h1', dif_pos h2', dif_pos (by omega : 0 < m - 1 - i.val),
      dif_pos (by omega : m - 1 - i.val < m - 1)]
    have e1 : (⟨m - 1 - (i.val + 1), by omega⟩ : Fin m) = ⟨m - 1 - i.val - 1, by omega⟩ :=
      Fin.ext (show m - 1 - (i.val + 1) = m - 1 - i.val - 1 by omega)
    have e2 : (⟨m - 1 - (i.val - 1), by omega⟩ : Fin m) = ⟨m - 1 - i.val + 1, by omega⟩ :=
      Fin.ext (show m - 1 - (i.val - 1) = m - 1 - i.val + 1 by omega)
    rw [e1, e2]; ring
  · rw [dif_pos h1', dif_neg h2', dif_pos (by omega : 0 < m - 1 - i.val),
      dif_neg (by omega : ¬ m - 1 - i.val < m - 1)]
    have e1 : (⟨m - 1 - (i.val + 1), by omega⟩ : Fin m) = ⟨m - 1 - i.val - 1, by omega⟩ :=
      Fin.ext (show m - 1 - (i.val + 1) = m - 1 - i.val - 1 by omega)
    rw [e1]; ring
  · rw [dif_neg h1', dif_pos h2', dif_neg (by omega : ¬ 0 < m - 1 - i.val),
      dif_pos (by omega : m - 1 - i.val < m - 1)]
    have e2 : (⟨m - 1 - (i.val - 1), by omega⟩ : Fin m) = ⟨m - 1 - i.val + 1, by omega⟩ :=
      Fin.ext (show m - 1 - (i.val - 1) = m - 1 - i.val + 1 by omega)
    rw [e2]; ring
  · omega

set_option maxHeartbeats 600000 in
private lemma part3_dualPath (m : ℕ) (hm : 2 ≤ m) (μ w : ℝ) (hμ : 0 < μ) (hw : 0 < w) :
    let H := dualHess m μ w
    ∃ u : Fin m → ℝ,
      H.mulVec u = Pi.single ⟨m - 1, by omega⟩ 1 ∧
      (∀ i : Fin m, 0 < u i) ∧
      let b := u ⟨0, by omega⟩
      let a := u ⟨m - 1, by omega⟩
      let ρ := a / b
      1 ≤ ρ ∧
      (∀ h u0 v0 : ℝ, 0 ≤ h →
        let c := Real.sqrt (h / b)
        let yStar : Fin m → ℝ := fun i => c * (u0 * u ⟨m - 1 - i.val, by omega⟩ - v0 * u i)
        (∀ y : Fin m → ℝ,
          c * (u0 * y ⟨0, by omega⟩ - v0 * y ⟨m - 1, by omega⟩) -
            (1 / 2 : ℝ) * dotProduct y (H.mulVec y) ≤
          (h / 2) * (u0 - v0) ^ 2 + (h * (ρ - 1) / 2) * (u0 ^ 2 + v0 ^ 2)) ∧
        c * (u0 * yStar ⟨0, by omega⟩ - v0 * yStar ⟨m - 1, by omega⟩) -
          (1 / 2 : ℝ) * dotProduct yStar (H.mulVec yStar) =
        (h / 2) * (u0 - v0) ^ 2 + (h * (ρ - 1) / 2) * (u0 ^ 2 + v0 ^ 2)) ∧
      (∀ (n : ℕ) (L : ℝ), 2 ≤ n → 0 < L → 2 ≤ L / μ →
        w = L / (16 * Real.sqrt n) →
        m = max 2 ⌊Real.sqrt (w / μ)⌋₊ →
        let κ := L / μ
        let ϑ := min 1 (κ / Real.sqrt n)
        ϑ * (ρ - 1) ≤ 16 ∧ ϑ * b⁻¹ ≤ 9 * L ∧
        (1 / 12 : ℝ) * Real.sqrt (κ / Real.sqrt n) ≤ (m - 1 : ℝ)) := by
  intro H
  let r : ℝ := μ / w
  have hr_pos : 0 < r := div_pos hμ hw
  let t : ℝ := Real.arcosh (1 + r / 2)
  have ht_pos : 0 < t := by
    have hgt : 1 < 1 + r / 2 := by linarith
    exact Real.arcosh_pos hgt
  have hcosh_t : Real.cosh t = 1 + r / 2 := Real.cosh_arcosh (by linarith)
  let v : Fin m → ℝ := fun i => Real.cosh ((i.val + 1 / 2 : ℝ) * t)
  have hv_pos : ∀ i : Fin m, 0 < v i := fun i => Real.cosh_pos _
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let S : ℝ := ∑ i : Fin m, v i
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ => hv_pos i) Finset.univ_nonempty
  let u : Fin m → ℝ := fun i => v i / (μ * S)
  have hu_pos : ∀ i : Fin m, 0 < u i := fun i => div_pos (hv_pos i) (mul_pos hμ hS_pos)
  have hHv_low : ∀ i : Fin m, i.val < m - 1 → H.mulVec v i = 0 := by
    intro i hi
    have hH_eq : H.mulVec v i = μ * v i + w * (pathLap m).mulVec v i := dualHess_mulVec m μ w v i
    rw [hH_eq, pathLap, weightedPathLap_mulVec, dif_pos hi]
    simp only [one_mul]
    have h2cosh : ∀ x : ℝ, Real.cosh (x + t) + Real.cosh (x - t) = 2 * Real.cosh x * Real.cosh t := fun x => by
      rw [Real.cosh_add, Real.cosh_sub]; ring
    by_cases hi0 : i.val = 0
    · rw [dif_neg (by omega : ¬ 0 < i.val), add_zero]
      have hx := h2cosh (t / 2)
      have hv0 : v i = Real.cosh (t / 2) := by simp [v, hi0]; ring_nf
      have hv1 : v ⟨i.val + 1, by omega⟩ = Real.cosh (t / 2 + t) := by
        simp [v, hi0]; congr 1; ring
      have hvm : Real.cosh (t / 2 - t) = Real.cosh (t / 2) := by
        rw [show t / 2 - t = -(t / 2) by ring, Real.cosh_neg]
      rw [hvm, hcosh_t] at hx
      rw [hv0, hv1]
      have : μ = w * r := by dsimp [r]; field_simp [hw.ne']
      rw [this]; linear_combination -w * hx
    · rw [dif_pos (by omega : 0 < i.val)]
      have hx := h2cosh ((i.val + 1 / 2 : ℝ) * t)
      have hvp : v ⟨i.val + 1, by omega⟩ = Real.cosh ((i.val + 1 / 2 : ℝ) * t + t) := by
        simp [v]; congr 1; push_cast; ring
      have hvm : v ⟨i.val - 1, by omega⟩ = Real.cosh ((i.val + 1 / 2 : ℝ) * t - t) := by
        simp [v]; congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ i.val)]; push_cast; ring
      rw [hcosh_t] at hx
      rw [hvp, hvm]
      have : μ = w * r := by dsimp [r]; field_simp [hw.ne']
      rw [this]; linear_combination -w * hx
  have hsum_Hv : ∑ i : Fin m, H.mulVec v i = μ * S := by
    have h1 : ∑ i : Fin m, (pathLap m).mulVec v i = 0 := by
      have hone : dotProduct (fun _ : Fin m => (1 : ℝ)) ((pathLap m).mulVec v) =
          ∑ i : Fin m, (pathLap m).mulVec v i := by simp [dotProduct]
      have hconst : (pathLap m).mulVec (fun _ : Fin m => (1 : ℝ)) = 0 := by
        ext i; rw [pathLap, weightedPathLap_mulVec]; simp only [Pi.zero_apply]; split_ifs <;> ring
      rw [← hone, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        show (pathLap m).transpose = pathLap m from (weightedPathLap_symm m _).eq, hconst, zero_dotProduct]
    have hH_eq : ∀ i, H.mulVec v i = μ * v i + w * (pathLap m).mulVec v i :=
      fun i => dualHess_mulVec m μ w v i
    simp_rw [hH_eq, Finset.sum_add_distrib, ← Finset.mul_sum, h1, mul_zero, add_zero]; rfl
  have hHu : H.mulVec u = Pi.single ⟨m - 1, by omega⟩ 1 := by
    have hdiv : ∀ i, H.mulVec u i = H.mulVec v i / (μ * S) := fun i => by
      have hu_eq : u = (μ * S)⁻¹ • v := by ext j; dsimp [u]; ring
      rw [hu_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    ext i; rw [hdiv]
    by_cases hi : i.val = m - 1
    · have hieq : i = ⟨m - 1, by omega⟩ := Fin.ext hi
      rw [hieq, Pi.single_eq_same]
      have hrest : H.mulVec v ⟨m - 1, by omega⟩ = ∑ j : Fin m, H.mulVec v j := by
        symm; exact Finset.sum_eq_single ⟨m - 1, by omega⟩
          (fun j _ hj => hHv_low j (by have : j.val ≠ m - 1 := fun h => hj (Fin.ext h); omega))
          (fun h => absurd (Finset.mem_univ _) h)
      rw [hrest, hsum_Hv, div_self (mul_pos hμ hS_pos).ne']
    · rw [Pi.single_eq_of_ne (fun h => hi (congrArg Fin.val h)), hHv_low i (by omega), zero_div]
  refine ⟨u, hHu, hu_pos, ?_, ?_, ?_⟩
  · -- 1 ≤ ρ
    have hmono : v ⟨0, by omega⟩ ≤ v ⟨m - 1, by omega⟩ := by
      dsimp only [v]
      apply Real.cosh_le_cosh.mpr
      have h0_nn : (0 : ℝ) ≤ (((0 : ℕ) : ℝ) + 1 / 2) * t := by positivity
      have hm_nn : (0 : ℝ) ≤ (((m - 1 : ℕ) : ℝ) + 1 / 2) * t := by positivity
      rw [abs_of_nonneg h0_nn, abs_of_nonneg hm_nn]
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (m - 1)]) ht_pos.le
    exact (one_le_div (hu_pos ⟨0, by omega⟩)).mpr (div_le_div_of_nonneg_right hmono (mul_pos hμ hS_pos).le)
  · -- eq:bridge
    intro h u0 v0 hh
    let b := u ⟨0, by omega⟩
    let a := u ⟨m - 1, by omega⟩
    let ρ := a / b
    let c := Real.sqrt (h / b)
    have hb_pos : 0 < b := hu_pos ⟨0, by omega⟩
    have hH_symm : H.IsSymm := dualHess_isSymm m μ w
    have hrev_u : H.mulVec (fun i => u ⟨m - 1 - i.val, by omega⟩) = Pi.single ⟨0, by omega⟩ 1 := by
      ext i
      have h1 := congrFun hHu ⟨m - 1 - i.val, by omega⟩
      have hmul : H.mulVec (fun j => u ⟨m - 1 - j.val, by omega⟩) i =
          H.mulVec u ⟨m - 1 - i.val, by omega⟩ := dualHess_mulVec_rev m hm μ w u i
      rw [hmul, h1]
      by_cases hi0 : i.val = 0
      · have he1 : i = ⟨0, by omega⟩ := Fin.ext hi0
        have he2 : (⟨m - 1 - i.val, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [he2, he1, Pi.single_eq_same, Pi.single_eq_same]
      · have hne1 : i ≠ ⟨0, by omega⟩ := fun h => hi0 (congrArg Fin.val h)
        have hne2 : (⟨m - 1 - i.val, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ :=
          fun h => hi0 (by have := congrArg Fin.val h; dsimp at this; omega)
        rw [Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hne1]
    let yStar : Fin m → ℝ := fun i => c * (u0 * u ⟨m - 1 - i.val, by omega⟩ - v0 * u i)
    have hHyStar : H.mulVec yStar = fun i =>
        c * (u0 * (Pi.single (⟨0, by omega⟩ : Fin m) (1 : ℝ) : Fin m → ℝ) i -
          v0 * (Pi.single (⟨m - 1, by omega⟩ : Fin m) (1 : ℝ) : Fin m → ℝ) i) := by
      have : yStar = c • (u0 • (fun i => u ⟨m - 1 - i.val, by omega⟩) - v0 • u) := by
        funext i; simp [yStar]
      rw [this, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hrev_u, hHu]
      funext i; simp
    have hlin : ∀ z : Fin m → ℝ, dotProduct z (H.mulVec yStar) = c * (u0 * z ⟨0, by omega⟩ - v0 * z ⟨m - 1, by omega⟩) := by
      intro z; rw [hHyStar]
      unfold dotProduct
      simp_rw [mul_sub, mul_left_comm (z _), Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h0 : ∑ x : Fin m, z x * (Pi.single (⟨0, by omega⟩ : Fin m) (1 : ℝ) : Fin m → ℝ) x = z ⟨0, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩] <;> simp +contextual [Pi.single_eq_of_ne]
      have h1 : ∑ x : Fin m, z x * (Pi.single (⟨m - 1, by omega⟩ : Fin m) (1 : ℝ) : Fin m → ℝ) x = z ⟨m - 1, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨m - 1, by omega⟩] <;> simp +contextual [Pi.single_eq_of_ne]
      rw [h0, h1]
    have hvalStar : (1 / 2 : ℝ) * dotProduct yStar (H.mulVec yStar) =
        (h / 2) * (u0 - v0) ^ 2 + (h * (ρ - 1) / 2) * (u0 ^ 2 + v0 ^ 2) := by
      rw [hlin yStar]
      have h0 : yStar ⟨0, by omega⟩ = c * (u0 * a - v0 * b) := by
        simp [yStar, a, b]
      have h1 : yStar ⟨m - 1, by omega⟩ = c * (u0 * b - v0 * a) := by
        simp [yStar, a, b]
      rw [h0, h1]
      have hc2 : c ^ 2 = h / b := Real.sq_sqrt (div_nonneg hh hb_pos.le)
      have : (1 / 2 : ℝ) * (c * (u0 * (c * (u0 * a - v0 * b)) - v0 * (c * (u0 * b - v0 * a)))) =
          c ^ 2 / 2 * (a * (u0 ^ 2 + v0 ^ 2) - 2 * b * u0 * v0) := by ring
      rw [this, hc2]; dsimp [ρ]; field_simp [hb_pos.ne']; ring
    have hpsd : ∀ z : Fin m → ℝ, 0 ≤ dotProduct z (H.mulVec z) := fun z => by
      simp only [H, dualHess, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      have h1 : 0 ≤ dotProduct z z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have h2 : 0 ≤ dotProduct z ((pathLap m).mulVec z) := by
        rw [pathLap, weightedPathLap_quad]; exact Finset.sum_nonneg fun _ _ => by positivity
      exact add_nonneg (mul_nonneg hμ.le h1) (mul_nonneg hw.le h2)
    have hquad_id : ∀ y : Fin m → ℝ,
        dotProduct (y - yStar) (H.mulVec (y - yStar)) =
          dotProduct y (H.mulVec y) - 2 * dotProduct y (H.mulVec yStar) + dotProduct yStar (H.mulVec yStar) := by
      intro y
      have hcross : dotProduct yStar (H.mulVec y) = dotProduct y (H.mulVec yStar) := by
        calc dotProduct yStar (H.mulVec y) = dotProduct (H.vecMul yStar) y := Matrix.dotProduct_mulVec yStar H y
          _ = dotProduct (H.mulVec yStar) y := by rw [← Matrix.mulVec_transpose, hH_symm]
          _ = dotProduct y (H.mulVec yStar) := dotProduct_comm _ _
      simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hcross]; ring
    exact ⟨fun y => by linarith [hpsd (y - yStar), hquad_id y, hlin y, hvalStar],
      by linarith [hlin yStar, hvalStar]⟩
  · -- lem:endpoint
    intro n L hn hL hκ2 hw_eq hm_eq
    set κ := L / μ
    set ϑ := min 1 (κ / Real.sqrt n)
    have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    have hκ_pos : 0 < κ := by linarith
    have hϑ_pos : 0 < ϑ := lt_min one_pos (div_pos hκ_pos hsqn_pos)
    have hϑ_le1 : ϑ ≤ 1 := min_le_left _ _
    have hϑ_le2 : ϑ ≤ κ / Real.sqrt n := min_le_right _ _
    have hr_eq : r = 16 * Real.sqrt n / κ := by
      dsimp [r, κ]; rw [hw_eq]; field_simp [hμ.ne', hL.ne', hsqn_pos.ne']
    have hϑr : ϑ * r ≤ 16 := by
      calc ϑ * r ≤ (κ / Real.sqrt n) * (16 * Real.sqrt n / κ) := by rw [hr_eq]; exact mul_le_mul_of_nonneg_right hϑ_le2 (by positivity)
        _ = 16 := by field_simp [hκ_pos.ne', hsqn_pos.ne']
    have hm_lb : (1 / 12 : ℝ) * Real.sqrt (κ / Real.sqrt n) ≤ (m - 1 : ℝ) := by
      set q := Real.sqrt (w / μ)
      have hq_eq : q = (1 / 4 : ℝ) * Real.sqrt (κ / Real.sqrt n) := by
        dsimp [q, κ]; rw [hw_eq, show L / (16 * Real.sqrt n) / μ = (1 / 16 : ℝ) * (L / μ / Real.sqrt n) by ring,
          Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 16 : ℝ) = 1 / 4 by
            rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hq_pos : 0 < q := Real.sqrt_pos.mpr (div_pos hw hμ)
      have hq3 : q / 3 ≤ (m - 1 : ℝ) := by
        rw [hm_eq]
        by_cases hlt3 : q < 3
        · have h2 : (2 : ℝ) ≤ (max 2 ⌊q⌋₊ : ℕ) := by exact_mod_cast le_max_left 2 ⌊q⌋₊
          linarith only [h2, hlt3]
        · push Not at hlt3
          have hfl : q - 1 < (⌊q⌋₊ : ℝ) := Nat.sub_one_lt_floor q
          have hle_m : (⌊q⌋₊ : ℝ) ≤ (max 2 ⌊q⌋₊ : ℕ) := by exact_mod_cast le_max_right 2 ⌊q⌋₊
          have hcast : ((max 2 ⌊q⌋₊ : ℕ) : ℝ) - 1 = ((max 2 ⌊q⌋₊ - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ max 2 ⌊q⌋₊)]; norm_num
          linarith
      rw [hq_eq] at hq3; linarith
    have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m)]; norm_num
    by_cases hm2 : m = 2
    · have hρ2 : u ⟨m - 1, by omega⟩ / u ⟨0, by omega⟩ = 1 + r := by
        have h0 : v ⟨0, by omega⟩ = Real.cosh (t / 2) := by simp [v]; ring_nf
        have h1 : v ⟨m - 1, by omega⟩ = Real.cosh (3 * (t / 2)) := by
          simp [v, hm2]; congr 1; ring
        have htri : Real.cosh (3 * (t / 2)) = Real.cosh (t / 2) * (2 * Real.cosh t - 1) := by
          have ha := Real.cosh_add (t / 2) t
          have hs := Real.cosh_sub (t / 2) t
          have he : t / 2 - t = -(t / 2) := by ring
          rw [show 3 * (t / 2) = t / 2 + t by ring, ha]
          rw [he, Real.cosh_neg] at hs
          linarith
        dsimp [u]; rw [div_div_div_cancel_right₀ (mul_pos hμ hS_pos).ne', h0, h1, htri, hcosh_t,
          mul_div_cancel_left₀ _ (Real.cosh_pos _).ne']
        ring
      have hb2 : (u ⟨0, by omega⟩)⁻¹ = μ * (r + 2) := by
        have hS2 : S = v ⟨0, by omega⟩ * (r + 2) := by
          have hfin : (Finset.univ : Finset (Fin m)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
            ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            have : i.val = 0 ∨ i.val = 1 := by omega
            rcases this with h | h <;> [left; right] <;> exact Fin.ext h
          have hne01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          dsimp [S]; rw [hfin, Finset.sum_pair hne01]
          have h1eq : (⟨1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (show 1 = m - 1 by omega)
          have h0 : v ⟨0, by omega⟩ = Real.cosh (t / 2) := by simp [v]; ring_nf
          have h1 : v ⟨m - 1, by omega⟩ = Real.cosh (t / 2) * (1 + r) := by
            have hv1 : v ⟨m - 1, by omega⟩ = Real.cosh (t / 2 + t) := by
              simp [v, hm2]; congr 1; ring
            have ha := Real.cosh_add (t / 2) t
            have hs := Real.cosh_sub (t / 2) t
            rw [show t / 2 - t = -(t / 2) by ring, Real.cosh_neg] at hs
            rw [hv1, ha, hcosh_t]
            rw [hcosh_t] at ha hs
            linarith only [hs]
          rw [h1eq, h0, h1]; ring
        dsimp [u]; rw [inv_div, hS2]; field_simp [(hv_pos ⟨0, by omega⟩).ne']
      have hμ_le : μ ≤ L / 2 := by
        have h2μ : 2 * μ ≤ L := (le_div_iff₀ hμ).mp hκ2
        linarith only [h2μ]
      refine ⟨by rw [hρ2]; linarith, by rw [hb2]; nlinarith, by linarith⟩
    · have hm3 : 3 ≤ m := by omega
      have hfl_eq : m = ⌊Real.sqrt (w / μ)⌋₊ := by
        rw [hm_eq] at hm3 ⊢; exact max_eq_right (by omega)
      have hm_le_q : (m : ℝ) ≤ Real.sqrt (w / μ) := by rw [hfl_eq]; exact Nat.floor_le (Real.sqrt_nonneg _)
      have ht_le : t ≤ Real.sqrt r := by
        have hch : Real.cosh t ≤ Real.cosh (Real.sqrt r) := by
          rw [hcosh_t]
          have := cosh_le_one_add_sq_of_nonneg (Real.sqrt r) (Real.sqrt_nonneg r)
          rwa [Real.sq_sqrt hr_pos.le] at this
        have := Real.cosh_le_cosh.mp hch
        rw [abs_of_nonneg ht_pos.le, abs_of_nonneg (Real.sqrt_nonneg r)] at this
        exact this
      have hmt : ((m - 1 : ℕ) + 1 / 2 : ℝ) * t ≤ 1 := by
        have h1 : ((m - 1 : ℕ) + 1 / 2 : ℝ) ≤ (m : ℝ) := by rw [hm_sub]; linarith
        have hprod : Real.sqrt (w / μ) * Real.sqrt r = 1 := by
          rw [← Real.sqrt_mul (div_nonneg hw.le hμ.le), show w / μ * r = 1 by dsimp [r]; field_simp [hμ.ne', hw.ne'], Real.sqrt_one]
        calc ((m - 1 : ℕ) + 1 / 2 : ℝ) * t ≤ (m : ℝ) * Real.sqrt r :=
              mul_le_mul h1 ht_le ht_pos.le (by positivity)
          _ ≤ Real.sqrt (w / μ) * Real.sqrt r := mul_le_mul_of_nonneg_right hm_le_q (Real.sqrt_nonneg r)
          _ = 1 := hprod
      have hρ_lt2 : u ⟨m - 1, by omega⟩ / u ⟨0, by omega⟩ < 2 := by
        dsimp [u]; rw [div_div_div_cancel_right₀ (mul_pos hμ hS_pos).ne']
        have hnum : v ⟨m - 1, by omega⟩ < 2 :=
          lt_of_le_of_lt (Real.cosh_le_cosh.mpr (by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg zero_le_one]; exact hmt)) cosh_one_lt_two
        have hden : 1 ≤ v ⟨0, by omega⟩ := Real.one_le_cosh _
        rw [div_lt_iff₀ (by linarith)]; linarith
      have hb_le2L : (u ⟨0, by omega⟩)⁻¹ ≤ 2 * L := by
        have hSle : S ≤ 2 * (m : ℝ) * v ⟨0, by omega⟩ := by
          calc S ≤ ∑ _i : Fin m, (2 * v ⟨0, by omega⟩) := Finset.sum_le_sum fun i _ => by
                have hvi : v i ≤ v ⟨m - 1, by omega⟩ := Real.cosh_le_cosh.mpr (by
                  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
                  have : (i.val : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i.val ≤ m - 1)
                  nlinarith)
                have hρ' := hρ_lt2
                dsimp [u] at hρ'
                rw [div_div_div_cancel_right₀ (mul_pos hμ hS_pos).ne', div_lt_iff₀ (hv_pos ⟨0, by omega⟩)] at hρ'
                linarith
            _ = 2 * (m : ℝ) * v ⟨0, by omega⟩ := by simp; ring
        have hinv_le : (u ⟨0, by omega⟩)⁻¹ ≤ 2 * μ * (m : ℝ) := by
          dsimp [u]; rw [inv_div, div_le_iff₀ (hv_pos ⟨0, by omega⟩)]; nlinarith
        have hμm : μ * (m : ℝ) ≤ L := by
          have h1 : μ * Real.sqrt (w / μ) = Real.sqrt (μ * w) := by
            conv_lhs => arg 1; rw [← Real.sqrt_sq hμ.le]
            rw [← Real.sqrt_mul (sq_nonneg μ),
              show μ ^ 2 * (w / μ) = μ * w by field_simp [hμ.ne']]
          have hμ_le : μ ≤ L := by have h2μ : 2 * μ ≤ L := (le_div_iff₀ hμ).mp hκ2; linarith only [h2μ, hμ]
          have h3 : w ≤ L := by
            have hsq1 : (1 : ℝ) ≤ Real.sqrt n := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
            rw [hw_eq]; exact div_le_self hL.le (by nlinarith)
          calc μ * (m : ℝ) ≤ μ * Real.sqrt (w / μ) := mul_le_mul_of_nonneg_left hm_le_q hμ.le
            _ = Real.sqrt (μ * w) := h1
            _ ≤ Real.sqrt (L ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = L := Real.sqrt_sq hL.le
        linarith
      refine ⟨by nlinarith, by nlinarith, by linarith⟩

/-! ### Part 4: Matching identity, strong concavity, elimination, and averaged `L`-smoothness -/

private lemma edgeMat_mul_self (m : ℕ) (k : Fin (m - 1)) :
    let e : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
      (if i.val = k.val then (1 : ℝ) else if i.val = k.val + 1 then -1 else 0) *
      (if j.val = k.val then (1 : ℝ) else if j.val = k.val + 1 then -1 else 0)
    e * e = (2 : ℝ) • e := by
  intro e
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, e, Matrix.of_apply]
  let a : Fin m := ⟨k.val, by omega⟩
  let b : Fin m := ⟨k.val + 1, by omega⟩
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  rw [Finset.sum_eq_add a b hab
    (fun r _ hr => by
      have h1 : r.val ≠ k.val := fun h => hr.1 (Fin.ext h)
      have h2 : r.val ≠ k.val + 1 := fun h => hr.2 (Fin.ext h)
      simp [h1, h2])
    (fun h => absurd (Finset.mem_univ a) h) (fun h => absurd (Finset.mem_univ b) h)]
  simp only [a, b, ↓reduceIte, show k.val + 1 ≠ k.val by omega]; ring

private lemma edgeMat_mul_disj (m : ℕ) (k1 k2 : Fin (m - 1))
    (hdisj : k1.val ≠ k2.val ∧ k1.val + 1 ≠ k2.val ∧ k2.val + 1 ≠ k1.val) :
    let e1 : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
      (if i.val = k1.val then (1 : ℝ) else if i.val = k1.val + 1 then -1 else 0) *
      (if j.val = k1.val then (1 : ℝ) else if j.val = k1.val + 1 then -1 else 0)
    let e2 : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
      (if i.val = k2.val then (1 : ℝ) else if i.val = k2.val + 1 then -1 else 0) *
      (if j.val = k2.val then (1 : ℝ) else if j.val = k2.val + 1 then -1 else 0)
    e1 * e2 = 0 := by
  intro e1 e2
  ext i j
  simp only [Matrix.mul_apply, Matrix.zero_apply, e1, e2, Matrix.of_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases h1 : r.val = k1.val
  · simp [h1, show k1.val ≠ k2.val by omega, show k1.val ≠ k2.val + 1 by omega]
  · by_cases h2 : r.val = k1.val + 1
    · simp [h2, show k1.val ≠ k2.val by omega, show k1.val + 1 ≠ k2.val by omega]
    · simp [h1, h2]

private lemma part4_matching (m n : ℕ) (hm : 2 ≤ m) (_hn : 2 ≤ n)
    (owner : Fin (m - 1) → Fin n) (hval : validOwner m n owner) :
    (∀ i : Fin n,
      ownerLap m n owner i * ownerLap m n owner i = (2 : ℝ) • ownerLap m n owner i) ∧
    (∀ (i : Fin n) (v : Fin m → ℝ),
      0 ≤ dotProduct v ((ownerLap m n owner i).mulVec v) ∧
      dotProduct v ((ownerLap m n owner i).mulVec v) ≤ 2 * dotProduct v v) ∧
    (∀ v : Fin m → ℝ,
      dotProduct ((pathLap m).mulVec v) ((pathLap m).mulVec v) ≤ 16 * dotProduct v v) := by
  have hsq : ∀ i : Fin n,
      ownerLap m n owner i * ownerLap m n owner i = (2 : ℝ) • ownerLap m n owner i := by
    intro i
    rw [ownerLap, weightedPathLap, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.smul_sum]
    have hsum : ∀ k1 : Fin (m - 1),
        (∑ k2 : Fin (m - 1),
          (Matrix.of fun r s : Fin m => (if owner k1 = i then (1 : ℝ) else 0) *
            (if r.val = k1.val then 1 else if r.val = k1.val + 1 then -1 else 0) *
            (if s.val = k1.val then 1 else if s.val = k1.val + 1 then -1 else 0)) *
          (Matrix.of fun r s : Fin m => (if owner k2 = i then (1 : ℝ) else 0) *
            (if r.val = k2.val then 1 else if r.val = k2.val + 1 then -1 else 0) *
            (if s.val = k2.val then 1 else if s.val = k2.val + 1 then -1 else 0))) =
        (2 : ℝ) • Matrix.of fun r s : Fin m => (if owner k1 = i then (1 : ℝ) else 0) *
          (if r.val = k1.val then 1 else if r.val = k1.val + 1 then -1 else 0) *
          (if s.val = k1.val then 1 else if s.val = k1.val + 1 then -1 else 0) := by
      intro k1
      by_cases h1 : owner k1 = i
      · rw [Finset.sum_eq_single k1]
        · have he := edgeMat_mul_self m k1
          simp only [h1, ↓reduceIte, one_mul] at he ⊢
          exact he
        · intro k2 _ hk2
          by_cases h2 : owner k2 = i
          · have hne : k1.val ≠ k2.val := fun h => hk2 (Fin.ext h.symm)
            have hne1 : k1.val + 1 ≠ k2.val := fun h => by
              have hlt : k1.val + 1 < m - 1 := by omega
              have hneq := hval k1 hlt
              have hk2eq : k2 = ⟨k1.val + 1, hlt⟩ := Fin.ext h.symm
              rw [hk2eq] at h2; exact hneq (h2.trans h1.symm)
            have hne2 : k2.val + 1 ≠ k1.val := fun h => by
              have hlt : k2.val + 1 < m - 1 := by omega
              have hneq := hval k2 hlt
              have hk1eq : k1 = ⟨k2.val + 1, hlt⟩ := Fin.ext h.symm
              rw [hk1eq] at h1; exact hneq (h1.trans h2.symm)
            simp only [h1, h2, ↓reduceIte, one_mul]
            exact edgeMat_mul_disj m k1 k2 ⟨hne, hne1, hne2⟩
          · have : (Matrix.of fun r s : Fin m => (if owner k1 = i then (1 : ℝ) else 0) *
                (if r.val = k1.val then 1 else if r.val = k1.val + 1 then -1 else 0) *
                (if s.val = k1.val then 1 else if s.val = k1.val + 1 then -1 else 0)) *
              (Matrix.of fun r s : Fin m => (if owner k2 = i then (1 : ℝ) else 0) *
                (if r.val = k2.val then 1 else if r.val = k2.val + 1 then -1 else 0) *
                (if s.val = k2.val then 1 else if s.val = k2.val + 1 then -1 else 0)) = 0 := by
              ext r s; simp [h2, Matrix.mul_apply]
            exact this
        · intro h; exact absurd (Finset.mem_univ k1) h
      · ext r s
        simp [h1, Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply]
    exact Finset.sum_congr rfl fun k1 _ => hsum k1
  refine ⟨hsq, ?_, ?_⟩
  · intro i v
    have hnn : 0 ≤ dotProduct v ((ownerLap m n owner i).mulVec v) := by
      rw [ownerLap, weightedPathLap_quad]
      exact Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
    have hnorm : dotProduct ((ownerLap m n owner i).mulVec v) ((ownerLap m n owner i).mulVec v) =
        2 * dotProduct v ((ownerLap m n owner i).mulVec v) := by
      calc dotProduct ((ownerLap m n owner i).mulVec v) ((ownerLap m n owner i).mulVec v)
          = dotProduct v (((ownerLap m n owner i).transpose * ownerLap m n owner i).mulVec v) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
        _ = dotProduct v (((2 : ℝ) • ownerLap m n owner i).mulVec v) := by
              rw [show (ownerLap m n owner i).transpose = ownerLap m n owner i from (weightedPathLap_symm m _).eq, hsq i]
        _ = 2 * dotProduct v ((ownerLap m n owner i).mulVec v) := by
              rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hcs : (dotProduct v ((ownerLap m n owner i).mulVec v)) ^ 2 ≤
        dotProduct v v * dotProduct ((ownerLap m n owner i).mulVec v) ((ownerLap m n owner i).mulVec v) := by
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v ((ownerLap m n owner i).mulVec v)
    have hv_nn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact ⟨hnn, by nlinarith⟩
  · intro v
    have hrow : ∀ i : Fin m, ((pathLap m).mulVec v i) ^ 2 ≤
        2 * (if h : i.val < m - 1 then (v i - v ⟨i.val + 1, by omega⟩) ^ 2 else 0) +
        2 * (if h : 0 < i.val then (v i - v ⟨i.val - 1, by omega⟩) ^ 2 else 0) := by
      intro i; rw [pathLap, weightedPathLap_mulVec]
      simp only [one_mul]
      set a := if h : i.val < m - 1 then v i - v ⟨i.val + 1, by omega⟩ else 0
      set b := if h : 0 < i.val then v i - v ⟨i.val - 1, by omega⟩ else 0
      have ha2 : a ^ 2 = if h : i.val < m - 1 then (v i - v ⟨i.val + 1, by omega⟩) ^ 2 else 0 := by
        dsimp [a]; split_ifs <;> ring
      have hb2 : b ^ 2 = if h : 0 < i.val then (v i - v ⟨i.val - 1, by omega⟩) ^ 2 else 0 := by
        dsimp [b]; split_ifs <;> ring
      nlinarith [sq_nonneg (a - b), ha2, hb2]
    have hsum_dp : dotProduct v v = ∑ i : Fin m, (v i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    have hsum1 : ∑ i : Fin m, (if h : i.val < m - 1 then (v i - v ⟨i.val + 1, by omega⟩) ^ 2 else 0) ≤
        4 * dotProduct v v := by
      have hsub : ∀ i : Fin m, (if h : i.val < m - 1 then (v i - v ⟨i.val + 1, by omega⟩) ^ 2 else 0) ≤
          2 * (v i) ^ 2 + (if h : i.val < m - 1 then 2 * (v ⟨i.val + 1, by omega⟩) ^ 2 else 0) := fun i => by
        split_ifs
        · nlinarith [sq_nonneg (v i + v ⟨i.val + 1, by omega⟩)]
        · positivity
      have hshift : ∑ i : Fin m, (if h : i.val < m - 1 then (v ⟨i.val + 1, by omega⟩) ^ 2 else 0) ≤
          dotProduct v v := by
        rw [hsum_dp]
        cases m with
        | zero => simp
        | succ k =>
            rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
            simp only [Fin.val_last, Nat.add_sub_cancel, lt_self_iff_false, dite_false, add_zero,
              Fin.val_castSucc, Fin.is_lt, dite_true]
            have : ∑ j : Fin k, (v ⟨j.val + 1, by omega⟩) ^ 2 = ∑ j : Fin k, (v j.succ) ^ 2 := rfl
            rw [this]; linarith [sq_nonneg (v 0)]
      calc _ ≤ ∑ i : Fin m, (2 * (v i) ^ 2 + if h : i.val < m - 1 then 2 * (v ⟨i.val + 1, by omega⟩) ^ 2 else 0) :=
            Finset.sum_le_sum fun i _ => hsub i
        _ = 2 * dotProduct v v + 2 * ∑ i : Fin m, (if h : i.val < m - 1 then (v ⟨i.val + 1, by omega⟩) ^ 2 else 0) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_dp]
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        _ ≤ 4 * dotProduct v v := by linarith
    have hsum2 : ∑ i : Fin m, (if h : 0 < i.val then (v i - v ⟨i.val - 1, by omega⟩) ^ 2 else 0) ≤
        4 * dotProduct v v := by
      have hsub : ∀ i : Fin m, (if h : 0 < i.val then (v i - v ⟨i.val - 1, by omega⟩) ^ 2 else 0) ≤
          2 * (v i) ^ 2 + (if h : 0 < i.val then 2 * (v ⟨i.val - 1, by omega⟩) ^ 2 else 0) := fun i => by
        split_ifs
        · nlinarith [sq_nonneg (v i + v ⟨i.val - 1, by omega⟩)]
        · positivity
      have hshift : ∑ i : Fin m, (if h : 0 < i.val then (v ⟨i.val - 1, by omega⟩) ^ 2 else 0) ≤
          dotProduct v v := by
        rw [hsum_dp]
        cases m with
        | zero => simp
        | succ k =>
            let f : Fin (k + 1) → ℝ := fun i => if h : 0 < i.val then (v ⟨i.val - 1, by omega⟩) ^ 2 else 0
            change ∑ i : Fin (k + 1), f i ≤ ∑ j : Fin (k + 1), (v j) ^ 2
            rw [Fin.sum_univ_succ (f := f), Fin.sum_univ_castSucc]
            have h0 : f 0 = 0 := by dsimp [f]
            have hred : ∑ j : Fin k, f j.succ = ∑ j : Fin k, (v j.castSucc) ^ 2 :=
              Finset.sum_congr rfl fun j _ => by
                simp only [f, Fin.val_succ, Nat.succ_pos, dite_true, Nat.add_sub_cancel]; rfl
            rw [h0, zero_add, hred]
            linarith [sq_nonneg (v (Fin.last k))]
      calc _ ≤ ∑ i : Fin m, (2 * (v i) ^ 2 + if h : 0 < i.val then 2 * (v ⟨i.val - 1, by omega⟩) ^ 2 else 0) :=
            Finset.sum_le_sum fun i _ => hsub i
        _ = 2 * dotProduct v v + 2 * ∑ i : Fin m, (if h : 0 < i.val then (v ⟨i.val - 1, by omega⟩) ^ 2 else 0) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_dp]
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        _ ≤ 4 * dotProduct v v := by linarith
    have htot := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hrow i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at htot
    have hlhs : dotProduct ((pathLap m).mulVec v) ((pathLap m).mulVec v) =
        ∑ i : Fin m, ((pathLap m).mulVec v i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    linarith

/-! ### Part 4b: Averaged `L`-smoothness, strong concavity, and elimination -/

private lemma avg_tri (n : ℕ) (hn : 0 < n) (A B : Fin n → ℝ) (ca cb : ℝ)
    (hca : 0 ≤ ca) (hcb : 0 ≤ cb)
    (hA : ((1 : ℝ) / n) * ∑ i, (A i) ^ 2 ≤ ca ^ 2)
    (hB : ((1 : ℝ) / n) * ∑ i, (B i) ^ 2 ≤ cb ^ 2) :
    ((1 : ℝ) / n) * ∑ i, (A i + B i) ^ 2 ≤ (ca + cb) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A B
  have h1 : ∑ i, (A i) ^ 2 ≤ n * ca ^ 2 := by rw [one_div, inv_mul_le_iff₀ hn_pos] at hA; exact hA
  have h2 : ∑ i, (B i) ^ 2 ≤ n * cb ^ 2 := by rw [one_div, inv_mul_le_iff₀ hn_pos] at hB; exact hB
  have hprod : ∑ i, A i * B i ≤ n * ca * cb := by
    have hsq : (∑ i, A i * B i) ^ 2 ≤ (n * ca * cb) ^ 2 := by
      have hm := mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      calc (∑ i, A i * B i) ^ 2 ≤ (∑ i, (A i) ^ 2) * (∑ i, (B i) ^ 2) := hcs
        _ ≤ ((n : ℝ) * ca ^ 2) * ((n : ℝ) * cb ^ 2) := hm
        _ = ((n : ℝ) * ca * cb) ^ 2 := by ring
    have hnn : 0 ≤ (n : ℝ) * ca * cb := mul_nonneg (mul_nonneg hn_pos.le hca) hcb
    have hprod_f : 0 ≤ ((n : ℝ) * ca * cb - ∑ i, A i * B i) * ((n : ℝ) * ca * cb + ∑ i, A i * B i) := by
      have hfac : ((n : ℝ) * ca * cb - ∑ i, A i * B i) * ((n : ℝ) * ca * cb + ∑ i, A i * B i) =
          ((n : ℝ) * ca * cb) ^ 2 - (∑ i, A i * B i) ^ 2 := by ring
      linarith only [hsq, hfac]
    by_cases h0 : (n : ℝ) * ca * cb + ∑ i, A i * B i ≤ 0
    · linarith only [hnn, h0]
    · exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hprod_f (lt_of_not_ge h0))
  have hexp : ∑ i, (A i + B i) ^ 2 = ∑ i, (A i) ^ 2 + 2 * ∑ i, A i * B i + ∑ i, (B i) ^ 2 := by
    simp_rw [add_sq]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    congr 2; exact Finset.sum_congr rfl fun i _ => by ring
  rw [one_div, inv_mul_le_iff₀ hn_pos, hexp]
  linarith only [h1, h2, hprod]

private lemma prod_norm_add (d m : ℕ) (u1 u2 : Fin (d + 1) → ℝ) (v1 v2 : Fin d → Fin m → ℝ) :
    Real.sqrt (sqNormProd d m (fun j => u1 j + u2 j) (fun j r => v1 j r + v2 j r)) ≤
      Real.sqrt (sqNormProd d m u1 v1) + Real.sqrt (sqNormProd d m u2 v2) := by
  have hnn1 : 0 ≤ sqNormProd d m u1 v1 := by unfold sqNormProd; positivity
  have hnn2 : 0 ≤ sqNormProd d m u2 v2 := by unfold sqNormProd; positivity
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  apply Real.sqrt_le_sqrt
  have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u1 u2
  have hcs2 : (∑ j : Fin d, ∑ r : Fin m, v1 j r * v2 j r) ^ 2 ≤
      (∑ j : Fin d, ∑ r : Fin m, (v1 j r) ^ 2) * (∑ j : Fin d, ∑ r : Fin m, (v2 j r) ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin m))
      (fun p => v1 p.1 p.2) (fun p => v2 p.1 p.2)
    simpa [Fintype.sum_prod_type] using this
  set a1 := ∑ j, (u1 j) ^ 2; set a2 := ∑ j, (u2 j) ^ 2
  set b1 := ∑ j, ∑ r, (v1 j r) ^ 2; set b2 := ∑ j, ∑ r, (v2 j r) ^ 2
  set c1 := ∑ j, u1 j * u2 j; set c2 := ∑ j, ∑ r, v1 j r * v2 j r
  have hexp : sqNormProd d m (fun j => u1 j + u2 j) (fun j r => v1 j r + v2 j r) =
      (a1 + b1) + (a2 + b2) + 2 * (c1 + c2) := by
    unfold sqNormProd
    simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [a1, a2, b1, b2, c1, c2]; ring
  have ha1 : 0 ≤ a1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha2 : 0 ≤ a2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb1 : 0 ≤ b1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb2 : 0 ≤ b2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1_nn : 0 ≤ a1 + b1 := add_nonneg ha1 hb1
  have h2_nn : 0 ≤ a2 + b2 := add_nonneg ha2 hb2
  have hc_le : c1 + c2 ≤ Real.sqrt (a1 + b1) * Real.sqrt (a2 + b2) := by
    have hsq : (c1 + c2) ^ 2 ≤ (a1 + b1) * (a2 + b2) := by
      have hcross2 : (2 * c1 * c2) ^ 2 ≤ (a1 * b2 + a2 * b1) ^ 2 := by
        have hm := mul_le_mul hcs1 hcs2 (sq_nonneg c2) (mul_nonneg ha1 ha2)
        have h4 : 4 * (c1 ^ 2 * c2 ^ 2) ≤ 4 * (a1 * b2 * (a2 * b1)) := by linarith only [hm]
        have hsq' : 0 ≤ (a1 * b2 - a2 * b1) ^ 2 := sq_nonneg _
        nlinarith only [h4, hsq']
      have hcross : 2 * c1 * c2 ≤ a1 * b2 + a2 * b1 := by
        have hsum_nn : 0 ≤ a1 * b2 + a2 * b1 := by positivity
        have hfac : 0 ≤ (a1 * b2 + a2 * b1 - 2 * c1 * c2) * (a1 * b2 + a2 * b1 + 2 * c1 * c2) := by
          have : (a1 * b2 + a2 * b1 - 2 * c1 * c2) * (a1 * b2 + a2 * b1 + 2 * c1 * c2) =
              (a1 * b2 + a2 * b1) ^ 2 - (2 * c1 * c2) ^ 2 := by ring
          linarith only [hcross2, this]
        by_cases h0 : a1 * b2 + a2 * b1 + 2 * c1 * c2 ≤ 0
        · linarith only [hsum_nn, h0]
        · exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hfac (lt_of_not_ge h0))
      nlinarith only [hcs1, hcs2, hcross]
    have := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul h1_nn] at this
    exact le_trans (le_abs_self _) (by rwa [← Real.sqrt_sq_eq_abs])
  rw [hexp]
  change a1 + b1 + (a2 + b2) + 2 * (c1 + c2) ≤
    (Real.sqrt (a1 + b1) + Real.sqrt (a2 + b2)) ^ 2
  rw [add_sq, Real.sq_sqrt h1_nn, Real.sq_sqrt h2_nn]; linarith only [hc_le]

set_option maxHeartbeats 600000 in
private lemma part4_instance (n d m : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (_hd : 1 ≤ d)
    (L μ : ℝ) (hL : 0 < L) (hμ : 0 < μ) (hκ2 : 2 ≤ L / μ)
    (hm_eq : m = max 2 ⌊Real.sqrt (L / (16 * Real.sqrt n) / μ)⌋₊)
    (σ : Fin d → Fin (m - 1) → Fin n) (hσ : ∀ j, validOwner m n (σ j)) :
    let w := L / (16 * Real.sqrt n)
    let κ := L / μ
    let ϑ := min 1 (κ / Real.sqrt n)
    let h := (L / 2000) * ϑ
    let H := dualHess m μ w
    ∃ (u : Fin m → ℝ),
      H.mulVec u = Pi.single ⟨m - 1, by omega⟩ 1 ∧
      let b := u ⟨0, by omega⟩
      let ρ := u ⟨m - 1, by omega⟩ / b
      let c := Real.sqrt (h / b)
      (∀ (x : Fin (d + 1) → ℝ) (y : Fin d → Fin m → ℝ),
        primalG d h ρ x +
          (∑ j : Fin d, ∑ r : Fin m, couplingB d m c x j r * y j r) -
          (1 / 2 : ℝ) * ∑ j : Fin d, dotProduct (y j) (H.mulVec (y j)) ≤
        h * baseChain d x) ∧
      (∀ x : Fin (d + 1) → ℝ,
        let yStar : Fin d → Fin m → ℝ := fun j r =>
          c * (x j.castSucc * u ⟨m - 1 - r.val, by omega⟩ - x j.succ * u r)
        primalG d h ρ x +
          (∑ j : Fin d, ∑ r : Fin m, couplingB d m c x j r * yStar j r) -
          (1 / 2 : ℝ) * ∑ j : Fin d, dotProduct (yStar j) (H.mulVec (yStar j)) =
        h * baseChain d x) ∧
      (∀ (i : Fin n) (y : Fin d → Fin m → ℝ),
        μ * ∑ j : Fin d, dotProduct (y j) (y j) ≤
          ∑ j : Fin d, dotProduct (y j) (dualKi d m n μ w σ i y j)) ∧
      (∀ (x x' : Fin (d + 1) → ℝ) (y y' : Fin d → Fin m → ℝ),
        ((1 : ℝ) / n) * ∑ i : Fin n,
          sqNormProd d m
            (fun j => (primalGGrad d h ρ x j - primalGGrad d h ρ x' j) +
              (couplingBT d m c (fun j' r => y j' r - y' j' r) j))
            (fun j r => couplingB d m c (fun j' => x j' - x' j') j r -
              dualKi d m n μ w σ i (fun j' r' => y j' r' - y' j' r') j r) ≤
        L ^ 2 * sqNormProd d m (fun j => x j - x' j) (fun j r => y j r - y' j r)) := by
  intro w κ ϑ h H
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hw_pos : 0 < w := by dsimp [w]; positivity
  obtain ⟨u, hHu, hu_pos, hρ1, hbridge, hend⟩ := part3_dualPath m hm μ w hμ hw_pos
  obtain ⟨hϑρ, hϑb, _⟩ := hend n L hn hL hκ2 rfl hm_eq
  refine ⟨u, hHu, ?_, ?_, ?_, ?_⟩
  · -- Elimination upper bound
    intro x y
    set b := u ⟨0, by omega⟩; set ρ := u ⟨m - 1, by omega⟩ / b; set c := Real.sqrt (h / b)
    have hϑ_nn : 0 ≤ ϑ := le_min zero_le_one (div_nonneg (div_pos hL hμ).le hsqn_pos.le)
    have hh_nn : 0 ≤ h := by dsimp [h]; positivity
    have hterm : ∀ j : Fin d,
        (∑ r : Fin m, couplingB d m c x j r * y j r) - (1 / 2 : ℝ) * dotProduct (y j) (H.mulVec (y j)) ≤
        (h / 2) * (x j.castSucc - x j.succ) ^ 2 + (h * (ρ - 1) / 2) * ((x j.castSucc) ^ 2 + (x j.succ) ^ 2) := by
      intro j
      have hcoup : ∑ r : Fin m, couplingB d m c x j r * y j r =
          c * (x j.castSucc * y j ⟨0, by omega⟩ - x j.succ * y j ⟨m - 1, by omega⟩) := by
        simp only [couplingB, sub_mul, Finset.sum_sub_distrib]
        have h0 : ∑ r : Fin m, (if r.val = 0 then c * x j.castSucc else 0) * y j r =
            c * x j.castSucc * y j ⟨0, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩] <;> simp +contextual [Fin.ext_iff]
        have h1 : ∑ r : Fin m, (if r.val = m - 1 then c * x j.succ else 0) * y j r =
            c * x j.succ * y j ⟨m - 1, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨m - 1, by omega⟩] <;> simp +contextual [Fin.ext_iff]
        rw [h0, h1]; ring
      rw [hcoup]; exact (hbridge h (x j.castSucc) (x j.succ) hh_nn).1 (y j)
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => hterm j
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    unfold primalG baseChain; linarith
  · -- Elimination equality at yStar
    intro x yStar
    set b := u ⟨0, by omega⟩; set ρ := u ⟨m - 1, by omega⟩ / b; set c := Real.sqrt (h / b)
    have hϑ_nn : 0 ≤ ϑ := le_min zero_le_one (div_nonneg (div_pos hL hμ).le hsqn_pos.le)
    have hh_nn : 0 ≤ h := by dsimp [h]; positivity
    have hterm : ∀ j : Fin d,
        (∑ r : Fin m, couplingB d m c x j r * yStar j r) - (1 / 2 : ℝ) * dotProduct (yStar j) (H.mulVec (yStar j)) =
        (h / 2) * (x j.castSucc - x j.succ) ^ 2 + (h * (ρ - 1) / 2) * ((x j.castSucc) ^ 2 + (x j.succ) ^ 2) := by
      intro j
      have hcoup : ∑ r : Fin m, couplingB d m c x j r * yStar j r =
          c * (x j.castSucc * yStar j ⟨0, by omega⟩ - x j.succ * yStar j ⟨m - 1, by omega⟩) := by
        simp only [couplingB, sub_mul, Finset.sum_sub_distrib]
        have h0 : ∑ r : Fin m, (if r.val = 0 then c * x j.castSucc else 0) * yStar j r =
            c * x j.castSucc * yStar j ⟨0, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩] <;> simp +contextual [Fin.ext_iff]
        have h1 : ∑ r : Fin m, (if r.val = m - 1 then c * x j.succ else 0) * yStar j r =
            c * x j.succ * yStar j ⟨m - 1, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨m - 1, by omega⟩] <;> simp +contextual [Fin.ext_iff]
        rw [h0, h1]; ring
      rw [hcoup]; exact (hbridge h (x j.castSucc) (x j.succ) hh_nn).2
    have hsum : (∑ j : Fin d, ∑ r : Fin m, couplingB d m c x j r * yStar j r) -
        (1 / 2 : ℝ) * ∑ j : Fin d, dotProduct (yStar j) (H.mulVec (yStar j)) =
        (h / 2) * ∑ j : Fin d, (x j.castSucc - x j.succ) ^ 2 +
        (h * (ρ - 1) / 2) * ∑ j : Fin d, ((x j.castSucc) ^ 2 + (x j.succ) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hterm j
    unfold primalG baseChain; linarith
  · -- Componentwise μ-strong concavity
    intro i y
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [dualKi, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hnn := ((part4_matching m n hm hn (σ j) (hσ j)).2.1 i (y j)).1
    have : 0 ≤ (n : ℝ) * w * dotProduct (y j) ((ownerLap m n (σ j) i).mulVec (y j)) := by positivity
    linarith
  · -- Global averaged L-smoothness
    intro x x' y y'
    set b := u ⟨0, by omega⟩; set ρ := u ⟨m - 1, by omega⟩ / b; set c := Real.sqrt (h / b)
    set dx : Fin (d + 1) → ℝ := fun j => x j - x' j
    set dy : Fin d → Fin m → ℝ := fun j r => y j r - y' j r
    set nx2 : ℝ := ∑ j : Fin (d + 1), (dx j) ^ 2
    set ny2 : ℝ := ∑ j : Fin d, ∑ r : Fin m, (dy j r) ^ 2
    have hnx_nn : 0 ≤ nx2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hny_nn : 0 ≤ ny2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hϑ_nn : 0 ≤ ϑ := le_min zero_le_one (div_nonneg (div_pos hL hμ).le hsqn_pos.le)
    have hϑ_le1 : ϑ ≤ 1 := min_le_left _ _
    have hh_nn : 0 ≤ h := by dsimp [h]; positivity
    have hlip_g : ∑ j : Fin (d + 1), (primalGGrad d h ρ x j - primalGGrad d h ρ x' j) ^ 2 ≤
        (L / 5) ^ 2 * nx2 := by
      have hg_lip : h * (361 + 2 * (ρ - 1)) ≤ L / 5 := by dsimp [h]; nlinarith
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hcoord : |primalGGrad d h ρ x j - primalGGrad d h ρ x' j| ≤ h * (361 + 2 * (ρ - 1)) * |dx j| := by
        have hp : |potentialDeriv (x j) - potentialDeriv (x' j)| ≤ 360 * |dx j| := potentialDeriv_lipschitz _ _
        have h1 : |if j.val = 0 then dx j else 0| ≤ |dx j| := by split_ifs <;> simp
        have h2 : |if j.val < d then potentialDeriv (x j) - potentialDeriv (x' j) else 0| ≤ 360 * |dx j| := by
          split_ifs
          · exact hp
          · simp
        have h3 : |(if j.val < d then dx j else 0) + (if 0 < j.val then dx j else 0)| ≤ 2 * |dx j| := by
          have ht := abs_add_le (if j.val < d then dx j else 0) (if 0 < j.val then dx j else 0)
          have ha : |if j.val < d then dx j else 0| ≤ |dx j| := by split_ifs <;> simp
          have hb : |if 0 < j.val then dx j else 0| ≤ |dx j| := by split_ifs <;> simp
          linarith
        have heq : primalGGrad d h ρ x j - primalGGrad d h ρ x' j =
            h * ((if j.val = 0 then dx j else 0) +
              (if j.val < d then potentialDeriv (x j) - potentialDeriv (x' j) else 0)) -
            h * (ρ - 1) * ((if j.val < d then dx j else 0) + (if 0 < j.val then dx j else 0)) := by
          simp only [primalGGrad, dx]; split_ifs <;> ring
        have hpr : 0 ≤ h * (ρ - 1) := mul_nonneg hh_nn (by linarith)
        calc |primalGGrad d h ρ x j - primalGGrad d h ρ x' j|
            ≤ h * |(if j.val = 0 then dx j else 0) +
                (if j.val < d then potentialDeriv (x j) - potentialDeriv (x' j) else 0)| +
              h * (ρ - 1) * |(if j.val < d then dx j else 0) + (if 0 < j.val then dx j else 0)| := by
                rw [heq]
                calc _ ≤ |h * ((if j.val = 0 then dx j else 0) +
                      (if j.val < d then potentialDeriv (x j) - potentialDeriv (x' j) else 0))| +
                    |h * (ρ - 1) * ((if j.val < d then dx j else 0) + (if 0 < j.val then dx j else 0))| := abs_sub _ _
                  _ = _ := by rw [abs_mul, abs_of_nonneg hh_nn, abs_mul, abs_of_nonneg hpr]
          _ ≤ h * (|dx j| + 360 * |dx j|) + h * (ρ - 1) * (2 * |dx j|) := by
              have ht := abs_add_le (if j.val = 0 then dx j else 0)
                (if j.val < d then potentialDeriv (x j) - potentialDeriv (x' j) else 0)
              nlinarith
          _ = h * (361 + 2 * (ρ - 1)) * |dx j| := by ring
      have hsq1 : (primalGGrad d h ρ x j - primalGGrad d h ρ x' j) ^ 2 ≤ (L / 5 * |dx j|) ^ 2 := by
        rw [← sq_abs (primalGGrad d h ρ x j - primalGGrad d h ρ x' j)]
        have hle' : |primalGGrad d h ρ x j - primalGGrad d h ρ x' j| ≤ L / 5 * |dx j| :=
          le_trans hcoord (mul_le_mul_of_nonneg_right hg_lip (abs_nonneg _))
        nlinarith [abs_nonneg (primalGGrad d h ρ x j - primalGGrad d h ρ x' j), abs_nonneg (dx j)]
      rw [mul_pow, sq_abs] at hsq1; exact hsq1
    have hc2_le : 2 * c ^ 2 ≤ (L / 10) ^ 2 := by
      have hc2 : c ^ 2 = h / b := Real.sq_sqrt (div_nonneg hh_nn (hu_pos ⟨0, by omega⟩).le)
      rw [hc2, show h / b = (L / 2000) * (ϑ * b⁻¹) by dsimp [h]; ring]
      nlinarith
    have hB_norm : ∑ j : Fin d, ∑ r : Fin m, (couplingB d m c dx j r) ^ 2 ≤ (L / 10) ^ 2 * nx2 := by
      have h0m : (0 : ℕ) ≠ m - 1 := by omega
      have h1 : ∀ j : Fin d, ∑ r : Fin m, (couplingB d m c dx j r) ^ 2 =
          c ^ 2 * ((dx j.castSucc) ^ 2 + (dx j.succ) ^ 2) := fun j => by
        let a : Fin m := ⟨0, by omega⟩; let bm : Fin m := ⟨m - 1, by omega⟩
        have hab : a ≠ bm := fun he => h0m (congrArg Fin.val he)
        rw [Finset.sum_eq_add a bm hab
          (fun r _ hr => by simp [couplingB, show r.val ≠ 0 from fun h => hr.1 (Fin.ext h),
            show r.val ≠ m - 1 from fun h => hr.2 (Fin.ext h)])
          (fun h => absurd (Finset.mem_univ a) h) (fun h => absurd (Finset.mem_univ bm) h)]
        simp [couplingB, a, bm, h0m, h0m.symm]; ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hs1 : ∑ j : Fin d, (dx j.castSucc) ^ 2 ≤ nx2 := by
        dsimp [nx2]; rw [Fin.sum_univ_castSucc]; linarith [sq_nonneg (dx (Fin.last d))]
      have hs2 : ∑ j : Fin d, (dx j.succ) ^ 2 ≤ nx2 := by
        dsimp [nx2]; rw [Fin.sum_univ_succ]; linarith [sq_nonneg (dx 0)]
      nlinarith
    have hBT_norm : ∑ i : Fin (d + 1), (couplingBT d m c dy i) ^ 2 ≤ (L / 10) ^ 2 * ny2 := by
      have h1 : ∀ i : Fin (d + 1), (couplingBT d m c dy i) ^ 2 ≤
          2 * c ^ 2 * ((if hi : i.val < d then (dy ⟨i.val, hi⟩ ⟨0, by omega⟩) ^ 2 else 0) +
            (if hi : 0 < i.val then (dy ⟨i.val - 1, by omega⟩ ⟨m - 1, by omega⟩) ^ 2 else 0)) := fun i => by
        have hm0 : 0 < m := by omega
        simp only [couplingBT, hm0, and_true]
        set a := if hi : i.val < d then c * dy ⟨i.val, hi⟩ ⟨0, hm0⟩ else 0
        set bv := if hi : 0 < i.val then c * dy ⟨i.val - 1, by omega⟩ ⟨m - 1, by omega⟩ else 0
        have ha2 : a ^ 2 = c ^ 2 * (if hi : i.val < d then (dy ⟨i.val, hi⟩ ⟨0, hm0⟩) ^ 2 else 0) := by
          dsimp [a]; split_ifs <;> ring
        have hb2 : bv ^ 2 = c ^ 2 * (if hi : 0 < i.val then (dy ⟨i.val - 1, by omega⟩ ⟨m - 1, by omega⟩) ^ 2 else 0) := by
          dsimp [bv]; split_ifs <;> ring
        nlinarith [sq_nonneg (a + bv)]
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin (d + 1)))) => h1 i
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
      have s1 : ∑ i : Fin (d + 1), (if hi : i.val < d then (dy ⟨i.val, hi⟩ ⟨0, by omega⟩) ^ 2 else 0) =
          ∑ j : Fin d, (dy j ⟨0, by omega⟩) ^ 2 := by rw [Fin.sum_univ_castSucc]; simp [Fin.is_lt]
      have s2 : ∑ i : Fin (d + 1), (if hi : 0 < i.val then (dy ⟨i.val - 1, by omega⟩ ⟨m - 1, by omega⟩) ^ 2 else 0) =
          ∑ j : Fin d, (dy j ⟨m - 1, by omega⟩) ^ 2 := by rw [Fin.sum_univ_succ]; simp
      have hpair : ∑ j : Fin d, ((dy j ⟨0, by omega⟩) ^ 2 + (dy j ⟨m - 1, by omega⟩) ^ 2) ≤ ny2 := by
        dsimp [ny2]; refine Finset.sum_le_sum fun j _ => ?_
        let a : Fin m := ⟨0, by omega⟩; let bm : Fin m := ⟨m - 1, by omega⟩
        have hab : a ≠ bm := fun he => by have := congrArg Fin.val he; dsimp [a, bm] at this; omega
        rw [show (dy j ⟨0, by omega⟩) ^ 2 + (dy j ⟨m - 1, by omega⟩) ^ 2 = (dy j a) ^ 2 + (dy j bm) ^ 2 from rfl,
          ← Finset.sum_pair (f := fun r => (dy j r) ^ 2) hab]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => Finset.mem_univ _) (fun _ _ _ => sq_nonneg _)
      rw [s1, s2, ← Finset.sum_add_distrib] at hsum
      nlinarith
    have hK_avg : ((1 : ℝ) / n) * ∑ i : Fin n, ∑ j : Fin d,
        dotProduct (dualKi d m n μ w σ i dy j) (dualKi d m n μ w σ i dy j) ≤ (7 / 10 * L) ^ 2 * ny2 := by
      have hblock : ∀ j : Fin d, ((1 : ℝ) / n) * ∑ i : Fin n,
          dotProduct (dualKi d m n μ w σ i dy j) (dualKi d m n μ w σ i dy j) ≤
          (μ ^ 2 + 8 * μ * w + 8 * (n : ℝ) * w ^ 2) * dotProduct (dy j) (dy j) := by
        intro j
        have hm' := part4_matching m n hm hn (σ j) (hσ j)
        have hsumP : ∑ i : Fin n, ownerLap m n (σ j) i = pathLap m := by
          simp only [ownerLap, weightedPathLap, pathLap]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          ext r s; simp only [Matrix.sum_apply, Matrix.of_apply]
          rw [Finset.sum_eq_single (σ j k)]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        have hexp : ∀ i : Fin n, dotProduct (dualKi d m n μ w σ i dy j) (dualKi d m n μ w σ i dy j) =
            μ ^ 2 * dotProduct (dy j) (dy j) +
            (2 * μ * (n : ℝ) * w + 2 * (n : ℝ) ^ 2 * w ^ 2) *
              dotProduct (dy j) ((ownerLap m n (σ j) i).mulVec (dy j)) := by
          intro i
          set Pi := ownerLap m n (σ j) i
          have hPi_symm : Pi.IsSymm := weightedPathLap_symm m _
          have hPi_sq : Pi * Pi = (2 : ℝ) • Pi := hm'.1 i
          have hcross : dotProduct (Pi.mulVec (dy j)) (dy j) = dotProduct (dy j) (Pi.mulVec (dy j)) :=
            dotProduct_comm _ _
          have hP2 : dotProduct (Pi.mulVec (dy j)) (Pi.mulVec (dy j)) = 2 * dotProduct (dy j) (Pi.mulVec (dy j)) := by
            calc dotProduct (Pi.mulVec (dy j)) (Pi.mulVec (dy j))
                = dotProduct (dy j) ((Pi.transpose * Pi).mulVec (dy j)) := by
                    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
              _ = dotProduct (dy j) (((2 : ℝ) • Pi).mulVec (dy j)) := by rw [hPi_symm.eq, hPi_sq]
              _ = 2 * dotProduct (dy j) (Pi.mulVec (dy j)) := by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          have hki : dualKi d m n μ w σ i dy j = μ • dy j + ((n : ℝ) * w) • Pi.mulVec (dy j) := by
            simp [dualKi, Pi, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
          rw [hki]
          simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross, hP2]
          ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        have hP_sum : ∑ i : Fin n, dotProduct (dy j) ((ownerLap m n (σ j) i).mulVec (dy j)) =
            dotProduct (dy j) ((pathLap m).mulVec (dy j)) := by
          rw [← hsumP, Matrix.sum_mulVec, dotProduct_sum]
        have hP_le : dotProduct (dy j) ((pathLap m).mulVec (dy j)) ≤ 4 * dotProduct (dy j) (dy j) := by
          have hcs : (dotProduct (dy j) ((pathLap m).mulVec (dy j))) ^ 2 ≤
              dotProduct (dy j) (dy j) * dotProduct ((pathLap m).mulVec (dy j)) ((pathLap m).mulVec (dy j)) := by
            simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (dy j) ((pathLap m).mulVec (dy j))
          have h4 := hm'.2.2 (dy j)
          have hd_nn : 0 ≤ dotProduct (dy j) (dy j) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
          have hp_nn : 0 ≤ dotProduct (dy j) ((pathLap m).mulVec (dy j)) := by
            rw [pathLap, weightedPathLap_quad]; exact Finset.sum_nonneg fun _ _ => by positivity
          set pl := dotProduct (dy j) ((pathLap m).mulVec (dy j))
          set dd := dotProduct (dy j) (dy j)
          set pp := dotProduct ((pathLap m).mulVec (dy j)) ((pathLap m).mulVec (dy j))
          have hsq : pl ^ 2 ≤ (4 * dd) ^ 2 := by
            have h1 : dd * pp ≤ dd * (16 * dd) := mul_le_mul_of_nonneg_left h4 hd_nn
            have h2 : dd * (16 * dd) = (4 * dd) ^ 2 := by ring
            exact le_trans hcs (h2 ▸ h1)
          have hprod : 0 ≤ (4 * dd - pl) * (4 * dd + pl) := by
            have hfac : (4 * dd - pl) * (4 * dd + pl) = (4 * dd) ^ 2 - pl ^ 2 := by ring
            linarith
          by_cases h0 : 4 * dd + pl = 0
          · linarith
          · have hpos : 0 < 4 * dd + pl := lt_of_le_of_ne (by linarith) (Ne.symm h0)
            exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hprod hpos)
        rw [hP_sum]
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hcoef_nn : 0 ≤ 2 * μ * w + 2 * (n : ℝ) * w ^ 2 := by positivity
        have hsimp : ((1 : ℝ) / n) * ((n : ℝ) * (μ ^ 2 * dotProduct (dy j) (dy j)) +
            (2 * μ * (n : ℝ) * w + 2 * (n : ℝ) ^ 2 * w ^ 2) * dotProduct (dy j) ((pathLap m).mulVec (dy j))) =
            μ ^ 2 * dotProduct (dy j) (dy j) +
            (2 * μ * w + 2 * (n : ℝ) * w ^ 2) * dotProduct (dy j) ((pathLap m).mulVec (dy j)) := by
          field_simp [hn_pos.ne']
        rw [hsimp]
        have := mul_le_mul_of_nonneg_left hP_le hcoef_nn
        linarith only [this]
      have hconst : μ ^ 2 + 8 * μ * w + 8 * (n : ℝ) * w ^ 2 ≤ (7 / 10 * L) ^ 2 := by
        have h2μ : 2 * μ ≤ L := (le_div_iff₀ hμ).mp hκ2
        have hμ_le : μ ≤ L / 2 := by linarith only [h2μ]
        have hsq2 : (1.41 : ℝ) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.41)]
          exact Real.sqrt_le_sqrt (by norm_num)
        have hsqn_ge : Real.sqrt 2 ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hn)
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hnw2 : 8 * (n : ℝ) * w ^ 2 = L ^ 2 / 32 := by
          dsimp [w]; rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']; ring
        have h8μw : 8 * μ * w ≤ L ^ 2 / (4 * 1.41) := by
          dsimp [w]
          have hmul : 8 * μ * (L / (16 * Real.sqrt n)) ≤ 8 * (L / 2) * (L / (16 * 1.41)) :=
            mul_le_mul (by linarith only [hμ_le])
              (div_le_div_of_nonneg_left hL.le (by norm_num) (by linarith only [hsq2, hsqn_ge]))
              (div_nonneg hL.le (by linarith only [hsq2, hsqn_ge])) (by linarith only [hL])
          have heq : 8 * (L / 2) * (L / (16 * 1.41)) = L ^ 2 / (4 * 1.41) := by ring
          linarith only [hmul, heq]
        have hμ2 : μ ^ 2 ≤ L ^ 2 / 4 := by nlinarith only [hμ.le, hμ_le]
        have hnum : (1 : ℝ) / 4 + 1 / (4 * 1.41) + 1 / 32 ≤ (7 / 10) ^ 2 := by norm_num
        have hL2 : L ^ 2 / 4 + L ^ 2 / (4 * 1.41) + L ^ 2 / 32 ≤ (7 / 10 * L) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_right hnum (sq_nonneg L)
          have h1 : L ^ 2 / 4 + L ^ 2 / (4 * 1.41) + L ^ 2 / 32 = (1 / 4 + 1 / (4 * 1.41) + 1 / 32) * L ^ 2 := by ring
          have h2 : (7 / 10 * L) ^ 2 = (7 / 10) ^ 2 * L ^ 2 := by ring
          linarith only [hmul, h1, h2]
        linarith only [hμ2, h8μw, hnw2, hL2]
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => hblock j
      rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum] at hsum
      have hny_eq : ∑ j : Fin d, dotProduct (dy j) (dy j) = ny2 :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
      rw [hny_eq] at hsum
      exact le_trans hsum (mul_le_mul_of_nonneg_right hconst hny_nn)
    let htri2 := avg_tri n (by omega)
    let hnorm_sum := prod_norm_add d m
    let A : Fin n → ℝ := fun _ => Real.sqrt ((L / 5) ^ 2 * nx2) + Real.sqrt ((L / 10) ^ 2 * (nx2 + ny2))
    let B : Fin n → ℝ := fun i => Real.sqrt (∑ j : Fin d, dotProduct (dualKi d m n μ w σ i dy j) (dualKi d m n μ w σ i dy j))
    have hpt : ∀ i : Fin n,
        sqNormProd d m
          (fun j => (primalGGrad d h ρ x j - primalGGrad d h ρ x' j) + couplingBT d m c dy j)
          (fun j r => couplingB d m c dx j r - dualKi d m n μ w σ i dy j r) ≤
        (A i + B i) ^ 2 := by
      intro i
      have hle_sqrt : Real.sqrt (sqNormProd d m
          (fun j => (primalGGrad d h ρ x j - primalGGrad d h ρ x' j) + couplingBT d m c dy j)
          (fun j r => couplingB d m c dx j r - dualKi d m n μ w σ i dy j r)) ≤ A i + B i := by
        have hg_le : Real.sqrt (∑ j, (primalGGrad d h ρ x j - primalGGrad d h ρ x' j) ^ 2) ≤
            Real.sqrt ((L / 5) ^ 2 * nx2) := Real.sqrt_le_sqrt hlip_g
        have hB_le : Real.sqrt (sqNormProd d m (couplingBT d m c dy) (couplingB d m c dx)) ≤
            Real.sqrt ((L / 10) ^ 2 * (nx2 + ny2)) := Real.sqrt_le_sqrt (by unfold sqNormProd; linarith only [hB_norm, hBT_norm])
        have hK_eq : Real.sqrt (sqNormProd d m (fun _ => 0) (fun j r => -dualKi d m n μ w σ i dy j r)) = B i := by
          have hsum_nn : 0 ≤ ∑ j : Fin d, dotProduct (dualKi d m n μ w σ i dy j) (dualKi d m n μ w σ i dy j) :=
            Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun r _ => mul_self_nonneg _
          have heq1 : sqNormProd d m (fun _ => 0) (fun j r => -dualKi d m n μ w σ i dy j r) = (B i) ^ 2 := by
            dsimp only [B]; rw [Real.sq_sqrt hsum_nn]
            unfold sqNormProd dotProduct
            simp only [zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_add, neg_mul_neg, sq]
          rw [heq1, Real.sqrt_sq (Real.sqrt_nonneg _)]
        have hmid := hnorm_sum
          (fun j => primalGGrad d h ρ x j - primalGGrad d h ρ x' j)
          (couplingBT d m c dy) (fun _ _ => 0) (couplingB d m c dx)
        have hg_eq : sqNormProd d m (fun j => primalGGrad d h ρ x j - primalGGrad d h ρ x' j) (fun _ _ => 0) =
            ∑ j, (primalGGrad d h ρ x j - primalGGrad d h ρ x' j) ^ 2 := by
          unfold sqNormProd; simp only [zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero]
        have hmid' : Real.sqrt (sqNormProd d m
            (fun j => (primalGGrad d h ρ x j - primalGGrad d h ρ x' j) + couplingBT d m c dy j)
            (couplingB d m c dx)) ≤ A i := by
          have hmid1 : Real.sqrt (sqNormProd d m
              (fun j => (primalGGrad d h ρ x j - primalGGrad d h ρ x' j) + couplingBT d m c dy j)
              (couplingB d m c dx)) ≤
              Real.sqrt (sqNormProd d m (fun j => primalGGrad d h ρ x j - primalGGrad d h ρ x' j) (fun _ _ => 0)) +
              Real.sqrt (sqNormProd d m (couplingBT d m c dy) (couplingB d m c dx)) := by
            simpa only [zero_add] using hmid
          rw [hg_eq] at hmid1
          exact le_trans hmid1 (add_le_add hg_le hB_le)
        have houter := hnorm_sum
          (fun j => (primalGGrad d h ρ x j - primalGGrad d h ρ x' j) + couplingBT d m c dy j)
          (fun _ => 0) (couplingB d m c dx) (fun j r => -dualKi d m n μ w σ i dy j r)
        rw [hK_eq] at houter
        have houter1 : Real.sqrt (sqNormProd d m
            (fun j => (primalGGrad d h ρ x j - primalGGrad d h ρ x' j) + couplingBT d m c dy j)
            (fun j r => couplingB d m c dx j r - dualKi d m n μ w σ i dy j r)) ≤
            Real.sqrt (sqNormProd d m
              (fun j => (primalGGrad d h ρ x j - primalGGrad d h ρ x' j) + couplingBT d m c dy j)
              (couplingB d m c dx)) + B i := by
          have heq_f : (fun j r => couplingB d m c dx j r - dualKi d m n μ w σ i dy j r) =
              (fun j r => couplingB d m c dx j r + -dualKi d m n μ w σ i dy j r) := by
            funext j r; ring
          have heq_g : (fun j => (primalGGrad d h ρ x j - primalGGrad d h ρ x' j) + couplingBT d m c dy j) =
              (fun j => (primalGGrad d h ρ x j - primalGGrad d h ρ x' j) + couplingBT d m c dy j + 0) := by
            funext j; ring
          conv_lhs => rw [heq_f, heq_g]
          exact houter
        exact le_trans houter1 (by linarith only [hmid'])
      have hsq_nn : 0 ≤ sqNormProd d m
          (fun j => (primalGGrad d h ρ x j - primalGGrad d h ρ x' j) + couplingBT d m c dy j)
          (fun j r => couplingB d m c dx j r - dualKi d m n μ w σ i dy j r) := by
        unfold sqNormProd; positivity
      rw [← Real.sq_sqrt hsq_nn]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_sqrt 2
    have hA_avg : ((1 : ℝ) / n) * ∑ i : Fin n, (A i) ^ 2 ≤ (3 / 10 * L * Real.sqrt (nx2 + ny2)) ^ 2 := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      simp only [A, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show ((1 : ℝ) / n) * ((n : ℝ) * (Real.sqrt ((L / 5) ^ 2 * nx2) + Real.sqrt ((L / 10) ^ 2 * (nx2 + ny2))) ^ 2) =
          (Real.sqrt ((L / 5) ^ 2 * nx2) + Real.sqrt ((L / 10) ^ 2 * (nx2 + ny2))) ^ 2 by field_simp [hn_pos.ne']]
      have hle : Real.sqrt ((L / 5) ^ 2 * nx2) ≤ (L / 5) * Real.sqrt (nx2 + ny2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hny_nn])) (by positivity)
      have hle2 : Real.sqrt ((L / 10) ^ 2 * (nx2 + ny2)) = (L / 10) * Real.sqrt (nx2 + ny2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      exact pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (by linarith only [hle, hle2]) 2
    have hB_avg : ((1 : ℝ) / n) * ∑ i : Fin n, (B i) ^ 2 ≤ (7 / 10 * L * Real.sqrt (nx2 + ny2)) ^ 2 := by
      have heq : ∑ i : Fin n, (B i) ^ 2 = ∑ i : Fin n, ∑ j : Fin d,
          dotProduct (dualKi d m n μ w σ i dy j) (dualKi d m n μ w σ i dy j) :=
        Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      rw [heq, mul_pow, Real.sq_sqrt (add_nonneg hnx_nn hny_nn)]
      exact le_trans hK_avg (mul_le_mul_of_nonneg_left (by linarith only [hnx_nn]) (sq_nonneg _))
    have hfin := htri2 A B (3 / 10 * L * Real.sqrt (nx2 + ny2)) (7 / 10 * L * Real.sqrt (nx2 + ny2))
      (by positivity) (by positivity) hA_avg hB_avg
    have hrhs : (3 / 10 * L * Real.sqrt (nx2 + ny2) + 7 / 10 * L * Real.sqrt (nx2 + ny2)) ^ 2 =
        L ^ 2 * sqNormProd d m dx dy := by
      rw [show 3 / 10 * L * Real.sqrt (nx2 + ny2) + 7 / 10 * L * Real.sqrt (nx2 + ny2) =
          L * Real.sqrt (nx2 + ny2) by ring, mul_pow, Real.sq_sqrt (by linarith)]
      rfl
    have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hpt i
    exact le_trans (mul_le_mul_of_nonneg_left hsum_pt (by positivity)) (hrhs ▸ hfin)

/-! ### Part 5: Adaptive search moments and Paley–Zygmund (`lem:search`) -/

private lemma part5_search (n d m : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) (hm : 2 ≤ m) :
    let J : ℝ := ((d - 1) * (m - 1) : ℕ)
    let μS : ℝ := ∑ r : SearchSpace n d m, searchWeight n d m * searchSum n d m r
    let m2S : ℝ := ∑ r : SearchSpace n d m, searchWeight n d m * (searchSum n d m r) ^ 2
    let tail : ℝ := ∑ r : SearchSpace n d m,
      if (n : ℝ) * J / 8 < searchSum n d m r then searchWeight n d m else 0
    (n : ℝ) * J / 2 ≤ μS ∧ m2S ≤ (4 / 3 : ℝ) * μS ^ 2 ∧ (27 / 64 : ℝ) ≤ tail := by
  intro J μS m2S tail
  let Q := (d - 1) * (m - 1)
  let N : Fin Q → ℕ := fun q => if q.val % (m - 1) = 0 then n else n - 1
  have hN_pos : ∀ q : Fin Q, 0 < N q := fun q => by dsimp [N]; split_ifs <;> omega
  have hN_ge : ∀ q : Fin Q, n - 1 ≤ N q := fun q => by dsimp [N]; split_ifs <;> omega
  have hN_le : ∀ q : Fin Q, N q ≤ n := fun q => by dsimp [N]; split_ifs <;> omega
  have hprob_sum : ∑ _r : SearchSpace n d m, searchWeight n d m = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, nsmul_eq_mul, searchWeight]
    rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun q _ => mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hN_pos q).ne')
  have hm_one : ∀ q : Fin Q,
      ∑ r : SearchSpace n d m, searchWeight n d m * ((r q).val + 1 : ℝ) = ((N q : ℝ) + 1) / 2 := by
    intro q
    rw [← Finset.mul_sum]
    have hsum_val : ∑ r : SearchSpace n d m, ((r q).val + 1 : ℝ) =
        (∏ q' ∈ (Finset.univ : Finset (Fin Q)).erase q, (N q' : ℝ)) *
        ∑ v : Fin (N q), ((v.val : ℝ) + 1) := by
      let e : SearchSpace n d m ≃ Fin (N q) × (∀ q' : {x : Fin Q // x ≠ q}, Fin (N q'.1)) :=
        (Equiv.piEquivPiSubtypeProd (fun x => x = q) (fun x => Fin (N x))).trans
          (Equiv.prodCongr
            { toFun := fun f => f ⟨q, rfl⟩
              invFun := fun v x => cast (congrArg (fun t => Fin (N t)) x.2.symm) v
              left_inv := fun f => funext fun ⟨x, hx⟩ => by subst hx; rfl
              right_inv := fun _ => rfl }
            (Equiv.refl _))
      have hcard : Fintype.card (∀ q' : {x : Fin Q // x ≠ q}, Fin (N q'.1)) =
          ∏ q' ∈ (Finset.univ : Finset (Fin Q)).erase q, N q' := by
        rw [Fintype.card_pi]
        refine Finset.prod_bij (fun x _ => x.1) (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => Fintype.card_fin _)
      have hsum_e : ∑ r : SearchSpace n d m, ((r q).val + 1 : ℝ) =
          ∑ p : Fin (N q) × (∀ q' : {x : Fin Q // x ≠ q}, Fin (N q'.1)), ((p.1.val : ℝ) + 1) :=
        Fintype.sum_equiv e (fun r => ((r q).val + 1 : ℝ)) (fun p => ((p.1.val : ℝ) + 1)) (fun _ => rfl)
      rw [hsum_e, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_prod]
      rw [← Finset.mul_sum]
    have h1d : ∑ v : Fin (N q), ((v.val : ℝ) + 1) = (N q : ℝ) * ((N q : ℝ) + 1) / 2 := by
      have : ∀ k : ℕ, 2 * ∑ v : Fin k, ((v.val : ℝ) + 1) = (k : ℝ) * ((k : ℝ) + 1) := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]; push_cast; linarith
      linarith [this (N q)]
    rw [hsum_val, h1d, show searchWeight n d m = (N q : ℝ)⁻¹ * ∏ q' ∈ (Finset.univ : Finset (Fin Q)).erase q, (N q' : ℝ)⁻¹ from
      (Finset.mul_prod_erase Finset.univ (fun q' => (N q' : ℝ)⁻¹) (Finset.mem_univ q)).symm]
    have hprod_cancel : (∏ q' ∈ (Finset.univ : Finset (Fin Q)).erase q, (N q' : ℝ)⁻¹) *
        (∏ q' ∈ (Finset.univ : Finset (Fin Q)).erase q, (N q' : ℝ)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun q' _ => inv_mul_cancel₀ (by exact_mod_cast (hN_pos q').ne')
    calc _ = (N q : ℝ)⁻¹ * ((∏ q' ∈ Finset.univ.erase q, (N q' : ℝ)⁻¹) *
            (∏ q' ∈ Finset.univ.erase q, (N q' : ℝ))) * ((N q : ℝ) * ((N q : ℝ) + 1) / 2) := by ring
      _ = ((N q : ℝ) + 1) / 2 := by rw [hprod_cancel, mul_one]; field_simp [show (N q : ℝ) ≠ 0 by exact_mod_cast (hN_pos q).ne']
  have hcov_zero : ∀ q1 q2 : Fin Q, q1 ≠ q2 →
      ∑ r : SearchSpace n d m, searchWeight n d m *
        (((r q1).val + 1 : ℝ) - ((N q1 : ℝ) + 1) / 2) *
        (((r q2).val + 1 : ℝ) - ((N q2 : ℝ) + 1) / 2) = 0 := by
    intro q1 q2 hne
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    suffices h : ∑ r : SearchSpace n d m,
        (((r q1).val + 1 : ℝ) - ((N q1 : ℝ) + 1) / 2) *
        (((r q2).val + 1 : ℝ) - ((N q2 : ℝ) + 1) / 2) = 0 by rw [h, mul_zero]
    let f1 : Fin (N q1) → ℝ := fun v => (v.val + 1 : ℝ) - ((N q1 : ℝ) + 1) / 2
    let f2 : Fin (N q2) → ℝ := fun v => (v.val + 1 : ℝ) - ((N q2 : ℝ) + 1) / 2
    have hinv : ∑ r : SearchSpace n d m, f1 (r q1) * f2 (r q2) =
        ∑ r : SearchSpace n d m, f1 (Fin.rev (r q1)) * f2 (r q2) := by
      let e : SearchSpace n d m ≃ SearchSpace n d m :=
        Equiv.piCongrRight fun q => if h : q = q1 then h ▸ Fin.revPerm else Equiv.refl _
      have := Equiv.sum_comp e (fun r => f1 (r q1) * f2 (r q2))
      exact this.symm.trans (Finset.sum_congr rfl fun r _ => by simp [e, hne.symm])
    have hrev : ∀ v : Fin (N q1), f1 (Fin.rev v) = -f1 v := fun v => by
      dsimp [f1]
      rw [Nat.cast_sub (by omega : v.val + 1 ≤ N q1)]; push_cast; ring
    simp_rw [hrev, neg_mul, Finset.sum_neg_distrib] at hinv
    linarith
  have hvar_one : ∀ q : Fin Q,
      ∑ r : SearchSpace n d m, searchWeight n d m *
        (((r q).val + 1 : ℝ) - ((N q : ℝ) + 1) / 2) ^ 2 = ((N q : ℝ) ^ 2 - 1) / 12 := by
    intro q
    rw [← Finset.mul_sum]
    have h2d : ∑ v : Fin (N q), ((v.val + 1 : ℝ) - ((N q : ℝ) + 1) / 2) ^ 2 =
        (N q : ℝ) * ((N q : ℝ) ^ 2 - 1) / 12 := by
      have hsq : ∀ k : ℕ, 12 * ∑ v : Fin k, ((v.val + 1 : ℝ) - ((k : ℝ) + 1) / 2) ^ 2 =
          (k : ℝ) * ((k : ℝ) ^ 2 - 1) := fun k => by
        have h1 : ∀ k : ℕ, 2 * ∑ v : Fin k, ((v.val : ℝ) + 1) = (k : ℝ) * ((k : ℝ) + 1) := fun k => by
          induction k with | zero => simp | succ k ih => rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]; push_cast; linarith
        have h2 : ∀ k : ℕ, 6 * ∑ v : Fin k, ((v.val : ℝ) + 1) ^ 2 =
            (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) := fun k => by
          induction k with | zero => simp | succ k ih => rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]; push_cast; linarith
        have hexp : ∑ v : Fin k, ((v.val + 1 : ℝ) - ((k : ℝ) + 1) / 2) ^ 2 =
            (∑ v : Fin k, ((v.val : ℝ) + 1) ^ 2) - ((k : ℝ) + 1) * (∑ v : Fin k, ((v.val : ℝ) + 1)) +
            (k : ℝ) * (((k : ℝ) + 1) / 2) ^ 2 := by
          simp_rw [sub_sq]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
          have hmid : ∑ v : Fin k, 2 * ((v.val : ℝ) + 1) * (((k : ℝ) + 1) / 2) =
              ∑ v : Fin k, ((k : ℝ) + 1) * ((v.val : ℝ) + 1) :=
            Finset.sum_congr rfl fun v _ => by ring
          rw [hmid]
        rw [hexp]; nlinarith [h1 k, h2 k]
      linarith [hsq (N q)]
    let e : SearchSpace n d m ≃ Fin (N q) × (∀ q' : {x : Fin Q // x ≠ q}, Fin (N q'.1)) :=
      (Equiv.piEquivPiSubtypeProd (fun x => x = q) (fun x => Fin (N x))).trans
        (Equiv.prodCongr
          { toFun := fun f => f ⟨q, rfl⟩
            invFun := fun v x => cast (congrArg (fun t => Fin (N t)) x.2.symm) v
            left_inv := fun f => funext fun ⟨x, hx⟩ => by subst hx; rfl
            right_inv := fun _ => rfl }
          (Equiv.refl _))
    have hcard : Fintype.card (∀ q' : {x : Fin Q // x ≠ q}, Fin (N q'.1)) =
        ∏ q' ∈ (Finset.univ : Finset (Fin Q)).erase q, N q' := by
      rw [Fintype.card_pi]
      refine Finset.prod_bij (fun x _ => x.1) (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => Fintype.card_fin _)
    have hsum_val : ∑ r : SearchSpace n d m, (((r q).val + 1 : ℝ) - ((N q : ℝ) + 1) / 2) ^ 2 =
        (∏ q' ∈ (Finset.univ : Finset (Fin Q)).erase q, (N q' : ℝ)) *
        ∑ v : Fin (N q), ((v.val + 1 : ℝ) - ((N q : ℝ) + 1) / 2) ^ 2 := by
      have hsum_e : ∑ r : SearchSpace n d m, (((r q).val + 1 : ℝ) - ((N q : ℝ) + 1) / 2) ^ 2 =
          ∑ p : Fin (N q) × (∀ q' : {x : Fin Q // x ≠ q}, Fin (N q'.1)), ((p.1.val + 1 : ℝ) - ((N q : ℝ) + 1) / 2) ^ 2 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [hsum_e, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_prod]
      rw [← Finset.mul_sum]
    rw [hsum_val, h2d, show searchWeight n d m = (N q : ℝ)⁻¹ * ∏ q' ∈ (Finset.univ : Finset (Fin Q)).erase q, (N q' : ℝ)⁻¹ from
      (Finset.mul_prod_erase Finset.univ (fun q' => (N q' : ℝ)⁻¹) (Finset.mem_univ q)).symm]
    have hprod_cancel : (∏ q' ∈ (Finset.univ : Finset (Fin Q)).erase q, (N q' : ℝ)⁻¹) *
        (∏ q' ∈ (Finset.univ : Finset (Fin Q)).erase q, (N q' : ℝ)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun q' _ => inv_mul_cancel₀ (by exact_mod_cast (hN_pos q').ne')
    calc _ = (N q : ℝ)⁻¹ * ((∏ q' ∈ Finset.univ.erase q, (N q' : ℝ)⁻¹) *
            (∏ q' ∈ Finset.univ.erase q, (N q' : ℝ))) * ((N q : ℝ) * ((N q : ℝ) ^ 2 - 1) / 12) := by ring
      _ = ((N q : ℝ) ^ 2 - 1) / 12 := by rw [hprod_cancel, mul_one]; field_simp [show (N q : ℝ) ≠ 0 by exact_mod_cast (hN_pos q).ne']
  have hμ_eq : μS = ∑ q : Fin Q, ((N q : ℝ) + 1) / 2 := by
    simp only [μS, searchSum, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ => hm_one q
  have hμ_lb : (n : ℝ) * J / 2 ≤ μS := by
    rw [hμ_eq]
    have : ∑ _q : Fin Q, (n : ℝ) / 2 ≤ ∑ q : Fin Q, ((N q : ℝ) + 1) / 2 :=
      Finset.sum_le_sum fun q _ => by
        have : ((n : ℝ) - 1) ≤ (N q : ℝ) := by
          have hge := hN_ge q
          have hc : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          rw [hc]; exact Nat.cast_le.mpr hge
        linarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    dsimp [J, Q] at this ⊢; linarith
  have hvar_eq : m2S - μS ^ 2 = ∑ q : Fin Q, ((N q : ℝ) ^ 2 - 1) / 12 := by
    have hdiff : m2S - μS ^ 2 = ∑ r : SearchSpace n d m, searchWeight n d m * (searchSum n d m r - μS) ^ 2 := by
      simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hprob_sum]; dsimp [m2S, μS]
      have : ∑ r : SearchSpace n d m, searchWeight n d m * (2 * searchSum n d m r * μS) = 2 * μS * μS := by
        rw [show 2 * μS * μS = μS * (2 * μS) by ring]; dsimp [μS]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by ring
      linarith
    rw [hdiff]
    have hcent : ∀ r : SearchSpace n d m, searchSum n d m r - μS =
        ∑ q : Fin Q, (((r q).val + 1 : ℝ) - ((N q : ℝ) + 1) / 2) := fun r => by
      rw [hμ_eq]; dsimp [searchSum]; rw [← Finset.sum_sub_distrib]
    simp_rw [hcent, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q1 _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single q1]
    · have hv := hvar_one q1; simpa only [sq] using hv
    · intro q2 _ hne
      have hc := hcov_zero q1 q2 hne.symm
      simpa only [mul_assoc] using hc
    · intro h; exact absurd (Finset.mem_univ q1) h
  have hJ_ge1 : (1 : ℝ) ≤ J := by dsimp [J]; exact_mod_cast Nat.mul_pos (by omega : 0 < d - 1) (by omega : 0 < m - 1)
  have hm2_ub : m2S ≤ (4 / 3 : ℝ) * μS ^ 2 := by
    have hvar_ub : m2S - μS ^ 2 ≤ J * (n : ℝ) ^ 2 / 12 := by
      rw [hvar_eq]
      calc _ ≤ ∑ _q : Fin Q, ((n : ℝ) ^ 2 / 12) := Finset.sum_le_sum fun q _ => by
              have hle' : (N q : ℝ) ≤ n := by exact_mod_cast hN_le q
              nlinarith
        _ = J * (n : ℝ) ^ 2 / 12 := by simp [J, Q]; ring
    have hμ_sq : ((n : ℝ) * J / 2) ^ 2 ≤ μS ^ 2 := by nlinarith [hμ_lb, show (0 : ℝ) ≤ n * J / 2 by positivity]
    have hJ_mul : J * (n : ℝ) ^ 2 / 12 ≤ J ^ 2 * (n : ℝ) ^ 2 / 12 := by nlinarith [hJ_ge1, sq_nonneg (n : ℝ)]
    linarith
  have htail : (27 / 64 : ℝ) ≤ tail := by
    have hw_nn : 0 ≤ searchWeight n d m := Finset.prod_nonneg fun q _ => by positivity
    let A := (Finset.univ : Finset (SearchSpace n d m)).filter fun r => μS / 4 < searchSum n d m r
    have hsplit : μS ≤ μS / 4 + ∑ r ∈ A, searchWeight n d m * searchSum n d m r := by
      have heq : μS = (∑ r ∈ A, searchWeight n d m * searchSum n d m r) +
          (∑ r ∈ Aᶜ, searchWeight n d m * searchSum n d m r) := by
        rw [Finset.sum_add_sum_compl A]
      have hlow_sum : ∑ r ∈ Aᶜ, searchWeight n d m * searchSum n d m r ≤ μS / 4 := by
        calc _ ≤ ∑ r ∈ Aᶜ, searchWeight n d m * (μS / 4) := Finset.sum_le_sum fun r hr => by
                have hle' : searchSum n d m r ≤ μS / 4 := by
                  simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
                  exact hr
                exact mul_le_mul_of_nonneg_left hle' hw_nn
          _ ≤ ∑ _r : SearchSpace n d m, searchWeight n d m * (μS / 4) :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ => mul_nonneg hw_nn (by linarith [show (0 : ℝ) ≤ n * J / 2 by positivity]))
          _ = μS / 4 := by rw [← Finset.sum_mul, hprob_sum, one_mul]
      linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq A
      (fun _ => Real.sqrt (searchWeight n d m))
      (fun r => Real.sqrt (searchWeight n d m) * searchSum n d m r)
    have hcs' : (∑ r ∈ A, searchWeight n d m * searchSum n d m r) ^ 2 ≤
        (∑ _r ∈ A, searchWeight n d m) * m2S := by
      have hL : ∑ r ∈ A, Real.sqrt (searchWeight n d m) * (Real.sqrt (searchWeight n d m) * searchSum n d m r) =
          ∑ r ∈ A, searchWeight n d m * searchSum n d m r :=
        Finset.sum_congr rfl fun r _ => by rw [← mul_assoc, Real.mul_self_sqrt hw_nn]
      have hR1 : ∑ _r ∈ A, (Real.sqrt (searchWeight n d m)) ^ 2 = ∑ _r ∈ A, searchWeight n d m :=
        Finset.sum_congr rfl fun _ _ => Real.sq_sqrt hw_nn
      have hR2 : ∑ r ∈ A, (Real.sqrt (searchWeight n d m) * searchSum n d m r) ^ 2 ≤ m2S := by
        calc _ = ∑ r ∈ A, searchWeight n d m * (searchSum n d m r) ^ 2 :=
              Finset.sum_congr rfl fun r _ => by rw [mul_pow, Real.sq_sqrt hw_nn]
          _ ≤ m2S := Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ => mul_nonneg hw_nn (sq_nonneg _))
      rw [hL, hR1] at hcs
      exact le_trans hcs (mul_le_mul_of_nonneg_left hR2 (Finset.sum_nonneg fun _ _ => hw_nn))
    have hμ_pos : 0 < μS := lt_of_lt_of_le (by positivity) hμ_lb
    have hpA : (27 / 64 : ℝ) ≤ ∑ _r ∈ A, searchWeight n d m := by
      have : (3 / 4 * μS) ^ 2 ≤ (∑ _r ∈ A, searchWeight n d m) * ((4 / 3 : ℝ) * μS ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hm2_ub (Finset.sum_nonneg fun _ (_ : _ ∈ A) => hw_nn)]
      have hμ2_pos : 0 < μS ^ 2 := sq_pos_of_pos hμ_pos
      nlinarith [hμ2_pos]
    have hle_tail : ∑ _r ∈ A, searchWeight n d m ≤ tail := by
      dsimp [tail]; rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun r hr => by simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; linarith)
        (fun _ _ _ => hw_nn)
    linarith
  exact ⟨hμ_lb, hm2_ub, htail⟩

/-! ### Part 6: Exposure cost cap (`prop:iscap`) -/

private lemma part6_iscap (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) (μ L h : ℝ)
    (w r : Fin (m - 1) → ℝ) (hμ : 0 < μ) (hμL : μ ≤ L) (hh0 : 0 ≤ h) (hhL : h ≤ L)
    (hw : ∀ k, 0 < w k) (hr1 : ∀ k, 1 ≤ r k) (_hrn : ∀ k, r k ≤ (n : ℝ))
    (hw_ub : ∀ k, w k ≤ r k * L / (n : ℝ)) :
    let H := μ • (1 : Matrix (Fin m) (Fin m) ℝ) + weightedPathLap m w
    let S := ∑ k : Fin (m - 1), (r k)⁻¹
    let κ := L / μ
    ∃ u : Fin m → ℝ,
      H.mulVec u = Pi.single ⟨0, by omega⟩ 1 ∧
      (∀ i j : Fin m, i < j → u j < u i) ∧
      (∀ i : Fin m, 0 < u i) ∧
      let ρ := u ⟨0, by omega⟩ / u ⟨m - 1, by omega⟩
      (n : ℝ) / κ * ∑ k : Fin (m - 1), ((m - 1 - k.val : ℕ) : ℝ) / r k ≤ ρ - 1 ∧
      max S (S ^ 2 / 2) ≤ ∑ k : Fin (m - 1), ((m - 1 - k.val : ℕ) : ℝ) / r k ∧
      (h * (ρ - 1) ≤ L → h * ((n : ℝ) * S) ≤ L * min κ (Real.sqrt (2 * (n : ℝ) * κ))) := by
  intro H S κ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hL_pos : 0 < L := lt_of_lt_of_le hμ hμL
  have hκ_pos : 0 < κ := div_pos hL_pos hμ
  have hinj : Function.Injective H.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hq : dotProduct v (H.mulVec v) = 0 := by
      change dotProduct v (H.mulVecLin v) = 0; rw [hv, dotProduct_zero]
    simp only [H, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, weightedPathLap_quad] at hq
    have h1 : 0 ≤ ∑ k : Fin (m - 1), w k * (v ⟨k.val, by omega⟩ - v ⟨k.val + 1, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hw k).le (sq_nonneg _)
    have h2 : dotProduct v v = 0 := by
      have : 0 ≤ dotProduct v v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      nlinarith
    ext i
    have hi : (v i) ^ 2 ≤ dotProduct v v := by
      rw [show (v i) ^ 2 = v i * v i by ring]
      exact Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v i)])
  obtain ⟨u, hHu⟩ := (LinearMap.injective_iff_surjective.mp hinj) (Pi.single ⟨0, by omega⟩ 1)
  have hHu' : H.mulVec u = Pi.single ⟨0, by omega⟩ 1 := hHu
  have hrow : ∀ i : Fin m, μ * u i +
      (if hi : i.val < m - 1 then w ⟨i.val, hi⟩ * (u i - u ⟨i.val + 1, by omega⟩) else 0) +
      (if hi : 0 < i.val then w ⟨i.val - 1, by omega⟩ * (u i - u ⟨i.val - 1, by omega⟩) else 0) =
      (Pi.single ⟨0, by omega⟩ (1 : ℝ) : Fin m → ℝ) i := fun i => by
    have := congrFun hHu' i
    simp only [H, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, weightedPathLap_mulVec] at this
    linarith
  have hdiff_eq : ∀ (k : ℕ) (hk : k < m - 1),
      w ⟨k, hk⟩ * (u ⟨k, by omega⟩ - u ⟨k + 1, by omega⟩) =
      μ * ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => k < j.val), u j := by
    have hdown : ∀ t : ℕ, ∀ (ht : t < m - 1),
        w ⟨m - 2 - t, by omega⟩ * (u ⟨m - 2 - t, by omega⟩ - u ⟨m - 1 - t, by omega⟩) =
        μ * ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => m - 2 - t < j.val), u j := by
      intro t; induction t with
      | zero =>
        intro ht
        have hr := hrow ⟨m - 1, by omega⟩
        rw [dif_neg (by omega : ¬ m - 1 < m - 1), dif_pos (by omega : 0 < m - 1),
          Pi.single_eq_of_ne (fun he => by have := congrArg Fin.val he; dsimp at this; omega)] at hr
        have hfilt : (Finset.univ : Finset (Fin m)).filter (fun j => m - 2 - 0 < j.val) = {⟨m - 1, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_singleton]
        have h1 : (⟨m - 2 - 0, by omega⟩ : Fin (m - 1)) = ⟨m - 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have h2 : (⟨m - 2 - 0, by omega⟩ : Fin m) = ⟨m - 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have h3 : (⟨m - 1 - 0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := rfl
        rw [h1, h2, h3]; linarith
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        set k := m - 2 - (t + 1)
        have hr := hrow ⟨k + 1, by omega⟩
        rw [dif_pos (by omega : k + 1 < m - 1), dif_pos (by omega : 0 < k + 1),
          Pi.single_eq_of_ne (fun he => by have := congrArg Fin.val he; dsimp at this; omega)] at hr
        have hfilt : (Finset.univ : Finset (Fin m)).filter (fun j => k < j.val) =
            insert ⟨k + 1, by omega⟩ ((Finset.univ : Finset (Fin m)).filter (fun j => m - 2 - t < j.val)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnot : (⟨k + 1, by omega⟩ : Fin m) ∉ (Finset.univ : Finset (Fin m)).filter (fun j => m - 2 - t < j.val) := by
          simp; omega
        rw [hfilt, Finset.sum_insert hnot, mul_add]
        have hkp : (⟨k + 1, by omega⟩ : Fin (m - 1)) = ⟨m - 2 - t, by omega⟩ := Fin.ext (by dsimp; omega)
        have hkpm : (⟨k + 1, by omega⟩ : Fin m) = ⟨m - 2 - t, by omega⟩ := Fin.ext (by dsimp; omega)
        have hkp' : (⟨k + 1 + 1, by omega⟩ : Fin m) = ⟨m - 1 - t, by omega⟩ := Fin.ext (by dsimp; omega)
        have hkm : (⟨k + 1 - 1, by omega⟩ : Fin (m - 1)) = ⟨k, by omega⟩ := rfl
        have hkm' : (⟨k + 1 - 1, by omega⟩ : Fin m) = ⟨k, by omega⟩ := rfl
        rw [hkp, hkp', hkm, hkm', hkpm] at hr
        have hkeq : (⟨m - 1 - (t + 1), by omega⟩ : Fin m) = ⟨m - 2 - t, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hkeq, hkpm]; linarith only [hr, hprev]
    intro k hk
    have := hdown (m - 2 - k) (by omega)
    have h1 : (⟨m - 2 - (m - 2 - k), by omega⟩ : Fin (m - 1)) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
    have h2 : (⟨m - 2 - (m - 2 - k), by omega⟩ : Fin m) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
    have h3 : (⟨m - 1 - (m - 2 - k), by omega⟩ : Fin m) = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have h4 : (Finset.univ : Finset (Fin m)).filter (fun j => m - 2 - (m - 2 - k) < j.val) =
        (Finset.univ : Finset (Fin m)).filter (fun j => k < j.val) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [h1, h2, h3, h4] at this; exact this
  have hu_pos : ∀ i : Fin m, 0 < u i := by
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    obtain ⟨jmin, _, hjmin⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
    intro i
    suffices h : 0 < u jmin from lt_of_lt_of_le h (hjmin i (Finset.mem_univ i))
    by_contra hle; push Not at hle
    have hall_zero : ∀ j : Fin m, u j = u jmin → u jmin = 0 ∧
        (∀ h : j.val < m - 1, u ⟨j.val + 1, by omega⟩ = 0) ∧
        (∀ h : 0 < j.val, u ⟨j.val - 1, by omega⟩ = 0) := by
      intro j hj
      have hj0 : j.val ≠ 0 := fun hv => by
        have hjeq : j = ⟨0, by omega⟩ := Fin.ext hv
        have hr := hrow ⟨0, by omega⟩
        have h0_eq : u ⟨0, by omega⟩ = u jmin := hjeq ▸ hj
        rw [Pi.single_eq_same, dif_pos (by dsimp; omega), dif_neg (by dsimp; omega)] at hr
        have h1_le : w ⟨0, by omega⟩ * (u ⟨0, by omega⟩ - u ⟨1, by omega⟩) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hw _).le (by linarith only [h0_eq, hjmin ⟨1, by omega⟩ (Finset.mem_univ _)])
        nlinarith only [hr, h0_eq, h1_le, hμ, hle]
      have hr := hrow j
      rw [Pi.single_eq_of_ne (fun he => hj0 (congrArg Fin.val he))] at hr
      have h1 : (if hi : j.val < m - 1 then w ⟨j.val, hi⟩ * (u j - u ⟨j.val + 1, by omega⟩) else 0) ≤ 0 := by
        split_ifs with hi
        · exact mul_nonpos_of_nonneg_of_nonpos (hw _).le (by linarith [hjmin ⟨j.val + 1, by omega⟩ (Finset.mem_univ _)])
        · exact le_rfl
      have h2 : (if hi : 0 < j.val then w ⟨j.val - 1, by omega⟩ * (u j - u ⟨j.val - 1, by omega⟩) else 0) ≤ 0 := by
        split_ifs with hi
        · exact mul_nonpos_of_nonneg_of_nonpos (hw _).le (by linarith [hjmin ⟨j.val - 1, by omega⟩ (Finset.mem_univ _)])
        · exact le_rfl
      have hz0 : u jmin = 0 := by nlinarith
      refine ⟨hz0, fun hi => ?_, fun hi => ?_⟩
      · rw [dif_pos hi] at hr h1
        have hge : u jmin ≤ u ⟨j.val + 1, by omega⟩ := hjmin _ (Finset.mem_univ _)
        have : w ⟨j.val, hi⟩ * (u j - u ⟨j.val + 1, by omega⟩) = 0 := by nlinarith
        have := (mul_eq_zero.mp this).resolve_left (hw _).ne'
        linarith
      · rw [dif_pos hi] at hr h2
        have hge : u jmin ≤ u ⟨j.val - 1, by omega⟩ := hjmin _ (Finset.mem_univ _)
        have : w ⟨j.val - 1, by omega⟩ * (u j - u ⟨j.val - 1, by omega⟩) = 0 := by nlinarith
        have := (mul_eq_zero.mp this).resolve_left (hw _).ne'
        linarith
    have hstep_zero : ∀ k : ℕ, (hk : k < m) → u ⟨k, hk⟩ = u jmin := by
      have hdown_z : ∀ k : ℕ, ∀ (hk : k < m), k ≤ jmin.val → u ⟨k, hk⟩ = u jmin := by
        intro k hk hle'
        obtain ⟨t, ht⟩ : ∃ t, k + t = jmin.val := ⟨jmin.val - k, by omega⟩
        induction t generalizing k with
        | zero => have : (⟨k, hk⟩ : Fin m) = jmin := Fin.ext (by dsimp; omega); rw [this]
        | succ t ih =>
          have hnext := ih (k + 1) (by omega) (by omega) (by omega)
          obtain ⟨hz0, _, hleft⟩ := hall_zero ⟨k + 1, by omega⟩ hnext
          have := hleft (by dsimp; omega)
          have heq : (⟨k + 1 - 1, by omega⟩ : Fin m) = ⟨k, hk⟩ := rfl
          rw [heq] at this; linarith
      intro k hk
      by_cases hle' : k ≤ jmin.val
      · exact hdown_z k hk hle'
      · obtain ⟨t, ht⟩ : ∃ t, jmin.val + t = k := ⟨k - jmin.val, by omega⟩
        induction t generalizing k with
        | zero => omega
        | succ t ih =>
          have hprev : u ⟨k - 1, by omega⟩ = u jmin := by
            by_cases h0 : t = 0
            · have : (⟨k - 1, by omega⟩ : Fin m) = jmin := Fin.ext (by dsimp; omega); rw [this]
            · exact ih (k - 1) (by omega) (by omega) (by omega)
          obtain ⟨hz0, hright, _⟩ := hall_zero ⟨k - 1, by omega⟩ hprev
          have := hright (by dsimp; omega)
          have heq : (⟨k - 1 + 1, by omega⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
          rw [heq] at this; linarith
    obtain ⟨hz0, hright, _⟩ := hall_zero ⟨0, by omega⟩ (hstep_zero 0 (by omega))
    have h0 := hrow ⟨0, by omega⟩
    rw [dif_pos (by omega : 0 < m - 1), dif_neg (by omega : ¬ 0 < 0), Pi.single_eq_same,
      hstep_zero 0 (by omega), hz0, hright (by dsimp; omega)] at h0
    norm_num at h0
  have hdec1 : ∀ k : ℕ, (hk : k < m - 1) → u ⟨k + 1, by omega⟩ < u ⟨k, by omega⟩ := fun k hk => by
    have hd := hdiff_eq k hk
    have hpos : 0 < ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => k < j.val), u j :=
      Finset.sum_pos (fun j _ => hu_pos j) ⟨⟨k + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    have : 0 < w ⟨k, hk⟩ * (u ⟨k, by omega⟩ - u ⟨k + 1, by omega⟩) := by rw [hd]; exact mul_pos hμ hpos
    nlinarith [hw ⟨k, hk⟩]
  have hstrict : ∀ i j : Fin m, i < j → u j < u i := by
    intro i j hij
    obtain ⟨t, ht⟩ : ∃ t, i.val + t + 1 = j.val := ⟨j.val - i.val - 1, by omega⟩
    induction t generalizing j with
    | zero =>
      have : j = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this]; exact hdec1 i.val (by omega)
    | succ t ih =>
      have h1 := hdec1 (j.val - 1) (by omega)
      have h2 := ih ⟨j.val - 1, by omega⟩ (by change i.val < j.val - 1; omega) (by dsimp; omega)
      have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      rw [heq] at h1; linarith
  have hρ_lb : (n : ℝ) / κ * ∑ k : Fin (m - 1), ((m - 1 - k.val : ℕ) : ℝ) / r k ≤
      u ⟨0, by omega⟩ / u ⟨m - 1, by omega⟩ - 1 := by
    have htel : u ⟨0, by omega⟩ - u ⟨m - 1, by omega⟩ =
        ∑ k : Fin (m - 1), (u ⟨k.val, by omega⟩ - u ⟨k.val + 1, by omega⟩) := by
      have : ∀ p : ℕ, (hp : p < m) → u ⟨0, by omega⟩ - u ⟨p, hp⟩ =
          ∑ k : Fin p, (u ⟨k.val, by omega⟩ - u ⟨k.val + 1, by omega⟩) := fun p hp => by
        induction p with
        | zero => simp
        | succ p ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [← ih (by omega)]; ring
      exact this (m - 1) (by omega)
    have hstep_lb : ∀ k : Fin (m - 1),
        (n : ℝ) / κ * (((m - 1 - k.val : ℕ) : ℝ) / r k) * u ⟨m - 1, by omega⟩ ≤
        u ⟨k.val, by omega⟩ - u ⟨k.val + 1, by omega⟩ := by
      intro k
      have hd := hdiff_eq k.val k.isLt
      have hsum_lb : ((m - 1 - k.val : ℕ) : ℝ) * u ⟨m - 1, by omega⟩ ≤
          ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => k.val < j.val), u j := by
        calc _ = ∑ _j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => k.val < j.val), u ⟨m - 1, by omega⟩ := by
              rw [Finset.sum_const, nsmul_eq_mul]; congr 1
              have hc : ((Finset.univ : Finset (Fin m)).filter (fun j => k.val < j.val)).card = m - 1 - k.val := by
                have hbij : ((Finset.univ : Finset (Fin m)).filter (fun j => k.val < j.val)).card =
                    (Finset.Ioo k.val m).card :=
                  Finset.card_bij (fun j _ => j.val)
                    (fun j hj => Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
                    (fun _ _ _ _ h => Fin.ext h)
                    (fun x hx => ⟨⟨x, (Finset.mem_Ioo.mp hx).2⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ioo.mp hx).1⟩, rfl⟩)
                rw [hbij, Nat.card_Ioo]; omega
              exact_mod_cast hc.symm
          _ ≤ _ := Finset.sum_le_sum fun j _ => by
              by_cases hj : j.val = m - 1
              · rw [show j = ⟨m - 1, by omega⟩ from Fin.ext hj]
              · exact (hstrict j ⟨m - 1, by omega⟩ (by change j.val < m - 1; omega)).le
      have hwk : 0 < w k := hw k
      have hrk : 0 < r k := lt_of_lt_of_le one_pos (hr1 k)
      have hratio : (n : ℝ) / κ * (1 / r k) ≤ μ / w k := by
        dsimp [κ]
        have heq : (n : ℝ) / (L / μ) * (1 / r k) = μ / (r k * L / (n : ℝ)) := by
          field_simp [hμ.ne', hL_pos.ne', hn_pos.ne', hrk.ne']
        rw [heq]; exact div_le_div_of_nonneg_left hμ.le hwk (hw_ub k)
      have h1 : μ / w k * (((m - 1 - k.val : ℕ) : ℝ) * u ⟨m - 1, by omega⟩) ≤
          u ⟨k.val, by omega⟩ - u ⟨k.val + 1, by omega⟩ := by
        rw [show μ / w k * (((m - 1 - k.val : ℕ) : ℝ) * u ⟨m - 1, by omega⟩) =
            (μ * (((m - 1 - k.val : ℕ) : ℝ) * u ⟨m - 1, by omega⟩)) / w k by ring,
          div_le_iff₀ hwk, mul_comm _ (w k), hd]
        exact mul_le_mul_of_nonneg_left hsum_lb hμ.le
      calc _ = ((n : ℝ) / κ * (1 / r k)) * (((m - 1 - k.val : ℕ) : ℝ) * u ⟨m - 1, by omega⟩) := by ring
        _ ≤ (μ / w k) * (((m - 1 - k.val : ℕ) : ℝ) * u ⟨m - 1, by omega⟩) :=
            mul_le_mul_of_nonneg_right hratio (mul_nonneg (Nat.cast_nonneg _) (hu_pos _).le)
        _ ≤ _ := h1
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin (m - 1)))) => hstep_lb k
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← htel] at hsum
    have hum : 0 < u ⟨m - 1, by omega⟩ := hu_pos ⟨m - 1, by omega⟩
    rw [le_sub_iff_add_le, show (n : ℝ) / κ * ∑ k, ((m - 1 - k.val : ℕ) : ℝ) / r k + 1 =
        ((n : ℝ) / κ * (∑ k, ((m - 1 - k.val : ℕ) : ℝ) / r k) * u ⟨m - 1, by omega⟩ + u ⟨m - 1, by omega⟩) /
        u ⟨m - 1, by omega⟩ by field_simp [hum.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hum.le
  have hS_lb : max S (S ^ 2 / 2) ≤ ∑ k : Fin (m - 1), ((m - 1 - k.val : ℕ) : ℝ) / r k := by
    refine max_le ?_ ?_
    · exact Finset.sum_le_sum fun k _ => by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ m - 1 - k.val)) (lt_of_lt_of_le one_pos (hr1 k)).le
    · have hind : ∀ (p : ℕ) (t : Fin p → ℝ), (∀ j, 0 ≤ t j) → (∀ j, t j ≤ 1) →
          (∑ j : Fin p, t j) ^ 2 ≤ 2 * ∑ j : Fin p, ((j.val + 1 : ℕ) : ℝ) * t j := by
        intro p; induction p with
        | zero => intro _ _ _; simp
        | succ p ih =>
          intro t h0 h1
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have hprev := ih (fun j => t j.castSucc) (fun j => h0 j.castSucc) (fun j => h1 j.castSucc)
          have hSp_le : ∑ j : Fin p, t j.castSucc ≤ (p : ℝ) := by
            calc _ ≤ ∑ _j : Fin p, (1 : ℝ) := Finset.sum_le_sum fun j _ => h1 j.castSucc
              _ = p := by simp
          simp only [Fin.val_castSucc, Fin.val_last]
          push_cast at hprev ⊢
          set s := ∑ j : Fin p, t j.castSucc
          set a := t (Fin.last p)
          have ha0 : 0 ≤ a := h0 (Fin.last p)
          have ha1 : a ≤ 1 := h1 (Fin.last p)
          have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
          nlinarith only [hprev, hSp_le, ha0, ha1, hp0]
      have hreidx : ∑ k : Fin (m - 1), ((m - 1 - k.val : ℕ) : ℝ) / r k =
          ∑ j : Fin (m - 1), ((j.val + 1 : ℕ) : ℝ) * (r ⟨m - 2 - j.val, by omega⟩)⁻¹ :=
        Finset.sum_bij (fun k _ => ⟨m - 2 - k.val, by omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun k1 _ k2 _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j _ => ⟨⟨m - 2 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun k _ => by
            have heq : m - 1 - k.val = m - 2 - k.val + 1 := by omega
            have hkeq : (⟨m - 2 - (m - 2 - k.val), by omega⟩ : Fin (m - 1)) = k := Fin.ext (by dsimp; omega)
            rw [heq, hkeq, div_eq_mul_inv])
      have hS_reidx : S = ∑ j : Fin (m - 1), (r ⟨m - 2 - j.val, by omega⟩)⁻¹ :=
        Finset.sum_bij (fun k _ => ⟨m - 2 - k.val, by omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun k1 _ k2 _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j _ => ⟨⟨m - 2 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun k _ => congrArg (fun x => (r x)⁻¹) (Fin.ext (by dsimp; omega)))
      have hbd := hind (m - 1) (fun j => (r ⟨m - 2 - j.val, by omega⟩)⁻¹)
        (fun j => inv_nonneg.mpr (lt_of_lt_of_le one_pos (hr1 _)).le)
        (fun j => inv_le_one_of_one_le₀ (hr1 _))
      rw [hreidx, hS_reidx]; linarith
  refine ⟨u, hHu', hstrict, hu_pos, hρ_lb, hS_lb, fun hbud => ?_⟩
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ => inv_nonneg.mpr (lt_of_lt_of_le one_pos (hr1 k)).le
  have h1 : h * ((n : ℝ) * S) ≤ L * κ := by
    have : (n : ℝ) / κ * S ≤ u ⟨0, by omega⟩ / u ⟨m - 1, by omega⟩ - 1 :=
      le_trans (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) hS_lb) (by positivity)) hρ_lb
    have hmul : h * ((n : ℝ) / κ * S) ≤ L := le_trans (mul_le_mul_of_nonneg_left this hh0) hbud
    calc h * ((n : ℝ) * S) = h * ((n : ℝ) / κ * S) * κ := by field_simp [hκ_pos.ne']
      _ ≤ L * κ := mul_le_mul_of_nonneg_right hmul hκ_pos.le
  have h2 : h * ((n : ℝ) * S) ≤ L * Real.sqrt (2 * (n : ℝ) * κ) := by
    have hS2 : h * ((n : ℝ) * S ^ 2) ≤ 2 * L * κ := by
      have : (n : ℝ) / κ * (S ^ 2 / 2) ≤ u ⟨0, by omega⟩ / u ⟨m - 1, by omega⟩ - 1 :=
        le_trans (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) hS_lb) (by positivity)) hρ_lb
      have hmul : h * ((n : ℝ) / κ * (S ^ 2 / 2)) ≤ L := le_trans (mul_le_mul_of_nonneg_left this hh0) hbud
      have := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ 2 * κ)
      calc h * ((n : ℝ) * S ^ 2) = h * ((n : ℝ) / κ * (S ^ 2 / 2)) * (2 * κ) := by field_simp [hκ_pos.ne']
        _ ≤ 2 * L * κ := by linarith
    have hlin : h * ((n : ℝ) * S) ≤ L * ((n : ℝ) * S) := mul_le_mul_of_nonneg_right hhL (by positivity)
    have hsq : (h * ((n : ℝ) * S)) ^ 2 ≤ (L * Real.sqrt (2 * (n : ℝ) * κ)) ^ 2 := by
      conv_rhs => rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc (h * ((n : ℝ) * S)) ^ 2 = (h * ((n : ℝ) * S)) * (h * ((n : ℝ) * S)) := sq _
        _ ≤ (L * ((n : ℝ) * S)) * (h * ((n : ℝ) * S)) := mul_le_mul_of_nonneg_right hlin (by positivity)
        _ = L * (n : ℝ) * (h * ((n : ℝ) * S ^ 2)) := by ring
        _ ≤ L * (n : ℝ) * (2 * L * κ) := mul_le_mul_of_nonneg_left hS2 (by positivity)
        _ = L ^ 2 * (2 * (n : ℝ) * κ) := by ring
    nlinarith [sq_nonneg (L * Real.sqrt (2 * (n : ℝ) * κ) - h * ((n : ℝ) * S)),
      mul_nonneg hh0 (mul_nonneg hn_pos.le hS_nn), mul_nonneg hL_pos.le (Real.sqrt_nonneg (2 * (n : ℝ) * κ))]
  exact le_trans (le_min h1 h2) (by rw [mul_min_of_nonneg _ _ hL_pos.le])

/-! ### Part 7: Boundary case `κ = 1` (`prop:boundary`) -/

private lemma part7_boundary_red {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : E × F → ℝ) (gx : E → F → E) (gy : E → F → F) (L : ℝ) (hL : 0 < L)
    (hdx : ∀ x y h, HasDerivAt (fun t : ℝ => f (x + t • h, y)) (inner ℝ (gx x y) h) 0)
    (hdy : ∀ x y k, HasDerivAt (fun t : ℝ => f (x, y + t • k)) (inner ℝ (gy x y) k) 0)
    (hlip : ∀ x y x' y',
      ‖gx x y - gx x' y'‖ ^ 2 + ‖gy x y - gy x' y'‖ ^ 2 ≤ L ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2))
    (hsc : ∀ x y y', L * ‖y - y'‖ ^ 2 ≤ -inner ℝ (gy x y - gy x y') (y - y'))
    (hinit : gy 0 0 = 0) :
    (∀ x y y', gy x y - gy x y' = -L • (y - y') ∧ gx x y = gx x y') ∧
    (∀ x y, f (x, y) = f (x, 0) - (L / 2) * ‖y‖ ^ 2) ∧
    (∀ x, IsGreatest (Set.range fun y : F => f (x, y)) (f (x, 0))) ∧
    (∀ x x', ‖gx x 0 - gx x' 0‖ ≤ L * ‖x - x'‖) := by
  have heq_grad : ∀ x y y', gy x y - gy x y' = -L • (y - y') ∧ gx x y = gx x y' := by
    intro x y y'
    set v : F := y - y'
    set dx : E := gx x y - gx x y'
    set dy : F := gy x y - gy x y'
    have h1 : L * ‖v‖ ^ 2 ≤ -inner ℝ dy v := hsc x y y'
    have h2 : (-inner ℝ dy v) ≤ ‖dy‖ * ‖v‖ := le_trans (neg_le_abs _) (abs_real_inner_le_norm dy v)
    have h3 : ‖dx‖ ^ 2 + ‖dy‖ ^ 2 ≤ L ^ 2 * ‖v‖ ^ 2 := by
      have := hlip x y x y'; simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add] at this; exact this
    have hdy_le : ‖dy‖ ≤ L * ‖v‖ := by nlinarith [sq_nonneg ‖dx‖, norm_nonneg dy, norm_nonneg v]
    have hdx_zero : ‖dx‖ = 0 := by nlinarith [norm_nonneg dx, norm_nonneg dy, norm_nonneg v]
    have hdy_eq : ‖dy + L • v‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hL, mul_pow]
      nlinarith [norm_nonneg dy, norm_nonneg v]
    have hdy_vec : dy + L • v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (dy + L • v)])
    exact ⟨eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, neg_smul] using hdy_vec),
      sub_eq_zero.mp (norm_eq_zero.mp hdx_zero)⟩
  have hgy_eq : ∀ x y, gy x y = -L • y := by
    intro x y
    have h1 : gy x y - gy x 0 = -L • (y - 0) := (heq_grad x y 0).1
    have hx0 : gy x 0 = 0 := by
      have hlin_y : ∀ y : F, gy x y - gy 0 y = gy x 0 := fun y => by
        have h1' := (heq_grad x y 0).1
        have h2' := (heq_grad 0 y 0).1
        rw [hinit] at h2'
        calc gy x y - gy 0 y = (gy x y - gy x 0) - (gy 0 y - 0) + gy x 0 := by abel
          _ = -L • (y - 0) - -L • (y - 0) + gy x 0 := by rw [h1', h2']
          _ = gy x 0 := by abel
      let g : F := gy x 0
      have hφ_eq : ∀ y : F, f (x, y) - f (0, y) = f (x, 0) - f (0, 0) + inner ℝ g y := fun y => by
        let φ : ℝ → ℝ := fun t => f (x, t • y) - f (0, t • y) - t * inner ℝ g y
        have hφ' : ∀ t : ℝ, HasDerivAt φ 0 t := fun t => by
          have hsub_d : ∀ z : E, HasDerivAt (fun s : ℝ => f (z, s • y)) (inner ℝ (gy z (t • y)) y) t := fun z => by
            have hlin : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
            have hdy' : HasDerivAt (fun s : ℝ => f (z, t • y + s • y)) (inner ℝ (gy z (t • y)) y) 0 :=
              hdy z (t • y) y
            have hc := hdy'.comp_of_eq t hlin (sub_self t).symm
            have heq : (fun s : ℝ => f (z, t • y + (s - t) • y)) = fun s => f (z, s • y) := by
              funext s; congr 2; rw [sub_smul]; abel
            have hd : inner ℝ (gy z (t • y)) y * 1 = inner ℝ (gy z (t • y)) y := mul_one _
            rw [← heq, ← hd]; exact hc
          have ht1 : HasDerivAt (fun s : ℝ => s * inner ℝ g y) (inner ℝ g y) t := by
            simpa using (hasDerivAt_id t).mul_const (inner ℝ g y)
          have hdiff := ((hsub_d x).sub (hsub_d 0)).sub ht1
          have hd0 : inner ℝ (gy x (t • y)) y - inner ℝ (gy 0 (t • y)) y - inner ℝ g y = 0 := by
            rw [← inner_sub_left, hlin_y (t • y)]; ring
          exact hd0 ▸ hdiff
        have hconst := is_const_of_deriv_eq_zero (fun t => (hφ' t).differentiableAt)
          (fun t => (hφ' t).deriv) 1 0
        simp only [φ, one_smul, zero_smul, one_mul, zero_mul, sub_zero] at hconst
        linarith
      have hψ_eq : ∀ y : F, f (x, y) - f (x, 0) = f (0, y) - f (0, 0) := fun y => by
        let ψ : ℝ → ℝ := fun s => f (s • x, y) - f (s • x, 0)
        have hψ' : ∀ s : ℝ, HasDerivAt ψ 0 s := fun s => by
          have hsub_d : ∀ z : F, HasDerivAt (fun t : ℝ => f (t • x, z)) (inner ℝ (gx (s • x) z) x) s := fun z => by
            have hlin : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id s).sub_const s
            have hdx' : HasDerivAt (fun t : ℝ => f (s • x + t • x, z)) (inner ℝ (gx (s • x) z) x) 0 :=
              hdx (s • x) z x
            have hc := hdx'.comp_of_eq s hlin (sub_self s).symm
            have heq : (fun t : ℝ => f (s • x + (t - s) • x, z)) = fun t => f (t • x, z) := by
              funext t; congr 2; rw [sub_smul]; abel
            have hd : inner ℝ (gx (s • x) z) x * 1 = inner ℝ (gx (s • x) z) x := mul_one _
            rw [← heq, ← hd]; exact hc
          have hdiff := (hsub_d y).sub (hsub_d 0)
          have hd0 : inner ℝ (gx (s • x) y) x - inner ℝ (gx (s • x) 0) x = 0 := by
            rw [(heq_grad (s • x) y 0).2, sub_self]
          exact hd0 ▸ hdiff
        have hconst := is_const_of_deriv_eq_zero (fun s => (hψ' s).differentiableAt)
          (fun s => (hψ' s).deriv) 1 0
        simp only [ψ, one_smul, zero_smul] at hconst
        linarith
      have hgg : inner ℝ g g = 0 := by linarith [hφ_eq g, hψ_eq g]
      exact inner_self_eq_zero.mp hgg
    rw [hx0, sub_zero, sub_zero] at h1; exact h1
  have hf_eq : ∀ x y, f (x, y) = f (x, 0) - (L / 2) * ‖y‖ ^ 2 := by
    intro x y
    let φ : ℝ → ℝ := fun t => f (x, t • y) + (L / 2) * t ^ 2 * ‖y‖ ^ 2
    have hφ' : ∀ t : ℝ, HasDerivAt φ 0 t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => f (x, s • y)) (inner ℝ (gy x (t • y)) y) t := by
        have hlin : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
        have hdy' : HasDerivAt (fun s : ℝ => f (x, t • y + s • y)) (inner ℝ (gy x (t • y)) y) 0 :=
          hdy x (t • y) y
        have hc := hdy'.comp_of_eq t hlin (sub_self t).symm
        have heq : (fun s : ℝ => f (x, t • y + (s - t) • y)) = fun s => f (x, s • y) := by
          funext s; congr 2; rw [sub_smul]; abel
        have hd : inner ℝ (gy x (t • y)) y * 1 = inner ℝ (gy x (t • y)) y := mul_one _
        rw [← heq, ← hd]; exact hc
      have h2 : HasDerivAt (fun s : ℝ => (L / 2) * s ^ 2 * ‖y‖ ^ 2) (L * t * ‖y‖ ^ 2) t :=
        (((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖y‖ ^ 2)).congr_deriv (by rw [Nat.cast_ofNat]; ring)
      have hd0 : inner ℝ (gy x (t • y)) y + L * t * ‖y‖ ^ 2 = 0 := by
        rw [hgy_eq, smul_smul, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
      exact hd0 ▸ h1.add h2
    have hconst := is_const_of_deriv_eq_zero (fun t => (hφ' t).differentiableAt)
      (fun t => (hφ' t).deriv) 1 0
    simp only [φ, one_smul, zero_smul, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero] at hconst
    linarith
  refine ⟨heq_grad, hf_eq, fun x => ⟨⟨0, rfl⟩, ?_⟩, fun x x' => ?_⟩
  · rintro _ ⟨y, rfl⟩; dsimp only; rw [hf_eq x y]; nlinarith only [hL, sq_nonneg ‖y‖]
  · have h := hlip x 0 x' 0
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at h
    have hsq : ‖gx x 0 - gx x' 0‖ ^ 2 ≤ (L * ‖x - x'‖) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg ‖gy x 0 - gy x' 0‖]
    nlinarith [sq_nonneg (L * ‖x - x'‖ - ‖gx x 0 - gx x' 0‖),
      norm_nonneg (gx x 0 - gx x' 0), mul_nonneg hL.le (norm_nonneg (x - x'))]

private lemma part7_spider (n : ℕ) (L Δ ε : ℝ) (T : ℕ) (Gseq gnorm2 vnorm2 enorm2 : ℕ → ℝ)
    (hn : 1 ≤ n) (hL : 0 < L) (_hΔ : 0 < Δ) (hε : 0 < ε)
    (hT : T = max 1 ⌈8 * L * Δ / ε ^ 2⌉₊)
    (hstep : ∀ t, t < T → Gseq (t + 1) ≤ Gseq t - (1 / (4 * L) / 2) * gnorm2 t -
      (1 / (4 * L) / 2) * (1 - L * (1 / (4 * L))) * vnorm2 t + (1 / (4 * L) / 2) * enorm2 t)
    (hv_nn : ∀ t, t < T → 0 ≤ vnorm2 t)
    (hgap : Gseq 0 - Gseq T ≤ Δ)
    (hvar : (∑ t ∈ Finset.range T, enorm2 t) ≤ (1 / 16 : ℝ) * ∑ t ∈ Finset.range T, vnorm2 t) :
    (∑ t ∈ Finset.range T, gnorm2 t) / (T : ℝ) ≤ ε ^ 2 ∧
    n * ((T + ⌈Real.sqrt n⌉₊ - 1) / ⌈Real.sqrt n⌉₊) + 2 * ⌈Real.sqrt n⌉₊ * T ≤
      n + 3 * ⌈Real.sqrt n⌉₊ * T := by
  set η : ℝ := 1 / (4 * L)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hLη : 1 - L * η = 3 / 4 := by dsimp [η]; field_simp [hL.ne']; ring
  have hsum := Finset.sum_le_sum fun t ht => hstep t (Finset.mem_range.mp ht)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have htel_aux : ∀ k : ℕ, ∑ t ∈ Finset.range k, (Gseq t - Gseq (t + 1)) = Gseq 0 - Gseq k := fun k => by
    induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have htel : ∑ t ∈ Finset.range T, (Gseq t - Gseq (t + 1)) = Gseq 0 - Gseq T := htel_aux T
  have htel' : ∑ t ∈ Finset.range T, Gseq (t + 1) = (∑ t ∈ Finset.range T, Gseq t) - (Gseq 0 - Gseq T) := by
    rw [← htel, Finset.sum_sub_distrib]; ring
  have hV_nn : 0 ≤ ∑ t ∈ Finset.range T, vnorm2 t := Finset.sum_nonneg fun t ht => hv_nn t (Finset.mem_range.mp ht)
  have hG_sum : η / 2 * ∑ t ∈ Finset.range T, gnorm2 t ≤ Δ := by
    rw [hLη] at hsum; nlinarith
  have hT_pos : (0 : ℝ) < T := by
    rw [hT]; exact_mod_cast lt_of_lt_of_le one_pos (le_max_left 1 _)
  have hT_ge : 8 * L * Δ / ε ^ 2 ≤ (T : ℝ) := by
    rw [hT]; exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hT_pos]
    have : ∑ t ∈ Finset.range T, gnorm2 t ≤ 8 * L * Δ := by
      have := mul_le_mul_of_nonneg_left hG_sum (by positivity : 0 ≤ 8 * L)
      have heq : 8 * L * (η / 2) = 1 := by dsimp [η]; field_simp [hL.ne']; ring
      rw [← mul_assoc, heq, one_mul] at this; exact this
    rw [div_le_iff₀ (sq_pos_of_pos hε)] at hT_ge
    nlinarith
  · set q : ℕ := ⌈Real.sqrt n⌉₊
    have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have : Real.sqrt n ≤ 0 := by simpa [q, h0] using Nat.le_ceil (Real.sqrt n)
      linarith [Real.sqrt_pos.mpr (by exact_mod_cast hn : (0 : ℝ) < n)])
    have hn_le_q2 : n ≤ q ^ 2 := by
      have h1 : Real.sqrt n ≤ q := Nat.le_ceil _
      have h2 : (n : ℝ) ≤ (q : ℝ) ^ 2 := by
        rw [← Real.sq_sqrt (Nat.cast_nonneg n)]; nlinarith [Real.sqrt_nonneg n]
      exact_mod_cast h2
    have hn_div : n * ((T + q - 1) / q) ≤ n + q * T := by
      have h1 : (T + q - 1) / q ≤ 1 + T / q := by
        by_contra hgt; push Not at hgt
        have hmul_le : q * (2 + T / q) ≤ T + q - 1 :=
          le_trans (Nat.mul_le_mul_left q (show 2 + T / q ≤ (T + q - 1) / q by omega)) (Nat.mul_div_le (T + q - 1) q)
        have hdm := Nat.div_add_mod T q
        have hml := Nat.mod_lt T hq_pos
        have hdist : 2 * q + q * (T / q) ≤ T + q - 1 := by linarith
        omega
      have h2 : n * (T / q) ≤ q * T := by
        calc n * (T / q) ≤ q ^ 2 * (T / q) := Nat.mul_le_mul_right _ hn_le_q2
          _ = q * (q * (T / q)) := by ring
          _ ≤ q * T := Nat.mul_le_mul_left q (Nat.mul_div_le T q)
      calc n * ((T + q - 1) / q) ≤ n * (1 + T / q) := Nat.mul_le_mul_left n h1
        _ = n + n * (T / q) := by ring
        _ ≤ n + q * T := Nat.add_le_add_left h2 n
    calc n * ((T + q - 1) / q) + 2 * q * T ≤ (n + q * T) + 2 * q * T := Nat.add_le_add_right hn_div _
      _ = n + 3 * q * T := by ring

end OMA.P_arxiv_2610_04944_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04944_c2.main :=
  ⟨OMA.P_arxiv_2610_04944_c2.part1_parent,
   OMA.P_arxiv_2610_04944_c2.part2_baseChain,
   OMA.P_arxiv_2610_04944_c2.part3_dualPath,
   OMA.P_arxiv_2610_04944_c2.part4_matching,
   OMA.P_arxiv_2610_04944_c2.part4_instance,
   OMA.P_arxiv_2610_04944_c2.part5_search,
   OMA.P_arxiv_2610_04944_c2.part6_iscap,
   ⟨fun {_ _} [_] [_] [_] [_] => OMA.P_arxiv_2610_04944_c2.part7_boundary_red,
    OMA.P_arxiv_2610_04944_c2.part7_spider⟩⟩
