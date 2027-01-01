import OMAStatements.S_mo_314655_c2

open OMA.S_mo_314655_c2
open Filter
open scoped ContDiff Topology

noncomputable section
namespace DelayEquation

/- 在零点实现任意给定的时间导数序列。第 n 项的前 n 个导数
   同时受几何级数控制，因而每一阶都可逐项求导。 -/
private def mono (a : ℝ) (n : ℕ) (t : ℝ) :=
  a / n.factorial * (cutoff t * t ^ n)

private lemma smoothMono (a : ℝ) (n : ℕ) : ContDiff ℝ ∞ (mono a n) :=
  contDiff_const.mul (cutoff.contDiff.mul (contDiff_id.pow n))

private lemma derivTerm (a : ℝ) (n k : ℕ) (d t : ℝ) :
    iteratedDeriv k (term a n d) t =
      d ^ k * iteratedDeriv k (mono a n) (d * t) / d ^ n := by
  change iteratedDeriv k (fun u => mono a n (d * u) / d ^ n) t = _
  rw [iteratedDeriv_div_const, iteratedDeriv_comp_const_mul
    ((smoothMono a n).of_le (mod_cast (ENat.natCast_lt_top k).le) : ContDiff ℝ k (mono a n))]

private lemma atZero (a : ℝ) (n k : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    iteratedDeriv k (term a n d) 0 = if k = n then a else 0 := by
  have he : mono a n =ᶠ[𝓝 0] fun t => a / n.factorial * t ^ n := by
    filter_upwards [cutoff.eventuallyEq_one] with t ht
    change cutoff t = 1 at ht
    simp [mono, ht]
  rw [derivTerm, mul_zero, he.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_pow_zero]
  split
  · subst k
    have hd' : 0 < d := by linarith
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · simp

private lemma dilation (a : ℝ) (n : ℕ) :
    ∃ d : ℝ, 1 ≤ d ∧ ∃ v : ℕ → ℝ,
      (∀ k t, ‖iteratedDeriv k (term a n d) t‖ ≤ v k) ∧
      ∀ k, k < n → v k ≤ (1 / 2 : ℝ) ^ n := by
  have hc : HasCompactSupport (mono a n) :=
    HasCompactSupport.mul_left (cutoff.hasCompactSupport.mul_right)
  have hb (k : ℕ) : ∃ M : ℝ, ∀ t, ‖iteratedDeriv k (mono a n) t‖ ≤ M := by
    simp_rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (hc.iteratedFDeriv k).exists_bound_of_continuous
      ((smoothMono a n).continuous_iteratedFDeriv (mod_cast (ENat.natCast_lt_top k).le))
  choose M hM using hb
  let ε := (1 / 2 : ℝ) ^ n
  have hp : 0 < ε := by unfold ε; positivity
  obtain ⟨C, hC⟩ := ((Finset.range n).image fun k => M k / ε).exists_le
  let d := max 1 C
  have hd : 1 ≤ d := le_max_left _ _
  have hd' : 0 < d := lt_of_lt_of_le zero_lt_one hd
  refine ⟨d, hd, fun k => d ^ k * M k / d ^ n, ?_, ?_⟩
  · intro k t
    rw [derivTerm, norm_div, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, abs_of_pos hd']
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM k _) (by positivity)) (by positivity)
  · intro k hk
    have h : M k / ε ≤ d := le_trans
      (hC _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)) (le_max_right _ _)
    apply (div_le_iff₀ (pow_pos hd' n)).mpr
    calc
      d ^ k * M k ≤ d ^ k * (d * ε) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp h) (by positivity)
      _ = ε * d ^ (k + 1) := by ring
      _ ≤ ε * d ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd hk) hp.le

private def Tower (a : ℕ → ℝ) (g : ℕ → ℝ → ℝ) : Prop :=
  (∀ k, g k 0 = a k) ∧ ∀ k t, HasDerivAt (g k) (g (k+1) t) t

private lemma realize (a : ℕ → ℝ) :
    ∃ g : ℕ → ℝ → ℝ, Tower a g ∧ ∃ d : ℕ → ℝ, (∀ n, 1 ≤ d n) ∧
      ∀ t, HasSum (fun n => term (a n) n (d n) t) (g 0 t) := by
  choose d hd v hv hsmall using fun n => dilation (a n) n
  let F (k n : ℕ) := iteratedDeriv k (term (a n) n (d n))
  have hs (k : ℕ) : Summable (fun n => v n k) := by
    refine Summable.of_norm_bounded_eventually
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg _).trans (hv n k 0))]
    exact hsmall n k hn
  have hs' (k : ℕ) (t : ℝ) : Summable (fun n => F k n t) :=
    Summable.of_norm_bounded (hs k) fun n => hv n k t
  refine ⟨fun k t => ∑' n, F k n t, ⟨?_, ?_⟩, d, hd, ?_⟩
  · intro k
    have he (n : ℕ) : F k n 0 = if k = n then a k else 0 := by
      unfold F
      rw [atZero _ _ _ (hd n)]
      split <;> simp_all only
    simp_rw [he]
    exact (hasSum_ite_eq' k (a k)).tsum_eq
  · intro k t
    apply hasDerivAt_tsum (g := F k) (g' := F (k+1)) (hs (k+1)) _
      (fun n y => hv n (k+1) y) (hs' k 0) t
    intro n y
    have hf : ContDiff ℝ ∞ (term (a n) n (d n)) := by
      exact ((smoothMono (a n) n).comp (contDiff_const.mul contDiff_id)).div_const _
    unfold F
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv k (mod_cast ENat.natCast_lt_top k) y).hasDerivAt
  · intro t
    simpa only [F, iteratedDeriv_zero] using (hs' 0 t).hasSum

private lemma psi_ne {α x : ℝ} (h : ⌊x / α⌋ < 0) : Ψ x ≠ 0 := by
  intro he
  have hx := (Real.exp_eq_one_iff (-x)).mp (sub_eq_zero.mp he).symm
  have : x = 0 := neg_eq_zero.mp hx
  simp [this] at h

/- 反向延拓时同时递推所有导数，使每个新点仍具有指定的初值。 -/
private def down (α : ℝ) (G : ℝ → ℕ → ℝ → ℝ) : ℕ → ℝ → ℕ → ℝ → ℝ
  | 0, x => G x
  | n+1, x => fun k t =>
    (down α G n (x + α) (k+1) t - Φ (x + α) * down α G n (x + α) k t) / Ψ (x + α)

private lemma down_spec {α : ℝ} (ha : α ≠ 0) {G : ℝ → ℕ → ℝ → ℝ}
    (hG : ∀ x, Tower (fun k => jet α k x) (G x)) (n : ℕ)
    (x : ℝ) (h : ⌊x / α⌋ = Int.negSucc n) :
    Tower (fun k => jet α k x) (down α G n x) := by
  induction n generalizing x with
  | zero => exact hG x
  | succ n ih =>
    have hy : ⌊(x + α) / α⌋ = Int.negSucc n := by
      rw [add_div, div_self ha, Int.floor_add_one, h]
      omega
    have hp : Ψ (x + α) ≠ 0 := psi_ne (α := α) (by omega)
    obtain ⟨hi, hd⟩ := ih _ hy
    constructor
    · intro k
      simp only [down, hi, jet, add_sub_cancel_right]
      field_simp
      ring
    · intro k t
      exact ((hd (k+1) t).sub ((hd k t).const_mul (Φ (x + α)))).div_const _

private def advance (x : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (Φ x * t) * (1 + ∫ u in (0 : ℝ)..t, Real.exp (-(Φ x * u)) * Ψ x * g u)

private lemma advance_deriv (x : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (advance x g) (Φ x * advance x g t + Ψ x * g t) t := by
  let w := fun u : ℝ => Real.exp (-(Φ x * u)) * Ψ x * g u
  have hw : Continuous w := by unfold w; fun_prop
  have hi := intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 t)
    (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
  have he := ((hasDerivAt_id' t).const_mul (Φ x)).exp
  convert! he.mul (hi.const_add 1) using 1
  have cancel : Real.exp (Φ x * t) * w t = Ψ x * g t := by
    unfold w
    rw [Real.exp_neg]
    field_simp
  simp only [advance, mul_one]
  rw [← cancel]
  ring

private def up (α : ℝ) (G : ℝ → ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, x => G x 0
  | n+1, x => advance x (up α G n (x - α))

private lemma up_spec {α : ℝ} {G : ℝ → ℕ → ℝ → ℝ}
    (hG : ∀ x, Tower (fun k => jet α k x) (G x)) (n : ℕ) (x : ℝ) :
    up α G n x 0 = 1 ∧ Continuous (up α G n x) := by
  induction n generalizing x with
  | zero =>
    rw [up]
    exact ⟨(hG x).1 0, continuous_iff_continuousAt.mpr fun t =>
      ((hG x).2 0 t).continuousAt⟩
  | succ n ih =>
    rw [up]
    exact ⟨by simp [advance], continuous_iff_continuousAt.mpr fun t =>
      (advance_deriv x (ih (x - α)).2 t).continuousAt⟩

/- 以 ⌊x/α⌋ 给每条轨道编号。编号 -1 对应构造级数的起点。 -/
private def branch (α : ℝ) (G : ℝ → ℕ → ℝ → ℝ) (x : ℝ) : ℤ → ℝ → ℝ
  | .negSucc n => down α G n x 0
  | .ofNat n => up α G (n+1) x

private def sol (α : ℝ) (G : ℝ → ℕ → ℝ → ℝ) (x : ℝ) :=
  branch α G x ⌊x / α⌋

private lemma prev {α : ℝ} (ha : α ≠ 0) (x : ℝ) :
    ⌊(x - α) / α⌋ = ⌊x / α⌋ - 1 := by
  rw [sub_div, div_self ha, Int.floor_sub_one]

private lemma forward {α : ℝ} (ha : α ≠ 0) (G : ℝ → ℕ → ℝ → ℝ)
    {x : ℝ} (h : 0 ≤ x / α) :
    sol α G x = advance x (sol α G (x - α)) := by
  have hn : 0 ≤ ⌊x / α⌋ := Int.floor_nonneg.mpr h
  unfold sol
  rw [prev ha]
  cases he : ⌊x / α⌋ with
  | negSucc n => omega
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [show Int.ofNat (n+1) - 1 = Int.ofNat n by
        change ((↑(n+1) : ℤ) - 1) = (n : ℤ)
        omega]
      rfl

private lemma regular {α : ℝ} (ha : α ≠ 0) {G : ℝ → ℕ → ℝ → ℝ}
    (hG : ∀ x, Tower (fun k => jet α k x) (G x)) (x : ℝ) :
    sol α G x 0 = 1 ∧ Continuous (sol α G x) := by
  unfold sol
  cases he : ⌊x / α⌋ with
  | ofNat n => exact up_spec hG (n+1) x
  | negSucc n =>
    have h := down_spec ha hG n x he
    exact ⟨h.1 0, continuous_iff_continuousAt.mpr fun t => (h.2 0 t).continuousAt⟩

private lemma equation {α : ℝ} (ha : α ≠ 0) {G : ℝ → ℕ → ℝ → ℝ}
    (hG : ∀ x, Tower (fun k => jet α k x) (G x)) (t x : ℝ) :
    HasDerivAt (sol α G x) (Φ x * sol α G x t + Ψ x * sol α G (x - α) t) t := by
  by_cases hx : 0 ≤ x / α
  · rw [forward ha G hx]
    exact advance_deriv x (regular ha hG _).2 t
  have hn : ⌊x / α⌋ < 0 := lt_of_not_ge (mt Int.floor_nonneg.mp hx)
  have hp := psi_ne hn
  unfold sol
  rw [prev ha]
  cases he : ⌊x / α⌋ with
  | ofNat n => exact (hn.not_ge (he.symm ▸ (Int.natCast_nonneg n))).elim
  | negSucc n =>
    rw [show Int.negSucc n - 1 = Int.negSucc (n+1) by omega]
    have hd := (down_spec ha hG n x he).2 0 t
    rw [show branch α G (x - α) (Int.negSucc (n+1)) t =
        (down α G n x (0+1) t - Φ x * down α G n x 0 t) / Ψ x by
          simp only [branch, down, sub_add_cancel]]
    rw [mul_div_cancel₀ _ hp, branch, add_sub_cancel]
    exact hd

end DelayEquation
open DelayEquation

theorem OMA.solution : type_of% @OMA.S_mo_314655_c2.main := by
  intro α
  by_cases ha : α = 0
  · subst α
    refine ⟨fun t x => Real.exp ((Φ x + Ψ x) * t), ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · norm_num [Φ, Ψ]
    · intro t x
      rw [sub_zero, ← add_mul]
      simpa only [mul_one, one_mul, mul_comm] using ((hasDerivAt_id' t).const_mul (Φ x + Ψ x)).exp
    · exact fun h => (h rfl).elim
    · exact fun h => (h rfl).elim
  choose G hG hseries using fun x => realize (fun k => jet α k x)
  refine ⟨fun t x => sol α G x t, fun x => (regular ha hG x).1, ?_,
    equation ha hG, ?_, ?_⟩
  · intro t
    change sol α G 0 t = 1
    rw [forward ha G (x := 0) (by simp)]
    norm_num [advance, Φ, Ψ]
  · intro _ x hl hu
    have he : ⌊x / α⌋ = Int.negSucc 0 := by
      apply Int.floor_eq_iff.mpr
      norm_num
      exact ⟨hl, hu⟩
    simp only [sol, he]
    exact hseries x
  · intro _ x hx t
    exact congrFun (forward ha G hx) t

end
