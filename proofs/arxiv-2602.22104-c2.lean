import OMAStatements.S_arxiv_2602_22104_c2
import Mathlib

/-!
Proof of arxiv-2602.22104-c2. Source of the argument: Jonas Köppl, arXiv:2602.22104, Section 5
(https://arxiv.org/abs/2602.22104): entropy production in finite boxes against the stationary product measure, a
boundary estimate from (R4), monotonicity of the bulk coefficients in the box, and divergence of the harmonic series.
The positivity of cylinder probabilities along the orbit, which the paper takes from earlier work (Girsanov), is proved
here directly: a zero of a cylinder probability is a minimum in time, so the forward equation propagates it to all
cylinders on the same box, which contradicts total mass one.
-/

namespace KP
open Finset

section fin
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}

lemma sum_flip (x : ι) (g : (ι → Fin q) → (ι → Fin q) → ℝ) :
    ∑ σ, ∑ i, g σ (Function.update σ x i) = ∑ σ, ∑ i, g (Function.update σ x i) σ := by
  rw [← Fintype.sum_prod_type' (fun σ i => g σ (Function.update σ x i)),
    ← Fintype.sum_prod_type' (fun σ i => g (Function.update σ x i) σ)]
  refine Finset.sum_bij' (fun z _ => (Function.update z.1 x z.2, z.1 x))
    (fun z _ => (Function.update z.1 x z.2, z.1 x)) ?_ ?_ ?_ ?_ ?_
  all_goals simp

lemma log_ineq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (Real.log b - Real.log a) ≤ (b - a) - (√b - √a) ^ 2 := by
  have hu : 0 < √a := Real.sqrt_pos.mpr ha
  have hv : 0 < √b := Real.sqrt_pos.mpr hb
  have ea : √a ^ 2 = a := Real.sq_sqrt ha.le
  have eb : √b ^ 2 = b := Real.sq_sqrt hb.le
  have h1 : Real.log b - Real.log a = 2 * Real.log (√b / √a) := by
    rw [Real.log_div hv.ne' hu.ne', Real.log_sqrt ha.le, Real.log_sqrt hb.le]; ring
  have h2 := Real.log_le_sub_one_of_pos (div_pos hv hu)
  have h3 : a * (√b / √a) = √a * √b := by
    rw [← ea]; field_simp; rw [Real.sqrt_sq hu.le]
  rw [h1]
  have h4 : a * (2 * Real.log (√b / √a)) ≤ a * (2 * (√b / √a - 1)) := by
    apply mul_le_mul_of_nonneg_left _ ha.le; linarith
  nlinarith

noncomputable def al (μ p : (ι → Fin q) → ℝ) (x : ι) : ℝ :=
  ∑ σ, ∑ i, μ σ * (√(p (Function.update σ x i) / μ (Function.update σ x i)) - √(p σ / μ σ)) ^ 2

noncomputable def be (μ p : (ι → Fin q) → ℝ) (x : ι) : ℝ :=
  ∑ σ, ∑ i, μ σ * |p (Function.update σ x i) / μ (Function.update σ x i) - p σ / μ σ|

lemma al_nonneg {μ p : (ι → Fin q) → ℝ} (hμ : ∀ σ, 0 < μ σ) (x : ι) : 0 ≤ al μ p x :=
  Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun i _ => mul_nonneg (hμ σ).le (sq_nonneg _)

lemma entropy_term {p0 m0 a b r s κ g : ℝ} (hκ : 0 ≤ κ) (hp : 0 < p0) (hm : 0 < m0) (ha : a = p0 / m0) (hb : 0 < b)
    (h1 : κ * p0 ≤ r) (h2 : |r * m0 - s * p0| ≤ 2 * g * p0 * m0) :
    r * (Real.log b - Real.log a) ≤
      s * (b - a) - κ * (m0 * (√b - √a) ^ 2) + 2 * (g * (m0 * |b - a|)) := by
  have ha0 : 0 < a := by rw [ha]; positivity
  have hpa : p0 = a * m0 := by rw [ha]; field_simp
  have hlog := log_ineq ha0 hb
  have hr : 0 ≤ r := (mul_nonneg hκ hp.le).trans h1
  · set ρ := r / p0 with hρ
    have hr' : r = ρ * (a * m0) := by rw [← hpa, hρ]; field_simp
    have hρκ : κ ≤ ρ := by rw [hρ, le_div_iff₀ hp]; exact h1
    have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
    have h3 : |ρ * m0 - s| ≤ 2 * g * m0 := by
      have : r * m0 - s * p0 = (ρ * m0 - s) * p0 := by rw [hr', hpa]; ring
      rw [this, abs_mul, abs_of_pos hp] at h2
      have h2' : |ρ * m0 - s| * p0 ≤ (2 * g * m0) * p0 := by linarith
      exact le_of_mul_le_mul_right h2' hp
    have h4 : (ρ * m0 - s) * (b - a) ≤ 2 * g * m0 * |b - a| :=
      calc (ρ * m0 - s) * (b - a) ≤ |(ρ * m0 - s) * (b - a)| := le_abs_self _
        _ = |ρ * m0 - s| * |b - a| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    have h5 : r * (Real.log b - Real.log a) ≤ ρ * m0 * ((b - a) - (√b - √a) ^ 2) := by
      calc r * (Real.log b - Real.log a) = ρ * m0 * (a * (Real.log b - Real.log a)) := by rw [hr']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
    have h6 : κ * (m0 * (√b - √a) ^ 2) ≤ ρ * (m0 * (√b - √a) ^ 2) :=
      mul_le_mul_of_nonneg_right hρκ (by positivity)
    nlinarith

lemma be_le {μ p : (ι → Fin q) → ℝ} (hμ : ∀ σ, 0 < μ σ) (hp : ∀ σ, 0 < p σ) (x : ι) {D lam : ℝ}
    (hD : 0 < D) (hlam : 0 < lam)
    (hδ : ∀ σ i, μ σ ≤ D * μ (Function.update σ x i)) (hs : ∑ σ, p σ = 1) :
    2 * be μ p x ≤ lam * (2 * (D + 1) * q) + al μ p x / lam := by
  have hterm : ∀ σ i, 2 * (μ σ * |p (Function.update σ x i) / μ (Function.update σ x i) - p σ / μ σ|) ≤
      lam * (2 * (D * p (Function.update σ x i) + p σ)) +
      μ σ * (√(p (Function.update σ x i) / μ (Function.update σ x i)) - √(p σ / μ σ)) ^ 2 / lam := by
    intro σ i
    set b := p (Function.update σ x i) / μ (Function.update σ x i) with hb
    set a := p σ / μ σ with ha
    have hb0 : 0 ≤ b := div_nonneg (hp _).le (hμ _).le
    have ha0 : 0 ≤ a := div_nonneg (hp _).le (hμ _).le
    have ea : √a ^ 2 = a := Real.sq_sqrt ha0
    have eb : √b ^ 2 = b := Real.sq_sqrt hb0
    have e1 : |b - a| = |√b - √a| * (√b + √a) := by
      have e0 : b - a = (√b - √a) * (√b + √a) := by linear_combination ea - eb
      rw [e0, abs_mul, abs_of_nonneg (show 0 ≤ √b + √a by positivity)]
    have e2 : 2 * (|√b - √a| * (√b + √a)) ≤ lam * (√b + √a) ^ 2 + (√b - √a) ^ 2 / lam := by
      rw [← sub_nonneg]
      have : lam * (√b + √a) ^ 2 + (√b - √a) ^ 2 / lam - 2 * (|√b - √a| * (√b + √a)) =
        (lam * (√b + √a) - |√b - √a|) ^ 2 / lam := by
        rw [← sq_abs (√b - √a)]; field_simp; ring
      rw [this]; positivity
    have e3 : (√b + √a) ^ 2 ≤ 2 * (b + a) := by nlinarith [sq_nonneg (√b - √a)]
    have e4 : μ σ * b ≤ D * p (Function.update σ x i) := by
      have := mul_le_mul_of_nonneg_right (hδ σ i) hb0
      have h' : μ (Function.update σ x i) * b = p (Function.update σ x i) := by
        rw [hb]; field_simp [(hμ (Function.update σ x i)).ne']
      calc _ ≤ _ := this
        _ = D * (μ (Function.update σ x i) * b) := by ring
        _ = _ := by rw [h']
    have e5 : μ σ * a = p σ := by rw [ha]; field_simp [(hμ σ).ne']
    have e6 : μ σ * (2 * |b - a|) ≤ μ σ * (lam * (2 * (b + a)) + (√b - √a) ^ 2 / lam) := by
      apply mul_le_mul_of_nonneg_left _ (hμ σ).le
      rw [e1]
      have := mul_le_mul_of_nonneg_left e3 hlam.le
      linarith
    have e7 : μ σ * (lam * (2 * (b + a)) + (√b - √a) ^ 2 / lam) =
      lam * (2 * (μ σ * b + μ σ * a)) + μ σ * (√b - √a) ^ 2 / lam := by ring
    have e8 : lam * (2 * (μ σ * b + μ σ * a)) ≤ lam * (2 * (D * p (Function.update σ x i) + p σ)) := by
      apply mul_le_mul_of_nonneg_left _ hlam.le
      rw [e5]; linarith
    linarith
  have h1 : ∑ σ : ι → Fin q, ∑ i : Fin q, p (Function.update σ x i) = q := by
    rw [sum_flip x (fun _ τ => p τ)]
    simp [← Finset.mul_sum, hs]
  have h2 : ∑ σ : ι → Fin q, ∑ _i : Fin q, p σ = q := by
    simp [← Finset.mul_sum, hs]
  unfold be al
  calc 2 * ∑ σ, ∑ i, μ σ * |p (Function.update σ x i) / μ (Function.update σ x i) - p σ / μ σ|
      = ∑ σ, ∑ i, 2 * (μ σ * |p (Function.update σ x i) / μ (Function.update σ x i) - p σ / μ σ|) := by
        simp only [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun i _ => hterm σ i
    _ = lam * (2 * (D * ∑ σ : ι → Fin q, ∑ i : Fin q, p (Function.update σ x i) +
          ∑ σ : ι → Fin q, ∑ _i : Fin q, p σ)) + (∑ σ, ∑ i, μ σ *
          (√(p (Function.update σ x i) / μ (Function.update σ x i)) - √(p σ / μ σ)) ^ 2) / lam := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, mul_add]
    _ = _ := by rw [h1, h2]; congr 1; ring

lemma entropy_ineq {μ p : (ι → Fin q) → ℝ} (hμ : ∀ σ, 0 < μ σ) (hp : ∀ σ, 0 < p σ)
    (r s : ι → (ι → Fin q) → Fin q → ℝ) (κ : ℝ) (hκ : 0 ≤ κ) (g : ι → ℝ)
    (h1 : ∀ x σ i, κ * p σ ≤ r x σ i)
    (h2 : ∀ x σ i, |r x σ i * μ σ - s x σ i * p σ| ≤ 2 * g x * p σ * μ σ)  :
    ∑ x, ∑ σ, ∑ i, r x σ i * (Real.log (p (Function.update σ x i) / μ (Function.update σ x i))
        - Real.log (p σ / μ σ)) ≤
      ∑ x, ∑ σ, ∑ i, s x σ i * (p (Function.update σ x i) / μ (Function.update σ x i) - p σ / μ σ)
        - κ * ∑ x, al μ p x + 2 * ∑ x, g x * be μ p x := by
  have : ∑ x, ∑ σ, ∑ i, s x σ i * (p (Function.update σ x i) / μ (Function.update σ x i) - p σ / μ σ)
        - κ * ∑ x, al μ p x + 2 * ∑ x, g x * be μ p x =
      ∑ x, ∑ σ, ∑ i, (s x σ i * (p (Function.update σ x i) / μ (Function.update σ x i) - p σ / μ σ)
        - κ * (μ σ * (√(p (Function.update σ x i) / μ (Function.update σ x i)) - √(p σ / μ σ)) ^ 2)
        + 2 * (g x * (μ σ * |p (Function.update σ x i) / μ (Function.update σ x i) - p σ / μ σ|))) := by
    simp only [al, be, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [this]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun i _ =>
    entropy_term hκ (hp σ) (hμ σ) rfl (div_pos (hp _) (hμ _)) (h1 x σ i) (h2 x σ i)

lemma conn (Q : (ι → Fin q) → Prop) (h : ∀ σ x i, Q σ → Q (Function.update σ x i)) {σ τ : ι → Fin q}
    (hσ : Q σ) : Q τ := by
  have : ∀ F : Finset ι, Q (F.piecewise τ σ) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simpa using hσ
    | insert a F _ ih => rw [Finset.piecewise_insert]; exact h _ _ _ ih
  simpa using this Finset.univ

lemma al_zero {μ p : (ι → Fin q) → ℝ} (hμ : ∀ σ, 0 < μ σ) (hp : ∀ σ, 0 < p σ)
    (h : ∀ x, al μ p x = 0) (hs : ∑ σ, p σ = 1) (hs' : ∑ σ, μ σ = 1) (σ : ι → Fin q) : p σ = μ σ := by
  have hstep : ∀ τ x i, p (Function.update τ x i) / μ (Function.update τ x i) = p τ / μ τ := by
    intro τ x i
    have h0 := h x
    unfold al at h0
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun σ _ => Finset.sum_nonneg fun i _ => mul_nonneg (hμ σ).le (sq_nonneg _))] at h0
    have h1 := h0 τ (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hμ τ).le (sq_nonneg _))] at h1
    have h2 := h1 i (Finset.mem_univ _)
    have h3 := (mul_eq_zero.mp h2).resolve_left (hμ τ).ne'
    have h4 := pow_eq_zero_iff (two_ne_zero) |>.mp h3
    have h5 := sub_eq_zero.mp h4
    exact (Real.sqrt_inj (div_pos (hp _) (hμ _)).le (div_pos (hp _) (hμ _)).le).mp h5
  have hall : ∀ τ, p τ / μ τ = p σ / μ σ := fun τ =>
    conn (fun τ => p τ / μ τ = p σ / μ σ) (fun τ x i hτ => (hstep τ x i).trans hτ) (σ := σ) rfl
  have h6 : ∀ τ, p τ = p σ / μ σ * μ τ := fun τ => by rw [← hall τ]; field_simp [(hμ τ).ne']
  have h7 : p σ / μ σ = 1 := by
    have : ∑ τ, p τ = p σ / μ σ * ∑ τ, μ τ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => h6 τ
    rw [hs, hs', mul_one] at this; exact this.symm
  rw [h6 σ, h7, one_mul]

lemma phi_sub {β : Type*} (s : Finset β) (u v : β → ℝ) (hu : ∀ b, 0 ≤ u b) (hv : ∀ b, 0 ≤ v b) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : (√(ρ * ∑ b ∈ s, u b) - √(∑ b ∈ s, v b)) ^ 2 ≤ ∑ b ∈ s, (√(ρ * u b) - √(v b)) ^ 2 := by
  have hcs := Real.sum_sqrt_mul_sqrt_le s (f := fun b => ρ * u b) (g := v)
    (fun b => mul_nonneg hρ (hu b)) hv
  have e1 : ∑ b ∈ s, (√(ρ * u b) - √(v b)) ^ 2 =
      ρ * ∑ b ∈ s, u b + ∑ b ∈ s, v b - 2 * ∑ b ∈ s, √(ρ * u b) * √(v b) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sub_sq, Real.sq_sqrt (mul_nonneg hρ (hu b)), Real.sq_sqrt (hv b)]; ring
  rw [e1, sub_sq, Real.sq_sqrt (mul_nonneg hρ (Finset.sum_nonneg fun b _ => hu b)),
    Real.sq_sqrt (Finset.sum_nonneg fun b _ => hv b)]
  simp only [← Finset.mul_sum] at hcs
  linarith

/-- product weight -/
noncomputable def pw (m : ι → Fin q → ℝ) (σ : ι → Fin q) : ℝ := ∏ x, m x (σ x)

lemma pw_pos {m : ι → Fin q → ℝ} (hm : ∀ x i, 0 < m x i) (σ : ι → Fin q) : 0 < pw m σ :=
  Finset.prod_pos fun x _ => hm x _

lemma pw_update (m : ι → Fin q → ℝ) (σ : ι → Fin q) (x : ι) (i : Fin q) :
    pw m σ * m x i = pw m (Function.update σ x i) * m x (σ x) := by
  unfold pw
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x), ← Finset.mul_prod_erase _ (fun y => m y (Function.update σ x i y)) (Finset.mem_univ x)]
  have : ∏ y ∈ Finset.univ.erase x, m y (Function.update σ x i y) = ∏ y ∈ Finset.univ.erase x, m y (σ y) :=
    Finset.prod_congr rfl fun y hy => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
  rw [this, Function.update_self]; ring

lemma al_pw {m : ι → Fin q → ℝ} (hm : ∀ x i, 0 < m x i) (p : (ι → Fin q) → ℝ) (x : ι) :
    al (pw m) p x = ∑ σ, ∑ i, (√(m x (σ x) / m x i * p (Function.update σ x i)) - √(p σ)) ^ 2 := by
  unfold al
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => ?_
  have h0 := pw_pos hm σ
  have h1 := pw_pos hm (Function.update σ x i)
  have h2 := pw_update m σ x i
  have h3 := hm x i
  have e1 : m x (σ x) / m x i * p (Function.update σ x i) =
      pw m σ * (p (Function.update σ x i) / pw m (Function.update σ x i)) := by
    field_simp
    linear_combination (-p (Function.update σ x i)) * h2
  have e2 : p σ = pw m σ * (p σ / pw m σ) := by field_simp
  have e3 : √(p σ) = √(pw m σ) * √(p σ / pw m σ) := by rw [← Real.sqrt_mul h0.le, ← e2]
  rw [e1, e3, Real.sqrt_mul h0.le, ← mul_sub, mul_pow, Real.sq_sqrt h0.le]

lemma al_mono {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι) (he : Function.Injective e)
    {m : ι → Fin q → ℝ} (hm : ∀ x i, 0 < m x i) (p : (ι → Fin q) → ℝ) (p' : (κ → Fin q) → ℝ)
    (hp : ∀ σ, 0 ≤ p σ) (hpp : ∀ τ, p' τ = ∑ σ with σ ∘ e = τ, p σ) (x : κ) :
    al (pw fun y => m (e y)) p' x ≤ al (pw m) p (e x) := by
  rw [al_pw (fun y i => hm (e y) i), al_pw hm]
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : ι → Fin q => σ ∘ e)]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have e1 : p' (Function.update τ x i) = ∑ σ with σ ∘ e = τ, p (Function.update σ (e x) i) := by
    rw [hpp]
    refine Finset.sum_bij' (fun σ _ => Function.update σ (e x) (τ x)) (fun σ _ => Function.update σ (e x) i) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [Function.update_comp_eq_of_injective _ he, hσ]; simp
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [Function.update_comp_eq_of_injective _ he, hσ]
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have : σ (e x) = i := by simpa using congrFun hσ x
      simp [← this]
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have : σ (e x) = τ x := by simpa using congrFun hσ x
      simp [← this]
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have : σ (e x) = i := by simpa using congrFun hσ x
      simp [← this]
  rw [e1, hpp τ]
  refine (phi_sub _ _ _ (fun σ => hp _) (fun σ => hp _) (div_pos (hm _ _) (hm _ _)).le).trans ?_
  refine le_of_eq (Finset.sum_congr rfl fun σ hσ => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  rw [← hσ]; rfl

end fin

lemma seq_lemma {X : Type*} [DecidableEq X] (Λ : ℕ → Finset X) (hΛ : ∀ k n, k ≤ n → Λ k ⊆ Λ n)
    (a g : ℕ → X → ℝ) (ha : ∀ n x, 0 ≤ a n x) (hg : ∀ n x, 0 ≤ g n x)
    (hmono : ∀ k n x, k ≤ n → x ∈ Λ k → a k x ≤ a n x) (B M : ℝ) (hM : 0 ≤ M)
    (hB : ∀ N x, ∑ k ∈ Finset.Icc 1 N, (if x ∈ Λ k then g k x else 0) ≤ B)
    (hmain : ∀ n : ℕ, 1 ≤ n → (∑ x ∈ Λ n, a n x) ^ 2 ≤ M * n * ∑ x ∈ Λ n, g n x * a n x) :
    ∀ n : ℕ, 1 ≤ n → ∑ x ∈ Λ n, a n x = 0 := by
  set δ : ℕ → ℝ := fun n => ∑ x ∈ Λ n, g n x * a n x with hδ
  have hδ0 : ∀ n, 0 ≤ δ n := fun n => Finset.sum_nonneg fun x _ => mul_nonneg (hg _ _) (ha _ _)
  set S : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 1 n, δ k with hS
  have hS0 : ∀ n, 0 ≤ S n := fun n => Finset.sum_nonneg fun k _ => hδ0 k
  have hSA : ∀ N, S N ≤ B * ∑ x ∈ Λ N, a N x := by
    intro N
    calc S N ≤ ∑ k ∈ Finset.Icc 1 N, ∑ x ∈ Λ N, (if x ∈ Λ k then g k x else 0) * a N x := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkN := (Finset.mem_Icc.mp hk).2
          calc δ k ≤ ∑ x ∈ Λ k, (if x ∈ Λ k then g k x else 0) * a N x := by
                refine Finset.sum_le_sum fun x hx => ?_
                rw [if_pos hx]
                exact mul_le_mul_of_nonneg_left (hmono k N x hkN hx) (hg _ _)
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (hΛ k N hkN) fun x _ hx => by
                rw [if_neg hx, zero_mul]
      _ = ∑ x ∈ Λ N, (∑ k ∈ Finset.Icc 1 N, (if x ∈ Λ k then g k x else 0)) * a N x := by
          rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      _ ≤ ∑ x ∈ Λ N, B * a N x :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hB N x) (ha _ _)
      _ = _ := by rw [Finset.mul_sum]
  set C : ℝ := B ^ 2 * M + 1 with hC
  have hC0 : 0 < C := by positivity
  have hkey : ∀ N : ℕ, 1 ≤ N → S N ^ 2 ≤ C * N * δ N := by
    intro N hN
    have h1 : S N ^ 2 ≤ (B * ∑ x ∈ Λ N, a N x) ^ 2 := pow_le_pow_left₀ (hS0 N) (hSA N) 2
    have h2 := mul_le_mul_of_nonneg_left (hmain N hN) (sq_nonneg B)
    have h3 : 0 ≤ (N : ℝ) * δ N := mul_nonneg (Nat.cast_nonneg _) (hδ0 N)
    calc S N ^ 2 ≤ B ^ 2 * (∑ x ∈ Λ N, a N x) ^ 2 := by rw [← mul_pow]; exact h1
      _ ≤ B ^ 2 * (M * N * δ N) := h2
      _ ≤ _ := by rw [hC]; nlinarith
  have hz : ∀ k : ℕ, 1 ≤ k → δ k = 0 := by
    intro k hk
    by_contra hne
    have hpos : 0 < δ k := lt_of_le_of_ne (hδ0 k) (Ne.symm hne)
    have hsucc : ∀ n, S (n + 1) = S n + δ (n + 1) := fun n => Finset.sum_Icc_succ_top (by omega) _
    have hSk : 0 < S k := lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun j _ => hδ0 j) (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩))
    have hSpos : ∀ N, 0 < S (k + N) := by
      intro N
      induction N with
      | zero => exact hSk
      | succ N ih => rw [← add_assoc, hsucc]; linarith [hδ0 (k + N + 1)]
    have hstep : ∀ N : ℕ, 1 / ((N + (k + 1) : ℕ) : ℝ) ≤ C * (1 / S (k + N) - 1 / S (k + (N + 1))) := by
      intro N
      have h1 := hSpos N
      have h2 := hSpos (N + 1)
      have h3 := hkey (k + (N + 1)) (by omega)
      have h4 : S (k + (N + 1)) = S (k + N) + δ (k + (N + 1)) := hsucc (k + N)
      have h5 : ((N + (k + 1) : ℕ) : ℝ) = ((k + (N + 1) : ℕ) : ℝ) := by congr 1; omega
      have h6 : (0 : ℝ) < ((k + (N + 1) : ℕ) : ℝ) := by positivity
      rw [h5, div_sub_div _ _ h1.ne' h2.ne', mul_div_assoc', div_le_div_iff₀ h6 (mul_pos h1 h2)]
      have h7 : S (k + N) * S (k + (N + 1)) ≤ S (k + (N + 1)) ^ 2 := by
        rw [sq]; apply mul_le_mul_of_nonneg_right _ h2.le; rw [h4]; linarith [hδ0 (k + (N + 1))]
      have h8 : δ (k + (N + 1)) = S (k + (N + 1)) - S (k + N) := by linarith
      rw [h8] at h3
      linarith
    have hsum : Summable fun N : ℕ => 1 / ((N + (k + 1) : ℕ) : ℝ) := by
      refine summable_of_sum_range_le (c := C * (1 / S k)) (fun n => by positivity) fun n => ?_
      calc _ ≤ ∑ N ∈ Finset.range n, C * (1 / S (k + N) - 1 / S (k + (N + 1))) :=
            Finset.sum_le_sum fun N _ => hstep N
        _ = C * (1 / S (k + 0) - 1 / S (k + n)) := by
            rw [← Finset.mul_sum, Finset.sum_range_sub' (fun N => 1 / S (k + N))]
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ hC0.le
            have := one_div_pos.mpr (hSpos n)
            simp only [add_zero]; linarith
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (k + 1)).mp hsum)
  intro n hn
  have h := hmain n hn
  have hz' : ∑ x ∈ Λ n, g n x * a n x = 0 := hz n hn
  rw [hz', mul_zero] at h
  exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h (sq_nonneg _))

end KP

namespace KP
open MeasureTheory Filter Topology NNReal OMA.S_arxiv_2602_22104_c2

section lattice
variable {d q : ℕ}

lemma abs_sub_le_two_norm (f : C(Config d q, ℝ)) (η ξ : Config d q) : |f η - f ξ| ≤ 2 * ‖f‖ := by
  have h1 := f.norm_coe_le_norm η
  have h2 := f.norm_coe_le_norm ξ
  rw [Real.norm_eq_abs] at h1 h2
  calc |f η - f ξ| ≤ |f η| + |f ξ| := abs_sub _ _
    _ ≤ _ := by linarith

lemma osc_nonneg (y : Site d) (f : C(Config d q, ℝ)) : 0 ≤ osc y f :=
  Real.iSup_nonneg fun _ => abs_nonneg _

lemma osc_le (y : Site d) (f : C(Config d q, ℝ)) : osc y f ≤ 2 * ‖f‖ :=
  Real.iSup_le (fun _ => abs_sub_le_two_norm f _ _) (by positivity)

lemma le_osc (y : Site d) (f : C(Config d q, ℝ)) (η ξ : Config d q) (h : ∀ z, z ≠ y → η z = ξ z) :
    |f η - f ξ| ≤ osc y f :=
  le_ciSup (f := fun p : {p : Config d q × Config d q // ∀ z, z ≠ y → p.1 z = p.2 z} =>
    |f p.1.1 - f p.1.2|) ⟨2 * ‖f‖, by rintro _ ⟨p, rfl⟩; exact abs_sub_le_two_norm f _ _⟩ ⟨(η, ξ), h⟩

lemma one_le_norm_site {v : Site d} (hv : v ≠ 0) : 1 ≤ ‖v‖ := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  refine le_trans ?_ (norm_le_pi_norm v k)
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hk

lemma rate_data {c : Site d → Fin q → C(Config d q, ℝ)} (hc : RateAssumptions c) :
    ∃ (κ K : ℝ) (b : Site d → ℝ), 0 < κ ∧ 0 ≤ K ∧ (∀ x i η, κ ≤ c x i η) ∧ (∀ x i η, c x i η ≤ K) ∧
      (∀ v, 0 ≤ b v) ∧ Summable b ∧ (Summable fun v => ‖v‖ * b v) ∧
      ∀ x v i η ξ, (∀ z, z ≠ x + v → η z = ξ z) → |c x i η - c x i ξ| ≤ b v := by
  obtain ⟨κ, hκ, hpos⟩ := hc.positive
  obtain ⟨K, hK⟩ := hc.bounded
  have hK' : ∀ x, ∑ i, ‖c x i‖ ≤ K := fun x => hK ⟨x, rfl⟩
  have hK1 : ∀ x i, ‖c x i‖ ≤ K := fun x i =>
    (Finset.single_le_sum (f := fun i => ‖c x i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)).trans (hK' x)
  have hK0 : 0 ≤ K := (Finset.sum_nonneg fun i _ => norm_nonneg _).trans (hK' 0)
  set b : Site d → ℝ := fun v => ⨆ x : Site d, ∑ i, osc (x + v) (c x i) with hb
  have hb0 : ∀ v, 0 ≤ b v := fun v => Real.iSup_nonneg fun x => Finset.sum_nonneg fun i _ => osc_nonneg _ _
  have hbdd : ∀ v, BddAbove (Set.range fun x : Site d => ∑ i, osc (x + v) (c x i)) := by
    intro v
    refine ⟨2 * K, ?_⟩
    rintro _ ⟨x, rfl⟩
    calc _ ≤ ∑ i, 2 * ‖c x i‖ := Finset.sum_le_sum fun i _ => osc_le _ _
      _ = 2 * ∑ i, ‖c x i‖ := by rw [Finset.mul_sum]
      _ ≤ _ := by linarith [hK' x]
  have hsum : Summable fun v => ‖v‖ * b v := hc.shortRange
  refine ⟨κ, K, b, hκ, hK0, hpos, ?_, hb0, ?_, hsum, ?_⟩
  · intro x i η
    exact (le_abs_self _).trans (((c x i).norm_coe_le_norm η).trans (hK1 x i))
  · have h2 : Summable fun v : Site d => if v = 0 then b 0 else 0 := (hasSum_ite_eq 0 (b 0)).summable
    refine Summable.of_nonneg_of_le hb0 (fun v => ?_) (hsum.add h2)
    by_cases hv : v = 0
    · subst hv; simp
    · have := one_le_norm_site hv
      rw [if_neg hv, add_zero]
      nlinarith [hb0 v]
  · intro x v i η ξ h
    calc _ ≤ osc (x + v) (c x i) := le_osc _ _ _ _ h
      _ ≤ ∑ i, osc (x + v) (c x i) :=
        Finset.single_le_sum (f := fun i => osc (x + v) (c x i)) (fun i _ => osc_nonneg _ _) (Finset.mem_univ i)
      _ ≤ b v := le_ciSup (hbdd v) x

/-- natural-number sup norm -/
def nn (v : Site d) : ℕ := Finset.univ.sup fun k => (v k).natAbs

lemma nn_le (v : Site d) : (nn v : ℝ) ≤ ‖v‖ := by
  have : nn v ≤ ⌊‖v‖⌋₊ := by
    refine Finset.sup_le fun k _ => Nat.le_floor ?_
    have := norm_le_pi_norm v k
    rw [Int.norm_eq_abs] at this
    rw [Nat.cast_natAbs, Int.cast_abs]; exact this
  exact (Nat.cast_le.mpr this).trans (Nat.floor_le (norm_nonneg _))

noncomputable def box (d n : ℕ) : Finset (Site d) := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

lemma mem_box {n : ℕ} {x : Site d} : x ∈ box d n ↔ ∀ k, -(n : ℤ) ≤ x k ∧ x k ≤ n := by
  simp [box, Fintype.mem_piFinset]

lemma mem_box' {n : ℕ} {x : Site d} : x ∈ box d n ↔ nn x ≤ n := by
  rw [mem_box, nn, Finset.sup_le_iff]
  refine ⟨fun h k _ => ?_, fun h k => ?_⟩
  · have := h k; omega
  · have := h k (Finset.mem_univ _); omega

lemma box_mono {k n : ℕ} (h : k ≤ n) : box d k ⊆ box d n := fun x hx => by
  rw [mem_box'] at hx ⊢; omega

lemma nn_add (x v : Site d) : nn (x + v) ≤ nn x + nn v := by
  refine Finset.sup_le fun k _ => ?_
  have h1 : (x k).natAbs ≤ nn x := Finset.le_sup (f := fun k => (x k).natAbs) (Finset.mem_univ k)
  have h2 : (v k).natAbs ≤ nn v := Finset.le_sup (f := fun k => (v k).natAbs) (Finset.mem_univ k)
  have h3 : (x + v) k = x k + v k := rfl
  rw [h3]; omega

noncomputable def gam (b : Site d → ℝ) (n : ℕ) (x : Site d) : ℝ := ∑' v, if x + v ∈ box d n then 0 else b v

lemma gam_summable {b : Site d → ℝ} (hb0 : ∀ v, 0 ≤ b v) (hb : Summable b) (n : ℕ) (x : Site d) :
    Summable fun v => if x + v ∈ box d n then 0 else b v :=
  Summable.of_nonneg_of_le (fun v => by split_ifs <;> simp [hb0]) (fun v => by split_ifs <;> simp [hb0]) hb

lemma gam_nonneg {b : Site d → ℝ} (hb0 : ∀ v, 0 ≤ b v) (n : ℕ) (x : Site d) : 0 ≤ gam b n x :=
  tsum_nonneg fun v => by split_ifs <;> simp [hb0]

lemma gam_sum_n {b : Site d → ℝ} (hb0 : ∀ v, 0 ≤ b v) (hb : Summable b) (hb1 : Summable fun v => ‖v‖ * b v)
    (N : ℕ) (x : Site d) :
    ∑ k ∈ Finset.Icc 1 N, (if x ∈ box d k then gam b k x else 0) ≤ ∑' v, ‖v‖ * b v := by
  have hs : ∀ k, Summable fun v => if x ∈ box d k then (if x + v ∈ box d k then 0 else b v) else 0 := by
    intro k
    by_cases h : x ∈ box d k
    · simpa only [if_pos h] using gam_summable hb0 hb k x
    · simpa only [if_neg h] using summable_zero
  have h1 : ∀ k, (if x ∈ box d k then gam b k x else 0) =
      ∑' v, if x ∈ box d k then (if x + v ∈ box d k then 0 else b v) else 0 := by
    intro k
    by_cases h : x ∈ box d k
    · simp only [if_pos h]; rfl
    · simp only [if_neg h, tsum_zero]
  simp only [h1]
  rw [← Summable.tsum_finsetSum fun k _ => hs k]
  refine Summable.tsum_le_tsum (fun v => ?_) (summable_sum fun k _ => hs k) hb1
  calc ∑ k ∈ Finset.Icc 1 N, (if x ∈ box d k then (if x + v ∈ box d k then 0 else b v) else 0)
      = ∑ k ∈ (Finset.Icc 1 N).filter (fun k => x ∈ box d k ∧ x + v ∉ box d k), b v := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h : x ∈ box d k <;> by_cases h' : x + v ∈ box d k <;> simp [h, h']
    _ = ((Finset.Icc 1 N).filter (fun k => x ∈ box d k ∧ x + v ∉ box d k)).card * b v := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ‖v‖ * b v := by
        apply mul_le_mul_of_nonneg_right _ (hb0 v)
        refine le_trans (Nat.cast_le.mpr ?_) (nn_le v)
        have : (Finset.Icc 1 N).filter (fun k => x ∈ box d k ∧ x + v ∉ box d k) ⊆
            Finset.Ico (nn x) (nn x + nn v) := by
          intro k hk
          have hk := (Finset.mem_filter.mp hk).2
          rw [mem_box', mem_box'] at hk
          have := nn_add x v
          rw [Finset.mem_Ico]; omega
        simpa using Finset.card_le_card this

lemma card_shift (n : ℕ) (w : ℤ) :
    ((Finset.Icc (-(n : ℤ)) n).filter fun a => ¬ (-(n : ℤ) ≤ a + w ∧ a + w ≤ n)).card ≤ w.natAbs := by
  rcases le_or_gt 0 w with h | h
  · have : ((Finset.Icc (-(n : ℤ)) n).filter fun a => ¬ (-(n : ℤ) ≤ a + w ∧ a + w ≤ n)) ⊆
        Finset.Ioc (n - w) n := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at ha ⊢; omega
    refine (Finset.card_le_card this).trans ?_
    rw [Int.card_Ioc]; omega
  · have : ((Finset.Icc (-(n : ℤ)) n).filter fun a => ¬ (-(n : ℤ) ≤ a + w ∧ a + w ≤ n)) ⊆
        Finset.Ico (-(n : ℤ)) (-n - w) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at ha ⊢; omega
    refine (Finset.card_le_card this).trans ?_
    rw [Int.card_Ico]; omega

lemma card_boundary (n : ℕ) (v : Site d) :
    ((box d n).filter fun x => x + v ∉ box d n).card ≤ d * (nn v * (2 * n + 1) ^ (d - 1)) := by
  set I := Finset.Icc (-(n : ℤ)) n with hI
  set A : Fin d → Finset ℤ := fun k => I.filter fun a => ¬ (-(n : ℤ) ≤ a + v k ∧ a + v k ≤ n) with hA
  have hsub : ((box d n).filter fun x => x + v ∉ box d n) ⊆
      Finset.univ.biUnion fun k : Fin d => Fintype.piFinset (Function.update (fun _ => I) k (A k)) := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    rw [mem_box] at h2
    push Not at h2
    obtain ⟨k, hk⟩ := h2
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_univ _, ?_⟩
    rw [Fintype.mem_piFinset]
    intro j
    have hj : x j ∈ I := by rw [hI, Finset.mem_Icc]; exact mem_box.mp h1 j
    by_cases hjk : j = k
    · subst hjk
      rw [Function.update_self, hA, Finset.mem_filter]
      refine ⟨hj, fun h => ?_⟩
      have := hk h.1
      have h3 : (x + v) j = x j + v j := rfl
      omega
    · rw [Function.update_of_ne hjk]; exact hj
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _k : Fin d, nn v * (2 * n + 1) ^ (d - 1) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
        have h1 : ∏ j ∈ Finset.univ.erase k, (Function.update (fun _ => I) k (A k) j).card =
            (2 * n + 1) ^ (d - 1) := by
          rw [Finset.prod_congr rfl (g := fun _ => 2 * n + 1)]
          · simp
          · intro j hj
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), hI, Int.card_Icc]; omega
        rw [h1]
        refine Nat.mul_le_mul_right _ ((card_shift n (v k)).trans ?_)
        exact Finset.le_sup (f := fun k => (v k).natAbs) (Finset.mem_univ k)
    _ = _ := by simp

lemma gam_sum_x (hd : d = 1 ∨ d = 2) {b : Site d → ℝ} (hb0 : ∀ v, 0 ≤ b v) (hb : Summable b)
    (hb1 : Summable fun v => ‖v‖ * b v) (n : ℕ) (hn : 1 ≤ n) :
    ∑ x ∈ box d n, gam b n x ≤ 6 * n * ∑' v, ‖v‖ * b v := by
  unfold gam
  rw [← Summable.tsum_finsetSum fun x _ => gam_summable hb0 hb n x, ← hb1.tsum_mul_left]
  refine Summable.tsum_le_tsum (fun v => ?_) (summable_sum fun x _ => gam_summable hb0 hb n x) (hb1.mul_left _)
  calc ∑ x ∈ box d n, (if x + v ∈ box d n then 0 else b v)
      = ((box d n).filter fun x => x + v ∉ box d n).card * b v := by
        rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : x + v ∈ box d n <;> simp [h]
    _ ≤ (6 * n * ‖v‖) * b v := by
        apply mul_le_mul_of_nonneg_right _ (hb0 v)
        have h1 : ((box d n).filter fun x => x + v ∉ box d n).card ≤ 6 * n * nn v := by
          refine (card_boundary n v).trans ?_
          rcases hd with rfl | rfl
          · simp; nlinarith
          · simp; nlinarith
        calc (((box d n).filter fun x => x + v ∉ box d n).card : ℝ) ≤ ((6 * n * nn v : ℕ) : ℝ) :=
              Nat.cast_le.mpr h1
          _ = 6 * n * nn v := by push_cast; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (nn_le v) (by positivity)
    _ = _ := by ring

lemma osc_far {b : Site d → ℝ} (hb0 : ∀ v, 0 ≤ b v) (hb : Summable b) (x : Site d) (f : C(Config d q, ℝ))
    (hf : ∀ v η ξ, (∀ z, z ≠ x + v → η z = ξ z) → |f η - f ξ| ≤ b v) (n : ℕ) (ω ω' : Config d q)
    (h : ∀ z ∈ box d n, ω z = ω' z) : |f ω - f ω'| ≤ gam b n x := by
  set g : Site d → ℝ := fun y => if y ∈ box d n then 0 else b (y - x) with hg
  have hgx : (fun v => g ((Equiv.addLeft x) v)) = fun v => if x + v ∈ box d n then 0 else b v := by
    funext v; simp [hg]
  have hgs : Summable g := by
    rw [← (Equiv.addLeft x).summable_iff]
    exact (hgx ▸ gam_summable hb0 hb n x : Summable fun v => g ((Equiv.addLeft x) v))
  have hgt : ∑' y, g y = gam b n x := by
    rw [← (Equiv.addLeft x).tsum_eq, hgx]; rfl
  have hg0 : ∀ y, 0 ≤ g y := fun y => by simp only [hg]; split_ifs <;> simp [hb0]
  have hfin : ∀ F : Finset (Site d), |f ω - f (F.piecewise ω' ω)| ≤ ∑ y ∈ F, g y := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | insert a F ha ih =>
      rw [Finset.sum_insert ha, Finset.piecewise_insert]
      have h1 : |f (F.piecewise ω' ω) - f (Function.update (F.piecewise ω' ω) a (ω' a))| ≤ g a := by
        by_cases hab : a ∈ box d n
        · have : Function.update (F.piecewise ω' ω) a (ω' a) = F.piecewise ω' ω := by
            rw [Function.update_eq_self_iff, Finset.piecewise_eq_of_notMem _ _ _ ha, h a hab]
          rw [this]; simp [hg0]
        · simp only [hg, if_neg hab]
          refine hf (a - x) _ _ fun z hz => ?_
          have : z ≠ a := by simpa using hz
          rw [Function.update_of_ne this]
      calc _ ≤ |f ω - f (F.piecewise ω' ω)| +
            |f (F.piecewise ω' ω) - f (Function.update (F.piecewise ω' ω) a (ω' a))| := abs_sub_le _ _ _
        _ ≤ _ := by linarith
  have hlim : Tendsto (fun F : Finset (Site d) => F.piecewise ω' ω) atTop (𝓝 ω') := by
    rw [tendsto_pi_nhds]
    intro z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop {z}] with F hF
    rw [Finset.piecewise_eq_of_mem _ _ _ (hF (Finset.mem_singleton_self z))]
  have hlim2 : Tendsto (fun F : Finset (Site d) => |f ω - f (F.piecewise ω' ω)|) atTop (𝓝 |f ω - f ω'|) :=
    (tendsto_const_nhds.sub ((f.continuous.tendsto ω').comp hlim)).abs
  refine le_of_tendsto hlim2 (Eventually.of_forall fun F => (hfin F).trans ?_)
  rw [← hgt]
  exact hgs.sum_le_tsum F fun y _ => hg0 y

end lattice
end KP

namespace KP
open MeasureTheory Filter Topology NNReal OMA.S_arxiv_2602_22104_c2

section semigroup
variable {d q : ℕ}

noncomputable def cyl (Λ : Finset (Site d)) (φ : (Λ → Fin q) → ℝ) : C(Config d q, ℝ) :=
  ⟨fun ω => φ fun x => ω x, (continuous_of_discreteTopology (f := φ)).comp
    (continuous_pi fun x => continuous_apply (x : Site d))⟩

lemma cyl_apply (Λ : Finset (Site d)) (φ : (Λ → Fin q) → ℝ) (ω : Config d q) :
    cyl Λ φ ω = φ fun x => ω x := rfl

noncomputable def gen (c : Site d → Fin q → C(Config d q, ℝ)) (Λ : Finset (Site d)) (φ : (Λ → Fin q) → ℝ) :
    C(Config d q, ℝ) :=
  ∑ x : Λ, ∑ i, c x i * (cyl Λ (fun σ => φ (Function.update σ x i)) - cyl Λ φ)

lemma cyl_local (Λ : Finset (Site d)) (φ : (Λ → Fin q) → ℝ) : IsLocal (cyl Λ φ) := by
  refine ⟨Λ, fun η ξ h => ?_⟩
  rw [cyl_apply, cyl_apply]
  congr 1
  funext x
  exact h x x.2

lemma gen_eq (c : Site d → Fin q → C(Config d q, ℝ)) (Λ : Finset (Site d)) (φ : (Λ → Fin q) → ℝ)
    (η : Config d q) : gen c Λ φ η = generatorFormula c (cyl Λ φ) η := by
  unfold generatorFormula
  rw [tsum_eq_sum (s := Λ)]
  · rw [← Finset.sum_coe_sort Λ]
    unfold gen
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply, cyl_apply]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    congr 3
    funext y
    by_cases h : y = x
    · subst h; simp
    · rw [Function.update_of_ne h, Function.update_of_ne fun h' => h (Subtype.ext h')]
  · intro x hx
    refine Finset.sum_eq_zero fun i _ => ?_
    have : cyl Λ φ (Function.update η x i) = cyl Λ φ η := by
      rw [cyl_apply, cyl_apply]
      congr 1
      funext y
      rw [Function.update_of_ne]
      rintro rfl
      exact hx y.2
    rw [this, sub_self, mul_zero]

/-- integration as a linear functional -/
noncomputable def intL (ν : Measure (Config d q)) [IsProbabilityMeasure ν] : C(Config d q, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ η, f η ∂ν
  map_add' f g := by
    have h : ∀ f : C(Config d q, ℝ), Integrable (fun η => f η) ν := fun f =>
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    exact integral_add (h f) (h g)
  map_smul' a f := by
    simp only [ContinuousMap.smul_apply, RingHom.id_apply]
    exact integral_smul a fun η => f η

lemma intL_apply (ν : Measure (Config d q)) [IsProbabilityMeasure ν] (f : C(Config d q, ℝ)) :
    intL ν f = ∫ η, f η ∂ν := rfl

lemma intL_abs_le (ν : Measure (Config d q)) [IsProbabilityMeasure ν] (f : C(Config d q, ℝ)) :
    |intL ν f| ≤ ‖f‖ := by
  rw [intL_apply, ← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun η => f η) (C := ‖f‖)
    (Eventually.of_forall fun η => f.norm_coe_le_norm η)
  simpa using this

structure Evol (c : Site d → Fin q → C(Config d q, ℝ)) (ℓ : ℝ → C(Config d q, ℝ) →ₗ[ℝ] ℝ) : Prop where
  pos : ∀ t f, 0 ≤ f → 0 ≤ ℓ t f
  one : ∀ t, ℓ t 1 = 1
  cont : ∀ f, Continuous fun t => ℓ t f
  der : ∀ t, 0 < t → ∀ (Λ : Finset (Site d)) (φ : (Λ → Fin q) → ℝ),
    HasDerivAt (fun t => ℓ t (cyl Λ φ)) (ℓ t (gen c Λ φ)) t

variable {P : ℝ≥0 → C(Config d q, ℝ) →ₗ[ℝ] C(Config d q, ℝ)}

lemma contr (hP : IsMarkovSemigroup P) (t : ℝ≥0) (f : C(Config d q, ℝ)) : ‖P t f‖ ≤ ‖f‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg f)]
  intro η
  have h1 : (0 : C(Config d q, ℝ)) ≤ ‖f‖ • (1 : C(Config d q, ℝ)) - f := by
    intro ξ
    have := (le_abs_self _).trans (f.norm_coe_le_norm ξ)
    simpa using this
  have h2 : (0 : C(Config d q, ℝ)) ≤ ‖f‖ • (1 : C(Config d q, ℝ)) + f := by
    intro ξ
    have := (neg_le_abs _).trans (f.norm_coe_le_norm ξ)
    have h : 0 ≤ ‖f‖ + f ξ := by linarith
    simpa using h
  have h3 := hP.nonneg t _ h1 η
  have h4 := hP.nonneg t _ h2 η
  rw [map_sub, map_smul, hP.one] at h3
  rw [map_add, map_smul, hP.one] at h4
  simp at h3 h4
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

lemma incr (hP : IsMarkovSemigroup P) (f : C(Config d q, ℝ)) {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    P (a + h).toNNReal f - P a.toNNReal f = P a.toNNReal (P h.toNNReal f - f) := by
  rw [Real.toNNReal_add ha hh, hP.add, map_sub]

lemma diff_le (hP : IsMarkovSemigroup P) (f : C(Config d q, ℝ)) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖P s.toNNReal f - P t.toNNReal f‖ ≤ ‖P |s - t|.toNNReal f - f‖ := by
  rcases le_total s t with h | h
  · have h1 := incr hP f hs (sub_nonneg.mpr h)
    rw [add_sub_cancel] at h1
    rw [norm_sub_rev, h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact contr hP _ _
  · have h1 := incr hP f ht (sub_nonneg.mpr h)
    rw [add_sub_cancel] at h1
    rw [h1, abs_of_nonneg (sub_nonneg.mpr h)]
    exact contr hP _ _

lemma tend_zero (hP : IsMarkovSemigroup P) (f : C(Config d q, ℝ)) :
    Tendsto (fun u : ℝ≥0 => ‖P u f - f‖) (𝓝 0) (𝓝 0) := by
  have h1 := hP.rightCont f 0
  have h2 : Set.Ici (0 : ℝ≥0) = Set.univ := by ext; simp
  rw [h2, continuousWithinAt_univ] at h1
  have h3 := (h1.tendsto.sub_const f).norm
  simpa [hP.zero] using h3

lemma cont_orbit (hP : IsMarkovSemigroup P) (f : C(Config d q, ℝ)) :
    Continuous fun t : ℝ => P t.toNNReal f := by
  have key : Continuous fun t : ℝ≥0 => P t f := by
    rw [continuous_iff_continuousAt]
    intro t
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun s : ℝ≥0 => |(s : ℝ) - t|.toNNReal) (𝓝 t) (𝓝 0) := by
      have : Continuous fun s : ℝ≥0 => |(s : ℝ) - t|.toNNReal := by fun_prop
      simpa using this.tendsto t
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) ((tend_zero hP f).comp h1)
    have := diff_le hP f s.2 t.2
    simpa using this
  exact key.comp continuous_real_toNNReal

lemma der_orbit (hP : IsMarkovSemigroup P) (ν : Measure (Config d q)) [IsProbabilityMeasure ν]
    (f g : C(Config d q, ℝ)) (hfg : Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (P t f - f)) (𝓝[>] 0) (𝓝 g))
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => intL ν (P t.toNNReal f)) (intL ν (P t.toNNReal g)) t := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun s : ℝ => |s - t|.toNNReal) (𝓝[≠] t) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have : Continuous fun s : ℝ => |s - t|.toNNReal := by fun_prop
      have h := this.tendsto t
      simp only [sub_self, abs_zero, Real.toNNReal_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.toNNReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hs))
  have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp hfg).comp h1
  have h3 := ((tend_zero hP g).mono_left nhdsWithin_le_nhds).comp h1
  have h4 := h2.add h3
  rw [add_zero] at h4
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h4
  have hpos : ∀ᶠ s in 𝓝[≠] t, 0 < s := nhdsWithin_le_nhds (eventually_gt_nhds ht)
  filter_upwards [hpos, self_mem_nhdsWithin] with s hs hst
  have hst : s ≠ t := hst
  set h := |s - t| with hh
  have hh0 : 0 < h := abs_pos.mpr (sub_ne_zero.mpr hst)
  set E := ((h.toNNReal : ℝ≥0) : ℝ)⁻¹ • (P h.toNNReal f - f) - g with hE
  have hE' : P h.toNNReal f - f = h • (E + g) := by
    rw [hE, Real.coe_toNNReal _ hh0.le, sub_add_cancel, smul_smul, mul_inv_cancel₀ hh0.ne', one_smul]
  change ‖slope (fun t : ℝ => intL ν (P t.toNNReal f)) t s - intL ν (P t.toNNReal g)‖ ≤
    ‖E‖ + ‖P h.toNNReal g - g‖
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · have eh : h = t - s := by rw [hh, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    have e1 := incr hP f hs.le hh0.le
    have e1g := incr hP g hs.le hh0.le
    have e2 : s + h = t := by rw [eh]; ring
    rw [e2, hE', map_smul, map_add] at e1
    rw [e2] at e1g
    have e3 : (intL ν (P s.toNNReal f) - intL ν (P t.toNNReal f)) / (s - t) =
        intL ν (P s.toNNReal E) + intL ν (P s.toNNReal g) := by
      rw [← map_sub, ← neg_sub, e1, ← map_add, map_neg, map_smul, smul_eq_mul, ← neg_sub t s, ← eh, neg_div_neg_eq,
        mul_div_assoc, mul_comm, div_mul_cancel₀ _ hh0.ne', map_add, map_add]
    have e4 : intL ν (P s.toNNReal g) - intL ν (P t.toNNReal g) = - intL ν (P s.toNNReal (P h.toNNReal g - g)) := by
      rw [← e1g, map_sub, neg_sub]
    rw [e3, Real.norm_eq_abs, add_sub_assoc, e4]
    calc _ ≤ |intL ν (P s.toNNReal E)| + |-intL ν (P s.toNNReal (P h.toNNReal g - g))| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_neg]
        exact add_le_add ((intL_abs_le ν _).trans (contr hP _ _)) ((intL_abs_le ν _).trans (contr hP _ _))
  · have eh : h = s - t := by rw [hh, abs_of_pos (sub_pos.mpr hgt)]
    have e1 := incr hP f ht.le hh0.le
    have e2 : t + h = s := by rw [eh]; ring
    rw [e2, hE', map_smul, map_add] at e1
    have e3 : (intL ν (P s.toNNReal f) - intL ν (P t.toNNReal f)) / (s - t) =
        intL ν (P t.toNNReal E) + intL ν (P t.toNNReal g) := by
      rw [← map_sub, e1, ← map_add, map_smul, smul_eq_mul, ← eh,
        mul_div_assoc, mul_comm, div_mul_cancel₀ _ hh0.ne', map_add, map_add]
    rw [e3, Real.norm_eq_abs, add_sub_cancel_right]
    exact ((intL_abs_le ν _).trans (contr hP _ _)).trans (le_add_of_nonneg_right (norm_nonneg _))

noncomputable def orb (P : ℝ≥0 → C(Config d q, ℝ) →ₗ[ℝ] C(Config d q, ℝ)) (ν : Measure (Config d q))
    [IsProbabilityMeasure ν] (t : ℝ) : C(Config d q, ℝ) →ₗ[ℝ] ℝ := intL ν ∘ₗ P t.toNNReal

lemma orb_evol {c : Site d → Fin q → C(Config d q, ℝ)} (hP : IsMarkovSemigroup P) (hg : HasGenerator P c)
    (ν : Measure (Config d q)) [IsProbabilityMeasure ν] : Evol c (orb P ν) where
  pos t f hf := integral_nonneg fun η => hP.nonneg _ f hf η
  one t := by
    change ∫ η, P t.toNNReal 1 η ∂ν = 1
    rw [hP.one]; simp
  cont f := by
    have h1 : Continuous fun f : C(Config d q, ℝ) => intL ν f := by
      have : LipschitzWith 1 fun f : C(Config d q, ℝ) => intL ν f := by
        refine LipschitzWith.of_dist_le_mul fun f g => ?_
        rw [Real.dist_eq, ← map_sub, dist_eq_norm, NNReal.coe_one, one_mul]
        exact intL_abs_le ν _
      exact this.continuous
    exact h1.comp (cont_orbit hP f)
  der t ht Λ φ := der_orbit hP ν _ _ (hg _ _ (cyl_local Λ φ) (gen_eq c Λ φ)) t ht

lemma stat_gen {c : Site d → Fin q → C(Config d q, ℝ)} (hP : IsMarkovSemigroup P) (hg : HasGenerator P c)
    (μ : Measure (Config d q)) [IsProbabilityMeasure μ] (hμ : ∀ t f, intL μ (P t f) = intL μ f)
    (Λ : Finset (Site d)) (φ : (Λ → Fin q) → ℝ) : intL μ (gen c Λ φ) = 0 := by
  have h1 := (orb_evol hP hg μ).der 1 one_pos Λ φ
  have h2 : (fun t => orb P μ t (cyl Λ φ)) = fun _ => intL μ (cyl Λ φ) := by
    funext t; exact hμ _ _
  rw [h2] at h1
  have h3 : orb P μ 1 (gen c Λ φ) = intL μ (gen c Λ φ) := hμ _ _
  rw [← h3]
  exact h1.unique (hasDerivAt_const _ _)

end semigroup
end KP

namespace KP
open MeasureTheory Filter Topology NNReal OMA.S_arxiv_2602_22104_c2

section functional
variable {d q : ℕ}

noncomputable def dl {Λ : Finset (Site d)} (σ : Λ → Fin q) : (Λ → Fin q) → ℝ := fun τ => if τ = σ then 1 else 0

noncomputable def pm (L : C(Config d q, ℝ) →ₗ[ℝ] ℝ) (Λ : Finset (Site d)) (σ : Λ → Fin q) : ℝ :=
  L (cyl Λ (dl σ))

noncomputable def rm (L : C(Config d q, ℝ) →ₗ[ℝ] ℝ) (c : Site d → Fin q → C(Config d q, ℝ))
    (Λ : Finset (Site d)) (x : Λ) (σ : Λ → Fin q) (i : Fin q) : ℝ := L (cyl Λ (dl σ) * c x i)

lemma L_mono {L : C(Config d q, ℝ) →ₗ[ℝ] ℝ} (hL : ∀ f, 0 ≤ f → 0 ≤ L f) {f g : C(Config d q, ℝ)}
    (h : ∀ ω, f ω ≤ g ω) : L f ≤ L g := by
  have := hL (g - f) (fun ω => by simpa using h ω)
  rw [map_sub] at this; linarith

lemma dl_nonneg {Λ : Finset (Site d)} (σ τ : Λ → Fin q) : 0 ≤ dl σ τ := by
  unfold dl; split_ifs <;> norm_num

lemma pm_nonneg {L : C(Config d q, ℝ) →ₗ[ℝ] ℝ} (hL : ∀ f, 0 ≤ f → 0 ≤ L f) (Λ : Finset (Site d))
    (σ : Λ → Fin q) : 0 ≤ pm L Λ σ := hL _ fun _ => dl_nonneg _ _

lemma pm_sum {L : C(Config d q, ℝ) →ₗ[ℝ] ℝ} (h1 : L 1 = 1) (Λ : Finset (Site d)) :
    ∑ σ, pm L Λ σ = 1 := by
  unfold pm
  rw [← map_sum, ← h1]
  congr 1
  ext ω
  simp [cyl_apply, dl]

lemma gen_expand (L : C(Config d q, ℝ) →ₗ[ℝ] ℝ) (c : Site d → Fin q → C(Config d q, ℝ))
    (Λ : Finset (Site d)) (φ : (Λ → Fin q) → ℝ) :
    L (gen c Λ φ) = ∑ x : Λ, ∑ σ, ∑ i, rm L c Λ x σ i * (φ (Function.update σ x i) - φ σ) := by
  have : gen c Λ φ = ∑ x : Λ, ∑ σ : Λ → Fin q, ∑ i,
      (φ (Function.update σ x i) - φ σ) • (cyl Λ (dl σ) * c x i) := by
    unfold gen
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext ω
    simp [cyl_apply, dl, mul_comm]
  rw [this]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]; rfl

lemma gen_lin (L : C(Config d q, ℝ) →ₗ[ℝ] ℝ) (c : Site d → Fin q → C(Config d q, ℝ))
    (Λ : Finset (Site d)) (φ : (Λ → Fin q) → ℝ) :
    ∑ σ, L (gen c Λ (dl σ)) * φ σ = L (gen c Λ φ) := by
  simp only [gen_expand, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp [dl, sub_mul, Finset.sum_sub_distrib]

lemma rm_lower {L : C(Config d q, ℝ) →ₗ[ℝ] ℝ} (hL : ∀ f, 0 ≤ f → 0 ≤ L f)
    {c : Site d → Fin q → C(Config d q, ℝ)} {κ : ℝ} (hc : ∀ x i η, κ ≤ c x i η)
    (Λ : Finset (Site d)) (x : Λ) (σ : Λ → Fin q) (i : Fin q) : κ * pm L Λ σ ≤ rm L c Λ x σ i := by
  unfold pm rm
  rw [← smul_eq_mul, ← map_smul]
  refine L_mono hL fun ω => ?_
  simp only [ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul, cyl_apply]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hc _ _ _) (dl_nonneg _ _)

lemma rm_upper {L : C(Config d q, ℝ) →ₗ[ℝ] ℝ} (hL : ∀ f, 0 ≤ f → 0 ≤ L f)
    {c : Site d → Fin q → C(Config d q, ℝ)} {K : ℝ} (hc : ∀ x i η, c x i η ≤ K)
    (Λ : Finset (Site d)) (x : Λ) (σ : Λ → Fin q) (i : Fin q) : rm L c Λ x σ i ≤ K * pm L Λ σ := by
  unfold pm rm
  rw [show K * L (cyl Λ (dl σ)) = L (K • cyl Λ (dl σ)) by rw [map_smul, smul_eq_mul]]
  refine L_mono hL fun ω => ?_
  simp only [ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul, cyl_apply]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hc _ _ _) (dl_nonneg _ _)

lemma rm_near {L : C(Config d q, ℝ) →ₗ[ℝ] ℝ} (hL : ∀ f, 0 ≤ f → 0 ≤ L f)
    (c : Site d → Fin q → C(Config d q, ℝ)) (Λ : Finset (Site d)) (x : Λ) (σ : Λ → Fin q) (i : Fin q)
    (ω0 : Config d q) (h0 : (fun y : Λ => ω0 y) = σ) (g : ℝ)
    (hg : ∀ ω : Config d q, (∀ z ∈ Λ, ω z = ω0 z) → |c x i ω - c x i ω0| ≤ g) :
    |rm L c Λ x σ i - c x i ω0 * pm L Λ σ| ≤ g * pm L Λ σ := by
  have key : ∀ ω, dl σ (fun y : Λ => ω y) * |c x i ω - c x i ω0| ≤ dl σ (fun y : Λ => ω y) * g := by
    intro ω
    unfold dl
    split_ifs with h
    · rw [one_mul, one_mul]
      refine hg ω fun z hz => ?_
      have := congrFun (h.trans h0.symm) ⟨z, hz⟩
      exact this
    · simp
  rw [abs_le]
  constructor
  · have : (c x i ω0 - g) * pm L Λ σ ≤ rm L c Λ x σ i := by
      unfold pm rm
      rw [← smul_eq_mul, ← map_smul]
      refine L_mono hL fun ω => ?_
      simp only [ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul, cyl_apply]
      have h1 := key ω
      have h2 := mul_le_mul_of_nonneg_left (neg_abs_le (c x i ω - c x i ω0)) (dl_nonneg σ (fun y : Λ => ω y))
      nlinarith
    linarith
  · have : rm L c Λ x σ i ≤ (c x i ω0 + g) * pm L Λ σ := by
      unfold pm rm
      rw [show (c x i ω0 + g) * L (cyl Λ (dl σ)) = L ((c x i ω0 + g) • cyl Λ (dl σ)) by
        rw [map_smul, smul_eq_mul]]
      refine L_mono hL fun ω => ?_
      simp only [ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul, cyl_apply]
      have h1 := key ω
      have h2 := mul_le_mul_of_nonneg_left (le_abs_self (c x i ω - c x i ω0)) (dl_nonneg σ (fun y : Λ => ω y))
      nlinarith
    linarith

lemma rm_cmp {L L' : C(Config d q, ℝ) →ₗ[ℝ] ℝ} (hL : ∀ f, 0 ≤ f → 0 ≤ L f) (hL' : ∀ f, 0 ≤ f → 0 ≤ L' f)
    (c : Site d → Fin q → C(Config d q, ℝ)) (Λ : Finset (Site d)) (x : Λ) (σ : Λ → Fin q) (i : Fin q) (g : ℝ)
    (hg : ∀ ω ω0 : Config d q, (∀ z ∈ Λ, ω z = ω0 z) → |c x i ω - c x i ω0| ≤ g) :
    |rm L c Λ x σ i * pm L' Λ σ - rm L' c Λ x σ i * pm L Λ σ| ≤ 2 * g * pm L Λ σ * pm L' Λ σ := by
  classical
  set ω0 : Config d q := fun y => if h : y ∈ Λ then σ ⟨y, h⟩ else σ x with hω
  have h0 : (fun y : Λ => ω0 y) = σ := by funext y; simp [hω]
  have h1 := rm_near hL c Λ x σ i ω0 h0 g fun ω => hg ω ω0
  have h2 := rm_near hL' c Λ x σ i ω0 h0 g fun ω => hg ω ω0
  have p1 := pm_nonneg hL Λ σ
  have p2 := pm_nonneg hL' Λ σ
  have e : rm L c Λ x σ i * pm L' Λ σ - rm L' c Λ x σ i * pm L Λ σ =
      (rm L c Λ x σ i - c x i ω0 * pm L Λ σ) * pm L' Λ σ - (rm L' c Λ x σ i - c x i ω0 * pm L' Λ σ) * pm L Λ σ := by
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg p1, abs_of_nonneg p2]
  have h3 := mul_le_mul_of_nonneg_right h1 p2
  have h4 := mul_le_mul_of_nonneg_right h2 p1
  linarith

lemma pm_pos {c : Site d → Fin q → C(Config d q, ℝ)} {ℓ : ℝ → C(Config d q, ℝ) →ₗ[ℝ] ℝ} (E : Evol c ℓ)
    {κ K : ℝ} (hκ : 0 < κ) (hc : ∀ x i η, κ ≤ c x i η) (hK : ∀ x i η, c x i η ≤ K)
    (Λ : Finset (Site d)) {t : ℝ} (ht : 0 < t) (σ : Λ → Fin q) : 0 < pm (ℓ t) Λ σ := by
  have hp := E.pos t
  refine lt_of_le_of_ne (pm_nonneg hp Λ σ) fun h0 => ?_
  have hstep : ∀ (σ : Λ → Fin q) (x : Λ) (j : Fin q), pm (ℓ t) Λ σ = 0 →
      pm (ℓ t) Λ (Function.update σ x j) = 0 := by
    intro σ x j hσ
    have hmin : IsLocalMin (fun t => ℓ t (cyl Λ (dl σ))) t := by
      refine Eventually.of_forall fun s => ?_
      change pm (ℓ t) Λ σ ≤ pm (ℓ s) Λ σ
      rw [hσ]; exact pm_nonneg (E.pos s) Λ σ
    have hz := hmin.hasDerivAt_eq_zero (E.der t ht Λ (dl σ))
    rw [gen_expand] at hz
    have hr0 : ∀ x τ i, 0 ≤ rm (ℓ t) c Λ x τ i := fun x τ i =>
      (mul_nonneg hκ.le (pm_nonneg hp Λ τ)).trans (rm_lower hp hc Λ x τ i)
    have hterm : ∀ x τ i, 0 ≤ rm (ℓ t) c Λ x τ i * (dl σ (Function.update τ x i) - dl σ τ) := by
      intro x τ i
      by_cases hτ : τ = σ
      · have h1 := rm_upper hp hK Λ x τ i
        rw [hτ, hσ, mul_zero] at h1
        have h2 := hr0 x σ i
        have h3 : rm (ℓ t) c Λ x τ i = 0 := by rw [hτ]; exact le_antisymm h1 h2
        rw [h3, zero_mul]
      · have : dl σ τ = 0 := by simp [dl, hτ]
        rw [this, sub_zero]
        exact mul_nonneg (hr0 _ _ _) (dl_nonneg _ _)
    by_cases hj : j = σ x
    · rw [hj, Function.update_eq_self]; exact hσ
    · rw [Finset.sum_eq_zero_iff_of_nonneg
        (fun x _ => Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun i _ => hterm x τ i)] at hz
      have h1 := hz x (Finset.mem_univ _)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => Finset.sum_nonneg fun i _ => hterm x τ i)] at h1
      have h2 := h1 (Function.update σ x j) (Finset.mem_univ _)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm x _ i)] at h2
      have h3 := h2 (σ x) (Finset.mem_univ _)
      have h4 : Function.update σ x j ≠ σ := by
        intro h; apply hj; have := congrFun h x; simpa using this
      have h5 : dl σ (Function.update (Function.update σ x j) x (σ x)) - dl σ (Function.update σ x j) = 1 := by
        simp [dl, h4]
      rw [h5, mul_one] at h3
      have h6 := rm_lower hp hc Λ x (Function.update σ x j) (σ x)
      rw [h3] at h6
      have h7 := pm_nonneg hp Λ (Function.update σ x j)
      nlinarith
  have hall : ∀ τ, pm (ℓ t) Λ τ = 0 := fun τ =>
    conn (fun τ => pm (ℓ t) Λ τ = 0) (fun σ x i h => hstep σ x i h) h0.symm
  have := pm_sum (E.one t) Λ
  simp [hall] at this

lemma pm_restrict (L : C(Config d q, ℝ) →ₗ[ℝ] ℝ) {Δ Λ : Finset (Site d)} (h : Δ ⊆ Λ) (τ : Δ → Fin q) :
    pm L Δ τ = ∑ σ : Λ → Fin q with σ ∘ (fun y : Δ => (⟨y, h y.2⟩ : Λ)) = τ, pm L Λ σ := by
  unfold pm
  rw [← map_sum]
  congr 1
  ext ω
  simp only [cyl_apply, dl, ContinuousMap.coe_sum, Finset.sum_apply]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

lemma pm_intL (ν : Measure (Config d q)) [IsProbabilityMeasure ν] (Λ : Finset (Site d)) (σ : Λ → Fin q) :
    pm (intL ν) Λ σ = (ν.map Λ.restrict).real {σ} := by
  unfold pm
  rw [intL_apply]
  have h1 : ∫ τ, dl σ τ ∂(ν.map Λ.restrict) = ∫ η, dl σ (Λ.restrict η) ∂ν :=
    integral_map (Finset.measurable_restrict Λ).aemeasurable (Measurable.of_discrete).aestronglyMeasurable
  have h2 : (fun τ => dl σ τ) = Set.indicator {σ} 1 := by
    funext τ; by_cases h : τ = σ <;> simp [dl, h]
  rw [h2, integral_indicator_one (measurableSet_singleton σ)] at h1
  rw [h1]; rfl

lemma pm_prod (m : Site d → ProbabilityMeasure (Fin q)) (Λ : Finset (Site d)) (σ : Λ → Fin q) :
    pm (intL (Measure.infinitePi fun x => (m x : Measure (Fin q)))) Λ σ =
      pw (fun y : Λ => fun i => (m y : Measure (Fin q)).real {i}) σ := by
  rw [pm_intL, Measure.infinitePi_map_restrict, Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

lemma marg_lower {c : Site d → Fin q → C(Config d q, ℝ)} {κ K : ℝ} (hκ : 0 < κ) (hK0 : 0 ≤ K)
    (hc : ∀ x i η, κ ≤ c x i η) (hK : ∀ x i η, c x i η ≤ K)
    (m : Site d → ProbabilityMeasure (Fin q))
    (hst : ∀ (Λ : Finset (Site d)) (φ : (Λ → Fin q) → ℝ),
      intL (Measure.infinitePi fun x => (m x : Measure (Fin q))) (gen c Λ φ) = 0) (x : Site d) (j : Fin q) :
    κ / (κ + q * K) ≤ (m x : Measure (Fin q)).real {j} := by
  set μ := Measure.infinitePi fun x => (m x : Measure (Fin q)) with hμ
  have hpos : ∀ f : C(Config d q, ℝ), 0 ≤ f → 0 ≤ intL μ f := fun f hf => integral_nonneg fun η => hf η
  have hone : intL μ 1 = 1 := by rw [intL_apply]; simp
  have h1 := pm_prod m {x} (fun _ => j)
  have h2 : pw (fun y : ({x} : Finset (Site d)) => fun i => (m y : Measure (Fin q)).real {i}) (fun _ => j) =
      (m x : Measure (Fin q)).real {j} := by
    unfold pw
    rw [Finset.prod_coe_sort {x} (fun y => (m y : Measure (Fin q)).real {j}), Finset.prod_singleton]
  rw [h2] at h1
  rw [← h1, div_le_iff₀ (by positivity)]
  have h3 := hst {x} (dl fun _ => j)
  have hcyl : ∀ ω : Config d q, cyl {x} (dl fun _ => j) ω = if ω x = j then 1 else 0 := by
    intro ω
    rw [cyl_apply, dl]
    congr 1
    rw [eq_iff_iff]
    constructor
    · intro h; exact congrFun h ⟨x, Finset.mem_singleton_self x⟩
    · intro h; funext y; rw [Finset.mem_singleton.mp y.2]; exact h
  have hpt : ∀ ω : Config d q, (κ • (1 : C(Config d q, ℝ)) - (κ + q * K) • cyl {x} (dl fun _ => j)) ω ≤
      gen c {x} (dl fun _ => j) ω := by
    intro ω
    rw [gen_eq, generatorFormula, tsum_eq_single x]
    · simp only [hcyl, Function.update_self, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        ContinuousMap.one_apply, smul_eq_mul, mul_one]
      by_cases h : ω x = j
      · simp only [if_pos h]
        have : ∑ i : Fin q, -K ≤ ∑ i, c x i ω * ((if i = j then 1 else 0) - 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := hc x i ω
          have h2 := hK x i ω
          split_ifs <;> linarith
        simp at this
        linarith
      · simp only [if_neg h, sub_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        linarith [hc x j ω]
    · intro y hy
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hcyl, hcyl, Function.update_of_ne (Ne.symm hy), sub_self, mul_zero]
  have h4 := L_mono hpos hpt
  rw [h3, map_sub, map_smul, map_smul, hone] at h4
  simp only [smul_eq_mul, mul_one] at h4
  unfold pm
  linarith

end functional
end KP

namespace KP
open MeasureTheory Filter Topology NNReal OMA.S_arxiv_2602_22104_c2

lemma opt {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : ∀ lam : ℝ, 0 < lam → a ≤ lam * b + c / lam) :
    a ^ 2 ≤ 4 * b * c := by
  have h1 := discrim_le_zero (a := b) (b := -a) (c := c) (fun x => by
    rcases lt_or_ge 0 x with hx | hx
    · have h2 := mul_le_mul_of_nonneg_right (h x hx) hx.le
      have h3 : (x * b + c / x) * x = b * (x * x) + c := by field_simp
      rw [h3] at h2; linarith
    · nlinarith [mul_self_nonneg x, mul_nonneg hb (mul_self_nonneg x), mul_nonneg ha (neg_nonneg.mpr hx)])
  unfold discrim at h1
  nlinarith

section main
variable {d q : ℕ}

lemma level {c : Site d → Fin q → C(Config d q, ℝ)} {L M : C(Config d q, ℝ) →ₗ[ℝ] ℝ}
    (hL : ∀ f, 0 ≤ f → 0 ≤ L f) (hL1 : L 1 = 1) (hM : ∀ f, 0 ≤ f → 0 ≤ M f)
    {κ : ℝ} (hκ : 0 < κ) (hc : ∀ x i η, κ ≤ c x i η) {Λ : Finset (Site d)}
    (hst : ∀ φ : (Λ → Fin q) → ℝ, M (gen c Λ φ) = 0)
    (hp : ∀ σ, 0 < pm L Λ σ) (hμ : ∀ σ, 0 < pm M Λ σ) {D : ℝ} (hD : 0 < D)
    (hδ : ∀ x σ i, pm M Λ σ ≤ D * pm M Λ (Function.update σ x i))
    {g : Λ → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hg : ∀ (x : Λ) i (ω ω0 : Config d q), (∀ z ∈ Λ, ω z = ω0 z) → |c x i ω - c x i ω0| ≤ g x)
    {lam : ℝ} (hlam : 0 < lam) :
    L (gen c Λ fun σ => Real.log (pm L Λ σ / pm M Λ σ)) ≤
      ∑ x, (-κ + g x / lam) * al (pm M Λ) (pm L Λ) x + lam * (2 * (D + 1) * q * ∑ x, g x) := by
  rw [gen_expand]
  have h1 := entropy_ineq hμ hp (rm L c Λ) (rm M c Λ) κ hκ.le g (fun x σ i => rm_lower hL hc Λ x σ i)
    (fun x σ i => rm_cmp hL hM c Λ x σ i (g x) (hg x i))
  have h2 := hst fun σ => pm L Λ σ / pm M Λ σ
  rw [gen_expand] at h2
  rw [h2] at h1
  refine h1.trans ?_
  have h3 : 2 * ∑ x, g x * be (pm M Λ) (pm L Λ) x ≤
      ∑ x, g x * (lam * (2 * (D + 1) * q) + al (pm M Λ) (pm L Λ) x / lam) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_left (be_le hμ hp x hD hlam (hδ x) (pm_sum hL1 Λ)) (hg0 x)
    linarith
  have h4 : ∑ x, g x * (lam * (2 * (D + 1) * q) + al (pm M Λ) (pm L Λ) x / lam) - κ * ∑ x, al (pm M Λ) (pm L Λ) x =
      ∑ x, (-κ + g x / lam) * al (pm M Λ) (pm L Λ) x + lam * (2 * (D + 1) * q * ∑ x, g x) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  linarith

lemma ent_der {c : Site d → Fin q → C(Config d q, ℝ)} {ℓ : ℝ → C(Config d q, ℝ) →ₗ[ℝ] ℝ} (E : Evol c ℓ)
    (Λ : Finset (Site d)) (μ : (Λ → Fin q) → ℝ) (hμ : ∀ σ, 0 < μ σ) {t : ℝ} (ht : 0 < t)
    (hp : ∀ σ, 0 < pm (ℓ t) Λ σ) :
    HasDerivAt (fun t => ∑ σ, pm (ℓ t) Λ σ * Real.log (pm (ℓ t) Λ σ / μ σ))
      (ℓ t (gen c Λ fun σ => Real.log (pm (ℓ t) Λ σ / μ σ))) t := by
  have h0 : ℓ t (gen c Λ fun _ => 1) = 0 := by rw [gen_expand]; simp
  have h1 : ∀ σ ∈ (Finset.univ : Finset (Λ → Fin q)),
      HasDerivAt (fun t => pm (ℓ t) Λ σ * Real.log (pm (ℓ t) Λ σ / μ σ))
      (ℓ t (gen c Λ (dl σ)) * Real.log (pm (ℓ t) Λ σ / μ σ) + ℓ t (gen c Λ (dl σ)) * 1) t := by
    intro σ _
    have h2 : HasDerivAt (fun t => pm (ℓ t) Λ σ) (ℓ t (gen c Λ (dl σ))) t := E.der t ht Λ (dl σ)
    have h3 := h2.fun_mul ((h2.div_const (μ σ)).log (div_pos (hp σ) (hμ σ)).ne')
    refine h3.congr_deriv ?_
    have e1 := (hp σ).ne'
    have e2 := (hμ σ).ne'
    have e3 : pm (ℓ t) Λ σ * (ℓ t (gen c Λ (dl σ)) / μ σ / (pm (ℓ t) Λ σ / μ σ)) = ℓ t (gen c Λ (dl σ)) * 1 := by
      field_simp
    rw [e3]
  have h4 := HasDerivAt.fun_sum h1
  rw [Finset.sum_add_distrib, gen_lin, gen_lin (φ := fun _ => 1), h0, add_zero] at h4
  exact h4

lemma ent_cont {c : Site d → Fin q → C(Config d q, ℝ)} {ℓ : ℝ → C(Config d q, ℝ) →ₗ[ℝ] ℝ} (E : Evol c ℓ)
    (Λ : Finset (Site d)) (μ : (Λ → Fin q) → ℝ) (hμ : ∀ σ, 0 < μ σ) {s : Set ℝ}
    (hp : ∀ t ∈ s, ∀ σ, 0 < pm (ℓ t) Λ σ) :
    ContinuousOn (fun t => ℓ t (gen c Λ fun σ => Real.log (pm (ℓ t) Λ σ / μ σ))) s := by
  have : (fun t => ℓ t (gen c Λ fun σ => Real.log (pm (ℓ t) Λ σ / μ σ))) =
      fun t => ∑ σ, ℓ t (gen c Λ (dl σ)) * Real.log (pm (ℓ t) Λ σ / μ σ) := by
    funext t; rw [gen_lin]
  rw [this]
  refine continuousOn_finsetSum _ fun σ _ => (E.cont _).continuousOn.mul ?_
  have h1 : Continuous fun t => pm (ℓ t) Λ σ := E.cont _
  exact (h1.div_const _).continuousOn.log fun t ht => (div_pos (hp t ht σ) (hμ σ)).ne'

lemma al_cont {c : Site d → Fin q → C(Config d q, ℝ)} {ℓ : ℝ → C(Config d q, ℝ) →ₗ[ℝ] ℝ} (E : Evol c ℓ)
    (Λ : Finset (Site d)) (μ : (Λ → Fin q) → ℝ) (x : Λ) : Continuous fun t => al μ (pm (ℓ t) Λ) x := by
  have h1 : ∀ σ, Continuous fun t => pm (ℓ t) Λ σ := fun σ => E.cont _
  unfold al
  exact continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((((h1 _).div_const _).sqrt.sub ((h1 _).div_const _).sqrt).pow 2)

theorem per_eq (hd : d = 1 ∨ d = 2) {c : Site d → Fin q → C(Config d q, ℝ)} (hc : RateAssumptions c)
    {P : ℝ≥0 → C(Config d q, ℝ) →ₗ[ℝ] C(Config d q, ℝ)} (hP : IsMarkovSemigroup P) (hg : HasGenerator P c)
    (m : Site d → ProbabilityMeasure (Fin q))
    (hst : ∀ t f, intL (Measure.infinitePi fun x => (m x : Measure (Fin q))) (P t f) =
      intL (Measure.infinitePi fun x => (m x : Measure (Fin q))) f)
    (ν : Measure (Config d q)) [IsProbabilityMeasure ν] (T : ℝ≥0) (hT : 0 < T)
    (hν : ∀ f, intL ν (P T f) = intL ν f) :
    ν = Measure.infinitePi fun x => (m x : Measure (Fin q)) := by
  obtain ⟨κ, K, b, hκ, hK0, hpos, hK, hb0, hb, hb1, hosc⟩ := rate_data hc
  set μ := Measure.infinitePi fun x => (m x : Measure (Fin q)) with hμdef
  have hMpos : ∀ f : C(Config d q, ℝ), 0 ≤ f → 0 ≤ intL μ f := fun f hf => integral_nonneg fun η => hf η
  have hM1 : intL μ 1 = 1 := by rw [intL_apply]; simp
  have hMst : ∀ (Λ : Finset (Site d)) (φ : (Λ → Fin q) → ℝ), intL μ (gen c Λ φ) = 0 :=
    stat_gen hP hg μ hst
  have E := orb_evol hP hg ν
  set ℓ := orb P ν with hℓ
  have hT' : (0 : ℝ) < T := hT
  have hℓT : ∀ f, ℓ T f = intL ν f := by
    intro f
    change intL ν (P (T : ℝ).toNNReal f) = _
    rw [Real.toNNReal_coe, hν]
  have hℓ2T : ∀ f, ℓ (2 * T) f = ℓ T f := by
    intro f
    change intL ν (P (2 * (T : ℝ)).toNNReal f) = intL ν (P (T : ℝ).toNNReal f)
    rw [two_mul, Real.toNNReal_add hT'.le hT'.le, hP.add, Real.toNNReal_coe, hν]
  -- marginals
  set mm : Site d → Fin q → ℝ := fun x i => (m x : Measure (Fin q)).real {i} with hmm
  set ε : ℝ := κ / (κ + q * K) with hε
  have hε0 : 0 < ε := by positivity
  have hmε : ∀ x i, ε ≤ mm x i := fun x i => marg_lower hκ hK0 hpos hK m hMst x i
  have hm0 : ∀ x i, 0 < mm x i := fun x i => hε0.trans_le (hmε x i)
  have hm1 : ∀ x i, mm x i ≤ 1 := fun x i => measureReal_le_one
  have hpmM : ∀ Λ : Finset (Site d), pm (intL μ) Λ = pw fun y : Λ => mm y := fun Λ =>
    funext fun σ => pm_prod m Λ σ
  have hMp : ∀ (Λ : Finset (Site d)) σ, 0 < pm (intL μ) Λ σ := by
    intro Λ σ; rw [hpmM]; exact pw_pos (m := fun y : Λ => mm y) (fun x i => hm0 x i) σ
  have hδ : ∀ (Λ : Finset (Site d)) (x : Λ) σ i,
      pm (intL μ) Λ σ ≤ ε⁻¹ * pm (intL μ) Λ (Function.update σ x i) := by
    intro Λ x σ i
    have h1 := pw_update (fun y : Λ => mm y) σ x i
    have h2 := hMp Λ (Function.update σ x i)
    have h3 := hMp Λ σ
    rw [hpmM] at h2 h3 ⊢
    rw [← div_eq_inv_mul, le_div_iff₀ hε0]
    calc _ ≤ pw (fun y : Λ => mm y) σ * mm x i := mul_le_mul_of_nonneg_left (hmε x i) h3.le
      _ = _ := h1
      _ ≤ pw (fun y : Λ => mm y) (Function.update σ x i) * 1 := mul_le_mul_of_nonneg_left (hm1 _ _) h2.le
      _ = _ := mul_one _
  have hLp : ∀ (Λ : Finset (Site d)) (t : ℝ), 0 < t → ∀ σ, 0 < pm (ℓ t) Λ σ := fun Λ t ht σ =>
    pm_pos E hκ hpos hK Λ ht σ
  -- integrated coefficients
  set I : (n : ℕ) → box d n → ℝ := fun n x =>
    ∫ t in (T : ℝ)..(2 * T), al (pm (intL μ) (box d n)) (pm (ℓ t) (box d n)) x with hI
  have hle : (T : ℝ) ≤ 2 * T := by linarith
  have hI0 : ∀ n x, 0 ≤ I n x := fun n x =>
    intervalIntegral.integral_nonneg (μ := volume) hle fun t _ => al_nonneg (hMp _) x
  set a : ℕ → Site d → ℝ := fun n x => if h : x ∈ box d n then I n ⟨x, h⟩ else 0 with ha
  have ha0 : ∀ n x, 0 ≤ a n x := by
    intro n x; simp only [ha]; split_ifs
    · exact hI0 _ _
    · exact le_rfl
  have haI : ∀ n (x : box d n), a n x = I n x := fun n x => by simp [ha]
  have hmono : ∀ k n x, k ≤ n → x ∈ box d k → a k x ≤ a n x := by
    intro k n x hkn hx
    have hx' : x ∈ box d n := box_mono hkn hx
    simp only [ha, dif_pos hx, dif_pos hx']
    refine intervalIntegral.integral_mono_on (μ := volume) hle ((al_cont E _ _ _).intervalIntegrable _ _)
      ((al_cont E _ _ _).intervalIntegrable _ _) fun t _ => ?_
    have h1 := al_mono (fun y : box d k => (⟨y, box_mono hkn y.2⟩ : box d n))
      (fun y z h => Subtype.ext (congrArg (fun w : box d n => (w : Site d)) h)) (m := fun y : box d n => mm y)
      (fun y i => hm0 y i) (pm (ℓ t) (box d n)) (pm (ℓ t) (box d k)) (pm_nonneg (E.pos t) _)
      (pm_restrict (ℓ t) (box_mono hkn)) ⟨x, hx⟩
    rw [hpmM, hpmM]
    exact h1
  set B := ∑' v, ‖v‖ * b v with hB
  have hB0 : 0 ≤ B := tsum_nonneg fun v => mul_nonneg (norm_nonneg _) (hb0 v)
  set C : ℝ := 2 * (ε⁻¹ + 1) * q with hC
  have hC0 : 0 ≤ C := by positivity
  have hopt : ∀ n : ℕ, ∀ lam : ℝ, 0 < lam → κ * ∑ x ∈ box d n, a n x ≤
      lam * (C * (∑ x ∈ box d n, gam b n x) * T) + (∑ x ∈ box d n, gam b n x * a n x) / lam := by
    intro n lam hlam
    have h1 : ∀ t ∈ Set.Icc (T : ℝ) (2 * T), ℓ t (gen c (box d n) fun σ =>
        Real.log (pm (ℓ t) (box d n) σ / pm (intL μ) (box d n) σ)) ≤
        ∑ x : box d n, (-κ + gam b n x / lam) * al (pm (intL μ) (box d n)) (pm (ℓ t) (box d n)) x +
          lam * (C * ∑ x : box d n, gam b n x) := by
      intro t ht
      refine level (E.pos t) (E.one t) hMpos hκ hpos (hMst _) (hLp _ t (hT'.trans_le ht.1)) (hMp _)
        (inv_pos.mpr hε0) (hδ _) (fun x => gam_nonneg hb0 n x) ?_ hlam
      intro x i ω ω0 h
      exact osc_far hb0 hb x (c x i) (hosc x · i) n ω ω0 h
    have hcont := ent_cont E (box d n) (pm (intL μ) (box d n)) (hMp _) (s := Set.Icc (T : ℝ) (2 * T))
      fun t ht => hLp _ t (hT'.trans_le ht.1)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (T : ℝ)) (b := 2 * T)
      (fun t ht => by
        rw [Set.uIcc_of_le hle] at ht
        exact ent_der E (box d n) (pm (intL μ) (box d n)) (hMp _) (hT'.trans_le ht.1)
          (hLp _ t (hT'.trans_le ht.1)))
      (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hle]; exact hcont))
    have h3 : ∀ σ, pm (ℓ (2 * T)) (box d n) σ = pm (ℓ T) (box d n) σ := fun σ => hℓ2T _
    simp only [h3, sub_self] at h2
    have hcx : ∀ x : box d n, Continuous fun t : ℝ =>
        (-κ + gam b n x / lam) * al (pm (intL μ) (box d n)) (pm (ℓ t) (box d n)) x := fun x =>
      continuous_const.mul (al_cont E _ _ x)
    have hcs : Continuous fun t : ℝ => ∑ x : box d n,
        (-κ + gam b n x / lam) * al (pm (intL μ) (box d n)) (pm (ℓ t) (box d n)) x :=
      continuous_finsetSum _ fun x _ => hcx x
    have hcs2 : Continuous fun t : ℝ => ∑ x : box d n,
        (-κ + gam b n x / lam) * al (pm (intL μ) (box d n)) (pm (ℓ t) (box d n)) x +
          lam * (C * ∑ x : box d n, gam b n x) := hcs.add continuous_const
    have h4 := intervalIntegral.integral_mono_on (μ := volume) hle
      (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hle]; exact hcont))
      (hcs2.intervalIntegrable _ _) h1
    rw [h2, intervalIntegral.integral_add (hcs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_finset_sum (fun x _ => (hcx x).intervalIntegrable _ _),
      intervalIntegral.integral_const] at h4
    simp only [intervalIntegral.integral_const_mul] at h4
    rw [← Finset.sum_coe_sort (box d n) (fun x => a n x), ← Finset.sum_coe_sort (box d n) (fun x => gam b n x),
      ← Finset.sum_coe_sort (box d n) (fun x => gam b n x * a n x)]
    simp only [haI]
    have h5 : ∑ x : box d n, (-κ + gam b n x / lam) * I n x =
        -(κ * ∑ x : box d n, I n x) + (∑ x : box d n, gam b n x * I n x) / lam := by
      rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    have h6 : (0 : ℝ) ≤ ∑ x : box d n, (-κ + gam b n x / lam) * I n x +
        (2 * T - T : ℝ) • (lam * (C * ∑ x : box d n, gam b n x)) := h4
    rw [h5, smul_eq_mul] at h6
    linarith
  have hzero := seq_lemma (box d) (fun k n h => box_mono h) a (gam b) ha0 (fun n x => gam_nonneg hb0 n x) hmono B
    (24 * C * B * T / κ ^ 2) (by positivity) (gam_sum_n hb0 hb hb1) (by
      intro n hn
      have hA0 : 0 ≤ ∑ x ∈ box d n, a n x := Finset.sum_nonneg fun x _ => ha0 n x
      have hG0 : 0 ≤ ∑ x ∈ box d n, gam b n x := Finset.sum_nonneg fun x _ => gam_nonneg hb0 n x
      have hS0 : 0 ≤ ∑ x ∈ box d n, gam b n x * a n x :=
        Finset.sum_nonneg fun x _ => mul_nonneg (gam_nonneg hb0 n x) (ha0 n x)
      have h1 := opt (mul_nonneg hκ.le hA0) (by positivity) hS0 (hopt n)
      have h2 := gam_sum_x hd hb0 hb hb1 n hn
      have h3 : 4 * (C * (∑ x ∈ box d n, gam b n x) * T) ≤ 24 * C * B * T * n := by
        have : C * T * (∑ x ∈ box d n, gam b n x) ≤ C * T * (6 * n * B) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        nlinarith
      have h4 := mul_le_mul_of_nonneg_right h3 hS0
      rw [mul_pow] at h1
      have h5 : 24 * C * B * T / κ ^ 2 * n * ∑ x ∈ box d n, gam b n x * a n x =
          (24 * C * B * T * n * ∑ x ∈ box d n, gam b n x * a n x) / κ ^ 2 := by ring
      rw [h5, le_div_iff₀ (by positivity)]
      linarith)
  have hbox : ∀ n : ℕ, 1 ≤ n → ν.map (box d n).restrict = μ.map (box d n).restrict := by
    intro n hn
    have h1 := hzero n hn
    rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ => ha0 n x] at h1
    have h2 : ∀ x, al (pm (intL μ) (box d n)) (pm (ℓ T) (box d n)) x = 0 := by
      intro x
      by_contra hne
      have hpos' : 0 < al (pm (intL μ) (box d n)) (pm (ℓ T) (box d n)) x :=
        lt_of_le_of_ne (al_nonneg (hMp _) x) (Ne.symm hne)
      have h3 := intervalIntegral.integral_pos (a := (T : ℝ)) (b := 2 * T) (by linarith)
        (al_cont E (box d n) (pm (intL μ) (box d n)) x).continuousOn (fun t _ => al_nonneg (hMp _) x)
        ⟨(T : ℝ), Set.left_mem_Icc.mpr hle, hpos'⟩
      have h4 := h1 x x.2
      rw [haI] at h4
      exact h3.ne' h4
    have h3 := al_zero (hMp _) (hLp _ _ hT') h2 (pm_sum (E.one _) _) (pm_sum hM1 _)
    have : IsProbabilityMeasure (ν.map (box d n).restrict) :=
      Measure.isProbabilityMeasure_map (Finset.measurable_restrict _).aemeasurable
    have : IsProbabilityMeasure (μ.map (box d n).restrict) :=
      Measure.isProbabilityMeasure_map (Finset.measurable_restrict _).aemeasurable
    refine Measure.ext_of_singleton fun σ => ?_
    have h4 : pm (intL ν) (box d n) σ = pm (intL μ) (box d n) σ := by
      rw [← h3 σ]; exact (hℓT _).symm
    rw [pm_intL, pm_intL] at h4
    exact (measureReal_eq_measureReal_iff).mp h4
  have hall : ∀ Λ : Finset (Site d), ν.map Λ.restrict = μ.map Λ.restrict := by
    intro Λ
    set n := max 1 (Λ.sup nn) with hn
    have hsub : Λ ⊆ box d n := fun x hx => by
      rw [mem_box']; exact (Finset.le_sup hx).trans (le_max_right _ _)
    have h1 := hbox n (le_max_left _ _)
    have h2 : Λ.restrict = Finset.restrict₂ hsub ∘ (box d n).restrict (π := fun _ : Site d => Fin q) := rfl
    rw [h2, ← Measure.map_map (Finset.measurable_restrict₂ hsub) (Finset.measurable_restrict _),
      ← Measure.map_map (Finset.measurable_restrict₂ hsub) (Finset.measurable_restrict _), h1]
  have : ∀ Λ : Finset (Site d), IsFiniteMeasure (μ.map (Λ.restrict (π := fun _ : Site d => Fin q))) :=
    fun Λ => inferInstance
  exact IsProjectiveLimit.unique (P := fun Λ : Finset (Site d) => μ.map Λ.restrict) hall fun Λ => rfl

end main
end KP


open MeasureTheory OMA.S_arxiv_2602_22104_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_22104_c2.main := by
  intro d q hd c hc P hP hg μ hμ hst
  obtain ⟨m, hm⟩ := hμ
  have key : ∀ ν : ProbabilityMeasure (Config d q), ∀ T : NNReal, 0 < T → EvolvesTo P T ν ν → ν = μ := by
    intro ν T hT hν
    apply Subtype.ext
    change (ν : Measure (Config d q)) = (μ : Measure (Config d q))
    rw [hm]
    refine KP.per_eq hd hc hP hg m (fun t f => ?_) (ν : Measure (Config d q)) T hT fun f => (hν f).symm
    have h := (hst t f).symm
    rw [hm] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · ext ν
    constructor
    · rintro ⟨T, hT, hν⟩; exact key ν T hT hν
    · intro h
      rw [Set.mem_singleton_iff.mp h]
      exact ⟨1, one_pos, hst 1⟩
  · ext ν
    constructor
    · intro hν; exact key ν 1 one_pos (hν 1)
    · intro h
      rw [Set.mem_singleton_iff.mp h]
      exact hst
  · rintro ⟨ν, τ, hτ, hν, h⟩
    have h1 := key ν τ hτ hν
    subst h1
    exact h (τ / 2) (half_pos hτ) (NNReal.half_lt_self hτ.ne') (hst _)

