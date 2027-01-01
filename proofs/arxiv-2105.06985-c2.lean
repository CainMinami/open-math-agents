import OMAStatements.S_arxiv_2105_06985_c2
import Mathlib

namespace BR21
open OMA.S_arxiv_2105_06985_c2 Filter Topology

noncomputable def Ex {α : Type} (p : PMF α) (f : α → ENNReal) : ENNReal := ∑' a, p a * f a

lemma ex_pure {α : Type} (a : α) (f : α → ENNReal) : Ex (PMF.pure a) f = f a := by
  unfold Ex
  rw [tsum_eq_single a (fun b hb => by simp [PMF.pure_apply, hb])]
  simp [PMF.pure_apply]

lemma ex_bind {α β : Type} (p : PMF α) (q : α → PMF β) (f : β → ENNReal) :
    Ex (p.bind q) f = Ex p fun a => Ex (q a) f := by
  unfold Ex
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp_rw [mul_assoc]

lemma ex_add {α : Type} (p : PMF α) (f g : α → ENNReal) :
    Ex p (fun a => f a + g a) = Ex p f + Ex p g := by
  unfold Ex; simp_rw [mul_add]; exact ENNReal.tsum_add

lemma ex_const {α : Type} (p : PMF α) (c : ENNReal) : Ex p (fun _ => c) = c := by
  unfold Ex; rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

lemma ex_mul {α : Type} (p : PMF α) (f : α → ENNReal) (c : ENNReal) :
    Ex p (fun a => f a * c) = Ex p f * c := by
  unfold Ex; simp_rw [← mul_assoc]; exact ENNReal.tsum_mul_right

lemma ex_mono {α : Type} (p : PMF α) {f g : α → ENNReal} (h : ∀ a, f a ≤ g a) : Ex p f ≤ Ex p g :=
  ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h a) _

noncomputable def w (Δx θ : ℝ) (i : ℤ) : ENNReal := ENNReal.ofReal (Real.exp (θ * (i * Δx)))
noncomputable def W (Δx θ : ℝ) (l : List ℤ) : ENNReal := (l.map (w Δx θ)).sum

lemma W_cons (Δx θ : ℝ) (i : ℤ) (l : List ℤ) : W Δx θ (i :: l) = w Δx θ i + W Δx θ l := by simp [W]

lemma ex_reproduce (Δx θ : ℝ) (q : ℤ → PMF ℕ) (M : ENNReal) (hq : ∀ i, ∑' n : ℕ, q i n * n ≤ M) :
    ∀ l, Ex (reproduce q l) (W Δx θ) ≤ M * W Δx θ l
  | [] => by simp [reproduce, ex_pure, W]
  | i :: l => by
    have h : ∀ (y : ℕ) (l' : List ℤ), W Δx θ (List.replicate y i ++ l') = (y : ENNReal) * w Δx θ i + W Δx θ l' := by
      intro y l'; simp [W]
    simp only [reproduce, ex_bind, ex_pure, h, ex_add, ex_const, ex_mul]
    rw [W_cons, mul_add]
    exact add_le_add (mul_le_mul_left (hq i) _) (ex_reproduce Δx θ q M hq l)

lemma W_cap (Δx θ : ℝ) (K : ℕ) : ∀ l, W Δx θ (cap K l) ≤ W Δx θ l
  | [] => le_rfl
  | i :: l => by
    have ih := W_cap Δx θ K l
    simp only [cap]
    split_ifs
    · rw [W_cons, W_cons]; exact add_le_add le_rfl ih
    · rw [W_cons]; exact ih.trans le_add_self

lemma ex_migrate (Δx θ : ℝ) (μ : PMF ℤ) : ∀ l, Ex (migrate μ l) (W Δx θ) = φ μ Δx θ * W Δx θ l
  | [] => by simp [migrate, ex_pure, W]
  | i :: l => by
    have h : ∀ j : ℤ, w Δx θ (i + j) = w Δx θ j * w Δx θ i := by
      intro j
      unfold w
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; push_cast; ring
    simp only [migrate, ex_bind, ex_pure, W_cons, ex_add, ex_const, h, ex_mul, ex_migrate Δx θ μ l]
    rw [mul_add]; rfl

lemma ex_gen (ν : ℝ → PMF ℕ) (r : ℝ → ℝ → ℝ) (μ : PMF ℤ) (Δt Δx : ℝ) (l₀ : List ℤ) (M : ENNReal) (θ : ℝ)
    (hM : ∀ t y, ∑' n : ℕ, ν (r t y) n * n ≤ M) (K : ℕ) (ε : ℝ) :
    ∀ k, Ex (generation ν r μ Δt Δx l₀ K ε k) (W Δx θ) ≤ (M * φ μ Δx θ) ^ k * W Δx θ l₀
  | 0 => by simp [generation, ex_pure]
  | k + 1 => by
    simp only [generation, ex_bind, ex_migrate]
    have h1 : ∀ l, Ex (reproduce (fun i => ν (r (ε * (k * Δt)) (ε * (i * Δx)))) l)
        (fun l' => φ μ Δx θ * W Δx θ (cap K l')) ≤ W Δx θ l * (M * φ μ Δx θ) := by
      intro l
      calc _ ≤ Ex (reproduce (fun i => ν (r (ε * (k * Δt)) (ε * (i * Δx)))) l)
            (fun l' => W Δx θ l' * φ μ Δx θ) := ex_mono _ fun l' => by
              rw [mul_comm]; exact mul_le_mul_left (W_cap Δx θ K l') _
        _ ≤ (M * W Δx θ l) * φ μ Δx θ := by
              rw [ex_mul]
              exact mul_le_mul_left (ex_reproduce Δx θ _ M (fun i => hM _ _) l) _
        _ = _ := by ring
    refine (ex_mono _ h1).trans ?_
    rw [ex_mul, pow_succ]
    calc _ ≤ ((M * φ μ Δx θ) ^ k * W Δx θ l₀) * (M * φ μ Δx θ) :=
          mul_le_mul_left (ex_gen ν r μ Δt Δx l₀ M θ hM K ε k) _
      _ = _ := by ring

lemma markov {Δx θ : ℝ} (hθ : 0 ≤ θ) (p : PMF (List ℤ)) (L : ℝ) :
    p.toOuterMeasure {l | ∃ i ∈ l, L ≤ i * Δx} ≤ Ex p (W Δx θ) * ENNReal.ofReal (Real.exp (-(θ * L))) := by
  rw [PMF.toOuterMeasure_apply, ← ex_mul]
  refine ENNReal.tsum_le_tsum fun l => ?_
  by_cases h : l ∈ {l : List ℤ | ∃ i ∈ l, L ≤ i * Δx}
  · rw [Set.indicator_of_mem h]
    obtain ⟨i, hi, hL⟩ := h
    have h1 : w Δx θ i ≤ W Δx θ l := List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map_of_mem hi)
    have h2 : 1 ≤ w Δx θ i * ENNReal.ofReal (Real.exp (-(θ * L))) := by
      unfold w
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      nlinarith [mul_le_mul_of_nonneg_left hL hθ]
    calc p l = p l * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_right (h2.trans (mul_le_mul_left h1 _)) _
  · rw [Set.indicator_of_notMem h]; exact zero_le

lemma W_init {Δx θ : ℝ} (hx : 0 < Δx) (hθ : 0 ≤ θ) : ∀ l : List ℤ, (∀ i ∈ l, i ≤ 0) → W Δx θ l ≤ l.length
  | [], _ => by simp [W]
  | i :: l, h => by
    have ih := W_init hx hθ l fun j hj => h j (List.mem_cons_of_mem _ hj)
    have h1 : w Δx θ i ≤ 1 := by
      unfold w
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
      have : (i : ℝ) ≤ 0 := by exact_mod_cast h i List.mem_cons_self
      exact mul_nonpos_of_nonneg_of_nonpos hθ (mul_nonpos_of_nonpos_of_nonneg this hx.le)
    rw [W_cons, List.length_cons, add_comm]
    push_cast
    exact add_le_add ih h1

end BR21

open BR21 OMA.S_arxiv_2105_06985_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06985_c2.main := by
  intro ν r μ Δt Δx l₀ M θ hx hθ h0 hM
  have A : ∀ (K : ℕ) (ε : ℝ) (k : ℕ) (L : ℝ), reach ν r μ Δt Δx l₀ K ε k L
      ≤ l₀.length * (M * φ μ Δx θ) ^ k * ENNReal.ofReal (Real.exp (-(θ * L))) := by
    intro K ε k L
    refine (markov hθ _ L).trans (mul_le_mul_left ((ex_gen ν r μ Δt Δx l₀ M θ hM K ε k).trans ?_) _)
    rw [mul_comm]
    exact mul_le_mul_left (W_init hx hθ l₀ h0) _
  refine ⟨A, fun c hc => ?_⟩
  set a := M * φ μ Δx θ * ENNReal.ofReal (Real.exp (-(θ * (c * Δt)))) with ha
  have ha1 : a < 1 := by
    have h1 : ENNReal.ofReal (Real.exp (θ * (c * Δt))) * ENNReal.ofReal (Real.exp (-(θ * (c * Δt)))) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    rw [← h1, ha]
    exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top hc
  have hlim : Tendsto (fun k : ℕ => (l₀.length : ENNReal) * a ^ k) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := (l₀.length : ENNReal))
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ha1) (Or.inr (ENNReal.natCast_ne_top _))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) fun k => ?_
  refine iSup_le fun K => iSup_le fun ε => (A K ε k _).trans (le_of_eq ?_)
  have e : ENNReal.ofReal (Real.exp (-(θ * (c * (k * Δt)))))
      = ENNReal.ofReal (Real.exp (-(θ * (c * Δt)))) ^ k := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [e, ha]
  ring
