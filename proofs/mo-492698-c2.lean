import OMAStatements.S_mo_492698_c2
import Mathlib

namespace Cubic492698

open OMA.S_mo_492698_c2

variable {n : ℕ}

lemma cont (P : MvPolynomial (Fin n) ℝ) : Continuous fun x : Fin n → ℝ => MvPolynomial.eval x P :=
  MvPolynomial.continuous_eval P

/-- A cubic restricted to a line is a cubic polynomial in one variable. -/
lemma line (P : MvPolynomial (Fin n) ℝ) (hP : P.totalDegree ≤ 3) (a u : Fin n → ℝ) :
    ∃ α β γ δ : ℝ, ∀ t : ℝ, MvPolynomial.eval (a + t • u) P = α + β * t + γ * t ^ 2 + δ * t ^ 3 := by
  let q : Polynomial ℝ :=
    MvPolynomial.aeval (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (u i)) P
  have hd : q.natDegree ≤ 3 := by
    have := MvPolynomial.aeval_natDegree_le P hP
      (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (u i)) (n := 1)
      (fun i => by compute_degree)
    exact this
  refine ⟨q.coeff 0, q.coeff 1, q.coeff 2, q.coeff 3, fun t => ?_⟩
  have h1 : MvPolynomial.eval (a + t • u) P = q.eval t := by
    have h2 : q.eval t = (Polynomial.evalRingHom t) q := rfl
    rw [h2]
    simp only [q, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
    congr 1
    · ext; simp
    · funext i; simp; ring
  rw [h1, Polynomial.eval_eq_sum_range' (n := 4) (by omega)]
  simp [Finset.sum_range_succ]

/-- On small spheres around an isolated zero the polynomial has one sign. -/
lemma same_sign (hn : 2 ≤ n) (P : MvPolynomial (Fin n) ℝ) (a u : Fin n → ℝ) (hu : u ≠ 0)
    (ha : IsIsolatedPoint (zeroSet P) a) :
    ∃ η > 0, ∀ h : ℝ, 0 < h → h < η →
      0 < MvPolynomial.eval (a + h • u) P * MvPolynomial.eval (a + (-h) • u) P := by
  obtain ⟨U, hU, hUa⟩ := ha
  have haU : a ∈ U := (hUa.symm ▸ Set.mem_singleton a : a ∈ zeroSet P ∩ U).2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU a haU
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  refine ⟨ε / ‖u‖, by positivity, fun h h0 h1 => ?_⟩
  have hr : h * ‖u‖ < ε := (lt_div_iff₀ hu').1 h1
  have hr0 : 0 < h * ‖u‖ := by positivity
  have hrank : 1 < Module.rank ℝ (Fin n → ℝ) := by
    rw [rank_fin_fun]; exact_mod_cast hn
  have hpre := isPreconnected_sphere hrank a (h * ‖u‖)
  have hnz : ∀ x ∈ Metric.sphere a (h * ‖u‖), MvPolynomial.eval x P ≠ 0 := by
    intro x hx h2
    have h3 : x ∈ zeroSet P ∩ U := ⟨h2, hball (by
      rw [Metric.mem_ball, Metric.mem_sphere.1 hx]; exact hr)⟩
    rw [hUa, Set.mem_singleton_iff] at h3
    subst h3
    simp at hx
    rcases hx with h | h <;> [exact h0.ne' h; exact hu h]
  have m1 : a + h • u ∈ Metric.sphere a (h * ‖u‖) := by
    simp [norm_smul, abs_of_pos h0]
  have m2 : a + (-h) • u ∈ Metric.sphere a (h * ‖u‖) := by
    simp [norm_smul, abs_of_pos h0]
  have hc := (cont P).continuousOn (s := Metric.sphere a (h * ‖u‖))
  by_contra hcon
  have n1 := hnz _ m1
  have n2 := hnz _ m2
  rw [mul_pos_iff] at hcon
  push Not at hcon
  rcases lt_or_gt_of_ne n1 with l1 | l1 <;> rcases lt_or_gt_of_ne n2 with l2 | l2
  · exact absurd (hcon.2 l1) (not_le.2 l2)
  · obtain ⟨x, hx, hx0⟩ := hpre.intermediate_value m1 m2 hc ⟨l1.le, l2.le⟩
    exact hnz x hx hx0
  · obtain ⟨x, hx, hx0⟩ := hpre.intermediate_value m2 m1 hc ⟨l2.le, l1.le⟩
    exact hnz x hx hx0
  · exact absurd (hcon.1 l1) (not_le.2 l2)

/-- A cubic with zero constant term and one sign near `0` has no linear term. -/
lemma no_linear (β γ δ η : ℝ) (hη : 0 < η)
    (h : ∀ t : ℝ, 0 < t → t < η →
      0 < (β * t + γ * t ^ 2 + δ * t ^ 3) * (β * (-t) + γ * (-t) ^ 2 + δ * (-t) ^ 3)) : β = 0 := by
  by_contra hβ
  have hb : 0 < |β| := abs_pos.2 hβ
  have key : ∀ t : ℝ, 0 < t → t < η → |β| ≤ t * |γ| + t ^ 2 * |δ| := by
    intro t h0 h1
    have h2 := h t h0 h1
    have h3 : (t * (β + δ * t ^ 2)) ^ 2 < (t * (γ * t)) ^ 2 := by nlinarith
    have h4 := sq_lt_sq.1 h3
    rw [abs_mul, abs_mul t, abs_of_pos h0, abs_mul γ, abs_of_pos h0] at h4
    have h5 := lt_of_mul_lt_mul_left h4 h0.le
    have h6 : |β| ≤ |β + δ * t ^ 2| + |δ * t ^ 2| := by
      have := abs_sub (β + δ * t ^ 2) (δ * t ^ 2)
      rwa [add_sub_cancel_right] at this
    rw [abs_mul δ, abs_of_pos (by positivity : 0 < t ^ 2)] at h6
    linarith
  set K := |γ| + |δ| + 1 with hK
  have hKp : 0 < K := by positivity
  set t := min (min (η / 2) 1) (|β| / (2 * K)) with ht
  have t0 : 0 < t := by positivity
  have t1 : t < η := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have t2 : t ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have t3 : t * (2 * K) ≤ |β| := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h1 := key t t0 t1
  have h2 : t ^ 2 * |δ| ≤ t * |δ| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    nlinarith
  have h3 : t * |γ| + t * |δ| ≤ t * K := by rw [hK]; nlinarith
  nlinarith

theorem isolated (hn : 2 ≤ n) (P : MvPolynomial (Fin n) ℝ) (hP : P.totalDegree ≤ 3)
    (a b : Fin n → ℝ) (ha : IsIsolatedPoint (zeroSet P) a) (hb : IsIsolatedPoint (zeroSet P) b) :
    a = b := by
  by_contra hab
  have hu : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  obtain ⟨α, β, γ, δ, hq⟩ := line P hP a (b - a)
  have ha0 : MvPolynomial.eval a P = 0 := by
    obtain ⟨U, -, hU⟩ := ha
    exact (hU.symm ▸ Set.mem_singleton a : a ∈ zeroSet P ∩ U).1
  have hb0 : MvPolynomial.eval b P = 0 := by
    obtain ⟨U, -, hU⟩ := hb
    exact (hU.symm ▸ Set.mem_singleton b : b ∈ zeroSet P ∩ U).1
  have hα : α = 0 := by
    have := hq 0
    simpa [ha0] using this.symm
  have hs : α + β + γ + δ = 0 := by
    have := hq 1
    simp only [one_smul, add_sub_cancel, hb0] at this
    linarith
  subst hα
  obtain ⟨η, hη, h1⟩ := same_sign hn P a (b - a) hu ha
  have hβ : β = 0 := by
    apply no_linear β γ δ η hη
    intro t h0 h2
    have := h1 t h0 h2
    rw [hq, hq] at this
    simpa using this
  obtain ⟨η', hη', h1'⟩ := same_sign hn P b (b - a) hu hb
  have hq' : ∀ t : ℝ, MvPolynomial.eval (b + t • (b - a)) P =
      (β + 2 * γ + 3 * δ) * t + (γ + 3 * δ) * t ^ 2 + δ * t ^ 3 := by
    intro t
    have : b + t • (b - a) = a + (1 + t) • (b - a) := by
      rw [add_smul, one_smul]; abel
    rw [this, hq]
    linear_combination hs
  have hβ' : β + 2 * γ + 3 * δ = 0 := by
    apply no_linear _ (γ + 3 * δ) δ η' hη'
    intro t h0 h2
    have := h1' t h0 h2
    rwa [hq', hq'] at this
  have hδ : δ = 0 := by linarith
  have hγ : γ = 0 := by linarith
  have := h1 (η / 2) (by linarith) (by linarith)
  rw [hq, hq, hβ, hγ, hδ] at this
  simp at this

/-- A cubic in one variable cannot change sign four times. -/
lemma no_four (α β γ δ s r t : ℝ) (h1 : s < 0) (h2 : 0 < r) (h3 : r < 1) (h4 : 1 < t)
    (e1 : α + β * s + γ * s ^ 2 + δ * s ^ 3 ≤ 0) (e2 : 0 < α)
    (e3 : α + β * r + γ * r ^ 2 + δ * r ^ 3 ≤ 0) (e4 : 0 < α + β + γ + δ)
    (e5 : α + β * t + γ * t ^ 2 + δ * t ^ 3 ≤ 0) : False := by
  have d1 : 0 < -s := by linarith
  have d2 : 0 < r - s := by linarith
  have d3 : 0 < 1 - s := by linarith
  have d4 : 0 < t - s := by linarith
  have d5 : 0 < 1 - r := by linarith
  have d6 : 0 < t - r := by linarith
  have d7 : 0 < t - 1 := by linarith
  have d8 : 0 < t := by linarith
  have key : (α + β * s + γ * s ^ 2 + δ * s ^ 3) * (r * t * (1 - r) * (t - r) * (t - 1))
      - α * ((r - s) * (1 - s) * (t - s) * (1 - r) * (t - r) * (t - 1))
      + (α + β * r + γ * r ^ 2 + δ * r ^ 3) * ((-s) * t * (1 - s) * (t - s) * (t - 1))
      - (α + β + γ + δ) * ((-s) * r * t * (r - s) * (t - s) * (t - r))
      + (α + β * t + γ * t ^ 2 + δ * t ^ 3) * ((-s) * r * (r - s) * (1 - s) * (1 - r)) = 0 := by
    ring
  have p1 := mul_nonneg (neg_nonneg.2 e1) (by positivity : 0 ≤ r * t * (1 - r) * (t - r) * (t - 1))
  have p2 : 0 < α * ((r - s) * (1 - s) * (t - s) * (1 - r) * (t - r) * (t - 1)) := by positivity
  have p3 := mul_nonneg (neg_nonneg.2 e3)
    (by positivity : 0 ≤ (-s) * t * (1 - s) * (t - s) * (t - 1))
  have p4 := mul_pos e4 (by positivity : 0 < (-s) * r * t * (r - s) * (t - s) * (t - r))
  have p5 := mul_nonneg (neg_nonneg.2 e5)
    (by positivity : 0 ≤ (-s) * r * (r - s) * (1 - s) * (1 - r))
  linarith

/-- A ray inside the positive set starting at `a` makes the component of `a` unbounded. -/
lemma ray (P : MvPolynomial (Fin n) ℝ) (a u : Fin n → ℝ) (hu : u ≠ 0)
    (hb : Bornology.IsBounded (connectedComponentIn (posSet P) a)) :
    ∃ t : ℝ, 0 ≤ t ∧ MvPolynomial.eval (a + t • u) P ≤ 0 := by
  by_contra hcon
  push Not at hcon
  have hpre : IsPreconnected ((fun t : ℝ => a + t • u) '' Set.Ici 0) :=
    isPreconnected_Ici.image _ (by fun_prop)
  have hsub : (fun t : ℝ => a + t • u) '' Set.Ici 0 ⊆ connectedComponentIn (posSet P) a := by
    apply hpre.subset_connectedComponentIn
    · exact ⟨0, Set.mem_Ici.2 le_rfl, by simp⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact hcon t ht
  obtain ⟨C, hC⟩ := (hb.subset hsub).exists_norm_le
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ ⟨0, Set.mem_Ici.2 le_rfl, rfl⟩)
  set t := (C + ‖a‖ + 1) / ‖u‖ with ht
  have t0 : 0 ≤ t := by positivity
  have h1 := hC _ ⟨t, t0, rfl⟩
  have h2 : ‖t • u‖ = C + ‖a‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg t0, ht, div_mul_cancel₀ _ hu'.ne']
  have h3 : ‖t • u‖ ≤ ‖a + t • u‖ + ‖a‖ := by
    have := norm_sub_le (a + t • u) a
    rwa [add_sub_cancel_left] at this
  simp only at h1
  linarith

theorem bounded (P : MvPolynomial (Fin n) ℝ) (hP : P.totalDegree ≤ 3)
    (a b : Fin n → ℝ) (ha : a ∈ posSet P) (hb : b ∈ posSet P)
    (hab : Bornology.IsBounded (connectedComponentIn (posSet P) a))
    (hbb : Bornology.IsBounded (connectedComponentIn (posSet P) b)) :
    connectedComponentIn (posSet P) a = connectedComponentIn (posSet P) b := by
  by_contra hne
  have hne' : a ≠ b := fun h => hne (h ▸ rfl)
  have hu : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hne')
  have hu2 : a - b ≠ 0 := sub_ne_zero.2 hne'
  obtain ⟨α, β, γ, δ, hq⟩ := line P hP a (b - a)
  obtain ⟨t1, h1, e1⟩ := ray P a (a - b) hu2 hab
  obtain ⟨t2, h2, e2⟩ := ray P b (b - a) hu hbb
  have hr : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ MvPolynomial.eval (a + r • (b - a)) P ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have hpre : IsPreconnected ((fun t : ℝ => a + t • (b - a)) '' Set.Icc 0 1) :=
      isPreconnected_Icc.image _ (by fun_prop)
    have hsub : (fun t : ℝ => a + t • (b - a)) '' Set.Icc 0 1 ⊆
        connectedComponentIn (posSet P) a := by
      apply hpre.subset_connectedComponentIn
      · exact ⟨0, by simp, by simp⟩
      · rintro _ ⟨t, ht, rfl⟩
        exact hcon t ht.1 ht.2
    exact hne (connectedComponentIn_eq (hsub ⟨1, by simp, by simp⟩))
  obtain ⟨r, r0, r1, e3⟩ := hr
  have ha' : 0 < α := by
    have := hq 0
    have h : 0 < MvPolynomial.eval a P := ha
    simp at this
    linarith
  have hb' : 0 < α + β + γ + δ := by
    have := hq 1
    have h : 0 < MvPolynomial.eval b P := hb
    simp only [one_smul, add_sub_cancel] at this
    linarith
  have f1 : a + t1 • (a - b) = a + (-t1) • (b - a) := by
    rw [neg_smul, ← smul_neg, neg_sub]
  have f2 : b + t2 • (b - a) = a + (1 + t2) • (b - a) := by
    rw [add_smul, one_smul]; abel
  rw [f1, hq] at e1
  rw [f2, hq] at e2
  rw [hq] at e3
  have g1 : -t1 < 0 := by
    rcases h1.eq_or_lt with h | h
    · rw [← h] at e1; norm_num at e1; linarith
    · linarith
  have g2 : 1 < 1 + t2 := by
    rcases h2.eq_or_lt with h | h
    · rw [← h] at e2; norm_num at e2; linarith
    · linarith
  have g3 : 0 < r := by
    rcases r0.eq_or_lt with h | h
    · rw [← h] at e3; norm_num at e3; linarith
    · exact h
  have g4 : r < 1 := by
    rcases r1.eq_or_lt with h | h
    · rw [h] at e3; norm_num at e3; linarith
    · exact h
  exact no_four α β γ δ _ r _ g1 g3 g4 g2 e1 ha' e3 hb' e2

end Cubic492698

theorem OMA.solution : type_of% @OMA.S_mo_492698_c2.main := by
  intro n P hP
  exact ⟨fun hn a b ha hb => Cubic492698.isolated hn P hP a b ha hb,
    fun a ha b hb h1 h2 => Cubic492698.bounded P hP a b ha hb h1 h2⟩
