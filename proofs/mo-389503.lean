import OMAStatements.S_mo_389503
import Mathlib

/-!
Disproof of `OMA.S_mo_389503.main`.

The counterexample is a curve of von Koch type. Let `p = 1/2 + i/4` and let `γ : ℝ → ℂ` be the
continuous solution of `γ t = p * conj (γ (2 t))` for `t ≤ 1/2` and
`γ t = p + (1 - p) * conj (γ (2 t - 1))` for `t ≥ 1/2`, with `γ 0 = 0`, `γ 1 = 1` and values in
the triangle `R` with corners `0`, `1`, `p` (a fixed point of a contraction on a closed set of
bounded continuous functions; note `1 - p = conj p`). Both maps scale distances by
`‖p‖ = √5 / 4 > 1/2`, and the two half curves lie in two triangles that meet only at `p` under a
positive angle. This gives `‖γ t - γ s‖ ≥ ‖p‖ ^ k / 8` whenever `t - s ≥ 2 ^ (-k)` in `[0, 1]`.
So `γ` is injective on `[0, 1]`, and on the connected set `A = γ '' [0, 1]` the inverse parameter
`f (γ t) = t` satisfies `|f z - f a| ≤ 16 * (10 / 11) ^ k * ‖z - a‖` once
`‖z - a‖ < ‖p‖ ^ k / 8`. Hence `f` has derivative `0` relative to `A` at every point, but
`f 0 = 0` and `f 1 = 1`.
-/

namespace OMA.P389503

open Filter Topology Set
open scoped ComplexConjugate BoundedContinuousFunction NNReal

noncomputable section

/-- The apex of the triangle. -/
def p : ℂ := ⟨1 / 2, 1 / 4⟩

theorem norm_p_sq : ‖p‖ ^ 2 = 5 / 16 := by
  rw [Complex.sq_norm]; norm_num [p, Complex.normSq_apply]

theorem hp_lo : 11 / 20 ≤ ‖p‖ := by nlinarith [norm_p_sq, norm_nonneg p]

theorem hp_lt_one : ‖p‖ < 1 := by nlinarith [norm_p_sq, norm_nonneg p]

theorem hp_pos : 0 < ‖p‖ := by linarith [hp_lo]

/-- The closed triangle with corners `0`, `1` and `p`. -/
def R : Set ℂ := {w | 0 ≤ w.im ∧ w.im ≤ w.re / 2 ∧ w.im ≤ (1 - w.re) / 2}

/-- The two similarities. -/
def ψ0 (w : ℂ) : ℂ := p * conj w
def ψ1 (w : ℂ) : ℂ := p + conj (p * w)

theorem ψ0_sub (z w : ℂ) : ‖ψ0 z - ψ0 w‖ = ‖p‖ * ‖z - w‖ := by
  rw [ψ0, ψ0, ← mul_sub, ← map_sub, norm_mul, Complex.norm_conj]

theorem ψ1_sub (z w : ℂ) : ‖ψ1 z - ψ1 w‖ = ‖p‖ * ‖z - w‖ := by
  rw [ψ1, ψ1, add_sub_add_left_eq_sub, ← map_sub, Complex.norm_conj, ← mul_sub, norm_mul]

theorem ψ_mem {w : ℂ} (hw : w ∈ R) : ψ0 w ∈ R ∧ ψ1 w ∈ R := by
  obtain ⟨a, b, c⟩ := hw
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp [ψ0, ψ1, p] <;> linarith

/-! ### The curve as a fixed point -/

/-- The functional equation. -/
structure Good (G : ℝ → ℂ) : Prop where
  zero : G 0 = 0
  one : G 1 = 1
  mem : ∀ t, G t ∈ R
  lo : ∀ t, t ≤ 1 / 2 → G t = ψ0 (G (2 * t))
  hi : ∀ t, 1 / 2 ≤ t → G t = ψ1 (G (2 * t - 1))

/-- The operator whose fixed point is the curve. -/
def Tfun (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then ψ0 (g (2 * t)) else ψ1 (g (2 * t - 1))

theorem Tfun_hi {g : ℝ → ℂ} (h0 : g 0 = 0) (h1 : g 1 = 1) {t : ℝ} (ht : 1 / 2 ≤ t) :
    Tfun g t = ψ1 (g (2 * t - 1)) := by
  rcases ht.lt_or_eq with h | rfl
  · exact if_neg (not_le.2 h)
  · norm_num [Tfun, ψ0, ψ1, h0, h1]

/-- The closed set of admissible bounded continuous functions. -/
def X : Set (ℝ →ᵇ ℂ) := {g | g 0 = 0 ∧ g 1 = 1 ∧ ∀ t, g t ∈ R}

theorem isClosed_R : IsClosed R := by
  simp only [R, ofPred_and]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))

theorem isClosed_X : IsClosed X := by
  simp only [X, ofPred_and, ofPred_forall]
  exact (isClosed_eq (continuous_eval_const 0) continuous_const).inter
    ((isClosed_eq (continuous_eval_const 1) continuous_const).inter
      (isClosed_iInter fun t => isClosed_R.preimage (continuous_eval_const t)))

/-- A constructor for admissible functions. -/
def mkX (f : ℝ → ℂ) (hf : Continuous f) (h : ∀ t, f t ∈ R) (h0 : f 0 = 0) (h1 : f 1 = 1) : X :=
  ⟨.ofNormedAddCommGroup f hf 2 fun t => (Complex.norm_le_abs_re_add_abs_im _).trans (by
    obtain ⟨a, b, c⟩ := h t
    rw [abs_of_nonneg a, abs_of_nonneg (by linarith : 0 ≤ (f t).re)]
    linarith), h0, h1, h⟩

/-- The operator on the admissible set. -/
def T (g : X) : X :=
  mkX (Tfun g.1)
    (Continuous.if_le (by unfold ψ0; fun_prop) (by unfold ψ1; fun_prop) continuous_id
      continuous_const fun t (ht : t = 1 / 2) => by
        subst ht; norm_num [ψ0, ψ1, g.2.1, g.2.2.1])
    (fun t => by
      unfold Tfun; split_ifs
      exacts [(ψ_mem (g.2.2.2 _)).1, (ψ_mem (g.2.2.2 _)).2])
    (by norm_num [Tfun, ψ0, g.2.1])
    ((Tfun_hi g.2.1 g.2.2.1 (by norm_num)).trans (by norm_num [ψ1, p, Complex.ext_iff, g.2.2.1]))

theorem T_contr : ContractingWith ‖p‖₊ T := by
  refine ⟨hp_lt_one, .of_dist_le_mul fun g h => ?_⟩
  show dist (T g).1 (T h).1 ≤ ‖p‖ * dist g.1 h.1
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
  change dist (Tfun g.1 t) (Tfun h.1 t) ≤ _
  unfold Tfun
  split_ifs <;> rw [dist_eq_norm, dist_eq_norm] <;> simp only [ψ0_sub, ψ1_sub] <;>
    exact mul_le_mul_of_nonneg_left ((g.1 - h.1).norm_coe_le_norm _) (norm_nonneg _)

theorem exists_good : ∃ G : ℝ → ℂ, Continuous G ∧ Good G := by
  have : CompleteSpace X := IsClosed.completeSpace_coe (hs := isClosed_X)
  have : Nonempty X := ⟨mkX (fun t => ((projIcc (0 : ℝ) 1 zero_le_one t : ℝ) : ℂ)) (by fun_prop)
    (fun t => by
      have h := (projIcc (0 : ℝ) 1 zero_le_one t).2
      refine ⟨le_rfl, ?_, ?_⟩ <;> simp <;> linarith [h.1, h.2])
    (by simp) (by simp)⟩
  obtain ⟨γ, hfix⟩ : ∃ γ : X, T γ = γ := ⟨_, T_contr.fixedPoint_isFixedPt⟩
  have hpt : ∀ t, γ.1 t = Tfun γ.1 t := fun t => congrArg (fun g : X => g.1 t) hfix.symm
  obtain ⟨h0, h1, hm⟩ := γ.2
  exact ⟨γ.1, γ.1.continuous, h0, h1, hm, fun t ht => (hpt t).trans (if_pos ht),
    fun t ht => (hpt t).trans (Tfun_hi h0 h1 ht)⟩

/-! ### Separation estimates -/

variable {G : ℝ → ℂ}

theorem sep_hi (hG : Good G) {t : ℝ} (ht : 1 / 2 ≤ t) :
    ‖G (2 * t - 1)‖ / 4 ≤ (G t).re - 1 / 2 := by
  obtain ⟨a, b, c⟩ := hG.mem (2 * t - 1)
  have hn := Complex.norm_le_abs_re_add_abs_im (G (2 * t - 1))
  rw [abs_of_nonneg (by linarith : 0 ≤ (G (2 * t - 1)).re), abs_of_nonneg a] at hn
  simp [hG.hi t ht, ψ1, p]; linarith

theorem sep_lo (hG : Good G) {t : ℝ} (ht : t ≤ 1 / 2) :
    ‖1 - G (2 * t)‖ / 4 ≤ 1 / 2 - (G t).re := by
  obtain ⟨a, b, c⟩ := hG.mem (2 * t)
  have hn := Complex.norm_le_abs_re_add_abs_im (1 - G (2 * t))
  simp [abs_of_nonneg a, abs_of_nonneg (by linarith : 0 ≤ 1 - (G (2 * t)).re)] at hn
  simp [hG.lo t ht, ψ0, p]; linarith

/-- A bound for pairs on both sides of `1 / 2` propagates to all pairs by self-similarity. -/
theorem scale (hG : Good G) (Q : ℝ → ℝ → Prop) (c : ℝ)
    (h0 : ∀ s t, Q s t → t ≤ 1 / 2 → Q (2 * s) (2 * t))
    (h1 : ∀ s t, Q s t → 1 / 2 ≤ s → Q (2 * s - 1) (2 * t - 1))
    (H : ∀ k s t, Q s t → 0 ≤ s → t ≤ 1 → s ≤ 1 / 2 → 1 / 2 ≤ t → (1 / 2 : ℝ) ^ k ≤ t - s →
      c * ‖p‖ ^ k ≤ ‖G t - G s‖) (k : ℕ) :
    ∀ s t, Q s t → 0 ≤ s → t ≤ 1 → (1 / 2 : ℝ) ^ k ≤ t - s → c * ‖p‖ ^ k ≤ ‖G t - G s‖ := by
  induction k with
  | zero =>
    intro s t q hs ht h
    have h' := h
    rw [pow_zero] at h'
    exact H 0 s t q hs ht (by linarith) (by linarith) h
  | succ k ih =>
    intro s t q hs ht h
    have h' := (pow_succ (1 / 2 : ℝ) k).ge.trans h
    have : (0 : ℝ) < (1 / 2) ^ k := by positivity
    rcases le_or_gt t (1 / 2) with c1 | c1
    · rw [hG.lo t c1, hG.lo s (by linarith), ψ0_sub, pow_succ', mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ih _ _ (h0 s t q c1) (by linarith) (by linarith)
        (by linarith)) (norm_nonneg _)
    rcases le_or_gt (1 / 2) s with c2 | c2
    · rw [hG.hi t c1.le, hG.hi s c2, ψ1_sub, pow_succ', mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ih _ _ (h1 s t q c2) (by linarith) (by linarith)
        (by linarith)) (norm_nonneg _)
    exact H _ s t q hs ht c2.le c1.le h

theorem corner (hG : Good G) (k : ℕ) (s t : ℝ) (q : s = 0 ∨ t = 1) :
    0 ≤ s → t ≤ 1 → (1 / 2 : ℝ) ^ k ≤ t - s → 1 / 2 * ‖p‖ ^ k ≤ ‖G t - G s‖ :=
  scale hG (fun s t => s = 0 ∨ t = 1) _ (fun _ _ _ _ => by grind) (fun _ _ _ _ => by grind)
    (fun k s t q _ _ hs ht _ => by
      have h1 := sep_hi hG ht
      have h2 := sep_lo hG hs
      have h3 : 1 / 2 ≤ (G t).re - (G s).re := by
        rcases q with rfl | rfl
        · rw [hG.zero, Complex.zero_re]; linarith [norm_nonneg (G (2 * t - 1))]
        · rw [hG.one, Complex.one_re]; linarith [norm_nonneg (1 - G (2 * s))]
      rw [← Complex.sub_re] at h3
      linarith [Complex.re_le_norm (G t - G s), pow_le_one₀ (n := k) (norm_nonneg p) hp_lt_one.le])
    k s t q

theorem lower (hG : Good G) (k : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : t ≤ 1)
    (h : (1 / 2 : ℝ) ^ k ≤ t - s) : 1 / 8 * ‖p‖ ^ k ≤ ‖G t - G s‖ :=
  scale hG (fun _ _ => True) _ (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun k s t _ _ _ hs ht h => by
      have h1 := sep_hi hG ht
      have h2 := sep_lo hG hs
      have h3 := Complex.re_le_norm (G t - G s)
      rw [Complex.sub_re] at h3
      have n1 := norm_nonneg (G (2 * t - 1))
      have n2 := norm_nonneg (1 - G (2 * s))
      rcases le_or_gt ((1 / 2 : ℝ) ^ (k + 1)) (t - 1 / 2) with c | c <;> rw [pow_succ] at c
      · have := corner hG k 0 (2 * t - 1) (.inl rfl) le_rfl (by linarith) (by linarith)
        rw [hG.zero, sub_zero] at this
        linarith
      · have := corner hG k (2 * s) 1 (.inr rfl) (by linarith) le_rfl (by linarith)
        rw [hG.one] at this
        linarith) k s t trivial hs ht h

theorem key (hG : Good G) (K : ℕ) (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hne : s ≠ t) (h : ‖G t - G s‖ < 1 / 8 * ‖p‖ ^ K) :
    |t - s| ≤ 16 * (10 / 11) ^ K * ‖G t - G s‖ := by
  wlog c : s ≤ t generalizing s t
  · rw [abs_sub_comm, norm_sub_rev]
    exact this t s ht hs hne.symm (by rwa [norm_sub_rev]) (le_of_not_ge c)
  rw [abs_of_nonneg (sub_nonneg.2 c)]
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (sub_pos.2 (c.lt_of_ne hne))
    (show t - s ≤ 1 by linarith [hs.1, ht.2]) one_half_pos one_half_lt_one
  have hL := lower hG (n + 1) s t hs.1 ht.2 hn1.le
  have : K < n + 1 := (pow_lt_pow_iff_right_of_lt_one₀ hp_pos hp_lt_one).1 (by linarith)
  have e : ‖p‖ ^ n ≤ 16 * ‖G t - G s‖ := by
    rw [pow_succ] at hL
    nlinarith [hp_lo, pow_nonneg (norm_nonneg p) n]
  calc t - s ≤ (1 / 2) ^ n := hn2
    _ ≤ (10 / 11 * ‖p‖) ^ n := pow_le_pow_left₀ (by norm_num) (by linarith [hp_lo]) n
    _ = (10 / 11) ^ n * ‖p‖ ^ n := mul_pow ..
    _ ≤ (10 / 11) ^ K * (16 * ‖G t - G s‖) :=
      mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) e
        (by positivity) (by positivity)
    _ = _ := by ring

end

end OMA.P389503

open Filter Topology Set OMA.P389503 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389503.main) := by
  intro H
  obtain ⟨G, hc, hG⟩ := exists_good
  choose τ hτ hGτ using fun z : G '' Icc (0 : ℝ) 1 => z.2
  have h0A : (0 : ℂ) ∈ G '' Icc (0 : ℝ) 1 := ⟨0, by simp, hG.zero⟩
  have h1A : (1 : ℂ) ∈ G '' Icc (0 : ℝ) 1 := ⟨1, by simp, hG.one⟩
  have hconn : IsConnected (G '' Icc (0 : ℝ) 1) :=
    (isConnected_Icc zero_le_one).image G hc.continuousOn
  obtain ⟨c, hcst⟩ := H _ (fun z => (τ z : ℂ)) hconn
    (fun a ha => mem_closure_iff_nhdsWithin_neBot.2 (accPt_principal_iff_nhdsWithin.1
      (hconn.isPreconnected.preperfect_of_nontrivial ⟨0, h0A, 1, h1A, zero_ne_one⟩ a ha)))
    fun a => by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 16 by positivity)
        (show (10 / 11 : ℝ) < 1 by norm_num)
      refine ⟨1 / 8 * ‖p‖ ^ K, by have := hp_pos; positivity, fun z hz hd => ?_⟩
      have hne : (z : ℂ) ≠ a := Subtype.coe_injective.ne hz
      have hpos : 0 < ‖(z : ℂ) - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      rw [Subtype.dist_eq, dist_eq_norm, ← hGτ z, ← hGτ a] at hd
      have hr := key hG K _ _ (hτ a) (hτ z) (fun h => hne (by rw [← hGτ z, ← hGτ a, h])) hd
      rw [hGτ, hGτ] at hr
      rw [dist_zero_right, norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        div_lt_iff₀ hpos]
      exact hr.trans_lt (mul_lt_mul_of_pos_right (by linarith) hpos)
  have e := Complex.ofReal_injective ((hcst ⟨0, h0A⟩).trans (hcst ⟨1, h1A⟩).symm)
  exact zero_ne_one ((hGτ ⟨0, h0A⟩).symm.trans ((congrArg G e).trans (hGτ ⟨1, h1A⟩)))
