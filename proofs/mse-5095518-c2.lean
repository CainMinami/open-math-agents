import OMAStatements.S_mse_5095518_c2
import Mathlib

/-!
Proof of mse-5095518-c2. Source of the argument: the 3x+1 conjugacy map of Lagarias (The 3x+1 problem and its
generalizations, 1985) and Bernstein-Lagarias (The 3x+1 conjugacy map, 1996), see the thread
https://math.stackexchange.com/questions/5095518 ; here written for all coefficients, with a contraction argument.
-/

namespace C2Proof

open OMA.S_mse_5095518_c2

lemma coe_two : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := rfl

lemma two_dvd_of_not_unit {x : ℤ_[2]} (h : ¬ IsUnit x) : (2 : ℤ_[2]) ∣ x := by
  have h1 := PadicInt.not_isUnit_iff.mp h
  have := (PadicInt.norm_lt_one_iff_dvd (p := 2) x).mp h1
  simpa using this

lemma not_unit_two_mul (x : ℤ_[2]) : ¬ IsUnit (2 * x) := by
  rw [PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd]
  exact ⟨x, by norm_num⟩

lemma two_half {x : ℤ_[2]} (h : ¬ IsUnit x) : 2 * half x = x := by
  obtain ⟨y, rfl⟩ := two_dvd_of_not_unit h
  have h2 : (((2 * y : ℤ_[2]) : ℚ_[2]) / 2) = (y : ℚ_[2]) := by
    rw [PadicInt.coe_mul, coe_two]
    exact mul_div_cancel_left₀ _ two_ne_zero
  have h3 : ‖((2 * y : ℤ_[2]) : ℚ_[2]) / 2‖ ≤ 1 := by rw [h2]; exact y.2
  have : half (2 * y) = y := by
    have h4 : half (2 * y) = ⟨((2 * y : ℤ_[2]) : ℚ_[2]) / 2, h3⟩ := dif_pos h3
    rw [h4]
    exact PadicInt.ext h2
  rw [this]

lemma toZ_unit (x : ℤ_[2]) : IsUnit x ↔ PadicInt.toZMod x = (1 : ZMod 2) := by
  have h0 : ¬ IsUnit x ↔ PadicInt.toZMod x = (0 : ZMod 2) := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
    rfl
  have h1 : ∀ z : ZMod 2, z = 1 ↔ ¬ z = 0 := by decide
  rw [h1, ← h0, not_not]

lemma even_lin (a b : ℤ_[2]ˣ) {x : ℤ_[2]} (h : IsUnit x) : ¬ IsUnit ((a : ℤ_[2]) * x + b) := by
  rw [toZ_unit, map_add, map_mul, (toZ_unit _).mp a.isUnit, (toZ_unit _).mp b.isUnit, (toZ_unit _).mp h]
  decide

lemma S_odd (a b : ℤ_[2]ˣ) {x : ℤ_[2]} (h : IsUnit x) : 2 * S a b x = a * x + b := by
  unfold S
  rw [if_pos h]
  exact two_half (even_lin a b h)

lemma S_even (a b : ℤ_[2]ˣ) {x : ℤ_[2]} (h : ¬ IsUnit x) : 2 * S a b x = x := by
  unfold S
  rw [if_neg h]
  exact two_half h

lemma two_cancel {x y : ℤ_[2]} (h : 2 * x = 2 * y) : x = y :=
  mul_left_cancel₀ (two_ne_zero) h

lemma norm_two_mul (x : ℤ_[2]) : ‖2 * x‖ = (1 / 2) * ‖x‖ := by
  have h : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
    have := PadicInt.norm_p (p := 2)
    norm_num at this ⊢
    exact this
  rw [norm_mul, h]

/-- the functional equation -/
def Fix (a b c d : ℤ_[2]ˣ) (T : ℤ_[2] → ℤ_[2]) : Prop :=
  ∀ x, (IsUnit x → c * T x + d = 2 * T (S a b x)) ∧ (¬ IsUnit x → T x = 2 * T (S a b x))

lemma isConj_iff (a b c d : ℤ_[2]ˣ) (T : ℤ_[2] → ℤ_[2]) : IsConj a b c d T ↔ Fix a b c d T := by
  constructor
  · rintro ⟨h1, h2⟩ x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [h2, S_odd c d ((h1 x).mpr hx)]
    · rw [h2, S_even c d (fun h => hx ((h1 x).mp h))]
  · intro h
    have h1 : ∀ x, IsUnit (T x) ↔ IsUnit x := by
      intro x
      by_cases hx : IsUnit x
      · refine ⟨fun _ => hx, fun _ => ?_⟩
        by_contra hT
        have e := (h x).1 hx
        have e1 := not_unit_two_mul (T (S a b x))
        rw [← e] at e1
        apply e1
        have h0 : PadicInt.toZMod (T x) = (0 : ZMod 2) := by
          have h1 : ∀ z : ZMod 2, ¬ z = 1 → z = 0 := by decide
          exact h1 _ (fun h => hT ((toZ_unit _).mpr h))
        rw [toZ_unit, map_add, map_mul, h0, (toZ_unit _).mp d.isUnit, mul_zero, zero_add]
      · refine ⟨fun hT => ?_, fun h => absurd h hx⟩
        rw [(h x).2 hx] at hT
        exact absurd hT (not_unit_two_mul _)
    refine ⟨h1, fun x => two_cancel ?_⟩
    by_cases hx : IsUnit x
    · rw [S_odd c d ((h1 x).mpr hx), (h x).1 hx]
    · rw [S_even c d (fun h => hx ((h1 x).mp h)), ← (h x).2 hx]

lemma norm_unit_mul (c : ℤ_[2]ˣ) (x : ℤ_[2]) : ‖(c : ℤ_[2]) * x‖ = ‖x‖ := by
  rw [norm_mul, PadicInt.norm_units, one_mul]

lemma fix_unique {a b c d : ℤ_[2]ˣ} {T T' : ℤ_[2] → ℤ_[2]} (h : Fix a b c d T) (h' : Fix a b c d T') :
    T = T' := by
  have key : ∀ n : ℕ, ∀ x, ‖T x - T' x‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => intro x; simpa using PadicInt.norm_le_one _
    | succ n ih =>
      intro x
      have e : ‖T x - T' x‖ = ‖2 * (T (S a b x) - T' (S a b x))‖ := by
        by_cases hx : IsUnit x
        · rw [← norm_unit_mul c (T x - T' x)]
          congr 1
          linear_combination (h x).1 hx - (h' x).1 hx
        · congr 1
          linear_combination (h x).2 hx - (h' x).2 hx
      rw [e, norm_two_mul, pow_succ]
      linarith [ih (S a b x)]
  funext x
  have h0 : ‖T x - T' x‖ ≤ 0 :=
    ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) (fun n => key n x)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

open Classical in
/-- the contraction -/
noncomputable def F (a b c d : ℤ_[2]ˣ) (T : ℤ_[2] → ℤ_[2]) (x : ℤ_[2]) : ℤ_[2] :=
  if IsUnit x then ((c⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * (2 * T (S a b x) - d) else 2 * T (S a b x)

lemma F_contr (a b c d : ℤ_[2]ˣ) (T T' : ℤ_[2] → ℤ_[2]) (x : ℤ_[2]) :
    ‖F a b c d T x - F a b c d T' x‖ = (1 / 2) * ‖T (S a b x) - T' (S a b x)‖ := by
  rw [← norm_two_mul]
  unfold F
  split_ifs
  · rw [← norm_unit_mul c⁻¹ (2 * _)]
    congr 1
    ring
  · congr 1
    ring

lemma F_iter (a b c d : ℤ_[2]ˣ) (n : ℕ) : ∀ (T T' : ℤ_[2] → ℤ_[2]) (x : ℤ_[2]),
    ‖(F a b c d)^[n] T x - (F a b c d)^[n] T' x‖ ≤ (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => intro T T' x; simpa using PadicInt.norm_le_one _
  | succ n ih =>
    intro T T' x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', F_contr, pow_succ]
    linarith [ih T T' (S a b x)]

lemma fix_exists (a b c d : ℤ_[2]ˣ) : ∃ T, Fix a b c d T := by
  have hc : ∀ x, ∃ y, Filter.Tendsto (fun n => (F a b c d)^[n] id x) Filter.atTop (nhds y) := by
    intro x
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num)
    intro n
    rw [dist_eq_norm, one_mul, Function.iterate_succ_apply]
    exact F_iter a b c d n _ _ x
  choose T hT using hc
  have hF : ∀ x, F a b c d T x = T x := by
    intro x
    have h1 : Filter.Tendsto (fun n => (F a b c d)^[n + 1] id x) Filter.atTop (nhds (T x)) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr (hT x)
    have h2 : Filter.Tendsto (fun n => (F a b c d)^[n + 1] id x) Filter.atTop (nhds (F a b c d T x)) := by
      simp only [Function.iterate_succ_apply']
      unfold F
      split_ifs
      · exact ((hT (S a b x)).const_mul 2 |>.sub_const _).const_mul _
      · exact (hT (S a b x)).const_mul 2
    exact tendsto_nhds_unique h2 h1
  refine ⟨T, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have := hF x
    unfold F at this
    rw [if_pos hx] at this
    rw [← this, ← mul_assoc, Units.mul_inv]
    ring
  · have := hF x
    unfold F at this
    rw [if_neg hx] at this
    exact this.symm

lemma norm_sub_mixed {x y : ℤ_[2]} (hx : IsUnit x) (hy : ¬ IsUnit y) : ‖x - y‖ = 1 := by
  rw [← PadicInt.isUnit_iff, toZ_unit, map_sub, (toZ_unit _).mp hx]
  have h1 : ∀ z : ZMod 2, ¬ z = 1 → 1 - z = 1 := by decide
  exact h1 _ (fun h => hy ((toZ_unit _).mpr h))

lemma S_sub {a b : ℤ_[2]ˣ} {x y : ℤ_[2]} (h : IsUnit x ↔ IsUnit y) :
    ‖x - y‖ = (1 / 2) * ‖S a b x - S a b y‖ := by
  rw [← norm_two_mul]
  by_cases hx : IsUnit x
  · rw [← norm_unit_mul a (x - y)]
    congr 1
    linear_combination -S_odd a b hx + S_odd a b (h.mp hx)
  · congr 1
    linear_combination -S_even a b hx + S_even a b (fun hy => hx (h.mpr hy))

lemma conj_isometry {a b c d : ℤ_[2]ˣ} {T : ℤ_[2] → ℤ_[2]} (h : IsConj a b c d T) (x y : ℤ_[2]) :
    ‖T x - T y‖ = ‖x - y‖ := by
  have key : ∀ n : ℕ, ∀ x y, ‖T x - T y‖ = ‖x - y‖ ∨
      (‖T x - T y‖ ≤ (1 / 2 : ℝ) ^ n ∧ ‖x - y‖ ≤ (1 / 2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => intro x y; right; constructor <;> simpa using PadicInt.norm_le_one _
    | succ n ih =>
      intro x y
      by_cases hxy : IsUnit x ↔ IsUnit y
      · have e1 := S_sub (a := a) (b := b) hxy
        have e2 := S_sub (a := c) (b := d) (x := T x) (y := T y) (by rw [h.1, h.1]; exact hxy)
        rw [← h.2, ← h.2] at e2
        rw [e1, e2, pow_succ]
        rcases ih (S a b x) (S a b y) with h3 | ⟨h3, h4⟩
        · left; rw [h3]
        · right; constructor <;> linarith
      · left
        by_cases hx : IsUnit x
        · have hy : ¬ IsUnit y := fun hy => hxy ⟨fun _ => hy, fun _ => hx⟩
          rw [norm_sub_mixed hx hy, norm_sub_mixed ((h.1 x).mpr hx) (fun h' => hy ((h.1 y).mp h'))]
        · have hy : IsUnit y := by
            by_contra hy
            exact hxy ⟨fun h => absurd h hx, fun h => absurd h hy⟩
          rw [norm_sub_rev, norm_sub_rev x y, norm_sub_mixed hy hx,
            norm_sub_mixed ((h.1 y).mpr hy) (fun h' => hx ((h.1 x).mp h'))]
  by_contra hne
  have l : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : ‖T x - T y‖ ≤ 0 := ge_of_tendsto' l (fun n => ((key n x y).resolve_left hne).1)
  have h2 : ‖x - y‖ ≤ 0 := ge_of_tendsto' l (fun n => ((key n x y).resolve_left hne).2)
  exact hne (by rw [le_antisymm h1 (norm_nonneg _), le_antisymm h2 (norm_nonneg _)])

lemma conj_comp {a b c d : ℤ_[2]ˣ} {T T' : ℤ_[2] → ℤ_[2]} (h : IsConj a b c d T) (h' : IsConj c d a b T') :
    ∀ x, T' (T x) = x := by
  have h1 : IsConj a b a b (fun x => T' (T x)) :=
    ⟨fun x => by rw [h'.1, h.1], fun x => by simp only [h.2, h'.2]⟩
  have h2 : IsConj a b a b (fun x => x) := ⟨fun x => Iff.rfl, fun x => rfl⟩
  intro x
  exact congrFun (fix_unique ((isConj_iff _ _ _ _ _).mp h1) ((isConj_iff _ _ _ _ _).mp h2)) x

lemma conj_zero {a b c d : ℤ_[2]ˣ} {T : ℤ_[2] → ℤ_[2]} (h : IsConj a b c d T) : T 0 = 0 := by
  have h0 : ¬ IsUnit (0 : ℤ_[2]) := not_isUnit_zero
  have h1 : S a b 0 = 0 := by
    apply two_cancel
    rw [S_even a b h0, mul_zero]
  have := ((isConj_iff _ _ _ _ _).mp h 0).2 h0
  rw [h1] at this
  linear_combination -this

theorem part1 (a b c d : ℤ_[2]ˣ) : ∃ T : ℤ_[2] ≃ᵢ ℤ_[2],
      IsConj a b c d T ∧ (∀ T' : ℤ_[2] → ℤ_[2], IsConj a b c d T' → T' = T) ∧ T 0 = 0 ∧
      ∃ g : ℤ_[2]ˣ → ℤ_[2]ˣ, (∀ x : ℤ_[2]ˣ, (g x : ℤ_[2]) = T x) ∧ IsUnitQuotientIsometry a b c d g := by
  obtain ⟨T, hT⟩ := fix_exists a b c d
  obtain ⟨T', hT'⟩ := fix_exists c d a b
  rw [← isConj_iff] at hT hT'
  have iso := conj_isometry hT
  have z := conj_zero hT
  have nT : ∀ y, ‖T y‖ = ‖y‖ := by
    intro y
    have := iso y 0
    rwa [z, sub_zero, sub_zero] at this
  refine ⟨⟨⟨T, T', conj_comp hT hT', conj_comp hT' hT⟩, ?_⟩, hT, ?_, z, ?_⟩
  · exact Isometry.of_dist_eq (fun x y => by rw [dist_eq_norm, dist_eq_norm]; exact iso x y)
  · intro T'' h''
    exact fix_unique ((isConj_iff _ _ _ _ _).mp h'') ((isConj_iff _ _ _ _ _).mp hT)
  · refine ⟨fun x => ((hT.1 x).mpr x.isUnit).unit, fun x => rfl, fun x y => iso x y, ?_⟩
    intro x hx
    have e1 := S_odd a b x.isUnit
    have e2 := ((isConj_iff _ _ _ _ _).mp hT x).1 x.isUnit
    have e3 : ‖(c : ℤ_[2]) * T x + d‖ = ‖(a : ℤ_[2]) * x + b‖ := by
      rw [e2, ← e1, norm_two_mul, norm_two_mul, nT]
    rw [norm_div, ← PadicInt.norm_def, ← PadicInt.norm_def]
    change ‖(a : ℤ_[2]) * x + b‖ / ‖(c : ℤ_[2]) * T x + d‖ = 1
    rw [e3]
    exact div_self (norm_ne_zero_iff.mpr hx)

theorem part3 (a b c d : ℤ_[2]ˣ) :
    {g : ℤ_[2]ˣ → ℤ_[2]ˣ | IsUnitQuotientIsometry a b c d g}.Infinite := by
  have hu : ∀ (u x : ℤ_[2]ˣ), IsUnit (((c⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * (u * (a * x + b) - d)) := by
    intro u x
    rw [toZ_unit, map_mul, map_sub, map_mul, map_add, map_mul, (toZ_unit _).mp a.isUnit,
      (toZ_unit _).mp b.isUnit, (toZ_unit _).mp d.isUnit, (toZ_unit _).mp x.isUnit,
      (toZ_unit _).mp u.isUnit, (toZ_unit _).mp (c⁻¹).isUnit]
    decide
  have hodd : ∀ n : ℕ, IsUnit (1 + 2 * (n : ℤ_[2])) := by
    intro n
    have h2 := not_unit_two_mul (n : ℤ_[2])
    rw [toZ_unit] at h2
    rw [toZ_unit, map_add, map_one]
    have h1 : ∀ z : ZMod 2, ¬ z = 1 → 1 + z = 1 := by decide
    exact h1 _ h2
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => fun x : ℤ_[2]ˣ => (hu (hodd n).unit x).unit)
  · intro m n hmn
    obtain ⟨x, hx⟩ : ∃ x : ℤ_[2]ˣ, (a * x + b : ℤ_[2]) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h1 := hcon 1
      have h2 := hcon (-1)
      push_cast at h1 h2
      have h3 : (2 : ℤ_[2]) * a = 0 := by linear_combination h1 - h2
      exact a.ne_zero (by simp at h3)
    have h1 := congrArg (fun u : ℤ_[2]ˣ => (u : ℤ_[2])) (congrFun hmn x)
    simp only [IsUnit.unit_spec] at h1
    have h2 := mul_left_cancel₀ (c⁻¹).ne_zero h1
    have h3 : ((m : ℤ_[2]) - n) * (2 * (a * x + b)) = 0 := by linear_combination h2
    have h4 := (mul_eq_zero.mp h3).resolve_right (mul_ne_zero two_ne_zero hx)
    exact_mod_cast sub_eq_zero.mp h4
  · intro n
    have hval : ∀ x : ℤ_[2]ˣ, (((hu (hodd n).unit x).unit : ℤ_[2]ˣ) : ℤ_[2]) =
      ((c⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * (((hodd n).unit : ℤ_[2]ˣ) * (a * x + b) - d) := fun x => rfl
    refine ⟨fun x y => ?_, fun x hx => ?_⟩
    · simp only [hval]
      have : ((c⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * (((hodd n).unit : ℤ_[2]ˣ) * (a * x + b) - d) -
        ((c⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * (((hodd n).unit : ℤ_[2]ˣ) * (a * y + b) - d) =
        ((c⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * (((hodd n).unit : ℤ_[2]ˣ) * (a * ((x : ℤ_[2]) - y))) := by ring
      rw [this, norm_unit_mul, norm_unit_mul, norm_unit_mul]
    · simp only [hval]
      have : (c : ℤ_[2]) * (((c⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * (((hodd n).unit : ℤ_[2]ˣ) * (a * x + b) - d)) + d
        = ((hodd n).unit : ℤ_[2]ˣ) * (a * x + b) := by
        rw [← mul_assoc, Units.mul_inv]; ring
      rw [this, norm_div, ← PadicInt.norm_def, ← PadicInt.norm_def, norm_unit_mul]
      exact div_self (norm_ne_zero_iff.mpr hx)

/-! Rationality. -/

lemma rat_of_S {a b : ℤ_[2]ˣ} (ha : IsRat a) (hb : IsRat b) {x : ℤ_[2]} (h : IsRat (S a b x)) : IsRat x := by
  obtain ⟨α, hα⟩ := ha
  obtain ⟨β, hβ⟩ := hb
  obtain ⟨q, hq⟩ := h
  by_cases hx : IsUnit x
  · have e := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) (S_odd a b hx)
    rw [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_mul, coe_two] at e
    have ha0 : ((a : ℤ_[2]) : ℚ_[2]) ≠ 0 := PadicInt.coe_ne_zero.mpr a.ne_zero
    refine ⟨(2 * q - β) / α, ?_⟩
    push_cast
    rw [hα, hβ, hq, div_eq_iff ha0]
    linear_combination e
  · have e := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) (S_even a b hx)
    rw [PadicInt.coe_mul, coe_two] at e
    refine ⟨2 * q, ?_⟩
    push_cast
    rw [hq, e]

lemma S_affine {a b : ℤ_[2]ˣ} (hb : IsRat b) (ha : IsRat a) (n : ℕ) (x : ℤ_[2]) :
    ∃ (k : ℕ) (r : ℚ), (2 : ℚ_[2]) ^ n * ((S a b)^[n] x : ℤ_[2]) = ((a : ℤ_[2]) : ℚ_[2]) ^ k * x + r := by
  obtain ⟨α, hα⟩ := ha
  obtain ⟨β, hβ⟩ := hb
  induction n with
  | zero => exact ⟨0, 0, by simp⟩
  | succ n ih =>
    obtain ⟨k, r, h⟩ := ih
    rw [Function.iterate_succ_apply']
    set y := (S a b)^[n] x
    by_cases hy : IsUnit y
    · have e := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) (S_odd a b hy)
      rw [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_mul, coe_two] at e
      refine ⟨k + 1, α * r + 2 ^ n * β, ?_⟩
      push_cast
      rw [hα, hβ, pow_succ, mul_assoc, e]
      linear_combination ((a : ℤ_[2]) : ℚ_[2]) * h
    · have e := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) (S_even a b hy)
      rw [PadicInt.coe_mul, coe_two] at e
      exact ⟨k, r, by rw [pow_succ, mul_assoc, e, h]⟩

lemma rat_of_periodic {a b : ℤ_[2]ˣ} (ha : IsRat a) (hb : IsRat b) {x : ℤ_[2]}
    (h : EventuallyPeriodic a b x) : IsRat x := by
  obtain ⟨m, p, hp, h⟩ := h
  rw [add_comm, Function.iterate_add_apply] at h
  have back : ∀ m : ℕ, ∀ x, IsRat ((S a b)^[m] x) → IsRat x := by
    intro m
    induction m with
    | zero => intro x h; exact h
    | succ m ih => intro x h; exact rat_of_S ha hb (ih _ h)
  apply back m
  set y := (S a b)^[m] x
  obtain ⟨k, r, e⟩ := S_affine hb ha p y
  rw [h] at e
  obtain ⟨α, hα⟩ := ha
  have hne : (2 : ℚ_[2]) ^ p - ((a : ℤ_[2]) : ℚ_[2]) ^ k ≠ 0 := by
    intro h0
    have h1 : (2 : ℤ_[2]) ^ p = (a : ℤ_[2]) ^ k := by
      apply PadicInt.ext
      push_cast
      exact sub_eq_zero.mp h0
    have h2 : IsUnit ((2 : ℤ_[2]) ^ p) := by rw [h1]; exact a.isUnit.pow k
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [pow_succ'] at h2
    exact not_unit_two_mul _ h2
  refine ⟨r / (2 ^ p - α ^ k), ?_⟩
  push_cast
  rw [hα, div_eq_iff hne]
  linear_combination -e

lemma int_even_of {n : ℤ} {z : ℤ_[2]} (h : (n : ℤ_[2]) = 2 * z) : ∃ m : ℤ, n = 2 * m := by
  have h1 := not_unit_two_mul z
  rw [← h, PadicInt.not_isUnit_iff, PadicInt.norm_int_lt_one_iff_dvd] at h1
  exact_mod_cast h1

lemma periodic_of_rat {x : ℤ_[2]} (h : IsRat x) : EventuallyPeriodic 1 1 x := by
  obtain ⟨r, hr⟩ := h
  have hr1 : ‖(r : ℚ_[2])‖ ≤ 1 := by rw [hr]; exact x.2
  have hq := PadicInt.isUnit_den r hr1
  set q : ℕ := r.den with hqdef
  have hq0 : (q : ℤ_[2]) ≠ 0 := hq.ne_zero
  have hqx : (q : ℤ_[2]) * x = (r.num : ℤ_[2]) := by
    apply PadicInt.ext
    push_cast
    rw [← hr]
    have := Rat.den_mul_eq_num r
    exact_mod_cast congrArg (fun t : ℚ => (t : ℚ_[2])) this
  set M : ℤ := |r.num| + q with hM
  have hqn : (0 : ℤ) ≤ q := Int.natCast_nonneg q
  have hb : ∀ j : ℕ, ∃ n : ℤ, |n| ≤ M ∧ (q : ℤ_[2]) * (S 1 1)^[j] x = (n : ℤ_[2]) := by
    intro j
    induction j with
    | zero => exact ⟨r.num, by omega, hqx⟩
    | succ j ih =>
      obtain ⟨n, hn, e⟩ := ih
      rw [Function.iterate_succ_apply']
      set y := (S 1 1)^[j] x
      have hr0 := abs_nonneg r.num
      by_cases hy : IsUnit y
      · have e1 := S_odd 1 1 hy
        rw [Units.val_one, one_mul] at e1
        have e2 : ((n + q : ℤ) : ℤ_[2]) = 2 * ((q : ℤ_[2]) * S 1 1 y) := by
          push_cast
          linear_combination -e - (q : ℤ_[2]) * e1
        obtain ⟨m, hm⟩ := int_even_of e2
        refine ⟨m, ?_, two_cancel ?_⟩
        · rw [abs_le] at hn ⊢
          constructor <;> omega
        · rw [← e2, hm]; push_cast; ring
      · have e1 := S_even 1 1 hy
        have e2 : (n : ℤ_[2]) = 2 * ((q : ℤ_[2]) * S 1 1 y) := by
          linear_combination -e - (q : ℤ_[2]) * e1
        obtain ⟨m, hm⟩ := int_even_of e2
        refine ⟨m, ?_, two_cancel ?_⟩
        · rw [abs_le] at hn ⊢
          constructor <;> omega
        · rw [← e2, hm]; push_cast; ring
  choose n hn e using hb
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun j : ℕ => (⟨n j, abs_le.mp (hn j)⟩ : Set.Icc (-M) M))
  have hnij : n i = n j := congrArg Subtype.val hf
  have hS : (S 1 1)^[i] x = (S 1 1)^[j] x := by
    apply mul_left_cancel₀ hq0
    rw [e, e, hnij]
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨i, j - i, by omega, by rw [Nat.add_sub_cancel' hlt.le, hS]⟩
  · exact ⟨j, i - j, by omega, by rw [Nat.add_sub_cancel' hlt.le, hS]⟩

lemma isRat_one : IsRat ((1 : ℤ_[2]ˣ) : ℤ_[2]) := ⟨1, by simp⟩

theorem part2 (a b : ℤ_[2]ˣ) (T : ℤ_[2] ≃ᵢ ℤ_[2]) (hT : IsConj a b 1 1 T) :
      (∀ x : ℤ_[2], IsRat (T x) ↔ EventuallyPeriodic a b x) ∧
      (IsRat a → IsRat b →
        (∀ y : ℤ_[2], IsRat y → IsRat (T.symm y)) ∧
        ((∀ x : ℤ_[2], IsUnit x → IsRat x → IsRat (T x)) ↔
          ∀ x : ℤ_[2], IsRat x → EventuallyPeriodic a b x)) := by
  have hit : ∀ n x, T ((S a b)^[n] x) = (S 1 1)^[n] (T x) := by
    intro n x
    exact (Function.Semiconj.iterate_right (f := T) (fun x => hT.2 x) n) x
  have h1 : ∀ x : ℤ_[2], IsRat (T x) ↔ EventuallyPeriodic a b x := by
    intro x
    constructor
    · intro h
      obtain ⟨m, p, hp, e⟩ := periodic_of_rat h
      exact ⟨m, p, hp, T.injective (by rw [hit, hit, e])⟩
    · rintro ⟨m, p, hp, e⟩
      exact rat_of_periodic isRat_one isRat_one ⟨m, p, hp, by rw [← hit, ← hit, e]⟩
  refine ⟨h1, fun ha hb => ⟨fun y hy => ?_, fun h => ?_, fun h x _ hx => (h1 x).mpr (h x hx)⟩⟩
  · apply rat_of_periodic ha hb
    rw [← h1, T.apply_symm_apply]
    exact hy
  · have key : ∀ n : ℕ, ∀ x : ℤ_[2], IsRat x → x ≠ 0 → x.valuation = n → IsRat (T x) := by
      intro n
      induction n with
      | zero =>
        intro x hx h0 hv
        refine h x ?_ hx
        rw [PadicInt.isUnit_iff, PadicInt.norm_eq_zpow_neg_valuation h0, hv]
        simp
      | succ n ih =>
        intro x hx h0 hv
        have hnu : ¬ IsUnit x := by
          rw [PadicInt.not_isUnit_iff, PadicInt.norm_eq_zpow_neg_valuation h0, hv]
          exact zpow_lt_one_of_neg₀ (by norm_num) (by push_cast; omega)
        have e := S_even a b hnu
        have e0 : S a b x ≠ 0 := by
          intro h'
          rw [h', mul_zero] at e
          exact h0 e.symm
        have hv' : (S a b x).valuation = n := by
          have h3 := PadicInt.valuation_mul (p := 2) (x := 2) (y := S a b x) two_ne_zero e0
          have h4 : (2 : ℤ_[2]).valuation = 1 := by exact_mod_cast PadicInt.valuation_p (p := 2)
          rw [e, hv, h4] at h3
          omega
        obtain ⟨q, hq⟩ := hx
        have e' := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) e
        rw [PadicInt.coe_mul, coe_two] at e'
        have hr : IsRat (S a b x) := ⟨q / 2, by
          push_cast
          rw [hq, ← e']
          have : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
          field_simp⟩
        obtain ⟨t, ht⟩ := ih _ hr e0 hv'
        refine ⟨2 * t, ?_⟩
        rw [((isConj_iff _ _ _ _ _).mp hT x).2 hnu]
        rw [PadicInt.coe_mul, coe_two, ← ht]
        push_cast
        rfl
    intro x hx
    rw [← h1]
    by_cases h0 : x = 0
    · rw [h0, conj_zero hT]
      exact ⟨0, by simp⟩
    · exact key _ x hx h0 rfl

end C2Proof

theorem OMA.solution : type_of% @OMA.S_mse_5095518_c2.main := by
  exact ⟨C2Proof.part1, C2Proof.part2, C2Proof.part3⟩
