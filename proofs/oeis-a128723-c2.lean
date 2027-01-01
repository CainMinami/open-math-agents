import OMAStatements.S_oeis_a128723_c2
import Mathlib

namespace OMA.P_oeis_a128723_c2

open OMA.S_oeis_a128723_c2 PowerSeries

/-- Paths from height `h` counted by the entry. -/
def W (h : ℕ) (p : List Step) : Prop := IsSkew h p ∧ NoOverlap p ∧ NoPeak1 h p

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsSkew, NoOverlap, NoPeak1]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsSkew]

lemma W_L0 (p : List Step) : ¬ W 0 (Step.L :: p) := by simp [W, IsSkew]

lemma W_D (h : ℕ) (p : List Step) : W (h + 1) (Step.D :: p) ↔ W h p := by
  simp [W, IsSkew, NoOverlap, NoPeak1]

lemma W_U1 (h : ℕ) : ¬ W h [Step.U] := by simp [W, IsSkew]

lemma W_UL (h : ℕ) (r : List Step) : ¬ W h (Step.U :: Step.L :: r) := by simp [W, NoOverlap]

lemma W_0UD (r : List Step) : ¬ W 0 (Step.U :: Step.D :: r) := by simp [W, NoPeak1]

lemma W_UU (h : ℕ) (r : List Step) : W h (Step.U :: Step.U :: r) ↔ W (h + 1) (Step.U :: r) := by
  rcases h with _ | h <;> simp [W, IsSkew, NoOverlap, NoPeak1]

lemma W_sUD (h : ℕ) (r : List Step) : W (h + 1) (Step.U :: Step.D :: r) ↔ W (h + 1) r := by
  simp [W, IsSkew, NoOverlap, NoPeak1]

lemma W_L1 (h : ℕ) : W (h + 1) [Step.L] ↔ h = 0 := by simp [W, IsSkew, NoOverlap, NoPeak1]

lemma W_LU (h : ℕ) (r : List Step) : ¬ W h (Step.L :: Step.U :: r) := by simp [W, NoOverlap]

lemma W_1LD (r : List Step) : ¬ W 1 (Step.L :: Step.D :: r) := by simp [W, IsSkew]

lemma W_1LL (r : List Step) : ¬ W 1 (Step.L :: Step.L :: r) := by simp [W, IsSkew]

lemma W_LD (h : ℕ) (r : List Step) : W (h + 2) (Step.L :: Step.D :: r) ↔ W h r := by
  simp [W, IsSkew, NoOverlap, NoPeak1]

lemma W_LL (h : ℕ) (r : List Step) : W (h + 2) (Step.L :: Step.L :: r) ↔ W (h + 1) (Step.L :: r) := by
  simp [W, IsSkew, NoOverlap, NoPeak1]

lemma len_ge : ∀ (p : List Step) (h : ℕ), IsSkew h p → h ≤ p.length
  | [], h, hp => by simp only [IsSkew] at hp; simp [hp]
  | Step.U :: q, h, hp => by
    have := len_ge q (h + 1) hp
    simp only [List.length_cons]; omega
  | Step.D :: q, 0, _ => by simp
  | Step.D :: q, h + 1, hp => by
    have := len_ge q h hp
    simp only [List.length_cons]; omega
  | Step.L :: q, 0, _ => by simp
  | Step.L :: q, h + 1, hp => by
    have := len_ge q h hp
    simp only [List.length_cons]; omega

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons Step.D) ++
      (ws n).map (List.cons Step.L)

lemma mem_ws : ∀ (n : ℕ) (p : List Step), p ∈ ws n ↔ p.length = n
  | 0, p => by cases p <;> simp [ws]
  | (n + 1), [] => by simp [ws]
  | (n + 1), (x :: q) => by
    have ih := mem_ws n q
    cases x <;> simp [ws, ih]

theorem nodup_ws : ∀ n, (ws n).Nodup
  | 0 => by simp [ws]
  | (n + 1) => by
    have h0 := nodup_ws n
    simp only [ws]
    simp [List.nodup_append, List.Nodup.map List.cons_injective h0]
    all_goals aesop

open Classical in
/-- The number of step lists of length `L` counted from height `h`. -/
noncomputable def g (L h : ℕ) : ℕ := (ws L).countP (fun p => decide (W h p))

open Classical in
/-- Those that, after a U step from height `h`, complete a counted path. -/
noncomputable def gU (L h : ℕ) : ℕ := (ws L).countP (fun p => decide (W h (Step.U :: p)))

open Classical in
/-- Those that, after an L step from height `h + 1`, complete a counted path. -/
noncomputable def gL (L h : ℕ) : ℕ := (ws L).countP (fun p => decide (W (h + 1) (Step.L :: p)))

lemma g_lt (L h : ℕ) (hl : L < h) : g L h = 0 := by
  classical
  rw [g, List.countP_eq_zero]
  intro p hp
  rw [mem_ws] at hp
  simp only [decide_eq_true_eq]
  intro hw
  have := len_ge p h hw.1
  omega

lemma gU_lt (L h : ℕ) (hl : L < h + 1) : gU L h = 0 := by
  classical
  rw [gU, List.countP_eq_zero]
  intro p hp
  rw [mem_ws] at hp
  simp only [decide_eq_true_eq]
  intro hw
  have := len_ge p (h + 1) hw.1
  omega

lemma g_zero0 : g 0 0 = 1 := by
  classical
  simp [g, ws, W_nil]

lemma g_succ0 (L : ℕ) : g (L + 1) 0 = gU L 0 := by
  classical
  simp [g, gU, ws, List.countP_append, List.countP_map, Function.comp_def, W_D0, W_L0]

lemma g_succ (L h : ℕ) : g (L + 1) (h + 1) = gU L (h + 1) + g L h + gL L h := by
  classical
  simp only [g, gU, gL, ws, List.countP_append, List.countP_map, Function.comp_def, W_D]

lemma gU_succ0 (L : ℕ) : gU (L + 1) 0 = gU L 1 := by
  classical
  simp [gU, ws, List.countP_append, List.countP_map, Function.comp_def, W_UU, W_0UD, W_UL]

lemma gU_succ (L h : ℕ) : gU (L + 1) (h + 1) = gU L (h + 2) + g L (h + 1) := by
  classical
  simp [g, gU, ws, List.countP_append, List.countP_map, Function.comp_def, W_UU, W_sUD, W_UL]

lemma gL_zero (h : ℕ) : gL 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases hh : h = 0 <;> simp [gL, ws, W_L1, hh]

lemma gL_succ0 (L : ℕ) : gL (L + 1) 0 = 0 := by
  classical
  simp [gL, ws, List.countP_append, List.countP_map, Function.comp_def, W_LU, W_1LD, W_1LL]

lemma gL_succ (L h : ℕ) : gL (L + 1) (h + 1) = g L h + gL L h := by
  classical
  simp [g, gL, ws, List.countP_append, List.countP_map, Function.comp_def, W_LU, W_LD, W_LL]

/-- The generating functions by semilength. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g (2 * m + h) h : ℚ)
noncomputable def VU (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (gU (2 * m + h + 1) h : ℚ)
noncomputable def VL (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (gL (2 * m + h) h : ℚ)

lemma Φ_zero : Φ 0 = 1 + X * VU 0 := by
  ext n
  rcases n with _ | k
  · simp [Φ, g_zero0]
  · rw [map_add, coeff_succ_X_mul]
    simp only [Φ, VU, coeff_mk, coeff_one, if_neg (show k + 1 ≠ 0 by omega), zero_add]
    rw [show 2 * (k + 1) + 0 = (2 * k + 0 + 1) + 0 + 1 by ring, g_succ0]

lemma Φ_succ (h : ℕ) : Φ (h + 1) = X * VU (h + 1) + Φ h + VL h := by
  ext n
  rw [map_add, map_add]
  simp only [Φ, VL, coeff_mk]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, g_succ]
  rcases n with _ | k
  · simp [gU_lt h (h + 1) (by omega)]
  · rw [coeff_succ_X_mul, VU, coeff_mk, show 2 * k + (h + 1) + 1 = 2 * (k + 1) + h by ring]
    push_cast; ring

lemma VU_zero : VU 0 = X * VU 1 := by
  ext n
  simp only [VU, coeff_mk]
  rw [show 2 * n + 0 + 1 = 2 * n + 1 by ring, gU_succ0]
  rcases n with _ | k
  · simp [gU_lt 0 1 (by omega)]
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * k + 1 + 1 = 2 * (k + 1) by ring]

lemma VU_succ (h : ℕ) : VU (h + 1) = X * VU (h + 2) + Φ (h + 1) := by
  ext n
  rw [map_add]
  simp only [VU, Φ, coeff_mk]
  rw [show 2 * n + (h + 1) + 1 = (2 * n + h + 1) + 1 by ring, gU_succ,
    show 2 * n + h + 1 = 2 * n + (h + 1) by ring]
  rcases n with _ | k
  · simp [gU_lt (h + 1) (h + 2) (by omega)]
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * k + (h + 2) + 1 = 2 * (k + 1) + (h + 1) by ring]
    push_cast; ring

lemma VL_zero : VL 0 = 1 := by
  ext n
  simp only [VL, coeff_mk, coeff_one]
  rcases n with _ | k
  · simp [gL_zero]
  · rw [show 2 * (k + 1) + 0 = (2 * k + 1) + 1 by ring, gL_succ0]
    simp

lemma VL_succ (h : ℕ) : VL (h + 1) = Φ h + VL h := by
  ext n
  rw [map_add]
  simp only [VL, Φ, coeff_mk]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, gL_succ]
  push_cast; ring

lemma uniq (D DU DL : ℕ → ℚ⟦X⟧) (h0 : D 0 = X * DU 0)
    (hs : ∀ h, D (h + 1) = X * DU (h + 1) + D h + DL h)
    (hU0 : DU 0 = X * DU 1) (hUs : ∀ h, DU (h + 1) = X * DU (h + 2) + D (h + 1))
    (hL0 : DL 0 = 0) (hLs : ∀ h, DL (h + 1) = D h + DL h) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h ∧ X ^ n ∣ DU h ∧ X ^ n ∣ DL h := by
    intro n
    induction n with
    | zero => exact fun h => ⟨by simp, by simp, by simp⟩
    | succ n ih =>
      have xs : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X * Y := fun Y hY => by
        rw [pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ hY
      intro h
      induction h with
      | zero =>
        refine ⟨?_, ?_, ?_⟩
        · rw [h0]; exact xs _ (ih 0).2.1
        · rw [hU0]; exact xs _ (ih 1).2.1
        · rw [hL0]; exact dvd_zero _
      | succ h ih2 =>
        have eD : X ^ (n + 1) ∣ D (h + 1) := by
          rw [hs h]; exact dvd_add (dvd_add (xs _ (ih (h + 1)).2.1) ih2.1) ih2.2.2
        refine ⟨eD, ?_, ?_⟩
        · rw [hUs h]; exact dvd_add (xs _ (ih (h + 2)).2.1) eD
        · rw [hLs h]; exact dvd_add ih2.1 ih2.2.2
  intro h
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) h).1) n (by omega)
  simpa using this

lemma S_sq : S ^ 2 = R := by
  rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma S_const : constantCoeff S = 1 := by
  have hR : constantCoeff (R - 1) = 0 := by simp [R]
  have hf : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by
    simp [binomialSeries_constantCoeff]
  have h := constantCoeff_subst_eq_zero hR _ hf
  rw [S, show PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) by ring,
    ← coe_substAlgHom (.of_constantCoeff_zero' hR), map_add, map_one, coe_substAlgHom, map_add,
    map_one, add_eq_left]
  exact h

/-- The series (1 + x - S)/(2x). -/
noncomputable def r : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 1) (PowerSeries.C (1 / 2 : ℚ) * (1 + X - S))

lemma X_r : X * r = PowerSeries.C (1 / 2 : ℚ) * (1 + X - S) := by
  ext n
  rcases n with _ | n
  · simp [S_const]
  · rw [coeff_succ_X_mul]
    simp [r]

lemma S_eq : S = 1 + X - 2 * (X * r) := by
  rw [X_r, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma hr : X * (r ^ 2 - r - 1) = r - 2 := by
  have h := S_sq
  rw [S_eq, R] at h
  have h4 : X * (4 * (X * (r ^ 2 - r - 1) - (r - 2))) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 h4 with h' | h'
  · exact absurd h' X_ne_zero
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' (by
        intro e
        have := congrArg constantCoeff e
        rw [← map_ofNat PowerSeries.C 4, constantCoeff_C, map_zero] at this
        norm_num at this)
    · exact sub_eq_zero.1 h''

/-- The inverse of 1 - x(r - 2). -/
noncomputable def K : ℚ⟦X⟧ := (1 - X * (r - 2))⁻¹

lemma hK : K * (1 - X * (r - 2)) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp)

/-- The candidate solution. -/
noncomputable def Ψ : ℕ → ℚ⟦X⟧
  | 0 => 2 * K - 1
  | (h + 1) => 2 * K * (r - 1) * r ^ h
noncomputable def ΨU : ℕ → ℚ⟦X⟧
  | 0 => 2 * X * K * (r ^ 2 - r - 1)
  | (h + 1) => 2 * K * (r ^ 2 - r - 1) * r ^ h
noncomputable def ΨL : ℕ → ℚ⟦X⟧
  | 0 => 1
  | (h + 1) => 2 * K * r ^ h

lemma Φ_eq_Ψ (h : ℕ) : Φ h = Ψ h := by
  have := uniq (fun h => Φ h - Ψ h) (fun h => VU h - ΨU h) (fun h => VL h - ΨL h)
    (by
      have e1 := Φ_zero
      have e2 : Ψ 0 = 1 + X * ΨU 0 := by
        simp only [Ψ, ΨU]
        linear_combination 2 * hK - 2 * X * K * hr
      linear_combination e1 - e2)
    (fun h => by
      have e1 := Φ_succ h
      have e2 : Ψ (h + 1) = X * ΨU (h + 1) + Ψ h + ΨL h := by
        rcases h with _ | h
        · simp only [Ψ, ΨU, ΨL, pow_zero, mul_one]
          linear_combination (-2 * K) * hr
        · simp only [Ψ, ΨU, ΨL]
          linear_combination (-2 * K * r ^ (h + 1)) * hr
      linear_combination e1 - e2)
    (by
      have e1 := VU_zero
      have e2 : ΨU 0 = X * ΨU 1 := by
        simp only [ΨU, pow_zero, mul_one]
        ring
      linear_combination e1 - e2)
    (fun h => by
      have e1 := VU_succ h
      have e2 : ΨU (h + 1) = X * ΨU (h + 2) + Ψ (h + 1) := by
        simp only [Ψ, ΨU]
        linear_combination (-2 * K * r ^ (h + 1)) * hr
      linear_combination e1 - e2)
    (by simp [VL_zero, ΨL])
    (fun h => by
      have e1 := VL_succ h
      have e2 : ΨL (h + 1) = Ψ h + ΨL h := by
        rcases h with _ | h
        · simp only [Ψ, ΨL]
          ring
        · simp only [Ψ, ΨL]
          ring
      linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

lemma G_eq : G = X * Ψ 0 := by
  have hQ : (3 + X : ℚ⟦X⟧) * (3 + X : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have key : (1 - X ^ 2 - S) * (1 - X * (r - 2)) = X * (1 + X * (r - 2)) * (3 + X) := by
    linear_combination (-(1 - X * (r - 2))) * S_eq + (-2 * X) * hr
  simp only [G, Ψ]
  linear_combination (-((1 - X ^ 2 - S) * (3 + X : ℚ⟦X⟧)⁻¹) - X) * hK +
    (X * (1 + X * (r - 2)) * K) * hQ + ((3 + X : ℚ⟦X⟧)⁻¹ * K) * key

lemma a_eq_g (n : ℕ) : a n = g (2 * n) 0 := by
  classical
  let L := (ws (2 * n)).filter (fun p => decide (W 0 p))
  have e : {p : List Step // p.length = 2 * n ∧ IsSkew 0 p ∧ NoOverlap p ∧ NoPeak1 0 p} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq]
      rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), g, List.countP_eq_length_filter]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 1) G := by
  have h := congrArg (coeff n) (Φ_eq_Ψ 0)
  simp only [Φ, coeff_mk, add_zero] at h
  rw [a_eq_g, h, G_eq, coeff_succ_X_mul]

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 1) G

/-- Mathar's recurrence for the coefficients of the g.f. (the former edition's theorem; the
proof is the one on main). -/
theorem pa_rec : ∀ n : ℕ, 4 ≤ n →
    (3 * (n : ℚ) + 3) * pa n + (-17 * (n : ℚ) + 10) * pa (n - 1) + (9 * (n : ℚ) - 27) * pa (n - 2)
      + (5 * (n : ℚ) - 10) * pa (n - 3) = 0 := by
  have hS : S * S = R := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
      ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
      binomialSeries_nat]
    simp [substAlgHom_X]
  set A := (1 - X^2 - S) * (3+X)⁻¹ with hA
  have hB : (1 - X^2 - A*(3+X))^2 = R := by
    rw [hA, mul_assoc, PowerSeries.inv_mul_cancel, ← hS]; ring; simp [map_ofNat]
  -- Differentiate the square and eliminate the root without dividing by it.
  have hO :
      (C 6 - C 34 * X + C 18 * X^2 + C 10 * X^3) * d⁄dX ℚ A + (C 20 - C 36 * X) * A =
      C 6 - C 14 * X + C 18 * X^2 - C 10 * X^3 := by
    linear_combination (norm := (simp [R, ← map_ofNat C]; simp only [map_ofNat]; ring1))
      2 * d⁄dX ℚ (1 - X^2 - A*(3+X)) * hB - (1 - X^2 - A*(3+X)) * congrArg (d⁄dX ℚ) hB
  intro n hn
  obtain ⟨n, rfl⟩ := le_iff_exists_add'.1 hn
  have := congrArg (coeff (n+4)) hO
  simp [pa, G, ← hA, add_mul, sub_mul, mul_assoc, coeff_X_pow_mul', coeff_derivative] at this ⊢
  linarith

end OMA.P_oeis_a128723_c2

open OMA.P_oeis_a128723_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a128723_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact pa_rec n hn
