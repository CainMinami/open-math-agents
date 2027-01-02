import OMAStatements.S_oeis_a119012_c2
import Mathlib

namespace OMA.P_oeis_a119012_c2

open OMA.S_oeis_a119012_c2 PowerSeries

/-- Paths from height `h` counted by the entry. -/
def W (h : ℕ) (p : List Step) : Prop := IsDyck h p ∧ HillFree h p

/-- The allowed levels of a peak. -/
def Ok (k : ℕ) : Prop := 2 ≤ k

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsDyck, HillFree]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsDyck]

lemma W_D (h : ℕ) (p : List Step) : W (h + 1) (Step.D :: p) ↔ W h p := by
  simp [W, IsDyck, HillFree]

lemma W_U1 (h : ℕ) : ¬ W h [Step.U] := by simp [W, IsDyck]

lemma W_UU (h : ℕ) (r : List Step) : W h (Step.U :: Step.U :: r) ↔ W (h + 1) (Step.U :: r) := by
  simp [W, IsDyck, HillFree]

lemma W_UD (h : ℕ) (r : List Step) : W h (Step.U :: Step.D :: r) ↔ Ok (h + 1) ∧ W h r := by
  simp [W, IsDyck, HillFree, Ok]
  tauto

lemma len_ge : ∀ (p : List Step) (h : ℕ), IsDyck h p → h ≤ p.length
  | [], h, hp => by simp only [IsDyck] at hp; simp [hp]
  | Step.U :: q, h, hp => by
    have := len_ge q (h + 1) hp
    simp only [List.length_cons]; omega
  | Step.D :: q, 0, _ => by simp
  | Step.D :: q, h + 1, hp => by
    have := len_ge q h hp
    simp only [List.length_cons]; omega

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons Step.D)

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
    refine List.Nodup.append (h0.map List.cons_injective) (h0.map List.cons_injective) ?_
    simp [List.disjoint_left]

open Classical in
/-- The number of step lists of length `L` counted from height `h`. -/
noncomputable def g (L h : ℕ) : ℕ := (ws L).countP (fun p => decide (W h p))

open Classical in
/-- Those that, after a U step, are counted from height `h`. -/
noncomputable def gU (L h : ℕ) : ℕ := (ws L).countP (fun p => decide (W h (Step.U :: p)))

/-- The weight of a peak at level `k`. -/
noncomputable def cc (k : ℕ) : ℚ := by
  classical
  exact if Ok k then 1 else 0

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

lemma g_zero (h : ℕ) : g 0 (h + 1) = 0 := by
  classical
  simp [g, ws, W_nil]

lemma g_succ0 (L : ℕ) : g (L + 1) 0 = gU L 0 := by
  classical
  simp [g, gU, ws, List.countP_append, List.countP_map, Function.comp_def, W_D0]

lemma g_succ (L h : ℕ) : g (L + 1) (h + 1) = gU L (h + 1) + g L h := by
  classical
  simp only [g, gU, ws, List.countP_append, List.countP_map, Function.comp_def, W_D]

lemma gU_succ (L h : ℕ) : (gU (L + 1) h : ℚ) = gU L (h + 1) + cc (h + 1) * g L h := by
  classical
  simp only [g, gU, ws, List.countP_append, List.countP_map, Function.comp_def, W_UU, W_UD]
  by_cases hk : Ok (h + 1)
  · simp [hk, cc]
  · simp [hk, cc]


lemma countP_sum (l : List (List Step)) (P : List Step → Prop) [DecidablePred P] :
    l.countP (fun x => decide (P x)) = (l.map fun x => if P x then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.countP_cons, ih, List.map_cons, List.sum_cons]
    by_cases hx : P x <;> simp [hx, add_comm]

/-- The generating functions by semilength. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g (2 * m + h) h : ℚ)
noncomputable def V (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (gU (2 * m + h + 1) h : ℚ)

lemma Φ_zero : Φ 0 = 1 + X * V 0 := by
  ext n
  rcases n with _ | m
  · simp [Φ, g_zero0]
  · rw [map_add, coeff_succ_X_mul]
    simp only [Φ, V, coeff_mk, coeff_one, if_neg (show m + 1 ≠ 0 by omega), zero_add]
    rw [show 2 * (m + 1) + 0 = (2 * m + 0 + 1) + 1 by ring, g_succ0]

lemma Φ_succ (h : ℕ) : Φ (h + 1) = X * V (h + 1) + Φ h := by
  ext n
  simp only [Φ, V, coeff_mk, map_add]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, g_succ]
  rcases n with _ | k
  · simpa using gU_lt h (h + 1) (by omega)
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * (k + 1) + h = 2 * k + (h + 1) + 1 by ring]
    push_cast; ring

lemma V_rec (h : ℕ) : V h = X * V (h + 1) + C (cc (h + 1)) * Φ h := by
  ext n
  simp only [Φ, V, coeff_mk, map_add, coeff_C_mul]
  rw [show 2 * n + h + 1 = (2 * n + h) + 1 by ring, gU_succ]
  rcases n with _ | k
  · simpa using gU_lt h (h + 1) (by omega)
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * (k + 1) + h = 2 * k + (h + 1) + 1 by ring]

lemma hv_D (h : ℕ) (p : List Step) : highValleys (h + 1) (Step.D :: p)
    = highValleys h p + (if 1 ≤ h ∧ p.head? = some Step.U then 1 else 0) := by
  rcases p with _ | ⟨s, r⟩
  · simp [highValleys]
  · rcases s
    · simp [highValleys]; omega
    · simp [highValleys]

lemma hv_UU (h : ℕ) (r : List Step) :
    highValleys h (Step.U :: Step.U :: r) = highValleys (h + 1) (Step.U :: r) := by
  simp [highValleys]

lemma hv_UD (h : ℕ) (r : List Step) : highValleys h (Step.U :: Step.D :: r)
    = highValleys h r + (if 1 ≤ h ∧ r.head? = some Step.U then 1 else 0) := by
  rw [show highValleys h (Step.U :: Step.D :: r) = highValleys (h + 1) (Step.D :: r) by
    simp [highValleys], hv_D]

lemma hv_le : ∀ (p : List Step) (h : ℕ), highValleys h p ≤ p.length
  | [], h => by simp [highValleys]
  | Step.U :: r, h => by
    have := hv_le r (h + 1)
    simp only [highValleys, List.length_cons]; omega
  | [Step.D], h => by simp [highValleys]
  | Step.D :: Step.U :: r, h => by
    have := hv_le (Step.U :: r) (h - 1)
    simp only [highValleys, List.length_cons] at this ⊢
    split_ifs <;> omega
  | Step.D :: Step.D :: r, h => by
    have := hv_le (Step.D :: r) (h - 1)
    simp only [highValleys, List.length_cons] at this ⊢
    omega

open Classical in
/-- The valleys strictly above the x-axis of the step lists of length `L` counted from height `h`. -/
noncomputable def T (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W h p then highValleys h p else 0)).sum

open Classical in
/-- The same after a U step. -/
noncomputable def TU (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W h (Step.U :: p) then highValleys h (Step.U :: p) else 0)).sum

open Classical in
/-- The valley made by a D step down to height `h` with the first step of the rest. -/
noncomputable def hd (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W h p then (if 1 ≤ h ∧ p.head? = some Step.U then 1 else 0) else 0)).sum

lemma sum_ite_add2 (l : List (List Step)) (P : List Step → Prop) [DecidablePred P]
    (F G : List Step → ℕ) :
    (l.map fun p => if P p then F p + G p else 0).sum
      = (l.map fun p => if P p then F p else 0).sum + (l.map fun p => if P p then G p else 0).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases hq : P q <;> simp [hq] <;> ring

lemma hd_zero (h : ℕ) : hd 0 h = 0 := by
  classical
  simp [hd, ws]

lemma hd_succ (L h : ℕ) : hd (L + 1) h = if 1 ≤ h then gU L h else 0 := by
  classical
  simp only [hd, gU, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    List.head?_cons, countP_sum]
  by_cases h1 : 1 ≤ h
  · simp [h1]
  · simp [h1]

lemma TU_lt (L h : ℕ) (hl : L < h + 1) : TU L h = 0 := by
  classical
  rw [TU, List.sum_eq_zero]
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  rw [mem_ws] at hp
  rw [if_neg]
  intro hw
  have := len_ge p (h + 1) hw.1
  omega

lemma T_zero (h : ℕ) : T 0 h = 0 := by
  classical
  simp [T, ws, highValleys]

lemma T_succ0 (L : ℕ) : T (L + 1) 0 = TU L 0 := by
  classical
  simp [T, TU, ws, List.map_append, List.sum_append, Function.comp_def, W_D0]

lemma T_succ (L h : ℕ) : T (L + 1) (h + 1) = TU L (h + 1) + (T L h + hd L h) := by
  classical
  simp only [T, TU, hd, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_D,
    hv_D]
  rw [sum_ite_add2]

open Classical in
lemma TU_succN (L h : ℕ) :
    TU (L + 1) h = TU L (h + 1) + (if Ok (h + 1) then T L h + hd L h else 0) := by
  classical
  simp only [TU, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    W_UU, W_UD, hv_UU, hv_UD]
  congr 1
  by_cases hk : Ok (h + 1)
  · simp only [hk, true_and, if_true]
    unfold T hd
    rw [sum_ite_add2]
  · simp [hk]

lemma TU_succ (L h : ℕ) :
    (TU (L + 1) h : ℚ) = TU L (h + 1) + cc (h + 1) * T L h + cc (h + 1) * hd L h := by
  classical
  rw [TU_succN]
  by_cases hk : Ok (h + 1)
  · simp only [hk, if_true, cc]; push_cast; ring
  · simp [hk, cc]

noncomputable def Θ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (T (2 * m + h) h : ℚ)
noncomputable def ΘV (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (TU (2 * m + h + 1) h : ℚ)

/-- The indicator of a positive height. -/
noncomputable def ip (h : ℕ) : ℚ := if 1 ≤ h then 1 else 0

lemma hd_ser (h : ℕ) : PowerSeries.mk (fun m => (hd (2 * m + h) h : ℚ)) = C (ip h) * (X * V h) := by
  ext n
  rw [coeff_mk, coeff_C_mul]
  rcases n with _ | k
  · rcases h with _ | h
    · simp [hd_zero]
    · rw [show 2 * 0 + (h + 1) = h + 1 by ring, hd_succ, gU_lt h (h + 1) (by omega)]
      simp
  · rw [coeff_succ_X_mul, show 2 * (k + 1) + h = (2 * k + h + 1) + 1 by ring, hd_succ]
    simp only [V, coeff_mk, ip]
    split_ifs <;> simp

lemma Θ_zero : Θ 0 = X * ΘV 0 := by
  ext n
  rcases n with _ | m
  · simp [Θ, T_zero]
  · rw [coeff_succ_X_mul]
    simp only [Θ, ΘV, coeff_mk]
    rw [show 2 * (m + 1) + 0 = (2 * m + 0 + 1) + 1 by ring, T_succ0]

lemma Θ_succ (h : ℕ) : Θ (h + 1) = X * ΘV (h + 1) + Θ h + C (ip h) * (X * V h) := by
  rw [← hd_ser]
  ext n
  simp only [Θ, ΘV, coeff_mk, map_add]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, T_succ]
  rcases n with _ | k
  · have := TU_lt h (h + 1) (by omega)
    simp [this]
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * (k + 1) + h = 2 * k + (h + 1) + 1 by ring]
    push_cast; ring

lemma ΘV_rec (h : ℕ) :
    ΘV h = X * ΘV (h + 1) + C (cc (h + 1)) * Θ h + C (cc (h + 1)) * (C (ip h) * (X * V h)) := by
  rw [← hd_ser]
  ext n
  simp only [Θ, ΘV, coeff_mk, map_add, coeff_C_mul]
  rw [show 2 * n + h + 1 = (2 * n + h) + 1 by ring, TU_succ]
  rcases n with _ | k
  · have := TU_lt h (h + 1) (by omega)
    simp [this]
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * (k + 1) + h = 2 * k + (h + 1) + 1 by ring]

lemma uniq (D DV : ℕ → ℚ⟦X⟧) (c : ℕ → ℚ) (h0 : D 0 = X * DV 0)
    (hs : ∀ h, D (h + 1) = X * DV (h + 1) + D h)
    (hV : ∀ h, DV h = X * DV (h + 1) + C (c h) * D h) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, (∀ h, X ^ n ∣ D h) ∧ (∀ h, X ^ n ∣ DV h) := by
    intro n
    induction n with
    | zero => exact ⟨fun h => by simp, fun h => by simp⟩
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have xs : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X * Y := fun Y hY => by
        rw [pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ hY
      have hD : ∀ h, X ^ (n + 1) ∣ D h := by
        intro h
        induction h with
        | zero => rw [h0]; exact xs _ (ih2 0)
        | succ h ih4 => rw [hs h]; exact dvd_add (xs _ (ih2 _)) ih4
      refine ⟨hD, fun h => ?_⟩
      rw [hV h]
      exact dvd_add (xs _ (ih2 _)) (Dvd.dvd.mul_left (hD h) _)
  intro h
  ext n
  have := (X_pow_dvd_iff.1 ((hd (n + 1)).1 h)) n (by omega)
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


/-- The Catalan series (1 - S)/(2x). -/
noncomputable def Cc : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 1) (PowerSeries.C (1 / 2 : ℚ) * (1 - S))

lemma X_Cc : X * Cc = PowerSeries.C (1 / 2 : ℚ) * (1 - S) := by
  ext n
  rcases n with _ | n
  · simp [S_const]
  · rw [coeff_succ_X_mul]
    simp [Cc]

lemma S_eq : S = 1 - 2 * X * Cc := by
  rw [mul_assoc, X_Cc, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma hq : X * Cc ^ 2 - Cc + 1 = 0 := by
  have h := S_sq
  rw [S_eq, R] at h
  have h4 : X * (4 * (X * Cc ^ 2 - Cc + 1)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 h4 with h' | h'
  · exact absurd h' X_ne_zero
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' (by
        intro e
        have := congrArg constantCoeff e
        rw [← map_ofNat PowerSeries.C 4, constantCoeff_C, map_zero] at this
        norm_num at this)
    · exact h''


lemma canc (M E : ℚ⟦X⟧) (hM : constantCoeff M ≠ 0) (h : M * E = 0) : E = 0 :=
  (mul_eq_zero.1 h).resolve_left (fun e => hM (by rw [e, map_zero]))

noncomputable def Ei : ℚ⟦X⟧ := (X + 2)⁻¹
noncomputable def Di : ℚ⟦X⟧ := ((X + 2) ^ 2 * (4 * X - 1))⁻¹

lemma hEi : Ei * (X + 2) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp [← map_ofNat PowerSeries.C])
lemma hDi : Di * ((X + 2) ^ 2 * (4 * X - 1)) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp [← map_ofNat PowerSeries.C])

/-- The candidate for x times the path counts. -/
noncomputable def Xph : ℚ⟦X⟧ := X * (1 + Cc) * Ei
noncomputable def Xv : ℚ⟦X⟧ := (-1 + (X + 1) * Cc) * Ei
noncomputable def Xv0 : ℚ⟦X⟧ := (-(X + 1) + Cc) * Ei

/-- The candidate for x^2 times the totals. -/
noncomputable def Y : ℚ⟦X⟧ := 2*X^3 + 3*X^2 + 2*X - 1 + (X^3 - 2*X^2 - 3*X + 1) * Cc
noncomputable def P : ℚ⟦X⟧ := X * (6*X^3 + 10*X^2 - 1 - (4*X^4 + 10*X^3 + 7*X^2 + X - 1) * Cc) * Di
noncomputable def Q : ℚ⟦X⟧ := X^3 * (X + 2) * (-3 + (2*X + 1) * Cc) * Di
noncomputable def PP : ℚ⟦X⟧ := (X + 1) * Y * Di
noncomputable def QQ : ℚ⟦X⟧ := X^2 * (X + 2) * (-(2*X + 1) - (X - 1) * Cc) * Di
noncomputable def T0 : ℚ⟦X⟧ := X * Y * Di
noncomputable def TV0 : ℚ⟦X⟧ := Y * Di

lemma c0 : Xph - (X + X * Xv0) = 0 :=
  canc (X + 2) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [Xph, Xv, Xv0, P, Q, PP, QQ, T0, TV0, Y]; linear_combination (X*(X + 2)) * hEi)

lemma cs : Xph * Cc - (X * Xv * Cc + Xph) = 0 :=
  canc (X + 2) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [Xph, Xv, Xv0, P, Q, PP, QQ, T0, TV0, Y]; linear_combination (-X*(Cc^2*X - Cc + 1)) * hEi + (-X) * hq)

lemma cV0 : Xv0 - X * Xv * Cc = 0 :=
  canc (X + 2) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [Xph, Xv, Xv0, P, Q, PP, QQ, T0, TV0, Y]; linear_combination (-(X + 1)*(Cc^2*X - Cc + 1)) * hEi + (-X - 1) * hq)

lemma cVs : Xv - (X * Xv * Cc + Xph) = 0 :=
  canc (X + 2) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [Xph, Xv, Xv0, P, Q, PP, QQ, T0, TV0, Y]; linear_combination (-(X + 1)*(Cc^2*X - Cc + 1)) * hEi + (-X - 1) * hq)

lemma E0 : (P + Q) * Cc - (X * (PP + QQ) * Cc + T0) = 0 :=
  canc ((X + 2)^2*(4*X - 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [Xph, Xv, Xv0, P, Q, PP, QQ, T0, TV0, Y]; linear_combination (-X*(Cc^2*X - Cc + 1)*(2*X^3 + 3*X^2 + 2*X - 1)) * hDi + (-X*(2*X^3 + 3*X^2 + 2*X - 1)) * hq)

lemma E1 : Q * Cc - X * QQ * Cc - Q = 0 :=
  canc ((X + 2)^2*(4*X - 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [Xph, Xv, Xv0, P, Q, PP, QQ, T0, TV0, Y]; linear_combination (3*X^3*(X + 2)*(Cc^2*X - Cc + 1)) * hDi + (3*X^3*(X + 2)) * hq)

lemma E2 : (P + 2 * Q) * Cc - X * (PP + 2 * QQ) * Cc - (P + Q) - X ^ 2 * Xv = 0 :=
  canc ((X + 2)^3*(4*X - 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [Xph, Xv, Xv0, P, Q, PP, QQ, T0, TV0, Y]; linear_combination (-X^2*(X + 2)^2*(4*X - 1)*(Cc*X + Cc - 1)) * hEi + (X*(X + 2)*(Cc^2*X^4 + 3*Cc^2*X^3 - 2*Cc^2*X^2 + Cc^2*X + 4*Cc*X^4 + 10*Cc*X^3 + 2*Cc*X^2 - Cc - 3*X^3 - 4*X^2 + 1)) * hDi + (X*(X + 2)*(X^3 + 3*X^2 - 2*X + 1)) * hq)

lemma F0 : TV0 - X * (PP + QQ) * Cc = 0 :=
  canc ((X + 2)^2*(4*X - 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [Xph, Xv, Xv0, P, Q, PP, QQ, T0, TV0, Y]; linear_combination ((Cc^2*X - Cc + 1)*(2*X^3 + 3*X^2 + 2*X - 1)) * hDi + (2*X^3 + 3*X^2 + 2*X - 1) * hq)

lemma F1 : QQ - X * QQ * Cc - Q = 0 :=
  canc ((X + 2)^2*(4*X - 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [Xph, Xv, Xv0, P, Q, PP, QQ, T0, TV0, Y]; linear_combination (X^2*(X - 1)*(X + 2)*(Cc^2*X - Cc + 1)) * hDi + (X^2*(X - 1)*(X + 2)) * hq)

lemma F2 : PP + QQ - X * (PP + 2 * QQ) * Cc - (P + Q) - X ^ 2 * Xv = 0 :=
  canc ((X + 2)^3*(4*X - 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [Xph, Xv, Xv0, P, Q, PP, QQ, T0, TV0, Y]; linear_combination (-X^2*(X + 2)^2*(4*X - 1)*(Cc*X + Cc - 1)) * hEi + ((X + 2)*(Cc^2*X^5 + 3*Cc^2*X^4 + Cc^2*X^3 + 2*Cc^2*X^2 - Cc^2*X + 4*Cc*X^5 + 10*Cc*X^4 + 2*Cc*X^3 - 3*Cc*X^2 - 2*Cc*X + Cc - 3*X^4 - 4*X^3 + 3*X^2 + 2*X - 1)) * hDi + ((X + 2)*(X^4 + 3*X^3 + X^2 + 2*X - 1)) * hq)

noncomputable def Ψc (h : ℕ) : ℚ⟦X⟧ := Xph * Cc ^ h
noncomputable def Vc (h : ℕ) : ℚ⟦X⟧ := if h = 0 then Xv0 else Xv * Cc ^ h

lemma cc_one : cc 1 = 0 := by simp [cc, Ok]
lemma cc_two (k : ℕ) : cc (k + 2) = 1 := by simp [cc, Ok]

lemma Φ_eq (h : ℕ) : X * Φ h = Ψc h ∧ X * V h = Vc h := by
  have hu := uniq (fun h => X * Φ h - Ψc h) (fun h => X * V h - Vc h) (fun h => cc (h + 1))
    (by
      have e1 := Φ_zero
      simp only [Ψc, Vc, if_true, pow_zero, mul_one]
      linear_combination X * e1 - c0)
    (fun h => by
      have e1 := Φ_succ h
      simp only [Ψc, Vc, show h + 1 ≠ 0 by omega, if_false]
      linear_combination X * e1 - Cc ^ h * cs)
    (fun h => by
      have e1 := V_rec h
      rcases h with _ | k
      · simp only [Ψc, Vc, if_true, zero_add, one_ne_zero, if_false, pow_one, cc_one, map_zero,
          zero_mul, add_zero] at e1 ⊢
        linear_combination X * e1 - cV0
      · simp only [Ψc, Vc, show k + 1 ≠ 0 by omega, show k + 1 + 1 ≠ 0 by omega, if_false,
          cc_two, map_one, one_mul] at e1 ⊢
        linear_combination X * e1 - Cc ^ (k + 1) * cVs)
  have hD := hu
  refine ⟨sub_eq_zero.1 (hD h), ?_⟩
  rcases h with _ | k
  · have e1 := Φ_zero
    have a0 := hD 0
    have : X * (X * V 0 - Vc 0) = 0 := by
      simp only [Ψc, Vc, if_true, pow_zero, mul_one] at a0 ⊢
      linear_combination a0 + c0 - X * e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left X_ne_zero)
  · have e1 := Φ_succ k
    have a1 := hD (k + 1)
    have a0 := hD k
    have : X * (X * V (k + 1) - Vc (k + 1)) = 0 := by
      simp only [Ψc, Vc, show k + 1 ≠ 0 by omega, if_false] at a0 a1 ⊢
      linear_combination a1 - a0 + Cc ^ k * cs - X * e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left X_ne_zero)

noncomputable def Θc (h : ℕ) : ℚ⟦X⟧ := if h = 0 then T0 else (P + Q * (h : ℚ⟦X⟧)) * Cc ^ h
noncomputable def ΘVc (h : ℕ) : ℚ⟦X⟧ := if h = 0 then TV0 else (PP + QQ * (h : ℚ⟦X⟧)) * Cc ^ h

lemma ip_zero : ip 0 = 0 := by simp [ip]
lemma ip_succ (k : ℕ) : ip (k + 1) = 1 := by simp [ip]

lemma Θ_eq (h : ℕ) : X ^ 2 * Θ h = Θc h := by
  have hV : ∀ h, X * V h = Vc h := fun h => (Φ_eq h).2
  have hu := uniq (fun h => X ^ 2 * Θ h - Θc h) (fun h => X ^ 2 * ΘV h - ΘVc h) (fun h => cc (h + 1))
    (by
      have e1 := Θ_zero
      simp only [Θc, ΘVc, if_true, T0, TV0]
      linear_combination X ^ 2 * e1)
    (fun h => by
      have e1 := Θ_succ h
      rcases h with _ | k
      · simp only [Θc, ΘVc, if_true, zero_add, one_ne_zero, if_false, pow_one, ip_zero, map_zero,
          zero_mul, add_zero, Nat.cast_one, mul_one] at e1 ⊢
        linear_combination X ^ 2 * e1 - E0
      · have hv := hV (k + 1)
        simp only [Θc, ΘVc, Vc, show k + 1 ≠ 0 by omega, show k + 1 + 1 ≠ 0 by omega, if_false,
          ip_succ, map_one, one_mul] at e1 hv ⊢
        push_cast
        linear_combination X ^ 2 * e1 + X ^ 2 * hv - Cc ^ (k + 1) * E2 - (k : ℚ⟦X⟧) * Cc ^ (k + 1) * E1)
    (fun h => by
      have e1 := ΘV_rec h
      rcases h with _ | k
      · simp only [Θc, ΘVc, if_true, zero_add, one_ne_zero, if_false, pow_one, cc_one, map_zero,
          zero_mul, add_zero, Nat.cast_one, mul_one] at e1 ⊢
        linear_combination X ^ 2 * e1 - F0
      · have hv := hV (k + 1)
        simp only [Θc, ΘVc, Vc, show k + 1 ≠ 0 by omega, show k + 1 + 1 ≠ 0 by omega, if_false,
          ip_succ, cc_two, map_one, one_mul] at e1 hv ⊢
        push_cast
        linear_combination X ^ 2 * e1 + X ^ 2 * hv - Cc ^ (k + 1) * F2 - (k : ℚ⟦X⟧) * Cc ^ (k + 1) * F1)
  exact sub_eq_zero.1 (hu h)

lemma XG : X * G = Y * Di := by
  have hQ : ((1 + 2 * X + S) ^ 2 * S : ℚ⟦X⟧) * ((1 + 2 * X + S) ^ 2 * S)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C, S_const])
  have k : X * (2 * (1 - 3 * X - (1 - X) * S)) * ((X + 2) ^ 2 * (4 * X - 1))
      = Y * ((1 + 2 * X + S) ^ 2 * S) := by
    rw [S_eq]; simp only [Y]
    linear_combination (4*(2*Cc^2*X^5 - 4*Cc^2*X^4 - 6*Cc^2*X^3 + 2*Cc^2*X^2 + 11*Cc*X^4 + 22*Cc*X^3 + 3*Cc*X^2 - 3*Cc*X - 6*X^5 - 22*X^4 - 22*X^3 - 2*X^2 + 1)) * hq
  have k2 : X * (2 * (1 - 3 * X - (1 - X) * S)) = Y * Di * ((1 + 2 * X + S) ^ 2 * S) := by
    linear_combination Di * k - (X * (2 * (1 - 3 * X - (1 - X) * S))) * hDi
  rw [G, ← mul_assoc, k2, mul_assoc, hQ, mul_one]

lemma Θ_0 : Θ 0 = G := by
  have h := Θ_eq 0
  simp only [Θc, if_true, T0] at h
  have h2 : X * (X * Θ 0 - X * G) = 0 := by linear_combination h - X * XG
  have h3 := (mul_eq_zero.1 h2).resolve_left X_ne_zero
  have h4 := (mul_eq_zero.1 (show X * (Θ 0 - G) = 0 by linear_combination h3)).resolve_left X_ne_zero
  linear_combination h4

lemma a_eq (n : ℕ) : a n = T (2 * n) 0 := by
  classical
  let Tt : Finset (List Step × ℕ) :=
    ((ws (2 * n)).toFinset ×ˢ Finset.range (2 * n)).filter
      (fun q => (IsDyck 0 q.1 ∧ HillFree 0 q.1) ∧ q.2 < highValleys 0 q.1)
  have e : {q : List Step × ℕ // q.1.length = 2 * n ∧ IsDyck 0 q.1 ∧ HillFree 0 q.1 ∧
      q.2 < highValleys 0 q.1} ≃ {q // q ∈ Tt} :=
    Equiv.subtypeEquivRight (fun q => by
      simp only [Tt, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, mem_ws,
        Finset.mem_range]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨h1, by have := hv_le q.1 0; omega⟩, ⟨h2, h3⟩, h4⟩
      · rintro ⟨⟨h1, _⟩, ⟨h2, h3⟩, h4⟩
        exact ⟨h1, h2, h3, h4⟩)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_filter,
    Finset.sum_product, T, ← List.sum_toFinset _ (nodup_ws _)]
  simp only [W]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [List.mem_toFinset, mem_ws] at hp
  by_cases hW : IsDyck 0 p ∧ HillFree 0 p
  · have hf := hv_le p 0
    have hr : (Finset.range (2 * n)).filter (fun i => i < highValleys 0 p) =
        Finset.range (highValleys 0 p) := by
      ext i; simp; omega
    simp only [hW, and_self, true_and, if_true]
    rw [← Finset.card_filter, hr, Finset.card_range]
  · simp [hW]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff n G := by
  rw [← Θ_0, a_eq]
  simp [Θ]

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 2)
    ((-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4 + (1 - 3 * X - 2 * X ^ 2 + X ^ 3) * S)
      * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ)⁻¹)

lemma pa_eq (n : ℕ) : pa n = coeff n G := by
  have h8 : (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3 : ℚ⟦X⟧) * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have hQ : ((1 + 2 * X + S) ^ 2 * S : ℚ⟦X⟧) * ((1 + 2 * X + S) ^ 2 * S)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C, S_const])
  have e : (-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4 + (1 - 3 * X - 2 * X ^ 2 + X ^ 3) * S)
      * ((1 + 2 * X + S) ^ 2 * S)
      = X ^ 2 * (2 * (1 - 3 * X - (1 - X) * S)) * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3) := by
    have hs := S_sq
    rw [R] at hs
    linear_combination (S^2*X^3 - 2*S^2*X^2 - 3*S^2*X + S^2 - 13*S*X^3 - 18*S*X^2 + 3*S*X + S - 12*X^5 - 44*X^4 - 32*X^3 + 16*X^2) * hs
  have k : (-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4 + (1 - 3 * X - 2 * X ^ 2 + X ^ 3) * S)
      * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ)⁻¹ = X ^ 2 * G := by
    calc (-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4 + (1 - 3 * X - 2 * X ^ 2 + X ^ 3) * S)
          * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ)⁻¹
        = (-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4 + (1 - 3 * X - 2 * X ^ 2 + X ^ 3) * S)
          * ((1 + 2 * X + S) ^ 2 * S) * ((1 + 2 * X + S) ^ 2 * S)⁻¹
          * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ)⁻¹ := by
            rw [mul_assoc _ ((1 + 2 * X + S) ^ 2 * S), hQ, mul_one]
      _ = X ^ 2 * G * ((8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3 : ℚ⟦X⟧)
          * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ)⁻¹) := by rw [e, G]; ring
      _ = X ^ 2 * G := by rw [h8, mul_one]
  rw [pa, k, mul_comm, coeff_mul_X_pow]

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

/-- Mathar's recurrence for the coefficients of the g.f. (the former edition's theorem; the
proof is the one on main). -/
theorem pa_rec : ∀ n : ℕ, 3 ≤ n →
    (6 * (n : ℚ) ^ 3 - 10 * (n : ℚ) ^ 2 - 32 * (n : ℚ) + 24) * pa n
      + (-21 * (n : ℚ) ^ 3 + 50 * (n : ℚ) ^ 2 - 13 * (n : ℚ) - 4) * pa (n - 1)
      + (-12 * (n : ℚ) ^ 3 + 14 * (n : ℚ) ^ 2 - 2) * pa (n - 2) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold pa
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  -- The coefficient of this differential equation gives the recurrence.
  have q :
      C 24 * D (D (D A)) * X ^ 2 - C 84 * D (D (D A)) * X ^ 3 - C 48 * D (D (D A)) * X ^ 4
        - C 112 * D (D A) * X + C 200 * D (D A) * X ^ 2 - C 88 * D (D A) * X ^ 3 + C 160 * D A
        - C 336 * D A * X + C 8 * D A * X ^ 2 + C 320 * A - C 8 * A * X =
      0 := by
    refine mul_left_cancel₀ (a := (-(1-3*X-2*X^2+X^3)^2*(1-4*X)^3*(2+X)^3 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (1 - 3 * X - 2 * X ^ 2 + X ^ 3)
      (A * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3) - (-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    have h3 := congrArg D h2
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2 h3
    simp only [map_ofNat] at h h2 h3 ⊢
    linear_combination (-3*X^2*(1-3*X-2*X^2+X^3)*(1-4*X)^2*(2+X)^2) * h3 + (56 * X
      - 680 * X ^ 2 + 2180 * X ^ 3 + 391 * X ^ 4 - 6396 * X ^ 5 - 3683 * X ^ 6 + 768 * X ^ 7
      + 560 * X ^ 8) * h2 + (-80 + 1136 * X - 4478 * X ^ 2 - 256 * X ^ 3 + 16896 * X ^ 4
      + 10508 * X ^ 5 - 2220 * X ^ 6 - 1904 * X ^ 7) * h
  have c := congrArg (coeff (k + 4)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c

end OMA.P_oeis_a119012_c2

open OMA.P_oeis_a119012_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a119012_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff, ← pa_eq]
  exact pa_rec n hn
