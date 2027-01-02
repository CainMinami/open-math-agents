import OMAStatements.S_oeis_a114590_c2
import Mathlib

namespace OMA.P_oeis_a114590_c2

open OMA.S_oeis_a114590_c2 PowerSeries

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

/-- Whether a level is even, as a number. -/
def ev (k : ℕ) : ℕ := if k % 2 = 0 then 1 else 0

lemma ep_D (h : ℕ) (p : List Step) : evenPeaks (h + 1) (Step.D :: p) = evenPeaks h p := by
  simp [evenPeaks]

lemma ep_UU (h : ℕ) (r : List Step) :
    evenPeaks h (Step.U :: Step.U :: r) = evenPeaks (h + 1) (Step.U :: r) := by
  simp [evenPeaks]

lemma ep_UD (h : ℕ) (r : List Step) :
    evenPeaks h (Step.U :: Step.D :: r) = ev (h + 1) + evenPeaks h r := by
  simp [evenPeaks, ev]

lemma ep_le : ∀ (p : List Step) (h : ℕ), evenPeaks h p ≤ p.length
  | [], h => by simp [evenPeaks]
  | [Step.U], h => by simp [evenPeaks]
  | Step.U :: Step.D :: r, h => by
    have := ep_le r h
    simp only [evenPeaks, List.length_cons]
    split_ifs <;> omega
  | Step.U :: Step.U :: r, h => by
    have := ep_le (Step.U :: r) (h + 1)
    simp only [List.length_cons] at this ⊢
    rw [ep_UU]; omega
  | Step.D :: r, h => by
    have := ep_le r (h - 1)
    simp only [evenPeaks, List.length_cons]; omega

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

open Classical in
/-- The peaks at even levels of the step lists of length `L` counted from height `h`. -/
noncomputable def T (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W h p then evenPeaks h p else 0)).sum

open Classical in
/-- The same after a U step. -/
noncomputable def TU (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W h (Step.U :: p) then evenPeaks h (Step.U :: p) else 0)).sum

/-- The weight of a peak at level `k`. -/
noncomputable def cc (k : ℕ) : ℚ := by
  classical
  exact if Ok k then 1 else 0

/-- The weight of a peak at level `k`, marked if the level is even. -/
noncomputable def ce (k : ℕ) : ℚ := cc k * (ev k : ℚ)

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
  simp [T, ws, evenPeaks]

lemma T_succ0 (L : ℕ) : T (L + 1) 0 = TU L 0 := by
  classical
  simp [T, TU, ws, List.map_append, List.sum_append, Function.comp_def, W_D0]

lemma T_succ (L h : ℕ) : T (L + 1) (h + 1) = TU L (h + 1) + T L h := by
  classical
  simp only [T, TU, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_D,
    ep_D]

lemma countP_sum (l : List (List Step)) (P : List Step → Prop) [DecidablePred P] :
    l.countP (fun x => decide (P x)) = (l.map fun x => if P x then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.countP_cons, ih, List.map_cons, List.sum_cons]
    by_cases hx : P x <;> simp [hx, add_comm]

open Classical in
lemma TU_succN (L h : ℕ) :
    TU (L + 1) h = TU L (h + 1) + (if Ok (h + 1) then T L h + ev (h + 1) * g L h else 0) := by
  classical
  simp only [TU, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    W_UU, W_UD, ep_UU, ep_UD]
  congr 1
  by_cases hk : Ok (h + 1)
  · simp only [hk, true_and, if_true]
    unfold g T
    rw [countP_sum, ← List.sum_map_mul_left, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro p _
    by_cases hw : W h p <;> simp [hw, add_comm]
  · simp [hk]

lemma TU_succ (L h : ℕ) :
    (TU (L + 1) h : ℚ) = TU L (h + 1) + cc (h + 1) * T L h + ce (h + 1) * g L h := by
  classical
  rw [TU_succN]
  by_cases hk : Ok (h + 1)
  · simp only [hk, if_true, cc, ce]; push_cast; ring
  · simp [hk, cc, ce]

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
noncomputable def Θ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (T (2 * m + h) h : ℚ)
noncomputable def ΘV (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (TU (2 * m + h + 1) h : ℚ)

lemma Θ_zero : Θ 0 = X * ΘV 0 := by
  ext n
  rcases n with _ | m
  · simp [Θ, T_zero]
  · rw [coeff_succ_X_mul]
    simp only [Θ, ΘV, coeff_mk]
    rw [show 2 * (m + 1) + 0 = (2 * m + 0 + 1) + 1 by ring, T_succ0]

lemma Θ_succ (h : ℕ) : Θ (h + 1) = X * ΘV (h + 1) + Θ h := by
  ext n
  simp only [Θ, ΘV, coeff_mk, map_add]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, T_succ]
  rcases n with _ | k
  · simpa using TU_lt h (h + 1) (by omega)
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * (k + 1) + h = 2 * k + (h + 1) + 1 by ring]
    push_cast; ring

lemma ΘV_rec (h : ℕ) :
    ΘV h = X * ΘV (h + 1) + C (cc (h + 1)) * Θ h + C (ce (h + 1)) * Φ h := by
  ext n
  simp only [Φ, Θ, ΘV, coeff_mk, map_add, coeff_C_mul]
  rw [show 2 * n + h + 1 = (2 * n + h) + 1 by ring, TU_succ]
  rcases n with _ | k
  · simpa using TU_lt h (h + 1) (by omega)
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

noncomputable def F : ℚ⟦X⟧ := (1 - X * (Cc - 1))⁻¹
noncomputable def K : ℚ⟦X⟧ := (1 - X ^ 2 * Cc ^ 4)⁻¹

lemma hF : F * (1 - X * (Cc - 1)) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
lemma hK : K * (1 - X ^ 2 * Cc ^ 4) = 1 := PowerSeries.inv_mul_cancel _ (by simp)

/-- The marked series above a point at an odd, an even (positive) and the zero height. -/
noncomputable def βo : ℚ⟦X⟧ := X * Cc * K
noncomputable def βe : ℚ⟦X⟧ := X * Cc ^ 2 * βo
noncomputable def β0 : ℚ⟦X⟧ := X * F * βo * Cc

/-- The series of the paths above a point at height `k`, back to it. -/
noncomputable def B (k : ℕ) : ℚ⟦X⟧ := if k = 0 then F else Cc

/-- Their peaks at even levels, divided by the series itself. -/
noncomputable def β (k : ℕ) : ℚ⟦X⟧ := if k = 0 then β0 else if k % 2 = 1 then βo else βe

lemma cc_one : cc 1 = 0 := by simp [cc, Ok]
lemma cc_two (k : ℕ) : cc (k + 2) = 1 := by simp [cc, Ok]
lemma ce_one : ce 1 = 0 := by simp [ce, cc_one]

lemma B_rel (k : ℕ) : B k = 1 + X * (B (k + 1) - 1 + C (cc (k + 1))) * B k := by
  rcases k with _ | k
  · simp only [zero_add, B, cc_one, map_zero, add_zero, if_true, if_neg (show 1 ≠ 0 by omega)]
    linear_combination hF
  · simp only [B, cc_two, map_one, if_neg (show k + 1 ≠ 0 by omega),
      if_neg (show k + 1 + 1 ≠ 0 by omega)]
    linear_combination -hq

lemma D_rel (k : ℕ) : β k = X * B k * (β (k + 1) * B (k + 1) + C (ce (k + 1))) := by
  rcases k with _ | k
  · simp only [zero_add, β, B, ce_one, map_zero, add_zero, if_true, if_neg (show 1 ≠ 0 by omega),
      show 1 % 2 = 1 by rfl, β0]
    ring
  · rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · subst hj
      have h1 : (j + j + 1) % 2 = 1 := by omega
      have h2 : (j + j + 1 + 1) % 2 = 0 := by omega
      have h3 : ce (j + j + 1 + 1) = 1 := by simp [ce, cc, Ok, ev, h2]
      simp only [β, B, h1, h2, h3, map_one, if_neg (show j + j + 1 ≠ 0 by omega),
        if_neg (show j + j + 1 + 1 ≠ 0 by omega), if_true, if_neg (show (0 : ℕ) ≠ 1 by omega)]
      unfold βe βo
      linear_combination (X * Cc) * hK
    · subst hj
      have h1 : (2 * j + 1 + 1) % 2 = 0 := by omega
      have h2 : (2 * j + 1 + 1 + 1) % 2 = 1 := by omega
      have h3 : ce (2 * j + 1 + 1 + 1) = 0 := by simp [ce, cc, Ok, ev, h2]
      simp only [β, B, h1, h2, h3, map_zero, add_zero, if_neg (show 2 * j + 1 + 1 ≠ 0 by omega),
        if_neg (show 2 * j + 1 + 1 + 1 ≠ 0 by omega), if_true, if_neg (show (0 : ℕ) ≠ 1 by omega)]
      unfold βe
      ring

/-- The candidate solution. -/
noncomputable def Ψ (h : ℕ) : ℚ⟦X⟧ := ∏ j ∈ Finset.range (h + 1), B j
noncomputable def ΨV (h : ℕ) : ℚ⟦X⟧ := (B (h + 1) - 1 + C (cc (h + 1))) * Ψ h

lemma Ψ_succ (h : ℕ) : Ψ (h + 1) = B (h + 1) * Ψ h := by
  rw [Ψ, Finset.prod_range_succ, mul_comm, Ψ]

lemma Φ_eq_Ψ (h : ℕ) : Φ h = Ψ h := by
  have := uniq (fun h => Φ h - Ψ h) (fun h => V h - ΨV h) (fun h => cc (h + 1))
    (by
      have e1 := Φ_zero
      have e2 : Ψ 0 = X * ΨV 0 + 1 := by
        have r := B_rel 0
        simp only [ΨV, Ψ, zero_add, Finset.prod_range_one]
        linear_combination r
      linear_combination e1 - e2)
    (fun h => by
      have e1 := Φ_succ h
      have e2 : Ψ (h + 1) = X * ΨV (h + 1) + Ψ h := by
        have r := B_rel (h + 1)
        simp only [ΨV, Ψ_succ]
        linear_combination Ψ h * r
      linear_combination e1 - e2)
    (fun h => by
      have e1 := V_rec h
      have e2 : ΨV h = X * ΨV (h + 1) + C (cc (h + 1)) * Ψ h := by
        have r := B_rel (h + 1)
        simp only [ΨV, Ψ_succ]
        linear_combination Ψ h * r
      linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

noncomputable def σ (h : ℕ) : ℚ⟦X⟧ := ∑ j ∈ Finset.range (h + 1), β j
noncomputable def Θc (h : ℕ) : ℚ⟦X⟧ := Ψ h * σ h
noncomputable def ΘVc (h : ℕ) : ℚ⟦X⟧ :=
  (β (h + 1) * B (h + 1) + C (ce (h + 1))) * Ψ h + (B (h + 1) - 1 + C (cc (h + 1))) * Θc h

lemma σ_succ (h : ℕ) : σ (h + 1) = σ h + β (h + 1) := by
  rw [σ, Finset.sum_range_succ, σ]

lemma Θ_eq (h : ℕ) : Θ h = Θc h := by
  have := uniq (fun h => Θ h - Θc h) (fun h => ΘV h - ΘVc h) (fun h => cc (h + 1))
    (by
      have e1 := Θ_zero
      have e2 : Θc 0 = X * ΘVc 0 := by
        have r := B_rel 0
        have d := D_rel 0
        simp only [ΘVc, Θc, Ψ, σ, zero_add, Finset.prod_range_one, Finset.sum_range_one]
        linear_combination d + β 0 * r
      linear_combination e1 - e2)
    (fun h => by
      have e1 := Θ_succ h
      have e2 : Θc (h + 1) = X * ΘVc (h + 1) + Θc h := by
        have r := B_rel (h + 1)
        have d := D_rel (h + 1)
        simp only [ΘVc, Θc, Ψ_succ, σ_succ]
        linear_combination Ψ h * d + Ψ h * (σ h + β (h + 1)) * r
      linear_combination e1 - e2)
    (fun h => by
      have e1 := ΘV_rec h
      have e2 : ΘVc h = X * ΘVc (h + 1) + C (cc (h + 1)) * Θc h + C (ce (h + 1)) * Ψ h := by
        have r := B_rel (h + 1)
        have d := D_rel (h + 1)
        simp only [ΘVc, Θc, Ψ_succ, σ_succ]
        linear_combination Ψ h * d + Ψ h * (σ h + β (h + 1)) * r
      rw [Φ_eq_Ψ] at e1
      linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

lemma G_eq : G = F * β0 := by
  have hQ : (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3 : ℚ⟦X⟧) *
      (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have hne : (-(Cc ^ 2 * X - 1) * (Cc ^ 2 * X + 1) * (Cc * X - X - 1) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    intro e
    have := congrArg constantCoeff e
    simp at this
  have hb0 : β0 = X * F * βo * Cc := rfl
  have hbo : βo = X * Cc * K := rfl
  have key : (-(Cc ^ 2 * X - 1) * (Cc ^ 2 * X + 1) * (Cc * X - X - 1) ^ 2) *
      (F * β0 * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3) -
        (-1 + 2 * X + 8 * X ^ 2 + (1 + 2 * X ^ 2) * S)) = 0 := by
    rw [S_eq]
    linear_combination (2*F*(X + 2)^2*(4*X - 1)*(Cc^2*X - 1)*(Cc^2*X + 1)*(Cc*X - X - 1)^2) * hb0 + (2*F^2*Cc*X*(X + 2)^2*(4*X - 1)*(Cc^2*X - 1)*(Cc^2*X + 1)*(Cc*X - X - 1)^2) * hbo + (-2*F^2*Cc^2*X^2*(X + 2)^2*(4*X - 1)*(Cc*X - X - 1)^2) * hK + (2*Cc^2*X^2*(X + 2)^2*(4*X - 1)*(F*Cc*X - F*X - F - 1)) * hF + (-2*X*(2*Cc^5*X^5 + Cc^5*X^3 - 4*Cc^4*X^5 - 7*Cc^4*X^4 - 3*Cc^4*X^3 - Cc^4*X^2 + 2*Cc^3*X^5 + 8*Cc^3*X^4 + 8*Cc^3*X^3 + Cc^2*X^4 + 4*Cc^2*X^3 + 4*Cc^2*X^2 - 2*Cc*X^4 - 9*Cc*X^3 - 4*Cc*X^2 + 3*Cc*X + 5*X^3 + 11*X^2 + 7*X + 1)) * hq
  have k2 := (mul_eq_zero.1 key).resolve_left hne
  have k3 : F * β0 * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3) =
      -1 + 2 * X + 8 * X ^ 2 + (1 + 2 * X ^ 2) * S := by
    linear_combination k2
  rw [G, ← k3, mul_assoc, hQ, mul_one]

lemma a_eq_T (n : ℕ) : a n = T (2 * (n + 2)) 0 := by
  classical
  let Tt : Finset (List Step × ℕ) :=
    ((ws (2 * (n + 2))).toFinset ×ˢ Finset.range (2 * (n + 2))).filter
      (fun q => W 0 q.1 ∧ q.2 < evenPeaks 0 q.1)
  have e : {q : List Step × ℕ // q.1.length = 2 * (n + 2) ∧ IsDyck 0 q.1 ∧ HillFree 0 q.1 ∧
      q.2 < evenPeaks 0 q.1} ≃ {q // q ∈ Tt} :=
    Equiv.subtypeEquivRight (fun q => by
      simp only [Tt, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, mem_ws,
        Finset.mem_range]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨h1, by have := ep_le q.1 0; omega⟩, (⟨h2, h3⟩ : IsDyck 0 q.1 ∧ HillFree 0 q.1), h4⟩
      · rintro ⟨⟨h1, _⟩, hw, h4⟩
        have hw' : IsDyck 0 q.1 ∧ HillFree 0 q.1 := hw
        exact ⟨h1, hw'.1, hw'.2, h4⟩)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_filter,
    Finset.sum_product, T, ← List.sum_toFinset _ (nodup_ws _)]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [List.mem_toFinset, mem_ws] at hp
  by_cases hW : W 0 p
  · have hf := ep_le p 0
    have hr : (Finset.range (2 * (n + 2))).filter (fun i => i < evenPeaks 0 p) =
        Finset.range (evenPeaks 0 p) := by
      ext i; simp; omega
    simp only [hW, true_and, if_true]
    rw [← Finset.card_filter, hr, Finset.card_range]
  · simp [hW]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 2) G := by
  have h := congrArg (coeff (n + 2)) (Θ_eq 0)
  have h0 : Θc 0 = F * β0 := by simp [Θc, Ψ, σ, B, β]
  simp only [Θ, coeff_mk, add_zero] at h
  rw [a_eq_T, h, h0, G_eq]

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 2) G

/-- Mathar's recurrence for the coefficients of the g.f. (the former edition's theorem; the
proof is the one on main, by the former edition's prover). -/
theorem pa_rec : ∀ n : ℕ, 4 ≤ n →
    (2 * (n : ℚ) + 4) * pa n + (-7 * (n : ℚ) - 9) * pa (n - 1) + (-18) * pa (n - 2)
      + (-14 * (n : ℚ) + 38) * pa (n - 3) + (-8 * (n : ℚ) + 12) * pa (n - 4) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS : S^2 = 1 - 4*X := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow, sq (PowerSeries.binomialSeries ℚ _), ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [pa, G]
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : (8*X - 28*X^2 - 56*X^4 - 32*X^5)*d⁄dX ℚ G + (-8*X - 72*X^2 + 96*X^3 - 16*X^4)*G = 16*X^2 - 16*X^3 := mul_left_cancel₀ (fun h => by simpa [← map_ofNat C] using congrArg (coeff 0) h : (2 - 7*X - 4*X^2 : ℚ⟦X⟧) ≠ 0) (by
    linear_combination X*((2 - 8*X + 4*X^2 - 16*X^3)*h2 - (-4 + 8*X - 40*X^2)*hG + (1 + 2*X^2)^2*(S*h1 - 2*d⁄dX ℚ S*hS)))
  have h := congrArg (coeff (m+6)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4

end OMA.P_oeis_a114590_c2

open OMA.P_oeis_a114590_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a114590_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact pa_rec n hn
