import OMAStatements.S_oeis_a118974_c2
import Mathlib

namespace OMA.P_oeis_a118974_c2

open OMA.S_oeis_a118974_c2 PowerSeries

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

lemma hEi : Ei * (X + 2) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp [← map_ofNat PowerSeries.C])

/-- The candidate for x times the path counts. -/
noncomputable def Xph : ℚ⟦X⟧ := X * (1 + Cc) * Ei
noncomputable def Xv : ℚ⟦X⟧ := (-1 + (X + 1) * Cc) * Ei
noncomputable def Xv0 : ℚ⟦X⟧ := (-(X + 1) + Cc) * Ei

lemma c0 : Xph - (X + X * Xv0) = 0 :=
  canc (X + 2) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [Xph, Xv, Xv0]; linear_combination (X*(X + 2)) * hEi)

lemma cs : Xph * Cc - (X * Xv * Cc + Xph) = 0 :=
  canc (X + 2) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [Xph, Xv, Xv0]; linear_combination (-X*(Cc^2*X - Cc + 1)) * hEi + (-X) * hq)

lemma cV0 : Xv0 - X * Xv * Cc = 0 :=
  canc (X + 2) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [Xph, Xv, Xv0]; linear_combination (-(X + 1)*(Cc^2*X - Cc + 1)) * hEi + (-X - 1) * hq)

lemma cVs : Xv - (X * Xv * Cc + Xph) = 0 :=
  canc (X + 2) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [Xph, Xv, Xv0]; linear_combination (-(X + 1)*(Cc^2*X - Cc + 1)) * hEi + (-X - 1) * hq)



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


lemma run_U (p : List Step) : descentRun (Step.U :: p) = 0 := by simp [descentRun]
lemma run_D (p : List Step) : descentRun (Step.D :: p) = descentRun p + 1 := by simp [descentRun]
lemma fd_U (p : List Step) : firstDescent (Step.U :: p) = firstDescent p := by simp [firstDescent]
lemma fd_D (p : List Step) : firstDescent (Step.D :: p) = descentRun p + 1 := by simp [firstDescent]

lemma run_le : ∀ p : List Step, descentRun p ≤ p.length
  | [] => by simp [descentRun]
  | Step.U :: r => by simp [descentRun]
  | Step.D :: r => by
    have := run_le r
    simp only [descentRun, List.length_cons]; omega

lemma fd_le : ∀ p : List Step, firstDescent p ≤ p.length
  | [] => by simp [firstDescent]
  | Step.U :: r => by
    have := fd_le r
    simp only [firstDescent, List.length_cons]; omega
  | Step.D :: r => by
    have := run_le r
    simp only [firstDescent, List.length_cons]; omega

lemma sum_ite_add1 (l : List (List Step)) (P : List Step → Prop) [DecidablePred P]
    (F : List Step → ℕ) :
    (l.map fun p => if P p then F p + 1 else 0).sum
      = (l.map fun p => if P p then F p else 0).sum + l.countP (fun p => decide (P p)) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases hq : P q <;> simp [hq] <;> ring

open Classical in
/-- The first descents of the step lists of length `L` counted from height `h`. -/
noncomputable def TA (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W h p then firstDescent p else 0)).sum

open Classical in
/-- The same after a U step. -/
noncomputable def TAU (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W h (Step.U :: p) then firstDescent (Step.U :: p) else 0)).sum

open Classical in
/-- The D steps at the start of the step lists of length `L` counted from height `h`. -/
noncomputable def TR (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W h p then descentRun p else 0)).sum

lemma TAU_lt (L h : ℕ) (hl : L < h + 1) : TAU L h = 0 := by
  classical
  rw [TAU, List.sum_eq_zero]
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  rw [mem_ws] at hp
  rw [if_neg]
  intro hw
  have := len_ge p (h + 1) hw.1
  omega

lemma TA_zero (h : ℕ) : TA 0 h = 0 := by
  classical
  simp [TA, ws, firstDescent]

lemma TR_zero (h : ℕ) : TR 0 h = 0 := by
  classical
  simp [TR, ws, descentRun]

lemma TA_succ0 (L : ℕ) : TA (L + 1) 0 = TAU L 0 := by
  classical
  simp [TA, TAU, ws, List.map_append, List.sum_append, Function.comp_def, W_D0]

lemma TR_succ0 (L : ℕ) : TR (L + 1) 0 = 0 := by
  classical
  simp [TR, ws, List.map_append, List.sum_append, Function.comp_def, W_D0, run_U]

lemma TA_succ (L h : ℕ) : TA (L + 1) (h + 1) = TAU L (h + 1) + (TR L h + g L h) := by
  classical
  simp only [TA, TAU, TR, g, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    W_D, fd_D]
  rw [sum_ite_add1]

lemma TR_succ (L h : ℕ) : TR (L + 1) (h + 1) = TR L h + g L h := by
  classical
  simp only [TR, g, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    W_D, run_D, run_U]
  rw [sum_ite_add1]
  simp

open Classical in
lemma TAU_succN (L h : ℕ) :
    TAU (L + 1) h = TAU L (h + 1) + (if Ok (h + 1) then TR L h + g L h else 0) := by
  classical
  simp only [TAU, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    W_UU, W_UD, fd_U, fd_D]
  congr 1
  by_cases hk : Ok (h + 1)
  · simp only [hk, true_and, if_true]
    unfold TR g
    rw [sum_ite_add1]
  · simp [hk]

lemma TAU_succ (L h : ℕ) :
    (TAU (L + 1) h : ℚ) = TAU L (h + 1) + cc (h + 1) * (TR L h + g L h) := by
  classical
  rw [TAU_succN]
  by_cases hk : Ok (h + 1)
  · simp only [hk, if_true, cc]; push_cast; ring
  · simp [hk, cc]

noncomputable def ΘA (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (TA (2 * m + h) h : ℚ)
noncomputable def ΘAU (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (TAU (2 * m + h + 1) h : ℚ)
noncomputable def ΘR (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (TR (2 * m + h) h : ℚ)

lemma ΘA_zero : ΘA 0 = X * ΘAU 0 := by
  ext n
  rcases n with _ | m
  · simp [ΘA, TA_zero]
  · rw [coeff_succ_X_mul]
    simp only [ΘA, ΘAU, coeff_mk]
    rw [show 2 * (m + 1) + 0 = (2 * m + 0 + 1) + 1 by ring, TA_succ0]

lemma ΘR_zero : ΘR 0 = 0 := by
  ext n
  rcases n with _ | m
  · simp [ΘR, TR_zero]
  · simp only [ΘR, coeff_mk, map_zero]
    rw [show 2 * (m + 1) + 0 = (2 * m + 1) + 1 by ring, TR_succ0]
    simp

lemma ΘR_succ (h : ℕ) : ΘR (h + 1) = ΘR h + Φ h := by
  ext n
  simp only [ΘR, Φ, coeff_mk, map_add]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, TR_succ]
  push_cast; ring

lemma ΘAU_rec (h : ℕ) : ΘAU h = X * ΘAU (h + 1) + C (cc (h + 1)) * (ΘR h + Φ h) := by
  ext n
  simp only [Φ, ΘR, ΘAU, coeff_mk, map_add, coeff_C_mul]
  rw [show 2 * n + h + 1 = (2 * n + h) + 1 by ring, TAU_succ]
  rcases n with _ | k
  · simpa using TAU_lt h (h + 1) (by omega)
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * (k + 1) + h = 2 * k + (h + 1) + 1 by ring]

noncomputable def Ui : ℚ⟦X⟧ := (1 - X)⁻¹
lemma hUi : Ui * (1 - X) = 1 := PowerSeries.inv_mul_cancel _ (by simp)

/-- The candidate for x^2 times the totals. -/
noncomputable def ap : ℚ⟦X⟧ := X * (1 + Cc) * Ei
noncomputable def bp : ℚ⟦X⟧ := X * (X - 2 + 2 * X * Cc) * Ei * Ui
noncomputable def a : ℚ⟦X⟧ := X * (2 - X * Cc) * Ei
noncomputable def b : ℚ⟦X⟧ := bp
noncomputable def Wn : ℚ⟦X⟧ := (X ^ 2 - X - 1) + (X ^ 2 + 1) * Cc
noncomputable def tu0 : ℚ⟦X⟧ := X * Wn * Ei * Ui

lemma J3 : tu0 - X * (ap * Cc + bp) = 0 :=
  canc (-(X - 1)*(X + 2)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [Xph, a, b, ap, bp, tu0, Wn]; linear_combination (X*(X - 1)*(Cc^2*X + Cc*Ui*X^2 - Cc*Ui + Cc*X - Ui*X + Ui)) * hEi + (-X*(X - 1)*(Cc*X + Cc - 1)) * hUi + (X*(X - 1)) * hq)

lemma J4 : ap - X * ap * Cc - Xph * (1 - X * Cc) ^ 2 - X * Xph = 0 :=
  canc (X + 2) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [Xph, a, b, ap, bp, tu0, Wn]; linear_combination (-X^2*(Cc + 1)*(Cc^2*X - Cc + 1)) * hEi + (-X^2*(Cc + 1)) * hq)

lemma J5 : bp - X * bp + Xph * (1 - X * Cc) ^ 2 = 0 :=
  canc (-(X - 1)*(X + 2)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [Xph, a, b, ap, bp, tu0, Wn]; linear_combination (-X*(X - 1)*(Cc^3*X^2 + Cc^2*X^2 - 2*Cc^2*X - 2*Cc*Ui*X^2 + 2*Cc*Ui*X - 2*Cc*X + Cc - Ui*X^2 + 3*Ui*X - 2*Ui + 1)) * hEi + (-X*(X - 1)*(2*Cc*X + X - 2)) * hUi + (-X*(X - 1)*(Cc*X + X - 1)) * hq)

lemma JR : Xph * (1 - X * Cc) ^ 2 * (Cc - 1) - X * Xph = 0 :=
  canc (X + 2) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [Xph, a, b, ap, bp, tu0, Wn]; linear_combination (X*(Cc + 1)*(Cc*X - X - 1)*(Cc^2*X - Cc + 1)) * hEi + (X*(Cc + 1)*(Cc*X - X - 1)) * hq)


lemma R_eq : ∀ h, X ^ 2 * ΘR h = Xph * (1 - X * Cc) ^ 2 * (Cc ^ h - 1)
  | 0 => by simp [ΘR_zero]
  | h + 1 => by
    have ih := R_eq h
    have hp := (Φ_eq h).1
    simp only [Ψc] at hp
    rw [ΘR_succ]
    linear_combination ih + X * hp - Cc ^ h * JR

noncomputable def AUc (h : ℕ) : ℚ⟦X⟧ := if h = 0 then tu0 else ap * Cc ^ h + bp

lemma xadic (D : ℕ → ℚ⟦X⟧) (hD : ∀ h, D h = X * D (h + 1)) : ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => exact fun h => by simp
    | succ n ih =>
      intro h
      rw [hD h, pow_succ, mul_comm (X ^ n) X]
      exact mul_dvd_mul_left _ (ih (h + 1))
  intro h
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) h)) n (by omega)
  simpa using this

lemma AU_eq (h : ℕ) : X ^ 2 * ΘAU h = AUc h := by
  have hu := xadic (fun h => X ^ 2 * ΘAU h - AUc h) (fun h => by
    have e1 := ΘAU_rec h
    rcases h with _ | k
    · simp only [zero_add, cc_one, map_zero, zero_mul, add_zero] at e1
      simp only [AUc, zero_add, if_true, one_ne_zero, if_false, pow_one]
      linear_combination X ^ 2 * e1 - J3
    · have hr := R_eq (k + 1)
      have hp := (Φ_eq (k + 1)).1
      simp only [Ψc] at hp
      simp only [cc_two, map_one, one_mul] at e1
      simp only [AUc, show k + 1 ≠ 0 by omega, show k + 1 + 1 ≠ 0 by omega, if_false]
      linear_combination X ^ 2 * e1 + hr + X * hp - Cc ^ (k + 1) * J4 - J5)
  exact sub_eq_zero.1 (hu h)

lemma A_0 : ΘA 0 = Wn * Ei * Ui := by
  have h := AU_eq 0
  simp only [AUc, if_true, tu0] at h
  have h2 : X * (X * (ΘA 0 - Wn * Ei * Ui)) = 0 := by
    rw [ΘA_zero]; linear_combination X * h
  have h3 := (mul_eq_zero.1 h2).resolve_left X_ne_zero
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left X_ne_zero)

lemma X_Fs : X * Fs = (1 - S) * (3 - S)⁻¹ := by
  have hc : constantCoeff ((1 - S) * (3 - S)⁻¹) = 0 := by simp [S_const]
  ext n
  rcases n with _ | n
  · simpa using hc.symm
  · rw [coeff_succ_X_mul]
    simp [Fs]

lemma G_eq : G = Wn * Ei * Ui := by
  have hT : (3 - S : ℚ⟦X⟧)⁻¹ * (3 - S) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [S_const, ← map_ofNat PowerSeries.C]; norm_num)
  have hc : Cat = Cc := rfl
  have k : X * (G - Wn * Ei * Ui) = 0 := by
    have hF := X_Fs
    have e : X * G = X ^ 2 * Cat * (X * Fs) * (1 + Cat - X * Cat) * (1 - X)⁻¹ := by rw [G]; ring
    rw [mul_sub, e, hF, hc]
    rw [S_eq] at hT ⊢
    have hU := hUi
    simp only [Ui] at hU ⊢
    have E0 : X * (Wn * Ei * (1 - X)⁻¹)
        - X ^ 2 * Cc * (2 * X * Cc) * (3 - (1 - 2 * X * Cc))⁻¹ * (1 + Cc - X * Cc) * (1 - X)⁻¹ = 0 :=
      canc (-2 * (X - 1) * (X + 2) * (Cc * X + 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by
        simp only [Wn]
        linear_combination (-2*(1 - X)⁻¹*X*(X - 1)*(Cc*X + 1)*(Cc*X^2 + Cc + X^2 - X - 1)) * hEi + (2*X*(Cc*X + 1)*(2*Cc^3*(3 - (1 - 2 * X * Cc))⁻¹*X^4 + 2*Cc^3*(3 - (1 - 2 * X * Cc))⁻¹*X^3 - 4*Cc^3*(3 - (1 - 2 * X * Cc))⁻¹*X^2 - 2*Cc^2*(3 - (1 - 2 * X * Cc))⁻¹*X^3 - 4*Cc^2*(3 - (1 - 2 * X * Cc))⁻¹*X^2 + Cc*X^2 + Cc + X^2 - X - 1)) * hU + (2*Cc^2*X^3*(X + 2)*(Cc*X - Cc - 1)) * hT + (2*X*(Cc*X^3 + Cc*X^2 - 2*Cc*X + X^2 - X - 1)) * hq)
    linear_combination -E0
  exact sub_eq_zero.1 ((mul_eq_zero.1 k).resolve_left X_ne_zero)

lemma a_eq (n : ℕ) : OMA.S_oeis_a118974_c2.a n = TA (2 * n) 0 := by
  classical
  let Tt : Finset (List Step × ℕ) :=
    ((ws (2 * n)).toFinset ×ˢ Finset.range (2 * n)).filter
      (fun q => (IsDyck 0 q.1 ∧ HillFree 0 q.1) ∧ q.2 < firstDescent q.1)
  have e : {q : List Step × ℕ // q.1.length = 2 * n ∧ IsDyck 0 q.1 ∧ HillFree 0 q.1 ∧
      q.2 < firstDescent q.1} ≃ {q // q ∈ Tt} :=
    Equiv.subtypeEquivRight (fun q => by
      simp only [Tt, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, mem_ws,
        Finset.mem_range]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨h1, by have := fd_le q.1; omega⟩, ⟨h2, h3⟩, h4⟩
      · rintro ⟨⟨h1, _⟩, ⟨h2, h3⟩, h4⟩
        exact ⟨h1, h2, h3, h4⟩)
  rw [OMA.S_oeis_a118974_c2.a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_filter, Finset.sum_product, TA, ← List.sum_toFinset _ (nodup_ws _)]
  simp only [W]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [List.mem_toFinset, mem_ws] at hp
  by_cases hW : IsDyck 0 p ∧ HillFree 0 p
  · have hf := fd_le p
    have hr : (Finset.range (2 * n)).filter (fun i => i < firstDescent p) =
        Finset.range (firstDescent p) := by
      ext i; simp; omega
    simp only [hW, and_self, true_and, if_true]
    rw [← Finset.card_filter, hr, Finset.card_range]
  · simp [hW]

lemma a_eq_coeff (n : ℕ) : (OMA.S_oeis_a118974_c2.a n : ℚ) = coeff n G := by
  rw [G_eq, ← A_0, a_eq]
  simp [ΘA]

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 2)
    ((2 * X - 3 * X ^ 2 - 4 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + (-2 * X - X ^ 2 - 2 * X ^ 3 - X ^ 4) * S)
      * (8 - 6 * X ^ 2 - 2 * X ^ 3 : PowerSeries ℚ)⁻¹)

lemma pa_eq (n : ℕ) : pa n = coeff n G := by
  have hDn : (8 - 6 * X ^ 2 - 2 * X ^ 3 : ℚ⟦X⟧) * (8 - 6 * X ^ 2 - 2 * X ^ 3 : PowerSeries ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have key : (2 * X - 3 * X ^ 2 - 4 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + (-2 * X - X ^ 2 - 2 * X ^ 3 - X ^ 4) * S)
      * (X + 2) * (1 - X) = X ^ 2 * Wn * (8 - 6 * X ^ 2 - 2 * X ^ 3) := by
    rw [S_eq]; simp only [Wn]; ring
  have k : (2 * X - 3 * X ^ 2 - 4 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + (-2 * X - X ^ 2 - 2 * X ^ 3 - X ^ 4) * S)
      * (8 - 6 * X ^ 2 - 2 * X ^ 3 : PowerSeries ℚ)⁻¹ = X ^ 2 * (Wn * Ei * Ui) :=
    sub_eq_zero.1 (canc ((X + 2) * (1 - X) * (8 - 6 * X ^ 2 - 2 * X ^ 3)) _
      (by simp [← map_ofNat PowerSeries.C]) (by
        linear_combination ((X + 2) * (1 - X) * (2 * X - 3 * X ^ 2 - 4 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + (-2 * X - X ^ 2 - 2 * X ^ 3 - X ^ 4) * S)) * hDn
          - X ^ 2 * Wn * (8 - 6 * X ^ 2 - 2 * X ^ 3) * (Ui * (1 - X)) * hEi
          - X ^ 2 * Wn * (8 - 6 * X ^ 2 - 2 * X ^ 3) * hUi + key))
  rw [pa, k, G_eq, mul_comm, coeff_mul_X_pow]

theorem pa_rec : ∀ n : ℕ, 4 ≤ n →
    (34 * (n : ℚ) ^ 3 - 96 * (n : ℚ) ^ 2 - 10 * (n : ℚ) + 120) * pa n
      + (-153 * (n : ℚ) ^ 3 + 636 * (n : ℚ) ^ 2 - 711 * (n : ℚ) + 180) * pa (n - 1)
      + (51 * (n : ℚ) ^ 3 - 246 * (n : ℚ) ^ 2 + 363 * (n : ℚ) - 180) * pa (n - 2)
      + (68 * (n : ℚ) ^ 3 - 294 * (n : ℚ) ^ 2 + 358 * (n : ℚ) - 120) * pa (n - 3) = 0 := λ
  | k+4, _ => by
    let D := d⁄dX ℚ
    have o V T (q : T = V * S) :
        2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
      simp [q, D]; ring
    have s : S ^ 2 = R := by
      rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
        ← map_pow, sq, ← binomialSeries_add,
        show (1/2+1/2:ℚ)=(1:ℕ) by norm_num, binomialSeries_nat]
      simp [substAlgHom_X]
    unfold pa
    generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
    have q : D (D (D A)) * (C 136 * X ^ 3 - C 612 * X ^ 4 + C 204 * X ^ 5 + C 272 * X ^ 6) - D (D A) * (C 792 * X ^ 2 - C 2544 * X ^ 3 + C 372 * X ^ 4 - C 456 * X ^ 5) + D A * (C 2064 * X - C 6000 * X ^ 2 + C 672 * X ^ 3 - C 192 * X ^ 4) - A * (C 2064 - C 6720 * X + C 720 * X ^ 2 - C 48 * X ^ 3) =
        -C 96 * X ^ 4 - C 576 * X ^ 5 := mul_left_cancel₀ (a := (X + 2) ^ 4 * (X ^ 2 + 1) ^ 2) (λ z ↦ by simpa [map_ofNat] using congr(constantCoeff $z)) (by
      have h := o (-2 * X - X ^ 2 - 2 * X ^ 3 - X ^ 4) (A * (8 - 6 * X ^ 2 - 2 * X ^ 3) - (2 * X - 3 * X ^ 2 - 4 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5)) (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
      have u := congr(D $h)
      have v := congr(D $u)
      simp [D, s, R, ← map_ofNat C] at h u v
      simp only [map_ofNat] at *
      linear_combination (-17 * X ^ 2 * (X + 2) ^ 2 * (X ^ 2 + 1)) * v + (2 * X * (X + 2) * (109 * X ^ 3 + 150 * X ^ 2 + 92 * X + 116)) * u + (-1032-X*(1544+X*(2272+X*(2244+810*X)))) * h)
    have c := congr(coeff (k+6) $q)
    simp [coeff_mul_X_pow', D, coeff_derivative, mul_add, mul_sub, ← mul_assoc] at c ⊢
    linear_combination c / 4

end OMA.P_oeis_a118974_c2

open OMA.P_oeis_a118974_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a118974_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff, ← pa_eq]
  exact pa_rec n hn
