import OMAStatements.S_oeis_a128746_c2
import Mathlib

namespace OMA.P_oeis_a128746_c2

open OMA.S_oeis_a128746_c2 PowerSeries

/-- Paths from height `h` after a step `s`. -/
def W (s : Step) (h : ℕ) (p : List Step) : Prop := IsSkewPath h p ∧ NoOverlap (s :: p)

lemma W_nil (s : Step) (h : ℕ) : W s h [] ↔ h = 0 := by simp [W, IsSkewPath, NoOverlap]

lemma W_U (s : Step) (h : ℕ) (p : List Step) :
    W s h (Step.U :: p) ↔ s ≠ Step.L ∧ W Step.U (h + 1) p := by
  cases s <;> simp [W, IsSkewPath, NoOverlap]

lemma W_D (s : Step) (h : ℕ) (p : List Step) : W s (h + 1) (Step.D :: p) ↔ W Step.D h p := by
  cases s <;> simp [W, IsSkewPath, NoOverlap]

lemma W_L (s : Step) (h : ℕ) (p : List Step) :
    W s (h + 1) (Step.L :: p) ↔ s ≠ Step.U ∧ W Step.L h p := by
  cases s <;> simp [W, IsSkewPath, NoOverlap]

lemma W_D0 (s : Step) (p : List Step) : ¬ W s 0 (Step.D :: p) := by simp [W, IsSkewPath]

lemma W_L0 (s : Step) (p : List Step) : ¬ W s 0 (Step.L :: p) := by simp [W, IsSkewPath]
lemma len_ge : ∀ (p : List Step) (h : ℕ), IsSkewPath h p → h ≤ p.length
  | [], h, hp => by simp only [IsSkewPath] at hp; simp [hp]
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
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons Step.D)
      ++ (ws n).map (List.cons Step.L)

lemma mem_ws : ∀ (n : ℕ) (p : List Step), p ∈ ws n ↔ p.length = n
  | 0, p => by cases p <;> simp [ws]
  | (n + 1), [] => by simp [ws]
  | (n + 1), (s :: q) => by
    have ih := mem_ws n q
    cases s <;> simp [ws, ih]

theorem nodup_ws : ∀ n, (ws n).Nodup
  | 0 => by simp [ws]
  | (n + 1) => by
    have h0 := nodup_ws n
    simp only [ws]
    refine List.Nodup.append (List.Nodup.append (h0.map List.cons_injective)
      (h0.map List.cons_injective) ?_) (h0.map List.cons_injective) ?_
    · simp [List.disjoint_left]
    · intro a ha hb
      simp only [List.mem_append, List.mem_map] at ha hb
      obtain ⟨c, _, rfl⟩ := hb
      rcases ha with ⟨b, _, hb⟩ | ⟨b, _, hb⟩ <;> cases hb

lemma sum_ite_add (l : List (List Step)) (P : List Step → Prop) [DecidablePred P] (c : ℕ)
    (F : List Step → ℕ) :
    (l.map fun p => if P p then c + F p else 0).sum
      = c * (l.map fun p => if P p then 1 else 0).sum + (l.map fun p => if P p then F p else 0).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases hq : P q <;> simp [hq] <;> ring

lemma sum_ite_add2 (l : List (List Step)) (P : List Step → Prop) [DecidablePred P]
    (F G : List Step → ℕ) :
    (l.map fun p => if P p then F p + G p else 0).sum
      = (l.map fun p => if P p then F p else 0).sum + (l.map fun p => if P p then G p else 0).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases hq : P q <;> simp [hq] <;> ring

lemma lph_free : ∀ p : List Step, Step.U ∉ p → lastPeakHeight p = p.length
  | [] => fun _ => by simp [lastPeakHeight]
  | s :: q => fun h => by
    have h1 : Step.U ∉ q := fun e => h (List.mem_cons_of_mem _ e)
    have h2 : s ≠ Step.U := fun e => h (by simp [e])
    simp [lastPeakHeight, h1, h2]

lemma lph_U (p : List Step) : lastPeakHeight (Step.U :: p) = lastPeakHeight p := by
  by_cases h : Step.U ∈ p
  · simp [lastPeakHeight, h]
  · simp [lastPeakHeight, h, lph_free p h]

lemma lph_D (p : List Step) :
    lastPeakHeight (Step.D :: p) = lastPeakHeight p + (if Step.U ∈ p then 0 else 1) := by
  by_cases h : Step.U ∈ p
  · simp [lastPeakHeight, h]
  · simp [lastPeakHeight, h, lph_free p h]

lemma lph_L (p : List Step) :
    lastPeakHeight (Step.L :: p) = lastPeakHeight p + (if Step.U ∈ p then 0 else 1) := by
  by_cases h : Step.U ∈ p
  · simp [lastPeakHeight, h]
  · simp [lastPeakHeight, h, lph_free p h]

lemma lph_le : ∀ p : List Step, lastPeakHeight p ≤ p.length
  | [] => by simp [lastPeakHeight]
  | s :: q => by
    have := lph_le q
    simp only [lastPeakHeight, List.length_cons]
    split_ifs <;> omega

open Classical in
/-- The paths of length `L` from height `h` after a step `s` with no U step. -/
noncomputable def N (s : Step) (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W s h p then (if Step.U ∈ p then 0 else 1) else 0)).sum

open Classical in
/-- Their summed heights of the last peak (steps after the last U). -/
noncomputable def T (s : Step) (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W s h p then lastPeakHeight p else 0)).sum

lemma N_zero (s : Step) (h : ℕ) : N s 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases h0 : h = 0 <;> simp [N, ws, W_nil, h0]

lemma T_zero (s : Step) (h : ℕ) : T s 0 h = 0 := by
  classical
  simp [T, ws, lastPeakHeight]

lemma T_lt (s : Step) (L h : ℕ) (hl : L < h) : T s L h = 0 := by
  classical
  rw [T, List.sum_eq_zero]
  intro z hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
  rw [mem_ws] at hp
  rw [if_neg]
  intro hw
  have := len_ge p h hw.1
  omega

lemma N_lt (s : Step) (L h : ℕ) (hl : L < h) : N s L h = 0 := by
  classical
  rw [N, List.sum_eq_zero]
  intro z hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
  rw [mem_ws] at hp
  rw [if_neg]
  intro hw
  have := len_ge p h hw.1
  omega

lemma ND_succ (L h : ℕ) : N Step.D (L + 1) (h + 1) = N Step.D L h + N Step.L L h := by
  classical
  simp [N, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_D, W_L, add_assoc]

lemma NL_succ (L h : ℕ) : N Step.L (L + 1) (h + 1) = N Step.D L h + N Step.L L h := by
  classical
  simp [N, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_D, W_L, add_assoc]

lemma N_succ0 (s : Step) (L : ℕ) : N s (L + 1) 0 = 0 := by
  classical
  simp [N, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_D0, W_L0]

lemma TU_succ (L h : ℕ) : T Step.U (L + 1) (h + 1) = T Step.U L (h + 2) + (T Step.D L h + N Step.D L h) := by
  classical
  simp only [T, N, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_U, W_D,
    W_L, lph_U, lph_D, lph_L]
  simp [sum_ite_add2, add_assoc]

lemma TU_succ0 (L : ℕ) : T Step.U (L + 1) 0 = T Step.U L 1 := by
  classical
  simp only [T, N, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_U,
    W_D0, W_L0, lph_U, lph_D, lph_L]
  simp

lemma TD_succ (L h : ℕ) : T Step.D (L + 1) (h + 1) = T Step.U L (h + 2) + (T Step.D L h + N Step.D L h) + (T Step.L L h + N Step.L L h) := by
  classical
  simp only [T, N, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_U, W_D,
    W_L, lph_U, lph_D, lph_L]
  simp [sum_ite_add2, add_assoc]

lemma TD_succ0 (L : ℕ) : T Step.D (L + 1) 0 = T Step.U L 1 := by
  classical
  simp only [T, N, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_U,
    W_D0, W_L0, lph_U, lph_D, lph_L]
  simp

lemma TL_succ (L h : ℕ) : T Step.L (L + 1) (h + 1) = (T Step.D L h + N Step.D L h) + (T Step.L L h + N Step.L L h) := by
  classical
  simp only [T, N, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_U, W_D,
    W_L, lph_U, lph_D, lph_L]
  simp [sum_ite_add2, add_assoc]

lemma TL_succ0 (L : ℕ) : T Step.L (L + 1) 0 = 0 := by
  classical
  simp only [T, N, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_U,
    W_D0, W_L0, lph_U, lph_D, lph_L]
  simp

/-- The generating functions by semilength. -/
noncomputable def Ν (s : Step) (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (N s (2 * m + h) h : ℚ)
noncomputable def Θ (s : Step) (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (T s (2 * m + h) h : ℚ)

lemma N0 (s : Step) : Ν s 0 = 1 := by
  ext n
  rcases n with _ | m
  · simp [Ν, N_zero]
  · simp only [Ν, coeff_mk, coeff_one, if_neg (show m + 1 ≠ 0 by omega)]
    rw [show 2 * (m + 1) + 0 = (2 * m + 1) + 1 by ring, N_succ0]
    simp

lemma NDs (h : ℕ) : Ν Step.D (h + 1) = Ν Step.D h + Ν Step.L h := by
  ext n
  simp only [Ν, coeff_mk, map_add]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, ND_succ]
  push_cast; ring

lemma NLs (h : ℕ) : Ν Step.L (h + 1) = Ν Step.D h + Ν Step.L h := by
  ext n
  simp only [Ν, coeff_mk, map_add]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, NL_succ]
  push_cast; ring

lemma N_eq : ∀ h, Ν Step.D h = 2 ^ h ∧ Ν Step.L h = 2 ^ h
  | 0 => ⟨by simp [N0], by simp [N0]⟩
  | h + 1 => by
    obtain ⟨e1, e2⟩ := N_eq h
    refine ⟨?_, ?_⟩
    · rw [NDs, e1, e2]; ring
    · rw [NLs, e1, e2]; ring

lemma ΘU_succ (h : ℕ) : Θ Step.U (h + 1) = X * (Θ Step.U (h + 2)) + Θ Step.D h + Ν Step.D h := by
  ext n
  simp only [Ν, Θ, coeff_mk, map_add]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, TU_succ]
  rcases n with _ | k
  · have h1 := T_lt Step.U h (h + 2) (by omega)
    simp [h1]
  · simp only [coeff_succ_X_mul, map_add, coeff_mk]
    rw [show 2 * (k + 1) + h = 2 * k + (h + 2) by ring]
    push_cast; ring

lemma ΘU_zero : Θ Step.U 0 = X * (Θ Step.U 1) := by
  ext n
  rcases n with _ | m
  · simp [Θ, T_zero]
  · simp only [Θ, coeff_mk, coeff_succ_X_mul]
    rw [show 2 * (m + 1) + 0 = (2 * m + 1) + 1 by ring, TU_succ0]

lemma ΘD_succ (h : ℕ) : Θ Step.D (h + 1) = X * (Θ Step.U (h + 2)) + Θ Step.D h + Ν Step.D h
    + Θ Step.L h + Ν Step.L h := by
  ext n
  simp only [Ν, Θ, coeff_mk, map_add]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, TD_succ]
  rcases n with _ | k
  · have h1 := T_lt Step.U h (h + 2) (by omega)
    simp [h1]; ring
  · simp only [coeff_succ_X_mul, map_add, coeff_mk]
    rw [show 2 * (k + 1) + h = 2 * k + (h + 2) by ring]
    push_cast; ring

lemma ΘD_zero : Θ Step.D 0 = X * (Θ Step.U 1) := by
  ext n
  rcases n with _ | m
  · simp [Θ, T_zero]
  · simp only [Θ, coeff_mk, coeff_succ_X_mul]
    rw [show 2 * (m + 1) + 0 = (2 * m + 1) + 1 by ring, TD_succ0]

lemma ΘL_succ (h : ℕ) : Θ Step.L (h + 1) = Θ Step.D h + Ν Step.D h + Θ Step.L h + Ν Step.L h := by
  ext n
  simp only [Ν, Θ, coeff_mk, map_add]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, TL_succ]
  push_cast; ring

lemma ΘL_zero : Θ Step.L 0 = 0 := by
  ext n
  rcases n with _ | m
  · simp [Θ, T_zero]
  · simp only [Θ, coeff_mk, map_zero]
    rw [show 2 * (m + 1) + 0 = (2 * m + 1) + 1 by ring, TL_succ0]
    simp

lemma uniq (DU DD DL : ℕ → ℚ⟦X⟧) (hU0 : DU 0 = X * DU 1)
    (hUs : ∀ h, DU (h + 1) = X * DU (h + 2) + DD h) (hD0 : DD 0 = X * DU 1)
    (hDs : ∀ h, DD (h + 1) = X * DU (h + 2) + DD h + DL h) (hL0 : DL 0 = 0)
    (hLs : ∀ h, DL (h + 1) = DD h + DL h) : ∀ h, DU h = 0 ∧ DD h = 0 ∧ DL h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ DU h ∧ X ^ n ∣ DD h ∧ X ^ n ∣ DL h := by
    intro n
    induction n with
    | zero => exact fun h => ⟨by simp, by simp, by simp⟩
    | succ n ih =>
      have xs : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X * Y := fun Y hY => by
        rw [pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ hY
      have hDL : ∀ h, X ^ (n + 1) ∣ DD h ∧ X ^ (n + 1) ∣ DL h := by
        intro h
        induction h with
        | zero => exact ⟨by rw [hD0]; exact xs _ (ih 1).1, by rw [hL0]; exact dvd_zero _⟩
        | succ h ih2 =>
          exact ⟨by rw [hDs h]; exact dvd_add (dvd_add (xs _ (ih (h + 2)).1) ih2.1) ih2.2,
            by rw [hLs h]; exact dvd_add ih2.1 ih2.2⟩
      intro h
      refine ⟨?_, (hDL h).1, (hDL h).2⟩
      rcases h with _ | h
      · rw [hU0]; exact xs _ (ih 1).1
      · rw [hUs h]; exact dvd_add (xs _ (ih (h + 2)).1) (hDL h).1
  intro h
  have z : ∀ E : ℚ⟦X⟧, (∀ n : ℕ, X ^ n ∣ E) → E = 0 := fun E hE => by
    ext n
    have := (X_pow_dvd_iff.1 (hE (n + 1))) n (by omega)
    simpa using this
  exact ⟨z _ (fun n => (hd n h).1), z _ (fun n => (hd n h).2.1), z _ (fun n => (hd n h).2.2)⟩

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

/-- The root (1 + x - S)/(2x) of x t^2 - (1 + x) t + 2 - x. -/
noncomputable def ρ : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 1) (PowerSeries.C (1 / 2 : ℚ) * (1 + X - S))

lemma X_ρ : X * ρ = PowerSeries.C (1 / 2 : ℚ) * (1 + X - S) := by
  ext n
  rcases n with _ | n
  · simp [S_const]
  · rw [coeff_succ_X_mul]
    simp [ρ]

lemma S_eq : S = 1 + X - 2 * X * ρ := by
  rw [mul_assoc, X_ρ, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma hq : X * ρ ^ 2 - (1 + X) * ρ + 2 - X = 0 := by
  have h := S_sq
  rw [S_eq, R] at h
  have h4 : X * (4 * (X * ρ ^ 2 - (1 + X) * ρ + 2 - X)) = 0 := by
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

noncomputable def Dm : ℚ⟦X⟧ := (X - 2)⁻¹

lemma hDm : Dm * (X - 2) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp [← map_ofNat PowerSeries.C])

/-- The candidate solution for x^2 times the totals: (coefficient of rho^h) and (of 2^h). -/
noncomputable def PU : ℚ⟦X⟧ := X * (5 * X - 2) * (2 * ρ - 3) * Dm
noncomputable def TU : ℚ⟦X⟧ := -X
noncomputable def PD : ℚ⟦X⟧ := X * (5 * X - 2) * (1 - ρ)
noncomputable def TD : ℚ⟦X⟧ := X * (3 * X - 2)
noncomputable def PL : ℚ⟦X⟧ := -(X * (5 * X - 2))
noncomputable def TL : ℚ⟦X⟧ := X * (5 * X - 2)
noncomputable def u1 : ℚ⟦X⟧ := 8 * X - 4 - (5 * X - 2) * ρ

lemma A1 : PU * ρ - X * PU * ρ ^ 2 - PD = 0 :=
  canc (X - 2) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [PU, PD]; linear_combination (-X*ρ*(5*X - 2)*(2*ρ - 3)*(X*ρ - 1)) * hDm + (-X*(5*X - 2)*(2*ρ - 1)) * hq)

lemma A2 : PD * ρ - X * PU * ρ ^ 2 - PD - PL = 0 :=
  canc (X - 2) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [PU, PD, PL]; linear_combination (-X^2*ρ^2*(5*X - 2)*(2*ρ - 3)) * hDm + (-2*X*ρ*(5*X - 2)) * hq)

lemma A3 : PL * ρ - PD - PL = 0 := by simp only [PL, PD]; ring

lemma B1 : u1 - (X * (PU * ρ ^ 2 + 4 * TU) + X * u1 + X ^ 2) = 0 :=
  canc (X - 2) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [PU, TU, u1]; linear_combination (-X^2*ρ^2*(5*X - 2)*(2*ρ - 3)) * hDm + (-(5*X - 2)*(2*X*ρ - X + 2)) * hq)

lemma B2 : PD * ρ + 2 * TD - (X * (PU * ρ ^ 2 + 4 * TU) + X * u1 + X ^ 2 + (PL + TL) + X ^ 2) = 0 :=
  canc (X - 2) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [PU, TU, PD, TD, PL, TL, u1]; linear_combination (-X^2*ρ^2*(5*X - 2)*(2*ρ - 3)) * hDm + (-2*X*ρ*(5*X - 2)) * hq)

lemma B3 : PL * ρ + 2 * TL - (X * u1 + X ^ 2 + (PL + TL) + X ^ 2) = 0 := by
  simp only [PL, TL, u1]; ring

noncomputable def Θc : Step → ℕ → ℚ⟦X⟧
  | Step.U, h => if h = 0 then X * u1 else if h = 1 then u1 else PU * ρ ^ h + TU * 2 ^ h
  | Step.D, h => if h = 0 then X * u1 else PD * ρ ^ h + TD * 2 ^ h
  | Step.L, h => PL * ρ ^ h + TL * 2 ^ h

lemma Θ_eq (h : ℕ) : X ^ 2 * Θ Step.U h = Θc Step.U h ∧ X ^ 2 * Θ Step.D h = Θc Step.D h ∧
    X ^ 2 * Θ Step.L h = Θc Step.L h := by
  have hN : ∀ h, Ν Step.D h = 2 ^ h := fun h => (N_eq h).1
  have hL : ∀ h, Ν Step.L h = 2 ^ h := fun h => (N_eq h).2
  have := uniq (fun h => X ^ 2 * Θ Step.U h - Θc Step.U h) (fun h => X ^ 2 * Θ Step.D h - Θc Step.D h)
    (fun h => X ^ 2 * Θ Step.L h - Θc Step.L h)
    (by
      have e1 := ΘU_zero
      have e2 : Θc Step.U 0 = X * (Θc Step.U 1) := by simp [Θc]
      linear_combination X ^ 2 * e1 - e2)
    (fun h => by
      have e1 := ΘU_succ h
      rw [hN] at e1
      have e2 : Θc Step.U (h + 1) = X * (Θc Step.U (h + 2)) + Θc Step.D h + X ^ 2 * 2 ^ h := by
        rcases h with _ | k
        · simp only [Θc, if_true, one_ne_zero, if_false, zero_add, pow_zero, mul_one,
            show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
          linear_combination B1
        · have n1 : k + 1 ≠ 0 := by omega
          have n2 : k + 1 + 1 ≠ 0 := by omega
          have n3 : k + 1 + 2 ≠ 0 := by omega
          have m2 : k + 1 + 1 ≠ 1 := by omega
          have m3 : k + 1 + 2 ≠ 1 := by omega
          simp only [Θc, n1, n2, n3, m2, m3, if_false, TU, TD]
          linear_combination ρ ^ (k + 1) * A1
      linear_combination X ^ 2 * e1 - e2)
    (by
      have e1 := ΘD_zero
      have e2 : Θc Step.D 0 = X * (Θc Step.U 1) := by simp [Θc]
      linear_combination X ^ 2 * e1 - e2)
    (fun h => by
      have e1 := ΘD_succ h
      rw [hN, hL] at e1
      have e2 : Θc Step.D (h + 1) = X * (Θc Step.U (h + 2)) + Θc Step.D h + X ^ 2 * 2 ^ h
          + Θc Step.L h + X ^ 2 * 2 ^ h := by
        rcases h with _ | k
        · simp only [Θc, if_true, one_ne_zero, if_false, zero_add, pow_zero, mul_one, pow_one,
            show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
          linear_combination B2
        · have n1 : k + 1 ≠ 0 := by omega
          have n2 : k + 1 + 1 ≠ 0 := by omega
          have n3 : k + 1 + 2 ≠ 0 := by omega
          have m3 : k + 1 + 2 ≠ 1 := by omega
          simp only [Θc, n1, n2, n3, m3, if_false, TU, TD, TL]
          linear_combination ρ ^ (k + 1) * A2
      linear_combination X ^ 2 * e1 - e2)
    (by
      have e1 := ΘL_zero
      have e2 : Θc Step.L 0 = 0 := by simp only [Θc, PL, TL]; ring
      linear_combination X ^ 2 * e1 - e2)
    (fun h => by
      have e1 := ΘL_succ h
      rw [hN, hL] at e1
      have e2 : Θc Step.L (h + 1) = Θc Step.D h + X ^ 2 * 2 ^ h + Θc Step.L h + X ^ 2 * 2 ^ h := by
        rcases h with _ | k
        · simp only [Θc, if_true, zero_add, pow_zero, mul_one, pow_one]
          linear_combination B3
        · have n1 : k + 1 ≠ 0 := by omega
          simp only [Θc, n1, if_false, TD, TL]
          linear_combination ρ ^ (k + 1) * A3
      linear_combination X ^ 2 * e1 - e2)
  obtain ⟨a1, a2, a3⟩ := this h
  exact ⟨sub_eq_zero.1 a1, sub_eq_zero.1 a2, sub_eq_zero.1 a3⟩

lemma XG : X * G = u1 := by
  have hQ : ((1 - 3 * X + S) ^ 2 : ℚ⟦X⟧) * ((1 - 3 * X + S) ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [S_eq]; simp [← map_ofNat PowerSeries.C])
  have C1 : X ^ 2 * (1 + X - X * ρ) - u1 * (1 - X - X * ρ) ^ 2 = 0 := by
    simp only [u1]; linear_combination (5*X^2*ρ + 7*X^2 - 2*X*ρ - 7*X + 2) * hq
  have k : X * (2 * X * (1 + X + S)) = u1 * (1 - 3 * X + S) ^ 2 := by
    rw [S_eq]; linear_combination 4 * C1
  rw [G, ← mul_assoc, k, mul_assoc, hQ, mul_one]

lemma Θ_D0 : Θ Step.D 0 = G := by
  have h := (Θ_eq 0).2.1
  simp only [Θc, if_true] at h
  have h2 : X * (X * Θ Step.D 0 - X * G) = 0 := by linear_combination h - X * XG
  have h3 := (mul_eq_zero.1 h2).resolve_left X_ne_zero
  have h4 := (mul_eq_zero.1 (show X * (Θ Step.D 0 - G) = 0 by linear_combination h3)).resolve_left X_ne_zero
  linear_combination h4

open Classical in
/-- The summed heights of all skew Dyck paths of length `L`. -/
noncomputable def T0 (L : ℕ) : ℕ :=
  ((ws L).map (fun p => if IsSkewPath 0 p ∧ NoOverlap p then lastPeakHeight p else 0)).sum

lemma T0_eq (L : ℕ) : T0 L = T Step.D L 0 := by
  classical
  simp only [T0, T, W]
  congr 1
  apply List.map_congr_left
  intro p _
  have : NoOverlap (Step.D :: p) ↔ NoOverlap p := by
    rcases p with _ | ⟨s, q⟩
    · simp [NoOverlap]
    · simp [NoOverlap]
  split_ifs with h1 h2 h2
  · exact (if_pos h2).symm
  · exact absurd ⟨h1.1, this.2 h1.2⟩ h2
  · exact absurd ⟨h2.1, this.1 h2.2⟩ h1
  · exact (if_neg h2).symm

lemma a_eq (n : ℕ) : a n = T0 (2 * n) := by
  classical
  let Tt : Finset (List Step × ℕ) :=
    ((ws (2 * n)).toFinset ×ˢ Finset.range (2 * n)).filter
      (fun q => (IsSkewPath 0 q.1 ∧ NoOverlap q.1) ∧ q.2 < lastPeakHeight q.1)
  have e : {q : List Step × ℕ // q.1.length = 2 * n ∧ IsSkewPath 0 q.1 ∧ NoOverlap q.1 ∧
      q.2 < lastPeakHeight q.1} ≃ {q // q ∈ Tt} :=
    Equiv.subtypeEquivRight (fun q => by
      simp only [Tt, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, mem_ws,
        Finset.mem_range]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨h1, by have := lph_le q.1; omega⟩, ⟨h2, h3⟩, h4⟩
      · rintro ⟨⟨h1, _⟩, ⟨h2, h3⟩, h4⟩
        exact ⟨h1, h2, h3, h4⟩)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_filter,
    Finset.sum_product, T0, ← List.sum_toFinset _ (nodup_ws _)]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [List.mem_toFinset, mem_ws] at hp
  by_cases hW : IsSkewPath 0 p ∧ NoOverlap p
  · have hf := lph_le p
    have hr : (Finset.range (2 * n)).filter (fun i => i < lastPeakHeight p) =
        Finset.range (lastPeakHeight p) := by
      ext i; simp; omega
    simp only [hW, and_self, true_and, if_true]
    rw [← Finset.card_filter, hr, Finset.card_range]
  · simp [hW]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff n G := by
  rw [← Θ_D0, a_eq, T0_eq]
  simp [Θ]

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 2) ((2 - 11 * X + 11 * X ^ 2 + (-2 + 5 * X) * S) * (2 : PowerSeries ℚ)⁻¹)

lemma pa_eq (n : ℕ) : pa n = coeff n G := by
  have h2 : (2 : ℚ⟦X⟧) * (2 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have hQ : ((1 - 3 * X + S) ^ 2 : ℚ⟦X⟧) * ((1 - 3 * X + S) ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [S_eq]; simp [← map_ofNat PowerSeries.C])
  have k : (2 - 11 * X + 11 * X ^ 2 + (-2 + 5 * X) * S) * (2 : PowerSeries ℚ)⁻¹ = X ^ 2 * G := by
    have hs := S_sq
    have e : (2 - 11 * X + 11 * X ^ 2 + (-2 + 5 * X) * S) * (1 - 3 * X + S) ^ 2
        = 2 * (X ^ 2 * (2 * X * (1 + X + S))) := by
      rw [R] at hs
      linear_combination (5*S*X - 2*S - 19*X^2 + 11*X - 2) * hs
    calc (2 - 11 * X + 11 * X ^ 2 + (-2 + 5 * X) * S) * (2 : PowerSeries ℚ)⁻¹
        = (2 - 11 * X + 11 * X ^ 2 + (-2 + 5 * X) * S) * (1 - 3 * X + S) ^ 2
          * ((1 - 3 * X + S) ^ 2)⁻¹ * (2 : PowerSeries ℚ)⁻¹ := by rw [mul_assoc _ ((1 - 3 * X + S) ^ 2), hQ, mul_one]
      _ = X ^ 2 * G * (2 * (2 : PowerSeries ℚ)⁻¹) := by rw [e, G]; ring
      _ = X ^ 2 * G := by rw [h2, mul_one]
  rw [pa, k, mul_comm, coeff_mul_X_pow]

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

/-- Mathar's recurrence for the coefficients of the g.f. (the former edition's theorem; the
proof is the one on main, by the former edition's prover). -/
theorem pa_rec : ∀ n : ℕ, 3 ≤ n →
    (-(n : ℚ) ^ 2 - (n : ℚ) + 2) * pa n + (6 * (n : ℚ) ^ 2 - 3 * (n : ℚ) + 2) * pa (n - 1)
      + (-5 * (n : ℚ) ^ 2 + 10 * (n : ℚ)) * pa (n - 2) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold pa
  set A := (2 - 11 * X + 11 * X ^ 2 + (-2 + 5 * X) * S) * (2)⁻¹ with e
  have q : -C 4 * D (D A) * X + C 24 * D (D A) * X ^ 2 - C 20 * D (D A) * X ^ 3 + C 8 * D A - C 36 * D A * X + C 20 * D A * X ^ 2 + C 44 * A =
      0 := mul_left_cancel₀ (a := (-2 + 5 * X : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (-2 + 5 * X) (A * (2) - (2 - 11 * X + 11 * X ^ 2)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, d] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (-X) * h2 + (2) * h)
  have c := congrArg (coeff (k + 4)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c

end OMA.P_oeis_a128746_c2

open OMA.P_oeis_a128746_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a128746_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff, ← pa_eq]
  exact pa_rec n hn
