import OMAStatements.S_oeis_a128750_c2
import Mathlib

namespace OMA.P_oeis_a128750_c2

open OMA.S_oeis_a128750_c2 PowerSeries

/-- Paths from height `h` counted by the entry. -/
def W (h : ℕ) (p : List Step) : Prop := IsSkew h p ∧ NoOverlap p ∧ NoAsc1 false p

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsSkew, NoOverlap, NoAsc1]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsSkew]

lemma W_L0 (p : List Step) : ¬ W 0 (Step.L :: p) := by simp [W, IsSkew]

lemma W_D (h : ℕ) (p : List Step) : W (h + 1) (Step.D :: p) ↔ W h p := by
  simp [W, IsSkew, NoOverlap, NoAsc1]

lemma W_U1 (h : ℕ) : ¬ W h [Step.U] := by simp [W, IsSkew]

lemma W_UL (h : ℕ) (r : List Step) : ¬ W h (Step.U :: Step.L :: r) := by simp [W, NoOverlap]

lemma W_UD (h : ℕ) (r : List Step) : ¬ W h (Step.U :: Step.D :: r) := by simp [W, NoAsc1]

lemma W_UU1 (h : ℕ) : ¬ W h [Step.U, Step.U] := by simp [W, IsSkew]

lemma W_UUU (h : ℕ) (r : List Step) :
    W h (Step.U :: Step.U :: Step.U :: r) ↔ W (h + 1) (Step.U :: Step.U :: r) := by
  simp [W, IsSkew, NoOverlap, NoAsc1]

lemma W_UUD (h : ℕ) (r : List Step) : W h (Step.U :: Step.U :: Step.D :: r) ↔ W (h + 1) r := by
  simp [W, IsSkew, NoOverlap, NoAsc1]

lemma W_UUL (h : ℕ) (r : List Step) : ¬ W h (Step.U :: Step.U :: Step.L :: r) := by
  simp [W, NoOverlap]

lemma W_L1 (h : ℕ) : W (h + 1) [Step.L] ↔ h = 0 := by simp [W, IsSkew, NoOverlap, NoAsc1]

lemma W_LU (h : ℕ) (r : List Step) : ¬ W h (Step.L :: Step.U :: r) := by simp [W, NoOverlap]

lemma W_1LD (r : List Step) : ¬ W 1 (Step.L :: Step.D :: r) := by simp [W, IsSkew]

lemma W_1LL (r : List Step) : ¬ W 1 (Step.L :: Step.L :: r) := by simp [W, IsSkew]

lemma W_LD (h : ℕ) (r : List Step) : W (h + 2) (Step.L :: Step.D :: r) ↔ W h r := by
  simp [W, IsSkew, NoOverlap, NoAsc1]

lemma W_LL (h : ℕ) (r : List Step) :
    W (h + 2) (Step.L :: Step.L :: r) ↔ W (h + 1) (Step.L :: r) := by
  simp [W, IsSkew, NoOverlap, NoAsc1]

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
noncomputable def gE (L h : ℕ) : ℕ := (ws L).countP (fun p => decide (W h (Step.U :: p)))

open Classical in
/-- Those that, after two U steps from height `h`, complete a counted path. -/
noncomputable def gC (L h : ℕ) : ℕ :=
  (ws L).countP (fun p => decide (W h (Step.U :: Step.U :: p)))

open Classical in
/-- Those that, after an L step from height `h + 1`, complete a counted path. -/
noncomputable def gL (L h : ℕ) : ℕ := (ws L).countP (fun p => decide (W (h + 1) (Step.L :: p)))

lemma gE_lt (L h : ℕ) (hl : L < h + 1) : gE L h = 0 := by
  classical
  rw [gE, List.countP_eq_zero]
  intro p hp
  rw [mem_ws] at hp
  simp only [decide_eq_true_eq]
  intro hw
  have := len_ge p (h + 1) hw.1
  omega

lemma gC_lt (L h : ℕ) (hl : L < h + 2) : gC L h = 0 := by
  classical
  rw [gC, List.countP_eq_zero]
  intro p hp
  rw [mem_ws] at hp
  simp only [decide_eq_true_eq]
  intro hw
  have := len_ge p (h + 2) hw.1
  omega

lemma g_zero0 : g 0 0 = 1 := by
  classical
  simp [g, ws, W_nil]

lemma g_succ0 (L : ℕ) : g (L + 1) 0 = gE L 0 := by
  classical
  simp [g, gE, ws, List.countP_append, List.countP_map, Function.comp_def, W_D0, W_L0]

lemma g_succ (L h : ℕ) : g (L + 1) (h + 1) = gE L (h + 1) + g L h + gL L h := by
  classical
  simp only [g, gE, gL, ws, List.countP_append, List.countP_map, Function.comp_def, W_D]

lemma gE_succ (L h : ℕ) : gE (L + 1) h = gC L h := by
  classical
  simp [gE, gC, ws, List.countP_append, List.countP_map, Function.comp_def, W_UD, W_UL]

lemma gC_succ (L h : ℕ) : gC (L + 1) h = gC L (h + 1) + g L (h + 1) := by
  classical
  simp [g, gC, ws, List.countP_append, List.countP_map, Function.comp_def, W_UUU, W_UUD, W_UUL]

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
noncomputable def VE (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (gE (2 * m + h + 1) h : ℚ)
noncomputable def VC (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (gC (2 * m + h + 2) h : ℚ)
noncomputable def VL (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (gL (2 * m + h) h : ℚ)

lemma Φ_zero : Φ 0 = 1 + X * VE 0 := by
  ext n
  rcases n with _ | k
  · simp [Φ, g_zero0]
  · rw [map_add, coeff_succ_X_mul]
    simp only [Φ, VE, coeff_mk, coeff_one, if_neg (show k + 1 ≠ 0 by omega), zero_add]
    rw [show 2 * (k + 1) + 0 = (2 * k + 0 + 1) + 0 + 1 by ring, g_succ0]

lemma Φ_succ (h : ℕ) : Φ (h + 1) = X * VE (h + 1) + Φ h + VL h := by
  ext n
  rw [map_add, map_add]
  simp only [Φ, VL, coeff_mk]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, g_succ]
  rcases n with _ | k
  · simp [gE_lt h (h + 1) (by omega)]
  · rw [coeff_succ_X_mul, VE, coeff_mk, show 2 * k + (h + 1) + 1 = 2 * (k + 1) + h by ring]
    push_cast; ring

lemma VE_eq (h : ℕ) : VE h = X * VC h := by
  ext n
  simp only [VE, coeff_mk]
  rw [gE_succ]
  rcases n with _ | k
  · simp [gC_lt h h (by omega)]
  · rw [coeff_succ_X_mul, VC, coeff_mk, show 2 * k + h + 2 = 2 * (k + 1) + h by ring]

lemma VC_succ (h : ℕ) : VC h = X * VC (h + 1) + Φ (h + 1) := by
  ext n
  rw [map_add]
  simp only [VC, Φ, coeff_mk]
  rw [show 2 * n + h + 2 = (2 * n + h + 1) + 1 by ring, gC_succ,
    show 2 * n + h + 1 = 2 * n + (h + 1) by ring]
  rcases n with _ | k
  · simp [gC_lt (h + 1) (h + 1) (by omega)]
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * k + (h + 1) + 2 = 2 * (k + 1) + (h + 1) by ring]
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

lemma uniq (D DE DC DL : ℕ → ℚ⟦X⟧) (h0 : D 0 = X * DE 0)
    (hs : ∀ h, D (h + 1) = X * DE (h + 1) + D h + DL h)
    (hE : ∀ h, DE h = X * DC h) (hC : ∀ h, DC h = X * DC (h + 1) + D (h + 1))
    (hL0 : DL 0 = 0) (hLs : ∀ h, DL (h + 1) = D h + DL h) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h ∧ X ^ n ∣ DE h ∧ X ^ n ∣ DC h ∧ X ^ n ∣ DL h := by
    intro n
    induction n with
    | zero => exact fun h => ⟨by simp, by simp, by simp, by simp⟩
    | succ n ih =>
      have xs : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X * Y := fun Y hY => by
        rw [pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ hY
      have hDL : ∀ h, X ^ (n + 1) ∣ D h ∧ X ^ (n + 1) ∣ DL h := by
        intro h
        induction h with
        | zero =>
          refine ⟨?_, ?_⟩
          · rw [h0]; exact xs _ (ih 0).2.1
          · rw [hL0]; exact dvd_zero _
        | succ h ih2 =>
          refine ⟨?_, ?_⟩
          · rw [hs h]; exact dvd_add (dvd_add (xs _ (ih (h + 1)).2.1) ih2.1) ih2.2
          · rw [hLs h]; exact dvd_add ih2.1 ih2.2
      have hDC : ∀ h, X ^ (n + 1) ∣ DC h := fun h => by
        rw [hC h]; exact dvd_add (xs _ (ih (h + 1)).2.2.1) (hDL (h + 1)).1
      intro h
      refine ⟨(hDL h).1, ?_, hDC h, (hDL h).2⟩
      rw [hE h]; exact xs _ (ih h).2.2.1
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

/-- The series ((1 + x)^2 - S)/(2x). -/
noncomputable def w : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 1) (PowerSeries.C (1 / 2 : ℚ) * ((1 + X) ^ 2 - S))

lemma X_w : X * w = PowerSeries.C (1 / 2 : ℚ) * ((1 + X) ^ 2 - S) := by
  ext n
  rcases n with _ | n
  · simp [S_const]
  · rw [coeff_succ_X_mul]
    simp [w]

lemma S_eq : S = (1 + X) ^ 2 - 2 * (X * w) := by
  rw [X_w, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma hw : X * w ^ 2 - (1 + X) ^ 2 * w + 2 * (1 + X) = 0 := by
  have h := S_sq
  rw [S_eq, R] at h
  have h4 : X * (4 * (X * w ^ 2 - (1 + X) ^ 2 * w + 2 * (1 + X))) = 0 := by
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

/-- The inverse of 1 + x. -/
noncomputable def J : ℚ⟦X⟧ := (1 + X)⁻¹

lemma hJ : (1 + X) * J = 1 := PowerSeries.mul_inv_cancel _ (by simp)

/-- The ratio of the series from consecutive heights. -/
noncomputable def r : ℚ⟦X⟧ := w * J

lemma S_eq' : S = (1 + X) ^ 2 - 2 * X * (1 + X) * r := by
  unfold r
  linear_combination S_eq + 2 * X * w * hJ

lemma hq : X * (1 + X) * r ^ 2 - (1 + X) ^ 2 * r + 2 = 0 := by
  unfold r
  linear_combination J * hw + (X * w ^ 2 * J - 2) * hJ

/-- The inverse of 1 - x r. -/
noncomputable def T : ℚ⟦X⟧ := (1 - X * r)⁻¹

lemma hT : T * (1 - X * r) = 1 := PowerSeries.inv_mul_cancel _ (by simp)

/-- The candidate solution. -/
noncomputable def Ψ : ℕ → ℚ⟦X⟧
  | 0 => r - 1
  | (h + 1) => (r - 1) * r ^ (h + 1)
noncomputable def ΨC (h : ℕ) : ℚ⟦X⟧ := T * (r - 1) * r ^ (h + 1)
noncomputable def ΨE (h : ℕ) : ℚ⟦X⟧ := X * (T * (r - 1) * r ^ (h + 1))
noncomputable def ΨL : ℕ → ℚ⟦X⟧
  | 0 => 1
  | (h + 1) => r ^ (h + 1)

lemma Φ_eq_Ψ (h : ℕ) : Φ h = Ψ h := by
  have := uniq (fun h => Φ h - Ψ h) (fun h => VE h - ΨE h) (fun h => VC h - ΨC h)
    (fun h => VL h - ΨL h)
    (by
      have e1 := Φ_zero
      have e2 : Ψ 0 = 1 + X * ΨE 0 := by
        simp only [Ψ, ΨE]
        linear_combination (-T) * hq + (-(r - 2)) * hT
      linear_combination e1 - e2)
    (fun h => by
      have e1 := Φ_succ h
      have e2 : Ψ (h + 1) = X * ΨE (h + 1) + Ψ h + ΨL h := by
        rcases h with _ | h
        · simp only [Ψ, ΨE, ΨL]
          linear_combination r * ((-T) * hq + (-(r - 2)) * hT)
        · simp only [Ψ, ΨE, ΨL]
          linear_combination r ^ (h + 2) * ((-T) * hq + (-(r - 2)) * hT)
      linear_combination e1 - e2)
    (fun h => by
      have e1 := VE_eq h
      have e2 : ΨE h = X * ΨC h := by simp only [ΨE, ΨC]
      linear_combination e1 - e2)
    (fun h => by
      have e1 := VC_succ h
      have e2 : ΨC h = X * ΨC (h + 1) + Ψ (h + 1) := by
        simp only [Ψ, ΨC]
        linear_combination ((r - 1) * r ^ (h + 1)) * hT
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

lemma G_eq : G = X ^ 2 * Ψ 0 := by
  have hQ : (2 + 2 * X : ℚ⟦X⟧) * (2 + 2 * X : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have key : X - X ^ 3 + (-X) * S = X ^ 2 * (r - 1) * (2 + 2 * X) := by
    linear_combination (-X) * S_eq'
  simp only [G, Ψ]
  linear_combination (2 + 2 * X : ℚ⟦X⟧)⁻¹ * key + (X ^ 2 * (r - 1)) * hQ

lemma a_eq_g (n : ℕ) : a n = g (2 * n) 0 := by
  classical
  let L := (ws (2 * n)).filter (fun p => decide (W 0 p))
  have e : {p : List Step // p.length = 2 * n ∧ IsSkew 0 p ∧ NoOverlap p ∧ NoAsc1 false p} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq]
      rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), g, List.countP_eq_length_filter]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 2) G := by
  have h := congrArg (coeff n) (Φ_eq_Ψ 0)
  simp only [Φ, coeff_mk, add_zero] at h
  rw [a_eq_g, h, G_eq, coeff_X_pow_mul]

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 2) G

noncomputable abbrev Dd := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * Dd T = (2 * S ^ 2 * Dd V + V * Dd (S ^ 2)) * T := by
  rw [q]; simp; ring

/-- Mathar's recurrence for the coefficients of the g.f. (the former edition's theorem; the
proof is the one on main). -/
theorem pa_rec : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ) + 1) * pa n + (-4 * (n : ℚ) + 3) * pa (n - 1) + (-2 * (n : ℚ) - 1) * pa (n - 2)
      + (4 * (n : ℚ) - 11) * pa (n - 3) + ((n : ℚ) - 4) * pa (n - 4) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold pa G
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  -- The coefficient of this differential equation gives the recurrence.
  have q :
      C 4 * Dd A * X - C 16 * Dd A * X ^ 2 - C 8 * Dd A * X ^ 3 + C 16 * Dd A * X ^ 4
        + C 4 * Dd A * X ^ 5 - C 4 * A + C 28 * A * X - C 4 * A * X ^ 2 - C 28 * A * X ^ 3
        - C 8 * A * X ^ 4 =
      C 4 * X ^ 2 - C 4 * X ^ 3 + C 4 * X ^ 4 - C 4 * X ^ 5 := by
    refine mul_left_cancel₀ (a := (1 + X : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp)) ?_
    have h := ode S (-X)
      (A * (2 + 2 * X) - (X - X ^ 3))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination (-1) * h
  have c := congrArg (coeff (k + 6)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c

end OMA.P_oeis_a128750_c2

open OMA.P_oeis_a128750_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a128750_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact pa_rec n hn
