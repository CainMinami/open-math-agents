import OMAStatements.S_oeis_a114584_c2
import Mathlib

namespace OMA.P_oeis_a114584_c2

open OMA.S_oeis_a114584_c2 PowerSeries

/-- Paths from height `h` counted by the entry. -/
def W (h : ℕ) (p : List Step) : Prop := IsMotzkin h p ∧ NoUHD p

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsMotzkin, NoUHD]

lemma W_H (h : ℕ) (p : List Step) : W h (Step.H :: p) ↔ W h p := by
  simp [W, IsMotzkin, NoUHD]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsMotzkin]

lemma W_D (h : ℕ) (p : List Step) : W (h + 1) (Step.D :: p) ↔ W h p := by
  simp [W, IsMotzkin, NoUHD]

lemma W_U1 (h : ℕ) : ¬ W h [Step.U] := by simp [W, IsMotzkin]

lemma W_UU (h : ℕ) (r : List Step) : W h (Step.U :: Step.U :: r) ↔ W (h + 1) (Step.U :: r) := by
  simp [W, IsMotzkin, NoUHD]

lemma W_UD (h : ℕ) (r : List Step) : W h (Step.U :: Step.D :: r) ↔ W h r := by
  simp [W, IsMotzkin, NoUHD]

lemma W_UH1 (h : ℕ) : ¬ W h [Step.U, Step.H] := by simp [W, IsMotzkin]

lemma W_UHU (h : ℕ) (r : List Step) :
    W h (Step.U :: Step.H :: Step.U :: r) ↔ W (h + 1) (Step.U :: r) := by
  simp [W, IsMotzkin, NoUHD]

lemma W_UHH (h : ℕ) (r : List Step) : W h (Step.U :: Step.H :: Step.H :: r) ↔ W (h + 1) r := by
  simp [W, IsMotzkin, NoUHD]

lemma W_UHD (h : ℕ) (r : List Step) : ¬ W h (Step.U :: Step.H :: Step.D :: r) := by
  simp [W, NoUHD]

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons Step.H) ++
      (ws n).map (List.cons Step.D)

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
/-- The number of step lists of length `m` counted from height `h`. -/
noncomputable def g (m h : ℕ) : ℕ := (ws m).countP (fun p => decide (W h p))

open Classical in
/-- Those that, after a U step, are counted from height `h`. -/
noncomputable def gU (m h : ℕ) : ℕ := (ws m).countP (fun p => decide (W h (Step.U :: p)))

open Classical in
/-- Those that, after U H, are counted from height `h`. -/
noncomputable def gY (m h : ℕ) : ℕ :=
  (ws m).countP (fun p => decide (W h (Step.U :: Step.H :: p)))

lemma g_zero0 : g 0 0 = 1 := by
  classical
  simp [g, ws, W_nil]

lemma g_succ0 (m : ℕ) : g (m + 1) 0 = gU m 0 + g m 0 := by
  classical
  simp [g, gU, ws, List.countP_append, List.countP_map, Function.comp_def, W_H, W_D0]

lemma g_succ (m h : ℕ) : g (m + 1) (h + 1) = gU m (h + 1) + g m (h + 1) + g m h := by
  classical
  simp only [g, gU, ws, List.countP_append, List.countP_map, Function.comp_def, W_H, W_D]

lemma gU_zero (h : ℕ) : gU 0 h = 0 := by
  classical
  simp [gU, ws, W_U1]

lemma gU_succ (m h : ℕ) : gU (m + 1) h = gU m (h + 1) + gY m h + g m h := by
  classical
  simp only [g, gU, gY, ws, List.countP_append, List.countP_map, Function.comp_def, W_UU, W_UD]

lemma gY_zero (h : ℕ) : gY 0 h = 0 := by
  classical
  simp [gY, ws, W_UH1]

lemma gY_succ (m h : ℕ) : gY (m + 1) h = gU m (h + 1) + g m (h + 1) := by
  classical
  simp [g, gU, gY, ws, List.countP_append, List.countP_map, Function.comp_def, W_UHU, W_UHH,
    W_UHD]

/-- The generating functions by length. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g m h : ℚ)
noncomputable def V (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (gU m h : ℚ)
noncomputable def Y (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (gY m h : ℚ)

lemma Φ_zero : Φ 0 = 1 + X * (V 0 + Φ 0) := by
  ext n
  rcases n with _ | m
  · simp [Φ, g_zero0]
  · rw [map_add, coeff_succ_X_mul]
    simp only [Φ, V, coeff_mk, coeff_one, if_neg (show m + 1 ≠ 0 by omega), zero_add, map_add]
    rw [g_succ0]
    push_cast; ring

lemma Φ_succ (h : ℕ) : Φ (h + 1) = X * (V (h + 1) + Φ (h + 1) + Φ h) := by
  ext n
  rcases n with _ | m
  · simp [Φ, g, ws, W_nil]
  · rw [coeff_succ_X_mul]
    simp only [Φ, V, coeff_mk, map_add]
    rw [g_succ]
    push_cast; ring

lemma V_rec (h : ℕ) : V h = X * (V (h + 1) + Y h + Φ h) := by
  ext n
  rcases n with _ | m
  · simp [V, gU_zero]
  · rw [coeff_succ_X_mul]
    simp only [Φ, V, Y, coeff_mk, map_add]
    rw [gU_succ]
    push_cast; ring

lemma Y_rec (h : ℕ) : Y h = X * (V (h + 1) + Φ (h + 1)) := by
  ext n
  rcases n with _ | m
  · simp [Y, gY_zero]
  · rw [coeff_succ_X_mul]
    simp only [Φ, V, Y, coeff_mk, map_add]
    rw [gY_succ]
    push_cast; ring

lemma uniq (D DV DY : ℕ → ℚ⟦X⟧) (h0 : D 0 = X * (DV 0 + D 0))
    (hs : ∀ h, D (h + 1) = X * (DV (h + 1) + D (h + 1) + D h))
    (hV : ∀ h, DV h = X * (DV (h + 1) + DY h + D h))
    (hY : ∀ h, DY h = X * (DV (h + 1) + D (h + 1))) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h ∧ X ^ n ∣ DV h ∧ X ^ n ∣ DY h := by
    intro n
    induction n with
    | zero => exact fun h => ⟨by simp, by simp, by simp⟩
    | succ n ih =>
      have xs : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X * Y := fun Y hY => by
        rw [pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ hY
      intro h
      refine ⟨?_, ?_, ?_⟩
      · rcases h with _ | h
        · rw [h0]; exact xs _ (dvd_add (ih 0).2.1 (ih 0).1)
        · rw [hs h]
          exact xs _ (dvd_add (dvd_add (ih (h + 1)).2.1 (ih (h + 1)).1) (ih h).1)
      · rw [hV h]; exact xs _ (dvd_add (dvd_add (ih (h + 1)).2.1 (ih h).2.2) (ih h).1)
      · rw [hY h]; exact xs _ (dvd_add (ih (h + 1)).2.1 (ih (h + 1)).1)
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

lemma S_one : coeff 1 S = -1 := by
  have h := congrArg (coeff 1) S_sq
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, R, coeff_X_pow, S_const, ← map_ofNat C] at h
  linarith

/-- The numerator 1 - x + x^3 - S divided by x^2. -/
noncomputable def M : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff (n + 2) (1 - X + X ^ 3 - S)

lemma X2M : X ^ 2 * M = 1 - X + X ^ 3 - S := by
  ext n
  rcases n with _ | _ | n
  · simp [S_const]
  · simp [S_one, coeff_X_pow_mul', coeff_X_pow, coeff_X]
  · simp [coeff_X_pow_mul', M]

/-- The series of the paths from height 0: the entry's g.f. -/
noncomputable def A : ℚ⟦X⟧ := M * (2 : ℚ⟦X⟧)⁻¹

lemma hQ : (2 : ℚ⟦X⟧) * (2 : ℚ⟦X⟧)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat C])

lemma AQ : A * 2 = M := by
  unfold A
  linear_combination M * hQ

lemma X2A : X ^ 2 * A = G := by
  unfold A G
  rw [← mul_assoc, X2M]

lemma S_eq : S = (1 - X + X ^ 3) - 2 * X ^ 2 * A := by
  linear_combination X2M + X ^ 2 * AQ

lemma hq : X ^ 2 * A ^ 2 - (1 - X + X ^ 3) * A + 1 = 0 := by
  have h4 : (4 * X ^ 2) * (X ^ 2 * A ^ 2 - (1 - X + X ^ 3) * A + 1) = 0 := by
    have hs := S_sq
    rw [S_eq, R] at hs
    linear_combination hs
  rcases mul_eq_zero.1 h4 with h' | h'
  · exfalso
    have := congrArg (coeff 2) h'
    simp [← map_ofNat C, coeff_X_pow] at this
  · exact h'

/-- The candidate solution. -/
noncomputable def Ψ (h : ℕ) : ℚ⟦X⟧ := X ^ h * A ^ (h + 1)
noncomputable def ΨV (h : ℕ) : ℚ⟦X⟧ := X ^ (h + 1) * A ^ (h + 1) * (A - X)
noncomputable def ΨY (h : ℕ) : ℚ⟦X⟧ := X ^ (h + 1) * A ^ (h + 1) * (A - 1)

lemma Φ_eq_Ψ (h : ℕ) : Φ h = Ψ h := by
  have := uniq (fun h => Φ h - Ψ h) (fun h => V h - ΨV h) (fun h => Y h - ΨY h)
    (by
      have e1 := Φ_zero
      have e2 : Ψ 0 = 1 + X * (ΨV 0 + Ψ 0) := by
        simp only [Ψ, ΨV]
        linear_combination (-1 : ℚ⟦X⟧) * hq
      linear_combination e1 - e2)
    (fun h => by
      have e1 := Φ_succ h
      have e2 : Ψ (h + 1) = X * (ΨV (h + 1) + Ψ (h + 1) + Ψ h) := by
        simp only [Ψ, ΨV]
        linear_combination (-(X ^ (h + 1) * A ^ (h + 1))) * hq
      linear_combination e1 - e2)
    (fun h => by
      have e1 := V_rec h
      have e2 : ΨV h = X * (ΨV (h + 1) + ΨY h + Ψ h) := by
        simp only [Ψ, ΨV, ΨY]
        linear_combination (-(X ^ (h + 1) * A ^ (h + 1))) * hq
      linear_combination e1 - e2)
    (fun h => by
      have e1 := Y_rec h
      have e2 : ΨY h = X * (ΨV (h + 1) + Ψ (h + 1)) := by
        simp only [Ψ, ΨV, ΨY]
        linear_combination (-(X ^ (h + 1) * A ^ (h + 1))) * hq
      linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

lemma a_eq_g (n : ℕ) : a n = g n 0 := by
  classical
  let L := (ws n).filter (fun p => decide (W 0 p))
  have e : {p : List Step // p.length = n ∧ IsMotzkin 0 p ∧ NoUHD p} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq]
      rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), g, List.countP_eq_length_filter]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 2) G := by
  have h := congrArg (coeff n) (Φ_eq_Ψ 0)
  simp only [Φ, Ψ, coeff_mk, pow_zero, one_mul, zero_add, pow_one] at h
  rw [a_eq_g, h, ← X2A, coeff_X_pow_mul]

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 2) G

noncomputable abbrev Dd := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * Dd T = (2 * S ^ 2 * Dd V + V * Dd (S ^ 2)) * T := by
  rw [q]; simp; ring

/-- Mathar's recurrence for the coefficients of the g.f. (the former edition's theorem; the
proof is the one on main). -/
theorem pa_rec : ∀ n : ℕ, 7 ≤ n →
    ((n : ℚ) + 2) * pa n + ((n : ℚ) + 2) * pa (n - 1) + (-9 * (n : ℚ) + 6) * pa (n - 2)
      + (-7 * (n : ℚ) + 13) * pa (n - 3) + (4 * (n : ℚ) - 13) * pa (n - 4)
      + (-6 * (n : ℚ) + 30) * pa (n - 5) + ((n : ℚ) - 7) * pa (n - 6)
      + (3 * (n : ℚ) - 24) * pa (n - 7) = 0 := by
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
      -C 4 * Dd A - C 4 * Dd A * X + C 36 * Dd A * X ^ 2 + C 28 * Dd A * X ^ 3 - C 16 * Dd A * X ^ 4
        + C 24 * Dd A * X ^ 5 - C 4 * Dd A * X ^ 6 - C 12 * Dd A * X ^ 7 - C 4 * A - C 24 * A * X
        - C 24 * A * X ^ 2 + C 20 * A * X ^ 3 - C 48 * A * X ^ 4 + C 12 * A * X ^ 5
        + C 36 * A * X ^ 6 =
      -C 8 * X - C 24 * X ^ 2 + C 16 * X ^ 4 + C 48 * X ^ 5 := by
    have h := ode S (-1)
      (A * (2) - (1 - X + X ^ 3))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination (1 + 3 * X) * h
  have c := congrArg (coeff (k + 8)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination -1 / 4 * c

end OMA.P_oeis_a114584_c2

open OMA.P_oeis_a114584_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a114584_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact pa_rec n hn
