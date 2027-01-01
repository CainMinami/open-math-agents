import OMAStatements.S_oeis_a191786_c2
import Mathlib

namespace OMA.P_oeis_a191786_c2

open OMA.S_oeis_a191786_c2 PowerSeries

/-- Left factors from height `h` counted by the entry. -/
def W (h : ℕ) (p : List Step) : Prop := IsLeftFactor h p ∧ NoUUU p

lemma W_nil (h : ℕ) : W h [] := by simp [W, IsLeftFactor, NoUUU]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsLeftFactor]

lemma W_D (h : ℕ) (p : List Step) : W (h + 1) (Step.D :: p) ↔ W h p := by
  simp [W, IsLeftFactor, NoUUU]

lemma W_U1 (h : ℕ) : W h [Step.U] := by simp [W, IsLeftFactor, NoUUU]

lemma W_UD (h : ℕ) (r : List Step) : W h (Step.U :: Step.D :: r) ↔ W h r := by
  simp [W, IsLeftFactor, NoUUU]

lemma W_UU1 (h : ℕ) : W h [Step.U, Step.U] := by simp [W, IsLeftFactor, NoUUU]

lemma W_UUD (h : ℕ) (r : List Step) : W h (Step.U :: Step.U :: Step.D :: r) ↔ W (h + 1) r := by
  simp [W, IsLeftFactor, NoUUU]

lemma W_UUU (h : ℕ) (r : List Step) : ¬ W h (Step.U :: Step.U :: Step.U :: r) := by
  simp [W, NoUUU]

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
/-- Those that, after a U step from height `h`, are counted. -/
noncomputable def gU (L h : ℕ) : ℕ := (ws L).countP (fun p => decide (W h (Step.U :: p)))

open Classical in
/-- Those that, after two U steps from height `h`, are counted. -/
noncomputable def gY (L h : ℕ) : ℕ :=
  (ws L).countP (fun p => decide (W h (Step.U :: Step.U :: p)))

lemma g_zero (h : ℕ) : g 0 h = 1 := by
  classical
  simp [g, ws, W_nil]

lemma g_succ0 (L : ℕ) : g (L + 1) 0 = gU L 0 := by
  classical
  simp [g, gU, ws, List.countP_append, List.countP_map, Function.comp_def, W_D0]

lemma g_succ (L h : ℕ) : g (L + 1) (h + 1) = gU L (h + 1) + g L h := by
  classical
  simp only [g, gU, ws, List.countP_append, List.countP_map, Function.comp_def, W_D]

lemma gU_zero (h : ℕ) : gU 0 h = 1 := by
  classical
  simp [gU, ws, W_U1]

lemma gU_succ (L h : ℕ) : gU (L + 1) h = gY L h + g L h := by
  classical
  simp only [g, gU, gY, ws, List.countP_append, List.countP_map, Function.comp_def, W_UD]

lemma gY_zero (h : ℕ) : gY 0 h = 1 := by
  classical
  simp [gY, ws, W_UU1]

lemma gY_succ (L h : ℕ) : gY (L + 1) h = g L (h + 1) := by
  classical
  simp [g, gY, ws, List.countP_append, List.countP_map, Function.comp_def, W_UUD, W_UUU]

/-- The generating functions by length. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g m h : ℚ)
noncomputable def V (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (gU m h : ℚ)
noncomputable def Y (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (gY m h : ℚ)

lemma Φ_zero : Φ 0 = 1 + X * V 0 := by
  ext n
  rcases n with _ | m
  · simp [Φ, g_zero]
  · rw [map_add, coeff_succ_X_mul]
    simp only [Φ, V, coeff_mk, coeff_one, if_neg (show m + 1 ≠ 0 by omega), zero_add]
    rw [g_succ0]

lemma Φ_succ (h : ℕ) : Φ (h + 1) = 1 + X * (V (h + 1) + Φ h) := by
  ext n
  rcases n with _ | m
  · simp [Φ, g_zero]
  · rw [map_add, coeff_succ_X_mul]
    simp only [Φ, V, coeff_mk, coeff_one, if_neg (show m + 1 ≠ 0 by omega), zero_add, map_add]
    rw [g_succ]
    push_cast; ring

lemma V_rec (h : ℕ) : V h = 1 + X * (Y h + Φ h) := by
  ext n
  rcases n with _ | m
  · simp [V, gU_zero]
  · rw [map_add, coeff_succ_X_mul]
    simp only [Φ, V, Y, coeff_mk, coeff_one, if_neg (show m + 1 ≠ 0 by omega), zero_add, map_add]
    rw [gU_succ]
    push_cast; ring

lemma Y_rec (h : ℕ) : Y h = 1 + X * Φ (h + 1) := by
  ext n
  rcases n with _ | m
  · simp [Y, gY_zero]
  · rw [map_add, coeff_succ_X_mul]
    simp only [Φ, Y, coeff_mk, coeff_one, if_neg (show m + 1 ≠ 0 by omega), zero_add]
    rw [gY_succ]

lemma uniq (D DV DY : ℕ → ℚ⟦X⟧) (h0 : D 0 = X * DV 0)
    (hs : ∀ h, D (h + 1) = X * (DV (h + 1) + D h))
    (hV : ∀ h, DV h = X * (DY h + D h))
    (hY : ∀ h, DY h = X * D (h + 1)) :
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
        · rw [h0]; exact xs _ (ih 0).2.1
        · rw [hs h]; exact xs _ (dvd_add (ih (h + 1)).2.1 (ih h).1)
      · rw [hV h]; exact xs _ (dvd_add (ih h).2.2 (ih h).1)
      · rw [hY h]; exact xs _ (ih (h + 1)).1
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

lemma S_one : coeff 1 S = 0 := by
  have h := congrArg (coeff 1) S_sq
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, R, coeff_X_pow, S_const, ← map_ofNat C] at h
  linarith

lemma S_two : coeff 2 S = -1 := by
  have h := congrArg (coeff 2) S_sq
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, R, coeff_X_pow, S_const, S_one, ← map_ofNat C] at h
  linarith

/-- The root (1 - x^2 - S)/(2x^3) of x^3 t^2 - (1 - x^2) t + x. -/
noncomputable def lam : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 3) (PowerSeries.C (1 / 2 : ℚ) * (1 - X ^ 2 - S))

lemma X3_lam : X ^ 3 * lam = PowerSeries.C (1 / 2 : ℚ) * (1 - X ^ 2 - S) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp [S_const]
  · simp [coeff_X_pow_mul', S_one, coeff_X_pow]
  · simp [coeff_X_pow_mul', S_two, coeff_X_pow]
  · simp [coeff_X_pow_mul', lam]

lemma S_eq : S = 1 - X ^ 2 - 2 * (X ^ 3 * lam) := by
  rw [X3_lam, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma lam_quad : X ^ 3 * lam ^ 2 - (1 - X ^ 2) * lam + X = 0 := by
  have h := S_sq
  rw [S_eq, R] at h
  have h4 : X ^ 3 * (4 * (X ^ 3 * lam ^ 2 - (1 - X ^ 2) * lam + X)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 h4 with h' | h'
  · exact absurd h' (pow_ne_zero _ X_ne_zero)
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' (by
        intro e
        have := congrArg constantCoeff e
        rw [← map_ofNat PowerSeries.C 4, constantCoeff_C, map_zero] at this
        norm_num at this)
    · exact h''

/-- The constant solution. -/
noncomputable def A : ℚ⟦X⟧ := (1 + X + X ^ 2) * (1 - X - X ^ 2 - X ^ 3 : ℚ⟦X⟧)⁻¹

lemma hA : A * (1 - X - X ^ 2 - X ^ 3) = 1 + X + X ^ 2 := by
  unfold A
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]

noncomputable def D3 : ℚ⟦X⟧ := 1 - X ^ 2 - X ^ 3 * lam

lemma D3_ne : D3 ≠ 0 := by
  intro e
  have := congrArg constantCoeff e
  simp [D3] at this

noncomputable def B : ℚ⟦X⟧ := -(X * A) * D3⁻¹

lemma hB : B * D3 = -(X * A) := by
  unfold B
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [D3]), mul_one]

/-- The candidate solution. -/
noncomputable def Ψ (h : ℕ) : ℚ⟦X⟧ := A + B * lam ^ h
noncomputable def ΨY (h : ℕ) : ℚ⟦X⟧ := 1 + X * Ψ (h + 1)
noncomputable def ΨV (h : ℕ) : ℚ⟦X⟧ := 1 + X * (ΨY h + Ψ h)

lemma Φ_eq_Ψ (h : ℕ) : Φ h = Ψ h := by
  have := uniq (fun h => Φ h - Ψ h) (fun h => V h - ΨV h) (fun h => Y h - ΨY h)
    (by
      have e1 := Φ_zero
      have e2 : Ψ 0 = 1 + X * ΨV 0 := by
        have h1 := hB
        have h2 := hA
        simp only [ΨV, ΨY, Ψ, pow_zero, mul_one, zero_add, pow_one]
        unfold D3 at h1
        linear_combination h1 + h2
      linear_combination e1 - e2)
    (fun h => by
      have e1 := Φ_succ h
      have e2 : Ψ (h + 1) = 1 + X * (ΨV (h + 1) + Ψ h) := by
        have h2 := hA
        have q := lam_quad
        simp only [ΨV, ΨY, Ψ]
        linear_combination h2 + (-(B * lam ^ h)) * q
      linear_combination e1 - e2)
    (fun h => by
      have e1 := V_rec h
      simp only [ΨV]
      linear_combination e1)
    (fun h => by
      have e1 := Y_rec h
      simp only [ΨY]
      linear_combination e1)
  exact sub_eq_zero.1 (this h)

lemma G_eq : G = X ^ 3 * (A + B) := by
  have hQ : (2 - 2 * X - 2 * X ^ 2 - 2 * X ^ 3 : ℚ⟦X⟧) *
      (2 - 2 * X - 2 * X ^ 2 - 2 * X ^ 3 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have hL : lam * D3 = X := by
    unfold D3
    linear_combination (-1 : ℚ⟦X⟧) * lam_quad
  have key : B * (1 - X - X ^ 2 - X ^ 3) = -(lam * (1 + X + X ^ 2)) := by
    apply mul_right_cancel₀ D3_ne
    linear_combination (1 - X - X ^ 2 - X ^ 3) * hB - X * hA + (1 + X + X ^ 2) * hL
  have num : X ^ 3 * (A + B) * (2 - 2 * X - 2 * X ^ 2 - 2 * X ^ 3) =
      -1 - X + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + (1 + X + X ^ 2) * S := by
    rw [S_eq]
    linear_combination 2 * X ^ 3 * hA + 2 * X ^ 3 * key
  rw [G, ← num, mul_assoc, hQ, mul_one]

lemma a_eq_g (n : ℕ) : a n = g n 0 := by
  classical
  let L := (ws n).filter (fun p => decide (W 0 p))
  have e : {p : List Step // p.length = n ∧ IsLeftFactor 0 p ∧ NoUUU p} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq]
      rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), g, List.countP_eq_length_filter]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 3) G := by
  have h := congrArg (coeff n) (Φ_eq_Ψ 0)
  simp only [Φ, Ψ, coeff_mk, pow_zero, mul_one] at h
  rw [a_eq_g, h, G_eq, coeff_X_pow_mul]

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 3) G

noncomputable abbrev Dd := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * Dd T = (2 * S ^ 2 * Dd V + V * Dd (S ^ 2)) * T := by
  rw [q]; simp; ring

/-- Mathar's recurrence for the coefficients of the g.f. (the former edition's theorem; the
proof is the one on main). -/
theorem pa_rec : ∀ n : ℕ, 8 ≤ n →
    (-13 * (n : ℚ) ^ 2 + 31 * (n : ℚ) + 210) * pa n
      + (-13 * (n : ℚ) ^ 2 + 19 * (n : ℚ) - 102) * pa (n - 1)
      + (65 * (n : ℚ) ^ 2 - 221 * (n : ℚ) - 516) * pa (n - 2)
      + (65 * (n : ℚ) ^ 2 - 197 * (n : ℚ) + 288) * pa (n - 3)
      + (-13 * (n : ℚ) ^ 2 + 19 * (n : ℚ) + 582) * pa (n - 4)
      + (-39 * (n : ℚ) ^ 2 + 105 * (n : ℚ) - 210) * pa (n - 5)
      + (-169 * (n : ℚ) ^ 2 + 1201 * (n : ℚ) - 2208) * pa (n - 6)
      + (-117 * (n : ℚ) ^ 2 + 945 * (n : ℚ) - 1800) * pa (n - 7)
      + (-78 * (n : ℚ) ^ 2 + 618 * (n : ℚ) - 900) * pa (n - 8) = 0 := by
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
      -C 52 * Dd (Dd A) * X - C 52 * Dd (Dd A) * X ^ 2 + C 260 * Dd (Dd A) * X ^ 3
        + C 260 * Dd (Dd A) * X ^ 4 - C 52 * Dd (Dd A) * X ^ 5 - C 156 * Dd (Dd A) * X ^ 6
        - C 676 * Dd (Dd A) * X ^ 7 - C 468 * Dd (Dd A) * X ^ 8 - C 312 * Dd (Dd A) * X ^ 9
        + C 384 * Dd A + C 232 * Dd A * X - C 1144 * Dd A * X ^ 2 - C 528 * Dd A * X ^ 3
        - C 80 * Dd A * X ^ 4 - C 360 * Dd A * X ^ 5 + C 72 * Dd A * X ^ 6 - C 432 * Dd A * X ^ 7
        - C 960 * Dd A * X ^ 8 - C 768 * A - C 920 * A * X + C 1152 * A * X ^ 2
        + C 2352 * A * X ^ 3 - C 624 * A * X ^ 4 - C 504 * A * X ^ 5 + C 432 * A * X ^ 6
        + C 960 * A * X ^ 7 =
      C 840 * X ^ 2 + C 528 * X ^ 3 - C 1496 * X ^ 4 - C 1056 * X ^ 5 + C 1224 * X ^ 6
        + C 1712 * X ^ 7 + C 1368 * X ^ 8 + C 1584 * X ^ 9 := by
    refine mul_left_cancel₀ (a := (1 + X + X ^ 2 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp)) ?_
    have h := ode S (1 + X + X ^ 2)
      (A * (2 - 2 * X - 2 * X ^ 2 - 2 * X ^ 3) - (-1 - X + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg Dd h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-13 * X - 26 * X ^ 2) * h2 + (96 + 128 * X) * h
  have c := congrArg (coeff (k + 10)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c

end OMA.P_oeis_a191786_c2

open OMA.P_oeis_a191786_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a191786_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact pa_rec n hn
