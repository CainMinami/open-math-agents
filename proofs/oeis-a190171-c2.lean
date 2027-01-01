import OMAStatements.S_oeis_a190171_c2
import Mathlib

namespace OMA.P_oeis_a190171_c2

open OMA.S_oeis_a190171_c2 PowerSeries

/-- Paths from height `h` counted by the entry. -/
def W (h : ℕ) (p : List Step) : Prop := IsMotzkin h p ∧ NoPeak p ∧ NoUHD0 h p

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsMotzkin, NoPeak, NoUHD0]

lemma W_H (h : ℕ) (p : List Step) : W h (Step.H :: p) ↔ W h p := by
  simp [W, IsMotzkin, NoPeak, NoUHD0]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsMotzkin]

lemma W_D (h : ℕ) (p : List Step) : W (h + 1) (Step.D :: p) ↔ W h p := by
  simp [W, IsMotzkin, NoPeak, NoUHD0]

lemma W_U1 (h : ℕ) : ¬ W h [Step.U] := by simp [W, IsMotzkin]

lemma W_UD (h : ℕ) (r : List Step) : ¬ W h (Step.U :: Step.D :: r) := by simp [W, NoPeak]

lemma W_UU (h : ℕ) (r : List Step) : W h (Step.U :: Step.U :: r) ↔ W (h + 1) (Step.U :: r) := by
  rcases h with _ | h <;> simp [W, IsMotzkin, NoPeak, NoUHD0]

lemma W_UH (h : ℕ) (r : List Step) : W (h + 1) (Step.U :: Step.H :: r) ↔ W (h + 2) r := by
  simp [W, IsMotzkin, NoPeak, NoUHD0]

lemma W_0UH1 : ¬ W 0 [Step.U, Step.H] := by simp [W, IsMotzkin]

lemma W_0UHU (r : List Step) : W 0 (Step.U :: Step.H :: Step.U :: r) ↔ W 1 (Step.U :: r) := by
  simp [W, IsMotzkin, NoPeak, NoUHD0]

lemma W_0UHH (r : List Step) : W 0 (Step.U :: Step.H :: Step.H :: r) ↔ W 1 r := by
  simp [W, IsMotzkin, NoPeak, NoUHD0]

lemma W_0UHD (r : List Step) : ¬ W 0 (Step.U :: Step.H :: Step.D :: r) := by
  simp [W, NoUHD0]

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
/-- Those that, after U H, are counted from height 0. -/
noncomputable def gY (m : ℕ) : ℕ :=
  (ws m).countP (fun p => decide (W 0 (Step.U :: Step.H :: p)))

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

lemma gU_succ0 (m : ℕ) : gU (m + 1) 0 = gU m 1 + gY m := by
  classical
  simp [gU, gY, ws, List.countP_append, List.countP_map, Function.comp_def, W_UU, W_UD]

lemma gU_succ (m h : ℕ) : gU (m + 1) (h + 1) = gU m (h + 2) + g m (h + 2) := by
  classical
  simp [g, gU, ws, List.countP_append, List.countP_map, Function.comp_def, W_UU, W_UH, W_UD]

lemma gY_zero : gY 0 = 0 := by
  classical
  simp [gY, ws, W_0UH1]

lemma gY_succ (m : ℕ) : gY (m + 1) = gU m 1 + g m 1 := by
  classical
  simp [g, gU, gY, ws, List.countP_append, List.countP_map, Function.comp_def, W_0UHU, W_0UHH,
    W_0UHD]

/-- The generating functions by length. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g m h : ℚ)
noncomputable def V (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (gU m h : ℚ)
noncomputable def Y : ℚ⟦X⟧ := PowerSeries.mk fun m => (gY m : ℚ)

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

lemma V_zero : V 0 = X * (V 1 + Y) := by
  ext n
  rcases n with _ | m
  · simp [V, gU_zero]
  · rw [coeff_succ_X_mul]
    simp only [V, Y, coeff_mk, map_add]
    rw [gU_succ0]
    push_cast; ring

lemma V_succ (h : ℕ) : V (h + 1) = X * (V (h + 2) + Φ (h + 2)) := by
  ext n
  rcases n with _ | m
  · simp [V, gU_zero]
  · rw [coeff_succ_X_mul]
    simp only [Φ, V, coeff_mk, map_add]
    rw [gU_succ]
    push_cast; ring

lemma Y_eq : Y = X * (V 1 + Φ 1) := by
  ext n
  rcases n with _ | m
  · simp [Y, gY_zero]
  · rw [coeff_succ_X_mul]
    simp only [Φ, V, Y, coeff_mk, map_add]
    rw [gY_succ]
    push_cast; ring

lemma uniq (D DV : ℕ → ℚ⟦X⟧) (DY : ℚ⟦X⟧) (h0 : D 0 = X * (DV 0 + D 0))
    (hs : ∀ h, D (h + 1) = X * (DV (h + 1) + D (h + 1) + D h))
    (hV0 : DV 0 = X * (DV 1 + DY))
    (hVs : ∀ h, DV (h + 1) = X * (DV (h + 2) + D (h + 2)))
    (hY : DY = X * (DV 1 + D 1)) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, (∀ h, X ^ n ∣ D h ∧ X ^ n ∣ DV h) ∧ X ^ n ∣ DY := by
    intro n
    induction n with
    | zero => exact ⟨fun h => ⟨by simp, by simp⟩, by simp⟩
    | succ n ih =>
      obtain ⟨ih, ihY⟩ := ih
      have xs : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X * Y := fun Y hY => by
        rw [pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ hY
      refine ⟨fun h => ⟨?_, ?_⟩, ?_⟩
      · rcases h with _ | h
        · rw [h0]; exact xs _ (dvd_add (ih 0).2 (ih 0).1)
        · rw [hs h]
          exact xs _ (dvd_add (dvd_add (ih (h + 1)).2 (ih (h + 1)).1) (ih h).1)
      · rcases h with _ | h
        · rw [hV0]; exact xs _ (dvd_add (ih 1).2 ihY)
        · rw [hVs h]; exact xs _ (dvd_add (ih (h + 2)).2 (ih (h + 2)).1)
      · rw [hY]; exact xs _ (dvd_add (ih 1).2 (ih 1).1)
  intro h
  ext n
  have := (X_pow_dvd_iff.1 ((hd (n + 1)).1 h).1) n (by omega)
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

/-- The numerator 1 - x + x^2 - S divided by x^2. -/
noncomputable def M : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff (n + 2) (1 - X + X ^ 2 - S)

lemma X2M : X ^ 2 * M = 1 - X + X ^ 2 - S := by
  ext n
  rcases n with _ | _ | n
  · simp [S_const]
  · simp [S_one, coeff_X_pow_mul', coeff_X_pow, coeff_X]
  · simp [coeff_X_pow_mul', M]

/-- The series of the peakless Motzkin paths. -/
noncomputable def P : ℚ⟦X⟧ := M * (2 : ℚ⟦X⟧)⁻¹

lemma hQ : (2 : ℚ⟦X⟧) * (2 : ℚ⟦X⟧)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat C])

lemma PQ : P * 2 = M := by
  unfold P
  linear_combination M * hQ

lemma S_eq : S = (1 - X + X ^ 2) - 2 * X ^ 2 * P := by
  linear_combination X2M + X ^ 2 * PQ

lemma Pq : X ^ 2 * P ^ 2 - (1 - X + X ^ 2) * P + 1 = 0 := by
  have h4 : (4 * X ^ 2) * (X ^ 2 * P ^ 2 - (1 - X + X ^ 2) * P + 1) = 0 := by
    have hs := S_sq
    rw [S_eq, R] at hs
    linear_combination hs
  rcases mul_eq_zero.1 h4 with h' | h'
  · exfalso
    have := congrArg (coeff 2) h'
    simp [← map_ofNat C, coeff_X_pow] at this
  · exact h'

/-- The denominator of the solution. -/
noncomputable def den : ℚ⟦X⟧ := 1 - X + X ^ 2 + X ^ 3 - X ^ 2 * P

/-- The series of the paths from height 0. -/
noncomputable def F : ℚ⟦X⟧ := den⁻¹

lemma hd : (1 - X + X ^ 2 + X ^ 3 - X ^ 2 * P) * F = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

/-- The candidate solution. -/
noncomputable def Ψ (h : ℕ) : ℚ⟦X⟧ := X ^ h * P ^ h * F
noncomputable def ΨV : ℕ → ℚ⟦X⟧
  | 0 => F * (X * P - X - X ^ 2)
  | (h + 1) => X ^ (h + 2) * P ^ (h + 1) * F * (P - 1)
noncomputable def ΨY : ℚ⟦X⟧ := F * (X * P - X)

lemma Φ_eq_Ψ (h : ℕ) : Φ h = Ψ h := by
  have := uniq (fun h => Φ h - Ψ h) (fun h => V h - ΨV h) (Y - ΨY)
    (by
      have e1 := Φ_zero
      have e2 : Ψ 0 = 1 + X * (ΨV 0 + Ψ 0) := by
        simp only [Ψ, ΨV]
        linear_combination hd
      linear_combination e1 - e2)
    (fun h => by
      have e1 := Φ_succ h
      have e2 : Ψ (h + 1) = X * (ΨV (h + 1) + Ψ (h + 1) + Ψ h) := by
        simp only [Ψ, ΨV]
        linear_combination (-(X ^ (h + 1) * P ^ h * F)) * Pq
      linear_combination e1 - e2)
    (by
      have e1 := V_zero
      have e2 : ΨV 0 = X * (ΨV 1 + ΨY) := by
        simp only [ΨV, ΨY]
        linear_combination (-(X * F)) * Pq
      linear_combination e1 - e2)
    (fun h => by
      have e1 := V_succ h
      have e2 : ΨV (h + 1) = X * (ΨV (h + 2) + Ψ (h + 2)) := by
        simp only [Ψ, ΨV]
        linear_combination (-(X ^ (h + 2) * P ^ (h + 1) * F)) * Pq
      linear_combination e1 - e2)
    (by
      have e1 := Y_eq
      have e2 : ΨY = X * (ΨV 1 + Ψ 1) := by
        simp only [Ψ, ΨV, ΨY]
        linear_combination (-(X * F)) * Pq
      linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

lemma hE : (1 - X + X ^ 2 + 2 * X ^ 3 + S : ℚ⟦X⟧) *
    (1 - X + X ^ 2 + 2 * X ^ 3 + S : ℚ⟦X⟧)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [S_const, ← map_ofNat C])

lemma G_eq : G = F := by
  unfold G
  linear_combination (-2 * (1 - X + X ^ 2 + 2 * X ^ 3 + S : ℚ⟦X⟧)⁻¹) * hd + F * hE +
    (-((1 - X + X ^ 2 + 2 * X ^ 3 + S : ℚ⟦X⟧)⁻¹ * F)) * S_eq

lemma a_eq_g (n : ℕ) : a n = g n 0 := by
  classical
  let L := (ws n).filter (fun p => decide (W 0 p))
  have e : {p : List Step // p.length = n ∧ IsMotzkin 0 p ∧ NoPeak p ∧ NoUHD0 0 p} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq]
      rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), g, List.countP_eq_length_filter]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff n G := by
  have h := congrArg (coeff n) (Φ_eq_Ψ 0)
  simp only [Φ, Ψ, coeff_mk, pow_zero, one_mul] at h
  rw [a_eq_g, h, G_eq]

/-- The former edition's theorem, with the proof on main. -/
theorem former : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 →
    coeff 0 S = 1 →
    (1 - X + X ^ 2 + 2 * X ^ 3 + S) * G = 2 →
    ∀ n : ℕ, 8 ≤ n →
      (2 + (n : ℚ)) * coeff n G + (1 - (n : ℚ)) * coeff (n - 1) G +
        (-2 - 4 * (n : ℚ)) * coeff (n - 2) G + (9) * coeff (n - 3) G +
        (1 - (n : ℚ)) * coeff (n - 4) G + (-9) * coeff (n - 5) G +
        (10 - 4 * (n : ℚ)) * coeff (n - 6) G + (1 - (n : ℚ)) * coeff (n - 7) G +
        (-4 + (n : ℚ)) * coeff (n - 8) G = 0 := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hD : (4*X^2 + 4*X^3 - 4*X^4 + 4*X^5 + 4*X^6)*G = 2 - 2*X + 2*X^2 + 4*X^3 - 2*S := by
    linear_combination (1 - X + X^2 + 2*X^3 - S)*h2 + G*h1
  have e1 := congr(d⁄dX ℚ $h1)
  have e2 := congr(d⁄dX ℚ $hD)
  simp [← map_ofNat C] at e1 e2
  simp only [map_ofNat] at e1 e2
  have h : d⁄dX ℚ G * (X - X^2 - 4*X^3 - X^5 - 4*X^7 - X^8 + X^9) + G * (2 - 10*X^2 + 9*X^3 - 3*X^4 - 9*X^5 - 14*X^6 - 6*X^7 + 4*X^8) = 2 + 3*X - 7*X^2 - 2*X^3 - 3*X^4 + X^5 :=
    mul_left_cancel₀ (show X*(-16) ≠ 0 from mul_ne_zero X_ne_zero (by simp [← map_ofNat C])) (by linear_combination (-4 + 8*X + 4*X^2 + 8*X^3 - 4*X^4)*e2 - (4 + 4*X + 12*X^2 - 8*X^3)*hD + 4*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+8)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith

end OMA.P_oeis_a190171_c2

open OMA.P_oeis_a190171_c2 OMA.S_oeis_a190171_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a190171_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  have h2 : (1 - X + X ^ 2 + 2 * X ^ 3 + S) * G = 2 := by
    unfold G
    linear_combination 2 * hE
  have h1 : S ^ 2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 := by rw [S_sq, R]
  have h0 : coeff 0 S = 1 := by simpa using S_const
  simp only [a_eq_coeff]
  exact former S G h1 h0 h2 n hn
