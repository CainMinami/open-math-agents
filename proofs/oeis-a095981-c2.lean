import OMAStatements.S_oeis_a095981_c2
import Mathlib

namespace OMA.P_oeis_a095981_c2

open OMA.S_oeis_a095981_c2 PowerSeries

/-- Paths from height `h`, with no plateau after a U step. -/
def W (h : ℕ) (p : List Step) : Prop := IsMotzkin h p ∧ NoPlat 0 p

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsMotzkin, NoPlat]

lemma W_H (h : ℕ) (p : List Step) : W h (Step.H :: p) ↔ W h p := by
  simp [W, IsMotzkin, NoPlat]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsMotzkin]

lemma W_D (h : ℕ) (p : List Step) : W (h + 1) (Step.D :: p) ↔ W h p := by
  simp [W, IsMotzkin, NoPlat]

lemma W_U1 (h : ℕ) : ¬ W h [Step.U] := by simp [W, IsMotzkin]

lemma W_UU (h : ℕ) (r : List Step) : W h (Step.U :: Step.U :: r) ↔ W (h + 1) (Step.U :: r) := by
  simp [W, IsMotzkin, NoPlat]

lemma W_UD (h : ℕ) (r : List Step) : W h (Step.U :: Step.D :: r) ↔ W h r := by
  simp [W, IsMotzkin, NoPlat]

lemma W_UH1 (h : ℕ) : ¬ W h [Step.U, Step.H] := by simp [W, IsMotzkin]

lemma W_UHU (h : ℕ) (r : List Step) :
    W h (Step.U :: Step.H :: Step.U :: r) ↔ W (h + 1) (Step.U :: r) := by
  simp [W, IsMotzkin, NoPlat]

lemma W_UHH (h : ℕ) (r : List Step) :
    W h (Step.U :: Step.H :: Step.H :: r) ↔ W h (Step.U :: Step.H :: r) := by
  simp [W, IsMotzkin, NoPlat]

lemma W_UHD (h : ℕ) (r : List Step) : ¬ W h (Step.U :: Step.H :: Step.D :: r) := by
  simp [W, NoPlat]

lemma W_flat : ∀ n : ℕ, W 0 (List.replicate n Step.H)
  | 0 => by simp [W, IsMotzkin, NoPlat]
  | (n + 1) => by
    rw [List.replicate_succ, W_H]
    exact W_flat n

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
noncomputable def gP (m h : ℕ) : ℕ :=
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

lemma gU_succ (m h : ℕ) : gU (m + 1) h = gU m (h + 1) + gP m h + g m h := by
  classical
  simp only [g, gU, gP, ws, List.countP_append, List.countP_map, Function.comp_def, W_UU, W_UD]

lemma gP_zero (h : ℕ) : gP 0 h = 0 := by
  classical
  simp [gP, ws, W_UH1]

lemma gP_succ (m h : ℕ) : gP (m + 1) h = gU m (h + 1) + gP m h := by
  classical
  simp [gU, gP, ws, List.countP_append, List.countP_map, Function.comp_def, W_UHU, W_UHH,
    W_UHD]

/-- The generating functions by length. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g m h : ℚ)
noncomputable def V (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (gU m h : ℚ)
noncomputable def Pp (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (gP m h : ℚ)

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

lemma V_rec (h : ℕ) : V h = X * (V (h + 1) + Pp h + Φ h) := by
  ext n
  rcases n with _ | m
  · simp [V, gU_zero]
  · rw [coeff_succ_X_mul]
    simp only [Φ, V, Pp, coeff_mk, map_add]
    rw [gU_succ]
    push_cast; ring

lemma P_rec (h : ℕ) : Pp h = X * (V (h + 1) + Pp h) := by
  ext n
  rcases n with _ | m
  · simp [Pp, gP_zero]
  · rw [coeff_succ_X_mul]
    simp only [V, Pp, coeff_mk, map_add]
    rw [gP_succ]
    push_cast; ring

lemma uniq (D DV DP : ℕ → ℚ⟦X⟧) (h0 : D 0 = X * (DV 0 + D 0))
    (hs : ∀ h, D (h + 1) = X * (DV (h + 1) + D (h + 1) + D h))
    (hV : ∀ h, DV h = X * (DV (h + 1) + DP h + D h))
    (hP : ∀ h, DP h = X * (DV (h + 1) + DP h)) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h ∧ X ^ n ∣ DV h ∧ X ^ n ∣ DP h := by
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
      · rw [hP h]; exact xs _ (dvd_add (ih (h + 1)).2.1 (ih h).2.2)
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

lemma S_one : coeff 1 S = -2 := by
  have h := congrArg (coeff 1) S_sq
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, R, coeff_X_pow, S_const, ← map_ofNat C] at h
  linarith

/-- The numerator 1 - 2x + x^2 + x^3 - S divided by x^2. -/
noncomputable def M : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 2) (1 - 2 * X + X ^ 2 + X ^ 3 - S)

lemma X2M : X ^ 2 * M = 1 - 2 * X + X ^ 2 + X ^ 3 - S := by
  ext n
  rcases n with _ | _ | n
  · simp [S_const]
  · simp [S_one, coeff_X_pow_mul', coeff_X_pow, ← map_ofNat C]
  · simp [coeff_X_pow_mul', M]

/-- The series of the paths from height 0 with no plateau after a U step. -/
noncomputable def f : ℚ⟦X⟧ := M * (2 - 2 * X : ℚ⟦X⟧)⁻¹

lemma hQ : (2 - 2 * X : ℚ⟦X⟧) * (2 - 2 * X : ℚ⟦X⟧)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat C])

lemma fQ : f * (2 - 2 * X) = M := by
  unfold f
  linear_combination M * hQ

lemma S_eq : S = (1 - 2 * X + X ^ 2 + X ^ 3) - 2 * X ^ 2 * (1 - X) * f := by
  linear_combination X2M + X ^ 2 * fQ

lemma hq : X ^ 2 * (1 - X) * f ^ 2 - (1 - 2 * X + X ^ 2 + X ^ 3) * f + (1 - X) = 0 := by
  have h4 : (4 * X ^ 2 * (1 - X)) *
      (X ^ 2 * (1 - X) * f ^ 2 - (1 - 2 * X + X ^ 2 + X ^ 3) * f + (1 - X)) = 0 := by
    have hs := S_sq
    rw [S_eq, R] at hs
    linear_combination hs
  rcases mul_eq_zero.1 h4 with h' | h'
  · exfalso
    have := congrArg (coeff 2) h'
    simp [← map_ofNat C, coeff_X_pow, mul_sub, mul_assoc] at this
  · exact h'

/-- The inverse of 1 - x - x^2 f. -/
noncomputable def Z : ℚ⟦X⟧ := (1 - X - X ^ 2 * f)⁻¹

lemma hZ : Z * (1 - X - X ^ 2 * f) = 1 := PowerSeries.inv_mul_cancel _ (by simp)

/-- The candidate solution. -/
noncomputable def Ψ (h : ℕ) : ℚ⟦X⟧ := X ^ h * f ^ (h + 1)
noncomputable def ΨV (h : ℕ) : ℚ⟦X⟧ := (1 - X) * Z * X ^ (h + 1) * f ^ (h + 1)
noncomputable def ΨP (h : ℕ) : ℚ⟦X⟧ := Z * X ^ (h + 3) * f ^ (h + 2)

lemma Φ_eq_Ψ (h : ℕ) : Φ h = Ψ h := by
  have := uniq (fun h => Φ h - Ψ h) (fun h => V h - ΨV h) (fun h => Pp h - ΨP h)
    (by
      have e1 := Φ_zero
      have e2 : Ψ 0 = 1 + X * (ΨV 0 + Ψ 0) := by
        simp only [Ψ, ΨV]
        linear_combination (-Z) * hq + (X * f - f + 1) * hZ
      linear_combination e1 - e2)
    (fun h => by
      have e1 := Φ_succ h
      have e2 : Ψ (h + 1) = X * (ΨV (h + 1) + Ψ (h + 1) + Ψ h) := by
        simp only [Ψ, ΨV]
        linear_combination (-(Z * X ^ (h + 1) * f ^ (h + 1))) * hq +
          (X ^ (h + 1) * f ^ (h + 1) * (X * f - f + 1)) * hZ
      linear_combination e1 - e2)
    (fun h => by
      have e1 := V_rec h
      have e2 : ΨV h = X * (ΨV (h + 1) + ΨP h + Ψ h) := by
        simp only [Ψ, ΨV, ΨP]
        linear_combination (X ^ (h + 1) * f ^ (h + 1)) * hZ
      linear_combination e1 - e2)
    (fun h => by
      have e1 := P_rec h
      have e2 : ΨP h = X * (ΨV (h + 1) + ΨP h) := by
        simp only [ΨV, ΨP]
        ring
      linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

/-- The inverse of 1 - x. -/
noncomputable def J : ℚ⟦X⟧ := (1 - X)⁻¹

lemma hJ : (1 - X) * J = 1 := PowerSeries.mul_inv_cancel _ (by simp)

lemma X2fJ : X ^ 2 * (f - J) = G := by
  have hX := X2M
  unfold f G
  linear_combination (2 - 2 * X : ℚ⟦X⟧)⁻¹ * hX + (-2 * X ^ 2 * (2 - 2 * X : ℚ⟦X⟧)⁻¹) * hJ +
    X ^ 2 * J * hQ

lemma card_eq (n : ℕ) : a n + 1 = g n 0 := by
  classical
  let L := ((ws n).filter (fun p => decide (W 0 p))).toFinset
  have hm : List.replicate n Step.H ∈ L := by
    simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq]
    exact ⟨List.length_replicate, W_flat n⟩
  have e : {p : List Step //
      p.length = n ∧ IsMotzkin 0 p ∧ NoPlat 0 p ∧ ¬ ∀ s ∈ p, s = Step.H} ≃
      {p // p ∈ L.erase (List.replicate n Step.H)} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, Finset.mem_erase, List.mem_toFinset, List.mem_filter, mem_ws,
        decide_eq_true_eq, ne_eq, List.eq_replicate_iff]
      unfold W
      tauto)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_erase_add_one hm, List.toFinset_card_of_nodup ((nodup_ws _).filter _), g,
    List.countP_eq_length_filter]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 2) G := by
  have h := congrArg (coeff n) (Φ_eq_Ψ 0)
  simp only [Φ, Ψ, coeff_mk, pow_zero, one_mul, zero_add, pow_one] at h
  have hc : (a n : ℚ) + 1 = g n 0 := by exact_mod_cast card_eq n
  have hJc : coeff n J = 1 := by
    have : J = PowerSeries.mk fun _ => (1 : ℚ) := by
      have h1 : (1 - X) * PowerSeries.mk (fun _ => (1 : ℚ)) = 1 := by
        ext k
        rcases k with _ | k
        · simp
        · simp [sub_mul, coeff_succ_X_mul]
      have := hJ
      calc J = J * ((1 - X) * PowerSeries.mk fun _ => (1 : ℚ)) := by rw [h1, mul_one]
        _ = ((1 - X) * J) * PowerSeries.mk fun _ => (1 : ℚ) := by ring
        _ = _ := by rw [hJ, one_mul]
    rw [this, coeff_mk]
  rw [← X2fJ, coeff_X_pow_mul, map_sub, ← h, hJc]
  linarith

/-- The former edition's theorem, with the proof on main. -/
theorem former : ∀ S G : ℚ⟦X⟧,
    S ^ 2 = 1 - 4 * X + 2 * X ^ 2 + 6 * X ^ 3 - 7 * X ^ 4 + 2 * X ^ 5 + X ^ 6 →
    coeff 0 S = 1 →
    2 * (-1 + X) * X ^ 2 * G = -1 + 2 * X + X ^ 2 - X ^ 3 + S →
    ∀ n : ℕ, 7 ≤ n →
      (2 + (n : ℚ)) * coeff n G + (-4 - 5 * (n : ℚ)) * coeff (n - 1) G +
        (6 * (n : ℚ)) * coeff (n - 2) G + (-13 + 4 * (n : ℚ)) * coeff (n - 3) G +
        (43 - 13 * (n : ℚ)) * coeff (n - 4) G + (-39 + 9 * (n : ℚ)) * coeff (n - 5) G +
        (4 - (n : ℚ)) * coeff (n - 6) G + (7 - (n : ℚ)) * coeff (n - 7) G = 0 := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (4*X^4 - 8*X^5 + 4*X^6)*G = 2*X^2 - 6*X^3 + 2*X^4 + 4*X^5 - 2*X^6 + (-2*X^2 + 2*X^3)*S := by
    linear_combination (-2*X^2 + 2*X^3)*h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - 5*X^2 + 6*X^3 + 4*X^4 - 13*X^5 + 9*X^6 - X^7 - X^8) + G * (2 - 9*X + 12*X^2 - X^3 - 9*X^4 + 6*X^5 - 2*X^6) = 4*X^2 - 9*X^3 + 6*X^4 - X^5 + X^6 :=
    mul_left_cancel₀ (show (X^5*(-16 + 32*X - 16*X^2) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-4*X^2 + 20*X^3 - 24*X^4 - 16*X^5 + 52*X^6 - 36*X^7 + 4*X^8 + 4*X^9)*e2 - (-8*X + 52*X^2 - 80*X^3 - 52*X^4 + 220*X^5 - 176*X^6 + 24*X^7 + 24*X^8)*hD + (4*X^4 - 8*X^5 + 4*X^6)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+7)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith

lemma coeff_fJ (k : ℕ) : coeff k (f - J) = (a k : ℚ) := by
  rw [a_eq_coeff, ← X2fJ, coeff_X_pow_mul]

end OMA.P_oeis_a095981_c2

open OMA.P_oeis_a095981_c2 OMA.S_oeis_a095981_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a095981_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  have h2 : 2 * (-1 + X) * X ^ 2 * (f - J) = -1 + 2 * X + X ^ 2 - X ^ 3 + S := by
    linear_combination (2 * X ^ 2) * hJ - X ^ 2 * fQ - X2M
  have h1 : S ^ 2 = 1 - 4 * X + 2 * X ^ 2 + 6 * X ^ 3 - 7 * X ^ 4 + 2 * X ^ 5 + X ^ 6 := by
    rw [S_sq, R]
  have h0 : coeff 0 S = 1 := by simpa using S_const
  have := former S (f - J) h1 h0 h2 n hn
  simp only [coeff_fJ] at this
  exact this
