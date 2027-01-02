import OMAStatements.S_oeis_a135334_c2
import Mathlib

namespace OMA.P_oeis_a135334_c2

open OMA.S_oeis_a135334_c2 PowerSeries

/-- Paths from height `h` counted by the entry. -/
def W (h : ℕ) (p : List Step) : Prop := IsDyck h p ∧ NoUDDU1 h p

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsDyck, NoUDDU1]

lemma W_U0 (p : List Step) : W 0 (Step.U :: p) ↔ W 1 p := by
  simp [W, IsDyck, NoUDDU1]

lemma W_U2 (h : ℕ) (p : List Step) : W (h + 2) (Step.U :: p) ↔ W (h + 3) p := by
  simp [W, IsDyck, NoUDDU1]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsDyck]

lemma W_1D (p : List Step) : W 1 (Step.D :: p) ↔ W 0 p := by
  simp [W, IsDyck, NoUDDU1]

lemma W_D2 (h : ℕ) (p : List Step) : W (h + 2) (Step.D :: p) ↔ W (h + 1) p := by
  simp [W, IsDyck, NoUDDU1]

lemma W_1U1 : ¬ W 1 [Step.U] := by simp [W, IsDyck]

lemma W_1UU (r : List Step) : W 1 (Step.U :: Step.U :: r) ↔ W 3 r := by
  simp [W, IsDyck, NoUDDU1]

lemma W_1UD1 : ¬ W 1 [Step.U, Step.D] := by simp [W, IsDyck]

lemma W_1UDU (r : List Step) : W 1 (Step.U :: Step.D :: Step.U :: r) ↔ W 1 (Step.U :: r) := by
  simp [W, IsDyck, NoUDDU1]

lemma W_1UDD1 : W 1 [Step.U, Step.D, Step.D] := by simp [W, IsDyck, NoUDDU1]

lemma W_1UDDU (r : List Step) : ¬ W 1 (Step.U :: Step.D :: Step.D :: Step.U :: r) := by
  simp [W, NoUDDU1]

lemma W_1UDDD (r : List Step) : ¬ W 1 (Step.U :: Step.D :: Step.D :: Step.D :: r) := by
  simp [W, IsDyck]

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
noncomputable def G2 (L h : ℕ) : ℕ := (ws L).countP (fun p => decide (W h p))

open Classical in
/-- Those counted from height 1 that start with U. -/
noncomputable def A1 (L : ℕ) : ℕ := (ws L).countP (fun p => decide (W 1 (Step.U :: p)))

open Classical in
/-- Those counted from height 1 that start with U D. -/
noncomputable def B1 (L : ℕ) : ℕ := (ws L).countP (fun p => decide (W 1 (Step.U :: Step.D :: p)))

lemma G2_lt (L h : ℕ) (hl : L < h) : G2 L h = 0 := by
  classical
  rw [G2, List.countP_eq_zero]
  intro p hp
  rw [mem_ws] at hp
  simp only [decide_eq_true_eq]
  intro hw
  have := len_ge p h hw.1
  omega

lemma G2_zero : G2 0 0 = 1 := by
  classical
  simp [G2, ws, W_nil]

lemma G2_0 (L : ℕ) : G2 (L + 1) 0 = G2 L 1 := by
  classical
  simp only [G2, ws, List.countP_append, List.countP_map, Function.comp_def, W_U0]
  simp [W_D0]

lemma G2_1 (L : ℕ) : G2 (L + 1) 1 = A1 L + G2 L 0 := by
  classical
  simp only [G2, A1, ws, List.countP_append, List.countP_map, Function.comp_def, W_1D]

lemma G2_s (L h : ℕ) : G2 (L + 1) (h + 2) = G2 L (h + 3) + G2 L (h + 1) := by
  classical
  simp only [G2, ws, List.countP_append, List.countP_map, Function.comp_def, W_U2, W_D2]

lemma A1_zero : A1 0 = 0 := by
  classical
  simp [A1, ws, W_1U1]

lemma A1_s (L : ℕ) : A1 (L + 1) = G2 L 3 + B1 L := by
  classical
  simp only [A1, B1, G2, ws, List.countP_append, List.countP_map, Function.comp_def, W_1UU]

open Classical in
lemma cUDD (L : ℕ) : (ws L).countP (fun p => decide (W 1 (Step.U :: Step.D :: Step.D :: p))) =
    if L = 0 then 1 else 0 := by
  classical
  rcases L with _ | L
  · simp [ws, W_1UDD1]
  · simp [ws, W_1UDDU, W_1UDDD]

lemma B1_s (L : ℕ) : B1 (L + 1) = A1 L + (if L = 0 then 1 else 0) := by
  classical
  have e := cUDD L
  simp only [B1, A1, ws, List.countP_append, List.countP_map, Function.comp_def, W_1UDU] at e ⊢
  rw [e]

/-- The generating functions by semilength. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (G2 (2 * m + h) h : ℚ)
noncomputable def A : ℚ⟦X⟧ := PowerSeries.mk fun m => (A1 (2 * m) : ℚ)
noncomputable def B : ℚ⟦X⟧ := PowerSeries.mk fun m => (B1 (2 * m + 1) : ℚ)

lemma Φ_zero : Φ 0 = 1 + X * Φ 1 := by
  ext n
  rcases n with _ | m
  · simp [Φ, G2_zero]
  · rw [map_add, coeff_succ_X_mul]
    simp only [Φ, coeff_mk, coeff_one, if_neg (show m + 1 ≠ 0 by omega), zero_add]
    rw [show 2 * (m + 1) + 0 = (2 * m + 1) + 1 by ring, G2_0]

lemma Φ_one : Φ 1 = A + Φ 0 := by
  ext n
  rw [map_add]
  simp only [Φ, A, coeff_mk]
  rw [G2_1]
  push_cast; ring_nf

lemma A_eq : A = X * (X * Φ 3 + B) := by
  ext n
  rcases n with _ | m
  · simp [A, A1_zero]
  · rw [coeff_succ_X_mul, map_add]
    simp only [A, B, coeff_mk]
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, A1_s]
    rcases m with _ | k
    · simp [G2_lt 1 3 (by omega)]
    · rw [coeff_succ_X_mul, Φ, coeff_mk, show 2 * (k + 1) + 1 = 2 * k + 3 by ring]
      push_cast; ring

lemma B_eq : B = A + 1 := by
  ext n
  rw [map_add]
  simp only [B, A, coeff_mk, coeff_one]
  rw [B1_s]
  rcases n with _ | m
  · simp
  · simp

lemma Φ_succ (h : ℕ) : Φ (h + 2) = X * Φ (h + 3) + Φ (h + 1) := by
  ext n
  rw [map_add]
  simp only [Φ, coeff_mk]
  rw [show 2 * n + (h + 2) = (2 * n + h + 1) + 1 by ring, G2_s,
    show 2 * n + h + 1 = 2 * n + (h + 1) by ring]
  rcases n with _ | k
  · simp [G2_lt (h + 1) (h + 3) (by omega)]
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * (k + 1) + (h + 1) = 2 * k + (h + 3) by ring]
    push_cast; ring

lemma uniq (D : ℕ → ℚ⟦X⟧) (DA DB : ℚ⟦X⟧)
    (h0 : D 0 = X * D 1) (h1 : D 1 = DA + D 0) (hA : DA = X * (X * D 3 + DB)) (hB : DB = DA)
    (hs : ∀ h, D (h + 2) = X * D (h + 3) + D (h + 1)) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, (∀ h, X ^ n ∣ D h) ∧ X ^ n ∣ DA ∧ X ^ n ∣ DB := by
    intro n
    induction n with
    | zero => exact ⟨fun h => by simp, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      have xs : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X * Y := fun Y hY => by
        rw [pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ hY
      have hDA : X ^ (n + 1) ∣ DA := by
        rw [hA]; exact xs _ (dvd_add (Dvd.dvd.mul_left (ih1 3) _) ih3)
      have hDB : X ^ (n + 1) ∣ DB := by rw [hB]; exact hDA
      have hD0 : X ^ (n + 1) ∣ D 0 := by rw [h0]; exact xs _ (ih1 1)
      have hD1 : ∀ h, X ^ (n + 1) ∣ D (h + 1) := by
        intro h
        induction h with
        | zero => rw [h1]; exact dvd_add hDA hD0
        | succ h ih4 => rw [hs h]; exact dvd_add (xs _ (ih1 _)) ih4
      refine ⟨fun h => ?_, hDA, hDB⟩
      rcases h with _ | h
      · exact hD0
      · exact hD1 h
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
noncomputable def c : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 1) (PowerSeries.C (1 / 2 : ℚ) * (1 - S))

lemma X_c : X * c = PowerSeries.C (1 / 2 : ℚ) * (1 - S) := by
  ext n
  rcases n with _ | n
  · simp [S_const]
  · rw [coeff_succ_X_mul]
    simp [c]

lemma S_eq : S = 1 - 2 * (X * c) := by
  rw [X_c, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma c_quad : X * c ^ 2 - c + 1 = 0 := by
  have h := S_sq
  rw [S_eq, R] at h
  have h4 : X * (4 * (X * c ^ 2 - c + 1)) = 0 := by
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

/-- The denominator of the solution. -/
noncomputable def den : ℚ⟦X⟧ := (1 - X) ^ 2 - X ^ 2 * c ^ 2

lemma den_inv : den * den⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [den])

/-- The series of the paths from height 1. -/
noncomputable def K : ℚ⟦X⟧ := den⁻¹

/-- The candidate solution. -/
noncomputable def Ψ : ℕ → ℚ⟦X⟧
  | 0 => 1 + X * K
  | (h + 1) => K * c ^ h

lemma Φ_eq_Ψ (h : ℕ) : Φ h = Ψ h := by
  have := uniq (fun h => Φ h - Ψ h) (A - (K * (1 - X) - 1)) (B - K * (1 - X))
    (by
      have e1 := Φ_zero
      have e2 : Ψ 0 = 1 + X * Ψ 1 := by simp [Ψ]
      linear_combination e1 - e2)
    (by
      have e1 := Φ_one
      have e2 : Ψ 1 = (K * (1 - X) - 1) + Ψ 0 := by
        simp only [Ψ, pow_zero, mul_one]
        ring
      linear_combination e1 - e2)
    (by
      have e1 := A_eq
      have e2 : K * (1 - X) - 1 = X * (X * Ψ 3 + K * (1 - X)) := by
        simp only [Ψ, K]
        have hd := den_inv
        unfold den at hd ⊢
        linear_combination hd
      linear_combination e1 - e2)
    (by
      have e1 := B_eq
      linear_combination e1)
    (fun h => by
      have e1 := Φ_succ h
      have e2 : Ψ (h + 2) = X * Ψ (h + 3) + Ψ (h + 1) := by
        simp only [Ψ]
        linear_combination (-(K * c ^ h)) * c_quad
      linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

lemma G_eq : G = X * Ψ 0 := by
  have hQ : (4 - 4 * X + 2 * X ^ 2 : ℚ⟦X⟧) * (4 - 4 * X + 2 * X ^ 2 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have hd := den_inv
  have key : (1 + 2 * X - 2 * X ^ 2 + 2 * X ^ 3 - S) * den =
      X * (den + X) * (4 - 4 * X + 2 * X ^ 2) := by
    unfold den
    linear_combination (-((1 - X) ^ 2 - X ^ 2 * c ^ 2)) * S_eq +
      (-2 * X * (X * c + X ^ 2 - X + 1)) * c_quad
  simp only [G, Ψ, K]
  linear_combination
    (-((1 + 2 * X - 2 * X ^ 2 + 2 * X ^ 3 - S) * (4 - 4 * X + 2 * X ^ 2 : ℚ⟦X⟧)⁻¹)) * hd +
    ((4 - 4 * X + 2 * X ^ 2 : ℚ⟦X⟧)⁻¹ * den⁻¹) * key +
    (X * (den + X) * den⁻¹) * hQ + X * hd

lemma a_eq_G2 (n : ℕ) : a n = G2 (2 * n) 0 := by
  classical
  let L := (ws (2 * n)).filter (fun p => decide (W 0 p))
  have e : {p : List Step // p.length = 2 * n ∧ IsDyck 0 p ∧ NoUDDU1 0 p} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq]
      rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), G2, List.countP_eq_length_filter]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 1) G := by
  have h := congrArg (coeff n) (Φ_eq_Ψ 0)
  simp only [Φ, coeff_mk, add_zero] at h
  rw [a_eq_G2, h, G_eq, coeff_succ_X_mul]

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 1) G

/-- Mathar's recurrence for the coefficients of the g.f. (the former edition's theorem; the
argument is the proof of oeis-a135334 on upstream main). -/
theorem pa_rec : ∀ n : ℕ, 4 ≤ n →
    (2 * (n : ℚ) + 2) * pa n + (-10 * (n : ℚ) + 2) * pa (n - 1)
      + (9 * (n : ℚ) - 3) * pa (n - 2) + (-4 * (n : ℚ) + 2) * pa (n - 3) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- Prove the square identity in the substitution algebra, for the whole radicand.
  have hS : S ^ 2 = R := by
    rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
      ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  unfold R at hS
  unfold pa G
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  -- Eliminate the square root and its derivative before extracting coefficients.
  have key :
      (8 * X - 40 * X ^ 2 + 36 * X ^ 3 - 16 * X ^ 4) * d⁄dX ℚ G + (8 * X + 24 * X ^ 2
        - 24 * X ^ 3) * G =
      8 * X - 16 * X ^ 2 + 36 * X ^ 3 - 40 * X ^ 4 := by
    linear_combination -X * ((-2 + 8 * X) * h2 - (4) * hG + (S * h1 - 2 * d⁄dX ℚ S * hS))
  have h := congrArg (coeff (m+5)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul,
    coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4

end OMA.P_oeis_a135334_c2

open OMA.P_oeis_a135334_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a135334_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact pa_rec n hn
