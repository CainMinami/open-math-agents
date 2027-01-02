import OMAStatements.S_oeis_a127154_c2
import Mathlib

namespace OMA.P_oeis_a127154_c2

open OMA.S_oeis_a127154_c2 PowerSeries

/-- Paths from height `h` counted by the entry. -/
def W (h : ℕ) (p : List Step) : Prop := IsDyck h p ∧ NoUDUD0 h p

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsDyck, NoUDUD0]

lemma W_Us (h : ℕ) (p : List Step) : W (h + 1) (Step.U :: p) ↔ W (h + 2) p := by
  simp [W, IsDyck, NoUDUD0]

lemma W_Ds (h : ℕ) (p : List Step) : W (h + 1) (Step.D :: p) ↔ W h p := by
  simp [W, IsDyck, NoUDUD0]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsDyck]

lemma W_U1 : ¬ W 0 [Step.U] := by simp [W, IsDyck]

lemma W_UU (r : List Step) : W 0 (Step.U :: Step.U :: r) ↔ W 2 r := by
  simp [W, IsDyck, NoUDUD0]

lemma W_UDn : W 0 [Step.U, Step.D] := by simp [W, IsDyck, NoUDUD0]

lemma W_UDUD (r : List Step) : ¬ W 0 (Step.U :: Step.D :: Step.U :: Step.D :: r) := by
  simp [W, NoUDUD0]

lemma W_UDUU (r : List Step) : W 0 (Step.U :: Step.D :: Step.U :: Step.U :: r) ↔ W 2 r := by
  simp [W, IsDyck, NoUDUD0]

lemma W_UDU1 : ¬ W 0 [Step.U, Step.D, Step.U] := by simp [W, IsDyck]

lemma W_UDD (r : List Step) : ¬ W 0 (Step.U :: Step.D :: Step.D :: r) := by simp [W, IsDyck]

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
/-- Those counted from height 0 that start with U. -/
noncomputable def GU (L : ℕ) : ℕ := (ws L).countP (fun p => decide (W 0 (Step.U :: p)))

open Classical in
/-- Those counted from height 0 that start with a hill UD. -/
noncomputable def GH (L : ℕ) : ℕ := (ws L).countP (fun p => decide (W 0 (Step.U :: Step.D :: p)))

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

lemma G2_s (L h : ℕ) : G2 (L + 1) (h + 1) = G2 L (h + 2) + G2 L h := by
  classical
  simp only [G2, ws, List.countP_append, List.countP_map, Function.comp_def, W_Us, W_Ds]

lemma G2_0 (L : ℕ) : G2 (L + 1) 0 = GU L := by
  classical
  simp only [G2, GU, ws, List.countP_append, List.countP_map, Function.comp_def]
  simp [W_D0]

lemma GU_s (L : ℕ) : GU (L + 1) = G2 L 2 + GH L := by
  classical
  simp only [G2, GU, GH, ws, List.countP_append, List.countP_map, Function.comp_def, W_UU]

lemma GH_zero : GH 0 = 1 := by
  classical
  simp [GH, ws, W_UDn]

lemma GH_one : GH 1 = 0 := by
  classical
  simp [GH, ws, W_UDU1, W_UDD]

lemma GH_s (L : ℕ) : GH (L + 2) = G2 L 2 := by
  classical
  simp only [G2, GH, ws, List.countP_append, List.countP_map, Function.comp_def, W_UDUU]
  simp [W_UDUD, W_UDD]

/-- The generating functions by semilength. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (G2 (2 * m + h) h : ℚ)
noncomputable def H : ℚ⟦X⟧ := PowerSeries.mk fun m => (GH (2 * m) : ℚ)

lemma Φ_zero : Φ 0 = 1 + X * (X * Φ 2 + H) := by
  ext n
  rcases n with _ | m
  · simp [Φ, G2_zero]
  · rw [map_add, coeff_succ_X_mul, map_add]
    simp only [Φ, H, coeff_mk, coeff_one, if_neg (show m + 1 ≠ 0 by omega), zero_add]
    rw [show 2 * (m + 1) + 0 = 2 * m + 1 + 1 by ring, G2_0, GU_s]
    rcases m with _ | k
    · simp [G2_lt 0 2 (by omega)]
    · rw [coeff_succ_X_mul, coeff_mk, show 2 * (k + 1) = 2 * k + 2 by ring]
      push_cast; ring

lemma H_eq : H = 1 + X * (X * Φ 2) := by
  ext n
  rcases n with _ | m
  · simp [H, GH_zero]
  · rw [map_add, coeff_succ_X_mul]
    simp only [H, coeff_mk, coeff_one, if_neg (show m + 1 ≠ 0 by omega), zero_add]
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, GH_s]
    rcases m with _ | k
    · simp [G2_lt 0 2 (by omega)]
    · rw [coeff_succ_X_mul, Φ, coeff_mk, show 2 * k + 2 = 2 * k + 2 by ring]
      congr 2

lemma Φ_succ (h : ℕ) : Φ (h + 1) = X * Φ (h + 2) + Φ h := by
  ext n
  rw [map_add]
  simp only [Φ, coeff_mk]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, G2_s]
  rcases n with _ | k
  · simp [G2_lt h (h + 2) (by omega)]
  · rw [coeff_succ_X_mul, coeff_mk, show 2 * k + (h + 2) = 2 * (k + 1) + h by ring]
    push_cast; ring

lemma uniq (D : ℕ → ℚ⟦X⟧) (DH : ℚ⟦X⟧)
    (h0 : D 0 = X * (X * D 2 + DH)) (hH : DH = X * (X * D 2))
    (hs : ∀ h, D (h + 1) = X * D (h + 2) + D h) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, (∀ h, X ^ n ∣ D h) ∧ X ^ n ∣ DH := by
    intro n
    induction n with
    | zero => exact ⟨fun h => by simp, by simp⟩
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hDH : X ^ (n + 1) ∣ DH := by
        rw [hH, pow_succ, mul_comm (X ^ n) X]
        exact mul_dvd_mul_left _ (Dvd.dvd.mul_left (ih1 2) _)
      refine ⟨fun h => ?_, hDH⟩
      induction h with
      | zero =>
        rw [h0, pow_succ, mul_comm (X ^ n) X]
        exact mul_dvd_mul_left _ (dvd_add (Dvd.dvd.mul_left (ih1 2) _) ih2)
      | succ h ih3 =>
        rw [hs h]
        refine dvd_add ?_ ih3
        rw [pow_succ, mul_comm (X ^ n) X]
        exact mul_dvd_mul_left _ (ih1 _)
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
noncomputable def den : ℚ⟦X⟧ := 1 + X + X ^ 2 - X * (1 + X) * c

lemma den_inv : den * den⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [den])

/-- The entry's g.f. -/
noncomputable def P : ℚ⟦X⟧ := (1 + X) * den⁻¹

lemma hP : P * den = 1 + X := by
  unfold P
  linear_combination (1 + X) * den_inv

/-- The candidate solution. -/
noncomputable def Ψ (h : ℕ) : ℚ⟦X⟧ := P * c ^ h

lemma Φ_eq_Ψ (h : ℕ) : Φ h = Ψ h := by
  have := uniq (fun h => Φ h - Ψ h) (H - (1 + X * (X * Ψ 2)))
    (by
      have e1 := Φ_zero
      have e2 : Ψ 0 = 1 + X * (X * Ψ 2 + (1 + X * (X * Ψ 2))) := by
        simp only [Ψ, pow_zero, mul_one]
        have hp := hP
        unfold den at hp
        linear_combination hp - (X * (1 + X) * P) * c_quad
      linear_combination e1 - e2)
    (by
      have e1 := H_eq
      linear_combination e1)
    (fun h => by
      have e1 := Φ_succ h
      have e2 : Ψ (h + 1) = X * Ψ (h + 2) + Ψ h := by
        simp only [Ψ]
        linear_combination (-(P * c ^ h)) * c_quad
      linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

lemma G_eq : G = X * P := by
  have hQ : (2 + 6 * X + 4 * X ^ 2 + 2 * X ^ 3 : ℚ⟦X⟧) *
      (2 + 6 * X + 4 * X ^ 2 + 2 * X ^ 3 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have hd := den_inv
  have key : (1 + 2 * X + 3 * X ^ 2 + 2 * X ^ 3 + (-1 - 2 * X - X ^ 2) * S) * den =
      X * (1 + X) * (2 + 6 * X + 4 * X ^ 2 + 2 * X ^ 3) := by
    unfold den
    linear_combination (-(1 + X) ^ 2 * (1 + X + X ^ 2 - X * (1 + X) * c)) * S_eq +
      (-2 * X * (1 + X) ^ 3) * c_quad
  simp only [G, P]
  linear_combination
    (-((1 + 2 * X + 3 * X ^ 2 + 2 * X ^ 3 + (-1 - 2 * X - X ^ 2) * S) *
      (2 + 6 * X + 4 * X ^ 2 + 2 * X ^ 3 : ℚ⟦X⟧)⁻¹)) * hd +
    ((2 + 6 * X + 4 * X ^ 2 + 2 * X ^ 3 : ℚ⟦X⟧)⁻¹ * den⁻¹) * key +
    (X * (1 + X) * den⁻¹) * hQ

lemma a_eq_G2 (n : ℕ) : a n = G2 (2 * n) 0 := by
  classical
  let L := (ws (2 * n)).filter (fun p => decide (W 0 p))
  have e : {p : List Step // p.length = 2 * n ∧ IsDyck 0 p ∧ NoUDUD0 0 p} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq]
      rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), G2, List.countP_eq_length_filter]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 1) G := by
  have h := congrArg (coeff n) (Φ_eq_Ψ 0)
  simp only [Φ, Ψ, coeff_mk, pow_zero, mul_one, add_zero] at h
  rw [a_eq_G2, h, G_eq, coeff_succ_X_mul]

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 1) G

/-- Mathar's recurrence for the coefficients of the g.f. (the former edition's theorem; the
argument is the proof of oeis-a127154 on upstream main). -/
theorem pa_rec : ∀ n : ℕ, 5 ≤ n →
    ((n : ℚ) + 1) * pa n + (3) * pa (n - 1) + (-11 * (n : ℚ) + 16) * pa (n - 2)
      + (-17 * (n : ℚ) + 43) * pa (n - 3) + (-11 * (n : ℚ) + 28) * pa (n - 4)
      + (-4 * (n : ℚ) + 14) * pa (n - 5) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, sq, ← binomialSeries_add,
      show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat]
    simp [← coe_substAlgHom u, substAlgHom_X]
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold pa G
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have g := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 e.symm
  have elimRoot {B P V : ℚ⟦X⟧} (eq : B = P + V*S) :
      2*R*V*d⁄dX ℚ (B-P) = (2*R*d⁄dX ℚ V + V*d⁄dX ℚ R)*(B-P) := by
    rw [eq, ← s]
    simp
    ring
  have h := elimRoot g
  simp [R, ← map_ofNat C] at h
  simp only [map_ofNat] at h
  have key : (4*X - 44*X^3 - 68*X^4 - 44*X^5 - 16*X^6)*d⁄dX ℚ G + (12*X + 20*X^2 + 36*X^3 - 20*X^4 - 8*X^5)*G = 4*X + 20*X^2 - 24*X^4 - 8*X^5 := by
    apply mul_left_cancel₀ (show (1+X : ℚ⟦X⟧) ≠ 0 from fun z => by simpa using congrArg constantCoeff z)
    linear_combination -X*h
  have cc := congrArg (coeff (k+6)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_derivative, coeff_X_pow_mul', add_assoc] at cc ⊢
  linarith

end OMA.P_oeis_a127154_c2

open OMA.P_oeis_a127154_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a127154_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact pa_rec n hn
