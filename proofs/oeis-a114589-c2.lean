import OMAStatements.S_oeis_a114589_c2
import Mathlib

namespace OMA.P_oeis_a114589_c2

open OMA.S_oeis_a114589_c2 PowerSeries

/-- Paths from height `h` counted by the entry. -/
def W (h : ℕ) (p : List Step) : Prop := IsDyck h p ∧ PeaksOK h p

/-- The allowed levels of a peak. -/
def Ok (k : ℕ) : Prop := k % 2 = 1 ∧ 3 ≤ k

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsDyck, PeaksOK]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsDyck]

lemma W_D (h : ℕ) (p : List Step) : W (h + 1) (Step.D :: p) ↔ W h p := by
  simp [W, IsDyck, PeaksOK]

lemma W_U1 (h : ℕ) : ¬ W h [Step.U] := by simp [W, IsDyck]

lemma W_UU (h : ℕ) (r : List Step) : W h (Step.U :: Step.U :: r) ↔ W (h + 1) (Step.U :: r) := by
  simp [W, IsDyck, PeaksOK]

lemma W_UD (h : ℕ) (r : List Step) : W h (Step.U :: Step.D :: r) ↔ Ok (h + 1) ∧ W h r := by
  simp [W, IsDyck, PeaksOK, Ok]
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

/-- The numerator 1 + x - S divided by x. -/
noncomputable def M : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff (n + 1) (1 + X - S)

lemma XM : X * M = 1 + X - S := by
  ext n
  rcases n with _ | n
  · simp [S_const]
  · rw [coeff_succ_X_mul]
    simp [M]

/-- Paths with no peak at an odd level (relative to their base). -/
noncomputable def O : ℚ⟦X⟧ := M * (2 + 2 * X : ℚ⟦X⟧)⁻¹

lemma OQ : O * (2 + 2 * X) = M := by
  unfold O
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [← map_ofNat C]), mul_one]

lemma S_eq : S = 1 + X - X * (2 + 2 * X) * O := by
  rw [mul_assoc, mul_comm (2 + 2 * X) O, OQ]
  linear_combination XM

lemma hq : X * (1 + X) * O ^ 2 - (1 + X) * O + 1 = 0 := by
  have h4 : (4 * X * (1 + X)) * (X * (1 + X) * O ^ 2 - (1 + X) * O + 1) = 0 := by
    have hs := S_sq
    rw [S_eq, R] at hs
    linear_combination hs
  rcases mul_eq_zero.1 h4 with h' | h'
  · exfalso
    have := congrArg (coeff 1) h'
    simp [← map_ofNat C, mul_add, coeff_X] at this
  · exact h'

/-- Paths with no peak at an even level. -/
noncomputable def E : ℚ⟦X⟧ := (1 - X * O)⁻¹

lemma hE : E * (1 - X * O) = 1 := PowerSeries.inv_mul_cancel _ (by simp)

/-- The hill-free paths with no peak at an even level. -/
noncomputable def F : ℚ⟦X⟧ := (1 + X - X * O)⁻¹

lemma hF : F * (1 + X - X * O) = 1 := PowerSeries.inv_mul_cancel _ (by simp)

/-- The series of the paths above a point at height `k`, back to it. -/
noncomputable def B (k : ℕ) : ℚ⟦X⟧ := if k = 0 then F else if k % 2 = 1 then O else E

lemma B_rel (k : ℕ) : B k = 1 + X * (B (k + 1) - 1 + C (cc (k + 1))) * B k := by
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · rcases j with _ | j
    · subst hj
      have : cc 1 = 0 := by simp [cc, Ok]
      simp only [B, this, map_zero]
      simp
      linear_combination hF
    · subst hj
      have : cc (j + 1 + (j + 1) + 1) = 1 := by simp [cc, Ok]; omega
      have h1 : (j + 1 + (j + 1) + 1) % 2 = 1 := by omega
      have h2 : (j + 1 + (j + 1)) % 2 = 0 := by omega
      simp only [B, this, map_one, h1, h2, if_neg (show j + 1 + (j + 1) + 1 ≠ 0 by omega),
        if_neg (show j + 1 + (j + 1) ≠ 0 by omega)]
      simp
      linear_combination hE
  · subst hj
    have : cc (2 * j + 1 + 1) = 0 := by simp [cc, Ok]; omega
    have h1 : (2 * j + 1) % 2 = 1 := by omega
    have h2 : (2 * j + 1 + 1) % 2 = 0 := by omega
    simp only [B, this, map_zero, h1, h2, if_neg (show 2 * j + 1 + 1 ≠ 0 by omega),
      if_neg (show 2 * j + 1 ≠ 0 by omega)]
    simp
    linear_combination (-E) * hq + (-(X * O * E) - (O - 1 - X * (E - 1) * O)) * hE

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

lemma G_eq : G = X * (F - 1) := by
  have hQ : (4 + 4 * X + 2 * X ^ 2 : ℚ⟦X⟧) * (4 + 4 * X + 2 * X ^ 2 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have key : X * (F - 1) * (4 + 4 * X + 2 * X ^ 2) = 1 - X - 2 * X ^ 2 - 2 * X ^ 3 - S := by
    rw [S_eq]
    linear_combination X * (2 * F * hq + 2 * (O + 1) * (X + 1) * hF)
  rw [G, ← key, mul_assoc, hQ, mul_one]

lemma a_eq_g (n : ℕ) : a n = g (2 * (n + 3)) 0 := by
  classical
  let L := (ws (2 * (n + 3))).filter (fun p => decide (W 0 p))
  have e : {p : List Step // p.length = 2 * (n + 3) ∧ IsDyck 0 p ∧ PeaksOK 0 p} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq]
      rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), g, List.countP_eq_length_filter]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 4) G := by
  have h := congrArg (coeff (n + 3)) (Φ_eq_Ψ 0)
  have hB : Ψ 0 = F := by simp [Ψ, B]
  simp only [Φ, coeff_mk, add_zero] at h
  rw [a_eq_g, h, hB, G_eq, show n + 4 = (n + 3) + 1 by ring, coeff_succ_X_mul, map_sub,
    coeff_one, if_neg (by omega), sub_zero]

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 4) G

/-- Mathar's recurrence for the coefficients of the g.f. (the former edition's theorem; the
argument is the proof of oeis-a114589 on upstream main). -/
theorem pa_rec : ∀ n : ℕ, 4 ≤ n →
    (2 * (n : ℚ) + 8) * pa n + (-2 * (n : ℚ) - 2) * pa (n - 1)
      + (-9 * (n : ℚ) - 12) * pa (n - 2) + (-8 * (n : ℚ) - 11) * pa (n - 3)
      + (-3 * (n : ℚ) - 3) * pa (n - 4) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, sq, ← binomialSeries_add,
      show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat]
    simp [← coe_substAlgHom u, substAlgHom_X]
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold pa G
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have g := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 e.symm
  have d := congrArg (d⁄dX ℚ) g
  have t := congrArg (d⁄dX ℚ) s
  simp [R, ← map_ofNat C] at d t
  simp only [map_ofNat] at d t
  unfold R at s
  have h : d⁄dX ℚ A*(-8+8*X+36*X^2+32*X^3+12*X^4) + A*(-16-24*X+12*X^2+12*X^3) = -32*X^3-24*X^4 := by
    linear_combination -2*(1-2*X-3*X^2)*d + (-2-6*X)*g + (S*t-2*d⁄dX ℚ S*s)
  have h := congrArg (coeff (k+7)) h
  rcases k with _|k <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith

end OMA.P_oeis_a114589_c2

open OMA.P_oeis_a114589_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a114589_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact pa_rec n hn
