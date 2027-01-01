import OMAStatements.S_oeis_a252354_c2
import Mathlib


namespace OMA.P_oeis_a252354_c2

open OMA.S_oeis_a252354_c2 PowerSeries

/-- Paths from height `h` counted by the entry. -/
def W (h : ℕ) (p : List Step) : Prop := IsMotzkin h p ∧ 2 ∉ levelHeights h p

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsMotzkin, levelHeights]

lemma W_U (h : ℕ) (p : List Step) : W h (Step.U :: p) ↔ W (h + 1) p := by
  simp [W, IsMotzkin, levelHeights]

lemma W_H (h : ℕ) (p : List Step) : W h (Step.H :: p) ↔ h ≠ 2 ∧ W h p := by
  simp only [W, IsMotzkin, levelHeights, List.mem_cons, not_or]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun e => h2 e.symm, h1, h3⟩
  · rintro ⟨h2, h1, h3⟩
    exact ⟨h1, fun e => h2 e.symm, h3⟩

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsMotzkin]

lemma W_D (h : ℕ) (p : List Step) : W (h + 1) (Step.D :: p) ↔ W h p := by
  simp [W, IsMotzkin, levelHeights]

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
    refine List.Nodup.append (List.Nodup.append (h0.map List.cons_injective)
      (h0.map List.cons_injective) ?_) (h0.map List.cons_injective) ?_
    · simp [List.disjoint_left]
    · simp only [List.disjoint_left, List.mem_append, List.mem_map]
      rintro a (⟨b, -, rfl⟩ | ⟨b, -, rfl⟩) ⟨c, -, hc⟩ <;> simp at hc

open Classical in
/-- The number of step lists of length `m` counted from height `h`. -/
noncomputable def g (m h : ℕ) : ℕ := (ws m).countP (fun p => decide (W h p))

lemma g_zero (h : ℕ) : g 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases hh : h = 0 <;> simp [g, ws, W_nil, hh]

/-- The recurrence by the first step. -/
lemma g_succ (m h : ℕ) :
    g (m + 1) h = g m (h + 1) + (if h = 2 then 0 else g m h) +
      (if h = 0 then 0 else g m (h - 1)) := by
  classical
  simp only [g, ws, List.countP_append, List.countP_map, Function.comp_def]
  have e1 : (fun p => decide (W h (Step.U :: p))) = fun p => decide (W (h + 1) p) := by
    funext p
    simp [W_U]
  have e2 : List.countP (fun p => decide (W h (Step.H :: p))) (ws m) =
      (if h = 2 then 0 else List.countP (fun p => decide (W h p)) (ws m)) := by
    by_cases hh : h = 2
    · simp [W_H, hh]
    · simp [W_H, hh]
  have e3 : List.countP (fun p => decide (W h (Step.D :: p))) (ws m) =
      (if h = 0 then 0 else List.countP (fun p => decide (W (h - 1) p)) (ws m)) := by
    rcases h with _ | h
    · simp [W_D0]
    · simp [W_D]
  rw [e1, e2, e3]

/-- The generating function of the paths counted from height `h`. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g m h : ℚ)

/-- The coefficient series of the recurrence. -/
noncomputable def c1 (h : ℕ) : ℚ⟦X⟧ := if h = 2 then 0 else 1
noncomputable def c2 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 0 else 1
noncomputable def δ (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 1 else 0

lemma Φ_rec (h : ℕ) :
    Φ h = δ h + X * (Φ (h + 1) + c1 h * Φ h + c2 h * Φ (h - 1)) := by
  ext n
  rcases n with _ | n
  · by_cases hh : h = 0 <;> simp [Φ, δ, g_zero, hh]
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff (n + 1) (δ h) = 0 := by
      unfold δ
      split_ifs <;> simp
    rw [hδ]
    simp only [Φ, coeff_mk, g_succ, map_add]
    by_cases h2 : h = 2 <;> by_cases h0 : h = 0 <;>
      simp [c1, c2, h2, h0]

lemma uniq (D : ℕ → ℚ⟦X⟧)
    (hD : ∀ h, D h = X * (D (h + 1) + c1 h * D h + c2 h * D (h - 1))) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [hD h, pow_succ, mul_comm (X ^ n) X]
      apply mul_dvd_mul_left
      exact dvd_add (dvd_add (ih (h + 1)) (Dvd.dvd.mul_left (ih h) _))
        (Dvd.dvd.mul_left (ih (h - 1)) _)
  intro h
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) h)) n (by omega)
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

/-- x times the Motzkin g.f.: (1 - x - S)/(2x). -/
noncomputable def lam : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 1) (PowerSeries.C (1 / 2 : ℚ) * (1 - X - S))

lemma X_lam : X * lam = PowerSeries.C (1 / 2 : ℚ) * (1 - X - S) := by
  ext n
  rcases n with _ | n
  · simp [S_const]
  · rw [coeff_succ_X_mul]
    simp [lam]

lemma S_eq : S = 1 - X - 2 * (X * lam) := by
  rw [X_lam, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma lam_quad : X * lam ^ 2 - (1 - X) * lam + X = 0 := by
  have h := S_sq
  rw [S_eq, R] at h
  have h4 : X * (4 * (X * lam ^ 2 - (1 - X) * lam + X)) = 0 := by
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
noncomputable def den : ℚ⟦X⟧ :=
  (1 - X) ^ 2 * (1 - X * lam) - (1 - X) * X ^ 2 - X ^ 2 * (1 - X * lam)

lemma den_inv : den * den⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [den])

/-- The candidate solution. -/
noncomputable def Ψ : ℕ → ℚ⟦X⟧
  | 0 => ((1 - X) * (1 - X * lam) - X ^ 2) * den⁻¹
  | 1 => X * (1 - X * lam) * den⁻¹
  | (k + 2) => X ^ 2 * den⁻¹ * lam ^ k

lemma Ψ_rec (h : ℕ) :
    Ψ h = δ h + X * (Ψ (h + 1) + c1 h * Ψ h + c2 h * Ψ (h - 1)) := by
  rcases h with _ | _ | _ | k
  · have := den_inv
    simp only [Ψ, δ, c1, c2]
    simp only [if_true, if_false, show ¬ ((0 : ℕ) = 2) by omega]
    unfold den at this ⊢
    linear_combination this
  · simp only [Ψ, δ, c1, c2]
    simp only [show ¬ ((0 + 1 : ℕ) = 2) by omega, show ¬ ((0 + 1 : ℕ) = 0) by omega, if_false,
      mul_one, zero_add, show (0 + 1 - 1 : ℕ) = 0 by omega, pow_zero]
    ring
  · simp only [Ψ, δ, c1, c2]
    simp only [show ((0 + 1 + 1 : ℕ) = 2) by omega, show ¬ ((0 + 1 + 1 : ℕ) = 0) by omega, if_false,
      if_true, mul_one, zero_mul, add_zero, zero_add, show (0 + 1 + 1 - 1 : ℕ) = 1 by omega, pow_zero, pow_one]
    ring
  · simp only [Ψ, δ, c1, c2]
    simp only [show ¬ ((k + 1 + 1 + 1 : ℕ) = 2) by omega, show ¬ ((k + 1 + 1 + 1 : ℕ) = 0) by omega,
      if_false, zero_add, show (k + 1 + 1 + 1 - 1 : ℕ) = k + 2 by omega]
    linear_combination (-(X ^ 2 * den⁻¹ * lam ^ k)) * lam_quad

lemma Φ_eq_Ψ (h : ℕ) : Φ h = Ψ h := by
  have := uniq (fun h => Φ h - Ψ h) (fun h => by
    have e1 := Φ_rec h
    have e2 := Ψ_rec h
    linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

lemma a_eq_g (n : ℕ) : a n = g n 0 := by
  classical
  let L := (ws n).filter (fun p => decide (W 0 p))
  have e : {p : List Step // p.length = n ∧ IsMotzkin 0 p ∧ 2 ∉ levelHeights 0 p} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq]
      rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), g, List.countP_eq_length_filter]

lemma G_eq : G = Ψ 0 := by
  have hQ : (2 - 8 * X + 4 * X ^ 2 + 12 * X ^ 3 - 8 * X ^ 4 + 2 * X ^ 5 : ℚ⟦X⟧) *
      (2 - 8 * X + 4 * X ^ 2 + 12 * X ^ 3 - 8 * X ^ 4 + 2 * X ^ 5 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have hd := den_inv
  have key : (2 - 6 * X + 9 * X ^ 3 - 3 * X ^ 4 + (-X ^ 3) * S) * den =
      ((1 - X) * (1 - X * lam) - X ^ 2) *
        (2 - 8 * X + 4 * X ^ 2 + 12 * X ^ 3 - 8 * X ^ 4 + 2 * X ^ 5) := by
    unfold den
    linear_combination (-X ^ 3 * ((1 - X) ^ 2 * (1 - X * lam) - (1 - X) * X ^ 2 -
      X ^ 2 * (1 - X * lam))) * S_eq + 2 * X ^ 4 * (2 * X - 1) * lam_quad
  simp only [G, Ψ]
  linear_combination
    (-((2 - 6 * X + 9 * X ^ 3 - 3 * X ^ 4 + (-X ^ 3) * S) *
      (2 - 8 * X + 4 * X ^ 2 + 12 * X ^ 3 - 8 * X ^ 4 + 2 * X ^ 5 : ℚ⟦X⟧)⁻¹)) * hd +
    ((2 - 8 * X + 4 * X ^ 2 + 12 * X ^ 3 - 8 * X ^ 4 + 2 * X ^ 5 : ℚ⟦X⟧)⁻¹ * den⁻¹) * key +
    (((1 - X) * (1 - X * lam) - X ^ 2) * den⁻¹) * hQ

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff n G := by
  rw [G_eq, ← Φ_eq_Ψ, a_eq_g]
  simp [Φ]

/-- The recurrence for the coefficients of the g.f. (the former edition's theorem; the argument
follows the proof of oeis-a252354 on upstream main). -/
theorem G_rec : ∀ n : ℕ, 7 ≤ n →
    (-(n : ℚ) + 3) * coeff n G + (6 * (n : ℚ) - 21) * coeff (n - 1) G
      + (-7 * (n : ℚ) + 24) * coeff (n - 2) G
      + (-14 * (n : ℚ) + 72) * coeff (n - 3) G + (22 * (n : ℚ) - 102) * coeff (n - 4) G
      + (9 * (n : ℚ) - 69) * coeff (n - 5) G + (-10 * (n : ℚ) + 63) * coeff (n - 6) G
      + (3 * (n : ℚ) - 18) * coeff (n - 7) G = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have hS := S_sq
  unfold R at hS
  unfold G
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key :
      (-4 + 24 * X - 28 * X ^ 2 - 56 * X ^ 3 + 88 * X ^ 4 + 36 * X ^ 5 - 40 * X ^ 6
        + 12 * X ^ 7) * (X * d⁄dX ℚ G) + (12 - 60 * X + 40 * X ^ 2 + 120 * X ^ 3 - 56 * X ^ 4
        - 96 * X ^ 5 + 12 * X ^ 6 + 12 * X ^ 7) * G =
      12 - 52 * X + 12 * X ^ 2 + 108 * X ^ 3 - 12 * X ^ 4 - 60 * X ^ 5 := by
    refine mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) ?_
    linear_combination ((-2 * X ^ 3 + 4 * X ^ 4 + 6 * X ^ 5) * h2 - (-6 * X ^ 2 + 14 * X ^ 3
      + 24 * X ^ 4) * hG + (-X ^ 3) ^ 2 * (S * h1 - 2 * d⁄dX ℚ S * hS))
  have t (i : ℕ) : coeff i (X * d⁄dX ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h := congrArg (coeff (m + 7)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h / 4

end OMA.P_oeis_a252354_c2

open OMA.P_oeis_a252354_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a252354_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact G_rec n hn
