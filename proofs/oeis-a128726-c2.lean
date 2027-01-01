import OMAStatements.S_oeis_a128726_c2
import Mathlib

namespace OMA.P_oeis_a128726_c2

open OMA.S_oeis_a128726_c2 PowerSeries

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

lemma fac_cons (s t : Step) (p : List Step) :
    factors Step.L Step.L (s :: t :: p)
      = (if s = Step.L ∧ t = Step.L then 1 else 0) + factors Step.L Step.L (t :: p) := by
  simp [factors]

lemma fac_one (s : Step) : factors Step.L Step.L [s] = 0 := by simp [factors]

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

lemma fac_le : ∀ p : List Step, factors Step.L Step.L p ≤ p.length
  | [] => by simp [factors]
  | [s] => by simp [factors]
  | s :: t :: p => by
    have := fac_le (t :: p)
    rw [fac_cons]
    simp only [List.length_cons] at this ⊢
    split_ifs <;> omega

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

open Classical in
/-- The paths of length `L` from height `h` after a step `s`. -/
noncomputable def f (s : Step) (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W s h p then 1 else 0)).sum

open Classical in
/-- Their factors LL, counted in `s :: p`. -/
noncomputable def T (s : Step) (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W s h p then factors Step.L Step.L (s :: p) else 0)).sum

lemma f_zero (s : Step) (h : ℕ) : f s 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases h0 : h = 0 <;> simp [f, ws, W_nil, h0]

lemma T_zero (s : Step) (h : ℕ) : T s 0 h = 0 := by
  classical
  simp [T, ws, fac_one]

lemma f_lt (s : Step) (L h : ℕ) (hl : L < h) : f s L h = 0 := by
  classical
  rw [f, List.sum_eq_zero]
  intro z hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
  rw [mem_ws] at hp
  rw [if_neg]
  intro hw
  have := len_ge p h hw.1
  omega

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

lemma fU_succ (L h : ℕ) : f Step.U (L + 1) (h + 1) = f Step.U L (h + 2) + f Step.D L h := by
  classical
  simp [f, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_D, W_L, add_assoc]

lemma fU_succ0 (L : ℕ) : f Step.U (L + 1) 0 = f Step.U L 1 := by
  classical
  simp [f, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_D0, W_L0]

lemma fD_succ (L h : ℕ) : f Step.D (L + 1) (h + 1) = f Step.U L (h + 2) + f Step.D L h + f Step.L L h := by
  classical
  simp [f, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_D, W_L, add_assoc]

lemma fD_succ0 (L : ℕ) : f Step.D (L + 1) 0 = f Step.U L 1 := by
  classical
  simp [f, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_D0, W_L0]

lemma fL_succ (L h : ℕ) : f Step.L (L + 1) (h + 1) = f Step.D L h + f Step.L L h := by
  classical
  simp [f, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_D, W_L, add_assoc]

lemma fL_succ0 (L : ℕ) : f Step.L (L + 1) 0 = 0 := by
  classical
  simp [f, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_D0, W_L0]

lemma TU_succ (L h : ℕ) : T Step.U (L + 1) (h + 1) = T Step.U L (h + 2) + T Step.D L h := by
  classical
  simp only [T, f, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_U, W_D,
    W_L, fac_cons]
  simp [sum_ite_add, add_assoc]
  try ring

lemma TU_succ0 (L : ℕ) : T Step.U (L + 1) 0 = T Step.U L 1 := by
  classical
  simp only [T, f, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_U,
    W_D0, W_L0, fac_cons]
  simp [sum_ite_add]
  try ring

lemma TD_succ (L h : ℕ) : T Step.D (L + 1) (h + 1) = T Step.U L (h + 2) + T Step.D L h + T Step.L L h := by
  classical
  simp only [T, f, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_U, W_D,
    W_L, fac_cons]
  simp [sum_ite_add, add_assoc]
  try ring

lemma TD_succ0 (L : ℕ) : T Step.D (L + 1) 0 = T Step.U L 1 := by
  classical
  simp only [T, f, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_U,
    W_D0, W_L0, fac_cons]
  simp [sum_ite_add]
  try ring

lemma TL_succ (L h : ℕ) : T Step.L (L + 1) (h + 1) = T Step.D L h + T Step.L L h + f Step.L L h := by
  classical
  simp only [T, f, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_U, W_D,
    W_L, fac_cons]
  simp [sum_ite_add, add_assoc]
  try ring

lemma TL_succ0 (L : ℕ) : T Step.L (L + 1) 0 = 0 := by
  classical
  simp only [T, f, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_U,
    W_D0, W_L0, fac_cons]
  simp [sum_ite_add]
  try ring

/-- The generating functions by semilength. -/
noncomputable def Φ (s : Step) (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (f s (2 * m + h) h : ℚ)
noncomputable def Θ (s : Step) (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (T s (2 * m + h) h : ℚ)

lemma ΦU_succ (h : ℕ) : Φ Step.U (h + 1) = X * (Φ Step.U (h + 2)) + Φ Step.D h := by
  ext n
  simp only [Φ, Θ, coeff_mk, map_add]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, fU_succ]
  rcases n with _ | k
  · have h1 := f_lt Step.U h (h + 2) (by omega)
    have h2 := f_lt Step.U h (h + 2) (by omega)
    simp [h1, h2]
  · simp only [coeff_succ_X_mul, map_add, coeff_mk]
    rw [show 2 * (k + 1) + h = 2 * k + (h + 2) by ring]
    push_cast; ring

lemma ΦU_zero : Φ Step.U 0 = 1 + X * (Φ Step.U 1) := by
  ext n
  rcases n with _ | m
  · simp [Φ, Θ, f_zero, T_zero]
  · simp only [Φ, Θ, coeff_mk, map_add, coeff_one, coeff_succ_X_mul, if_neg (show m + 1 ≠ 0 by omega),
      zero_add, map_zero]
    rw [show 2 * (m + 1) + 0 = (2 * m + 1) + 1 by ring, fU_succ0]
    try push_cast
    try ring

lemma ΦD_succ (h : ℕ) : Φ Step.D (h + 1) = X * (Φ Step.U (h + 2)) + Φ Step.D h + Φ Step.L h := by
  ext n
  simp only [Φ, Θ, coeff_mk, map_add]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, fD_succ]
  rcases n with _ | k
  · have h1 := f_lt Step.U h (h + 2) (by omega)
    have h2 := f_lt Step.U h (h + 2) (by omega)
    simp [h1, h2]
  · simp only [coeff_succ_X_mul, map_add, coeff_mk]
    rw [show 2 * (k + 1) + h = 2 * k + (h + 2) by ring]
    push_cast; ring

lemma ΦD_zero : Φ Step.D 0 = 1 + X * (Φ Step.U 1) := by
  ext n
  rcases n with _ | m
  · simp [Φ, Θ, f_zero, T_zero]
  · simp only [Φ, Θ, coeff_mk, map_add, coeff_one, coeff_succ_X_mul, if_neg (show m + 1 ≠ 0 by omega),
      zero_add, map_zero]
    rw [show 2 * (m + 1) + 0 = (2 * m + 1) + 1 by ring, fD_succ0]
    try push_cast
    try ring

lemma ΦL_succ (h : ℕ) : Φ Step.L (h + 1) = Φ Step.D h + Φ Step.L h := by
  ext n
  simp only [Φ, Θ, coeff_mk, map_add]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, fL_succ]
  all_goals (try push_cast)
  all_goals (try ring)

lemma ΦL_zero : Φ Step.L 0 = 1 := by
  ext n
  rcases n with _ | m
  · simp [Φ, Θ, f_zero, T_zero]
  · simp only [Φ, Θ, coeff_mk, map_add, coeff_one, coeff_succ_X_mul, if_neg (show m + 1 ≠ 0 by omega),
      zero_add, map_zero]
    rw [show 2 * (m + 1) + 0 = (2 * m + 1) + 1 by ring, fL_succ0]
    try push_cast
    try ring

lemma ΘU_succ (h : ℕ) : Θ Step.U (h + 1) = X * (Θ Step.U (h + 2)) + Θ Step.D h := by
  ext n
  simp only [Φ, Θ, coeff_mk, map_add]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, TU_succ]
  rcases n with _ | k
  · have h1 := T_lt Step.U h (h + 2) (by omega)
    have h2 := f_lt Step.U h (h + 2) (by omega)
    simp [h1, h2]
  · simp only [coeff_succ_X_mul, map_add, coeff_mk]
    rw [show 2 * (k + 1) + h = 2 * k + (h + 2) by ring]
    push_cast; ring

lemma ΘU_zero : Θ Step.U 0 = X * (Θ Step.U 1) := by
  ext n
  rcases n with _ | m
  · simp [Φ, Θ, f_zero, T_zero]
  · simp only [Φ, Θ, coeff_mk, map_add, coeff_one, coeff_succ_X_mul, if_neg (show m + 1 ≠ 0 by omega),
      zero_add, map_zero]
    rw [show 2 * (m + 1) + 0 = (2 * m + 1) + 1 by ring, TU_succ0]
    try push_cast
    try ring

lemma ΘD_succ (h : ℕ) : Θ Step.D (h + 1) = X * (Θ Step.U (h + 2)) + Θ Step.D h + Θ Step.L h := by
  ext n
  simp only [Φ, Θ, coeff_mk, map_add]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, TD_succ]
  rcases n with _ | k
  · have h1 := T_lt Step.U h (h + 2) (by omega)
    have h2 := f_lt Step.U h (h + 2) (by omega)
    simp [h1, h2]
  · simp only [coeff_succ_X_mul, map_add, coeff_mk]
    rw [show 2 * (k + 1) + h = 2 * k + (h + 2) by ring]
    push_cast; ring

lemma ΘD_zero : Θ Step.D 0 = X * (Θ Step.U 1) := by
  ext n
  rcases n with _ | m
  · simp [Φ, Θ, f_zero, T_zero]
  · simp only [Φ, Θ, coeff_mk, map_add, coeff_one, coeff_succ_X_mul, if_neg (show m + 1 ≠ 0 by omega),
      zero_add, map_zero]
    rw [show 2 * (m + 1) + 0 = (2 * m + 1) + 1 by ring, TD_succ0]
    try push_cast
    try ring

lemma ΘL_succ (h : ℕ) : Θ Step.L (h + 1) = Θ Step.D h + Θ Step.L h + Φ Step.L h := by
  ext n
  simp only [Φ, Θ, coeff_mk, map_add]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, TL_succ]
  all_goals (try push_cast)
  all_goals (try ring)

lemma ΘL_zero : Θ Step.L 0 = 0 := by
  ext n
  rcases n with _ | m
  · simp [Φ, Θ, f_zero, T_zero]
  · simp only [Φ, Θ, coeff_mk, map_add, coeff_one, coeff_succ_X_mul, if_neg (show m + 1 ≠ 0 by omega),
      zero_add, map_zero]
    rw [show 2 * (m + 1) + 0 = (2 * m + 1) + 1 by ring, TL_succ0]
    try push_cast
    try ring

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

noncomputable def Di : ℚ⟦X⟧ := ((X - 2) ^ 3 * (X - 1) * (5 * X - 1))⁻¹
noncomputable def K : ℚ⟦X⟧ := (2 - X - X * ρ)⁻¹

lemma hDi : Di * ((X - 2) ^ 3 * (X - 1) * (5 * X - 1)) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp [← map_ofNat PowerSeries.C])
lemma hK : K * (2 - X - X * ρ) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp [← map_ofNat PowerSeries.C])

/-- The series of the paths after a D step, and the factor of those after a U step. -/
noncomputable def gg : ℚ⟦X⟧ := ρ - 1
noncomputable def b : ℚ⟦X⟧ := gg * K

lemma J1 : b * ρ - X * b * ρ ^ 2 - gg = 0 :=
  canc (2 - X - X * ρ) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [b, gg]; linear_combination (-ρ*(ρ - 1)*(X*ρ - 1)) * hK + (1 - ρ) * hq)

lemma J2 : gg * ρ - X * b * ρ ^ 2 - gg - 1 = 0 :=
  canc (2 - X - X * ρ) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [b, gg]; linear_combination (-X*ρ^2*(ρ - 1)) * hK + (-2*ρ) * hq)

lemma J3 : gg - 1 - X * b * ρ = 0 :=
  canc (2 - X - X * ρ) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [b, gg]; linear_combination (-X*ρ*(ρ - 1)) * hK + (-2) * hq)

/-- The candidate solution for the paths. -/
noncomputable def Ψ : Step → ℕ → ℚ⟦X⟧
  | Step.U, h => if h = 0 then gg else b * ρ ^ h
  | Step.D, h => gg * ρ ^ h
  | Step.L, h => ρ ^ h

lemma Φ_eq (h : ℕ) : Φ Step.U h = Ψ Step.U h ∧ Φ Step.D h = Ψ Step.D h ∧ Φ Step.L h = Ψ Step.L h := by
  have := uniq (fun h => Φ Step.U h - Ψ Step.U h) (fun h => Φ Step.D h - Ψ Step.D h)
    (fun h => Φ Step.L h - Ψ Step.L h)
    (by
      have e1 := ΦU_zero
      have e2 : Ψ Step.U 0 = 1 + X * Ψ Step.U 1 := by
        simp only [Ψ, if_true, one_ne_zero, if_false, pow_one]
        linear_combination J3
      linear_combination e1 - e2)
    (fun h => by
      have e1 := ΦU_succ h
      have n1 : h + 1 ≠ 0 := by omega
      have n2 : h + 2 ≠ 0 := by omega
      have e2 : Ψ Step.U (h + 1) = X * Ψ Step.U (h + 2) + Ψ Step.D h := by
        simp only [Ψ, n1, n2, if_false]
        linear_combination ρ ^ h * J1
      linear_combination e1 - e2)
    (by
      have e1 := ΦD_zero
      have e2 : Ψ Step.D 0 = 1 + X * Ψ Step.U 1 := by
        simp only [Ψ, one_ne_zero, if_false, pow_one, pow_zero, mul_one]
        linear_combination J3
      linear_combination e1 - e2)
    (fun h => by
      have e1 := ΦD_succ h
      have n2 : h + 2 ≠ 0 := by omega
      have e2 : Ψ Step.D (h + 1) = X * Ψ Step.U (h + 2) + Ψ Step.D h + Ψ Step.L h := by
        simp only [Ψ, n2, if_false]
        linear_combination ρ ^ h * J2
      linear_combination e1 - e2)
    (by
      have e1 := ΦL_zero
      have e2 : Ψ Step.L 0 = 1 := by simp [Ψ]
      linear_combination e1 - e2)
    (fun h => by
      have e1 := ΦL_succ h
      have e2 : Ψ Step.L (h + 1) = Ψ Step.D h + Ψ Step.L h := by
        simp only [Ψ, gg]; ring
      linear_combination e1 - e2)
  obtain ⟨a1, a2, a3⟩ := this h
  exact ⟨sub_eq_zero.1 a1, sub_eq_zero.1 a2, sub_eq_zero.1 a3⟩

noncomputable def pU : ℚ⟦X⟧ := (21*X^4 - 34*X^3 + 33*X^2 - 18*X + 2 + (-12*X^4 + 14*X^3 - 8*X^2 + 2*X) * ρ) * Di
noncomputable def qU : ℚ⟦X⟧ := (-7*X^4 + 4*X^3 - 2*X^2 + 4*X - 1 + (4*X^4 - 3*X^2 + X) * ρ) * Di
noncomputable def pD : ℚ⟦X⟧ := (-3*X^5 + 14*X^4 - 31*X^3 + 39*X^2 - 19*X + 2 + (X^5 - 3*X^4 + 5*X^3 - 7*X^2 + 2*X) * ρ) * Di
noncomputable def qD : ℚ⟦X⟧ := (3*X^5 - 10*X^4 + 13*X^3 - 15*X^2 + 11*X - 2 + (-X^5 + 8*X^3 - 9*X^2 + 2*X) * ρ) * Di
noncomputable def pL : ℚ⟦X⟧ := (5*X^4 - 11*X^3 - 3*X^2 + 11*X - 2 + (-5*X^4 + 16*X^3 - 13*X^2 + 2*X) * ρ) * Di
noncomputable def qL : ℚ⟦X⟧ := (-X^5 - 2*X^4 + 16*X^3 - 22*X^2 + 13*X - 2 + (2*X^5 - 8*X^4 + 13*X^3 - 11*X^2 + 2*X) * ρ) * Di
noncomputable def d0 : ℚ⟦X⟧ := (-3*X^5 + 19*X^4 - 42*X^3 + 36*X^2 - 8*X + (X^5 - 8*X^4 + 21*X^3 - 20*X^2 + 4*X) * ρ) * Di

noncomputable def u1 : ℚ⟦X⟧ := X * (pU + 2 * qU) * ρ ^ 2 + d0

lemma IhU : qU * ρ - (X * qU * ρ ^ 2 + qD) = 0 :=
  canc ((X - 2) ^ 3 * (X - 1) * (5 * X - 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pD, qD, pL, qL, d0, u1, b, gg]; linear_combination (-(X*ρ^2 - X*ρ - X - ρ + 2)*(4*X^4*ρ - 3*X^4 + 4*X^3 - 3*X^2*ρ - 5*X^2 + X*ρ + 5*X - 1)) * hDi + (-4*X^4*ρ + 3*X^4 - 4*X^3 + 3*X^2*ρ + 5*X^2 - X*ρ - 5*X + 1) * hq)

lemma IhD : qD * ρ - (X * qU * ρ ^ 2 + qD + qL) = 0 :=
  canc ((X - 2) ^ 3 * (X - 1) * (5 * X - 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pD, qD, pL, qL, d0, u1, b, gg]; linear_combination (-(X*ρ^2 - X*ρ - X - ρ + 2)*(4*X^4*ρ - 2*X^4 + 8*X^3 - 3*X^2*ρ - 13*X^2 + X*ρ + 11*X - 2)) * hDi + (-4*X^4*ρ + 2*X^4 - 8*X^3 + 3*X^2*ρ + 13*X^2 - X*ρ - 11*X + 2) * hq)

lemma IhL : qL * ρ - (qD + qL) = 0 :=
  canc ((X - 2) ^ 3 * (X - 1) * (5 * X - 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pD, qD, pL, qL, d0, u1, b, gg]; linear_combination ((X - 2)*(2*X^3 - 4*X^2 + 5*X - 1)*(X*ρ^2 - X*ρ - X - ρ + 2)) * hDi + ((X - 2)*(2*X^3 - 4*X^2 + 5*X - 1)) * hq)

lemma I0U : (pU + qU) * ρ - (X * (pU + 2 * qU) * ρ ^ 2 + pD) = 0 :=
  canc ((X - 2) ^ 3 * (X - 1) * (5 * X - 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pD, qD, pL, qL, d0, u1, b, gg]; linear_combination ((X*ρ^2 - X*ρ - X - ρ + 2)*(4*X^4*ρ - 3*X^4 - 14*X^3*ρ + 8*X^3 + 14*X^2*ρ - 15*X^2 - 4*X*ρ + 9*X - 1)) * hDi + (4*X^4*ρ - 3*X^4 - 14*X^3*ρ + 8*X^3 + 14*X^2*ρ - 15*X^2 - 4*X*ρ + 9*X - 1) * hq)

lemma I0D : (pD + qD) * ρ - (X * (pU + 2 * qU) * ρ ^ 2 + pD + pL) = 0 :=
  canc ((X - 2) ^ 3 * (X - 1) * (5 * X - 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pD, qD, pL, qL, d0, u1, b, gg]; linear_combination (X*(X - 2)*(X*ρ^2 - X*ρ - X - ρ + 2)*(4*X^2*ρ - 3*X^2 - 6*X*ρ + 7*X + 2*ρ - 2)) * hDi + (X*(X - 2)*(4*X^2*ρ - 3*X^2 - 6*X*ρ + 7*X + 2*ρ - 2)) * hq)

lemma I0L : (pL + qL) * ρ - (pD + pL + 1) = 0 :=
  canc ((X - 2) ^ 3 * (X - 1) * (5 * X - 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pD, qD, pL, qL, d0, u1, b, gg]; linear_combination ((X - 2)^2*(2*X^3*ρ^2 - 2*X^3*ρ + 3*X^3 - 5*X^2*ρ^2 + 3*X^2*ρ - 7*X^2 + X*ρ^2 + 4*X*ρ + 2*X - ρ)) * hDi + ((X - 2)^2*(2*X^2 - 5*X + 1)) * hq)

lemma I1 : d0 - X * u1 = 0 :=
  canc ((X - 2) ^ 3 * (X - 1) * (5 * X - 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pD, qD, pL, qL, d0, u1, b, gg]; linear_combination (X*(X - 2)*(X - 1)*(X*ρ^2 - X*ρ - X - ρ + 2)*(4*X^2*ρ - 3*X^2 - 2*X*ρ + 7*X - 2)) * hDi + (X*(X - 2)*(X - 1)*(4*X^2*ρ - 3*X^2 - 2*X*ρ + 7*X - 2)) * hq)

lemma I2 : (pD + qD) * ρ - (X * (pU + 2 * qU) * ρ ^ 2 + d0) = 0 :=
  canc ((X - 2) ^ 3 * (X - 1) * (5 * X - 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pD, qD, pL, qL, d0, u1, b, gg]; linear_combination (X*(X - 2)*(X*ρ^2 - X*ρ - X - ρ + 2)*(4*X^2*ρ - 3*X^2 - 6*X*ρ + 7*X + 2*ρ - 2)) * hDi + (X*(X - 2)*(4*X^2*ρ - 3*X^2 - 6*X*ρ + 7*X + 2*ρ - 2)) * hq)

lemma I3 : (pL + qL) * ρ - (d0 + 1) = 0 :=
  canc ((X - 2) ^ 3 * (X - 1) * (5 * X - 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pD, qD, pL, qL, d0, u1, b, gg]; linear_combination ((X - 2)^2*(2*X^3*ρ^2 - 2*X^3*ρ + 3*X^3 - 5*X^2*ρ^2 + 3*X^2*ρ - 7*X^2 + X*ρ^2 + 4*X*ρ + 2*X - ρ)) * hDi + ((X - 2)^2*(2*X^2 - 5*X + 1)) * hq)

/-- The candidate solution for the totals. -/
noncomputable def Θc : Step → ℕ → ℚ⟦X⟧
  | Step.U, h => if h = 0 then X * (u1) else if h = 1 then u1 else (pU + qU * (h : ℚ⟦X⟧)) * ρ ^ h
  | Step.D, h => if h = 0 then d0 else (pD + qD * (h : ℚ⟦X⟧)) * ρ ^ h
  | Step.L, h => if h = 0 then 0 else (pL + qL * (h : ℚ⟦X⟧)) * ρ ^ h

lemma Θ_eq (h : ℕ) : Θ Step.U h = Θc Step.U h ∧ Θ Step.D h = Θc Step.D h ∧ Θ Step.L h = Θc Step.L h := by
  have hΦ : ∀ s h, Φ s h = Ψ s h := fun s h => by
    rcases s with _ | _ | _
    · exact (Φ_eq h).1
    · exact (Φ_eq h).2.1
    · exact (Φ_eq h).2.2
  have := uniq (fun h => Θ Step.U h - Θc Step.U h) (fun h => Θ Step.D h - Θc Step.D h)
    (fun h => Θ Step.L h - Θc Step.L h)
    (by
      have e1 := ΘU_zero
      try simp only [hΦ] at e1
      have e2 : Θc Step.U 0 = X * (Θc Step.U 1) := by
        simp only [Θc, Ψ, if_true, one_ne_zero, if_false, pow_one]
        try ring
      linear_combination e1 - e2)
    (fun h => by
      have e1 := ΘU_succ h
      try simp only [hΦ] at e1
      have e2 : Θc Step.U (h + 1) = X * (Θc Step.U (h + 2)) + Θc Step.D h := by
        rcases h with _ | k
        · simp only [Θc, Ψ, if_true, one_ne_zero, if_false, zero_add, pow_one, pow_zero, mul_one,
            show (0 : ℕ) + 2 = 2 by rfl, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
            Nat.cast_ofNat, Nat.cast_one]
          unfold u1; ring
        · have n1 : k + 1 ≠ 0 := by omega
          have n2 : k + 1 + 1 ≠ 0 := by omega
          have n3 : k + 1 + 2 ≠ 0 := by omega
          have m2 : k + 1 + 1 ≠ 1 := by omega
          have m3 : k + 1 + 2 ≠ 1 := by omega
          simp only [Θc, Ψ, n1, n2, n3, m2, m3, if_false]
          push_cast
          linear_combination ρ ^ (k + 1) * I0U + ((k : ℚ⟦X⟧) + 1) * ρ ^ (k + 1) * IhU
      linear_combination e1 - e2)
    (by
      have e1 := ΘD_zero
      try simp only [hΦ] at e1
      have e2 : Θc Step.D 0 = X * (Θc Step.U 1) := by
        simp only [Θc, Ψ, if_true, one_ne_zero, if_false, pow_one]
        linear_combination I1
      linear_combination e1 - e2)
    (fun h => by
      have e1 := ΘD_succ h
      try simp only [hΦ] at e1
      have e2 : Θc Step.D (h + 1) = X * (Θc Step.U (h + 2)) + Θc Step.D h + Θc Step.L h := by
        rcases h with _ | k
        · simp only [Θc, Ψ, if_true, one_ne_zero, if_false, zero_add, pow_one, pow_zero, mul_one,
            show (0 : ℕ) + 2 = 2 by rfl, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
            Nat.cast_ofNat, Nat.cast_one]
          linear_combination I2
        · have n1 : k + 1 ≠ 0 := by omega
          have n2 : k + 1 + 1 ≠ 0 := by omega
          have n3 : k + 1 + 2 ≠ 0 := by omega
          have m2 : k + 1 + 1 ≠ 1 := by omega
          have m3 : k + 1 + 2 ≠ 1 := by omega
          simp only [Θc, Ψ, n1, n2, n3, m2, m3, if_false]
          push_cast
          linear_combination ρ ^ (k + 1) * I0D + ((k : ℚ⟦X⟧) + 1) * ρ ^ (k + 1) * IhD
      linear_combination e1 - e2)
    (by
      have e1 := ΘL_zero
      try simp only [hΦ] at e1
      have e2 : Θc Step.L 0 = 0 := by
        simp only [Θc, Ψ, if_true, one_ne_zero, if_false, pow_one]
        try ring
      linear_combination e1 - e2)
    (fun h => by
      have e1 := ΘL_succ h
      try simp only [hΦ] at e1
      have e2 : Θc Step.L (h + 1) = Θc Step.D h + Θc Step.L h + Ψ Step.L h := by
        rcases h with _ | k
        · simp only [Θc, Ψ, if_true, one_ne_zero, if_false, zero_add, pow_one, pow_zero, mul_one,
            show (0 : ℕ) + 2 = 2 by rfl, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
            Nat.cast_ofNat, Nat.cast_one]
          linear_combination I3
        · have n1 : k + 1 ≠ 0 := by omega
          have n2 : k + 1 + 1 ≠ 0 := by omega
          have n3 : k + 1 + 2 ≠ 0 := by omega
          have m2 : k + 1 + 1 ≠ 1 := by omega
          have m3 : k + 1 + 2 ≠ 1 := by omega
          simp only [Θc, Ψ, n1, n2, n3, m2, m3, if_false]
          push_cast
          linear_combination ρ ^ (k + 1) * I0L + ((k : ℚ⟦X⟧) + 1) * ρ ^ (k + 1) * IhL
      linear_combination e1 - e2)
  obtain ⟨a1, a2, a3⟩ := this h
  exact ⟨sub_eq_zero.1 a1, sub_eq_zero.1 a2, sub_eq_zero.1 a3⟩

lemma G_eq : G = d0 := by
  have hQ : (8 - 56 * X + 90 * X ^ 2 - 52 * X ^ 3 + 10 * X ^ 4 : ℚ⟦X⟧) * (8 - 56 * X + 90 * X ^ 2 - 52 * X ^ 3 + 10 * X ^ 4 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have key : ((X - 2) ^ 3 * (X - 1) * (5 * X - 1)) * (d0 * (8 - 56 * X + 90 * X ^ 2 - 52 * X ^ 3 + 10 * X ^ 4) - (-2 + 15 * X - 29 * X ^ 2 + 21 * X ^ 3 - 5 * X ^ 4 + (2 - 9 * X + 6 * X ^ 2 - X ^ 3) * S)) = 0 := by
    rw [S_eq]
    simp only [d0]
    linear_combination (2*X*(X - 2)^4*(X - 1)*(5*X - 1)*(X^2*ρ - 3*X^2 - 4*X*ρ + 7*X + ρ - 2)) * hDi
  have k2 := canc _ _ (by simp [← map_ofNat PowerSeries.C]) key
  have k3 : d0 * (8 - 56 * X + 90 * X ^ 2 - 52 * X ^ 3 + 10 * X ^ 4) = -2 + 15 * X - 29 * X ^ 2 + 21 * X ^ 3 - 5 * X ^ 4 + (2 - 9 * X + 6 * X ^ 2 - X ^ 3) * S := by linear_combination k2
  rw [G, ← k3, mul_assoc, hQ, mul_one]

open Classical in
/-- The factors LL of all skew Dyck paths of length `L`. -/
noncomputable def T0 (L : ℕ) : ℕ :=
  ((ws L).map (fun p => if IsSkewPath 0 p ∧ NoOverlap p then factors Step.L Step.L p else 0)).sum

lemma T0_zero : T0 0 = 0 := by
  classical
  simp [T0, ws, factors]

lemma T0_succ (L : ℕ) : T0 (L + 1) = T Step.U L 1 := by
  classical
  simp [T0, T, ws, List.map_append, List.sum_append, Function.comp_def, W, IsSkewPath]
  congr 1
  apply List.map_congr_left
  intro p _
  by_cases h : IsSkewPath 1 p ∧ NoOverlap (Step.U :: p) <;> simp [h]

lemma a_eq (n : ℕ) : a n = T0 (2 * n) := by
  classical
  let Tt : Finset (List Step × ℕ) :=
    ((ws (2 * n)).toFinset ×ˢ Finset.range (2 * n)).filter
      (fun q => (IsSkewPath 0 q.1 ∧ NoOverlap q.1) ∧ q.2 < factors Step.L Step.L q.1)
  have e : {q : List Step × ℕ // q.1.length = 2 * n ∧ IsSkewPath 0 q.1 ∧ NoOverlap q.1 ∧
      q.2 < factors Step.L Step.L q.1} ≃ {q // q ∈ Tt} :=
    Equiv.subtypeEquivRight (fun q => by
      simp only [Tt, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, mem_ws,
        Finset.mem_range]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨h1, by have := fac_le q.1; omega⟩, ⟨h2, h3⟩, h4⟩
      · rintro ⟨⟨h1, _⟩, ⟨h2, h3⟩, h4⟩
        exact ⟨h1, h2, h3, h4⟩)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_filter,
    Finset.sum_product, T0, ← List.sum_toFinset _ (nodup_ws _)]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [List.mem_toFinset, mem_ws] at hp
  by_cases hW : IsSkewPath 0 p ∧ NoOverlap p
  · have hf := fac_le p
    have hr : (Finset.range (2 * n)).filter (fun i => i < factors Step.L Step.L p) =
        Finset.range (factors Step.L Step.L p) := by
      ext i; simp; omega
    simp only [hW, and_self, true_and, if_true]
    rw [← Finset.card_filter, hr, Finset.card_range]
  · simp [hW]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff n G := by
  rw [G_eq, a_eq]
  have hd : d0 = X * u1 := by linear_combination I1
  rcases n with _ | m
  · simp [T0_zero, hd]
  · rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, T0_succ, hd, coeff_succ_X_mul]
    have h := congrArg (coeff m) (Θ_eq 1).1
    simp only [Θ, Θc, coeff_mk, one_ne_zero, if_false, if_true] at h
    exact h

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff n G

noncomputable abbrev Dd := d⁄dX ℚ

lemma dd (n : ℕ) [n.AtLeastTwo] : Dd (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * Dd T = (2 * S ^ 2 * Dd V + V * Dd (S ^ 2)) * T := by
  rw [q]; simp; ring

/-- Mathar's recurrence for the coefficients of the g.f. (the former edition's theorem; the
proof is the one on main, by the former edition's prover). -/
theorem pa_rec : ∀ n : ℕ, 3 ≤ n →
    (2 * (n : ℚ) ^ 3 - 12 * (n : ℚ) ^ 2 + 18 * (n : ℚ)) * pa n
      + (-13 * (n : ℚ) ^ 3 + 84 * (n : ℚ) ^ 2 - 167 * (n : ℚ) + 100) * pa (n - 1)
      + (16 * (n : ℚ) ^ 3 - 109 * (n : ℚ) ^ 2 + 239 * (n : ℚ) - 170) * pa (n - 2)
      + (-5 * (n : ℚ) ^ 3 + 35 * (n : ℚ) ^ 2 - 80 * (n : ℚ) + 60) * pa (n - 3) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold pa G
  set A := (-2 + 15 * X - 29 * X ^ 2 + 21 * X ^ 3 - 5 * X ^ 4 + (2 - 9 * X + 6 * X ^ 2 - X ^ 3) * S) * (8 - 56 * X + 90 * X ^ 2 - 52 * X ^ 3 + 10 * X ^ 4)⁻¹ with e
  have q : C 8 * Dd (Dd (Dd A)) * X ^ 2 - C 52 * Dd (Dd (Dd A)) * X ^ 3 + C 64 * Dd (Dd (Dd A)) * X ^ 4 - C 20 * Dd (Dd (Dd A)) * X ^ 5 - C 24 * Dd (Dd A) * X + C 24 * Dd (Dd A) * X ^ 2 + C 140 * Dd (Dd A) * X ^ 3 - C 100 * Dd (Dd A) * X ^ 4 + C 32 * Dd A - C 24 * Dd A * X - C 8 * Dd A * X ^ 2 - C 80 * Dd A * X ^ 3 + C 16 * A =
      0 := mul_left_cancel₀ (a := (16 - 448 * X + 5416 * X ^ 2 - 37144 * X ^ 3 + 160105 * X ^ 4 - 455938 * X ^ 5 + 882765 * X ^ 6 - 1184256 * X ^ 7 + 1112958 * X ^ 8 - 734252 * X ^ 9 + 336974 * X ^ 10 - 104936 * X ^ 11 + 21065 * X ^ 12 - 2450 * X ^ 13 + 125 * X ^ 14 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := ode S (2 - 9 * X + 6 * X ^ 2 - X ^ 3) (A * (8 - 56 * X + 90 * X ^ 2 - 52 * X ^ 3 + 10 * X ^ 4) - (-2 + 15 * X - 29 * X ^ 2 + 21 * X ^ 3 - 5 * X ^ 4)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg Dd h
    have h3 := congrArg Dd h2
    simp [s, R, dd] at h h2 h3
    simp only [map_ofNat, map_one]
    linear_combination (4 * X ^ 2 - 68 * X ^ 3 + 445 * X ^ 4 - 1420 * X ^ 5 + 2363 * X ^ 6 - 2140 * X ^ 7 + 1051 * X ^ 8 - 260 * X ^ 9 + 25 * X ^ 10) * h3 + (-12 * X + 276 * X ^ 2 - 2291 * X ^ 3 + 8932 * X ^ 4 - 17755 * X ^ 5 + 18876 * X ^ 6 - 10721 * X ^ 7 + 3020 * X ^ 8 - 325 * X ^ 9) * h2 + (16 - 384 * X + 3688 * X ^ 2 - 16753 * X ^ 3 + 38493 * X ^ 4 - 47350 * X ^ 5 + 31066 * X ^ 6 - 10065 * X ^ 7 + 1225 * X ^ 8) * h)
  have c := congrArg (coeff (k + 2)) q
  rcases k with _ | _ | _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c

end OMA.P_oeis_a128726_c2

open OMA.P_oeis_a128726_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a128726_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact pa_rec n hn
