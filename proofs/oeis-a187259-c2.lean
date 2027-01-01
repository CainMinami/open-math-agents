import OMAStatements.S_oeis_a187259_c2
import Mathlib

open PowerSeries

theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 3000000 in
/-- The corrected recurrence for the coefficients of every such G (the former edition's theorem;
the proof is the one on main). -/
theorem pa_rec : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T * (T - 1) →
    G * ((1 - X) * (1 - X ^ 2 * T ^ 2)) = X ^ 5 * T ^ 2 * (3 * T - 1) * (T - 1) →
    ∀ n : ℕ, 8 ≤ n →
      (187991 + 145023 * (n : ℚ) - 42968 * (n : ℚ) ^ 2) * coeff n G + (187991 + 888062 * (n : ℚ) - 33354 * (n : ℚ) ^ 2) * coeff (n - 1) G +
        (6148317 - 5596253 * (n : ℚ) + 587317 * (n : ℚ) ^ 2) * coeff (n - 2) G + (-11020859 + 5720814 * (n : ℚ) - 549823 * (n : ℚ) ^ 2) * coeff (n - 3) G +
        (8169148 - 2521427 * (n : ℚ) + 176865 * (n : ℚ) ^ 2) * coeff (n - 4) G + (-18005842 + 6446371 * (n : ℚ) - 587317 * (n : ℚ) ^ 2) * coeff (n - 5) G +
        (19290494 - 6850333 * (n : ℚ) + 592791 * (n : ℚ) ^ 2) * coeff (n - 6) G + (-4957240 + 1767743 * (n : ℚ) - 143511 * (n : ℚ) ^ 2) * coeff (n - 7) G = 0 := by
  intro T G hT hG n hn
  have hP : (X*(X - 1)^2*(X^2 - 3*X + 1)*(X^2 + X + 1))*G^2 +
      ((X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)*(2*X^3 - 2*X^2 + 6*X - 3))*G +
      (X^6*(2*X^2 - 3*X - 6)) = 0 := by
    let L : ℚ⟦X⟧ := (1-X)*(1-X^2*T^2)
    have nz : L ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      simp [L] at hc
    apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    let R : ℚ⟦X⟧ := X^5*T^2*(3*T-1)*(T-1)
    linear_combination
      (-X^5*(X - 1)^2*(9*T^6*X^8 - 18*T^6*X^7 - 9*T^6*X^6 - 18*T^6*X^5 + 9*T^6*X^4 - 15*T^5*X^8 +
        21*T^5*X^7 + 42*T^5*X^6 + 21*T^5*X^5 - 6*T^5*X^4 - 27*T^5*X^3 + 9*T^5*X^2 + 7*T^4*X^8 -
        2*T^4*X^7 - 43*T^4*X^6 - 2*T^4*X^5 - 5*T^4*X^4 + 36*T^4*X^3 - 12*T^4*X^2 - T^3*X^8 - T^3*X^7 +
        13*T^3*X^6 + 2*T^3*X^5 - 28*T^3*X^4 - 6*T^3*X^3 - 3*T^3*X^2 + 27*T^3*X - 9*T^3 - T^2*X^6 -
        8*T^2*X^5 + 25*T^2*X^4 + 2*T^2*X^3 + 20*T^2*X^2 - 18*T^2*X + 3*T^2 + 2*T*X^5 - 5*T*X^4 - T*X^3 +
        3*T*X^2 - 6*T*X + 2*X^3 - 3*X^2 - 6*X)) * hT +
      (((X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)*(2*X^3 - 2*X^2 + 6*X - 3))*L + (X*(X - 1)^2*(X^2 -
        3*X + 1)*(X^2 + X + 1))*(G*L+R)) * hG
  -- Reduce implicit differentiation modulo the algebraic equation.
  have nz : ((2*X*(X - 1)^2*(X^2 - 3*X + 1)*(X^2 + X + 1))*G +
      ((X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)*(2*X^3 - 2*X^2 + 6*X - 3)) : ℚ⟦X⟧) ≠ 0 := by
    have h0 : constantCoeff G = 0 := by simpa using congrArg constantCoeff hG
    intro h
    have hc := congrArg constantCoeff h
    norm_num [h0, map_ofNat] at hc
  have dp := congrArg (derivative ℚ) hP
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dp
  have r : X*(X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)*(2*X^5 - 6*X^4 + 4*X^3 - 5*X^2 + 9*X - 3) * derivative ℚ G =
      (2*X^10 - 10*X^9 + 14*X^8 - 2*X^7 - 17*X^6 + 25*X^5 - 10*X^4 + 11*X^3 - 22*X^2 + 15*X - 3)*G +
      (2*X^6*(X^4 + X^3 - 17*X^2 + 9*X + 21)) := by
    apply mul_left_cancel₀ nz
    linear_combination (X*(X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)*(2*X^5 - 6*X^4 + 4*X^3 - 5*X^2 + 9*X - 3)) * dp -
      ((X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)*(18*X^5 - 42*X^4 + 20*X^3 - 15*X^2 + 9*X + 3)) * hP
  have dr := congrArg (derivative ℚ) r
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dr
  have ode : (-42968 * X ^ 2 - 33354 * X ^ 3 + 587317 * X ^ 4 - 549823 * X ^ 5 + 176865 * X ^ 6 - 587317 * X ^ 7 + 592791 * X ^ 8 - 143511 * X ^ 9) * derivative ℚ (derivative ℚ G) + (102055 * X + 788000 * X ^ 2 - 2659668 * X ^ 3 + 1872053 * X ^ 4 - 929642 * X ^ 5 - 14116 * X ^ 6 + 855950 * X ^ 7 - 384922 * X ^ 8) * derivative ℚ G + (187991 + 1042699 * X - 2694921 * X ^ 2 + 1193176 * X ^ 3 + 913280 * X ^ 4 - 456912 * X ^ 5 - 471028 * X ^ 6 + 384922 * X ^ 7) * G =
      -977438 * X ^ 6 - 384922 * X ^ 7 := by
    have hq : (2*X^5 - 6*X^4 + 4*X^3 - 5*X^2 + 9*X - 3 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ hq
    linear_combination
      (-X*(143511*X^2 - 162258*X - 42968)) * dr +
      (1050188*X^2 - 1203841*X - 187991) * r
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_X_pow, coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero] <;>
    linear_combination e

namespace OMA.P_oeis_a187259_c2

open OMA.S_oeis_a187259_c2 PowerSeries

/-- Paths from height `h` after a step `s`. -/
def W (s : Step) (h : ℕ) (p : List Step) : Prop := IsMotzkin h p ∧ Peakless (s :: p)

lemma W_nil (s : Step) (h : ℕ) : W s h [] ↔ h = 0 := by cases s <;> simp [W, IsMotzkin, Peakless]

lemma W_U (s : Step) (h : ℕ) (p : List Step) : W s h (Step.U :: p) ↔ W Step.U (h + 1) p := by
  cases s <;> simp [W, IsMotzkin, Peakless]

lemma W_H (s : Step) (h : ℕ) (p : List Step) : W s h (Step.H :: p) ↔ W Step.H h p := by
  cases s <;> simp [W, IsMotzkin, Peakless]

lemma W_D (s : Step) (h : ℕ) (p : List Step) :
    W s (h + 1) (Step.D :: p) ↔ s ≠ Step.U ∧ W Step.H h p := by
  cases s <;> simp [W, IsMotzkin, Peakless]

lemma W_D0 (s : Step) (p : List Step) : ¬ W s 0 (Step.D :: p) := by simp [W, IsMotzkin]

lemma W_UD (h : ℕ) (p : List Step) : ¬ W Step.U h (Step.D :: p) := by
  rcases h with _ | h
  · exact W_D0 _ _
  · simp [W_D]

/-- The first step is H and the next step that is not H is U. -/
def u1 : List Step → Bool
  | Step.H :: q => nextIs Step.U q
  | _ => false

/-- The first step is H and a step that is not H follows the H steps. -/
def x1 : List Step → Bool
  | Step.H :: q => nextIs Step.U q || nextIs Step.D q
  | _ => false

lemma plat_H (p : List Step) : plat (Step.H :: p) = plat p := by
  rcases p with _ | ⟨s, q⟩
  · simp [plat]
  · simp [plat]
lemma plat_U (p : List Step) : plat (Step.U :: p) = plat p + (if u1 p then 1 else 0) := by
  rcases p with _ | ⟨s, q⟩
  · simp [plat, u1]
  · rcases s
    · simp [plat, u1]
    · cases hb : nextIs Step.U q <;> (simp [plat, u1, plat_H, hb]; try omega)
    · simp [plat, u1]
lemma plat_D (p : List Step) : plat (Step.D :: p) = plat p + (if x1 p then 1 else 0) := by
  rcases p with _ | ⟨s, q⟩
  · simp [plat, x1]
  · rcases s
    · simp [plat, x1]
    · cases hb : (nextIs Step.U q || nextIs Step.D q) <;> (simp only [plat, x1, plat_H, hb]; simp; try omega)
    · simp [plat, x1]

lemma plat_le : ∀ p : List Step, plat p ≤ p.length
  | [] => by simp [plat]
  | Step.H :: r => by have := plat_le r; rw [plat_H]; simp only [List.length_cons]; omega
  | Step.U :: r => by
    have := plat_le r
    have h1 : (if u1 r then 1 else 0) ≤ r.length := by
      rcases r with _ | ⟨s, q⟩
      · simp [u1]
      · split_ifs <;> simp
    rw [plat_U]; simp only [List.length_cons]
    split_ifs at h1 ⊢ <;> omega
  | Step.D :: r => by
    have := plat_le r
    have h1 : (if x1 r then 1 else 0) ≤ r.length := by
      rcases r with _ | ⟨s, q⟩
      · simp [x1]
      · split_ifs <;> simp
    rw [plat_D]; simp only [List.length_cons]
    split_ifs at h1 ⊢ <;> omega

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons Step.H)
      ++ (ws n).map (List.cons Step.D)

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

lemma sum_ite_add1 (l : List (List Step)) (P : List Step → Prop) [DecidablePred P]
    (F G : List Step → ℕ) :
    (l.map fun p => if P p then F p + G p else 0).sum
      = (l.map fun p => if P p then F p else 0).sum + (l.map fun p => if P p then G p else 0).sum := by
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
/-- Their subwords. -/
noncomputable def T (s : Step) (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W s h p then plat p else 0)).sum

open Classical in
/-- The paths after an H step whose first step that is not H is U. -/
noncomputable def KU (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W Step.H h p then (if nextIs Step.U p then 1 else 0) else 0)).sum

open Classical in
/-- The paths after an H step that have a step that is not H. -/
noncomputable def KX (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W Step.H h p then (if nextIs Step.U p || nextIs Step.D p then 1 else 0) else 0)).sum

open Classical in
noncomputable def NU (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W Step.U h p then (if u1 p then 1 else 0) else 0)).sum

open Classical in
noncomputable def ND (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if W Step.H h p then (if x1 p then 1 else 0) else 0)).sum

lemma f_zero (s : Step) (h : ℕ) : f s 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases h0 : h = 0 <;> simp [f, ws, W_nil, h0]

lemma T_zero (s : Step) (h : ℕ) : T s 0 h = 0 := by
  classical
  simp [T, ws, plat]

lemma KU_zero (h : ℕ) : KU 0 h = 0 := by
  classical
  simp [KU, ws, nextIs]

lemma KX_zero (h : ℕ) : KX 0 h = 0 := by
  classical
  simp [KX, ws, nextIs]

lemma NU_zero (h : ℕ) : NU 0 h = 0 := by
  classical
  simp [NU, ws, u1]

lemma ND_zero (h : ℕ) : ND 0 h = 0 := by
  classical
  simp [ND, ws, x1]

lemma fU_succ (L h : ℕ) : f Step.U (L + 1) h = f Step.U L (h + 1) + f Step.H L h := by
  classical
  simp [f, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_H, W_UD]

lemma fH_succ (L h : ℕ) :
    f Step.H (L + 1) (h + 1) = f Step.U L (h + 2) + f Step.H L (h + 1) + f Step.H L h := by
  classical
  simp [f, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_H, W_D, add_assoc]

lemma fH_succ0 (L : ℕ) : f Step.H (L + 1) 0 = f Step.U L 1 + f Step.H L 0 := by
  classical
  simp [f, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_H, W_D0]

lemma TU_succ (L h : ℕ) : T Step.U (L + 1) h = (T Step.U L (h + 1) + NU L (h + 1)) + T Step.H L h := by
  classical
  simp only [T, NU, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_U, W_H,
    W_UD, plat_U, plat_H, if_false]
  rw [sum_ite_add1]
  simp

lemma TH_succ (L h : ℕ) :
    T Step.H (L + 1) (h + 1) = (T Step.U L (h + 2) + NU L (h + 2)) + T Step.H L (h + 1) + (T Step.H L h + ND L h) := by
  classical
  simp only [T, NU, ND, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_U, W_H,
    W_D, plat_U, plat_H, plat_D]
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
  rw [sum_ite_add1, sum_ite_add1]

lemma TH_succ0 (L : ℕ) : T Step.H (L + 1) 0 = (T Step.U L 1 + NU L 1) + T Step.H L 0 := by
  classical
  simp only [T, NU, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_U, W_H,
    W_D0, plat_U, plat_H, if_false]
  rw [sum_ite_add1]
  simp

lemma KU_succ (L h : ℕ) : KU (L + 1) h = f Step.U L (h + 1) + KU L h := by
  classical
  rcases h with _ | h
  all_goals simp [KU, f, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_H, W_D0, W_D, nextIs]
  all_goals (congr 1; try (apply List.map_congr_left; intro p _; split_ifs <;> first | rfl | simp_all))

lemma KX_succ0 (L : ℕ) : KX (L + 1) 0 = f Step.U L 1 + KX L 0 := by
  classical
  simp [KX, f, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_H, W_D0, nextIs]
  all_goals (congr 1; try (apply List.map_congr_left; intro p _; split_ifs <;> first | rfl | simp_all))

lemma KX_succ (L h : ℕ) : KX (L + 1) (h + 1) = f Step.U L (h + 2) + KX L (h + 1) + f Step.H L h := by
  classical
  simp [KX, f, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_H, W_D, nextIs, add_assoc]
  all_goals (congr 1; try (apply List.map_congr_left; intro p _; split_ifs <;> first | rfl | simp_all))

lemma NU_succ (L h : ℕ) : NU (L + 1) h = KU L h := by
  classical
  rcases h with _ | h
  all_goals simp [NU, KU, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_H, W_D0, W_UD, u1]
  all_goals (congr 1; try (apply List.map_congr_left; intro p _; split_ifs <;> first | rfl | simp_all))

lemma ND_succ (L h : ℕ) : ND (L + 1) h = KX L h := by
  classical
  rcases h with _ | h
  all_goals simp [ND, KX, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_H, W_D0, W_D, x1]
  all_goals (congr 1; try (apply List.map_congr_left; intro p _; split_ifs <;> first | rfl | simp_all))

/-- The generating functions by length. -/
noncomputable def Φ (s : Step) (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun L => (f s L h : ℚ)
noncomputable def Θ (s : Step) (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun L => (T s L h : ℚ)
noncomputable def KUs (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun L => (KU L h : ℚ)
noncomputable def KXs (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun L => (KX L h : ℚ)
noncomputable def NUs (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun L => (NU L h : ℚ)
noncomputable def NDs (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun L => (ND L h : ℚ)

lemma ΦU_eq (h : ℕ) : Φ Step.U h = C (if h = 0 then 1 else 0) + X * (Φ Step.U (h + 1) + Φ Step.H h) := by
  ext n
  rcases n with _ | n
  · by_cases h0 : h = 0 <;> simp [Φ, f_zero, h0]
  · rw [map_add, coeff_succ_X_mul, coeff_C, if_neg (by omega)]
    simp only [Φ, coeff_mk, map_add, fU_succ]
    push_cast; ring

lemma ΦH_succ (h : ℕ) : Φ Step.H (h + 1) = X * (Φ Step.U (h + 2) + Φ Step.H (h + 1) + Φ Step.H h) := by
  ext n
  rcases n with _ | n
  · simp [Φ, f_zero]
  · rw [coeff_succ_X_mul]
    simp only [Φ, coeff_mk, map_add, fH_succ]
    push_cast; ring

lemma ΦH_zero : Φ Step.H 0 = 1 + X * (Φ Step.U 1 + Φ Step.H 0) := by
  ext n
  rcases n with _ | n
  · simp [Φ, f_zero]
  · rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (by omega)]
    simp only [Φ, coeff_mk, map_add, fH_succ0]
    push_cast; ring

lemma ΘU_eq (h : ℕ) : Θ Step.U h = X * ((Θ Step.U (h + 1) + NUs (h + 1)) + Θ Step.H h) := by
  ext n
  rcases n with _ | n
  · simp [Θ, T_zero]
  · rw [coeff_succ_X_mul]
    simp only [Θ, NUs, coeff_mk, map_add, TU_succ]
    push_cast; ring

lemma ΘH_succ (h : ℕ) : Θ Step.H (h + 1)
    = X * ((Θ Step.U (h + 2) + NUs (h + 2)) + Θ Step.H (h + 1) + (Θ Step.H h + NDs h)) := by
  ext n
  rcases n with _ | n
  · simp [Θ, T_zero]
  · rw [coeff_succ_X_mul]
    simp only [Θ, NUs, NDs, coeff_mk, map_add, TH_succ]
    push_cast; ring

lemma ΘH_zero : Θ Step.H 0 = X * ((Θ Step.U 1 + NUs 1) + Θ Step.H 0) := by
  ext n
  rcases n with _ | n
  · simp [Θ, T_zero]
  · rw [coeff_succ_X_mul]
    simp only [Θ, NUs, coeff_mk, map_add, TH_succ0]
    push_cast; ring

lemma KUs_eq (h : ℕ) : KUs h = X * (Φ Step.U (h + 1) + KUs h) := by
  ext n
  rcases n with _ | n
  · simp [KUs, KU_zero]
  · rw [coeff_succ_X_mul]
    simp only [KUs, Φ, coeff_mk, map_add, KU_succ]
    push_cast; ring

lemma KXs_zero : KXs 0 = X * (Φ Step.U 1 + KXs 0) := by
  ext n
  rcases n with _ | n
  · simp [KXs, KX_zero]
  · rw [coeff_succ_X_mul]
    simp only [KXs, Φ, coeff_mk, map_add, KX_succ0]
    push_cast; ring

lemma KXs_succ (h : ℕ) : KXs (h + 1) = X * (Φ Step.U (h + 2) + KXs (h + 1) + Φ Step.H h) := by
  ext n
  rcases n with _ | n
  · simp [KXs, KX_zero]
  · rw [coeff_succ_X_mul]
    simp only [KXs, Φ, coeff_mk, map_add, KX_succ]
    push_cast; ring

lemma NUs_eq (h : ℕ) : NUs h = X * KUs h := by
  ext n
  rcases n with _ | n
  · simp [NUs, NU_zero]
  · rw [coeff_succ_X_mul]
    simp only [NUs, KUs, coeff_mk, NU_succ]

lemma NDs_eq (h : ℕ) : NDs h = X * KXs h := by
  ext n
  rcases n with _ | n
  · simp [NDs, ND_zero]
  · rw [coeff_succ_X_mul]
    simp only [NDs, KXs, coeff_mk, ND_succ]

lemma xz (E : ℚ⟦X⟧) (hE : ∀ n : ℕ, X ^ n ∣ E) : E = 0 := by
  ext n
  have := (X_pow_dvd_iff.1 (hE (n + 1))) n (by omega)
  simpa using this

lemma uniq2 (DU DH : ℕ → ℚ⟦X⟧) (hU : ∀ h, DU h = X * (DU (h + 1) + DH h))
    (hH0 : DH 0 = X * (DU 1 + DH 0)) (hHs : ∀ h, DH (h + 1) = X * (DU (h + 2) + DH (h + 1) + DH h)) :
    ∀ h, DU h = 0 ∧ DH h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ DU h ∧ X ^ n ∣ DH h := by
    intro n
    induction n with
    | zero => exact fun h => ⟨by simp, by simp⟩
    | succ n ih =>
      have xs : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X * Y := fun Y hY => by
        rw [pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ hY
      intro h
      refine ⟨by rw [hU h]; exact xs _ (dvd_add (ih _).1 (ih _).2), ?_⟩
      rcases h with _ | h
      · rw [hH0]; exact xs _ (dvd_add (ih _).1 (ih _).2)
      · rw [hHs h]; exact xs _ (dvd_add (dvd_add (ih _).1 (ih _).2) (ih _).2)
  intro h
  exact ⟨xz _ (fun n => (hd n h).1), xz _ (fun n => (hd n h).2)⟩

lemma canc (M E : ℚ⟦X⟧) (hM : constantCoeff M ≠ 0) (h : M * E = 0) : E = 0 :=
  (mul_eq_zero.1 h).resolve_left (fun e => hM (by rw [e, map_zero]))

noncomputable def Di : ℚ⟦X⟧ := ((X - 1) * (X ^ 2 - 3 * X + 1) * (X ^ 2 + X + 1))⁻¹
noncomputable def Ui : ℚ⟦X⟧ := (1 - X)⁻¹

lemma hDi : Di * ((X - 1) * (X ^ 2 - 3 * X + 1) * (X ^ 2 + X + 1)) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp)
lemma hUi : Ui * (1 - X) = 1 := PowerSeries.inv_mul_cancel _ (by simp)

/-- The candidate totals, for a root T of the equation of the peakless Motzkin paths. -/
noncomputable def pU (T : ℚ⟦X⟧) : ℚ⟦X⟧ := (-X*(2*T*X^5 - 6*T*X^4 + 4*T*X^3 - 5*T*X^2 + 9*T*X - 3*T - X^5 + 3*X^4 - X^3 + X^2 - 7*X + 3)) * Di
noncomputable def qU (T : ℚ⟦X⟧) : ℚ⟦X⟧ := (X*(2*X - 1)*(T*X^2 + T*X - T - X^2 + X + 1)) * Di
noncomputable def pN (T : ℚ⟦X⟧) : ℚ⟦X⟧ := (-X*(2*T*X^5 - 6*T*X^4 + 4*T*X^3 - 5*T*X^2 + 9*T*X - 3*T - 4*X + 2)) * Di
noncomputable def qN (T : ℚ⟦X⟧) : ℚ⟦X⟧ := (-X*(2*X - 1)*(T*X^2 - T*X + T - 2)) * Di
noncomputable def t0 (T : ℚ⟦X⟧) : ℚ⟦X⟧ := (-X*(2*T*X^5 - 6*T*X^4 + 4*T*X^3 - 5*T*X^2 + 9*T*X - 3*T + X^4 - 2*X^3 - X^2 - 6*X + 3)) * Di

lemma count_eq (T : ℚ⟦X⟧) (hT : T = 1 + X * T + X ^ 2 * T * (T - 1)) :
    ∀ h, Φ Step.U h = (if h = 0 then T else (T - 1) * (X * T) ^ h) ∧ Φ Step.H h = T * (X * T) ^ h := by
  have hq : X ^ 2 * T ^ 2 - (1 - X + X ^ 2) * T + 1 = 0 := by linear_combination -hT
  have hu := uniq2 (fun h => Φ Step.U h - (if h = 0 then T else (T - 1) * (X * T) ^ h))
    (fun h => Φ Step.H h - T * (X * T) ^ h)
    (fun h => by
      have e := ΦU_eq h
      rcases h with _ | h
      · simp only [if_true, zero_add, one_ne_zero, if_false, pow_one, map_one, pow_zero, mul_one] at e ⊢
        linear_combination e + hq
      · simp only [show h + 1 ≠ 0 by omega, show h + 1 + 1 ≠ 0 by omega, if_false, map_zero, zero_add] at e ⊢
        linear_combination e + (X * T) ^ (h + 1) * hq)
    (by
      have e := ΦH_zero
      simp only [if_true, one_ne_zero, if_false, pow_one, pow_zero, mul_one]
      linear_combination e + hq)
    (fun h => by
      have e := ΦH_succ h
      simp only [show h + 2 ≠ 0 by omega, if_false]
      linear_combination e + (X * T) ^ (h + 1) * hq)
  intro h
  exact ⟨sub_eq_zero.1 (hu h).1, sub_eq_zero.1 (hu h).2⟩

lemma tot_eq (T : ℚ⟦X⟧) (hT : T = 1 + X * T + X ^ 2 * T * (T - 1)) :
    Θ Step.H 0 = t0 T := by
  have hq : X ^ 2 * T ^ 2 - (1 - X + X ^ 2) * T + 1 = 0 := by linear_combination -hT
  have A1 : pU T + qU T - X * ((pU T + 2 * qU T) * (X * T) + X ^ 2 * (T - 1) * (X * T) ^ 2 * Ui + pN T + qN T) = 0 :=
    canc (-(X - 1)^2*(X^2 - 3*X + 1)*(X^2 + X + 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pN, qN, t0]; linear_combination (-X*(X - 1)*(2*T^2*X^7 - 6*T^2*X^6 - 7*T^2*X^4 + 15*T^2*X^3 - 5*T^2*X^2 - T*X^7 + 5*T*X^6 - 5*T*X^5 + 7*T*X^4 - 19*T*X^3 + 23*T*X^2 - 16*T*X + 4*T + X^5 - 3*X^4 - X^3 - 6*X^2 + 12*X - 4)) * hDi + (-T^2*X^5*(T - 1)*(X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)) * hUi + (-X*(X - 1)*(T*X^6 - 2*T*X^5 - T*X^4 - 2*T*X^3 + T*X^2 + X^5 - 3*X^4 - X^3 - 6*X^2 + 12*X - 4)) * hq)
  have A2 : qU T - X * (qU T * (X * T) + qN T) = 0 :=
    canc ((X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pN, qN, t0]; linear_combination (-X*(2*X - 1)*(X^2 + X - 1)*(T^2*X^2 - T*X^2 + T*X - T + 1)) * hDi + (-X*(2*X - 1)*(X^2 + X - 1)) * hq)
  have A3 : t0 T - X * ((pU T + qU T) * (X * T) + X ^ 2 * (T - 1) * (X * T) ^ 2 * Ui + t0 T) = 0 :=
    canc (-(X - 1)^2*(X^2 - 3*X + 1)*(X^2 + X + 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pN, qN, t0]; linear_combination (-X*(X - 1)*(2*T^2*X^7 - 6*T^2*X^6 + 2*T^2*X^5 - 6*T^2*X^4 + 12*T^2*X^3 - 4*T^2*X^2 - T*X^7 + 5*T*X^6 - 7*T*X^5 + 8*T*X^4 - 17*T*X^3 + 18*T*X^2 - 12*T*X + 3*T + X^5 - 3*X^4 + X^3 - 5*X^2 + 9*X - 3)) * hDi + (-T^2*X^5*(T - 1)*(X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)) * hUi + (-X*(X - 1)*(T*X^6 - 2*T*X^5 - T*X^4 - 2*T*X^3 + T*X^2 + X^5 - 3*X^4 + X^3 - 5*X^2 + 9*X - 3)) * hq)
  have A5 : (pN T + qN T) * (X * T) - X * ((pU T + 2 * qU T) * (X * T) ^ 2 + X ^ 2 * (T - 1) * (X * T) ^ 3 * Ui + (pN T + qN T) * (X * T) + t0 T + X ^ 2 * (T - 1) * (X * T) * Ui) = 0 :=
    canc (-(X - 1)^2*(X^2 - 3*X + 1)*(X^2 + X + 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pN, qN, t0]; linear_combination (-X^2*(X - 1)*(2*T^3*X^7 - 6*T^3*X^6 - 7*T^3*X^4 + 15*T^3*X^3 - 5*T^3*X^2 - T^2*X^7 + 5*T^2*X^6 - 5*T^2*X^5 + 7*T^2*X^4 - 23*T^2*X^3 + 25*T^2*X^2 - 16*T^2*X + 4*T^2 + 2*T*X^5 - 6*T*X^4 + 4*T*X^3 - 13*T*X^2 + 21*T*X - 7*T + X^4 - 2*X^3 - X^2 - 6*X + 3)) * hDi + (-T*X^4*(T - 1)*(X - 1)*(T^2*X^2 + 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)) * hUi + (-X^2*(X - 1)*(T^2*X^6 - 2*T^2*X^5 - T^2*X^4 - 2*T^2*X^3 + T^2*X^2 + T*X^5 - 3*T*X^4 - T*X^3 - 6*T*X^2 + 12*T*X - 4*T + X^4 - 2*X^3 - X^2 - 6*X + 3)) * hq)
  have A6 : (pN T + 2 * qN T) * (X * T) ^ 2 - X * ((pU T + 3 * qU T) * (X * T) ^ 3 + X ^ 2 * (T - 1) * (X * T) ^ 4 * Ui + (pN T + 2 * qN T) * (X * T) ^ 2 + (pN T + qN T) * (X * T) + X ^ 2 * ((T - 1) * (X * T) ^ 2 + T) * Ui) = 0 :=
    canc (-(X - 1)^2*(X^2 - 3*X + 1)*(X^2 + X + 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pN, qN, t0]; linear_combination (-T*X^3*(X - 1)*(2*T^3*X^7 - 6*T^3*X^6 - 2*T^3*X^5 - 8*T^3*X^4 + 18*T^3*X^3 - 6*T^3*X^2 - T^2*X^7 + 5*T^2*X^6 - 3*T^2*X^5 + 6*T^2*X^4 - 29*T^2*X^3 + 32*T^2*X^2 - 20*T^2*X + 5*T^2 + 2*T*X^5 - 6*T*X^4 + 6*T*X^3 - 20*T*X^2 + 30*T*X - 10*T - 8*X + 4)) * hDi + (-T*X^3*(X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)*(T^4*X^4 - T^3*X^4 + T^2*X^2 - T*X^2 + 1)) * hUi + (-T*X^3*(X - 1)*(T^2*X^6 - 2*T^2*X^5 - T^2*X^4 - 2*T^2*X^3 + T^2*X^2 + T*X^5 - 3*T*X^4 - 3*T*X^3 - 7*T*X^2 + 15*T*X - 5*T + X^4 - 2*X^3 - X^2 - 10*X + 5)) * hq)
  have A7 : qN T * (X * T) ^ 2 - X * (qU T * (X * T) ^ 3 + qN T * (X * T) ^ 2 + qN T * (X * T)) = 0 :=
    canc ((X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pN, qN, t0]; linear_combination (-T*X^3*(2*X - 1)*(T*X^2 + T*X - T + 2)*(T^2*X^2 - T*X^2 + T*X - T + 1)) * hDi + (-T*X^3*(2*X - 1)*(T*X^2 + T*X - T + 2)) * hq)
  have xs1 : ∀ E : ℚ⟦X⟧, E = X * E → E = 0 := fun E hE => by
    have hd : ∀ n : ℕ, X ^ n ∣ E := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [hE, pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ ih
    exact xz _ hd
  have hKU : ∀ h, KUs h = X * (T - 1) * (X * T) ^ (h + 1) * Ui := by
    intro h
    have hp := (count_eq T hT (h + 1)).1
    simp only [show h + 1 ≠ 0 by omega, if_false] at hp
    have e1 := KUs_eq h
    rw [hp] at e1
    exact sub_eq_zero.1 (xs1 _ (by linear_combination e1 - (X * (T - 1) * (X * T) ^ (h + 1)) * hUi))
  have hKX0 : KXs 0 = X * (T - 1) * (X * T) * Ui := by
    have hp := (count_eq T hT 1).1
    simp only [one_ne_zero, if_false, pow_one] at hp
    have e1 := KXs_zero
    rw [hp] at e1
    exact sub_eq_zero.1 (xs1 _ (by linear_combination e1 - (X * (T - 1) * (X * T)) * hUi))
  have hKX : ∀ h, KXs (h + 1) = X * ((T - 1) * (X * T) ^ (h + 2) + T * (X * T) ^ h) * Ui := by
    intro h
    have hp := (count_eq T hT (h + 2)).1
    have hp2 := (count_eq T hT h).2
    simp only [show h + 2 ≠ 0 by omega, if_false] at hp
    have e1 := KXs_succ h
    rw [hp, hp2] at e1
    exact sub_eq_zero.1 (xs1 _ (by linear_combination e1 - (X * ((T - 1) * (X * T) ^ (h + 2) + T * (X * T) ^ h)) * hUi))
  have hu := uniq2 (fun h => Θ Step.U h - (if h = 0 then t0 T else (pU T + qU T * (h : ℚ⟦X⟧)) * (X * T) ^ h))
    (fun h => Θ Step.H h - (if h = 0 then t0 T else (pN T + qN T * (h : ℚ⟦X⟧)) * (X * T) ^ h))
    (fun h => by
      have e := ΘU_eq h
      rw [NUs_eq, hKU] at e
      rcases h with _ | k
      · simp only [if_true, zero_add, one_ne_zero, if_false, Nat.cast_one, pow_one] at e ⊢
        linear_combination e - A3
      · simp only [show k + 1 ≠ 0 by omega, show k + 1 + 1 ≠ 0 by omega, if_false] at e ⊢
        push_cast
        linear_combination e - (X * T) ^ (k + 1) * A1 - (k : ℚ⟦X⟧) * (X * T) ^ (k + 1) * A2)
    (by
      have e := ΘH_zero
      rw [NUs_eq, hKU] at e
      simp only [if_true, one_ne_zero, if_false, Nat.cast_one, pow_one, zero_add] at e ⊢
      linear_combination e - A3)
    (fun h => by
      have e := ΘH_succ h
      rw [NUs_eq, NDs_eq, hKU] at e
      rcases h with _ | k
      · rw [hKX0] at e
        simp only [if_true, zero_add, one_ne_zero, if_false, Nat.cast_one, pow_one, show (0 + 2 : ℕ) ≠ 0 by omega, Nat.cast_ofNat] at e ⊢
        linear_combination e - A5
      · rw [hKX] at e
        simp only [show k + 1 ≠ 0 by omega, show k + 1 + 1 ≠ 0 by omega, show k + 1 + 2 ≠ 0 by omega, if_false] at e ⊢
        push_cast
        linear_combination e - (X * T) ^ k * A6 - (k : ℚ⟦X⟧) * (X * T) ^ k * A7)
  have := (hu 0).2
  simp only [if_true] at this
  exact sub_eq_zero.1 this

lemma G_eq (T G : ℚ⟦X⟧) (hT : T = 1 + X * T + X ^ 2 * T * (T - 1))
    (hG : G * ((1 - X) * (1 - X ^ 2 * T ^ 2)) = X ^ 5 * T ^ 2 * (3 * T - 1) * (T - 1)) : G = t0 T := by
  have hq : X ^ 2 * T ^ 2 - (1 - X + X ^ 2) * T + 1 = 0 := by linear_combination -hT
  have A8 : t0 T * ((1 - X) * (1 - X ^ 2 * T ^ 2)) - X ^ 5 * T ^ 2 * (3 * T - 1) * (T - 1) = 0 :=
    canc ((X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pN, qN, t0]; linear_combination (-X*(X - 1)*(T*X - 1)*(T*X + 1)*(2*T*X^5 - 6*T*X^4 + 4*T*X^3 - 5*T*X^2 + 9*T*X - 3*T + X^4 - 2*X^3 - X^2 - 6*X + 3)) * hDi + (-X*(X - 1)*(3*T^2*X^6 - 6*T^2*X^5 - 3*T^2*X^4 - 6*T^2*X^3 + 3*T^2*X^2 - T*X^6 + T*X^5 + 4*T*X^4 + 3*T*X^3 - 3*T*X^2 - X^4 + 2*X^3 + X^2 + 6*X - 3)) * hq)
  have k : ((1 - X) * (1 - X ^ 2 * T ^ 2)) * (G - t0 T) = 0 := by linear_combination hG - A8
  exact sub_eq_zero.1 (canc _ _ (by simp) k)

lemma a_eq (n : ℕ) : OMA.S_oeis_a187259_c2.a n = T Step.H n 0 := by
  classical
  let Tt : Finset (List Step × ℕ) :=
    ((ws n).toFinset ×ˢ Finset.range n).filter
      (fun q => (IsMotzkin 0 q.1 ∧ Peakless (Step.H :: q.1)) ∧ q.2 < plat q.1)
  have hpl : ∀ p : List Step, Peakless (Step.H :: p) ↔ Peakless p := fun p => by simp [Peakless]
  have e : {q : List Step × ℕ // q.1.length = n ∧ IsMotzkin 0 q.1 ∧ Peakless q.1 ∧
      q.2 < plat q.1} ≃ {q // q ∈ Tt} :=
    Equiv.subtypeEquivRight (fun q => by
      simp only [Tt, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, mem_ws,
        Finset.mem_range, hpl]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨h1, by have := plat_le q.1; omega⟩, ⟨h2, h3⟩, h4⟩
      · rintro ⟨⟨h1, _⟩, ⟨h2, h3⟩, h4⟩
        exact ⟨h1, h2, h3, h4⟩)
  rw [OMA.S_oeis_a187259_c2.a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_filter, Finset.sum_product, T, ← List.sum_toFinset _ (nodup_ws _)]
  simp only [W]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [List.mem_toFinset, mem_ws] at hp
  by_cases hW : IsMotzkin 0 p ∧ Peakless (Step.H :: p)
  · have hf := plat_le p
    have hr : (Finset.range n).filter (fun i => i < plat p) = Finset.range (plat p) := by
      ext i; simp; omega
    simp only [hW, and_self, true_and, if_true]
    rw [← Finset.card_filter, hr, Finset.card_range]
  · simp [hW]

lemma a_eq_coeff (T G : ℚ⟦X⟧) (hT : T = 1 + X * T + X ^ 2 * T * (T - 1))
    (hG : G * ((1 - X) * (1 - X ^ 2 * T ^ 2)) = X ^ 5 * T ^ 2 * (3 * T - 1) * (T - 1)) (n : ℕ) :
    (OMA.S_oeis_a187259_c2.a n : ℚ) = coeff n G := by
  rw [G_eq T G hT hG, ← tot_eq T hT, a_eq]
  simp [Θ]

/-! A root of the equation, from the square root of its discriminant. -/

noncomputable def Rd : ℚ⟦X⟧ := 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4
noncomputable def Sd : ℚ⟦X⟧ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (Rd - 1)

lemma Sd_sq : Sd ^ 2 = Rd := by
  rw [Sd, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [Rd])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma Sd_const : constantCoeff Sd = 1 := by
  have hR : constantCoeff (Rd - 1) = 0 := by simp [Rd]
  have hf : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by
    simp [binomialSeries_constantCoeff]
  have h := constantCoeff_subst_eq_zero hR _ hf
  rw [Sd, show PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) by ring,
    ← coe_substAlgHom (.of_constantCoeff_zero' hR), map_add, map_one, coe_substAlgHom, map_add,
    map_one, add_eq_left]
  exact h

lemma Sd_c0 : coeff 0 Sd = 1 := by rw [coeff_zero_eq_constantCoeff_apply, Sd_const]

lemma Sd_one : coeff 1 Sd = -1 := by
  have h := congrArg (coeff 1) Sd_sq
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_succ] at h
  simp [Finset.Nat.antidiagonal_zero, Sd_c0, Rd, coeff_one, coeff_X, coeff_X_pow] at h
  have e1 : constantCoeff (2 : ℚ⟦X⟧) = 2 := map_ofNat _ 2
  have e2 : coeff 1 (2 * X ^ 3 : ℚ⟦X⟧) = 0 := by
    rw [← map_ofNat PowerSeries.C, coeff_C_mul, coeff_X_pow]; simp
  rw [e1, e2] at h
  linarith

noncomputable def T0 : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 2) (PowerSeries.C (1 / 2 : ℚ) * (1 - X + X ^ 2 - Sd))

lemma X2_T0 : X ^ 2 * T0 = PowerSeries.C (1 / 2 : ℚ) * (1 - X + X ^ 2 - Sd) := by
  ext n
  rcases n with _ | _ | n
  · rw [coeff_X_pow_mul', coeff_C_mul]
    simp [coeff_one, Sd_c0, Sd_const]
  · rw [coeff_X_pow_mul', coeff_C_mul]
    simp [coeff_one, coeff_X, coeff_X_pow, Sd_one]
  · rw [coeff_X_pow_mul', if_pos (by omega), show n + 1 + 1 - 2 = n by omega]
    simp [T0]

lemma hT0 : T0 = 1 + X * T0 + X ^ 2 * T0 * (T0 - 1) := by
  have h := Sd_sq
  have e : Sd = 1 - X + X ^ 2 - 2 * (X ^ 2 * T0) := by
    rw [X2_T0, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
  rw [e, Rd] at h
  have h4 : X ^ 2 * (4 * (T0 - (1 + X * T0 + X ^ 2 * T0 * (T0 - 1)))) = 0 := by
    linear_combination -h
  rcases mul_eq_zero.1 h4 with h' | h'
  · exact absurd h' (pow_ne_zero 2 X_ne_zero)
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' (by
        intro e
        have := congrArg constantCoeff e
        rw [← map_ofNat PowerSeries.C 4, constantCoeff_C, map_zero] at this
        norm_num at this)
    · exact sub_eq_zero.1 h''

lemma hG0 : t0 T0 * ((1 - X) * (1 - X ^ 2 * T0 ^ 2)) = X ^ 5 * T0 ^ 2 * (3 * T0 - 1) * (T0 - 1) := by
  have hT := hT0
  set T := T0
  have hq : X ^ 2 * T ^ 2 - (1 - X + X ^ 2) * T + 1 = 0 := by linear_combination -hT
  have A8 : t0 T * ((1 - X) * (1 - X ^ 2 * T ^ 2)) - X ^ 5 * T ^ 2 * (3 * T - 1) * (T - 1) = 0 :=
    canc ((X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)) _ (by simp [← map_ofNat PowerSeries.C]) (by simp only [pU, qU, pN, qN, t0]; linear_combination (-X*(X - 1)*(T*X - 1)*(T*X + 1)*(2*T*X^5 - 6*T*X^4 + 4*T*X^3 - 5*T*X^2 + 9*T*X - 3*T + X^4 - 2*X^3 - X^2 - 6*X + 3)) * hDi + (-X*(X - 1)*(3*T^2*X^6 - 6*T^2*X^5 - 3*T^2*X^4 - 6*T^2*X^3 + 3*T^2*X^2 - T*X^6 + T*X^5 + 4*T*X^4 + 3*T*X^3 - 3*T*X^2 - X^4 + 2*X^3 + X^2 + 6*X - 3)) * hq)
  linear_combination A8

end OMA.P_oeis_a187259_c2

open OMA.P_oeis_a187259_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a187259_c2.main := by
  refine ⟨fun T G hT hG n => a_eq_coeff T G hT hG n, fun n hn => ?_⟩
  simp only [a_eq_coeff T0 (t0 T0) hT0 hG0]
  exact pa_rec T0 (t0 T0) hT0 hG0 n hn
