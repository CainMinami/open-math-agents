import OMAStatements.S_oeis_a257072_c2
import Mathlib

namespace OMA.P_oeis_a257072_c2

open OMA.S_oeis_a257072_c2 PowerSeries

/-- The paths from height `h` counted by the entry. -/
def W (h : ℕ) (p : List Step) : Prop := IsSchroeder h p ∧ 1 ∉ flatHeights h p

/-- The number of U and F steps (the semilength of a path that ends on the axis). -/
def wt : List Step → ℕ
  | [] => 0
  | Step.U :: p => wt p + 1
  | Step.D :: p => wt p
  | Step.F _ :: p => wt p + 1

lemma xLength_eq : ∀ (p : List Step) (h : ℕ), IsSchroeder h p → xLength p = 2 * wt p + h
  | [], h, hp => by simp only [IsSchroeder] at hp; simp [hp, xLength, wt]
  | Step.U :: q, h, hp => by
    have := xLength_eq q (h + 1) hp
    simp only [xLength, wt]; omega
  | Step.D :: q, 0, hp => by simp [IsSchroeder] at hp
  | Step.D :: q, h + 1, hp => by
    have := xLength_eq q h hp
    simp only [xLength, wt]; omega
  | Step.F _ :: q, h, hp => by
    have := xLength_eq q h hp
    simp only [xLength, wt]; omega

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsSchroeder, flatHeights]

lemma W_U (h : ℕ) (p : List Step) : W h (Step.U :: p) ↔ W (h + 1) p := by
  simp [W, IsSchroeder, flatHeights]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsSchroeder]

lemma W_D (h : ℕ) (p : List Step) : W (h + 1) (Step.D :: p) ↔ W h p := by
  simp [W, IsSchroeder, flatHeights]

lemma W_F1 (c : Fin 3) (p : List Step) : ¬ W 1 (Step.F c :: p) := by
  simp [W, flatHeights]

lemma W_F (c : Fin 3) (h : ℕ) (hh : h ≠ 1) (p : List Step) : W h (Step.F c :: p) ↔ W h p := by
  simp only [W, IsSchroeder, flatHeights, List.mem_cons, not_or]
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, fun e => hh e.symm, h3⟩

/-- The paths from height `h` with `m` steps U or F, listed by their first step. -/
def E : ℕ → ℕ → List (List Step)
  | 0, 0 => [[]]
  | 0, h + 1 => (E 0 h).map (List.cons Step.D)
  | m + 1, 0 => (E m 1).map (List.cons Step.U) ++ (E m 0).map (List.cons (Step.F 0)) ++
      (E m 0).map (List.cons (Step.F 1)) ++ (E m 0).map (List.cons (Step.F 2))
  | m + 1, h + 1 => (E m (h + 2)).map (List.cons Step.U) ++
      ((if h = 0 then [] else (E m (h + 1)).map (List.cons (Step.F 0))) ++
      (if h = 0 then [] else (E m (h + 1)).map (List.cons (Step.F 1))) ++
      (if h = 0 then [] else (E m (h + 1)).map (List.cons (Step.F 2)))) ++
      (E (m + 1) h).map (List.cons Step.D)

lemma mem_E : ∀ (p : List Step) (m h : ℕ), p ∈ E m h ↔ W h p ∧ wt p = m
  | [], m, h => by
    rcases m with _ | m <;> rcases h with _ | h <;> simp [E, W_nil, wt]
  | Step.U :: q, m, h => by
    have ih := mem_E q
    rcases m with _ | m <;> rcases h with _ | h <;> simp [E, W_U, wt, ih]
  | Step.D :: q, m, h => by
    have ih := mem_E q
    rcases m with _ | m <;> rcases h with _ | h <;> simp [E, W_D, W_D0, wt, ih]
  | Step.F c :: q, m, h => by
    have ih := mem_E q
    rcases m with _ | m
    · rcases h with _ | h <;> simp [E, wt]
    · rcases h with _ | _ | h
      · have := W_F c 0 (by omega) q
        fin_cases c <;> simp_all [E, wt]
      · simp [E, W_F1]
      · have := W_F c (h + 2) (by omega) q
        fin_cases c <;> simp_all [E, wt]

theorem nodup_E : ∀ m h, (E m h).Nodup
  | 0, 0 => by simp [E]
  | 0, h + 1 => by
    rw [E]; exact (nodup_E 0 h).map List.cons_injective
  | m + 1, 0 => by
    have h0 := nodup_E m 0
    have h1 := nodup_E m 1
    rw [E]
    simp [List.nodup_append, List.Nodup.map List.cons_injective h0,
      List.Nodup.map List.cons_injective h1]
    all_goals aesop
  | m + 1, 1 => by
    have h0 := nodup_E m 2
    have h2 := nodup_E (m + 1) 0
    rw [E]
    simp [List.nodup_append, List.Nodup.map List.cons_injective h0,
      List.Nodup.map List.cons_injective h2]
  | m + 1, h + 2 => by
    have h0 := nodup_E m (h + 3)
    have h1 := nodup_E m (h + 2)
    have h2 := nodup_E (m + 1) (h + 1)
    rw [E]
    simp [List.nodup_append, List.Nodup.map List.cons_injective h0,
      List.Nodup.map List.cons_injective h1, List.Nodup.map List.cons_injective h2]
    all_goals aesop

/-- The number of paths from height `h` with `m` steps U or F. -/
def g (m h : ℕ) : ℕ := (E m h).length

lemma g_00 : g 0 0 = 1 := by simp [g, E]
lemma g_0s (h : ℕ) : g 0 (h + 1) = g 0 h := by simp [g, E]
lemma g_s0 (m : ℕ) : g (m + 1) 0 = g m 1 + 3 * g m 0 := by simp [g, E]; ring
lemma g_ss (m h : ℕ) :
    g (m + 1) (h + 1) = g m (h + 2) + (if h = 0 then 0 else 3 * g m (h + 1)) + g (m + 1) h := by
  by_cases hh : h = 0
  · simp [g, E, hh]
  · simp [g, E, hh]; ring

/-- The generating function of the paths from height `h`, by semilength weight. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g m h : ℚ)

noncomputable def c1 (h : ℕ) : ℚ⟦X⟧ := if h = 1 then 0 else 1
noncomputable def c2 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 0 else 1
noncomputable def δ (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 1 else 0

lemma Φ_rec (h : ℕ) :
    Φ h = δ h + X * (Φ (h + 1) + 3 * c1 h * Φ h) + c2 h * Φ (h - 1) := by
  ext n
  rcases n with _ | m
  · rcases h with _ | h
    · simp [Φ, δ, c2, g_00]
    · simp [Φ, δ, c2, g_0s]
  · rw [map_add, map_add, coeff_succ_X_mul]
    have hδ : coeff (m + 1) (δ h) = 0 := by
      unfold δ
      split_ifs <;> simp
    rw [hδ]
    have t1 : ∀ f : ℚ⟦X⟧, coeff m (3 * f) = 3 * coeff m f := by
      intro f; rw [← map_ofNat C 3, coeff_C_mul]
    rcases h with _ | h
    · simp [Φ, c1, c2, g_s0, t1]
    · by_cases hh : h = 0
      · subst hh; simp [Φ, c1, c2, g_ss]
      · simp [Φ, c1, c2, g_ss, hh, t1]

lemma uniq (D : ℕ → ℚ⟦X⟧)
    (hD : ∀ h, D h = X * (D (h + 1) + 3 * c1 h * D h) + c2 h * D (h - 1)) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      induction h with
      | zero =>
        rw [hD 0]
        simp only [c2, if_true, zero_mul, add_zero]
        rw [pow_succ, mul_comm (X ^ n) X]
        exact mul_dvd_mul_left _ (dvd_add (ih 1) (Dvd.dvd.mul_left (ih 0) _))
      | succ h ih2 =>
        rw [hD (h + 1)]
        simp only [c2, show ¬ (h + 1 = 0) by omega, if_false, one_mul,
          show h + 1 - 1 = h by omega]
        refine dvd_add ?_ ih2
        rw [pow_succ, mul_comm (X ^ n) X]
        exact mul_dvd_mul_left _ (dvd_add (ih _) (Dvd.dvd.mul_left (ih _) _))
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

/-- The series (1 - 3x - S)/(2x). -/
noncomputable def lam : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 1) (PowerSeries.C (1 / 2 : ℚ) * (1 - 3 * X - S))

lemma X_lam : X * lam = PowerSeries.C (1 / 2 : ℚ) * (1 - 3 * X - S) := by
  ext n
  rcases n with _ | n
  · simp [S_const]
  · rw [coeff_succ_X_mul]
    simp [lam]

lemma S_eq : S = 1 - 3 * X - 2 * (X * lam) := by
  rw [X_lam, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma lam_quad : X * lam ^ 2 - (1 - 3 * X) * lam + 1 = 0 := by
  have h := S_sq
  rw [S_eq, R] at h
  have h4 : X * (4 * (X * lam ^ 2 - (1 - 3 * X) * lam + 1)) = 0 := by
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
noncomputable def den : ℚ⟦X⟧ := (1 - 3 * X) * (1 - X * lam) - X

lemma den_inv : den * den⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [den])

/-- The candidate solution. -/
noncomputable def Ψ : ℕ → ℚ⟦X⟧
  | 0 => (1 - X * lam) * den⁻¹
  | (k + 1) => den⁻¹ * lam ^ k

lemma Ψ_rec (h : ℕ) :
    Ψ h = δ h + X * (Ψ (h + 1) + 3 * c1 h * Ψ h) + c2 h * Ψ (h - 1) := by
  rcases h with _ | _ | k
  · have := den_inv
    simp only [Ψ, δ, c1, c2, if_true, show ¬ ((0 : ℕ) = 1) by omega, if_false]
    unfold den at this ⊢
    linear_combination this
  · simp only [Ψ, δ, c1, c2, show ¬ ((0 + 1 : ℕ) = 0) by omega, show ((0 + 1 : ℕ) = 1) by omega,
      if_false, if_true, show (0 + 1 - 1 : ℕ) = 0 by omega, pow_zero, pow_one]
    ring
  · simp only [Ψ, δ, c1, c2, show ¬ ((k + 1 + 1 : ℕ) = 0) by omega,
      show ¬ ((k + 1 + 1 : ℕ) = 1) by omega, if_false, show (k + 1 + 1 - 1 : ℕ) = k + 1 by omega]
    linear_combination (-(den⁻¹ * lam ^ k)) * lam_quad

lemma Φ_eq_Ψ (h : ℕ) : Φ h = Ψ h := by
  have := uniq (fun h => Φ h - Ψ h) (fun h => by
    have e1 := Φ_rec h
    have e2 := Ψ_rec h
    linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

lemma a_eq_g (n : ℕ) : a n = g n 0 := by
  classical
  have e : {p : List Step // xLength p = 2 * n ∧ IsSchroeder 0 p ∧ 1 ∉ flatHeights 0 p} ≃
      {p // p ∈ (E n 0).toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      rw [List.mem_toFinset, mem_E]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have := xLength_eq p 0 h2
        exact ⟨⟨h2, h3⟩, by omega⟩
      · rintro ⟨⟨h2, h3⟩, h1⟩
        have := xLength_eq p 0 h2
        exact ⟨by omega, h2, h3⟩)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup (nodup_E _ _), g]

lemma G_eq : G = Ψ 0 := by
  have hQ : (6 - 46 * X + 90 * X ^ 2 : ℚ⟦X⟧) * (6 - 46 * X + 90 * X ^ 2 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have hd := den_inv
  have key : (7 - 27 * X - S) * den = (1 - X * lam) * (6 - 46 * X + 90 * X ^ 2) := by
    unfold den
    linear_combination (-((1 - 3 * X) * (1 - X * lam) - X)) * S_eq +
      2 * X * (3 * X - 1) * lam_quad
  simp only [G, Ψ]
  linear_combination
    (-((7 - 27 * X - S) * (6 - 46 * X + 90 * X ^ 2 : ℚ⟦X⟧)⁻¹)) * hd +
    ((6 - 46 * X + 90 * X ^ 2 : ℚ⟦X⟧)⁻¹ * den⁻¹) * key +
    ((1 - X * lam) * den⁻¹) * hQ

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff n G := by
  rw [G_eq, ← Φ_eq_Ψ, a_eq_g]
  simp [Φ]

/-- The recurrence for the coefficients of the g.f. (the former edition's theorem; the argument
is the proof of oeis-a257072 on upstream main). -/
theorem G_rec : ∀ n : ℕ, 4 ≤ n →
    (3 * (n : ℚ)) * coeff n G + (-53 * (n : ℚ) + 45) * coeff (n - 1) G
      + (302 * (n : ℚ) - 426) * coeff (n - 2) G
      + (-657 * (n : ℚ) + 1296) * coeff (n - 3) G + (405 * (n : ℚ) - 1215) * coeff (n - 4) G
      = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have hS : S ^ 2 = R := S_sq
  unfold R at hS
  unfold G
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key :
      (12 - 212 * X + 1208 * X ^ 2 - 2628 * X ^ 3 + 1620 * X ^ 4) * (X * d⁄dX ℚ G) + (-32 * X
        + 712 * X ^ 2 - 2700 * X ^ 3 + 1620 * X ^ 4) * G =
      16 * X + 144 * X ^ 2 := by
    linear_combination -X * ((-2 + 20 * X - 18 * X ^ 2) * h2 - (10 - 18 * X) * hG + (S * h1
      - 2 * d⁄dX ℚ S * hS))
  have t (i : ℕ) : coeff i (X * d⁄dX ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h := congrArg (coeff (m+4)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/4

end OMA.P_oeis_a257072_c2

open OMA.P_oeis_a257072_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a257072_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact G_rec n hn
