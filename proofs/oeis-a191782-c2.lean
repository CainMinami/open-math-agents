import OMAStatements.S_oeis_a191782_c2
import Mathlib

namespace OMA.P_oeis_a191782_c2

open OMA.S_oeis_a191782_c2 PowerSeries

lemma W_nil (h : ℕ) : IsLeftFactor h [] := by simp [IsLeftFactor]

lemma W_U (h : ℕ) (p : List Step) : IsLeftFactor h (Step.U :: p) ↔ IsLeftFactor (h + 1) p := by
  simp [IsLeftFactor]

lemma W_D0 (p : List Step) : ¬ IsLeftFactor 0 (Step.D :: p) := by simp [IsLeftFactor]

lemma W_D (h : ℕ) (p : List Step) : IsLeftFactor (h + 1) (Step.D :: p) ↔ IsLeftFactor h p := by
  simp [IsLeftFactor]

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
/-- The number of left factors of length `L` from height `h`. -/
noncomputable def g (L h : ℕ) : ℕ := ((ws L).map (fun p => if IsLeftFactor h p then 1 else 0)).sum

open Classical in
/-- The sum of the first ascents of all left factors of length `L` from height `h`. -/
noncomputable def tot (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if IsLeftFactor h p then firstAscent p else 0)).sum

lemma g_zero (h : ℕ) : g 0 h = 1 := by
  classical
  simp [g, ws, W_nil]

lemma g_succ0 (L : ℕ) : g (L + 1) 0 = g L 1 := by
  classical
  simp [g, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_D0]

lemma g_succ (L h : ℕ) : g (L + 1) (h + 1) = g L (h + 2) + g L h := by
  classical
  simp [g, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_D]


lemma tot_zero (h : ℕ) : tot 0 h = 0 := by
  classical
  simp [tot, ws, firstAscent]

lemma tot_succ (L h : ℕ) : tot (L + 1) h = g L (h + 1) + tot L (h + 1) := by
  classical
  simp only [tot, g, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def, W_U,
    firstAscent]
  simp only [ite_self, List.map_const', List.sum_replicate, smul_zero, add_zero]
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro p _
  by_cases h1 : IsLeftFactor (h + 1) p <;> simp [h1] <;> ring

/-- The generating functions by length. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g m h : ℚ)
noncomputable def Θ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (tot m h : ℚ)

lemma Φ_zero : Φ 0 = 1 + X * Φ 1 := by
  ext n
  rcases n with _ | m
  · simp [Φ, g_zero]
  · rw [map_add, coeff_succ_X_mul]
    simp [Φ, g_succ0]

lemma Φ_succ (h : ℕ) : Φ (h + 1) = 1 + X * (Φ (h + 2) + Φ h) := by
  ext n
  rcases n with _ | m
  · simp [Φ, g_zero]
  · rw [map_add, coeff_succ_X_mul]
    simp [Φ, g_succ]


lemma Θ_rec (h : ℕ) : Θ h = X * (Φ (h + 1) + Θ (h + 1)) := by
  ext n
  rcases n with _ | m
  · simp [Θ, tot_zero]
  · rw [coeff_succ_X_mul]
    simp [Θ, Φ, tot_succ]

lemma uniq (DΦ DΘ : ℕ → ℚ⟦X⟧) (h0 : DΦ 0 = X * DΦ 1)
    (hs : ∀ h, DΦ (h + 1) = X * (DΦ (h + 2) + DΦ h))
    (ts : ∀ h, DΘ h = X * (DΦ (h + 1) + DΘ (h + 1))) :
    ∀ h, DΘ h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ DΦ h ∧ X ^ n ∣ DΘ h := by
    intro n
    induction n with
    | zero => exact fun h => ⟨by simp, by simp⟩
    | succ n ih =>
      have xs : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X * Y := fun Y hY => by
        rw [pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ hY
      intro h
      refine ⟨?_, by rw [ts h]; exact xs _ (dvd_add (ih (h + 1)).1 (ih (h + 1)).2)⟩
      rcases h with _ | h
      · rw [h0]; exact xs _ (ih 1).1
      · rw [hs h]; exact xs _ (dvd_add (ih (h + 2)).1 (ih h).1)
  intro h
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) h).2) n (by omega)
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

/-- The root (1 - S)/(2x) of x t^2 - t + x. -/
noncomputable def lam : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 1) (PowerSeries.C (1 / 2 : ℚ) * (1 - S))

lemma X_lam : X * lam = PowerSeries.C (1 / 2 : ℚ) * (1 - S) := by
  ext n
  rcases n with _ | n
  · simp [S_const]
  · rw [coeff_succ_X_mul]
    simp [lam]

lemma S_eq : S = 1 - 2 * X * lam := by
  rw [mul_assoc, X_lam, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma quad : X * lam ^ 2 - lam + X = 0 := by
  have h := S_sq
  rw [S_eq, R] at h
  have h4 : X * (4 * (X * lam ^ 2 - lam + X)) = 0 := by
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

noncomputable def A : ℚ⟦X⟧ := (1 - 2 * X : ℚ⟦X⟧)⁻¹
noncomputable def K1 : ℚ⟦X⟧ := (1 - X * lam)⁻¹
noncomputable def K0 : ℚ⟦X⟧ := (1 - X : ℚ⟦X⟧)⁻¹

lemma hA : A * (1 - 2 * X) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
lemma hK1 : K1 * (1 - X * lam) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
lemma hK0 : K0 * (1 - X) = 1 := PowerSeries.inv_mul_cancel _ (by simp)

noncomputable def B : ℚ⟦X⟧ := -(X * A) * K1
noncomputable def c1 : ℚ⟦X⟧ := X * A * K0
noncomputable def c2 : ℚ⟦X⟧ := X * B * lam * K1

lemma hB : B * (1 - X * lam) = -(X * A) := by
  unfold B; linear_combination (-(X * A)) * hK1
lemma hc1 : c1 * (1 - X) = X * A := by
  unfold c1; linear_combination (X * A) * hK0
lemma hc2 : c2 * (1 - X * lam) = X * B * lam := by
  unfold c2; linear_combination (X * B * lam) * hK1

/-- The candidate solution. -/
noncomputable def Ψ (h : ℕ) : ℚ⟦X⟧ := A + B * lam ^ h
noncomputable def Θc (h : ℕ) : ℚ⟦X⟧ := c1 + c2 * lam ^ h

lemma Θ_eq (h : ℕ) : Θ h = Θc h := by
  have := uniq (fun h => Φ h - Ψ h) (fun h => Θ h - Θc h)
    (by
      have e1 := Φ_zero
      have e2 : Ψ 0 = 1 + X * Ψ 1 := by
        simp only [Ψ, pow_zero, pow_one, mul_one]
        linear_combination hB + hA
      linear_combination e1 - e2)
    (fun h => by
      have e1 := Φ_succ h
      have e2 : Ψ (h + 1) = 1 + X * (Ψ (h + 2) + Ψ h) := by
        simp only [Ψ]
        linear_combination hA + (-(B * lam ^ h)) * quad
      linear_combination e1 - e2)
    (fun h => by
      have e1 := Θ_rec h
      have e2 : Θc h = X * (Ψ (h + 1) + Θc (h + 1)) := by
        simp only [Θc, Ψ]
        linear_combination hc1 + lam ^ h * hc2
      linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

lemma G_eq : G = X ^ 6 * (c1 + c2) := by
  have hQ : (2 - 6 * X + 4 * X ^ 2 : ℚ⟦X⟧) * (2 - 6 * X + 4 * X ^ 2 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have hne : ((X - 1) * (2 * X - 1) * (lam * X - 1) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    intro e
    have := congrArg constantCoeff e
    simp at this
  have hq := quad
  have key : ((X - 1) * (2 * X - 1) * (lam * X - 1) ^ 2) *
      (X ^ 6 * (c1 + c2) * (2 - 6 * X + 4 * X ^ 2) -
        (-X ^ 3 + X ^ 4 + 3 * X ^ 5 - 3 * X ^ 6 + 2 * X ^ 7 + (X ^ 3 - X ^ 4 - X ^ 5 + X ^ 6) * S))
      = 0 := by
    rw [S_eq]
    linear_combination (-2*X^6*(X - 1)^2*(2*X - 1)^2*(lam*X - 1)) * hc2 + (-2*X^6*(X - 1)*(2*X - 1)^2*(lam*X - 1)^2) * hc1 + (2*lam*X^7*(X - 1)^2*(2*X - 1)^2) * hB + (2*X^7*(X - 1)*(2*X - 1)*(lam^2*X^2 + lam*X^2 - 3*lam*X + 1)) * hA + (2*X^4*(X - 1)^2*(2*X - 1)*(lam*X^3 - lam*X + 1)) * hq
  have k2 := (mul_eq_zero.1 key).resolve_left hne
  have k3 : X ^ 6 * (c1 + c2) * (2 - 6 * X + 4 * X ^ 2) =
      -X ^ 3 + X ^ 4 + 3 * X ^ 5 - 3 * X ^ 6 + 2 * X ^ 7 + (X ^ 3 - X ^ 4 - X ^ 5 + X ^ 6) * S := by
    linear_combination k2
  rw [G, ← k3, mul_assoc, hQ, mul_one]

lemma fa_le : ∀ p : List Step, firstAscent p ≤ p.length
  | [] => by simp [firstAscent]
  | Step.U :: p => by simp [firstAscent, fa_le p]
  | Step.D :: p => by simp [firstAscent]

lemma a_eq_tot (n : ℕ) : a n = tot n 0 := by
  classical
  let T : Finset (List Step × ℕ) :=
    ((ws n).toFinset ×ˢ Finset.range n).filter (fun q => IsLeftFactor 0 q.1 ∧ q.2 < firstAscent q.1)
  have e : {q : List Step × ℕ // q.1.length = n ∧ IsLeftFactor 0 q.1 ∧ q.2 < firstAscent q.1} ≃
      {q // q ∈ T} :=
    Equiv.subtypeEquivRight (fun q => by
      simp only [T, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, mem_ws,
        Finset.mem_range]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, by have := fa_le q.1; omega⟩, h2, h3⟩
      · rintro ⟨⟨h1, _⟩, h2, h3⟩
        exact ⟨h1, h2, h3⟩)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_filter,
    Finset.sum_product, tot, ← List.sum_toFinset _ (nodup_ws n)]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [List.mem_toFinset, mem_ws] at hp
  by_cases hW : IsLeftFactor 0 p
  · have hf := fa_le p
    have hr : (Finset.range n).filter (fun i => i < firstAscent p) = Finset.range (firstAscent p) := by
      ext i; simp; omega
    simp only [hW, true_and, if_true]
    rw [← Finset.card_filter, hr, Finset.card_range]
  · simp [hW]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 6) G := by
  have h := congrArg (coeff n) (Θ_eq 0)
  simp only [Θ, Θc, coeff_mk, pow_zero, mul_one] at h
  rw [a_eq_tot, h, G_eq, mul_comm, coeff_mul_X_pow]

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 6) G

noncomputable abbrev Dd := d⁄dX ℚ

lemma dd (n : ℕ) [n.AtLeastTwo] : Dd (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n, derivative_C]

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * Dd T = (2 * S ^ 2 * Dd V + V * Dd (S ^ 2)) * T := by
  rw [q]; simp; ring

/-- Mathar's recurrence for the coefficients of the g.f. (the former edition's theorem; the
proof is the one on main, by the former edition's prover). -/
theorem pa_rec : ∀ n : ℕ, 5 ≤ n →
    (-6 * (n : ℚ) ^ 2 - (n : ℚ) + 51) * pa n + (12 * (n : ℚ) ^ 2 - 4 * (n : ℚ) - 114) * pa (n - 1)
      + (18 * (n : ℚ) ^ 2 - 51 * (n : ℚ) + 81) * pa (n - 2)
      + (-48 * (n : ℚ) ^ 2 + 172 * (n : ℚ) - 150) * pa (n - 3)
      + (24 * (n : ℚ) ^ 2 - 116 * (n : ℚ) + 132) * pa (n - 4) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold pa G
  set A := (-X ^ 3 + X ^ 4 + 3 * X ^ 5 - 3 * X ^ 6 + 2 * X ^ 7 + (X ^ 3 - X ^ 4 - X ^ 5 + X ^ 6) * S) * (2 - 6 * X + 4 * X ^ 2)⁻¹ with e
  have q : -C 24 * Dd (Dd A) * X ^ 2 + C 48 * Dd (Dd A) * X ^ 3 + C 72 * Dd (Dd A) * X ^ 4 - C 192 * Dd (Dd A) * X ^ 5 + C 96 * Dd (Dd A) * X ^ 6 + C 260 * Dd A * X - C 448 * Dd A * X ^ 2 - C 708 * Dd A * X ^ 3 + C 1648 * Dd A * X ^ 4 - C 752 * Dd A * X ^ 5 - C 636 * A + C 824 * A * X + C 2292 * A * X ^ 2 - C 4392 * A * X ^ 3 + C 1840 * A * X ^ 4 =
      C 176 * X ^ 7 + C 4 * X ^ 8 := mul_left_cancel₀ (a := (C 1 * X ^ 2 - C 5 * X ^ 3 + C 7 * X ^ 4 + C 1 * X ^ 5 - C 8 * X ^ 6 + C 4 * X ^ 7 : ℚ⟦X⟧)) (fun z => by have := congrArg (coeff 2) z; simp [coeff_C_mul, coeff_X_pow] at this) (by
    have h := ode S (X ^ 3 - X ^ 4 - X ^ 5 + X ^ 6) (A * (2 - 6 * X + 4 * X ^ 2) - (-X ^ 3 + X ^ 4 + 3 * X ^ 5 - 3 * X ^ 6 + 2 * X ^ 7)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg Dd h
    simp [s, R, dd] at h h2
    simp only [map_ofNat, map_one]
    linear_combination (-6 * X + 18 * X ^ 2 - 12 * X ^ 3) * h2 + (65 - 213 * X + 154 * X ^ 2) * h)
  have c := congrArg (coeff (k + 11)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c

end OMA.P_oeis_a191782_c2

open OMA.P_oeis_a191782_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a191782_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact pa_rec n hn
