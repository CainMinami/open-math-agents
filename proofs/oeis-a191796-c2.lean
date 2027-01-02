import OMAStatements.S_oeis_a191796_c2
import Mathlib

namespace OMA.P_oeis_a191796_c2

open OMA.S_oeis_a191796_c2 PowerSeries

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
/-- The number of DUU's of a list. -/
noncomputable def occ (p : List Step) : ℕ :=
  ∑ i ∈ Finset.range p.length, if DUUAt p i then 1 else 0

lemma DUUAt_succ (x : Step) (p : List Step) (i : ℕ) : DUUAt (x :: p) (i + 1) ↔ DUUAt p i := by
  simp [DUUAt]

lemma occ_cons (x : Step) (p : List Step) :
    occ (x :: p) = occ p + (if (x :: p).take 3 = [Step.D, Step.U, Step.U] then 1 else 0) := by
  classical
  simp only [occ, List.length_cons, Finset.sum_range_succ']
  congr 1
  simp [DUUAt]

lemma occ_U (p : List Step) : occ (Step.U :: p) = occ p := by
  rw [occ_cons]; simp

lemma occ_D (p : List Step) :
    occ (Step.D :: p) = occ p + (if p.take 2 = [Step.U, Step.U] then 1 else 0) := by
  rw [occ_cons]; simp

lemma DUUAt_lt (p : List Step) (i : ℕ) (h : DUUAt p i) : i < p.length := by
  by_contra hc
  rw [DUUAt, List.drop_eq_nil_of_le (by omega)] at h
  simp at h

open Classical in
/-- The number of left factors of length `L` from height `h`. -/
noncomputable def g (L h : ℕ) : ℕ := ((ws L).map (fun p => if IsLeftFactor h p then 1 else 0)).sum

open Classical in
/-- The number of DUU's in all left factors of length `L` from height `h`. -/
noncomputable def tot (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if IsLeftFactor h p then occ p else 0)).sum

open Classical in
/-- Those left factors from height `h` that start with U U. -/
noncomputable def hU (L h : ℕ) : ℕ :=
  ((ws L).map (fun p => if IsLeftFactor h p ∧ p.take 2 = [Step.U, Step.U] then 1 else 0)).sum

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
  simp [tot, ws, occ]

lemma tot_succ0 (L : ℕ) : tot (L + 1) 0 = tot L 1 := by
  classical
  simp [tot, ws, List.map_append, List.sum_append, Function.comp_def, W_U, W_D0, occ_U]

lemma tot_succ (L h : ℕ) : tot (L + 1) (h + 1) = tot L (h + 2) + tot L h + hU L h := by
  classical
  simp only [tot, hU, ws, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    W_U, W_D, occ_U, occ_D]
  simp only [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro p _
  by_cases h1 : IsLeftFactor h p <;> by_cases h2 : p.take 2 = [Step.U, Step.U] <;> simp [h1, h2] <;> ring

lemma hU_zero (h : ℕ) : hU 0 h = 0 := by
  classical
  simp [hU, ws]

lemma hU_one (h : ℕ) : hU 1 h = 0 := by
  classical
  simp [hU, ws]

lemma hU_two (L h : ℕ) : hU (L + 2) h = g L (h + 2) := by
  classical
  simp [hU, g, ws, List.map_append, List.sum_append, Function.comp_def, W_U]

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

lemma Θ_zero : Θ 0 = X * Θ 1 := by
  ext n
  rcases n with _ | m
  · simp [Θ, tot_zero]
  · rw [coeff_succ_X_mul]
    simp [Θ, tot_succ0]

lemma Θ_succ (h : ℕ) : Θ (h + 1) = X * (Θ (h + 2) + Θ h) + X ^ 3 * Φ (h + 2) := by
  ext n
  rcases n with _ | m
  · simp [Θ, tot_zero]
  · rw [map_add, coeff_succ_X_mul, show X ^ 3 * Φ (h + 2) = X * (X ^ 2 * Φ (h + 2)) by ring,
      coeff_succ_X_mul]
    simp only [Θ, Φ, coeff_mk, map_add, tot_succ]
    rcases m with _ | _ | m
    · simp [hU_zero, coeff_X_pow]
    · simp [hU_one, coeff_X_pow_mul']
    · rw [coeff_X_pow_mul', if_pos (by omega), show m + 1 + 1 - 2 = m by omega, coeff_mk,
        hU_two]
      push_cast; ring

lemma uniq (DΦ DΘ : ℕ → ℚ⟦X⟧) (h0 : DΦ 0 = X * DΦ 1)
    (hs : ∀ h, DΦ (h + 1) = X * (DΦ (h + 2) + DΦ h)) (t0 : DΘ 0 = X * DΘ 1)
    (ts : ∀ h, DΘ (h + 1) = X * (DΘ (h + 2) + DΘ h) + X ^ 3 * DΦ (h + 2)) :
    ∀ h, DΘ h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ DΦ h ∧ X ^ n ∣ DΘ h := by
    intro n
    induction n with
    | zero => exact fun h => ⟨by simp, by simp⟩
    | succ n ih =>
      have xs : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X * Y := fun Y hY => by
        rw [pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ hY
      intro h
      rcases h with _ | h
      · exact ⟨by rw [h0]; exact xs _ (ih 1).1, by rw [t0]; exact xs _ (ih 1).2⟩
      · refine ⟨by rw [hs h]; exact xs _ (dvd_add (ih (h + 2)).1 (ih h).1), ?_⟩
        rw [ts h, show X ^ 3 * DΦ (h + 2) = X * (X ^ 2 * DΦ (h + 2)) by ring, ← mul_add]
        exact xs _ (dvd_add (dvd_add (ih (h + 2)).2 (ih h).2) (Dvd.dvd.mul_left (ih (h + 2)).1 _))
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
noncomputable def K2 : ℚ⟦X⟧ := (1 - 2 * X * lam)⁻¹

lemma hA : A * (1 - 2 * X) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
lemma hK1 : K1 * (1 - X * lam) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
lemma hK2 : K2 * (1 - 2 * X * lam) = 1 := PowerSeries.inv_mul_cancel _ (by simp)

noncomputable def B : ℚ⟦X⟧ := -(X * A) * K1
noncomputable def c1 : ℚ⟦X⟧ := X ^ 3 * A * A
noncomputable def c3 : ℚ⟦X⟧ := X ^ 3 * B * lam * K2
noncomputable def c2 : ℚ⟦X⟧ := (X * c1 + X * c3 * lam - c1) * K1

lemma hB : B * (1 - X * lam) = -(X * A) := by
  unfold B; linear_combination (-(X * A)) * hK1
lemma hc1 : c1 * (1 - 2 * X) = X ^ 3 * A := by
  unfold c1; linear_combination (X ^ 3 * A) * hA
lemma hc3 : c3 * (1 - 2 * X * lam) = X ^ 3 * B * lam := by
  unfold c3; linear_combination (X ^ 3 * B * lam) * hK2
lemma hc2 : c2 * (1 - X * lam) = X * c1 + X * c3 * lam - c1 := by
  unfold c2; linear_combination (X * c1 + X * c3 * lam - c1) * hK1

/-- The candidate solution. -/
noncomputable def Ψ (h : ℕ) : ℚ⟦X⟧ := A + B * lam ^ h
noncomputable def Θc (h : ℕ) : ℚ⟦X⟧ := c1 + (c2 + c3 * (h : ℚ⟦X⟧)) * lam ^ h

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
    (by
      have e1 := Θ_zero
      have e2 : Θc 0 = X * Θc 1 := by
        simp only [Θc, pow_zero, pow_one, mul_one, Nat.cast_zero, Nat.cast_one, mul_zero,
          add_zero]
        linear_combination hc2
      linear_combination e1 - e2)
    (fun h => by
      have e1 := Θ_succ h
      have e2 : Θc (h + 1) = X * (Θc (h + 2) + Θc h) + X ^ 3 * Ψ (h + 2) := by
        simp only [Θc, Ψ]
        push_cast
        linear_combination hc1 + lam ^ h * (-(c2 + c3 * (h : ℚ⟦X⟧)) * quad + lam * hc3)
      linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

lemma G_eq : G = X * (c1 + c2) := by
  have hQ : (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3 : ℚ⟦X⟧) *
      (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat PowerSeries.C])
  have hne : (-(2 * X - 1) ^ 2 * (lam * X - 1) ^ 2 * (2 * lam * X - 1) : ℚ⟦X⟧) ≠ 0 := by
    intro e
    have := congrArg constantCoeff e
    simp at this
  have hq := quad
  have key : (-(2 * X - 1) ^ 2 * (lam * X - 1) ^ 2 * (2 * lam * X - 1)) *
      (X * (c1 + c2) * (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3) -
        (1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5 + (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * S))
      = 0 := by
    rw [S_eq]
    linear_combination (2*X*(2*X - 1)^4*(2*X + 1)*(lam*X - 1)*(2*lam*X - 1)) * hc2 + (-2*lam*X^2*(2*X - 1)^4*(2*X + 1)*(lam*X - 1)) * hc3 + (2*X^2*(lam - 1)*(2*X - 1)^3*(2*X + 1)*(lam*X - 1)*(2*lam*X - 1)) * hc1 + (2*lam^2*X^5*(2*X - 1)^4*(2*X + 1)) * hB + (-2*X^5*(2*X - 1)^2*(2*X + 1)*(2*lam^3*X^2 - 4*lam^2*X^2 - 2*lam^2*X + 3*lam*X + lam - 1)) * hA + (2*X*(2*X - 1)^2*(8*lam^2*X^6 - 2*lam^2*X^5 - 10*lam^2*X^4 + 2*lam^2*X^2 - 6*lam*X^5 + 3*lam*X^4 + 13*lam*X^3 - 3*lam*X + 2*X^4 - X^3 - 4*X^2 + 1)) * hq
  have k2 := (mul_eq_zero.1 key).resolve_left hne
  have k3 : X * (c1 + c2) * (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3) =
      1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5 + (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * S := by
    linear_combination k2
  rw [G, ← k3, mul_assoc, hQ, mul_one]

lemma a_eq_tot (n : ℕ) : a n = tot n 0 := by
  classical
  let T : Finset (List Step × ℕ) :=
    ((ws n).toFinset ×ˢ Finset.range n).filter (fun q => IsLeftFactor 0 q.1 ∧ DUUAt q.1 q.2)
  have e : {q : List Step × ℕ // q.1.length = n ∧ IsLeftFactor 0 q.1 ∧ DUUAt q.1 q.2} ≃
      {q // q ∈ T} :=
    Equiv.subtypeEquivRight (fun q => by
      simp only [T, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, mem_ws,
        Finset.mem_range]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h1 ▸ DUUAt_lt _ _ h3⟩, h2, h3⟩
      · rintro ⟨⟨h1, _⟩, h2, h3⟩
        exact ⟨h1, h2, h3⟩)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_filter,
    Finset.sum_product, tot, ← List.sum_toFinset _ (nodup_ws n)]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [List.mem_toFinset, mem_ws] at hp
  by_cases hW : IsLeftFactor 0 p
  · simp [hW, occ, hp]
  · simp [hW]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 1) G := by
  have h := congrArg (coeff n) (Θ_eq 0)
  simp only [Θ, Θc, coeff_mk, pow_zero, mul_one, Nat.cast_zero, mul_zero, add_zero] at h
  rw [a_eq_tot, h, G_eq, coeff_succ_X_mul]

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 1) G

noncomputable abbrev Dd := d⁄dX ℚ

lemma dd (n : ℕ) [n.AtLeastTwo] : Dd (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat C n]; simp

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * Dd T = (2 * S ^ 2 * Dd V + V * Dd (S ^ 2)) * T := by
  simp [q]; ring

/-- Mathar's recurrence for the coefficients of the g.f. (the former edition's theorem; the
proof is the one on main, by the former edition's prover). -/
theorem pa_rec : ∀ n : ℕ, 5 ≤ n →
    (-2527 * (n : ℚ) ^ 3 - 18490 * (n : ℚ) ^ 2 + 130597 * (n : ℚ) + 146560) * pa n
      + (-2527 * (n : ℚ) ^ 3 + 68000 * (n : ℚ) ^ 2 - 231053 * (n : ℚ) - 293120) * pa (n - 1)
      + (25270 * (n : ℚ) ^ 3 + 1812 * (n : ℚ) ^ 2 - 858790 * (n : ℚ) + 1492968) * pa (n - 2)
      + (10108 * (n : ℚ) ^ 3 - 282108 * (n : ℚ) ^ 2 + 1266968 * (n : ℚ) - 1266096) * pa (n - 3)
      + (-60648 * (n : ℚ) ^ 3 + 308808 * (n : ℚ) ^ 2 + 660096 * (n : ℚ) - 3439680) * pa (n - 4)
        = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold pa G
  set A := (1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5 + (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * S) * (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3)⁻¹ with e
  have q : -C 10108 * Dd (Dd (Dd A)) * X ^ 2 - C 10108 * Dd (Dd (Dd A)) * X ^ 3 + C 101080 * Dd (Dd (Dd A)) * X ^ 4 + C 40432 * Dd (Dd (Dd A)) * X ^ 5 - C 242592 * Dd (Dd (Dd A)) * X ^ 6 - C 73960 * Dd (Dd A) * X + C 241676 * Dd (Dd A) * X ^ 2 + C 613728 * Dd (Dd A) * X ^ 3 - C 764544 * Dd (Dd A) * X ^ 4 - C 1675872 * Dd (Dd A) * X ^ 5 + C 586240 * Dd A - C 662320 * Dd A * X - C 2705856 * Dd A * X ^ 2 + C 193920 * Dd A * X ^ 3 + C 2311104 * Dd A * X ^ 4 - C 1172480 * A + C 2645040 * A * X + C 881088 * A * X ^ 2 - C 1270464 * A * X ^ 3 =
      C 845520 * X ^ 4 := mul_left_cancel₀ (a := R ^ 3 * (-1 + 10 * X ^ 2 + 2 * X ^ 3 - 33 * X ^ 4 - 10 * X ^ 5 + 39 * X ^ 6 + 8 * X ^ 7 - 16 * X ^ 8)) (fun z => absurd (congrArg (coeff 0) z) (by simp [R])) (by
    have g := ode S (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) (A * (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3) - (1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel] <;> simp [map_ofNat])
    have h := congrArg Dd g
    have i := congrArg Dd h
    simp [s, R, dd] at g h i
    simp only [R, map_ofNat]
    linear_combination (-2527 * X ^ 2 - 7581 * X ^ 3 + 32851 * X ^ 4 + 101080 * X ^ 5 - 144039 * X ^ 6 - 475076 * X ^ 7 + 222376 * X ^ 8 + 889504 * X ^ 9 - 40432 * X ^ 10 - 485184 * X ^ 11) * i + (-18490 * X + 8277 * X ^ 2 + 174668 * X ^ 3 - 293798 * X ^ 4 - 533940 * X ^ 5 + 2269220 * X ^ 6 + 742192 * X ^ 7 - 6008640 * X ^ 8 - 871040 * X ^ 9 + 4411200 * X ^ 10) * h + (146560 + 53580 * X - 2260414 * X ^ 2 - 1080124 * X ^ 3 + 11258990 * X ^ 4 + 4656924 * X ^ 5 - 20734472 * X ^ 6 - 2739168 * X ^ 7 + 10911552 * X ^ 8 - 6848832 * X ^ 9) * g)
  have c := congrArg (coeff (k + 5)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c

end OMA.P_oeis_a191796_c2

open OMA.P_oeis_a191796_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a191796_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact pa_rec n hn
