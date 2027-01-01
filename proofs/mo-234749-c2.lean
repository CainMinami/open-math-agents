import OMAStatements.S_mo_234749_c2

/-!
# The answer is no: commuting pairs on ℓ² have no chord-arc constant

Source: https://mathoverflow.net/questions/234749, asked by Karl Marx.

`OMA.disproof` refutes `main` with n = 2 and H = ℓ²(ℕ, ℂ). The Lean proof works for any complex
Hilbert space H containing 8 orthonormal vectors u₀, ..., u₇ (`no_chord_arc`). The same argument
works for every n ≥ 2 (put zero operators in the other coordinates and project a path to its
first two coordinates); this remark is not needed for the refutation.

## The two pairs
Index ℂ⁸ = ℂ⁴ ⊗ ℂ² by 2a + p (a < 4, p < 2). Let J be the shift e_a ↦ e_{a+1} of ℂ⁴ (so J⁴ = 0),
and in M₂(ℂ) let e = E₁₂, f = E₂₁. For a large L and d = L⁻¹⁰ put
  A0 = J ⊗ 1 + d Σ_i E_{i3} ⊗ b_i with b = (-e, -L f, L² e, 0),  C0 = L A0⁵,
  A1 = A0 + d E₀₇ (that is, b₀ replaced by 0),  C1(e_j ⊗ v) = A1^j (d Σ_i e_i ⊗ c'_i v)
  with c' = (f, -L e, -L² f, L³ e).
(The coefficients come from B(y) = (y² - 1)e - y f and C(y) = y B(y), which commute identically,
as do B + e = y(ye - f) and C + f = (y² - 1)(ye - f).) The entries are written out in `A0`,
`C0`, `A1`, `C1`; `A0_comm` and `A1_comm` check [A0, C0] = [A1, C1] = 0 entry by entry.
On H let emb(X) = Σ X_ij |u_i⟩⟨u_j| and Q = 1 - emb(1), and take the commuting pairs
  S⁰ = (emb A0 + 50 Q, emb C0),  S¹ = (emb A1 + 50 Q, emb C1)   (`pairOp`, `pairOp_comm`).
Then ‖S⁰ - S¹‖ ≤ 6d.

## The contradiction
Suppose M works. Put m = 6 max(M, 0) + 1 and L = 1000 m². A path of length at most
M ‖S⁰ - S¹‖ stays within m d of S⁰. The function t ↦ Re⟨u₀, γ(t)₀ u₇⟩ is continuous, equals
-d at t = 0 and 0 at t = 1, so it equals -d/2 at some t. There (A', C') = γ(t) commutes and lies
within m d of S⁰.
1. Compression (`compress`). Let a, c be the 8 × 8 compressions ⟨u_k, · u_l⟩ of A', C'. Then
   [a, c]_ij = ⟨u_i, C' Q X u_j⟩ - ⟨u_i, X Q C' u_j⟩ with X = A' - S⁰₁. On the range of Q the first
   operator is 50 + O(md), while the compression a has entries of size ≤ 2; the vectors
   z_j = Q C' u_j and the functionals ψ_i = ⟨u_i, C' Q ·⟩ therefore satisfy equations of the form
   50 z_j = Σ_k a_kj z_k + (terms of size O(m²d² + L³ m d²)), and the same for ψ_i. Summing over
   the 8 indices gives Σ ‖z_j‖, Σ ‖ψ_i‖ = O(m²d² + L³ m d²), hence |[a, c]_ij| ≤ ε with
   ε L² ≤ d² (`eps_bound`).
2. Write a = A0 + d E, c = C0 + d F. Then |E_kl|, |F_kl| ≤ m and Re E₀₇ = 1/2.
3. The core (`core`) uses Δ = [a, c] (entries ≤ ε):
   * d [J ⊗ 1, F] = Δ - d²[β, F] - d [E, C0] - d²[E, F] (`Dl_split`, `JF_id`), so every entry of
     [J ⊗ 1, F] is at most 1/L². This controls the blocks of F above the diagonal and the
     differences of its diagonal blocks.
   * Three exact polynomial identities, partial traces of Δ (J ⊗ 1)^k over ℂ⁴ (`s0_id`, `s2_id`,
     `s3_id`), give |E₁₆| ≤ 4m/L, |E₀₇ - F₇₆| ≤ 4m/L and |F₇₆ (E₀₇ - 1)| ≤ 0.03.
   * E₀₇ (E₀₇ - 1) has real part -1/4 - (Im E₀₇)², so
     1/4 ≤ |E₀₇ - F₇₆| (m + 1) + |F₇₆ (E₀₇ - 1)| ≤ 0.04, a contradiction.
   In the limit L → ∞ these are the equations [G, e] = 0, [e, Φ] - [G, f] = 0 and
   [-e, Φ] + [G, Φ] = 0 for the (0,3) block G of E and the common diagonal block Φ of F, which
   force τ² = τ for τ = G₁₂ = E₀₇; Re τ = 1/2 is impossible.
All estimates are explicit; the arithmetic lemmas `small_facts`, `ar_JF`, `ar_E16`, `ar_s2`,
`ar_final` collect them.

Prior work: none found. The question has no answers on MathOverflow; its one comment, by Chris
Ramsey, asks whether the property is known for tuples of commuting unitaries (not addressed here).
The self-adjoint version (MathOverflow question 51345) is a different question; a literature search
found no result on either.

Proof by @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA_mo_234749_c2_aux

open Matrix

noncomputable def A0 (L d : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  !![0, 0, 0, 0, 0, 0, 0, -d;
     0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, -L*d, 0;
     0, 0, 1, 0, 0, 0, 0, L^2*d;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0]

noncomputable def A1 (L d : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, -L*d, 0;
     0, 0, 1, 0, 0, 0, 0, L^2*d;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0]

noncomputable def C0 (L d : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  !![0, 0, 0, 0, L^2*d^2, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, -L*d, 0, 0, 0, 0, L^2*d^2, 0;
     0, 0, 0, -L^4*d^2, 0, 0, 0, L^2*d^2;
     0, 0, 0, -L*d, -L^4*d^2, 0, 0, 0;
     -L^2*d, 0, 0, 0, 0, -L^4*d^2, 0, 0;
     0, L^3*d, 0, 0, 0, -L*d, -L^4*d^2, 0;
     0, 0, -L^2*d, 0, 0, 0, 0, -L^4*d^2]

noncomputable def C1 (L d : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
     d, 0, 0, 0, 0, 0, 0, 0;
     0, -L*d, 0, 0, 0, 0, 0, 0;
     0, 0, d, -L^4*d^2, 0, 0, 0, L^2*d^2;
     0, 0, 0, -L*d, -L^4*d^2, 0, 0, 0;
     -L^2*d, 0, 0, 0, d, -L^4*d^2, 0, 0;
     0, L^3*d, 0, 0, 0, -L*d, -L^4*d^2, 0;
     0, 0, -L^2*d, 0, 0, 0, d, -L^4*d^2]

noncomputable def Bt (L : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  !![0, 0, 0, 0, 0, 0, 0, -1;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -L, 0;
     0, 0, 0, 0, 0, 0, 0, L^2;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0]

noncomputable def C1p (L : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, -L, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -L, 0, 0, 0, 0;
     -L^2, 0, 0, 0, 0, 0, 0, 0;
     0, L^3, 0, 0, 0, -L, 0, 0;
     0, 0, -L^2, 0, 0, 0, 0, 0]

noncomputable def Rm (L : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  !![0, 0, 0, 0, L^2, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, L^2, 0;
     0, 0, 0, -L^4, 0, 0, 0, L^2;
     0, 0, 0, 0, -L^4, 0, 0, 0;
     0, 0, 0, 0, 0, -L^4, 0, 0;
     0, 0, 0, 0, 0, 0, -L^4, 0;
     0, 0, 0, 0, 0, 0, 0, -L^4]

noncomputable def J8 : Matrix (Fin 8) (Fin 8) ℂ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0]


/-- The commutator defect of the perturbed pair `(A0 + d E, C0 + d F)`. -/
noncomputable def Dl (L d : ℂ) (E F : Matrix (Fin 8) (Fin 8) ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  (A0 L d + d • E) * (C0 L d + d • F) - (C0 L d + d • F) * (A0 L d + d • E)

theorem A0_comm (L d : ℂ) : A0 L d * C0 L d = C0 L d * A0 L d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [A0, C0, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem A1_comm (L d : ℂ) : A1 L d * C1 L d = C1 L d * A1 L d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [A1, C1, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem A0_split (L d : ℂ) : A0 L d = J8 + d • Bt L := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A0, J8, Bt] <;> ring

theorem Dl_split (L d : ℂ) (E F : Matrix (Fin 8) (Fin 8) ℂ) :
    Dl L d E F = d • (J8 * F - F * J8) + d ^ 2 • (Bt L * F - F * Bt L) +
      d • (E * C0 L d - C0 L d * E) + d ^ 2 • (E * F - F * E) := by
  have h := A0_comm L d
  have hs := A0_split L d
  unfold Dl
  rw [hs] at h ⊢
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul,
    pow_two] at h ⊢
  rw [h]
  abel

section ids
variable (L d : ℂ) (E F : Matrix (Fin 8) (Fin 8) ℂ)


theorem s0_id : d ^ 2 * L ^ 3 * E 1 6 =
    (Dl L d E F 1 1 + Dl L d E F 3 3 + Dl L d E F 5 5 + Dl L d E F 7 7) -
      d ^ 2 * ((L ^ 2 * (E 0 5 + E 2 7 - F 7 4) - L * (E 1 2 + E 3 4 + E 5 6 + F 6 3) + F 7 0) +
        ((E * F - F * E) 1 1 + (E * F - F * E) 3 3 + (E * F - F * E) 5 5 + (E * F - F * E) 7 7)) -
      d ^ 3 * ((E * Rm L - Rm L * E) 1 1 + (E * Rm L - Rm L * E) 3 3 + (E * Rm L - Rm L * E) 5 5 + (E * Rm L - Rm L * E) 7 7) := by
  simp only [Dl, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Fin.sum_univ_eight, A0, C0, Rm, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  simp only [Matrix.cons_val]
  ring

theorem s2_id : d ^ 2 * L ^ 2 * (F 7 6 - E 0 7) =
    (Dl L d E F 0 2 + Dl L d E F 2 4 + Dl L d E F 4 6) -
      d ^ 2 * (L * (E 1 4 + E 3 6 + F 4 3) - F 7 2 + ((E * F - F * E) 0 2 + (E * F - F * E) 2 4 + (E * F - F * E) 4 6)) -
      d ^ 3 * ((E * Rm L - Rm L * E) 0 2 + (E * Rm L - Rm L * E) 2 4 + (E * Rm L - Rm L * E) 4 6) := by
  simp only [Dl, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Fin.sum_univ_eight, A0, C0, Rm, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  simp only [Matrix.cons_val]
  ring

theorem s3_id : d ^ 2 * (F 7 6 * (E 0 7 - 1)) =
    Dl L d E F 0 6 + d ^ 2 * L * (J8 * F - F * J8) 0 1 -
      d ^ 2 * (E 0 0 * (J8 * F - F * J8) 2 6 + E 0 1 * (J8 * F - F * J8) 3 6 + E 0 2 * (J8 * F - F * J8) 4 6 + E 0 3 * (J8 * F - F * J8) 5 6 +
        E 0 4 * (J8 * F - F * J8) 6 6 + E 0 5 * (J8 * F - F * J8) 7 6 - E 0 6 * ((J8 * F - F * J8) 2 0 + (J8 * F - F * J8) 4 2 + (J8 * F - F * J8) 6 4) - E 1 6 * F 0 1 +
        E 2 6 * (J8 * F - F * J8) 0 0 + E 3 6 * (J8 * F - F * J8) 0 1 + E 4 6 * (J8 * F - F * J8) 0 2 + E 5 6 * (J8 * F - F * J8) 0 3 + E 6 6 * (J8 * F - F * J8) 0 4 +
        E 7 6 * (J8 * F - F * J8) 0 5) -
      d ^ 3 * (E * Rm L - Rm L * E) 0 6 := by
  simp only [Dl, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Fin.sum_univ_eight, A0, C0, Rm, J8, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  simp only [Matrix.cons_val]
  ring

theorem JF_id (i j : Fin 8) : d * (J8 * F - F * J8) i j =
    Dl L d E F i j - d ^ 2 * (Bt L * F - F * Bt L) i j - d * (E * C0 L d - C0 L d * E) i j -
      d ^ 2 * (E * F - F * E) i j := by
  rw [Dl_split]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end ids

section bounds

theorem norm_mul_entry_le {X Y : Matrix (Fin 8) (Fin 8) ℂ} {a b : ℝ}
    (hX : ∀ i j, ‖X i j‖ ≤ a) (hY : ∀ i j, ‖Y i j‖ ≤ b) (i j : Fin 8) :
    ‖(X * Y) i j‖ ≤ 8 * (a * b) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans (hX 0 0)
  rw [Matrix.mul_apply]
  calc ‖∑ k, X i k * Y k j‖ ≤ ∑ k, ‖X i k * Y k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin 8, a * b := by
        gcongr with k
        rw [norm_mul]
        exact mul_le_mul (hX _ _) (hY _ _) (norm_nonneg _) ha
    _ = 8 * (a * b) := by simp

theorem norm_comm_entry_le {X Y : Matrix (Fin 8) (Fin 8) ℂ} {a b : ℝ}
    (hX : ∀ i j, ‖X i j‖ ≤ a) (hY : ∀ i j, ‖Y i j‖ ≤ b) (i j : Fin 8) :
    ‖(X * Y - Y * X) i j‖ ≤ 16 * (a * b) := by
  rw [Matrix.sub_apply]
  have h1 := norm_mul_entry_le hX hY i j
  have h2 := norm_mul_entry_le hY hX i j
  calc _ ≤ ‖(X * Y) i j‖ + ‖(Y * X) i j‖ := norm_sub_le _ _
    _ ≤ 8 * (a * b) + 8 * (b * a) := add_le_add h1 h2
    _ = 16 * (a * b) := by ring

theorem Rm_le {L : ℝ} (hL : 1 ≤ L) (i j : Fin 8) : ‖Rm (L : ℂ) i j‖ ≤ L ^ 4 := by
  have h0 : (0:ℝ) ≤ L := by linarith
  have h2 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [Rm, abs_of_nonneg h0] <;> first | positivity | linarith

theorem Bt_le {L : ℝ} (hL : 1 ≤ L) (i j : Fin 8) : ‖Bt (L : ℂ) i j‖ ≤ L ^ 2 := by
  have h0 : (0:ℝ) ≤ L := by linarith
  have h2 : L ≤ L ^ 2 := by nlinarith
  have h1 : 1 ≤ L ^ 2 := by nlinarith
  fin_cases i <;> fin_cases j <;> simp [Bt, abs_of_nonneg h0] <;> first | positivity | linarith

theorem C0_le {L d : ℝ} (hL : 1 ≤ L) (hd : 0 ≤ d) (hLd : L * d ≤ 1) (i j : Fin 8) :
    ‖C0 (L : ℂ) (d : ℂ) i j‖ ≤ L ^ 3 * d := by
  have h0 : (0:ℝ) ≤ L := by linarith
  have e1 : L * d ≤ L ^ 3 * d := by
    have : L ^ 1 ≤ L ^ 3 := pow_le_pow_right₀ hL (by norm_num)
    rw [pow_one] at this
    exact mul_le_mul_of_nonneg_right this hd
  have e2 : L ^ 2 * d ≤ L ^ 3 * d :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by norm_num)) hd
  have e3 : L ^ 4 * d ^ 2 ≤ L ^ 3 * d := by
    have : L ^ 4 * d ^ 2 = (L ^ 3 * d) * (L * d) := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) hLd
  have e4 : L ^ 2 * d ^ 2 ≤ L ^ 3 * d := by
    have : L ^ 2 * d ^ 2 = (L * d) * (L * d) := by ring
    rw [this]; nlinarith
  fin_cases i <;> fin_cases j <;> simp [C0, abs_of_nonneg h0, abs_of_nonneg hd] <;>
    first | positivity | linarith

theorem A0_le {L d : ℝ} (hL : 1 ≤ L) (hd : 0 ≤ d) (hLd : L ^ 2 * d ≤ 1) (i j : Fin 8) :
    ‖A0 (L : ℂ) (d : ℂ) i j‖ ≤ 1 := by
  have h0 : (0:ℝ) ≤ L := by linarith
  have e1 : L * d ≤ 1 := by nlinarith
  have e2 : d ≤ 1 := by nlinarith
  fin_cases i <;> fin_cases j <;> simp [A0, abs_of_nonneg h0, abs_of_nonneg hd] <;>
    first | positivity | linarith

end bounds

section arith
variable {m L d ε : ℝ}

/-- Elementary consequences of the size conditions on `m, L, d, ε`. -/
theorem small_facts (hm : 1 ≤ m) (hL : 1000 * m ^ 2 ≤ L) (hd : 0 < d)
    (hdL : d * L ^ 7 ≤ 1) (hε : ε * L ^ 2 ≤ d ^ 2) :
    1000 ≤ L ∧ m ≤ L ∧ 1000 * (d * L ^ 6) ≤ 1 ∧ 1000 * d ≤ 1 ∧
      1000 * (d * (m * L ^ 4)) ≤ 1 ∧ ε ≤ d ^ 2 * (1 / 10 ^ 6) ∧ L * d ≤ 1 ∧ L ^ 2 * d ≤ 1 := by
  have hm0 : 0 ≤ m := by linarith
  have hL1 : 1000 ≤ L := by nlinarith
  have hmL : m ≤ L := by nlinarith
  have hdL6 : 1000 * (d * L ^ 6) ≤ 1 := by
    have : d * L ^ 7 = (d * L ^ 6) * L := by ring
    have h6 : 0 ≤ d * L ^ 6 := by positivity
    nlinarith
  have hL6 : 1 ≤ L ^ 6 := one_le_pow₀ (by linarith)
  have hL5 : L ^ 5 ≤ L ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL2 : L ^ 2 ≤ L ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL1' : L ≤ L ^ 6 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hd1000 : 1000 * d ≤ 1 := by nlinarith
  refine ⟨hL1, hmL, hdL6, hd1000, ?_, ?_, ?_, ?_⟩
  · have h1 : m * L ^ 4 ≤ L ^ 6 := by
      have h5 : m * L ^ 4 ≤ L * L ^ 4 := mul_le_mul_of_nonneg_right hmL (by positivity)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hd.le]
  · have hsq : 10 ^ 6 ≤ L ^ 2 := by nlinarith
    have hε0 : 0 ≤ ε * 10 ^ 6 ∨ ε < 0 := by
      rcases le_or_gt 0 ε with h | h
      · left; positivity
      · right; exact h
    rcases hε0 with h | h
    · have : ε * 10 ^ 6 ≤ ε * L ^ 2 := by
        have : 0 ≤ ε := by nlinarith
        exact mul_le_mul_of_nonneg_left hsq this
      have : ε * 10 ^ 6 ≤ d ^ 2 := le_trans this hε
      have : d ^ 2 * (1 / 10 ^ 6) = d ^ 2 / 10 ^ 6 := by ring
      rw [this, le_div_iff₀ (by norm_num)]
      linarith
    · have : 0 ≤ d ^ 2 * (1 / 10 ^ 6) := by positivity
      linarith
  · nlinarith [mul_le_mul_of_nonneg_left hL1' hd.le]
  · nlinarith [mul_le_mul_of_nonneg_left hL2 hd.le]

theorem ar_JF (hm : 1 ≤ m) (hL : 1000 * m ^ 2 ≤ L) (hd : 0 < d)
    (hdL : d * L ^ 7 ≤ 1) (hε : ε * L ^ 2 ≤ d ^ 2) {z : ℝ}
    (hz : d * z ≤ ε + d ^ 2 * (16 * (L ^ 2 * m)) + d * (16 * (m * (L ^ 3 * d))) +
      d ^ 2 * (16 * (m * m))) : z ≤ 1 / L ^ 2 := by
  obtain ⟨hL1, hmL, hdL6, hd1000, -, -, -, -⟩ := small_facts hm hL hd hdL hε
  have hm0 : 0 ≤ m := by linarith
  have p1 : L ^ 2 * m * L ^ 2 ≤ L ^ 6 := by
    have : L ^ 5 ≤ L ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : L ^ 4 * m ≤ L ^ 4 * L := mul_le_mul_of_nonneg_left hmL (by positivity)
    nlinarith
  have p2 : m * L ^ 3 * L ^ 2 ≤ L ^ 6 := by
    have : m * L ^ 5 ≤ L * L ^ 5 := mul_le_mul_of_nonneg_right hmL (by positivity)
    nlinarith
  have p3 : m * m * L ^ 2 ≤ L ^ 6 := by
    have : m * m ≤ L * L := mul_le_mul hmL hmL hm0 (by linarith)
    have : L ^ 4 ≤ L ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hd2 : 0 ≤ d ^ 2 := by positivity
  have k1 : d * (z * L ^ 2) ≤ d ^ 2 + d ^ 2 * (48 * L ^ 6) := by
    have := mul_le_mul_of_nonneg_right hz (sq_nonneg L)
    nlinarith [mul_le_mul_of_nonneg_left p1 hd2, mul_le_mul_of_nonneg_left p2 hd2,
      mul_le_mul_of_nonneg_left p3 hd2]
  have k2 : z * L ^ 2 ≤ d + d * (48 * L ^ 6) := by
    have : d * (z * L ^ 2) ≤ d * (d + d * (48 * L ^ 6)) := by nlinarith
    exact le_of_mul_le_mul_left this hd
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem ar_E16 (hm : 1 ≤ m) (hL : 1000 * m ^ 2 ≤ L) (hd : 0 < d)
    (hdL : d * L ^ 7 ≤ 1) (hε : ε * L ^ 2 ≤ d ^ 2) {w : ℝ}
    (h1 : d ^ 2 * L ^ 3 * w ≤
        (ε + ε + ε + ε) + d ^ 2 * ((L ^ 2 * (m + m + m) + L * (m + m + m + m) + m) +
          (16 * (m * m) + 16 * (m * m) + 16 * (m * m) + 16 * (m * m))) +
        d ^ 3 * (16 * (m * L ^ 4) + 16 * (m * L ^ 4) + 16 * (m * L ^ 4) + 16 * (m * L ^ 4))) :
    w ≤ 4 * m / L := by
  obtain ⟨hL1, hmL, -, -, hdmL4, hεd, -, -⟩ := small_facts hm hL hd hdL hε
  have hm0 : 0 ≤ m := by linarith
  have hL0 : 0 < L := by linarith
  have hd2 : 0 < d ^ 2 := by positivity
  have f1 : d ^ 3 * (m * L ^ 4) ≤ d ^ 2 * (1 / 1000) := by
    have : d ^ 3 * (m * L ^ 4) = d ^ 2 * (d * (m * L ^ 4)) := by ring
    rw [this]; apply mul_le_mul_of_nonneg_left _ hd2.le; linarith
  have f2 : 4 * L * m + m + 64 * m ^ 2 + 70 ≤ L ^ 2 * m := by
    have : 1000 * (L * m) ≤ L * (L * m) := mul_le_mul_of_nonneg_right hL1 (by positivity)
    have : 1000 * m ^ 2 * m ≤ L * m := mul_le_mul_of_nonneg_right hL hm0
    nlinarith
  have k : d ^ 2 * (L ^ 3 * w) ≤ d ^ 2 * (4 * m * L ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left f2 hd2.le]
  have k2 : L ^ 3 * w ≤ 4 * m * L ^ 2 := le_of_mul_le_mul_left k hd2
  rw [le_div_iff₀ hL0]
  have hL2 : 0 < L ^ 2 := by positivity
  nlinarith

theorem ar_s2 (hm : 1 ≤ m) (hL : 1000 * m ^ 2 ≤ L) (hd : 0 < d)
    (hdL : d * L ^ 7 ≤ 1) (hε : ε * L ^ 2 ≤ d ^ 2) {u : ℝ}
    (h1 : d ^ 2 * L ^ 2 * u ≤ (ε + ε + ε) + d ^ 2 * (L * (m + m + m) + m +
          (16 * (m * m) + 16 * (m * m) + 16 * (m * m))) +
        d ^ 3 * (16 * (m * L ^ 4) + 16 * (m * L ^ 4) + 16 * (m * L ^ 4))) :
    u ≤ 4 * m / L := by
  obtain ⟨hL1, hmL, -, -, hdmL4, hεd, -, -⟩ := small_facts hm hL hd hdL hε
  have hm0 : 0 ≤ m := by linarith
  have hL0 : 0 < L := by linarith
  have hd2 : 0 < d ^ 2 := by positivity
  have f1 : d ^ 3 * (m * L ^ 4) ≤ d ^ 2 * (1 / 1000) := by
    have : d ^ 3 * (m * L ^ 4) = d ^ 2 * (d * (m * L ^ 4)) := by ring
    rw [this]; apply mul_le_mul_of_nonneg_left _ hd2.le; linarith
  have f2 : m + 48 * m ^ 2 + 60 ≤ L * m := by
    have : 1000 * m ^ 2 * m ≤ L * m := mul_le_mul_of_nonneg_right hL hm0
    nlinarith
  have k : d ^ 2 * (L ^ 2 * u) ≤ d ^ 2 * (4 * m * L) := by
    nlinarith [mul_le_mul_of_nonneg_left f2 hd2.le]
  have k2 : L ^ 2 * u ≤ 4 * m * L := le_of_mul_le_mul_left k hd2
  rw [le_div_iff₀ hL0]
  nlinarith

theorem ar_final (hm : 1 ≤ m) (hL : 1000 * m ^ 2 ≤ L) (hd : 0 < d)
    (hdL : d * L ^ 7 ≤ 1) (hε : ε * L ^ 2 ≤ d ^ 2) {u v : ℝ}
    (hu : u ≤ 4 * m / L)
    (hv : d ^ 2 * v ≤ ε + d ^ 2 * L * (1 / L ^ 2) +
      d ^ 2 * (m * (1 / L ^ 2) + m * (1 / L ^ 2) + m * (1 / L ^ 2) + m * (1 / L ^ 2) +
        m * (1 / L ^ 2) + m * (1 / L ^ 2) + m * (1 / L ^ 2 + 1 / L ^ 2 + 1 / L ^ 2) + 4 * m / L * m +
        m * (1 / L ^ 2) + m * (1 / L ^ 2) + m * (1 / L ^ 2) + m * (1 / L ^ 2) + m * (1 / L ^ 2) +
        m * (1 / L ^ 2)) +
      d ^ 3 * (16 * (m * L ^ 4)))
    (h14 : 1 / 4 ≤ u * (m + 1) + v) : False := by
  obtain ⟨hL1, hmL, -, -, hdmL4, hεd, -, -⟩ := small_facts hm hL hd hdL hε
  have hm0 : 0 ≤ m := by linarith
  have hL0 : 0 < L := by linarith
  have hd2 : 0 < d ^ 2 := by positivity
  -- 1 / L and m / L are at most 1/1000
  have hiL : 1 / L ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
  have hmiL : m / L ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ hL0 (by norm_num)]; nlinarith
  have hm2iL : m ^ 2 / L ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ hL0 (by norm_num)]; nlinarith
  have hiL2 : 1 / L ^ 2 = (1 / L) * (1 / L) := by ring
  have hLiL2 : L * (1 / L ^ 2) = 1 / L := by field_simp
  have hmiL2 : m * (1 / L ^ 2) ≤ 1 / 10 ^ 6 := by
    have : m * (1 / L ^ 2) = (m / L) * (1 / L) := by ring
    rw [this]
    have h0 : 0 ≤ m / L := by positivity
    have h1 : 0 ≤ 1 / L := by positivity
    calc m / L * (1 / L) ≤ (1 / 1000) * (1 / 1000) := mul_le_mul hmiL hiL h1 (by norm_num)
      _ = 1 / 10 ^ 6 := by norm_num
  have hwm : 4 * m / L * m ≤ 4 / 1000 := by
    have e : 4 * m / L * m = 4 * (m ^ 2 / L) := by ring
    linarith
  have hum : u * (m + 1) ≤ 8 / 1000 := by
    have hu0 : u * (m + 1) ≤ 4 * m / L * (m + 1) := mul_le_mul_of_nonneg_right hu (by linarith)
    have e : 4 * m / L * (m + 1) = 4 * (m ^ 2 / L) + 4 * (m / L) := by ring
    linarith
  have hsum : m * (1 / L ^ 2) + m * (1 / L ^ 2) + m * (1 / L ^ 2) + m * (1 / L ^ 2) +
        m * (1 / L ^ 2) + m * (1 / L ^ 2) + m * (1 / L ^ 2 + 1 / L ^ 2 + 1 / L ^ 2) + 4 * m / L * m +
        m * (1 / L ^ 2) + m * (1 / L ^ 2) + m * (1 / L ^ 2) + m * (1 / L ^ 2) + m * (1 / L ^ 2) +
        m * (1 / L ^ 2) ≤ 15 / 10 ^ 6 + 4 / 1000 := by
    have e : m * (1 / L ^ 2 + 1 / L ^ 2 + 1 / L ^ 2) = 3 * (m * (1 / L ^ 2)) := by ring
    rw [e]; linarith
  have t1 : d ^ 2 * L * (1 / L ^ 2) ≤ d ^ 2 * (1 / 1000) := by
    rw [mul_assoc, hLiL2]; exact mul_le_mul_of_nonneg_left hiL hd2.le
  have t2 : d ^ 3 * (16 * (m * L ^ 4)) ≤ d ^ 2 * (16 / 1000) := by
    have : d ^ 3 * (16 * (m * L ^ 4)) = d ^ 2 * (16 * (d * (m * L ^ 4))) := by ring
    rw [this]; apply mul_le_mul_of_nonneg_left _ hd2.le; linarith
  have t3 := mul_le_mul_of_nonneg_left hsum hd2.le
  have hv2 : d ^ 2 * v ≤ d ^ 2 * (1 / 10 ^ 6 + 1 / 1000 + (15 / 10 ^ 6 + 4 / 1000) + 16 / 1000) := by
    nlinarith
  have hv3 := le_of_mul_le_mul_left hv2 hd2
  linarith

end arith

/-- The finite-dimensional core: near `(A0, C0)` at scale `d`, no commuting (or nearly
commuting) pair has `Re E₀₇ = 1/2`. -/
theorem core (m L d ε : ℝ) (hm : 1 ≤ m) (hL : 1000 * m ^ 2 ≤ L) (hd : 0 < d)
    (hdL : d * L ^ 7 ≤ 1) (hε : ε * L ^ 2 ≤ d ^ 2)
    (E F : Matrix (Fin 8) (Fin 8) ℂ) (hE : ∀ i j, ‖E i j‖ ≤ m) (hF : ∀ i j, ‖F i j‖ ≤ m)
    (hΔ : ∀ i j, ‖Dl L d E F i j‖ ≤ ε) (hτ : (E 0 7).re = 1 / 2) : False := by
  obtain ⟨hL1, hmL, -, -, -, -, hLd, -⟩ := small_facts hm hL hd hdL hε
  have hL0 : 0 < L := by linarith
  -- norms of the scalars
  have nd1 : ‖(d : ℂ)‖ ≤ d := by simp [abs_of_pos hd]
  have nd2 : ‖(d : ℂ) ^ 2‖ ≤ d ^ 2 := by simp [abs_of_pos hd]
  have nd3 : ‖(d : ℂ) ^ 3‖ ≤ d ^ 3 := by simp [abs_of_pos hd]
  have nL1 : ‖(L : ℂ)‖ ≤ L := by simp [abs_of_pos hL0]
  have nL2 : ‖(L : ℂ) ^ 2‖ ≤ L ^ 2 := by simp [abs_of_pos hL0]
  have n1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  have hEF := norm_comm_entry_le hE hF
  have hER := norm_comm_entry_le hE (Rm_le (by linarith : (1:ℝ) ≤ L))
  have hBF := norm_comm_entry_le (Bt_le (by linarith : (1:ℝ) ≤ L)) hF
  have hEC := norm_comm_entry_le hE (C0_le (by linarith : (1:ℝ) ≤ L) hd.le hLd)
  -- the entries of [J8, F] are tiny
  have hJF : ∀ i j, ‖(J8 * F - F * J8) i j‖ ≤ 1 / L ^ 2 := by
    intro i j
    have h := JF_id (L : ℂ) (d : ℂ) E F i j
    apply ar_JF hm hL hd hdL hε
    have h2 : ‖(d : ℂ) * (J8 * F - F * J8) i j‖ = d * ‖(J8 * F - F * J8) i j‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]
    rw [← h2, h]
    repeat' (first
      | with_reducible exact hΔ _ _
      | with_reducible exact hBF _ _
      | with_reducible exact hEC _ _
      | with_reducible exact hEF _ _
      | with_reducible exact nd1
      | with_reducible exact nd2
      | with_reducible apply norm_add_le_of_le
      | with_reducible apply norm_sub_le_of_le
      | with_reducible apply norm_mul_le_of_le)
  -- E₁₆ is small (from the first identity)
  have hE16 : ‖E 1 6‖ ≤ 4 * m / L := by
    have h := s0_id (L : ℂ) (d : ℂ) E F
    apply ar_E16 hm hL hd hdL hε
    have h2 : ‖(d : ℂ) ^ 2 * (L : ℂ) ^ 3 * E 1 6‖ = d ^ 2 * L ^ 3 * ‖E 1 6‖ := by
      simp [abs_of_pos hd, abs_of_pos hL0]
    rw [← h2, h]
    repeat' (first
      | with_reducible exact hΔ _ _
      | with_reducible exact hE _ _
      | with_reducible exact hF _ _
      | with_reducible exact hEF _ _
      | with_reducible exact hER _ _
      | with_reducible exact nd2
      | with_reducible exact nd3
      | with_reducible exact nL1
      | with_reducible exact nL2
      | with_reducible apply norm_add_le_of_le
      | with_reducible apply norm_sub_le_of_le
      | with_reducible apply norm_mul_le_of_le)
  -- F₇₆ is close to E₀₇ (from the second identity)
  have hu : ‖E 0 7 - F 7 6‖ ≤ 4 * m / L := by
    have h := s2_id (L : ℂ) (d : ℂ) E F
    apply ar_s2 hm hL hd hdL hε
    have h2 : ‖(d : ℂ) ^ 2 * (L : ℂ) ^ 2 * (F 7 6 - E 0 7)‖ = d ^ 2 * L ^ 2 * ‖E 0 7 - F 7 6‖ := by
      rw [norm_sub_rev]; simp [abs_of_pos hd, abs_of_pos hL0]
    rw [← h2, h]
    repeat' (first
      | with_reducible exact hΔ _ _
      | with_reducible exact hE _ _
      | with_reducible exact hF _ _
      | with_reducible exact hEF _ _
      | with_reducible exact hER _ _
      | with_reducible exact nd2
      | with_reducible exact nd3
      | with_reducible exact nL1
      | with_reducible exact nL2
      | with_reducible apply norm_add_le_of_le
      | with_reducible apply norm_sub_le_of_le
      | with_reducible apply norm_mul_le_of_le)
  -- F₇₆ (E₀₇ - 1) is small (from the third identity)
  have hv : d ^ 2 * ‖F 7 6 * (E 0 7 - 1)‖ ≤ ε + d ^ 2 * L * (1 / L ^ 2) +
      d ^ 2 * (m * (1 / L ^ 2) + m * (1 / L ^ 2) + m * (1 / L ^ 2) + m * (1 / L ^ 2) +
        m * (1 / L ^ 2) + m * (1 / L ^ 2) + m * (1 / L ^ 2 + 1 / L ^ 2 + 1 / L ^ 2) +
        4 * m / L * m +
        m * (1 / L ^ 2) + m * (1 / L ^ 2) + m * (1 / L ^ 2) + m * (1 / L ^ 2) + m * (1 / L ^ 2) +
        m * (1 / L ^ 2)) +
      d ^ 3 * (16 * (m * L ^ 4)) := by
    have h := s3_id (L : ℂ) (d : ℂ) E F
    have h2 : ‖(d : ℂ) ^ 2 * (F 7 6 * (E 0 7 - 1))‖ = d ^ 2 * ‖F 7 6 * (E 0 7 - 1)‖ := by
      simp [abs_of_pos hd]
    rw [← h2, h]
    repeat' (first
      | with_reducible exact hΔ _ _
      | with_reducible exact hE _ _
      | with_reducible exact hF _ _
      | with_reducible exact hJF _ _
      | with_reducible exact hE16
      | with_reducible exact hER _ _
      | with_reducible exact nd2
      | with_reducible exact nd3
      | with_reducible exact nL1
      | with_reducible exact nL2
      | with_reducible apply norm_add_le_of_le
      | with_reducible apply norm_sub_le_of_le
      | with_reducible apply norm_mul_le_of_le)
  -- E₀₇ (E₀₇ - 1) has real part -1/4 - (Im E₀₇)², so norm at least 1/4
  have h14 : 1 / 4 ≤ ‖E 0 7 - F 7 6‖ * (m + 1) + ‖F 7 6 * (E 0 7 - 1)‖ := by
    have hre : (E 0 7 * (E 0 7 - 1)).re = -1 / 4 - (E 0 7).im ^ 2 := by
      simp [Complex.mul_re, hτ]; ring
    have hn : 1 / 4 ≤ ‖E 0 7 * (E 0 7 - 1)‖ := by
      have := Complex.abs_re_le_norm (E 0 7 * (E 0 7 - 1))
      rw [hre] at this
      have : 0 ≤ (E 0 7).im ^ 2 := sq_nonneg _
      rw [abs_of_neg (by linarith)] at *
      linarith
    have hsplit : E 0 7 * (E 0 7 - 1) = (E 0 7 - F 7 6) * (E 0 7 - 1) + F 7 6 * (E 0 7 - 1) := by
      ring
    have hx1 : ‖E 0 7 - 1‖ ≤ m + 1 := by
      calc ‖E 0 7 - 1‖ ≤ ‖E 0 7‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ m + 1 := by simp only [norm_one]; linarith [hE 0 7]
    calc 1 / 4 ≤ ‖E 0 7 * (E 0 7 - 1)‖ := hn
      _ ≤ ‖(E 0 7 - F 7 6) * (E 0 7 - 1)‖ + ‖F 7 6 * (E 0 7 - 1)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖E 0 7 - F 7 6‖ * (m + 1) + ‖F 7 6 * (E 0 7 - 1)‖ := by
          gcongr
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)
  exact ar_final hm hL hd hdL hε hu hv h14

open InnerProductSpace

section ops
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator `∑ X_ij |u_i⟩⟨u_j|` of an `8 × 8` matrix `X`. -/
noncomputable def emb (u : Fin 8 → H) (X : Matrix (Fin 8) (Fin 8) ℂ) : H →L[ℂ] H :=
  ∑ i, ∑ j, X i j • rankOne ℂ (u i) (u j)

variable (u : Fin 8 → H)

theorem emb_apply (X : Matrix (Fin 8) (Fin 8) ℂ) (z : H) :
    emb u X z = ∑ i, ∑ j, (X i j * inner ℂ (u j) z) • u i := by
  simp [emb, rankOne_apply, smul_smul]

variable {u}

theorem inner_u_u (hu : Orthonormal ℂ u) (k i : Fin 8) :
    inner ℂ (u k) (u i) = if k = i then 1 else 0 := (orthonormal_iff_ite.mp hu) k i

theorem inner_emb (hu : Orthonormal ℂ u) (X : Matrix (Fin 8) (Fin 8) ℂ) (k : Fin 8) (z : H) :
    inner ℂ (u k) (emb u X z) = ∑ j, X k j * inner ℂ (u j) z := by
  rw [emb_apply, inner_sum]
  simp_rw [inner_sum, inner_smul_right, inner_u_u hu]
  simp

theorem inner_emb_u (hu : Orthonormal ℂ u) (X : Matrix (Fin 8) (Fin 8) ℂ) (k l : Fin 8) :
    inner ℂ (u k) (emb u X (u l)) = X k l := by
  rw [inner_emb hu]
  simp [inner_u_u hu]

theorem emb_mul (hu : Orthonormal ℂ u) (X Y : Matrix (Fin 8) (Fin 8) ℂ) :
    emb u (X * Y) = emb u X * emb u Y := by
  ext z
  rw [show (emb u X * emb u Y) z = emb u X (emb u Y z) from rfl, emb_apply, emb_apply u X]
  simp_rw [inner_emb hu, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  congr 1
  ext i
  simp_rw [← Finset.sum_smul]
  congr 1
  exact Finset.sum_comm

theorem emb_sub (X Y : Matrix (Fin 8) (Fin 8) ℂ) : emb u (X - Y) = emb u X - emb u Y := by
  simp [emb, sub_smul, Finset.sum_sub_distrib]

theorem norm_emb_le (hu : Orthonormal ℂ u) (X : Matrix (Fin 8) (Fin 8) ℂ) :
    ‖emb u X‖ ≤ ∑ i, ∑ j, ‖X i j‖ := by
  unfold emb
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, norm_rankOne, hu.1 i, hu.1 j]
  simp

/-- The projection onto the orthogonal complement of the `u i`. -/
noncomputable def Qp (u : Fin 8 → H) : H →L[ℂ] H := 1 - emb u 1

theorem Qp_apply (z : H) : Qp u z = z - ∑ i, inner ℂ (u i) z • u i := by
  simp [Qp, emb_apply, Matrix.one_apply]

theorem inner_u_Qp (hu : Orthonormal ℂ u) (k : Fin 8) (z : H) : inner ℂ (u k) (Qp u z) = 0 := by
  simp [Qp, inner_emb hu, Matrix.one_apply]

theorem emb_Qp (hu : Orthonormal ℂ u) (X : Matrix (Fin 8) (Fin 8) ℂ) (z : H) :
    emb u X (Qp u z) = 0 := by
  rw [emb_apply]; simp [inner_u_Qp hu]

theorem Qp_emb (hu : Orthonormal ℂ u) (X : Matrix (Fin 8) (Fin 8) ℂ) (z : H) :
    Qp u (emb u X z) = 0 := by
  have : Qp u * emb u X = 0 := by
    rw [Qp, sub_mul, one_mul, ← emb_mul hu, one_mul, sub_self]
  simpa using congrArg (fun T : H →L[ℂ] H => T z) this

theorem Qp_u (hu : Orthonormal ℂ u) (l : Fin 8) : Qp u (u l) = 0 := by
  have : u l = emb u 1 (u l) := by
    rw [emb_apply]; simp [inner_u_u hu, Matrix.one_apply]
  rw [this, Qp_emb hu]

theorem Qp_Qp (hu : Orthonormal ℂ u) (z : H) : Qp u (Qp u z) = Qp u z := by
  show (1 - emb u 1) (Qp u z) = Qp u z
  simp only [FunLike.coe_sub, Pi.sub_apply, emb_Qp hu]
  simp

theorem decomp (z : H) : z = ∑ k, inner ℂ (u k) z • u k + Qp u z := by
  rw [Qp_apply]; abel

theorem norm_Qp_le (hu : Orthonormal ℂ u) : ‖Qp u‖ ≤ 9 := by
  have h1 : ‖emb u (1 : Matrix (Fin 8) (Fin 8) ℂ)‖ ≤ 8 := by
    refine (norm_emb_le hu 1).trans ?_
    simp [Matrix.one_apply, Fin.sum_univ_eight]
    norm_num
  calc ‖Qp u‖ ≤ ‖(1 : H →L[ℂ] H)‖ + ‖emb u 1‖ := norm_sub_le _ _
    _ ≤ 1 + 8 := add_le_add ContinuousLinearMap.norm_id_le h1
    _ = 9 := by norm_num

end ops

theorem sum_bound (x : Fin 8 → ℝ) (B : ℝ) (h : ∀ j, 41 * x j ≤ 2 * ∑ k, x k + B) :
    ∑ k, x k ≤ 8 * B / 25 := by
  have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h j)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h1
  linarith

section compress
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u : Fin 8 → H}

theorem norm_inner_u_le (hu : Orthonormal ℂ u) (k : Fin 8) (v : H) :
    ‖inner ℂ (u k) v‖ ≤ ‖v‖ := by
  calc ‖inner ℂ (u k) v‖ ≤ ‖u k‖ * ‖v‖ := norm_inner_le_norm _ _
    _ = ‖v‖ := by rw [hu.1 k, one_mul]

/-- The compression of a commuting pair near `(emb A0 + 50 Q, emb C0)` to the span of the
`u i` is nearly commuting. -/
theorem compress (hu : Orthonormal ℂ u) (A0 C0 : Matrix (Fin 8) (Fin 8) ℂ)
    (A' C' : H →L[ℂ] H) (hAC : A' * C' = C' * A') {μ γ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1)
    (hX : ‖A' - (emb u A0 + (50 : ℂ) • Qp u)‖ ≤ μ) (hY : ‖C' - emb u C0‖ ≤ μ)
    (ha : ∀ k l, ‖inner ℂ (u k) (A' (u l))‖ ≤ 2) (hc : ∀ k l, ‖inner ℂ (u k) (C' (u l))‖ ≤ γ)
    (i j : Fin 8) :
    ‖∑ k, (inner ℂ (u i) (A' (u k)) * inner ℂ (u k) (C' (u j)) -
        inner ℂ (u i) (C' (u k)) * inner ℂ (u k) (A' (u j)))‖ ≤
      μ * (2 * (8 * (81 * μ ^ 2 + 72 * γ * μ) / 25)) := by
  set T0 := emb u A0 + (50 : ℂ) • Qp u with hT0
  set X := A' - T0 with hXdef
  set Y := C' - emb u C0 with hYdef
  have hA' : A' = T0 + X := by rw [hXdef]; abel
  have hC' : C' = emb u C0 + Y := by rw [hYdef]; abel
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans (hc 0 0)
  have nQ := norm_Qp_le hu
  have nX : ∀ v, ‖X v‖ ≤ μ * ‖v‖ := fun v =>
    (X.le_opNorm v).trans (mul_le_mul_of_nonneg_right hX (norm_nonneg _))
  have nY : ∀ v, ‖Y v‖ ≤ μ * ‖v‖ := fun v =>
    (Y.le_opNorm v).trans (mul_le_mul_of_nonneg_right hY (norm_nonneg _))
  have nQv : ∀ v, ‖Qp u v‖ ≤ 9 * ‖v‖ := fun v =>
    ((Qp u).le_opNorm v).trans (mul_le_mul_of_nonneg_right nQ (norm_nonneg _))
  have nu : ∀ k, ‖u k‖ = 1 := hu.1
  -- basic facts
  have fT0Q : ∀ w, T0 (Qp u w) = (50 : ℂ) • Qp u w := by
    intro w; simp [hT0, emb_Qp hu, Qp_Qp hu]
  have fQT0 : ∀ v, Qp u (T0 v) = (50 : ℂ) • Qp u v := by
    intro v; simp [hT0, Qp_emb hu, Qp_Qp hu]
  have fiQ : ∀ k w, inner ℂ (u k) (Qp u w) = 0 := inner_u_Qp hu
  have kA : ∀ k v, inner ℂ (u k) (A' (Qp u v)) = inner ℂ (u k) (X (Qp u v)) := by
    intro k v
    rw [hA', _root_.add_apply, fT0Q, inner_add_right, inner_smul_right, fiQ]
    simp
  have kQA : ∀ l, Qp u (A' (u l)) = Qp u (X (u l)) := by
    intro l
    rw [hA', _root_.add_apply, map_add, fQT0, Qp_u hu]
    simp
  have kQAQ : ∀ v, Qp u (A' (Qp u v)) = (50 : ℂ) • Qp u v + Qp u (X (Qp u v)) := by
    intro v
    rw [hA', _root_.add_apply, map_add, fQT0, Qp_Qp hu]
  have kQCQ : ∀ v, Qp u (C' (Qp u v)) = Qp u (Y (Qp u v)) := by
    intro v
    rw [hC', _root_.add_apply, map_add, emb_Qp hu, map_zero, zero_add]
  have hACv : ∀ v, A' (C' v) = C' (A' v) := fun v => by
    have := congrArg (fun T : H →L[ℂ] H => T v) hAC
    simpa using this
  have hB0 : 0 ≤ 81 * μ ^ 2 + 72 * γ * μ := by positivity
  -- the commutator of the compressions
  have e1 : inner ℂ (u i) (A' (C' (u j))) = ∑ k, inner ℂ (u i) (A' (u k)) *
      inner ℂ (u k) (C' (u j)) + inner ℂ (u i) (X (Qp u (C' (u j)))) := by
    conv_lhs => rw [decomp (u := u) (C' (u j))]
    rw [map_add, map_sum, inner_add_right, inner_sum, kA]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, inner_smul_right, mul_comm]
  have e2 : inner ℂ (u i) (C' (A' (u j))) = ∑ k, inner ℂ (u i) (C' (u k)) *
      inner ℂ (u k) (A' (u j)) + inner ℂ (u i) (C' (Qp u (X (u j)))) := by
    conv_lhs => rw [decomp (u := u) (A' (u j)), kQA]
    rw [map_add, map_sum, inner_add_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, inner_smul_right, mul_comm]
  have e3 := congrArg (inner ℂ (u i)) (hACv (u j))
  have hΔ : ∑ k, (inner ℂ (u i) (A' (u k)) * inner ℂ (u k) (C' (u j)) -
        inner ℂ (u i) (C' (u k)) * inner ℂ (u k) (A' (u j))) =
      inner ℂ (u i) (C' (Qp u (X (u j)))) - inner ℂ (u i) (X (Qp u (C' (u j)))) := by
    rw [Finset.sum_sub_distrib]
    linear_combination e2 - e1 + e3
  -- the vectors z_j = Q C' u_j are small
  have zb : ∀ j, 41 * ‖Qp u (C' (u j))‖ ≤ 2 * ∑ k, ‖Qp u (C' (u k))‖ +
      (81 * μ ^ 2 + 72 * γ * μ) := by
    intro j
    have h := congrArg (Qp u) (hACv (u j))
    conv_lhs at h => rw [decomp (u := u) (C' (u j))]
    conv_rhs at h => rw [decomp (u := u) (A' (u j)), kQA]
    rw [map_add, map_add, map_sum, map_sum, kQAQ] at h
    rw [map_add, map_add, map_sum, map_sum, kQCQ] at h
    simp only [map_smul, kQA] at h
    have hz : (50 : ℂ) • Qp u (C' (u j)) = (∑ k, inner ℂ (u k) (A' (u j)) • Qp u (C' (u k)) +
        Qp u (Y (Qp u (X (u j))))) - Qp u (X (Qp u (C' (u j)))) -
        ∑ k, inner ℂ (u k) (C' (u j)) • Qp u (X (u k)) := by
      rw [← h]; abel
    have n1 : ‖∑ k, inner ℂ (u k) (A' (u j)) • Qp u (C' (u k))‖ ≤
        2 * ∑ k, ‖Qp u (C' (u k))‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (ha k j) (norm_nonneg _)
    have n2 : ‖Qp u (Y (Qp u (X (u j))))‖ ≤ 81 * μ ^ 2 := by
      calc _ ≤ 9 * ‖Y (Qp u (X (u j)))‖ := nQv _
        _ ≤ 9 * (μ * ‖Qp u (X (u j))‖) := by gcongr; exact nY _
        _ ≤ 9 * (μ * (9 * ‖X (u j)‖)) := by gcongr; exact nQv _
        _ ≤ 9 * (μ * (9 * (μ * ‖u j‖))) := by gcongr; exact nX _
        _ = 81 * μ ^ 2 := by rw [nu]; ring
    have n3 : ‖Qp u (X (Qp u (C' (u j))))‖ ≤ 9 * ‖Qp u (C' (u j))‖ := by
      calc _ ≤ 9 * ‖X (Qp u (C' (u j)))‖ := nQv _
        _ ≤ 9 * (μ * ‖Qp u (C' (u j))‖) := by gcongr; exact nX _
        _ ≤ 9 * (1 * ‖Qp u (C' (u j))‖) := by gcongr
        _ = 9 * ‖Qp u (C' (u j))‖ := by ring
    have n4 : ‖∑ k, inner ℂ (u k) (C' (u j)) • Qp u (X (u k))‖ ≤ 72 * γ * μ := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ k, ‖inner ℂ (u k) (C' (u j)) • Qp u (X (u k))‖ ≤ 9 * γ * μ := by
        intro k
        rw [norm_smul]
        have h1 : ‖Qp u (X (u k))‖ ≤ 9 * μ := by
          calc _ ≤ 9 * ‖X (u k)‖ := nQv _
            _ ≤ 9 * (μ * ‖u k‖) := by gcongr; exact nX _
            _ = 9 * μ := by rw [nu]; ring
        calc _ ≤ γ * (9 * μ) := mul_le_mul (hc k j) h1 (norm_nonneg _) hγ0
          _ = 9 * γ * μ := by ring
      calc _ ≤ ∑ _k : Fin 8, 9 * γ * μ := Finset.sum_le_sum fun k _ => this k
        _ = 72 * γ * μ := by simp; ring
    have n0 : ‖(50 : ℂ) • Qp u (C' (u j))‖ = 50 * ‖Qp u (C' (u j))‖ := by
      rw [norm_smul]; norm_num
    have := congrArg norm hz
    rw [n0] at this
    have t := norm_sub_le (∑ k, inner ℂ (u k) (A' (u j)) • Qp u (C' (u k)) +
        Qp u (Y (Qp u (X (u j)))) - Qp u (X (Qp u (C' (u j)))))
        (∑ k, inner ℂ (u k) (C' (u j)) • Qp u (X (u k)))
    have t2 := norm_sub_le (∑ k, inner ℂ (u k) (A' (u j)) • Qp u (C' (u k)) +
        Qp u (Y (Qp u (X (u j))))) (Qp u (X (Qp u (C' (u j)))))
    have t3 := norm_add_le (∑ k, inner ℂ (u k) (A' (u j)) • Qp u (C' (u k)))
        (Qp u (Y (Qp u (X (u j)))))
    linarith
  have Sz := sum_bound (fun k => ‖Qp u (C' (u k))‖) _ zb
  -- the functionals ψ_k = ⟪u_k, C' Q ·⟫ are small
  let ψ : Fin 8 → (H →L[ℂ] ℂ) := fun k => (innerSL ℂ (u k)).comp (C'.comp (Qp u))
  have hψ : ∀ k w, ψ k w = inner ℂ (u k) (C' (Qp u w)) := fun k w => rfl
  have ψb : ∀ i', 41 * ‖ψ i'‖ ≤ 2 * ∑ k, ‖ψ k‖ + (81 * μ ^ 2 + 72 * γ * μ) := by
    intro i'
    have hS0 : 0 ≤ ∑ k, ‖ψ k‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
    have key : ∀ w, ‖ψ i' w‖ ≤
        ((2 * ∑ k, ‖ψ k‖ + (81 * μ ^ 2 + 72 * γ * μ) + 9 * ‖ψ i'‖) / 50) * ‖w‖ := by
      intro w
      have h := congrArg (inner ℂ (u i')) (hACv (Qp u w))
      conv_lhs at h => rw [decomp (u := u) (C' (Qp u w)), kQCQ]
      rw [map_add, map_sum, inner_add_right, inner_sum, kA] at h
      have hAQ : A' (Qp u w) = (50 : ℂ) • Qp u w + X (Qp u w) := by
        rw [hA', _root_.add_apply, fT0Q]
      rw [hAQ, map_add, map_smul, inner_add_right, inner_smul_right] at h
      conv_rhs at h => rw [decomp (u := u) (X (Qp u w))]
      rw [map_add, map_sum, inner_add_right, inner_sum] at h
      simp only [map_smul, inner_smul_right] at h
      have hw : (50 : ℂ) * ψ i' w = ∑ k, ψ k w * inner ℂ (u i') (A' (u k)) +
          inner ℂ (u i') (X (Qp u (Y (Qp u w)))) -
          ∑ k, inner ℂ (u k) (X (Qp u w)) * inner ℂ (u i') (C' (u k)) -
          ψ i' (X (Qp u w)) := by
        simp only [hψ]
        linear_combination -h
      have n1 : ‖∑ k, ψ k w * inner ℂ (u i') (A' (u k))‖ ≤ 2 * ((∑ k, ‖ψ k‖) * ‖w‖) := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul]
        calc ‖ψ k w‖ * ‖inner ℂ (u i') (A' (u k))‖ ≤ (‖ψ k‖ * ‖w‖) * 2 :=
              mul_le_mul ((ψ k).le_opNorm w) (ha i' k) (norm_nonneg _) (by positivity)
          _ = 2 * (‖ψ k‖ * ‖w‖) := by ring
      have n2 : ‖inner ℂ (u i') (X (Qp u (Y (Qp u w))))‖ ≤ 81 * μ ^ 2 * ‖w‖ := by
        calc _ ≤ ‖X (Qp u (Y (Qp u w)))‖ := norm_inner_u_le hu _ _
          _ ≤ μ * ‖Qp u (Y (Qp u w))‖ := nX _
          _ ≤ μ * (9 * ‖Y (Qp u w)‖) := by gcongr; exact nQv _
          _ ≤ μ * (9 * (μ * ‖Qp u w‖)) := by gcongr; exact nY _
          _ ≤ μ * (9 * (μ * (9 * ‖w‖))) := by gcongr; exact nQv _
          _ = 81 * μ ^ 2 * ‖w‖ := by ring
      have nXQ : ‖X (Qp u w)‖ ≤ 9 * μ * ‖w‖ := by
        calc _ ≤ μ * ‖Qp u w‖ := nX _
          _ ≤ μ * (9 * ‖w‖) := by gcongr; exact nQv _
          _ = 9 * μ * ‖w‖ := by ring
      have n3 : ‖∑ k, inner ℂ (u k) (X (Qp u w)) * inner ℂ (u i') (C' (u k))‖ ≤
          72 * γ * μ * ‖w‖ := by
        refine (norm_sum_le _ _).trans ?_
        have : ∀ k, ‖inner ℂ (u k) (X (Qp u w)) * inner ℂ (u i') (C' (u k))‖ ≤
            9 * γ * μ * ‖w‖ := by
          intro k
          rw [norm_mul]
          calc _ ≤ (9 * μ * ‖w‖) * γ :=
                mul_le_mul ((norm_inner_u_le hu _ _).trans nXQ) (hc i' k) (norm_nonneg _)
                  (by positivity)
            _ = 9 * γ * μ * ‖w‖ := by ring
        calc _ ≤ ∑ _k : Fin 8, 9 * γ * μ * ‖w‖ := Finset.sum_le_sum fun k _ => this k
          _ = 72 * γ * μ * ‖w‖ := by simp; ring
      have n4 : ‖ψ i' (X (Qp u w))‖ ≤ 9 * ‖ψ i'‖ * ‖w‖ := by
        calc _ ≤ ‖ψ i'‖ * ‖X (Qp u w)‖ := (ψ i').le_opNorm _
          _ ≤ ‖ψ i'‖ * (9 * μ * ‖w‖) := by gcongr
          _ ≤ ‖ψ i'‖ * (9 * 1 * ‖w‖) := by gcongr
          _ = 9 * ‖ψ i'‖ * ‖w‖ := by ring
      have n0 : ‖(50 : ℂ) * ψ i' w‖ = 50 * ‖ψ i' w‖ := by
        rw [norm_mul]; norm_num
      have := congrArg norm hw
      rw [n0] at this
      have t := norm_sub_le (∑ k, ψ k w * inner ℂ (u i') (A' (u k)) +
          inner ℂ (u i') (X (Qp u (Y (Qp u w)))) -
          ∑ k, inner ℂ (u k) (X (Qp u w)) * inner ℂ (u i') (C' (u k))) (ψ i' (X (Qp u w)))
      have t2 := norm_sub_le (∑ k, ψ k w * inner ℂ (u i') (A' (u k)) +
          inner ℂ (u i') (X (Qp u (Y (Qp u w)))))
          (∑ k, inner ℂ (u k) (X (Qp u w)) * inner ℂ (u i') (C' (u k)))
      have t3 := norm_add_le (∑ k, ψ k w * inner ℂ (u i') (A' (u k)))
          (inner ℂ (u i') (X (Qp u (Y (Qp u w)))))
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0:ℝ) < 50)]
      nlinarith
    have hop := (ψ i').opNorm_le_bound (by positivity) key
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 50)] at hop
    linarith
  have Sψ := sum_bound (fun k => ‖ψ k‖) _ ψb
  -- conclusion
  rw [hΔ]
  have hz1 : ‖Qp u (C' (u j))‖ ≤ ∑ k, ‖Qp u (C' (u k))‖ :=
    Finset.single_le_sum (f := fun k => ‖Qp u (C' (u k))‖) (fun k _ => norm_nonneg _)
      (Finset.mem_univ j)
  have hψ1 : ‖ψ i‖ ≤ ∑ k, ‖ψ k‖ :=
    Finset.single_le_sum (f := fun k => ‖ψ k‖) (fun k _ => norm_nonneg _) (Finset.mem_univ i)
  have a1 : ‖inner ℂ (u i) (C' (Qp u (X (u j))))‖ ≤ ‖ψ i‖ * μ := by
    rw [← hψ]
    calc _ ≤ ‖ψ i‖ * ‖X (u j)‖ := (ψ i).le_opNorm _
      _ ≤ ‖ψ i‖ * (μ * ‖u j‖) := by gcongr; exact nX _
      _ = ‖ψ i‖ * μ := by rw [nu]; ring
  have a2 : ‖inner ℂ (u i) (X (Qp u (C' (u j))))‖ ≤ μ * ‖Qp u (C' (u j))‖ :=
    (norm_inner_u_le hu _ _).trans (nX _)
  calc _ ≤ ‖inner ℂ (u i) (C' (Qp u (X (u j))))‖ + ‖inner ℂ (u i) (X (Qp u (C' (u j))))‖ :=
        norm_sub_le _ _
    _ ≤ ‖ψ i‖ * μ + μ * ‖Qp u (C' (u j))‖ := add_le_add a1 a2
    _ ≤ (8 * (81 * μ ^ 2 + 72 * γ * μ) / 25) * μ + μ * (8 * (81 * μ ^ 2 + 72 * γ * μ) / 25) := by
        gcongr
        · exact hψ1.trans Sψ
        · exact hz1.trans Sz
    _ = μ * (2 * (8 * (81 * μ ^ 2 + 72 * γ * μ) / 25)) := by ring


end compress


section assembly
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u : Fin 8 → H}

theorem Qp_mul_emb (hu : Orthonormal ℂ u) (X : Matrix (Fin 8) (Fin 8) ℂ) : Qp u * emb u X = 0 := by
  ext z; exact Qp_emb hu X z

theorem emb_mul_Qp (hu : Orthonormal ℂ u) (X : Matrix (Fin 8) (Fin 8) ℂ) : emb u X * Qp u = 0 := by
  ext z; exact emb_Qp hu X z

theorem pair_comm (hu : Orthonormal ℂ u) (A C : Matrix (Fin 8) (Fin 8) ℂ) (h : A * C = C * A) :
    (emb u A + (50 : ℂ) • Qp u) * emb u C = emb u C * (emb u A + (50 : ℂ) • Qp u) := by
  rw [add_mul, mul_add, ← emb_mul hu, ← emb_mul hu, h, smul_mul_assoc, mul_smul_comm,
    Qp_mul_emb hu, emb_mul_Qp hu]

/-- The pair `(emb A + 50 Q, emb C)`. -/
noncomputable def pairOp (u : Fin 8 → H) (A C : Matrix (Fin 8) (Fin 8) ℂ) :
    Fin 2 → (H →L[ℂ] H) :=
  ![emb u A + (50 : ℂ) • Qp u, emb u C]

theorem pairOp_comm (hu : Orthonormal ℂ u) (A C : Matrix (Fin 8) (Fin 8) ℂ) (h : A * C = C * A) :
    OMA.S_mo_234749_c2.IsCommutingTuple (pairOp u A C) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pairOp, pair_comm hu A C h]

theorem sum_abs_A0_sub_A1 (L d : ℝ) (hd : 0 ≤ d) :
    ∑ i, ∑ j, ‖(A0 (L : ℂ) (d : ℂ) - A1 (L : ℂ) (d : ℂ)) i j‖ = d := by
  simp [A0, A1, Fin.sum_univ_eight, abs_of_nonneg hd]

theorem sum_abs_C0_sub_C1 (L d : ℝ) (hL : 0 ≤ L) (hd : 0 ≤ d) :
    ∑ i, ∑ j, ‖(C0 (L : ℂ) (d : ℂ) - C1 (L : ℂ) (d : ℂ)) i j‖ = 4 * d + 2 * (L ^ 2 * d ^ 2) := by
  simp [C0, C1, Fin.sum_univ_eight, abs_of_nonneg hd, abs_of_nonneg hL]
  ring

end assembly

theorem eps_bound {m L d : ℝ} (hm : 1 ≤ m) (hLdef : L = 1000 * m ^ 2) (hd : 0 < d)
    (hdL10 : d * L ^ 10 = 1) :
    m * d * (2 * (8 * (81 * (m * d) ^ 2 + 72 * (L ^ 3 * d + m * d) * (m * d)) / 25)) * L ^ 2 ≤
      d ^ 2 := by
  have hL1' : (1 : ℝ) ≤ L := by nlinarith
  have hL1 : (1000 : ℝ) ≤ L := by nlinarith
  have hm2 : m ^ 2 ≤ L := by nlinarith
  have hmL : m ≤ L := by nlinarith
  have hm3 : m ^ 3 ≤ L ^ 2 := by
    have : m ^ 3 = m * m ^ 2 := by ring
    rw [this, sq L]
    exact mul_le_mul hmL hm2 (by positivity) (by linarith)
  have hdL3 : 1000 * (d * L ^ 7) ≤ 1 := by
    have e : d * L ^ 10 = (d * L ^ 7) * L ^ 3 := by ring
    have h3 : 1000 ≤ L ^ 3 := by nlinarith
    have h7 : 0 ≤ d * L ^ 7 := by positivity
    nlinarith
  have e : m * d * (2 * (8 * (81 * (m * d) ^ 2 + 72 * (L ^ 3 * d + m * d) * (m * d)) / 25)) *
      L ^ 2 = d ^ 2 * (16 / 25 * d * (153 * m ^ 3 * L ^ 2 + 72 * m ^ 2 * L ^ 5)) := by ring
  rw [e]
  apply mul_le_of_le_one_right (by positivity)
  have k1 : m ^ 3 * L ^ 2 ≤ L ^ 7 := by
    have : m ^ 3 * L ^ 2 ≤ L ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right hm3 (by positivity)
    have : L ^ 4 ≤ L ^ 7 := pow_le_pow_right₀ hL1' (by norm_num)
    nlinarith
  have k2 : m ^ 2 * L ^ 5 ≤ L ^ 7 := by
    have : m ^ 2 * L ^ 5 ≤ L * L ^ 5 := mul_le_mul_of_nonneg_right hm2 (by positivity)
    have : L ^ 6 ≤ L ^ 7 := pow_le_pow_right₀ hL1' (by norm_num)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left k1 hd.le, mul_le_mul_of_nonneg_left k2 hd.le]

section final
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Set OMA.S_mo_234749_c2 in
/-- For any complex Hilbert space containing 8 orthonormal vectors and any constant `M`, there
are commuting pairs of operators that cannot be joined by a path of commuting pairs of length
at most `M` times their distance. -/
theorem no_chord_arc {u : Fin 8 → H} (hu : Orthonormal ℂ u) (M : ℝ) :
    ¬ ∀ S₀ S₁ : Fin 2 → (H →L[ℂ] H), IsCommutingTuple S₀ → IsCommutingTuple S₁ →
      ∃ γ : ℝ → (Fin 2 → (H →L[ℂ] H)),
        IsPiecewiseSmoothOn01 γ ∧ γ 0 = S₀ ∧ γ 1 = S₁ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, IsCommutingTuple (γ t)) ∧
        eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (M * ‖S₀ - S₁‖) := by
  intro hM
  -- parameters
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = max M 0 := ⟨_, rfl⟩
  have hM'0 : 0 ≤ M' := hM' ▸ le_max_right _ _
  have hMM' : M ≤ M' := hM' ▸ le_max_left _ _
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = 6 * M' + 1 := ⟨_, rfl⟩
  have hm : 1 ≤ m := by rw [hmdef]; linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 1000 * m ^ 2 := ⟨_, rfl⟩
  have hL : 1000 * m ^ 2 ≤ L := hLdef.ge
  have hL0 : 0 < L := by rw [hLdef]; positivity
  obtain ⟨d, hddef⟩ : ∃ d : ℝ, d = 1 / L ^ 10 := ⟨_, rfl⟩
  have hd : 0 < d := by rw [hddef]; positivity
  have hdL10 : d * L ^ 10 = 1 := by rw [hddef]; field_simp
  have hL1 : 1000 ≤ L := by nlinarith
  have hdL : d * L ^ 7 ≤ 1 := by
    have e : d * L ^ 10 = (d * L ^ 7) * L ^ 3 := by ring
    have h3 : 1 ≤ L ^ 3 := one_le_pow₀ (by linarith)
    have h7 : 0 ≤ d * L ^ 7 := by positivity
    nlinarith
  obtain ⟨-, hmL, -, -, -, -, hLd, hL2d⟩ :=
    small_facts (ε := 0) hm hL hd hdL (by simp; positivity)
  have hmd : m * d ≤ 1 := by
    have : m * d ≤ L * d := mul_le_mul_of_nonneg_right hmL hd.le
    linarith
  have hmd0 : 0 ≤ m * d := by positivity
  -- the two commuting pairs
  set S0 := pairOp u (A0 (L : ℂ) (d : ℂ)) (C0 (L : ℂ) (d : ℂ)) with hS0
  set S1 := pairOp u (A1 (L : ℂ) (d : ℂ)) (C1 (L : ℂ) (d : ℂ)) with hS1
  have hS0c : IsCommutingTuple S0 := pairOp_comm hu _ _ (A0_comm (L : ℂ) (d : ℂ))
  have hS1c : IsCommutingTuple S1 := pairOp_comm hu _ _ (A1_comm (L : ℂ) (d : ℂ))
  have hdist : ‖S0 - S1‖ ≤ 6 * d := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    fin_cases i
    · have e : (S0 - S1) 0 = emb u (A0 (L : ℂ) (d : ℂ) - A1 (L : ℂ) (d : ℂ)) := by
        simp [hS0, hS1, pairOp, emb_sub]
      simp only [Fin.zero_eta, e]
      refine (norm_emb_le hu _).trans ?_
      rw [sum_abs_A0_sub_A1 L d hd.le]; linarith
    · have e : (S0 - S1) 1 = emb u (C0 (L : ℂ) (d : ℂ) - C1 (L : ℂ) (d : ℂ)) := by
        simp [hS0, hS1, pairOp, emb_sub]
      simp only [Fin.mk_one, e]
      refine (norm_emb_le hu _).trans ?_
      rw [sum_abs_C0_sub_C1 L d hL0.le hd.le]
      have : L ^ 2 * d ^ 2 ≤ d := by
        have : L ^ 2 * d ^ 2 = (L ^ 2 * d) * d := by ring
        rw [this]; exact mul_le_of_le_one_left hd.le hL2d
      linarith
  obtain ⟨γ, hps, hγ0, hγ1, hγc, hvar⟩ := hM S0 S1 hS0c hS1c
  have hcont : ContinuousOn γ (Icc 0 1) := hps.1
  have hclose : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - S0‖ ≤ m * d := by
    intro t ht
    have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
    have e1 := eVariationOn.edist_le γ ht h0mem
    rw [hγ0] at e1
    have e2 : M * ‖S0 - S1‖ ≤ m * d := by
      calc M * ‖S0 - S1‖ ≤ M' * ‖S0 - S1‖ :=
            mul_le_mul_of_nonneg_right hMM' (norm_nonneg _)
        _ ≤ M' * (6 * d) := mul_le_mul_of_nonneg_left hdist hM'0
        _ ≤ m * d := by rw [hmdef]; nlinarith
    have e3 : edist (γ t) S0 ≤ ENNReal.ofReal (m * d) :=
      e1.trans (hvar.trans (ENNReal.ofReal_le_ofReal e2))
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hmd0, dist_eq_norm] at e3
    exact e3
  -- the intermediate value theorem for Re ⟪u 0, γ(t)₀ u 7⟫
  have hT : ∀ (A : Matrix (Fin 8) (Fin 8) ℂ) k l,
      inner ℂ (u k) ((emb u A + (50 : ℂ) • Qp u) (u l)) = A k l := by
    intro A k l
    rw [_root_.add_apply, inner_add_right, inner_emb_u hu]
    simp [Qp_u hu]
  let f : ℝ → ℝ := fun t => (inner ℂ (u 0) ((γ t) 0 (u 7))).re
  have hf : ContinuousOn f (Icc 0 1) := by
    have h1 : ContinuousOn (fun t => (γ t) 0) (Icc 0 1) :=
      (continuous_apply 0).comp_continuousOn hcont
    have h2 : ContinuousOn (fun t => (γ t) 0 (u 7)) (Icc 0 1) :=
      (ContinuousLinearMap.apply ℂ H (u 7)).continuous.comp_continuousOn h1
    exact Complex.continuous_re.comp_continuousOn (continuousOn_const.inner h2)
  have hf0 : f 0 = -d := by
    simp only [f, hγ0, hS0, pairOp, Matrix.cons_val_zero, hT]
    simp [A0]
  have hf1 : f 1 = 0 := by
    simp only [f, hγ1, hS1, pairOp, Matrix.cons_val_zero, hT]
    simp [A1]
  obtain ⟨t, ht, hft⟩ : -d / 2 ∈ f '' Icc 0 1 := by
    apply intermediate_value_Icc zero_le_one hf
    rw [hf0, hf1]; constructor <;> linarith
  -- the point γ t, near S0, where Re E₀₇ = 1/2
  set A' := γ t 0 with hA'
  set C' := γ t 1 with hC'
  have hAC : A' * C' = C' * A' := hγc t ht 0 1
  set T0 := emb u (A0 (L : ℂ) (d : ℂ)) + (50 : ℂ) • Qp u with hT0
  set V0 := emb u (C0 (L : ℂ) (d : ℂ)) with hV0
  have hX : ‖A' - T0‖ ≤ m * d := by
    have h1 := norm_le_pi_norm (γ t - S0) 0
    have h2 : (γ t - S0) 0 = A' - T0 := by simp [hA', hT0, hS0, pairOp]
    rw [h2] at h1
    exact h1.trans (hclose t ht)
  have hY : ‖C' - V0‖ ≤ m * d := by
    have h1 := norm_le_pi_norm (γ t - S0) 1
    have h2 : (γ t - S0) 1 = C' - V0 := by simp [hC', hV0, hS0, pairOp]
    rw [h2] at h1
    exact h1.trans (hclose t ht)
  have hXv : ∀ k l, ‖inner ℂ (u k) ((A' - T0) (u l))‖ ≤ m * d := by
    intro k l
    calc _ ≤ ‖(A' - T0) (u l)‖ := norm_inner_u_le hu _ _
      _ ≤ ‖A' - T0‖ * ‖u l‖ := (A' - T0).le_opNorm _
      _ ≤ m * d := by rw [hu.1 l, mul_one]; exact hX
  have hYv : ∀ k l, ‖inner ℂ (u k) ((C' - V0) (u l))‖ ≤ m * d := by
    intro k l
    calc _ ≤ ‖(C' - V0) (u l)‖ := norm_inner_u_le hu _ _
      _ ≤ ‖C' - V0‖ * ‖u l‖ := (C' - V0).le_opNorm _
      _ ≤ m * d := by rw [hu.1 l, mul_one]; exact hY
  have hAsplit : ∀ k l, inner ℂ (u k) (A' (u l)) =
      A0 (L : ℂ) (d : ℂ) k l + inner ℂ (u k) ((A' - T0) (u l)) := by
    intro k l
    rw [← hT (A0 (L : ℂ) (d : ℂ)) k l, ← inner_add_right, ← hT0]
    congr 1
    have e : (A' - T0) (u l) = A' (u l) - T0 (u l) := rfl
    rw [e]; abel
  have hCsplit : ∀ k l, inner ℂ (u k) (C' (u l)) =
      C0 (L : ℂ) (d : ℂ) k l + inner ℂ (u k) ((C' - V0) (u l)) := by
    intro k l
    rw [← inner_emb_u hu (C0 (L : ℂ) (d : ℂ)) k l, ← inner_add_right]
    congr 1
    simp [hV0]
  have hL1' : (1 : ℝ) ≤ L := by linarith
  have ha : ∀ k l, ‖inner ℂ (u k) (A' (u l))‖ ≤ 2 := by
    intro k l
    rw [hAsplit]
    calc _ ≤ ‖A0 (L : ℂ) (d : ℂ) k l‖ + ‖inner ℂ (u k) ((A' - T0) (u l))‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (A0_le hL1' hd.le hL2d k l) ((hXv k l).trans hmd)
      _ = 2 := by norm_num
  have hc : ∀ k l, ‖inner ℂ (u k) (C' (u l))‖ ≤ L ^ 3 * d + m * d := by
    intro k l
    rw [hCsplit]
    exact (norm_add_le _ _).trans (add_le_add (C0_le hL1' hd.le hLd k l) (hYv k l))
  have hcomp := compress hu (A0 (L : ℂ) (d : ℂ)) (C0 (L : ℂ) (d : ℂ)) A' C' hAC hmd0 hmd hX hY
    ha hc
  -- the rescaled perturbations E, F
  obtain ⟨E, hEdef⟩ : ∃ E : Matrix (Fin 8) (Fin 8) ℂ,
      E = Matrix.of fun k l => inner ℂ (u k) ((A' - T0) (u l)) / (d : ℂ) := ⟨_, rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F : Matrix (Fin 8) (Fin 8) ℂ,
      F = Matrix.of fun k l => inner ℂ (u k) ((C' - V0) (u l)) / (d : ℂ) := ⟨_, rfl⟩
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hAE : A0 (L : ℂ) (d : ℂ) + (d : ℂ) • E = Matrix.of fun k l => inner ℂ (u k) (A' (u l)) := by
    ext k l
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hEdef, hAsplit]
    field_simp
  have hCF : C0 (L : ℂ) (d : ℂ) + (d : ℂ) • F = Matrix.of fun k l => inner ℂ (u k) (C' (u l)) := by
    ext k l
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hFdef, hCsplit]
    field_simp
  have hE : ∀ k l, ‖E k l‖ ≤ m := by
    intro k l
    simp only [hEdef, Matrix.of_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le]
    rw [div_le_iff₀ hd]; exact hXv k l
  have hF : ∀ k l, ‖F k l‖ ≤ m := by
    intro k l
    simp only [hFdef, Matrix.of_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le]
    rw [div_le_iff₀ hd]; exact hYv k l
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ,
      ε = m * d * (2 * (8 * (81 * (m * d) ^ 2 + 72 * (L ^ 3 * d + m * d) * (m * d)) / 25)) :=
    ⟨_, rfl⟩
  have hΔ : ∀ i j, ‖Dl L d E F i j‖ ≤ ε := by
    intro i j
    have e1 : Dl L d E F = (Matrix.of fun k l => inner ℂ (u k) (A' (u l))) *
        (Matrix.of fun k l => inner ℂ (u k) (C' (u l))) -
        (Matrix.of fun k l => inner ℂ (u k) (C' (u l))) *
        (Matrix.of fun k l => inner ℂ (u k) (A' (u l))) := by
      unfold Dl; rw [hAE, hCF]
    rw [e1, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    simp only [Matrix.of_apply]
    rw [hεdef]
    exact hcomp i j
  have hτ : (E 0 7).re = 1 / 2 := by
    have h1 : E 0 7 * (d : ℂ) = inner ℂ (u 0) (A' (u 7)) + d := by
      simp only [hEdef, Matrix.of_apply]
      rw [div_mul_cancel₀ _ hdC, hAsplit]
      simp [A0]
    have h2 := congrArg Complex.re h1
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.add_re] at h2
    have h3 : (inner ℂ (u 0) (A' (u 7))).re = -d / 2 := hft
    rw [h3] at h2
    field_simp at h2 ⊢
    linarith
  have hε : ε * L ^ 2 ≤ d ^ 2 := by
    rw [hεdef]; exact eps_bound hm hLdef hd hdL10
  exact core m L d ε hm hL hd hdL hε E F hE hF hΔ hτ

end final

end OMA_mo_234749_c2_aux

/-- The answer to the question is no: already for pairs of operators (n = 2) on the separable
Hilbert space ℓ²(ℕ, ℂ) there is no such constant `M`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234749_c2.main) := by
  intro hmain
  obtain ⟨M, hM⟩ := hmain 2 (lp (fun _ : ℕ => ℂ) 2)
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2) := default
  have hu : Orthonormal ℂ (fun i : Fin 8 => b (i : ℕ)) :=
    b.orthonormal.comp _ Fin.val_injective
  exact OMA_mo_234749_c2_aux.no_chord_arc hu M hM
