import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R5

/-
# Paley-Turyn Complex Quaternary Hadamard Matrices (`q ≡ 1 mod 4`)

Proves `H2`: for every odd `m ≥ 3` with `2 * m = p^k + 1` and `p^k ≡ 1 (mod 4)`, there exists a
`2m × 2m` Butson-type Hadamard matrix `H(4, 2m)` with entries in `{1, -1, i}`.

Proof: Over `F = GaloisField p k` (`#F = q = p^k ≡ 1 mod 4`), `quadraticChar F (-1) = 1`, so the
Paley conference matrix `S` on `Option F` (`S_{none, none} = 0`, `S_{none, y} = S_{x, none} = 1`,
`S_{x, y} = χ(x - y)`) is real symmetric with `S^2 = q I`. Adding `i • I` gives `A = S + i • I`
with entries in `{1, -1, i}` and `A A* = (S + i I)(S - i I) = (q + 1) I`, verified directly via
`paley_correlation_r5` and `quadraticChar_sum_zero`.
-/

open ButsonHadamardMatrix
open OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R5

theorem OMA.solution :
    OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R5.H2 := by
  intro m _ _ ⟨p, k, hp, hk, hmod1, h2m⟩
  classical
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let : Fintype F := Fintype.ofFinite F
  have hk_ne : k ≠ 0 := by omega
  have hcardF : Fintype.card F = p ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk_ne
  have hchar : ringChar F = p := ringChar.eq_iff.mpr (inferInstance : CharP F p)
  have hp_ne2 : p ≠ 2 := by
    intro h2
    subst h2
    have h4 : 2 ^ k % 4 = 0 ∨ 2 ^ k % 4 = 2 := by
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero => right; norm_num
        | succ k'' =>
          left
          have : 2 ^ (k'' + 2) = 4 * 2 ^ k'' := by ring
          rw [this, Nat.mul_mod_right]
    omega
  have hF_ne2 : ringChar F ≠ 2 := by rw [hchar]; exact hp_ne2
  have hchi_neg1 : quadraticChar F (-1) = 1 := by
    have hne : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hsq : IsSquare (-1 : F) := by
      rw [FiniteField.isSquare_neg_one_iff, hcardF]
      omega
    have hnot : quadraticChar F (-1) ≠ -1 := fun h =>
      (quadraticChar_neg_one_iff_not_isSquare.mp h) hsq
    have hval : quadraticChar F (-1) = 1 ∨ quadraticChar F (-1) = -1 :=
      sq_eq_one_iff.mp (quadraticChar_sq_one hne)
    rcases hval with h1 | h2
    · exact h1
    · exact absurd h2 hnot
  have hchi_symm : ∀ a : F, quadraticChar F (-a) = quadraticChar F a := by
    intro a
    rw [show -a = (-1) * a by ring, map_mul, hchi_neg1, one_mul]
  have hchi_sum : ∀ x : F, ∑ t : F, quadraticChar F (x - t) = 0 := by
    intro x
    have hbij : ∑ t : F, quadraticChar F (x - t) = ∑ u : F, quadraticChar F u := by
      refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun t => rfl
    rw [hbij, quadraticChar_sum_zero hF_ne2]
  -- Define Paley-Turyn matrix A = S + i • I on Option F
  let A : Matrix (Option F) (Option F) ℂ := fun a b =>
    match a, b with
    | none, none => Complex.I
    | none, some _ => 1
    | some _, none => 1
    | some x, some y => if x = y then Complex.I else (quadraticChar F (x - y) : ℂ)
  have hcardOpt : Fintype.card (Option F) = 2 * m := by
    rw [Fintype.card_option, hcardF]
    omega
  let e : Option F ≃ Fin (2 * m) := (Fintype.equivFin (Option F)).trans (finCongr hcardOpt)
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  have hI_star : Complex.I * star Complex.I = 1 := by
    rw [Complex.star_def, Complex.conj_I]
    simp
  refine isButsonHadamard_reindex_r5 e A ?_ ?_
  · intro a b
    cases a with
    | none =>
      cases b with
      | none => exact hI4
      | some _ => simp [A]
    | some x =>
      cases b with
      | none => simp [A]
      | some y =>
        dsimp only [A]
        split_ifs with hxy
        · exact hI4
        · have hsq : (quadraticChar F (x - y) : ℂ) ^ 2 = 1 := by
            exact_mod_cast quadraticChar_sq_one (sub_ne_zero.mpr hxy)
          calc (quadraticChar F (x - y) : ℂ) ^ 4
              = ((quadraticChar F (x - y) : ℂ) ^ 2) ^ 2 := by ring
            _ = 1 ^ 2 := by rw [hsq]
            _ = 1 := one_pow 2
  · intro a b
    rw [Fintype.sum_option]
    cases a with
    | none =>
      cases b with
      | none =>
        rw [if_pos rfl]
        simp only [A, hI_star, star_one, mul_one, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, hcardF]
        have hcast : ((2 * m : ℕ) : ℂ) = ((p ^ k : ℕ) : ℂ) + 1 := by exact_mod_cast h2m
        rw [hcast]
        ring
      | some y =>
        rw [if_neg (by simp)]
        have hsum : ∑ t : F, A none (some t) * star (A (some y) (some t)) =
            (-Complex.I) + ∑ t : F, (quadraticChar F (y - t) : ℂ) := by
          have hterm : ∀ t : F, A none (some t) * star (A (some y) (some t)) =
              (if y = t then (-Complex.I) else 0) + (quadraticChar F (y - t) : ℂ) := by
            intro t
            dsimp only [A]
            by_cases hyt : y = t
            · subst hyt
              simp [Complex.conj_I]
            · simp [hyt]
          simp_rw [hterm]
          rw [Finset.sum_add_distrib]
          simp
        rw [hsum]
        have h0 : ∑ t : F, (quadraticChar F (y - t) : ℂ) = 0 := by
          exact_mod_cast hchi_sum y
        rw [h0]
        simp [A]
    | some x =>
      cases b with
      | none =>
        rw [if_neg (by simp)]
        have hsum : ∑ t : F, A (some x) (some t) * star (A none (some t)) =
            Complex.I + ∑ t : F, (quadraticChar F (x - t) : ℂ) := by
          have hterm : ∀ t : F, A (some x) (some t) * star (A none (some t)) =
              (if x = t then Complex.I else 0) + (quadraticChar F (x - t) : ℂ) := by
            intro t
            dsimp only [A]
            by_cases hxt : x = t
            · subst hxt; simp
            · simp [hxt]
          simp_rw [hterm]
          rw [Finset.sum_add_distrib]
          simp
        rw [hsum]
        have h0 : ∑ t : F, (quadraticChar F (x - t) : ℂ) = 0 := by
          exact_mod_cast hchi_sum x
        rw [h0]
        simp [A, Complex.conj_I]
      | some y =>
        by_cases hxy : x = y
        · subst hxy
          rw [if_pos rfl]
          have hsum : ∑ t : F, A (some x) (some t) * star (A (some x) (some t)) =
              (Fintype.card F : ℂ) := by
            have hterm : ∀ t : F, A (some x) (some t) * star (A (some x) (some t)) = 1 := by
              intro t
              dsimp only [A]
              by_cases hxt : x = t
              · subst hxt; simp [hI_star]
              · simp only [hxt, ↓reduceIte, star_intCast]
                have hsq : (quadraticChar F (x - t) : ℂ) ^ 2 = 1 := by
                  exact_mod_cast quadraticChar_sq_one (sub_ne_zero.mpr hxt)
                simpa [pow_two] using hsq
            simp_rw [hterm]
            simp
          rw [hsum, hcardF]
          simp only [A, star_one, mul_one]
          have hcast : ((2 * m : ℕ) : ℂ) = ((p ^ k : ℕ) : ℂ) + 1 := by exact_mod_cast h2m
          rw [hcast]
          ring
        · rw [if_neg (by simp [hxy])]
          have hsum : ∑ t : F, A (some x) (some t) * star (A (some y) (some t)) =
              Complex.I * (quadraticChar F (y - x) : ℂ) +
              (quadraticChar F (x - y) : ℂ) * (-Complex.I) +
              ∑ t : F, (quadraticChar F (x - t) : ℂ) * (quadraticChar F (y - t) : ℂ) := by
            have hterm : ∀ t : F, A (some x) (some t) * star (A (some y) (some t)) =
                (if x = t then Complex.I * (quadraticChar F (y - x) : ℂ) else 0) +
                (if y = t then (quadraticChar F (x - y) : ℂ) * (-Complex.I) else 0) +
                (quadraticChar F (x - t) : ℂ) * (quadraticChar F (y - t) : ℂ) := by
              intro t
              dsimp only [A]
              by_cases hxt : x = t
              · subst hxt
                have hyx : y ≠ x := Ne.symm hxy
                simp [hyx]
              · by_cases hyt : y = t
                · subst hyt
                  simp [hxy, Complex.conj_I]
                · simp [hxt, hyt]
            simp_rw [hterm]
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            simp
          rw [hsum]
          have hcorr : ∑ t : F, (quadraticChar F (x - t) : ℂ) * (quadraticChar F (y - t) : ℂ) = -1 := by
            have hc := paley_correlation_r5 hF_ne2 x y
            rw [if_neg hxy] at hc
            exact_mod_cast hc
          have hsym : (quadraticChar F (y - x) : ℂ) = (quadraticChar F (x - y) : ℂ) := by
            have h1 : y - x = -(x - y) := by ring
            rw [h1]
            exact_mod_cast hchi_symm (x - y)
          rw [hcorr, hsym]
          simp only [A, star_one, mul_one]
          ring
