import OMAStatements.S_oeis_a190166_c2
import Mathlib

/-!
Suffix counting. For a weight `φ` on lists, `W φ n` is the sum of `φ` over the lists of length `n`;
it splits by the first step. The weights are indexed by the current height (and by whether the
previous step was U). With `M` the series of peakless Motzkin paths (defined as `2 / (P + S)`,
`P = 1 - X + X^2`, so that `X^2 M^2 - P M + 1 = 0`), the count from height `h` is the coefficient
of `M (X M)^h`, and the sum of the statistic from height `h` is the coefficient of
`(X M)^h (A + B + A + ...)` (`h + 1` terms), `A = G`, `B = (X M)^2 G`. All of this is proved by
induction on the length, each step being a polynomial identity. The recurrence for the
coefficients of `G` comes from the first-order differential equation of `G`.
-/

open OMA.S_oeis_a190166_c2 PowerSeries in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a190166_c2.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  have d (n : ℕ) [n.AtLeastTwo] : d⁄dX ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
    rw [← map_ofNat C n, derivative_C]
  have o (s v t : ℚ⟦X⟧) (q : t = v * s) :
      2 * s ^ 2 * v * d⁄dX ℚ t = (2 * s ^ 2 * d⁄dX ℚ v + v * d⁄dX ℚ (s ^ 2)) * t := by
    rw [q]; simp; ring
  have hrec : ∀ n : ℕ, 6 ≤ n →
      (-(n : ℚ) + 1) * coeff n G + (3 * (n : ℚ) - 4) * coeff (n - 1) G
        + (-2 * (n : ℚ) + 2) * coeff (n - 2) G + (3 * (n : ℚ) - 6) * coeff (n - 3) G
        + (-2 * (n : ℚ) + 6) * coeff (n - 4) G + (3 * (n : ℚ) - 8) * coeff (n - 5) G
        + (-(n : ℚ) + 3) * coeff (n - 6) G = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
    unfold G
    set A := ((X) * S) * (1 - 3 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - 3 * X ^ 5 + X ^ 6)⁻¹ with e
    have q : C 2 * d⁄dX ℚ A * X - C 6 * d⁄dX ℚ A * X ^ 2 + C 4 * d⁄dX ℚ A * X ^ 3 - C 6 * d⁄dX ℚ A * X ^ 4 + C 4 * d⁄dX ℚ A * X ^ 5 - C 6 * d⁄dX ℚ A * X ^ 6 + C 2 * d⁄dX ℚ A * X ^ 7 - C 2 * A + C 2 * A * X + C 4 * A * X ^ 2 - C 6 * A * X ^ 3 + C 4 * A * X ^ 4 - C 14 * A * X ^ 5 + C 6 * A * X ^ 6 =
        0 := mul_left_cancel₀ (a := (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 : ℚ⟦X⟧)) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
      have h := o S (X) (A * (1 - 3 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - 3 * X ^ 5 + X ^ 6)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
      simp [s, R, d] at h
      simp only [map_ofNat]
      linear_combination h)
    have c := congrArg (coeff (k + 6)) q
    rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination -1 / 2 * c
  classical
  have hS0 : constantCoeff S = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, S, coeff_subst' u, finsum_eq_single _ 0]
    · simp
    · intro k hk
      simp [R, hk]
  have hS2 : S ^ 2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 := s
  have h4 : (4 : ℚ⟦X⟧) ≠ 0 := fun z => by
    have hz4 := congrArg constantCoeff z
    rw [map_ofNat (constantCoeff : ℚ⟦X⟧ →+* ℚ) 4, map_zero] at hz4
    exact absurd hz4 (by norm_num)
  have hPS : constantCoeff (1 - X + X ^ 2 + S : ℚ⟦X⟧) ≠ 0 := by
    rw [map_add, hS0]
    norm_num
  obtain ⟨M, hMS⟩ : ∃ M : ℚ⟦X⟧, M * (1 - X + X ^ 2 + S) = 2 :=
    ⟨2 * (1 - X + X ^ 2 + S)⁻¹, by rw [mul_assoc, PowerSeries.inv_mul_cancel _ hPS, mul_one]⟩
  have Meq : X ^ 2 * M ^ 2 - (1 - X + X ^ 2) * M + 1 = 0 :=
    mul_left_cancel₀ h4 (by
      linear_combination (M * (1 - X + X ^ 2) - 2 - M * S) * hMS + M ^ 2 * hS2)
  have hK : M * (1 - X - X ^ 2 * (M - 1)) = 1 := by linear_combination (-1 : ℚ⟦X⟧) * Meq
  obtain ⟨Di, hDi, hGD⟩ : ∃ Di : ℚ⟦X⟧,
      (1 - 3 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - 3 * X ^ 5 + X ^ 6) * Di = 1 ∧
        G = X * S * Di :=
    ⟨_, PowerSeries.mul_inv_cancel _ (by simp [map_ofNat]), rfl⟩
  have hA : G = X * M * M + (X * M) ^ 2 * ((X * M) ^ 2 * G) := by
    rw [hGD]
    linear_combination Di * (X * (1 - X + X ^ 2) * M * ((-S) * hMS + M * hS2)
      - X * S * ((X * M) ^ 2 + ((1 - X + X ^ 2) * M - 1)) * Meq) + (X * M * M) * hDi
  -- sums over the lists of a given length
  have hft : Fintype Step := ⟨{Step.U, Step.H, Step.D}, fun x => by cases x <;> simp⟩
  have hfin : ∀ n : ℕ, {p : List Step | p.length = n}.Finite :=
    fun n => List.finite_length_eq Step n
  obtain ⟨W, hW⟩ : ∃ W : (List Step → ℕ) → ℕ → ℕ,
      ∀ φ n, W φ n = ∑ᶠ p ∈ {p : List Step | p.length = n}, φ p := ⟨_, fun _ _ => rfl⟩
  have hW0 : ∀ φ : List Step → ℕ, W φ 0 = φ [] := by
    intro φ
    rw [hW φ 0, show {p : List Step | p.length = 0} = {[]} from (by ext p; simp),
      finsum_mem_singleton]
  have hWz : ∀ n : ℕ, W (fun _ => 0) n = 0 := by
    intro n
    rw [hW]
    exact finsum_mem_zero _
  have hWadd : ∀ (φ ψ : List Step → ℕ) (n : ℕ), W (fun p => φ p + ψ p) n = W φ n + W ψ n := by
    intro φ ψ n
    rw [hW (fun p => φ p + ψ p) n, hW φ n, hW ψ n]
    exact finsum_mem_add_distrib (hfin n)
  have hWcongr : ∀ (φ ψ : List Step → ℕ) (n : ℕ), (∀ p, φ p = ψ p) → W φ n = W ψ n := by
    intro φ ψ n hφ
    rw [funext hφ]
  have hW1 : ∀ (φ : List Step → ℕ) (n : ℕ), W φ (n + 1) =
      W (fun p => φ (Step.U :: p)) n + W (fun p => φ (Step.H :: p)) n
        + W (fun p => φ (Step.D :: p)) n := by
    intro φ n
    have hset : {p : List Step | p.length = n + 1} =
        (List.cons Step.U '' {p : List Step | p.length = n} ∪
          List.cons Step.H '' {p : List Step | p.length = n}) ∪
          List.cons Step.D '' {p : List Step | p.length = n} := by
      ext p
      constructor
      · intro hp
        cases p with
        | nil => exact absurd hp (by simp)
        | cons x q =>
          have hq : q.length = n := by simpa using hp
          cases x
          · exact Or.inl (Or.inl ⟨q, hq, rfl⟩)
          · exact Or.inl (Or.inr ⟨q, hq, rfl⟩)
          · exact Or.inr ⟨q, hq, rfl⟩
      · rintro ((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
        · simpa using hq
        · simpa using hq
        · simpa using hq
    have hd1 : Disjoint (List.cons Step.U '' {p : List Step | p.length = n})
        (List.cons Step.H '' {p : List Step | p.length = n}) :=
      Set.disjoint_left.2 (by
        rintro _ ⟨q, _, rfl⟩ ⟨q', _, hqq⟩
        cases hqq)
    have hd2 : Disjoint (List.cons Step.U '' {p : List Step | p.length = n} ∪
        List.cons Step.H '' {p : List Step | p.length = n})
        (List.cons Step.D '' {p : List Step | p.length = n}) :=
      Set.disjoint_left.2 (by
        rintro _ (⟨q, _, rfl⟩ | ⟨q, _, rfl⟩) ⟨q', _, hqq⟩
        · cases hqq
        · cases hqq)
    rw [hW φ (n + 1), hset,
      finsum_mem_union hd2 (((hfin n).image _).union ((hfin n).image _)) ((hfin n).image _),
      finsum_mem_union hd1 ((hfin n).image _) ((hfin n).image _),
      finsum_mem_image List.cons_injective.injOn, finsum_mem_image List.cons_injective.injOn,
      finsum_mem_image List.cons_injective.injOn,
      hW (fun p => φ (Step.U :: p)) n, hW (fun p => φ (Step.H :: p)) n,
      hW (fun p => φ (Step.D :: p)) n]
  have hW1' : ∀ (φ φU φH φD : List Step → ℕ) (n : ℕ), (∀ p, φ (Step.U :: p) = φU p) →
      (∀ p, φ (Step.H :: p) = φH p) → (∀ p, φ (Step.D :: p) = φD p) →
      W φ (n + 1) = W φU n + W φH n + W φD n := by
    intro φ φU φH φD n hU hH hD
    rw [hW1 φ n, funext hU, funext hH, funext hD]
  -- the weights
  let fF : ℕ → List Step → ℕ := fun h p => if IsMotzkin h p ∧ NoPeak p then 1 else 0
  let fG : ℕ → List Step → ℕ := fun h p => if IsMotzkin h p ∧ NoPeak (Step.U :: p) then 1 else 0
  let fE : ℕ → List Step → ℕ := fun h p => if IsMotzkin h p ∧ NoPeak p then evenH h p else 0
  let fE' : ℕ → List Step → ℕ :=
    fun h p => if IsMotzkin h p ∧ NoPeak (Step.U :: p) then evenH h p else 0
  have ha : ∀ n : ℕ, a n = W (fE 0) n := by
    intro n
    have e1 : (∑ᶠ p ∈ {p : List Step | p.length = n ∧ IsMotzkin 0 p ∧ NoPeak p}, evenH 0 p) =
        ∑ᶠ p ∈ {p : List Step | p.length = n ∧ IsMotzkin 0 p ∧ NoPeak p}, fE 0 p :=
      finsum_mem_congr rfl (fun p hp => by
        show evenH 0 p = (if IsMotzkin 0 p ∧ NoPeak p then evenH 0 p else 0)
        rw [if_pos hp.2])
    have e2 : (∑ᶠ p ∈ {p : List Step | p.length = n ∧ IsMotzkin 0 p ∧ NoPeak p}, fE 0 p) =
        ∑ᶠ p ∈ {p : List Step | p.length = n}, fE 0 p :=
      finsum_mem_inter_support_eq (fE 0) _ _ (by
        ext p
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          refine ⟨⟨h1, ?_⟩, h3⟩
          by_contra hc
          exact h3 (show (if IsMotzkin 0 p ∧ NoPeak p then evenH 0 p else 0) = 0 from if_neg hc))
    exact e1.trans (e2.trans (hW (fE 0) n).symm)
  -- first-step recurrences
  have rF0 : ∀ n : ℕ, W (fF 0) (n + 1) = W (fG (0 + 1)) n + W (fF 0) n := by
    intro n
    rw [hW1' (fF 0) (fG (0 + 1)) (fF 0) (fun _ => 0) n (fun p => rfl) (fun p => rfl)
      (fun p => show (if IsMotzkin 0 (Step.D :: p) ∧ NoPeak (Step.D :: p) then 1 else 0) = 0
        from if_neg (fun hh => hh.1)), hWz, add_zero]
  have rF : ∀ h n : ℕ, W (fF (h + 1)) (n + 1) =
      W (fG (h + 1 + 1)) n + W (fF (h + 1)) n + W (fF h) n :=
    fun h n => hW1' (fF (h + 1)) (fG (h + 1 + 1)) (fF (h + 1)) (fF h) n
      (fun p => rfl) (fun p => rfl) (fun p => rfl)
  have rG : ∀ h n : ℕ, W (fG (h + 1)) (n + 1) = W (fG (h + 1 + 1)) n + W (fF (h + 1)) n := by
    intro h n
    rw [hW1' (fG (h + 1)) (fG (h + 1 + 1)) (fF (h + 1)) (fun _ => 0) n (fun p => rfl)
      (fun p => rfl)
      (fun p => show (if IsMotzkin (h + 1) (Step.D :: p) ∧ NoPeak (Step.U :: Step.D :: p)
        then 1 else 0) = 0 from if_neg (fun hh => hh.2)), hWz, add_zero]
  have hWH : ∀ h n : ℕ, W (fun p => fE h (Step.H :: p)) n =
      (if h % 2 = 0 then W (fF h) n else 0) + W (fE h) n := by
    intro h n
    by_cases hp : h % 2 = 0
    · rw [if_pos hp, ← hWadd]
      exact hWcongr _ _ n (fun p => by
        show (if IsMotzkin h p ∧ NoPeak p then (if h % 2 = 0 then 1 else 0) + evenH h p else 0)
          = (if IsMotzkin h p ∧ NoPeak p then 1 else 0)
            + (if IsMotzkin h p ∧ NoPeak p then evenH h p else 0)
        by_cases hc : IsMotzkin h p ∧ NoPeak p
        · simp only [if_pos hc, if_pos hp]
        · simp only [if_neg hc, add_zero])
    · rw [if_neg hp, zero_add]
      exact hWcongr _ _ n (fun p => by
        show (if IsMotzkin h p ∧ NoPeak p then (if h % 2 = 0 then 1 else 0) + evenH h p else 0)
          = (if IsMotzkin h p ∧ NoPeak p then evenH h p else 0)
        by_cases hc : IsMotzkin h p ∧ NoPeak p
        · simp only [if_pos hc, if_neg hp, zero_add]
        · simp only [if_neg hc])
  have rE0 : ∀ n : ℕ, W (fE 0) (n + 1) = W (fE' (0 + 1)) n + (W (fF 0) n + W (fE 0) n) := by
    intro n
    have e1 := hW1 (fE 0) n
    rw [hWH 0 n, if_pos (show 0 % 2 = 0 by decide),
      hWcongr (fun p => fE 0 (Step.D :: p)) (fun _ => 0) n
        (fun p => show (if IsMotzkin 0 (Step.D :: p) ∧ NoPeak (Step.D :: p)
          then evenH 0 (Step.D :: p) else 0) = 0 from if_neg (fun hh => hh.1)),
      hWz, add_zero] at e1
    exact e1
  have rE : ∀ h n : ℕ, W (fE (h + 1)) (n + 1) = W (fE' (h + 1 + 1)) n
      + ((if (h + 1) % 2 = 0 then W (fF (h + 1)) n else 0) + W (fE (h + 1)) n) + W (fE h) n := by
    intro h n
    have e1 := hW1 (fE (h + 1)) n
    rw [hWH (h + 1) n] at e1
    exact e1
  have rE' : ∀ h n : ℕ, W (fE' (h + 1)) (n + 1) = W (fE' (h + 1 + 1)) n
      + ((if (h + 1) % 2 = 0 then W (fF (h + 1)) n else 0) + W (fE (h + 1)) n) := by
    intro h n
    have e1 := hW1 (fE' (h + 1)) n
    rw [hWcongr (fun p => fE' (h + 1) (Step.D :: p)) (fun _ => 0) n
        (fun p => show (if IsMotzkin (h + 1) (Step.D :: p) ∧ NoPeak (Step.U :: Step.D :: p)
          then evenH (h + 1) (Step.D :: p) else 0) = 0 from if_neg (fun hh => hh.2)),
      hWz, add_zero,
      hWcongr (fun p => fE' (h + 1) (Step.H :: p)) (fun p => fE (h + 1) (Step.H :: p)) n
        (fun p => rfl),
      hWH (h + 1) n] at e1
    exact e1
  -- values at length 0
  have bF0 : W (fF 0) 0 = 1 := by
    rw [hW0]
    exact (show (if IsMotzkin 0 [] ∧ NoPeak [] then 1 else 0) = 1 from if_pos ⟨rfl, trivial⟩)
  have bF : ∀ h : ℕ, W (fF (h + 1)) 0 = 0 := by
    intro h
    rw [hW0]
    exact (show (if IsMotzkin (h + 1) [] ∧ NoPeak [] then 1 else 0) = 0
      from if_neg (fun hh => Nat.succ_ne_zero h hh.1))
  have bG : ∀ h : ℕ, W (fG (h + 1)) 0 = 0 := by
    intro h
    rw [hW0]
    exact (show (if IsMotzkin (h + 1) [] ∧ NoPeak [Step.U] then 1 else 0) = 0
      from if_neg (fun hh => Nat.succ_ne_zero h hh.1))
  have bE : ∀ h : ℕ, W (fE h) 0 = 0 := by
    intro h
    rw [hW0]
    by_cases hc : IsMotzkin h [] ∧ NoPeak []
    · exact (show fE h [] = evenH h [] from if_pos hc).trans rfl
    · exact (show (if IsMotzkin h [] ∧ NoPeak [] then evenH h [] else 0) = 0 from if_neg hc)
  have bE' : ∀ h : ℕ, W (fE' (h + 1)) 0 = 0 := by
    intro h
    rw [hW0]
    exact (show (if IsMotzkin (h + 1) [] ∧ NoPeak [Step.U] then evenH (h + 1) [] else 0) = 0
      from if_neg (fun hh => Nat.succ_ne_zero h hh.1))
  -- coefficient extraction
  have hz : ∀ (F Y : ℚ⟦X⟧), F = X * Y → coeff 0 F = 0 := by
    intro F Y hF
    rw [hF, coeff_zero_X_mul]
  have hz1 : ∀ (F Y : ℚ⟦X⟧), F = 1 + X * Y → coeff 0 F = 1 := by
    intro F Y hF
    rw [hF, map_add, coeff_zero_X_mul, coeff_zero_one, add_zero]
  have hstep : ∀ (F Y : ℚ⟦X⟧) (n : ℕ), F = X * Y → coeff (n + 1) F = coeff n Y := by
    intro F Y n hF
    rw [hF, coeff_succ_X_mul]
  have hstep1 : ∀ (F Y : ℚ⟦X⟧) (n : ℕ), F = 1 + X * Y → coeff (n + 1) F = coeff n Y := by
    intro F Y n hF
    rw [hF, map_add, coeff_succ_X_mul, coeff_one, if_neg (show ¬ n + 1 = 0 by omega), zero_add]
  -- the counts
  have idF0 : M * (X * M) ^ 0 = 1 + X * ((M - 1) * (X * M) ^ (0 + 1) + M * (X * M) ^ 0) := by
    linear_combination hK
  have idF : ∀ h : ℕ, M * (X * M) ^ (h + 1) =
      X * ((M - 1) * (X * M) ^ (h + 1 + 1) + M * (X * M) ^ (h + 1) + M * (X * M) ^ h) := by
    intro h
    linear_combination (M * X * (X * M) ^ h) * hK
  have idG : ∀ h : ℕ, (M - 1) * (X * M) ^ (h + 1) =
      X * ((M - 1) * (X * M) ^ (h + 1 + 1) + M * (X * M) ^ (h + 1)) := by
    intro h
    linear_combination ((X * M) ^ (h + 1)) * hK
  have hcnt : ∀ n h : ℕ, ((W (fF h) n : ℕ) : ℚ) = coeff n (M * (X * M) ^ h) ∧
      ((W (fG (h + 1)) n : ℕ) : ℚ) = coeff n ((M - 1) * (X * M) ^ (h + 1)) := by
    intro n
    induction n with
    | zero =>
      intro h
      constructor
      · cases h with
        | zero => rw [bF0, hz1 _ _ idF0, Nat.cast_one]
        | succ h => rw [bF h, hz _ _ (idF h), Nat.cast_zero]
      · rw [bG h, hz _ _ (idG h), Nat.cast_zero]
    | succ n ih =>
      intro h
      constructor
      · cases h with
        | zero =>
          rw [rF0 n, Nat.cast_add, (ih 0).2, (ih 0).1, hstep1 _ _ n idF0, map_add]
        | succ h =>
          rw [rF h n, Nat.cast_add, Nat.cast_add, (ih (h + 1)).2, (ih (h + 1)).1, (ih h).1,
            hstep _ _ n (idF h), map_add, map_add]
      · rw [rG h n, Nat.cast_add, (ih (h + 1)).2, (ih (h + 1)).1, hstep _ _ n (idG h), map_add]
  -- the statistic
  obtain ⟨Sg, hSg0, hSgs⟩ : ∃ Sg : ℕ → ℚ⟦X⟧, Sg 0 = G ∧
      ∀ h, Sg (h + 1) = Sg h + (if (h + 1) % 2 = 0 then G else (X * M) ^ 2 * G) :=
    ⟨fun h => ∑ j ∈ Finset.range (h + 1), (if j % 2 = 0 then G else (X * M) ^ 2 * G),
      by simp, fun h => Finset.sum_range_succ _ _⟩
  have idE0 : (X * M) ^ 0 * Sg 0 = X * ((X * M) ^ 0 * ((X * M)
      * (if (0 + 1) % 2 = 0 then G else (X * M) ^ 2 * G) + (M - 1) * X * Sg 0)
      + (M * (X * M) ^ 0 + (X * M) ^ 0 * Sg 0)) := by
    rw [hSg0, if_neg (show ¬ (0 + 1) % 2 = 0 by decide)]
    linear_combination (1 - X - X ^ 2 * (M - 1)) * hA + ((1 - X - X ^ 2 * (M - 1)) * G
      - (G - X * ((X * M) * ((X * M) ^ 2 * G) + (M - 1) * X * G + (M + G)))) * hK
  have idEe : ∀ h : ℕ, (h + 1) % 2 = 0 → (X * M) ^ (h + 1) * Sg (h + 1) =
      X * ((X * M) ^ (h + 1) * ((X * M) * (if (h + 1 + 1) % 2 = 0 then G else (X * M) ^ 2 * G)
        + (M - 1) * X * Sg (h + 1))
        + (M * (X * M) ^ (h + 1) + (X * M) ^ (h + 1) * Sg (h + 1)) + (X * M) ^ h * Sg h) := by
    intro h hp
    have e := hSgs h
    rw [if_pos hp] at e
    rw [if_neg (show ¬ (h + 1 + 1) % 2 = 0 by omega)]
    linear_combination ((X * M) ^ h * X) * hA + ((X * M) ^ h * X * Sg (h + 1)) * hK
      + ((X * M) ^ h * X) * e
  have idEo : ∀ h : ℕ, (h + 1) % 2 = 1 → (X * M) ^ (h + 1) * Sg (h + 1) =
      X * ((X * M) ^ (h + 1) * ((X * M) * (if (h + 1 + 1) % 2 = 0 then G else (X * M) ^ 2 * G)
        + (M - 1) * X * Sg (h + 1))
        + (X * M) ^ (h + 1) * Sg (h + 1) + (X * M) ^ h * Sg h) := by
    intro h hp
    have e := hSgs h
    rw [if_neg (show ¬ (h + 1) % 2 = 0 by omega)] at e
    rw [if_pos (show (h + 1 + 1) % 2 = 0 by omega)]
    linear_combination ((X * M) ^ h * X * Sg (h + 1)) * hK + ((X * M) ^ h * X) * e
  have idE'e : ∀ h : ℕ, (h + 1) % 2 = 0 →
      (X * M) ^ h * ((X * M) * (if (h + 1) % 2 = 0 then G else (X * M) ^ 2 * G)
        + (M - 1) * X * Sg h) =
      X * ((X * M) ^ (h + 1) * ((X * M) * (if (h + 1 + 1) % 2 = 0 then G else (X * M) ^ 2 * G)
        + (M - 1) * X * Sg (h + 1))
        + (M * (X * M) ^ (h + 1) + (X * M) ^ (h + 1) * Sg (h + 1))) := by
    intro h hp
    have e := hSgs h
    rw [if_pos hp] at e
    rw [if_pos hp, if_neg (show ¬ (h + 1 + 1) % 2 = 0 by omega)]
    linear_combination ((X * M) ^ h * X) * hA + ((X * M) ^ h * X * (Sg h + G)) * hK
      - ((X * M) ^ h * X * (X * M) * (X * (M - 1) + 1)) * e
  have idE'o : ∀ h : ℕ, (h + 1) % 2 = 1 →
      (X * M) ^ h * ((X * M) * (if (h + 1) % 2 = 0 then G else (X * M) ^ 2 * G)
        + (M - 1) * X * Sg h) =
      X * ((X * M) ^ (h + 1) * ((X * M) * (if (h + 1 + 1) % 2 = 0 then G else (X * M) ^ 2 * G)
        + (M - 1) * X * Sg (h + 1))
        + (X * M) ^ (h + 1) * Sg (h + 1)) := by
    intro h hp
    have hp' : ¬ (h + 1) % 2 = 0 := by omega
    have e := hSgs h
    rw [if_neg hp'] at e
    rw [if_neg hp', if_pos (show (h + 1 + 1) % 2 = 0 by omega)]
    linear_combination ((X * M) ^ h * X * (Sg h + (X * M) ^ 2 * G)) * hK
      - ((X * M) ^ h * X * (X * M) * (X * (M - 1) + 1)) * e
  have hst : ∀ n h : ℕ, ((W (fE h) n : ℕ) : ℚ) = coeff n ((X * M) ^ h * Sg h) ∧
      ((W (fE' (h + 1)) n : ℕ) : ℚ) = coeff n ((X * M) ^ h * ((X * M)
        * (if (h + 1) % 2 = 0 then G else (X * M) ^ 2 * G) + (M - 1) * X * Sg h)) := by
    intro n
    induction n with
    | zero =>
      intro h
      constructor
      · cases h with
        | zero => rw [bE 0, hz _ _ idE0, Nat.cast_zero]
        | succ h =>
          rcases Nat.mod_two_eq_zero_or_one (h + 1) with hp | hp
          · rw [bE (h + 1), hz _ _ (idEe h hp), Nat.cast_zero]
          · rw [bE (h + 1), hz _ _ (idEo h hp), Nat.cast_zero]
      · rcases Nat.mod_two_eq_zero_or_one (h + 1) with hp | hp
        · rw [bE' h, hz _ _ (idE'e h hp), Nat.cast_zero]
        · rw [bE' h, hz _ _ (idE'o h hp), Nat.cast_zero]
    | succ n ih =>
      intro h
      constructor
      · cases h with
        | zero =>
          rw [rE0 n, Nat.cast_add, Nat.cast_add, (ih 0).2, (hcnt n 0).1, (ih 0).1,
            hstep _ _ n idE0, map_add, map_add]
        | succ h =>
          rcases Nat.mod_two_eq_zero_or_one (h + 1) with hp | hp
          · rw [rE h n, if_pos hp, Nat.cast_add, Nat.cast_add, Nat.cast_add, (ih (h + 1)).2,
              (hcnt n (h + 1)).1, (ih (h + 1)).1, (ih h).1, hstep _ _ n (idEe h hp), map_add,
              map_add, map_add]
          · have hp' : ¬ (h + 1) % 2 = 0 := by omega
            rw [rE h n, if_neg hp', zero_add, Nat.cast_add, Nat.cast_add, (ih (h + 1)).2,
              (ih (h + 1)).1, (ih h).1, hstep _ _ n (idEo h hp), map_add, map_add]
      · rcases Nat.mod_two_eq_zero_or_one (h + 1) with hp | hp
        · rw [rE' h n, (if_pos hp : (if (h + 1) % 2 = 0 then W (fF (h + 1)) n else 0)
              = W (fF (h + 1)) n), Nat.cast_add, Nat.cast_add, (ih (h + 1)).2,
            (hcnt n (h + 1)).1, (ih (h + 1)).1, hstep _ _ n (idE'e h hp), map_add, map_add]
        · have hp' : ¬ (h + 1) % 2 = 0 := by omega
          rw [rE' h n, (if_neg hp' : (if (h + 1) % 2 = 0 then W (fF (h + 1)) n else 0) = 0),
            zero_add, Nat.cast_add, (ih (h + 1)).2, (ih (h + 1)).1,
            hstep _ _ n (idE'o h hp), map_add]
  have hi : ∀ n : ℕ, (a n : ℚ) = coeff n G := by
    intro n
    rw [ha n, (hst n 0).1, hSg0, pow_zero, one_mul]
  exact ⟨hi, fun n hn => by
    simp only [hi]
    exact hrec n hn⟩
