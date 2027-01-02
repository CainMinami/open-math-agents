import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R3

/-
# Littlewood Conjecture for Q-Linearly Dependent Pairs via Dirichlet's Approximation Theorem

Proves `H2`: if `α, β ∈ (0, 1)` are irrational and satisfy a nontrivial integer linear relation
`a * α + b * β = c` (`a ≠ 0 ∨ b ≠ 0`), then
`liminf n * distToNearestInt (n * α) * distToNearestInt (n * β) = 0`.

Proof:
1. Proves Dirichlet's Approximation Theorem (`dirichlet_approx_h2`) from scratch via pigeonhole on
   `Fin (Q + 1) → Fin Q` (`k ↦ ⌊Q * Int.fract (k * α)⌋`), giving for every `Q ≥ 1` an integer
   `1 ≤ n ≤ Q` with `distToNearestInt (n * α) ≤ 1 / Q ≤ 1 / n`.
2. Since `α` is irrational, `b ≠ 0`. Setting `m = |b| * n` gives
   `distToNearestInt (m * α) ≤ |b| * distToNearestInt (n * α)` and
   `distToNearestInt (m * β) = distToNearestInt (a * n * α) ≤ |a| * distToNearestInt (n * α)`,
   hence `m * distToNearestInt (m * α) * distToNearestInt (m * β) ≤ |a| * |b|^2 / n`.
3. Choosing `Q` large forces `n` arbitrarily large, making `|a| * |b|^2 / n ≤ ε`.
-/

open Filter LittlewoodConjecture
open OMA.R_LittlewoodConjecture_littlewood_conjecture_R3

private lemma dirichlet_approx_h2 (α : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ Q ∧ distToNearestInt ((n : ℝ) * α) ≤ 1 / (Q : ℝ) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  -- Map k ∈ Fin (Q + 1) to bucket ⌊Q * fract (k * α)⌋ ∈ Fin Q
  let f : Fin (Q + 1) → Fin Q := fun k =>
    ⟨Nat.floor ((Q : ℝ) * Int.fract ((k.1 : ℝ) * α)), by
      have h1 : (Q : ℝ) * Int.fract ((k.1 : ℝ) * α) < (Q : ℝ) := by
        have hlt := Int.fract_lt_one ((k.1 : ℝ) * α)
        nlinarith
      exact (Nat.floor_lt (mul_nonneg hQ_pos.le (Int.fract_nonneg _))).mpr h1⟩
  have hcard : (Finset.univ : Finset (Fin Q)).card < (Finset.univ : Finset (Fin (Q + 1))).card := by
    simp
  obtain ⟨k₁, _, k₂, _, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun k _ => Finset.mem_univ (f k))
  -- Ensure k₁.1 < k₂.1 by symmetry
  have hex_pair : ∃ i j : ℕ, i < j ∧ j ≤ Q ∧
      Nat.floor ((Q : ℝ) * Int.fract ((i : ℝ) * α)) =
      Nat.floor ((Q : ℝ) * Int.fract ((j : ℝ) * α)) := by
    have hval := congrArg Fin.val hfeq
    dsimp only [f] at hval
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact ⟨k₁.1, k₂.1, hlt, by omega, hval⟩
    · exact ⟨k₂.1, k₁.1, hgt, by omega, hval.symm⟩
  obtain ⟨i, j, hij, hjQ, hfloor_eq⟩ := hex_pair
  let n : ℕ := j - i
  have hn1 : 1 ≤ n := by omega
  have hnQ : n ≤ Q := by omega
  refine ⟨n, hn1, hnQ, ?_⟩
  let b : ℕ := Nat.floor ((Q : ℝ) * Int.fract ((i : ℝ) * α))
  have hb_i_lo : (b : ℝ) ≤ (Q : ℝ) * Int.fract ((i : ℝ) * α) :=
    Nat.floor_le (mul_nonneg hQ_pos.le (Int.fract_nonneg _))
  have hb_i_hi : (Q : ℝ) * Int.fract ((i : ℝ) * α) < (b : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hb_j_lo : (b : ℝ) ≤ (Q : ℝ) * Int.fract ((j : ℝ) * α) := by
    dsimp only [b]; rw [hfloor_eq]
    exact Nat.floor_le (mul_nonneg hQ_pos.le (Int.fract_nonneg _))
  have hb_j_hi : (Q : ℝ) * Int.fract ((j : ℝ) * α) < (b : ℝ) + 1 := by
    dsimp only [b]; rw [hfloor_eq]
    exact Nat.lt_floor_add_one _
  have hdiff_abs : |Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α)| ≤ 1 / (Q : ℝ) := by
    rw [abs_le]
    constructor
    · have h1 : (Q : ℝ) * (1 / (Q : ℝ)) = 1 := by field_simp [hQ_pos.ne']
      nlinarith
    · have h1 : (Q : ℝ) * (1 / (Q : ℝ)) = 1 := by field_simp [hQ_pos.ne']
      nlinarith
  let z : ℤ := ⌊(j : ℝ) * α⌋ - ⌊(i : ℝ) * α⌋
  have hsub_eq : (n : ℝ) * α - (z : ℝ) = Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α) := by
    have hnj : (n : ℝ) = (j : ℝ) - (i : ℝ) := by
      dsimp only [n]
      rw [Nat.cast_sub (by omega)]
    dsimp only [z]
    rw [hnj, Int.fract, Int.fract]
    push_cast
    ring
  calc distToNearestInt ((n : ℝ) * α)
      ≤ |(n : ℝ) * α - (z : ℝ)| := distToNearestInt_le_abs_sub_r3 _ z
    _ = |Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α)| := by rw [hsub_eq]
    _ ≤ 1 / (Q : ℝ) := hdiff_abs

theorem OMA.solution : OMA.R_LittlewoodConjecture_littlewood_conjecture_R3.H2 := by
  intro α β hα _ _ _ ⟨a, b, c, hab, hrel⟩
  -- Since α is irrational, b ≠ 0
  have hb_ne : b ≠ 0 := by
    intro hb0
    subst hb0
    have ha_ne : a ≠ 0 := by rcases hab with ha | hb; exact ha; exact absurd rfl hb
    have ha_r : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha_ne
    apply hα
    refine ⟨(c : ℚ) / (a : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff ha_r]
    simp at hrel
    linarith
  let B : ℕ := b.natAbs
  have hB_pos : 1 ≤ B := Int.natAbs_pos.mpr hb_ne
  have hB_cast : (B : ℝ) = |(b : ℝ)| := by
    rcases le_or_gt 0 b with hb | hb
    · rw [abs_of_nonneg (by exact_mod_cast hb : (0 : ℝ) ≤ (b : ℝ))]
      have h : (B : ℤ) = b := by dsimp only [B]; omega
      exact_mod_cast h
    · rw [abs_of_neg (by exact_mod_cast hb : (b : ℝ) < (0 : ℝ))]
      have h : (B : ℤ) = -b := by dsimp only [B]; omega
      exact_mod_cast h
  let A : ℕ := a.natAbs
  have hA_cast : (A : ℝ) = |(a : ℝ)| := by
    rcases le_or_gt 0 a with ha | ha
    · rw [abs_of_nonneg (by exact_mod_cast ha : (0 : ℝ) ≤ (a : ℝ))]
      have h : (A : ℤ) = a := by dsimp only [A]; omega
      exact_mod_cast h
    · rw [abs_of_neg (by exact_mod_cast ha : (a : ℝ) < (0 : ℝ))]
      have h : (A : ℤ) = -a := by dsimp only [A]; omega
      exact_mod_cast h
  apply liminf_eq_zero_of_frequently_le_r3
  · intro n
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (distToNearestInt_nonneg _))
      (distToNearestInt_nonneg _)
  · intro ε hε N₀
    -- Choose N₁ large enough so that N₀ ≤ B * N₁ and A * B^2 / N₁ ≤ ε
    let N₁ : ℕ := max (max N₀ 1) (Nat.ceil (((A : ℝ) * (B : ℝ) ^ 2 + 1) / ε))
    have hN₁_ge1 : 1 ≤ N₁ := le_trans (le_max_right N₀ 1) (le_max_left _ _)
    have hN₁_geN₀ : N₀ ≤ N₁ := le_trans (le_max_left N₀ 1) (le_max_left _ _)
    -- Find positive lower bound δ on distToNearestInt (k * α) for 1 ≤ k < N₁
    have hex_Q : ∃ Q : ℕ, 1 ≤ Q ∧
        ∀ k : ℕ, 1 ≤ k → k < N₁ → 1 / (Q : ℝ) < distToNearestInt ((k : ℝ) * α) := by
      let S : Finset ℕ := (Finset.range N₁).filter (fun k => 1 ≤ k)
      by_cases hS : S.Nonempty
      · obtain ⟨k₀, hk₀_mem, hk₀_min⟩ :=
          Finset.exists_min_image S (fun k => distToNearestInt ((k : ℝ) * α)) hS
        have hk₀_ge : 1 ≤ k₀ := (Finset.mem_filter.mp hk₀_mem).2
        have hδ_pos : 0 < distToNearestInt ((k₀ : ℝ) * α) :=
          distToNearestInt_pos_of_irrational_r3 hα hk₀_ge
        let Q : ℕ := Nat.ceil (1 / distToNearestInt ((k₀ : ℝ) * α)) + 1
        refine ⟨Q, by omega, fun k hk1 hkN => ?_⟩
        have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, hk1⟩
        have hQ_gt : 1 / distToNearestInt ((k₀ : ℝ) * α) < (Q : ℝ) := by
          dsimp only [Q]
          push_cast
          linarith [Nat.le_ceil (1 / distToNearestInt ((k₀ : ℝ) * α))]
        have h1 : 1 / (Q : ℝ) < distToNearestInt ((k₀ : ℝ) * α) := by
          have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
          rw [div_lt_iff₀ hQ_pos]
          have h2 : 1 < distToNearestInt ((k₀ : ℝ) * α) * (Q : ℝ) := by
            have := (div_lt_iff₀ hδ_pos).mp hQ_gt
            linarith
          linarith
        exact lt_of_lt_of_le h1 (hk₀_min k hk_mem)
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        refine ⟨1, le_rfl, fun k hk1 hkN => ?_⟩
        have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, hk1⟩
        rw [hS] at hk_mem
        exact False.elim (Finset.notMem_empty k hk_mem)
    obtain ⟨Q, hQ1, hQ_strict⟩ := hex_Q
    obtain ⟨n, hn1, hnQ, hn_approx⟩ := dirichlet_approx_h2 α Q hQ1
    have hn_ge : N₁ ≤ n := by
      by_contra hlt
      push Not at hlt
      have := hQ_strict n hn1 hlt
      linarith
    have hn_bound : distToNearestInt ((n : ℝ) * α) ≤ 1 / (n : ℝ) := by
      have h1 : 1 / (Q : ℝ) ≤ 1 / (n : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hnQ)
      exact le_trans hn_approx h1
    let m : ℕ := B * n
    refine ⟨m, ?_, ?_⟩
    · have : N₁ ≤ B * n := le_trans hn_ge (Nat.le_mul_of_pos_left n (by omega))
      omega
    · -- Bound distToNearestInt (m * α) ≤ B * distToNearestInt (n * α)
      have hmα : distToNearestInt ((m : ℝ) * α) ≤ (B : ℝ) * distToNearestInt ((n : ℝ) * α) := by
        have h1 : (m : ℝ) * α = ((B : ℤ) : ℝ) * ((n : ℝ) * α) := by
          dsimp only [m]; push_cast; ring
        rw [h1]
        have := distToNearestInt_intCast_mul_le_r3 (B : ℤ) ((n : ℝ) * α)
        simpa using this
      -- Bound distToNearestInt (m * β) ≤ A * distToNearestInt (n * α)
      have hmβ : distToNearestInt ((m : ℝ) * β) ≤ (A : ℝ) * distToNearestInt ((n : ℝ) * α) := by
        have hsign : distToNearestInt ((m : ℝ) * β) = distToNearestInt ((b : ℝ) * ((n : ℝ) * β)) := by
          rcases le_or_gt 0 b with hb_nn | hb_neg
          · have hB_eq : (B : ℝ) = (b : ℝ) := by
              rw [hB_cast, abs_of_nonneg (by exact_mod_cast hb_nn)]
            have : (m : ℝ) * β = (b : ℝ) * ((n : ℝ) * β) := by
              dsimp only [m]; push_cast; rw [hB_eq]; ring
            rw [this]
          · have hB_eq : (B : ℝ) = -(b : ℝ) := by
              rw [hB_cast, abs_of_neg (by exact_mod_cast hb_neg)]
            have : (m : ℝ) * β = -((b : ℝ) * ((n : ℝ) * β)) := by
              dsimp only [m]; push_cast; rw [hB_eq]; ring
            rw [this, distToNearestInt_neg_r3]
        rw [hsign]
        have hlin : (b : ℝ) * ((n : ℝ) * β) = (-((a : ℝ) * ((n : ℝ) * α))) + (((n : ℤ) * c : ℤ) : ℝ) := by
          push_cast
          linear_combination (n : ℝ) * hrel
        rw [hlin, distToNearestInt_add_intCast_r3, distToNearestInt_neg_r3]
        have := distToNearestInt_intCast_mul_le_r3 a ((n : ℝ) * α)
        rwa [← hA_cast] at this
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hprod : (m : ℝ) * distToNearestInt ((m : ℝ) * α) * distToNearestInt ((m : ℝ) * β) ≤
          (A : ℝ) * (B : ℝ) ^ 2 / (n : ℝ) := by
        have h1 : (m : ℝ) = (B : ℝ) * (n : ℝ) := by dsimp only [m]; push_cast; ring
        have hd_nn := distToNearestInt_nonneg ((n : ℝ) * α)
        have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
        have hA_nn : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
        have hstep1 : distToNearestInt ((m : ℝ) * α) * distToNearestInt ((m : ℝ) * β) ≤
            ((B : ℝ) * distToNearestInt ((n : ℝ) * α)) *
            ((A : ℝ) * distToNearestInt ((n : ℝ) * α)) :=
          mul_le_mul hmα hmβ (distToNearestInt_nonneg _) (mul_nonneg hB_nn hd_nn)
        have hstep2 : (distToNearestInt ((n : ℝ) * α)) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hd_nn hn_bound 2
        have hstep3 : (m : ℝ) * (distToNearestInt ((m : ℝ) * α) * distToNearestInt ((m : ℝ) * β)) ≤
            (m : ℝ) * ((A : ℝ) * (B : ℝ) * (distToNearestInt ((n : ℝ) * α)) ^ 2) := by
          have : ((B : ℝ) * distToNearestInt ((n : ℝ) * α)) *
              ((A : ℝ) * distToNearestInt ((n : ℝ) * α)) =
              (A : ℝ) * (B : ℝ) * (distToNearestInt ((n : ℝ) * α)) ^ 2 := by ring
          rw [← this]
          exact mul_le_mul_of_nonneg_left hstep1 (Nat.cast_nonneg m)
        have hstep4 : (m : ℝ) * ((A : ℝ) * (B : ℝ) * (distToNearestInt ((n : ℝ) * α)) ^ 2) ≤
            (m : ℝ) * ((A : ℝ) * (B : ℝ) * (1 / (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hstep2 (mul_nonneg hA_nn hB_nn)) (Nat.cast_nonneg m)
        have hsimp : (m : ℝ) * ((A : ℝ) * (B : ℝ) * (1 / (n : ℝ)) ^ 2) =
            (A : ℝ) * (B : ℝ) ^ 2 / (n : ℝ) := by
          rw [h1]
          field_simp [hn_pos.ne']
        linarith
      have hle_eps : (A : ℝ) * (B : ℝ) ^ 2 / (n : ℝ) ≤ ε := by
        have hN₁_ceil : ((A : ℝ) * (B : ℝ) ^ 2 + 1) / ε ≤ (N₁ : ℝ) := by
          have h1 : Nat.ceil (((A : ℝ) * (B : ℝ) ^ 2 + 1) / ε) ≤ N₁ := le_max_right _ _
          exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
        have hn_r : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
        have h2 : ((A : ℝ) * (B : ℝ) ^ 2 + 1) / ε ≤ (n : ℝ) := le_trans hN₁_ceil hn_r
        rw [div_le_iff₀ hn_pos]
        have h3 : (A : ℝ) * (B : ℝ) ^ 2 + 1 ≤ (n : ℝ) * ε := by
          have := (div_le_iff₀ hε).mp h2
          linarith
        linarith
      exact le_trans hprod hle_eps
