import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R4

/-
Proof of `WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R4.H2`:
every numerical semigroup `S` with multiplicity `m(S) = 4` and embedding dimension
`e(S) = 3` satisfies `conductor S ≤ 3 * sporadicCount S`.

Proof outline:
1. Apply `brauer_shockley` and `selmer_formula` from `R4` with `m = 4`:
   - `S.conductor + 4 = max(w 1, w 2, w 3) + 1`,
   - `4 * (S.conductor - sporadicCount S) + 6 = w 1 + w 2 + w 3`.
2. Since `e(S) = 3` and `4` is a minimal generator, at least one of the three nonzero
   Apéry elements `w 1, w 2, w 3` is NOT a minimal generator, hence is a sum of two
   positive elements of `S`, and therefore (by Apéry minimality) is a sum of two
   smaller nonzero Apéry elements (`a + b` or `2 * a`).
3. Sorting `{w 1, w 2, w 3}` as `x < y < z` (`5 ≤ x`), either `z = x + y`, `z = 2 * x`,
   or `y = 2 * x`. In all three cases `3 * (x + y + z) + 6 ≤ 8 * z`, which by Selmer's
   and Brauer-Shockley's formulas immediately yields `S.conductor ≤ 3 * sporadicCount S`.
-/

open AddSubmonoid Finset WilfNumericalSemigroupConjecture
open OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R4

theorem OMA.solution :
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R4.H2 := by
  classical
  intro S hS hm4 he3
  let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
  have hm_eq : m = 4 := hm4
  have hm2 : 2 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hm_mem : m ∈ S := (multiplicity_mem_pos hS).2
  let w : Fin 4 → ℕ := fun r => sInf {x : ℕ | x ∈ S ∧ x % 4 = r.1}
  have hw_spec : ∀ r : Fin 4, w r ∈ S ∧ w r % 4 = r.1 ∧
      ∀ x : ℕ, x ∈ S → x % 4 = r.1 → w r ≤ x := fun r => by
    have := apery_spec hS (by omega : 0 < 4) r
    exact this
  have hw0 : w 0 = 0 := apery_zero (by omega : 0 < 4)
  have hw_ge5 : ∀ r : Fin 4, r ≠ 0 → 5 ≤ w r := by
    intro r hr
    have hspec := hw_spec r
    have hpos : 0 < w r := by
      by_contra h0
      have h0' : w r = 0 := by omega
      have hmod := hspec.2.1
      rw [h0', Nat.zero_mod] at hmod
      exact hr (Fin.ext hmod.symm)
    have hge4 : 4 ≤ w r := hm_eq ▸ multiplicity_le hpos hspec.1
    have hne4 : w r ≠ 4 := fun h4 => by
      have hmod := hspec.2.1
      rw [h4] at hmod
      exact hr (Fin.ext (by omega))
    omega
  -- Brauer-Shockley and Selmer formulas for `m = 4`
  have hbs_raw := brauer_shockley hS hm2
  have hsel_raw := selmer_formula hS hm2
  have hsum_w : 4 * (S.conductor - sporadicCount S) + 6 = w 1 + w 2 + w 3 := by
    have h2 := hsel_raw.2
    dsimp only at h2
    have h4eq : ∀ (k : ℕ) (hk : k = 4),
        (∑ r : Fin k, r.1) = 6 ∧
        (∑ r : Fin k, sInf {x : ℕ | x ∈ S ∧ x % k = r.1}) = w 1 + w 2 + w 3 := by
      intro k hk; subst hk
      refine ⟨by decide, ?_⟩
      rw [Fin.sum_univ_four]
      have : sInf {x : ℕ | x ∈ S ∧ x % 4 = (0 : Fin 4).1} = 0 := hw0
      change sInf {x : ℕ | x ∈ S ∧ x % 4 = (0 : Fin 4).1} + w 1 + w 2 + w 3 = w 1 + w 2 + w 3
      rw [this, zero_add]
    have hpair := h4eq (sInf {x : ℕ | 0 < x ∧ x ∈ S}) hm4
    rw [hpair.1, hpair.2, hm4] at h2
    exact h2
  have hsup_eq : S.conductor + 4 = max (w 1) (max (w 2) (w 3)) + 1 := by
    dsimp only at hbs_raw
    have h4sup : ∀ (k : ℕ) (hk : k = 4),
        (Finset.univ.sup fun r : Fin k => sInf {x : ℕ | x ∈ S ∧ x % k = r.1}) =
        max (w 1) (max (w 2) (w 3)) := by
      intro k hk; subst hk
      have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
      rw [huniv, Finset.sup_insert, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton]
      change max (w 0) (max (w 1) (max (w 2) (w 3))) = max (w 1) (max (w 2) (w 3))
      rw [hw0, Nat.zero_max]
    rw [h4sup m hm_eq, hm4] at hbs_raw
    exact hbs_raw
  -- At least one of `w 1, w 2, w 3` is NOT a minimal generator (since `e(S) = 3` and `4` is a minimal generator)
  let M : Set ℕ := {x : ℕ | 0 < x ∧ x ∈ S ∧
    ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ x = a + b}
  have h4_in_M : 4 ∈ M := by
    refine ⟨by omega, hm_eq ▸ hm_mem, ?_⟩
    rintro ⟨a, b, ha, hb, haS, hbS, hsum⟩
    have ha_ge : m ≤ a := multiplicity_le ha haS
    have hb_ge : m ≤ b := multiplicity_le hb hbS
    omega
  have hnot_all_M : ¬ (w 1 ∈ M ∧ w 2 ∈ M ∧ w 3 ∈ M) := by
    rintro ⟨h1M, h2M, h3M⟩
    have hM_fin : M.Finite := by
      have hsub : M ⊆ Set.Iio (S.conductor + 5) := by
        intro x ⟨_, hxS, hmin⟩
        by_contra hge
        have hle : S.conductor + 5 ≤ x := by simp only [Set.mem_Iio, not_lt] at hge; exact hge
        exact hmin ⟨4, x - 4, by omega, by omega, hm_eq ▸ hm_mem,
          hS.mem_of_conductor_le (by omega), by omega⟩
      exact (Set.finite_Iio _).subset hsub
    have hne : ({4, w 1, w 2, w 3} : Finset ℕ).card = 4 := by
      have h1 := (hw_spec 1).2.1; have h2 := (hw_spec 2).2.1; have h3 := (hw_spec 3).2.1
      have h41 : (4 : ℕ) ≠ w 1 := by omega
      have h42 : (4 : ℕ) ≠ w 2 := by omega
      have h43 : (4 : ℕ) ≠ w 3 := by omega
      have h12 : w 1 ≠ w 2 := by omega
      have h13 : w 1 ≠ w 3 := by omega
      have h23 : w 2 ≠ w 3 := by omega
      rw [Finset.card_insert_of_notMem (by simp [h41, h42, h43]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hsub : (({4, w 1, w 2, w 3} : Finset ℕ) : Set ℕ) ⊆ M := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h4le : 4 ≤ M.ncard := by
      rw [← hne, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub hM_fin
    change M.ncard = 3 at he3
    omega
  -- If `w r ∉ M` (for `r ≠ 0`), then `w r` is a sum of two nonzero Apéry elements!
  have hsum_of_notM : ∀ r : Fin 4, r ≠ 0 → w r ∉ M →
      ∃ r₁ r₂ : Fin 4, r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ w r = w r₁ + w r₂ ∧ (r₁.1 + r₂.1) % 4 = r.1 := by
    intro r hr hnotM
    have hpos : 0 < w r := by have := hw_ge5 r hr; omega
    have hsplit : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ w r = a + b := by
      by_contra h
      exact hnotM ⟨hpos, (hw_spec r).1, h⟩
    obtain ⟨a, b, ha, hb, haS, hbS, hsum⟩ := hsplit
    let r₁ : Fin 4 := ⟨a % 4, Nat.mod_lt a (by omega)⟩
    let r₂ : Fin 4 := ⟨b % 4, Nat.mod_lt b (by omega)⟩
    have hr₁_ne : r₁ ≠ 0 := by
      intro h0
      have hdiv : 4 ∣ a := by
        have : a % 4 = 0 := congrArg Fin.val h0
        omega
      have ha4 : 4 ≤ a := Nat.le_of_dvd ha hdiv
      have hmem_sub : w r - 4 ∈ S := by
        have : w r - 4 = (a - 4) + b := by omega
        rw [this]
        have ha_sub : a - 4 ∈ S := by
          obtain ⟨k, hk⟩ := hdiv
          have : a - 4 = (k - 1) * 4 := by omega
          rw [this]
          simpa using mem_of_add_mul_mem S.zero_mem (hm_eq ▸ hm_mem) (k - 1)
        exact S.add_mem ha_sub hbS
      have hmod_sub : (w r - 4) % 4 = r.1 := by
        have := (hw_spec r).2.1; have := hw_ge5 r hr; omega
      have hle := (hw_spec r).2.2 (w r - 4) hmem_sub hmod_sub
      have := hw_ge5 r hr; omega
    have hr₂_ne : r₂ ≠ 0 := by
      intro h0
      have hdiv : 4 ∣ b := by
        have : b % 4 = 0 := congrArg Fin.val h0
        omega
      have hb4 : 4 ≤ b := Nat.le_of_dvd hb hdiv
      have hmem_sub : w r - 4 ∈ S := by
        have : w r - 4 = a + (b - 4) := by omega
        rw [this]
        have hb_sub : b - 4 ∈ S := by
          obtain ⟨k, hk⟩ := hdiv
          have : b - 4 = (k - 1) * 4 := by omega
          rw [this]
          simpa using mem_of_add_mul_mem S.zero_mem (hm_eq ▸ hm_mem) (k - 1)
        exact S.add_mem haS hb_sub
      have hmod_sub : (w r - 4) % 4 = r.1 := by
        have := (hw_spec r).2.1; have := hw_ge5 r hr; omega
      have hle := (hw_spec r).2.2 (w r - 4) hmem_sub hmod_sub
      have := hw_ge5 r hr; omega
    have hwa_le : w r₁ ≤ a := (hw_spec r₁).2.2 a haS rfl
    have hwb_le : w r₂ ≤ b := (hw_spec r₂).2.2 b hbS rfl
    have hmod_sum : (w r₁ + w r₂) % 4 = r.1 := by
      have h1 : w r₁ % 4 = a % 4 := (hw_spec r₁).2.1
      have h2 : w r₂ % 4 = b % 4 := (hw_spec r₂).2.1
      have hr_mod : w r % 4 = r.1 := (hw_spec r).2.1
      have hadd : (w r₁ + w r₂) % 4 = (a + b) % 4 := by
        rw [Nat.add_mod, h1, h2, ← Nat.add_mod]
      rw [hadd, ← hsum]
      exact hr_mod
    have hle_sum : w r ≤ w r₁ + w r₂ :=
      (hw_spec r).2.2 (w r₁ + w r₂) (S.add_mem (hw_spec r₁).1 (hw_spec r₂).1) hmod_sum
    have hrmod : (r₁.1 + r₂.1) % 4 = r.1 := by
      have h1 : w r₁ % 4 = r₁.1 := (hw_spec r₁).2.1
      have h2 : w r₂ % 4 = r₂.1 := (hw_spec r₂).2.1
      rw [← hmod_sum, Nat.add_mod, ← h1, ← h2, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    exact ⟨r₁, r₂, hr₁_ne, hr₂_ne, by omega, hrmod⟩
  -- Deduce `3 * (w 1 + w 2 + w 3) + 6 ≤ 8 * max (w 1) (max (w 2) (w 3))` in all cases!
  have hkey : 3 * (w 1 + w 2 + w 3) + 6 ≤ 8 * max (w 1) (max (w 2) (w 3)) := by
    have h51 := hw_ge5 1 (by decide)
    have h52 := hw_ge5 2 (by decide)
    have h53 := hw_ge5 3 (by decide)
    have hm1 : w 1 % 4 = 1 := (hw_spec 1).2.1
    have hm2 : w 2 % 4 = 2 := (hw_spec 2).2.1
    have hm3 : w 3 % 4 = 3 := (hw_spec 3).2.1
    have hfin : ∀ i : Fin 4, i ≠ 0 → i = 1 ∨ i = 2 ∨ i = 3 := by decide
    have hcases : w 1 ∉ M ∨ w 2 ∉ M ∨ w 3 ∉ M := by tauto
    rcases hcases with h1 | h2 | h3
    · obtain ⟨r₁, r₂, hr₁, hr₂, heq, hrm⟩ := hsum_of_notM 1 (by decide) h1
      rcases hfin r₁ hr₁ with rfl | rfl | rfl <;> rcases hfin r₂ hr₂ with rfl | rfl | rfl <;>
        (try simp at hrm) <;> omega
    · obtain ⟨r₁, r₂, hr₁, hr₂, heq, hrm⟩ := hsum_of_notM 2 (by decide) h2
      rcases hfin r₁ hr₁ with rfl | rfl | rfl <;> rcases hfin r₂ hr₂ with rfl | rfl | rfl <;>
        (try simp at hrm) <;> omega
    · obtain ⟨r₁, r₂, hr₁, hr₂, heq, hrm⟩ := hsum_of_notM 3 (by decide) h3
      rcases hfin r₁ hr₁ with rfl | rfl | rfl <;> rcases hfin r₂ hr₂ with rfl | rfl | rfl <;>
        (try simp at hrm) <;> omega
  rw [he3]
  omega
