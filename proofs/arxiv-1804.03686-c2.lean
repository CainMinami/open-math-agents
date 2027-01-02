import OMAStatements.S_arxiv_1804_03686_c2
import Mathlib

open scoped ENNReal

namespace CentroAux
open OMA.S_arxiv_1804_03686_c2 Filter

/-- left half of a permutation of size `n + n` -/
def left {n : ℕ} (π : Equiv.Perm (Fin (n + n))) (i : Fin n) : Fin (n + n) := π (Fin.castAdd n i)

lemma left_inj {n : ℕ} (π : Equiv.Perm (Fin (n + n))) : Function.Injective (left π) :=
  fun _ _ h => Fin.castAdd_injective n n (π.injective h)

lemma sort_strict {n : ℕ} (π : Equiv.Perm (Fin (n + n))) :
    StrictMono (left π ∘ Tuple.sort (left π)) :=
  (Tuple.monotone_sort (left π)).strictMono_of_injective
    ((left_inj π).comp (Tuple.sort (left π)).injective)

lemma pattern_contains {n : ℕ} (π : Equiv.Perm (Fin (n + n))) :
    Contains (Tuple.sort (left π))⁻¹ π := by
  refine ⟨Fin.castAddOrderEmb n, fun i j => ?_⟩
  have h := (sort_strict π).lt_iff_lt (a := (Tuple.sort (left π))⁻¹ i) (b := (Tuple.sort (left π))⁻¹ j)
  have e : ∀ k, Tuple.sort (left π) ((Tuple.sort (left π))⁻¹ k) = k := fun k =>
    Equiv.apply_symm_apply _ k
  simp only [Function.comp, e] at h
  exact h.symm

lemma rc_apply {n : ℕ} {π : Equiv.Perm (Fin (n + n))} (h : reverseComplement π = π)
    (i : Fin (n + n)) : π i.rev = (π i).rev := by
  have := congrArg (fun σ : Equiv.Perm (Fin (n + n)) => σ i.rev) h
  simp [reverseComplement] at this
  exact this.symm

lemma rc_symm {n : ℕ} {π : Equiv.Perm (Fin (n + n))} (h : reverseComplement π = π)
    (i : Fin (n + n)) : π.symm i.rev = (π.symm i).rev := by
  rw [Equiv.symm_apply_eq, rc_apply h]; simp

lemma mem_range_left {n : ℕ} (π : Equiv.Perm (Fin (n + n))) (v : Fin (n + n)) :
    v ∈ Set.range (left π) ↔ (π.symm v : ℕ) < n := by
  constructor
  · rintro ⟨i, rfl⟩; simp [left]
  · intro h
    exact ⟨⟨π.symm v, h⟩, by
      have : Fin.castAdd n ⟨(π.symm v : ℕ), h⟩ = π.symm v := Fin.ext rfl
      simp [left, this]⟩

lemma card_centro (C : (n : ℕ) → Set (Equiv.Perm (Fin n))) (hC : IsPermClass C) (n : ℕ) :
    Nat.card (centro C n) ≤ 2 ^ n * Nat.card (C n) := by
  classical
  let Φ : centro C n → (Fin n → Bool) × C n := fun π =>
    (fun v => decide ((π.1.symm (Fin.castAdd n v) : ℕ) < n),
      ⟨(Tuple.sort (left π.1))⁻¹, hC _ _ _ _ π.2.1 (pattern_contains π.1)⟩)
  have hinj : Function.Injective Φ := by
    rintro ⟨π, hπ, hrc⟩ ⟨ρ, hρ, hrc'⟩ h
    have h1 := congrFun (congrArg Prod.fst h)
    have h2 := congrArg (fun p => (Prod.snd p).1) h
    simp only [Φ, decide_eq_decide] at h1
    simp only [Φ, inv_inj] at h2
    have hall : ∀ v : Fin (n + n), (π.symm v : ℕ) < n ↔ (ρ.symm v : ℕ) < n := by
      intro v
      by_cases hv : (v : ℕ) < n
      · exact h1 ⟨v, hv⟩
      · have hv' : (v.rev : ℕ) < n := by rw [Fin.val_rev]; omega
        have h3 : (π.symm v.rev : ℕ) < n ↔ (ρ.symm v.rev : ℕ) < n := h1 ⟨v.rev, hv'⟩
        rw [rc_symm hrc, rc_symm hrc', Fin.val_rev, Fin.val_rev] at h3
        omega
    have hr : Set.range (left π) = Set.range (left ρ) := by
      ext v; rw [mem_range_left, mem_range_left, hall]
    have hf : left π = left ρ := by
      have h3 : left π ∘ Tuple.sort (left π) = left ρ ∘ Tuple.sort (left ρ) := by
        refine ((sort_strict π).range_inj (sort_strict ρ)).1 ?_
        rw [(Tuple.sort (left π)).surjective.range_comp, (Tuple.sort (left ρ)).surjective.range_comp, hr]
      rw [h2] at h3
      exact (Tuple.sort (left ρ)).surjective.injective_comp_right h3
    have : π = ρ := by
      ext i
      by_cases hi : (i : ℕ) < n
      · exact congrArg Fin.val (congrFun hf ⟨i, hi⟩)
      · have hi' : (i.rev : ℕ) < n := by rw [Fin.val_rev]; omega
        have h3 : π i.rev = ρ i.rev := congrFun hf ⟨i.rev, hi'⟩
        rw [rc_apply hrc, rc_apply hrc'] at h3
        rw [Fin.rev_injective h3]
    exact Subtype.ext this
  calc Nat.card (centro C n) ≤ Nat.card ((Fin n → Bool) × C n) := Nat.card_le_card_of_injective Φ hinj
    _ = 2 ^ n * Nat.card (C n) := by rw [Nat.card_prod]; simp

lemma growth_two (a b : ℕ → ℕ) (h : ∀ n, a n ≤ 2 ^ n * b n) : upperGrowth a ≤ 2 * upperGrowth b := by
  unfold upperGrowth
  rw [← ENNReal.limsup_const_mul_of_ne_top (by simp)]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  calc (a n : ℝ≥0∞) ^ ((n : ℝ)⁻¹) ≤ ((2 : ℝ≥0∞) ^ (n : ℝ) * b n) ^ ((n : ℝ)⁻¹) := by
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        rw [ENNReal.rpow_natCast]; exact_mod_cast h n
    _ = 2 * (b n : ℝ≥0∞) ^ ((n : ℝ)⁻¹) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_inv_cancel₀ hn',
          ENNReal.rpow_one]

lemma growth_sq (a b : ℕ → ℕ) (h : ∀ n, a n ≤ b (n + n)) : upperGrowth a ≤ upperGrowth b ^ 2 := by
  unfold upperGrowth
  have h0 : (limsup (fun n : ℕ => (b n : ℝ≥0∞) ^ ((n : ℝ)⁻¹)) atTop) ^ 2 =
      limsup (fun n : ℕ => ((b n : ℝ≥0∞) ^ ((n : ℝ)⁻¹)) ^ (2 : ℝ)) atTop := by
    rw [← ENNReal.rpow_natCast]
    exact (ENNReal.orderIsoRpow 2 (by norm_num)).limsup_apply
  rw [h0]
  have ht : Tendsto (fun n : ℕ => n + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n n) tendsto_id
  refine le_trans ?_ (limsup_le_limsup_of_le (f := map (fun n : ℕ => n + n) atTop) ht)
  rw [← limsup_comp]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [Function.comp]
  rw [← ENNReal.rpow_mul]
  have : (((n + n : ℕ) : ℝ))⁻¹ * 2 = (n : ℝ)⁻¹ := by push_cast; field_simp; ring
  rw [this]
  exact ENNReal.rpow_le_rpow (by exact_mod_cast h n) (by positivity)

end CentroAux

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03686_c2.main := by
  intro C hC
  have h1 := CentroAux.card_centro C hC
  have h2 : ∀ n, Nat.card (OMA.S_arxiv_1804_03686_c2.centro C n) ≤ Nat.card (C (n + n)) :=
    fun n => Nat.card_mono (Set.toFinite _) (fun σ hσ => hσ.1)
  have h3 := CentroAux.growth_sq _ (fun n => Nat.card (C n)) h2
  refine ⟨h1, CentroAux.growth_two _ _ h1, h3, fun hle => h3.trans ?_⟩
  exact pow_le_of_le_one (zero_le) hle two_ne_zero
