import OMAStatements.S_mo_384700

open OMA.S_mo_384700 List

open OMA.S_mo_384700 renaming partitionCoeff → pc, wordWeight → wt, heunCoeff → hc

lemma OMA.words_sum : ∀ n : ℕ, ∀ w ∈ words n, w.sum = n
  | 0 => by simp [words]
  | 1 => by simp [words]
  | n + 2 => by
    intro w hw
    simp only [words, mem_append, mem_map] at hw
    rcases hw with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · simp [OMA.words_sum (n+1) v hv]; omega
    · simp [OMA.words_sum n v hv]; omega

lemma OMA.pc_rec (t : ℂ) (n : ℕ) :
    pc t (n + 2) =
      (1 - t / ((n : ℂ) + 2) ^ 2) *
        (pc t (n + 1) + (1 - t) * pc t n) := by
  unfold pc
  rw [words]
  simp only [map_append, map_map, sum_append]
  rw [mul_add, ← sum_map_mul_left, ← sum_map_mul_left, ← sum_map_mul_left]
  congr 1 <;> congr 1 <;> apply map_congr_left <;> intro w hw <;>
    simp only [Function.comp, wt, OMA.words_sum _ w hw] <;> push_cast <;> ring

lemma OMA.ident (t ρ μ s : ℂ) (ht : t ≠ 1) (h1 : ρ + μ = 1) (h2 : ρ * μ = t - 1)
    (hs : s ^ 2 = t) (n : ℕ) :
    pc t n =
        ρ ^ n * hc (ρ / μ) (-ρ) (2 + s) (2 - s) 1 2 n ∧
      pc t (n + 1) =
        ρ ^ (n + 1) * hc (ρ / μ) (-ρ) (2 + s) (2 - s) 1 2 (n + 1) := by
  obtain ⟨hρ,hμ⟩ := mul_ne_zero_iff.1 (show ρ * μ ≠ 0 by rw [h2]; exact sub_ne_zero.2 ht)
  induction n with
  | zero =>
    simp [pc, words, wt, hc]
    field_simp
    linear_combination h2
  | succ n ih =>
    obtain ⟨hA, hB⟩ := ih
    refine ⟨hB, ?_⟩
    rw [OMA.pc_rec, hA, hB, hc]
    have hN : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
    have hN' : (n : ℂ) + 1 + 1 ≠ 0 := by rw [add_assoc]; norm_num; exact hN
    field_simp
    grind only

lemma OMA.pc_one : ∀ n : ℕ, pc 1 (n + 1) = 0
  | 0 => by simp [pc, words,
      wt]
  | n + 1 => by
    rw [OMA.pc_rec, OMA.pc_one n]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_384700.main := by
  refine ⟨?_, ?_⟩
  · rintro (_|n)
    · simp [pc, words, wt]
    · simp [OMA.pc_one n]
  · exact λ t ρ μ s ht h i j n ↦ (OMA.ident t ρ μ s ht h i j n).1
