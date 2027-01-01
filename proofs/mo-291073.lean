import OMAStatements.S_mo_291073
import Mathlib

open Set OMA.S_mo_291073

private lemma grid (N : ℕ) (hN : 2 ≤ N) :
    (Ioo 0 2 : Set ℝ) = ⋃ i : Fin (2 * N - 1), Metric.ball (((i : ℕ) + 1 : ℝ) / N) (1 / (N : ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  ext x; simp only [mem_Ioo, mem_iUnion, Metric.mem_ball, Real.dist_eq, abs_lt]
  refine ⟨fun hx => ?_, fun ⟨i, h1, h2⟩ => ?_⟩
  · let z := x * N
    have hz0 : 0 < z := mul_pos hx.1 hn
    let j := max 1 ⌊z⌋₊
    have hjN : j < 2 * N := max_lt (by omega) ((Nat.floor_lt hz0.le).mpr (by push_cast; dsimp [z]; nlinarith))
    refine ⟨⟨j - 1, by omega⟩, ?_⟩
    rw [show ((j - 1 : ℕ) : ℝ) + 1 = j by rw [Nat.cast_sub (le_max_left 1 _), Nat.cast_one, sub_add_cancel]]
    have hlo : (j : ℝ) - 1 < z := by
      simp only [j, Nat.cast_max, Nat.cast_one, sub_lt_iff_lt_add, max_lt_iff]
      constructor <;> linarith [Nat.floor_le hz0.le]
    have hhi : z < (j : ℝ) + 1 := by
      have : (⌊z⌋₊ : ℝ) ≤ j := by exact_mod_cast le_max_right 1 ⌊z⌋₊
      linarith [Nat.lt_floor_add_one z]
    constructor <;> field_simp [hn.ne'] <;> dsimp [z] at hlo hhi <;> linarith
  · have hi : ((i : ℕ) : ℝ) + 2 ≤ 2 * N := by exact_mod_cast (show (i : ℕ) + 2 ≤ 2 * N by omega)
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    field_simp [hn.ne'] at h1 h2
    exact ⟨by by_contra! h; nlinarith, by by_contra! h; nlinarith⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291073.main) := by
  classical
  intro h
  let A : Set ℝ := Ioo 0 2
  let B : Set ℝ := A ∪ Ioo 4 6
  have hlay (m : ℕ) : HasLayer A B (1 / ((m + 2 : ℕ) : ℝ)) (1 / 2) := by
    let N := m + 2
    have hN : 2 ≤ N := Nat.le_add_left 2 m
    let I := Fin (2 * N - 1) × Fin 2
    let x (i : I) : ℝ := ((i.1 : ℕ) + 1 : ℝ) / N
    let d (j : Fin 2) : ℝ := if j = 0 then 0 else 4
    have hg := grid N hN
    refine ⟨I, inferInstance, x, fun i => x i + d i.2, {0, 4}, ∅, ?_, ?_,
      fun ⟨_, j⟩ => Or.inl ⟨d j, by fin_cases j <;> simp [d], rfl⟩, ?_⟩
    · rw [show A = _ from hg]; ext t; simp only [mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => ⟨(i, 0), hi⟩, fun ⟨⟨i, _⟩, hi⟩ => ⟨i, hi⟩⟩
    · have bs (t c a : ℝ) : t ∈ Metric.ball (c + a) (1 / (N : ℝ)) ↔ t - a ∈ Metric.ball c (1 / (N : ℝ)) := by
        simp only [Metric.mem_ball, Real.dist_eq]; rw [show t - (c + a) = (t - a) - c by ring]
      ext t
      have ht : t ∈ Ioo (4 : ℝ) 6 ↔ t - 4 ∈ A := by
        simp only [A, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
      simp only [B, mem_union, ht, show A = _ from hg, mem_iUnion,
        I, Prod.exists, Fin.exists_fin_two, exists_or, x, d, N, ↓reduceIte,
        one_ne_zero, sub_zero, bs]
    · have hc : 4 < Fintype.card I := by simp only [I, Fintype.card_prod, Fintype.card_fin]; omega
      simp only [Finset.card_empty, max_eq_left (Nat.zero_le _),
        Finset.card_pair (by norm_num : (0 : ℝ) ≠ 4), Nat.cast_ofNat, ← Real.sqrt_eq_rpow]
      exact Real.lt_sqrt_of_sq_lt (by norm_num; exact_mod_cast hc)
  have gap (f : ℝ → ℝ) (hf : Continuous f) (he : B = f '' A) : False := by
    have hc : IsPreconnected B := he.symm ▸ isPreconnected_Ioo.image f hf.continuousOn
    have h3 := hc.ordConnected.out (show (1 : ℝ) ∈ B by norm_num [B,A])
      (show (5 : ℝ) ∈ B by norm_num [B,A]) (show (3 : ℝ) ∈ Icc 1 5 by norm_num)
    norm_num [B,A] at h3
  rcases h ℝ A B (fun m => 1 / ((m + 2 : ℕ) : ℝ))
    (fun i j hij => one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast (by omega : i + 2 < j + 2)))
    (fun _ => by positivity) ⟨1 / 2, by norm_num, by norm_num, hlay⟩ with ⟨d, hd⟩ | ⟨s, hs⟩
  · exact gap _ (continuous_const.add continuous_id) hd
  · exact gap (fun x => s • x) (by fun_prop) hs

