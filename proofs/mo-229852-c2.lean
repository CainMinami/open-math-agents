import OMAStatements.S_mo_229852_c2
import Mathlib

namespace W7_229852

open OMA.S_mo_229852_c2

theorem sum_pm {n : ℕ} (f : Fin n → ℤ) (hf : ∀ j, f j = 1 ∨ f j = -1) :
    ∑ j, f j = 2 * ((Finset.univ.filter fun j => f j = 1).card : ℤ) - n := by
  have h : ∀ j, f j = 2 * (if f j = 1 then (1 : ℤ) else 0) - 1 := by
    intro j; rcases hf j with h | h <;> simp [h]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole]
  simp

theorem card_filter_le_n {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card ≤ n := by
  calc (Finset.univ.filter p).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

theorem sgn_sub (a b : Bool) : sgn a - sgn b = 2 * ((sgn a - sgn b) / 2) ∧
    ((sgn a - sgn b) / 2 = -1 ∨ (sgn a - sgn b) / 2 = 0 ∨ (sgn a - sgn b) / 2 = 1) := by
  cases a <;> cases b <;> simp [sgn]

theorem part1 {m n : ℕ} (M : Fin m → Fin n → ℤ) :
    (S M < 2 ^ n ↔ ∃ v : Fin n → ℤ, v ≠ 0 ∧ (∀ j, v j = -1 ∨ v j = 0 ∨ v j = 1) ∧
      ∀ i, ∑ j, M i j * v j = 0) := by
  set F : (Fin n → Bool) → (Fin m → ℤ) := fun x i => ∑ j, M i j * sgn (x j) with hF
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
  have hle : S M ≤ 2 ^ n := by
    rw [← hcard]; exact Finset.card_image_le
  constructor
  · intro hlt
    have hne : (Finset.univ.image F).card ≠ (Finset.univ : Finset (Fin n → Bool)).card := by
      rw [hcard]; exact ne_of_lt hlt
    rw [Ne, Finset.card_image_iff] at hne
    simp only [Set.InjOn, Finset.coe_univ, Set.mem_univ, true_implies, not_forall] at hne
    obtain ⟨x, y, hxy, hne⟩ := hne
    refine ⟨fun j => (sgn (x j) - sgn (y j)) / 2, ?_, fun j => (sgn_sub (x j) (y j)).2, ?_⟩
    · intro h0
      apply hne; funext j
      have h1 := congrFun h0 j
      have h2 := (sgn_sub (x j) (y j)).1
      simp only [Pi.zero_apply] at h1
      rw [h1] at h2
      cases hx : x j <;> cases hy : y j <;> simp_all [sgn]
    · intro i
      have hi := congrFun hxy i
      simp only [hF] at hi
      have : ∑ j, M i j * (2 * ((sgn (x j) - sgn (y j)) / 2)) = 0 := by
        simp_rw [← (sgn_sub (x _) (y _)).1, mul_sub, Finset.sum_sub_distrib, hi, sub_self]
      have h2 : ∑ j, M i j * (2 * ((sgn (x j) - sgn (y j)) / 2)) =
          2 * ∑ j, M i j * ((sgn (x j) - sgn (y j)) / 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h2] at this
      linarith
  · rintro ⟨v, hv0, hv, hMv⟩
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    exfalso
    have hinj : Set.InjOn F (Finset.univ : Finset (Fin n → Bool)) := by
      rw [← Finset.card_image_iff, hcard]; exact h
    set x : Fin n → Bool := fun j => decide (0 ≤ v j)
    set y : Fin n → Bool := fun j => decide (v j ≤ 0)
    have hxy : ∀ j, sgn (x j) - sgn (y j) = 2 * v j := by
      intro j; rcases hv j with h | h | h <;> simp [x, y, h, sgn]
    have hF : F x = F y := by
      funext i
      simp only [hF]
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub, hxy]
      rw [show ∑ j, M i j * (2 * v j) = 2 * ∑ j, M i j * v j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hMv i, mul_zero]
    have := hinj (by simp) (by simp) hF
    apply hv0; funext j
    have h1 := hxy j
    rw [this, sub_self] at h1
    simp only [Pi.zero_apply]; linarith

theorem term_pm {m n : ℕ} (M : Fin m → Fin n → ℤ) (hM : ∀ i j, M i j = 1 ∨ M i j = -1)
    (x : Fin n → Bool) (i : Fin m) : ∀ j, M i j * sgn (x j) = 1 ∨ M i j * sgn (x j) = -1 := by
  intro j; rcases hM i j with h | h <;> cases x j <;> simp [h, sgn]

theorem part3 {m n : ℕ} (M : Fin m → Fin n → ℤ) (hM : ∀ i j, M i j = 1 ∨ M i j = -1) :
    S M ≤ (n + 1) ^ m := by
  set T : Finset ℤ := (Finset.range (n + 1)).image (fun k : ℕ => 2 * (k : ℤ) - n)
  have hsub : (Finset.univ.image fun x : Fin n → Bool => fun i => ∑ j, M i j * sgn (x j)) ⊆
      Fintype.piFinset (fun _ : Fin m => T) := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨x, rfl⟩ := hv
    rw [Fintype.mem_piFinset]
    intro i
    rw [sum_pm _ (term_pm M hM x i)]
    simp only [T, Finset.mem_image, Finset.mem_range]
    exact ⟨_, Nat.lt_succ_of_le (card_filter_le_n _), rfl⟩
  have hT : T.card ≤ n + 1 := by
    calc T.card ≤ (Finset.range (n + 1)).card := Finset.card_image_le
      _ = n + 1 := Finset.card_range _
  calc S M ≤ (Fintype.piFinset (fun _ : Fin m => T)).card := Finset.card_le_card hsub
    _ = T.card ^ m := by simp [Fintype.card_piFinset]
    _ ≤ (n + 1) ^ m := Nat.pow_le_pow_left hT m

theorem part2 {m n : ℕ} (M : Fin m → Fin n → ℤ) (hM : ∀ i j, M i j = 1 ∨ M i j = -1)
    (hm : 0 < m) : n + 1 ≤ S M := by
  set i0 : Fin m := ⟨0, hm⟩
  set xk : ℕ → Fin n → Bool := fun k j =>
    if (j : ℕ) < k then decide (M i0 j = 1) else decide (M i0 j = -1)
  set F : (Fin n → Bool) → (Fin m → ℤ) := fun x i => ∑ j, M i j * sgn (x j) with hF
  have hval : ∀ k, k ≤ n → F (xk k) i0 = 2 * (k : ℤ) - n := by
    intro k hk
    have hterm : ∀ j, M i0 j * sgn (xk k j) = if (j : ℕ) < k then 1 else -1 := by
      intro j
      rcases hM i0 j with h | h <;> by_cases hj : (j : ℕ) < k <;> simp [xk, h, hj, sgn]
    simp only [hF]
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]
    rw [sum_pm _ (fun j => by by_cases hj : (j : ℕ) < k <;> simp [hj])]
    have : (Finset.univ.filter fun j : Fin n => (if (j : ℕ) < k then (1 : ℤ) else -1) = 1) =
        Finset.univ.filter fun j : Fin n => (j : ℕ) < k := by
      ext j; by_cases hj : (j : ℕ) < k <;> simp [hj]
    rw [this, Fin.card_filter_val_lt, min_eq_right hk]
  have := Finset.card_le_card_of_injOn (s := Finset.range (n + 1))
    (t := Finset.univ.image F) (fun k => F (xk k))
    (by intro k _; simp) (by
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      have h1 := congrFun hab i0
      simp only at h1
      rw [hval a (by omega), hval b (by omega)] at h1
      omega)
  simpa [S] using this

end W7_229852

theorem OMA.solution : type_of% @OMA.S_mo_229852_c2.main := by
  intro m n M hM
  exact ⟨W7_229852.part1 M, W7_229852.part2 M hM, W7_229852.part3 M hM⟩
