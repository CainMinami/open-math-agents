import OMAStatements.S_mo_204519_c2

open Finset OMA.S_mo_204519_c2

private theorem chars (a b : ZMod 2) :
    sign (a - b) = sign a * sign b := by
  revert a b
  decide

private theorem prodChar {n : ℕ} (x a b : Cube n) :
    sign (dot x (a - b)) = sign (dot x a) * sign (dot x b) := by
  simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib, chars]

private theorem cluster {n k : ℕ} (R : Finset (Cube n)) (h : R.card + k ≤ n) :
    ∃ A : Finset (Cube n), A.card = 2^k ∧
      ∀ x ∈ R, ∀ a ∈ A, ∀ b ∈ A, dot x a = dot x b := by
  classical
  let p : Cube n → (↥R → ZMod 2) := fun a x => dot x.val a
  have hc : Fintype.card (↥R → ZMod 2) * 2^k ≤ Fintype.card (Cube n) := by
    simp only [Cube, Fintype.card_fun, ZMod.card, Fintype.card_coe, Fintype.card_fin,
      ← pow_add]
    exact Nat.pow_le_pow_right (by decide) h
  obtain ⟨y, hy⟩ := Fintype.exists_le_card_fiber_of_mul_le_card p hc
  obtain ⟨A, hA, hsize⟩ := exists_subset_card_eq hy
  refine ⟨A, hsize, ?_⟩
  intro x hx a ha b hb
  exact congrFun (((mem_filter.mp (hA ha)).2).trans
    (mem_filter.mp (hA hb)).2.symm) ⟨x, hx⟩

private theorem energy {n : ℕ} (f : Cube n → Bool) (A R : Finset (Cube n))
    (hr : R ⊆ support f)
    (he : ∀ x ∈ R, ∀ a ∈ A, ∀ b ∈ A, dot x a = dot x b) :
    (A.card : ℤ) * (A.card * (R.card : ℤ)) ≤
      ∑ a ∈ A, ∑ b ∈ A, walsh f (a - b) := by
  let E := fun x => ∑ a ∈ A, ∑ b ∈ A, sign (dot x (a - b))
  have hp (x : Cube n) : 0 ≤ E x := by
    unfold E
    simp only [prodChar, ← mul_sum, ← sum_mul]
    exact mul_self_nonneg _
  have eq : (∑ a ∈ A, ∑ b ∈ A, walsh f (a - b)) = ∑ x ∈ support f, E x := by
    unfold walsh E
    rw [sum_comm (s := support f)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [eq]
  calc
    _ = ∑ _x ∈ R, (A.card : ℤ) * A.card := by simp; ring
    _ = ∑ x ∈ R, E x := by
      refine sum_congr rfl fun x hx => ?_
      unfold E
      have hh : ∀ a ∈ A, ∀ b ∈ A, sign (dot x (a - b)) = 1 := by
        intro a ha b hb
        rw [prodChar, he x hx a ha b hb]
        unfold sign
        split <;> decide
      symm
      calc
        _ = ∑ _a ∈ A, ∑ _b ∈ A, (1 : ℤ) :=
          sum_congr rfl fun a ha => sum_congr rfl fun b hb => hh a ha b hb
        _ = _ := by simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hr fun x _ _ => hp x

private theorem peak {α : Type} (A : Finset α) (ha : A.Nonempty) (g : α → ℤ) :
    ∃ a ∈ A, ∑ b ∈ A, g b ≤ (A.card : ℤ) * g a := by
  obtain ⟨a, ha', h⟩ := exists_max_image A g ha
  exact ⟨a, ha', (sum_le_sum h).trans_eq (by simp)⟩

private theorem extractCoeff {n : ℕ} (f : Cube n → Bool) (A : Finset (Cube n))
    (h : 1 < A.card) (r : ℤ)
    (he : (A.card : ℤ) * (A.card * r) ≤ ∑ a ∈ A, ∑ b ∈ A, walsh f (a - b)) :
    ∃ γ : Cube n, γ ≠ 0 ∧
      (A.card - 1 : ℤ) * walsh f γ ≥ A.card * r - (support f).card := by
  obtain ⟨a, ha, hrow⟩ := peak A (card_pos.mp (by omega))
    (fun a => ∑ b ∈ A, walsh f (a - b))
  have hp : 0 < (A.card : ℤ) := by omega
  have hs := le_of_mul_le_mul_left (he.trans hrow) hp
  have hc := card_erase_of_mem ha
  obtain ⟨b, hb, hmax⟩ := peak (A.erase a) (card_pos.mp (by omega))
    (fun b => walsh f (a - b))
  refine ⟨a - b, sub_ne_zero.mpr (mem_erase.mp hb).1.symm, ?_⟩
  have hz : walsh f (a - a) = (support f).card := by
    simp [walsh, dot, sign]
  have heq := sum_erase_add _ (fun b => walsh f (a - b)) ha
  rw [hz] at heq
  rw [hc, Nat.cast_sub (by omega), Nat.cast_one] at hmax
  linarith only [hs, heq, hmax]

theorem OMA.solution : type_of% @OMA.S_mo_204519_c2.main := by
  intro n t k f s hst hk hkn
  obtain ⟨R, hr, hsize⟩ := exists_subset_card_eq
    (show min s (n - k) ≤ (support f).card from min_le_left _ _)
  obtain ⟨A, ha, he⟩ := cluster (k := k) R (by omega)
  have hm : 1 < (2 : ℕ)^k := one_lt_pow₀ (by decide) hk.ne'
  obtain ⟨γ, hg, hγ⟩ := extractCoeff f A (by omega) _ (energy f A R hr he)
  rw [ha, hsize, Nat.cast_pow, Nat.cast_ofNat] at hγ
  change ((2 : ℤ)^k - 1) * walsh f γ ≥
    (2 : ℤ)^k * (min s (n - k) : ℕ) - s at hγ
  refine ⟨γ, hg, hγ, ?_⟩
  intro hn ht
  have hm' : 1 < (2 : ℤ)^k := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hm')
  rcases le_total s (n - k) with h | h
  · rw [min_eq_left h] at hγ
    have hu := mul_le_mul_of_nonneg_left (min_le_left (4 * (s : ℤ)) (n : ℤ))
      (sub_nonneg.mpr hm'.le)
    linarith only [hu, hγ]
  · rw [min_eq_right h] at hγ
    have hu := mul_le_mul_of_nonneg_left (min_le_right (4 * (s : ℤ)) (n : ℤ))
      (sub_nonneg.mpr hm'.le)
    have hv : 4 * (s : ℤ) ≤ (2 : ℤ)^k * n := by
      exact_mod_cast (show 4 * s ≤ 2^k * n by omega)
    have hw := mul_le_mul_of_nonneg_left
      (show (n : ℤ) ≤ 2 * ((n - k : ℕ) : ℤ) by omega) (show 0 ≤ (2 : ℤ)^k by positivity)
    linarith only [hu, hv, hw, hγ, Nat.cast_nonneg (α := ℤ) n]
