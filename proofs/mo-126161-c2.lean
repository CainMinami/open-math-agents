import OMAStatements.S_mo_126161_c2
open Finset OMA.S_mo_126161_c2

private lemma estimate (t : ℝ) : max 0 (t - 1) ≤ ((⌈t⌉₊ - 1 : ℕ) : ℝ) := by
  have h := Nat.le_ceil t
  have e : ⌈t⌉₊ ≤ ⌈t⌉₊ - 1 + 1 := by omega
  have f : (⌈t⌉₊ : ℝ) ≤ ((⌈t⌉₊ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast e
  exact max_le (by positivity) (by linarith)

private lemma sharp (z : ℤ) :
    max 0 ((z : ℝ) - 1) = ((⌈(z : ℝ)⌉₊ - 1 : ℕ) : ℝ) := by
  apply le_antisymm (estimate _)
  by_cases hz : z ≤ 1
  · have e : ⌈(z : ℝ)⌉₊ ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast hz)
    rw [Nat.sub_eq_zero_of_le e, Nat.cast_zero]
    exact le_max_left _ _
  · have eq : (z : ℝ) = (z.toNat : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ z by omega)).symm
    rw [eq, Nat.ceil_natCast, Nat.cast_sub (by omega : 1 ≤ z.toNat), Nat.cast_one]
    exact le_max_right _ _

theorem OMA.solution : type_of% @OMA.S_mo_126161_c2.main := by
  classical
  intro n a b ha hb
  let slice := fun x => ({x} : Finset (Fin n → ℕ)) ×ˢ Ico 1 ⌈height a b x⌉₊
  have repr : interior a b = ↑((base a).biUnion slice) := by
    ext ⟨x,y⟩
    have hh : height a b x = b * (1 - ∑ i, (x i : ℝ) / a i) := by
      rw [height, mul_sub, mul_one, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    have iffH : (∑ i, (x i : ℝ) / a i) + y / b < 1 ↔ y < ⌈height a b x⌉₊ := by
      rw [Nat.lt_ceil, hh, mul_comm b, ← div_lt_iff₀ hb]
      constructor <;> intro h <;> linarith
    simp only [mem_coe, mem_biUnion, slice, mem_product, mem_singleton, mem_Ico,
      OMA.S_mo_126161_c2.interior, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hy, h⟩
      refine ⟨x, ?_, rfl, hy, iffH.mp h⟩
      apply Fintype.mem_piFinset.mpr
      intro i
      have hi := single_le_sum (f := fun j => (x j : ℝ) / a j)
        (fun j _ => div_nonneg (Nat.cast_nonneg _) (ha j).le) (mem_univ i)
      have h0 : 0 ≤ (y : ℝ) / b := by positivity
      have hl : (x i : ℝ) / a i < 1 := by linarith
      exact mem_Icc.mpr ⟨hx i, (Nat.lt_ceil.mpr ((div_lt_one (ha i)).mp hl)).le⟩
    · rintro ⟨u, hu, rfl, hy, h⟩
      exact ⟨fun i => (mem_Icc.mp (Fintype.mem_piFinset.mp hu i)).1, hy, iffH.mpr h⟩
  have dis : Set.PairwiseDisjoint (↑(base a) : Set (Fin n → ℕ)) slice := by
    intro x _ u _ h
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact h ((mem_singleton.mp (mem_product.mp hp).1).symm.trans
      (mem_singleton.mp (mem_product.mp hq).1))
  rw [repr, Set.ncard_coe_finset, card_biUnion dis]
  simp only [slice, card_product, card_singleton, one_mul, Nat.card_Ico]
  refine ⟨Finset.finite_toSet _, trivial, ?_, ?_⟩
  · rw [Nat.cast_sum]
    exact sum_le_sum fun x _ => estimate _
  · rintro ⟨k, hk⟩ hr
    choose c hc using hr
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro x _
    have e : height a b x = ((k - ∑ i, c i * (x i : ℤ) : ℤ) : ℝ) := by
      simp only [height, hc, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      rw [hk]
    rw [e]
    exact sharp _
