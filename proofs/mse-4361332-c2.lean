import OMAStatements.S_mse_4361332_c2

open OMA.S_mse_4361332_c2

theorem OMA.solution : type_of% @OMA.S_mse_4361332_c2.main := by
  intro n p hp h level
  let a := fun x : ℝ => Finset.univ.sup' Finset.univ_nonempty
    (fun i => p i / (⌈p i / x⌉ : ℝ))
  have aux (x : ℝ) (hx : 0 < x) :
      IsLeast {y : ℝ | 0 < y ∧ T p y = T p x} (a x) := by
    let q := fun i => (⌈p i / x⌉ : ℝ)
    have hq (i) : 0 < q i := lt_of_lt_of_le (div_pos (hp i) hx) (Int.le_ceil _)
    have bound (i) : p i / q i ≤ a x :=
      Finset.le_sup' (fun j => p j / q j) (Finset.mem_univ i)
    have ha : 0 < a x := lt_of_lt_of_le (div_pos (hp 0) (hq 0)) (bound 0)
    have ax : a x ≤ x := by
      apply Finset.sup'_le
      intro i _
      apply (div_le_iff₀ (hq i)).2
      rw [mul_comm]
      exact (div_le_iff₀ hx).1 (Int.le_ceil _)
    constructor
    · refine ⟨ha, Finset.sum_congr rfl ?_⟩
      intro i _
      apply le_antisymm
      · apply Int.ceil_le.mpr
        apply (div_le_iff₀ ha).2
        rw [mul_comm]
        exact (div_le_iff₀ (hq i)).1 (bound i)
      · exact Int.ceil_mono (div_le_div_of_nonneg_left (hp i).le ha ax)
    · rintro y ⟨hy, he⟩
      by_contra! hylt
      have mono (i) : ⌈p i / x⌉ ≤ ⌈p i / y⌉ :=
        Int.ceil_mono (div_le_div_of_nonneg_left (hp i).le hy (hylt.le.trans ax))
      obtain ⟨i, hi, hi'⟩ := (Finset.lt_sup'_iff Finset.univ_nonempty).mp hylt
      have strict : ⌈p i / x⌉ < ⌈p i / y⌉ := by
        apply Int.lt_ceil.mpr
        apply (lt_div_iff₀ hy).2
        rw [mul_comm]
        exact (lt_div_iff₀ (hq i)).1 hi'
      exact (ne_of_lt (show T p x < T p y from
        Finset.sum_lt_sum (fun j _ => mono j) ⟨i, hi, strict⟩)) he.symm
  constructor
  · rintro ⟨x, hx, he⟩
    change T p x = h at he
    unfold level
    rw [← he]
    exact ⟨_, aux x hx⟩
  · intro x hx
    have least := aux x hx
    have ha := least.1.1
    have ax := least.2 (show 0 < x ∧ T p x = T p x from ⟨hx, rfl⟩)
    change (T p x : ℝ) - 1 + a x / x = (h : ℝ) ↔ _
    constructor
    · intro e
      have lo : T p x - 1 < h := by
        have : (T p x : ℝ) - 1 < (h : ℝ) := by linarith [div_pos ha hx]
        exact_mod_cast this
      have hi : h ≤ T p x := by
        have : (h : ℝ) ≤ (T p x : ℝ) := by linarith [(div_le_one hx).2 ax]
        exact_mod_cast this
      have eq : T p x = h := by omega
      rw [← eq] at e
      have ae : a x = x := (div_eq_one_iff_eq hx.ne').mp (by linarith)
      rw [ae, eq] at least
      exact least
    · intro l
      have eq : T p x = h := l.1.2
      rw [eq] at least
      have ae : a x = x := least.unique l
      rw [ae, div_self hx.ne', eq]
      ring
