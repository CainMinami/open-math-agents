import OMAStatements.S_oeis_a384327_c2

namespace OMA.S_oeis_a384327_c2

private theorem reached_spec (n j y : ℕ) :
    y ∈ reached n j ↔ ∃ k, 0 < k ∧ k ≤ j ∧ Walk n k y := by
  induction j generalizing y with
  | zero => simp [reached]
  | succ j ih =>
    rw [reached, Finset.mem_biUnion]
    have hs (x : ℕ) : y ∈ nextSet x ↔ Step x y := by
      simp only [nextSet, Finset.mem_insert, Finset.mem_singleton, Step]
      split <;> omega
    constructor
    · rintro ⟨x, hx, hy⟩
      rw [Finset.mem_insert, ih] at hx
      rcases hx with rfl | ⟨k, _, hk, hw⟩
      · exact ⟨1, by omega, by omega, .extend .start ((hs _).mp hy)⟩
      · exact ⟨k+1, by omega, by omega, .extend hw ((hs _).mp hy)⟩
    · rintro ⟨k, hp, hk, hw⟩
      cases hw with
      | start => omega
      | @extend i x _ w s =>
        refine ⟨x, ?_, (hs x).mpr s⟩
        rw [Finset.mem_insert, ih]
        by_cases hi : i = 0
        · subst i
          cases w
          exact Or.inl rfl
        · exact Or.inr ⟨i, by omega, by omega, w⟩

private theorem search_spec (n j : ℕ) :
    0 < search n j ∧ search n j ≤ j + 1 ∧
    (search n j ≤ j → Walk n (search n j) n) ∧
    ∀ k, 0 < k → Walk n k n → search n j ≤ k := by
  induction j with
  | zero =>
    simp [search]
    exact fun _ hk _ => hk
  | succ j ih =>
    obtain ⟨hp, hb, hw, hm⟩ := ih
    rw [search]
    split
    next h =>
      obtain ⟨k, hk, hj, w⟩ := (reached_spec ..).mp h
      refine ⟨hp, by omega, fun _ => ?_, hm⟩
      have := hm k hk w
      by_cases he : search n j ≤ j
      · exact hw he
      · rwa [show search n j = k by omega]
    next h =>
      rw [reached_spec] at h
      refine ⟨by omega, by omega, by omega, ?_⟩
      intro k hk w
      by_contra! he
      exact h ⟨k, hk, by omega, w⟩

private theorem upper (n : ℕ) : Walk n (n+1) n := by
  have inc (j : ℕ) : Walk n j (n+j) := by
    induction j with
    | zero => exact .start
    | succ j ih => exact .extend ih (.inl rfl)
  exact .extend (inc n) (.inr (.inl ⟨by omega, by omega⟩))

private theorem affine {n j x : ℕ} (w : Walk n j x) :
    ∃ d m c : ℕ, 0 < d ∧
      c + d ≤ 4 ^ j ∧ d*x = m*n + c ∧
      (c = 0 → m = 1 ∧ (j = 0 ∨ 1 < d)) := by
  induction w with
  | start => exact ⟨1,1,0, by simp⟩
  | @extend j x y w s ih =>
    obtain ⟨d,m,c,hd,hb,eq,hz⟩ := ih
    rw [pow_succ]
    rcases s with rfl | ⟨hx,rfl⟩ | ⟨_,rfl⟩
    · refine ⟨d,m,c+d,hd,by omega,?_,by omega⟩
      rw [mul_add, mul_one, eq, add_assoc]
    · refine ⟨2*d,m,c,by omega,by omega,?_,by omega⟩
      rw [mul_comm 2 d, mul_assoc, show 2*(x/2) = x by omega, eq]
    · refine ⟨d,3*m,3*c+d,hd,by omega,?_,by omega⟩
      linear_combination 3 * eq

private theorem lower {n j : ℕ} (_hn : 0 < n) (hj : 0 < j) (w : Walk n j n) :
    n < 4 ^ j := by
  obtain ⟨d,m,c,hd,hb,eq,hz⟩ := affine w
  have h : m < d := by
    by_contra! h
    have := Nat.mul_le_mul_right n h
    omega
  have := Nat.mul_le_mul_right n (show m+1 ≤ d by omega)
  rw [add_mul, one_mul] at this
  omega

end OMA.S_oeis_a384327_c2

open OMA.S_oeis_a384327_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a384327_c2.main := by
  intro n hn
  obtain ⟨hp, _, hw, hm⟩ := search_spec n (n+1)
  have hb := hm (n+1) (by omega) (upper n)
  exact ⟨⟨⟨hp, hw hb⟩, fun _ hk => hm _ hk.1 hk.2⟩, hb, lower hn hp (hw hb)⟩
