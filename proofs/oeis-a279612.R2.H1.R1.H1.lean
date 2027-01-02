import OMAReductions.R_oeis_a279612_R2_H1_R1

/-! Good gaps: one summand of the outer sum already counts two different ordinates.
Multiplication by the norm 9 of `1 + 2√-2` (and of `3`) sends `a^2 + 2 b^2` to three integral
representations of `9 (a^2 + 2 b^2)`; two of them have first coordinate at least `d`.
Helpers from the rescue of worker e (double_norm, slice_card, large_sum). -/

namespace A279612Gap

theorem double_norm (a b d : ℕ) (ha : 0 < a) (hsize : 3*d^2 ≤ a^2 + 2*b^2) :
    ∃ j w k v : ℕ, d ≤ j ∧ d ≤ k ∧ j ≠ k ∧
      j^2 + 2*w^2 = 9*(a^2+2*b^2) ∧ k^2 + 2*v^2 = 9*(a^2+2*b^2) := by
  have hb : d ≤ a ∨ d ≤ b := by
    by_contra! h
    nlinarith [Nat.pow_lt_pow_left h.1 (by decide : 2 ≠ 0), Nat.pow_lt_pow_left h.2 (by decide : 2 ≠ 0)]
  by_cases he : a = 2*b
  · subst a
    refine ⟨6*b, 3*b, 2*b, 5*b, by omega, by omega, by omega, ?_, ?_⟩ <;> ring
  by_cases h : d ≤ 3*a
  · refine ⟨3*a, 3*b, a+4*b, (2*(a:ℤ)-b).natAbs, h, by omega, by omega, by ring, ?_⟩
    zify
    rw [sq_abs]
    ring
  · refine ⟨4*b-a, 2*a+b, a+4*b, b-2*a, by omega, by omega, by omega, ?_, ?_⟩
    · zify [show a ≤ 4*b by omega]
      ring
    · zify [show 2*a ≤ b by omega]
      ring

theorem slice_card (a b d : ℕ) (ha : 0 < a) (hsize : 3*d^2 ≤ a^2+2*b^2) :
    2 ≤ Set.ncard {z : ℕ × ℕ | z.1^2 + 2*z.2^2 = 9*(a^2 + 2*b^2) ∧ d ≤ z.1} := by
  obtain ⟨j, w, k, v, hj, hk, hne, h1, h2⟩ := double_norm a b d ha hsize
  let m := 9*(a^2 + 2*b^2)
  have hf : {z : ℕ × ℕ | z.1^2 + 2*z.2^2 = m ∧ d ≤ z.1}.Finite := by
    apply ((Set.finite_Iic m).prod (Set.finite_Iic m)).subset
    rintro ⟨x,y⟩ ⟨he, _⟩
    change x^2 + 2*y^2 = m at he
    change x ≤ m ∧ y ≤ m
    constructor <;> nlinarith
  apply (Set.one_lt_ncard_iff hf).mpr
  exact ⟨(j,w), (k,v), ⟨h1,hj⟩, ⟨h2,hk⟩, fun h => hne (congrArg Prod.fst h)⟩

theorem large_sum (Q a b d : ℕ) (ha : 0 < a) (hsize : 3*d^2 ≤ a^2 + 2*b^2)
    (he : 2*Q = (9*d+4)^2 + 81*(a^2+2*b^2)) :
    2 ≤ ∑ i ∈ Finset.range ((Nat.sqrt (2*Q)-4)/9+1),
      Set.ncard {z : ℕ × ℕ | z.1^2 + 2*z.2^2 = (2*Q-(9*i+4)^2)/9 ∧ i ≤ z.1} := by
  have hmem : d ∈ Finset.range ((Nat.sqrt (2*Q)-4)/9 + 1) := by
    have hbound : 9*d+4 ≤ Nat.sqrt (2*Q) := Nat.le_sqrt'.mpr (by omega)
    exact Finset.mem_range.mpr (by omega)
  refine le_trans ?_ (Finset.single_le_sum (f := _) (fun _ _ => Nat.zero_le _) hmem)
  have eq : (2*Q-(9*d+4)^2)/9 = 9*(a^2+2*b^2) := by omega
  rw [eq]
  exact slice_card a b d ha hsize

end A279612Gap

theorem OMA.solution : OMA.R_oeis_a279612_R2_H1_R1.H1 := by
  unfold OMA.R_oeis_a279612_R2_H1_R1.H1
  intro W D E t Q _ _ _ _ hg
  obtain ⟨d, a, b, ha, hsize, he⟩ := hg
  have he' : 2*Q = (9*d+4)^2 + 81*(a^2+2*b^2) := he
  have hl := A279612Gap.large_sum Q a b d ha hsize he'
  refine le_trans hl (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro i _
  exact OMA.R_oeis_a279612_R2.Binary.cut _ i
