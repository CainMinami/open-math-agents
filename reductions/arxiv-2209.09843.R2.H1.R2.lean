import OMAReductions.R_arxiv_2209_09843_R2

-- Credit: @djinyus
-- Source: https://arxiv.org/abs/2209.09843, Conjecture 1.2
-- Reduction of @ordinarybob's one-exceptional-coefficient step.

namespace OMA.R_arxiv_2209_09843_R2_H1_R2

open Finset

/-- Pair an extreme left exponent with the corresponding extreme hole.
A second representation must use an ordinary right exponent, hence i.
This forces a forbidden difference for every ordinary left exponent. -/
theorem corner {L B H : Finset ℕ} {i a h : ℕ} (ha : a ∈ L) (hh : h ∈ H)
    (sub : H ⊆ B)
    (unique : ∀ x ∈ L, ∀ b ∈ B, (∀ u ∈ L, ∀ v ∈ B, u + v = x + b → u = x) ↔
      x ≠ i ∧ b ∉ H)
    (extreme : ((∀ x ∈ L, a ≤ x) ∧ (∀ b ∈ H, h ≤ b)) ∨
      ((∀ x ∈ L, x ≤ a) ∧ (∀ b ∈ H, b ≤ h))) :
    a ≠ i ∧ ∀ x ∈ L, ∀ y ∈ L, y ≠ i → y + a ≠ x + i := by
  have hn : ¬ (∀ u ∈ L, ∀ v ∈ B, u + v = a + h → u = a) :=
    fun e => ((unique a ha h (sub hh)).mp e).2 hh
  push Not at hn
  obtain ⟨u, hu, v, hv, eq, ne⟩ := hn
  have ordinary : v ∉ H := by
    intro bad
    rcases extreme with ⟨f,g⟩ | ⟨f,g⟩ <;> specialize f u hu <;> specialize g v bad <;> omega
  have ui : u = i := by
    by_contra un
    exact ne (((unique u hu v hv).mpr ⟨un, ordinary⟩ a ha h (sub hh) eq.symm).symm)
  refine ⟨by omega, ?_⟩
  intro x hx y hy yi e
  have xy := (unique y hy v hv).mpr ⟨yi, ordinary⟩ x hx h (sub hh) (by omega)
  omega

/-- Rotate L minus its maximum by i-l modulo u-l. No rotated point
can lie in the ordinary part of the half-open interval. Crucially the
domain of the rotation still includes i, giving a strict estimate. -/
theorem packing {L : Finset ℕ} {l u i : ℕ} (hu : u ∈ L) (hi : i ∈ L)
    (li : l < i) (iu : i < u) (bounds : ∀ x ∈ L, l ≤ x ∧ x ≤ u)
    (avoid : ∀ x ∈ L, ∀ y ∈ L, y ≠ i → y + l ≠ x + i ∧ y + u ≠ x + i) :
    2 * L.card < u - l + 4 := by
  let T := L.erase u
  let f := fun x : ℕ => if x + i < u + l then x + i - l else x + i - u
  have rangeT : ∀ x ∈ T, l ≤ x ∧ x < u := by
    intro x hx
    obtain ⟨hne, hx'⟩ := mem_erase.mp hx
    have := bounds x hx'
    omega
  have inj : Set.InjOn f (T : Set ℕ) := by
    intro x hx y hy h
    have := rangeT x hx
    have := rangeT y hy
    dsimp [f] at h
    split_ifs at h <;> omega
  have dis : Disjoint (T.erase i) (T.image f) := by
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    obtain ⟨hne, hf⟩ := mem_erase.mp hy
    have bad := avoid x (mem_of_mem_erase hx) (f x) (mem_of_mem_erase hf) hne
    have := rangeT x hx
    dsimp [f] at bad
    split_ifs at bad <;> omega
  have sub : T.erase i ∪ T.image f ⊆ Ico l u := by
    intro x hx
    rw [mem_Ico]
    rcases mem_union.mp hx with h|h
    · exact rangeT x (mem_of_mem_erase h)
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      have := rangeT y hy
      dsimp [f]
      split <;> omega
  have ic : i ∈ T := mem_erase.mpr ⟨iu.ne,hi⟩
  have size := card_le_card sub
  rw [card_union_of_disjoint dis, card_image_of_injOn inj, Nat.card_Ico,
    card_erase_of_mem ic] at size
  have count : T.card = L.card - 1 := card_erase_of_mem hu
  omega

/-- The trinomial case, with the collision constraints retained. -/
def H1 : Prop :=
  ∀ (left right holes : Finset ℕ) (i : ℕ), i ∈ left → holes ⊆ right → 2 ≤ holes.card →
    (∀ a ∈ left, ∀ b ∈ right, (∀ u ∈ left, ∀ v ∈ right, u + v = a + b → u = a) ↔ a ≠ i ∧ b ∉ holes) →
    ∀ l u : ℕ, l ∈ left → u ∈ left → l < i → i < u →
    (∀ x ∈ left, l ≤ x ∧ x ≤ u) →
    (∀ x ∈ left, ∀ y ∈ left, y ≠ i → y + l ≠ x + i ∧ y + u ≠ x + i) →
    2 * left.card < u - l + 4 →
    (∀ x ∈ left, x = l ∨ x = i ∨ x = u) →
    ∀ t : ℝ, 0 < t → t < 1 → ∀ weight : ℕ → ℝ,
    (∀ b ∈ right, (b ∈ holes → 0 < weight b ∧ weight b < 1) ∧ (b ∉ holes → weight b = 1)) →
    ¬ ∀ a ∈ left, ∀ b ∈ right,
      ∑ pair ∈ (antidiagonal (a + b)).filter (fun z => z.1 ∈ left ∧ z.2 ∈ right),
        (if pair.1 = i then t else 1) * weight pair.2 = 1

/-- Larger supports subject to the strict packing and difference bounds. -/
def H2 : Prop :=
  ∀ (left right holes : Finset ℕ) (i : ℕ), i ∈ left → holes ⊆ right → 2 ≤ holes.card →
    (∀ a ∈ left, ∀ b ∈ right, (∀ u ∈ left, ∀ v ∈ right, u + v = a + b → u = a) ↔ a ≠ i ∧ b ∉ holes) →
    ∀ l u : ℕ, l ∈ left → u ∈ left → l < i → i < u →
    (∀ x ∈ left, l ≤ x ∧ x ≤ u) →
    (∀ x ∈ left, ∀ y ∈ left, y ≠ i → y + l ≠ x + i ∧ y + u ≠ x + i) →
    2 * left.card < u - l + 4 →
    (∃ x ∈ left, x ≠ l ∧ x ≠ i ∧ x ≠ u) →
    ∀ t : ℝ, 0 < t → t < 1 → ∀ weight : ℕ → ℝ,
    (∀ b ∈ right, (b ∈ holes → 0 < weight b ∧ weight b < 1) ∧ (b ∉ holes → weight b = 1)) →
    ¬ ∀ a ∈ left, ∀ b ∈ right,
      ∑ pair ∈ (antidiagonal (a + b)).filter (fun z => z.1 ∈ left ∧ z.2 ∈ right),
        (if pair.1 = i then t else 1) * weight pair.2 = 1

theorem main : H1 → H2 → OMA.R_arxiv_2209_09843_R2.H1 := by
  intro small large L B H i hi sub size unique
  have nL : L.Nonempty := ⟨i,hi⟩
  have nH : H.Nonempty := card_pos.mp (by omega)
  let l := L.min' nL
  let u := L.max' nL
  have hl : l ∈ L := min'_mem L nL
  have hu : u ∈ L := max'_mem L nL
  have low : ∀ x ∈ L, l ≤ x := fun x hx => min'_le L x hx
  have high : ∀ x ∈ L, x ≤ u := fun x hx => le_max' L x hx
  obtain ⟨nl, al⟩ := corner hl (min'_mem H nH) sub unique
    (.inl ⟨low, fun b hb => min'_le H b hb⟩)
  obtain ⟨nu, au⟩ := corner hu (max'_mem H nH) sub unique
    (.inr ⟨high, fun b hb => le_max' H b hb⟩)
  have li := lt_of_le_of_ne (low i hi) nl
  have iu := lt_of_le_of_ne (high i hi) nu.symm
  have bounds : ∀ x ∈ L, l ≤ x ∧ x ≤ u := fun x hx => ⟨low x hx, high x hx⟩
  have avoid : ∀ x ∈ L, ∀ y ∈ L, y ≠ i → y + l ≠ x + i ∧ y + u ≠ x + i :=
    fun x hx y hy ne => ⟨al x hx y hy ne, au x hx y hy ne⟩
  have pack := packing hu hi li iu bounds avoid
  by_cases tri : ∀ x ∈ L, x = l ∨ x = i ∨ x = u
  · exact small L B H i hi sub size unique l u hl hu li iu bounds avoid pack tri
  · push Not at tri
    exact large L B H i hi sub size unique l u hl hu li iu bounds avoid pack tri

end OMA.R_arxiv_2209_09843_R2_H1_R2
