import OMAStatements.S_mo_416532_c2

open OMA.S_mo_416532_c2

theorem OMA.solution : type_of% @OMA.S_mo_416532_c2.main := by
  intro a b r hr
  let c := Real.sqrt 3 / 2
  have hc : 0 < c := by unfold c; positivity
  let cols := Finset.Icc ⌈(a-r)/c⌉ ⌊(a+r)/c⌋ ×ˢ (Finset.univ : Finset Bool)
  let rows := fun i : ℤ × Bool => Finset.Icc
    ⌈(b - y i - spanY a r i.1) / 3⌉ ⌊(b - y i + spanY a r i.1) / 3⌋
  have col (i : ℤ × Bool) : i ∈ cols ↔ (x i.1 - a)^2 ≤ r^2 := by
    simp only [cols, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_Icc,
      Int.ceil_le, Int.le_floor, div_le_iff₀ hc, le_div_iff₀ hc,
      sq_le_sq, abs_of_nonneg hr, abs_le]
    change _ ↔ -r ≤ c * (i.1 : ℝ) - a ∧ c * (i.1 : ℝ) - a ≤ r
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  have row (i : ℤ × Bool) (m : ℤ) (hi : i ∈ cols) :
      m ∈ rows i ↔ (x i.1 - a)^2 + (3 * (m : ℝ) + y i - b)^2 ≤ r^2 := by
    have h := sub_nonneg.mpr ((col i).mp hi)
    rw [← le_sub_iff_add_le', ← Real.sq_sqrt h, sq_le_sq,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_le]
    simp only [rows, Finset.mem_Icc, Int.ceil_le, Int.le_floor, spanY,
      div_le_iff₀ (by norm_num : (0:ℝ) < 3), le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
  let s := cols.biUnion fun i => (rows i).image fun m => (i,m)
  have he : {p : (ℤ × Bool) × ℤ |
      (x p.1.1 - a)^2 + (3 * (p.2 : ℝ) + y p.1 - b)^2 ≤ r^2} = ↑s := by
    ext ⟨i,m⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, s, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · intro h
      have hi := (col i).mpr (le_trans (le_add_of_nonneg_right (sq_nonneg _)) h)
      exact ⟨i, hi, m, (row i m hi).mpr h, rfl⟩
    · rintro ⟨j,hj,k,hk,e⟩
      cases e
      exact (row i m hj).mp hk
  rw [he, Set.ncard_coe_finset]
  unfold s
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    simp only [rows, Int.card_Icc]
    congr 1
    omega
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨k,_,e⟩ := Finset.mem_image.mp hq
    exact hij (Prod.mk.inj e).1.symm
