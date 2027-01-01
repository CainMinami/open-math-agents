import OMAStatements.S_mo_383052_c2

open Cardinal Set

private theorem sizeSpace (I : Type) (hi : ℵ₀ ≤ #I) :
    #(I → ℝ) = 2 ^ #I := by
  rw [mk_arrow, lift_id, lift_id, mk_real, continuum, ← power_mul, aleph0_mul_eq hi]

private theorem partitionSmall (E : Type) (κ : Cardinal.{0}) (hk : ℵ₀ ≤ κ)
    (he : #E = Order.succ κ) :
    ∃ R : E → E → Prop, (∀ x, #{y | R x y} ≤ κ) ∧ (∀ y, #{x | ¬ R x y} ≤ κ) := by
  obtain ⟨lo, wo, h⟩ := exists_ord_eq_type_lt E
  have small (x : E) : #(Iio x) ≤ κ := by
    have hx := Cardinal.mk_Iio_lt x h
    rw [he, Order.lt_succ_iff] at hx
    exact hx
  refine ⟨fun x y => y < x, small, fun y => ?_⟩
  calc
    _ ≤ #(insert y (Iio y) : Set E) := mk_le_mk_of_subset (by
      intro x hx
      exact (le_of_not_gt hx).eq_or_lt)
    _ ≤ #(Iio y) + 1 := mk_insert_le
    _ ≤ κ + 1 := add_le_add_left (small y) _
    _ = κ := Cardinal.add_one_eq hk

private theorem bound (E : Type) (κ : Cardinal.{0}) (hk : ℵ₀ ≤ κ)
    (R : E → E → Prop) (hr : ∀ x, #{y | R x y} ≤ κ)
    (hb : ∀ y, #{x | ¬ R x y} ≤ κ) : #E ≤ Order.succ κ := by
  by_contra! h
  obtain ⟨s, hs⟩ := le_mk_iff_exists_set.mp h.le
  let f : s → Set E := fun x => {y | R x y}
  have cover : (univ : Set E) ⊆ ⋃ x, f x := by
    intro y _
    by_contra hy
    have sub : s ⊆ {x | ¬ R x y} := fun x hx hxy =>
      hy (mem_iUnion.mpr ⟨⟨x, hx⟩, hxy⟩)
    exact (Order.lt_succ κ).not_ge (hs ▸ (mk_le_mk_of_subset sub).trans (hb y) : Order.succ κ ≤ κ)
  apply h.not_ge
  calc
    #E = #(univ : Set E) := mk_univ.symm
    _ ≤ #(⋃ x, f x) := mk_le_mk_of_subset cover
    _ ≤ #s * ⨆ x, #(f x) := mk_iUnion_le f
    _ ≤ Order.succ κ * Order.succ κ :=
      mul_le_mul' hs.le (ciSup_le' fun x => (hr x.val).trans (Order.lt_succ κ).le)
    _ = _ := Cardinal.mul_eq_self (hk.trans (Order.lt_succ κ).le)

theorem OMA.solution : type_of% @OMA.S_mo_383052_c2.main := by
  constructor
  · intro g I hi
    obtain ⟨R, hr, hb⟩ := partitionSmall (I → ℝ) (#I) hi ((sizeSpace I hi).trans (g _ hi))
    let red : Set ((I → ℝ) × (I → ℝ)) :=
      {p | R (fun i => (p.1 i + p.2 i) / 2) (fun i => (p.1 i - p.2 i) / 2)}
    have mem (x y : I → ℝ) : (x + y, x - y) ∈ red ↔ R x y := by
      change R (fun i => (x i + y i + (x i - y i)) / 2)
        (fun i => (x i + y i - (x i - y i)) / 2) ↔ _
      rw [show (fun i => (x i + y i + (x i - y i)) / 2) = x by funext i; ring,
          show (fun i => (x i + y i - (x i - y i)) / 2) = y by funext i; ring]
    exact ⟨red, by simpa only [mem] using hr, by simpa only [mem] using hb⟩
  · intro gaux κ hk
    have hi : ℵ₀ ≤ #κ.out := by rwa [mk_out]
    obtain ⟨red, hr, hb⟩ := gaux κ.out hi
    have b := bound (κ.out → ℝ) (#κ.out) hi (fun x y => (x + y, x - y) ∈ red) hr hb
    rw [sizeSpace _ hi, mk_out] at b
    exact le_antisymm b (Order.succ_le_iff.mpr (Cardinal.cantor κ))
