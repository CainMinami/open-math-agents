import OMAStatements.S_arxiv_1803_02492_c2

namespace OMA.S_arxiv_1803_02492_c2.Proof

open OMA.S_arxiv_1803_02492_c2

private lemma two_mul_add_two_pos (n : ℕ) : 0 < 2 * n + 2 := by omega

private lemma val_add_nat_mod (n : ℕ) (a : ZMod (2 * n + 2)) (d : ℕ) (hd : d < 2 * n + 2) :
    ((a + (d : ZMod (2 * n + 2))) - a).val = d := by
  have : (a + (d : ZMod (2 * n + 2))) - a = (d : ZMod (2 * n + 2)) := by ring
  rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt hd]

private lemma eq_add_off (n : ℕ) (a x : ZMod (2 * n + 2)) :
    a + ((x - a).val : ZMod (2 * n + 2)) = x := by
  rw [ZMod.natCast_zmod_val]; ring

private lemma sub_val_from_off (n : ℕ) (a x y : ZMod (2 * n + 2)) :
    (x - y).val =
      if (y - a).val ≤ (x - a).val
      then (x - a).val - (y - a).val
      else 2 * n + 2 + (x - a).val - (y - a).val := by
  have hlt_x : (x - a).val < 2 * n + 2 := ZMod.val_lt _
  have hlt_y : (y - a).val < 2 * n + 2 := ZMod.val_lt _
  have hsub : x - y = (x - a) - (y - a) := by ring
  rw [hsub]
  by_cases hle : (y - a).val ≤ (x - a).val
  · rw [if_pos hle]
    have hcast : ((x - a) - (y - a)) = (((x - a).val - (y - a).val : ℕ) : ZMod (2 * n + 2)) := by
      rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg hle]
    have hcast : ((x - a) - (y - a)) =
        (((2 * n + 2 + (x - a).val - (y - a).val : ℕ) : ZMod (2 * n + 2))) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma antipode_invol (n : ℕ) (x : ZMod (2 * n + 2)) :
    antipode n (antipode n x) = x := by
  unfold antipode
  have h2 : ((n + 1 : ℕ) : ZMod (2 * n + 2)) + ((n + 1 : ℕ) : ZMod (2 * n + 2)) = 0 := by
    rw [← Nat.cast_add, show n + 1 + (n + 1) = 2 * n + 2 by omega, ZMod.natCast_self]
  calc x + ↑(n + 1) + ↑(n + 1) = x + (↑(n + 1) + ↑(n + 1)) := add_assoc _ _ _
    _ = x := by rw [h2, add_zero]

private lemma antipode_ne (n : ℕ) (x : ZMod (2 * n + 2)) : antipode n x ≠ x := by
  intro h
  have : (antipode n x - x).val = 0 := by rw [h, sub_self, ZMod.val_zero]
  rw [show antipode n x - x = ((n + 1 : ℕ) : ZMod (2 * n + 2)) by unfold antipode; ring,
    ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at this
  omega

private lemma off_antipode (n : ℕ) (a x : ZMod (2 * n + 2)) :
    (antipode n x - a).val =
      if (x - a).val < n + 1 then (x - a).val + (n + 1) else (x - a).val - (n + 1) := by
  have hlt : (x - a).val < 2 * n + 2 := ZMod.val_lt _
  have hEq : antipode n x - a = (x - a) + ((n + 1 : ℕ) : ZMod (2 * n + 2)) := by
    unfold antipode; ring
  rw [hEq]
  by_cases h : (x - a).val < n + 1
  · rw [if_pos h]
    have hc : (x - a) + ((n + 1 : ℕ) : ZMod (2 * n + 2)) =
        (((x - a).val + (n + 1) : ℕ) : ZMod (2 * n + 2)) := by
      calc (x - a) + ((n + 1 : ℕ) : ZMod (2 * n + 2))
          = ((x - a).val : ZMod (2 * n + 2)) + ((n + 1 : ℕ) : ZMod (2 * n + 2)) := by
              rw [ZMod.natCast_zmod_val]
        _ = (((x - a).val + (n + 1) : ℕ) : ZMod (2 * n + 2)) := (Nat.cast_add _ _).symm
    rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg h]
    have hc : (x - a) + ((n + 1 : ℕ) : ZMod (2 * n + 2)) =
        (((x - a).val - (n + 1) : ℕ) : ZMod (2 * n + 2)) := by
      have h0 : ((2 * n + 2 : ℕ) : ZMod (2 * n + 2)) = 0 := ZMod.natCast_self _
      have heq : (x - a).val + (n + 1) = (x - a).val - (n + 1) + (2 * n + 2) := by omega
      calc (x - a) + ↑(n + 1)
          = ↑(x - a).val + ↑(n + 1) := by rw [ZMod.natCast_zmod_val]
        _ = ↑((x - a).val + (n + 1)) := (Nat.cast_add _ _).symm
        _ = ↑((x - a).val - (n + 1)) + ↑(2 * n + 2) := by rw [heq, Nat.cast_add]
        _ = ↑((x - a).val - (n + 1)) := by rw [h0, add_zero]
    rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma mem_halfDisk_iff (n : ℕ) (i x : ZMod (2 * n + 2)) :
    x ∈ halfDisk n i ↔ (x - i).val ≤ n + 1 := by
  simp [halfDisk]

private lemma subset_halfDisk_of_quad (n : ℕ) (a : ZMod (2 * n + 2))
    (v₁ v₂ v₃ : ℕ) (h1 : v₁ ≤ n + 1) (h2 : v₂ ≤ n + 1) (h3 : v₃ ≤ n + 1) :
    ({a, a + (v₁ : ZMod (2 * n + 2)), a + (v₂ : ZMod (2 * n + 2)),
      a + (v₃ : ZMod (2 * n + 2))} : Finset (ZMod (2 * n + 2))) ⊆ halfDisk n a := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rw [mem_halfDisk_iff]
  rcases hx with rfl | rfl | rfl | rfl
  · simp
  · rw [val_add_nat_mod n a v₁ (by omega)]; exact h1
  · rw [val_add_nat_mod n a v₂ (by omega)]; exact h2
  · rw [val_add_nat_mod n a v₃ (by omega)]; exact h3

/-- If `S ⊆ halfDisk n i` and `S` is nonempty, then `S ⊆ halfDisk n a` for some `a ∈ S`. -/
private lemma exists_start_in_mem (n : ℕ) (S : Finset (ZMod (2 * n + 2)))
    (hne : S.Nonempty) (hsub : ∃ i, S ⊆ halfDisk n i) :
    ∃ a ∈ S, S ⊆ halfDisk n a := by
  obtain ⟨i, hi⟩ := hsub
  let vals := S.image fun x => (x - i).val
  have hvne : vals.Nonempty := hne.image _
  let m := vals.min' hvne
  obtain ⟨a, haS, ham⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvne)
  refine ⟨a, haS, fun x hxS => ?_⟩
  rw [mem_halfDisk_iff]
  have hle : (a - i).val ≤ (x - i).val := by
    rw [ham]; exact Finset.min'_le vals _ (Finset.mem_image_of_mem _ hxS)
  have hxi : (x - i).val ≤ n + 1 := (mem_halfDisk_iff n i x).mp (hi hxS)
  rw [sub_val_from_off n i x a, if_pos hle]; omega

/-- Uniqueness of the starting vertex `a ∈ S` with `S ⊆ halfDisk n a` when `|S| ≥ 3`. -/
private lemma start_unique (n : ℕ) (S : Finset (ZMod (2 * n + 2))) (hcard : 3 ≤ S.card)
    {a₁ a₂ : ZMod (2 * n + 2)} (h1 : a₁ ∈ S) (h2 : a₂ ∈ S)
    (hs1 : S ⊆ halfDisk n a₁) (hs2 : S ⊆ halfDisk n a₂) : a₁ = a₂ := by
  by_contra hne
  have hd1 : (a₂ - a₁).val ≤ n + 1 := (mem_halfDisk_iff n a₁ a₂).mp (hs1 h2)
  have hd2 : (a₁ - a₂).val ≤ n + 1 := (mem_halfDisk_iff n a₂ a₁).mp (hs2 h1)
  have hpos : 0 < (a₂ - a₁).val := Nat.pos_of_ne_zero fun h =>
    hne (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h)).symm
  have hrel := sub_val_from_off n a₁ a₁ a₂
  rw [sub_self, ZMod.val_zero, if_neg (by omega)] at hrel
  have heq : (a₂ - a₁).val = n + 1 := by omega
  have hsub : S ⊆ {a₁, a₂} := by
    intro x hx
    have hx1 : (x - a₁).val ≤ n + 1 := (mem_halfDisk_iff n a₁ x).mp (hs1 hx)
    have hx2 : (x - a₂).val ≤ n + 1 := (mem_halfDisk_iff n a₂ x).mp (hs2 hx)
    have hr := sub_val_from_off n a₁ x a₂
    rw [heq] at hr
    by_cases hle : n + 1 ≤ (x - a₁).val
    · rw [if_pos hle] at hr
      have : (x - a₁).val = n + 1 := by omega
      have hxa : x = a₂ := by rw [← eq_add_off n a₁ x, this, ← heq, eq_add_off]
      simp [hxa]
    · rw [if_neg hle] at hr
      have : (x - a₁).val = 0 := by omega
      have hxa : x = a₁ := sub_eq_zero.mp ((ZMod.val_eq_zero _).mp this)
      simp [hxa]
  have := Finset.card_le_card hsub
  have := Finset.card_le_two (a := a₁) (b := a₂)
  omega

/-- Sort any 3 distinct natural numbers in strictly increasing order. -/
private lemma sort_three {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x y z : ℕ, x < y ∧ y < z ∧ ({a, b, c} : Finset ℕ) = {x, y, z} := by
  rcases lt_or_gt_of_ne hab with h1 | h1
  · rcases lt_or_gt_of_ne hbc with h2 | h2
    · exact ⟨a, b, c, h1, h2, rfl⟩
    · rcases lt_or_gt_of_ne hac with h3 | h3
      · refine ⟨a, c, b, h3, h2, ?_⟩; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl) <;> simp)
      · refine ⟨c, a, b, h3, h1, ?_⟩; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl) <;> simp)
  · rcases lt_or_gt_of_ne hac with h2 | h2
    · refine ⟨b, a, c, h1, h2, ?_⟩; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl) <;> simp)
    · rcases lt_or_gt_of_ne hbc with h3 | h3
      · refine ⟨b, c, a, h3, h2, ?_⟩; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl) <;> simp)
      · refine ⟨c, b, a, h3, h1, ?_⟩; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl) <;> simp)

/-- Any 4-element subset `S` containing `a` writes as `{a, a+u₁, a+u₂, a+u₃}` with
`0 < u₁ < u₂ < u₃ < 2n+2`. -/
private lemma quad_sorted_from (n : ℕ) (S : Finset (ZMod (2 * n + 2))) (hcard : S.card = 4)
    {a : ZMod (2 * n + 2)} (ha : a ∈ S) :
    ∃ u₁ u₂ u₃ : ℕ, 0 < u₁ ∧ u₁ < u₂ ∧ u₂ < u₃ ∧ u₃ < 2 * n + 2 ∧
      S = {a, a + (u₁ : ZMod (2 * n + 2)), a + (u₂ : ZMod (2 * n + 2)),
        a + (u₃ : ZMod (2 * n + 2))} := by
  have hrest : (S.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hcard]
  obtain ⟨p, q, r, hpq, hpr, hqr, hEq⟩ := Finset.card_eq_three.mp hrest
  have hne_a : ∀ x ∈ S.erase a, (x - a).val ≠ 0 := fun x hx h0 =>
    (Finset.mem_erase.mp hx).1 (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0))
  have hinj : ∀ x y : ZMod (2 * n + 2), (x - a).val = (y - a).val → x = y := fun x y h => by
    rw [← eq_add_off n a x, ← eq_add_off n a y, h]
  have hp : p ∈ S.erase a := by rw [hEq]; simp
  have hq : q ∈ S.erase a := by rw [hEq]; simp
  have hr : r ∈ S.erase a := by rw [hEq]; simp
  obtain ⟨u₁, u₂, u₃, h12, h23, hset⟩ := sort_three
    (fun h => hpq (hinj p q h)) (fun h => hpr (hinj p r h)) (fun h => hqr (hinj q r h))
  have hmem : ∀ u, u ∈ ({u₁, u₂, u₃} : Finset ℕ) → 0 < u ∧ u < 2 * n + 2 := by
    intro u hu; rw [← hset] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨Nat.pos_of_ne_zero (hne_a p hp), ZMod.val_lt _⟩
    · exact ⟨Nat.pos_of_ne_zero (hne_a q hq), ZMod.val_lt _⟩
    · exact ⟨Nat.pos_of_ne_zero (hne_a r hr), ZMod.val_lt _⟩
  refine ⟨u₁, u₂, u₃, (hmem u₁ (by simp)).1, h12, h23, (hmem u₃ (by simp)).2, ?_⟩
  ext x
  have hmemS : x ∈ S ↔ x = a ∨ x ∈ S.erase a := by
    by_cases hxa : x = a <;> simp [hxa, ha]
  rw [hmemS, hEq]
  have hiff : x = p ∨ x = q ∨ x = r ↔ (x - a).val ∈ ({(p - a).val, (q - a).val, (r - a).val} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
      fun h => by rcases h with h | h | h <;> [exact Or.inl (hinj _ _ h); exact Or.inr (Or.inl (hinj _ _ h)); exact Or.inr (Or.inr (hinj _ _ h))]⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [hiff, hset]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | h | h | h)
    · left; rfl
    · right; left; rw [← eq_add_off n a x, h]
    · right; right; left; rw [← eq_add_off n a x, h]
    · right; right; right; rw [← eq_add_off n a x, h]
  · rintro (rfl | rfl | rfl | rfl)
    · left; rfl
    · right; left; exact val_add_nat_mod n a u₁ (hmem u₁ (by simp)).2
    · right; right; left; exact val_add_nat_mod n a u₂ (hmem u₂ (by simp)).2
    · right; right; right; exact val_add_nat_mod n a u₃ (hmem u₃ (by simp)).2

/-- Characterize `IsSecondVertex` on a sorted quad `S = {a, a+v₁, a+v₂, a+v₃} ∈ Q₁`. -/
private lemma isSecondVertex_iff_of_sorted (n : ℕ) (a : ZMod (2 * n + 2))
    {v₁ v₂ v₃ : ℕ} (h0 : 0 < v₁) (h12 : v₁ < v₂) (h23 : v₂ < v₃) (h3 : v₃ ≤ n + 1) (b : ZMod (2 * n + 2)) :
    IsSecondVertex n
      ({a, a + (v₁ : ZMod (2 * n + 2)), a + (v₂ : ZMod (2 * n + 2)),
        a + (v₃ : ZMod (2 * n + 2))} : Finset (ZMod (2 * n + 2))) b ↔
    b = a + (v₁ : ZMod (2 * n + 2)) := by
  set S : Finset (ZMod (2 * n + 2)) := {a, a + ↑v₁, a + ↑v₂, a + ↑v₃}
  have hv1 : (a + ↑v₁ - a).val = v₁ := val_add_nat_mod n a v₁ (by omega)
  have hv2 : (a + ↑v₂ - a).val = v₂ := val_add_nat_mod n a v₂ (by omega)
  have hv3 : (a + ↑v₃ - a).val = v₃ := val_add_nat_mod n a v₃ (by omega)
  have hne01 : a ≠ a + ↑v₁ := fun h => by have := congrArg (fun x => (x - a).val) h; rw [sub_self, ZMod.val_zero, hv1] at this; omega
  have hne02 : a ≠ a + ↑v₂ := fun h => by have := congrArg (fun x => (x - a).val) h; rw [sub_self, ZMod.val_zero, hv2] at this; omega
  have hne03 : a ≠ a + ↑v₃ := fun h => by have := congrArg (fun x => (x - a).val) h; rw [sub_self, ZMod.val_zero, hv3] at this; omega
  have hne12 : a + ↑v₁ ≠ a + ↑v₂ := fun h => by have := congrArg (fun x => (x - a).val) h; rw [hv1, hv2] at this; omega
  have hne13 : a + ↑v₁ ≠ a + ↑v₃ := fun h => by have := congrArg (fun x => (x - a).val) h; rw [hv1, hv3] at this; omega
  have hne23 : a + ↑v₂ ≠ a + ↑v₃ := fun h => by have := congrArg (fun x => (x - a).val) h; rw [hv2, hv3] at this; omega
  have hcard : S.card = 4 := by
    simp [S, Finset.card_insert_of_notMem, hne01, hne02, hne03, hne12, hne13, hne23]
  have hsub : S ⊆ halfDisk n a := subset_halfDisk_of_quad n a v₁ v₂ v₃ (by omega) (by omega) h3
  have haS : a ∈ S := by simp [S]
  have hfilt1 : (S.filter fun x => (x - a).val < v₁) = {a} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, S, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hlt⟩
      · rfl
      · rw [hv1] at hlt; omega
      · rw [hv2] at hlt; omega
      · rw [hv3] at hlt; omega
    · rintro rfl; exact ⟨Or.inl rfl, by simp [h0]⟩
  constructor
  · rintro ⟨a', ha'S, hs', hbS, hbne, hfc⟩
    have haeq : a' = a := start_unique n S (by omega) ha'S haS hs' hsub
    rw [haeq] at hbne hfc
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hbS
    rcases hbS with rfl | rfl | rfl | rfl
    · exact absurd rfl hbne
    · rfl
    · have : ({a, a + ↑v₁} : Finset (ZMod (2 * n + 2))) ⊆ S.filter fun x => (x - a).val < (a + ↑v₂ - a).val := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        refine Finset.mem_filter.mpr ⟨by rcases hx with rfl | rfl <;> simp [S], ?_⟩
        rw [hv2]; rcases hx with rfl | rfl <;> [rw [sub_self, ZMod.val_zero]; rw [hv1]] <;> omega
      have hge := Finset.card_le_card this
      rw [Finset.card_pair hne01] at hge; omega
    · have : ({a, a + ↑v₁} : Finset (ZMod (2 * n + 2))) ⊆ S.filter fun x => (x - a).val < (a + ↑v₃ - a).val := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        refine Finset.mem_filter.mpr ⟨by rcases hx with rfl | rfl <;> simp [S], ?_⟩
        rw [hv3]; rcases hx with rfl | rfl <;> [rw [sub_self, ZMod.val_zero]; rw [hv1]] <;> omega
      have hge := Finset.card_le_card this
      rw [Finset.card_pair hne01] at hge; omega
  · rintro rfl
    refine ⟨a, haS, hsub, by simp [S], hne01.symm, ?_⟩
    rw [hv1, hfilt1, Finset.card_singleton]

/-- A 4-set `{a, a+u₁, a+u₂, a+u₃}` with `0 < u₁ < u₂ < u₃ < 2n+2` and all 4 cyclic gaps
strictly less than `n+1` does NOT lie in `Q₁ n`. -/
private lemma not_mem_Q1_of_gaps (n : ℕ) (a : ZMod (2 * n + 2))
    {u₁ u₂ u₃ : ℕ} (h0 : 0 < u₁) (h12 : u₁ < u₂) (h23 : u₂ < u₃) (h3 : u₃ < 2 * n + 2)
    (hg1 : u₁ < n + 1) (hg2 : u₂ - u₁ < n + 1) (hg3 : u₃ - u₂ < n + 1) (hg4 : 2 * n + 2 - u₃ < n + 1) :
    ({a, a + (u₁ : ZMod (2 * n + 2)), a + (u₂ : ZMod (2 * n + 2)),
      a + (u₃ : ZMod (2 * n + 2))} : Finset (ZMod (2 * n + 2))) ∉ Q₁ n := by
  intro hQ1
  obtain ⟨_, i, hsub⟩ := Finset.mem_filter.mp hQ1
  set S : Finset (ZMod (2 * n + 2)) := {a, a + ↑u₁, a + ↑u₂, a + ↑u₃}
  have hneS : S.Nonempty := ⟨a, by simp [S]⟩
  obtain ⟨s, hsS, hss⟩ := exists_start_in_mem n S hneS ⟨i, hsub⟩
  have hmem_le : ∀ x ∈ S, (x - s).val ≤ n + 1 := fun x hx => (mem_halfDisk_iff n s x).mp (hss hx)
  have h0_in : a ∈ S := by simp [S]
  have h1_in : a + ↑u₁ ∈ S := by simp [S]
  have h2_in : a + ↑u₂ ∈ S := by simp [S]
  have h3_in : a + ↑u₃ ∈ S := by simp [S]
  have hv1 := val_add_nat_mod n a u₁ (by omega)
  have hv2 := val_add_nat_mod n a u₂ (by omega)
  have hv3 := val_add_nat_mod n a u₃ (by omega)
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hsS
  rcases hsS with hsa | rfl | rfl | rfl
  · rw [hsa] at hmem_le; have := hmem_le (a + ↑u₃) h3_in; rw [hv3] at this; omega
  · have := hmem_le a h0_in
    rw [sub_val_from_off n a a (a + ↑u₁), sub_self, ZMod.val_zero, hv1, if_neg (by omega)] at this; omega
  · have := hmem_le (a + ↑u₁) h1_in
    rw [sub_val_from_off n a (a + ↑u₁) (a + ↑u₂), hv1, hv2, if_neg (by omega)] at this; omega
  · have := hmem_le (a + ↑u₂) h2_in
    rw [sub_val_from_off n a (a + ↑u₂) (a + ↑u₃), hv2, hv3, if_neg (by omega)] at this; omega

/-- Helper: `T = {a, a+u₁, a+u₂, a+u₃}` lies in `Q₁ n` if one of the 4 cyclic gaps is `≥ n+1`. -/
private lemma mem_Q1_of_start (n : ℕ) (a : ZMod (2 * n + 2))
    {u₁ u₂ u₃ : ℕ} (h0 : 0 < u₁) (h12 : u₁ < u₂) (h23 : u₂ < u₃) (h3 : u₃ < 2 * n + 2)
    (s : ZMod (2 * n + 2)) (hsub : ({a, a + (u₁ : ZMod (2 * n + 2)), a + (u₂ : ZMod (2 * n + 2)),
      a + (u₃ : ZMod (2 * n + 2))} : Finset (ZMod (2 * n + 2))) ⊆ halfDisk n s) :
    ({a, a + (u₁ : ZMod (2 * n + 2)), a + (u₂ : ZMod (2 * n + 2)),
      a + (u₃ : ZMod (2 * n + 2))} : Finset (ZMod (2 * n + 2))) ∈ Q₁ n := by
  have hv1 := val_add_nat_mod n a u₁ (by omega)
  have hv2 := val_add_nat_mod n a u₂ (by omega)
  have hv3 := val_add_nat_mod n a u₃ (by omega)
  have hne : ∀ x y : ZMod (2 * n + 2), (x - a).val ≠ (y - a).val → x ≠ y := fun x y h he => h (by rw [he])
  have hne01 : a ≠ a + ↑u₁ := hne a (a + ↑u₁) (by rw [sub_self, ZMod.val_zero, hv1]; omega)
  have hne02 : a ≠ a + ↑u₂ := hne a (a + ↑u₂) (by rw [sub_self, ZMod.val_zero, hv2]; omega)
  have hne03 : a ≠ a + ↑u₃ := hne a (a + ↑u₃) (by rw [sub_self, ZMod.val_zero, hv3]; omega)
  have hne12 : a + ↑u₁ ≠ a + ↑u₂ := hne (a + ↑u₁) (a + ↑u₂) (by rw [hv1, hv2]; omega)
  have hne13 : a + ↑u₁ ≠ a + ↑u₃ := hne (a + ↑u₁) (a + ↑u₃) (by rw [hv1, hv3]; omega)
  have hne23 : a + ↑u₂ ≠ a + ↑u₃ := hne (a + ↑u₂) (a + ↑u₃) (by rw [hv2, hv3]; omega)
  have hc : ({a, a + ↑u₁, a + ↑u₂, a + ↑u₃} : Finset (ZMod (2 * n + 2))).card = 4 := by
    simp [Finset.card_insert_of_notMem, hne01, hne02, hne03, hne12, hne13, hne23]
  exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩, s, hsub⟩

/-- Core characterization of flipping on an image `T = α(S)` where `S = {a, a+v₁, a+v₂, a+v₃} ∈ Q₁`:
`T ∈ Q₂`, and `a + (v₁ + n + 1)` is the UNIQUE `x ∈ T` such that `IsSecondVertex n (flipVertex n T x) (antipode n x)`. -/
private lemma image_props (n : ℕ) (a : ZMod (2 * n + 2))
    {v₁ v₂ v₃ : ℕ} (h0 : 0 < v₁) (h12 : v₁ < v₂) (h23 : v₂ < v₃) (h3 : v₃ ≤ n + 1) :
    let S : Finset (ZMod (2 * n + 2)) := {a, a + ↑v₁, a + ↑v₂, a + ↑v₃}
    let T : Finset (ZMod (2 * n + 2)) := flipVertex n S (a + ↑v₁)
    T = {a, a + ↑v₂, a + ↑v₃, a + ↑(v₁ + (n + 1))} ∧
    T ∈ Q₂ n ∧
    (∀ x ∈ T, antipode n x ∉ T → IsSecondVertex n (flipVertex n T x) (antipode n x) → x = a + ↑(v₁ + (n + 1))) := by
  intro S T
  have hv1 : (a + ↑v₁ - a).val = v₁ := val_add_nat_mod n a v₁ (by omega)
  have hv2 : (a + ↑v₂ - a).val = v₂ := val_add_nat_mod n a v₂ (by omega)
  have hv3 : (a + ↑v₃ - a).val = v₃ := val_add_nat_mod n a v₃ (by omega)
  have hvb' : (a + ↑(v₁ + (n + 1)) - a).val = v₁ + (n + 1) := val_add_nat_mod n a (v₁ + (n + 1)) (by omega)
  have hant1 : antipode n (a + ↑v₁) = a + ↑(v₁ + (n + 1)) := by unfold antipode; push_cast; ring
  have hne : ∀ x y : ZMod (2 * n + 2), (x - a).val ≠ (y - a).val → x ≠ y := fun x y h he => h (by rw [he])
  have hT_eq : T = {a, a + ↑v₂, a + ↑v₃, a + ↑(v₁ + (n + 1))} := by
    ext x
    simp only [T, flipVertex, hant1, S, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    have h01 := hne a (a + ↑v₁) (by rw [sub_self, ZMod.val_zero, hv1]; omega)
    have h21 := hne (a + ↑v₂) (a + ↑v₁) (by rw [hv2, hv1]; omega)
    have h31 := hne (a + ↑v₃) (a + ↑v₁) (by rw [hv3, hv1]; omega)
    constructor
    · rintro (rfl | ⟨hne1, rfl | rfl | rfl | rfl⟩)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl rfl
      · exact absurd rfl hne1
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr ⟨h01, Or.inl rfl⟩
      · exact Or.inr ⟨h21, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact Or.inr ⟨h31, Or.inr (Or.inr (Or.inr rfl))⟩
      · exact Or.inl rfl
  have hTcard : T.card = 4 := by
    rw [hT_eq]
    have h02 := hne a (a + ↑v₂) (by rw [sub_self, ZMod.val_zero, hv2]; omega)
    have h03 := hne a (a + ↑v₃) (by rw [sub_self, ZMod.val_zero, hv3]; omega)
    have h0b := hne a (a + ↑(v₁ + (n + 1))) (by rw [sub_self, ZMod.val_zero, hvb']; omega)
    have h23' := hne (a + ↑v₂) (a + ↑v₃) (by rw [hv2, hv3]; omega)
    have h2b := hne (a + ↑v₂) (a + ↑(v₁ + (n + 1))) (by rw [hv2, hvb']; omega)
    have h3b := hne (a + ↑v₃) (a + ↑(v₁ + (n + 1))) (by rw [hv3, hvb']; omega)
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h02, h03, h0b⟩),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h23', h2b⟩),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact h3b),
      Finset.card_singleton]
  have hnotQ1 : T ∉ Q₁ n := by
    rw [hT_eq]
    exact not_mem_Q1_of_gaps n a (by omega) h23 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hnotAnti : T ∉ antipodalQuads n := by
    intro haQ
    have hall := (Finset.mem_filter.mp haQ).2
    have hmem_a := hall a (by rw [hT_eq]; simp)
    have ha_ant : antipode n a = a + ↑(n + 1) := by unfold antipode; ring
    rw [ha_ant, hT_eq] at hmem_a
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_a
    have hvn1 := val_add_nat_mod n a (n + 1) (by omega)
    rcases hmem_a with h | h | h | h
    · have := congrArg (fun x => (x - a).val) h; rw [hvn1, sub_self, ZMod.val_zero] at this; omega
    · have := congrArg (fun x => (x - a).val) h; rw [hvn1, hv2] at this; omega
    · have hv3eq : v₃ = n + 1 := by have := congrArg (fun x => (x - a).val) h; rw [hvn1, hv3] at this; omega
      have hmem2 := hall (a + ↑v₂) (by rw [hT_eq]; simp)
      have h2ant : antipode n (a + ↑v₂) = a + ↑(v₂ + (n + 1)) := by unfold antipode; push_cast; ring
      have hv2a := val_add_nat_mod n a (v₂ + (n + 1)) (by omega)
      rw [h2ant, hT_eq] at hmem2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with hh | hh | hh | hh
      · have := congrArg (fun x => (x - a).val) hh; rw [hv2a, sub_self, ZMod.val_zero] at this; omega
      · have := congrArg (fun x => (x - a).val) hh; rw [hv2a, hv2] at this; omega
      · have := congrArg (fun x => (x - a).val) hh; rw [hv2a, hv3] at this; omega
      · have := congrArg (fun x => (x - a).val) hh; rw [hv2a, hvb'] at this; omega
    · have := congrArg (fun x => (x - a).val) h; rw [hvn1, hvb'] at this; omega
  have hTQ2 : T ∈ Q₂ n :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, hnotQ1⟩, hnotAnti⟩
  have huniq : ∀ x ∈ T, antipode n x ∉ T → IsSecondVertex n (flipVertex n T x) (antipode n x) → x = a + ↑(v₁ + (n + 1)) := by
    intro x hxT hxa_nm hsec
    rw [hT_eq] at hxT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
    rcases hxT with hxa | rfl | rfl | rfl
    · -- x = a: flipped set is {a+v₂, a+v₃, a+(n+1), a+(v₁+n+1)}
      exfalso
      rw [hxa] at hxa_nm hsec
      have ha_ant : antipode n a = a + ↑(n + 1) := by unfold antipode; ring
      have hv3ne : v₃ ≠ n + 1 := fun hv3eq => hxa_nm (by rw [ha_ant, hT_eq, hv3eq]; simp)
      have hfl_eq : flipVertex n T a =
          {a + ↑v₂, (a + ↑v₂) + ↑(v₃ - v₂), (a + ↑v₂) + ↑(n + 1 - v₂),
            (a + ↑v₂) + ↑(v₁ + (n + 1) - v₂)} := by
        ext y
        simp only [flipVertex, ha_ant, hT_eq, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        have e1 : a + ↑v₂ + ↑(v₃ - v₂) = a + ↑v₃ := by rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega)]
        have e2 : a + ↑v₂ + ↑(n + 1 - v₂) = a + ↑(n + 1) := by rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega)]
        have e3 : a + ↑v₂ + ↑(v₁ + (n + 1) - v₂) = a + ↑(v₁ + (n + 1)) := by
          rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega)]
        rw [e1, e2, e3]
        have h02 := hne a (a + ↑v₂) (by rw [sub_self, ZMod.val_zero, hv2]; omega)
        have h03 := hne a (a + ↑v₃) (by rw [sub_self, ZMod.val_zero, hv3]; omega)
        have h0b := hne a (a + ↑(v₁ + (n + 1))) (by rw [sub_self, ZMod.val_zero, hvb']; omega)
        constructor
        · rintro (rfl | ⟨hne0, rfl | rfl | rfl | rfl⟩)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd rfl hne0
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr rfl))
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inr ⟨h02.symm, Or.inr (Or.inl rfl)⟩
          · exact Or.inr ⟨h03.symm, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h0b.symm, Or.inr (Or.inr (Or.inr rfl))⟩
      rw [hfl_eq, ha_ant] at hsec
      have hb := (isSecondVertex_iff_of_sorted n (a + (v₂ : ZMod (2 * n + 2)))
        (v₁ := v₃ - v₂) (v₂ := n + 1 - v₂) (v₃ := v₁ + (n + 1) - v₂)
        (by omega) (by omega) (by omega) (by omega) (a + ↑(n + 1))).mp hsec
      have hval := congrArg (fun z => (z - (a + (v₂ : ZMod (2 * n + 2)))).val) hb
      have hL : (a + ((n + 1 : ℕ) : ZMod (2 * n + 2)) - (a + (v₂ : ZMod (2 * n + 2)))).val = n + 1 - v₂ := by
        rw [sub_val_from_off n a _ _, val_add_nat_mod n a (n + 1) (by omega), hv2, if_pos (by omega)]
      have hR : ((a + (v₂ : ZMod (2 * n + 2)) + ((v₃ - v₂ : ℕ) : ZMod (2 * n + 2))) - (a + (v₂ : ZMod (2 * n + 2)))).val = v₃ - v₂ :=
        val_add_nat_mod n (a + (v₂ : ZMod (2 * n + 2))) (v₃ - v₂) (by omega)
      rw [hL, hR] at hval
      omega
    · -- x = a+v₂: flipped set is {a+v₃, a+(v₁+n+1), a+(v₂+n+1), a}
      exfalso
      have h2ant : antipode n (a + ↑v₂) = a + ↑(v₂ + (n + 1)) := by unfold antipode; push_cast; ring
      by_cases hv3eq : v₃ = n + 1
      · have hfl_eq : flipVertex n T (a + ↑v₂) =
            {a + ↑v₃, (a + ↑v₃) + ↑v₁, (a + ↑v₃) + ↑v₂, (a + ↑v₃) + ↑(n + 1)} := by
          ext y
          simp only [flipVertex, h2ant, hT_eq, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
          have h01 : a + ↑v₃ + ↑v₁ = a + ↑(v₁ + (n + 1)) := by rw [hv3eq, add_assoc, ← Nat.cast_add]; congr 2; omega
          have h02 : a + ↑v₃ + ↑v₂ = a + ↑(v₂ + (n + 1)) := by rw [hv3eq, add_assoc, ← Nat.cast_add]; congr 2; omega
          have h03 : a + ↑v₃ + ↑(n + 1) = a := by
            rw [hv3eq, add_assoc, ← Nat.cast_add, show n + 1 + (n + 1) = 2 * n + 2 by omega, ZMod.natCast_self, add_zero]
          rw [h01, h02, h03]
          have h20 := hne (a + ↑v₂) a (by rw [hv2, sub_self, ZMod.val_zero]; omega)
          have h23' := hne (a + ↑v₂) (a + ↑v₃) (by rw [hv2, hv3]; omega)
          have h2b := hne (a + ↑v₂) (a + ↑(v₁ + (n + 1))) (by rw [hv2, hvb']; omega)
          constructor
          · rintro (rfl | ⟨hne2, rfl | rfl | rfl | rfl⟩)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact absurd rfl hne2
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · rintro (rfl | rfl | rfl | rfl)
            · exact Or.inr ⟨h23'.symm, Or.inr (Or.inr (Or.inl rfl))⟩
            · exact Or.inr ⟨h2b.symm, Or.inr (Or.inr (Or.inr rfl))⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨h20.symm, Or.inl rfl⟩
        rw [hfl_eq, h2ant] at hsec
        have hb := (isSecondVertex_iff_of_sorted n (a + (v₃ : ZMod (2 * n + 2)))
          (v₁ := v₁) (v₂ := v₂) (v₃ := n + 1)
          h0 h12 (by omega) le_rfl (a + ↑(v₂ + (n + 1)))).mp hsec
        have hval := congrArg (fun z => (z - (a + (v₃ : ZMod (2 * n + 2)))).val) hb
        have hL : (a + (v₂ + (n + 1) : ℕ) - (a + (v₃ : ZMod (2 * n + 2)))).val = v₂ + (n + 1) - v₃ := by
          rw [sub_val_from_off n a _ _, val_add_nat_mod n a (v₂ + (n + 1)) (by omega), hv3,
            if_pos (by omega)]
        have hR : ((a + (v₃ : ZMod (2 * n + 2)) + (v₁ : ZMod (2 * n + 2))) - (a + (v₃ : ZMod (2 * n + 2)))).val = v₁ :=
          val_add_nat_mod n (a + (v₃ : ZMod (2 * n + 2))) v₁ (by omega)
        rw [hL, hR] at hval
        omega
      · have hnotQ1' : flipVertex n T (a + ↑v₂) ∉ Q₁ n := by
          have hfl_eq : flipVertex n T (a + ↑v₂) =
              {a, a + ↑v₃, a + ↑(v₁ + (n + 1)), a + ↑(v₂ + (n + 1))} := by
            ext y
            simp only [flipVertex, h2ant, hT_eq, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
            have h20 := hne (a + ↑v₂) a (by rw [hv2, sub_self, ZMod.val_zero]; omega)
            have h23' := hne (a + ↑v₂) (a + ↑v₃) (by rw [hv2, hv3]; omega)
            have h2b := hne (a + ↑v₂) (a + ↑(v₁ + (n + 1))) (by rw [hv2, hvb']; omega)
            constructor
            · rintro (rfl | ⟨hne2, rfl | rfl | rfl | rfl⟩)
              · exact Or.inr (Or.inr (Or.inr rfl))
              · exact Or.inl rfl
              · exact absurd rfl hne2
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
            · rintro (rfl | rfl | rfl | rfl)
              · exact Or.inr ⟨h20.symm, Or.inl rfl⟩
              · exact Or.inr ⟨h23'.symm, Or.inr (Or.inr (Or.inl rfl))⟩
              · exact Or.inr ⟨h2b.symm, Or.inr (Or.inr (Or.inr rfl))⟩
              · exact Or.inl rfl
          rw [hfl_eq]
          exact not_mem_Q1_of_gaps n a (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
        obtain ⟨a', _, hs', _, _, _⟩ := hsec
        have hc4 : (flipVertex n T (a + ↑v₂)).card = 4 := by
          unfold flipVertex
          have hnm : a + ↑(v₂ + (n + 1)) ∉ T.erase (a + ↑v₂) := by
            have hv2a := val_add_nat_mod n a (v₂ + (n + 1)) (by omega)
            rw [hT_eq]; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, not_and_or]
            right; push Not
            exact ⟨hne _ _ (by rw [hv2a, sub_self, ZMod.val_zero]; omega),
              hne _ _ (by rw [hv2a, hv2]; omega),
              hne _ _ (by rw [hv2a, hv3]; omega),
              hne _ _ (by rw [hv2a, hvb']; omega)⟩
          rw [h2ant, Finset.card_insert_of_notMem hnm, Finset.card_erase_of_mem (by rw [hT_eq]; simp), hTcard]
        exact hnotQ1' (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc4⟩, a', hs'⟩)
    · -- x = a+v₃: never in Q₁ (or collapses if v₃ = n+1)
      exfalso
      have hv3ne : v₃ ≠ n + 1 := fun hv3eq => hxa_nm (by
        have h3a : antipode n (a + ↑v₃) = a := by
          rw [hv3eq]; unfold antipode
          rw [add_assoc, ← Nat.cast_add, show n + 1 + (n + 1) = 2 * n + 2 by omega, ZMod.natCast_self, add_zero]
        rw [h3a, hT_eq]; simp)
      have hnotQ1' : flipVertex n T (a + ↑v₃) ∉ Q₁ n := by
        have hfl_eq : flipVertex n T (a + ↑v₃) =
            {a, a + ↑v₂, a + ↑(v₁ + (n + 1)), a + ↑(v₃ + (n + 1))} := by
          ext y
          simp only [flipVertex, show antipode n (a + ↑v₃) = a + ↑(v₃ + (n + 1)) by unfold antipode; push_cast; ring,
            hT_eq, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
          have h30 := hne (a + ↑v₃) a (by rw [hv3, sub_self, ZMod.val_zero]; omega)
          have h32 := hne (a + ↑v₃) (a + ↑v₂) (by rw [hv3, hv2]; omega)
          have h3b := hne (a + ↑v₃) (a + ↑(v₁ + (n + 1))) (by rw [hv3, hvb']; omega)
          constructor
          · rintro (rfl | ⟨hne3, rfl | rfl | rfl | rfl⟩)
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact absurd rfl hne3
            · exact Or.inr (Or.inr (Or.inl rfl))
          · rintro (rfl | rfl | rfl | rfl)
            · exact Or.inr ⟨h30.symm, Or.inl rfl⟩
            · exact Or.inr ⟨h32.symm, Or.inr (Or.inl rfl)⟩
            · exact Or.inr ⟨h3b.symm, Or.inr (Or.inr (Or.inr rfl))⟩
            · exact Or.inl rfl
        rw [hfl_eq]
        exact not_mem_Q1_of_gaps n a (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
      obtain ⟨a', _, hs', _, _, _⟩ := hsec
      have hc4 : (flipVertex n T (a + ↑v₃)).card = 4 := by
        unfold flipVertex
        have h3a : antipode n (a + ↑v₃) = a + ↑(v₃ + (n + 1)) := by unfold antipode; push_cast; ring
        have hv3a := val_add_nat_mod n a (v₃ + (n + 1)) (by omega)
        have hnm : a + ↑(v₃ + (n + 1)) ∉ T.erase (a + ↑v₃) := by
          rw [hT_eq]; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, not_and_or]
          right; push Not
          exact ⟨hne _ _ (by rw [hv3a, sub_self, ZMod.val_zero]; omega),
            hne _ _ (by rw [hv3a, hv2]; omega),
            hne _ _ (by rw [hv3a, hv3]; omega),
            hne _ _ (by rw [hv3a, hvb']; omega)⟩
        rw [h3a, Finset.card_insert_of_notMem hnm, Finset.card_erase_of_mem (by rw [hT_eq]; simp), hTcard]
      exact hnotQ1' (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc4⟩, a', hs'⟩)
    · rfl
  exact ⟨hT_eq, hTQ2, huniq⟩

/-- Helper to certify `T ∈ α(Q₁ n)` from an explicit sorted preimage `{a₀, a₀+v₁, a₀+v₂, a₀+v₃}`. -/
private lemma has_preimage (n : ℕ) (T : Finset (ZMod (2 * n + 2))) (a₀ : ZMod (2 * n + 2))
    {v₁ v₂ v₃ : ℕ} (h0 : 0 < v₁) (h12 : v₁ < v₂) (h23 : v₂ < v₃) (h3 : v₃ ≤ n + 1)
    (hT : T = {a₀, a₀ + (v₂ : ZMod (2 * n + 2)), a₀ + (v₃ : ZMod (2 * n + 2)),
      a₀ + ((v₁ + (n + 1) : ℕ) : ZMod (2 * n + 2))}) :
    ∃ S ∈ Q₁ n, ∃ b, IsSecondVertex n S b ∧ flipVertex n S b = T := by
  let S : Finset (ZMod (2 * n + 2)) :=
    {a₀, a₀ + (v₁ : ZMod (2 * n + 2)), a₀ + (v₂ : ZMod (2 * n + 2)), a₀ + (v₃ : ZMod (2 * n + 2))}
  have hSQ1 : S ∈ Q₁ n := mem_Q1_of_start n a₀ h0 h12 h23 (by omega) a₀
    (subset_halfDisk_of_quad n a₀ v₁ v₂ v₃ (by omega) (by omega) h3)
  have hsec : IsSecondVertex n S (a₀ + (v₁ : ZMod (2 * n + 2))) :=
    (isSecondVertex_iff_of_sorted n a₀ h0 h12 h23 h3 (a₀ + (v₁ : ZMod (2 * n + 2)))).mpr rfl
  have himg := (image_props n a₀ h0 h12 h23 h3).1
  refine ⟨S, hSQ1, a₀ + (v₁ : ZMod (2 * n + 2)), hsec, ?_⟩
  rw [hT]; exact himg

/-- Every `T ∈ Q₂ n` has a preimage under vertex-flipping of the second vertex. -/
private lemma exists_preimage (n : ℕ) (T : Finset (ZMod (2 * n + 2))) (hTQ2 : T ∈ Q₂ n) :
    ∃ S ∈ Q₁ n, ∃ b, IsSecondVertex n S b ∧ flipVertex n S b = T := by
  have hTdiff := Finset.mem_sdiff.mp hTQ2
  have hTQ := (Finset.mem_sdiff.mp hTdiff.1).1
  have hnotQ1 := (Finset.mem_sdiff.mp hTdiff.1).2
  have hnotAnti := hTdiff.2
  have hcard : T.card = 4 := (Finset.mem_powersetCard.mp hTQ).2
  obtain ⟨a, haT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨x, y, z, hx0, hxy, hyz, hzlt, hTeq⟩ := quad_sorted_from n T hcard haT
  -- Helper: reject if T ⊆ halfDisk n s
  have hno_hd : ∀ s : ZMod (2 * n + 2), ¬ (T ⊆ halfDisk n s) := fun s hs =>
    hnotQ1 (Finset.mem_filter.mpr ⟨hTQ, s, hs⟩)
  have hcheck_hd : ∀ s : ZMod (2 * n + 2),
      (a - s).val ≤ n + 1 → ((a + ↑x) - s).val ≤ n + 1 →
      ((a + ↑y) - s).val ≤ n + 1 → ((a + ↑z) - s).val ≤ n + 1 → False := by
    intro s h0 h1 h2 h3
    apply hno_hd s
    intro t ht; rw [hTeq] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [mem_halfDisk_iff]
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have hvx : (a + ↑x - a).val = x := val_add_nat_mod n a x (by omega)
  have hvy : (a + ↑y - a).val = y := val_add_nat_mod n a y (by omega)
  have hvz : (a + ↑z - a).val = z := val_add_nat_mod n a z (by omega)
  have hno_anti : ∀ u v : ℕ, u < n + 1 → v = u + (n + 1) →
      ({a, a + ↑x, a + ↑y, a + ↑z} : Finset _) = {a, a + ↑u, a + ↑v, a + ↑(n + 1)} → False := by
    intro u v hu hv heq
    apply hnotAnti
    refine Finset.mem_filter.mpr ⟨hTQ, fun t ht => ?_⟩
    rw [hTeq, heq] at ht ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    have hmod : ((n + 1) + (n + 1)) = 2 * n + 2 := by omega
    rcases ht with rfl | rfl | rfl | rfl
    · right; right; right; unfold antipode; ring
    · right; right; left; rw [hv]; unfold antipode; push_cast; ring
    · right; left; rw [hv]; unfold antipode
      rw [add_assoc, ← Nat.cast_add, show u + (n + 1) + (n + 1) = u + (2 * n + 2) by omega,
        Nat.cast_add, ZMod.natCast_self, add_zero]
    · left; unfold antipode
      rw [add_assoc, ← Nat.cast_add, hmod, ZMod.natCast_self, add_zero]
  by_cases hzn : z ≤ n + 1
  · exfalso; exact hcheck_hd a (by simp) (by rw [hvx]; omega) (by rw [hvy]; omega) (by rw [hvz]; omega)
  by_cases hxn : n + 1 ≤ x
  · exfalso
    have hsn := val_add_nat_mod n a (n + 1) (by omega)
    exact hcheck_hd (a + ↑(n + 1))
      (by rw [sub_val_from_off n a a (a + ↑(n + 1)), sub_self, ZMod.val_zero, hsn, if_neg (by omega)]; omega)
      (by rw [sub_val_from_off n a (a + ↑x) (a + ↑(n + 1)), hvx, hsn, if_pos (by omega)]; omega)
      (by rw [sub_val_from_off n a (a + ↑y) (a + ↑(n + 1)), hvy, hsn, if_pos (by omega)]; omega)
      (by rw [sub_val_from_off n a (a + ↑z) (a + ↑(n + 1)), hvz, hsn, if_pos (by omega)]; omega)
  -- Now x < n + 1 < z
  by_cases hyn_eq : y = n + 1
  · -- {a, a+y} antipodal, 0 < x < n+1 < z < 2n+2
    rcases lt_trichotomy (x + (n + 1)) z with hlt | heq | hgt
    · -- x < z - (n+1): preimage has a₀ = a + (n+1), v₁ = x, v₂ = z - (n+1), v₃ = n+1
      refine has_preimage n T (a + ↑(n + 1)) (v₁ := x) (v₂ := z - (n + 1)) (v₃ := n + 1)
        hx0 (by omega) (by omega) le_rfl ?_
      rw [hTeq, hyn_eq]
      have e1 : a + ↑(n + 1) + ↑(z - (n + 1)) = a + ↑z := by
        rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega)]
      have e2 : a + ↑(n + 1) + ↑(n + 1) = a := by
        rw [add_assoc, ← Nat.cast_add, show n + 1 + (n + 1) = 2 * n + 2 by omega, ZMod.natCast_self, add_zero]
      have e3 : a + ↑(n + 1) + ↑(x + (n + 1)) = a + ↑x := by
        rw [add_assoc, ← Nat.cast_add, show n + 1 + (x + (n + 1)) = x + (2 * n + 2) by omega,
          Nat.cast_add, ZMod.natCast_self, add_zero]
      rw [e1, e2, e3]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl) <;> simp)
    · exfalso; exact hno_anti x z (by omega) heq.symm (by rw [hyn_eq]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl) <;> simp))
    · -- z - (n+1) < x: preimage has a₀ = a, v₁ = z - (n+1), v₂ = x, v₃ = n+1
      refine has_preimage n T a (v₁ := z - (n + 1)) (v₂ := x) (v₃ := n + 1)
        (by omega) (by omega) (by omega) le_rfl ?_
      rw [hTeq, hyn_eq]
      rw [show z - (n + 1) + (n + 1) = z by omega]
  by_cases hylt : y < n + 1
  · -- 2 vertices in (0, n+1): 0 < x < y < n+1 < z < 2n+2
    by_cases h1 : z - (n + 1) < x
    · refine has_preimage n T a (v₁ := z - (n + 1)) (v₂ := x) (v₃ := y)
        (by omega) (by omega) hxy (by omega) ?_
      rw [hTeq, show z - (n + 1) + (n + 1) = z by omega]
    by_cases h2 : z - (n + 1) < y
    · -- x ≤ z - (n+1) < y: a₀ = a + z, v₁ = y - (z - (n+1)), v₂ = 2n+2 - z, v₃ = 2n+2 - z + x
      have hne_eq : x < z - (n + 1) ∨ z = x + (n + 1) := by omega
      rcases hne_eq with hlt' | heq'
      · refine has_preimage n T (a + ↑z) (v₁ := y - (z - (n + 1))) (v₂ := 2 * n + 2 - z) (v₃ := 2 * n + 2 - z + x)
          (by omega) (by omega) (by omega) (by omega) ?_
        rw [hTeq]
        have e1 : a + ↑z + ↑(2 * n + 2 - z) = a := by
          rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega), ZMod.natCast_self, add_zero]
        have e2 : a + ↑z + ↑(2 * n + 2 - z + x) = a + ↑x := by
          rw [add_assoc, ← Nat.cast_add, show z + (2 * n + 2 - z + x) = x + (2 * n + 2) by omega,
            Nat.cast_add, ZMod.natCast_self, add_zero]
        have e3 : a + ↑z + ↑(y - (z - (n + 1)) + (n + 1)) = a + ↑y := by
          rw [add_assoc, ← Nat.cast_add, show z + (y - (z - (n + 1)) + (n + 1)) = y + (2 * n + 2) by omega,
            Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [e1, e2, e3]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl) <;> simp)
      · -- z = x + n + 1: a₀ = a + z, v₁ = y - x, v₂ = n+1 - x, v₃ = n+1
        refine has_preimage n T (a + ↑z) (v₁ := y - x) (v₂ := n + 1 - x) (v₃ := n + 1)
          (by omega) (by omega) (by omega) le_rfl ?_
        rw [hTeq]
        have e1 : a + ↑z + ↑(n + 1 - x) = a := by
          rw [add_assoc, ← Nat.cast_add, show z + (n + 1 - x) = 2 * n + 2 by omega, ZMod.natCast_self, add_zero]
        have e2 : a + ↑z + ↑(n + 1) = a + ↑x := by
          rw [add_assoc, ← Nat.cast_add, show z + (n + 1) = x + (2 * n + 2) by omega,
            Nat.cast_add, ZMod.natCast_self, add_zero]
        have e3 : a + ↑z + ↑(y - x + (n + 1)) = a + ↑y := by
          rw [add_assoc, ← Nat.cast_add, show z + (y - x + (n + 1)) = y + (2 * n + 2) by omega,
            Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [e1, e2, e3]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl) <;> simp)
    · -- y ≤ z - (n+1): T ⊆ halfDisk n (a + z)
      exfalso
      exact hcheck_hd (a + ↑z)
        (by rw [sub_val_from_off n a a (a + ↑z), sub_self, ZMod.val_zero, hvz, if_neg (by omega)]; omega)
        (by rw [sub_val_from_off n a (a + ↑x) (a + ↑z), hvx, hvz, if_neg (by omega)]; omega)
        (by rw [sub_val_from_off n a (a + ↑y) (a + ↑z), hvy, hvz, if_neg (by omega)]; omega)
        (by simp)
  · -- 1 vertex in (0, n+1): 0 < x < n+1 < y < z < 2n+2
    have hygt : n + 1 < y := by omega
    by_cases h1 : x + (n + 1) < y
    · exfalso
      exact hcheck_hd (a + ↑y)
        (by rw [sub_val_from_off n a a (a + ↑y), sub_self, ZMod.val_zero, hvy, if_neg (by omega)]; omega)
        (by rw [sub_val_from_off n a (a + ↑x) (a + ↑y), hvx, hvy, if_neg (by omega)]; omega)
        (by simp)
        (by rw [sub_val_from_off n a (a + ↑z) (a + ↑y), hvz, hvy, if_pos (by omega)]; omega)
    by_cases h2 : x + (n + 1) = y
    · exfalso
      exact hcheck_hd (a + ↑y)
        (by rw [sub_val_from_off n a a (a + ↑y), sub_self, ZMod.val_zero, hvy, if_neg (by omega)]; omega)
        (by rw [sub_val_from_off n a (a + ↑x) (a + ↑y), hvx, hvy, if_neg (by omega)]; omega)
        (by simp)
        (by rw [sub_val_from_off n a (a + ↑z) (a + ↑y), hvz, hvy, if_pos (by omega)]; omega)
    by_cases h3 : x + (n + 1) < z
    · -- y ≤ x + n + 1 < z: a₀ = a + y, v₁ = x + (n+1) - y, v₂ = z - y, v₃ = 2n+2 - y
      refine has_preimage n T (a + ↑y) (v₁ := x + (n + 1) - y) (v₂ := z - y) (v₃ := 2 * n + 2 - y)
        (by omega) (by omega) (by omega) (by omega) ?_
      rw [hTeq]
      have e1 : a + ↑y + ↑(z - y) = a + ↑z := by
        rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega)]
      have e2 : a + ↑y + ↑(2 * n + 2 - y) = a := by
        rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega), ZMod.natCast_self, add_zero]
      have e3 : a + ↑y + ↑(x + (n + 1) - y + (n + 1)) = a + ↑x := by
        rw [add_assoc, ← Nat.cast_add, show y + (x + (n + 1) - y + (n + 1)) = x + (2 * n + 2) by omega,
          Nat.cast_add, ZMod.natCast_self, add_zero]
      rw [e1, e2, e3]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl) <;> simp)
    · -- z ≤ x + n + 1: a₀ = a + x, v₁ = n+1 - x, v₂ = y - x, v₃ = z - x
      refine has_preimage n T (a + ↑x) (v₁ := n + 1 - x) (v₂ := y - x) (v₃ := z - x)
        (by omega) (by omega) (by omega) (by omega) ?_
      rw [hTeq]
      have e1 : a + ↑x + ↑(y - x) = a + ↑y := by
        rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega)]
      have e2 : a + ↑x + ↑(z - x) = a + ↑z := by
        rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega)]
      have e3 : a + ↑x + ↑(n + 1 - x + (n + 1)) = a := by
        rw [add_assoc, ← Nat.cast_add, show x + (n + 1 - x + (n + 1)) = 2 * n + 2 by omega,
          ZMod.natCast_self, add_zero]
      rw [e1, e2, e3]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl|rfl|rfl|rfl) <;> simp)

/-- `Q₁ n` and `antipodalQuads n` are disjoint. -/
private lemma disjoint_Q1_anti (n : ℕ) : Disjoint (Q₁ n) (antipodalQuads n) := by
  rw [Finset.disjoint_left]
  intro S h1 h2
  obtain ⟨hQ, i, hsub⟩ := Finset.mem_filter.mp h1
  have hall := (Finset.mem_filter.mp h2).2
  have hSsub : S ⊆ {i, antipode n i} := by
    intro x hx
    have hx1 : (x - i).val ≤ n + 1 := (mem_halfDisk_iff n i x).mp (hsub hx)
    have hx2 : (antipode n x - i).val ≤ n + 1 := (mem_halfDisk_iff n i _).mp (hsub (hall x hx))
    rw [off_antipode n i x] at hx2
    by_cases hlt : (x - i).val < n + 1
    · rw [if_pos hlt] at hx2
      have h0 : (x - i).val = 0 := by omega
      simp [sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)]
    · rw [if_neg hlt] at hx2
      have heq : (x - i).val = n + 1 := by omega
      have : x = antipode n i := by
        rw [← eq_add_off n i x, heq]; rfl
      simp [this]
  have := Finset.card_le_card hSsub
  have := Finset.card_le_two (a := i) (b := antipode n i)
  have hc := (Finset.mem_powersetCard.mp hQ).2
  omega

/-- `|antipodalQuads n| = (n + 1).choose 2`. -/
private lemma card_antipodalQuads (n : ℕ) : (antipodalQuads n).card = (n + 1).choose 2 := by
  let f : Finset (Fin (n + 1)) → Finset (ZMod (2 * n + 2)) :=
    fun p => p.biUnion fun j => {(j.val : ZMod (2 * n + 2)), antipode n (j.val : ZMod (2 * n + 2))}
  have hcast_lt : ∀ j : Fin (n + 1), ((j.val : ZMod (2 * n + 2))).val = j.val := fun j => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hant_val : ∀ j : Fin (n + 1), (antipode n (j.val : ZMod (2 * n + 2))).val = j.val + (n + 1) := fun j => by
    have := off_antipode n 0 (j.val : ZMod (2 * n + 2))
    simp only [sub_zero, hcast_lt j, if_pos j.isLt] at this; exact this
  have hpair_disj : ∀ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ →
      Disjoint ({(j₁.val : ZMod (2 * n + 2)), antipode n (j₁.val : ZMod (2 * n + 2))} : Finset _)
        {(j₂.val : ZMod (2 * n + 2)), antipode n (j₂.val : ZMod (2 * n + 2))} := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hval_ne : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
      (have := congrArg ZMod.val h; simp [hcast_lt, hant_val] at this; omega)
  have hf_card : ∀ p : Finset (Fin (n + 1)), (f p).card = 2 * p.card := by
    intro p
    rw [Finset.card_biUnion (fun a _ b _ hab => hpair_disj a b hab)]
    calc ∑ j ∈ p, ({(j.val : ZMod (2 * n + 2)), antipode n (j.val : ZMod (2 * n + 2))} : Finset _).card
        = ∑ _ ∈ p, 2 := Finset.sum_congr rfl fun j _ => Finset.card_pair (antipode_ne n _).symm
      _ = 2 * p.card := by simp [mul_comm]
  have hbij : (Finset.univ.powersetCard 2 : Finset (Finset (Fin (n + 1)))).card = (antipodalQuads n).card := by
    refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
    · intro p hp
      have hpc : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [hf_card, hpc]⟩, ?_⟩
      intro x hx
      obtain ⟨j, hj, hxmem⟩ := Finset.mem_biUnion.mp hx
      refine Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem ⊢
      rcases hxmem with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (antipode_invol n _)
    · intro p₁ _ p₂ _ heq
      ext j
      have hiff : ∀ p : Finset (Fin (n + 1)), (j.val : ZMod (2 * n + 2)) ∈ f p ↔ j ∈ p := fun p => by
        constructor
        · intro hm
          obtain ⟨j', hj', hx⟩ := Finset.mem_biUnion.mp hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h
          · have : j.val = j'.val := by
              have := congrArg ZMod.val h; rwa [hcast_lt, hcast_lt] at this
            rwa [Fin.ext this]
          · have := congrArg ZMod.val h; rw [hcast_lt, hant_val] at this; omega
        · intro hj; exact Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩
      rw [← hiff p₁, heq, hiff p₂]
    · intro S hS
      obtain ⟨hQ, hall⟩ := Finset.mem_filter.mp hS
      let p : Finset (Fin (n + 1)) := Finset.univ.filter fun j => (j.val : ZMod (2 * n + 2)) ∈ S
      have hfp : f p = S := by
        ext x
        constructor
        · intro hx
          obtain ⟨j, hj, hxmem⟩ := Finset.mem_biUnion.mp hx
          have hjS : (j.val : ZMod (2 * n + 2)) ∈ S := (Finset.mem_filter.mp hj).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
          rcases hxmem with rfl | rfl
          · exact hjS
          · exact hall _ hjS
        · intro hx
          have hlt : x.val < 2 * n + 2 := ZMod.val_lt x
          by_cases h : x.val < n + 1
          · refine Finset.mem_biUnion.mpr ⟨⟨x.val, h⟩, ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ZMod.natCast_zmod_val] using hx⟩
            · simp [ZMod.natCast_zmod_val]
          · refine Finset.mem_biUnion.mpr ⟨⟨x.val - (n + 1), by omega⟩, ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hax : antipode n x = ((x.val - (n + 1) : ℕ) : ZMod (2 * n + 2)) := by
                have := off_antipode n 0 x; simp only [sub_zero, if_neg h] at this
                rw [← ZMod.natCast_zmod_val (antipode n x), this]
              rw [← hax]; exact hall x hx
            · simp only [Finset.mem_insert, Finset.mem_singleton]; right
              have hax : antipode n x = ((x.val - (n + 1) : ℕ) : ZMod (2 * n + 2)) := by
                have := off_antipode n 0 x; simp only [sub_zero, if_neg h] at this
                rw [← ZMod.natCast_zmod_val (antipode n x), this]
              rw [← hax, antipode_invol]
      have hpc : p.card = 2 := by
        have := hf_card p; rw [hfp, (Finset.mem_powersetCard.mp hQ).2] at this; omega
      exact ⟨p, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hpc⟩, hfp⟩
  rw [← hbij, Finset.card_powersetCard, Finset.card_fin]

/-- Arithmetic identity: `3 * (|Q₁| + 2 * C(n+1,2)) = n * (n+1) * (n^2+2)`. -/
private lemma typeC_arith (n q : ℕ) (hq : 2 * q = (2 * n + 2).choose 4 - (n + 1).choose 2) :
    3 * (q + 2 * (n + 1).choose 2) = n * (n + 1) * (n ^ 2 + 2) := by
  cases n with
  | zero =>
    have hq0 : q = 0 := by simp [Nat.choose_eq_zero_of_lt] at hq; omega
    simp [hq0]
  | succ m =>
    have h4 : 24 * (2 * (m + 1) + 2).choose 4 =
        (2 * m + 4) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1) := by
      rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega, Nat.choose_eq_descFactorial_div_factorial]
      have hd : (2 * m + 4).descFactorial 4 = (2 * m + 4) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1) := by
        simp [Nat.descFactorial_succ]; ring
      have hfact : Nat.factorial 4 = 24 := by decide
      rw [hd, hfact]
      exact Nat.mul_div_cancel' (by
        have := Nat.factorial_dvd_descFactorial (2 * m + 4) 4; rwa [hd, hfact] at this)
    have h2 : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 2) |>.two_dvd)
    have hle : (m + 2).choose 2 ≤ (2 * (m + 1) + 2).choose 4 := by
      have : 24 * (m + 2).choose 2 ≤ 24 * (2 * (m + 1) + 2).choose 4 := by
        rw [h4, show 24 * (m + 2).choose 2 = 12 * (2 * (m + 2).choose 2) by ring, h2]
        have hfac : (2 * m + 4) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1) =
            4 * (m + 2) * (m + 1) * ((2 * m + 3) * (2 * m + 1)) := by ring
        rw [hfac]
        have h3 : 3 ≤ (2 * m + 3) * (2 * m + 1) := by nlinarith
        nlinarith
      omega
    have hsum : 2 * q + (m + 2).choose 2 = (2 * (m + 1) + 2).choose 4 := by
      rw [show m + 1 + 1 = m + 2 by omega] at hq; omega
    have h24 : 48 * (q + 2 * (m + 2).choose 2) = 16 * ((m + 1) * (m + 2) * ((m + 1) ^ 2 + 2)) := by
      have hl : 48 * (q + 2 * (m + 2).choose 2) =
          24 * (2 * q + (m + 2).choose 2) + 36 * (2 * (m + 2).choose 2) := by ring
      rw [hl, hsum, h4, h2]; ring
    rw [show m + 1 + 1 = m + 2 by omega]
    omega

end OMA.S_arxiv_1803_02492_c2.Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_02492_c2.main := by
  intro n
  open OMA.S_arxiv_1803_02492_c2 OMA.S_arxiv_1803_02492_c2.Proof in
  classical
  let α : Finset (ZMod (2 * n + 2)) → Finset (ZMod (2 * n + 2)) :=
    fun S => if h : ∃ b, IsSecondVertex n S b then flipVertex n S (Classical.choose h) else S
  have hQ1_sorted : ∀ S ∈ Q₁ n, ∃ a ∈ S, ∃ v₁ v₂ v₃ : ℕ,
      0 < v₁ ∧ v₁ < v₂ ∧ v₂ < v₃ ∧ v₃ ≤ n + 1 ∧
      S = {a, a + ↑v₁, a + ↑v₂, a + ↑v₃} := by
    intro S hS
    obtain ⟨hQ, i, hsub⟩ := Finset.mem_filter.mp hS
    have hc := (Finset.mem_powersetCard.mp hQ).2
    obtain ⟨a, haS, has⟩ := exists_start_in_mem n S (Finset.card_pos.mp (by omega)) ⟨i, hsub⟩
    obtain ⟨v₁, v₂, v₃, h0, h12, h23, h3lt, hEq⟩ := quad_sorted_from n S hc haS
    have hv3le : v₃ ≤ n + 1 := by
      have := (mem_halfDisk_iff n a (a + ↑v₃)).mp (has (by rw [hEq]; simp))
      rwa [val_add_nat_mod n a v₃ h3lt] at this
    exact ⟨a, haS, v₁, v₂, v₃, h0, h12, h23, hv3le, hEq⟩
  have hα_spec : ∀ S ∈ Q₁ n, ∃ b, IsSecondVertex n S b ∧ α S = flipVertex n S b := by
    intro S hS
    obtain ⟨a, _, v₁, v₂, v₃, h0, h12, h23, h3, hEq⟩ := hQ1_sorted S hS
    have hex : ∃ b, IsSecondVertex n S b := ⟨a + ↑v₁, by rw [hEq]; exact (isSecondVertex_iff_of_sorted n a h0 h12 h23 h3 _).mpr rfl⟩
    refine ⟨Classical.choose hex, Classical.choose_spec hex, ?_⟩
    simp only [α, dif_pos hex]
  have hα_mem : ∀ S ∈ Q₁ n, α S ∈ Q₂ n := by
    intro S hS
    obtain ⟨a, _, v₁, v₂, v₃, h0, h12, h23, h3, hEq⟩ := hQ1_sorted S hS
    obtain ⟨b, hbsec, hαeq⟩ := hα_spec S hS
    have hbeq : b = a + ↑v₁ := by
      rw [hEq] at hbsec; exact (isSecondVertex_iff_of_sorted n a h0 h12 h23 h3 b).mp hbsec
    rw [hαeq, hbeq, hEq]
    exact (image_props n a h0 h12 h23 h3).2.1
  have hα_inj : ∀ S₁ ∈ Q₁ n, ∀ S₂ ∈ Q₁ n, α S₁ = α S₂ → S₁ = S₂ := by
    intro S₁ h1 S₂ h2 heq
    obtain ⟨a₁, _, v₁, v₂, v₃, h01, h121, h231, h31, hE1⟩ := hQ1_sorted S₁ h1
    obtain ⟨b₁, hb1, hα1⟩ := hα_spec S₁ h1
    have hb1eq : b₁ = a₁ + ↑v₁ := by rw [hE1] at hb1; exact (isSecondVertex_iff_of_sorted n a₁ h01 h121 h231 h31 _).mp hb1
    obtain ⟨a₂, _, w₁, w₂, w₃, h02, h122, h232, h32, hE2⟩ := hQ1_sorted S₂ h2
    obtain ⟨b₂, hb2, hα2⟩ := hα_spec S₂ h2
    have hb2eq : b₂ = a₂ + ↑w₁ := by rw [hE2] at hb2; exact (isSecondVertex_iff_of_sorted n a₂ h02 h122 h232 h32 _).mp hb2
    have hTeq : α S₁ = α S₂ := heq
    -- Show antipode b₁ ∉ S₁, antipode b₂ ∉ S₂, flipVertex (α S_i) (antipode b_i) = S_i
    have hflip_inv : ∀ (S : Finset (ZMod (2 * n + 2))) (a : ZMod (2 * n + 2)) (v₁ v₂ v₃ : ℕ),
        0 < v₁ → v₁ < v₂ → v₂ < v₃ → v₃ ≤ n + 1 →
        S = {a, a + ↑v₁, a + ↑v₂, a + ↑v₃} →
        antipode n (a + ↑v₁) ∉ S ∧
          flipVertex n (flipVertex n S (a + ↑v₁)) (antipode n (a + ↑v₁)) = S := by
      intro S a v₁ v₂ v₃ h0 h12 h23 h3 hEq
      have hv1 := val_add_nat_mod n a v₁ (by omega)
      have hv2 := val_add_nat_mod n a v₂ (by omega)
      have hv3 := val_add_nat_mod n a v₃ (by omega)
      have hv1a : (antipode n (a + ↑v₁) - a).val = v₁ + (n + 1) := by
        rw [off_antipode n a (a + ↑v₁), hv1, if_pos (by omega)]
      have hnm : antipode n (a + ↑v₁) ∉ S := by
        rw [hEq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h; have := congrArg (fun x => (x - a).val) h; rw [hv1a, sub_self, ZMod.val_zero] at this; omega
        · intro h; have := congrArg (fun x => (x - a).val) h; rw [hv1a, hv1] at this; omega
        · intro h; have := congrArg (fun x => (x - a).val) h; rw [hv1a, hv2] at this; omega
        · intro h; have := congrArg (fun x => (x - a).val) h; rw [hv1a, hv3] at this; omega
      refine ⟨hnm, ?_⟩
      unfold flipVertex
      rw [antipode_invol, Finset.erase_insert (by simp [Finset.mem_erase, hnm, (antipode_ne n _).symm]),
        Finset.insert_erase (by rw [hEq]; simp)]
    have hinv1 := hflip_inv S₁ a₁ v₁ v₂ v₃ h01 h121 h231 h31 hE1
    have hinv2 := hflip_inv S₂ a₂ w₁ w₂ w₃ h02 h122 h232 h32 hE2
    rw [← hb1eq] at hinv1
    rw [← hb2eq] at hinv2
    have hx_in : antipode n b₂ ∈ α S₁ := by
      rw [heq, hα2]; unfold flipVertex; exact Finset.mem_insert_self _ _
    have hx_nm : antipode n (antipode n b₂) ∉ α S₁ := by
      rw [antipode_invol, heq, hα2]; unfold flipVertex; simp [Finset.mem_erase, hinv2.1, (antipode_ne n b₂).symm]
    have hx_sec : IsSecondVertex n (flipVertex n (α S₁) (antipode n b₂)) (antipode n (antipode n b₂)) := by
      rw [antipode_invol, heq, hα2, hinv2.2]; exact hb2
    have huniq := (image_props n a₁ h01 h121 h231 h31).2.2
    have hEqT : flipVertex n ({a₁, a₁ + ↑v₁, a₁ + ↑v₂, a₁ + ↑v₃}) (a₁ + ↑v₁) = α S₁ := by
      rw [← hE1, ← hb1eq, ← hα1]
    rw [hEqT] at huniq
    have hbeq : antipode n b₂ = a₁ + ↑(v₁ + (n + 1)) := huniq _ hx_in hx_nm hx_sec
    have hant_b1 : antipode n b₁ = a₁ + ↑(v₁ + (n + 1)) := by
      rw [hb1eq]; unfold antipode; push_cast; ring
    have hb_same : b₂ = b₁ := by
      have := congrArg (antipode n) (hbeq.trans hant_b1.symm)
      simpa [antipode_invol] using this
    rw [← hinv1.2, ← hα1, heq, hα2, ← hb_same, hinv2.2]
  have hα_surj : ∀ T ∈ Q₂ n, ∃ S ∈ Q₁ n, α S = T := by
    intro T hT
    obtain ⟨S, hSQ1, b, hbsec, hfl⟩ := exists_preimage n T hT
    obtain ⟨a, _, v₁, v₂, v₃, h0, h12, h23, h3, hE⟩ := hQ1_sorted S hSQ1
    obtain ⟨b', hb'sec, hαeq⟩ := hα_spec S hSQ1
    have hbb' : b = b' := by
      rw [hE] at hbsec hb'sec
      exact ((isSecondVertex_iff_of_sorted n a h0 h12 h23 h3 b).mp hbsec).trans
        ((isSecondVertex_iff_of_sorted n a h0 h12 h23 h3 b').mp hb'sec).symm
    exact ⟨S, hSQ1, by rw [hαeq, ← hbb', hfl]⟩
  have hcard_eq : (Q₁ n).card = (Q₂ n).card :=
    Finset.card_bij (fun S _ => α S) hα_mem hα_inj (fun T hT => by obtain ⟨S, hS, hEq⟩ := hα_surj T hT; exact ⟨S, hS, hEq⟩)
  have hpart : (Q₁ n).card + (Q₂ n).card + (antipodalQuads n).card = (Q n).card := by
    have hsub1 : Q₁ n ⊆ Q n := Finset.filter_subset _ _
    have hsub2 : antipodalQuads n ⊆ Q n \ Q₁ n := by
      intro S hS
      exact Finset.mem_sdiff.mpr ⟨Finset.filter_subset _ _ hS,
        Finset.disjoint_right.mp (disjoint_Q1_anti n) hS⟩
    have hc1 := Finset.card_sdiff_of_subset hsub1
    have hc2 := Finset.card_sdiff_of_subset hsub2
    have hle1 := Finset.card_le_card hsub1
    have hle2 := Finset.card_le_card hsub2
    dsimp [Q₂]
    omega
  have hQcard : (Q n).card = (2 * n + 2).choose 4 := by
    simp [Q, Finset.card_powersetCard, ZMod.card]
  have hcor : 2 * (Q₁ n).card = (2 * n + 2).choose 4 - (n + 1).choose 2 := by
    rw [hQcard, card_antipodalQuads n, ← hcard_eq] at hpart
    omega
  exact ⟨⟨α, hα_spec, hα_mem, hα_inj, hα_surj⟩, hcor, typeC_arith n (Q₁ n).card hcor⟩

