import OMAStatements.S_mo_133310_c2

open Finset OMA.S_mo_133310_c2
namespace Closest
variable {p : ℕ} [Fact p.Prime]

private def large (p : ℕ) [Fact p.Prime] : Finset (Finset (ZMod p)) :=
  univ.filter fun B => 2 ≤ B.card

private lemma countLarge (S : Finset (ZMod p)) :
    ((large p).filter fun C => C ⊆ S).card = 2 ^ S.card - (S.card + 1) := by
  have eq : ((large p).filter fun C => C ⊆ S) =
      S.powerset \ (S.powersetCard 1 ∪ S.powersetCard 0) := by
    ext C
    simp only [large, mem_filter, mem_univ, true_and, mem_sdiff, mem_union,
      mem_powerset, mem_powersetCard]
    by_cases h : C ⊆ S
    · simp only [h, true_and, and_true]
      constructor
      · intro hc he
        rcases he with he | he <;> omega
      · intro hc
        by_contra! hl
        exact hc (by omega)
    · simp [h]
  have sub : S.powersetCard 1 ∪ S.powersetCard 0 ⊆ S.powerset := by
    intro C h
    simp only [mem_union, mem_powersetCard] at h
    exact mem_powerset.mpr (h.elim And.left And.left)
  have dis : Disjoint (S.powersetCard 1) (S.powersetCard 0) := by
    simp only [disjoint_left, mem_powersetCard]
    intro C h k
    omega
  rw [eq, card_sdiff_of_subset sub, card_union_of_disjoint dis]
  simp [card_powersetCard]

private lemma fits (B C U : Finset (ZMod p)) : sums B C ⊆ U ↔ C ⊆ room B U := by
  constructor
  · intro h c hc
    exact mem_filter.mpr ⟨mem_univ _, fun b hb =>
      h (mem_image.mpr ⟨(b,c), mem_product.mpr ⟨hb,hc⟩, rfl⟩)⟩
  · intro h x hx
    obtain ⟨⟨b,c⟩, hbc, rfl⟩ := mem_image.mp hx
    obtain ⟨hb,hc⟩ := mem_product.mp hbc
    exact (mem_filter.mp (h hc)).2 b hb

private def ways (U : Finset (ZMod p)) : ℕ :=
  ∑ B ∈ large p, ((large p).filter fun C => sums B C = U).card

private lemma total (U : Finset (ZMod p)) :
    mass U = ∑ T ∈ U.powerset, ways T := by
  unfold ways
  rw [sum_comm]
  apply sum_congr (s₁ := large p) rfl
  intro B _
  rw [← countLarge]
  have h := sum_fiberwise_of_maps_to (s := (large p).filter fun C => C ⊆ room B U)
    (t := U.powerset) (g := sums B)
    (fun C hc => mem_powerset.mpr ((fits B C U).mpr (mem_filter.mp hc).2))
    (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at h
  rw [← h]
  apply sum_congr rfl
  intro T ht
  congr 1
  ext C
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h =>
    ⟨⟨h.1, (fits B C U).mp (h.2.symm ▸ mem_powerset.mp ht)⟩,h.2⟩⟩

private lemma invert (n : ℕ) (U : Finset (ZMod p)) (hu : U.card < n) :
    coeff n U = ways U := by
  induction n generalizing U with
  | zero => omega
  | succ n ih =>
    have eq : U.powerset = insert U U.ssubsets := by
      ext T
      simp only [mem_powerset, mem_insert, mem_ssubsets, ssubset_iff_subset_ne]
      by_cases h : T = U <;> simp [h]
    have hn : U ∉ U.ssubsets := by simp
    have recEq : ∑ T ∈ U.ssubsets, coeff n T = ∑ T ∈ U.ssubsets, ways T :=
      sum_congr rfl fun T ht => ih T (by
        have := card_lt_card (mem_ssubsets.mp ht)
        omega)
    rw [coeff, total, recEq, eq, sum_insert hn, Nat.add_sub_cancel]

private lemma positive (U : Finset (ZMod p)) :
    0 < coeff (U.card + 1) U ↔ ∃ B C : Finset (ZMod p),
      2 ≤ B.card ∧ 2 ≤ C.card ∧ sums B C = U := by
  rw [invert _ _ (by omega)]
  unfold ways
  constructor
  · intro h
    by_contra! hn
    apply (ne_of_gt h)
    apply sum_eq_zero
    intro B hb
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro C hc
    exact hn B C (mem_filter.mp hb).2 (mem_filter.mp (mem_filter.mp hc).1).2
      (mem_filter.mp hc).2
  · rintro ⟨B,C,hb,hc,rfl⟩
    have b : B ∈ large p := mem_filter.mpr ⟨mem_univ _,hb⟩
    have c : C ∈ large p := mem_filter.mpr ⟨mem_univ _,hc⟩
    exact lt_of_lt_of_le (card_pos (s := (large p).filter fun E => sums B E = sums B C) |>.mpr ⟨C,mem_filter.mpr ⟨c,rfl⟩⟩)
      (single_le_sum (f := fun D => ((large p).filter fun E => sums D E = sums B C).card)
        (fun _ _ => Nat.zero_le _) b)

private lemma possible (U : Finset (ZMod p)) :
    U ∈ OMA.S_mo_133310_c2.support p ↔ ∃ B C : Finset (ZMod p),
      2 ≤ B.card ∧ 2 ≤ C.card ∧ sums B C = U := by
  rw [← positive, OMA.S_mo_133310_c2.support, mem_insert, mem_filter, and_iff_right (mem_univ _)]
  refine ⟨fun h => h.elim ?_ id, Or.inr⟩
  rintro rfl
  have hu : 2 ≤ (univ : Finset (ZMod p)).card := by
    rw [card_univ, ZMod.card]
    exact (Fact.out : p.Prime).two_le
  refine (positive _).mpr ⟨univ,univ,hu,hu,eq_univ_of_forall fun a => ?_⟩
  exact mem_image.mpr ⟨(a,0),mem_product.mpr ⟨mem_univ _,mem_univ _⟩,add_zero a⟩

private lemma best (A B C : Finset (ZMod p)) (hb : 2 ≤ B.card) (hc : 2 ≤ C.card) :
    optimum A ≤ distance A (sums B C) :=
  inf'_le (distance A) ((possible _).mpr ⟨B,C,hb,hc,rfl⟩)

private def misses (A : Finset (ZMod p)) (d : ZMod p) :=
  A.filter fun a => a + d ∉ A

private lemma shift (A : Finset (ZMod p)) (ha : 2 ≤ A.card) (d : ZMod p) (hd : d ≠ 0) :
    optimum A ≤ (misses A d).card := by
  have hpair : 2 ≤ ({0,d} : Finset (ZMod p)).card := by simp [Ne.symm hd]
  apply le_trans (best A A {0,d} ha hpair)
  have sub : A ⊆ sums A {0,d} := by
    intro a h
    exact mem_image.mpr ⟨(a,0),mem_product.mpr ⟨h,by simp⟩,add_zero a⟩
  rw [distance, sdiff_eq_empty_iff_subset.mpr sub, card_empty, add_zero]
  apply le_trans _ (card_image_le (s := misses A d) (f := fun a => a + d))
  apply card_le_card
  intro x hx
  obtain ⟨hx, ho⟩ := mem_sdiff.mp hx
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hx
  obtain ⟨ha',hb⟩ := mem_product.mp h
  change a + b ∉ A at ho
  change b ∈ ({0,d} : Finset (ZMod p)) at hb
  simp only [mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact (ho (by simpa using ha')).elim
  · exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha',ho⟩,rfl⟩

private lemma average (A : Finset (ZMod p)) (ha : 2 ≤ A.card) :
    (p - 1) * optimum A ≤ A.card * (p - A.card) := by
  let D := (univ : Finset (ZMod p)).erase 0
  have row (a : ZMod p) (ha' : a ∈ A) :
      ∑ d ∈ D, (if a + d ∉ A then 1 else 0 : ℕ) = p - A.card := by
    rw [← card_filter]
    have eq : (D.filter fun d => a + d ∉ A).image (fun d => a + d) = univ \ A := by
      ext x
      constructor
      · intro h
        obtain ⟨d,hd,rfl⟩ := mem_image.mp h
        exact mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hd).2⟩
      · intro h
        have hx := (mem_sdiff.mp h).2
        have ne : x - a ≠ 0 := sub_ne_zero.mpr (fun e => hx (e.symm ▸ ha'))
        exact mem_image.mpr ⟨x-a,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,
          by simpa using hx⟩,add_sub_cancel _ _⟩
    have h := congrArg Finset.card eq
    rw [card_image_of_injective _ (add_right_injective a), card_sdiff_of_subset
      (subset_univ A), card_univ, ZMod.card] at h
    exact h
  calc
    _ = ∑ _d ∈ D, optimum A := by simp [D, ZMod.card]
    _ ≤ ∑ d ∈ D, (misses A d).card :=
      sum_le_sum fun d hd => shift A ha d (mem_erase.mp hd).1
    _ = ∑ a ∈ A, (p - A.card) := by
      simp only [misses, card_filter]
      rw [sum_comm]
      exact sum_congr rfl row
    _ = _ := by simp

end Closest

open Closest in
theorem OMA.solution : type_of% @OMA.S_mo_133310_c2.main := by
  intro p inst A
  refine ⟨?_, best A, average A⟩
  have h : (OMA.S_mo_133310_c2.support p).Nonempty := ⟨univ, mem_insert_self _ _⟩
  obtain ⟨U,hu,e⟩ := exists_mem_eq_inf' h (distance A)
  obtain ⟨B,C,hb,hc,rfl⟩ := (possible U).mp hu
  exact ⟨B,C,hb,hc,e.symm⟩
