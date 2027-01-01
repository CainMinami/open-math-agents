import OMAStatements.S_mo_312110_c2
open Finset OMA.S_mo_312110_c2
open scoped Pointwise

namespace TripleCount

/-- Encode each triple by six distinct incidences (a,t) with a+t in the target set.
For x+y=z, signs distinguish the four incidences involving z.
For x+y+z=n, every ordered pair has positive second coordinate. -/
private def edge (p : Fin 6 × ℤ × ℤ × ℤ) : ℤ × ℤ :=
  let (i,x,y,z) := p
  if x + y = z then ![(x,y),(y,x),(x,-z),(y,-z),(z,-x),(z,-y)] i
  else ![(x,y),(y,x),(x,z),(y,z),(z,x),(z,y)] i

private def shifts (L : Finset ℤ) := L ∪ -L
private def targets (n : ℕ) (L : Finset ℤ) :=
  shifts L ∪ L.image (fun z => (n : ℤ) - z)

private def nbr (n : ℕ) (L : Finset ℤ) (x : ℤ) :=
  (shifts L).filter fun t => x + t ∈ targets n L

set_option maxHeartbeats 4000000 in
private lemma count (n : ℕ) (L : Finset ℤ)
    (hL : L ⊆ Icc 1 (↑((n - 1) / 2) : ℤ)) :
    6 * (triples n L).card ≤ ∑ x ∈ L, (nbr n L x).card := by
  let E := (L ×ˢ shifts L).filter fun p => p.1 + p.2 ∈ targets n L
  have he : (univ ×ˢ triples n L : Finset (Fin 6 × ℤ × ℤ × ℤ)).card ≤ E.card := by
    apply card_le_card_of_injOn edge
    · rintro ⟨i,x,y,z⟩ hp
      simp only [mem_coe, mem_product, mem_filter, triples] at hp
      obtain ⟨_, ⟨hx,hy,hz⟩, _, _, h⟩ := hp
      have pos : ∀ a ∈ L, a ∈ shifts L := fun a ha => mem_union_left _ ha
      have neg : ∀ a ∈ L, -a ∈ shifts L :=
        fun a ha => mem_union_right _ (mem_neg.mpr ⟨a,ha,rfl⟩)
      have tp : ∀ a ∈ L, a ∈ targets n L := fun a ha => mem_union_left _ (pos a ha)
      have tn : ∀ a ∈ L, -a ∈ targets n L := fun a ha => mem_union_left _ (neg a ha)
      have tr : ∀ a ∈ L, (n : ℤ) - a ∈ targets n L :=
        fun a ha => mem_union_right _ (mem_image_of_mem _ ha)
      simp only [mem_coe, E, mem_filter, mem_product, edge]
      split
      · fin_cases i <;> simp <;> grind
      · fin_cases i <;> simp <;> grind
    · have bounds : ∀ a ∈ L, 0 < a ∧ 2*a < (n : ℤ) := by
        intro a ha
        have := mem_Icc.mp (hL ha)
        omega
      rintro ⟨i,x,y,z⟩ hp ⟨j,u,v,w⟩ hq eq
      simp only [mem_coe, mem_product, mem_filter, triples] at hp hq
      obtain ⟨_, ⟨hx,hy,hz⟩, hxy, hyz, h⟩ := hp
      obtain ⟨_, ⟨hu,hv,hw⟩, huv, hvw, g⟩ := hq
      have bx := bounds x hx
      have bu := bounds u hu
      have bz := bounds z hz
      have bw := bounds w hw
      simp only [edge] at eq
      split_ifs at eq <;> fin_cases i <;> fin_cases j <;>
        simp at eq ⊢ <;> omega
  rw [card_product, card_univ, Fintype.card_fin] at he
  refine he.trans ?_
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := L)
    (s := E) (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)]
  apply sum_le_sum
  intro x _
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨y,t⟩ hp
    simp only [mem_coe, E, mem_filter, mem_product] at hp
    exact mem_filter.mpr ⟨hp.1.1.2, hp.2 ▸ hp.1.2⟩
  · rintro ⟨y,t⟩ hp ⟨z,u⟩ hq heq
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) heq

private lemma shifts_bound (L : Finset ℤ) : (shifts L).card ≤ 2 * L.card := by
  simpa [shifts, two_mul] using card_union_le L (-L)

private def coreSet (n : ℕ) (L : Finset ℤ) :=
  L.filter fun x => 5 * L.card ≤ 4 * (nbr n L x).card

/-- Average the degrees, using the upper bound 2|L| on the core. -/
private lemma many (n : ℕ) (L : Finset ℤ)
    (hL : L ⊆ Icc 1 (↑((n - 1) / 2) : ℤ))
    (hl : 12 ≤ L.card)
    (hb : L.card * (L.card - 1) < 4 * (triples n L).card) :
    L.card ≤ 8 * (coreSet n L).card := by
  have hu : 4 * (∑ x ∈ L, (nbr n L x).card) ≤
      L.card * (5 * L.card) + 3 * L.card * (coreSet n L).card := by
    let P := fun x => 5 * L.card ≤ 4 * (nbr n L x).card
    calc
      _ ≤ ∑ x ∈ L, (5 * L.card + 3 * L.card * (if P x then 1 else 0)) := by
        rw [mul_sum]
        apply sum_le_sum
        intro x _
        have hx : (nbr n L x).card ≤ 2 * L.card :=
          (card_le_card (filter_subset _ _)).trans (shifts_bound L)
        unfold P
        split <;> simp <;> omega
      _ = _ := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, sum_boole]
        rfl
  have hc := count n L hL
  have he : L.card * (L.card - 1) = L.card * L.card - L.card := by
    rw [Nat.mul_sub, mul_one]
  have hp : L.card ≤ L.card * L.card := by nlinarith
  have hb' : L.card * L.card < 4 * (triples n L).card + L.card := by omega
  by_contra! h
  have hm := Nat.mul_le_mul_left L.card hl
  have hn := Nat.mul_le_mul_left L.card h.le
  linarith only [hu, hc, hb', hm, hn]

/-- For each sum x+y in the core, opposite shifts t and -t yield distinct
representations (x+t)+(y-t) in the target set. Count these by their sum. -/
private lemma small (n : ℕ) (L : Finset ℤ) (hl : 0 < L.card) :
    (coreSet n L + coreSet n L).card ≤ 18 * L.card := by
  let T := targets n L
  let A := coreSet n L
  have ht : T.card ≤ 3 * L.card := by
    have hi : (L.image (fun z => (n : ℤ) - z)).card ≤ L.card := card_image_le
    exact (card_union_le _ _).trans (by have := shifts_bound L; omega)
  have hf : ∀ s ∈ A + A,
      L.card ≤ 2 * ((T ×ˢ T).filter fun p => p.1 + p.2 = s).card := by
    intro s hs
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hs
    let U := nbr n L x
    let V := -(nbr n L y)
    have hu : U ∪ V ⊆ shifts L := by
      apply union_subset (filter_subset _ _)
      intro t ht'
      obtain ⟨a,ha,rfl⟩ := mem_neg.mp ht'
      have ha' : a ∈ shifts L := (mem_filter.mp ha).1
      rcases mem_union.mp ha' with h | h
      · exact mem_union_right _ (mem_neg.mpr ⟨a,h,rfl⟩)
      · obtain ⟨b,hb,rfl⟩ := mem_neg.mp h
        rw [neg_neg]
        exact mem_union_left _ hb
    have hc : L.card ≤ 2 * (U ∩ V).card := by
      have h1 : 5 * L.card ≤ 4 * U.card := (mem_filter.mp hx).2
      have h2 : 5 * L.card ≤ 4 * V.card := by
        rw [show V = -nbr n L y from rfl, card_neg]
        exact (mem_filter.mp hy).2
      have h3 := (card_le_card hu).trans (shifts_bound L)
      have h4 := card_union_add_card_inter U V
      omega
    refine hc.trans (Nat.mul_le_mul_left _ ?_)
    apply card_le_card_of_injOn (fun t => (x+t,y + -t))
    · intro t h
      obtain ⟨htx,hty⟩ := mem_inter.mp h
      have hm : -t ∈ nbr n L y := by
        obtain ⟨a,ha,rfl⟩ := mem_neg.mp hty
        simpa using ha
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp htx).2,
        (mem_filter.mp hm).2⟩, by dsimp; omega⟩
    · intro t _ u _ he
      exact add_left_cancel (congrArg Prod.fst he : x + t = x + u)
  have hsum := sum_le_sum hf
  rw [sum_const, smul_eq_mul, ← mul_sum, sum_card_fiberwise_eq_card_filter] at hsum
  have hbound := hsum.trans (Nat.mul_le_mul_left 2 (card_filter_le _ _))
  rw [card_product] at hbound
  apply Nat.le_of_mul_le_mul_right _ hl
  change (A + A).card * L.card ≤ _
  nlinarith [Nat.mul_le_mul ht ht]

end TripleCount

open TripleCount in
theorem OMA.solution : type_of% @OMA.S_mo_312110_c2.main := by
  intro c n ℓ L _ _ hl hL hcard _ hb
  subst ℓ
  by_cases h : 12 ≤ L.card
  · exact ⟨coreSet n L, filter_subset _ _, many n L hL h hb,
      (small n L hl).trans (by have := many n L hL h hb; omega)⟩
  · exact ⟨L, Subset.rfl, by omega, card_add_le.trans
      (Nat.mul_le_mul_right _ (by omega))⟩
