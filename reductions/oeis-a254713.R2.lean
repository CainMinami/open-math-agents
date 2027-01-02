import OMAStatements.S_oeis_a254713

/-!
# Two sieve estimates for distinct Goldbach parts

Source: https://oeis.org/A254713
Credit: @winsid96

Compare ordered decompositions into odd integers with no prime factor
at most the fourth root of the respective summand (B) and the stronger
cutoff at the two-fifths power (A). A composite in A has a least factor
between this cutoff and the square root. Charge it on either side.

The parity observation was also made by @sarrazola on the desk. The
finite range and the counting argument are proved here. H1 and H2
are proposed estimates, both open.
-/

namespace OMA.R_oeis_a254713_R2

open Finset OMA.S_oeis_a254713

/-- On the two halves of the summand set, complementation reverses the cut. -/
lemma paired (k : ℕ) (A : Finset ℕ) (h : ∀ m ∈ A, m ≤ 2*k)
    (hc : ∀ m ∈ A, 2*k-m ∈ A) (h0 : k ∉ A) : Even A.card := by
  have hb : (A.filter (fun m => m < k)).card =
      (A.filter (fun m => ¬ m < k)).card := by
    refine card_bij' (fun m _ => 2*k-m) (fun m _ => 2*k-m) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm, hx⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨hc m hm,by omega⟩
    · intro m hm
      obtain ⟨hm, hx⟩ := mem_filter.mp hm
      have hm' : m ≠ k := fun e => h0 (e ▸ hm)
      have hmk := h m hm
      exact mem_filter.mpr ⟨hc m hm,by omega⟩
    · intro m hm
      exact Nat.sub_sub_self (h m (mem_filter.mp hm).1)
    · intro m hm
      exact Nat.sub_sub_self (h m (mem_filter.mp hm).1)
  refine ⟨(A.filter (fun m => m < k)).card, ?_⟩
  exact (card_filter_add_card_filter_not (s := A) (fun m => m < k)).symm.trans
    (congrArg (fun n => (A.filter (fun m => m < k)).card + n) hb.symm)

lemma prime_count (k : ℕ) (h : ¬ k.Prime) (hp : (goldbachParts k).Prime) :
    goldbachParts k = 2 := by
  apply hp.even_iff.mp
  unfold goldbachParts
  apply paired k
  · intro m hm
    exact (mem_range.mp (mem_filter.mp hm).1).le
  · intro m hm
    obtain ⟨hr, hm, hm'⟩ := mem_filter.mp hm
    have hm0 := hm.pos
    have hmk := mem_range.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hm',by rwa [Nat.sub_sub_self hmk.le]⟩
  · intro hk
    exact h (mem_filter.mp hk).2.1

/-- A finite pair sieve. Each failure of primality on one side is charged to
the same exceptional set, reflected about k for failures on the right. -/
lemma sieve (k : ℕ) (A : Finset ℕ)
    (ha : ∀ m ∈ A, 0 < m ∧ m < 2*k ∧ 2*k-m ∈ A) :
    A.card ≤ goldbachParts k + 2 * (A.filter (fun m => m.minFac^2 ≤ m)).card := by
  let C := A.filter (fun m => m.minFac^2 ≤ m)
  let P := (range (2*k)).filter fun m => m.Prime ∧ (2*k-m).Prime
  have hs : A ⊆ P ∪ (C ∪ C.image (fun m => 2*k-m)) := by
    intro m hm
    obtain ⟨h1,h2,h3⟩ := ha m hm
    by_cases hp : m.Prime
    · by_cases hq : (2*k-m).Prime
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr h2,hp,hq⟩)
      refine mem_union_right _ (mem_union_right _ ?_)
      exact mem_image.mpr ⟨2*k-m,mem_filter.mpr
        ⟨h3,Nat.minFac_sq_le_self (Nat.sub_pos_of_lt h2) hq⟩, Nat.sub_sub_self h2.le⟩
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hm,Nat.minFac_sq_le_self h1 hp⟩))
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  rw [two_mul C.card]
  exact Nat.add_le_add le_rfl ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))

/-- Exhibiting two different lower parts suffices. Their first complement
is a third part, even if the second partition is diagonal. -/
lemma three (k p q : ℕ) (h : p < q ∧ q ≤ k ∧ p.Prime ∧ (2*k-p).Prime ∧
    q.Prime ∧ (2*k-q).Prime) : 2 < goldbachParts k := by
  obtain ⟨hpq,hqk,hp,hp',hq,hq'⟩ := h
  let S := (range (2*k)).filter fun m => m.Prime ∧ (2*k-m).Prime
  have hpos := hp.pos
  have pS : p ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hp'⟩
  have qS : q ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), hq, hq'⟩
  have rS : 2*k-p ∈ S := mem_filter.mpr
    ⟨mem_range.mpr (by omega),hp',by rwa [Nat.sub_sub_self (by omega : p ≤ 2*k)]⟩
  change 2 < S.card
  exact two_lt_card_iff.mpr ⟨p,q,2*k-p,pS,qS,rS,hpq.ne,by omega,by omega⟩

-- The two lower parts for each k = 7,...,99. A missing list entry defaults
-- to (0,0), which cannot pass the strict comparison.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
lemma small (k : ℕ) (h : k < 100) (h6 : 6 < k) : 2 < goldbachParts k := by
  let pairs : List (ℕ × ℕ) := [
    (3,7), (3,5), (5,7), (3,7), (3,5), (5,7), (3,7), (5,11), (7,11), (3,13),
    (3,5), (5,7), (7,19), (3,11), (5,11), (3,7), (3,5), (5,7), (3,7), (5,11),
    (7,11), (3,13), (5,11), (7,13), (3,19), (3,5), (5,7), (7,31), (3,11), (5,11),
    (3,7), (3,5), (5,7), (7,13), (3,11), (5,11), (3,7), (5,17), (7,11), (3,13),
    (5,11), (7,13), (19,31), (3,11), (5,13), (3,7), (3,5), (5,7), (3,7), (3,5),
    (5,7), (3,7), (5,11), (7,11), (13,19), (11,17), (13,17), (19,31), (3,17), (5,19),
    (3,7), (5,23), (7,11), (3,13), (3,5), (5,7), (7,19), (11,17), (11,13), (3,13),
    (3,5), (5,7), (7,19), (3,11), (5,11), (7,13), (3,17), (5,11), (3,7), (5,23),
    (7,11), (3,13), (5,11), (7,13), (3,19), (3,5), (5,7), (7,31), (11,17), (11,13),
    (3,13), (3,5), (5,7)]
  have H : ∀ i : Fin 93,
      let j := i.val + 7
      let z := pairs[i.val]?.getD (0,0)
      z.1 < z.2 ∧ z.2 ≤ j ∧ z.1.Prime ∧ (2*j-z.1).Prime ∧
        z.2.Prime ∧ (2*j-z.2).Prime := by
    unfold pairs
    decide +kernel
  let i : Fin 93 := ⟨k-7,by omega⟩
  have h' : 2 < goldbachParts (i.val+7) := three (i.val+7) _ _ (H i)
  rwa [show i.val+7=k by change k-7+7=k; omega] at h'

/-- The stronger sieve retains more than one third of the shallow count,
with enough room for the two exceptional ordered parts. -/
def H1 : Prop :=
  ∀ k : ℕ, 100 ≤ k →
    let A := (range (2*k)).filter fun m =>
      (1 < m ∧ m % 2 = 1 ∧ m^2 < m.minFac^5) ∧
      (1 < 2*k-m ∧ (2*k-m) % 2 = 1 ∧ (2*k-m)^2 < (2*k-m).minFac^5)
    let B := (range (2*k)).filter fun m =>
      (1 < m ∧ m % 2 = 1 ∧ m < m.minFac^4) ∧
      (1 < 2*k-m ∧ (2*k-m) % 2 = 1 ∧ 2*k-m < (2*k-m).minFac^4)
    B.card + 6 < 3 * A.card

/-- A medium least divisor on the first side occurs at most once per
six ordered survivors of the shallow sieve. -/
def H2 : Prop :=
  ∀ k : ℕ, 100 ≤ k →
    let A := (range (2*k)).filter fun m =>
      (1 < m ∧ m % 2 = 1 ∧ m^2 < m.minFac^5) ∧
      (1 < 2*k-m ∧ (2*k-m) % 2 = 1 ∧ (2*k-m)^2 < (2*k-m).minFac^5)
    let B := (range (2*k)).filter fun m =>
      (1 < m ∧ m % 2 = 1 ∧ m < m.minFac^4) ∧
      (1 < 2*k-m ∧ (2*k-m) % 2 = 1 ∧ 2*k-m < (2*k-m).minFac^4)
    6 * (A.filter (fun m => m.minFac^2 ≤ m)).card ≤ B.card

lemma many (h1 : H1) (h2 : H2) (k : ℕ) (hk : 100 ≤ k) :
    2 < goldbachParts k := by
  let A := (range (2*k)).filter fun m =>
    (1 < m ∧ m % 2 = 1 ∧ m^2 < m.minFac^5) ∧
    (1 < 2*k-m ∧ (2*k-m) % 2 = 1 ∧ (2*k-m)^2 < (2*k-m).minFac^5)
  let B := (range (2*k)).filter fun m =>
    (1 < m ∧ m % 2 = 1 ∧ m < m.minFac^4) ∧
    (1 < 2*k-m ∧ (2*k-m) % 2 = 1 ∧ 2*k-m < (2*k-m).minFac^4)
  have hA : B.card + 6 < 3 * A.card := h1 k hk
  have hB : 6 * (A.filter (fun m => m.minFac^2 ≤ m)).card ≤ B.card := h2 k hk
  have h := sieve k A (by
    intro m hm
    obtain ⟨hr,hl,hu⟩ := mem_filter.mp hm
    have hlt := mem_range.mp hr
    have hpos := hl.1
    refine ⟨by omega, hlt, mem_filter.mpr ⟨mem_range.mpr (by omega),hu,?_⟩⟩
    rwa [Nat.sub_sub_self hlt.le])
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a254713.main := by
  intro h1 h2 k hp hk
  by_contra hc
  have ht := prime_count k hc hp
  rcases lt_or_ge k 100 with h|h
  · exact (small k h hk).ne ht.symm
  · exact (many h1 h2 k h).ne ht.symm

end OMA.R_oeis_a254713_R2
