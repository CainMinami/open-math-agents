import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R2_H2_R1

-- Reduction minimum-matchsticks-for-consecutive-squares.R2.H2.R1.H1.R1 of step minimum-matchsticks-for-consecutive-squares.R2.H2.R1.H1
-- Credit: @S-Cassini-5895
-- Peel off squares 47, 46 and 45. Only the edges of squares 1 through 44
-- outside this fixed board remain to be counted. Swapping the axes lets
-- us order the coordinates of square 45, so a high overlap has just seven
-- possible representatives. The projected caps and slack are kept.

namespace OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H2_R1_H1_R1

open Finset

-- Maximum overlap. Five representatives have a board of size 370.
def H1 : Prop :=
  let E := fun (k : ℕ) (a b : ZMod 144) =>
    ({a, a + k} : Finset (ZMod 144)) ×ˢ ((range k).image fun i : ℕ => b + i)
  let A := E 46 0 0 ∪ E 47 0 0
  let B := fun a b => A ∪ E 45 a b
  let F := fun (x y : ℕ → ZMod 144) => (Icc 1 44).biUnion fun k => E k (x k) (y k)
  let P := fun a x => (B a 0 ∪ F x 0).card
  let R := fun a b x y => (F x y \ B a b).card + (F y x \ B b a).card
  ∀ a b : ZMod 144,
    (a,b) ∈ ({(0,0),(0,1),(0,2),(1,1),(2,2)} : Finset (ZMod 144 × ZMod 144)) →
    ∀ x y : ℕ → ZMod 144,
      419 ≤ min (P a x) (P b y) → min (P a x) (P b y) ≤ 469 →
      max (P a x) (P b y) ≤ 490 → P a x + P b y ≤ 938 →
      370 + R a b x y ≤ P a x + P b y + 42 →
      569 ≤ R a b x y

-- The two other representatives with more than 45 old edges.
def H2 : Prop :=
  let E := fun (k : ℕ) (a b : ZMod 144) =>
    ({a, a + k} : Finset (ZMod 144)) ×ˢ ((range k).image fun i : ℕ => b + i)
  let A := E 46 0 0 ∪ E 47 0 0
  let B := fun a b => A ∪ E 45 a b
  let F := fun (x y : ℕ → ZMod 144) => (Icc 1 44).biUnion fun k => E k (x k) (y k)
  let P := fun a x => (B a 0 ∪ F x 0).card
  let R := fun a b x y => (F x y \ B a b).card + (F y x \ B b a).card
  let S := fun a b => (A ∩ E 45 a b).card + (A ∩ E 45 b a).card
  ∀ a b : ZMod 144,
    ((a,b) = (1,2) ∧ S a b = 89 ∨ (a,b) = (0,46) ∧ S a b = 46) →
    ∀ x y : ℕ → ZMod 144,
      419 ≤ min (P a x) (P b y) → min (P a x) (P b y) ≤ 469 →
      max (P a x) (P b y) ≤ 490 → P a x + P b y ≤ 938 →
      (460 - S a b) + R a b x y ≤ P a x + P b y + 42 →
      479 + S a b ≤ R a b x y

-- Partial contact of at most one side length.
def H3 : Prop :=
  let E := fun (k : ℕ) (a b : ZMod 144) =>
    ({a, a + k} : Finset (ZMod 144)) ×ˢ ((range k).image fun i : ℕ => b + i)
  let A := E 46 0 0 ∪ E 47 0 0
  let B := fun a b => A ∪ E 45 a b
  let F := fun (x y : ℕ → ZMod 144) => (Icc 1 44).biUnion fun k => E k (x k) (y k)
  let P := fun a x => (B a 0 ∪ F x 0).card
  let R := fun a b x y => (F x y \ B a b).card + (F y x \ B b a).card
  let S := fun a b => (A ∩ E 45 a b).card + (A ∩ E 45 b a).card
  ∀ a b : ZMod 144,
    a.val ≤ b.val → 1 ≤ S a b → S a b ≤ 45 →
    ∀ x y : ℕ → ZMod 144,
      419 ≤ min (P a x) (P b y) → min (P a x) (P b y) ≤ 469 →
      max (P a x) (P b y) ≤ 490 → P a x + P b y ≤ 938 →
      (460 - S a b) + R a b x y ≤ P a x + P b y + 42 →
      479 + S a b ≤ R a b x y

-- No contact. The fixed board already contains 460 edges.
def H4 : Prop :=
  let E := fun (k : ℕ) (a b : ZMod 144) =>
    ({a, a + k} : Finset (ZMod 144)) ×ˢ ((range k).image fun i : ℕ => b + i)
  let A := E 46 0 0 ∪ E 47 0 0
  let B := fun a b => A ∪ E 45 a b
  let F := fun (x y : ℕ → ZMod 144) => (Icc 1 44).biUnion fun k => E k (x k) (y k)
  let P := fun a x => (B a 0 ∪ F x 0).card
  let R := fun a b x y => (F x y \ B a b).card + (F y x \ B b a).card
  let S := fun a b => (A ∩ E 45 a b).card + (A ∩ E 45 b a).card
  ∀ a b : ZMod 144,
    a.val ≤ b.val → S a b = 0 →
    ∀ x y : ℕ → ZMod 144,
      419 ≤ min (P a x) (P b y) → min (P a x) (P b y) ≤ 469 →
      max (P a x) (P b y) ≤ 490 → P a x + P b y ≤ 938 →
      460 + R a b x y ≤ P a x + P b y + 42 →
      479 ≤ R a b x y


-- At most one of a and a+45 can be a supporting line of the fixed squares.
-- This gives a 45-edge bound in one orientation, and rules out contact
-- altogether unless the start is on one of six lines.
lemma contact (a b : ZMod 144) :
  let E := fun (k : ℕ) (x y : ZMod 144) =>
    ({x, x + k} : Finset (ZMod 144)) ×ˢ ((range k).image fun i : ℕ => y + i)
  let A := E 46 0 0 ∪ E 47 0 0
  let n := (A ∩ E 45 a b).card
  n ≤ 45 ∧ (a ∉ ({0,1,2,46,47,99} : Finset (ZMod 144)) → n = 0) := by
  intro E A n
  let L : Finset (ZMod 144) := {0,46,47}
  let T : Finset (ZMod 144) := {0,1,2,46,47,99}
  have lines : ∀ z ∈ A, z.1 ∈ L := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · have hx := (mem_product.mp h).1
      simp only [mem_insert, mem_singleton, zero_add] at hx
      rcases hx with hx|hx <;> rw [hx] <;> decide
    · have hx := (mem_product.mp h).1
      simp only [mem_insert, mem_singleton, zero_add] at hx
      rcases hx with hx|hx <;> rw [hx] <;> decide
  have sep : a ∈ L → a + (45 : ℕ) ∉ L := by
    intro h
    simp only [L, mem_insert, mem_singleton] at h
    rcases h with h|h|h <;> subst a <;> decide
  have possible : a ∈ L ∨ a + (45 : ℕ) ∈ L → a ∈ T := by
    rintro (h | h)
    · simp only [L, mem_insert, mem_singleton] at h
      rcases h with h|h|h <;> subst a <;> decide
    · simp only [L, mem_insert, mem_singleton] at h
      rcases h with h|h|h <;> rw [eq_sub_of_add_eq h] <;> decide
  have sides : ∀ z ∈ A ∩ E 45 a b, a ∈ T ∧
      z.1 = (if a ∈ L then a else a + (45 : ℕ)) := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_inter.mp hz
    have hx := (mem_product.mp hb).1
    have h := lines z ha
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with hx|hx
    · rw [hx] at h
      exact ⟨possible (Or.inl h), by rw [if_pos h,hx]⟩
    · rw [hx] at h
      exact ⟨possible (Or.inr h), by rw [if_neg (fun t => sep t h), hx]⟩
  constructor
  · let X : Finset (ZMod 144) := {if a ∈ L then a else a + (45 : ℕ)}
    let Y := (range 45).image fun i : ℕ => b + i
    have sub : A ∩ E 45 a b ⊆ X ×ˢ Y := by
      intro z hz
      exact mem_product.mpr ⟨mem_singleton.mpr (sides z hz).2,
        (mem_product.mp (mem_inter.mp hz).2).2⟩
    have h := card_le_card sub
    rw [card_product, card_singleton, one_mul] at h
    exact h.trans (card_image_le.trans (le_of_eq (card_range 45)))
  · intro h
    exact card_eq_zero.mpr (eq_empty_of_forall_notMem (fun z hz => h (sides z hz).1))

lemma orientedCost (a b : ZMod 144) :
  let E := fun (k : ℕ) (x y : ZMod 144) =>
    ({x, x + k} : Finset (ZMod 144)) ×ˢ ((range k).image fun i : ℕ => y + i)
  let A := E 46 0 0 ∪ E 47 0 0
  (A ∪ E 45 a b).card + (A ∩ E 45 a b).card = 230 := by
  intro E A
  have hA : A.card = 140 := by decide +kernel
  have hp : (E 45 a b).card = 90 := by
    have hpair : a ≠ a + (45 : ℕ) := by
      intro h
      have : (0 : ZMod 144) = (45 : ℕ) := add_left_cancel ((add_zero a).trans h)
      exact (by decide : (0 : ZMod 144) ≠ (45 : ℕ)) this
    have hi : Set.InjOn (fun i : ℕ => b + i) ↑(range 45) := by
      intro i hi j hj he
      have ii : i < 45 := mem_range.mp hi
      have jj : j < 45 := mem_range.mp hj
      have ht := congrArg ZMod.val (add_left_cancel he)
      rwa [ZMod.val_natCast_of_lt (by omega : i < 144),
        ZMod.val_natCast_of_lt (by omega : j < 144)] at ht
    dsimp only [E]
    rw [card_product,card_pair hpair,card_image_of_injOn hi,card_range]
  rw [card_union_add_card_inter,hA,hp]

-- For overlap above 45, both coordinates must be among the six
-- possible line contacts. Check only the resulting six by six table.
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
lemma table :
  let E := fun (k : ℕ) (a b : ZMod 144) =>
    ({a, a + k} : Finset (ZMod 144)) ×ˢ ((range k).image fun i : ℕ => b + i)
  let A := E 46 0 0 ∪ E 47 0 0
  let g := fun a b => (A ∩ E 45 a b).card
  let T : Finset (ZMod 144) := {0,1,2,46,47,99}
  ∀ a ∈ T, ∀ b ∈ T, a.val ≤ b.val →
    let s := g a b + g b a
    s ≤ 45 ∨ (s = 90 ∧ (a,b) ∈ ({(0,0),(0,1),(0,2),(1,1),(2,2)} : Finset (ZMod 144 × ZMod 144))) ∨
      (s = 89 ∧ (a,b) = (1,2)) ∨ (s = 46 ∧ (a,b) = (0,46)) := by
  intro E A g T
  -- Split the old board into disjoint rectangles and count in each
  -- coordinate separately, so the kernel only intersects short intervals.
  let I := fun (k : ℕ) (b : ZMod 144) => (range k).image fun i : ℕ => b + i
  let X := fun a : ZMod 144 => ({a, a + (45 : ℕ)} : Finset (ZMod 144))
  let L : Finset (ZMod 144) := {46}
  let M : Finset (ZMod 144) := {0,47}
  have split : A = L ×ˢ I 46 0 ∪ M ×ˢ I 47 0 := by decide +kernel
  have sep : Disjoint (L ×ˢ I 46 0) (M ×ˢ I 47 0) :=
    disjoint_product.mpr (Or.inl (by decide : Disjoint L M))
  have count (a b : ZMod 144) : g a b =
      (L ∩ X a).card * (I 46 0 ∩ I 45 b).card +
      (M ∩ X a).card * (I 47 0 ∩ I 45 b).card := by
    change (A ∩ (X a ×ˢ I 45 b)).card = _
    rw [split,union_inter_distrib_right,
      card_union_of_disjoint ((sep.mono_left inter_subset_left).mono_right inter_subset_left),
      product_inter_product,product_inter_product,card_product,card_product]
  simp only [count]
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H2_R1.H1 := by
  intro h₁ h₂ h₃ h₄
  unfold OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H2_R1.H1
  intro D x y x47 y47 x46 y46 hlow hord hsmall hbig hsum hslack
  let E := fun (k : ℕ) (a b : ZMod 144) =>
    ({a, a + k} : Finset (ZMod 144)) ×ˢ ((range k).image fun i : ℕ => b + i)
  let A := E 46 0 0 ∪ E 47 0 0
  let B := fun a b => A ∪ E 45 a b
  let F := fun (x y : ℕ → ZMod 144) => (Icc 1 44).biUnion fun k => E k (x k) (y k)
  let P := fun a x => (B a 0 ∪ F x 0).card
  let R := fun a b x y => (F x y \ B a b).card + (F y x \ B b a).card
  let S := fun a b => (A ∩ E 45 a b).card + (A ∩ E 45 b a).card
  let N := fun a b u v => (B a b ∪ F u v).card + (B b a ∪ F v u).card
  have peel (u v : ℕ → ZMod 144)
      (u47 : u 47 = 0) (v47 : v 47 = 0) (u46 : u 46 = 0) (v46 : v 46 = 0) :
      D u v = B (u 45) (v 45) ∪ F u v := by
    change ((Icc 1 47).biUnion fun k => E k (u k) (v k)) = _
    have cut : Icc 1 47 = insert 45 (insert 46 (insert 47 (Icc 1 44 : Finset ℕ))) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [cut,biUnion_insert,biUnion_insert,biUnion_insert,u47,v47,u46,v46]
    change E 45 (u 45) (v 45) ∪ (E 46 0 0 ∪ (E 47 0 0 ∪ F u v)) =
      ((E 46 0 0 ∪ E 47 0 0) ∪ E 45 (u 45) (v 45)) ∪ F u v
    ac_rfl
  have ordered (a b : ZMod 144) (hab : a.val ≤ b.val) (u v : ℕ → ZMod 144)
      (lo : 419 ≤ min (P a u) (P b v)) (sm : min (P a u) (P b v) ≤ 469)
      (big : max (P a u) (P b v) ≤ 490) (tot : P a u + P b v ≤ 938)
      (sl : N a b u v ≤ P a u + P b v + 42) :
      939 ≤ N a b u v := by
    have join (s t : Finset (ZMod 144 × ZMod 144)) :
        (s ∪ t).card = s.card + (t \ s).card := by
      have h := card_union_add_card_inter t s
      have k := card_sdiff_add_card_inter t s
      rw [union_comm t s] at h
      omega
    have count : N a b u v + S a b = 460 + R a b u v := by
      have f : (B a b).card + (A ∩ E 45 a b).card = 230 := orientedCost a b
      have g : (B b a).card + (A ∩ E 45 b a).card = 230 := orientedCost b a
      dsimp only [N,S,R]
      rw [join (B a b) (F u v),join (B b a) (F v u)]
      omega
    by_cases small : S a b ≤ 45
    · by_cases zero : S a b = 0
      · have hs : 460 + R a b u v ≤ P a u + P b v + 42 := by omega
        have h : 479 ≤ R a b u v := h₄ a b hab zero u v lo sm big tot hs
        omega
      · have pos : 1 ≤ S a b := by omega
        have hs : 460 - S a b + R a b u v ≤ P a u + P b v + 42 := by omega
        have h : 479 + S a b ≤ R a b u v := h₃ a b hab pos small u v lo sm big tot hs
        omega
    · let T : Finset (ZMod 144) := {0,1,2,46,47,99}
      have ha : a ∈ T := by
        by_contra hn
        have z : (A ∩ E 45 a b).card = 0 := (contact a b).2 hn
        have k : (A ∩ E 45 b a).card ≤ 45 := (contact b a).1
        exact small (by dsimp only [S]; omega)
      have hb : b ∈ T := by
        by_contra hn
        have z : (A ∩ E 45 b a).card = 0 := (contact b a).2 hn
        have k : (A ∩ E 45 a b).card ≤ 45 := (contact a b).1
        exact small (by dsimp only [S]; omega)
      have high : (S a b = 90 ∧ (a,b) ∈
          ({(0,0),(0,1),(0,2),(1,1),(2,2)} : Finset (ZMod 144 × ZMod 144))) ∨
          (S a b = 89 ∧ (a,b) = (1,2)) ∨ (S a b = 46 ∧ (a,b) = (0,46)) :=
        (table a ha b hb hab).resolve_left small
      rcases high with ⟨n,place⟩ | other
      · have hs : 370 + R a b u v ≤ P a u + P b v + 42 := by omega
        have h : 569 ≤ R a b u v := h₁ a b place u v lo sm big tot hs
        omega
      · have upper : S a b ≤ 89 := by rcases other with h|h <;> omega
        have hs : 460 - S a b + R a b u v ≤ P a u + P b v + 42 := by omega
        have h : 479 + S a b ≤ R a b u v :=
          h₂ a b (other.imp And.symm And.symm) u v lo sm big tot hs
        omega
  have px : (D x 0).card = P (x 45) x := by rw [peel x 0 x47 rfl x46 rfl]; rfl
  have py : (D y 0).card = P (y 45) y := by rw [peel y 0 y47 rfl y46 rfl]; rfl
  rw [px] at hlow hord hsmall hsum hslack
  rw [py] at hord hbig hsum hslack
  rw [peel x y x47 y47 x46 y46,peel y x y47 x47 y46 x46] at hslack ⊢
  rcases le_total (x 45).val (y 45).val with hxy|hyx
  · exact ordered (x 45) (y 45) hxy x y
      (by rw [min_eq_left hord]; exact hlow) (by rw [min_eq_left hord]; exact hsmall)
      (by rw [max_eq_right hord]; exact hbig) hsum hslack
  · rw [Nat.add_comm] at hsum ⊢
    rw [Nat.add_comm _ ((B (y 45) (x 45) ∪ F y x).card), Nat.add_comm (P (x 45) x)] at hslack
    exact ordered (y 45) (x 45) hyx y x
      (by rw [min_eq_right hord]; exact hlow) (by rw [min_eq_right hord]; exact hsmall)
      (by rw [max_eq_left hord]; exact hbig) hsum hslack

end OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H2_R1_H1_R1
