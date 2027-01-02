import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1

/-!
# Twelve residual vertices in the 13-vertex EFL problem

This is the final interval of the key in this reduction. After removing a
distinguished edge, relabel the support by the first twelve points. The size
and incidence budget allow up to two quadruples and no larger residual edge.

For the ordinary levels, certify addition of each possible next edge by a
permutation to a representative. A dictionary stores 4,924 different
permutations for the 11,932 transitions. For seven to ten triples choose an earliest
seven-edge full-support subfamily up to relabelling. Such a subfamily exists:
in a minimal cover each edge has a private point. Eight private points would
leave only four vertices to supply at least eight distinct pairs.

A swap to an earlier representative rules out an extension. For the others,
check joint compatibility of up to three additional edges with a table of
twelve colours. Pairwise compatibility is cached as bit masks and their
intersections certify the choices for triples. The tables account for uncovered pairs on all 13 points.
A separate colour is available when putting the distinguished edge back.
All the finite certificates and coverage arguments are checked by Lean.

For the known SAT result on this range see Kirchweger, Peitl and Szeider,
SAT 2023, Proposition 9 and Theorem 14, doi:10.4230/LIPIcs.SAT.2023.13.
This formal construction develops our smaller-support proofs #325575,
#325640 and #326129. Codex and its subagents designed the tables and
implemented the formalization, with earlier combinatorial input from
ChatGPT 6.3 Astra Pro.
-/

namespace Twelve20
open Finset
abbrev Edge := Finset (Fin 13)
abbrev Family := Finset Edge
def Lin (F : Family) := ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1
def n4 (F : Family) := (F.filter fun a => a.card = 4).card
def O0 : Edge := ∅
def I12 : Edge := {0,1,2,3,4,5,6,7,8,9,10,11}
def completed (F : Family) : Family :=
  F ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a)
def Good (F : Family) : Prop :=
  ∃ c : Edge → Fin 13, ∀ A B : Edge, A ∈ completed F → B ∈ completed F →
    A ≠ B → (A ∩ B).Nonempty → c A ≠ c B
def relabel (e : Fin 13 ≃ Fin 13) (F : Family) : Family :=
  F.image (Finset.map e.toEmbedding)

def edge (n : ℕ) : Edge := univ.filter fun v : Fin 13 => n.testBit v.val
def fam (xs : List ℕ) : Family := (xs.map edge).toFinset

theorem bit_mem {x : Fin 13} {n : ℕ} : x ∈ edge n ↔ n.testBit x.val = true := by
  simp [edge]

theorem in_fam {a : Edge} {xs : List ℕ} : a ∈ fam xs ↔ ∃ x ∈ xs, edge x = a := by
  simp [fam]

theorem and_edge (a b : ℕ) : edge (a &&& b) = edge a ∩ edge b := by
  ext i
  simp [bit_mem]

theorem or_edge (a b : ℕ) : edge (a ||| b) = edge a ∪ edge b := by
  ext i
  simp [bit_mem]

theorem empty_edge : edge 0 = ∅ := by
  ext i
  simp [bit_mem]

theorem single_edge (v : Fin 13) : edge (2 ^ v.val) = {v} := by
  ext i
  simp only [bit_mem, Nat.testBit_two_pow, decide_eq_true_eq, mem_singleton]
  exact ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩

theorem eq_low (a b : ℕ) (e : edge a = edge b) : a % 8192 = b % 8192 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (a % 2^13).testBit i = (b % 2^13).testBit i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases lt : i < 13
  · have h : (⟨i,lt⟩ : Fin 13) ∈ edge a ↔ (⟨i,lt⟩ : Fin 13) ∈ edge b := by rw [e]
    simp only [bit_mem] at h
    simp only [lt, decide_true, Bool.true_and]
    exact Bool.eq_iff_iff.mpr h
  · simp [lt]

def tiny (v : ℕ) : Bool :=
  let z := v % 8192
  (z &&& (z-1)) == 0
def compatible (xs : List ℕ) (e : ℕ) : Bool :=
  xs.all fun f => tiny (f &&& e)
def safe (a b : ℕ) : Bool :=
  let z := (a &&& b) % 8192
  (z == 0) || !tiny (a &&& b)

theorem singleton_data (v : ℕ) (one : (edge v).card = 1) :
    v % 8192 ≠ 0 ∧ tiny v = true := by
  obtain ⟨i,hi⟩ := card_eq_one.mp one
  have q := eq_low v (2 ^ i.val) (hi.trans (single_edge i).symm)
  have lt : (2 : ℕ)^i.val < 8192 := by
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) i.isLt
  rw [Nat.mod_eq_of_lt lt] at q
  unfold tiny
  simp only [q,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self,beq_self_eq_true,and_true]
  exact Nat.ne_of_gt (Nat.pow_pos (by decide))

theorem compatible_ok (xs : List ℕ) (e : ℕ)
    (h : ∀ a ∈ fam xs, (a ∩ edge e).card ≤ 1) : compatible xs e = true := by
  apply List.all_eq_true.mpr
  intro f hf
  have small : (edge (f &&& e)).card ≤ 1 := by
    rw [and_edge]
    exact h _ (in_fam.mpr ⟨f,hf,rfl⟩)
  by_cases z : (edge (f &&& e)).card = 0
  · have q := eq_low _ 0 ((card_eq_zero.mp z).trans empty_edge.symm)
    simp [tiny,q]
  · exact (singleton_data _ (by omega : (edge (f &&& e)).card = 1)).2

theorem safe_ok (a b : ℕ) (h : safe a b = true) : (edge a ∩ edge b).card ≠ 1 := by
  rw [← and_edge]
  intro one
  obtain ⟨hne,ht⟩ := singleton_data _ one
  simp [safe,hne,ht] at h

def joinMasks (xs : List ℕ) : ℕ := xs.foldr (fun v z => v ||| z) 0

theorem joinMasks_ok (xs : List ℕ) : edge (joinMasks xs) = (fam xs).biUnion id := by
  induction xs with
  | nil => simp [joinMasks,empty_edge,fam]
  | cons v xs ih =>
    change edge (v ||| joinMasks xs) = _
    rw [or_edge, ih]
    simp [fam]

theorem iCode : edge 4095 = I12 := by decide
theorem oCode : edge 0 = O0 := by decide

def pushBits (f : Fin 13 → Fin 13) (a : ℕ) (L : List (Fin 13)) : ℕ :=
  L.foldr (fun v r => if a.testBit v.val then 2 ^ (f v).val ||| r else r) 0

theorem pushBits_ok (f : Fin 13 → Fin 13) (a : ℕ) (L : List (Fin 13)) :
    edge (pushBits f a L) = (L.toFinset ∩ edge a).image f := by
  induction L with
  | nil => simp [pushBits,empty_edge]
  | cons v L ih =>
    change edge (if a.testBit v.val then 2^(f v).val ||| pushBits f a L
      else pushBits f a L) = _
    rw [List.toFinset_cons]
    by_cases h : v ∈ edge a
    · rw [if_pos (bit_mem.mp h),or_edge,ih,single_edge]
      rw [insert_inter_of_mem h, image_insert, singleton_union]
    · rw [if_neg (fun h' => h (bit_mem.mpr h')), ih,insert_inter_of_notMem h]

def perm (n : ℕ) (v : Fin 13) : Fin 13 :=
  if v.val < 12 then ⟨n / 12^v.val % 12, by
    have := Nat.mod_lt (n/12^v.val) (by decide : 0 < 12)
    omega⟩ else v
-- The expansion of pushBits below is definitionally equal to its fold.
def applyMask (n a : ℕ) : ℕ :=
  let r12 := if a.testBit 12 then 4096 ||| 0 else 0
  let r11 := if a.testBit 11 then 2^(n/743008370688%12) ||| r12 else r12
  let r10 := if a.testBit 10 then 2^(n/61917364224%12) ||| r11 else r11
  let r9 := if a.testBit 9 then 2^(n/5159780352%12) ||| r10 else r10
  let r8 := if a.testBit 8 then 2^(n/429981696%12) ||| r9 else r9
  let r7 := if a.testBit 7 then 2^(n/35831808%12) ||| r8 else r8
  let r6 := if a.testBit 6 then 2^(n/2985984%12) ||| r7 else r7
  let r5 := if a.testBit 5 then 2^(n/248832%12) ||| r6 else r6
  let r4 := if a.testBit 4 then 2^(n/20736%12) ||| r5 else r5
  let r3 := if a.testBit 3 then 2^(n/1728%12) ||| r4 else r4
  let r2 := if a.testBit 2 then 2^(n/144%12) ||| r3 else r3
  let r1 := if a.testBit 1 then 2^(n/12%12) ||| r2 else r2
  let r0 := if a.testBit 0 then 2^(n/1%12) ||| r1 else r1
  r0

theorem mask_eq (n a : ℕ) : applyMask n a = pushBits (perm n) a (List.finRange 13) := by
  rfl

theorem applyMask_ok (n a : ℕ) : edge (applyMask n a) = (edge a).image (perm n) := by
  rw [mask_eq, pushBits_ok, show (List.finRange 13).toFinset = univ by decide, univ_inter]

def validation (n : ℕ) : Bool := (applyMask n 4095 == 4095)
theorem permutation (n : ℕ) (yes : validation n = true) :
    ∃ e : Fin 13 ≃ Fin 13, e.toFun = perm n ∧ I12.map e.toEmbedding = I12 ∧
    O0.map e.toEmbedding = O0 := by
  have mapI : I12.image (perm n) = I12 := by
    rw [← iCode, ← applyMask_ok, show applyMask n 4095 = 4095 from eq_of_beq yes]
  have fix : ∀ v : Fin 13, v ∉ I12 → perm n v = v := by
    intro v hv
    have v12 : ¬ v.val < 12 := (show ∀ w : Fin 13, w ∉ I12 → ¬ w.val < 12 by decide) v hv
    simp [perm,v12]
  have onto : Function.Surjective (perm n) := by
    intro a
    by_cases ha : a ∈ I12
    · obtain ⟨v,_,eq⟩ := mem_image.mp (show a ∈ I12.image (perm n) by rwa [mapI])
      exact ⟨v,eq⟩
    · exact ⟨a,fix a ha⟩
  let e := Equiv.ofBijective (perm n) (Finite.surjective_iff_bijective.mp onto)
  refine ⟨e,rfl,?_,?_⟩
  · rw [map_eq_image]
    exact mapI
  · rw [map_eq_image]
    change O0.image (perm n) = O0
    simp [O0]

end Twelve20

namespace Twelve20
open Finset

private theorem basePairCost (F : Family) (big : ∀ a ∈ F, 3 ≤ a.card) :
    F.card * 2 ≤ ∑ a ∈ F, (a.card.choose 2 - 1) := by
  calc
    _ = ∑ _a ∈ F, 2 := by simp
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro a ha
      have h := Nat.choose_le_choose 2 (big a ha)
      have c : Nat.choose 3 2 = 3 := by decide
      omega

private theorem fourPairCost (a : Edge) (big : 4 ≤ a.card) :
    5 ≤ a.card.choose 2 - 1 := by
  have h := Nat.choose_le_choose 2 big
  have c : Nat.choose 4 2 = 6 := by decide
  omega

theorem reshape (G : Family) (x : Edge) (hx : x ∈ G)
    (maxi : ∀ b ∈ G, b.card ≤ x.card)
    (size : ∀ b ∈ G, 3 ≤ b.card ∧ b.card ≤ 5)
    (cost : ∑ b ∈ G, (b.card.choose 2 - 1) ≤ 23)
    (many : 5 ≤ (G.erase x).card) :
    (∀ a ∈ G.erase x, a.card = 3 ∨ a.card = 4) ∧
    (n4 (G.erase x) = 0 ∨
      (n4 (G.erase x) = 1 ∧ (G.erase x).card ≤ 7) ∨
      (n4 (G.erase x) = 2 ∧ (G.erase x).card ≤ 6)) := by
  have splitX := add_sum_erase G (fun b : Edge => b.card.choose 2 - 1) hx
  -- A surviving five-edge would force two five-edges and at least four other edges.
  have small (a : Edge) (ha : a ∈ G.erase x) : a.card = 3 ∨ a.card = 4 := by
    have ag := mem_of_mem_erase ha
    obtain ⟨lo, hi⟩ := size a ag
    by_contra bad
    have a5 : a.card = 5 := by omega
    have x5 : x.card = 5 := by
      have h := maxi a ag
      have h' := (size x hx).2
      omega
    have ac : a.card.choose 2 - 1 = 9 := by rw [a5]; decide
    have xc : x.card.choose 2 - 1 = 9 := by rw [x5]; decide
    have splitA := add_sum_erase (G.erase x) (fun b : Edge => b.card.choose 2 - 1) ha
    have rem := basePairCost ((G.erase x).erase a)
      (fun b hb => (size b (mem_of_mem_erase (mem_of_mem_erase hb))).1)
    have n := card_erase_add_one ha
    omega
  refine ⟨small, ?_⟩
  by_cases zero : n4 (G.erase x) = 0
  · exact Or.inl zero
  -- Every four-edge costs three more than a triple, and x costs at least five.
  have pos : 0 < ((G.erase x).filter fun a => a.card = 4).card :=
    Nat.pos_of_ne_zero zero
  obtain ⟨a, ha⟩ := card_pos.mp pos
  obtain ⟨ar, a4⟩ := mem_filter.mp ha
  have cx := fourPairCost x (a4.symm.le.trans (maxi a (mem_of_mem_erase ar)))
  have rem : ∑ b ∈ G.erase x, (b.card.choose 2 - 1) =
      (G.erase x).card * 2 + n4 (G.erase x) * 3 := by
    calc
      _ = ∑ b ∈ G.erase x, (2 + if b.card = 4 then 3 else 0) := by
        refine sum_congr rfl ?_
        intro b hb
        rcases small b hb with h | h <;> rw [h] <;> decide
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [n4]
  omega

end Twelve20

namespace Twelve20
open Finset

-- A point permutation preserves both the original edges and all uncovered pairs.
theorem recover (e : Fin 13 ≃ Fin 13) (F : Family) (h : Good (relabel e F)) : Good F := by
  have liftEdge (a : Edge) (ha : a ∈ completed F) :
      a.map e.toEmbedding ∈ completed (relabel e F) := by
    rcases mem_union.mp ha with old | fresh
    · exact mem_union_left _ (mem_image.mpr ⟨a, old, rfl⟩)
    · obtain ⟨hp, hn⟩ := mem_filter.mp fresh
      refine mem_union_right _ (mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _, (card_map _).trans (mem_powersetCard.mp hp).2⟩, ?_⟩)
      intro b hb sub
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
      exact hn t ht (map_subset_map.mp sub)
  obtain ⟨c, hc⟩ := h
  refine ⟨fun a => c (a.map e.toEmbedding), ?_⟩
  intro a b ha hb ne hit
  refine hc _ _ (liftEdge a ha) (liftEdge b hb)
    (fun eq => ne (map_injective e.toEmbedding eq)) ?_
  rw [← map_inter]
  exact map_nonempty.mpr hit

theorem lin_map (e : Fin 13 ≃ Fin 13) (F : Family) (h : Lin F) : Lin (relabel e F) := by
  intro a ha b hb ne
  obtain ⟨s, hs, rfl⟩ := mem_image.mp ha
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
  rw [← map_inter, card_map]
  exact h s hs t ht (fun eq => ne (congrArg (Finset.map e.toEmbedding) eq))

theorem support_map (e : Fin 13 ≃ Fin 13) (F : Family) :
    (relabel e F).biUnion id = (F.biUnion id).map e.toEmbedding := by
  simp only [relabel, image_biUnion, map_eq_image, biUnion_image, id_eq]

theorem n4_map (e : Fin 13 ≃ Fin 13) (F : Family) : n4 (relabel e F) = n4 F := by
  unfold n4 relabel
  rw [filter_image, card_image_of_injective _ (map_injective e.toEmbedding)]
  simp only [card_map]

-- Extend two disjoint matches of finite sets to all thirteen labels.
private theorem place (A Y D E : Edge) (sa : A.card = D.card) (sy : Y.card = E.card)
    (sep : Disjoint A Y) (dis : Disjoint D E) (cover : D ∪ E = I12) :
    ∃ e : Fin 13 ≃ Fin 13, A.map e.toEmbedding = D ∧ Y.map e.toEmbedding = E := by
  classical
  let a : A ≃ D := Finset.equivOfCardEq (sa)
  let b : Y ≃ E := Finset.equivOfCardEq (sy)
  let f : Fin 13 → Fin 13 := fun v =>
    if h : v ∈ A then (a ⟨v,h⟩).val else
    if k : v ∈ Y then (b ⟨v,k⟩).val else 12
  have ma : A.image f = D := by
    ext v
    constructor
    · intro hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      simp only [f,dif_pos hu]
      exact (a ⟨u,hu⟩).property
    · intro hv
      obtain ⟨⟨u,hu⟩,he⟩ := a.surjective ⟨v,hv⟩
      refine mem_image.mpr ⟨u,hu,?_⟩
      simp only [f,dif_pos hu]
      exact congrArg Subtype.val he
  have mb : Y.image f = E := by
    have no {u} (hu : u ∈ Y) : u ∉ A := fun h => disjoint_left.mp sep h hu
    ext v
    constructor
    · intro hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      simp only [f,dif_neg (no hu),dif_pos hu]
      exact (b ⟨u,hu⟩).property
    · intro hv
      obtain ⟨⟨u,hu⟩,he⟩ := b.surjective ⟨v,hv⟩
      refine mem_image.mpr ⟨u,hu,?_⟩
      simp only [f,dif_neg (no hu),dif_pos hu]
      exact congrArg Subtype.val he
  have all13 : (univ : Edge).card = 13 := by decide
  have cy := card_union_of_disjoint sep
  have total := card_union_of_disjoint dis
  rw [cover,show I12.card = 12 by decide] at total
  obtain ⟨r,_,hr⟩ := exists_mem_notMem_of_card_lt_card
      (show (A ∪ Y).card < (univ : Edge).card by omega)
  have onto : Function.Surjective f := by
    intro v
    have hv : v ∈ insert 12 (D ∪ E) := by
      rw [show insert 12 (D ∪ E) = (univ : Edge) by rw [cover]; decide]
      exact mem_univ _
    rw [← ma,← mb,← image_union] at hv
    rcases mem_insert.mp hv with hv | hv
    · obtain ⟨na,ny⟩ := notMem_union.mp hr
      exact ⟨r,by simp [f,na,ny,hv]⟩
    · obtain ⟨s,_,h⟩ := mem_image.mp hv
      exact ⟨s,h⟩
  let e := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp onto)
  refine ⟨e, ?_, ?_⟩
  · rw [map_eq_image]
    exact ma
  · rw [map_eq_image]
    exact mb

theorem outer (G : Family) (x : Edge) (hx : x ∈ G) (lin : Lin G)
    (full : (G.biUnion id).card = 12) (left : ((G.erase x).biUnion id).card = 12)
    (sizes : ∀ a ∈ G.erase x, a.card = 3 ∨ a.card = 4)
    (colour : ∀ R : Family, R.card = (G.erase x).card → n4 R = n4 (G.erase x) →
      Lin R → R.biUnion id = I12 → (∀ a ∈ R, a.card = 3 ∨ a.card = 4) →
      ∀ z : Edge, O0 ⊆ z → Lin (insert z R) → Good (insert z R)) :
    Good G := by
  let A := (G.erase x).biUnion id
  have sep : Disjoint A (x \ A) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  have both : (x ∪ A).card = 12 := by
    rw [← insert_erase hx, biUnion_insert] at full
    exact full
  have one : (x \ A).card = 0 := by
    have h := card_union_of_disjoint sep.symm
    rw [sdiff_union_self_eq_union] at h
    change A.card = 12 at left
    omega
  obtain ⟨e, hi, ho⟩ := place A (x \ A) I12 O0
    (left.trans (by decide)) (one.trans (by decide)) sep (by decide) (by decide)
  have split : relabel e G = insert (x.map e.toEmbedding) (relabel e (G.erase x)) := by
    unfold relabel
    rw [← image_insert, insert_erase hx]
  have mapped := lin_map e G lin
  rw [split] at mapped
  apply recover e G
  rw [split]
  refine colour _ ?_ (n4_map e _) ?_ ?_ ?_ _ ?_ mapped
  · exact card_image_of_injective _ (map_injective e.toEmbedding)
  · exact lin_map e (G.erase x) (fun a ha b hb =>
      lin a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
  · rw [support_map]
    exact hi
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    rw [card_map]
    exact sizes b hb
  · rw [← ho]
    exact map_subset_map.mpr sdiff_subset

end Twelve20

namespace Twelve20
open Finset

def Paintable (F : Family) : Prop :=
  ∃ packets : Fin 12 → Family,
    (∀ i, ∀ a ∈ packets i, ∀ b ∈ packets i, (a ∩ b).card ≠ 1) ∧
    (∀ a ∈ F, ∃ i, a ∈ packets i) ∧
    ∀ b : Edge, b.card = 2 → b ≠ O0 → (∀ a ∈ F, ¬ b ⊆ a) → ∃ i, b ∈ packets i

-- An uncovered pair cannot share both its vertices with a different
-- member of the completed family.
private theorem linCompleted (F : Family) (lin : Lin F) : Lin (completed F) := by
  have pair (a b : Edge) (ha : a ∈ (univ.powersetCard 2).filter
      (fun z => ∀ t ∈ F, ¬ z ⊆ t)) (hb : b ∈ completed F) (ne : a ≠ b) :
      (a ∩ b).card ≤ 1 := by
    obtain ⟨hp, uncovered⟩ := mem_filter.mp ha
    have sa := (mem_powersetCard.mp hp).2
    by_contra bad
    have eq : a ∩ b = a := eq_of_subset_of_card_le inter_subset_left (by omega)
    have sub : a ⊆ b := by
      intro i hi
      exact (mem_inter.mp (show i ∈ a ∩ b from eq.symm ▸ hi)).2
    rcases mem_union.mp hb with old | fresh
    · exact uncovered b old sub
    · have sb := (mem_powersetCard.mp (mem_filter.mp fresh).1).2
      exact ne (eq_of_subset_of_card_le sub (by omega))
  intro a ha b hb ne
  rcases mem_union.mp ha with old | fresh
  · rcases mem_union.mp hb with old' | fresh'
    · exact lin a old b old' ne
    · rw [inter_comm]
      exact pair b a fresh' (mem_union_left _ old) ne.symm
  · exact pair a b fresh hb ne

theorem paint (F : Family) (x : Edge) (ox : O0 ⊆ x) (lin : Lin (insert x F))
    (h : Paintable F) : Good (insert x F) := by
  classical
  obtain ⟨packets, safe, large, pairs⟩ := h
  let listed (a : Edge) := ∃ i, a ∈ packets i
  let pick (a : Edge) : Fin 12 := if ha : listed a then Classical.choose ha else 0
  have ok (a : Edge) (ha : a ∈ completed (insert x F)) (ne : a ≠ x) :
      a ∈ packets (pick a) := by
    have found : listed a := by
      rcases mem_union.mp ha with old | fresh
      · exact large a ((mem_insert.mp old).resolve_left ne)
      · obtain ⟨hp, missed⟩ := mem_filter.mp fresh
        apply pairs a (mem_powersetCard.mp hp).2
        · intro eq
          apply missed x (mem_insert_self _ _)
          rw [eq]
          exact ox
        · intro b hb
          exact missed b (mem_insert_of_mem hb)
    dsimp only [pick]
    rw [dif_pos found]
    exact Classical.choose_spec found
  -- Reserve the last color for the deleted edge.
  let color (a : Edge) : Fin 13 := if a = x then Fin.last 12 else (pick a).castSucc
  have fresh (i : Fin 12) : i.castSucc ≠ Fin.last 12 := by
    intro e
    have val := congrArg Fin.val e
    change i.val = 12 at val
    omega
  refine ⟨color, ?_⟩
  intro a b ha hb ne hit eq
  dsimp only [color] at eq
  by_cases ax : a = x
  · have bx : b ≠ x := fun h => ne (ax.trans h.symm)
    rw [if_pos ax, if_neg bx] at eq
    exact fresh (pick b) eq.symm
  by_cases bx : b = x
  · rw [if_neg ax, if_pos bx] at eq
    exact fresh (pick a) eq
  rw [if_neg ax, if_neg bx] at eq
  have pa := ok a ha ax
  rw [Fin.castSucc_inj.mp eq] at pa
  exact safe (pick b) a pa b (ok b hb bx)
    (le_antisymm (linCompleted _ lin a ha b hb ne) (card_pos.mpr hit))

end Twelve20

namespace Twelve20
open Finset

-- Among edges of the needed size we can delete one of minimum degree.
-- Counting the edge itself is harmless and simplifies transport.
def rank (F : Family) (b : Edge) : ℕ := (F.filter fun a => (a ∩ b).Nonempty).card
def bonus (F : Family) (b : Edge) :=
  ∑ a ∈ F, if (a ∩ b).Nonempty then rank F a ^ 2 else 0
def priority (F : Family) (b : Edge) := rank F b * 1024 + (1023 - bonus F b)
def Preferred (F : Family) (x : Edge) : Prop :=
  ∀ b ∈ F, b.card = x.card → priority F x ≤ priority F b

theorem rank_map (e : Fin 13 ≃ Fin 13) (F : Family) (b : Edge) :
    rank (relabel e F) (b.map e.toEmbedding) = rank F b := by
  unfold rank relabel
  rw [filter_image, card_image_of_injective _ (map_injective e.toEmbedding)]
  simp only [←map_inter, map_nonempty]

theorem bonus_map (e : Fin 13 ≃ Fin 13) (F : Family) (b : Edge) :
    bonus (relabel e F) (b.map e.toEmbedding) = bonus F b := by
  unfold bonus
  rw [show relabel e F = F.image (Finset.map e.toEmbedding) from rfl,
    sum_image (map_injective e.toEmbedding).injOn]
  apply sum_congr rfl
  intro a _
  simp only [← map_inter, map_nonempty]
  change (if (a ∩ b).Nonempty then rank (relabel e F) (a.map e.toEmbedding) ^ 2 else 0) = _
  rw [rank_map]

theorem preferred_map (e : Fin 13 ≃ Fin 13) (F : Family) (x : Edge)
    (h : Preferred F x) : Preferred (relabel e F) (x.map e.toEmbedding) := by
  intro b hb eq
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  rw [card_map, card_map] at eq
  simp only [priority,rank_map,bonus_map]
  exact h y hy eq

def hits (a b : ℕ) : Bool := !(((a &&& b) % 8192) == 0)
-- Extract the numerical argument before counting, so equal intersections
-- share their computations. In particular no scan is needed for the empty mask.
def countHits (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::xs => countHits b xs + if hits a b then 1 else 0

def tally (xs : List ℕ) (b : ℕ) : ℕ :=
  match b with
  | 0 => 0
  | t+1 => countHits (t+1) xs

theorem tally_eq (xs : List ℕ) (b : ℕ) :
    tally xs b = xs.countP (fun a => hits a b) := by
  cases b with
  | zero =>
    change 0 = _
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.countP_cons,← ih]
      simp [hits]
  | succ b =>
    change countHits (b+1) xs = _
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.countP_cons,countHits,ih]

def sumCodes (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a::xs => f a + sumCodes f xs

theorem sumCodes_eq (f : ℕ → ℕ) (xs : List ℕ) : sumCodes f xs = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sumCodes,List.map_cons,List.sum_cons,ih]

theorem hits_ok (a b : ℕ) : hits a b = decide ((edge a ∩ edge b).Nonempty) := by
  have key : (a &&& b) % 8192 = 0 ↔ edge (a &&& b) = ∅ := by
    constructor
    · intro h
      ext i
      have q := congrArg (fun z : ℕ => z.testBit i.val) h
      change ((a &&& b) % 2^13).testBit i.val = (0 : ℕ).testBit i.val at q
      simp only [Nat.testBit_mod_two_pow, i.isLt, decide_true, Bool.true_and,
        Nat.zero_testBit] at q
      simp [bit_mem, q]
    · intro h
      exact eq_low _ 0 (h.trans empty_edge.symm)
  rw [←and_edge]
  apply Bool.eq_iff_iff.mpr
  simp [hits, key, Finset.nonempty_iff_ne_empty]

theorem tally_ok {xs : List ℕ} (nd : (xs.map edge).Nodup) (b : ℕ) :
    tally xs b = rank (fam xs) (edge b) := by
  rw [tally_eq]
  unfold rank fam
  rw [nd.card_eq_countP,List.countP_map]
  simp only [Function.comp_def, hits_ok]

theorem raw_sum {xs : List ℕ} (nd : (xs.map edge).Nodup)
    (f : Edge → ℕ) (g : ℕ → ℕ) (ok : ∀ a, g a = f (edge a)) :
    (xs.map g).sum = ∑ u ∈ fam xs, f u := by
  induction xs with
  | nil => simp [fam]
  | cons a xs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    have h : edge a ∉ fam xs := by simpa only [fam,List.mem_toFinset] using nd.1
    rw [List.map_cons,List.sum_cons,ih nd.2,ok,show fam (a::xs) = insert (edge a) (fam xs) by simp [fam],
      sum_insert h]

def rawBonus (xs : List ℕ) (b : ℕ) :=
  sumCodes (fun a => if hits a b then tally xs a ^ 2 else 0) xs

theorem rawBonus_ok {xs : List ℕ} (nd : (xs.map edge).Nodup) (b : ℕ) :
    rawBonus xs b = bonus (fam xs) (edge b) := by
  rw [rawBonus,sumCodes_eq]
  apply raw_sum nd
  intro a
  simp only [hits_ok,decide_eq_true_eq,tally_ok nd]

def rawPriority (xs : List ℕ) (b : ℕ) :=
  tally xs b * 1024 + (1023 - rawBonus xs b)

theorem rawPriority_ok {xs : List ℕ} (nd : (xs.map edge).Nodup) (b : ℕ) :
    rawPriority xs b = priority (fam xs) (edge b) := by
  simp only [rawPriority,priority,tally_ok nd,rawBonus_ok nd]

-- Count low bits without building a filtered finset for each comparison.
def bitSum (a : ℕ) : List (Fin 13) → ℕ
  | [] => 0
  | i::zs => bitSum a zs + if a.testBit i.val then 1 else 0

theorem bitSum_eq (a : ℕ) (zs : List (Fin 13)) :
    bitSum a zs = zs.countP (fun i => a.testBit i.val) := by
  induction zs with
  | nil => rfl
  | cons i zs ih => rw [List.countP_cons,bitSum,ih]

def maskSize (a : ℕ) : ℕ :=
  0 + (if a.testBit 12 then 1 else 0) + (if a.testBit 11 then 1 else 0) +
    (if a.testBit 10 then 1 else 0) + (if a.testBit 9 then 1 else 0) +
    (if a.testBit 8 then 1 else 0) + (if a.testBit 7 then 1 else 0) +
    (if a.testBit 6 then 1 else 0) + (if a.testBit 5 then 1 else 0) +
    (if a.testBit 4 then 1 else 0) + (if a.testBit 3 then 1 else 0) +
    (if a.testBit 2 then 1 else 0) + (if a.testBit 1 then 1 else 0) +
    (if a.testBit 0 then 1 else 0)

theorem maskSize_eq (a : ℕ) : maskSize a = (edge a).card := by
  have e : edge a = ((List.finRange 13).filter (fun i => a.testBit i.val)).toFinset := by
    ext i
    simp [bit_mem]
  have nd := (List.nodup_finRange 13).filter (fun i => a.testBit i.val)
  rw [e,List.toFinset_card_of_nodup nd,← List.countP_eq_length_filter,← bitSum_eq]
  rfl

-- Compare degrees first. A tied secondary comparison is deferred until
-- all later entries have passed, including every strict degree comparison.
def rankScan (ys : List ℕ) (a : ℕ) : List ℕ → Bool
  | [] => true
  | b::bs =>
    let tail := rankScan ys a bs
    if maskSize b == maskSize a then
      let r := tally ys a
      let t := tally ys b
      if r < t then tail
      else (r == t) && tail && decide (1023 - rawBonus ys a ≤ 1023 - rawBonus ys b)
    else tail

theorem rankScan_ok (ys : List ℕ) (a : ℕ) (xs : List ℕ)
    (h : ∀ b ∈ xs, (edge b).card = (edge a).card → rawPriority ys a ≤ rawPriority ys b) :
    rankScan ys a xs = true := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have rest := ih (fun c hc => h c (List.mem_cons_of_mem b hc))
    by_cases eq : (edge b).card = (edge a).card
    · have pref := h b List.mem_cons_self eq
      by_cases lt : tally ys a < tally ys b
      · simp [rankScan,maskSize_eq,eq,lt,rest]
      · unfold rawPriority at pref
        have same : tally ys a = tally ys b := by omega
        have tie : 1023 - rawBonus ys a ≤ 1023 - rawBonus ys b := by omega
        simp [rankScan,maskSize_eq,eq,same,rest,tie]
    · simp [rankScan,maskSize_eq,eq,rest]

def leastTest (xs : List ℕ) (a : ℕ) : Bool := rankScan (a::xs) a xs

theorem leastTest_ok (xs : List ℕ) (a : ℕ)
    (h : Preferred (insert (edge a) (fam xs)) (edge a))
    (sz : (insert (edge a) (fam xs)).card = xs.length + 1) : leastTest xs a = true := by
  have e : fam (a::xs) = insert (edge a) (fam xs) := by simp [fam]
  rw [←e] at h sz
  have nd : ((a::xs).map edge).Nodup := by
    have c : (fam (a::xs)).card = ((a::xs).map edge).length := by simpa using sz
    exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (((a::xs).map edge) : Multiset Edge))).mp c
  apply rankScan_ok
  intro b hb eq
  rw [rawPriority_ok nd,rawPriority_ok nd]
  exact h (edge b) (in_fam.mpr ⟨b,List.mem_cons_of_mem _ hb,rfl⟩) eq

theorem lowChoice {F : Family} {d q : ℕ}
    (ex : ∃ b ∈ F, b.card = d ∧ n4 (F.erase b) = q) :
    ∃ a ∈ F, a.card = d ∧ n4 (F.erase a) = q ∧ Preferred F a := by
  obtain ⟨b,hb,hb',hb4⟩ := ex
  obtain ⟨a,ha,lo⟩ := exists_min_image (F.filter fun t => t.card = d) (priority F)
    ⟨b,mem_filter.mpr ⟨hb,hb'⟩⟩
  obtain ⟨hf,eq⟩ := mem_filter.mp ha
  refine ⟨a,hf,eq,?_,?_⟩
  · have same (x : Edge) (hx : x ∈ F) (hx' : x.card = d) :
        n4 (F.erase x) + (if d = 4 then 1 else 0) = n4 F := by
      unfold n4
      rw [filter_erase]
      by_cases u : d = 4
      · rw [if_pos u]
        exact card_erase_add_one (mem_filter.mpr ⟨hx,hx'.trans u⟩)
      · have no : x ∉ F.filter fun t => t.card = 4 := by simp [hx',u]
        rw [erase_eq_of_notMem no, if_neg u, add_zero]
    have i := same a hf eq
    have j := same b hb hb'
    omega
  · intro y hy same
    exact lo y (mem_filter.mpr ⟨hy,same.trans eq⟩)

end Twelve20

namespace Twelve20
open Finset

structure Deck where
  width : ℕ
  count : ℕ
  data : ℕ

def rows (K : Deck) (i : ℕ) : List ℕ :=
  let w := K.data >>> (12 * i * K.width)
  (List.range K.width).map fun j => (w >>> (12*j)) % 4096

def Moves (F : Family) (L : Deck) : Prop :=
  ∃ e : Fin 13 ≃ Fin 13, I12.map e.toEmbedding = I12 ∧ O0.map e.toEmbedding = O0 ∧
    ∃ i < L.count, relabel e F = fam (rows L i)

def Expands (K L : Deck) (S : List ℕ) : Prop :=
  ∀ i < K.count, ∀ a ∈ S, (∀ b ∈ fam (rows K i), (b ∩ edge a).card ≤ 1) →
    Preferred (insert (edge a) (fam (rows K i))) (edge a) →
    (insert (edge a) (fam (rows K i))).card = (rows K i).length + 1 →
    (L.width = 7 → (insert (edge a) (fam (rows K i))).biUnion id = I12) →
    Moves (insert (edge a) (fam (rows K i))) L

def Complete (d : ℕ) (S : List ℕ) : Prop :=
  ∀ a : Edge, a ⊆ I12 → a.card = d → ∃ c ∈ S, edge c = a

def buildAll (d : ℕ) (S : List ℕ) : Bool :=
  (List.range 4096).all fun n => !(decide ((edge n).card = d)) || S.contains n

theorem buildAll_ok (d : ℕ) (S : List ℕ) (h : buildAll d S = true) : Complete d S := by
  intro a sub size
  let z := joinMasks (a.toList.map fun i => 2^i.val)
  have eq : edge z = a := by
    unfold z
    rw [joinMasks_ok]
    ext i
    simp only [mem_biUnion,in_fam,List.mem_map,Finset.mem_toList,id_eq]
    constructor
    · rintro ⟨u,⟨v,⟨t,ht,rfl⟩,rfl⟩,hi⟩
      simp only [single_edge, mem_singleton] at hi
      exact hi.symm ▸ ht
    · intro hi
      exact ⟨{i},⟨2^i.val,⟨i,hi,rfl⟩,single_edge i⟩,mem_singleton_self _⟩
  have eq' : edge (z % 4096) = a := by
    change edge (z % 2^12) = a
    ext i
    rw [bit_mem,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,←bit_mem,eq]
    exact ⟨And.right,fun hi => ⟨(show ∀ v ∈ I12, v.val < 12 by decide) i (sub hi),hi⟩⟩
  have ok := List.all_eq_true.mp h (z%4096) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  refine ⟨z%4096,?_,eq'⟩
  simpa only [eq',size,decide_true,Bool.not_true,Bool.false_or,List.contains_iff_mem] using ok

-- Bit a in this finite set records the occurrence of an entire edge code a.
def listed : List ℕ → ℕ
  | [] => 0
  | a::xs => (1 <<< a) ||| listed xs

theorem listed_ok (xs : List ℕ) (a : ℕ) : (listed xs).testBit a = xs.contains a := by
  induction xs with
  | nil => simp [listed]
  | cons b xs ih =>
    rw [listed,Nat.testBit_or,ih,Nat.one_shiftLeft,Nat.testBit_two_pow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem fam_eq_listed {xs ys : List ℕ} (h : (listed xs == listed ys) = true) :
    fam xs = fam ys := by
  ext a
  simp only [in_fam,← List.contains_iff_mem,← listed_ok,eq_of_beq h]

def distinctCodes : List ℕ → Bool
  | [] => true
  | a::xs => !(listed xs).testBit a && distinctCodes xs

theorem distinctCodes_ok (xs : List ℕ) : distinctCodes xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [distinctCodes]
  | cons a xs ih =>
    rw [distinctCodes,Bool.and_eq_true,listed_ok,Bool.not_eq_true',Bool.eq_false_iff,
      ih,List.nodup_cons]
    exact and_congr (not_congr List.contains_iff_mem) Iff.rfl

-- Packed base-12 permutations; bijectivity is checked at each use.
def moves12 : ℕ := 0x80ac8ecf56c76c34bcf56c7fd91e8f56c751c6b4f56c6c06988f56c80ac4548f6c69690a6f56c80ac8c33161809af01f56c80ac88aecec80ac8ec47246be35b2f56c80ac8ecef3c80ac85804807fb5e12f56c80ab144f161809aa698f6c8083333956c76c30248f6c80ac6f7c4e880ac6f7c56c80ac4af0c4e69690a6472451fc2a7956c80ab16b3a6c6c06988ef3c76c349331617ef40f9f56c80ac82787dc6138469f56c7ebc43c756c7fd91e8ef3c80ab16eb56c809af01f4e880ac6f449e8809af01472480ac8c3316c6968c0e8f6c806db92bc6180ab10cacec76b1ad1f56c5db2b9c756c7ebc412b1617fd8d508f6c751c68b31616c064f08f6c80ac4548ee8809ad0cc56c51fc22a49616be311a8f6c7fd9186ecec80a91c82d6c7dc267b956c561d5bb956c7fd915404806c068f40480809aed831617fd91bf31617fd8ff3c56c809ad0cc4e880a8f9ec86161007ac756c6100782b1615db2b72b1616c0695f31617fb597a8f6c6c06988472480ac454893c80ac4548f6180ac25be3e86c06793c56c80ac6f44a6180a606d7ee16be35b2472476c34bc472480ab144eb31805e2f367618059449696c80ac8e979e876c34bcef3c6138440316180ac25be46c809aefe79e876c342804807fd7a40f1617e08e27956c5663d67956c80ac85488fc80a91c77f247dc25fe4961561d53e49617ef40d031616135543b1616137fd18f6c613846679e8809aa698ee8809af01ef3c61384694724751c652ecec6c051e0f16176b16398f6c76c3493316c7684762bc6180ab0d9c48080ab0d648fc6969012048080ac88aec687ebc37707dc7ef11d3b161696907d31617ef3c618f6c61384666d887fd91e84724751c6b44724751aed4acec809aa69893c7dba8b249617fd7a08acec80ac8e97a6c809ae6d04807ebc3a7848080ac8c2386080ac889905c6100782ab315db2b72ab3156687a2f1616137ddc5ee86c064f08ee86137ddc5288751c21c8f6c80ac6a43cd27fd8ff3c4e86c06793c4e876c1d14f1618071948956c8081942d96180ab16e07247ef11fd756c613556d756c80a21f4709480ac7fd79187e08daa49615663cea49618097fdbb1617ebc412ab317e0d862f1617fb5de931616be3589316180ac25f5f6c61384667a6c7ef40f679e87fd8d508ee876c30248f617ef40f9ef3c6138469ef3c80ac82e4080751c62004806968eae4a614644ee3bc617fb5e124724809aed7832476c345aecec7e0d862eb3156687a2eb31809aac40c4e7fb5c1dc4e86be33bdc4e86968eb1c4e87fd8ff049e86c0679049e876c32c7c56c80833301a6c7fb5d7e04806be351e04807ebc3da6cec80832b649614b98936c9e84b98936bd886137ddc5f6c80ac454828880ac25bd7887ef40f66d88751c21c8f6180ab10cac684644ee216157ef3f04c4e86138274c4e880ac285a861751af0cf1617699f03956c76c1d3b3a6c751af333a6c7fd7a673a6c7515e357ee17672d77bc6176bfd977f2480598e1cf6c8087d98b56c80ac854898080ab0d6498080ac801018080ab16dbc6080ab0a947dc61384402b316135543ab318087d6ef16180ac25f5ee86137fd18ee87ef3a6c5ee86968c0e8ee880ac25f5288809aefe6d886137fd182887ef3a6c52887fd7a6ab56c80a91c734607ebc43bc7245668740e86876c1cdcacec6968c690c4e7fb5c1a49e86be33ba49e86968eae49e87ef3c61893c6137fd1893c751c6b4ef3c8047a5e696c51d2cee356c76b1ad1f4e8809ad094a616c051a8acec80ac4d8d0597e0d88cb56c56687ccb56c56683e2556c7ef4065048061383d5048080ac8e97a617ebc3d9105c80ac892764e7ef40f67a6c809a8745f6c7ef3a6c5f6c6be311a8ee8809a87452886968c0e82887fd8d508f61808333394e869690a6ef3c6c0520ab56c76c1d3eb56c7ef40f947245db2b9bc72480ac86459a180a7a2014ab7fd8dab0c4e6c0654b0c4e7fb59d50c4e6be31750c4e809ad0949e851f44de49616c052073a6c8071753656c7de8d38756c6c06926ecec7674ec3676180ac828362480ac4d1db617e0d4a2556c8098005756c610071784805db2b07848080ab082c18080ab0d9c3fc80ac80100fc80ac8ecf4e87ebc43c74e880ac8547c9c80ac800f49c80ac8ece8887ebc3a409807ebc3508180809ae9fec68809ae3c87dc7ef403487dc61383a487dc8097f4007dc7ef113807dc61354a807dc61006e707dc5db2ad707dc7fd912387dc6c068c387dc80ac8c32b31809aed82b317ef40d02b317ef11d3ab3180ac451146c809aefe7a6c80ac45113e87ef3c618ee8809a8745ee87ef3c6182886c064f082886be311a828869690a37a6c8059449684e6c064f08f617fb5e12ef3c6be35b2ef3c61007abc724696907c3860613843f832474e78f3472456683e254e8809acb93cd27ef3f0149e8613827149e87ebc43c6f3c56157f249618082a02c96c7670019696c805944968e880594495c8861382714a617518d66c861805c1a7bc617fd5ac3e32c76c32c7c4e86968a15e3e876b18dcc56c40c89f9cf6c40c82250f6c40c8a771b6180879ae556c7ef1168848061354d8848080ab082c0fc7ef40f9f4e86138469f4e861007ac74e880ab0d9b79c80ab0d63c9c80ab082b49c7ef40f9e8886138469e8887ebc43c6888610074a6cec5db2b3a6cec80ac8ebfc607d26e26c9e87d26e26bd888097fdbab317fb597a8ee880ac451078880ac8e96d88809aa6982887fd8d508288809a870e46c6c069857a6c80ac25be461809a870e4617cc5142656c7fd912a40806c068ca40807fd915088fc6c068f088fc76c1ca9c4804645954bc617fd8ff04a616c067904a617fb5c1a4a616be33ba4a617d1ff82bc614b91a92bc617cc7debbc614b398fbbc61566873f421c80ac8c28324696907c832480a0a7630947ebc377b624808333019e88087d6eeb317e0d4a254e87e085abc44e56634ebc44e7dc1dffc44e561cd3fc44e51fba2bc44e7ef3cbc0c4e613802c0c4e76c307f0c4e51fba479c5980ac25bcfab8087903ca617e0d3f7ca615668337ca618059254396c8047869396c808280d996c51fab25da6c808313e656c7fd91e579e86c0698579e880ab16b343c7de8ca384807ef3f014a617fd589ac8616c001097ee176bcc3d7ee176bfd982d6c76be6193f247fd7a40eb316c051e0eb3176b18dcc4e87fd8b57e3e86c062f7e3e87fb5781e3e86be2f21e3e876c3024893c76b1639893c76c34b979e876c30248ee86c06793bf3c7698512d961805e2f36131806162dcf6c7c40319cf6c7c3fb450f6c7c385cdcf6c40c0cadcf6c3a8f00fcf6c40c8a7e11617c403971b6140c82250f613a8f00fcf6140c8a7e105940c82250e5980598e1ce59405712bce593a8f00fce5940c8a7dfdc940c8224fbc9405712bbbc93a8f00fbbc97cc88672d6c464595f2d6c8087d9807247e0d88c072456687cc07247e08e241a6c5663d641a6c8097f70848080ac85803fc80ac857f79c809af01e88861007ac68887ef1165098061354d5098080ac7fdc3dc809ae9fecec7ef4097ecec6138407ecec8097fa36cec7ef119b6cec613550b6cec7ebc3da6c68610074a6c685db2b3a6c68809ae9e905c7ef4096905c6138406905c8097fa2105c7ef119a105c613550a105c6100749105c5db2b39105c6968fe187dc6964966c7dc691e1bac7dc80abdd1b0d9808793109617e0d4250961566836509618074a36c9e880a97f7bd888074a36bd887fb597a82887fd91e57a6c7fb5e0f7a6c6be2f255f6c6968c0e8f616be2f255f6151fc2a794e88083333888851fc2a788887fb5c1dc56c6be33bdc56c7fd91e8f4e86c06988f4e87fd91e8e8886c06988e888751af36b56c809aed73860566876aac687e0d800e8687cc7dea16154b398fa16157ef40cf83247fd91be83246c0695e832480a21caac9480a0a4c6c9461006e7b6245db2ad7b62480a5367c37380aad8454e880879ae54e87dc248664e8561d3c664e851fc0b264e880aad0708d2808793108d27e0d42508d2566836508d28082ab7c44e7ef3eb13cd261382213cd27dc1e1b9c59561cd5b9c5976c32c449e8751c4bc49e880ab16eaf3c61007ac6f3c5db2b9c6f3c7699f001a6c76995d2c96c765e62e696c7699f0019e88047a5e68e880833300d888047a5e5c8876c2e2be46c69690a6f4e869690a6e8884b980607bd24b980606f72561be39da6c51d2cee34e87688518956c80ac6f44a6c61382714a6c809aed8316c80ac857fe5080ab16b39e87ebacbe356c7de75ba356c751af36072480ab10b505c76c33f787dc751c5ef87dc7fd9186ec686969044ec686c0303ac8617fd29697ee176bfb6ec86169649ca2c68696496775a0751aed4ac687684738f861751c4bfc4e86968a15e46c80ac676fe6176c1d14eb31751af0ceb317de8d0eb161751c6b179e8751c21c8ee880ac6f7bf3c7fd8ff3bf3c8081942d33176b16398ee87ce71ae496180a7dd9cf6c8060e590f6c7bcea4bcf6c405712bcf6c7c4039e116180a7e571b6180616ab1b6180a7dd9cf61806162dcf617c40319cf6140c89f9cf6180a76050f618060e590f617c3fb450f6180598e1cf617c385cdcf6140c0cadcf617bcea4bcf61405712bcf617c4039e105980ac8bc3a5980ac4d1da597c403971a5940c8a771a5980a7dd9ce59806162dce597c40319ce5940c89f9ce5980a76050e598060e590e597c3fb450e597c385cdce5940c0cadce597bcea4bce597c4039dfdc980ac4d1c7c97c4039707c940c8a7707c980a7dd9bbc9806162dbbc97c40319bbc940c89f9bbc980a7604fbc98060e58fbc97c3fb44fbc980598e1bbc97c385cdbbc940c0cadbbc97bcea4bbbc980ac8e17edf80ac88aece180aad84556c8087d953a6c7e0d8893a6c56687c93a6c80879aada6c7e0d49eda6c56683deda6c7dc26781a6c561d5b81a6c51fc2a41a6c8087d03c3fc7e0d7f7c3fc5668737c3fc809800574e87ef11fd74e8613556d74e85db2b9c74e8809800568885db2b9c68888097f6d0980610071409805db2b0409807ef111181806135481818061006c081805db2ab0818080ac8273d9c80ac7fd799c80ab0a9f6248087cd3f6247e0d7c7f6245668707f62480ac82835a07ef4097ec686138407ec688097fa36c687ef119b6c68613550b6c688087cd347dc7e0d7c747dc566870747dc40c8a544c4e80a97f7c9e84b988b97dd280a7e3439be80ac6f43d8880a977a71724b988b971726964a027161809aa66146c7ef3c5e146c6137fce146c6be35af7a6c7fb57855f6c6968a195f6c809a8745f61809aa6614617ef3c5e14616137fce14617fb597a8f616be311a8f617fb57855f615663d6794e86968eb1c56c6968fe8408074e785f04807fd915089806c068f089807fd90fd01806c0689d018080ab16eb4e876c34bcf4e8751c6b4f4e880ab16ea88876c34bce888751c6b4e8887cc885cbc614b3a36cbc614645953161580ab143f8608098004c7247ef11fcc724613556cc7246100781b8605db2b71b8607fd91be38606c0695e38607fb5de838606be358838607e0d82aac68806db9116157d1ff8116154b91a9116157fb5de883246be3588832478d68ff594c7fd5ac334606c0326334607fceaf0709480a591938947dc267819e8561d5b819e87e08c3264e85663b7264e87e08b8b54d25663acb54d27dc23df54d2561d31f54d251fc00b54d280aab656059808778f60597e0d283605956681c3605980aab11d84e808773bd84e7e0d22fd84e566816fd84e808313ae9e87e08c2ee9e85663b6ee9e87dc2482e9e8561d3c2e9e851fc0aee9e88082ad39c597e085c79c5956635079c59808778863a57e0d27c63a556681bc63a580aacd9ca617fd8d50893c6c064f0893c7fb597a893c6be311a893c6968c0e893c74e78ca3161805c17de3ab7c3ae69e3ab40c3549e3ab7c3cfdf676140c56bf6761751c4bfc56c7ef3f04c56c3a3bb6c436c80598de546c8047ef3546c76993dd996c7699f0394e88082a02c8e8808280d98e8767001968e8765e62e68e87699f0388887699f000d888082a02bc88808280d8c8876700195c88765e62e5c8876c2e2f5f6c76704b1cf6c8047a5aee6c8059250be6c8047865be6c51fb976c9617d265507bd27d265506f727dc0ef9da6c561be39d9e851fab25d9e8561be39cd8851fab25cd886bdef34ba6c6964a28ba6c51d2cee288880a7a49ed6c7ef3f014a6c809ae6988fc7ef406188fc61383d188fc7ebc3a408fc7fb5d7a88fc6be351a88fc696900e88fc808652af9187fd79d248fc6c0517248fc7fd91bf316c6c0695f316c76c33fe4080751c68b316c76b1aa8316c76c34b97a6c7de8ca009807de8c4c81807ebac2944807de75254480809ae7959a17ef407159a161383e159a18097f7cd9a17ef1174d9a161354e4d9a17ebc3b3d9a16100723d9a15db2b13d9a17ebc34cf91876c1d3e072480a91c7e32c7fd9185905c6c06925905c76c3459905c751c651905c69690a5fc606c06926ec68751af35bc6076c1cdcac68463b32cc34e461b0a5efff76b1ad147245656de0bc605656d7e061c5656d54421c7fb5781e46c6be2f21e46c7fd8b81a8616c06321a8617fb57aba8616be2f4ba8616968a3fa86180ac285a231809a870e3e87dba8b2433176c32c44a6c69574c6c56c6be35b2f4e86be35b2e888751c5f036247de8cd66cec7de8c7307dc5da11b0c7247fd4345a32c80a76050f6c80ac4d8d16180a7e5e116180616b2116180ac8bc3b6180ac8c3305980a7e5e105980616b2105980a7e571a5980616ab1a5980ac4548e5980ac8c31dc980ac4d8bdc980a7e5dfdc980616b1fdc980ac8bc27c980a7e5707c980616ab07c980ac4547bc980744072d6c7d267f72d6c4b983072d6c806e60e2d6c7d209fe2d6c4b9250e2d6c4b3a3772d6c80a91bdbc6c80743fcbc6c7d267ecbc6c4b982fcbc6c806e603bc6c7d209f3bc6c4b92503bc6c7cc885cbc6c4b3a36cbc6c4645954bc6c80a9116ac6c8074355ac6c7d26745ac6c4b98255ac6c806e55cac6c7d2094cac6c4b9245cac6c7cc87b5ac6c4b3a2c5ac6c46458adac6c806db92bc6c7d1ff82bc6c4b91a92bc6c7cc7debbc6c4b398fbbc6c4644ee3bc6c7cbf0f63c6c4b30c063c6c463c1ee3c6c45c0c813c6c80abf9b5ee080abe5d97dc80a316817dc8027bfb17dc798c3db17dc2058e2b17dc80a22b92fdc8083332e7247e08e26e7245663d66e7247dc267ae724561d5bae72451fc2a6e7247dba8b19b2456157f19b2451f44dd9b24518a95b9b2480aad80da6c7ebbe5ce56c61001cce56c5db25bce56c7eb6063e56c60fa3d3e56c5dac7c3e56c5d5462ce56c8087d0049807e0d7f44980566873449808087d0048fc7e0d7f448fc566873448fc8087cacc0fc7e0d7a0c0fc56686e0c0fc8087d03b79c7e0d7f7b79c5668737b79c8087d003c9c7e0d7f43c9c56687343c9c8087cacb49c7e0d7a0b49c56686e0b49c7ef11fd6888613556d6888809ae6989807ef4061898061383d18980809ae1601807ef400e0180613837e01808097f19818069649974480691e1eb448080744067f247d267f67f244b983067f24806e60d7f247d209fd7f244b9250d7f247cc88667f244b3a3767f24464595e7f2480a91b6180380743f518037d267e518034b982f5180380ac8d9069580ac4c6713480ab16b3a618087d953a617e0d8893a6156687c93a6180a91b51fff80743f41fff7d267e41fff4b982f41fff7ebc430fedf61007a0fedf5db2b90fedf7ebbe516edf61001c16edf5db25b16edf7eb60586edf60fa3c86edf5dac7b86edf5d546216edf78e0f32709480ac827875880ac7fdc35880ac8273d188087d97bc607e0d88bbc6056687cbbc608087cd3f5a07e0d7c7f5a05668707f5a08087cd2fd9c7e0d7c6fd9c5668706fd9c80ac889461c7ebc3d8c61c7ebc34d43dc7fb5d4d87dc6be34ed87dc7fb16d2c7dc6bdee72c7dc80a59df534e80a91c734e480aad07096180a7e344c4e80616884c4e7c403744c4e80a977a7dd280749b97dd27d26da97dd240c8a5439be80ac89263be80749b971727d26da971727fb176e71616bdef0e7161691e25671617c38135696c40c0815696c7bce5b3696c4056c93696c3a8eb77696c7ef3a68e46c6137dd8e46c7fd8b5b5f6c6c062fb5f6c74e745b8f6c7c38135684e40c0815684e3a8eb77684e805944955be7c3813555be40c081555be3a8eb7755be80ac25f5f617ef3a6c5f616137ddc5f617ef3a68e4616137dd8e4617fd8b5b5f616c062fb5f616968a195f617e08e2794e87dc267b94e8561d5bb94e85663d6788887dc267b8888561d5bb88884b36c52656c807286a586c4b98936ca6c7db62e154f4561122154f451eff0d54f480a3d35463c80ab117b26c809ae4340807ef403b408061383ab40807fb5d5440806be34f440807fd90fd00fc6c0689d00fc7fd7a6ab4e86c0520ab4e87fd91507c9c6c068f07c9c7fd90fcf49c6c0689cf49c7fd7a6aa8886c0520aa8887fd79d5c4806c05175c4807fd79d249806c05172498076c34248980751c61c89807fd797ec1806c0511ec18076c33d10180751c5c90180751aea1c48080ac8237749806e60d34607d209fd34604b9250d34607cc886634604b3a3763460464595e34607ebc4288695610079886955db2b8886957ebbe48f69561001b8f6955db25a8f6957eb604ff69560fa3bff6955dac7aff6955d54618f69580a919d706080743dc70607d267cc70604b982dc7060806e5e370607d209d370604b924e370607cc883c70604b3a34c706046459347060806e603bc617d209f3bc614b92503bc61806e55b82597d2094b82594b9245b82597cc87b482594b3a2c4825946458ac8259806e60216157d209f216154b9250216157cc885b16154b3a36b1615806e55a6f857d2094a6f854b9245a6f857cc87b36f854b3a2c36f8546458ab6f858087d6df8607e0d861f86056687a1f8607ef40cf3860613843f38608097fdab8607ef11d2b8606135542b8607ebc411b8606964a017860691e255786080a9799872180749d887217d26dc887214b988d8872180a9797da2180749d6da217d26dc6da214b988d6da2169690a37a6180ab0e2e8688087d0ce86880ab0e1421c8087d0b421c7e0d7ff421c80a91c77ea07fd5ac37ea06c032637ea080a90a1652080a9077a12076bc5af53e875157a753e880a909fbed480a9075fad46bfc29070947fcd37230946bfab12309475156e138947fceac6ac946bfc266ac947fcd3486c946bfaae86c947511fbc70947ebc3da6ce1610074a6ce15db2b3a6ce14644a551567464499c53fb7cc51416ce451fc2a419e880878f9584e7e0d3ed584e566832d584e808327e984e7e08d72984e5663cb2984e7dc25c6984e561d506984e51fc1f2984e809aea7764e7ef409f764e613840f764e8097faaf64e7ef11a2f64e6135512f64e7ebc3e1f64e6100751f64e5db2b41f64e696904c764e69649d1b64e691e225b64e808313e64e8808309754d2809aaedd0597fd8fa03cd26c067403cd27fb5bca3cd26be336a3cd26968e5e3cd2751c2770c4e74e74b60c4e8060e2f4ad27c3fb1b4ad240c81fb4ad280a7bb3e44e80ac6f7b8887bc973a244e4051e1a244e3a89cfe244e7e0d88caf3c56687ccaf3c6138274c56c8047ef6cf6c80598de53e88047ef353e876995d2c8e8805925438e8804786938e876993dd98e880598de47888047ef3478876995d2bc8880592542c8880478692c8876993dd8c888059445ee6c76c3021146c6968c0e89317dc0ef9d9e87dc0ef9cd887fb1794ba6c4b6f37d6a6c4b6f37d69e84b6f37d5d887699d0e656c7688323656c7fd431c296c7bf1a3e656c7cc39c4256c7bf02c0256c7bf0296616c7eb00c1d8d260f4431d8d25da6821d8d27d26e2a44e84b9893a44e87d26e2a38884b9893a3888809ad094a6c802f48ee6767fb5e0f79e86be35af79e869690a379e8809ae6cfe507ef4064fe5061383d4fe507fd7a67343c6c05207343c7fd7a6739e86c0520739e87e0c01ef9185666f5ef91876c1ca648fc751ae9e48fc7fd9153fe506c068f3fe50809aed82b3c80ac8c32b3c76b1ad1ef3c80ab0b0008080ac895f26c7ebc3a783fc7ebc35080fc7de8d3874e87ebc3a7779c7ebc3a3fc9c7ebc350749c7de8d3868887fd7a6aaf3c6c0520aaf3c547831c34e87de8d386f3c80ac860deac80ac8955de180ac8b87621809aefe7a61696901e59a169649a399a1691e1f799a1809ae1279187ef400a7918613837a79188097f15f9187ef110df918613547df91861006bcf9185db2aacf9186968fb77918696493cb918691e190b91880a95fa9edf80a2f1309f580a7a48f4607fd912436246c068c436247fd7a07505c6c051a7505c7fd79a547dc6c0514547dc76c1c7947dc751ae7147dc46441e03f2446441d4d615463c0de6e55809ee8077ac51d2ce2bedf80a8711e2974644e76631980a870f54436968fe235a07fb5db0ec686be3550ec6876c1d3dbc60751af0bf8607ebac5c2cec80a716787ff7fd7a08ac686c051a8ac687cbe234c34e806db68f861805c17df8617672d4df8616c068fd28686c068fb821c76c3492832480a7a493f247cc51416c6078031fb594c78d5181194c7801a7d194c7518f8f34e47518e6965a47dfbe3e061c7dfbe14421c6bd04490724463b2cabace809ee8bd9fc463ac4b858d7d00139546080a9606080480865f0ab3180a9588bbe380a919e5adb80a7a49d8b676be5f014ab75177e814ab76c32743cd276b18893cd276b16940c4e7fd8b57e46c6c062f7e46c809ac8bfe617ef3e83fe6161381f3fe61809a89aa8617ef3a92a8616137e02a86180ac676f8317ef3a68e3e86137dd8e3e880ac4547b2f80719451a6c8070e22996c807194894e88071017c8e8807194888888071017bc8851f3816a44e7ef11fd6f3c613556d6f3c547831c356c54782f271617ebac9471617de759071615da1187b1617e0748a616156623ca61618081363496180ac45488347fd8d5088346c064f0883451ea8bc94e87698512d3317674ec361317dba6bd19617ce6fb919617ce71ae43316968a15d788751c4bc4a6c751c023e46c76c2e2f5ee876c2e2f5288305273c436c3a2a181436c3040d51436c76b1ace7a6c807484199e87d26745abd24b98255abd27fb5781e4616be2f21e46180748418d887d267459f724b982559f727fb5781de316be2f21de3176c2e2be461751c023e4618047865bd4e76b1440e4618082a02c8d256683e2488847e98be356c51c1303356c47d7ed3356c7cb0803e26c7de8cd5105c6964a2beaa86964a2b3c605d8c80487dc5da118703245d4a0061661806b95ba3437fd91e8ab2c7fd91bee72c2e68bac14f080ac8e1d62480ac83ac62480abe70d62480a317b56248027c0e5624798c3ee56242058e3e562480ac8e0ad2480ac8399d2480abe6fad2480a317a2d248027c0d2d24798c3ed2d242058e3d2d2480abe5e462480a3168c6248027bfbc624798c3dbc6242058e2bc62480abd63ae2480a306e2e248027b012e24798c2e12e242058d312e2480a22b9de248026d4cde24798b52cde242057f7cde24801b15ade24797f93ade24204c38ade2478e0ff7de241fada47de24176b41fde2480ac8ec470380ac8e1d60380ac83ac60380abe70d60380a317b56038027c0e5603798c3ee56032058e3e560380ac8e0ad0380ac8399d0380abe6fad0380a317a2d038027c0d2d03798c3ed2d032058e3d2d0380ac828360380abe5e460380a3168c6038027bfbc603798c3dbc6032058e2bc60380abd63ae0380a306e2e038027b012e03798c2e12e032058d312e0380a22b9de038026d4cde03798b52cde032057f7cde03801b15ade03797f93ade03204c38ade0378e0ff7de031fada47de03176b41fde0380ac8ec44f380ac8e1d3f380ac83ac3f380abe70d3f380a317b53f38027c0e53f3798c3ee53f32058e3e53f380ac8e0aaf380ac8399af380abe6faaf380a317a2af38027c0d2af3798c3ed2af32058e3d2af380ac82833f380abe5e43f380a3168c3f38027bfbc3f3798c3dbc3f32058e2bc3f380abd63abf380a306e2bf38027b012bf3798c2e12bf32058d312bf380a22b9dbf38026d4cdbf3798b52cdbf32057f7cdbf3801b15adbf3797f93adbf3204c38adbf378e0ff7dbf31fada47dbf3176b41fdbf380ac8e08c0380ac8397c0380abe6f8c0380a317a0c038027c0d0c03798c3ed0c032058e3d0c0380ac828150380abe5e250380a3168a5038027bfba503798c3dba5032058e2ba50380abd638d0380a306e0d038027b010d03798c2e10d032058d310d0380a22b9bd038026d4cbd03798b52cbd032057f7cbd03801b15abd03797f93abd03204c38abd0378e0ff7bd031fada47bd03176b41fbd0380ac826578380abe5c678380a3166e7838027bf9e783798c3d9e7832058e29e78380abd61cf8380a306c4f838027aff4f83798c2df4f832058d2f4f8380a22b7ff838026d4aff83798b52aff832057f7aff83801b158ff83797f938ff83204c388ff8378e0ff5ff831fada45ff83176b41dff8380abd49728380a3053f2838027ae6f283798c2c6f2832058d16f28380a229fa2838026d32a283798b512a2832057f62a283801b140a283797f920a283204c370a28378e0fdda2831fada2da283176b405a28380a215182838026be48283798b3c482832057e148283801aff28283797f7d28283204c222828378e0e8f82831fad8df8283176b2b782838019e53d283797e633d283204b083d28378dfcf0d2831fac740d283176a118d28378d120252831f9dc525283175b62a52831699911528380ac4d8d16c80a7e5e116c80616b2116c7c4039e116c40c8a7e116c80ac8bc3b6c80ac4d1db6c80a7e571b6c80616ab1b6c7c403971b6c40c8a771b6c80ac8ecf56180ac8ecf45980ac8ece1c980a97fb456c8074a3a456c7d26e2a456c4b9893a456c80ac6a43d6c80a97a7bd6c80749e6bd6c7d26dd6bd6c4b988e6bd6c80ac699cc6c80a979d4c6c80749dc4c6c7d26dcc4c6c4b988dc4c6c80ac083448080a4b0c0480803af8a04807a72e6e04802b28cee048080abfb2708080a4a3b3080803aeb930807a72d9d30802b28c1d308080a3e7c1080803a2fa10807a721de10802b2805e1080802fe8650807a67d6a50802b1dbea508079dae1250802a90c9250802321d6e508080abf9d8e8080a4a264e80803aea44e807a72d884e802b28c084e8080a3e672e80803a2e52e807a721c92e802b280492e80802fe716e807a67d556e802b1dbd56e8079dadfd6e802a90c7d6e802321d596e8080a3d42d280803a1c0d2807a720a4d2802b27f24d280802fd4d12807a67c3112802b1dab1128079dacd912802a90b5912802321c351280802eda392807a66c8792802b1cb07928079d9d2f92802a8fbaf92802320c8b928079cc9bf52802a8283f5280231391b528022635ed528080ac858045480ac083445480a4b0c0454803af8a04547a72e6e04542b28cee045480abfb2705480a4a3b3054803aeb930547a72d9d30542b28c1d305480a3e7c1054803a2fa10547a721de10542b2805e1054802fe8650547a67d6a50542b1dbea505479dae1250542a90c9250542321d6e505480abf9d8e5480a4a264e54803aea44e547a72d884e542b28c084e5480a3e672e54803a2e52e547a721c92e542b280492e54802fe716e547a67d556e542b1dbd56e5479dadfd6e542a90c7d6e542321d596e5480a3d42d254803a1c0d2547a720a4d2542b27f24d254802fd4d12547a67c3112542b1dab1125479dacd912542a90b5912542321c351254802eda392547a66c8792542b1cb07925479d9d2f92542a8fbaf92542320c8b925479cc9bf52542a8283f5254231391b525422635ed525480ac85801c080ac08341c080a4b0c01c0803af8a01c07a72e6e01c02b28cee01c080abfb26dc080a4a3b2dc0803aeb92dc07a72d9d2dc02b28c1d2dc080a3e7c0dc0803a2fa0dc07a721de0dc02b2805e0dc0802fe864dc07a67d6a4dc02b1dbea4dc079dae124dc02a90c924dc02321d6e4dc080abf9d8bc080a4a264bc0803aea44bc07a72d884bc02b28c084bc080a3e672bc0803a2e52bc07a721c92bc02b280492bc0802fe716bc07a67d556bc02b1dbd56bc079dadfd6bc02a90c7d6bc02321d596bc080a3d42cfc0803a1c0cfc07a720a4cfc02b27f24cfc0802fd4d0fc07a67c310fc02b1dab10fc079dacd90fc02a90b590fc02321c350fc0802eda38fc07a66c878fc02b1cb078fc079d9d2f8fc02a8fbaf8fc02320c8b8fc079cc9bf4fc02a8283f4fc0231391b4fc022635ed4fc080ac857dca080ac0831ca080a4b0bdca0803af89dca07a72e6ddca02b28ceddca080abfb248a080a4a3b08a0803aeb908a07a72d9d08a02b28c1d08a080a3e7be8a0803a2f9e8a07a721dde8a02b2805de8a0802fe8628a07a67d6a28a02b1dbea28a079dae1228a02a90c9228a02321d6e28a080abf9d66a080a4a2626a0803aea426a07a72d8826a02b28c0826a080a3e6706a0803a2e506a07a721c906a02b2804906a0802fe7146a07a67d5546a02b1dbd546a079dadfd46a02a90c7d46a02321d5946a080a3d42aaa0803a1c0aaa07a720a4aaa02b27f24aaa0802fd4ceaa07a67c30eaa02b1dab0eaa079dacd8eaa02a90b58eaa02321c34eaa0802eda36aa07a66c876aa02b1cb076aa079d9d2f6aa02a8fbaf6aa02320c8b6aa079cc9bf2aa02a8283f2aa0231391b2aa022635ed2aa080a4a241ee0803aea21ee07a72d861ee02b28c061ee080a3e64fee0803a2e2fee07a721c6fee02b28046fee0802fe6f3ee07a67d533ee02b1dbd33ee079dadfb3ee02a90c7b3ee02321d573ee080a3d40a2e0803a1bea2e07a720a2a2e02b27f22a2e0802fd4ae2e07a67c2ee2e02b1daaee2e079dacd6e2e02a90b56e2e02321c32e2e0802eda162e07a66c8562e02b1cb0562e079d9d2d62e02a8fbad62e02320c8962e079cc9bd22e02a8283d22e0231391922e022635eb22e080a3d24cae0803a1a2cae07a72086cae02b27f06cae0802fd2f0ae07a67c130ae02b1da930ae079dacbb0ae02a90b3b0ae02321c170ae0802ed858ae07a66c698ae02b1cae98ae079d9d118ae02a8fb918ae02320c6d8ae079cc9a14ae02a828214ae023138fd4ae022635cf4ae0802ec0da6e07a66af1a6e02b1c971a6e079d9b99a6e02a8fa19a6e02320af5a6e079cc82966e02a826a966e0231378566e0226345766e079cb49586e02a8131586e023123f186e022620c386e02251e56c6e080abd62ffdc80a306d7fdc8027b007fdc798c2e07fdc2058d307fdc8026d4c2fdc798b52c2fdc2057f7c2fdc801b15a2fdc797f93a2fdc204c38a2fdc78e0ff72fdc1fada472fdc176b41f2fdc80ac83a6edf80abe707edf80a317afedf8027c0dfedf798c3edfedf2058e3dfedf80ac8e055df80ac83945df80abe6f55df80a3179d5df8027c0cd5df798c3ecd5df2058e3cd5df80ac2ab5ce180a64b25ce1804e31b5ce17b599035ce135f8bb35ce180ac2044ce180a640b4ce1804e2744ce17b5985c4ce135f8b0c4ce180a5a415ce1804d8aa5ce17b58e925ce135f81425ce18044bb4dce17b5019cdce135ef44cdce17ad4c2fdce13573edfdce12ed86bfdce180ac8e17ccf80ac83a6ccf80abe707ccf80a317afccf8027c0dfccf798c3edfccf2058e3dfccf80ac8e053cf80ac83943cf80abe6f53cf80a3179d3cf8027c0cd3cf798c3ecd3cf2058e3cd3cf80ac88aebd980ac2ab5bd980a64b25bd9804e31b5bd97b599035bd935f8bb35bd980ac2044bd980a640b4bd9804e2744bd97b5985c4bd935f8b0c4bd980a5a415bd9804d8aa5bd97b58e925bd935f81425bd98044bb4dbd97b5019cdbd935ef44cdbd97ad4c2fdbd93573edfdbd92ed86bfdbd980ac889899d80ac2a9f99d80a64b0f99d804e319f99d7b59901f99d35f8bb1f99d80ac202e99d80a6409e99d804e272e99d7b5985ae99d35f8b0ae99d80a5a3ff99d804d8a8f99d7b58e90f99d35f8140f99d8044bb3799d7b5019b799d35ef44b799d7ad4c2e799d3573ede799d2ed86be799d80ac888f51d80ac2a9651d80a64b0651d804e319651d7b59901651d35f8bb1651d80ac202551d80a6409551d804e272551d7b5985a551d35f8b0a551d80a5a3f651d804d8a8651d7b58e90651d35f8140651d8044bb2e51d7b5019ae51d35ef44ae51d7ad4c2de51d3573edde51d2ed86bde51d80aad83a72480879ada7247e0d4a1a72456683e1a72480aad065b2480879305b247e0d4245b2456683645b2480832b59b247e08da99b245663ce99b247dc25fd9b24561d53d9b2451fc2299b248082ae0db247e085d4db245663514db247dc1e28db24561cd68db2451fba54db2480a2145191a8026bd8191a798b3b8191a2057e08191a801afe6191a797f7c6191a204c216191a78e0e83191a1fad8d3191a176b2ab191a8019e47691a797e627691a204b077691a78dfce4691a1fac734691a176a10c691a78d11f5e91a1f9dc45e91a175b61de91a1699904e91a8097a25e56c7ef0c1de56c6134f8de56c8087d03c4807e0d7f7c4805668737c4808087cacc1807e0d7a0c18056686e0c1807fb170344806bdeea3448080a72b8663c8060b0c663c7c3f7f8663c40c7ed8663c80a72b4eb3c8060b08eb3c7c3f7f4eb3c40c7ed4eb3c80a7261633c8060ab5633c7c3f7a1633c40c7e81633c80a6c81d33c80604d5d33c7c3f1c1d33c40c78a1d33c80a72b866268060b0c66267c3f7f8662640c7ed8662680a72b4eb268060b08eb267c3f7f4eb2640c7ed4eb2680a726163268060ab563267c3f7a1632640c7e81632680a6c81d32680604d5d3267c3f1c1d32640c78a1d32680a72b8649a8060b0c649a7c3f7f8649a40c7ed8649a80a72b4e99a8060b08e99a7c3f7f4e99a40c7ed4e99a80a7261619a8060ab5619a7c3f7a1619a40c7e81619a80a6c81d19a80604d5d19a7c3f1c1d19a40c78a1d19a80a72b84bda8060b0c4bda7c3f7f84bda40c7ed84bda80a72b4d0da8060b08d0da7c3f7f4d0da40c7ed4d0da80a726148da8060ab548da7c3f7a148da40c7e8148da80a6c81b8da80604d5b8da7c3f1c1b8da40c78a1b8da8058ae76d9a7c377d36d9a40bfeb36d9a7bcdc516d9a40563316d9a3a8e2156d9a8058ae3f29a7c377cff29a40bfeaff29a7bcdc4df29a405632df29a3a8e211f29a8058a906a9a7c3777c6a9a40bfe5c6a9a7bcdbfa6a9a40562da6a9a3a8e1be6a9a80584b0da9a7c3719cda9a40bf87cda9a7bcd61ada9a4055cfada9a3a8dbdeda9a76c2b6b5ee0751bd635ee074e6fa25ee080ac6a38f2480a97a70f2480749e60f247d26dd60f244b988e60f2480ac831f8a580abe6808a580a317288a58027c0588a5798c3e588a52058e3588a580ac692280380a9795a80380749d4a8037d26dc4a8034b988d4a803806e5fc18037d209ec18034b924fc18037cc885518034b3a3651803464594d180380ac83376b980abe6986b980a317406b98027c0706b9798c3e706b92058e3706b980ac4d7d86080a7e5d186080616b118607c4039d186040c8a7d186080ac8b0d13480a7e4bb134806169fb1347c4038bb13440c8a6bb13480aad80da6180879aada617e0d49eda6156683deda6180833301a617e08e241a615663d641a617dc26781a61561d5b81a6151fc2a41a6180ac6912fff80a9794afff80749d3afff7d26dc3afff4b988d3afff806e5fb1fff7d209eb1fff4b924fb1fff7cc88541fff4b3a3641fff464594c1fff80ac8afd27c80ac4c5727c80a7e4ab27c806169eb27c7c4038ab27c40c8a6ab27c80ac8e874f580ab16a34f58087d9434f57e0d88834f556687c834f580aad7fd4f580879a9d4f57e0d49dd4f556683ddd4f5808332f14f57e08e2314f55663d6314f57dc267714f5561d5b714f551fc2a314f580ab1633edf8087d8d3edf7e0d8813edf56687c13edf80aad78dedf80879a2dedf7e0d496dedf56683d6dedf80833281edf7e08e1c1edf5663d5c1edf7dc26701edf561d5b01edf51fc29c1edf809aef67edf7ef40ee7edf613845e7edf8097ff9fedf7ef11f1fedf6135561fedf8097a1a6edf7ef0c126edf6134f826edf8026c877094798b46770942057eb77094801b0957094797f8757094204c2c570941fad9827094176b35a709480ac8ebfce480ab16dbce48087d97bce47e0d88bbce456687cbbce480ac7fe722480ab08032248087caa32247e0d79e322456686de322480ac8ec46a080ab16e06a08087d9806a07e0d88c06a056687cc06a080ab0a9f5a080ac7fe71a080ab08031a08087caa31a07e0d79e31a056686de31a080ab07f83dc8087ca983dc7e0d79d83dc56686dd83dc80ab0a8fd9c80ab07f399c8087ca9399c7e0d79d399c56686dd399c809ae9e461c7ef4096461c6138406461c8097fa1c61c7ef1199c61c6135509c61c6100748c61c5db2b38c61c809ae12c3dc7ef400ac3dc613837ac3dc8097f1643dc7ef110e43dc613547e43dc61006bd43dc5db2aad43dc804d848534e7b58e30534e35f80e0534e8044b52d34e7b5013ad34e35ef3ead34e7ad4bcdd34e3573e7dd34e2ed865dd34e80a30dc30d98027b6f30d9798c34f30d92058d9f30d980abd2aa0d980a303520d98027ac820d9798c2a820d92058cf820d980abdd03d9980a30dabd998027b6dbd99798c34dbd992058d9dbd9980abd292d9980a3033ad998027ac6ad99798c2a6ad992058cf6ad99807440634e47d267f634e44b9830634e4806e60d34e47d209fd34e44b9250d34e47cc886634e44b3a37634e4464595e34e480a90a1658380742e065837d266d065834b981e06583806e4e765837d208d765834b923e765837cc874065834b3a25065834645838658380a9077a18380742b6a1837d266a6a1834b981b6a183806e4bda1837d208ada1834b923bda1837cc8716a1834b3a226a183464580ea1837fd9186ece16c06926ece17fb5db0ece16be3550ece16969044ece17fb17362ce16bdeed62ce169649ca2ce1691e21e2ce1801a5af14f5797ed8f14f5204b7df14f578e044c14f51face9c14f5176a87414f5801a531c8f5797ed11c8f5204b761c8f578e03cec8f51face1ec8f5176a7f6c8f58019d5d08f5797e53d08f5204af8d08f578dfbfa08f51fac64a08f5176a02208f5168f169763180ac676fdd280ac4aef9be806168839be7c4037439be80ac676f1727bce5b3684e4056c93684e7bce5b355be4056c9355be809aa698f617ef3c618f616137fd18f6180ac451146174e745b8f617e08e27888874e78f3f56c7bcb327076c4053a07076c3a8b8eb076c7bcb32707614053a0707613a8b8eb07617bcb32706594053a0706593a8b8eb06597bcb326f3c94053a06f3c93a8b8eaf3c9464223a656c7d24c5a586c4b9676a586c806ca71586c7d1ee61586c4b90971586c7ebc438fa6c61007a8fa6c5db2b98fa6c80727c3486c7d24bb3486c4b966c3486c806c9ca486c7d1edba486c4b908ca486c7ebc3e5726c6100755726c5db2b45726c7eb53d0766c60f9740766c5dabb30766c7eb24d3f66c60f6843f66c5da8c33f66c8056f0ce5767c35bf8e57640be2d8e57680a3d043b3280a3919db32809f29f1b328074a36ca6c7d26e26ca6c8056edfa6767c35bcba67640be2aba6768056af546767c357e1467640bdec14676805247a86767c31166867640b984686768056f0ce3667c35bf8e36640be2d8e36680a3d043a2a80a3919da2a809f29f1a2a8056edfa4667c35bcba46640be2aba4668056af544667c357e1446640bdec14466805247a84667c31166846640b984684668056f0cc4767c35bf8c47640be2d8c47680a3d04279a80a3919c79a809f29f079a8056edf85767c35bcb857640be2ab85768056af525767c357e1257640bdec12576805247a65767c31166657640b98466576806a28d81997d1c67d81994b8e18d8199806a09851997d1c48851994b8df985199806719bd1997d1958bd1994b8b09bd19976ba905463c7513afd463c7db60ec24f4561102c24f451efd1824f47db31efa4f4560e12fa4f451ece1ba4f47bad734e0f64035e14e0f67bad53fb0f64035c1fb0f67baa64330f64032d2330f67b7588230f63ffdf6230f67bad72a6ff64035e0a6ff67bad5353ff64035c153ff67baa638bff64032d18bff67b75877bff63ffdf57bff639e7435ef9a39e7240bf9a39e43443f9a39af5833f9a8087d41b26c7e0d835b26c5668775b26c7fd915403fc6c068f403fc7fd9153f79c6c068f3f79c80abe59874980a316407498027bf70749798c3d707492058e27074980ac6a3446080a97a6c46080749e5c4607d26dd5c4604b988e5c460807440634607d267f634604b98306346080ac82de81280abe63f81280a316e78128027c017812798c3e178122058e31781280ac68e623480a9791e23480749d0e2347d26dc0e2344b988d0e23480a91b2523480743f152347d267e152344b982f15234806e5f852347d209e852344b924f852347cc885152344b3a36152344645949523480ac82f59c680abe6569c680a316fe9c68027c02e9c6798c3e2e9c62058e32e9c680ac68ced6880a97906d6880749cf6d687d26dbf6d684b988cf6d6880a91b0dd6880743efdd687d267dfdd684b982efdd68806e5f6dd687d209e6dd684b924f6dd687cc884fdd684b3a35fdd684645947dd6880ac68d130c80a9790930c80749cf930c7d26dbf930c4b988cf930c80a91b1030c80743f0030c7d267e0030c4b982f0030c806e5f7030c7d209e7030c4b924f7030c7cc8850030c4b3a360030c4645948030c80ac68c31b880a978fb1b880749ceb1b87d26dbeb1b84b988ceb1b880a91b021b880743ef21b87d267df21b84b982ef21b8806e5f621b87d209e621b84b924f621b87cc884f21b84b3a35f21b8464594721b880ac688b69780a978c369780749cb36977d26dbb36974b988cb369780a91aca69780743eba6977d267dba6974b982eba697806e5f2a6977d209e2a6974b924f2a6977cc884ba6974b3a35ba6974645943a697809aeee06957ef40e60695613845606958097ff186957ef11e98695613555986958097a11f6957ef0c09f6956134f79f69580ac200d15280a6407d152804e270d1527b59858d15235f8b08d15280a91bdbc6180743fcbc617d267ecbc614b982fcbc6180ac27d884e80a6484884e804e2ed884e7b598d5884e35f8b85884e80a91158259807435482597d2674482594b98254825980ac1fecd2e80a6405cd2e804e26ecd2e7b59856cd2e35f8b06cd2e80a91bc161580743fb16157d267eb16154b982fb161580ac27bcde680a6482cde6804e2ebcde67b598d3cde635f8b83cde680a91146f8580743536f857d267436f854b982536f857fb176d78606bdef0d786080a97f7ca618074a36ca617d26e26ca614b98936ca6180ac696072180ac863908980ac6f344f580a97f6c4f58074a35c4f57d26e25c4f54b98935c4f580ac601f4f580a970574f5807494474f57d26d3474f54b9884474f580ac6945a2180ac6014d6180a9704cd618074943cd617d26d33cd614b98843cd6180444c8b84e7b4fab0b84e35eed60b84e7ad4543b84e35737f3b84e2ed7fd3b84e808332876037e08e1c76035663d5c76037dc26707603561d5b0760351fc29c76037fd91e57a616c069857a617fb5e0f7a616be35af7a6176c34b97a61751c6b17a6174e78f07a61804ded67ee17b594be7ee135f876e7ee180a5fc66ee1804de2f6ee17b594176ee135f86c76ee18087d36ac6880ac861286880a606b7abd804ded47abd7b594bc7abd35f876c7abd80a5fc46abd804de2d6abd7b594156abd35f86c56abd80ab10b061c8087d35061c7e0d829061c5668769061c80ac85f821c1fa334f594c1760d27594c80a0b3aefdc7fd5ac37f246c032637f2480a22b8e59c80a0b3aa59c7fd5ac334e46c0326334e480a21f51edc80a0a76dedc80a90a165a47fd599d65a46c0313d65a480a21cb5adc80a0a4d1adc80a9077a1a47fd5973a1a46c03113a1a480a2257d5a47fceb53d5a46bfc2f3d5a480a0ad995a47fcd3d595a46bfab7595a480a59df546c76bc5af546c75157a7546c80a22b92f5880a0b3aef5880a22b8e51880a0b3aa51880a21f51e5880a0a76de587fd599d65206c0313d652080a21cb5a5880a0a4d1a587fd5973a1206c03113a12080a2257d5207fceb53d5206bfc2f3d52080a0ad995207fcd3d595206bfab75952080a59df53e880a90a009147fd599c09146c0313c091480a907645147fd597245146c03112451480a225679147fceb5279146bfc2f2791480a0ad839147fcd3d439146bfab74391480a59dd499476bc5ad499475157a5499480a21f4265480a0a75e6547fd599bbed46c0313bbed480a21ca625480a0a4c22547fd5971fad46c03111fad480a22562ed47fceb522ed46bfc2f22ed480a0ad7eed47fcd3d3eed46bfab73eed480a59dcff5476bc5acff5475157a4ff5476bc4e9389480a58ef749476bc4bf749475156b7749476b8dc4709476b76463094751083e30947acdd223be1356cfd23be12ed17b23be17ebc43b7ce461007ab7ce45db2b9b7ce47ebc34df22461006bdf2245db2aadf224806e4184f247d208084f244b923184f247cc86714f244b3a1814f2446457694f24806e2c4f6837d206b4f6834b921c4f6837cc851df6834b3a02df6834645615f68380a7c67e86080614bbe8607c401a7e86040c8887e86080a7b1c1a3480613701a347c4005c1a3440c873c1a34804d1d0c3737b587b8c37335f7a68c3738097fa36ce17ef119b6ce1613550b6ce1806d70415677d1faf415674b9160415677cc795d15674b3946d156780a5f25655f804dd8e655f7b59376655f35f8626655f80a6f5b3fcc80607af3fcc7c3f49b3fcc40c7b7b3fcc80975d8199d7ef07d0199d6134b40199d7ebba0f199d60ffd7f199d5db216f199d806d64b53fb7d1fa3b53fb4b9154b53fb7cc78a453fb4b393b453fb80a6e9eb93680606f2b9367c3f3deb93640c7abeb936809749010b17ef068810b161349f810b17ebb8c710b160ffc3710b15db202710b180970a4b1f97ef029cb1f9613460cb1f97ebb4dbb1f960ff84bb1f95db1c3bb1f976c29a1b0d9751bb99b0d974e6dd8b0d97cc88672ce84b3a3772ce8464595f2ce84b36c516ce446422396ce4801ea93cd937983273cd93204fcc3cd938018c9acd93797d47acd932049ecacd93801e9c2f99379831a2f993204fbf2f9938018bc9f993797d3a9f9932049df9f9937ebc3b0a8e16100720a8e15db2b10a8e17eb1e6ab19d60f61dab19d5da85cab19d7eb06ec719d60f4a5c719d5da6e4c719d2eaf1067ce12eaf1067bd92eaf105199d2eaf104851d2e6f46961af2e6f07f01af2e1af8331af2df7bad31af80a7dd653e8806162a53e87c4031653e840c89f653e880aad80d9e880879aad9e87e0d49ed9e856683ded9e87e08e2419e85663d6419e880ac4a49bd280a7e29dbd2806167ddbd27c40369dbd240c8a49dbd280aacd9c9d28087903c9d27e0d3f7c9d25668337c9d2808328909d27e08d7d09d25663cbd09d27dc25d109d2561d51109d251fc1fd09d280aaccf584e80ac8bc33a580ab13df3a58087d67f3a57e0d85bf3a5566879bf3a580ac8926f8f80ab1142f8f8087d3e2f8f7e0d8322f8f56687722f8f809aed13a597ef40c93a5961384393a598097fd4ba597ef11ccba59613553cba597ebc40bba59610077bba595db2b6bba597fd918e764e6c0692e764e7fb5db8764e6be3558764e7fb173db64e6bdeeddb64e806127414ab7c3ff6014ab40c864014ab7ef3ce5d0596138055d05980a75db4ad28061407e44e7c400f3e44e40c87d3e44e80aab5e63a574e76fb49e8805928163ab7c37f6d63ab40c064d63ab8087d98af3c805db1ea7617c3c80aa76140c4eeaa76180598e1cee88047ef6cee880598e1c2888047ef6c288765eac6cf6c76704ae546c765eac3546c766fe24396c765e439396c3a3bb6c43617dc1d4ac961561cc8ac96180741607bd280741606f727fb597a89316be311a89313a3bb6c2eab7cfd86d6a6c7cfd86d69e87cfd86d5d887c254648f6140adb448f617bcd2cd8f6140559ad8f617c254648e5940adb448e597bcd2cd8e5940559ad8e597c254647bc940adb447bc97bcd2cd7bc940559ad7bc93a54f8d326c3a54f8d32613a54f8d31593a54f8d1ec97518f902d6c7cf9ef1fe6c4b6ba01fe6c74c0deebc6c7d017d6526c4b732e6526c6c01abc296c7f7c1773d6c6ba99173d6c74bbf75786c7f770df056c6ba487f056c8095c474e6c7bf51632d6c7cc5118a16c7bf1a14a16c80a919e696c7cc399a616c80a7a20296c7cc883d696c7bf5139696c487283a726c4524c2a726c486b2c3326c451d6b3326c8056eca73987c35bb6739840be29673988056ef437777c35be0377740be2c0377780a38e5a51f809f26ae51f807d60b94857e030ff9485565e03f9485807d5e1d0647e030d5d064565e015d064809096dd0f27ee9b65d0f2612ded5d0f2808f1ef90f27ee83e790f2612c75790f280a38e5928f809f26ad28f807d60b81f57e030ff81f5565e03f81f5807d5e1bdd47e030d5bdd4565e015bdd4809096dc4927ee9b65c492612ded5c492808f1ef84927ee83e78492612c7578492807d5e1d1827e030d5d182565e015d182807be6391827e019579182565c89791827db62cf9cf5561120f9cf551efefb9cf57db62a5d8d456111e5d8d451efed1d8d47eae94398d260f2cb398d25da50a398d280a3cf9ca327c94316cce94b05e26cce97c92b988ce94b046a88ce97c6f7c28ce94ae12d28ce97d7ad4bacf555d5c8bacf5515489fcdf4769e968b56c802f6d74d987d7bb6cd4dc55d6aacd4dc802f48b1a987d7b4e2b9dc55d6422b9dc802f6d74d147d7bb6cd35055d6aacd350802f48b1a147d7b4e2b85055d6422b850802f6d740b47d7bb6cba9055d6aacba90802f48b0db47d7b4e29f9055d64229f907d7b72754f455d666754f451555dcdc507d7b4db21f455d641b21f45154f52c1504e8c9e3ac504e8c5f94c507c401476d6140c88276d6180ac285a74e7bab0f7e41040337d7e4107b76336e4103ffea16e41080ac28594be7bab0f7bef040337d7bef07b76336bef03ffea16bef07baddc96cf640364a96cf651557ff9c447bae3f909e04036ad909e0802bf506f8f7ff718f6f8f764605ee6767c9376598e94b0527598e97c7038f98e94ae1e9f98e9802f8fa0d8c5154f568d187c92e8f4ad34b0499f4ad37c6fab94ad34ae15c94ad368c21eef51668b0803f51640c85b86b4e40c81ce0b4e40c85b858be40c81cdf8be4e8d04be4f44e7b660e4f44cd4858e4f44e8c681f4f44e7ac96f4f44cd3e8ef4f438eafd4c2c838c7bfec2c8364d6f2c2c838eafd4c03438c7bfec034364d6f2c03438eafd49b1438c7bfe9b14364d6f29b1438eada6045338c79d00453364d4c4045338ec92da65479ca1d5baf779a6dffbaf7772c8f3baf7595c12f1c5338eafba365438c7be43654364d6d8365443bc194455343aa7a9455342039a145538097f6d08fc7ef116508fc61354d508fc610071408fc5db2b0408fc7ef40d0316c6138440316c80ac8bc3ae8809aed13ae87ef40c93ae861384393ae880ac8548248809ae6982487ef4061824861383d1824876c342488fc751c61c88fc74e785b88fc8098001fa6c7ef11f9fa6c6135569fa6c7ebacbaba6c60ff02aba6c5db141aba6c80865bff76c7e0c0b3f76c5666ff3f76c80ab0d643508097f6d03507ef1165035061354d5035076c1d3b343c751af33343c7ebac25c8fc60fef95c8fc5db1385c8fc7fb1794b9e86bdef34b9e86964a28b9e876c1d3b39e8751af3339e87fb16ffc8fc6bdee9fc8fc6964993c8fc80ac82e3a507fd912a3a506c068ca3a50751c5f640808087d9539e87e0d88939e856687c939e88087d41b1e87e0d835b1e85668775b1e880ab16b2d8880ab117a5887ef40d02b3c61384402b3c76c34932b3c76c1d3eaf3c76c1c8000807fd9191f26c6c06931f26c80ac895f1e87fd9191f1e86c06931f1e87fd91e56d886c069856d8880ac895e5887fd9191e5886c06931e58876c3465f26c7de8ca383fc7de8ca008fc7de8c4c80fc7ebacbe34e87de75ba34e87de8ca3779c7de8c9ffc9c7de8c4c749c7ebacbe28887de75ba28887ebac25c9807de7521c9807ebabd241807de74ce41805da11b174e874e78f3f4e87dfbea1a8045656de1a8047dfbe9e2d045656dde2d047dfbe4aa5045656d8aa5047ee270ee8046126a7ee804808661a68047fa2ca9ae346bd0449ae34809aeaaf1e85da111c84807dfbe0948fc5656d4948fc7dfbdb5c0fc5656cf5c0fc7dfbe093c9c5656d493c9c7dfbdb5b49c5656cf5b49c7ee2676898061269e68980808658209807fa2c14c4806bd03b4c4807ee2623018061269930180808652e81807fa2beb00806bd038b008074e7835408076b1a3d04805478318b9e854782c531e8547831c28885478318ad8854782c525887ebacbe2f3c7de75ba2f3c809ae75deac7ef406ddeac61383dddeac8097f795eac7ef11715eac61354e15eac7ebc3b05eac61007205eac5db2b105eac80ac7db880a80ac8ab7d4a80ab1171de18087d411de17e0d8351de156687751de180ab13a36218087d6436217e0d85836215668798362180ab0e619a18087d1019a17e0d80419a1566874419a180abd2dcada80a30384ada8027acb4ada798c2ab4ada2058cfb4ada7ef40f67a6161384667a618098001fa617ef11f9fa616135569fa617ebc438fa6161007a8fa615db2b98fa6180abdfdc01a80a3108401a8027b9b401a798c37b401a2058dcb401a809aeaa5de17ef40a25de161384125de18097faddde17ef11a5dde16135515dde17ebc3e4dde16100754dde15db2b44dde1809aecd76217ef40c57621613843576218097fd0f6217ef11c8f6216135538f6217ebc407f6216100777f6215db2b67f6217fd916059a16c0690059a17fb5d8a59a16be352a59a17fb170f99a16bdeeaf99a180ac7fe276080ab07fe7608087ca9e7607e0d79de76056686dde76080ac860de28809ae75de287ef406dde2861383ddde288097f795e287ef11715e2861354e15e287ebc3b05e2861007205e285db2b105e2880ab07f39188087ca939187e0d79d391856686dd391880ac85f8198809ae7481987ef406c819861383dc81988097f7801987ef1170019861354e001987ebc3af0198610071f01985db2b0f01987fd90f979186c0689979187fb5d2379186be34c379187fb16a8b9186bdee48b91880a90b9c07380742f8c0737d266e8c0734b981f8c07380a90b95be780742f85be77d266e85be74b981f85be7806da6343ef7d1fe5343ef4b9196343ef7cc7cbc43ef4b397cc43ef4644db443ef806d9e3ec937d1fdd3ec934b918e3ec937cc7c3cec934b3974cec934644d34ec9376c34923860751c68a386074e78c938607acdd61f3ef356d011f3ef2ed17f1f3ef8074406e32c7d267f6e32c4b98306e32c8097a226a617ef0c1a6a616134f8a6a617ebbe596a6161001c96a615db25b96a6180748399edf7d26c299edf4b987399edf80ac49baf0080a91b4cf0080743f3cf007d267e3cf004b982f3cf0080279a609f5798c18609f52058bd609f576c32c44a61751c4bc4a6174e76fb4a6180a7a49a32c80a90da586c80a795c186c80a7a493ea080a7923252080a78f9612080a90d84d9480a795a0d9480a79217ed480a78f7bad47cc50fffa214b36c0ffa2146421f7fa21809ae3d36247ef4035362461383a536248097f40b6247ef1138b62461354a8b6247cc70e83f244b38bf83f247cc7cde93594b397ee93594644dd693597cc70dcd6154b38becd6157cbefe66e554b30af66e55801f65171797983e31717920508817179809668d84f57eef88584f56133bf584f57cbaf4f81234b2ca5f8123463804781238053dc83fe67c32ab43fe640bb1943fe62e6f48c30ac7aeeb721d6f358de221d6f7acb79c1d6f356aa4c1d6f1942ab2290d15f4ea2290d193ccb9290d15ef0a9290d806db9192597d1ff8192594b91a9192597cc7dea92594b398fa92594644ee29259806db907f857d1ff807f854b91a907f857cc7de97f854b398f97f854644ee17f858073950e2977d25d40e2974b97850e2977fd91e7fc606c06987fc607fb5e11fc606be35b1fc6080a8694969780738d396977d25cc396974b977d39697806d305d6977d1f6f5d6974b91205d6977cc755ed6974b3906ed6974644656d69776c34bbfc60751c6b3fc6074e78f2fc6080a8fa5be6180741e4be617d265d4be614b980e4be6180a8f217c6180741607c617d265507c614b980607c6180a8f691f1980741a81f197d265981f194b980a81f1980a8f0eeb59807414deb597d2653deb594b9804deb59806db2563197d1ff1563194b91a2563197cc7d7e63194b3988e631980a2a74418380275074183798bce741832058737418380ac827eb60809ae3ceb607ef4034eb6061383a4eb6080ab90dba4f807394e54437d25d3e54434b9784e54437fd912435a06c068c435a07fb5d4e35a06be34ee35a080a86800bbb80738bf0bbb7d25caf0bbb4b977bf0bbb76c345aec68751c652ec6874e7891ec6876c1d13f86060fefcc2cec5db13bc2cec7eb249140e160f680140e15da8bf140e1807242b6adf7d2481b6adf4b9632b6adf80ab0e29e2880696394b1f7d1ba294b1f4b8d5394b1f80a44ad9112801f98333f9798416333f92050bb333f98093e5d98037eed055980361313c5980380a2a741fff8097f406be47ef11386be461354a86be4808f7757fc37ee896d7fc3612ccdd7fc3806c3a723197d1e79723194b902a723197fb17362c686bdeed62c687fb16d375a06bdee7375a08048fd123197b545b9231935f386923198048f2a13197b54512131935f37c213194b2fd44c34e7cbdbcc63434b2f6dc6343463acc463438048585a3437b53b6da34335f2e1da34380485840a5f7b53b6c0a5f35f2e1c0a5f801e9b7a31f7983197a31f204fbe7a31f6c03263e32c7fd915d28687fd233d5c686bffadd5c687fd0bbf1c686bfe35f1c687fd9185461c6c06925461c7fd915b821c7fd233bb61c6bffadbb61c7fd0bbd761c6bfe35d761c7eae6e3e7dc7eacf65a7dc78dd8d267dc780a1ce67dc7cc5141b7247ebc376bd9c7ebc34cf99c7eae6e39d9c7eacf655d9c78dd8d21d9c780a1ce1d9c7eae5bdce5c7eace3f8e5c78dd7ac4e5c780a0a84e5c7cc4fb995247eae5940a5c7eace15ca5c78dd7828a5c780a07e8a5c7cc4f8fd12478d6962be5c780325ebe5c7cbaa4b3d2478d51e47e5c7801ae07e5c7cb92ccfd2478da0ea3d2478069e63d247ebc37707587ebc34d43587eae6e3e7587eacf65a75878dd8d26758780a1ce67587cc5141b6a07ebc376bd187eae6e39d187eacf655d1878dd8d21d18780a1ce1d187eae5bdcdd87eace3f8dd878dd7ac4dd8780a0a84dd87cc4fb994a07eae59409d87eace15c9d878dd78289d8780a07e89d87cc4f8fd0a078d6962bdd8780325ebdd87cbaa4b3ca078d51e47dd87801ae07dd87cb92ccfca078da0ea3ca078069e63ca07eae5bc71cc7eace3e31cc78dd7aaf1cc780a0a6f1cc7cc4fb78a4c7eae592adcc7eace146dcc78dd7812dcc780a07d2dcc7cc4f8dc64c78d696161cc780325d61cc7cbaa49324c78d51e321cc7801adf21cc7cb92caf24c78da0e8324c78069e4324c7eae5bc278c7eace3de78c78dd7aaa78c780a0a6a78c7cc4fb7400c7eae592638c7eace14238c78dd780e38c780a07ce38c7cc4f8d7c0c78d6961178c780325d178c7cbaa48e80c78d51e2d78c7801aded78c7cb92caa80c78da0e7e80c78069e3e80c7cba985214c7cb9206e14c78da024214c7806920214c78d68d5954c78031d1954c7cba95b5d4c78d5157554c7801a53554c7cb91dd1d4c78d9ffa5d4c78068f65d4c7518f8f7f2476bfd9734e476bfc7165a476bfc47a1a47518e3fa1a476b8e27d5a4751201fd5a476b76a995a475108a195a445ee4cc6f1245b970b6e8e809af01aaa8809ae762868463b32cc4617dfbea0bc6045bfdbdb2d57ef11fc7ce4613556c7ce47fa2ca9072479130c93f231fdfb193f23808655507dc7fa2c46505c6bd03e6505c7912fa4e3231fdf9f4e323808652b43dc7fd79dee8ec6c0517ee8ec7fa2c1c8c5c6bd03bc8c5c458dd09bbfb547831beaa854782ba2c6854782906868517e7046f12517cf862f124f8e253ef124ebab4fef127cc514264e84b36c5264e8464223a64e87cc501c4b524b36b2c4b5246421144b527cbe1d2bace4b2fce2bace7cc4457405f4b35f67405f464154f405f7fd86cdb0d96c05e6db0d980a53c606c97fd1cc206c96bff46206c980a892a1f2776bf4fa1f2775186f21f277cc43403b9d4b35e503b9d46414383b9d7fd1c63c3736bff403c37380a886d987b76bf43d987b7518635987b7cbdb53858d4b2f663858d76bbf37c373751512fc3732ed17b23ace4b71c4954607cfa34054604b6be5054605d5462c37247cfff8f42f44b71a9f42f47cfa19642f44b6bca642f45d544e0690380ab10cace15d07706b1f94642239b724460d2f095037c3cc78506040c535850607c07d36b8b44090416b8b47b23f09a2e135c31b9a2e17a96ee60735353619607355da114f6ce145fe125ce0f7b348260b3135d3ad60b317bf8fa9e0744081689e0747a939ddf2bd3532c8df2bd5d9526c419d459444cb00d7afd4890793359c73907937b8f2d487c840179b487c85d2b5311b31458dc5f90cd7b888c881f04010fa881f05d1e336f7615cfaea470b51944523f64d15f6913f64d193cfacb64d15ef39cb64d7bc970956ab4051de956ab3a89ccd56ab76c3462764e751c65a764e80ab114364e76c1ce4364e751aedc364e8098001f9e87ef11f9f9e86135569f9e87ebc438f9e861007a8f9e85db2b98f9e8809aeaaf1d27ef40a2f1d26138412f1d28097fae71d27ef11a671d2613551671d27ebc3e571d2610075571d25db2b4571d280a7c61e3a580614b5e3a57c401a1e3a540c8881e3a580a7bbad38f806140ed38f7c400fad38f40c87dad38f80aaccf45be80878f945be7e0d3ed45be566832d45be808327e85be7e08d7285be5663cb285be7dc25c685be561d50685be51fc1f285be80ac670075980aa8ef6959808751969597e0d00d69595667f4d695980ac25f583474e76fec4e880a97fb3888808661a6f3c7e0c10e6f3c566704e6f3c808603ade347e0bb2ede345666a6ede34808313e58047e08c3258045663b7258047dbf394a804561a2d4a80451f8fc0a80480a97a7b0727e0c0e4ab315667024ab318085f93ce137e0ba87ce1356669c7ce13808309747e37e08b8b47e35663acb47e37dbf2c3d3e3561a203d3e351f8eefd3e380a91c81ee68085e1be9a57e0b90fe9a5566684fe9a58085d9e9d8f7e0b8929d8f56667d29d8f8082ab7b6db7e085abb6db56634ebb6db7dbeaef12db5619a2f12db51f871b12db80817a11d457e072951d4556621d51d458081723d12f7e07217d12f5662157d12f808133970ab7e06e2d70ab5661d6d70ab7dba4744cab56153b44cab51f40a04cab80aab6559a57fd746159a56c04c0159a580a7c68cd457fd4564cd456c01d04cd4576c01d6080475193ce080480aab11d18f7fd740dd18f6c04badd18f80a7c15452f7fd4511452f6c01cb1452f76c0158bbe37519350bbe37fd431c14ab6c01abc14ab76bfd6e5adb7518f665adb808313add047e08c2edd045663b6edd047dc1e298859561cd69885951fba5588597dba6af194556155ef194551f42db19453a3bbc6acab76c30a8d0597fd8dd4d0596c06574d0597fb59fed0596be319ed0596968c92d059809aae6db617ef3cdedb61613804edb6180ac4d1d531809aae6d5317ef3cded531613804ed531809ac8bf8317ef3e83f83161381f3f831809a89aa2317ef3a92a2316137e02a2317fd8b81a2316c06321a2317fb57aba2316be2f4ba2316968a3fa2317fd8dcddb616c0656ddb617fb59f7db616be3197db616968c8bdb617fd8f72fe616c06712fe617fb5b9cfe616be333cfe616968e30fe6176c2e55a861751c04da86174e728ca86180ac6f44334809ad0943347ef3f0143346138271433480ac25bdd34809a870dd347ef3a68dd346137dd8dd3476c2e2be3e8751c023e3e874e7262e3e8808306a09727e08b5e09725663a9e09727dc23b20972561d2f2097251fbfde097280828875be67e0837b5be656632bb5be67dc1bcf5be6561cb0f5be651fb7fb5be6808280a09ab7e082fe09ab566323e09ab7dc1b5209ab561ca9209ab51fb77e09ab809a870cfab7ef3a68cfab6137dd8cfab7fd91bf2b316c0695f2b317fb5de92b316be35892b31696907d2b31809aa697b2f7ef3c617b2f6137fd17b2f80ac4d1d3a57fd8dcdd3a56c0656dd3a57fb59f7d3a56be3197d3a56968c8bd3a57fd8d507b2f6c064f07b2f7fb597a7b2f6be311a7b2f6968c0e7b2f7fd8b57cfab6c062f7cfab7fb5781cfab6be2f21cfab6968a15cfab76c2e2bcfab751c023cfab74e7262cfab7dc0e800331561bdc0033151faaac0331805949967e67c3818567e640c086567e6805dac099ab7c3c7ac99ab40c4e8c99ab7dba7d375be561571375be51f43ff75be808772dec597e0d221ec595668161ec5980879aad3347e0d49ed33456683ded334808199660597e0748a605956623ca6059805e2f3664e7c3cfdf664e40c56bf664e807194519e88070e2298e880719450d888070e228c8851d29d12e617db9beaa44e5614b2aa44e7df5cbe556c5650bfe556c7dc0efd556c561be3d556c51ea8bc8f3c51ea83f433151b9da443db5184fe33dab806db68e9db7c3cc6b5c5940c534b5c597c3cb9a884e40c527a884e51f384068597d1e8046de64b903146de67d1543bc9e84b86f4bc9e87d1543bbd884b86f4bbd887fa2c7ff1617dfbe77f1617f9fd8371617df8f7b71615f34e2671615d8e01e7161547831c2f3c54782f26b317fa2c7feb317dfbe77eb317f9fd836b317df8f7b6b315f34e266b315d8e01e6b3151ea83f49617ee26e531616126a55316180865f0b1617ee26e52b316126a552b315da1187ab3176b1aa831617dba8a45c5956157e45c5951f44d05c59808199661617e06e5749615661d97496180816bef5597e071b2f55956620f2f559808128488597e06d7888595661cb888597dba392255956152d2255951f3fbe255980ac25bd704518a95c4859809aefe6d04809ad093d0469572238f6c68f14a07f6180495f447d2809a870d78880495f43b727da89a7255956038e7255974e745b8ee87ee2081520461263f152047c01b9f2559408a27f25597c013ca65594089aaa6559517f84aa84e7dba6bd13317ce6fb913317fd8b57d7886c062f7d7887fb5781d7886be2f21d7887ee25164a6c61268864a6c7ee251649e8612688649e869574c6c4e87ee25163d8861268863d88809ad0cb8887fb5c1db8886be33bdb88869574c6b888695702ae46c695702ae3e8695702ad78876b1440e46c8071017c96c80710144e6c7fb5e12f4e87fb5e12e88876704b1cee8765eac6cee876c3024828876704b1c288765eac6c28880833338f3c76c34b96d8876885151a6c7687be7c96c76879f2996c68ecae26f6c68db0f76f6c3a65a566f6c307c6266f6c6968c0b146c68ecadef46c68db0f3f46c3a65a52f46c307c622f46c68ec1b1a36c68da7c6a36c3a65125a36c307bcf5a36c68ebfbc736c68da5d1736c3a64f30736c307bb00736c6968a195ee868ecae26ee868db0f76ee83a65a566ee8307c6266ee86968c0b13e868ecadef3e868db0f3f3e83a65a52f3e8307c622f3e868ec1b1a2e868da7c6a2e83a65125a2e8307bcf5a2e868ebfbc72e868da5d172e83a64f3072e8307bb0072e83a3bb6c42e8305273c42e83a2a18142e83040d5142e86968a19528868ecae2628868db0f762883a65a566288307c62662886968c0b078868ecadee78868db0f3e7883a65a52e788307c622e78868ec1b1968868da7c696883a651259688307bcf5968868ebfbc668868da5d166883a64f306688307bb0066883a3bb6c3688305273c36883a2a18136883040d51368830a5747696c3a8e982396c30a5552396c3a3c004a96c3052bd4a96c3a2a619a96c30411e9a96c3a8eb73ee6c30a5743ee6c3a8e97ebe6c30a554ebe6c3a3c0012e6c3052bd12e6c3a2a6162e6c30411e62e6c3a3b977136c3052547136c3a29f8c136c3040b5c136c6064d65e8046064d626d0460648cd820460646d85204743712d883476b14445f6c60646d85f6c6b32dec8f6c7ee22768f6c60646d85ee86b32dec8ee87ee22768ee860646d852886b32dec82887ee2276828860646d4e46c6b32bf75f6c7ee20815f6c743712d8f6c7dc2482ea6c561d3c2ea6c51fc0aeea6c7dc1b521e61561ca921e6151fb77e1e618074a3a44e87d26c3199e84b9874199e88074355abd2807415d00d27d2654d00d24b9805d00d28059250bd4e7c37f3cbd4e40c061cbd4e6968a15e4618074a3a38887d26c318d884b987418d8880743559f72807415cf4727d2654cf4724b9805cf4728059250aabe7c37f3caabe40c061caabe6968a15de317dc2486656c561d3c6656c51ea6c7656c7c2e5673d6140b6c473d617e084f6c9615663436c9617dc1b559961561ca95996151e9d9699617d1524699e84b86d5699e87d14b657bd24b866757bd2807175364e87d152468d884b86d568d887d14b656f724b866756f72807175358887fb5c1dbf3c6be33bdbf3c69574c6bf3c51ea6c3ea6c51e9d931e61695702ae4618047865aabe7fd8d5089316c064f08931695702ade3176b18d94a6c74e76fb4a6c74e7262e46151d1f2502d2517f3b2424e7cfd86d5d044b6f37d5d047cfcafea8e34b6e60ea8e37cad272c7db4b1ed82c7db76704b1ce597670019684e7bce5afee614056c8fee618060dfe904e8060dfe7dbe7dc26780d88561d5b80d883f71ba469613a7d18c69617f7bd130b4e7c2e1030b4e55384cc94e87f7bd12f8be7c2e102f8be55384cc888851ea8bc888855384c919e851ea8b919e855384c90d8851ea8b90d884073c39c1ab4050863c1ab768851519e876993dd98d276879f298d23ff4eb0f04e3ff4ac6904e3ff4eb0ddbe3ff4ac67dbe4ac495c7bd24ac495c6f7260646d4e461743712d8f617dbf589e56c561a4c9e56c7dbf589e4e8561a4c9e4e87e0d4a248887dbf589d888561a4c9d8888072ece2a6c7fafe214a6c6bdd5c14a6c5496c899a6c54504dd9a6c4812e77956c51fc0b2656c4812c82656c51d2af9056c47e96c9056c51c110e056c47d7cde056c561a4c66a6c561a4c669e8561a4c65d887699d0aea6c807174fea6c768831fea6c4ac503d9a6c4ac503d99e84ac503d8d88559046aea6c7ceed7eea6c74375c5f56c6064d65f56c74141eff56c604198ff56c3a2a17dc86c3a2a17dc8613a2a17dc7593a2a17db4c94b22313e26c75177e8296c7ce55b37b6c4b570c37b6c74adc583d6c7cecaad6f6c4b5e5bd6f6c74a6663b16c74a724c956c74a2b01016c749110b906c5da1180bb6c6018766776c5d96e31576c600fb6b8f6c3ed85494f6c3ecccc4636c3a406b0236c3ed85494f613ecccc463613a406b023613ed85494e593ecccc462593a406b022593ed85493bc93ecccc44fc93a406b00fc97df8fa1ba6c74d47873a6c7df5001226c76ac8174e6c71e6dc74e6c74cbfca3a6c71e38c17a6c7ebc412b16c7de8d0eb16c7eb3e74a56c7de0770a56c6007f60b6955cba350b6956002167b6955cb4557b6952e6f054a0c34633f4970604633ec182594633ec06f85463b30a73ef45bfbf9c093458db276cc34606377c81f46067be57d95d546296a617ebabf8c7dc7de74f4c7dc76c33f836245d8e04787245d8dfe4d05c5d8df82c7dc5dabd417e615d53ba83735691e27f87247de8d37c7247ebacbd87247de75b987245da10ec07dc5478256c7dc7de75582cec4633d748c6146331f2e84e4620a0d7fff45bfd9dcb134627bb4ea3745bdc33a82c46195429fb34611fc8b3fb45e9657e58045b28bcd01445ae2407730749d47fd7e660e89e464f57688322b724397722f50fa38d81159a3e4ac50359edf66226f250fa654edf920fa66226e7dfef654edeeafef42f9ea522ec461b2c8db4e809af00fc60461ae842e34461ae82b968461ae82df0c461ae81fdb869000c88e9768ee6dd8e974605ee9cebd46067c016614644e7366f16968fe13d9c45ed85c620e5d7ed77fea55d038095859749a8c67abd5cfc1d957197493261affd7493a6efe91748c40a33d1746903335195dabb228a615d538b86f3574e78c983248097f406b6046334f7161545ed81a410e69649c8861c46194dc893446114b7a9685d47dc7654574b5066c34346145ddbf434627965f3437beab30c34e7cbe20aff4e7beab06ff4e671de7dbf4371edd39f343711a635f34371edce66b43711a5e26b435c4ac7c1cbb5b775781cbb46334cef8616957692316c46334cd52156957691832445eac14d6a04592a008aa05cfadc8464168d4b41ce3f68b1718463f45ecbc2a5aa45b375d21aa45ae05562a3517cdfaa5aa4f8e0c865aa4eba9c465aa4f8729d86a14eb3b9986a14f85b1f46a14eb241b46a131d6a768ae52e88e668ae531d6a753bbd2e88e653bbd31cb60d86a12e7d9fd86a14f85769fa404eb2065fa40313452e0d0e30edd820d0e54ad0177d9c53f3f881865559503b421c559509df8606064d3c316c696907d316c6064d3b832416d932ab5ad1952a41c4b080a91c7e2a87fd5a9a1f2c7fd431bdf2c31505af876131478ba076175176eb25a46b3319579186b2fa0fa1206b2747195206b2fa0dfad46b2746feed46b273e46c946c03263e2a876be619ed6c6bff9b538946bfe236f8946bff98b74946bfe20d34947ebc3b0a8687eb1e6c14687eb06edd4687ad150b146879fde0714687ebc3af021c7eb1e6a6e1c7eb06ec2e1c7ad15096e1c79fde056e1c780d82e709478e0f08ac94780d804ac9478d69c4189478032c0189478d5245d8947801b41d8944633f742ce845eada6f8b44592c0ff72845a27e0b251809aed830e8458dd0a37bb459ac34e0104565e73dd7c54ad079861c54ad04fc21c76b1a6fec6876b1a4628685656d1c47585656cf283585656d1bfd185656cf239184639b4c7be145acbf1bc0d74d4727505c45a26541d4d74d004a87dc4578fd1b05845748e998184562efe338c56687cc6b2c559503ce8ec515469176244eda15471e45656de106a054aff14f5a054afeeb31a06560960a4c471b4286bffb6e665dfedfb5571c658c5c5142ca611984e939a7b634549e528fd9c549e4ff399c71d765d1dd3651a1b348346e432093fb34df502c7e984dc026b277470307f315536fea0460933637331c00b4512f91a18584d0e5a04a984cd97def37456687cc6aa855938bea8682e796187c0d54acfedb99c5da114dc61c30ead051d4d60186d1c3dc687f878762430e19050b70555eb25c598555eafc019844b41650b70447f3a3490c44b40943770447f2d2750c247f77c14f02e10a14b06424275e4b0642e68b0504f0247f6d504f02e1096da064242753da0644633d7e4f244633c2af68345c072450ce45c0685f401809a7d16eb16b2abcf050e3f3849ab9367ea8cf2f72437bb6c32fe6647410d03125fe1b512eb160e89e8372465f654c90f860e889c690365f6462cb573721a2d14e9
def decodeMove (w : ℕ) := (moves12 >>> (44 * (w >>> 10))) % 17592186044416
def gate (L : Deck) (xs : List ℕ) (a : ℕ) : Bool :=
  !(L.width == 7) || (joinMasks (a::xs) % 8192 == 4095)
theorem gate_ok {L : Deck} {xs : List ℕ} {a : ℕ}
    (h : L.width = 7 → (insert (edge a) (fam xs)).biUnion id = I12) :
    gate L xs a = true := by
  by_cases v : L.width = 7
  · have e : (fam (a::xs)).biUnion id = I12 := by simpa [fam] using h v
    have r : joinMasks (a::xs) % 8192 = 4095 :=
      eq_low _ 4095 (((joinMasks_ok _).trans e).trans iCode.symm)
    simp [gate,r]
  · simp [gate,v]
def matchNext (src : List ℕ) (L : Deck) (w : ℕ) : Bool :=
  let i := w % 1024
  let n := decodeMove w
  let a := src.map (applyMask n)
  let b := rows L i
  decide (i < L.count) && validation n && (listed a == listed b)

theorem matchNext_ok (src : List ℕ) (L : Deck) (w : ℕ)
    (h : matchNext src L w = true) : Moves (fam src) L := by
  simp only [matchNext,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨e,he,hI,hO⟩ := permutation _ h.1.2
  refine ⟨e,hI,hO,w%1024,h.1.1,?_⟩
  have eq : relabel e (fam src) = fam (src.map (applyMask (decodeMove w))) := by
    ext a
    simp only [relabel,mem_image,in_fam,List.mem_map]
    have applyEq (x : ℕ) : (edge x).map e.toEmbedding = edge (applyMask (decodeMove w) x) := by
      rw [map_eq_image, applyMask_ok]
      change (edge x).image e.toFun = _
      rw [he]
    constructor
    · rintro ⟨b,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,(applyEq x).symm⟩
    · rintro ⟨c,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,applyEq x⟩
  exact eq.trans (fam_eq_listed h.2)

def replay (xs : List ℕ) (L : Deck) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: tail, w =>
    if compatible xs a && gate L xs a && leastTest xs a then
      matchNext (a::xs) L (w % 8388608) && replay xs L tail (w >>> 23)
    else replay xs L tail w

theorem replay_ok (xs : List ℕ) (L : Deck) (S : List ℕ) (w : ℕ)
    (h : replay xs L S w = true) :
    ∀ a ∈ S, (∀ b ∈ fam xs, (b ∩ edge a).card ≤ 1) →
      Preferred (insert (edge a) (fam xs)) (edge a) →
      (insert (edge a) (fam xs)).card = xs.length + 1 →
      (L.width = 7 → (insert (edge a) (fam xs)).biUnion id = I12) →
      Moves (insert (edge a) (fam xs)) L := by
  induction S generalizing w with
  | nil => simp
  | cons b tail ih =>
    intro a ha ok pref sz full
    rcases List.mem_cons.mp ha with rfl|ht
    · rw [replay, if_pos (show (compatible xs a && gate L xs a && leastTest xs a) = true from (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨compatible_ok _ _ ok,gate_ok full⟩,leastTest_ok _ _ pref sz⟩), Bool.and_eq_true] at h
      simpa only [fam, List.map_cons, List.toFinset_cons] using matchNext_ok _ _ _ h.1
    · by_cases hb : (compatible xs b && gate L xs b && leastTest xs b) = true
      · rw [replay,if_pos hb,Bool.and_eq_true] at h
        exact ih _ h.2 a ht ok pref sz full
      · rw [replay,if_neg hb] at h
        exact ih _ h a ht ok pref sz full

def allMoves (K L : Deck) (S W : List ℕ) : Bool :=
  (List.range K.count).all fun i => replay (rows K i) L S ((W[i]?).getD 0)

theorem allMoves_ok (K L : Deck) (S W : List ℕ)
    (h : allMoves K L S W = true) : Expands K L S := by
  intro i hi
  exact replay_ok _ _ _ _ (List.all_eq_true.mp h i (List.mem_range.mpr hi))

end Twelve20

namespace Twelve20
open Finset

def Cert (m q : ℕ) (K : Deck) : Prop :=
  ∀ F : Family, F.card = m → n4 F = q → Lin F →
    (∀ a ∈ F, a ⊆ I12 ∧ (a.card = 3 ∨ a.card = 4)) → (m = 7 → F.biUnion id = I12) → Moves F K

theorem relay (e f : Fin 13 ≃ Fin 13) (R : Family) :
    relabel (e.trans f) R = relabel f (relabel e R) := by
  unfold relabel
  rw [image_image]
  congr 1
  funext s
  rw [Function.comp_apply, map_map]
  rfl

private theorem takeForAdvance {m q r d : ℕ} {F : Family}
    (num : F.card = m+1) (four : n4 F = r)
    (shape : ∀ a ∈ F, a ⊆ I12 ∧ (a.card = 3 ∨ a.card = 4))
    (rem : (d = 3 ∧ r = q ∧ q ≤ m) ∨ (d = 4 ∧ r = q+1)) :
    ∃ a ∈ F, a.card = d ∧ n4 (F.erase a) = q := by
  unfold n4 at four
  rcases rem with ⟨hd, hr, hq⟩ | ⟨hd, hr⟩
  · -- At most m of the m+1 edges have size four.
    have triple : ∃ a ∈ F, a.card = 3 := by
      by_contra no
      have eq : (F.filter fun b => b.card = 4) = F := by
        ext b
        rw [mem_filter]
        exact ⟨And.left, fun h => ⟨h, (shape b h).2.resolve_left
          (fun e => no ⟨b, h, e⟩)⟩⟩
      rw [eq] at four
      omega
    obtain ⟨a, ha, h3⟩ := triple
    refine ⟨a, ha, h3.trans hd.symm, ?_⟩
    have same : ((F.erase a).filter fun b => b.card = 4) =
        (F.filter fun b => b.card = 4) := by
      ext b
      simp only [mem_filter, mem_erase]
      constructor
      · exact fun h => ⟨h.1.2, h.2⟩
      · rintro ⟨hb, h4⟩
        have ne : b ≠ a := by intro e; subst b; omega
        exact ⟨⟨ne, hb⟩, h4⟩
    rw [n4, same, four, hr]
  · have pos : 0 < (F.filter fun b => b.card = 4).card := by omega
    obtain ⟨a, ha⟩ := card_pos.mp pos
    obtain ⟨ag, h4⟩ := mem_filter.mp ha
    refine ⟨a, ag, h4.trans hd.symm, ?_⟩
    have eq : ((F.erase a).filter fun b => b.card = 4) =
        (F.filter fun b => b.card = 4).erase a := by
      ext b
      simp only [mem_filter, mem_erase, and_assoc]
    have cnt := card_erase_add_one ha
    rw [n4, eq]
    omega

theorem advance {m q r d : ℕ} {K L : Deck} {S : List ℕ}
    (rem : (d = 3 ∧ r = q ∧ q ≤ m) ∨ (d = 4 ∧ r = q+1)) (width : K.width = m) (dst : L.width = m+1) (small : m < 7)
    (prev : Cert m q K) (complete : Complete d S)
    (step : Expands K L S) : Cert (m+1) r L := by
  intro F num four lin shape supp
  obtain ⟨a, ha, size, rest, best⟩ := lowChoice (takeForAdvance num four shape rem)
  have count : (F.erase a).card = m := by
    have h := card_erase_add_one ha
    omega
  obtain ⟨e, hI, hO, i, hi, eq⟩ := prev (F.erase a) count rest
    (fun b hb c hc => lin b (mem_of_mem_erase hb) c (mem_of_mem_erase hc))
    (fun b hb => shape b (mem_of_mem_erase hb)) (by omega)
  have sub : a.map e.toEmbedding ⊆ I12 := by
    have h : a.map e.toEmbedding ⊆ I12.map e.toEmbedding :=
      map_subset_map.mpr (shape a ha).1
    rwa [hI] at h
  obtain ⟨t, ht, et⟩ := complete _ sub ((card_map _).trans size)
  have ok : ∀ b ∈ fam (rows K i), (b ∩ edge t).card ≤ 1 := by
    rw [← eq, et]
    intro b hb
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    rw [← map_inter, card_map]
    obtain ⟨ne, h⟩ := mem_erase.mp hy
    exact lin y h a ha ne
  have ins : insert (edge t) (fam (rows K i)) = relabel e F := by
    rw [et, ← eq]
    unfold relabel
    rw [← image_insert, insert_erase ha]
  have pref : Preferred (insert (edge t) (fam (rows K i))) (edge t) := by
    rw [ins,et]
    exact preferred_map e F a best
  have sz : (insert (edge t) (fam (rows K i))).card = (rows K i).length + 1 := by
    rw [ins,relabel,card_image_of_injective _ (map_injective e.toEmbedding)]
    simp [num,rows,width]
  obtain ⟨f, gI, gO, j, hj, res⟩ := step i hi t ht ok pref sz (by
    intro eq7
    rw [ins,support_map,supp (by omega),hI])
  rw [ins] at res
  refine ⟨e.trans f, ?_, ?_, j, hj, ?_⟩
  · change I12.map (e.toEmbedding.trans f.toEmbedding) = I12
    rw [← map_map, hI, gI]
  · change O0.map (e.toEmbedding.trans f.toEmbedding) = O0
    rw [← map_map, hO, gO]
  · rw [relay]
    exact res

end Twelve20

namespace Twelve20
open Finset

-- Keep each kernel computation local to a short interval of source rows.
def Prefix (K L : Deck) (S : List ℕ) (n : ℕ) : Prop :=
  ∀ i < n, ∀ a ∈ S, (∀ b ∈ fam (rows K i), (b ∩ edge a).card ≤ 1) →
    Preferred (insert (edge a) (fam (rows K i))) (edge a) →
    (insert (edge a) (fam (rows K i))).card = (rows K i).length + 1 →
    (L.width = 7 → (insert (edge a) (fam (rows K i))).biUnion id = I12) →
    Moves (insert (edge a) (fam (rows K i))) L

def batch (K L : Deck) (S : List ℕ) (s n : ℕ) (w : List ℕ) : Bool :=
  (List.range (n - s)).all fun j => replay (rows K (s+j)) L S ((w[j]?).getD 0)

theorem beforeZero (K L : Deck) (S : List ℕ) : Prefix K L S 0 := by
  intro i hi
  omega

theorem pushBatch {K L : Deck} {S : List ℕ} {s n : ℕ} (w : List ℕ)
    (old : Prefix K L S s) (ok : batch K L S s n w = true) : Prefix K L S n := by
  intro i hi
  by_cases small : i < s
  · exact old i small
  · have lt : i - s < n - s := by omega
    have h := List.all_eq_true.mp ok (i-s) (List.mem_range.mpr lt)
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt small)] at h
    exact replay_ok _ _ _ _ h

end Twelve20

namespace Twelve20
open Finset

-- In an inclusion-minimal cover each edge has a private point. After
-- choosing one per edge, the other two points give distinct pairs on
-- the remaining vertices. Eight edges would leave at most four vertices.
theorem sevenBase (F : Family) (many : 7 ≤ F.card) (lin : Lin F)
    (supp : F.biUnion id = I12) (triples : ∀ a ∈ F, a.card = 3) :
    ∃ S ⊆ F, S.card = 7 ∧ S.biUnion id = I12 := by
  classical
  let C := F.powerset.filter fun T => T.biUnion id = I12
  have self : F ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), supp⟩
  obtain ⟨B, hb, least⟩ := exists_min_image C (fun T : Family => T.card) ⟨F, self⟩
  obtain ⟨bp, cover⟩ := mem_filter.mp hb
  have sub : B ⊆ F := mem_powerset.mp bp
  have priv (a : Edge) (ha : a ∈ B) :
      ∃ v ∈ a, ∀ b ∈ B, v ∈ b → b = a := by
    have strict : ((B.erase a).biUnion id).card < (B.biUnion id).card := by
      apply lt_of_not_ge
      intro h
      have eq : (B.erase a).biUnion id = B.biUnion id :=
        eq_of_subset_of_card_le (biUnion_subset_biUnion_of_subset_left id (erase_subset _ _)) h
      have mem : B.erase a ∈ C := mem_filter.mpr
        ⟨mem_powerset.mpr (fun _ ht => sub (mem_of_mem_erase ht)), eq.trans cover⟩
      have le : B.card ≤ (B.erase a).card := least _ mem
      have sz := card_erase_add_one ha
      omega
    obtain ⟨v, hv, absent⟩ := exists_mem_notMem_of_card_lt_card strict
    have only (b : Edge) (h : b ∈ B) (vb : v ∈ b) : b = a := by
      by_contra ne
      exact absent (mem_biUnion.mpr ⟨b, mem_erase.mpr ⟨ne, h⟩, vb⟩)
    obtain ⟨b, h, vb⟩ := mem_biUnion.mp hv
    refine ⟨v, ?_, only⟩
    rw [← only b h vb]
    exact vb
  let p (a : Edge) : Fin 13 := if ha : a ∈ B then Classical.choose (priv a ha) else 0
  have mark (a : Edge) (ha : a ∈ B) :
      p a ∈ a ∧ ∀ b ∈ B, p a ∈ b → b = a := by
    dsimp only [p]
    rw [dif_pos ha]
    exact Classical.choose_spec (priv a ha)
  have marked : (B.image p).card = B.card := by
    apply card_image_iff.mpr
    intro a ha b hb eq
    apply (mark b hb).2 a ha
    rw [← eq]
    exact (mark a ha).1
  have inside : B.image p ⊆ I12 := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
    rw [← cover]
    exact mem_biUnion.mpr ⟨a, ha, (mark a ha).1⟩
  let D := I12 \ B.image p
  let pair (a : Edge) := a.erase (p a)
  have size (a : Edge) (ha : a ∈ B) : (pair a).card = 2 := by
    unfold pair
    rw [card_erase_of_mem (mark a ha).1, triples a (sub ha)]
  have distinct : (B.image pair).card = B.card := by
    apply card_image_iff.mpr
    intro a ha b hb eq
    by_contra ne
    have common : pair a ⊆ a ∩ b := by
      intro v hv
      have vb : v ∈ pair b := by rw [← eq]; exact hv
      exact mem_inter.mpr ⟨mem_of_mem_erase hv, mem_of_mem_erase vb⟩
    have h := (card_le_card common).trans (lin a (sub ha) b (sub hb) ne)
    rw [size a ha] at h
    omega
  have pairs : B.image pair ⊆ D.powersetCard 2 := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    refine mem_powersetCard.mpr ⟨?_, size a ha⟩
    intro v hv
    obtain ⟨ne, va⟩ := mem_erase.mp hv
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [← cover]
      exact mem_biUnion.mpr ⟨a, ha, va⟩
    · intro used
      obtain ⟨b, hb, eq⟩ := mem_image.mp used
      have same := (mark b hb).2 a ha (eq.symm ▸ va)
      exact ne (eq.symm.trans (congrArg p same.symm))
  have small : B.card ≤ 7 := by
    by_contra large
    have few : D.card ≤ 4 := by
      unfold D
      rw [card_sdiff_of_subset inside, marked, show I12.card = 12 by decide]
      omega
    have count := card_le_card pairs
    rw [distinct, card_powersetCard] at count
    have h := count.trans (Nat.choose_le_choose 2 few)
    rw [show Nat.choose 4 2 = 6 by decide] at h
    omega
  obtain ⟨S, bs, sf, sz⟩ := exists_subsuperset_card_eq sub small many
  refine ⟨S, sf, sz, Subset.antisymm ?_ ?_⟩
  · rw [← supp]
    exact biUnion_subset_biUnion_of_subset_left id sf
  · rw [← cover]
    exact biUnion_subset_biUnion_of_subset_left id bs

end Twelve20

namespace Twelve20
open Finset

-- Normalize the twelve colors using the pairs through 12.
def pairCodes : List ℕ := [3,5,9,17,33,65,129,257,513,1025,2049,6,10,18,34,66,130,258,514,1026,2050,12,20,36,68,132,260,516,1028,2052,24,40,72,136,264,520,1032,2056,48,80,144,272,528,1040,2064,96,160,288,544,1056,2080,192,320,576,1088,2112,384,640,1152,2176,768,1280,2304,1536,2560,3072]
def star (i : Fin 12) := 4096 + 2^i.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem pairs_found : ∀ x y : Fin 13, x ≠ y →
    (2^x.val ||| 2^y.val : ℕ) ∈ pairCodes ∨
      ∃ i : Fin 12, (2^x.val ||| 2^y.val : ℕ) = star i := by decide +kernel

def lineCodes (b : List ℕ) :=
  b ++ pairCodes.filter fun a => !(b.any fun t => (a &&& t) == a)

def ink : List ℕ → ℕ → List (ℕ × Fin 12)
  | [], _ => []
  | a::xs, n => (a,⟨n%12,Nat.mod_lt n (by decide)⟩) :: ink xs (n/12)

theorem ink_all (xs : List ℕ) (n a : ℕ) (h : a ∈ xs) :
    ∃ i, (a,i) ∈ ink xs n := by
  induction xs generalizing n with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | mem
    · exact ⟨_,List.mem_cons_self⟩
    · obtain ⟨i,hi⟩ := ih (n/12) mem
      exact ⟨i,List.mem_cons_of_mem _ hi⟩

abbrev Sheet := List (ℕ × Fin 12)
def sheet (b : List ℕ) (n : ℕ) : Sheet := ink (lineCodes b) n
def bag (t : Sheet) (i : Fin 12) :=
  star i :: (t.filter fun a => a.2 == i).map Prod.fst

theorem sheet_all (b : List ℕ) (n a : ℕ) (h : a ∈ lineCodes b) :
    ∃ i, a ∈ bag (sheet b n) i := by
  obtain ⟨i,hi⟩ := ink_all _ n _ h
  exact ⟨i,List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨(a,i),List.mem_filter.mpr ⟨hi,by simp⟩,rfl⟩)⟩

-- An untrusted hint for the first available color. The final selection
-- is verified against the actual occupancy and edge indices.
def dropOne (a : ℕ) := a &&& (a-1)
def atom (a : ℕ) := a ^^^ dropOne a
def offset (a : ℕ) := 12 * (a % 273)
def pointSlot (a : ℕ) : ℕ := if a == 0 then 0 else 1 <<< offset a
def piece (a : ℕ) : ℕ :=
  let b := dropOne a
  let c := dropOne b
  let d := dropOne c
  if a ≥ 4096 then 0 else
  (pointSlot (atom a) ||| pointSlot (atom b) ||| pointSlot (atom c) |||
    pointSlot (atom d) ||| (if c == 0 then pointSlot a else 0))
def indexSheet (s : Sheet) : ℕ :=
  s.foldr (fun item w => (piece item.1 <<< item.2.val) ||| w) 0
def proposed (w t : ℕ) : ℕ :=
  let get := fun a => (w >>> offset a) % 4096
  let free := fun v => 4095 ^^^ (v ||| get v)
  let x := atom t
  let y := atom (dropOne t)
  let z := dropOne (dropOne t)
  let u := free x
  let v := free y
  let r := free z
  (u &&& v &&& r) ||| (u &&& get (y ||| z)) |||
  (v &&& get (x ||| z)) ||| (r &&& get (x ||| y))

-- A packed occupancy mask and reverse index for the twelve packets.
def occupied : Sheet → ℕ
  | [] => 0
  | (a,c)::s => (a <<< (13*c.val)) ||| occupied s
def owner : Sheet → ℕ
  | [] => 0
  | (a,c)::s => (1 <<< (12*a+c.val)) ||| owner s
def occupiedAt (p : ℕ) (i : Fin 12) := star i ||| (p >>> (13*i.val))

theorem occupied_ok {s : Sheet} {v : ℕ} {i : Fin 12} (h : v ∈ bag s i) :
    edge v ⊆ edge (occupiedAt (occupied s) i) := by
  rw [occupiedAt,or_edge]
  rcases List.mem_cons.mp h with rfl|h
  · exact subset_union_left
  obtain ⟨⟨a,c⟩,hm,eq⟩ := List.mem_map.mp h
  obtain ⟨hs,he⟩ := List.mem_filter.mp hm
  change a = v at eq
  have ci : c = i := eq_of_beq he
  subst a
  subst c
  apply Subset.trans _ subset_union_right
  intro j hj
  rw [bit_mem,Nat.testBit_shiftRight]
  suffices ∀ t : Sheet, (v,i) ∈ t → (occupied t).testBit (13*i.val+j.val) = true from this s hs
  intro t ht
  induction t with
  | nil => contradiction
  | cons t s ih =>
    obtain ⟨b,d⟩ := t
    rw [occupied,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp ht with eq|hs
    · have z : v = b ∧ i = d := by simpa using eq
      obtain ⟨rfl,rfl⟩ := z
      left
      simpa [Nat.testBit_shiftLeft] using bit_mem.mp hj
    · exact Or.inr (ih hs)

-- Each packet is checked in one pass. The next edge must miss all the
-- points already in its packet, including the assigned star edge.
def fillPackets : Sheet → Option ℕ
  | [] => some 0
  | (a,c)::s =>
    match fillPackets s with
    | none => none
    | some p =>
      if safe a a && ((a &&& occupiedAt p c) == 0)
      then some ((a <<< (13*c.val)) ||| p)
      else none

def valid (s : Sheet) : Bool := (fillPackets s).isSome

theorem bag_step {x : ℕ} {c : Fin 12} {s : Sheet} {i : Fin 12} {v : ℕ} :
    v ∈ bag ((x,c)::s) i ↔ (v = x ∧ i = c) ∨ v ∈ bag s i := by
  by_cases e : c = i
  · subst c
    simp [bag,or_left_comm]
  · simp [bag,e,Ne.symm e]

theorem stars_ok : ∀ i : Fin 12, safe (star i) (star i) = true := by decide +kernel

theorem fillPackets_ok (s : Sheet) (p : ℕ) (h : fillPackets s = some p) :
    p = occupied s ∧ ∀ (i : Fin 12) (a b : ℕ),
      a ∈ bag s i → b ∈ bag s i → (edge a ∩ edge b).card ≠ 1 := by
  induction s generalizing p with
  | nil =>
    have e : p = 0 := (Option.some.inj h).symm
    refine ⟨e,?_⟩
    intro i a b ha hb
    have ea : a = star i := by simpa [bag] using ha
    have eb : b = star i := by simpa [bag] using hb
    rw [ea,eb]
    exact safe_ok _ _ (stars_ok i)
  | cons t s ih =>
    obtain ⟨x,c⟩ := t
    rw [fillPackets] at h
    cases eq : fillPackets s with
    | none => simp [eq] at h
    | some q =>
      obtain ⟨rfl,old⟩ := ih q eq
      rw [eq] at h
      change (if safe x x && ((x &&& occupiedAt (occupied s) c) == 0)
        then some ((x <<< (13*c.val)) ||| occupied s) else none) = some p at h
      by_cases ok : (safe x x && ((x &&& occupiedAt (occupied s) c) == 0)) = true
      · rw [if_pos ok] at h
        have hp := Option.some.inj h
        refine ⟨hp.symm,?_⟩
        obtain ⟨hx,z⟩ := (Bool.and_eq_true _ _).mp ok
        have clear (v : ℕ) (hv : v ∈ bag s c) : (edge x ∩ edge v).card ≠ 1 := by
          have hz : edge x ∩ edge (occupiedAt (occupied s) c) = ∅ := by
            rw [← and_edge,eq_of_beq z,empty_edge]
          have emp : edge x ∩ edge v = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro j hj
            obtain ⟨hjx,hjv⟩ := mem_inter.mp hj
            have hj' : j ∈ edge x ∩ edge (occupiedAt (occupied s) c) := mem_inter.mpr ⟨hjx,occupied_ok hv hjv⟩
            rw [hz] at hj'
            exact notMem_empty _ hj'
          simp [emp]
        intro i a b ha hb
        rcases bag_step.mp ha with ⟨ea,ei⟩|ha
        · subst a i
          rcases bag_step.mp hb with ⟨eb,_⟩|hb
          · rw [eb]
            exact safe_ok _ _ hx
          · exact clear b hb
        · rcases bag_step.mp hb with ⟨eb,ei⟩|hb
          · subst b i
            rw [inter_comm]
            exact clear a ha
          · exact old i a b ha hb
      · rw [if_neg ok] at h
        contradiction

theorem valid_ok {s : Sheet} (ok : valid s = true) (i : Fin 12) (a b : ℕ)
    (ha : a ∈ bag s i) (hb : b ∈ bag s i) : (edge a ∩ edge b).card ≠ 1 := by
  cases eq : fillPackets s with
  | none => simp [valid,eq] at ok
  | some p => exact (fillPackets_ok s p eq).2 i a b ha hb

theorem owner_ok {s : Sheet} {a : ℕ} {i : Fin 12}
    (h : (owner s).testBit (12*a+i.val) = true) : a ∈ bag s i := by
  suffices (a,i) ∈ s from List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨(a,i),List.mem_filter.mpr ⟨this,by simp⟩,rfl⟩)
  induction s with
  | nil => simp [owner] at h
  | cons t s ih =>
    obtain ⟨b,d⟩ := t
    rw [owner,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at h
      have lo := of_decide_eq_true h.1
      have bit := h.2
      change Nat.testBit (2^0) _ = true at bit
      rw [Nat.testBit_two_pow,decide_eq_true_eq] at bit
      have ab : a = b := by omega
      have eq : i = d := Fin.ext (by omega)
      subst b
      subst d
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

abbrev Index := ℕ × ℕ × ℕ
def lookupSheet (s : Sheet) : Index := (indexSheet s,occupied s,owner s)
def approved (p r a : ℕ) (i : Fin 12) : Bool :=
  let m := a &&& occupiedAt p i
  m == 0 || r.testBit (12*m+i.val)
def selectColor (m p r a : ℕ) (i : Fin 12) : Option (Fin 12) :=
  if m == 0 then none else if approved p r a i then some i else none
theorem selectColor_ok {m p r a : ℕ} {i j : Fin 12} (h : selectColor m p r a j = some i) :
    approved p r a i = true := by
  by_cases empty : (m == 0) = true
  · simp [selectColor,empty] at h
  by_cases ok : approved p r a j = true
  · have eq : j = i := by simpa [selectColor,empty,ok] using h
    exact eq ▸ ok
  · simp [selectColor,empty,ok] at h
def guided (w : Index) (a : ℕ) : Option (Fin 12) :=
  let m := proposed w.1 a
  let i : Fin 12 := ⟨((0x67a83b5924100 : ℕ) >>> (4 * (atom m % 13))) % 16 % 12,
    Nat.mod_lt _ (by decide)⟩
  selectColor m w.2.1 w.2.2 a i
def pick (s : Sheet) (a : ℕ) := guided (lookupSheet s) a

theorem pick_ok {s : Sheet} {a v : ℕ} {i : Fin 12}
    (validH : valid s = true) (ok : pick s a = some i) (hv : v ∈ bag s i) :
    (edge a ∩ edge v).card ≠ 1 := by
  have yes : approved (occupied s) (owner s) a i = true := by
    simp only [pick,guided,lookupSheet] at ok
    exact selectColor_ok ok
  have eq : edge (a &&& occupiedAt (occupied s) i) ∩ edge v = edge a ∩ edge v := by
    rw [and_edge,inter_assoc,inter_eq_right.mpr (occupied_ok hv)]
  rw [← eq]
  simp only [approved,Bool.or_eq_true] at yes
  rcases yes with z|h
  · rw [eq_of_beq z,empty_edge]
    simp
  · exact valid_ok validH i _ v (owner_ok h) hv

def goodPair (a b : ℕ) (i j : Option (Fin 12)) : Bool :=
  match i,j with
  | some c,some d => !(c == d) || safe a b
  | _,_ => false

def fits (s : Sheet) (a b : ℕ) := goodPair a b (pick s a) (pick s b)

theorem fits_left {s : Sheet} {a b : ℕ} (h : fits s a b = true) :
    ∃ i, pick s a = some i := by
  cases e : pick s a with
  | none => simp [fits,e,goodPair] at h
  | some i => exact ⟨i,rfl⟩

theorem fits_flip {s : Sheet} {a b : ℕ} (h : fits s a b = true) :
    fits s b a = true := by
  unfold fits at h ⊢
  cases i : pick s a <;> cases j : pick s b <;>
    simp only [i,j,goodPair,Bool.false_eq_true] at h ⊢
  rename_i c d
  by_cases same : c = d
  · subst d
    unfold safe at h ⊢
    rw [Nat.and_comm b a]
    exact h
  · simp [Ne.symm same]

theorem paintSheet {b xs : List ℕ} {n : ℕ}
    (check : valid (sheet b n) = true)
    (all : ∀ a ∈ xs, ∀ t ∈ xs, fits (sheet b n) a t = true) :
    Paintable (fam (xs ++ b)) := by
  let s := sheet b n
  let extra (i : Fin 12) := xs.filter fun a => pick s a == some i
  have cross (i : Fin 12) (a : Edge) (ha : a ∈ fam (extra i)) (t : Edge)
      (ht : t ∈ fam (bag s i)) : (a ∩ t).card ≠ 1 := by
    obtain ⟨u,hu,rfl⟩ := in_fam.mp ha
    obtain ⟨v,hv,rfl⟩ := in_fam.mp ht
    have sel : pick s u = some i := eq_of_beq (List.mem_filter.mp hu).2
    exact pick_ok check sel hv
  refine ⟨fun i => fam (bag s i) ∪ fam (extra i),?_,?_,?_⟩
  · intro i a ha t ht
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp ht with ht|ht
    · obtain ⟨u,hu,rfl⟩ := in_fam.mp ha
      obtain ⟨v,hv,rfl⟩ := in_fam.mp ht
      exact valid_ok check i u v hu hv
    · rw [inter_comm]
      exact cross i t ht a ha
    · exact cross i a ha t ht
    · obtain ⟨u,hu,rfl⟩ := in_fam.mp ha
      obtain ⟨v,hv,rfl⟩ := in_fam.mp ht
      obtain ⟨h1,h2⟩ := List.mem_filter.mp hu
      obtain ⟨h3,h4⟩ := List.mem_filter.mp hv
      have ok : fits s u v = true := all u h1 v h3
      apply safe_ok
      simpa only [fits,eq_of_beq h2,eq_of_beq h4,goodPair,beq_self_eq_true,
        Bool.not_true,Bool.false_or] using ok
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := in_fam.mp ha
    rcases List.mem_append.mp hu with hu|hu
    · obtain ⟨i,hi⟩ := fits_left (all _ hu _ hu)
      exact ⟨i,mem_union_right _ (in_fam.mpr
        ⟨u,List.mem_filter.mpr ⟨hu,beq_iff_eq.mpr hi⟩,rfl⟩)⟩
    · obtain ⟨i,hi⟩ := sheet_all b n u (List.mem_append.mpr (Or.inl hu))
      exact ⟨i,mem_union_left _ (in_fam.mpr ⟨u,hi,rfl⟩)⟩
  · intro t size _ free
    obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp size
    let a := (2^x.val ||| 2^y.val : ℕ)
    have eq : edge a = {x,y} := by
      unfold a
      rw [or_edge,single_edge,single_edge,singleton_union]
    have found : ∃ i, a ∈ bag s i := by
      rcases pairs_found _ _ xy with hp|⟨i,hi⟩
      · apply sheet_all
        refine List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hp,?_⟩))
        change (!(b.any fun u => (a &&& u) == a)) = true
        cases miss : b.any (fun u => (a &&& u) == a) with
        | false => rfl
        | true =>
          exfalso
          obtain ⟨u,hu,sub⟩ := List.any_eq_true.mp miss
          apply free (edge u) (in_fam.mpr ⟨u,List.mem_append.mpr (Or.inr hu),rfl⟩)
          rw [←eq]
          have q := congrArg edge (eq_of_beq sub)
          rw [and_edge] at q
          exact inter_eq_left.mp q
      · refine ⟨i,?_⟩
        change a = star i at hi
        rw [hi]
        exact List.mem_cons_self
    obtain ⟨i,h⟩ := found
    exact ⟨i,mem_union_left _ (in_fam.mpr ⟨a,h,eq⟩)⟩

end Twelve20

namespace Twelve20
open Finset

-- These priorities only choose a minimum among seven-edge subfamilies.
-- Two unrelated families may have the same value.
def weight (F : Family) (b : Edge) := 2 + ∑ a ∈ F, rank F (a ∩ b)
def mix (r u z : ℕ) : ℕ :=
  let v := r + 8*u + 4096*z + 558
  v^3 + 3037*v^2
def look (k s : ℕ) := (k >>> (9*(s % 4093))) % 512
def value (k : ℕ) (F : Family) :=
  look k (∑ b ∈ F, mix (rank F b) (bonus F b) (weight F b))

theorem weight_map (e : Fin 13 ≃ Fin 13) (F : Family) (b : Edge) :
    weight (relabel e F) (b.map e.toEmbedding) = weight F b := by
  unfold weight
  congr 1
  rw [show relabel e F = F.image (Finset.map e.toEmbedding) from rfl,
    sum_image (map_injective e.toEmbedding).injOn]
  apply sum_congr rfl
  intro a _
  rw [←map_inter]
  exact rank_map e F _

theorem value_map (k : ℕ) (e : Fin 13 ≃ Fin 13) (F : Family) :
    value k (relabel e F) = value k F := by
  unfold value
  apply congrArg (look k)
  rw [show relabel e F = F.image (Finset.map e.toEmbedding) from rfl,
    sum_image (map_injective e.toEmbedding).injOn]
  apply sum_congr rfl
  intro a _
  change mix (rank (relabel e F) _) (bonus (relabel e F) _) (weight (relabel e F) _) = _
  rw [rank_map,bonus_map,weight_map]

def rawWeight (xs : List ℕ) (b : ℕ) := 2 + sumCodes (fun a => tally xs (a &&& b)) xs
def rawValue (k : ℕ) (xs : List ℕ) :=
  look k (sumCodes (fun a => mix (tally xs a) (rawBonus xs a) (rawWeight xs a)) xs)

theorem rawWeight_ok {xs : List ℕ} (nd : (xs.map edge).Nodup) (b : ℕ) :
    rawWeight xs b = weight (fam xs) (edge b) := by
  rw [rawWeight,sumCodes_eq]
  unfold weight
  congr 1
  apply raw_sum nd
  intro a
  simp only [tally_ok nd,and_edge]

theorem rawValue_ok {xs : List ℕ} (nd : (xs.map edge).Nodup) (k : ℕ) :
    rawValue k xs = value k (fam xs) := by
  rw [rawValue,sumCodes_eq]
  unfold value
  apply congrArg (look k)
  apply raw_sum nd
  intro a
  simp only [tally_ok nd,rawBonus_ok nd,rawWeight_ok nd]

def distinct (xs : List ℕ) : Bool := distinctCodes (xs.map fun a => a % 8192)

theorem distinct_ok {xs : List ℕ} (h : distinct xs = true) : (xs.map edge).Nodup := by
  have nd : (xs.map (fun a => a % 8192)).Nodup := (distinctCodes_ok _).mp h
  clear h
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.nodup_cons] at nd ⊢
    refine ⟨?_,ih nd.2⟩
    intro he
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp he
    exact nd.1 (List.mem_map.mpr ⟨b,hb,eq_low b a eq⟩)

def improves (k curr : ℕ) (xs : List ℕ) : Bool :=
  xs.length == 7 && distinct xs && joinMasks xs == 4095 && decide (rawValue k xs < curr)

theorem improves_ok (k curr : ℕ) (xs : List ℕ) (ok : improves k curr xs = true) :
    (fam xs).card = 7 ∧ (fam xs).biUnion id = I12 ∧ value k (fam xs) < curr := by
  simp only [improves,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  have nd := distinct_ok ok.1.1.2
  refine ⟨?_,?_,?_⟩
  · rw [fam,List.toFinset_card_of_nodup nd,List.length_map,ok.1.1.1]
  · rw [←joinMasks_ok,ok.1.2,iCode]
  · rw [←rawValue_ok nd]
    exact ok.2

end Twelve20

namespace Twelve20
open Finset

-- A zero digit admits a triple. Each other digit gives a row which can
-- be exchanged for it to obtain a full-support subfamily of smaller value.
def keep : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a::tail, w => if w % 8 == 0 then a :: keep tail (w >>> 3)
      else keep tail (w >>> 3)

-- Read the certificate digit once before constructing the shortened row.
-- Swaps choosing the same position then reuse the same six-edge tail.
def trySwap (k r : ℕ) (xs : List ℕ) (a : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => improves k r (a :: xs.eraseIdx j)

theorem trySwap_eq (k r : ℕ) (xs : List ℕ) (a j : ℕ) :
    trySwap k r xs a j =
      (j == 0 || improves k r (a :: xs.eraseIdx (j-1))) := by
  cases j <;> simp [trySwap]

def scan (k r : ℕ) (xs : List ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a::tail, w =>
    trySwap k r xs a (w % 8) &&
      scan k r xs tail (w >>> 3)

def Minimal (k : ℕ) (B F : Family) : Prop :=
  ∀ T ⊆ F, T.card = 7 → T.biUnion id = I12 → value k B ≤ value k T

private theorem stays (xs : List ℕ) (j : ℕ) : ∀ x ∈ xs.eraseIdx j, x ∈ xs := by
  induction xs generalizing j with
  | nil => simp
  | cons a xs ih =>
    intro x hx
    cases j with
    | zero => exact List.mem_cons_of_mem _ hx
    | succ j =>
      rcases List.mem_cons.mp hx with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ ht)

theorem scan_ok {k : ℕ} {F : Family} {xs : List ℕ}
    (sub : fam xs ⊆ F) (best : Minimal k (fam xs) F)
    (ts : List ℕ) (w : ℕ) (check : scan k (value k (fam xs)) xs ts w = true) :
    ∀ x ∈ ts, edge x ∈ F → x ∈ keep ts w := by
  induction ts generalizing w with
  | nil => simp
  | cons a ts ih =>
    intro x hx mem
    rw [scan,Bool.and_eq_true,trySwap_eq,Bool.or_eq_true] at check
    rw [keep]
    rcases List.mem_cons.mp hx with rfl | ht
    · rcases check.1 with ok | better
      · rw [if_pos ok]
        exact List.mem_cons_self
      · obtain ⟨sz,full,lt⟩ := improves_ok _ _ _ better
        apply False.elim
        apply not_le_of_gt lt
        refine best _ ?_ sz full
        intro y hy
        obtain ⟨v,hv,rfl⟩ := in_fam.mp hy
        rcases List.mem_cons.mp hv with rfl|old
        · exact mem
        · exact sub (in_fam.mpr ⟨v,stays _ _ _ old,rfl⟩)
    · have mem' := ih _ check.2 x ht mem
      split
      · exact List.mem_cons_of_mem _ mem'
      · exact mem'

def highPool (b ts : List ℕ) (w : ℕ) := keep (ts.filter (compatible b)) w
def accepted (k : ℕ) (b ts : List ℕ) (w : ℕ) : Bool :=
  distinct b && scan k (rawValue k b) b (ts.filter (compatible b)) w

theorem accepted_ok {k w : ℕ} {b ts : List ℕ} {F : Family}
    (lin : Lin F) (sub : fam b ⊆ F) (best : Minimal k (fam b) F)
    (check : accepted k b ts w = true) :
    ∀ a ∈ ts, edge a ∈ F \ fam b → a ∈ highPool b ts w := by
  intro a ha fresh
  obtain ⟨mem,outside⟩ := mem_sdiff.mp fresh
  unfold accepted at check
  obtain ⟨nd,scanH⟩ := (Bool.and_eq_true _ _).mp check
  rw [rawValue_ok (distinct_ok nd)] at scanH
  refine scan_ok sub best _ _ scanH a (List.mem_filter.mpr ⟨ha,compatible_ok _ _ ?_⟩) mem
  intro y hy
  exact lin y (sub hy) _ mem (fun eq => outside (eq ▸ hy))

end Twelve20

namespace Twelve20
open Finset

def Finished (m q : ℕ) : Prop :=
  ∀ R : Family, R.card = m → n4 R = q → Lin R → R.biUnion id = I12 →
    (∀ a ∈ R, a.card = 3 ∨ a.card = 4) → ∀ z : Edge, O0 ⊆ z →
    Lin (insert z R) → Good (insert z R)

theorem transport (e : Fin 13 ≃ Fin 13) (F : Family) (z : Edge)
    (lin : Lin (insert z F)) (h : Paintable (relabel e F)) : Good (insert z F) := by
  apply recover e
  have l := lin_map e _ lin
  have eq : relabel e (insert z F) = insert (z.map e.toEmbedding) (relabel e F) := by
    rw [relabel,relabel,image_insert]
  rw [eq] at l ⊢
  exact paint _ _ (empty_subset _) l h

theorem no_more (b : List ℕ) (n : ℕ) (h : valid (sheet b n) = true) :
    Paintable (fam b) :=
  paintSheet (xs := []) h (by simp)

theorem one_more (b : List ℕ) (n a : ℕ) (h : valid (sheet b n) = true)
    (ok : fits (sheet b n) a a = true) : Paintable (fam (a::b)) :=
  paintSheet (xs := [a]) h (by simpa using ok)

def whole (b : List ℕ) := joinMasks b % 8192 == 4095
theorem whole_ok {b : List ℕ} (h : (fam b).biUnion id = I12) : whole b = true :=
  beq_iff_eq.mpr (eq_low _ 4095 (((joinMasks_ok _).trans h).trans iCode.symm))

def shortPool (b ts : List ℕ) :=
  ts.filter fun a => whole (a::b) && compatible b a && leastTest b a

def shortCheck (b ts codes : List ℕ) : Bool :=
  let as := shortPool b ts
  if !whole b && as.length == 1 then
    codes.any fun n => valid (sheet (as ++ b) n)
  else
    (!whole b || !codes.isEmpty) &&
    (codes.all fun n => valid (sheet b n)) &&
    (as.all fun a => codes.any fun n => fits (sheet b n) a a)

def Short (b ts : List ℕ) : Prop :=
  ((fam b).biUnion id = I12 → Paintable (fam b)) ∧
  ∀ a ∈ shortPool b ts, Paintable (fam (a::b))

theorem shortCheck_ok (b ts codes : List ℕ) (h : shortCheck b ts codes = true) :
    Short b ts := by
  unfold shortCheck at h
  dsimp only at h
  split at h
  · rename_i gate
    obtain ⟨absent,sz⟩ := (Bool.and_eq_true _ _).mp gate
    obtain ⟨n,_,validH⟩ := List.any_eq_true.mp h
    constructor
    · intro full
      rw [whole_ok full] at absent
      contradiction
    · intro a ha
      have eq : shortPool b ts = [a] := by
        have len : (shortPool b ts).length = 1 := eq_of_beq sz
        obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp len
        rw [hx] at ha ⊢
        rw [List.mem_singleton.mp ha]
      rw [eq] at validH
      exact no_more _ _ validH
  · simp only [Bool.and_eq_true,Bool.or_eq_true] at h
    constructor
    · intro full
      have someCode := h.1.1
      rw [whole_ok full] at someCode
      cases codes with
      | nil => simp at someCode
      | cons n ns =>
        exact no_more _ _ (List.all_eq_true.mp h.1.2 _ List.mem_cons_self)
    · intro a ha
      obtain ⟨n,mem,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2 a ha)
      exact one_more _ _ _ (List.all_eq_true.mp h.1.2 n mem) hit

def ShortThrough (K : Deck) (ts : List ℕ) (n : ℕ) : Prop :=
  ∀ i < n, Short (rows K i) ts

def shortBatch (K : Deck) (ts : List ℕ) (s n : ℕ) (codes : List (List ℕ)) : Bool :=
  (List.range (n-s)).all fun j => shortCheck (rows K (s+j)) ts ((codes[j]?).getD [])

theorem noShort (K : Deck) (ts : List ℕ) : ShortThrough K ts 0 := by intro i h; omega

theorem pushShort {K : Deck} {ts : List ℕ} {s n : ℕ} (codes : List (List ℕ))
    (old : ShortThrough K ts s) (h : shortBatch K ts s n codes = true) :
    ShortThrough K ts n := by
  intro i hi
  by_cases small : i < s
  · exact old i small
  · have lt : i-s < n-s := by omega
    have ok := List.all_eq_true.mp h (i-s) (List.mem_range.mpr lt)
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt small)] at ok
    exact shortCheck_ok _ _ _ ok

theorem finishShort {K : Deck} {ts : List ℕ} {m q : ℕ}
    (cert : Cert m q K) (check : ShortThrough K ts K.count) : Finished m q := by
  intro R num four line supp shape z _ lin
  have sub (a : Edge) (ha : a ∈ R) : a ⊆ I12 := by
    intro v hv
    rw [←supp]
    exact mem_biUnion.mpr ⟨a,ha,hv⟩
  obtain ⟨e,hI,_,i,hi,eq⟩ := cert R num four line
    (fun a ha => ⟨sub a ha, shape a ha⟩) (fun _ => supp)
  apply transport e _ _ lin
  rw [eq]
  apply (check i hi).1
  rw [←eq,support_map,supp,hI]

end Twelve20

namespace Twelve20
open Finset
theorem finishLast {K : Deck} {ts : List ℕ} {m q : ℕ}
    (prev : Cert m q K) (check : ShortThrough K ts K.count)
    (complete : Complete 3 ts) (width : K.width = m) (bound : m < 7 ∧ q ≤ m) :
    Finished (m+1) q := by
  intro F num four lin supp shape0 z _ lines
  have shape (a : Edge) (ha : a ∈ F) : a ⊆ I12 ∧ (a.card = 3 ∨ a.card = 4) := by
    refine ⟨?_,shape0 a ha⟩
    intro v hv
    rw [←supp]
    exact mem_biUnion.mpr ⟨a,ha,hv⟩
  obtain ⟨a,ha,size,rest,best⟩ := lowChoice (takeForAdvance (d:=3) (q:=q)
    num four shape (Or.inl ⟨rfl,rfl,bound.2⟩))
  have count : (F.erase a).card = m := by
    have h := card_erase_add_one ha
    omega
  obtain ⟨e, hI, _, i, hi, eq⟩ := prev (F.erase a) count rest
    (fun b hb c hc => lin b (mem_of_mem_erase hb) c (mem_of_mem_erase hc))
    (fun b hb => shape b (mem_of_mem_erase hb)) (by omega)
  have sub : a.map e.toEmbedding ⊆ I12 := by
    have h : a.map e.toEmbedding ⊆ I12.map e.toEmbedding :=
      map_subset_map.mpr (shape a ha).1
    rwa [hI] at h
  obtain ⟨t, ht, et⟩ := complete _ sub ((card_map _).trans size)
  have ok : ∀ b ∈ fam (rows K i), (b ∩ edge t).card ≤ 1 := by
    rw [← eq, et]
    intro b hb
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    rw [← map_inter, card_map]
    obtain ⟨ne, h⟩ := mem_erase.mp hy
    exact lin y h a ha ne
  have ins : insert (edge t) (fam (rows K i)) = relabel e F := by
    rw [et, ← eq]
    unfold relabel
    rw [← image_insert, insert_erase ha]
  have pref : Preferred (insert (edge t) (fam (rows K i))) (edge t) := by
    rw [ins,et]
    exact preferred_map e F a best
  have sz : (insert (edge t) (fam (rows K i))).card = (rows K i).length + 1 := by
    rw [ins,relabel,card_image_of_injective _ (map_injective e.toEmbedding)]
    simp [num,rows,width]
  have wholeEq : fam (t::rows K i) = relabel e F := by simpa [fam] using ins
  apply transport e _ _ lines
  rw [←wholeEq]
  apply (check i hi).2
  refine List.mem_filter.mpr ⟨ht,?_⟩
  rw [Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨whole_ok ?_,compatible_ok _ _ ok⟩,leastTest_ok _ _ pref sz⟩
  rw [wholeEq,support_map,supp,hI]
end Twelve20

namespace Twelve20
open Finset
def digit (s : Sheet) (x : ℕ) : ℕ :=
  match pick s x with
  | none => 0
  | some i => 16 + i.val

def tagged (b : List ℕ) (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | n::ns => digit (sheet b n) x ||| (tagged b x ns <<< 5)
def markers : List ℕ → ℕ
  | [] => 0
  | _::ns => 1 ||| (markers ns <<< 5)

theorem digit_low (s : Sheet) (x i : ℕ) (hi : 5 ≤ i) :
    (digit s x).testBit i = false := by
  have small : digit s x < 2^5 := by
    unfold digit
    split
    · decide
    · omega
  have eq := congrArg (fun n : ℕ => n.testBit i) (Nat.mod_eq_of_lt small)
  have no : ¬ i < 5 := by omega
  change (digit s x % (2^5)).testBit i = _ at eq
  rw [Nat.testBit_mod_two_pow] at eq
  simpa [no] using eq.symm

theorem marker_ok {ns : List ℕ} {i : ℕ} (h : (markers ns).testBit i = true) :
    ∃ n ∈ ns, ∀ b x j, j < 5 →
      (tagged b x ns).testBit (i+j) = (digit (sheet b n) x).testBit j := by
  induction ns generalizing i with
  | nil => simp [markers] at h
  | cons n ns ih =>
    have one : Nat.testBit 1 i = decide (0=i) := by
      change Nat.testBit (2^0) i = _
      rw [Nat.testBit_two_pow]
    rw [markers,Nat.testBit_or,one,Nat.testBit_shiftLeft] at h
    by_cases hi : i < 5
    · have zero : 0 = i := by simpa [show ¬5 ≤ i by omega] using h
      subst i
      refine ⟨n,List.mem_cons_self,?_⟩
      intro b x j hj
      simp [tagged,Nat.testBit_shiftLeft,show ¬5 ≤ j by omega]
    · have hi' : 5 ≤ i := by omega
      have prev : (markers ns).testBit (i-5) = true := by
        simpa [hi',show 0 ≠ i by omega] using h
      obtain ⟨v,hv,ok⟩ := ih prev
      refine ⟨v,List.mem_cons_of_mem _ hv,?_⟩
      intro b x j hj
      have hj' : 5 ≤ i+j := by omega
      rw [tagged,Nat.testBit_or,digit_low _ _ _ hj',Bool.false_or,
        Nat.testBit_shiftLeft]
      simpa [hj',show i+j-5=i-5+j by omega] using ok b x j hj

def channel (x y a d : ℕ) : ℕ :=
  let common := (a >>> 4) &&& (d >>> 4)
  let diff := a ^^^ d
  if safe x y then common
  else common &&& (diff ||| (diff >>> 1) ||| (diff >>> 2) ||| (diff >>> 3))

def bothBits (b codes : List ℕ) (x y : ℕ) :=
  channel x y (tagged b x codes) (tagged b y codes)

theorem channel_ok {b codes : List ℕ} {x y i n : ℕ}
    (v : ∀ b' x' j, j < 5 →
      (tagged b' x' codes).testBit (i+j) = (digit (sheet b' n) x').testBit j)
    (h : (bothBits b codes x y).testBit i = true) :
    fits (sheet b n) x y = true := by
  have mask : (digit (sheet b n) x).testBit 4 = true ∧
      (digit (sheet b n) y).testBit 4 = true := by
    have both : (((tagged b x codes) >>> 4) &&& ((tagged b y codes) >>> 4)).testBit i = true := by
      unfold bothBits channel at h
      split at h
      · exact h
      · rw [Nat.testBit_and,Bool.and_eq_true] at h
        exact h.1
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.add_comm 4 i,
      v b x 4 (by decide),v b y 4 (by decide)] at both
    exact both
  have bad (j : ℕ) (hj : j < 4)
      (eq : pick (sheet b n) x = pick (sheet b n) y) :
      (tagged b x codes ^^^ tagged b y codes).testBit (j+i) = false := by
    rw [Nat.add_comm j i,Nat.testBit_xor,v b x j (by omega),v b y j (by omega)]
    simp [digit,eq]
  unfold fits
  cases cx : pick (sheet b n) x with
  | none => simp [digit,cx] at mask
  | some u =>
    cases cy : pick (sheet b n) y with
    | none => simp [digit,cy] at mask
    | some t =>
      by_cases same : u = t
      · subst t
        by_cases s : safe x y = true
        · simp [goodPair,s]
        · have eq := cx.trans cy.symm
          have zero := bad 0 (by decide) eq
          simp only [Nat.zero_add] at zero
          simp only [bothBits,channel,s,Bool.false_eq_true,if_false,Nat.testBit_and,
            Nat.testBit_or,Nat.testBit_shiftRight,zero,bad 1 (by decide) eq,
            bad 2 (by decide) eq,bad 3 (by decide) eq,Bool.or_self,Bool.and_false] at h
      · simp [goodPair,same]


def commonBits (marker a b c : ℕ) : Bool := !((marker &&& a &&& b &&& c) == 0)
theorem together {b codes : List ℕ} {x y z : ℕ}
    (ok : commonBits (markers codes) (bothBits b codes x y) (bothBits b codes y z)
      (bothBits b codes x z) = true) :
    ∃ n ∈ codes, fits (sheet b n) x y = true ∧ fits (sheet b n) y z = true ∧
      fits (sheet b n) x z = true := by
  let a := markers codes &&& bothBits b codes x y &&& bothBits b codes y z &&& bothBits b codes x z
  have bit : ∃ i, a.testBit i = true := by
    by_contra bad
    have zero : a = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.zero_testBit]
      cases e : a.testBit i with
      | false => rfl
      | true => exact (bad ⟨i,e⟩).elim
    change (!(a == 0)) = true at ok
    simp [zero] at ok
  obtain ⟨i,yes⟩ := bit
  simp only [a,Nat.testBit_and,Bool.and_eq_true] at yes
  obtain ⟨n,hn,v⟩ := marker_ok yes.1.1.1
  exact ⟨n,hn,channel_ok v yes.1.1.2,channel_ok v yes.1.2,channel_ok v yes.2⟩

def triangle (b codes : List ℕ) (x y z : ℕ) :=
  commonBits (markers codes) (bothBits b codes x y) (bothBits b codes y z) (bothBits b codes x z)

def ready (b codes : List ℕ) (x y z : ℕ) : Prop :=
  ∃ n ∈ codes, fits (sheet b n) x y = true ∧ fits (sheet b n) y z = true ∧
    fits (sheet b n) x z = true

theorem ready.flip {b codes : List ℕ} {x y z : ℕ} (h : ready b codes x z y) :
    ready b codes x y z := by
  obtain ⟨n,hn,p,q,r⟩ := h
  exact ⟨n,hn,r,fits_flip q,p⟩

theorem ready.rotate {b codes : List ℕ} {x y z : ℕ} (h : ready b codes y z x) :
    ready b codes x y z := by
  obtain ⟨n,hn,p,q,r⟩ := h
  exact ⟨n,hn,fits_flip r,p,fits_flip q⟩

def plane (b codes : List ℕ) (x : ℕ) : List ℕ → Bool
  | [] => true
  | y :: rest => (y::rest).all (triangle b codes x y) && plane b codes x rest

def triplesOK (b codes : List ℕ) : List ℕ → Bool
  | [] => true
  | x::tail => plane b codes x (x::tail) && triplesOK b codes tail

theorem plane_ok {b codes : List ℕ} {x : ℕ} {ys : List ℕ}
    (h : plane b codes x ys = true) :
    ∀ y ∈ ys, ∀ z ∈ ys, ready b codes x y z := by
  induction ys with
  | nil => simp
  | cons v ys ih =>
    rw [plane,Bool.and_eq_true] at h
    have row (z : ℕ) (hz : z ∈ v::ys) : ready b codes x v z :=
      together (List.all_eq_true.mp h.1 z hz)
    intro y hy z hz
    rcases List.mem_cons.mp hy with rfl|hy
    · exact row z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact (row y hy).flip
    exact ih h.2 y hy z hz

theorem triplesOK_sound {b codes xs : List ℕ} (h : triplesOK b codes xs = true) :
    ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ xs, ready b codes x y z := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    rw [triplesOK,Bool.and_eq_true] at h
    intro x hx y hy z hz
    rcases List.mem_cons.mp hx with rfl|hx
    · exact plane_ok h.1 y hy z hz
    rcases List.mem_cons.mp hy with rfl|hy
    · exact (plane_ok h.1 z hz x hx).rotate
    rcases List.mem_cons.mp hz with rfl|hz
    · exact (plane_ok h.1 x hx y hy).rotate.rotate
    exact ih h.2 x hx y hy z hz

end Twelve20

namespace Twelve20
def literal {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | i+1 => f (i+1)

theorem literal_eq {α : Type} (n : ℕ) (f : ℕ → α) :
    literal n f = f n := by cases n <;> rfl

def indices (b : List ℕ) (n : ℕ) := lookupSheet (sheet b n)
def indexed (b : List ℕ) : List ℕ → (List Index → Bool) → Bool
  | [], k => k []
  | n::ns, k =>
    literal (indexSheet (sheet b n)) fun w =>
    literal (occupied (sheet b n)) fun p =>
    literal (owner (sheet b n)) fun r =>
      indexed b ns fun tail => k ((w,p,r)::tail)

theorem indexed_eq (b ns : List ℕ) (k : List Index → Bool) :
    indexed b ns k = k (ns.map (indices b)) := by
  induction ns generalizing k with
  | nil => rfl
  | cons n ns ih =>
    rw [indexed,literal_eq,literal_eq,literal_eq,ih]
    rfl

def picks (x : ℕ) : List Index → ℕ
  | [] => 0
  | w::ns =>
    (match guided w x with
      | none => 0
      | some i => 16 + i.val) ||| (picks x ns <<< 5)

theorem picks_eq (b : List ℕ) (x : ℕ) (ns : List ℕ) :
    picks x (ns.map (indices b)) = tagged b x ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [List.map_cons,indices,picks,ih,tagged]
    rfl

def matrix (ns : List Index) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x::xs => literal (picks x ns) fun v => (x,v)::matrix ns xs

def rowTag (b cs : List ℕ) (x : ℕ) := (x,tagged b x cs)
theorem matrix_eq (b cs xs : List ℕ) :
    matrix (cs.map (indices b)) xs = xs.map (rowTag b cs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [matrix,literal_eq,picks_eq,ih,List.map_cons]
    rfl

def paired (x y : ℕ × ℕ) := channel x.1 y.1 x.2 y.2
def across (m : ℕ) (x y z : ℕ × ℕ) :=
  commonBits m (paired x y) (paired y z) (paired x z)
def along (m : ℕ) (r : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | y::ys => (y::ys).all (across m r y) && along m r ys
def chart (m : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | r::rs => along m r (r::rs) && chart m rs

theorem along_eq (b cs : List ℕ) (x : ℕ) (ys : List ℕ) :
    along (markers cs) (rowTag b cs x) (ys.map (rowTag b cs)) = plane b cs x ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,along,plane,ih,←List.map_cons,List.all_map]
    rfl


/- Each row records the pair masks against its entire suffix.
When the first vertex changes, the later rows stay unchanged. -/
abbrev Label := ℕ × ℕ
def stripe (x : Label) : List Label → List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun y _ t =>
    literal (paired x y) fun k => k::t)

def triangleRows : List Label → List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ)) [] (fun y ys t => stripe y (y::ys)::t)

def meetAll (a : ℕ) : List ℕ → List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun _ => true)
    (fun b _ next v =>
      match v with
      | [] => false
      | c::cs => Bool.rec (motive := fun _ => Bool) (next cs) false
          (Nat.beq (Nat.land (Nat.land a c) b) 0))

def sweep (m : ℕ) : List ℕ → List (List ℕ) → Bool :=
  List.rec (motive := fun _ => List (List ℕ) → Bool) (fun _ => true)
    (fun a as next rows => match rows with
      | [] => false
      | v::vs => meetAll (Nat.land m a) (a::as) v && next vs)

def compareRows (m : ℕ) : List (List ℕ) → Bool :=
  List.rec (motive := fun _ => Bool) true (fun u us next => sweep m u (u::us) && next)

theorem stripe_cons (x y : Label) (ys : List Label) :
    stripe x (y::ys) = paired x y :: stripe x ys := by
  change literal (paired x y) (fun k => k::stripe x ys) = _
  rw [literal_eq]

theorem rows_cons (y : Label) (ys : List Label) :
    triangleRows (y::ys) = stripe y (y::ys) :: triangleRows ys := rfl

theorem meet_eq (m : ℕ) (x y : Label) (ys : List Label) :
    meetAll (m &&& paired x y) (stripe x ys) (stripe y ys) =
    ys.all (across m x y) := by
  induction ys with
  | nil => rfl
  | cons z zs ih =>
    rw [stripe_cons, stripe_cons, List.all_cons, ← ih]
    have aux (p : ℕ) (b : Bool) :
        Bool.rec (motive := fun _ => Bool) b false (Nat.beq p 0) = (!(p == 0) && b) := by
      have e : Nat.beq p 0 = (p == 0) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Nat.beq_eq, beq_iff_eq]
      rw [e]
      cases (p == 0) <;> rfl
    exact aux (m &&& paired x y &&& paired y z &&& paired x z)
      (meetAll (m &&& paired x y) (stripe x zs) (stripe y zs))

theorem sweep_eq (m : ℕ) (x : Label) (ys : List Label) :
    sweep m (stripe x ys) (triangleRows ys) = along m x ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [along, ← meet_eq, ← ih, rows_cons, stripe_cons]
    rfl

theorem compare_eq (m : ℕ) (ys : List Label) :
    compareRows m (triangleRows ys) = chart m ys := by
  induction ys with
  | nil => rfl
  | cons x xs ih =>
    rw [chart, ← sweep_eq, ← ih, rows_cons]
    rfl

def certify (b cs xs : List ℕ) :=
  indexed b cs fun pairs => compareRows (markers cs) (triangleRows (matrix pairs xs))

theorem certify_eq (b cs xs : List ℕ) : certify b cs xs = triplesOK b cs xs := by
  unfold certify
  rw [indexed_eq,matrix_eq,compare_eq]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,chart,triplesOK,ih,←List.map_cons,along_eq]

end Twelve20

namespace Twelve20
open Finset

def longCheck (k : ℕ) (b ts : List ℕ) (w : ℕ) (codes : List ℕ) : Bool :=
  let a := highPool b ts w
  accepted k b ts w && !codes.isEmpty && (codes.all fun n => valid (sheet b n)) &&
    (a.all fun x => safe x x) && certify b codes a

theorem fits_self {s : Sheet} {a b : ℕ} (h : fits s a b = true) (ha : safe a a = true) :
    fits s a a = true := by
  obtain ⟨i,hi⟩ := fits_left h
  simp [fits,hi,goodPair,ha]

theorem paintThree {b codes : List ℕ} {x y z : ℕ}
    (validH : (codes.all fun n => valid (sheet b n)) = true)
    (hx : safe x x = true) (hy : safe y y = true) (hz : safe z z = true)
    (h : ready b codes x y z) : Paintable (fam (x::y::z::b)) := by
  obtain ⟨n,hn,p,q,r⟩ := h
  apply paintSheet (xs := [x,y,z]) (List.all_eq_true.mp validH n hn)
  intro a ha c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hc
  rcases ha with rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl
  · exact fits_self p hx
  · exact p
  · exact r
  · exact fits_flip p
  · exact fits_self q hy
  · exact q
  · exact fits_flip r
  · exact fits_flip q
  · exact fits_self (fits_flip r) hz

private theorem threeRows (G : Family) (n : 1 ≤ G.card ∧ G.card ≤ 3) :
    ∃ x ∈ G, ∃ y ∈ G, ∃ z ∈ G, G = {x,y,z} := by
  have h : G.card = 1 ∨ G.card = 2 ∨ G.card = 3 := by omega
  rcases h with h|h|h
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h
    exact ⟨x,by simp,x,by simp,x,by simp,by simp⟩
  · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp h
    exact ⟨x,by simp,y,by simp,y,by simp,by simp⟩
  · obtain ⟨x,y,z,_,_,_,rfl⟩ := card_eq_three.mp h
    exact ⟨x,by simp,y,by simp,z,by simp,rfl⟩

theorem longCheck_ok {k w : ℕ} {b ts codes : List ℕ} {F : Family}
    (complete : Complete 3 ts) (lin : Lin F) (supp : F.biUnion id = I12)
    (triples : ∀ a ∈ F, a.card = 3)
    (sub : fam b ⊆ F) (few : (F \ fam b).card ≤ 3)
    (best : Minimal k (fam b) F) (check : longCheck k b ts w codes = true) :
    Paintable F := by
  unfold longCheck at check
  simp only [Bool.and_eq_true,certify_eq] at check
  obtain ⟨⟨⟨⟨acc,someC⟩,vc⟩,safeH⟩,all⟩ := check
  by_cases zero : (F \ fam b).card = 0
  · have eq : F = fam b := Subset.antisymm (sdiff_eq_empty_iff_subset.mp
      (card_eq_zero.mp zero)) sub
    rw [eq]
    cases codes with
    | nil => contradiction
    | cons n ns => exact no_more _ _ (List.all_eq_true.mp vc _ List.mem_cons_self)
  have eligible (a : Edge) (ha : a ∈ F \ fam b) :
      ∃ x ∈ highPool b ts w, edge x = a := by
    have mem := (mem_sdiff.mp ha).1
    have cont : a ⊆ I12 := by
      intro v hv
      rw [←supp]
      exact mem_biUnion.mpr ⟨a,mem,hv⟩
    obtain ⟨x,hx,rfl⟩ := complete _ cont (triples a mem)
    exact ⟨x,accepted_ok lin sub best acc x hx ha,rfl⟩
  obtain ⟨x,hx,y,hy,z,hz,eq⟩ := threeRows (F \ fam b) (by omega)
  obtain ⟨u,hu,eu⟩ := eligible x hx
  obtain ⟨v,hv,ev⟩ := eligible y hy
  obtain ⟨r,hr,er⟩ := eligible z hz
  have e : F = fam (u::v::r::b) := by
    calc
      F = F \ fam b ∪ fam b := (sdiff_union_of_subset sub).symm
      _ = _ := by rw [eq]; simp [fam,eu,ev,er]
  rw [e]
  exact paintThree vc (List.all_eq_true.mp safeH _ hu) (List.all_eq_true.mp safeH _ hv)
    (List.all_eq_true.mp safeH _ hr) (triplesOK_sound all u hu v hv r hr)

def LongThrough (k : ℕ) (K : Deck) (ts : List ℕ) (n : ℕ) : Prop :=
  ∀ i < n, ∃ w codes, longCheck k (rows K i) ts w codes = true

abbrev Record := ℕ × List ℕ
def longBatch (k : ℕ) (K : Deck) (ts : List ℕ) (s n : ℕ) (ds : List Record) : Bool :=
  (List.range (n-s)).all fun j =>
    let d := (ds[j]?).getD (0,[])
    longCheck k (rows K (s+j)) ts d.1 d.2

theorem noLong (k : ℕ) (K : Deck) (ts : List ℕ) : LongThrough k K ts 0 := by
  intro i hi
  omega

theorem pushLong {k : ℕ} {K : Deck} {ts : List ℕ} {s n : ℕ} (ds : List Record)
    (old : LongThrough k K ts s) (check : longBatch k K ts s n ds = true) :
    LongThrough k K ts n := by
  intro i hi
  by_cases small : i < s
  · exact old i small
  · have lt : i-s < n-s := by omega
    have h := List.all_eq_true.mp check (i-s) (List.mem_range.mpr lt)
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt small)] at h
    exact ⟨_,_,h⟩

end Twelve20

namespace Twelve20
open Finset

-- First minimize the value on all spanning seven-element subfamilies.
-- Minimality is preserved by the subsequent change of coordinates.
theorem finishHigh {k : ℕ} {K : Deck} {ts : List ℕ}
    (cert : Cert 7 0 K) (complete : Complete 3 ts)
    (tables : LongThrough k K ts K.count) :
    ∀ m : ℕ, 7 ≤ m → m ≤ 10 → Finished m 0 := by
  classical
  intro m lo hi R num four line supp shape z _ lin
  have triples (a : Edge) (ha : a ∈ R) : a.card = 3 := by
    refine (shape a ha).resolve_right ?_
    intro eq
    have pos : 0 < n4 R := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, eq⟩⟩
    omega
  let C := R.powerset.filter fun T => T.card = 7 ∧ T.biUnion id = I12
  obtain ⟨A,ar,asize,acover⟩ := sevenBase R (by omega) line supp triples
  have mem : A ∈ C := mem_filter.mpr ⟨mem_powerset.mpr ar,asize,acover⟩
  obtain ⟨S,hS,small⟩ := exists_min_image C (value k) ⟨A,mem⟩
  obtain ⟨ps,sz,full⟩ := mem_filter.mp hS
  have sr := mem_powerset.mp ps
  have zero : n4 S = 0 := by
    unfold n4
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨hs,eq⟩ := mem_filter.mp ha
    have tr := triples a (sr hs)
    omega
  have fit (a : Edge) (ha : a ∈ S) : a ⊆ I12 ∧ (a.card = 3 ∨ a.card = 4) := by
    refine ⟨?_,Or.inl (triples a (sr ha))⟩
    rw [←full]
    exact fun v hv => mem_biUnion.mpr ⟨a,ha,hv⟩
  obtain ⟨e,hI,_,i,hi',eq⟩ := cert S sz zero
    (fun a ha b hb => line a (sr ha) b (sr hb)) fit (fun _ => full)
  have sub : fam (rows K i) ⊆ relabel e R := by
    rw [←eq]
    exact image_subset_image sr
  obtain ⟨w,cs,check⟩ := tables i hi'
  apply transport e _ _ lin
  refine longCheck_ok complete (lin_map e _ line) ?_ ?_ sub ?_ ?_ check
  · rw [support_map,supp,hI]
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    rw [card_map]
    exact triples b hb
  · rw [card_sdiff_of_subset sub,←eq,relabel,relabel,
      card_image_of_injective _ (map_injective e.toEmbedding),
      card_image_of_injective _ (map_injective e.toEmbedding),num,sz]
    omega
  · intro T ht size cover
    have back : relabel e.symm T ⊆ R := by
      have inc : relabel e.symm T ⊆ relabel e.symm (relabel e R) := image_subset_image ht
      rw [←relay] at inc
      have ident : Finset.map (Function.Embedding.refl (Fin 13)) = (id : Edge → Edge) := by
        funext t
        exact Finset.map_refl
      simpa [relabel,ident] using inc
    have c : relabel e.symm T ∈ C := by
      refine mem_filter.mpr ⟨mem_powerset.mpr back,?_,?_⟩
      · rw [relabel,card_image_of_injective _ (map_injective e.symm.toEmbedding),size]
      · rw [support_map,cover]
        calc
          _ = (I12.map e.toEmbedding).map e.symm.toEmbedding := by rw [hI]
          _ = I12 := by simp [map_map]
    rw [←eq,value_map]
    have h := small _ c
    rwa [value_map] at h

end Twelve20
namespace Twelve20

-- On the largest pools the two tests are certified separately.
def front (k : ℕ) (b ts : List ℕ) (d : Record) : Bool :=
  accepted k b ts d.1 && !d.2.isEmpty && (d.2.all fun n => valid (sheet b n)) &&
    ((highPool b ts d.1).all fun x => safe x x)

theorem pushWide {k : ℕ} {K : Deck} {ts : List ℕ} {s : ℕ} (d : Record)
    (old : LongThrough k K ts s) (first : front k (rows K s) ts d = true)
    (last : certify (rows K s) d.2 (highPool (rows K s) ts d.1) = true) :
    LongThrough k K ts (s+1) := by
  intro i hi
  by_cases h : i < s
  · exact old i h
  · rw [show i = s by omega]
    exact ⟨d.1,d.2,(Bool.and_eq_true _ _).mpr ⟨first,last⟩⟩

end Twelve20

namespace Twelve20
open Finset

theorem startDeck {q d : ℕ} {K : Deck} {t : Edge}
    (caseD : (q = 0 ∧ d = 3) ∨ (q = 1 ∧ d = 4))
    (h : t ⊆ I12 ∧ t.card = d ∧ 0 < K.count ∧ fam (rows K 0) = {t}) :
    Cert 1 q K := by
  intro F num four _ shape _
  obtain ⟨a,rfl⟩ := card_eq_one.mp num
  obtain ⟨sub,sz⟩ := shape a (mem_singleton_self _)
  obtain ⟨tI,td,count,row⟩ := h
  have size : a.card = t.card := by
    change ((insert a (∅ : Family)).filter (fun b => b.card = 4)).card = q at four
    rw [filter_insert,filter_empty] at four
    rcases sz with eq|eq <;> simp [eq] at four <;> omega
  have rem : (I12 \ a).card = (I12 \ t).card := by
    rw [card_sdiff_of_subset sub,card_sdiff_of_subset tI,size]
  have apart (b : Edge) : Disjoint b (I12 \ b) :=
    disjoint_left.mpr fun _ hb hi => (mem_sdiff.mp hi).2 hb
  have full (b : Edge) (bi : b ⊆ I12) : b ∪ (I12 \ b) = I12 := by
    rw [union_comm,sdiff_union_of_subset bi]
  obtain ⟨e,ea,er⟩ := place _ _ _ _ size rem (apart a) (apart t) (full t tI)
  refine ⟨e,?_,by simp [O0],0,count,?_⟩
  · calc
      _ = (a ∪ (I12 \ a)).map e.toEmbedding := by rw [full a sub]
      _ = I12 := by rw [map_union,ea,er,full t tI]
  · rw [row,relabel,image_singleton,ea]

end Twelve20
namespace Twelve20
open Finset
def maskTest (u v : List ℕ) (a : ℕ) : Bool :=
  let d := maskSize a
  (!(decide (d = 3)) || (listed u).testBit a) && (!(decide (d = 4)) || (listed v).testBit a)

theorem maskTest_eq (u v : List ℕ) (a : ℕ) :
    maskTest u v a =
      ((!(decide ((edge a).card = 3)) || u.contains a) &&
       (!(decide ((edge a).card = 4)) || v.contains a)) := by
  simp only [maskTest,maskSize_eq,listed_ok]

def MaskCover (u v : List ℕ) (n : ℕ) := ∀ a < n, maskTest u v a = true
theorem maskStart (u v : List ℕ) : MaskCover u v 0 := by intro i hi; omega
theorem maskMore {u v : List ℕ} {s n : ℕ} (h : MaskCover u v s)
    (ok : (List.range (n-s)).all (fun i => maskTest u v (s+i)) = true) :
    MaskCover u v n := by
  intro a ha
  by_cases lt : a < s
  · exact h _ lt
  · have e := List.all_eq_true.mp ok (a-s) (List.mem_range.mpr (by omega))
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt lt)] at e
theorem maskFinish {u v : List ℕ} (h : MaskCover u v 4096) :
    Complete 3 u ∧ Complete 4 v := by
  have pair (a : ℕ) (ha : a ∈ List.range 4096) :=
    (Bool.and_eq_true _ _).mp ((maskTest_eq u v a).symm.trans (h _ (List.mem_range.mp ha)))
  constructor
  · apply buildAll_ok
    apply List.all_eq_true.mpr
    intro a ha
    exact (pair a ha).1
  · apply buildAll_ok
    apply List.all_eq_true.mpr
    intro a ha
    exact (pair a ha).2
end Twelve20

namespace Twelve20
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
section
def t3 : List ℕ := [7,11,19,35,67,131,259,515,1027,2051,13,21,37,69,133,261,517,1029,2053,25,41,73,137,265,521,1033,2057,49,81,145,273,529,1041,2065,97,161,289,545,1057,2081,193,321,577,1089,2113,385,641,1153,2177,769,1281,2305,1537,2561,3073,14,22,38,70,134,262,518,1030,2054,26,42,74,138,266,522,1034,2058,50,82,146,274,530,1042,2066,98,162,290,546,1058,2082,194,322,578,1090,2114,386,642,1154,2178,770,1282,2306,1538,2562,3074,28,44,76,140,268,524,1036,2060,52,84,148,276,532,1044,2068,100,164,292,548,1060,2084,196,324,580,1092,2116,388,644,1156,2180,772,1284,2308,1540,2564,3076,56,88,152,280,536,1048,2072,104,168,296,552,1064,2088,200,328,584,1096,2120,392,648,1160,2184,776,1288,2312,1544,2568,3080,112,176,304,560,1072,2096,208,336,592,1104,2128,400,656,1168,2192,784,1296,2320,1552,2576,3088,224,352,608,1120,2144,416,672,1184,2208,800,1312,2336,1568,2592,3104,448,704,1216,2240,832,1344,2368,1600,2624,3136,896,1408,2432,1664,2688,3200,1792,2816,3328,3584]
def t4 : List ℕ := [15,23,39,71,135,263,519,1031,2055,27,43,75,139,267,523,1035,2059,51,83,147,275,531,1043,2067,99,163,291,547,1059,2083,195,323,579,1091,2115,387,643,1155,2179,771,1283,2307,1539,2563,3075,29,45,77,141,269,525,1037,2061,53,85,149,277,533,1045,2069,101,165,293,549,1061,2085,197,325,581,1093,2117,389,645,1157,2181,773,1285,2309,1541,2565,3077,57,89,153,281,537,1049,2073,105,169,297,553,1065,2089,201,329,585,1097,2121,393,649,1161,2185,777,1289,2313,1545,2569,3081,113,177,305,561,1073,2097,209,337,593,1105,2129,401,657,1169,2193,785,1297,2321,1553,2577,3089,225,353,609,1121,2145,417,673,1185,2209,801,1313,2337,1569,2593,3105,449,705,1217,2241,833,1345,2369,1601,2625,3137,897,1409,2433,1665,2689,3201,1793,2817,3329,3585,30,46,78,142,270,526,1038,2062,54,86,150,278,534,1046,2070,102,166,294,550,1062,2086,198,326,582,1094,2118,390,646,1158,2182,774,1286,2310,1542,2566,3078,58,90,154,282,538,1050,2074,106,170,298,554,1066,2090,202,330,586,1098,2122,394,650,1162,2186,778,1290,2314,1546,2570,3082,114,178,306,562,1074,2098,210,338,594,1106,2130,402,658,1170,2194,786,1298,2322,1554,2578,3090,226,354,610,1122,2146,418,674,1186,2210,802,1314,2338,1570,2594,3106,450,706,1218,2242,834,1346,2370,1602,2626,3138,898,1410,2434,1666,2690,3202,1794,2818,3330,3586,60,92,156,284,540,1052,2076,108,172,300,556,1068,2092,204,332,588,1100,2124,396,652,1164,2188,780,1292,2316,1548,2572,3084,116,180,308,564,1076,2100,212,340,596,1108,2132,404,660,1172,2196,788,1300,2324,1556,2580,3092,228,356,612,1124,2148,420,676,1188,2212,804,1316,2340,1572,2596,3108,452,708,1220,2244,836,1348,2372,1604,2628,3140,900,1412,2436,1668,2692,3204,1796,2820,3332,3588,120,184,312,568,1080,2104,216,344,600,1112,2136,408,664,1176,2200,792,1304,2328,1560,2584,3096,232,360,616,1128,2152,424,680,1192,2216,808,1320,2344,1576,2600,3112,456,712,1224,2248,840,1352,2376,1608,2632,3144,904,1416,2440,1672,2696,3208,1800,2824,3336,3592,240,368,624,1136,2160,432,688,1200,2224,816,1328,2352,1584,2608,3120,464,720,1232,2256,848,1360,2384,1616,2640,3152,912,1424,2448,1680,2704,3216,1808,2832,3344,3600,480,736,1248,2272,864,1376,2400,1632,2656,3168,928,1440,2464,1696,2720,3232,1824,2848,3360,3616,960,1472,2496,1728,2752,3264,1856,2880,3392,3648,1920,2944,3456,3712,3840]
theorem mask256 : MaskCover t3 t4 256 := maskMore (maskStart _ _) (by decide +kernel)
theorem mask512 : MaskCover t3 t4 512 := maskMore mask256 (by decide +kernel)
theorem mask768 : MaskCover t3 t4 768 := maskMore mask512 (by decide +kernel)
theorem mask1024 : MaskCover t3 t4 1024 := maskMore mask768 (by decide +kernel)
theorem mask1280 : MaskCover t3 t4 1280 := maskMore mask1024 (by decide +kernel)
theorem mask1536 : MaskCover t3 t4 1536 := maskMore mask1280 (by decide +kernel)
theorem mask1792 : MaskCover t3 t4 1792 := maskMore mask1536 (by decide +kernel)
theorem mask2048 : MaskCover t3 t4 2048 := maskMore mask1792 (by decide +kernel)
theorem mask2304 : MaskCover t3 t4 2304 := maskMore mask2048 (by decide +kernel)
theorem mask2560 : MaskCover t3 t4 2560 := maskMore mask2304 (by decide +kernel)
theorem mask2816 : MaskCover t3 t4 2816 := maskMore mask2560 (by decide +kernel)
theorem mask3072 : MaskCover t3 t4 3072 := maskMore mask2816 (by decide +kernel)
theorem mask3328 : MaskCover t3 t4 3328 := maskMore mask3072 (by decide +kernel)
theorem mask3584 : MaskCover t3 t4 3584 := maskMore mask3328 (by decide +kernel)
theorem mask3840 : MaskCover t3 t4 3840 := maskMore mask3584 (by decide +kernel)
theorem mask4096 : MaskCover t3 t4 4096 := maskMore mask3840 (by decide +kernel)
theorem c3 : Complete 3 t3 := (maskFinish mask4096).1
theorem c4 : Complete 4 t4 := (maskFinish mask4096).2
def d10 : Deck := ⟨1,1,0x7⟩
def d11 : Deck := ⟨1,1,0xf⟩
def d20 : Deck := ⟨2,2,0x38007019007⟩
def d21 : Deck := ⟨2,2,0x7000f03100f⟩
def d22 : Deck := ⟨2,2,0xf000f07100f⟩
def d30 : Deck := ⟨3,5,0x1c00380070e001900706201900706101900702a019007⟩
def d31 : Deck := ⟨3,7,0x38007000f19007000f1c003100f0d003100f0c203100f0c103100f05203100f⟩
def d32 : Deck := ⟨3,7,0x7000f000f38007100f18207100f18107100f09207100f3c003100f1d003100f⟩
def d40 : Deck := ⟨4,16,0xe001c00380077000e00190073200e00190073800620190071880620190071840620190070a806201900738006101900718206101900718106101900708a0610190071c002a0190070c402a01900706102a01900705402a01900703402a019007⟩
def d41 : Deck := ⟨4,30,0xe0019007000f62019007000f61019007000f2a019007000fe001c003100f6401c003100f7000d003100f3400d003100f3200d003100f3100d003100f1600d003100f7000c203100f3100c203100f3040c203100f1500c203100f7000c103100f3100c103100f3020c103100f3010c103100f1500c103100f1120c103100f38005203100f1a005203100f19005203100f18405203100f0e005203100f0c105203100f0a405203100f09405203100f06405203100f⟩
def d42 : Deck := ⟨4,37,0xc8038007100fe0018207100f68018207100f61018207100f60418207100f60218207100f29018207100f28418207100fe0018107100f68018107100f60218107100f60118107100f28218107100f21218107100f70009207100f38009207100f30409207100f30209207100f18409207100f18109207100f12409207100f12209207100f0a409207100fc403c003100fe001d003100f6201d003100ff000d003100f7400d003100ff000c203100f7100c203100f3500c203100ff000c103100f7100c103100f3500c103100f78005203100f3a005203100f1e005203100f⟩
def d50 : Deck := ⟨5,51,0xc80380062019007e001880620190076201880620190072a0188062019007e001840620190076081840620190072281840620190077000a80620190071840a8062019007c80380061019007e00182061019007680182061019007608182061019007604182061019007602182061019007288182061019007284182061019007e0018106101900760218106101900760118106101900720a18106101900770008a06101900738008a06101900732008a06101900730408a06101900730208a0610190071a008a06101900718408a06101900712408a06101900712208a06101900711408a0610190070a408a06101900709408a061019007e001c002a0190076401c002a0190077000c402a0190073400c402a0190073100c402a0190071500c402a01900738006102a01900718406102a01900718206102a01900718106102a01900709406102a01900709206102a01900738005402a0190071a005402a0190070e005402a01900706105402a01900706105202a0190071c003402a019007⟩
def d51 : Deck := ⟨5,148,0xa8062019007000f8a061019007000fc402a019007000f6102a019007000f5402a019007000f3402a019007000fa806401c003100fd003400d003100fc803400d003100fc403400d003100f5803400d003100fc403200d003100f5403200d003100fc403100d003100fc203100d003100fc103100d003100f5403100d003100f4603100d003100fe001600d003100f6801600d003100f6401600d003100f3801600d003100f3101600d003100fd003100c203100fc403100c203100fc203100c203100fc103100c203100f5403100c203100f5203100c203100fc103040c203100fc083040c203100f4503040c203100fe001500c203100f7001500c203100f6201500c203100f6101500c203100f3201500c203100f3041500c203100f2a01500c203100f2901500c203100f1a01500c203100fd003100c103100fc403100c103100fc203100c103100fc103100c103100f5403100c103100f5203100c103100fd003020c103100fc103020c103100fc043020c103100fc023020c103100f5103020c103100f5043020c103100f4503020c103100fc103010c103100fc023010c103100fc013010c103100f4503010c103100f4123010c103100fe001500c103100f7001500c103100f6201500c103100f6101500c103100f3201500c103100f3021500c103100f3011500c103100f2a01500c103100f2901500c103100f1a01500c103100fe001120c103100f7001120c103100f6401120c103100f6201120c103100f6101120c103100f6041120c103100f6021120c103100f3401120c103100f3201120c103100f3041120c103100f2601120c103100f2501120c103100f2441120c103100f2421120c103100f2241120c103100f2141120c103100f1601120c103100f1441120c103100f1241120c103100fc8038005203100fe001a005203100f6801a005203100f6401a005203100f6201a005203100f2c01a005203100fe0019005203100f68019005203100f62019005203100f61019005203100f2a019005203100f26019005203100fe0018405203100f68018405203100f62018405203100f61018405203100f60818405203100f2a018405203100f29018405203100f28818405203100f26018405203100f7000e005203100f3800e005203100f3200e005203100f1900e005203100f1840e005203100f7000c105203100f3200c105203100f3100c105203100f3040c105203100f3020c105203100f3010c105203100f1a00c105203100f1900c105203100f1240c105203100f1220c105203100f1140c105203100f7000a405203100f3400a405203100f3100a405203100f3080a405203100f1c00a405203100f1900a405203100f1480a405203100f0c80a405203100f0c10a405203100f0c10a205203100f70009405203100f32009405203100f31009405203100f30809405203100f16009405203100f12809405203100f11809405203100f0e009405203100f0c109405203100f09406805203100f38006405203100f19006405203100f18806405203100f⟩
def d52 : Deck := ⟨5,203,0xb0068018207100fa8061018207100fa8060418207100f89060418207100fa8060218207100f89060218207100f88460218207100fd0029018207100fc8029018207100f70029018207100f60429018207100f60229018207100fd0028418207100fc8028418207100fc1028418207100fc0828418207100f70028418207100f60228418207100f51028418207100f50828418207100f49028418207100f48828418207100f31028418207100f30828418207100fb0068018107100fa8060218107100fa1060218107100fa0460218107100fa8060118107100f88260118107100f81260118107100fe0028218107100fd0028218107100fc8028218107100fc1028218107100fc0428218107100fc0228218107100f70028218107100f61028218107100f60428218107100f60128218107100f51028218107100f50428218107100f50228218107100f49028218107100f48428218107100f31028218107100f30428218107100fe0021218107100fc8021218107100fc0421218107100fc0221218107100f68021218107100f60421218107100f48421218107100f48221218107100f42421218107100f42221218107100f28421218107100f22421218107100fd0038009207100fc8038009207100fd0030409207100fc8030409207100fc2030409207100fc0830409207100fc0430409207100f58030409207100f52030409207100f50830409207100fd0030209207100fc8030209207100fc2030209207100fc1030209207100fc0430209207100fc0230209207100f58030209207100f52030209207100f51030209207100f50430209207100f4a030209207100f48430209207100f42430209207100f3021a009207100fe0018409207100f70018409207100f68018409207100f62018409207100f60818409207100f60418409207100f32018409207100f30818409207100f30218409207100f2a018409207100f28818409207100fe0018109207100f70018109207100f68018109207100f60418109207100f60218109207100f60118109207100f30418109207100f30218109207100f28418109207100f22418109207100f22218109207100fe0012409207100f68012409207100f60812409207100f38012409207100f30212409207100f28812409207100f24812409207100f18812409207100f18112409207100fe0012209207100f68012209207100f64012209207100f61012209207100f60412209207100f60212209207100f38012209207100f31012209207100f2c012209207100f28412209207100f24412209207100f24212209207100f21412209207100f1c012209207100f18412209207100f18112209207100f12211409207100f1220c409207100f7000a409207100f3800a409207100f3080a409207100f3020a409207100f1880a409207100f1810a409207100f1480a409207100f0c80a409207100fe801600d003100f9407100c203100fc203500c203100f4a03500c203100fc503040c203100f5503040c203100ff001500c203100fe201500c203100f9407100c103100f9207100c103100fd003500c103100fc203500c103100f5203500c103100f4a03500c103100fd103020c103100fc503020c103100f5503020c103100fc503010c103100f5503010c103100f3501a00c103100ff001500c103100fe201500c103100fe101500c103100f7201500c103100ff001120c103100fe401120c103100fe201120c103100fe101120c103100f7401120c103100f7201120c103100f6601120c103100f6501120c103100f3601120c103100fc803a005203100fc403a005203100f4c03a005203100fe001e005203100fe801a005203100fe8019005203100fe2019005203100f6a019005203100f66019005203100fe8018405203100fe2018405203100f6a018405203100f66018405203100f2e018405203100ff000e005203100f7800e005203100ff000c105203100f7200c105203100f7100c105203100f3a00c105203100f3900c105203100ff000a405203100f7400a405203100f3c00a405203100ff0009405203100f72009405203100f36009405203100f1e009405203100f78006405203100f⟩
def d60 : Deck := ⟨6,213,0xa80620188062019007a20608184062019007e00228184062019007c80228184062019007c10228184062019007680228184062019007490228184062019007e001840a80620190076101840a80620190072501840a80620190071841500a8062019007b00680182061019007a80608182061019007a80604182061019007888604182061019007888602182061019007d00288182061019007c80288182061019007c202881820610190077002881820610190076042881820610190075202881820610190074a0288182061019007320288182061019007d00284182061019007c08284182061019007700284182061019007508284182061019007308284182061019007a08602181061019007a0460218106101900780a601181061019007e0020a181061019007c2020a181061019007c0420a181061019007c0220a18106101900762020a18106101900760420a1810610190074a020a18106101900742420a18106101900742220a18106101900741420a18106101900741220a1810610190072a020a18106101900722420a18106101900721420a181061019007d0038008a061019007c8038008a061019007d0032008a061019007c8032008a061019007c4032008a061019007c2032008a06101900758032008a06101900754032008a061019007d0030408a061019007c8030408a061019007c2030408a061019007c1030408a061019007c0430408a06101900758030408a06101900752030408a06101900751030408a0610190074a030408a061019007c2030208a061019007c1030208a061019007c0830208a061019007c0430208a06101900752030208a06101900751030208a06101900749030208a06101900743030208a06101900742430208a06101900741430208a061019007e001a008a0610190077001a008a0610190076801a008a0610190076401a008a0610190076201a008a0610190073401a008a0610190073041a008a0610190072c01a008a061019007e0018408a06101900770018408a06101900768018408a06101900762018408a06101900761018408a06101900760418408a06101900732018408a06101900731018408a0610190072a018408a06101900730213008a061019007e0012408a06101900768012408a06101900761012408a06101900738012408a06101900731012408a06101900730212408a06101900729012408a06101900725012408a06101900719012408a061019007e0012208a06101900761012208a06101900760812208a06101900760412208a06101900731012208a06101900729012208a06101900725012208a06101900724812208a06101900722812208a06101900721412208a06101900714812208a061019007e0011408a06101900768011408a06101900762011408a06101900738011408a06101900730211408a0610190072a011408a0610190071a011408a06101900712211408a0610190071220d008a0610190073020b008a0610190077000a408a0610190073800a408a0610190073100a408a0610190071900a408a0610190071500a408a0610190070d00a408a06101900770009408a06101900738009408a06101900732009408a06101900730209408a0610190071a009408a06101900712209408a061019007a806401c002a019007d003400c402a019007c803400c402a0190075803400c402a019007c403100c402a019007c203100c402a0190075403100c402a019007e001500c402a0190076801500c402a0190076201500c402a0190073801500c402a0190072a01500c402a0190071a01500c402a019007c8038006102a019007e0018406102a01900768018406102a01900761018406102a01900760418406102a01900729018406102a019007e0018206102a01900768018206102a01900761018206102a01900760818206102a01900760418206102a01900729018206102a01900728818206102a01900728418206102a01900725018206102a01900721418206102a019007e0018106102a01900768018106102a01900760418106102a01900760218106102a01900760118106102a01900728418106102a01900728218106102a01900721418106102a01900721218106102a0190071820d006102a01900770009406102a01900738009406102a01900734009406102a01900730409406102a0190071c009406102a01900718209406102a01900718109406102a01900714409406102a01900770009206102a01900734009206102a01900731009206102a01900730809206102a01900730409206102a0190071c009206102a01900718109206102a01900715009206102a01900714409206102a01900713009206102a01900711409206102a01900710c09206102a0190070c409206102a019007c8038005402a019007e001a005402a0190076801a005402a0190076401a005402a0190072c01a005402a0190077000e005402a0190073800e005402a01900738006105402a01900718206105402a01900718106105402a01900709206105402a01900738006105202a01900718806105202a01900718406105202a01900718106105202a0190070c806105202a01900708c06105202a01900706105204c02a019007e001c003402a0190076401c003402a019007⟩
def d61 : Deck := ⟨6,790,0xa408a061019007000f9408a061019007000f9406102a019007000f9206102a019007000fe005402a019007000f6105402a019007000f6105202a019007000fd00a806401c003100fe005803400d003100fc405803400d003100fc805403200d003100fa805403200d003100fa405403200d003100f6805403200d003100fc805403100d003100fc205403100d003100fc105403100d003100fa805403100d003100fa405403100d003100f6805403100d003100fd004603100d003100fc804603100d003100f9804603100d003100f9404603100d003100f9204603100d003100f5804603100d003100fb006801600d003100fa806401600d003100f9806401600d003100fe003801600d003100fc803801600d003100f6403801600d003100fc803101600d003100fc403101600d003100fc203101600d003100fc103101600d003100f6803101600d003100f6403101600d003100f4a03101600d003100f3102a01600d003100fe005403100c203100fc205403100c203100fc105403100c203100fe005203100c203100fc105203100c203100fa405203100c203100f9405203100c203100f6405203100c203100fd004503040c203100fc204503040c203100f9204503040c203100f9104503040c203100f8a04503040c203100f8904503040c203100f5204503040c203100f4a04503040c203100fb006201500c203100fa806201500c203100fb006101500c203100fa806101500c203100fa406101500c203100fa206101500c203100f9806101500c203100f9206101500c203100f8a06101500c203100f6103801500c203100fe003201500c203100fd003201500c203100fc803201500c203100fc203201500c203100f6803201500c203100f6103201500c203100f5803201500c203100fc203041500c203100fc103041500c203100fc083041500c203100f4a03041500c203100f4903041500c203100fd002a01500c203100f7002a01500c203100f6102a01500c203100f3042a01500c203100fd002901500c203100fc402901500c203100fc202901500c203100fc102901500c203100f7002901500c203100f6402901500c203100f5202901500c203100f4602901500c203100f3202901500c203100f3042901500c203100f2902601500c203100fe001a01500c203100f7001a01500c203100f6101a01500c203100fe005403100c103100fc205403100c103100fc105403100c103100fe005203100c103100fc105203100c103100fa405203100c103100f9405203100c103100f6405203100c103100fe005103020c103100fc405103020c103100fc205103020c103100fc045103020c103100fa405103020c103100fa205103020c103100fa105103020c103100f9405103020c103100f9205103020c103100f6405103020c103100f6205103020c103100fe005043020c103100fa105043020c103100fa085043020c103100f9105043020c103100f9085043020c103100f8505043020c103100f6105043020c103100f6085043020c103100fd004503020c103100fc204503020c103100f9204503020c103100f9104503020c103100f8a04503020c103100f8904503020c103100f5204503020c103100f4a04503020c103100fd004503010c103100fc204503010c103100fc024503010c103100f9204503010c103100f9104503010c103100f8a04503010c103100f8904503010c103100f5204503010c103100f4a04503010c103100fc404123010c103100fc204123010c103100fc044123010c103100f9404123010c103100f8604123010c103100f8504123010c103100f8444123010c103100f8424123010c103100f8244123010c103100f8224123010c103100f8144123010c103100f5404123010c103100f4604123010c103100f4444123010c103100f4244123010c103100f5043022500c103100f4123011600c103100fb006201500c103100fa806201500c103100fb006101500c103100fa806101500c103100fa406101500c103100fa206101500c103100f9806101500c103100f9206101500c103100f8a06101500c103100f6103801500c103100fe003201500c103100fd003201500c103100fc803201500c103100fc203201500c103100f6803201500c103100f6103201500c103100f5803201500c103100fe003021500c103100fd003021500c103100fc203021500c103100fc103021500c103100fc043021500c103100fc023021500c103100f6203021500c103100f6103021500c103100f5203021500c103100f5043021500c103100f4a03021500c103100f4903021500c103100fc203011500c103100fc103011500c103100fc023011500c103100fc013011500c103100f4a03011500c103100f4903011500c103100f4123011500c103100fd002a01500c103100f7002a01500c103100f6102a01500c103100f3022a01500c103100f3012a01500c103100fd002901500c103100fc402901500c103100fc202901500c103100fc102901500c103100f7002901500c103100f6402901500c103100f5202901500c103100f4602901500c103100f3202901500c103100f3022901500c103100f3012901500c103100f2902601500c103100fe001a01500c103100f7001a01500c103100f6101a01500c103100f3021a01500c103100fb006401120c103100fa806401120c103100fb006201120c103100fa406201120c103100f9406201120c103100fb006101120c103100fa406101120c103100fa206101120c103100f9406101120c103100f9206101120c103100f8606101120c103100fb006041120c103100fa406041120c103100fa206041120c103100fa106041120c103100fa086041120c103100f9406041120c103100f9206041120c103100f8606041120c103100f8506041120c103100fa406021120c103100fa206021120c103100f9206021120c103100f8606021120c103100f8506021120c103100f8446021120c103100f8246021120c103100f8146021120c103100fe003401120c103100fd003401120c103100fc803401120c103100fc403401120c103100f6803401120c103100f6203401120c103100f6103401120c103100f6043401120c103100f5803401120c103100fe003201120c103100fd003201120c103100fc403201120c103100fc203201120c103100f6403201120c103100f6103201120c103100f6043201120c103100f5403201120c103100fe003041120c103100fd003041120c103100fc403041120c103100fc203041120c103100fc103041120c103100fc083041120c103100fc043041120c103100f6403041120c103100f6203041120c103100f6103041120c103100f6083041120c103100f5403041120c103100f5203041120c103100f5083041120c103100f4603041120c103100f4503041120c103100fe002601120c103100fd002601120c103100fc802601120c103100fc402601120c103100fc202601120c103100f7002601120c103100f6802601120c103100f6102601120c103100f6042601120c103100f6022601120c103100f5802601120c103100f5402601120c103100f5202601120c103100f4a02601120c103100f3802601120c103100f3042601120c103100fe002501120c103100fd002501120c103100fc802501120c103100fc402501120c103100fc202501120c103100fc102501120c103100f7002501120c103100f6802501120c103100f6202501120c103100f6042501120c103100f6022501120c103100f5802501120c103100f5402501120c103100f5202501120c103100f4a02501120c103100f4902501120c103100f4602501120c103100f3802501120c103100f3202501120c103100f3042501120c103100f2a02501120c103100fd002441120c103100fc202441120c103100fc102441120c103100fc082441120c103100f7002441120c103100f6202441120c103100f6102441120c103100f6022441120c103100f5202441120c103100f5082441120c103100f4a02441120c103100f4902441120c103100f4502441120c103100f3202441120c103100f3082441120c103100f2902441120c103100fc202421120c103100fc102421120c103100fc042421120c103100f6202421120c103100f5202421120c103100f4a02421120c103100f4902421120c103100f4502421120c103100f4242421120c103100f4142421120c103100f2902421120c103100fd002241120c103100fc402241120c103100fc102241120c103100fc082241120c103100f7002241120c103100f6102241120c103100f6022241120c103100f5402241120c103100f5082241120c103100f4502241120c103100f4482241120c103100f3402241120c103100f3082241120c103100f2502241120c103100f2422241120c103100fd002141120c103100fc402141120c103100fc202141120c103100fc102141120c103100fc082141120c103100f7002141120c103100f5402141120c103100f5202141120c103100f5082141120c103100f4602141120c103100f4502141120c103100f4482141120c103100f4282141120c103100f4182141120c103100f3402141120c103100f3202141120c103100f3082141120c103100f2501a01120c103100f2441a01120c103100f2421a01120c103100fe001601120c103100f7001601120c103100f6801601120c103100f6401601120c103100f6201601120c103100f6101601120c103100f6041601120c103100f6021601120c103100f3801601120c103100f3041601120c103100f2a01601120c103100f2501601120c103100f2141601120c103100f2241481120c103100f2141481120c103100fe001441120c103100f7001441120c103100f6201441120c103100f6101441120c103100f6081441120c103100f3201441120c103100f3081441120c103100f2a01441120c103100f2901441120c103100f2501441120c103100f1a01441120c103100f2141281120c103100fe001241120c103100f7001241120c103100f6401241120c103100f6101241120c103100f6081241120c103100f6021241120c103100f3401241120c103100f3081241120c103100f2501241120c103100f2481241120c103100f2421241120c103100f1481241120c103100fb006801a005203100fa806401a005203100fa806201a005203100f8c06201a005203100fd002c01a005203100fc802c01a005203100f7002c01a005203100f6202c01a005203100fb0068019005203100fa8062019005203100fa4062019005203100fa8061019005203100f8a061019005203100f86061019005203100fe002a019005203100fd002a019005203100fc802a019005203100fc402a019005203100fc202a019005203100f7002a019005203100f6402a019005203100f6102a019005203100f5402a019005203100f5202a019005203100f4c02a019005203100f3402a019005203100fe0026019005203100fc8026019005203100fc2026019005203100f68026019005203100f4a026019005203100fb0068018405203100fa8062018405203100fa4062018405203100fa8061018405203100fa2061018405203100f8a061018405203100f86061018405203100fa8060818405203100f8a060818405203100f89060818405203100f86060818405203100fe002a018405203100fd002a018405203100fc802a018405203100fc402a018405203100fc202a018405203100f7002a018405203100f6402a018405203100f6102a018405203100f6082a018405203100f5402a018405203100f5202a018405203100f4c02a018405203100f3402a018405203100fe0029018405203100fd0029018405203100fc8029018405203100fc2029018405203100fc1029018405203100f70029018405203100f62029018405203100f60829018405203100f52029018405203100f51029018405203100f4a029018405203100f46029018405203100f32029018405203100fc2028818405203100fc1028818405203100f52028818405203100f51028818405203100f49028818405203100f46028818405203100f31028818405203100fe0026018405203100fc8026018405203100fc2026018405203100f68026018405203100f61026018405203100f4a026018405203100f29026018405203100f29018416005203100f28818416005203100fd003800e005203100fc803800e005203100fd003200e005203100fc803200e005203100fc403200e005203100fc203200e005203100f5803200e005203100f5403200e005203100fe001900e005203100f7001900e005203100f6801900e005203100f6201900e005203100f6101900e005203100f3201900e005203100fe001840e005203100f7001840e005203100f6801840e005203100f6201840e005203100f6101840e005203100f6081840e005203100f3201840e005203100f2901840e005203100fd003200c105203100fc803200c105203100fc203200c105203100f5803200c105203100fd003100c105203100fc803100c105203100fc403100c105203100fc203100c105203100fc103100c105203100f5803100c105203100f5403100c105203100f5203100c105203100f4a03100c105203100fd003040c105203100fc203040c105203100fc103040c105203100fc083040c105203100fc043040c105203100f5203040c105203100f5103040c105203100f5083040c105203100f4a03040c105203100f4903040c105203100fd003020c105203100fc203020c105203100fc103020c105203100fc043020c105203100f5203020c105203100f5103020c105203100f5043020c105203100f4a03020c105203100f4903020c105203100f4243020c105203100f4143020c105203100fd003010c105203100fc203010c105203100fc103010c105203100fc043010c105203100fc023010c105203100fc013010c105203100f5203010c105203100f5103010c105203100f5043010c105203100f5023010c105203100f4a03010c105203100f4903010c105203100f4243010c105203100f4223010c105203100f4143010c105203100fe001a00c105203100f7001a00c105203100f6201a00c105203100f3101a00c105203100f3041a00c105203100f3021a00c105203100f3011a00c105203100fe001900c105203100f7001900c105203100f6801900c105203100f6401900c105203100f6201900c105203100f6101900c105203100f3401900c105203100f3201900c105203100f3041900c105203100f3021900c105203100f3011900c105203100f2a01900c105203100f2601900c105203100f1901600c105203100fe001240c105203100f7001240c105203100f6801240c105203100f6401240c105203100f6201240c105203100f6101240c105203100f6081240c105203100f6041240c105203100f3801240c105203100f3401240c105203100f3101240c105203100f3081240c105203100f3021240c105203100f3011240c105203100f2a01240c105203100f2901240c105203100f2881240c105203100f2841240c105203100f2601240c105203100f2281240c105203100f1901240c105203100f1881240c105203100fe001220c105203100f6801220c105203100f6201220c105203100f6101220c105203100f6041220c105203100f3801220c105203100f3011220c105203100f2a01220c105203100f2901220c105203100f2841220c105203100f2601220c105203100f2241220c105203100f2141220c105203100f1901220c105203100f1841220c105203100fe001140c105203100f7001140c105203100f6801140c105203100f6401140c105203100f6201140c105203100f6101140c105203100f6081140c105203100f6041140c105203100f3801140c105203100f3401140c105203100f3201140c105203100f3081140c105203100f3021140c105203100f3011140c105203100f2a01140c105203100f2901140c105203100f2881140c105203100f2841140c105203100f2601140c105203100f2481140c105203100f2441140c105203100f2281140c105203100f2181140c105203100f1a01140c105203100f1881140c105203100f1601140c105203100f1481140c105203100f1281140c105203100f1140c10a805203100fd003400a405203100fc803400a405203100fc403400a405203100f5803400a405203100fd003100a405203100fc803100a405203100fc403100a405203100fc203100a405203100fc103100a405203100f5803100a405203100f5403100a405203100f5203100a405203100f4c03100a405203100fd003080a405203100fc403080a405203100fc103080a405203100f5403080a405203100f5103080a405203100f4c03080a405203100f4903080a405203100fe001c00a405203100f7001c00a405203100f6401c00a405203100f3101c00a405203100f3081c00a405203100fe001900a405203100f7001900a405203100f6801900a405203100f6401900a405203100f6201900a405203100f6101900a405203100f3401900a405203100f3201900a405203100f3081900a405203100f2c01900a405203100f2601900a405203100f1901600a405203100fe001480a405203100f6801480a405203100f6201480a405203100f6101480a405203100f3801480a405203100f3201480a405203100f2901480a405203100f2601480a405203100f1901480a405203100f7000c80a405203100f3100c80a405203100f1900c80a405203100f7000c10a405203100f3100c10a405203100f3080c10a405203100f3020c10a405203100f3010c10a405203100f1900c10a405203100f1220c10a405203100f7000c10a205203100f3100c10a205203100f3040c10a205203100f3010c10a205203100f1900c10a205203100f1140c10a205203100fd0032009405203100fc4032009405203100fc2032009405203100f54032009405203100fd0031009405203100fc2031009405203100fc1031009405203100f52031009405203100f46031009405203100fd0030809405203100fc2030809405203100fc1030809405203100f52030809405203100f51030809405203100f46030809405203100fe0016009405203100f70016009405203100f68016009405203100f62016009405203100f38016009405203100f31016009405203100f30816009405203100f2a016009405203100fe0012809405203100f70012809405203100f64012809405203100f62012809405203100f61012809405203100f34012809405203100f31012809405203100f2c012809405203100f26012809405203100f1c012809405203100fe0011809405203100f62011809405203100f61011809405203100f26011809405203100f7000e009405203100f3200e009405203100f3100e009405203100f3080e009405203100f1280e009405203100f1180e009405203100f7000c109405203100f3400c109405203100f3200c109405203100f3100c109405203100f3080c109405203100f3020c109405203100f3010c109405203100f1600c109405203100f1480c109405203100f1280c109405203100f1220c109405203100f1180c109405203100f0c10a209405203100f70009406805203100f38009406805203100f32009406805203100f31009406805203100f1a009406805203100f0c109406805203100fc8038006405203100fe0019006405203100f68019006405203100f62019006405203100f61019006405203100f2a019006405203100fe0018806405203100f68018806405203100f61018806405203100f29018806405203100f1220c106405203100f⟩
def d70 : Deck := ⟨7,458,0xc40490228184062019007940490228184062019007a406101840a8062019007d002501840a8062019007e001841500a8062019007d00a80608182061019007d00a80604182061019007b00888604182061019007a20888604182061019007920888604182061019007a20888602182061019007a10888602182061019007910888602182061019007c20700288182061019007d006042881820610190079206042881820610190079106042881820610190078a0604288182061019007e00520288182061019007c08700284182061019007e00508284182061019007c20508284182061019007c10508284182061019007a20508284182061019007a10508284182061019007920508284182061019007c20308284182061019007c10308284182061019007c20a08602181061019007c08a046021810610190078a080a60118106101900782480a60118106101900781480a601181061019007c8062020a181061019007c4062020a181061019007c0462020a181061019007c0262020a181061019007a8062020a181061019007a4062020a181061019007c0261020a181061019007c2060420a181061019007c1060420a181061019007c0260420a181061019007a2060420a181061019007a1060420a1810610190078a060420a181061019007e004a020a181061019007c044a020a181061019007c024a020a181061019007c0243020a181061019007e0042420a181061019007c1042420a181061019007c0242420a181061019007a8042420a181061019007a1042420a18106101900789042420a18106101900785042420a181061019007e0042220a181061019007c1042220a181061019007c0842220a181061019007a8042220a181061019007a1042220a181061019007a0442220a18106101900789042220a18106101900788842220a18106101900788442220a18106101900788242220a18106101900785042220a18106101900784842220a18106101900782842220a18106101900781442220a181061019007e0041420a181061019007c0241420a181061019007a2041420a1810610190078a041420a181061019007e0041220a181061019007c0841220a181061019007a2041220a181061019007a0441220a1810610190078a041220a18106101900782841220a18106101900782441220a18106101900780c41220a181061019007e002a020a181061019007c042a020a181061019007c022a020a181061019007c0223020a181061019007e0022420a181061019007c8022420a181061019007c1022420a181061019007c0222420a181061019007e0021420a181061019007c2021420a181061019007c0221420a181061019007e0058032008a061019007c4058032008a061019007c2058032008a061019007e0054032008a061019007a8054032008a06101900798054032008a061019007e0058030408a061019007c2058030408a061019007c1058030408a061019007c0458030408a061019007a8058030408a061019007e0052030408a061019007c8052030408a061019007c4052030408a061019007c1052030408a061019007c0452030408a061019007a8052030408a061019007a4052030408a061019007a2052030408a06101900798052030408a06101900794052030408a061019007e0051030408a061019007c0451030408a061019007a8051030408a061019007a2051030408a06101900798051030408a06101900792051030408a0610190078a051030408a061019007d004a030408a061019007c404a030408a0610190079804a030408a0610190079404a030408a0610190079204a030408a0610190078c04a030408a061019007c4052030208a061019007c1052030208a061019007c0852030208a061019007c0452030208a061019007a4052030208a061019007a2052030208a061019007e0051030208a061019007c8051030208a061019007c2051030208a061019007c0451030208a061019007a2051030208a061019007a1051030208a06101900792051030208a0610190078a051030208a061019007c2049030208a061019007c0449030208a06101900792049030208a06101900791049030208a061019007d0043030208a061019007c8043030208a061019007c4043030208a061019007c0443030208a06101900798043030208a06101900794043030208a06101900792043030208a0610190078c043030208a061019007d0042430208a061019007c8042430208a061019007c4042430208a061019007c1042430208a061019007c0842430208a06101900798042430208a06101900794042430208a06101900792042430208a06101900791042430208a06101900790442430208a0610190078c042430208a0610190078a042430208a06101900789042430208a06101900785042430208a061019007d0041430208a061019007c8041430208a061019007c2041430208a06101900798041430208a06101900792041430208a06101900791041430208a06101900790441430208a0610190078a041430208a061019007b006401a008a061019007a806401a008a061019007e003401a008a061019007c803401a008a061019007e003041a008a061019007d003041a008a061019007c803041a008a061019007c403041a008a061019007c203041a008a061019007c103041a008a061019007c043041a008a061019007b0062018408a061019007a8062018408a061019007a4062018408a061019007b0061018408a061019007a8061018408a061019007a2061018408a06101900792061018408a0610190078a061018408a061019007a2060418408a061019007a1060418408a06101900791060418408a061019007e0032018408a061019007d0032018408a061019007c4032018408a061019007c2032018408a061019007e0031018408a061019007d0031018408a061019007c8031018408a061019007c2031018408a061019007c1031018408a061019007c402a018408a061019007c202a018408a061019007e0030213008a061019007d0030213008a061019007c8030213008a061019007c4030213008a061019007c2030213008a061019007c0430213008a061019007b0068012408a061019007b0061012408a061019007a8061012408a061019007a4061012408a06101900798061012408a061019007e0038012408a061019007c8038012408a061019007e0031012408a061019007d0031012408a061019007c8031012408a061019007c4031012408a061019007c1031012408a061019007c4030212408a061019007c2030212408a061019007c1030212408a061019007c0830212408a061019007e0029012408a061019007d0029012408a061019007c8029012408a061019007c4029012408a061019007c1029012408a061019007c8025012408a061019007e0019012408a061019007b0061012208a061019007a8061012208a061019007a4061012208a061019007a4060812208a061019007a2060812208a061019007a1060812208a06101900794060812208a06101900791060812208a06101900789060812208a06101900785060812208a061019007a1060412208a061019007a0860412208a06101900791060412208a06101900789060412208a06101900785060412208a06101900784860412208a06101900782860412208a061019007e0031012208a061019007c4031012208a061019007c1031012208a061019007e0029012208a061019007c4029012208a061019007c1029012208a061019007e0025012208a061019007c8025012208a061019007c1025012208a061019007d0024812208a061019007c8024812208a061019007c2024812208a061019007e0021412208a061019007d0021412208a061019007c8021412208a061019007c4021412208a061019007c2021412208a061019007c1021412208a061019007c0821412208a061019007c0421412208a061019007e0014812208a061019007b0068011408a061019007a8062011408a061019007a4062011408a06101900798062011408a061019007e0038011408a061019007c8038011408a061019007e0030211408a061019007d0030211408a061019007c8030211408a061019007c2030211408a061019007c1030211408a061019007c0830211408a061019007c0430211408a061019007e002a011408a061019007d002a011408a061019007c802a011408a061019007c402a011408a061019007c202a011408a061019007e001a011408a061019007e0012211408a061019007e001220d008a061019007d003020b008a061019007c803020b008a061019007c403020b008a061019007c203020b008a061019007c043020b008a061019007d003800a408a061019007d003100a408a061019007c803100a408a061019007c403100a408a061019007c103100a408a061019007e001900a408a061019007e001500a408a061019007d0032009408a061019007c8032009408a061019007c4032009408a061019007c2032009408a061019007c2030209408a061019007c1030209408a061019007c0830209408a061019007c0430209408a061019007e001a009408a061019007e0012209408a061019007c805403100c402a019007c205403100c402a019007a805403100c402a019007b006801500c402a019007a806201500c402a0190079806201500c402a019007d002a01500c402a019007e001a01500c402a019007b0068018406102a019007a8061018406102a019007a8060418406102a01900789060418406102a019007d0029018406102a019007c8029018406102a019007c4029018406102a019007b0068018206102a019007a8061018206102a019007a4061018206102a019007a8060818206102a0190078c060818206102a019007a8060418206102a019007a1060418206102a019007a0860418206102a01900789060418206102a01900788860418206102a01900785060418206102a019007e0029018206102a019007d0029018206102a019007c8029018206102a019007c4029018206102a019007c1029018206102a019007d0028818206102a019007c8028818206102a019007c4028818206102a019007c2028818206102a019007e0028418206102a019007d0028418206102a019007c8028418206102a019007c1028418206102a019007c0828418206102a019007c0428418206102a019007e0025018206102a019007c8025018206102a019007c1025018206102a019007e0021418206102a019007c8021418206102a019007c4021418206102a019007c2021418206102a019007c1021418206102a019007c0821418206102a019007c0421418206102a019007b0068018106102a019007a8060418106102a019007a1060418106102a019007a8060218106102a019007a1060218106102a019007a0860218106102a019007a0460218106102a01900789060218106102a01900788460218106102a01900785060218106102a01900781460218106102a019007a8060118106102a01900788460118106102a01900788260118106102a01900781460118106102a01900781260118106102a019007e0028418106102a019007d0028418106102a019007c8028418106102a019007c1028418106102a019007c0428418106102a019007e0028218106102a019007d0028218106102a019007c8028218106102a019007c1028218106102a019007c0828218106102a019007c0428218106102a019007c0228218106102a019007e0021418106102a019007c8021418106102a019007c4021418106102a019007c0421418106102a019007e0021218106102a019007c8021218106102a019007c4021218106102a019007c2021218106102a019007c1021218106102a019007c0821218106102a019007c0421218106102a019007c0221218106102a019007e001820d006102a019007d0038009406102a019007c8038009406102a019007d0034009406102a019007c8034009406102a019007c4034009406102a019007d0030409406102a019007c8030409406102a019007c4030409406102a019007c1030409406102a019007e001c009406102a019007e0018209406102a019007e0018109406102a019007e0014409406102a019007d0034009206102a019007c8034009206102a019007c4034009206102a019007d0031009206102a019007c8031009206102a019007c4031009206102a019007c2031009206102a019007d0030809206102a019007c4030809206102a019007c1030809206102a019007d0030409206102a019007c4030409206102a019007c1030409206102a019007c0830409206102a019007c0430409206102a019007e001c009206102a019007e0018109206102a019007e0015009206102a019007e0014409206102a019007e0013009206102a019007e0011409206102a019007e0010c09206102a019007b006801a005402a019007a806401a005402a019007d002c01a005402a019007d003800e005402a019007c8038006105402a019007e0018206105402a019007e0018106105402a019007c8038006105202a019007e0018806105202a019007e0018406105202a019007e0018106105202a019007a806401c003402a019007⟩
theorem k10 : Cert 1 0 d10 := startDeck (d:=3) (t:=edge 7) (by decide) (by decide +kernel)
theorem k11 : Cert 1 1 d11 := startDeck (d:=4) (t:=edge 15) (by decide) (by decide +kernel)
theorem a20_1 : Prefix d10 d20 t3 1 :=
  pushBatch [0x659802cb400596a00b2d80165b802cb800597200b2e80165d802cbc00597a00b2f80165f802cc000598200b30801661802cc400598a00b31801663802cc800599200b32801665802ccc00599a00b33801667802cd00059a200b34801669802cd40059aa00b3580166b802cd80059b200b3680166d802cdc0059ba00b3780166f802ce00059c200b38801671802ce40059ca00b39801673802ce80059d200b3a801675802cec0059da00b3b801677802cf00059e200b3c801679802cf40059ea00b3d80167b802cf80059f200b3e80167d802cfc0059fa00b3f80167f802d00005a0200b40801681802d04005a0a00b41801683800d08001a1200342800685800d0c001a1a00343800687800d10001a2200344800689800d14001a2a0034580068b800d18001a320034680068d800d1c001a3a0034780068f800d20001a4200348800691800d24001a4a00349800693800d28001a520034a800695800d2c001a5a0034b800697800d30001a620034c800699800d34001a6a0034d80069b800d38001a720034e80069d800d3c001a7a0034f80069f800d40001a82003508006a1800d44001a8a003518006a3800d48001a92003528006a5800d4c001a9a003538006a7800d50001aa2003548006a9800d54001aaa003558006ab800d58001ab2003568006ad800d5c001aba003578006af800d60001ac200358800918800d63001ac8003594006b3000d67001ad00035a4006b5000d6b001ad80035b4006b7000d6f001ae0004cc400] (beforeZero _ _ _) (by decide +kernel)
theorem k20 : Cert 2 0 d20 :=
  advance (by decide) (by decide) (by decide) (by decide) k10 c3 a20_1
theorem a21_1 : Prefix d11 d21 t3 1 :=
  pushBatch [0x7cc002f99005f3400be6c017ce002f9d005f3c00be7c017d0002fa1005f4400be8c017d2002fa5005f4c00be9c017d4002fa9005f5400beac017d6002fad005f5c00bebc017d8002fb1005f6400becc017da002fb500592e00b2600164c802c9a00593600c5f0017db00317d005f6e00bee0017dc802fba005f7600bef001984002c9c00593a00b2780164f802ca000594200b28801651802ca400664e00ccec018bf00117f002186004310008628010c600230000431c008640010c900219400432c008660010cd001f7a00433800867800fbe001f7e004340007e00011810021a2003f04007e1000fc3001f88003294008c10011830021a400434c0086a00118400230a0043540086b0010d70021b00043640086d0010db001f8a0043700086e800fc6001f8e0043780086f8011860021c0003f20007e4801254001f94003298008c38010e10021c400438c008720010e5002310004398008738010e80021d20043a8008758010ec0025ee0047b8008c48010ed0021dc0048c0007e580118a0021de003f30007e6800fce00266800329c008c58010f00021e2004630008c68012770023de00463800879000fcf0023e000463c008c80010f300266c0032a000654800caa0019560032b000656800cae00195e0032c000658800cb200262e004cec00] (beforeZero _ _ _) (by decide +kernel)
theorem k21 : Cert 2 1 d21 :=
  advance (by decide) (by decide) (by decide) (by decide) k11 c3 a21_1
theorem a22_1 : Prefix d11 d22 t4 1 :=
  pushBatch [0x16e600add0015ba802b760056ee00ade0015bc802b7a0056f600adf0015be802b7e0056fe00ae00015c0802b8200570600ae10015c2802b8600570e00ae20015c4802b8a00571600ae30015c6802b8e00571e00ae40015c8802b9200572600ae50015ca802b9600572e00ae60015cc802b9a00573600ae70015ce802b9e00573e00ae80015d0802ba200574600ae90015d2802ba600574e00aea0015d4802baa00575600aeb0015d6802bae00575e00aec0015d8802bb200576600aed0015da802bb600576e00be5c015dc000bb9001774002eec005de000bbd00177c002efc005e0000bc1001784002f0c005e2000bc500178c002f1c005e4000bc9001794002f2c005e6000bcd00179c002f3c005e8000bd10017a4002f4c005ea000bd50017ac002f5c005ec000bd90017b4002f6c005ee000bdd0017bc002f7c005f0000be10017c4002f8c005f2000be50017cc002f9c005f4000be90017d4002fac005f6000bed0017dc002fbc005f8000bf10017e4002fcc005fa000bf50017ec002fdc005fc000bf90017f4002fec005fe000bfd0017fc002ffc00600000c0100180400300c00602000c0500180c00301c00604000c0900181400302c00606000c0d00181c00303c00608000c1100182400304c0060a000c1500182c00305c0060c000c1900183400306c0060e000c1d00183c00307c00610000c2100184400308c00612000c2500184c00309c00614000c290018540030ac00616000c2d00185c0030bc00618000c310018640030cc0061a000c3500186c0030dc0061c000c390018740030ec0061e000c3d00187c0030fc00620000c4100188400310c00622000c4500188c00311c00624000c4900189400312c00626000c4d00189c00313c00628000c510018a400314c0062a000c550018ac00315c0062c000c590018b400316c0062e000c5d0018bc00317c00630000c610018c400318c00632000c650018cc00319c00634000c690018d40031ac00636000c6d0018dc0031bc00638000c710018e40031cc0063a000c750018ec0031dc0063c000c790018f40031ec0063e000c7d0018fc0031fc00640000c8100190400320c00642000c8500190c00321c00644000c8900191400322c00646000c8d00191c00323c00648000c9100192400324c0064a000c9500192c004cb800] (beforeZero _ _ _) (by decide +kernel)
theorem k22 : Cert 2 2 d22 :=
  advance (by decide) (by decide) (by decide) (by decide) k11 c4 a22_1
theorem a30_1 : Prefix d20 d30 t3 1 :=
  pushBatch [0x7c3806f8800df1201be2803571806ae400d5ca01ab9803573806ae800d5d201aba803575806aec00d5da01abb803577806af000d5e201abc8037c5806f8c00df1a01be38037c7806f9000d5e601abd00357a806af600e2f201c5e8038bd8072b300e66201abdc0257c004af90095f4012bec0257e004afd0095fc012bfc02580004b01009604012c0c02582004b0500960c012c1c02584004b09009614012c2c02586004b0d00961c012c3c02588004b11009624012c4c0258a004b1500962c012c5c0258c004b19009634012c6c0258e004b1d00963c012c7c02590004b21009644012c8c02592004b2500964c012c9c02594004b29009654012cac02596004b2d00965c012cbc02598004b31009664012ccc0259a004b3500966c002cdc0059c000b39001674002cec0059e000b3d00167c002cfc005a0000b41001684002d0c005a2004b4500968c012d1c025a4004b49009694012d2c025a6004b4d00969c012d3c025a8004b510096a4012d4c025aa004b550096ac012d5c02860804b580016b2002d68005ad800b5c0016ba002d78005af800b600016c2002d88005b1800b64002184002d94015b3002b670056d000ada4015b5002b6b0056d800adb4017c8802b6e0056de00adc0015b8802b72005f2400be4c017ca002f95005f2c00cc7c01] (beforeZero _ _ _) (by decide +kernel)
theorem a30_2 : Prefix d20 d30 t3 2 :=
  pushBatch [0x567808ad00115a2022b4804569808ad40115aa022b580456b808ad80115b2022b680456d808adc0115ba022b780456f808ae00115c2022b8804] a30_1 (by decide +kernel)
theorem k30 : Cert 3 0 d30 :=
  advance (by decide) (by decide) (by decide) (by decide) k20 c3 a30_2
theorem a31_1 : Prefix d21 d31 t3 1 :=
  pushBatch [0x1efe023e00047c0808f82011f06023e10047c2808acc01159a022b38049890092fe01263a024ac40495900922e01263c024c800499980933b01216e01c2e00385c80717700e2f001ca400385d0070bb00e17801be180385e8070be00e17e01cc8c0396280732400e60c01cc1c039728072e600e65401c944039178071ed00e18001c9480392980727600e63601ccec038bf00517f00a186014310028628050c600a30001431c028640050c900a19401432c028660050cd009f7a01433800867800fbe001f7e004340007e00011810021a2003f04007e1000fc3001f88004608028c18050d200a1a6014350028c200518500a1aa0143580286b8050d800a1b20143680286d804fc500a1b8004374007e3000fc70021bc00437c008c30010e0001f90003f240092a000fca00230e014384028710050e300a1c8014394028c40050e600a1ce0143a0028748050ea00a1d60143b00297b8051ee0023120043b400877001230001f9600462800877800fcc001f9a003f380099a00118b0061e000c3c4018c600318d0064ee00c7bc018c70030f2005f9e00c7c0018c78031900061e600ccd801] (beforeZero _ _ _) (by decide +kernel)
theorem a31_2 : Prefix d21 d31 t3 2 :=
  pushBatch [0x7cc00cf99019f34033e6c067ce00cf9d019f3c033e7c067d000cfa1019f4402be8c057d200afa5015f4c02be9c057d400afa9015f5402beac057d600afad015f5c02bebc057d800afb1015f6402becc057da00afb50162f802bed8058be80afb7015f7002bee4057dd00afbb015f7802cc2005] a31_1 (by decide +kernel)
theorem k31 : Cert 3 1 d31 :=
  advance (by decide) (by decide) (by decide) (by decide) k21 c3 a31_2
theorem a32_1 : Prefix d22 d32 t3 1 :=
  pushBatch [0x3d88057b180aac401558a02cb480594700b28f01660802cc140599700b0a7012150024888048548090aa011ec8023d94047b3008f670124e60242ac048560092230122e00245c404856808f68011ed2023da80493a80922c01245a024b0c048f58091ec0122ec02493c049280092c401265c0242b8048b90091e1011ed6023db0048578091e20123c60245cc04912008f6d009edc013dbc028f2005225009ee0013dc4027b90051e500a44c013dcc027ba004f7500a3cc0145d0028580091e701244e0242c4048590090b30123d00247a40498d009228011eec013ddc027bc0051ea00a452013de4027bd004f7b00a5a6014b900285a0050b500a16c0148a8028ba8053120125fc024c74049588092b201245c024c7804990009333012676022b1802563804ac800a4560149cc027be004f7d009efc0149d00293a804ac9009594012b2c0296a00532e00a45801c8b4039618071eb00e3d801c5d80392780725000e58801ccb803] (beforeZero _ _ _) (by decide +kernel)
theorem a32_2 : Prefix d22 d32 t3 2 :=
  pushBatch [0x53480ca6a0194d6033e5c06536002a6d0054dc00a9bc01538002a710054e400a9cc0153a002a750054ec00a9dc0153c002a790054f400a9ec0153e002a7d0054fc00a9fc01540002a8100550400aa0c018bf00317f00618600c310018628030c6005508002a1400543000a87001510002a2400545000a8b001518002a3400547000a8f001520002a4400549000a9300230400c60c018690030d30061a800c6100154a000a9500152c002a5c0054c000a99001534002a6c0054e000a9d00153c002a7c00550000aa1001544002a8c008c38030e10061c400c38c018720030e5005548002a9400553000aa7001550002aa400555000aab001558002ab400557000aaf001560002ac400559000ab300231600c3c00187880318c00631a00c9dc0155a000ab500156c002adc0055c000ab9001574002aec0055e000abd00157c002afc00560000ac1001584002b0c00] a32_1 (by decide +kernel)
theorem k32 : Cert 3 2 d32 :=
  advance (by decide) (by decide) (by decide) (by decide) k22 c3 a32_2
theorem a40_1 : Prefix d30 d40 t3 1 :=
  pushBatch [0xf41011e84023d0c047a2008f45011e8c023d1c04501008a03011408023d20047a4808f4a01140a02281804503808a0801141202282804861008a0b00d41801a83403507006a0f00d42001a84403509006a1300d42801a8540350b006a1700d43001c3080350c806a1a00d43601a8700350e806a1e00d43e01a88003510806a2200d44601a89003512806a2600d44e01a8a001514802a2a00545600a8b001516802a2e01545e02a8c00551880aa3201546602bd2c057a600af4d015e9c02a8d00551a80aa3601546e02a8e00551c806a3a00d47601a8f00351e806a3e00d47e01a90003520806a4200de9e01bd40037a8806f5200e49c01a90c01522002a4500548c00bd4c01523802a4800549200a92801525802a4c00658400bd5000526804a4e00949e01294002528804a520094a602a9500552a80aa560154ae02a960057aa80af56015eae02bd600552c80aa5a0154b602a9700552e80aa5e0094be01298002530804a620094c6013d64057ad00af5b015eb802bd74057af00af5f015ec002bd840597180aa640154ca02a9980553380aa68015f24013e4c027ca004f95009f2c014c7c02] (beforeZero _ _ _) (by decide +kernel)
theorem a40_2 : Prefix d30 d40 t3 2 :=
  pushBatch [0x8ad81115c021e5a043cb8088ae810f2f021e6004485c0890c01131f02139803a7340779880e9ce01d39e03a740074e880e9d201d3a603c5bc0790c80f21a01e5a003c86c0790e00f21d01e43c03c87c0791000f31f01d3a803a7540779900e9d601d3ae03a760074ec80e9da01d3b603bccc074ee00a9dd0153bc02a77c0585280af34015e6a02bcd8054f000b0a60162bc03c57c0792680f16001e2c203c588078b180f16401e2ca03cb04074f080a9e20153c602a790058b780b09801613202c2680593880b31f0162cc03c59c078b400f09b01e13803c2740784f00f09f01e44203cb44074f280a9e60153ce02a7a0054f480af37015e7002bce4054f500b0a0015e7402bcec0579e00b2720163bc02cabc0279e8049eb0153d802a7b4054f700a9ef015e7c013cfc028ef80f1e001e51a03c5a4078b500f16b01e2d803c5b4078b700f33201d3e002a7c4054f900a9f30153e802c2840585100b0a301614802c8c4054fa80a9f60153ee02a7e0054fc80b0a500a14c0145e4058bd00b17b01656602ccc4058b780531f0093f40327ec067a000c9fc0193fa0327f8064ff80ca00019402034ac006] a40_1 (by decide +kernel)
theorem a40_3 : Prefix d30 d40 t3 3 :=
  pushBatch [0x4c501898b0313180626340c4c701898f0313200626440c4c90190c103132605a6500b4ca81699602d32e05a6600b4cc81699a02d33605a6700b4ce81699e02d33e05a6800b4d08169a202d34605a6900b4d28169a602d34e05a6a00b4d48169aa02d35605a6b00b4d68169ae02d35e05bcac0b4d80129b102536404a6cc094da0129b502536c04a6dc094dc0129b9025eb205bd680b7ad816f5c02deba05bd780b7af816f6002dec205cb8c0b4dd0129bb02537804a6f4094df0129bf02538004a704094e101315a0253860527100a4e28149c602938e0527200a4e48149ca029396053cb00a] a40_2 (by decide +kernel)
theorem a40_5 : Prefix d30 d40 t3 5 :=
  pushBatch [0x1f0e073e200e7c481cf8a0392f006a5e40d4bd01a97b0352f806a5f40d4bf01a97f03530006a6040d4c101a98303530806a6140d4c301a98703531006a6240d,0x25dc0f] a40_3 (by decide +kernel)
theorem k40 : Cert 4 0 d40 :=
  advance (by decide) (by decide) (by decide) (by decide) k30 c3 a40_5
theorem a41_1 : Prefix d31 d41 t3 1 :=
  pushBatch [0xf1d022120043c780878f8112ce022550044aa40897d811302022668044bf00797e80f31101e5be03cb3c0795600f2eb01e5c003cc0c0799a00f31201e5fc03cc740795880f2b201e45c03cc780799000f33301e67603caf80495500926e012658024cd00497e00d2fd01a622034b7c0696780d2ac01a5d6034b800698180d33401a57e02cb000595580b26f01642602c76c0593800b21401642a02c85805848804f20009e42014248024b900528a00a3b8014550028aa805093009e44003c8c014b980297400612800a5d40197e00b2fd01662202cb7c0596780b2ac0165d602cb800598180b33401612a013c9002792804f260092ec014a2c028ee80515600a12c014c6402926001097005e4e00bca00179480332600661604cb84099710132ad02655c04ca30098ab8131580262b204bca8098f700718900e1da01c3b80391800732402660c04cc1c099728132e602665404c944099178131ed02618004c7c0038c780719000e1e601ccd803] (beforeZero _ _ _) (by decide +kernel)
theorem a41_2 : Prefix d31 d41 t3 2 :=
  pushBatch [0x78981d2ba03a652074cd80e84501b15003611606bc500d78a81b2a703662c06cc280d97d01b30e03662006ccd80d90501b08c0362a206c7500d8a901b2c5035e2c053c5c0a8ea8152ea02a11a0542380a84781521202a66a06ccc00d99681b33703667206ccec0d94481524902a494054a9c0a96f0152cd02a656054cd80a92301920b0322a60648300c8eb01928803257604c998099238132690264ce04c834098eb81328802659804ca18099340131d802650e01c764038f10131e30262e604c8900993480728800e4d40649200c8ed0192bc032548064c340c95e81326b02641c04c9b40993601320f0265b804cc340996e8132a50265d204cbb40997b00721000e3d004c7a40998d0132280264da01cc340398b01930a0325f4064c380c98801933603251204c924099250132a70265bc04cb340999581333602654c04c92c099088132c50265d401c8480398f01332002666604ccec0995380733600de3005bc640b78d016f1b02de3805cbb80b] a41_1 (by decide +kernel)
theorem a41_3 : Prefix d31 d41 t3 3 :=
  pushBatch [0x4b482528504a546094bdc1278202314e04610608bc1411783022f0b04629e08c2101184282320804648a08cbdc1190502308c0462a208c750118a90232c5045e0e07bc200f8e901f1d303e10c07c21c0f84401e96a03e66a08ccc01199682333704667208ccec1178481ef0a03e11207bc2c0f4b581e96c03d2da07cbdc0f78602096e0412de083c3410787020f0f041e200825c0104b8820f11041e2408482410] a41_2 (by decide +kernel)
theorem a41_4 : Prefix d31 d41 t3 4 :=
  pushBatch [0x12ce0bcce01799d02f33b05e1020b4524168a502d2f505a6020b4c9c1699a82d33005a65a0b4cdc1699c82d33b05a16e0ac2e01585c82b1770562f00aca401585d0270bb04e17809be181385e8270be04e17e09cc8c1399202930605260e0a4b941497302932a05229608bbf81177f822f000452d008c530118c001f0c703e19007c3240f86501f0cb03e19807c3340f8a6822f01045e0408c2081178182324404630a07c3540f86b01f0d703e1b007c3640f86d01f0db03e64808cc18119838232e50465cc08cca8118c401f0e603e1ce07c3a00f87481f0ea03e1d607c3b00f] a41_3 (by decide +kernel)
theorem a41_7 : Prefix d31 d41 t3 7 :=
  pushBatch [0x1efe0cbe00187c0830f82061f060c3e10187c28313120625fc0c4c7418,0x98403a9430712880e25141c4a30389470712900e25241c4a503894b0712980d25341a4a703494f0692a00d25441a4a90389530712a80e25541a4ab0349570692b00d25641a77e03495a06ddfa0dc7441b4ad83095c0612ba0c2578184af8309600612c20c2588184b18309640612ca0c259818,0x0] a41_4 (by decide +kernel)
theorem k41 : Cert 4 1 d41 :=
  advance (by decide) (by decide) (by decide) (by decide) k31 c3 a41_7
theorem a42_1 : Prefix d32 d42 t3 1 :=
  pushBatch [0x77b81890301d20803a4140748300e90701d21003bbe00777c80eefa01d21205a4280b77b81690b00521800a4340148700290f00522000a44401489002913005df0023be40477d00914b01ddfc03bbfc0748a00c91501922c03245c0648c00c91901923403246c0648e00d28a0063b800c5500148e80091e00123e0024800349080692200e29a03bc040778100e9230192480324940649300c9270192500324a40649500c92b01a51600c774018ab00292c00125a0024b80049780693000d26201cc900798300f30701d2640324cc0649a00c93501926c0324dc0649c00c939019274033bec0149d80293c00527a0024f80049f80094000d28201a5080399200930601260e024630038c680727700e3de01c638038790071f000e31e01c64003] (beforeZero _ _ _) (by decide +kernel)
theorem a42_2 : Prefix d32 d42 t3 2 :=
  pushBatch [0x11de06a3c00d47881a8f203616e0523cc0947a0128f50251ec04a3dc0947c0128f90251f404cc900a47d8128fc0251fa04a3f80947f81290002520204a408098bf0110ce00a19e014604028688051820221b8014374028c30050e000a30e0447b8028c480518a00a1de01462c05] a42_1 (by decide +kernel)
theorem a42_3 : Prefix d32 d42 t3 3 :=
  pushBatch [0x83f82d29f05a5d00b4cb81696902b28e05651e0acc101598282b32e0561000a3bc4147790291cf0523a00a4a8014779824ef4049dea094a801296902928e05251e0a4c101498282932e05249e0949401296202532e04a5a409ca381394782730404e60a09ccb81392182920605240e0a4c881498e02932f052542094a881296d82532f049eda083db8107b78211e404244a073dc0107b8820f720423ca0848980e7b981ef7403deea07c7980f99a82933005265a0a4cdc1499c82933b05263c094c801299982533b049eec083ddc107bc0211ea042452073de4107bd020f7b0425a6084b900e85a01f0b503e16c07c8a80f99a82733004e65a09ccdc1399c82733b04d1d807a3b40f47701eef603e17a07c2f80f85f81f32303e4580bc8b41796182f1eb05e3d80bc5d81792782325004658808ccb811] a42_2 (by decide +kernel)
theorem a42_4 : Prefix d32 d42 t3 4 :=
  pushBatch [0x4cb81c76e0371cc06e5a80dca7c1b97403732e06ddba0d3b781a939834edf061dc00c48ac1883d83107c0624e60c3b841a771035275069dc60c3b901893a03107d0620fc0c49d41894f8352e806a65c0d3b94187730312d40626080c4c141899703107506a0ec0d48901a773830ee80620ee0c4514188a3031224061dd20bbba81791282f1e404644a08bbac1777602f22605e3ca08c8981147402e8e905e2e80bc798118ba02307806a0f20d48a01a776830eee0620f40c451c188a4031228061dde0bbbc01791482f1ea04645208c734178e702f2e405e5a608cb901147502e8eb05e2ea0bc8a8118ba82333806a6740d4cec1a9210312650626360c4cdc1899c83133b0620f60bc1f01793982f22b0464e608c1f41783f02f27505e4e808c9d41198202f30505e65c0bcb501199702322c06645a0ccb0c19] a42_3 (by decide +kernel)
theorem a42_7 : Prefix d32 d42 t3 7 :=
  pushBatch [0x133b08e2881149042298d84533808a674114cec228538430a808644410c2a41e85503cf64079eca0f3d981e7b383d0ab08615810c88c218b803d17107a15a0f3da01e7b483cf6a07a45810c8b4219618431eb07a3d80f45d81e92783d25007a5880f42b8208b90411e1081ed60ebdb01d85783b1e20763c60ec5cc1d8580411e708244e1042c41d85903b0b30763d00ec7a41d98d03b31207e5fc0fcc741f,0xf62091ec6124b4824,0x0] a42_4 (by decide +kernel)
theorem k42 : Cert 4 2 d42 :=
  advance (by decide) (by decide) (by decide) (by decide) k32 c3 a42_7
theorem a50_1 : Prefix d40 d50 t3 1 :=
  pushBatch [0x765800ecc001d9a003b3800767800ed0001da20021ec0043e00087d001da4003b4c0076a00087e0010fe00220000440800882001106003d500044202488504910c09221c1244402488904911409222c1244602488d04911c09223c1244802489104912409224c1244a02489504912c09225c1244c02489904913409226c1244e02489d04913c09227c124500248a104914409228c124520248a504914c09229c124540248a90491540922ac124560248ad04915c0922bc124580248b10491640922cc1245a0248b504916c0922dc1245c0248b90491740922ec1245e0248bd04917c0922fc124600028c100518400a30c014620028c500518c09231c124640248c904919409232c124660248cd04919c09233c124680248d10491a409234c1246a0248d50051ac00a35c0146c0028d90051b400bb541276b024ed7049db0093b641276d0248db0491b8092374129320248de0491be092380124708248e20491c600a390014728028e60051ce00bb6c01] (beforeZero _ _ _) (by decide +kernel)
theorem a50_2 : Prefix d40 d50 t3 2 :=
  pushBatch [0x3a880575180a8550150ac02c8100583400b0690160d402c1ac0596100b06c0120da023a9004752808ea6011d4e023aa0047548091430125840248fc049028092630120dc0241bc048380092da012480024c6004998808eaa00dd5601bab0038388072c200dd5a0bbab81775782eeb005dd620bbac81742b82e85805d0b20ba1681742d82685c04d0ba09a1781342f82707205dd660bbad01775a82eeb605dd6e0ba1801743082e86205d0c60ba1901343282686604d0ce09a1a01375c02eeb905dd740bbaec1775e02eebd05d0d20ba1a81743582e86c05d0da09a1b81343782687004d0e209c72c1783982f07405dd7c0bbafc1776002e87205d0e60ba1d01743a82e87604d0ee09a1e01343c82687a04dd820a3b0814761828ec4051d8a0a3b1814763828ec8051d920a3b2814] a50_1 (by decide +kernel)
theorem a50_3 : Prefix d40 d50 t3 3 :=
  pushBatch [0x456c0b8ae016f2d02de5c05c5740b797816f3002e42e05c8600b98f81721902a434054b400a90d81521c02a43a0548780a90f81522002a63e0548640990d0132d002643604c8700990e81321e02643e04c8800998f81315e02a2be0549340a8b001516102a2c405458c0a8b201516502a5820542600784c80f09a01e4e203cc7c0741f80c8400190820321080642180d15e0262be04c934098b00131610262c404c58c098b201316502658204ba680674d80ce9c019d3a032110068ef8151e002a51a0545a40a8b501516b02a2d80545b40a8b701533202a14203c2880785180f0a401e46203a1140642300c847019090032124068bc80f17a01e2f603cacc0799880f2af009db600a1280642580c84c01909a032138064278031df0263c004ca34098b481316a0262d604c5b0098b681316e02666404ba780674f80cea0019d420321400642880c8520190a60321500697a00d23e0064320448680896801121b0224380448740890f01121f022440044c7c08] a50_2 (by decide +kernel)
theorem a50_5 : Prefix d40 d50 t3 5 :=
  pushBatch [0x105807a0b40f41701f24e03e53c07471c0e8e401d1c903a394074bd00e74c81c82f0390600720c40e41901d24e03906606a0d00d41a81a83603506e06a0e00d7c581af8c035f1a06be380d7c781af900350721120e82241d84483c08907a1120f822,0x1e8208bd08107a1820f44041e8a083d18107a3820f48041e92083d2810] a50_3 (by decide +kernel)
theorem a50_6 : Prefix d40 d50 t3 6 :=
  pushBatch [0x24040ecb281d97883b33107664a0e4bc81c94e0392f90725960e4cc41c8e003706206e0c60dc4f01b89e8371c106e4060c44f81894d8311c106264a0dcbc81b94e0372f906e5960dccc41b96d0312400626300c4cc4189928352f206a5380d4be41a96583533106a5b40bc9001798c02f33105e3840b3a501674a82ce9605902c09a05c1640c02c8190590340b3ccc1394183313f0662800cc190198328330660650360aa0701540e82a81e05503e0aa0801541082a82205666a0d4cc01a99683533706a6720d4cec1a98f02f32005e6660bccec1793102d141059d2e0b3a601641182714205a0ce0b20901694202d2d104de740a3cec1479e02927205253a0cc70c198e20331c506638c0ccc541941282a82605504e0aa0a01541482a82a0550560acbcc15] a50_5 (by decide +kernel)
theorem a50_7 : Prefix d40 d50 t3 7 :=
  pushBatch [0x9580427c0080f821046fc207410407c2082560101f0c203e20407c5081d060f3a101e89d03ce85079d0c0f44ec1e7438407c60820ba103a201e74483d1bf079d140f41781e95803c7c7080f90101f24203e503c7cb078f980f1f341e3e703c7cf078fa00f1f441e74583c7d2020fa6041f501e3ea83ce8c078fac041f5c083ec0407d9080fb4101f6c1e3ee03c7dd078fbc0f1f7c1e3f003c7e1078fc40f1f8c1e89d01113b020fc80f1f941e3f303d1bf022560043a34207470407e7080fd00f1fa41e3f503c7eb078fd80f1fb41e3f703c7ef079d1e0f1fc0083f88107f2078fe60f3a401e3fa0107f50220be0f41801e93203c7f6020fee044abc0879e810e91079d240f3a4c1e3fc0107f9021e7c043cfc083fd0407fb080ff8101ff41e3ff03c7ff0790000f20041e40103c8030790080f20141e4030108070210100f20241e40503c80b0210180420341e40703cf2b07901e042040088528110a60210220f20481e97183c813021f220445bc0898f81081407d02a0fc1841f] a50_6 (by decide +kernel)
theorem a50_9 : Prefix d40 d50 t3 9 :=
  pushBatch [0x13320a259213c9842798a04f2d909e53413ccc8273db84c7b8098f721344e02689c84d1be098f74131eec263de04d23f09a40a13498c268b304b1670962d012c26c2284e04509d08a13c11427c229108447bd090f7c121efc24,0x115b0a62b814c57429] a50_7 (by decide +kernel)
theorem a50_10 : Prefix d40 d50 t3 10 :=
  pushBatch [0x3b90567730acee815c5682b3ba8587760b0eee161de02c3bc85877a0b0ef6161df02c3be85877e0b0efe161e002c3c0818782030f06061e100c73e84678508cf0c119e1c233c404678908cf14161e2c2c3c605878d0b0f1c161e3c2c3c8018791030f24061e4c0c3ca0547950a8f2c151e5c2a73f04679808cf32119e68233cd84679c08dcfe163a002c74085879d0b0f3c161e7c2c3d00547a10a8f441544dc2a3d18187a4030f4a061e980c3d38187a8030f52061ea80c3d58467ac08cf5a119eb8233d78467b008cf62119ec8233d98467b408cf6a119ed823] a50_9 (by decide +kernel)
theorem a50_14 : Prefix d40 d50 t3 14 :=
  pushBatch [0x3cb02e,0x12e30c4eb0181d64303ad06075b0c0eb8181d74303af06075f0c0ec0181d842f3b105e7630bcec8179d942f3b305ee7f0c1d00183a04303b385e7680bced2179da82f3b585e76c0bceda169db82d73e05a76f0b4ee0169dc42d,0x0,0x3a80647510c8ea4191d4c323aa0647550c8eac191d5c32] a50_10 (by decide +kernel)
theorem a50_16 : Prefix d40 d50 t3 16 :=
  pushBatch [0x0,0x0] a50_14 (by decide +kernel)
theorem k50 : Cert 5 0 d50 :=
  advance (by decide) (by decide) (by decide) (by decide) k40 c3 a50_16
theorem a51_1 : Prefix d41 d51 t3 1 :=
  pushBatch [0x1ccc01399c0238e80471e009cd0011c7c02390004721008e4401493002734802e6a005cd600b9b001736802e6e005cde00b9c00173880324c004e46009c9001392802726004e4e009ca00139480272a004e5600c37c0197e0032fd00662200cb7c019678032ac0065d600cb8001981803334005cd20039a800735800e6c001cda0039b800737800e70001ce20049300039600672d00ce5c019cbc0339800673100ce64019ccc0339a00673500e53001ca64038de0072f000e42c01b9c83c739878e740f1cea1e39d83c73b878e780f1cf21e39e83c39b079097011e4e023ca004794809326010e6e1e1ce03c39c87873a0f0e761e1cf03c39e87873e0f0e7e1e1d003c3a0808742010e86021d10043a2808e7b0f20b61e41703c3a30787470f237a1e1d203c3a487874a0f0e961e1d30043a680874e010e9e02484004] (beforeZero _ _ _) (by decide +kernel)
theorem a51_2 : Prefix d41 d51 t3 2 :=
  pushBatch [0xe5c031cba0646cc0c99301926002e47205c8e80b91d81723c02e64c05b9780b72f816e6002dcc205b9880b95c8171b402236a044a5c0899301129402e52a05ca580b95b8172b802e650059c600838c810e630224a8044bac08970011303022668044c980593001523902a4740548ec0a91e01532602a4c004c8e40991d01323b02647804cc98098da00f1b501e52e03cc980789580f12c01e40003cae40799300728101e50403cc000799400f25400e668019c680638d80c71c01a47a0346d83f8db87f1b80fe3721fc6e83f89687f04c05e09a0bc1381782782f05005e0a20bc1481782982f3260120a81fc1543f82b07f0570fe0b01fb9903f89702f12f05e2600bc4c41795f02f2aa05e4dc0bccb01795c8091320fe2661fc4d03f82c87f05a0fdcca1fc804178dd82f13505e26c0bc9481792982f27605e6360bcca004] a51_1 (by decide +kernel)
theorem a51_3 : Prefix d41 d51 t3 3 :=
  pushBatch [0x1c481689382d12805a6320b49741592f02b25f0565240aca4c1598c82b3350566600accb41599b82b3390566760ac7f8128ff82523804a6320949741492f02925f0525240a4a4c1498c8291fe0463fe08c8e01198c8233350526600a4cb41499b8293390526760a4c781199002333304667608c9741392f02725f04e52409ca4c1398c827040042082084108103898212980425320846f0109780211b103e36422c4a44589508b04311608822c1144538a07a7150f4e2c1eb9603d98588b2e11165c422cab44595708b28c115cb21eb9683d72d87a7170f608c20411c4082408104910209420412c40] a51_2 (by decide +kernel)
theorem a51_4 : Prefix d41 d51 t3 4 :=
  pushBatch [0xf1308657410cca42199b043316082614104be82098704131008266c104c581f98503f2fa07e61c0fcc401f99b03f335082660104cb42099b841339082676104b781b96683732b06e66c0dcb781a96683532b06a66c0d4cd41f99803f32d07e66e0fcce41f99d83f31e06a6400d4ccc1a99d83503a07a0760f40f01e81e83d03e07a5f00f496c1992e0332c80665f00cc96c1792e02f2c805e5f00bca84199510332db06665e0cca1c0e8ec8092a105e5440bcb6c1799782ee5701262c0f4c281e97d03d30e07a6200f4cd81e96f0332cd0666560cccd81996f02f2cd05e6560bccd81798f0333200666660cccec1997b01d21001263c0bcc801799982f33b05e650024c581d98503b2fa07661c0ecc401d99b03b1ae06235e0c46c01881f8312be0625540c49b81899603128003662c0e4c281c97d03930e0726200e4cd81c] a51_3 (by decide +kernel)
theorem a51_5 : Prefix d41 d51 t3 5 :=
  pushBatch [0x81c84d30f09a642134cd02696704b2a809655212cbec2598104b33409659c124aa0249548492fb092604124cd02499a84933009265a124cdc2499c84933b0925f8184bf4309888612df0c259e184ab0309758472e008e60611ccd02395f84f2c009e55613c9bc2790984f1db09e4e01148502290a84521608a12208bc801179082309204651408c770118aa0231550465f813cbf42798884f2df09e59e13cab0279758452e008a606114cd02284a822f24045e4a08bc98119458231dd0462ac08c2581198588d2e111a5c4234ab44695708d28c11a2ae1f45603e8ac87cf2a0fa648234c184698388d2e511a5cc234ca84692887d22f0fa3da1f43003e] a51_4 (by decide +kernel)
theorem a51_6 : Prefix d41 d51 t3 6 :=
  pushBatch [0x4cd02f93f85d2b60ba658174c3c2e99085d3340ba61e16cc842d99a05b3380b667416ccec2d95f8572c00ae556159c3c283880507110a206c1440dc2881c050e5417dcaa2fb9585f] a51_5 (by decide +kernel)
theorem a51_7 : Prefix d41 d51 t3 7 :=
  pushBatch [0x4cd03593f8692b60d26581a4c3c349908693340d261e19cc843399a0672d80c65ce18ccb03197d8633020c666818cce03399d06733b0ce48418c9943198d8633370c667218ccec3197d8613020c2668184cb02399a0472fc0ca5fa194c443295f8592c00b25561649bc299098531db0a64e014c8502990a8532980525320a46f014978023216045ca40a394c1438702912604665e08cbf02c97e8593110b25be14cb3c299560532eb0a65c014cc0c2995f0292aa0524dc0a4cb01199a0232520524a60a49d81498d82333b046616254b844a9710952ad10e55c21ca30438ab88715810e2b221cc904a98309530712a5ca21cb984399508725110e45e21c7b443] a51_6 (by decide +kernel)
theorem a51_9 : Prefix d41 d51 t3 9 :=
  pushBatch [0x4cec3a8a20732410e66361ccce03999d07333b0e65f81c4bf4389888712df0da59e1b4ab03697586d2e00da6061b4c483797f06f31d0de24816c4942d8fe85b3120b65fc16cc742d,0xf1d0ee1201dcb383b] a51_7 (by decide +kernel)
theorem a51_10 : Prefix d41 d51 t3 10 :=
  pushBatch [0x2676274ce04d99d09b33b136066264a444c9938992f511e60223cc9c4799c09933a132676264cdc4799c88f33b11e67025cce84b99d89733711a672234cec4697a88930111264e224c9c3e99b889339112676224cec3e99c09533a12a676254bd44398088732710e66e21cce44399d88725a1265d824ccbc4999108b31c11665e22caec4293308524710a4d21ec99c429068851d710a5101ecb304094308126810267024cce84999d89333711667222ccec4595e88526b10a41c2149b43d93608520f10a5b8214c343d96e8812a51025d22048dc488fe0912c7120e16209c304138688303410606a20cbbc41] a51_9 (by decide +kernel)
theorem a51_11 : Prefix d41 d51 t3 11 :=
  pushBatch [0x99b0b12ba15e6522bccd85795d0ad32915a66c2b4c38549880a93361525742acca45599b0ab33815a6742b4cec5699b8a93391526762a3c585178b8a31d51465d427c234508470a108f1426702acce85599d8aae51142064284c30509230bd20b17a2a62f4830538eb0a728814e576224998449238892690fa4ce21c834438eb8872cc11250c2249a0448ec07d1e210e3c621c5cc439350bd24817a3b42f4af0539520a730d14e57a2249ac4490708926d0fa4d821c83c4396e0872dd11254a224ba44497687d1e810e3d221cc684398b0bd30a17a5f42f4c38539880a733614e512224924449250892a70fa5bc21cb34439958872a61124962248444496287d31e10e64021cccc43] a51_10 (by decide +kernel)
theorem a51_12 : Prefix d41 d51 t3 12 :=
  pushBatch [0x24b22ecbb85d8d58ba70216a3582d1c0c5a8d68b51fb1762422d49645a8fd0b52ee16a5202e9c105a8178b470516a0602d44705a9750b501e14a03e2939085a9090b5020149c86294ca85d3830b4e5016a0422d49dc5a8110b52a716a3582946b4529948b533616a4b2294bb8528fc0b902316623a2cc090598fc0b2e4416604a2cb9141c723038e4716604c2cc4741c8fc03902716623c2cb9201c7248392870723b20e40a0598a60b2707070e100e49a41c9440391f91720522cc47c598150b31f9165c942cc0ac59725838e4c071c9a2cc0b05988f8391f90722402cc6f459727038e4f0725ec0e48401c8168b3244164e120e1c281c93683930d0725dc2e44845992c8b31fa1665dc2cc0b8598d58b31ac07235a0e4488598fd8b32590725dc0e448c599480b302f0720600e4ba81c90903927e1666542cb9401c93b8392a707266c0e40c45b] a51_11 (by decide +kernel)
theorem a51_15 : Prefix d41 d51 t3 15 :=
  pushBatch [0x4cac6499b0c92a718e66c31cb146399d8c724618a4162fc54c5f9060bf1d617e4d43149205f8ed0bf2bc17e5482f9c0461,0x4ccc6a99d8d508a1a62a033422c6678a0ccf1519a62c34cc286697d0cd30e19a620334828688460cb1511963a832c5486599a8cf11a18e23631ccd463,0x0] a51_12 (by decide +kernel)
theorem a51_16 : Prefix d41 d51 t3 16 :=
  pushBatch [0x25ee39ca14729518e52f71ca50a38ca8c7197b8e32081be48a37cbdc6f9428e12a31c25ee384ce07199d0e333b1c666e37cce46f99d8def071b5e1036c7486d8e98d70861b210e3642206c99c0e133a1c26763839446c8190d930c1b1c823a1bec7437e0e8f0d1b9e1c373c3c6e88c05501b0a8dfa154a282a8ee0551540aa29e3a4210748428e8f111b9e243748246e88c85501c0a8dfc154a2c2a8ee8551560aa03a301bfc603800c132418260c304c1c60] a51_15 (by decide +kernel)
theorem a51_19 : Prefix d41 d51 t3 19 :=
  pushBatch [0x1be875,0x13331f26763e3c107b8a70f10831e1e0a3c3c18788a78f70841e210a3c4820789228f120a1ea2963b453476,0x0] a51_16 (by decide +kernel)
theorem a51_20 : Prefix d41 d51 t3 20 :=
  pushBatch [0x4c8c8193e10127d202646404ce08099d10133b20246c3f49ec7e9918fd27c1fe4fa3fcc8c7f80a105015209c7c4142e87d85d8fb0bc1f666a414cc0829969052e51f65cc3ecca87d80b0ef0171ddc7e3bc0607780c8eee401de3543bc45c7780d0ef1aa19622e32c06865] a51_19 (by decide +kernel)
theorem a51_22 : Prefix d41 d51 t3 22 :=
  pushBatch [0x95a90d32a21a64e4338e48391a906e3a20e35241ccec8688a9072b520e4fc41cca88399510b11520a56a4149f88299510529120a64e4148d47d8d48fb33a20a676414ad47d9950fb2582120263cb8ec3737b86f1161e5c781b9be03792c0f2e3d0dcdf21bc96067,0x0] a51_20 (by decide +kernel)
theorem a51_26 : Prefix d41 d51 t3 26 :=
  pushBatch [0x99991933b23210245c524898a51132f522660244ccd48a99a9110b821e17243c5dc878bc10f14b1f0dd63c1bb0783768f06ee1e229a3e1bbc783780f06f11e0de43c4c907c3798f06f41e0dea3c1bd878,0x0,0x0,0x0] a51_22 (by decide +kernel)
theorem a51_29 : Prefix d41 d51 t3 29 :=
  pushBatch [0xefc244db4489b6c8f36e11e6dd24a422489b788f36f91e6e023dc7047c0808e3709206e2240dc6491b90903729206e6249dfa4847449037391a6e8234dd2469ba88d,0x71a924e36249c6e494744923691246d3248da84938d09036a9206d6248dae481b609036c92517d24a0244938d49071b121308249c6e48474490,0x3671266cf24cda0499b4493] a51_26 (by decide +kernel)
theorem a51_30 : Prefix d41 d51 t3 30 :=
  pushBatch [0x0] a51_29 (by decide +kernel)
theorem k51 : Cert 5 1 d51 :=
  advance (by decide) (by decide) (by decide) (by decide) k41 c3 a51_30
theorem a52_1 : Prefix d42 d52 t3 1 :=
  pushBatch [0xd380c9a741034f02069f041c620838c8107198206a0080d42101a88203518406a4080d4a1038c414719028e33050d4c011a9c023540046a9008d54011aac0295f8212c0042556081ab00f35681e6ae03cd5e079ac00f35881e6b2074d660e9ad01d35a83a6b6074d6e0eca600294c8051bc008d70009ae40197e0212fd042622081ae80f35d81e6bc03cd7a079af80f35f81e6c0074d820e9b081d36183a6c4074d8a0ecaf80295500526e008d8c009b1c019858412e10825c4104ab41d95703b28c0762ae0ec5601d8ac83a6c8020d92041b280899204130608260e104b941d97303b32a0764a20ec8bc1d8f683a6cb020d98041b3408] (beforeZero _ _ _) (by decide +kernel)
theorem a52_3 : Prefix d42 d52 t3 3 :=
  pushBatch [0x24ec0e4c6c1c99d83933b06cd240d49d81a92083531b06a6740d4cec1a349868694098d2a134c481634b02a697054d300a9a641534d02a69b056248094a600694c80ce2d00dc5c01cc481295f00d2aa019c5e01b8c00398584b32408e4a405c94c0b,0x12be03a12203ca2807791000f2301212a03ca2c079260010970123dc0647c00c] a52_1 (by decide +kernel)
theorem a52_4 : Prefix d42 d52 t3 4 :=
  pushBatch [0x132b0ce66c19ccd83296b86332b0c665218ccd83133d04533b0ca62618cccc3199d06333b0c6652184cd8309958553360a8cf60519f00a33e84467e028cfe0549182e90585b1530b641816c7582d95d83f26607e48e0ec9a41d34003c68107a5980fca181f93403b1d807650e049a080834183c684078d0a0449a82e92405b1da0b657816ca902d95e83f26b07e41c0ec9b41d34303c68707a5ba0fca941f97483b2ed0765ec049a200834483c68a078d16044c582e98505b2fa0b661c16cc402d94483f24907e4940eca9c1d34603c68d07a54c0fc92c1f90883b2c50765d4049a380834783c690078d22044c582c78c856f1a0ade3615bc702b] a52_3 (by decide +kernel)
theorem a52_6 : Prefix d42 d52 t3 6 :=
  pushBatch [0x20641acc303599386b3200d66661accec359900693330d26761a444c2880884ce2c09a228134a982892584d21109a58a1319e02733c84f2bb0924ce124b30238498171d802e57a1249b02496e84731902e5da05ca242496f0492a608e22805cb140b,0x9438191d90324d2064a200c97b0192100324da064c340c97501921203254e064cd80c] a52_4 (by decide +kernel)
theorem a52_7 : Prefix d42 d52 t3 7 :=
  pushBatch [0x32c0726590e5c561d99681132d82265c044cba0899782f32f876660044cc2089988113318226640e9c561d19940533300a667084cd01099a42f33504266b085c821c99b03833687066e0e0cde1c44601180d82328a0463b80899c0058a78726710e0ce41c19cc3833a07111904603808ca2c118ee82267501603a1799d82133b8433240be3de10c63821] a52_6 (by decide +kernel)
theorem a52_10 : Prefix d42 d52 t3 10 :=
  pushBatch [0x32707864f0f0ca01e19443c3290786530f22261b4a983632a02665504ccac09995c13,0x0,0x31b830638060c720c18e83731d86e63c0dcc7a1e98f80d31f81a640034c821499081732182e64405cc8a1e19183c3238791800de5140c43400d8c082e6480f0c921e19283c8c286f28b0621bc06c6181732587864c0f0c9a1e46203777d8312300363140bc7bc29] a52_7 (by decide +kernel)
theorem a52_14 : Prefix d42 d52 t3 14 :=
  pushBatch [0x0,0x0,0x0,0x0] a52_10 (by decide +kernel)
theorem a52_15 : Prefix d42 d52 t3 15 :=
  pushBatch [0x18944531308a6271165c822c0284480588900c11239a2247384497208900a10e01621c030438e68871ce10e5c821c038418078830101065c820c0284280588500c10a39a214738429720852d210a51c214a3c4298208530510a65c2138a043714886e2a10e34e21c6a0439768872dd10654a20cba44197688300e0fe01e1fc0403f97207f2af0f8c502318a44631508c62b119c4a2338984671388d111119c502138a4427150851a710a350214bb44231608c62d118c5c2318bc4685a08f0b511e16c23c8a84799a88533010a65a214cdc4299c88533b108c602318c44688908d317119ef823bdf4477bf08f27411cc644798cc8f80691e63423cc6a4798d88f80708100f102020204b9040] a52_14 (by decide +kernel)
theorem a52_16 : Prefix d42 d52 t3 16 :=
  pushBatch [0x26462bc9f05693e8ad32315a6702b4ce85699d8ad2361464f628cc8c5193e0ab27d1566462ac8d84f93d89f32313e66e27cce44f99d89f32312a4f82a49f4549918a92361424f6284c8c5099c0a933a1526762a4cdc5099c8a133b140c2c29985c538d30a6e23139c482746984e99109d31c13a65e2746984971189ae2413634c26c6984699788c61812cc322598684b30d88ee2512dc4c25b89c4b88888f27c14e4fa29cc8c5391b09d27b13a646274cdc4e99c89d33b13a64624c8d84d93d89b323136646234cec468b809717112e15a25c9d04792789725012e58825ccb84793e0a527d14a6462918704c30e89861e130c3e48988091310922622184c463098906198f0c332018666630cc8c48] a52_15 (by decide +kernel)
theorem a52_17 : Prefix d42 d52 t3 17 :=
  pushBatch [0x9698c0e1d17dc3c2fcb4c5f94f8bf2e817e65c2fc01c5d8040bb2d3175c3a2f38785e9698bd00716e0102dcb4c5b9820b730516e65c2dcb4c593058f060c1e0c1a3c401c5c8040b92d31725a43c4a38789478f130417260a2e4cb85c3070bc60f17a2202f38845b7110b711016e66e2dcce45b99d8b7110165c3e2d38805a8048b46101e0c223c1848787108b8e221722202e4cd4789980f132d1e266e2e4ce45c99d8b8613248c2849185492] a52_16 (by decide +kernel)
theorem a52_18 : Prefix d42 d52 t3 18 :=
  pushBatch [0x265c35ca7c6a9740d532e1aa53e34cba0699970d26071a2008344a80688e78cb1d019654032c73c638e80c72a018e53e344ba0689970d130419660a32ccb8659820c730518e65c31ca7c679740cf32e19e608324c14649970c925a1a25d8344cbc689910cb31c19665e32cc886398e0c732f18cc10311824623050c51e416244a20386c6270e0c511118a3ca2c48984070d8c2e1c18622230c7984899c0d133a1a2676344cdc6599c8cb33b19666e31cce46399d8c71cf18a3a0314a80628f50b1229102608314c14629970c52d31625c8204c10619828c332e186454244ce06799d0cf33b19e66e324ce46499d8c900518600c30cc5c6177b09133718667230ccec6199189129f19a5d0334cb866] a52_17 (by decide +kernel)
theorem a52_19 : Prefix d42 d52 t3 19 :=
  pushBatch [0x4cec7699c0eb33a1d66763acce07499d0e933b1d200639cb587398b8e70051c200c384c5c707798daef41b5dea36cce07399d0e733b1ce66e384ce47099d8e124f1b64a036cb106d9690f528e1ea51e3d4c10779828ef32e1de670394ce87299d8e53371be67237ccec6f9508d92a21b25b63617f45b2ff0b6e1a16cbfe2cca845b9510b72db16cc002ccce07199d0e333b1c4c022e18085c3018b8604170c0a2e18185c99a8f33301e665a3cccdc6e99c8dd33b1ba6244acbf89598e92b2b12425644848b890] a52_18 (by decide +kernel)
theorem a52_20 : Prefix d42 d52 t3 20 :=
  pushBatch [0x2666424cec8499d9073131fa6663f4ce87e99d8fd31720a0043ec4487d96b0fb3171f65ac3d4c5c7a8890ef3171de676414c4c7d9998fb33a1f66763ecce87a99d8f53331de6763bcb48819470f928f1f26083e4c147c997900e181ee5b63dcbb07b9978f72ec1e665e3ccb6c6e9978dc5fc1e1c323c38685c70c8b92ec1e265e3c4b6c5c9978b933b2026263dcccc7b99d0f733b1ee6743cccec799998dd33b1ba5ac3c4c5c788890b93171726743c4cec789998b933b17266a3fcc489797f12731d24e56249cac893] a52_19 (by decide +kernel)
theorem a52_23 : Prefix d42 d52 t3 23 :=
  pushBatch [0x1333232676464cec8b98990f33321e67443ccec878401152d222a48644c8188590390b32221663842ccd488,0x12c423a65c474b488d840116ef121dde443c73c878e810f2d222e51c43ca3c8798210f30521e48645c8188790390f32221e63843ccd48b99810f32d21e66e43cce487,0x0] a52_20 (by decide +kernel)
theorem a52_24 : Prefix d42 d52 t3 24 :=
  pushBatch [0x4cb89a96a1331cc25a5a84b4cb89997412d32e25a5404c40109595012a5fa251c2e4a385c908021292a0252540484cb89897412b32e2563984a4b509496a1212e825265c4a4cb89099712f1cc24e5a849cba09399712732f2625d84accbc952fd92912625224c484bb09499792932f241dd2493ba892775924eec24a6764c4ce89599d92b2412526364a4c6c9099d12933b252676483bbc927781251cd24a39c494cec9792092731b24e67449ccec93] a52_23 (by decide +kernel)
theorem a52_25 : Prefix d42 d52 t3 25 :=
  pushBatch [0x99d95733b2aa67452cceca599d952e162a0bde523858a476f942ee02864564e41ec9e83e13d2c52a2002524b14a4771942ee42864e84e41f49e83f13d33b2a2674524ceca4772942ee62865a84e4c109e98293d32f29e5d851ccbca3773940ee82820ee4dc5149d8a313a5f0250be24a17c8902f99285f42523b0484514948a312922424267653cce8a399d946eed281ddc5041e89b8a393b148274bea4a17d8942fb9211a72523504a4bb4908a3929148252450484ceca692113f26527cbf04997e4938ea12715224e66e49cce493] a52_24 (by decide +kernel)
theorem a52_26 : Prefix d42 d52 t3 26 :=
  pushBatch [0x3ff4ae7ff15d1a52ba586573ffcad91115b22b2b4bc2511788a293995afff28a444514000ad91195b2742b4bc6511790a293a95b00028a446514694ad96195b2d42b5ffa513ff8a299715b1a528a58651383cad8f095b0772b4bca511798a291215ae0f28a3c2513840ac2f38cce1019a3c8334894667089585e8199c22334794669130cce122b0bd2333848668f30cd174199c2656c89cad83d15a5ea288bd65148a0ad709945227289c285617b06670a0cd1ea19a452334034ac2f68cd00d19a5a6334b906670a9585ee199c2a3348a8668ba8cd2342b663a56cc6cad88714510f28a67656c8d0a298e9452222b1ffe334888669158cd27319a446564000669118cd27419a4ea334b0cac8d28cd2c319a5a8334cb866] a52_25 (by decide +kernel)
theorem a52_29 : Prefix d42 d52 t3 29 :=
  pushBatch [0x93296331b2c667258ccecb183a95f0762be0f057c1e4af,0x1db8594730b276e962ede2c5dc258bb88b194f9632e82c60ea58c1d8b183c1630792c667058cce8b1,0x0] a52_26 (by decide +kernel)
theorem a52_30 : Prefix d42 d52 t3 30 :=
  pushBatch [0x4c68be99d97d2572ea6345d4c68bd2e99792e92f26345e4c68bb2ea16e5d52ddc1a5bb838b72eb1665d72d4bb05a9764852ed10a5db214bb8429774852ef10a5df3121625cc2c8b999c1892fe2e663a5c9780af] a52_29 (by decide +kernel)
theorem a52_31 : Prefix d42 d52 t3 31 :=
  pushBatch [0x96218733b30cb7c60cb10c19621845bf31cb805c1704b88549810aa300b845a170cb62e216d07f31cb8a5c1718b88b8181171300b8e5a1720b62e496d07f3163d65fc7b0bf92d18f1723023c2603834b87071710af2d23c45b478cb62e510c5cb218b984317348699c18f1e730244e604908b89329710b32d23d05b47a4b62e710c5cf218ba04317448699c18b2fe2fe63a5f9748b0] a52_30 (by decide +kernel)
theorem a52_35 : Prefix d42 d52 t3 35 :=
  pushBatch [0x221c63443cc691a18d31d319c166247f4c48931885b72e4b705cccbcc47059731fd2e4b724416e8882dd91123431263a624c6cc488717310f2e66766248d0b998e9725bc220b7a44383088,0x0,0x7fe992ffe32634a64cb0cc9,0x8a219524132a14e64c2a0c98559930ac32645864c8b4c985719117232216064479cc8] a52_31 (by decide +kernel)
theorem a52_37 : Prefix d42 d52 t3 37 :=
  pushBatch [0x0,0x0] a52_35 (by decide +kernel)
theorem k52 : Cert 5 2 d52 :=
  advance (by decide) (by decide) (by decide) (by decide) k42 c3 a52_37
theorem a60_1 : Prefix d50 d60 t3 1 :=
  pushBatch [0x1d9600bb3000766800ece001d9e003b4000768800ed2001da6003b5000] (beforeZero _ _ _) (by decide +kernel)
theorem a60_2 : Prefix d50 d60 t3 2 :=
  pushBatch [0x702010e05020aec0415dc08703010578020af20415e8082bd81123e021fe803bfd4077fb00eff701dff003bfe4077fd00effb01dff803c8f8072be00e57d01cafc0395fc072c000e58101cb0403960c072c200ee0801cb0a039618072c380e58801cb12039628072c580e58c01cb1a03b824072c700858f010b20021644042c900859301cb28039654072cb00e59701cb30039664072cd00ee0701e49c03966c042ce00859d010b3c02167c047fa00cff5019fec033fdc067fc00cff9019ff4033fec067fe00d23e018b40019684032d10065a300e47c019690032d28065a600cb4e01b820032d40065a900cb540196ac037048065ac009e9e01bd40037a8806f5200e49c0196b4027fa00aff5015fec02bfdc057fc00aff9015ff402bfec057fe00b23e014b5c0296bc052d800a5b1014b640296cc052da00a5b5014b6c02b82805] a60_1 (by decide +kernel)
theorem a60_3 : Prefix d50 d60 t3 3 :=
  pushBatch [0x1bf20637e80c2a9818554031bf60615540c2ab018557030ab0064abc0c6fe016dfd02dfe605b7f80b6ff816e0002dc0205b8080b7018172af02e43205c8680b96801721b02e43805c8740b90f01721f02e44005cc7c0b2ac81655a02cab60595700b2ae81655e02cabe0595800b2b081656202e13004c2640984d01327102663e04c5780b8af81724d02e2c005c5840b8b101716302e2c805c5940b960816563024ac8049594092b30132af024ace0595a00b2b481656a02cad60595b00b2b681656e02cade0595c00b8508130a202614604c290099188131790262f404c5ec099598133310263be05c7800b94681716902e2d405c5ac0b8b601716d02e2dc05ccc80b2b8812572024ae60495d0092ba812eaa025d5604bab0098388132c2025bf80537f40a7f9814dfe029bfe0538000a700814e02029c06054abc0a] a60_2 (by decide +kernel)
theorem a60_4 : Prefix d50 d60 t3 4 :=
  pushBatch [0x29e01c53d038a7c074b080e90201b0680360d206c1a80d83581b2c2034a7e5c1500b82a09705422e0a865c1510b82a29705462e0a8e5c1520b82a497054a2e1d5a3e3ab87c7578f8eb01f1d623e3ac87c2a58e254c1c4a9a389538718390f8eb31f1d683e3ad47c75b0f8eb71f1e9638bd30717a68e2f4e1c5d703e3ae47c75d0f8ebb1f1d783e3af47c2a78e25501c4aa2389548718e58f90731f20e83e3af87c75f8f8ec01f1eaa38bd58717ab8e2f581c5d82313b08627618c4ec4189d8a313b18627638beec817dd922fbb285f] a60_3 (by decide +kernel)
theorem a60_6 : Prefix d50 d60 t3 6 :=
  pushBatch [0x133104a21a08bfc8119598232ca0465e208ccc41183602106d041d48083a940f75301eea703dd5007baa40f8a181e5392e8a745d14ecba,0xea204dd4609c81013] a60_4 (by decide +kernel)
theorem a60_7 : Prefix d50 d60 t3 7 :=
  pushBatch [0x291040523080a48104bd02094f03f1c707e3900fc7241f8e503f2f407e66a0fccc01f99683f33707e6720fccec1f8fb8371a406e4ac0dcbd01b94f03d1c707a3900f47241e8e503d2f407a3ee0cc6901992b0332f406666a0f4cc01e99683d33707a6720f4cec1e98f0333200666660cccec1929282e52605ca4e0bb7dc1794f03b1c70763900ec7241d8e503b2f4074a500b14a41629502c52b059d340b3a6c1674e02ce9d058a5804ca781c8e38391c80723920e47281c97a0391f70623480c49581897a03131e0626400c4ccc1899d8312f40523ee0b46901692b02d2f4059ea604cc781699002d33305a6760b4b080929682a52e054a5e0ab7e0152980545310a8a641514cc2a29a0545350a9d3c0d3a7c1a750034ea106a624154bf82a98e8552b10aa5641548b82a29b034537068a700d3fc41a] a60_6 (by decide +kernel)
theorem a60_8 : Prefix d50 d60 t3 8 :=
  pushBatch [0x2404144b28289788513310a264a13cbc82794e04f2f909e59613ccc42799284d2f209a538134be42696584d33109a5b41249002498c0493310924321a48683496806921b0d24381a48743490f05321f0a644014cc7c2999284b2f209653812cbe42596584b33109647e19c8143393186706e0ce0de19c1c03399a84b33009665a12ccdc2599c84b33b09662419cbf83398e8672b10ce56419c8b833] a60_7 (by decide +kernel)
theorem a60_9 : Prefix d50 d60 t3 9 :=
  pushBatch [0x131f0c9bdc18b7bc3193886310a0c621618cc7c3188506110b0c263e1837c02d6f885b2710b642e16c8602d98f85b10a0be21617cc7c2f6f8058df10b24e216485c2c90c05931f0b1fda183fb830960860df20b5be616c4302d7f785aff00b658216c85c2b90c05731f0aca30113a2c2290b8552180aa63e1514641a746034fed0bdfdc17cb042f6f9058df30b2218163fbc2c7f80592c10b1fde153fc02a96085451a068a360d4b643094d0613320c24aa16cb182d98a05b2330b661216ccc82d6fa056df50ae46215947022747844df40a9bea1548c42a28e834e9006a5f215cb2c2b998856df608a4c8114abc0a97c8552cb0aa6621514781a7498352d90be53417ccc82f92a8592c60b26281648cc2c9848593320b2466154c242a99905451f068a400d4cdc2a99c85533b0a8a420d3fc41a] a60_8 (by decide +kernel)
theorem a60_10 : Prefix d50 d60 t3 10 :=
  pushBatch [0x26641e4b243b9308773140ee5b21dca683b9990772d90ea5341d4cc83a92a86f2c60de6281bc8cc3798486f3320de2701cc4e4398df0733380ea6741d4cec3a92106f2650de6361bccdc3799c86f33b0de4661a4c24349990693140a666414c8fc399028732630e65b21c4a68389990712550d658c1acc503591986b3090d66641ac8cc339848673320ce66e19cce43399d8665152a8a2c55145caa] a60_9 (by decide +kernel)
theorem a60_12 : Prefix d50 d60 t3 12 :=
  pushBatch [0x9990832c91024c2204c504096c88129a1026642044e03f89c87f1be0fca1e1e94403d28887a5120f4a261e94503d91f87f2050fe4c61fc1b83d83787b0700f65b41ec9003d98c07b1df0fa3c01f4a343e,0x115b10a2b821457442] a60_10 (by decide +kernel)
theorem a60_14 : Prefix d50 d60 t3 14 :=
  pushBatch [0x4acc4888688eff211e56623cce04799d08f33b11c9f42293ec4527e08a4fd3049fc6093fcc188688cff211a566231400442808885021123ee2246904492b088dea10ca065e9410bd28297adeb2e4a0c5c941cb96f6132508264a124c9428b928597250c2e63964cc1cc9983a132ded25ca1a4b943897,0x37a44a] a60_12 (by decide +kernel)
theorem a60_18 : Prefix d50 d60 t3 18 :=
  pushBatch [0x1c0e2749384e94f09a4f51309ec2613dc4c27c0984f9325d3225ccd44b,0x0,0x27889e4f213c9e62793d04f,0x0] a60_14 (by decide +kernel)
theorem a60_19 : Prefix d50 d60 t3 19 :=
  pushBatch [0x2688aa4d21549a62ac7785526a0a84d51509ac2a135c5426c0a84d915240829c1a0538348a706a14e0d629cb085326d0a24db1449b8289374517f60a64de14c9be299380532708a71de14c9c428938c512720a2de81449ca291398522738a44e81489d22913a8529418a513f14a280294190528328a50661489d62913b0522768a44ee1489de2913c05294e8a51c314a388294714528e30a5315149daa53bb58a776b94eed829ddb253bb68a7] a60_18 (by decide +kernel)
theorem a60_20 : Prefix d50 d60 t3 20 :=
  pushBatch [0x12945b2530b64a716e5a22dc4205a6f18b4de4169fd62d44245a9688b5108165bc62cb790597f58b31091665a22c92a0582548b04aa1609562c37945c2560b84ad17095c2e12bc5c8500b93351666602cccb45999b8b33391666762c92c0582588b04b2161bcc2c42785784f8af22115e5a22b92cc5625a0ba4b517496c2e92dc5d9928b92f21725382e4be45c9658b93311724062ec4f85d94d8bb1c11749703312e46625d0cc4bb199bce3092f06125e8c24be18497e309300612608464c208c986119310232628bc4c617898e2f13205e94e8c31c318638830c714618e30c33151849922f13285e2658bc4cc17899a119338232678464d008e2cc54459ca88b415109b2a2138544274a8] a60_19 (by decide +kernel)
theorem a60_21 : Prefix d50 d60 t3 21 :=
  pushBatch [0x49c8657f50c8de21924e4324b28649788c9331191bc2319290638388c6fea18dbc431c9c863] a60_20 (by decide +kernel)
theorem a60_22 : Prefix d50 d60 t3 22 :=
  pushBatch [0x12f31c24f437c6846f9798df1f61be20a37cbfc6f8d10d51061aa5e6354b246f9308df3141be34435c4186b9798d71071b2346364bfc6c9798bb27a1ba342374bcc6e2450d248b1a491834cce06f99d0df33b1be3443644186c9798d91071ae34635cbfc6b97f8bb2551aa58c354c506a98a0bb33b17491a349238692478d249019a3ec3744146e97f8dc4911a492434924c699018d313e1a653634b77c6624a0d04951a092c3449e86d8d08db2f31b634433c418679798cf10719e34633cbfc6724b84325519e58c33cc50679798a12ff1789301b12643624d06d33719e67233ccec679798bd2ff1409361092703624e86c49e0d893e561280ac2509584a22b0946563780ac] a60_21 (by decide +kernel)
theorem a60_23 : Prefix d50 d60 t3 23 :=
  pushBatch [0x12841e62043c3fa4789420f13381e26743c4cec786ee8ecdde1da5083b4408777f48ef2841ddbba39b778739420e71032389064712108e99c0ef33a1de6763bccdc7399c8e733b1cdc3e393880728048e532523a5e4474a708e88211a48523490c46921c742440e84891d266a46ccc08d99691b1c51d238c3a4c5474] a60_22 (by decide +kernel)
theorem a60_24 : Prefix d50 d60 t3 24 :=
  pushBatch [0x133b20e670414ce88299d9044792048f44091ec818019012d620262e4040147d8030fb3171f6670404ce88099d9013371f66723eccec7d99c0ff33a1fe6763fc80c7389f0e729b1ce5b439c9007398c0e728323e27e47c5008f7f40fc47c1f9bb83f11f47423f0e847f1d09003a1204742410e929d2323864647108c] a60_23 (by decide +kernel)
theorem a60_25 : Prefix d50 d60 t3 25 :=
  pushBatch [0x133122e594454bc48a9989152ca2265e244ccc4899651112f1222662444be48696590d3312188e04211c4842391092ca21e5e243ccc48799292d2f225a5384b4be48596590b3312148e63d91d07b23a8f71c21d5d283aba547574b0e2f341e9e6a3d3cd87a94192113f2422804841907a8328f50661ea66a4b4cc09699692d33721667242ccec8523b0f64771ec8f03dc988758a08eae971d5d3038bcdc7a79c0f4f391ea5b43049006098c0c127217e53a48470c908e21211c51ea38c3d4c547a] a60_24 (by decide +kernel)
theorem a60_27 : Prefix d50 d60 t3 27 :=
  pushBatch [0x23ea4acc549598a92927923a3ea474b548e98a91d317255bb248b76891880922ddb2466764ac9e4918fa9232d524662a48ccec9496a91f31523e5ac474c5c8e99d11d33b239fce49cc549293c91b1f52365aa46cc548d96a9193152325ac46cc5c8d6ed0e8ddb1d267446ccec8d8fa8e93151d2674464cec8c,0x133327a6764f4c949b] a60_25 (by decide +kernel)
theorem a60_30 : Prefix d50 d60 t3 30 :=
  pushBatch [0x1318292662524cc4a37f31413182825e2504cc4a08e014506227e0c64fc4f09f89e93f32528664a4e4cd49c,0x131829a662534c94a58e01470622820c65044f0a089e94132528e5e4504a70a097c9412cb28264a4eccd49d,0x0] a60_27 (by decide +kernel)
theorem a60_31 : Prefix d50 d60 t3 31 :=
  pushBatch [0x971968dd52ce33e583754b09719672782c25c6584704b36eb1611c12c1d06573a10ae89d152e852b9d0c5744eca99989672f12c2662583a20ae74495d1bf2a5d14574178ae9581532e32ca4f057cb8caf23195a4642b48ca569198ad6eb95a4672b48d05691a4ad9719633082ca34057cc20af23515a46b2b48d85691b4ad6ec15a46e2b5fd656c424ad82f9570602ae4c853ba44aa7491553082c48de5547d0aa] a60_30 (by decide +kernel)
theorem a60_32 : Prefix d50 d60 t3 32 :=
  pushBatch [0x6e896add22d5ba65ac184b51fc16a3f92d47f45a8fec2e1fe05c3fd2d47fc170ffc2e20016a4012d48045ab7442e6e905c4032d5ba61741842e20216a4052d480c5a901c2e20405c4092d481417102c2e20616a40d0b881c17103c2e20805c4112d482417104c2e20a05c4150b882c5a905cb520c16a4190b883417106cb520e05c41d0b883c5a907c2e21005c4210b884417108cb521205c4250b884c17109c2e21416a4292d48545a90ac2e21605c42d2d485c1710bc2e21816a4310b88641710cc2e21a05c4352d486c1710dc2e21c05c4390b9ba85a90e82e21d85c43c0b887a173fcc2e21f05c43f2d48801711042e22105c4430b88881711142e22316a4472d48905a91242e22505c44b2d48981711342e22716a44f0b88a01711442e22905c4532d48a81711542e22b05c4570b9cf85a91602e22c85c45a0b88b61711702e22e85c45e2d48be1711802e23085c4620b9e62174b402e] a60_31 (by decide +kernel)
theorem a60_35 : Prefix d50 d60 t3 35 :=
  pushBatch [0x7de5b8fc0b71f896e3f22dc7e65b8fd0b76e796e3f52ddba05b8fd8b71fb96f2782ddd1a5b3a38b6,0x0,0x9109793322f07d65dc884bb1f617731a2ec7da4d0fb89a] a60_32 (by decide +kernel)
theorem a60_36 : Prefix d50 d60 t3 36 :=
  pushBatch [0x1318312676623f98c198c1823d830e536610f64bf1ed17e3db2fc7b85f8f74bd1ef17c3df2fa630610f80bf1f097f2552fe58c5f8f88bd1f197c3e42fa404633730b91f29723e63007ce603f8c986e6930fe4261b9c4c0fa0c599c18d1e730244e604908b99329732622622824c450898833930fe525c7d24b8fa8c5] a60_35 (by decide +kernel)
theorem a60_42 : Prefix d50 d60 t3 42 :=
  pushBatch [0x1e89343d22687a64d0f509a1ea9343d62687ae4d38309a,0x0,0x0,0x9649932613262cc63c59cc7,0x0,0x0] a60_36 (by decide +kernel)
theorem a60_44 : Prefix d50 d60 t3 44 :=
  pushBatch [0x226e668ec8cc1d9999137331b92600ed0c01da9803b633076e660ee0cc1dc9963ba32e26e658eecc01de1803bd30077c660efccc1e01983c132c784658f0ccb1e21963c532e2b465b728ca1e31803c730079060372cc01e49803ca300796600f30c01e69803ce30079e600f40c0,0x0] a60_42 (by decide +kernel)
theorem a60_47 : Prefix d50 d60 t3 47 :=
  pushBatch [0x74c690e9cd18609a23a8340752670ea8ce1d599c3ac33875a680eb8ce1d799c3b0339b90670ec4c7,0x0,0x0] a60_44 (by decide +kernel)
theorem a60_51 : Prefix d50 d60 t3 51 :=
  pushBatch [0x710698e24d31c509238b124718640e34d31c709238f124720678e44cf1c919039334c728678e54cf1cb092397124730678e64cf1cd19039b34c738678e74cf1cf19e39f33c740248e84491d10923a3124748640e94c8,0x1c21a838535070c6a0e1cd4,0x0,0x0] a60_47 (by decide +kernel)
theorem k60 : Cert 6 0 d60 :=
  advance (by decide) (by decide) (by decide) (by decide) k50 c3 a60_51
theorem a61_1 : Prefix d51 d61 t3 1 :=
  pushBatch [0x2498020df0031be80637e00c6fe018e0003926006381a6c7054d8e0e9b] (beforeZero _ _ _) (by decide +kernel)
theorem a61_2 : Prefix d51 d61 t3 2 :=
  pushBatch [0x99a01327f02256c044cb008987811321022668040db4071b700e36f01c6e0028dc4051b900a3730146e8028dd4051bb00e37701c6f0038de4051bd00a37b0165ba02ca940597480b2fc01a5fa034c440697e0052fd00a622014b7c019678032ac0065d600cb8001981802e7260dce6c1b9d18373aafce765f9ceebf39e17e73cafce7a5fa616c0cb858197130332460660cc0cc1d81] a61_1 (by decide +kernel)
theorem a61_3 : Prefix d51 d61 t3 3 :=
  pushBatch [0xe66029cce0539a00a] a61_2 (by decide +kernel)
theorem a61_4 : Prefix d51 d61 t3 4 :=
  pushBatch [0x81c82130f042642084cd01096701f2a803e55207cbec0f98101f33403e59c074aa00e95481d2fb03a604074cd00e9758192e0032606064cd00c99a81d33003a65a074cdc0e99c81d33b03a63c064c800c99981933b03259c06caa00d95481b2fb03660406ccd00d1adafa35c5f46babe8d797d1afafa3605f46c2bc8d89791b1af23645e636cd1c6dda38dc3471b968e374d1c4b5a31b29123662246ce448da0891b491236a2246d6448db089985b0b2e16165c4c2cab58595730b28c61625c4444bc88898111131222648c2cc1985983b0b2e56165ccc2cca9859009111bb22226a4444d888] a61_3 (by decide +kernel)
theorem a61_5 : Prefix d51 d61 t3 5 :=
  pushBatch [0x1aa03b1000763e60ecca01d94a03929507252c0e4adc1c95c03932807266a0e4cc01c9968393370726720e4cec1c94a03729506e52c0dcadc1b95c03732806e5020b4a081698002d32805a63c0b4c801699982d33b05a5280d4a541a94b0352b706a5700d4ca01a94a03329506652c0ccadc1995c0333280665020aca081598002b32805663c0acc801599982b33b0565020a4a08149800293280506aa05cbe00b94082528204a600094ca01294a03129506252c0c4adc1895c0313280606ac000d5c001ac00035900250209ca081398002732804c6b408ccd41899803132d06266e0c4ce41899d8311ae00235e0046c00081f80131e04e64009cccc1399d8272800465280bca541794b02f2b705e5700bcca017] a61_4 (by decide +kernel)
theorem a61_6 : Prefix d51 d61 t3 6 :=
  pushBatch [0x72e046e5d08e36611cc982393004523908a4741148ec2291e045326089cbc11397c22730044e61089cc4114ae42294a04529508a52c114adc2295c04532808a4c010c8e42191d04323b08647810cc98219300412390824741048ec2091e0413260823680fc6d41f94b83f32607e2560fc4b01f90003f2b907e5020fca081f98003f32807e36cd246dda48dc3491b9692374d244b5a482611504d22a09c45413c8a82811505122a0a445414c8a82a3490556920acd2415da482c348e6469225c4544bc8a89811513122a57c454aa88a93711532c22a264d244cda489a3490596920b4d23995a49009151bb22a26a4544d88a92911525322a4ec454c6c8a] a61_5 (by decide +kernel)
theorem a61_7 : Prefix d51 d61 t3 7 :=
  pushBatch [0x247a13b704266e104d23d09861c130c3c266e204c3100906221248f42418904c313099b8a130c502418a84831609062e120c602418c84923d078634130c6c266e384c31c09063a120c782418f84832009064212370c1e8ce84919e0925e01242501e99303cdc1095b8412c8f42519134c323698648d30c948d19311a327234650468ca48d19511b23d048656468cb08d19691adc304a128090cb9a6197b4c330698662468cc88d19991a33423466a468cd88d6e2024337234670468ce48d19d025326048676d30cf1a619eb4c33e23467e468d008d1a091a34223468646b714121a211a345235b8c468d181295c824347698690d30d25a61a511a34b234698468d348d1a711a34f235b8e090d408d1a891a3522346a6094ca012] a61_6 (by decide +kernel)
theorem a61_8 : Prefix d51 d61 t3 8 :=
  pushBatch [0x265018c400308f98613280c220017c7cc2f99405f2b70b2570164ca02c99c05f33a0be67617ccdc2c99c85933b0b256e154ae02a9940553280a22001747cc2e99405c30581460d028c1e051843563096ac614d5cc2dab970b572e26ae264d3c4cda789a34e30b2d46185a8c34b5] a61_7 (by decide +kernel)
theorem a61_9 : Prefix d51 d61 t3 9 :=
  pushBatch [0x99a07330f0e26421c4cd03898786f3210de6681bcbec3598106b3340d661e1b4c843699a06d12b0ca2581948003299c06d33a0da6761b4a04329410653000ca59c1d4aa03a9548752fb0ce60419ccd0338da0551b50aa52e154c98288db35d1b76ba370d746e5a58dd34b12d696616d64b85ac9713593246b260cd64c1dac] a61_8 (by decide +kernel)
theorem a61_10 : Prefix d51 d61 t3 10 :=
  pushBatch [0x252e1fcc983f99307cdbe0f252e1e46cc3c9930792b90f9b7e1e48003c6e00792b90f26501f46703c9800791f30f26501e0c129e] a61_9 (by decide +kernel)
theorem a61_11 : Prefix d51 d61 t3 11 :=
  pushBatch [0x252e224c9844993086dbe10652e20c6cc419930832b910db7e20c800416e00832b9106366204c984094b8693260d265021c670419800831f3106650208c0c4092a080e630d24a81a4c844099a0813030d26681a4c98219300852600f64721dc8e83b91d87723c0ee36816c6d42d94b8573260ae25616c4b02d9000572b90ae64c06ca042d94105b3000ae65015c9500d99a01b1b66c236ed4c6e1a98dcb531ba6a60984f41349e82712904f2520a04f41449e8291290532520a8d84155a982b3530576a60b0d4c4b89e89793d1302522624a4af89e95513d26e2526584a44c9b0899b531346a60b2d4c169a990093d1bb27a26a4a44d89492913d25327a4ec4a4c6c94] a61_10 (by decide +kernel)
theorem a61_13 : Prefix d51 d61 t3 13 :=
  pushBatch [0x2600244ca04817f08e2ff114600228c044518108b2ce11e55022caa44597d88b302116528234a503e94a8792960f256e1e4ae03c,0x0] a61_11 (by decide +kernel)
theorem a61_14 : Prefix d51 d61 t3 14 :=
  pushBatch [0x16f89c2e01385c2274a004e7ee09afdd135fbc26bf7c4d7f009b2801345c4268b8c4d17209a2e51345cc26c3f84d17389a2e81345d2268ba84d17589b230135b722536e84a6dd8950fe12a59c26caa04d95489b2fb13660426ccd04d6db094db7129b70254a004a1760982ed1305dc260bbc4c178098fdb1305e2248bc849179892fdb1245e8248bd44917b092db51245ee248be04917c8922fa125b6a08c9c04990a09321512642c24bf6c117ee098fdd131fbc263f7c4c7f0099280131b6c24b6dc496dc093280125b7224b6e8496dd8930fe1245f6248bf04917e8932301261fc08cbac4997009330312666824ca00117ee096fdd12dfbc25bf7c4b7f009728012e1fe25bf844b7f1096dbc12db7a25cba84b] a61_13 (by decide +kernel)
theorem a61_15 : Prefix d51 d61 t3 15 :=
  pushBatch [0x16a0aa2d51545ac2acbd8558f90a91981523322a4668548cd8a92f615262c2a4c285497d0a930e1526202a4cd85492e8a925e1524be2a4a48549498a93191523fc2847fc5091c0a131914266a2a4cc0549968a93371526722a4cec546d98a0db4141fb4284bd8508f90a719814e33229c668538cd8a72f614c5ae438b608716c90e2da21e4b643c9708796410f2f821c5b6438b708716e90e2de21e54243ca888796d90f32f21e3e4294660528cc8a519a14a336294bd8526d989edb413dfb427cbd84f8ff09f1ff13e47027cc644f98b0a530a14a5f4294c38529880a533614a5bc27cb344f99589f33613e63c27cc804f99989f33b13e3e428c660518cc8a319a14633628cbd851] a61_14 (by decide +kernel)
theorem a61_16 : Prefix d51 d61 t3 16 :=
  pushBatch [0x1520b02a516054c2c46c4581538ae2a815c5522b8aa8571558af1b115c5582b8ab4571570ae2af15c5602bb6c8571588ae2b215c5662b8ad05715a8ae2b615c56e2b0ae05615c8acdb21585742b8aec5715e0ae2bd15c57c2bc8585715f8ac2c01585822b46c45616136c2c36d8588db0b15b616336c2c76d8590db0b25b616536c2cb6d8598db0b35b616736c2cf6d85a0db0b45b616936c2d36da08cdb411db682436d0496da094db412db6] a61_15 (by decide +kernel)
theorem a61_17 : Prefix d51 d61 t3 17 :=
  pushBatch [0x4bc06187e0c10fd1825e0304ce06099d0c133b18233a2ec6785d9780bb0fc17e1fa2fcbc05f99c0bf33a17e6762fc3f05e87e8bd2f0178531040a660814d41029b73c538e78a75cf8d9411129822255040a79cf14fb9e2a073c542dd0a89ba151b753246ea60cdd4c1dba] a61_16 (by decide +kernel)
theorem a61_18 : Prefix d51 d61 t3 18 :=
  pushBatch [0x267636cce06c99d0d933b1b267035cce86b99d8d73381aa674354cec6a99b8cf33919e67633ccdc6499c8c933b19267034cce86999d8d333719a672334cec668ff0c71ff18e47031cc646299c0d133a1a2676344cd4739980e732d1ce66e32cce46599d8cb04016a0822d41085a98f0b732016e6662dcbc0598d88ac2920a4526148a50298d940d12981a25503410d9682232d04565852ac58a598b14bb16e5861a61704cb86099714132ad77e55cefca31df72cb0ee5a61dcb6c3cc91bd98337b3076f65cadacb99b599536b2522fa4a65f49d8be] a61_17 (by decide +kernel)
theorem a61_19 : Prefix d51 d61 t3 19 :=
  pushBatch [0x98c8e51271c625038cc64718938e11281c2632384ce07099d0e133b1c24ba3d49787a92f8f52921be52637cc646f99a8f53301ea65a3d4cdc6f99c8df33b1be4ba3a49787492f8e92921ba526374c646e8200b90411720842e4a605c94c8b91bc1723650544a60a8954150437ce088f9c115f3985c152e182a5c5054ab5f39573e728c7ce08cdf411dbe82437d0496de094dbc12db7] a61_18 (by decide +kernel)
theorem a61_23 : Prefix d51 d61 t3 23 :=
  pushBatch [0x24703ccc6479,0x4ccc8299d90533b2066263ecccc7d99d0fb33b1f6676404c4c7c9998f933a1f26763e49747f92f0f725f1ee5243dca4c7b99a8ef1fe17e3fe2fca605e94c8bd1b2846617074c91c0,0x4ccc8699d90d25d2164bc41c97c8394910729320e66a424cd478,0x0] a61_19 (by decide +kernel)
theorem a61_24 : Prefix d51 d61 t3 24 :=
  pushBatch [0x133b28e670514ce8a299d94533828667450cceca199b93733926e6764dcce0a099d14133b28266e4d4ce49a99d93533827e6744fccec9f99b9333392666764cccdc9599c92b33b256676464cdc9199c92333b246676454ce09e99d13d33b27a66e4a4ce49499d9293382766744eccec9d99b9313392626764c4cdc9399c92733b24e67645c96c9092e1212c82425f044ccdc8e99c91d33b23a676444cec8799c13933a2726764e4cdc9299c92533b248518478a348f14711e28f25c5204b8a449798c89f3353b666076ccb4ed99b92f33925e6764bc6b8a78d794f1b029e07e27caf8a695514d26e29a66a6f4cc0de9969bd082259e064b491096] a61_23 (by decide +kernel)
theorem a61_25 : Prefix d51 d61 t3 25 :=
  pushBatch [0x4cb0b293f9632b62c665858cce0b199d16333b2c65b056cb9cad99615b27f2c256c584cb0b096c1572e72ae65855cce0b099d16133b2c266e55cce4ab99d9572d82a25ce544cb0a893f95f2b62be65857cb60aa97395532c2aa66e554ce4aa99d95532c2961f85743f4ae97815d19d2a633c54cbc0a999115331c2a665e54cbc0a48ce94f19e29e5e053cbc04f99114f31c29e65e53ccbc4f8ce94d19e29a5e05349fcae95b15d32c2ba5b054cb9ca99961533372a667254cceca99961492d829e5ce53ccb0a799609f33729e67253cceca799d89f2d829a5ce534cb0a68481bef1e37de3e6fc6b8ac8d79591b02b266a6fccc0df9969bf1772b22f0564a40ac] a61_24 (by decide +kernel)
theorem a61_26 : Prefix d51 d61 t3 26 :=
  pushBatch [0x99d99133831e67463ccecc799c18d33a31a676634cdcc099c98133b30267062cce8c599d98b3372fe6725fccecbf99c18933a312676624ce0c399d18733b30e670614ce8c299d9853372f66725eccecbd92d97125c2e25905c4a84b595116b2db2d667060cce8c199d9833353ba660774cb4ee] a61_25 (by decide +kernel)
theorem a61_27 : Prefix d51 d61 t3 27 :=
  pushBatch [0x26766b4ce0d599d1ab33b3566706a4ce8d499d9a933834e67469ccecd399b9a1339342676684ce0d299d1a533b34a66e67cce4cf99d99f33732e67265cceccb96f1952cd32a656654cd8c999c1a333a34667668c90cf89031f12073e2644674c70ce99799d25b2da4b85b4b20b692d92325c24659048cbe08a9509732a22e65b65cccbcb49438a12a12525444a4b6c9499a9f13303e265a7c4cdcce99c99d33b33a5bc5b4b34b699596d2de24659a48ccac9199b11531e2e66405cccccb999d9692f614263c4a4c80949999293353be66077ccb4ef99b99b33933667666c6b8a88d79511b02a263c554c80aa99995532c29666a70ccc0e19969c3337332672664ceccc] a61_26 (by decide +kernel)
theorem a61_28 : Prefix d51 d61 t3 28 :=
  pushBatch [0x99b1bb2ba3726526e4cd8dc95d1b732936e66c6dcc59029852052fa40a61c6d4c40da99b1b533836e6746dccecdb99aa0533040a65a814cdcda99c9b533b36a0747cc0ecf981e1f303d36607c6ccbe0d998b1f330a3e65f47ccc38d99881b333636662c784c28f097d1e130e3626206c4cd8d8] a61_27 (by decide +kernel)
theorem a61_29 : Prefix d51 d61 t3 29 :=
  pushBatch [0x132b3b266c764cd8eb96b9cd32b39a652734cd8e699b1d52d739665672cca4e599b1cb33b3ae626734ccce699d1cd33b39a652714cd8e29959af33635e65270ccd8e1995999336332676754c4ce59999cb33a39667672cce8e199d9c3333332676664be0e98cb1c92c839232e724be0e48cb9c12f83805105dc094bb8cb9bd2f8379b584b4098969761c132f3805125dc478bb9438a32ec37a65e6f36b4968a612d3363a65ae724cace49949c9336392652704cd8e014517702b2ee6526f4cd8de6d712d02c25a674704cece01459771bd2ee5ec28cce8de99d9bcdaf25a4884b4cd8e896b9c732b38e65271ccd8e39949bf33637db605646acac99d1bf33b37db62564a40ac] a61_28 (by decide +kernel)
theorem a61_30 : Prefix d51 d61 t3 30 :=
  pushBatch [0x4cacf799b1ef3363da5ae79ccacf39949e73363ce66c7accecf69899e73333ce67479ccecf39949e13363c26566c4cd8d899d9eb2f83d232c78cb20f18cb9e32f83c632e774be0ee9761dd32f3ba66c7a4b5cf19959e33293c666c78cca4ee99b1dd33a3ba676770a1e80] a61_29 (by decide +kernel)
theorem a61_31 : Prefix d51 d61 t3 31 :=
  pushBatch [0x265680ccd90199b2012d73f26567e4ca4fc99b1f933b4026267e4cccfc99d1f933b3f20747f40ecfa81e1f503d3ea07c7d4c58fd] a61_30 (by decide +kernel)
theorem a61_32 : Prefix d51 d61 t3 32 :=
  pushBatch [0x4ccd0a99da1533b42662682cccd0599d20b33b41662c844c290497d20930e412620824ced07989a0733340e67481cced0399d20533b40a6666d4cecda99aa0d2433fe40c7dc81cfb9911f731c3ee4b662c970c596417f2f82fe54261ca88c399a9ff3303ee65a7dccdcfb99c9f72de31659a62ccacbf99b17f31e30e64061ccd4f5] a61_31 (by decide +kernel)
theorem a61_34 : Prefix d51 d61 t3 34 :=
  pushBatch [0x2666874ced0e98b21b30a42e5f485cc390b988217335432486804818fc9039f93223f26387e4cd5009981f932d3f266e7e4ce4fc,0x0] a61_32 (by decide +kernel)
theorem a61_35 : Prefix d51 d61 t3 35 :=
  pushBatch [0x4cd116987a2b3214566688acc3d14990a2933445261e89cc851399a2272fb442604884cd11099c22733a44e67689ccdd1099ca2133b44261e894c851299a2252d849a5ce934cb126987a2332144666888cb6125973a4b32c49606c9740dd2e81c25cdaba7050b4e0a1a9c985c292e18525c50a4ab5d09573a128c7426490a4c1a14983c292e57425cce84ca9d0] a61_34 (by decide +kernel)
theorem a61_36 : Prefix d51 d61 t3 36 :=
  pushBatch [0x26688e4c3d1b990a3733446e61e8d4c851a99a23530f4666428cccd11997da2f30245e6688bcce11999d23333b46666e8bcce51799da2f30f4626428c4cd11895fa532c04a655694c9bd27909a4f1db49e4e087c8510f90aa1f2fc4a65fa94cc452996fa4f2cf49e55893cbad0f97021f30343e6170acb861597142b32485660d0acc1e15] a61_35 (by decide +kernel)
theorem a61_38 : Prefix d51 d61 t3 38 :=
  pushBatch [0x2666914ced2299da4331347a6668f4ce91e99da3d2ce4825508ecaa51d97da3b30247666a8fcc495c97f2b531d56a562ad4ac95a8922571254a23fa9436a5286d52513124ae5fc944c7528958a512b24a26170ccc9217140bec2827d8506fb0a11f6,0x4c0d2499a2492ce48e57e96cb012a955a5526f4aa426954bf12d97ea553114aa5be954b3d2a] a61_36 (by decide +kernel)
theorem a61_41 : Prefix d51 d61 t3 41 :=
  pushBatch [0x0,0x4cd12d9962592b64aa658954cd12c990a553344aa57ea7c9bd2f909a5f2704be42897b952a2,0x81c26827c4d242a9a4b6d3413ec6027e8c04ff180a0230] a61_38 (by decide +kernel)
theorem a61_42 : Prefix d51 d61 t3 42 :=
  pushBatch [0x1334506668a04c853c99a2793344fe6689f4c853b99a2773214e66689cccd135990a6f3344de6769f4ce93b99da7733a4e66769ccced3599d26f33b4de6429b4cd13699a24d30f5425809d4aad3a96c2632e74c63b69740d93081ba612981d65323ac2485c7290eae531d62aa2e36ae9f72acbce569784f10389e60713d40e27b81e61718cab5d79573af3248c65caebcb99d7] a61_41 (by decide +kernel)
theorem a61_46 : Prefix d51 d61 t3 46 :=
  pushBatch [0x4ced4e99da9b33a526676a4cced4c99da9733a522676a44b6145973a8b32c50a5f6a1cc094399da95338552670a8c495468fea8c2754c84ec994a607694c8ec277a866171a4c9232,0x0,0x25ceab4cb1569812ad33455a4de99c9c133,0x0] a61_42 (by decide +kernel)
theorem a61_49 : Prefix d51 d61 t3 49 :=
  pushBatch [0x93fab32b656657ea94b0152,0x0,0x4cd15e9962bb2b656e658adccd15d990ab733456e57ea9cbf153] a61_46 (by decide +kernel)
theorem a61_50 : Prefix d51 d61 t3 50 :=
  pushBatch [0x99dad533b5a6674b2cced6599dad133b59e674b24ced6496c2c52e758a658afcbed609812c133b59a484b0c9956199bab533956a248aac495478fea8f2981f25323e09c47b1390f73125565fca3cc754795f0f92aa1f04e63d89d07b985c753248e260cfdcc1dfb] a61_49 (by decide +kernel)
theorem a61_52 : Prefix d51 d61 t3 52 :=
  pushBatch [0x36956d6d32db0fb5b6622b6c3ed6c988ad932c5b1b4ab1b6996399a2d90fb58e622b1c8d16c98ead931b5b221cb1c43d6399dad923458e63ab1cc456b87da313114626588c4cd118131a7a2644f64de9e8995381332712704f44ce9c09a1381348fc26a1fa5560309ad3d13627b2df4f44da9c09b938975a7a26f4e04e09c369c7e6d40fd311019b4e8336a106,0x0] a61_50 (by decide +kernel)
theorem a61_55 : Prefix d51 d61 t3 55 :=
  pushBatch [0x24feb84ad970987adf3215be670b7cce96f95faad2c055a5f8ab4bf556,0x0,0x2606ba4ced7412dae53035ca606b9c0e57596fae32cf5c6670bacbf97198eae2da45b84b8abcb0148955a90da9521b54a437194212ea8625e50db48abcbf548988a912b1522564a4097d4213028626150c4c51ecc923d] a61_52 (by decide +kernel)
theorem a61_60 : Prefix d51 d61 t3 60 :=
  pushBatch [0x0,0x0,0x8a22f12415e25f8bbcbf577,0x0,0x0] a61_55 (by decide +kernel)
theorem a61_61 : Prefix d51 d61 t3 61 :=
  pushBatch [0x976b090fa60e32ac1cbb583893b0512860a632c14a497e949afd3195fa1f4c1465582976b051a75fa350bf4bb57e87d3031956065dac0cce18199d30333b6061f4c0465580976b012925ee526bdcc657b8d3af71a85ee5dabd89617f12cafe25a5fe46ebfc7f17f963afee7b9ee0b73dc1727b] a61_60 (by decide +kernel)
theorem a61_62 : Prefix d51 d61 t3 62 :=
  pushBatch [0x130d6421f2c7c6518f986b1f0f963a328c74c358e95e3172a462e61ac5c3e58d8ca31b30d636670c74ce98e99db1d33762e672c5cced8b95e3132a462661ac4cc358695e3112a462261ac44ce18d99d31b33b63666ec44ce58899db112bc61e548c3cc358787cb1919463261ac64af18a95231530d629b3cc9367d926d0324d9e645b3ec8b6819199132531c64a65ec9092cb399132331c64665ec88931bc126b7824e6f049e5e0940bc1289782526d04a6da0951b491bb791fc6f258ede0955b412b368da16d1b445e368cbc12b97926a9f24913e476a7c] a61_61 (by decide +kernel)
theorem a61_63 : Prefix d51 d61 t3 63 :=
  pushBatch [0x2676cfcce19e99d33d33b67a670cecce99d99db3b33765e672cbcced9799c33933a672676ce4ce19b99d33733b66e66ecacce59599db2b33866a674cd4ced9a97ab4530168a64ed14cdd9499cb2933b6524b4cccbb199997b3332265a638cb4cbd968c9b430f76861f0d0c9a586933b9d20d73a3aee74b31b594336b2686d6644c9cc7193997b27338666674cccced9999bb2d33965a676cb4bd5a1980b433276864dac349b1ce907b9d2dc73a5badaca95b5974b6b33764e672c9cced9399c33133a662676cc4bd5a0980b41327682068e1c0d5c3977b873359f66613eccb67d] a61_62 (by decide +kernel)
theorem a61_65 : Prefix d51 d61 t3 65 :=
  pushBatch [0x4c69b399db672576ba634d74c01b28ce35b3006b6522d6cc9dad98034b31a6ca4aed6cc69ad99d35b33b6b6634d2cc69b192bb5931a6b2674d64cedac8ce3553006aa4aed54c69aa98d35f2576ae634d5cce9ab99db5719c6a2600d4495da898d35125769e634d38920b512496a24a89246f1236767f,0x4ba5c299db852387065d2e0cba5bf] a61_63 (by decide +kernel)
theorem a61_66 : Prefix d51 d61 t3 66 :=
  pushBatch [0x25dee6cad1cd9193912ef722656e6c8c9c9977b9319272a568e54bbda0977b9923271e5dee3ccedcd9193952ef72a324e4cad1c995a3412d7722656e44cada099db412d771e656e3cbbdc395a39919271e568e3cce9c799db8f2b470e464e34bbdc68c8b96d9b716322e2b671c587b38a2432de32ce2cb21c58c8af50f66d1b36e24645c497638b32f716322da43d97a12216ed9c7121ece24bbdcb91938b2ef716324e2cad1c512296f2d7716656e2cbbd7a95a3692327125dee24ce9c599db8b2ef6d2568bd3f68b78c93892b471048d41091e82] a61_65 (by decide +kernel)
theorem a61_67 : Prefix d51 d61 t3 67 :=
  pushBatch [0x25b8eecceddd87abb32dc7665b8ee43d5d596e3ab2dc76e676ee4ce9d599dbab0f574e5b8e9cceddb96e3b50f57525b8ea4ce9d499dba92dc73c47cdc08fdb89663712866e0481130905d61213ad33889a3f8eb4b1dd6] a61_66 (by decide +kernel)
theorem a61_68 : Prefix d51 d61 t3 68 :=
  pushBatch [0x99dbe533b7c6674f64cedec99dbe133a7ae676f5cce9e799dbcf33b786676f7cce9e699dbcd33b7ba674f54cedea99d3cb33b796676f04ce9e499dbc933b77a676d14ce9e299dbc533b652676f6cbd5e3980bc725a8b25d8f4ccbde999140731c80e65eefc64dd287bba50f873a1f0c4499dd1906ba328861e644dccc71b9997b6b32f5f21265d4ce22c99d3d333b7a666f01cce60399dbbf2f574a602e94c9dce993b1126c74641ee8cc358799bb733396e6676dacced7c98c97533889e3f8f44b1de897ab8f30171db42e1c0d1c681ab8cda23c9b46794cd684] a61_67 (by decide +kernel)
theorem a61_69 : Prefix d51 d61 t3 69 :=
  pushBatch [0x4cee0299dc0333a7f6676feccee0099d3f933b7f2676ffccedfe99d3ed33b7da6711acce9fb99dbf725a8b6645024c720495dba726674e67116ccde0499cc092bd74e4d6e9cce228] a61_68 (by decide +kernel)
theorem a61_70 : Prefix d51 d61 t3 70 :=
  pushBatch [0x133b84a67708cc9e10948c1732782e677084cea0b99dc1733b83e523024c9e0499d40933b812677074cee0d99d41133b822326ea43ddd4923b9f322752638ea475dcf99137531c6e84730608e9d611dbac23c75847aeb48de25] a61_69 (by decide +kernel)
theorem a61_71 : Prefix d51 d61 t3 71 :=
  pushBatch [0x4cee1a99dc333278625230b4c9e1699dc3133a85a6770b4cee1797abed3017da66efb4ce5f699c46d25a8ba326eac3ddd59913ab31c756671174bd5d5980bab337756672eac8de29] a61_70 (by decide +kernel)
theorem a61_72 : Prefix d51 d61 t3 72 :=
  pushBatch [0x267711ccee2299dc4333a87e6770fcbd61b980c3733b8826711dccea1e99dc3d33784e67309cbd5f8980bf13277d266efbcce5f799c46f33a8766770ec96a2f97643932f87264503cc720795dbb126676248ee8499dd7906baf3226ee638ddc9a1b799c45f33a8726770e4cde0799cc0f2bd7624d6ec4839d09363af20f75e66eddcce5bb974b6f2378aa3f8fccb1df9] a61_71 (by decide +kernel)
theorem a61_74 : Prefix d51 d61 t3 74 :=
  pushBatch [0x43d228963c50d998adb3515c3d22b963c572c78a664f144cee286cc44cfd9899fb312c3e22611bbac23875a65f133661d67ecbad32f8961e9134b1e26963c4b327899b32eb3669d699dc4d0f475a58eeb4cee25,0x0] a61_72 (by decide +kernel)
theorem a61_79 : Prefix d51 d61 t3 79 :=
  pushBatch [0x13398ea6771d4c0639993c733398e66771ccce63899dc7133b8da64f1acc05fb993bf733b8d6672fdccedfb99141d19376e644edcc89c099bc1d2f576e66eedccddc0,0x0,0x99cc7f33b8fe0671f4a463e,0x819c7f2918fe6711fccea3f,0x0] a61_74 (by decide +kernel)
theorem a61_80 : Prefix d51 d61 t3 80 :=
  pushBatch [0x12ea90db2b21447242975484d9590623920cbaa4195d48332990666d20b65a417ec48311490611b22423a44847c8933890667520ccee41944c8924991249522365e93119d26234a4c46b2008da40943c811f2a4e33149c666938cd48119b9025ed2043fe937f0d26fe2a4db792036f6409754810ffa29fc3453f8a8a] a61_79 (by decide +kernel)
theorem a61_81 : Prefix d51 d61 t3 81 :=
  pushBatch [0x98649f33b93e3e325cc324b98649d1f192a619254cee4e99d49533b92a61926c7c64998649333a92667724cc32478a849108b922495224c3a489884913369126192608a295114cb822a97228b2e451a5c115c8c22c7d445afa88ba9594acb929697228f2e45225c98048c22f7d4460fabf5e958a4cb914a97266f2e4ce65c98648c2317d4464fabf5e8c] a61_80 (by decide +kernel)
theorem a61_82 : Prefix d51 d61 t3 82 :=
  pushBatch [0x11d595266d2a0892538eaca6225a5844d4b089e96] a61_81 (by decide +kernel)
theorem a61_83 : Prefix d51 d61 t3 83 :=
  pushBatch [0x25dd2dcbba5a8fdcb71fa95e5dd2bc7ea569774ad1fb96a2452b47ee569954b702195e4ef2bc0865693bcad32995e66d2bc07a5080fc8b32995a66d2b088a459954b527e95a6552b4cea5699dcad2359163f12cc08e7988ecf30249563f12ab91279812cf2e4535dc8c66391e558134aadac33204f3cc47a797241aee4933250e6bc764cc8144ab14c955b5a66395ccc8fccb30299e623f3cc0aa558fccaae4a9e60573cb92cd7726198e4d9560592ab6b8cc8904f31bd9e5c9c6bb93ccc97b1af21033205b2ac912556d79993283325dd2cc4867992ccf31fa9565dd2ac0ba798d5cf31ac35e35a66448a558fdcaa2233322473cca42798179af0303325d46bc848cc93f4ab32a95656a664c9ccc] a61_82 (by decide +kernel)
theorem a61_84 : Prefix d51 d61 t3 84 :=
  pushBatch [0x99b4cf33699a66d32cca66199b4c332997e66d2fccda64994cc133698267732ccea6199dcc333a97e6772fcca65d99b4bb1d5946677324cea6099dcc12f898e32d3d4b227a9064bd1d697a576fd4999fa923be72cc7ea50cfd49a1f399b4c72d79ea6573d4af25e9524bd2bd7ea4d6fd4839f396ebf52a57ea5d2f9ccda62944bf32497e654cfcc92df9] a61_83 (by decide +kernel)
theorem a61_85 : Prefix d51 d61 t3 85 :=
  pushBatch [0x4cee6e99dcdb33b9b2675354cee6a9874d13109a2575394ca66f99b4df33b9ae2272940465299c4e333a9a667734c46a997ead28220a52576fe4999fc9663f72867ee2374cbf5a94110d292bd7f24d6fe4b75fb952bf7335a666614a4cb694944bf92497f254cfdc92dfb] a61_84 (by decide +kernel)
theorem a61_88 : Prefix d51 d61 t3 88 :=
  pushBatch [0x13399da6773b4ce67599dceb33b9ca67337ccee6f95d4e93299d267339ccee7399dce33399a667734ccee7099cca533b94a2354bbf569795dbff2cc7fa50cfb49a1f688dd2efd6a5e57affcb75fe952bed2e97da66b4bccc297944bff2a67fa496fb4845f6,0x0,0x25753c4ca67899c4f133a9e248d4d482e9a935535248a6a62d4d4c2a9a] a61_85 (by decide +kernel)
theorem a61_90 : Prefix d51 d61 t3 90 :=
  pushBatch [0x0,0x256b44ccaa89993d13235a1a46b3f46a6868d4cfd33ba2656b434ad67e99550d32a9fa655444ad68599550b327a1667742886a8710dd0621ca0db2741887683813d0311e9ee0513fccaa8710f50621fa0db2941c652838905031bd9ee05b3fc48e80] a61_88 (by decide +kernel)
theorem a61_91 : Prefix d51 d61 t3 91 :=
  pushBatch [0x4cae9299b525336a4442d47b6c28b81751f1aba2c42f47448a8e99dd22218a3db6345c48e8f94851711ca365d545390a8c88ad1d27ea3a523464a2290811d0d11d9fa0494347e27e6c9d0a219a1661b4840a68688fcfd02aa1a3f33f3652858cad0b336a422434349667e8fd50d2ee9fa04542c00685] a61_90 (by decide +kernel)
theorem a61_92 : Prefix d51 d61 t3 92 :=
  pushBatch [0xe34b01c79603912c0726586c84b0d91961b252c40c6580e54b01cb9603992c0736580e74b01cf96203d2c407e580e84b01d19620412c390e580e94b01d39603a92c0756580eb4b01d79623592c46b6580ec4b0f189624b32c4bba580ec9ce1da39c3b6738770e70ee9ce1de39c3be738780e70f09ce1e239c3c6738790e70f29ce1e639c3ce7387a0e76cb9ce1e939c3d47387ace70f61ce1ed39c3dc73c918e70f79ce1f039c3e27387c8e70f99ce1f439c3ea7387d8e70fb9ce1f839c3f27387e8e70fd9ce1fc39c3fa7387f8e78f91ce1ff39c400738804e71011ce20339c40873c9a8e76c81ced9139db2473c0c4e71029ce20639c40e738820e71049ce20a39c416738830e71069ce20e39c41e738840e787f9ce21139c42473884ce710a1ce21539e11473cc58e7] a61_91 (by decide +kernel)
theorem a61_96 : Prefix d51 d61 t3 96 :=
  pushBatch [0x0,0x0,0x26574d4cda9a905d3b20ca764914ecaf29d,0x38350465aa00e14601c38c038918071630] a61_92 (by decide +kernel)
theorem a61_102 : Prefix d51 d61 t3 102 :=
  pushBatch [0x133bab664f560702a9925549022a9a677564b5ea9995d49329a9a67755b63ea87ec531001a62235553862a195dc672678ce59919446eaa989d432bd8ce4d919cb7632,0x0,0x0,0x0,0x0,0x0] a61_96 (by decide +kernel)
theorem a61_107 : Prefix d51 d61 t3 107 :=
  pushBatch [0x26215a86ceb08a85681b4ab836b57cc2ab3905569313ac22a3574752af0db4ef335ace48d563f56ac0dbd481b8a983731e4b323c935558fd6ab03755206eea60de4792dd8f262d564cc2ac0ded481bea9837f1e4a9a3c,0x0,0x0,0x0,0x0] a61_102 (by decide +kernel)
theorem a61_108 : Prefix d51 d61 t3 108 :=
  pushBatch [0x8e9d70d83addb095bc74eb76c1d6cd84ada3a75b4a16b6951d6d2f7ad9b2d5b3f62b688a56d086ae610f5cc222b999c56d33aada6775b3c26b9785573089ae432f6f3616de6c35bc198ae83335d066aba0cda6a19c4d433a9ab61d356c426a19e4d433e9a8681356c4a6ae2d4d5c5c9a8685350d15bcd8ab79b176f068eba0d25741a5ae834c9a869d350d426ad8c4d5b1a9a86a5350d526a1ab4d5b1c9ab8bd3571826a1ac4d435b5186baa30d7d461b0a8c3635186caa3] a61_107 (by decide +kernel)
theorem a61_109 : Prefix d51 d61 t3 109 :=
  pushBatch [0x130cb0e67761c7c6bf98657f30cb0a3e35f4c32be99dd8533aafa6775f4c32c18f8d7b30caf66755ecceebd98657714eaf21075e4226b9904579245af25ef5ccc32c00c05c0181b20305644c8ac898e590183ae83089b8615376c3a6ed884dc30ca2061d446c4a21155441faf704526c88a5591337b22673640622ba0c4a6e18a4ddb189bb635370c5a8818c511b1c884259100c6d4a18e97c31f2f86425f0c8cbe19286c3270d8652a70cacc01969825cb304b9a60] a61_108 (by decide +kernel)
theorem a61_110 : Prefix d51 d61 t3 110 :=
  pushBatch [0x23a563cbdec76c0d8d1d2b182ed6ab606c58e958b285b5654762cbdec50bbdaa178b15c5962cce2d599d58b33bb142f370b616c96c359217ab242f76485f2c40bedc2d8ab25b1764c822c9922d92d82b102fd5405fea8] a61_109 (by decide +kernel)
theorem a61_111 : Prefix d51 d61 t3 111 :=
  pushBatch [0x1209b3241365b602cc0b6593209b25b0165c912cc0b6d93184b2654764cbdec96c1589244b2e4136505b9460b7a8c1705182e2a305c9460b9a8c174aa82eb55445aaa] a61_110 (by decide +kernel)
theorem a61_112 : Prefix d51 d61 t3 112 :=
  pushBatch [0x267769cceed299dda333ab3e67767c822cd922d9b285b5e5476a4bded499dda1113b1602362cce2d6921dc8166b7c2cf6fc4614980da9216850a66b72416edf82e5bf119526038a485a54280ed5a16aa902d7524c92ab] a61_111 (by decide +kernel)
theorem a61_115 : Prefix d51 d61 t3 115 :=
  pushBatch [0x1339b6e6776dcce6da99ddb533bb5e6736a4ceed4942db32a3b666736c4ceed899ddad33bb5667362cceec50aedc415eb89e0165c4614c0afa8616050e514a53676e20b0dc5082b2e232a60589430b1a8728b5282c9530596a6,0x26736ecceedd0acdc615ab8c2b7718572e3,0x942dbb2a3b766716ecceadd] a61_112 (by decide +kernel)
theorem a61_121 : Prefix d51 d61 t3 121 :=
  pushBatch [0x0,0x2a9718556e30ab5c7120b8c2aea9056152,0x0,0x0,0xa82b21515642a4ac854d59,0x248b768532e88a75d920abb2627740536dc7865cb17fb9429cac4a29587885cb183b9429eac4a2d58] a61_115 (by decide +kernel)
theorem a61_126 : Prefix d51 d61 t3 126 :=
  pushBatch [0x0,0x0,0x0,0x0,0x4caaf59955e933bbd64fd78ccaaf193f5e132abc26777a4ceaf099dde132abcc28577850eef91b5df27bbbc289774caaf2809dd2145b3828d6735fece0a3d9d116ba4291670526ce900d9d1bbb3a4b174852ace0a5d9d251b3a45f674962b1] a61_121 (by decide +kernel)
theorem a61_129 : Prefix d51 d61 t3 129 :=
  pushBatch [0x26477c4c8ef799ddef27cbe64fb7b4c8ef680a601015bf1c7d7e4cd7009985f932dbf202d75405ee671fdcd018baa033733902e68d55d5117b9a0357346aab2,0x49eefa991df5339bea6777d4c8ef993dded323bda0297f4056fe99adfd330bfa02d73c05ee780c5cf019b9e35573c45ee7,0x24f97dc9f6fb] a61_126 (by decide +kernel)
theorem a61_132 : Prefix d51 d61 t3 132 :=
  pushBatch [0x0,0x999e0333bc042817e8506fd,0x132ac1e67783b8e70491ae04e3ac0e62781ccab0688adff2b5bf24fd7f4a46ff993df933abfa02775b8ed7688b5d6e3c5da4b175b8f576] a61_129 (by decide +kernel)
theorem a61_137 : Prefix d51 d61 t3 137 :=
  pushBatch [0x9ce0a13ac142778284f3056be60ad7dc15afd82c963056be5e4d7dbc9afd794962f209ede413ebca46b7946a6f209fde5324bca56b794caaf2,0x0,0x0,0x94861733bc2c2678504d30809ae13313c2426d6eb5fedd09bdbb201b742716ec946dd,0x0] a61_132 (by decide +kernel)
theorem a61_142 : Prefix d51 d61 t3 142 :=
  pushBatch [0x980e1b081c2e6618584bb08097e121305e0262bc04c978,0x9561212bc242598484b709,0x0,0x0,0x0] a61_137 (by decide +kernel)
theorem a61_144 : Prefix d51 d61 t3 144 :=
  pushBatch [0x8de2811cc5023b8a047b1408fe1e120c3c2438a048b0f091e1e124c5024b87b5ef0f09361c127c382518704a70e,0x38e31108be2a118c542338a846b15] a61_142 (by decide +kernel)
theorem a61_148 : Prefix d51 d61 t3 148 :=
  pushBatch [0x474713082624105c4a2fb89841b12984626e34c41af787841f1208461e109c49b1f89042b0f085e1810cc3021b86043b0c087e18110c3022386044b0c089e18114c3022b86045b0c,0x0,0x8062a101c542058a840f15,0x0] a61_144 (by decide +kernel)
theorem k61 : Cert 6 1 d61 :=
  advance (by decide) (by decide) (by decide) (by decide) k51 c3 a61_148
theorem a70_8 : Prefix d60 d70 t3 8 :=
  pushBatch [0x7e0000fd0001fc0003fc00,0x0,0x0,0x0,0x0,0x382801,0x48f802,0x493803] (beforeZero _ _ _) (by decide +kernel)
theorem a70_15 : Prefix d60 d70 t3 15 :=
  pushBatch [0xe04011c0a02381804,0x0,0x4abc05,0x4cc806,0xdf901dbf403b7ec07,0x11430225840403edc3,0x0] a70_8 (by decide +kernel)
theorem a70_23 : Prefix d60 d70 t3 23 :=
  pushBatch [0x228604ccc40907ab880f66d81eedb03e10b8392160f942e3968583e8b5,0x0,0x20d80541b40a,0x0,0x0,0x0,0x37e00c,0x4cec0d] a70_15 (by decide +kernel)
theorem a70_30 : Prefix d60 d70 t3 30 :=
  pushBatch [0x37dc0e,0x4cec0f,0x4cec10,0x3fc411,0x4bd012,0x125605e5e80bca7813,0x49581a97a0352f40666760cca7814] a70_23 (by decide +kernel)
theorem a70_37 : Prefix d60 d70 t3 37 :=
  pushBatch [0x99983d33b07a6760eccec1c94f0360f45f666a0c4cd415,0x4ccc2199d84329e08266a0fccd416,0x0,0x4c5022,0x499023,0x4cec24,0x4cc425] a70_30 (by decide +kernel)
theorem a70_43 : Prefix d60 d70 t3 43 :=
  pushBatch [0x99985333b0a6676144cec2799284d23f1681e6cfcc4858,0x2630164cc42c,0x98c05d3310ba64a16cc942b,0x0,0x4cc82f,0x4cec3798d86d33b0da6761accec3499d86733b0ca6761883c830] a70_37 (by decide +kernel)
theorem a70_46 : Prefix d60 d70 t3 46 :=
  pushBatch [0x26621dcacc3a9988753310e66621c4cec38,0x4cc8429990833321026641fccc83e99d87f33b0fa6641eccc83c,0x4cc84799908d332116664223f505099d8892ca14266421cb644f] a70_43 (by decide +kernel)
theorem a70_47 : Prefix d60 d70 t3 47 :=
  pushBatch [0x3c04c078898fd21325a0263f484b96809727112e63e25bf484a96809527112a63e2535e84b92689710c12e58225cb4049968090d7a12a49a2544304a96089524d121fa625ca344b98a09733212e37c24c6f848931893263121fa6254a344a98a09533212a51a244c7448] a70_46 (by decide +kernel)
theorem a70_51 : Prefix d60 d70 t3 51 :=
  pushBatch [0x12c61526282a4c24549990a930914e66429cc50509990a133914e67629cc6c5099d8a133213a61228ccc85198a09f33213e66426ccec4d,0x7ea0aa0ef1565942acbc455,0x6f70aedef15e2142b442c567f68acfee15a5b22b4a6856,0x0] a70_47 (by decide +kernel)
theorem a70_55 : Prefix d60 d70 t3 55 :=
  pushBatch [0x4cec5e98d8bb33b1766762e03b859,0x9990c3314182664304cc85f0760b733b17c1da2dcb6471,0x9990cf33219a66432ccc8649990c733b19267631ccc862,0x263035ccec6b98c0d53181a6630344808720752f33381c81d6bcbf4452] a70_51 (by decide +kernel)
theorem a70_61 : Prefix d60 d70 t3 61 :=
  pushBatch [0x99d8e133b1be676374cec6d96c8ef33b1b1fa23a4ce073,0x0,0x398780738f00e81e24c63c03a459,0x0,0x9648f72611ee5b23d4a687a99c0f533a1ea5b23b4a6876,0x0] a70_55 (by decide +kernel)
theorem a70_67 : Prefix d60 d70 t3 67 :=
  pushBatch [0x4c607e99d8fd3181f66303e0394799010fefd11d66703fcc4875,0x38c806f0100fd320251a4003902a,0x0,0x25924149848289c10313920647e40c81481,0x0,0x0] a70_61 (by decide +kernel)
theorem a70_73 : Prefix d60 d70 t3 73 :=
  pushBatch [0x37a883,0x24ac424cec8406eb840de7081bedab7adb50702c60e16c41c4aa45f154,0x1ae4283616506caca0da55a21a42836db36f62ca0dc6ce396b2b7b556,0x0,0x0,0x0] a70_67 (by decide +kernel)
theorem a70_81 : Prefix d60 d70 t3 81 :=
  pushBatch [0x1a64503508a06a910de92241ac4347dc86,0x0,0x0,0x19a0583388a0679140d02281a24503480b,0x0,0x0,0x0,0x4bfc8b] a70_73 (by decide +kernel)
theorem a70_87 : Prefix d60 d70 t3 87 :=
  pushBatch [0x37a08c,0x23ea484c549098b92133b241fce4703308d,0x659291de252408493fb091,0x629260c624e40849bfb09306391e0c823c1924783288f,0x0,0x0] a70_81 (by decide +kernel)
theorem a70_93 : Prefix d60 d70 t3 93 :=
  pushBatch [0x4b4495,0x379896,0x99993533b26a2104c4cd497,0x48849b9689360c46762104cb7949f99a93332527dbce55ca74ab,0x0,0x4ccca099d94133b27e6764f03049d06115d2832aa6764e030da2] a70_87 (by decide +kernel)
theorem a70_99 : Prefix d60 d70 t3 99 :=
  pushBatch [0x4ceca1,0x4bcca2,0x49c8a3,0x13312a266253ccc4a56bc23f325469af28fccd51a,0x267657ccecad98b95933b2b018054c5f181,0x12722c5bc2593fa8b26bc241325481af2904cd520] a70_93 (by decide +kernel)
theorem a70_105 : Prefix d60 d70 t3 105 :=
  pushBatch [0x0,0x0,0x0,0x377cb6,0x26765f4cecbd99d97933b2ee6765cccecb7,0x1706582e4cb05d1960bb32c178c202f4cb05f30927a32c17ec235dd84] a70_99 (by decide +kernel)
theorem a70_109 : Prefix d60 d70 t3 109 :=
  pushBatch [0x253660ccecc194d98129b2fe6765f82d4cc05b31d33833016ec735d985,0x98a18931430e67661cc50c29649a533b30a670694b24cd,0x97f98f2ff31a5fe62ccecc693d1ab33b3163ec69c7d8ce,0x9799952f33225e664ccecc993d1a933b3226706a49e8cf] a70_105 (by decide +kernel)
theorem a70_113 : Prefix d60 d70 t3 113 :=
  pushBatch [0x0,0x23466c4bfcd88d19ad2ff35a5fe694ce4d899d9b12ff3565fe6a49e8d78d09af33935a6766b4cecd497f9a733b34a3ec684414d08d11751072e24aa5d4cdcb8,0x93d1b71a136e3ec6d4414da9649b326136667068cce8d1,0x0] a70_109 (by decide +kernel)
theorem a70_117 : Prefix d60 d70 t3 117 :=
  pushBatch [0x4cecdc,0x10093741686eca6cdd,0x4cece299d9c333b3826766fc40d3599d9bc0b347a20896ccd523,0x262a734c54e598a9c933b39a67672ccece498a9c60b246daeacacc4995] a70_113 (by decide +kernel)
theorem a70_122 : Prefix d60 d70 t3 122 :=
  pushBatch [0x133b3ae67674ccece8881a613254d220892ccd52c,0x4a10ed9421d933b3b220477440d3699c1dd3254da208974cd52e,0x0,0x2204793fa4f2,0x0] a70_117 (by decide +kernel)
theorem a70_125 : Prefix d60 d70 t3 125 :=
  pushBatch [0x26767c4cecf799d9ed33b3d66767a02c524992a5733b3cdaead2cc4998,0x1ae87d02b50705733d33b3e9ae87ccce107941a700af4e01608e4c499e,0x133b3fc1587ecc5cfc99d9f92834e9fd0824a7520] a70_122 (by decide +kernel)
theorem a70_130 : Prefix d60 d70 t3 130 :=
  pushBatch [0x4ced0399da040ab42a67680cced0099c2113254edfd082ca7521,0x5420c0a941815483377106,0x0,0x2672874ced0e,0x284e00511c00a34341488682950d05321a0a73f6406704b68e0] a70_125 (by decide +kernel)
theorem a70_134 : Prefix d60 d70 t3 134 :=
  pushBatch [0x801a1d2d643a670874ce90e,0x0,0x130a502654a04d34609b4f81389f02754a04f27c09f5281409f35d9a3,0x4ced1599da2933b44e676894ced1199da2128350a67687ca7540] a70_130 (by decide +kernel)
theorem a70_137 : Prefix d60 d70 t3 137 :=
  pushBatch [0x4cc51704aac333145812cb1025d55992a9d28350e66aa74a7543,0x472b208f564120a20245440492b8093570128aacc954b9792972f944638473ccd54b9982973374464c473cb68a4,0x0] a70_134 (by decide +kernel)
theorem a70_141 : Prefix d60 d70 t3 141 :=
  pushBatch [0x432ae08755e5948c4bc51897ca2c088510112a24c954d97929b2f944e38475022928045a51335536660a6ccdd139311d52da29811894023528,0x25948ccbc519992a9f2f253e66aa7ccc14f,0x0,0x0] a70_137 (by decide +kernel)
theorem a70_145 : Prefix d60 d70 t3 145 :=
  pushBatch [0x999a5f33b4bc10893021526,0x13334de6769bc9e53396aa6733b4d6676984ced3493ca552d54aa5aa8f4b5922,0x0,0x49e53098ba831014f2676a0cb553c93ca4b2d546a5ac93cce927] a70_141 (by decide +kernel)
theorem a70_151 : Prefix d60 d70 t3 151 :=
  pushBatch [0x262aa4cc554893ca640824c6676a4b76545880a891014fe626a24ced48989a7f2d54e65ac99020d317f3a8f31551a4f294cb552896aa3b2d64a6674944ce91d,0x0,0x0,0x0,0x0,0x25e4a84be550] a70_145 (by decide +kernel)
theorem a70_159 : Prefix d60 d70 t3 159 :=
  pushBatch [0x0,0x2676adcced5e8012b52d65325b4848204ef,0x8012b731356e406784b68f0,0x0,0x0,0x0,0x0,0x0] a70_151 (by decide +kernel)
theorem a70_165 : Prefix d60 d70 t3 165 :=
  pushBatch [0x89ead11c057a5e4af01f50c03f2bd3305780fe860200b3,0x13315ac0f6b347016a7f32cf13c5980f8b4cc95649792bf2f956238478ccd5649982bf3375624c478cb68b4,0x0,0x0,0x0,0x0] a70_159 (by decide +kernel)
theorem a70_170 : Prefix d60 d70 t3 170 :=
  pushBatch [0x0,0x0,0x49916e6fb2db2645b6584b6c7796d9322d92e35b00f4b64c216c,0x4b45729422e32d15c65a2b842817399dae13315ce5a2b7cced6f,0x4ac1769582eb2b05d20babac17574971aeb2e35d2610bacc2174] a70_165 (by decide +kernel)
theorem a70_172 : Prefix d60 d70 t3 172 :=
  pushBatch [0x47d17e7e82f90125f23e8be4c217c6b92f93175f00f0bd01e57a6b9af933b5f1fa0bd47d17a8fa2f73085edfa0bc47d1786b92f0d735e1ba0bbc9e177,0x418182] a70_170 (by decide +kernel)
theorem a70_174 : Prefix d60 d70 t3 174 :=
  pushBatch [0x984b212c6636636c6cc258d99db1b309632612c7cb198a984b14075625b9ec4cced8f99db1931b62a676c54c25868cfb13278626612c5cced8b963311309622612c1bf517999db072f15e40ecc381dd87,0x2212cb81d191] a70_172 (by decide +kernel)
theorem a70_176 : Prefix d60 d70 t3 176 :=
  pushBatch [0x105e66dd04ce3a1d9c037aff2786700e0c901c5928d03380726480e6c9417d7f,0x1012686610d0cc5da199db4330868233ec9c9e1936eb3272f164c0dcc0cc219f] a70_174 (by decide +kernel)
theorem a70_181 : Prefix d60 d70 t3 181 :=
  pushBatch [0x2566d4467da4998b51278692662d381a59a03533406b6640d8ccccc5a68cfb29278651baecb4ceda6036b291a0651bb0cb4bc580,0x8d033f30867e340c0cc2181,0x0,0x0,0x0] a70_176 (by decide +kernel)
theorem a70_184 : Prefix d60 d70 t3 184 :=
  pushBatch [0x161ab02cb5605a6ac0b6d58171ab02eb5713a6ae276d58179ab7a03571bf6ae560d5817daa0303540616a80c4d5018daa7993540646a80cad50199aa033b540686aa2d0d53751a9,0x0,0x0] a70_181 (by decide +kernel)
theorem a70_189 : Prefix d60 d70 t3 189 :=
  pushBatch [0xa07f0144fe0291600536be634d7cc69ae02a37a0553ec0ac7d815dac,0x2636404d6c809caf013d5e,0x242d00495a0094b4012d68,0x0,0x0] a70_184 (by decide +kernel)
theorem a70_191 : Prefix d60 d70 t3 191 :=
  pushBatch [0x80a90105520212a4043700088df0115c002337d2c970008edf35ddad,0x2654404ea880a151014b6002a6e0056dc00b13d016a7a02e6e005ed800c1b8018aa20324f40669e80d13d01aa7a0366e006edc00e1b001caa203a4f5fcaa880ed3d01e27a03d4f407c9e80fd3d] a70_189 (by decide +kernel)
theorem a70_195 : Prefix d60 d70 t3 195 :=
  pushBatch [0x258cdb8075586b8ab001e6d003ee08081bf010b82dcc6d0044ae808dbf964b7533a6e8048a9809553,0x36ad00715a,0x4a6dbc00bab0018562630de00655800d2b1202709fc6b03f916099c385262582284b03f9556,0x0] a70_191 (by decide +kernel)
theorem a70_202 : Prefix d60 d70 t3 202 :=
  pushBatch [0x82b0011560024ac004d5800a2b001556002cac35c5587f1ab0dcd561fc8ac3739589312b1141562284ac419d58,0x0,0x0,0x0,0x0,0x0,0x0] a70_195 (by decide +kernel)
theorem a70_208 : Prefix d60 d70 t3 208 :=
  pushBatch [0x3729c5,0x16e34569c66e4b7600c6edcfadc8035bb73f372dcb6ec01cdc803db9,0x0,0x0,0xce4001c87004392dc8724012438029c8,0x440005c9001392003724008e48015c7] a70_202 (by decide +kernel)
theorem a70_213 : Prefix d60 d70 t3 213 :=
  pushBatch [0x0,0x0,0x0,0x0,0x0] a70_208 (by decide +kernel)
theorem k70 : Cert 7 0 d70 :=
  advance (by decide) (by decide) (by decide) (by decide) k60 c3 a70_213

end
end Twelve20


namespace Twelve20
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
section
theorem b50_33 : ShortThrough d50 [] 33 :=
  pushShort [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0x16ff6f77963f2f4c8df4d0a92ad1e6502af559422400cec536a],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (noShort _ _) (by decide +kernel)
theorem b50_50 : ShortThrough d50 [] 50 :=
  pushShort [[0x59c3fd13fb7798fe13841b40cf873b575d9a5af9fb95178cd7],[],[],[],[],[],[],[0x5e2491cf78e5de8cd0176c765bf2a5c1c6a544a620390b62a1],[0x17f3e142514711b7b085c1945b59db1833522cd3943ff00c8d6],[],[],[],[],[0x3f2267be0e4df36c0a4bdc45ca7b7000f3fd4554fc44b5d013],[],[],[0xcd92ecfeeda5d98ad6b0a87cb2aba1320ceb0cd3bab22e5d3]] b50_33 (by decide +kernel)
theorem b50_51 : ShortThrough d50 [] 51 :=
  pushShort [[0xb7769a29631e28642944d54c91ce5734c6e95faaa0f8550b6f]] b50_50 (by decide +kernel)
theorem done50 : Finished 5 0 := finishShort k50 b50_51
theorem b51_38 : ShortThrough d51 [] 38 :=
  pushShort [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (noShort _ _) (by decide +kernel)
theorem b51_60 : ShortThrough d51 [] 60 :=
  pushShort [[],[],[],[],[],[],[],[],[],[0x146a45e864c98433778bbf17b334a80f7748e6ff4d8f7b26],[],[],[],[],[],[0x2648010f3c00f4a4ce323a7586f3beb44e4bb18f637deb0f],[],[],[],[],[0x8d9af5c3d93df29b8d0cd028be2e5751e1aa770a08cf8aa],[0xe73a5d7ae264c412c7234d5c6f2a780ebb8df7fd4f0d2cc]] b51_38 (by decide +kernel)
theorem b51_90 : ShortThrough d51 [] 90 :=
  pushShort [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0x19a9abac3792f73829a500bb923412b2e33cb588a7f97c21],[],[],[],[],[],[],[],[],[],[0x1be1d7be3f91396e3d04304d860e5e457f053d3d99366459],[]] b51_60 (by decide +kernel)
theorem b51_100 : ShortThrough d51 [] 100 :=
  pushShort [[],[0x2b5d8eb1a20ff13bf5bbf9d69c93b03668fa3004a23a62d0],[0x366724783b4c79af94c54b0cf6a9a7d0e905987134e1eece],[0x16c210c82e29ac8c0e426452d4a96bbc552cca843bdd2533],[],[],[],[0x25089aefdeb8cf2c5bb368cef84b014a20c800bb4e075d4c],[0x303be5b8ad6b9b3f147c8ef6fff62d11943c98199952bf0],[0x111b7d731be17b6797f59452972fd415413258d0ee28749f]] b51_90 (by decide +kernel)
theorem b51_115 : ShortThrough d51 [] 115 :=
  pushShort [[0x135db98af8840f3b94fb6b785d320c456d1367b0a1dca00a],[],[],[0x2606f85c678d6192fdb5d5bb57627b87542f104afdfb91a0],[0x1aa0d4f5bf544c75a0b2e698e3d067ec6bcde6344b08c44a],[0x6798f29c8a48aa5c0065baa46305e68d33ce10649ccc4c1],[0x1e4df782aa66e1208b46074bad9e2393008ae374802e1e2a],[],[],[],[],[],[],[],[]] b51_100 (by decide +kernel)
theorem b51_125 : ShortThrough d51 [] 125 :=
  pushShort [[0x181ea30996f254eee9a5d85b01b853fd4bb3042352a6e41a],[],[0x2a58ff55fffa999b8ec34720a020c1ce61fb7a98814d9948],[0xcefe0c47b093ea99a4e3dac996288d012fa89de728a8a4d],[],[],[0x192da1a4d04872b38b6eb80218505b5c93598c56c78d34be],[0x6e0044621dbc6e36578644007d9cc5c8bad3ddad7402403],[0x235108b776d9bba9945712884bf7444489b2112908f8c81a],[0x81eb4a368a30fe0eff2d7cac62a643e4b1617cf542a6464]] b51_115 (by decide +kernel)
theorem b51_139 : ShortThrough d51 [] 139 :=
  pushShort [[],[],[],[],[0x668a7856b11fb23a8363ca2b69c82f64273d177d21fba9d],[],[],[0xe31bbda1ed719079407f8424d9b0e01405734ee603b356f],[0x10d30e26930df86ec94cd872c8d58f9070752e25ae19ed9d],[0x1c73923c05566777330c8c7773e75dfc58a4549d3f6e9f1e],[],[0x18533e50ee54127090398e8bcae5aa1851685be81fe9a551],[],[0x1565db1823e17d15fc98cf6f345e93eb2ee555f5d6fe1e6e]] b51_125 (by decide +kernel)
theorem b51_148 : ShortThrough d51 [] 148 :=
  pushShort [[0x212d613b0d46ccdd53ade97599ad3e95d917b7c26cdfcc1a],[0x26011478b4283b819f93ac772f0c718ca37a21623386ccfb],[0x21d04b535edcc1f6fc518c71d88947b7e93f490ea5fb335c],[],[],[],[0x5b1f385eb195a90cbfc3bc624421f292affde8dd5720724],[0x267896ee78c7e4a45eb54ebe751316d6dd91a4a8ef39243c],[0xd6042c4b997959e75a4589167b4ee49f3786c35a144c048]] b51_139 (by decide +kernel)
theorem done51 : Finished 5 1 := finishShort k51 b51_148
theorem b60_26 : ShortThrough d60 [] 26 :=
  pushShort [[],[0x1c93390d6c8afe42b4cc07d7ef2240e74ffbb2e3a995dde36],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0x152b994e580621411a74c5c00fec27623078c0dadb39e57dc],[0x12cf2845d9688ec9caea497b8e7bfb2f0749109734004f7c],[],[],[],[],[],[]] (noShort _ _) (by decide +kernel)
theorem b60_60 : ShortThrough d60 [] 60 :=
  pushShort [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0x25b98c8a86f694a5161116d2df9ed8c7de6a96fbbd123e18f],[],[],[],[],[],[],[],[],[]] b60_26 (by decide +kernel)
theorem b60_75 : ShortThrough d60 [] 75 :=
  pushShort [[0x1932d15dacd7029feeba2f03e2dd98a8bc4007c0cf03c5b5f],[],[],[],[],[0x197bba6b60304ef35a412816d8cd56af76d0f1bc7dd2aab71],[0x111411eae57830f15317316dda5c693f1b3ebf64736919c30],[],[],[],[],[],[0x1fdb33235565da479e1cc49147a94c8a16a05cae09313e357],[],[0x22a31464891aa341c147241fc9a61f03e8a3a88c27abbbb1]] b60_60 (by decide +kernel)
theorem b60_97 : ShortThrough d60 [] 97 :=
  pushShort [[0x2824af9c5c560998d3a73b0b5e61fd6a7e0ae2e11e9f8cab2],[],[0x7cbe8288d4fa1de59c947d9ac9bcf28ba0ae6666cd8693b0],[0x29845ce559fba774c67a1ee87b3644d270eb67966712d9956],[0x189af50c67425e3ee3be01233f3d88448a641d1b74ddd32ef],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] b60_75 (by decide +kernel)
theorem b60_123 : ShortThrough d60 [] 123 :=
  pushShort [[],[],[],[],[0x2771e4c748fef192ee2c424bef3c4c29c38d1b1a7411a7a3],[],[],[],[],[],[],[],[],[],[],[0x1883b6174e883de3b30e1951a0064b38017a456803f423715],[],[],[],[],[],[],[],[],[0x250decdb681d8f59fd2bf7c5dd97cf1eaf4d563a31c36293a],[]] b60_97 (by decide +kernel)
theorem b60_147 : ShortThrough d60 [] 147 :=
  pushShort [[],[],[],[],[],[],[],[],[0x3c6ec85624d7bdaec83da793ca13397d2820b68aa11df55a],[],[],[],[],[],[],[],[0xfbb2d191a188b527c0322e6af0c0bb07c235c910220ffd67],[],[],[],[],[],[],[0xe2606719e6a0a25cd6675588140c9597ee097bac9dbd5f83]] b60_123 (by decide +kernel)
theorem b60_157 : ShortThrough d60 [] 157 :=
  pushShort [[0x1dc722e0bd9fb21f5721acafaf0bfc2974b627a4f0e886fcf],[0x1ddfd4a1c9fdbe79708cd7706adc43088f89f1e1c52ae389d],[0x6c94602330b52bc540759893354c1ca844907753db7c138f],[],[],[],[],[0x28af749fec7e74945421ad1a38064fa7ad037fecf274fbd13],[0xa23f853075192dee3c764002e020c05f0fd16baccc2ac8c0],[0x202af8c2a6aa3c329e44e88cdaab1c660645626780d81f7b3]] b60_147 (by decide +kernel)
theorem b60_166 : ShortThrough d60 [] 166 :=
  pushShort [[0x6cc86c548284adbc224db2c07ced237af3d771caa66ea8cf],[0x23d4d63d919d2454a046849e28ffe1e586fac7447d58031ff],[],[],[0x1added661d3cb744fe2cb49e1ad0b2f3a84b86e7abf5a1dcb],[0x20de007f85cc4f03e128a3f379877e569c9e57a1c0ee4d202],[0x10c409bc14c07cfc9f3f33e8112e0d7d338e05cafd1e982bd],[0x140fcc3d17c57c66106561038ac22f3075478bd67e95e1cdc],[0x69a2682b0b5ec013574d8c407f3c57350a950dcc641972a3]] b60_157 (by decide +kernel)
theorem b60_181 : ShortThrough d60 [] 181 :=
  pushShort [[0x1bc1f6ce08b3a201fa9342449e016b675e7333bf1e8eeb1a2],[],[],[],[],[],[],[],[],[],[],[0x228db07f9566b58b00c04bbe9992e237c57c50114c926125b],[0x407c00a3a8d2c40e8dec1b02ea787abae42ae77eab948117],[0x1251bfa9a4f17318736ccce9dbe0407d312b10f0f17a756f6],[0x11bb74385a9bb309b07d726e795b0f6e62b028dc780359c20]] b60_166 (by decide +kernel)
theorem b60_195 : ShortThrough d60 [] 195 :=
  pushShort [[0x1ec557f5b0f7c875ab6face6e38f24caf6950b64ebb32d199],[0x92c1961c77292da9169758b4ee6a242f7806119f6faa771a],[0x1479c23e9027fb420ae4a778428d79ad2172ffcd4424aec21],[],[],[],[0x1d5c71f7283b9a9bae9f8ecf1574bc646575df92058182f7f],[0x6c7ddaf55f0780d731f6a23570aa8f31e2600147736ea0a],[],[],[],[],[],[0x1066f1784ab31e57a380bf0010cf2236be41432ad5e213e21]] b60_181 (by decide +kernel)
theorem b60_205 : ShortThrough d60 [] 205 :=
  pushShort [[0x1576a835546bd941641cfca23e11158ab06a0743a9db97431],[0xa3ccebca13d059695cc26f8301cd57e33ed1deb1baff3502],[0xa7fad4da8cb9c439354f5957c775509fa63bddf68deecdef],[0x769f20052dc418acc7c088beb167581c1ad067f87af2c0ec],[0x1596bd3a91e30d990c176cc59c3c6fc1ddc870ef34520b1bb],[0x5f4aa70fa721f8d18bf91c5ee2515678a29133868c841089],[0x14c83243c153af398d7e4fc376dd7b6f1a4d6c1f0f6fbed73],[],[],[]] b60_195 (by decide +kernel)
theorem b60_213 : ShortThrough d60 [] 213 :=
  pushShort [[0x141cc81cdce1e442412c015b069672a6c19c4738b42581a7c],[],[],[0xda0351eb87c06067d6bc0562937ef146d282e32fb966798a],[0x1998d5771ae9ad743d216d2003f01fede0a03a3c92a90d6e3],[0x16588297382db5bb3eea54d6ad0b885f6522214d6d0654d34],[0x1babcdd0d6ac1143b18cc7cbdc652cfdbc731116756f7514],[0x21d97e80b516ee46207f0699929322219a50e0ad1b3aa44de]] b60_205 (by decide +kernel)
theorem done60 : Finished 6 0 := finishShort k60 b60_213
theorem b52_5 : ShortThrough d52 t3 5 :=
  pushShort [[0x78bd7244924be322d0903cc88994bf19034eedf539718],[0x945111235a92d5eeb478d6b6f54bfd10d61f54ae9e0],[0x42e82ca5ed4594815b3f60aad2cdcb8e7956a5bcef92d,0x2d844a57b8d6fb43c3831a1e17e714611abf4927a3f1c],[0x7cf29ea31b25d923d6f0d6ec8558a8547c68fbed5d28,0x4db68f820cf95c54b5930d510f5dc9d44e71f98c9071f],[0x1204b7c1cef0938e008f1cefa1c9b126857c1529d8291]] (noShort _ _) (by decide +kernel)
theorem b52_9 : ShortThrough d52 t3 9 :=
  pushShort [[0x268a5db75ffef395d9e1d602c95aa5d4b61a10eedf9a3,0x7548561a446b2ce3b92c82c356fdf90b0741b92021999],[0x1d29ef8ffcc1dc0c1ba66e0c80d2ea63d37a76a9f82bf],[0xedd117ab951c0506eac0906ba4409ef14dc7a6f77e37],[0x5d77e6ccf287a2a8307a198120bf0aa2bd96fa18f6cdc,0xabe0788ab689dbf18a2a4b4844d53c28cbc1a4591bbf]] b52_5 (by decide +kernel)
theorem b52_13 : ShortThrough d52 t3 13 :=
  pushShort [[0x4814e01334573ba29229d417bc9ba05df3c282053dd9f,0x2a7b2f813aa281ee6a1adb8dcee2913588dddb12aebb1],[0x6932fad75d71fbe0484f55c467d04af2a69819774aa0c,0x1e38ed222a1e1eecda919cea5eb8efa145108d8cd40a8],[0xed065e4d55368aa6078aa7f7a4f0dcec5369569cccdf,0x59832480fa01423ce441dde87fa08d775212d9ced3e0b],[0x1234d51b24f2eab717975653826d90ee8248f640da39b]] b52_9 (by decide +kernel)
theorem b52_17 : ShortThrough d52 t3 17 :=
  pushShort [[0xcfac26fdce35b8a029a119bb95fe5f11c74241d1822f,0x410a8a8153fa72eb5502003a9474211592162a26c0acd],[0x4dca5ebb999198cddde465a0e2ee7683967eca51fe574],[0x643817e88e345a6648cf164973ee0ad72d777cdc5decb,0x35c74018d3142465bd928e6e3c12824165cf53103985e],[0x5d0738becbe79e832e48b2cb2dbc18dc4333a69cacbfd]] b52_13 (by decide +kernel)
theorem b52_22 : ShortThrough d52 t3 22 :=
  pushShort [[0x637f30663b873240a8bd2eb1c53baeec91afd33cc4edf,0x3d3982058c0a57787f0720465abc935468b14bdf8c0f],[0x45f2101622a39845db7538fa35b1c9347e83590a23c36],[0x62a93ec00276524e68fb8b6cf873d17535cd9b2e3ccb5],[0x17a2a77e623a4edf77db14743b13d00852088cae0c49f],[0x6aff9d66bfe5b8911de94f4ad53cbe522ba3e7c3c391d,0x3a9b4019f528f5022119754126a6c0b7d297bd6c53334]] b52_17 (by decide +kernel)
theorem b52_27 : ShortThrough d52 t3 27 :=
  pushShort [[0x7400c424bbcecd058e76473644e2a26f0d5d637cb69a],[0x3f3849dc690077d0fe2bd7195a2c5f5ac08d399a64fa8,0x33fec51c3e37612e63d43f432aff4517c0e379e9a86c8],[0x76160001dd16ab320f9a7194ee83e2e4ab686206a220f],[0x16e9cb8159a7a6476247b93cdb51a4953f5557d6f52c],[0x5f7c730e009f648b2e910d41d322c3559d31ae38d7e59,0x1b0dfca948e77fa43bc778e152cf7b0aff3dc5b9f964f]] b52_22 (by decide +kernel)
theorem b52_31 : ShortThrough d52 t3 31 :=
  pushShort [[0x34899d7bb4f518ee0fd17f1485858c851fab0f4d88eda],[0x7f58d0eff59b6618965d230fc2357c56c018acf079a7c],[0x28bc6c5755ac24852f766b1d8e41467352af01234b5c3,0x53ac56ddfece5505eb1cce7b84014c461c18fe2a6e2ac],[0x54947d5205f7483a96ae5a87d703370cde9ea494a2283,0xaa8ee0d8e835f052bbf3ab388093d8cd2da96d85391c,0x4d666120400a1583f303163569d8ca7b99c131d65805c]] b52_27 (by decide +kernel)
theorem b52_34 : ShortThrough d52 t3 34 :=
  pushShort [[0x41930ae6073312c3b34e86fc6d76f86bf4f717d67864c,0x1089dea2ae11adfd12e216f51c9e1b312eaec12cdabef],[0x56c4dc0a4d76fc9dd60b58884dc0a7da6ed0675350a52,0x4ce6982dcbe97a532d9f48a820f591a7cec251d8c345a],[0x685d2b6429dc4949a3170f3a243cfe5070f80279538ad,0x19f7431588a09bee972fd4e45e0e3ec1d3c08a45610a7,0x41d1c429bd23c95944635d8f8ae4693c08f4d4e5f5063]] b52_31 (by decide +kernel)
theorem b52_39 : ShortThrough d52 t3 39 :=
  pushShort [[0x5a38599568ae7b032ef8b74a4ecc91ff98b65a72e5b5e,0x2dc182eec7e42d5087c7bac626b43817aa9353d97a8d2],[0xd338dd458d0ef590586bac5a5ff33075916caad5b3bc],[0x81785ef632944b411514508f5a2a0610487f24dcb62a3],[0xd1a93d2eaab6ae941ccde2f0936b86f9a1dcc9b55044],[0x6afaa4d6b435a82a6df3aed1b0d98ef7b19b80f0f4698,0x7abd6da5521d75f27ac675bf440b8942afce2b416c32d]] b52_34 (by decide +kernel)
theorem b52_42 : ShortThrough d52 t3 42 :=
  pushShort [[0x848306438c8c2afac1288c77da9dc705061f82474025d,0x763fff5e1860b79040e9e852e73884644f0cdbce2a7d9,0x7af28a1c7b290d9d0451ec1bf1394b955e1169adb963],[0x43d1e1741c545b337639930f2a43d250edf1d0d5c63f6],[0x6f6a86ead9a7257d9ba840288c0269a8cc81134618abd,0x766786b977490b74bc279146192e359dd4a342eb91520]] b52_39 (by decide +kernel)
theorem b52_45 : ShortThrough d52 t3 45 :=
  pushShort [[0x2663265ed2d943edbb5ff58975b8e8e63d81bf0487198,0x700cdcd9f80cdc37191aea59803ca945eb19a4c48d683],[0x6c2a0cc1afa911c805ac724773aa83f0ce5b2938ec741,0x149daecaa487fb944a44f4132a91ed34e94f06388ea1f,0x34d26ddbd2028be8bf9b9aa018db87087924992a00f58],[0x272b504d2fbd43ac3c3e61ad3d443960f78af3ae0b0b5,0x59fb0441106e0b83ba0c84e407096e460a288a164af15,0x3bfeafddf346aa796096dcfa9db926e6a0828969d13a]] b52_42 (by decide +kernel)
theorem b52_49 : ShortThrough d52 t3 49 :=
  pushShort [[0x1f9c237cde5e6f4661d6d29f2cb22cae71ec4a27eaebd,0x1f41cfcd8677ce73e40fab26f792ac019ef15472786af,0x240761e92b8c4f23a98365c511394a5a92c0e3e939824],[0x4f429faf60e366a579664a7cc68688b9f9fe1442a1619],[0xd7a85a37efeb3bcc9df56aada8c8d95e764623a21ea1],[0x5b2d56f63dda130acbd9596b74b9758241e5849e8103d]] b52_45 (by decide +kernel)
theorem b52_54 : ShortThrough d52 t3 54 :=
  pushShort [[0xed96481b1b17b33c7561b7725bcf0a4fac18d1c1b5da,0x722682e0e4d6e311377d165ae139b7e4133f93e0c92a0],[0xcbcbc26851f8b96d5907ae251e8e728ec703069e1b07],[0x3ed4c44c95b7b62fe268717bca1470f479a2fa43508bf],[0x56c72f0cfb4761fcaef55d7a852f70c9efc1ae75a4499],[0x43d474cfcb5d4e2ba93e5b7f997f2af866d4b7839018d,0x5aa0358c530aa306eee1cc2dea1f225f3fb5a8b905f67]] b52_49 (by decide +kernel)
theorem b52_59 : ShortThrough d52 t3 59 :=
  pushShort [[0x2b85aa1dbf171aee797bcca4678d00a1e3e53a9a0be9d],[0x88bd0603b52891e38813a0e5212d797d462ce51c8f36a],[0x350f688008fd394d30095fe7f47f71d9516c39f947d89,0x56ccba85a5325d280961bf59db8c49360628f0c2df1cf],[0x61928f355510bc36f073bb4fb4075dc9a2cb33e5d2191],[0x200114aaf204a5784ef8d71674aad777c124c6222f15a,0x13ba7ff078f60c1fb34ca6174d44a9cfd0ccea09b8cb7]] b52_54 (by decide +kernel)
theorem b52_66 : ShortThrough d52 t3 66 :=
  pushShort [[0x2512b5ff5c7ee6324b0ab7080bd04d22ba969056af4dd],[0x2f565fb5788462fddf7d015d352c737a8961fd0260c50],[0x200ff339f6e19b836ca834db9079379dad51fcf3170e1],[],[0x65d8fe572d9c6c609c09c4ba5783f62085b162d5390],[0x23c849a3b5c1c620ceffde4b1c0d7f62bc39731d2f2],[0x5ff6b4e3c213477d0fba9429f7438f4896438d3a838]] b52_59 (by decide +kernel)
theorem b52_71 : ShortThrough d52 t3 71 :=
  pushShort [[0x6fe81e8c5562b528a2fa2e9af289614a3f48615b3fa45,0x1a61efa3009935d80e4235432c64de2521f605c80f38c],[0x1c83e5d57d860b4a95b41d0292aa35a66383daff5af22],[0x5d1aed9f3c2e4cbb0fbcddb790cdcfca31b0071c10510,0x66a19c69ec2a153a2d43869b620221d96929f9231e093],[],[0x95e756046e2e442e9e543706587bde1b99efe82b488]] b52_66 (by decide +kernel)
theorem b52_76 : ShortThrough d52 t3 76 :=
  pushShort [[0x4b63342459bb90177ee5cbfc6711f42b63b577eefec],[0x8b5ee754fb4b3b5053d1713147c725579cfd4380f64],[0xe572a933b05c7685e7905dcda8c198535da7b55c295],[0x7e1786d53cd8a4e1b61529ec99e0f3f08787a82fe79],[0x6004c64c3b29aa6297042d38877c21993097c8816952e,0x69c81c27b6305c54a84f54649999a12c69ef48c02bd2]] b52_71 (by decide +kernel)
theorem b52_81 : ShortThrough d52 t3 81 :=
  pushShort [[0x1fc56a0dc3ca7155289bfc743cb50bdfd5ec8a180a5fc,0x1789a568de37e0ec885bcaad737aaa268d7325c28d3bd],[0x1226f0a818f44bb49d413c6660fa9a6d8e7efd41f7783],[0x1577c4d611f29e37c8c6bc1b8dea5cce453d06675f560],[0x1481492fcd2f0f3dbaac472bb3508deffe7bcbc6ddd4a],[0x20b67fe936edeb24e9edd46067dd06577e386d69052d1,0x353f4e9aa056d497b518d594e95cc310ae4428583bbbc]] b52_76 (by decide +kernel)
theorem b52_84 : ShortThrough d52 t3 84 :=
  pushShort [[0x1488c47d69152a79800e53620af3477bf29edd4437a1b],[0x414814ccf25cd5ef1f3f04f9887828eaeecfccfe5d66d,0x20c708b294f7b36755bbb2ebffa2d8625b0ba0bd98172,0x754bbc40f497d6264c769120bc1ec471fa331a9412f37],[0x5a93d129fb864ce3acca6dfaa078bbebb972255a42921,0x768bdd67266ed4b4414d4a1f83b321f3f560017bad38f]] b52_81 (by decide +kernel)
theorem b52_88 : ShortThrough d52 t3 88 :=
  pushShort [[0x6aaa12d25cc92aa78899f092f9f4fe9db26860d4a83ac,0x50c18a0658c243df497a9120d82304de62447c9bc9ca,0x2234e1dfceda6ca93162c25e5f8c7c48cf2ffb857fcc6],[0x334ab436d0d7d67d16c7db5fed3c6da97337a506632bc,0x1188684f7045aa6b7605d8c40f5bbe465d14075517da0],[0x47e7b8188b66f24d65b0139f3bae967e386d4279f1ef0],[0x844153402c8531de36cdadc88f0fe66cbf24d7edae493]] b52_84 (by decide +kernel)
theorem b52_93 : ShortThrough d52 t3 93 :=
  pushShort [[0xd30ec1b56fee9a74d87fc5ff30591c855435af9137c],[0xb25e28e0982f988068e7da9b2cf9c10bb1ad4297bf6],[0x4f19ee5736b24a58b847ce53bc982e1829a4beee2b84e],[0x4c367cd01a5c5281d32b76352a4dd80dc384dce0df30c,0x2404a9ee120c71c3bbabf1f1ed3a16f95124203310213],[0x63faadc95f48eef8805fbf248246497482f3bb6426004,0x4196967baf4573a271adf467f88178761965c2ca4b072]] b52_88 (by decide +kernel)
theorem b52_98 : ShortThrough d52 t3 98 :=
  pushShort [[0x1747360f5edfa1c8c16bb3eba25d23c916c9239ba1580,0x54b3982fa258ed18ba1edccef695c915e14b0cfda7e30],[],[0x59fff812baa46cd161ced217e419b258099deabff0f25],[0x46b47f7b3593d5c5b82260e163971ff7d6e40815edc79],[0x10df97c5ee6715c1e67b2296ef272fc254b95ef04114b,0x7c958f2f08774b1aa3b0a262d3943d1f54aa40f37d2f]] b52_93 (by decide +kernel)
theorem b52_102 : ShortThrough d52 t3 102 :=
  pushShort [[0x18a80893ae05dfc1fdb91ec22e72f8584e06897fab58],[0x466265f026a4b121e94f67ec714f3f16f4a90db3351a7,0x1452dfd1edd5a97052b131da32c48904c2dff7cfe6f8d],[0x14752b32031b8c8e00a28b29cb5f7674cde319641b8dd,0x3d74250c07aa6727b931fd14f9ad5e80ffa853bf7a367],[0x8ff13c85232147527f274b2fd0d2be57ee858080806e]] b52_98 (by decide +kernel)
theorem b52_105 : ShortThrough d52 t3 105 :=
  pushShort [[0x37f759935899f94e4a35988e5fd42ba133c2d6dc108ce,0x6a10bcbebb91bbbdf7a4e7e2cc54c4ba4aa437327d160,0x3dcbe6a403d4451de5a3029e8a58d50678e974ceb0668],[0x2a672a9004567a609f6ea48eaf0a6ac7f8fe03ffbdf70,0x24bc939085e624001fc2d24c8ed14393e5d5525f04bfa],[0x5a489901ad99144b585f84b82088c8cd4609ec09dea2b]] b52_102 (by decide +kernel)
theorem b52_109 : ShortThrough d52 t3 109 :=
  pushShort [[0x35db6c1931553c9f2328b57c50a5749bd34926fcd819,0x2636796ab5c2540bd7d73a4832dcea32829e49843a790],[0x6a1d73d706645f6d65e228b2340a58f2055bfdff5ec66],[0x56efa9e931c385f61b7ff3f7395f4dd010a8bb24a0f6],[0x4fe2bd598c5608484ad0380daf07394bdfa7e5a4267c7,0x7428e7605391c31e1e18bcd82eecc25cd2d312f43131c]] b52_105 (by decide +kernel)
theorem b52_112 : ShortThrough d52 t3 112 :=
  pushShort [[0x3a8685058a71452d626401f2dfc95a15a4b2629d6c905,0x30a9d40df3eb75f2870f75e0b9bc6c2c5df0ea22d17c0],[0x340f34ebdc4c6921647d40a91f8531ab464c17123cee7,0x2e8f7c63adc3ce1b598e65b9de8613510c4ae2680ad7c],[0x4067062cdad7b2631960b2d17f9e25aa47e3285ad1414,0x141349d0440d592e038f55ffd1fe177dd8ed37765bf7]] b52_109 (by decide +kernel)
theorem b52_117 : ShortThrough d52 t3 117 :=
  pushShort [[0x42395fafe9218eafa2cf27b2aee6a9b0829a9d7da478d,0x19c41f6342d47d960ba226cfc0c8ab35fcf28bd8ae64f],[0x4d877bbe688978d3681faa2c8bebd765264461c9a4f7c,0x5d770b862ec809a58b94a8a233b6b83dffde6e983240e],[],[0x1ca0d49333a4b9b6ec4a912a04fcad5195fc16e844f3b],[0x6b07e9fe23a78430978c0ec312e236a0bc6a12b9838ef,0x56928e597a1874d5b2ff8bcadb5821b9918a23fce9da]] b52_112 (by decide +kernel)
theorem b52_122 : ShortThrough d52 t3 122 :=
  pushShort [[0x1b16745952a8f3cddc11b366580341a93eda3a4712f9b],[0x76e73d1739075057e953410fe6dea9c5ead31b99137be],[0xcfac71772212a9b5011f5baadbe543fb11919743873c,0x1ff712125dd8d8c6ead88ce7d4d211938362557e25db8],[0x115a6bf78882cc8244de946d01f87358a074ca5a25385,0x2e24b864a5960da64b7bbe2dfb5928548cdb230904d0e],[0x1e296b486996cdcaf6c3f0b8ac95c0c0b2bafbccd4c76]] b52_117 (by decide +kernel)
theorem b52_125 : ShortThrough d52 t3 125 :=
  pushShort [[0x5da7035b7faa9bc7c049729381248be84c8f3a434803c,0x1e4f4adfa7d027015f076ec0a42d6f5038f6a236e839e],[0x741098a873e2c8689025cc05e3afa92e011ce5c8a0c8b,0x40200d3b6c5405dd79c8b54d3f7c4ae02b2aa74fca28b],[0x67b9c4b89c2d3180f00edd229a1080eb435fd37245064,0x4d71153f9635458ceeb1a7ab7f08b8259c57deb51e3fe,0x1a18793b4d8ff18f9098acb169030956584474f8589ad]] b52_122 (by decide +kernel)
theorem b52_128 : ShortThrough d52 t3 128 :=
  pushShort [[0x75a4720cb677b25d48194317a5bf09ebebf3270ee63a9,0x19b8a31d8ec17b48cb75b895f8787160f8b526902a7f0,0x4d5e415a7ae5b3d4cce1e8882a6aa3eb98679fc455af9],[0x7ce397ce7a9545b39fcd8ec3129b567acc674f97e553b,0x6ff8c09789df5b913c5cda5d5b6a574464f6ebc9126a6],[0x16e4825e31af33df5f07c6c72fbbd9efcd8ef2b9c60e,0x66403bfac49c93cfdfd4d8c727921f7f08f6b2363211a,0x537bad233215bfc5f8d403bb4ef413edf68d3224ed92a]] b52_125 (by decide +kernel)
theorem b52_134 : ShortThrough d52 t3 134 :=
  pushShort [[0x5231b1ff79a9d86b8042ff7b57f996ac04c462f5180d0],[0x15b21e61884955fc00fe05d323370d680b143573dc404],[0x686054708ffb2e257ea803d64feaadf3114c9cc50013d],[0x8ccdeae6edd3e570712647a448997d8b6b71a82cbadf],[0x4c7eb269dfc2541656aafd10e6af985eb1aadede08f92],[]] b52_128 (by decide +kernel)
theorem b52_139 : ShortThrough d52 t3 139 :=
  pushShort [[0x3582c8e2ae106faf6e263ff2df4e031303e4040569006,0x1a78259dacc6d1b46050ca2f653f2b7eb0c893b9a3430],[0x69925e6174ce965c07d8cb2a4beeae8154f135d67d932,0x34c6983ff3b66a0f3084d49d9b03c54ce7d37f387f553],[0x379525f7856c3c81eea3bdc9bdaeff3685dcfa035221],[0x615a19e8a6f0e85de4e6f050d3080fe4debcd20dd210d],[0x3af556a23bf0af2d71420382f59d4eae2dacc62def06a]] b52_134 (by decide +kernel)
theorem b52_144 : ShortThrough d52 t3 144 :=
  pushShort [[0x2e98139055762f9099b13fcfabe013e4fa1cb1bdc2a34],[0x65358ebce7453c617abfc8acc048eaab15b2555bff2ed],[0x1584207faf1758102211ced952cf1d9a42c18a47d93de],[0x467b5d5a41278c6f65300597a6d0f851c221b6bf8edc6],[0x40bc3d8c12c0dcfb4ba14f0aa56026a304aff54503b9f,0x1447fdc648449477c309349d9e091d2371e492d9a9b4b]] b52_139 (by decide +kernel)
theorem b52_147 : ShortThrough d52 t3 147 :=
  pushShort [[0x226bcdbf43c6442d17cc1b668b5e3b943652f1093dd8d,0x4ece36059f8bbc6b63d1966c22a8c333b29ad72425e8b],[0x19192dd2831a404728f3452118d8687fac6f89b01d68,0x1ca9a37c0661f7bba05499547a5e3b95fabca386ba314,0x7b158563104e096d453cb35b249c0ab7e2aad9ad07f6a],[0xace436e03873834340abaed3d7b8b7c6ce0233bbad9]] b52_144 (by decide +kernel)
theorem b52_150 : ShortThrough d52 t3 150 :=
  pushShort [[0x6c53346c3c61f0d28105119707a6f926816cf7e4d1d30,0x1799f07b5562b486c2a213a18ae207ba3afce2e8794d,0x3219d2398ef2263f601ab4498b7059e0143a42d81e1b],[0x4856b3d4c82957e2dc3a527c796923fd763024d82bd73,0x72c3f5c3e9989e187e2f2724db33807409eb3c8f88351],[0x446940003ba9321de43cb9144eda7da787b3bd5da2f4b,0x6a324d0049c18ed8d84f6dd42038c7aef7349531c3a69]] b52_147 (by decide +kernel)
theorem b52_155 : ShortThrough d52 t3 155 :=
  pushShort [[0x38c57336650dd46218ccc51fc091c66732fa0504276d,0x66da1a247f4efd3c941b7468f02706ca8d10e9caaba55],[0x485def45ed441d01ce63fabdaaaf273e79054882631f0],[0x6469861630299d54a8827bd8d9bb0048bbe83eaa2c1dc],[0x8596453c2b131d4055e105d885d1ca9ef2de81c78dfde],[0xce82cc10b4b9941e7d48941d138eff024c53ed109e4c]] b52_150 (by decide +kernel)
theorem b52_158 : ShortThrough d52 t3 158 :=
  pushShort [[0x5f57f53ee82b98f7b0ebd3bf3b88b0bf3264b5cfcebe4,0x47fab5baa2d334efc87ef11782e9cccc552b43ca8f161],[0x2dffc021c8062421809c58ab0fc45125de5eaad0c410e,0xb017fac302d154cdf56c81fa9f5fe4618cc20de53670],[0x2b6bdae4d3cb4adfc406b05795101b4ae979a635697b6,0x14c3f6cb9f5486d21891f0f07688574730b0cf1992415,0x1d4134b92de530bb3231145f82117ea757ed892ba1597]] b52_155 (by decide +kernel)
theorem b52_162 : ShortThrough d52 t3 162 :=
  pushShort [[0x85e2026be2fb280a73d91e43440a42f4cbe3689304a8,0x76567836d55ea8d4f3c112afe6961647dfbe5be9d8517,0x1aa9965f525f105c408ba6e69f4cc60d209f44929080d],[0x894631ac703b6cf050fe786e8a5229e46562f8130760,0x5731c3000a571a0d373f93512bd66d76d2cd7a9a7a423],[0x85fc1a94558ac4dd539801247e132d68854cfaef414],[0xd53ea33efacbc3d0afa5e8505b78a51a069bd8afcb8d]] b52_158 (by decide +kernel)
theorem b52_165 : ShortThrough d52 t3 165 :=
  pushShort [[0x478dc2d4f7a9d720c1757a066656c92ad2b8b5b088408,0x13a4aea7aa9523c6bf6fc90c61b82201d3f74a9c7c618,0x67e98d2c98f4825bd01eef8fb7c01b7c5dbabdfa2937],[0x544bf2a2232eb0f44afd62fb0059ed172d4b65fde4aef,0x78a186af4814c59d1a0f29bb91add89c065961ada2fbe],[0x7685f237817d9646a7239ec27a906796a4c41b4a98ab3,0x2deef50a0fcc934cd22bf549a0056bff614990f9de543]] b52_162 (by decide +kernel)
theorem b52_169 : ShortThrough d52 t3 169 :=
  pushShort [[0xadee16a37c4ab14b46f163fb57e478d86ce7ee965ade,0x3f7d47eea6f9cce7e51e2097c685e9acc770beb776a97],[0x4361c03e254144100c69a959252a5a227db58b42e341e,0x80960c72a1adf159a93c165c7837c66dcde835bd29fe0],[0x64b669846765e600bafa3c2aac43820a6de51cadf8de9],[0x1e0cdc5ea1567264997e92cbb38c15fd02068bf79794c]] b52_165 (by decide +kernel)
theorem b52_174 : ShortThrough d52 t3 174 :=
  pushShort [[0x1fc3efed862095699f7658e2ffed1a7ece78b5672c391,0x3bfed3ec552b42b9274754759bc3e4b23dbcde688ebc6],[0x10642aa29303e0b91f9dfa3854efdedf0a3dcababcc94],[0x3b0c56e0ad0d58a266d185d1be80bd7429acc16bf9d58],[0x17ab6f8486f024560b861140cbfe287491608289683ef],[0x8ef927098df404c08c72eaa83e91a4d4fadcfa12890d,0x7cc15f2b957eaa7af44f5e88cfd53ae69c7d0c518ef3a]] b52_169 (by decide +kernel)
theorem b52_179 : ShortThrough d52 t3 179 :=
  pushShort [[0x4d8cdd8fc1b188392c0ab6513d30fcfd4d0b8093cdca2,0x4ae7dcce74e41294c6e2c83cefc1a6eddee14153e6f2d],[0x3ccbc00b8e649063b9783c61075b61f70a9a209f9e7f2],[0x5b5aeef7172f11c0a45e35d91b4d0e932460198e78f8c],[0x5c07c011436407b2daecce5d9e0341559699f51652645],[0x5456c3e06bc3440be4ad4d4a53e5b2bceeb854308fc8e]] b52_174 (by decide +kernel)
theorem b52_182 : ShortThrough d52 t3 182 :=
  pushShort [[0x41feebbc16e75fb76b665377c2b97c8104e8737893484,0x7290a4bb6553d259803e30cbd3e4d6061d1874ac28e4e],[0x5df91edee9e08fa79795696e027def44e1d4df57cca55,0x2ae9c5e63a1965d3d3c756eb82dfc07a5e096820acdd1],[0x486fcbc05c0536f14f6ce954bba7db913afc7ec9f20ff,0x4f181184f9d80c3f8f33bc2112ce04a7779f5a30997b8]] b52_179 (by decide +kernel)
theorem b52_185 : ShortThrough d52 t3 185 :=
  pushShort [[0x5b5cc112b99a2ce1956903785295b360d5fc63476e315,0x2f75907ff34317934e06bd5ede30b044b4e7b0e1e626f,0x50ba1efc3b4ea6a52a0cfe2aa627426aded5e48db4760],[0x917c85e201febbfb0a94aeab538dcae11bfd51bb7347],[0xf1fc961bd945d20cb9fecb96c804db498eff4cd387ef,0x76c514b26068d69f43c72080f94cdaef12be80df7dfbe]] b52_182 (by decide +kernel)
theorem b52_190 : ShortThrough d52 t3 190 :=
  pushShort [[0x6ab60e06ab2846ff9b651c514bae2c30c1dd37f245bd3,0x2b270547e81ca90ea7ff4623defef06d456673f9c1297],[0x785d92cf625f1e9bea16f7c44804390eba99e46b2415e],[0x19f698fa8bca957ab69815fb60a699d35b1f723d8777],[0x3233359a6470886741a897f6c93038b87fd5cb094e65e],[0x15a4a33527f80a99789a5e9f9b81e80846eb144587ad9]] b52_185 (by decide +kernel)
theorem b52_193 : ShortThrough d52 t3 193 :=
  pushShort [[0x1f312a07bac184718063669b72b0ef86574b301cc8e5c],[0x487bfab8ca688433e9b70832307d10169767ca347ee5e,0x1220236f5e54705f9f23cfa837f269c89e0fc98db16ff,0x5a2f910b56d5365f95944632fc13ce1b6aef0366a9747],[0x3d7547e9384d4fe7357413ae208f9eaba2a5f7b308030,0x59beee212e22a7519805eb686761cdb00ae6b0ac66775]] b52_190 (by decide +kernel)
theorem b52_198 : ShortThrough d52 t3 198 :=
  pushShort [[0x56cfae63c267012855febdf4734322b38e6c0708188c4,0x2b2d23309b9061aa9a8d6a8ddfc159c3a67595245add0],[0x2e51f6b6dbc23316c4614921d4250e96d0e4b43a54e8b,0x14b02fa09e604853df12bcdbc01f420c416afa3eaa0ff],[0x288c396e04ef11dd32751d9199413271494b6f0b3d141],[0x54510bdf8a7e8471931aea4523f1e6a939cc7233fb737],[0x5476fb2f8cde04afd06692ccf05a684b1cdc3c7cf3b67]] b52_193 (by decide +kernel)
theorem b52_203 : ShortThrough d52 t3 203 :=
  pushShort [[0x5af51ca2e5d40ab79198001087653405c83a5be7974c5],[0x197ad5c12cc26135aeef7cc37b9c042d1a62e669eff32],[0x17b2570289d191f6aeb32813bfd896eba1b0ce6ee30ee],[0x10873b76d668e88f6afdfaf53af5eb8e1f28c847998df],[0x47024305fcb5391446996790923cecf31dbfd3d76534b]] b52_198 (by decide +kernel)
theorem done52 : Finished 5 2 := finishShort k52 b52_203
theorem done62 : Finished 6 2 := finishLast k52 b52_203 c3 (by decide) (by decide)
theorem b61_6 : ShortThrough d61 t3 6 :=
  pushShort [[0x65b4d256ecb866c4c34836a312df2d16e685796f139a],[0x2c570fab3a7d835cc0c5260205f4b906a88062b0ee9a1c],[],[0x5b1366dff630d538a93ed9e051a7675ad97e2320f6a93f],[0x36d2d1c24187f0a917aeb48833e1f4759a7104f062ea62],[0x41028c0e3b2629b316ac6f3d5ece6171560f557fbaf4c4,0x2637c1be37ab624173eecd6758640a3bcbc191c4a0de7d]] (noShort _ _) (by decide +kernel)
theorem b61_12 : ShortThrough d61 t3 12 :=
  pushShort [[0xb92cb1db71376eed7a2a0a2ae67013eb1551544c8aaf0,0x5a693f612506711e5f5047914bc26ec9d1990bfe00923e],[0x143bc842bf065a6dfdeea1ee3146b76ccce63e5f396d8f],[0x9e522c72df5971f0bd598053491f5e1d2ef841c08736c],[0x63609b315558853be6c2689e1a7b0ea89e64745c763ba7],[0x20cac95b554253d2519463dc6405f308dbce0d62e3b909],[]] b61_6 (by decide +kernel)
theorem b61_19 : ShortThrough d61 t3 19 :=
  pushShort [[0x3a7fcb82f8dc45716dfd1e0d58bfe523643bf3ff8b8a],[0x280b3ab95b2bc70b618af4e16473c01551db5339792ba1],[0x2876300b74d5a76523ec068ff56ae6905588a317caf5e4],[0x17722edf556e4596368d75dcd7ee92c31cfab5d0cde48d],[],[],[0x4820c768d2daaf9bc54a4874b5a25d9511884575a65e]] b61_12 (by decide +kernel)
theorem b61_24 : ShortThrough d61 t3 24 :=
  pushShort [[0x537b3b04c344da833396da83d0b829807ac9923c7179],[0x860c8fb1aa95a23b0e20b4cc6ad6d26e2c3caa7cd1a5],[0x6825dcaeced2242af318b25739b7780c7c5fdf4962bc],[0x2c5a672c0a38efe8d08df46947da84c090a935a8ae7c],[0x51ed8cfa3a8505141e9adfbde238376d44d0595bbb24e,0x1172b6b007ca01b00a56d1c9e0db3254c08cc9bbe401b9]] b61_19 (by decide +kernel)
theorem b61_30 : ShortThrough d61 t3 30 :=
  pushShort [[0x4253d83e6fa10ac2b4be196fde8a2282e993de1fd10bd],[0x67b7fac9a216af3277c19fc2c11d6b3f4cc98107bd0ec],[0x1dd59677487db40a3e4fc4c62ddeb70f5e3ac8669c892,0x4fa17621cae17aa7ac0661158d1de1cfa3d8f9a0751d81],[0x172e63e86d1bce07a49fe45a664a70df3d48610c1c96cd],[0x2a75a392c0e95fb1fb3cd78c977d7d4522d3b323eacd4a],[]] b61_24 (by decide +kernel)
theorem b61_37 : ShortThrough d61 t3 37 :=
  pushShort [[0xb0a9be4d783dbe675c7fda197a445304ad0a97d6f661],[0x619aac128de518cbfd82a5efa1cf035e1816a1e0f12f],[0x43bf247dff8610322db2fb981c63fb74fc2e5b229b0c12],[0x2b1fed3ef6b45d4965c3dee18d6de018dc3375799c466d],[0x2a1b5d16b1c8d7dbd0cfab8f967cfd29f4c6343740673d],[],[0x27ed80f3d7998316cff0eac1da030e6cffec84afb87e4c]] b61_30 (by decide +kernel)
theorem b61_40 : ShortThrough d61 t3 40 :=
  pushShort [[0x3c09964ecd3af9267e94b3fa66a6a717998eafa2d9f546,0x284a01b09a3527e00d1d2dd723d0ac70d296eb455f914b,0x2215ff4e1faf4cbb0fe718e352e618c47ed268cf6b08be,0x2011cae14693c79d2e0384979d2607c25c2116aa8af370],[0xcb37a480459fda5647323a5f22341f3c4cf43afa4f203,0x5717029e41bbdf4ed2653759b2d204016d8a846f2283e],[0x56b842131f8bc557216c18c7a65d82a4a4c2a7ecf9700d]] b61_37 (by decide +kernel)
theorem b61_45 : ShortThrough d61 t3 45 :=
  pushShort [[0xb346bdc3a0644607478db8f575c4bd11efe6d213308],[0x156b0db2da4e6b5470e89b89986c186e1e5ba28e72630d,0x1193fbaead3fc138a0e0df0372c6a86e7097886d4180be],[0x2c20a41581e69c218300509799961be875914e55f97661],[0x2cc4e5ceea4d34f18a303c2a20dca958f93f6ee454cbad],[0x26649a8c44589d7c099550a0e18a18c29d1c580a05199d]] b61_40 (by decide +kernel)
theorem b61_50 : ShortThrough d61 t3 50 :=
  pushShort [[0x284ce46b6003335342e8106774b16bd53ecbb6d7e96481,0x3ea4a1f7d0854978d45e8f83455327a4d7002216953077],[0x3c2f5ed9035e99e32ddc88177f7d0fddf97451b75e01fe,0x5782c8b9c3fdf39792f07e219c73de11d1d404626c166a],[],[0x15b5cf909052b6a0c5872e16db0652be6ff4bae864351e],[0x1ede405472d9157493d86dbed6ef44faff7911fa069c9f]] b61_45 (by decide +kernel)
theorem b61_56 : ShortThrough d61 t3 56 :=
  pushShort [[0x3d7228192db3bbde3b8cc946bf8813676329aeed1adb57,0x4cd67ef2139e0220e06dc1a50516acc6f1b65959a240b9],[0x287c89be1f94bf3cd92e1fb4fc48a2e53d1f78523b014c],[0x2640f78bd621c5dd5eba7ed8f81bf7fd3851884ed1cfcd],[0x28c0185fc1875865764914c78a74d36a240a278be04041],[0x1194d75cb0e1fd0b088456720fc7e580814187377fe781],[]] b61_50 (by decide +kernel)
theorem b61_61 : ShortThrough d61 t3 61 :=
  pushShort [[0x5189a7c658ca772ee42b42a648811e3b3f7c4057e3d5b],[0x2b465e9df7d5803dda945bdb411d05997d0c1dbd9f86ae],[],[0x5b98c2e55d1dc652a38768c3a8ab9b9964593d2679da60,0x5c20aec6bdaf7d8fe1b59eb748e8d8fd172f85378bd7ff,0x2b18c8891d80333caaebaad693b23780d4b6c964a21ffc],[0x4c4b07d09054fcdee4e0de35b46ef3c4887cb3e68d4153,0x6b448ce0fa3a8c5762b22df2fad5ecb7b646c784d772e]] b61_56 (by decide +kernel)
theorem b61_66 : ShortThrough d61 t3 66 :=
  pushShort [[0x2c7f5b789a2ca176693d5ca21dff940f94c0fb13698ab5],[0xdd4951de7b0b92455707257b1f4bf05f48a936c1a184f],[0x26b62f1b572d413f9c1a021bc44c4e5b7612d726709e0c],[0x18a5f5912fd0f8bf7c504e0df8e12f90a18e1bc8d58520],[0xa4516d50ea257f17f4e8695b576bc280fca9d4e1b483a,0x590c1d441bc5afd756be1ff9190f877c86303832914d81]] b61_61 (by decide +kernel)
theorem b61_69 : ShortThrough d61 t3 69 :=
  pushShort [[0x44c15d723bc315584478474065e67d3d81e46058da5991,0x281a075973fff61601aa25c51ebc2a595f835bb76e7734,0xe7240d5864370b1228ca73201caa69cfdb6ea76bacefc,0x4fc5e86ba841154a7be4578ad5022a8e7c268e5001aa62],[0xf83a87a48cfbe6a5e96befc08d44c9553d1008c27cf53],[0x61f37d52bd90c41320b46f6628b2b1a23f79bf32e5bcb8]] b61_66 (by decide +kernel)
theorem b61_74 : ShortThrough d61 t3 74 :=
  pushShort [[0xe0b8a89ecbecc323475e570b59b17a209caf35a4d3460,0xf74863beab802208570bdc838c673f6b10a83f32bed1e],[0x65a1002d1e4343c908dda236b01688ff6fb582fe5826e9],[0x334721af8758ad3f4415ecc1d1dd9d0d12d923089b41bd],[0x18a17259a919bb0d74f33ebe848714654dd2b8ad9db76a],[0x57d4e1d601fcdd85c96e65fd56ecaa06e95f10e3d2b6]] b61_69 (by decide +kernel)
theorem b61_80 : ShortThrough d61 t3 80 :=
  pushShort [[0x31717299805226ac4f09384927d714c7ccff27e7eb90],[0x5837cb4658012433e385d42bb6e7099c9828ec12cb8b8d,0xf9bde775f310d5f372c92d95f704ff9a482605322162d],[0x8550779c4bc6704a129ad2c7a50d1d4e58d668fd564e8],[0xf2fdf5d712934b68e13ef2144679ea6bfb499445ea0a7],[],[0x6f552361ef3423e6ac49030477ab0a8cb387d63a0f99]] b61_74 (by decide +kernel)
theorem b61_87 : ShortThrough d61 t3 87 :=
  pushShort [[0x42df9f816f301be0e10606d1d314e55d46df874944b8],[0x22163a4e84c0a080099d5c80508904d08d6d57a910945],[0x2749316c2c137b2ce464895a66169c4a5530f506439ca],[0x46397311d83e104ed31215ff2026ca2edcea1b179140e],[0x3926a1a0c3c3495d55b2998cad1c718da81a5ccec5a06],[],[0x572a6d705f149fd9eb1c124e9297c2a3633b5d898bd3]] b61_80 (by decide +kernel)
theorem b61_92 : ShortThrough d61 t3 92 :=
  pushShort [[0x4f4767521430349ef37f5342e9adfb06f2d824e7d33e7d,0x27074ab44e5a6c62bb266af0aa1fb8ec4270645112326e],[],[0x7692694326e48703120cd54705a2b0b36dace1ed32ec],[0x5df68711b33568c7f51a1b692fe090171055cefff3ce5a,0x480ae61a3b1d82ec637a40db5bffa6b634b7773fcedf6d],[0x2a700132bde3cb06de52e236c5f40878aff3bf181890e9]] b61_87 (by decide +kernel)
theorem b61_97 : ShortThrough d61 t3 97 :=
  pushShort [[0x4726ad0c27319c8bdca4f06114efb545217115bf35f8c,0x54adce9815da8f6ae61b0406081a0cfde5518ad2f52899],[0x201c4a964fae6e4fa437beb95650b48812fffe4f4ce02f,0x25450cecec392d5d31eed86b6ba3e22a5c28348fd431f],[],[0xb1b82cec1450183cc084b35947ac9007e37b0b3dae2ee],[0x5764cc48ade9fe7438de446a0b6b3ad7a127d07509d6f5]] b61_92 (by decide +kernel)
theorem b61_102 : ShortThrough d61 t3 102 :=
  pushShort [[0x49ddc9a121a8df77a43cc09a1b35634d7f5b7039c33d4c],[0xb1fb7f8bf1d10f9833f714c29497561da2acbac6c1a8],[0x1630c9c96e20169791c7489916646760166ba7b0d65c62,0x64c45e2ebbe803ead762af7eda3226215ffcd978ce9d3],[0x1dc2c07ed221b7f4b5b12f60d30f1fd5c3503d638a07b2,0x398b6765d16e797db7f8ae4700556c0130a55b6ecf25a3],[0x27d0729fef23cda9ba6c66f85826c1a635c3ed4a064af3]] b61_97 (by decide +kernel)
theorem b61_106 : ShortThrough d61 t3 106 :=
  pushShort [[0x58e97176030c8664c08c44a4b2cfb33773420ee9411058,0x36404c6f9eb486a631401f50401e4bcfd99647e30d23bc],[0x2ad4a5b34ce4e390ac8c31a083c8225d8503a8e0e8ddb7],[0x12f23c94e261b9cd154828a849451dc98ed10e5d0873e,0x58e2b0be16082bd4fb9b526e854892af4c42fc2299fc46],[0x393b94b1ae51cc2f9d36610fc363bf1bddd8887536e093,0x140658ac9dc6f357310c802c5a4e9f2a7eef0fd8613919]] b61_102 (by decide +kernel)
theorem b61_111 : ShortThrough d61 t3 111 :=
  pushShort [[0x306ee9834c18de1346ca4e3ae4e1c81d32e7e0156e5b56],[0x582f646e6ace1f83924634933120190791640c46d167c6,0x394b0f82d9fa6ad0bf88180575979e619327efc62c050b],[0x16d223226778d05f8a92fcefceb55dfe9df104027b7e55],[0x633fec2507ff7ab025ef511b2bf3ac9bb852139149ff38],[0x31bebc22b4ca952549043502eac73b42bc9bc8a191afc,0x177b37feee9585b4268aa3eeaa186dbc1ab23458be45c6]] b61_106 (by decide +kernel)
theorem b61_116 : ShortThrough d61 t3 116 :=
  pushShort [[0xb7133fb752f92520c7add9a554d61a6788b9dc435f128,0x4ad858405e88849829a3f1c75e638252aced4b736415fc],[0x543b54224a6e14a7aed72dbbc4a340a422000f8310ed33,0x4399b0b057d1edd89832aa49751b93c52e4056fa9954a2],[0x20193fc585f143ce22d6a7c204eae776f828fccdb25b81],[0x466ff891c71eba1c4bb5d411b229cf767c703da88293f2],[0x19461f62652606880c53a86e66aeb961713959c59fb52d]] b61_111 (by decide +kernel)
theorem b61_123 : ShortThrough d61 t3 123 :=
  pushShort [[],[0x59f1e2de7f33b870a46b4a9ae6ea674451e260bbd20e2f],[0x501779f75cb13b12f10afe42ac44bc55a9b101a407f9],[0x49805e4fa8d794f9c3057d2184006324a677f9374f296f],[0x19f81e8e9d669c3cdd2bea1d7374d0c1275f2ca254ab71],[0x3ae237f6dc32b9971926e0bb3116fec78aa27ce5b81a0d],[0x3ebf23b92f8e478416fa4c97ba8ce62ec457d60e10501]] b61_116 (by decide +kernel)
theorem b61_128 : ShortThrough d61 t3 128 :=
  pushShort [[0xd9bd8c8bc9b17594e0b52778976d818e0a37c4213ff54,0x4ec51a7c850a7f0d53abbdeb0983aa83da7e18270fc23d],[0x54aabddb19b3e35205ede63511f26e124e1c3b2c573dc],[0x5ca0919612788411a62d0096d6b43d149c1359aa6c4123,0x13c3e7ffab1e5c745d82e02db48e2e977eea5d3654418b],[0x34abdfb9671a14a6805bdb8a989a66cd0a9b494e6eb60c],[0x146e33a8c346444e23b5fbda82c991094c589753012877]] b61_123 (by decide +kernel)
theorem b61_134 : ShortThrough d61 t3 134 :=
  pushShort [[0x95287a2a999c99e71811a4e8fffe838fbb12a156a394a],[0x392d865207b6a7d3ce13efdf75813f1f0e654886d60003],[0x19e31957741722d77232d90bdd056459b389aea0892c8c],[0x21b983493ccad5c00f0318115ae2bc11476adecb18536f],[0x2c3cd9f584a1c57f440ce2dc9f21add10c6563acb9c87d],[0x28e51fc341528e3f6b2284bf83c4f8d19b1747d73f3171]] b61_128 (by decide +kernel)
theorem b61_140 : ShortThrough d61 t3 140 :=
  pushShort [[0x46de205e58f4fc7802dda7c102b581be97b8d0bd19b7b1],[0xaf4af11c6a11571233479d4682646a575a6d9f45c60a],[0x3424e31ccb11ad517df47affd1c34d42c2eacb29d728],[0x5ec668c7844a69471037c339d468e23669b2558bac9],[0x4bca8e837f3c36ee52f1a89a1cdd350cf15a81f10c9a],[0x187eddaa84d68371432f8bdee700dc0bb4aa1779c78c]] b61_134 (by decide +kernel)
theorem b61_145 : ShortThrough d61 t3 145 :=
  pushShort [[0x426973c5cfcc525420b70e86ede90d344deab092b19a],[0x2b95f321bf255fe6cce487475ded3ab58f510bb19d7abf],[0x3409f621963e893f9e0fe85e20f6e4dadbc024f935252],[0x22e98426037519041320ac61a0d3fe53e79cb2640a12b0,0x34ec7ea0a5ba809dd9638879ae90e6cc41ec867d244ac],[0x4df145e9c1580732cb47b17bca0e221bfca482e4fc7cc0,0x1779be69d4a3fae5152d6e614a182cb4a2d35350c6e96f]] b61_140 (by decide +kernel)
theorem b61_149 : ShortThrough d61 t3 149 :=
  pushShort [[0x4ac4943078fbf7f3c25924ec485ad4847eb820413aabe2,0x220d8c74cfce6a726af977cad2ab7dc7a92c3db0535d51],[0x41217ebea48d84655755d3fb6a39f8d8e20e14c4dd5aae,0x5a2bd491a88dd6dd32d0b2f1a6f31ce20bc9a0a7b6d31],[0x357225fa1dccc3e7d9eba87914c42484bf8189b849220],[0x3571a28e62c2c12b5804bbf2f8d303c0a37c9dd05ef4d,0x467ad7ddc003ce11e7c81f866b784545452009845fc2fb]] b61_145 (by decide +kernel)
theorem b61_154 : ShortThrough d61 t3 154 :=
  pushShort [[0x2b3fefc225c54a8c28d2763e38ac31714e66969df45512],[0xe9c434de9a82b6f54920276d4dd40dafb80ede4a8cab6,0x300afcf65753dfcda8674935c5e8acf03d2eab8cf4f82c],[0x55ea2809123d5d3ea83d25fb2c307e4599b11dc4e25813,0x1e5fc35a53bd9ce36f4638cc6d13f159a7e06870a53b25],[0x2a3644b8a2996b3629c832fdde0397bd712936cfeb93bb],[0x4826212d8292de30e872b4c7c48a2e8cbb55a71b6fcb8]] b61_149 (by decide +kernel)
theorem b61_158 : ShortThrough d61 t3 158 :=
  pushShort [[0x5110fc59807785876d5334e4c8d551ad2b72383588e6a2,0x31286e7cc88b1f731302aa73cb43a3e978f6f739a3796c],[0x4d7d9df68c9af4b5db7e432b71e996d868a3a6cf963f0],[0x118c829209463b2b077a6b15c27643b9a572823d0aeee,0x4f5f7221502513f55acf77dbb4c768af78f29027c90ae0,0x9e4ff0e220c26c7aa137d1c4130893cca3241a5a72889],[0x523b6b74a15fb821b785cd252c15a421ed4354bd0da181]] b61_154 (by decide +kernel)
theorem b61_161 : ShortThrough d61 t3 161 :=
  pushShort [[0x32b551e888c504e84321cd88dd600c458da83a6a7d4c71,0x101d71eb0f25c5893fa2c1f89b073fc14b8a32b2677bc7,0x9f2fc78b5668b932471a436555c7eb8af1ab1a2fdb9dd],[0x418b5241ec6cd71ca2f63e8187e8e12877044ac55b0330],[0x27520caf49deb9257a06d00fdcaa539df209456ea0f75f,0x168dcf12ede4998e25e85433c086f421141412113533e0,0x3059679a43734912489b46456479d1c0bf4bce57098531]] b61_158 (by decide +kernel)
theorem b61_167 : ShortThrough d61 t3 167 :=
  pushShort [[0x476925a1c242ddc15d47ecc68d19ef894542799b08d936],[0xffe74c1b805453aba66b8c9341ae61d4f18df69952392],[0x2a64c2e5fd2fd43c917469e67807c1ca6ee02e9fa7d81c],[0x4af4eff7a31ca2dfa19d9e2738874fbb33a259c74111],[0x2943922cce95da12b9aae4b6b25d928bf13ad7780ee9],[0x53b3dc41a9a19f503512602c49273fb69910a556b2e64]] b61_161 (by decide +kernel)
theorem b61_171 : ShortThrough d61 t3 171 :=
  pushShort [[0xf3558c7d9686b6c31a78dd67e441073426d546093ee1d,0x4667a17263e3216adda7d8ba619f779e96896d826cbe4c],[0x3595a1f5a3b0a23294df2779ca23388dcd13d441fa8b4a,0x4680d2b5d9dd6bac144ab347065ab36da9a3bdf8f80c8d],[0x4de1abf2ba1c933cc920a40a78a569275240bd84e4e52],[0xfe05cb8844eb7ecf61e0c988fafde94312beac6c6f0fb,0x3986769ffa8ab52819d55fb4df1267ba7368613eb8e171]] b61_167 (by decide +kernel)
theorem b61_176 : ShortThrough d61 t3 176 :=
  pushShort [[0x5e3cab958678312ee8964901e31b8b83c8b419b237861,0x27346c22c84ec0135822d9cd4e6ac3f6805bd2b8b72987],[0x159ffc8882057b40fec5d40c1e885bb3061798dcef53b,0x15f0d7f774cf14ea68a1c94142e62ec74b9c6269d5edac],[0x11f7f87ebb48fbfd6fe3184b3ca0b36618c8f48f8992fe],[0xe78d466cda2e4722a1ab188aa7838edbbfb4aca511b74],[0x4c61748c3449fa9e331b6a7c1eef136ac67f76d80733bf]] b61_171 (by decide +kernel)
theorem b61_181 : ShortThrough d61 t3 181 :=
  pushShort [[0x500f85dd795298aad356ae580d83c5f12099da0ab665be,0x50c7a72ac88a5628fdb974ce9760eecadc6ec8b75daeda],[0x32e7c2e35952cae8fe3e26e7e9eae5ea4bbb6d3621b044],[0x667498f010f35511df071e3585f724d5f1c2485bbc240e],[0x4b5d118d9a3e67acc956731d4954874f617b716ab82c],[0xa1be9c3d7972b6bb1548ea35771166aa4479feae26b8]] b61_176 (by decide +kernel)
theorem b61_186 : ShortThrough d61 t3 186 :=
  pushShort [[0x318fc34c8e48dbc28eddb5610d7adb8a5c9004e3307e47],[0x50ef35ecf0462ba6800db67beb833094c62c0898be0433,0x53df32920f5fe92cd01130088068b32aba0a19b2c23fb],[0x3607db1f2ce4ad6418f78cda3ded825ad80b9a4221570c,0x4921c87832e7ec77d1cd44d386063aee7466fd263211b4],[0x3fa2414c06b6aedd3f8d3646830c3457a2ee0c1737b2b4],[0x2c140e9eaccf33c7b2d606b693bafb73a7627fa3296957]] b61_181 (by decide +kernel)
theorem b61_190 : ShortThrough d61 t3 190 :=
  pushShort [[0x45d607a42b63aa848c2b1f2167b1e79d0cd7745ffe064c,0x53bbab51341af0f2d06b927a3a88cd1fc7111627cbc1c],[0x5ab337e60db2a1d4750804be567c119097b6147c7490f],[0xd3d67e255d582b591b18d5e90422d3d0b692c2853fcc3,0x54bc4488dd78ccf8f880ca08825c767f2ef0b0b545599],[0x1f7467cadba53c953b672d8ba2dacebbc66f197a723bb]] b61_186 (by decide +kernel)
theorem b61_195 : ShortThrough d61 t3 195 :=
  pushShort [[0x5992ab06900218a871d11a0100683296931d44740b2dfc,0x2d1460fa113314016dc0da3f606a49e7075296e46a4363],[0x20392dd7c23e7ab88c67ffb6d6306d341f09caf5edcca,0x47d00b3279c2ae6ce6eb391d81c33794e4b890c515f451],[0x1cd5aeb3a82958bb88ea5dee13f9903de83a70225ee81],[0x180e1a084b2aa89b3a6e4fb67f3cf911cfe14a1b5b8bbf,0x2b3b206fd1a0828903ed6577231d920cb71f6c9c72f3c6],[]] b61_190 (by decide +kernel)
theorem b61_201 : ShortThrough d61 t3 201 :=
  pushShort [[0x2fb80984a46bbc40945fe1c13f4cb1bfb1cef205f0f879],[0x2b6f275b68317bb4e3dc3c76da297624365cfed358e120,0x519d25ef8ebdc44e8d13fef050eb3d32e3e7cc1a8cf077],[0x31896f114429ae5cb52d83a113f9b75b7b282ff224936e],[],[0x43be47f13cc6be7c8bfbd82b711a6f21d0cf95e9852602],[0x60f27915f3346476cfadafb402416473f697a281b8aa34]] b61_195 (by decide +kernel)
theorem b61_205 : ShortThrough d61 t3 205 :=
  pushShort [[0x23f62273f007ee96d2ce5a050d0e4d34651e885c346c],[0x1e05b6df8194540298ae328e74754e65c89a62957840c],[0x3bc5f47c9429f340c62c0e4f50dc6be3d7676144eaaf9,0x42a082015b32ddf775741e75ef4f4c7b3bbaaac42a9f55],[0x4429b870de645d3e68f187162ecc132bd790e6bcb07911,0x1d9a40230db3e04c24c75b5170391847ae97bb254fd853]] b61_201 (by decide +kernel)
theorem b61_209 : ShortThrough d61 t3 209 :=
  pushShort [[0x4a81ba39125b66d65c1504fcb607d8e0a2d0727f4858e0,0x8ac918bbf6ac666bc4ee165425c077ed00154dd4701b5],[0x1ad07537fa564511b2a241798fff0dee09ce5babcab2f],[0x328cd10f91d9fdcef314902159ee7bc89864cdfde9b2b],[0x344f5c039204d4e685b6671d84702228e7216e002990df,0x3ee90f218c38dc909a6d8ee3f4419600549e3be2e2fb3]] b61_205 (by decide +kernel)
theorem b61_213 : ShortThrough d61 t3 213 :=
  pushShort [[0x17cc13fb7e8d924cd5f30aafb604784b97ecac5f176e6e,0x413df97009d93a9067cdbfaf34ffee25b4b1558ed3f3d,0x5a876be556090b54ae7f6ca6377f43fbe5e0aa00d8a087],[],[0x3ae8d824a02c049b8d1e613056b46d5fdf2c8558d4119e,0x48f5c5c09bbaa3c0c9d2ad5283fa153d47d82a1f1d71c9],[0x48de60bb261386b1b7b3691e546122943ed19f0064e9e8,0x28fed55a6447a2958f2dc1736e677b9628430f394fee4e]] b61_209 (by decide +kernel)
theorem b61_218 : ShortThrough d61 t3 218 :=
  pushShort [[0x20038738f2b6fbfdc043d41a331b2643dc8de9e91b8405],[0x18c71a38088c17598570350852477864f45ec43f072392],[0x3ae06079160078190f25b4ab63b855dfdeb5190d0b95e],[0x5a794b7925897776ba56ea8c1bcd6286605a14a2905dfd,0x131adf01b02227a0bbca1823bba0f81b169e896e649641],[0x3504737cf0f93debba6e72d0683ce4074b2f714f0a7db]] b61_213 (by decide +kernel)
theorem b61_222 : ShortThrough d61 t3 222 :=
  pushShort [[0x868c69116d25a7357b46c0298a94a2d081c363b41b3e1,0x4fb232be1b84eacdf8a7551e000359220aeca56d0d17af],[0x5d086470b6320678f4cac63c65fcf7ea3bfe493055bc5],[0x8670f3dbd3a6e90d097d1f079477d430923927d3e150f],[0x189142d46649bea71338c5bd419ad786b5d62900f3f1ac]] b61_218 (by decide +kernel)
theorem b61_225 : ShortThrough d61 t3 225 :=
  pushShort [[0x3b73696d287ab7c0c458de9ad07b4bc82b1bbdda30f0c7,0x4f508b5030df5625d6242c0d13a7c5f81f33b274312f97,0x68dd80cf8d649cd78ad5211f38f52cbe25afebcab0cc8],[0x463b66bb054e911e95650bb2a64bd4222a25da53feb010,0xe48a2aedc114c3fd2f1dd569d2ca6158724142613fcce,0x4538d3c83a54f96277d35c5c07a8967cbb392b8c56107d],[0x3407f4142e561cb4a3b96c6607aadf0bf0052bd2040c7]] b61_222 (by decide +kernel)
theorem b61_228 : ShortThrough d61 t3 228 :=
  pushShort [[0x2790719b39ebc51d187ecb719d8bab28c9578dbd75300f,0x8303810d2ef9dbc999a4ab123ccf64f6cea6691fe6f3c,0x2b1756e72b5a07e00cbc4aca7503081c2aec620f147c2c],[0x36565cec1db4c98419c7b8c49fbdd9113390548135ffc],[0x41c8bab51e49fd59a22f41661b908110e737e1e45d0ad,0x169becc40b0bfdb80e025d391b3c49f1695597605de85b,0x5711c293ae13c28199844595d0f9fba8b00c8c073af46f]] b61_225 (by decide +kernel)
theorem b61_231 : ShortThrough d61 t3 231 :=
  pushShort [[0x50f8b8233962cf8319300531020eea7d478715d19a58be,0x10106a5b1bff6496e584bc9e067fd72c4ae2f76526b433,0x9bdfefb4e6acd62e22e9c23646d429a159f3cbcdf0351],[0x32ed0b87d4e7c799783a973455cc46897eed9730592afb,0x307fd33429f1070fef97cf35cab6524bfc1334652b8a9b,0x16bd0d95f3512a80765aab60f3e301fbd65687cf235c60],[0x5b37af54f3b61d43e7e08fb6a3851b672d6a42f89f3b0e,0x68cf98ae58d78fce7db8bca364029dd85868acf1b57c2]] b61_228 (by decide +kernel)
theorem b61_234 : ShortThrough d61 t3 234 :=
  pushShort [[0x2a08209c10c983058386399467a4b2de4121016ccf8969,0x4cdcfdf48c9b810ba10749c12af7d45a01c159d99b3c18,0x6d8cea1116d21959d1abe8fe9c1cc80798042d397cc9f,0x4dca8049d59a42c5da1fd0323a729de1ef7b44434b60f7],[0x476a246db39455a4c6a140733994c353c93d00a0edc0ac,0x1d7b6de251cfe9b9f589a4fb62613f13f480bf9e25a2fd],[0x2a5208539581d7b603a16d84eca3918f441cd952aeaa20]] b61_231 (by decide +kernel)
theorem b61_239 : ShortThrough d61 t3 239 :=
  pushShort [[0x2a6f110ab0c51d10f4a18b3b157337cb8562cfb253356f,0x49895add3623bfabb9cc40496365c332150cc38a7d238b],[0x641746fb0deb713059fa6e07d28c2388b2f6f0be0369b0],[0x48c4dc02e8786cbce3de389b5d64e30ad6a4d7bef5d57],[0x3b0eee0e74c71ffabc7483b0b6c2ca3dac0f8daa0895ef,0x11c2f28dea57ff55d093c770d64c976156aa5dd5d5cbd9],[0xd14c8581ab5ae889ee694894032b74c37021871e7ae0a]] b61_234 (by decide +kernel)
theorem b61_242 : ShortThrough d61 t3 242 :=
  pushShort [[0x30777268a5c4df7a0ae004a61b0b784fc894ee49609e6e,0x454e74f8302b42176f40b838df88b861f800a80659e5e3],[0x2fd24a77867d59234a56cf84e00b70db24ce6b2f0299cc],[0xfccd24a1eb92ea1fb52cfc5c910bd89818b4d1e6f5a5c,0xd2ea46b1ab6bbcb5d6873fd78128b3cc1a387cae59d2f]] b61_239 (by decide +kernel)
theorem b61_246 : ShortThrough d61 t3 246 :=
  pushShort [[0x5d32b4f8a7d91acb0e5692419a0bfe552975485b1693e,0x3ec594a51d6aff9e54d35159004ed53e3d23c4bf7ad53,0xe8efb5093dfdf40124783dc68f82fc1d65a2e9bf6cf33],[0x1d0578e523d7b08a7b8905bc731f72272861cae93f5b3f,0x65199000f78478a62df237d3f06017bf8b44260547c65],[0x1ebf118e616e101084260223fce42821811c1338b8ccf7],[0x39226699b038b2f93e891bbbbff9dc06e107075b5a2037]] b61_242 (by decide +kernel)
theorem b61_252 : ShortThrough d61 t3 252 :=
  pushShort [[0x189dade118e955f677873cc6ccc0fd230082fd9a04b5ac],[0x2ccbf6ac780278b1a3490140cc31766bc9417110594016],[0x38d455c8b71256a3879ef805becd441a865e729df0b55],[],[0x2758755ca4084c20dc347ce0e9a9331a570c0605843acc],[0x4c1901a0208b579bcb46456c06c866658681bdf83a3761,0x2f9b29c9d0f52726c9472a9fa2bd163ec0913c21dc9d56]] b61_246 (by decide +kernel)
theorem b61_257 : ShortThrough d61 t3 257 :=
  pushShort [[0x2de880420b081bc317918f1560283c96aab32bc85db43,0x136b8044eb48bb158fe3295520bc4f636e7fdfd1c949af],[0x2560e9067f92b84488e646db40fe841c6d2a685996d1e3],[0x4fc85de302d43e6b73720effd5edba8e40820ae9900cd1],[0x21f210e934a831b77ce3b6601d411995061ad4b423f6e5],[0x29aee0d0e9eaab1146881ccb8341d8f3b5beaacb5f565]] b61_252 (by decide +kernel)
theorem b61_261 : ShortThrough d61 t3 261 :=
  pushShort [[0x64ef33995a06f4e4abd7802ba06e11469ba108dd7f2ab3],[0x4afb275c7d03c8be3b641e6ec926ec3d1d666353f57f94],[0x71140e4276963ac6b7d0ebe451dbfa161ab3c228bb206],[0x20dc60050870e9b160fc1bc9659c252147f7affc95f0eb,0x47757ec3c5a08127ad4c370a8b39164a05e386f15f0db1,0x17bed0e333d61e2aaa63227b33c6c17b5fa56ea95cf3ed]] b61_257 (by decide +kernel)
theorem b61_266 : ShortThrough d61 t3 266 :=
  pushShort [[0x268ade329a9f33cfcf6f95b910ec97587e342cf04bed84,0x2ad5159877883a686eb431a3f6631aad06426e18328d0c],[0x5ffa218861212cc0fb4e7d3bad4d528c7238878ba98483],[0x18c1b615a766b04d6023fc2df46b64fefdaa76ebba8fbe],[0x55164f6a5f8c07e828187c581dc90646c146fff7c12a6c],[0x3a06af9d15440ab92d629a68d366f3605690632558adec]] b61_261 (by decide +kernel)
theorem b61_271 : ShortThrough d61 t3 271 :=
  pushShort [[0x107022589e017003fcda5148d913c2c516ee2754d40f27],[0x5601022d50a0bb8056f0d8f0098bab098844cd067b757d],[0x15d40c8bdefbd39f2baadabc141007cb23b439a975e509],[0x42e9526c93fd506db20e0c2d792e8d5a09855d966e73c2],[0x52c87705a896313d28b341fbc2f709b8385b29899e2e9]] b61_266 (by decide +kernel)
theorem b61_276 : ShortThrough d61 t3 276 :=
  pushShort [[0x4e930633fe163282b860198a21e72ec901a88bdaf8350f,0x867461b461d69fa2b94bed9c81b5cd41dceb492ce2d17],[0x27f0341132ee2813a0973849d9353d15adbf9728d90306,0x17049c0ef1821dc53ad342345cb3e605ce5176ed42a5a9],[],[0x2636ada7e6e02f6e54cb82b0ef9b6626e846ad460d5b85],[0x1d92e626a6beb38605f6e7d80937e7564c370f1870f57f]] b61_271 (by decide +kernel)
theorem b61_280 : ShortThrough d61 t3 280 :=
  pushShort [[0x59f2d1cccf250837014cc01ab6156806b2972ff5a3af60,0x5796146ab6653974cd34b1d3aff0d5901a2f562d665b15],[0x2e42c9794396016ee51b4a1b8270d76335d51ec4e994a9],[0x4dad06d1ef1e79fd8b632de654e11671b47e4b1af81d2],[0x18f910fe5b7a895d15cbcc0d8802d9912fcb2df074df21,0x2acff719f87f61700a43171d4c59f68a0fb3ea4d1922dc]] b61_276 (by decide +kernel)
theorem b61_285 : ShortThrough d61 t3 285 :=
  pushShort [[0x3457ca71d8e6e6992cafd75100b0d267d3ea0f258693a,0x3f912ca3056eb2d0d035b8ebdc5df5032bf47a4dce5a08],[0x4d2f03b2a54d6243ea6b0ad798a836a42e9346f6aa4418],[0x32d31fa597e422f955867a92b84e95cf2d19cb71dbfc8d,0x5916c34374fe8afe34c4abc34f9b4d967e92b882bbaf46],[],[0x3cfbbb6ef22f3b0116572140efb712db358fc449307a29]] b61_280 (by decide +kernel)
theorem b61_290 : ShortThrough d61 t3 290 :=
  pushShort [[0x2084e0eecc0f9e7e79398020020513af02c17b5b85d06b,0x30d755f14ac51ffcac86fb11ceda43218aabc58b95ee81],[0xd0764735d0b2bd460df2f3608ef289aa8dd1ea4797599],[0x60fad5d8d103f3fa3e76002c82929e6b94f301bf190c05,0x41d393c1b34cfa94b37db8aa22267e13f021f5c0486348],[0x53bc3ac7c2f58d762a191d11ccf5b92caad7b84a12cb1],[0xb3843e208c4c6588c8cb5c556da40da394b8c1c73a646]] b61_285 (by decide +kernel)
theorem b61_295 : ShortThrough d61 t3 295 :=
  pushShort [[0x20349d5c2bcce5c3e4af8b3b3099848b7a3e2e6d9c6474],[0x2270e69f3b1550873c2a0f57f47d6de13671637466ef80],[0x421238d4c39bccabdb9424f25c484fbbd5118efd8ab4ed],[0x15801e54d67e9fe797cd10505ac518ebac1c517c48fcc2,0x300ea5fb147fd373b114f97eb1ee379012bcb1eb0310c3],[0x2cd7970e645bdbe7dfb86cde81167f2323802d90b0f23c,0x54144f9e5186ff74b37df284a9b9e62188135ff9ac511d]] b61_290 (by decide +kernel)
theorem b61_300 : ShortThrough d61 t3 300 :=
  pushShort [[0x2a663d9a8b363e0c83cf4909faa33521a3616e42135c56],[0x50d6f71acfa01e4b2f43d0318628da8fce5a0038d3f77d,0x59830df23d90467aabc7821f06f9bae1875fcfd1279740],[0x1041c98552d6e9b76ac43dadaf13a9e61e4fa0dd346f9f],[0x2734c11f7be9e9ea95aa862229c8150a9c8e196124082d],[0x2cd20e7b9cc261ac9af027d4384dec51c758fe3cc93bcd]] b61_295 (by decide +kernel)
theorem b61_304 : ShortThrough d61 t3 304 :=
  pushShort [[0x42055718e7961a4457a27c17048af7a72bb7d15ebc3355],[0x2ab2562961b54a7045125edd6ef102ab613ab2974043a7],[0x5913d0a9efaa87400b6b19eeb64e140d4a4eb604f8120c,0x43d70754cb5c966f677cdc8f3b3ec406c3a24300fd810e],[0x45e8385f0af55cd9ce1c099cd1c3a65c2bd48b820be]] b61_300 (by decide +kernel)
theorem b61_308 : ShortThrough d61 t3 308 :=
  pushShort [[0x56b7379025b979719298d2abe124ce0892f23749c14223,0x344c43ed14704a7af57efb5f40f12fe0aedd543d8d8159,0x3a978f84ead081a20d5064c20e98a2f337d22fcc743ead],[0x3ca473a20ccb68f593ff90c4639b555579618833369b4d,0x434d4c8335819636e869ed9bc8a1130c42b9549cc4d8a3],[0x5e755a4c6fa721f26610cc4e948cdf62c27e7ff91398],[0x4c624026957e8ab9e498e3af82b3ad87da891ca08a1133]] b61_304 (by decide +kernel)
theorem b61_312 : ShortThrough d61 t3 312 :=
  pushShort [[0x6357991fb54165fb6333b19e9163853f456a6e469f460b],[0xdabf2658cc3013352779bea90cbd06dc30522a280306d,0x21083f5f6b9fa887e6346ea0156fdc66cad19fa7c628dd],[0x3505b4324dc790aaa224ceca8a0f3648e0da44c28a9845],[0x2ae5828a4fe6ba9396b3470909ed30248360301629bfa2,0x4cd521d8d17a690e862be0b4a54e29d6afd413b35c4a4e]] b61_308 (by decide +kernel)
theorem b61_316 : ShortThrough d61 t3 316 :=
  pushShort [[0x3011a1c2ee9938964792d2583bcbb27427153cdff90414,0x3a589c71ade82d883a8b6d6e7432eddca207e5143c3afa,0x221e9417cc18480e7613a784f472aadbc27c7c1f2d65f3],[0x35d522d556aaea95b9d8ce1f7cd4f2c4a5658f818516ee,0x32db04241d4d9f400996241a801294d92888ca1523429e],[0x2b8f2708d1bbdc807e8b2ff32dc790b033a6f6b5057761],[0x15a975b77d7f2905572b5782498d2df4e061c8219acd4e]] b61_312 (by decide +kernel)
theorem b61_321 : ShortThrough d61 t3 321 :=
  pushShort [[0x4e1574bb2447aa76cbb8c3fdf09ccb754a4acd0f6d3ad3,0x222de437dd2351d84815335571680444fc667807af844d],[0x1eb6dca88648d305b7891a63fdacafa0aa567667152c23],[0x3ca78001abb9b3c7d7bad5b70344a19e3b8629d7f8462e],[0x4a01d395d9e070ba851e6a18f0efaec9dd0dea9542cae,0x389e6ed862b308fc3a34ba56317e204494fee20c2982af],[0x2bc34e89eb1c003649390b77020c4b85880915f9e66e13]] b61_316 (by decide +kernel)
theorem b61_325 : ShortThrough d61 t3 325 :=
  pushShort [[0x3db53fa8e94c15f84f0dd94354c9b7d959df539b8f67a3],[0x169ab5cb8a178d298e25494f70ca704d2c02a9aaebdb38,0x3ece181c409152f04bfc03c3e8928d1f2c73aa7d0af48e],[0x2ada21fe189a55fbf7d581b5df78ddeaa93fadd1c5129d,0x55babc587b51d0aad9c413a6c8cf657d80fdbf4c3e930f],[0x6cdf8b31ece71010bac34eb5028a9f350395f59b6c59a,0x5c04d3a6754f8a6f94f07782cb24ebcc6a3fe940f58bef]] b61_321 (by decide +kernel)
theorem b61_331 : ShortThrough d61 t3 331 :=
  pushShort [[0x55980d52488af834345cd0d13f52fbf39f341011b11853],[],[0xf5c0b81f4aa815a41699c669cf0344c174119abd2ff87,0x40021ebd0ff665dd267bff55aed2ec51078bd3efdf86fc],[0x522a94667cb993aa4a1a2885a298d520b8c5a668b2dd1],[0x4423460b4ce9c1cbd3a6f5e3b2533c2aef76f2a0032f2c],[0x4cd4411a3ac4485243518844dc753475bb954287c441d9]] b61_325 (by decide +kernel)
theorem b61_337 : ShortThrough d61 t3 337 :=
  pushShort [[0x498e2e5a01b5ffd7a3f2f2a66243c208216ecacae042be],[0x41bfe76d48dcc198d4338f3c5e25892ff7bbc51c6491f3],[0x15bac614d3ef3b5c8a5dabb4b552aa188433bb36508c8d],[0x63fb1209c6b1b7d15f47fb5f1c1ee638774eae8b199659],[0x47e1b4df9c008f575d4a97ea5bfd2e0efd308b28d238a7],[0x42121e8adb6ca5ee059296a80f421c0fb22eae195af23]] b61_331 (by decide +kernel)
theorem b61_343 : ShortThrough d61 t3 343 :=
  pushShort [[0x4ac6c47a31066d060908993a9a46efae7a60a7cf5eb906],[0x280df77425b9365e8115160d88457ec8dfe506f7f9eba3],[0x41340cc41815ddb43b4b84a983e0b468b4fe52a83c3f7c],[0x18159627150b636fe12571f37b3bb9808c9d99f9833e5a],[0x2f99f1897e5c3b73c6fc62734ddd41fb48c9f4143841d1],[0x559a8b77a2f5566e99ca221705784e26cff6ecf17b9af0]] b61_337 (by decide +kernel)
theorem b61_348 : ShortThrough d61 t3 348 :=
  pushShort [[0x15b62591c2b79b4fc992c7942c73306f01f74bea407d51],[0x4eb07f37a827e2e480d3c38dbf56a01543c1dfebc22cd0],[0x2828233e6bc1f42a6ac6103a49ced091edfec1c73cb6df],[0x1783806da93fa3b49469c38dd38ba1ad35164fbb4ace37,0xd772854706326079b822104a2875265aeea0e876c02f2],[0x3fa591706e5d7d0dc8b31c79200ce8c221b24ccb7e1d74]] b61_343 (by decide +kernel)
theorem b61_353 : ShortThrough d61 t3 353 :=
  pushShort [[0x6c1dab19d454ecbb95a400bb7065f7832f94ce1ab66ac],[0x4e3858b170c3f27ceda7813b7544caf32e16dfe305d60d],[0x7d06e8ebc7eb0d4bfa299ffb52294a7daec563909fe09],[0x3f9f805b0de7982619b6293e0948f7f11c65ca471ffc34,0x59f19fbb9002eaa670554e3025fad55789fda71a366fe8],[0x4de1f5d5babe9b8d81e6c04b956e1d720ebf62383ccab3,0x3f6f70f833ced7e11e846dceb5ecfd6b8859cb70db379b]] b61_348 (by decide +kernel)
theorem b61_358 : ShortThrough d61 t3 358 :=
  pushShort [[0x17ba9051742687609b4aa74129abb5de09c73ebc2b90be,0x2e69c08e3a96fbecf95f239bfbe98a81cb9d56ab069355],[0x785bc58aeaad3bea9fbcf381f948301c3cf37a767c54],[0x3cd6aeabf48cacfcfaeaa3f013dbdd436e3f814c10c94,0x4ddf9fa22d4c2351fb9d68b819704ec2d80e36eaab0e68],[0x398596a5fc5f7d446c9bd2ea6c6f2716df4a6cf171faa9],[0x5a2d0905c4843a7cd303011150a169fe13e3b976f55dc9]] b61_353 (by decide +kernel)
theorem b61_363 : ShortThrough d61 t3 363 :=
  pushShort [[0x4cfd0a6d06863902029ec6b4394e7c4813f4d553a06f29],[0x4da2827caa8c3e2ec6ff14bf03c71494738617fedb4650],[0x4768aab2c1c2265a21132ff2e8dca5a351b008befc59bb,0x5130686b27ab2333a2c8f3155b3d673e976396f350b4ae],[0x144689849276ac2e3ee7dc7f49d654b703913545dd6583],[0x16e5ab5d872108ef7076524390cd66e9e4936b897649d1]] b61_358 (by decide +kernel)
theorem b61_368 : ShortThrough d61 t3 368 :=
  pushShort [[0x1fb3bcc0601a431ed59177a7394747363d046bd620d049],[0x2776704d35f4828db5e76c9fa3c044dd4748a04c1cc6dd],[0x2e940a0d85120131a57acfef1e9ecfd950a1670238824c,0x4e3f9388071989f2247a633b30389112c9c8555ca25d2b],[0x46022f339536b3bb8388c8e5ce08e60f0b62f951263b59],[0x23cd7fd87cea7983a705a0920140e55f877ee855e5c1bb]] b61_363 (by decide +kernel)
theorem b61_373 : ShortThrough d61 t3 373 :=
  pushShort [[0x2018809915fbe0f4edd9f206fd78429c5e8b1f3b3ce331],[0x2c1edaa16542766a09f16949b7a7a22196bf2368d68cd,0x5d988d66a23ec017a06a04a2c07433bb16ec0d73b7fcf0],[0x42ce0189f6f466a9a26330a465f2f36e9aa8b1d5ec7d19],[0x507bcd27a4fc2d85a2816a2d43d20c9463309b273b39b6,0x22ac2506360ffe4957801e31fa7c02971971cd86c3d133],[0xca96e342ecdfa404634572326ff1510c68c5cff8780b0]] b61_368 (by decide +kernel)
theorem b61_378 : ShortThrough d61 t3 378 :=
  pushShort [[0x42d2d34d3e1996d84df3b5f2b5106cebacb42bf4c3426c],[0x24091c85787e015c7cdf887b4b026fdeb61c875ede9c99],[0x192c802603f0e77cf33def589d0aa29059d7de534327c6],[0x357879e08f0b29ac4fec008c49b0df1e7ce8cf2c3b542c],[0x6c48db9c05ad5b39ed88ccf08bd217b812dc5176f37b]] b61_373 (by decide +kernel)
theorem b61_382 : ShortThrough d61 t3 382 :=
  pushShort [[0x4e990a4a8389aef9c062b91993ecc78fb89c5dbfe1dbf,0x221476d3ac45c03fd34eac5bc4228ad22d9ff047979759],[0x6bfb9d5a6f3b4d8e7751b090e3aab5682ebea68c6f069],[0x2302d70ab76e66270d6e76cea12a6484ccc194b84d240c,0x2ba58d2ab85109d4405e118bf318d6a9922ac415a1366f],[0x4f30ad2b84ff21afd389947bbd99dfe3fb8cae83a37d28]] b61_378 (by decide +kernel)
theorem b61_388 : ShortThrough d61 t3 388 :=
  pushShort [[0x189eee55683bd08ea4b48b64c4fd4a455b68ca03c150df,0x320948a7cba02abeec40ecaa500f4f7187e8b61273bafa],[0x1646eddf7a47bc2c700a9621ab964cd52ad75d3fd0042e],[],[0x9a78bb53c20a0f5b015303427cdae47456e1e7c2ee921],[0x3cda0d003ad70facba60d566d62d5b5ede86c96a486dfd],[0x14063513a17096ae16d7a753d923bb2823116b74d482dd]] b61_382 (by decide +kernel)
theorem b61_393 : ShortThrough d61 t3 393 :=
  pushShort [[0x1bea246d6fa08a1911779201ae2b061bed256403bf9f53],[0x53f42034c85091088778aa9432f890406f58c2f308c0ef],[0x1ef0e7170e765808f5ee8a75cfd92e293f732006a364],[0x48b369a5d592850c9b03fc6ace38b95db19b1e1ef010c,0x51e6c54ca0d06e3b8e91d62eb2580a9cd3734b8242938d],[0x5d947b274250675239373f9bb2b613b3ab75d2161b27b0,0x1e66661dfab254aa3ed7c4b1d4239008c625985e7e76e]] b61_388 (by decide +kernel)
theorem b61_398 : ShortThrough d61 t3 398 :=
  pushShort [[0x54e9d8de775399a455d1995008422642f34b0a97a3379],[0x1e5a204b68fcfc2b42c0def1b803559862d4b6d04bd339,0x46ddd578d33b94abca9014b1b51ec988306eb538fdde21],[0x4390f80c8ccaf96103e4e7f994c825fa84064145963684,0x4f47ecb202a6b5750ff60b85be552a70f90088eb9bb1be],[],[0x1413d26421a8f53894a21eb96315b2c980097cf45c396b,0x2fa2e26c275c0dfcfc648a5d2772ead7854d22eb84ff57]] b61_393 (by decide +kernel)
theorem b61_403 : ShortThrough d61 t3 403 :=
  pushShort [[0x1055c5963af1d171bd1046ba89fe72c61bcccaf6fb1062],[0x17a561e2b60bacaabe104225983a9d62d8bf5af308103f,0x2199d4689a0855e33c8af2bfb7ed612fd3889dcbb784a3],[0x55f9ceb9db72b7898431d78b737f8405ded2663a5b6f93],[0x37e3606ae508f0435de53cff86e052cd451b8c823f8bde,0x18a493f869c83bb3643baed09682f2dee54b273e70aa49],[0x29ff7012070d038c64f448c1c2194458584488971c1687]] b61_398 (by decide +kernel)
theorem b61_406 : ShortThrough d61 t3 406 :=
  pushShort [[0x274ef4b2cb3dfdfdbad55489f924edd04b11a300257bc1,0x4d8a72d15102251bb6af31d406c358a71dd0cdf5dd41e7],[0x3fb6508a89c433d593abe455c031bbe19cd1576ecc1a18,0x584ab691eccf9a48d62b7ef5d0d98c6090bc82ede61d3b],[0x1394a7a400f15d526beb14fe01eddc0f1fa66d4500a01f,0x56754b79a213972aeccdfdb88fa60e882bbf135cdd8de0]] b61_403 (by decide +kernel)
theorem b61_410 : ShortThrough d61 t3 410 :=
  pushShort [[0x429945b1061d94bcf98910d847117d46d106ca93503df4,0x2236af0a2cdef8dbd853f782c28bb861a58d6be9185e51],[0x1428637602512d7ea6e1d6f0d3cb9f954904c11ed9b8d2,0x51f4bbd91fce4a78558dc8937050fdc2eac5c2818f4166],[0x216ffa52e777a2d501a3249d74bd68e6622f6f72c0e5d3,0x472a7cccb062ff019d239c0d1f2ce61f82690da4d58aa2],[0x315dcc6c56ea4f16942a8aa5c7d94df698c2c361ad6a6a]] b61_406 (by decide +kernel)
theorem b61_415 : ShortThrough d61 t3 415 :=
  pushShort [[0x2e498a32ef61cbef95371ce85700b7041b2d78c89b8556],[0x181e045793d741ef6d5d09462e51f1859255023f51ce67],[0x5eed1779de7b94d0e37e2b8bbf4425a8becc7dccde69a,0x35e03c1e0c520662c8accd867097ab1ff757afa1d81b81],[0x55b5d01251edbcb30fbb352662b2890be4ec048727af3b],[0x1196d3835e0cbff4e067a7c4e9429ca0cc1cf9888108a1,0x56869c2c12530dadb488fc4f5d7418d96165f33c0d439a]] b61_410 (by decide +kernel)
theorem b61_420 : ShortThrough d61 t3 420 :=
  pushShort [[0x626973b287d8e69197632faa3043aac2a48fcd2c303072],[0xf46322bb35d867c2d0a1cb36b24f420b4bac8cbcabf4f,0x187f12ebb37e897e05ffd8d07d42d0ae57bc0b718e2607],[0x4b3c7d048801fd0592277e560647ca0a24a2398d0fbbb],[0x4f63b1210ac353557bac19d146f84d527f4b361d72c6ed,0x3113360eaa2f06c4e2b59ae48f22516537d366615fcf66],[0x27d3290c43b66422cda8f041df9a4fa8c08f08df3cb87b]] b61_415 (by decide +kernel)
theorem b61_424 : ShortThrough d61 t3 424 :=
  pushShort [[0x2b9a728bf2874a7bcc0d13c2b5cb49c73bac8f8ef17793],[0x1af0595b2beb1f7c396f4fcc640f69dec7ee30c1909ab8,0x348f6318ebee6185488c59a2866148d522ac17b654fe1d],[0x5a86fee3c88d52ba4be0438b9770905d7de250f51c0657,0x1315e45ccbd2e33fb64d3c85faab3bb19df871280ae4c4,0x2e4175b5e82519b00d69c4748e2b5a54c9a516718d70f6],[0x1e6c2e793c59f705300773234e855473354673a9b8dfed]] b61_420 (by decide +kernel)
theorem b61_427 : ShortThrough d61 t3 427 :=
  pushShort [[0x20fef4705f05700605660c3e34ae9314897ef69f2dbc31,0x560e924440c71b046d1a8606a42001ad45c51c04d6baea],[0x30ba435d2d3051c335b98316fb63727c0ba0e610114e4d,0x1348ad2b873b351447f75f72f5ade6bcdc041cb92a9686,0x28deb3ecbed742057ea7bd0aaaef8b5fce18e983986a84,0x4ad3ed79fffcc4d5217f01d18ddf7b5323b0552fc8fce3],[0x2eecb90595d0046cecb3aca06f28fde806967797e850c,0x2807394d3a058b9653d9ab8d4642b67820a7a8da8debb3]] b61_424 (by decide +kernel)
theorem b61_432 : ShortThrough d61 t3 432 :=
  pushShort [[0x336ff23536fa02c2349d0f5554005cc61f2fbb62cd9c51],[0x5c016f494f414b69b8899fe1fc10be0ebe4699aeb436ac],[0x319c268ac7ff257e6072235c4b3d1d00c017e92eecc642,0x4e548ab1c7d3c8c5e560ce5e522935184f8a97b72c81dd],[0x3d94b62e2906a0537b6432e5c756a6d06788f048a5e117,0x2016ccc02372e8376823c1b34619bc843dc0b2360d473],[0x600e0b52b2a6135045f42ac9b19dd38a4026be65bcd426]] b61_427 (by decide +kernel)
theorem b61_437 : ShortThrough d61 t3 437 :=
  pushShort [[0xf70543f39ce8029b867d4421c9810feb4b9104918080e,0x3c75cf86459791a96b6414777d0d557a82877eb0c8c2c],[0x27fe1e46c0b69cd8b0740d3311dcb5650517a784a7d06f],[0x1c9ee46107457e4920d6abe45b7580132f84ef603313e9],[0x30cc69ed436f423c2f09854c4bfe0e8bc3f2ffbea83c49],[0x15f30938adc35996faf85f878ce272d852f1e72e3c018e,0x4de2554fe09a3ae95ad60c06033e2aca2dfa997b624090]] b61_432 (by decide +kernel)
theorem b61_443 : ShortThrough d61 t3 443 :=
  pushShort [[0x499a616db87f234b4b9ff2608f7a64e9c8443ab9c68057,0x55975d769744acabfd336aadc743810b221ae41a1f5077],[0x57fb53b31726db4fc9cedb48e69a4a5cec37dead3973c9],[0x9e36ae07b545b9267deedc3da45a745eb2a2afe73938e,0x493a4ec3a8a3a081c55f905d9db8defae5cd182f03ef75],[],[0x355754b3a81de61ca7d5f2e78b19b99946bd62336af2d],[]] b61_437 (by decide +kernel)
theorem b61_448 : ShortThrough d61 t3 448 :=
  pushShort [[0x50755b45a050353f581111cfa35d6bae0e9d3ce2e06eeb],[0x5794e44ea19a18ce84bf7da411bbb4efc3a658b41373de,0x47ed60be1bdaeb6a7038659b6fef45bb90cf386e69758e],[0x34c0ca6db0463ba84f3ef4317926ca344f86d681559a72],[0x27d0a7a1c33d661bfea393d59009153ace504a9c538416],[0x4778307ff1d7181b6617480da1d590dda2de9cdda75bb1]] b61_443 (by decide +kernel)
theorem b61_452 : ShortThrough d61 t3 452 :=
  pushShort [[0x1c86d36de2ea3cbe124b535946b72d7063dd15a1fd5c87],[0x303452751a2ff16f65e4dc2093fd2bad2618fded9c375f],[0x25b8c34a4d7b3a9c891bf504ef7c53a8c22d13be119c3c],[0x20186f5d6b8bd82268f253b865d81de3c10b3378bc7f4,0x393f195784864898cc3cb53aa7daf7c03f3a43e4ebbc74]] b61_448 (by decide +kernel)
theorem b61_455 : ShortThrough d61 t3 455 :=
  pushShort [[0x42e5217c61b66272bca88d11c4c609176361ddc7e31b0d,0x485961aaa39c796a1277a419704b89b5d0883117a999c,0x3c1c6cf75836758219a5d2271258654d6452809aa554ea],[0x44786531a7c61b7a88ef1807b792d608e1914ebf292f2,0x454d7fe98a8641acfd2430773d1a4e94b60c84640b9afc],[0x138c806fcf048437cc23ec39e27a79d7ab5b0e7bf00b1e,0x3330a6583da6a47954d18967a522c35ed2441d65b8086d,0xf2d9b6916fbc693c15ef6b6270ebfa56f7534f98489dd]] b61_452 (by decide +kernel)
theorem b61_458 : ShortThrough d61 t3 458 :=
  pushShort [[0x1d3e74b40c9508042d1601e8e60f08da24ce74041227af,0x134c5c436c5ddbdc236fec6ce5a15fc3980cd62b4670d4,0x398de28f5eadba178e309ec9ee7cd1989d7f643fca6b8c],[0xea03290f4fd6f267c823f104beaede9c44561b7aa75d7,0x2073b70f658cff25c70c8d20e6953ae998027fbed32440],[0x10621b5192fc49af7f7a74defb3ca05abe3d766e62ede,0x345d17e3ba96eec65b1c1a86facf06cab8ab688c408918]] b61_455 (by decide +kernel)
theorem b61_462 : ShortThrough d61 t3 462 :=
  pushShort [[0x4615363389fd1f2e3db17d48f3dac74f8aca500cc8911c,0x2bb56bebd0af956d75e585cc48b2357c52a56423a09929],[0x4e6d298f422a8580eb5b0d766ab2d2a3c756a608c4ca3d],[0x4ca3a92924dfa962083bc430069f4ba42ba40c810d41c7,0x3654b69d6f93990dcc7c62f3eee5574ae52ae4bb96a489],[0x167c4d5363456341b81fc6d502098faf2ed633b61ec408]] b61_458 (by decide +kernel)
theorem b61_465 : ShortThrough d61 t3 465 :=
  pushShort [[0x2b3d46e110b227998222b4d1bfb53be13709f3450b0f93,0x18097f5b400a056b9fbcd07f1614e68d3954d0cc4b33e8],[0xe02eb399e9b308cbf25471bee96c289df27001f950bb9,0x4528213250a57d16ff12561af8cfd66cfe42912f0197b4],[0x4dfb4d5390b6f61b1bd43b9e13d95601f33ebdb001f8fe,0x11d55baaf8c0a1eb4cef10e86e0c04bcb5998d8511faaa]] b61_462 (by decide +kernel)
theorem b61_470 : ShortThrough d61 t3 470 :=
  pushShort [[0x2850c5cfa7a5c9bcc74f4b87d5eac1ce800f1ef29a145e,0x4210fc96949a7893f9bd175773c66ba94cdfbb736d623,0xcb5920b13f3be3280b670211df19687a3a24ae0a3321c],[0x3b9e1a279e256ab7d85db1b2a15be78c43103299c288d,0x1b23f69258ce3e47f75d3e09a33d5b8c00076098a06aee],[],[0x48fea599b921aa05225ca763f94119c10307dfa7b0236e],[0x3810cc284f7850f966213d3a5f850a2cb748ce4e5307e]] b61_465 (by decide +kernel)
theorem b61_473 : ShortThrough d61 t3 473 :=
  pushShort [[0x5a89aadcda0e3362e3d0d8743d6caf9e5b610280997890,0xdb32014420e23ed1cc510ee6af692a6994c5f803f7fbf],[0x6c0e9332c7435b281e4afade1d0ec28a9a4daca77bfcf,0x4d1947c8a35a2a44b2705fa0e066ad8916e4dd1475cd77,0x346d838613f7b0e634b7ca7f39adef93fa9a50af6ce951],[0x4f488fa6436a35b74a5283a481abf5b47beea8f7a6b2bb]] b61_470 (by decide +kernel)
theorem b61_478 : ShortThrough d61 t3 478 :=
  pushShort [[0x58924ecbeebe209f0b52412006627bd291ede6d8bfd5ce,0x21bb902df1cd36a0ee54a381d36b30e1ed54bf27b153e6],[0x631f502c057012f5de248e67346bffd9119f84823446d6],[0xe9854b794c2c8798ed651da7ddb95a96ffe085b678f16],[0x54f259f760f10cd5c751343511069f57592e3611f500d0],[0x50c6afb6429dbe45f8f245b97dd7b503af613df0db440e]] b61_473 (by decide +kernel)
theorem b61_481 : ShortThrough d61 t3 481 :=
  pushShort [[0x28cdd156bc32e632df0373d4552f626f246d936ccd9815,0x35f96b3fc008e5e539611957b6386b2bf9e97c869f24b6],[0x176885c7e2028e0895dcf0e2624811ca6a10b8526eba22,0x5a88bdfb82607d9c2461ae03c0a192059d9402a0862288],[0x39f9b764a31b744c7801c3181b587a4c76e93364568f8d,0x1b30fd20f10bf8a5e219991d568eaba240de6594ff0e1c]] b61_478 (by decide +kernel)
theorem b61_484 : ShortThrough d61 t3 484 :=
  pushShort [[0x137060941772557ebef590ac0a6ccaa897471b3bed9bf0,0x4ac519f602cfd634c4936ed45f05e4483815ed12bd71f1],[0x346dd3ef0ac020fc3e21a0c3bbf0e5ee6eb8d5e8887c57,0x2c6924634aa221d54f1cf56f60de24e173b3bda757b593],[0x4613f67ca4a5f0265d6a22f552c40e9e324d84829afaa2,0x3aa8b24c3655496c220d97616d9318370b7795a85ac9db,0x1fd4aab930fa0d7d81d2296afbb1205ebd1a00a82e576f]] b61_481 (by decide +kernel)
theorem b61_488 : ShortThrough d61 t3 488 :=
  pushShort [[0x7fda55e3b37faac22bef88c2f4c911a94ab3f5f2269a1],[0x216898912213b28320208980172b6d1e21b27052edde37],[0x353cd30fcdd960e83fc4523e0edfc15cf4606bed9c9dc8,0x583f5ca4d82a2f6e7453518dfd66832d9a4bf6b43baf6e],[0xd19483529730a66f5c09c87144b7a8cce5ca969bbeb0a,0x397e7b5c1ff1fef871a508993949882bc88948fc9f2d0c]] b61_484 (by decide +kernel)
theorem b61_491 : ShortThrough d61 t3 491 :=
  pushShort [[0x47463beeaa4663c8f916c1d27be4b6b3cc0d16f7dbfe9d,0x1e2b5a54674b0fb56911fd0221436f50e788ecc9b1fcf1,0x4684bca90a611fd1ab91d9d7428dcbb0440de9f9fc4a71],[0x131bad68be3c82eb9b7f92464aa1d70508918c2321384,0x16433b2bb88a96e4430f657bde47c874dfcbc50b8d000c],[0x2c59d641cd1e2866fc392339b13b7a149ab2473663e7bd]] b61_488 (by decide +kernel)
theorem b61_494 : ShortThrough d61 t3 494 :=
  pushShort [[0x3c041649e053b48a8ced82dc61bffe653c92827187fabb,0x2cbeee594bf3449d7b2733b52a011751670a77042d7d0],[0x37b9c18221011ae473da510c3449c62b50e703c49f9a6a,0x4fa23cb1c18608076bd06b76d73b5afa025a7f7a22ccac],[0x6cf3e6239dbdfe78399d1b433ae1c29f2ebb8f7664d7c,0xef6b3c8a912159005b62d0d2337be3c0fbdb6d3a143e6,0x4daa4576645606336348b7de0be17b1fd60d46ef929983,0x6296e40219cb611b93fba6fd1fa3ce1e14b7cc44fe709e]] b61_491 (by decide +kernel)
theorem b61_499 : ShortThrough d61 t3 499 :=
  pushShort [[0x193bdd14a320cdfbc530451b23731d6ab5132ffc526cc8],[0x352eaab9a10abcfe0044a81bfcd27c9ab91dca9f2a24ef,0x17c9407bd256f21a1e4530f595859441ab00d491845af1,0x137dd6d352feb50ccf4d4edbff848245baab1cca80808b],[0x3c35980ef980cfb6f8fc09af01c080b8ecb3b57d2fec6c],[0x16982bbafea14d2138946f9757cbf6b9c2f1a7bd2d8b1e],[0x668b18b2336aea506140838232c8ee7266856421ac30d2]] b61_494 (by decide +kernel)
theorem b61_503 : ShortThrough d61 t3 503 :=
  pushShort [[0x4e6ce972dbfc9d4de34855baf59a299c77d9803cc632e,0x3559d8f73176d7b95a87c1eac975eedef52b1faff42853],[0x32ae3d41d633c5525f520277263cf24a4b74bf284fbd30,0x11e64d024a1521c166266daee90e217cc68815ee3af7da],[0x1e8d20cbdcd613009521ed1c6a55c903b26e5fa501f133],[0x44602110421816757d012d5daf699a61e0a84f98e9db3,0xd13e4bd0b2d5295c7854f4efea49ae6cd9806084f58ad]] b61_499 (by decide +kernel)
theorem b61_507 : ShortThrough d61 t3 507 :=
  pushShort [[0x1b1f00804c5422345d39bbeea3c0e33acc69d00ee8c943,0x3c1ddcab70b91725f43e4ec0fbac7c694ed31efb9c412f],[0x22f207c47c5743bc6248e883e71f3e007245321871368e],[0x39ad2afb89208304a2c29342b4631a2e8495a7948d7a9e,0x35eb60913f9bbfbacdb18db798e4d7bba04878ce3cfcab,0x16a7b1e79c83c025caa9aede8efab26620ba222b8e9fd8],[0x1b42a67748641b7f737e978744fb310cbc03368a5e893]] b61_503 (by decide +kernel)
theorem b61_512 : ShortThrough d61 t3 512 :=
  pushShort [[0x5a58626bc11f70caad16d6e18c5c0cc3afd7f52c65576a,0x26b7c0deb8004aa9575566a141f33a2bef5ad0a107bd57],[0xc31d852e00a1f9c5a344f738caccb049eb54ff98c6c8d],[0x5b2a297b1178633a7b8817300012721c9052facfe516f,0x1d73d17292f0298754dcbffc8c8a76c1d7d25ac83fdb23],[0x4e83eaa3bf4c960a63221b91499ec0a236286f5283edd],[0x3d4ef1c0ec2200fea9ca022de0b665bd9cb08e775b703b]] b61_507 (by decide +kernel)
theorem b61_517 : ShortThrough d61 t3 517 :=
  pushShort [[0x23255d4f45e29c7967b5cc6b178c7b61fddd954ac70b10],[0x3b626d1a27905ebc12be30db5d0f47b14e79da9f9be60a],[0xe36f17a6a3633f2c63c445e8442b96e223946c99108be],[0x15acb5256c95ddc73a9900ebd274cf9fc3abf7ccebe16c,0xec12f630b8d7081197c4c1b0cdaba69820c9986265ec3],[0x2fa9fb15e410ca9798e555b95bc73162ad949e59303a7c]] b61_512 (by decide +kernel)
theorem b61_520 : ShortThrough d61 t3 520 :=
  pushShort [[0x3acf455360a24f676cc0ac2e234ece20af105af1d448b9,0x57ebdec55c50d43c488272912a30870dcb31ceeded4ba],[0x478cc63a403721cac814b06d67cc856f0c7dd4b7043f7,0x494c72bfcfc0c48ac9199bf3bf69b0e078a23da11b5fac],[0x1de072b065da8f3dc5a94d9caaf4f12e4420b9ea28bd44,0x8aa16e11d23b1c666187c811b48584ff0eac6a8f0d29b,0x67f2b2ac07ac0cfef35127ce4870423ba01c81f75cf71]] b61_517 (by decide +kernel)
theorem b61_525 : ShortThrough d61 t3 525 :=
  pushShort [[0x454bb2bafc25013f82b2e0d6c91094298c50b6cd4ef5de],[0x9d5c740ce0d746c58565b54461f42b3c9a323e687eccd,0x50605c39f9888eeb9403bd2ade55c69c3e40bd590b81fe],[0x5bdee12cc81ab60603e53eccda8048f266fefbb7141eea],[0x43febe3cad2bf274eff78b838afc9157e47d893d605fc6,0x5e3e8e157b7e8d26b9fb053b50f23918198a561c8a66f],[0x28e08b4fd3d28086e0cffb0d8a229bd4cecfe865e4a8aa]] b61_520 (by decide +kernel)
theorem b61_531 : ShortThrough d61 t3 531 :=
  pushShort [[0x556e7d6441811ed2e1b7e0712558439c725534dee72eed],[0x26b176795a91350ec34af679674ca850c86c785c830f01],[0x25b306de89673a7ceebc21b35b62d86a2847651e5ef483],[0x38ff1c212f9c017beaaa709bf0ae4eddc8cc52051bfe9],[0x4f823953c8f6bc7f3c5cccb07f352bf98d6b3914feb979],[0xea63217725acda54c079abc1e367555ad8f95a6c28d6e]] b61_525 (by decide +kernel)
theorem b61_536 : ShortThrough d61 t3 536 :=
  pushShort [[0x229571a1885373ed6b9c6f6f29ce8d22bd5999234070a3,0x4930a1cb3f004af26851c35ec8069592e12fc5c35840a7],[0x6f3edd5aa736a8f6abc6ad3f0a78c912c5266606a2bbc],[0x458dc2dc1128bb47f8c793efb5e9f34313b2f913f937f5],[0x5c3d46606d4f42ef341c66ef7c60d2774ad94820691adc],[0x4ffa83f9eb98c0c1af5ceaabaec84422e58b1b9ee4bc3]] b61_531 (by decide +kernel)
theorem b61_541 : ShortThrough d61 t3 541 :=
  pushShort [[0x5d1d75963e05d91ff5d215d40d20ecc6745a2d309a7bb],[0x3ebf297b8a50a53d4accea53f160ebd4bc590e96dceb7c],[0x649ac1accfb4c66f7bbfb41b827e6b884a4a0a7e2378b7],[0x6b171962ae7d93d17059f7c17438bc43a6c6a3e063cc5,0x3d84a430730a9ed4fc5368a3bc99dc3f536e7299fedd4c],[0x35bf7275a0ac51cdff42e761334bdaa9e6e5a3b15bdc30,0x56cb52d8cac4bc2c8ae0ea98e7bca7e359b921e484b52f]] b61_536 (by decide +kernel)
theorem b61_544 : ShortThrough d61 t3 544 :=
  pushShort [[0x394c145cbd5a54526f3c5469170d9c6d55e5acf117ebc,0x584d99c5a8d2d6202df3fa573b00f9c7be4a78a8a1d643,0x32ea23a6a68834373b06f53aedfa772067783696f86877],[0x27ff185657326944edaf6b22a98917e830d75e39b498d6,0x1b06d61cdc8d6c3820d7ffdefc7edaeae7a54fdf85ab6e],[0xe2f343a98721034bf50bfd5a9a85f3ff1309d71c2ef5e,0x4fc983fe18194af124dd79cd2f4d62b0a088470fa31a9f]] b61_541 (by decide +kernel)
theorem b61_549 : ShortThrough d61 t3 549 :=
  pushShort [[0xc7bf724a0d9722eaafb3a7fe07f4bb7ba40140bf727f1,0x503d561dfa55653eebf871f7ae01ebfe5af014ad73a57b],[0x25a43a1b185d1c5856b24a20dc4ff825e14dec245a667f],[0x19df2b8a93ba85ba01f5d465fc9b316fe580aa281220f4,0x623dcd87138582e9ee245df4a1f3dc482fecfab4a55891],[0x5b610718552ad7de46daaf51dbe7f6dd2d77fa2a207017],[0xe27ab2b0e33f64b5c5a88e0e4b535a977796be392cad2]] b61_544 (by decide +kernel)
theorem b61_554 : ShortThrough d61 t3 554 :=
  pushShort [[0x4ebe46e8e2475111e879aa32ee1e2365024222825c17b],[0x2fc83121f5adb2d791abcc3a9366644af26ff104184481],[0x46465bd9c37a1f7102633ee3603910ff44be193898bed1,0x575f8178b550d4a80743a71fb1273127ce4ef4e12d6132],[0x39aa19b96e2f4273681b416599010ce7f232e675ad1d53],[0x3a8f63d9a921e1eed0911c3230fb897f0328d532891a63]] b61_549 (by decide +kernel)
theorem b61_559 : ShortThrough d61 t3 559 :=
  pushShort [[0x2e1042d7e2826893ec9f7c1887c125865fcc3a88395fa7],[0x3a9947d02e4b9cb1c6007c654f97f056c370f90a7212b5,0x2df0e79b9d4632d1eebd410ad5482e25e528e7a141fe12],[0x14256abf2e836ec02c4806fdc285e334496bd44a259070],[0x1d3a1067b8d791a5135f4ed70ee865ce2bd00ca057fe6c],[0x3a478d3f032106a36b9a759220e2ead822adc176877fcb]] b61_554 (by decide +kernel)
theorem b61_565 : ShortThrough d61 t3 565 :=
  pushShort [[0x5c23c5523ec78d11d1f6def1a899bc87b97f468f5a7419],[0xf68af2eb81cf40e2a71b30ce19df2df624e85e9b004f3],[0xf53461e5a7b1dbfd868546eb0eaad5990cb218aab20af],[0x31144c940c853e72fb99ed7ae5a0a1e6a9b94dd7121271],[0x5a47885dc6bc7ab3dda47292f119f5240c2aee261358e3],[0x2f2a499365462527726cf11959f83f3cdc113792257c73]] b61_559 (by decide +kernel)
theorem b61_570 : ShortThrough d61 t3 570 :=
  pushShort [[0x2342e0ee1c87c6f8c9591cfead4fadf92311f24dee4e8c],[0x627b03f2e519a8b0175405af89608f5e3cca5d9cd30fe],[0x239afe594d3b2885b0537d35e229fe4ee687b5bf84ed2b],[0x4a6292f7668ccb4a1340df27aa9cf540cf18baee8b8c48],[0x4a0c3c0ac163c9209e5bcbc22d030f60d0a61ba3710aea,0x2d8440e1168cd1824a0ce5537788922ac4df0d3059f3f6]] b61_565 (by decide +kernel)
theorem b61_576 : ShortThrough d61 t3 576 :=
  pushShort [[0x3335b748baa1b85bbbf27ee7f4b45663bf69d0bf81afc6],[0x10742a9a8cd3a8eebbbb20ff096d8a600ab70cc8a952b1],[0x4f05396534ee9ec9b62d83c5cc139b3a0092d4495a8285],[0x5550b360d659131fd777b19a8386473b390d6c20d050cd],[0x5933ac6e3fc7e8ba115b4a66b3be59cba981aeaffc2bf3],[0x18d8dac0c8b05ed3013c34596d578a12449e69a4cd9aea]] b61_570 (by decide +kernel)
theorem b61_581 : ShortThrough d61 t3 581 :=
  pushShort [[0x181d3bbb49b66b83f0255a899d2147816b7938cff67b83,0x4de09abeb480e7d158c6ee8a9635c03a67c1570f612a4e],[0x28bb49ac5ecc79058758695a85ea39857661b2724fc37d],[0x5c114468d65509c5906e3f6f42c52b4195a2c30bb3cb8e],[0x57684c960fe4586cea9ce6caf393056f9710099c415e30],[0x506f19e0080cd2f6c9e9978b94e2b9a4fc2b15d8872519,0x3555f51694337ff4113e4ce57ea5dc5e701d1f8b70365c]] b61_576 (by decide +kernel)
theorem b61_584 : ShortThrough d61 t3 584 :=
  pushShort [[0x3466ff239caf4851444df05e4dddb47297377e1241fad2,0x39c95f8205e8db30def7f350d42b59402e000b48add5fd],[0x2131c90109071ec0df6d9dd64e4c6d72bd37b7a32b3585,0x18390d8e434001bcc749069b1ac07fe39bae24b0c5baf4],[0x5aff6dd2bcd6f483534ec65751964b45d3ef3ae49366c,0x5a5c6ca2e23c09886559764312c0e31fe1cc5344ba59d2]] b61_581 (by decide +kernel)
theorem b61_588 : ShortThrough d61 t3 588 :=
  pushShort [[0x1459001d85111bcbb04d50dbccb9fa8b11bd114e1a27de,0x6b8d24a048c469b3f56df4970a155307888de67302a3d],[0x1012765d8f8e57d43474cd7b126b82fa9d2ad0b1c3b5a3],[0x5f759c109d0e86e01888dddbf433c87af75e2e1043510,0x1942693de065ad7a53a68d3b37cc839e73dab7ebeb017b],[0x2e8ff8f7881abcf978e5d38fe8a50b63b4923dfe4f2120]] b61_584 (by decide +kernel)
theorem b61_593 : ShortThrough d61 t3 593 :=
  pushShort [[0x6801982886201517ec20942d5c91fa1a0eb149df0afb6b,0x47f89734f34237ba70277f9b58bca47a3c5c8fc52a13cc,0xd4d6097952ee31ae5124a891664c4d2d537b42bbef27c],[0x2a0d5a21147c1132212f95d777116c831a93efc93870f5],[0x2323cbb896b0ff5d1ede1e07e08b382526e3c90a86c819],[0xb923385d3c61487f69073674cd1889aa22c4a3445065f],[0x225d459732cad85e56baa529d5e3184a93e4b0bc7f738]] b61_588 (by decide +kernel)
theorem b61_597 : ShortThrough d61 t3 597 :=
  pushShort [[0xc5c5e7058f63c3987d661de2673126b77694ccbd93bd9,0x48aecfe4ba8579108fbaacfff75bcbf2ef2d8442bce74],[0x5693df236a9602914e4b9b30be7682bd8bf87a41dc247c,0x4d19bf65434b74a2ac76af2897b67da206086e373019db],[0x5dcdf43f0adb645dd1df99361ad3b194f5d9aa22414c16],[0x18753da22918213209abd9c7557439f47600918e96ac7e]] b61_593 (by decide +kernel)
theorem b61_600 : ShortThrough d61 t3 600 :=
  pushShort [[0x2301d9f47542f17031f9d4acf6d6a7cfd6630440b9198d,0x333df4db4b1818f80c0c54ec7dca0028135c91ba975c76,0x42ca685049edc1ff7fb2df8373f0f65844c603f97c3534],[0x4604c3586e83c76cf10e5b575f9bef3dcb418b3f5f1749,0x6d60a18af66c3be73d93eb25b2924a70a5a375a52c983],[0x279ef17236dab779513b855e929ceffedde9aae79a15a]] b61_597 (by decide +kernel)
theorem b61_603 : ShortThrough d61 t3 603 :=
  pushShort [[0x2a33f725175424f30c7d04d1976ad6060dd8aeb55f8539,0x1a017cf6e594681ebc17283b8e430a2a28d69d5bc091cd,0x4331675fc7183a02e8e6a14d5e296a54610a9fd03cdc88,0x6b02b0655025d419f97a737fcd0095c6a8543c3ecd431],[0x19b4f22a146ef88e066173e5fb8bf3aa6576ae960adc2f],[0x65932099c4369eb2729253e8bd8acac33dfffa9e0f2390,0x2d00cc60cdfd0eadb5d6503cdad6854f66984cc8f20445,0x18ed1616c58c01b115939fefd2a6509fac770fa94f2089]] b61_600 (by decide +kernel)
theorem b61_607 : ShortThrough d61 t3 607 :=
  pushShort [[0x2b5be827e4b5397288ec130e7374b9dc56e3560f173642],[0x3f7c4fe93fc5ceb39958323f9059331d5967d92af9c4a8,0x817f668f8d4bb750f1e1f37889074b819d2a273c16683],[0x40f7ef05fa66f8023efd64d42033dcf729d7b5da51eb9],[0x312548729091a305760f5e8b5c696e4a2aabfcc373910f,0x3985f43810c1285a1d4f06d2f95e42524be9b1709dc150]] b61_603 (by decide +kernel)
theorem b61_610 : ShortThrough d61 t3 610 :=
  pushShort [[0x58d8a19dc36f330e345fd44ff4164b3e98203ffdde2ff0,0x42d9fb9f486800e5d2841ca823d45016f2b55e6be5ef32],[0x11d823198fb588bd3ad3e268128dddd5f3296098344364,0x2c25ac83b6e605388df45fb838321ef24b8f538fde1258,0x5427786ed365eef64dd6696b8745d9ae58083ee342ee09],[0x31c924a78912ec9c1e7d71f205a0b3fdce3269c6fc01fa]] b61_607 (by decide +kernel)
theorem b61_614 : ShortThrough d61 t3 614 :=
  pushShort [[0x64df2608f8c4c3c43273eef8648cc744f573750e50d7cf,0x2a339892ff153e7cd24c656d5e67abafcb69c2072d7bc5,0x2c19ddad778c0af5e997d6dfef47fb6b214d87d935531],[0x2c0241aa6c58cbb08cf0d4cb28c6e049e70a854488fafa],[0x322e0ac0d16b204b43a488ac8f319d0fade53241d77382],[0xdb6634a73fabc2d0c27cf250d1fdd94129a85866a0d71]] b61_610 (by decide +kernel)
theorem b61_618 : ShortThrough d61 t3 618 :=
  pushShort [[0x3dac2aae0b2bdab46d73442b17bb1be91bd24cecf25a1e,0x27c221586e2f70cc44dde5b6fd665e37a553b66d237662],[0x22a7ae90193f6824151452c9764408587da209842afff3],[0x392a4a549cd56b0e42a9e175fab96ec3ad84acc783629,0x357a9200f07a643b7e4773ff94dcebb22e8abaffd158da,0x18a8a6c27bf0982a593d9740b607b362a45f8a6a5623a],[0x5c84d4c8048d01cac68450e38ca5b6d74c22adbf24f400]] b61_614 (by decide +kernel)
theorem b61_623 : ShortThrough d61 t3 623 :=
  pushShort [[0x47184db5f56e94196e344a1663d4b070c347955384a9a],[0x35558bcf88fa14cf9dc5619af5e4ab6ed84c5733cf3620],[0x193643836d78ad9af66c56c9baa1f764a6a97c91106010],[0x2669ab0e9abeda649a046cc74f33a1966d771478d5938d],[0x4532e4f6bc9183a00f3ad76a2dd5a69360ab822080ed70]] b61_618 (by decide +kernel)
theorem b61_628 : ShortThrough d61 t3 628 :=
  pushShort [[0x163663637046fd4b123d8ff3795420ea400775427c62bc,0x2defb2e7c60f991832caf3e13907228281800c8ab450e],[0x4cf522314053a9b333e40ad5906538e4712d08a0ba8ec5],[0x5c998390ac81b7d8111a1118609f8365a4e64f315f5c10],[0x1170d8bf842278593fd0ebd70cefaa66877090f6b4e5d5],[0x265ef3229644eccaa49def9070872287c7434d74c0ced1]] b61_623 (by decide +kernel)
theorem b61_633 : ShortThrough d61 t3 633 :=
  pushShort [[0xdae28f881626bee548f7fd1e355e4c3225644c46e8341,0x350f2ed7cff4e3b1c7878cff46193a7d5ad82cb3e71e8,0x3f4b194286d2b66761b571f7cd83a330cbecbc371e9a3f],[0x269f52d8c7101abe8d13f530af6532341c6e2939d0b37d],[0x3a7cd374ccec36185102f1dee5f3add85c6f113f91bd45],[0x2d79a7cdb56ac0ff485c1276497f66bc8fecb217b21342],[0x126c34f6365c6db71d97c7b9bba00270a554685c22d7fd]] b61_628 (by decide +kernel)
theorem b61_636 : ShortThrough d61 t3 636 :=
  pushShort [[0x2b855f200794c4f9685b2e5a5ca918daea3f048b72f293,0x86f2ee59ff52e19fe01ae9d4fd60dc9f5e6e7e154d33d],[0x34461d6560f8e03da45f52fd25bc7b12eac2ff7388172e,0x4c294abcabb430d3a1d5592f5c62e89b80443abbdb0637],[0xa0544c7c5afe01092ab6fa293b8c9cb80a8224418145c,0x3b1aa8cd7163a5af43a0b8e0897466449af0b7923c7840]] b61_633 (by decide +kernel)
theorem b61_639 : ShortThrough d61 t3 639 :=
  pushShort [[0x3340f92a51b57da2dfe3e0232ec8f2bcf418a13ed19b89,0x135e7b59f4ffd9fbc4a5e5023263189cf9b0d807d024b1,0x44717752edd3a8f4fd9241e4a280c583e67a60bf9198c9],[0x18bef5e9d6019c5255cb1f4a00f876ec35e6243e70174d,0x46c842c545822557d6be896dee3b18fea94cfd079eed6f],[0x137ba1a3d211604a44a49c858604f9d7d2ba386c04977a,0x439e41a1d271d45b0500f2cc46c33cbf363d2f5ef37b0d,0x33151106b4548b62adce7de0e1527eabc37dbe65b28e5a]] b61_636 (by decide +kernel)
theorem b61_644 : ShortThrough d61 t3 644 :=
  pushShort [[0x53ff246c9e4b44efb80b68da3e484676bee6d64d49f116],[0x55ba6977655e40996708c8ee9337e702ced255addc7141],[0x4c7c3eab9e46e4dc03a0780f9022b63b9701652d800a5f],[0x27523fd8963c4599ef66356c0cf01aae2191dbc0a472e,0x15ee1cfb3bd345085954cbb1464138d23aefa822dabf51,0xf6d1194773f29e1b19946da967fcc3d0c94547b37bd4c],[0xfddfdb6c03fd510b6de864f3f81ca79e7e8df05ad7b31]] b61_639 (by decide +kernel)
theorem b61_649 : ShortThrough d61 t3 649 :=
  pushShort [[0x2258f9e315fb1fef5d91809e162bc86ad3d5b3c2fbf56d,0x5b2d1f36886095041c000fb253dba9b848151af2d5fe1f,0x51b0632650f2766f5f049d34cabefdf999a4eab4b85250],[0x2ba56d52289cd196de73684177f9525a3a2294aa903379],[0x3d813836b50815375bacaa8cc14117bf033bed2c4efb8d],[0x61c84e2610c711b9ef8862f4a50dfb6618a01676f7b0c9],[0x167bdb904e8e68f6c4c96c5f147a5f1c83e57c169e1eb8]] b61_644 (by decide +kernel)
theorem b61_654 : ShortThrough d61 t3 654 :=
  pushShort [[0x4e77bc82d2a316f96a0fcf80d864fe683b125d6e66f4f3],[0x5e711b920eb639bdfc307a3ce0f8f65fc5d4933cecb92],[0x58d8fdad95743bea70cc1880667da4e583c4fb8c46cddd,0x1362784c6d293af5e28b74ac8a3f8563054b2c649e3b31,0x555c82919732be6dedc393fe83e17902f0d34424e4729],[0x55c0126fca4fa0d67b125f24218a906f56bd809e35ca71],[0x2a6f893ce48b4057f65b18456c372e46d4b820a54cd821]] b61_649 (by decide +kernel)
theorem b61_658 : ShortThrough d61 t3 658 :=
  pushShort [[0x570d7bdd50ce1a8da7c05519f72a254290b73f139a5179,0x4fd18b1a160a6618e85120bcbf5bc09032b3b666c1a8b,0x13c12ae582d82d94b9659e6e8e47e380054549678c34ed,0x3641973062e5945de2553e62c8f23d23c7c6c53473e732],[0x3d1ffd6f05d3a4723a2cdef052737af6f2acf6e981500c],[0x32faac9ffc9df173c14c08d1d4ad456d5553c64da09c9b],[0x208a871ba2ddb85e4a9355b1a11a6c7488b51702a708d2]] b61_654 (by decide +kernel)
theorem b61_663 : ShortThrough d61 t3 663 :=
  pushShort [[0x3f3d47eab61b313887d31e8d44db465c725cce4ba4c6c9,0x616d344eeffc97e4d00d7b464472ac7602cecaf4d3bcf],[0x519256382e0d1e08e44ee6945f74bdc3e1f7c845e6f0c4],[0xfcb42ac624350a57ecb53169fcb10b98071f668b2fd7b],[0x50de1ca4a9ff783a3e5f7dad833e7a80e0b594f8717e00],[0x3320ec7071717c7457eee9ebcc86487d5424638908baa2]] b61_658 (by decide +kernel)
theorem b61_668 : ShortThrough d61 t3 668 :=
  pushShort [[0x59692106695106dc309fe23f18775e5fe6fe48dcc752c5,0x4f1f30d0a50a860989db8ea2dbe9835f5b2972df7780c0],[0xd2a78643db249c2aa889cfa1740f33ea67f96eb1e2bf8],[0xbbe39f838203c235b944c3e3d1eb56fa38e54b65822ae],[0x2be39ca7106bee1f9c6a6237917974bb0776016f12b1c1],[0x1e262cdff0a57ad790162f8cfcfcc5b0f2f532c27ca84]] b61_663 (by decide +kernel)
theorem b61_673 : ShortThrough d61 t3 673 :=
  pushShort [[0x2cd68a6a18216ec5d1a2218272a3c6aaefb98551187114,0xd9d7cbd24a3f0c8a54a12dc2d3a641173c69818976f2d],[0x34c25d3696cfdfc217994624a8e2bb19ff5f9616278cbf],[0x122afba478ae1d20a22bebda64cc558c85dafbcc6198ef],[0x1afd4684dcc263a2cd32db0a55fe5855366877af7b32d,0x45c1999b3816516d4ed8158f73f7c31dec10ef78fe7193],[0x2aeb633aa990bb5c9132e56e647508e0ae153a1a4f8e13]] b61_668 (by decide +kernel)
theorem b61_678 : ShortThrough d61 t3 678 :=
  pushShort [[0x5120cbd1f296d31f99e74683a38fd4ab357d99f865fdec],[0x473b430893d2e09a0deb6cff808e8bfff22e1e97885b4b],[0xda4edeffe5bc224823cfefba05504943e461f3bda0b8d],[0x3c8fee71f02a9c1b3ef51991ad8373e13d965787816181,0x2b800d17e0e748c7f59bb8f3db225b453d4f0d1288efd],[0x30cef20c31e1b9700717a3566e0eac33912e950d9d073b,0x35ecab941511caec401e87be53c221bea93f16538b2286]] b61_673 (by decide +kernel)
theorem b61_681 : ShortThrough d61 t3 681 :=
  pushShort [[0x19d3fdfcff3912f4cb344d80ddd1f5fa78f4a1c771c46f,0x2bf9e3a581fce15654a06fedd6057d3fe9a6587ab49fbf,0x3313c0b272171650aea730af462817eb8e13ec6d3c23f0],[0x3eb6a68562493e045d1bd05358998bca214772a57734cc,0x2306a3565e74b319718c937c94c7978e3a4a8781c80c13,0x5a7355e66b901c55752457d889065a8e15fddf4d67c45f],[0x19cf3218170d0776dceaba377c29131c7438c76f514650]] b61_678 (by decide +kernel)
theorem b61_686 : ShortThrough d61 t3 686 :=
  pushShort [[0x2b29b1a94e11e4366cd2d3956b37cfd974af3e337ccd9a],[0xeefa8afa6d8de7957883f06c536fe9063957178cf0c9c],[0x4fdabef6fa236aac100529bebbde6eeaed6c3f1fcbfcd0],[0x629a08a5e16b04a0ba250458fc779c088a56a9d02140a0],[0x36b9284e69cc5ced06311bc6d8bf1be81d1f2cf80ce98a]] b61_681 (by decide +kernel)
theorem b61_691 : ShortThrough d61 t3 691 :=
  pushShort [[0x1a046eaa3874a7cfc00d8b7406dec0a6e4f0ccfc3bedf0,0x55d965cb774f0bec126a3be79794de951588d8b1bc4983],[0x4ea718d1a5ad44a5f53392973bb0051ae70e277409172c,0x1d5741ccdbbb78237595aba421511464c98d9e71ad95a3],[0x3da3583c3fc5a36823742882aefe25d7ac43ad678340eb],[0x63b3426ef62a01c94baad9dbe7c776e23200fce3a77df],[0x3bc054c730c61c008565a8a7d35c8d78c66502bca8eabf]] b61_686 (by decide +kernel)
theorem b61_696 : ShortThrough d61 t3 696 :=
  pushShort [[0x3208d970680993304072cfda839bfbb9c5cdd5f648a117,0x42f4fe5e4e661c0e7e1172f875abc519c136faa9669efe,0x91e5b38d0c0aff725a083b88cc841611eebfaaf123ed9],[0x3db1aac8f5701844f58a1d78ac1a77ed7176f879af68f],[0xfff7bb2e16618ec159e11478cf014ddba7250ba743ccd],[0x4d9698bea1e0b7f99e020268acc24304a359cae04567f],[0x6da5db207cb194e0ffdc6e3d3b23e95f8117d1ecf720f]] b61_691 (by decide +kernel)
theorem b61_700 : ShortThrough d61 t3 700 :=
  pushShort [[0x3eed4f8d4917bd5e082d35457733ff198ec8692f2fc8be],[0x3b2b5861b563af32c95ca76e31a8edd6f852c1502f4008,0x47cf547dca0a0ce26b551432ec4fdc54350311a3ea4efa],[0x27cdb3737c5a85f06f258b8cb28891fd4aaf0956dde4a6,0x4e14a3a46453621a5c75ed8d03be1f9cfa8b148caa13d8],[0x1ed21284e6d1b3004078786cce3ebae480512a5b8278e9,0x5c4249f371ad149b7d018567cf42e8c9b5347f4eb58e34]] b61_696 (by decide +kernel)
theorem b61_704 : ShortThrough d61 t3 704 :=
  pushShort [[0xd2209cbf31ffa739e89377718ea95a5274a70ad41d59e,0x31dae3968f4e7fc20daebdb06473e251c15bef7bedc53e],[0x2753c43e045ea12cedf0a8acbfc31018458b16d2657f39],[0x429bef8f4f6e334756d80670b60bee68d69f3f9696240e,0x5722c2740d04e1dcdc662c73afe5c9d46e31de55994538,0x515ca21a6b9abc35e40f48038570d16015bad3d766193e],[0x2b6ec56df6f90117a1955f73499a7f9540776b1d85f986]] b61_700 (by decide +kernel)
theorem b61_708 : ShortThrough d61 t3 708 :=
  pushShort [[0x469a04b5608971d409530669a99e4c2f945f14e508f8ae,0xd7a8bc8c476481be8afda4cf4bd60dc0eff741e811a11,0x3c738b502b1e0169a7a60a0dbd87d9e15422482ceec588],[0x2cd30d758123920765c27c9fd0d79bb905cce144d73508],[0x15c705d3ff2233b651dfcc22882b55884ca38bd4dcb80a],[0x3fb0ee2a5590606ae13cd76d8d171ff3f4e64c94ab20c5]] b61_704 (by decide +kernel)
theorem b61_712 : ShortThrough d61 t3 712 :=
  pushShort [[0x3bde538b53b5134b5307940b1249155acb756a444862f2,0x2a5c672742537d307644f2a7e1e17fbe151639c4d15d2d],[0x5b533e87e06a4b2c0ad3458e838fdef9aac77a0f53296a,0x9b34859d81928b819c06aa19a7cb7b4a5022f528ee3e2],[0x4f869bb198ff2880c5ebfc907ccc6681e00749660c50e6],[0x2642e0c6fbdd3d6811a866207de81d75f1206f54a7730d]] b61_708 (by decide +kernel)
theorem b61_717 : ShortThrough d61 t3 717 :=
  pushShort [[0x3ca591d1408b5b5caceda04e7522880c01907e9aadb6ed,0x51d9a8d0687b0dcbf5b8c19440087f36b2619763571dd1],[0x18bd54dc6e648845826abc870be552cce38fbbf36ff89],[0x3e3888e181e16a3fe7dff8e8aabc8d7f1e63c6d66f168],[0x2cdd5a9b3fc2106d814b0b6104779d6a344129aa8a36c4],[0xc838d8e12795d7e9985aedfb43997c103b1e44e3a20b6]] b61_712 (by decide +kernel)
theorem b61_722 : ShortThrough d61 t3 722 :=
  pushShort [[0x4135b0841e128a1e3986c80682c3e71ae2fc37c2080fac,0x5c4cb6dd8294b5d4988cef881e2cd5fddc93acf3a9985c],[0x310c5e0a01bf7f35c39df79dde59cd3409d96644f580c],[0x5a5ee0970217182901d41db571562d95bb89d8cefc2c53],[0x10139427e88135ea71043460512d98a8da21fbb620fccc],[0x51ef1ecc5309d1411ff247a9468b87761d4e0f52a97449]] b61_717 (by decide +kernel)
theorem b61_727 : ShortThrough d61 t3 727 :=
  pushShort [[0x445b1b110c0f93fe0b2b23c1ffc3895b8a15bb64278009],[0xdbb80b01076aea0dcd314268987d5aa7861c2a09ba05c],[0x5698e735c78eec731a3b4e66566d71a69615b2d04a8119,0x3b723f05e94a992faf8c97049e09019b6e6f8ebdd2a6a7],[0x26a30d23985e8465959de6b3c58b56c2d2087053bba02f],[0x4e7972783b4cc2cd78193940ea6b7641b159b6bbd7b788]] b61_722 (by decide +kernel)
theorem b61_731 : ShortThrough d61 t3 731 :=
  pushShort [[0xdcef7575bbd3e451e8f2cf1401e6d88cb73e47cde19c9],[0x2b903437e679c0a22ac79e345cf7da595e9144c7f41d0c],[0x4f94df9cb05f85974708b6bbb4cd6a58a93a6b826fd131,0x16ff8fa04971bfc488ff8fbd3456e5b006412f5e049c4c,0x276b32a785575e5df11a4da4f5150cfeff0e5ac77f453c],[0x49c4049db4a9560a90ccaf61a69310a02cb9d693da157b,0x2a5f562fb6be83cfe0a4d5e6f78ff0dbe8ecb1708a5b0d]] b61_727 (by decide +kernel)
theorem b61_737 : ShortThrough d61 t3 737 :=
  pushShort [[0x3b809680595be17179f0c2ebb9f43157352b718936f6ec],[0x3d33b0fff48edfc09470e5d4fa36e0722e9eb7ccc12172],[0x1c684775a370e27c2d1ff0014bd8f06e63a9651321c213],[0x5b73a958ca9cbe5c79308cbd3a6340e5fb6f3fe85c216e],[0x18aa881b8d47bedf95377acef3e35ef8bf68b01a267ee7],[0x3d82820ef5f67a53db58ce42bd51a982e414b1df9e0e2e]] b61_731 (by decide +kernel)
theorem b61_743 : ShortThrough d61 t3 743 :=
  pushShort [[0x54aac8cd8b505bd6ad6bbb9ca9d93ca97492103a5d74b6],[0x1b06d13c83b49cabaa6c0407302011e1bf64317aff5f9f],[0x3ed80a26597e74440788f58e915f5758da5968be212968],[0x3fd6afa97fd953ba4befb010a490fb59ffc57de349e9ba],[0x2272a76c8971c3bf9aa5072de37f49e932424d814709fb],[0x2121529709702ad4f1ab18cbfebb550a8b3a850c0ce7a9]] b61_737 (by decide +kernel)
theorem b61_748 : ShortThrough d61 t3 748 :=
  pushShort [[0x4c31a267b27d00074e8265c24b8b0cef3203ceff074b0c,0xd07589c524a8eeb1e1c5cfd3b04ef4c4154a2dd94d2b7],[0x306e8cedab3d62299404ba5bd7ac03d866fa4f0926a009],[0x192925ad3c450a17e2b010b5b6a0864b4173d62f258499],[0x7aeadfb20f7e45557232cdf0d27f491fb61cf580a4f8d],[0x1d274b05559021bd57f1d53ed6670efae0e4937eff35cd,0x628e16bcd777c9664e531429f43520d8dafd5cff3a15e0]] b61_743 (by decide +kernel)
theorem b61_753 : ShortThrough d61 t3 753 :=
  pushShort [[0x2f6463d7912769cfa97e251aecb8d18e0362f8aaff618d],[0x3176f8f7f85e0c0f999d75bf0bea15afed3a5aea6ba4ac],[0x2df68804da60e14d69a053e7ed1ab422945f2bb09869e,0x3b242d9b089c8d4423db11c125e9d88975fc2b230bcf17],[0x3320b52d276e5dd909c62f313aa61ca94a09ea96612d62],[0x5c012932351d541a55e4b6c64db981ab796ad1b132b4ec,0x2a31f92836a03421653fc618210ba8bb52de688d43d204]] b61_748 (by decide +kernel)
theorem b61_759 : ShortThrough d61 t3 759 :=
  pushShort [[0x2a6198cf38d86d46814d464dd9f420540a7cac0e2ebcdd],[0x3da6195a1ea939b6e3ac3f488b67dacdccd24feccd7174],[0x602dc1ae9601f77ee495d44880de99466918ab3c65822],[0x2909dbf5e954d5a45f2c0da82f6444c62c73ca2fd79945],[0x6006efcabfd24f6197dff20d10b516a1c6ab237cee68f1],[0x58591e7ae4ab56f27959dcf760d1a4443ea40e8fddb56e]] b61_753 (by decide +kernel)
theorem b61_765 : ShortThrough d61 t3 765 :=
  pushShort [[0x25a6edf905760de1d0971e7ca150f5714f4ee6eb4b0e87],[0x59bcf389578bb78c4d718ac10e34af4a6cbd68133b2a96],[0x5b8a12779206dab3ae9f537ff833104814f79a7cf800d8],[0x2d9b5fff53e7a7415fcf23b5ee8ef7b87866b6153e4a64],[0x1d9ed2aae77de53d6a74bb128a975ff9fb300acc2e60bc],[0x3f9f9cf5d79849a1b493afb23385cab5743fb65e1813ec]] b61_759 (by decide +kernel)
theorem b61_771 : ShortThrough d61 t3 771 :=
  pushShort [[0x11b42e76d9b14256ebebbcd10f23567b3652b500b770fc],[0x3f5d5a94b162d82cc70608cc8721e530303691c4d9cfd6],[0x2c6fef06d20225b1b5ff9d27380917d2c4228bc5137002],[0x8ea3fa9a0366ffa470398f8ddb1d6081520d4c5be8f32],[0xc08e1c2d33cc122bd0a68c2109971ca654b28204ae971],[0x5418ed7bc8424d153f3ac71e04c09085bf8dc4619df5b2]] b61_765 (by decide +kernel)
theorem b61_776 : ShortThrough d61 t3 776 :=
  pushShort [[0x45c0da15667846c679870da283ba8f42739b26488d7552,0x28faf3f62e10335baca9795640d3f32a987d85e8d19188],[0x1c31dce95b4b80226759c56266ba68d3e3209eef56345f],[0x51e5643d1b7a77958976d0bc64889d99a5776e025601e9,0x478d7a26ef51272ad44f3d50dc70bebe2f8b357c1833ea],[0x361c919e7f7da4964d1d7f4fc473905483e41e6f9ee3c0],[0x642797e0c6b34d58ffb2865d1ef3aedec05da96654ef47]] b61_771 (by decide +kernel)
theorem b61_782 : ShortThrough d61 t3 782 :=
  pushShort [[0x176d114bd21c39059116d5912e3447c5230330ed6c47dd],[0x3649ff641aaed8fb2a16be3e1381b0c9022d9eedc7dfa0],[0x5913664d9c6163fed30c4e72f8ac6efd12ce75a2bfca5c],[0x5245061a3924061da98ec4714cd5d76accee36f0f0e7bc],[0x4548c738cb470b1da2abca88f2f511b402f4d7c50888c0],[0x5bd8f0d64a05c79d7b6471798c90438fc9eeb796120291]] b61_776 (by decide +kernel)
theorem b61_787 : ShortThrough d61 t3 787 :=
  pushShort [[0x3c63965d72ff79612fde59d2722644a04ce5717ed7a8f1],[0x55ee68b4a4e6c73cd70048a49bed266a17a5292b4442e4,0x21ee9745bed59a13399a8933bfb23698c8398444cbe043],[0x9a8560b73b2d67752102e4a1767883ccd6526aebb7750],[0xe7cfeb8c9b04407b2c2b720367c2bab378f6c44164a0],[0x5723711dcd3130f16896e8cdbe1cbd4b316033f48f04f0]] b61_782 (by decide +kernel)
theorem b61_790 : ShortThrough d61 t3 790 :=
  pushShort [[0x2fba3eb7178da41d11fdbd9d1afc2a2e845b7ec2b8b734],[0x45802a2ea38f543cec41decfe324579aee00ee94d8b47a],[0x31b545d585545c5d4cf8f7624c6920db114be67dff6c3e]] b61_787 (by decide +kernel)
theorem done61 : Finished 6 1 := finishShort k61 b61_790
theorem done71 : Finished 7 1 := finishLast k61 b61_790 c3 (by decide) (by decide)

end
end Twelve20


namespace Twelve20
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
section
def key12 : ℕ := 0x1fffffff3515fffffffff05e67ffffcc7fffffffffffff1dfffffffff377ffffffcbfffffffffffffffffffffffff397ffff96ffe57ff94ffffe1fffffffffffffffffffffffbbfffffffffdbdfffffffffffffffffffffffffffffffffd21fffffffffff6affffffffffffffffffffffffffffffffffffffffffffffff27ffffffffec1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc97ffffffffffffffffffffffffffa4bfffffffffffffffffffe1481ffffffffffffffffffe47ffffffffffffffffffffffffffffffffffffffffff97ffffffffffff90fffffffffffe3fffff6bfffffffffffc4bfffffffffff5dffffffffffff1dfffffffffffffffffffffffffffffffffffffffffffffffffffda7fffffff1bfffffffffffffffffffffffffffffffffffe10ffffd63ffffffffffffffffffffffe33fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8bffffffffffffff15fffffff13fffffffffffffffffffffffffff07ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff207ffffffc47fffffffffffffffffffffffffffffffffffffffffffffffff87ffffffffffffffffffffffc71ffffffc7bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0effffffffffffffffffffffffffffffffffff017fffffffffffffffffffffffffffffffffffb8bfffffffffffffffffffffffffffffffffffffffffffffffff0ffffffffffffffe8dfffffffffffffffed4ffffffffffffffffffffffffffffffffffffffffffffffffffffffc37fffffffffffffffffe17ffffffffffffffffffffffff913ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe13ffffffffffffffffffffffffe0ffffffffffffffffffffffffffffffffffffffe60fffffffffff828a3ff027fffffffffffffffffffffffffffffffff537ffffffffffffffffffffffffc17ffffffffa2b03ffffffffffffffffffffffffc13ffffffffe00fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1effffffffffffffffffffffffea7fffff01ffffffffffffffffffffffffffffffffffffffffffffec704213ffffffffffffffffffffffffffd5bfffffffffff57ffffffffffffffff59fffff1cfffffffffbfdf887fffffffffffffdf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8dffffe82ffffffffffffffffffffffd31ffffffffffffffffffffffffffffffffffffffbe7fffee9fffffffffffffffffffffffff10fffffffffffffffffffffffffffffb7fffffffffffffffffffffffffffffffffffffffffffffffecefffffffffffffffffffffffffffffffffffffffffffffff98ffffffffffffffffdeffffffffffffffffc63ffffffffffffffffffffffbd7fffffffffffffffffffca5fffffffffffff8b7ffffffffffffffffffffffffffc2dfffffffffffffffdf7ffffffffffffffffffffffffffffffffffffffffffc91fffffffffffffffffffffffffffffffffffffffffffffffff9dffffffffffffffffffffffffffffffffbcffef1fffffffffffffffeefff32ffffed1ffffffffffffffffffffffeedfffffffffff7cfffff75fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0bffffffffffffffffff74fffffffff847ffffffffffffffffffffffff3d7fe05fffffffffffffffffffffffffffffffffcafff3e3e3ffffffffffe8fffa1ffffffffffffffffffffffffffffff73fffffffff367fffffffffffffffffdc845fffffffffffffffee3fffffffffffffdc3ffffffffffffffffffffffffdbeddff84fffffffffc37ffffffffffffffffffffffffdb7fffffffffffffffffffffffffffffffffffffffffffffffffffffffe0dffffffffffffffffffffffffffffffffff6cffffffffffffffffffffffed7ffffffffe8bfffffffffffffffffffffffffffffffcedffffffffffffffffffffffffc85ff7e7ffffffffffed5fffffffffffffffffffffffffffffffffffffffffffffffffffffe7dfffffffffffffcd1fffffffffffffffffee6747ffffffffffffffffffffff6965ffffffffffffffffffda3ffffffffffffffffffffffffffecfffffffffffffffffffffffffffffffffffffffffc3bffff4cfffffffffffffffffffffffff62fffffffffffffffffffffffffffd9bffffffffffffffffffffffffffd95ffffac3fffffffffffffffffda1fffffffffffffffffe6fffa07ffffffffffffffffffffffffffffffffffffffff02abbfffffffffff65ffffffffffffffffffffffdfdfffffffffffffbc3ffffb27ffffffffa53ffffffffffffffffffffffffbbbfffffffffffffffffffe3ffffffffff2f58fffffffffffffffffffffffff9a7ffffffffffffffffffffffffffffffffffffffffffd8bffffffffd41fffffffffffffffffffffffffffffffffffe21ffffffe2efffffffffffffffffffffffffffffffffffffffffffffb0fffffffffffddbfffffffff60fffffffffffffffffffffffffffffd7fffffffffffe55ffffffffffffffffffaf7fffffffffffffffffb63ffff6efffffffffaaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc33fffffffffffffffffffffffffffffffffffffffffffffffffffffe2747577ffffffffffe0cffffffffffffffffffffffffffffffffffffae7fffebe1d247ffffffffffffffffffffffffffffffffffffffffad9effffffffffffffffffffffffffffffffffffeb5ff697ffffffffd67ffffffffffe9bfffffffff7ba73fffffffffff58ffffffffffffffffffffffffffffffffffffffffffffffffffff17ffffeafffffffffffffffffffffffffdb7ffab7ffffffffffffffffffffffffffffffffffffffffffffffffea8ffd57ff54fffffffffffffffffffffffffff1dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffedaffc2fffffffffffffffffffff53fffffffffffffffffffffffffffffffffffffffffffffffffea5ffffffffffffffffffffffffe2dffffffcebfffffffffffffffffffffffffffffffffea3fffffffffff29a4fffffffffffffffffffffffa87ffffffffffffffffffffffffffffffffffffffffffff987fffffffffffffff9abffffffffffffffffffffffffffc67fffffffffffffffffffffffffff4fffffffffffffffffffffffffffffffffffffffffffffffffffffffa77ffffff3a7ffffff36fffffffffb23ffffffffffffffffffffff387fffe4f18ffcf1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd37ffffa67fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdcffffffffffff517fffe95fffffffffffffffffffffffffff637fce2eaffffd69ffffffffffffffffffffffffcadfffffffffffff993fffffffffff12ffffdc1fffffffffffffffffffffffffffffffffffffffffffff4bffffffffffffffffff0f7fe95ffffb67ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff33fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff807ffffffffffe24ffffffffffffffffffffffd6bfffffffffffffffffe29ffffffffffffffffffffffffe83fffffffffffffe93ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe15ffffffc4dffffa219ffffffffffff597fffffffffffffffffd23fffffffffffffffffffe1cfffffffffffffffffffffffffff7b7fffffffffffffffffffffffffffffffffffffc57ffffffcfd47fffffffffffffffedcffffe8dfffffffffffffffffffffffffffffffffd19fffffffffffffffffffffffffffff72517ffffffffffffffffffffffffffffffffffffffffffffd47ffffffffffffffffffffffffd847f437ffffff317ffffffffffffffffffffffffffffffffffffffffffffffffe11ffffffffffffffffffffffffffffffffffffffffffffffffffffffffc6bfffffffffffffffffffffffffffffff257ffffffffd13ffffffffe87ffffffffffffffffffffffffffe32fffffffffffffffffffffffffffffffffffffffffffffffd0bfffffffffffffffffe19fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb13ffff0d7fffffffffffffffffab3fffffffffffffffffffffffffffffffffffe83fffffffffffa0167ffff9fffffffffffffffffffffce7ffffffffebdffffffffffffffffff5d7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc6fffffffe7dff157ffffffffffffffffffffffffffffffffffffffffff66ffe7bff70fffffffffffffebcfffffffff9e7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9dfffffffffffffe97fffffffffffffffffffffffffffffbfffffffffffffff1e7fffffffffffffffffffffffffffffffff0affffffffffffffffffffffe58ffffccdfffffffffffffffffffffffffffffffffffffffffffff3affbd7fffffffffffffffffffffffffffffffffffe73ffffffffffffffffffffff93bffffffffffe03ffffffffffffffffff8a05ffffffffffffffffffffffffffffffffffffffffffffffffff9c7ffff37ffffffe4cfffffffffffffffffffffffff06ffffc31ffffffffffffffffffffffffffffffffffffff9b7ffffffffffffffffffffffffffcd7ffffffffd73ffffffffffffffffffffffffffffffffffffff2e7fca9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffea5ffffde9fffffffffff17ffffffffffffffff9a7ffffffffffe09ffffffcd6c0ffffffffffffffffff037fde7fffffffffff22ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff99ccbffff767ffffffffffffffffffffffffffa03ffffffffffffffffffffff527ffffff20fffffffffffffffffffffffffffffffffffffffffffff937fffffffffffff4fffffffffffffffffffa87fffffffffffffffffffe30ff81ffffffffffffffffffffffffffffffff98b5bfffffffffff30ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebfffffffffffffffffff97cbbfffffffffff2dffffe59ffffffde5ffffffffefafffffffffff877ffffffa5bffffffffffffffffffff13fffffffff95fffffffffcabffffffffffffffffffffff42fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff72ffffffffffffffffffca7ffffffffffe1b758a06dffffffc59ffffffffffffffffffffffffffffffffffff28ffffffffffffffffffffffffffffffffffffffffffffffffffffffffadbfffffffffffff2d7fffe4bffbc7ffffffffffffffffffffff107ffffff807fffffffffffffff93b33fe50ffffffffffffffffff557fffffffffffffffffffffffffffffffffffffffffffffffffffffc9bffffffb8e4b24ffffffea9fffffffffffc67fffffffffffffffffffe12fffffffffffc07ffffffffffffffffffffffffffffffffffffffffffc8fffffffc47ffff237fd35ffffffffe9e1cffc7dff917ffffffffffffec94effffe47fffffffffffc87fffffffffffffffffffffffffffffffffffffffffffffffffffffc47fffffffffffffffffffffffffffffffffffe5dffffffffffffffffffffffffffffffffffffff9e7fffffffffffffffffffffffffffffffff8d7fffffffffffffff927fffffffffffffffffffffffffffffffffffc69ffffffffffffffffffffffc83fffffffffffffffffc27ffffffd13ffffc7fffff61ffffffffffffffffffffffffffffffffff5c7fffffffffffffff7efffffffffffffffffffffffffffffffeb7ffffffffffffffffff
theorem u3 : LongThrough key12 d70 t3 3 :=
  pushLong [(0x9249249249249249249249249249249249249249,[0x8c93914d2c0f4aac235eb82f0ff8c87c54fcdbd8dde657]),(0x492492492492492492492492489249249249249249249252492,[0x41a7378038f2cd47a32d8fcaa1b9bcc178c1e92121faf92]),(0x4924924924924800024924000124924924926db6d2492,[0x4b16347af72f7f7caedcea388f2e03e8336f5cdc1a463f4])] (noLong _ _ _) (by decide +kernel)
theorem u6 : LongThrough key12 d70 t3 6 :=
  pushLong [(0x4924924924924a48024924920001242648484906db6d2492,[0x40ee752f5469bc4add93b5b00b131cb4ca644c330130ed5]),(0x49249249249249249248924925124a2496092606db492,[0x1697f3065235851a69dadb6f6e429066f61186ca37a79e3]),(0x924924924924924924924924924925244b6c924925244b6c9,[0xe2fbcccc00fcfca0ef738b14af97b1acdb63735ab97099])] u3 (by decide +kernel)
theorem u9 : LongThrough key12 d70 t3 9 :=
  pushLong [(0x9249249249249249249249249249249249249249249249,[0x46f104a4d39382ff2b4b1b2ba4a55a0a401a044c2e38d81]),(0x924924924925124924a249249249249249249249249,[0x3b75233119efd0bbcf56ad2c1b36219bf2734d7b2251c5b]),(0x92492494892494892492490092492492016c0000000,[0x3be44b14bd9a2ce28e62b61d870121fca3e969daccd63f6])] u6 (by decide +kernel)
theorem u12 : LongThrough key12 d70 t3 12 :=
  pushLong [(0x924924920904a412249209082409241208d89248240,[0x349894778570dcd44c25afbf927f62cae7b07907a8f3bde]),(0x120825128128929048944948848a28944a001209048,[0x41b6b3031219a09c606f97bddd147aa693620a21aa0cd37]),(0x124924a44a249249249249249489249249249249241,[0x1c30831dce55f3bcd1073012e32e365a69425fd7c633e4d])] u9 (by decide +kernel)
theorem u15 : LongThrough key12 d70 t3 15 :=
  pushLong [(0x124929224949124a48925249b6892492492492092db249491,[0x9dc38aa75d449a95a4ed2e0e7428dc1db40d899094d093]),(0x12492db849249249249249249349249649249249249249492,[0x1054d478ce7334909d5125d880358e82f548a5bccc1f047]),(0xb6c92489249249249249224924924a249249491492492492493,[0x23b51ab2609f6c5c0d850c66eeee97d18b2b49a8b3d37b6])] u12 (by decide +kernel)
theorem u18 : LongThrough key12 d70 t3 18 :=
  pushLong [(0x9292495b5124920052449049324b6c12636d92492db492,[0x16e1d69a713016abcd8b1650ae8188d6d6703678c3892ef]),(0x1249249249249249209209249324924b649049402480092492,[0x5ba69dc90cd691e8acc4a1ad75171ac8c369be3ea6cdf1]),(0x49124920036c009240009292209224a4912490494492494db920,[0x34e9d0ca2add9ce3a0258fd5bb1d4c8310803130fb3ed60,0x3d150f3f0d3ade02b0be7ffcd10e6b45ce85662d40f400])] u15 (by decide +kernel)
theorem u21 : LongThrough key12 d70 t3 21 :=
  pushLong [(0x9249249249249249248924924924924930925a492492492,[0x2c9660c920bb32f90eb5065cb2582c86f2cb00eaa0b00a7]),(0x49249249249249249249249249249249249289249249249249,[0x39192190a6b0bbb9fb34f004834e28373677025f8834ea0]),(0x4924924a44924a44924a49249370926134981324925b249252,[0x241f6b1e265a53d450d4fa35ab835501291d532ed51cc92])] u18 (by decide +kernel)
theorem u24 : LongThrough key12 d70 t3 24 :=
  pushLong [(0x492492db649249249249249249309259249249249249249b52,[0x1952083af9f558222862659ba5423df130ddde85721f07]),(0x492936da49124924a49249252225248929b4c92494926d2,[0x3d3bfafd84f231592ae68968b7b4d96efe83feae36ebdf6]),(0x9244904b6c129200000125125c49224b25000925b609490,[0x2620f352026646c51372c227cdfdd71869f23ca34348e5d])] u21 (by decide +kernel)
theorem u27 : LongThrough key12 d70 t3 27 :=
  pushLong [(0x9249252369256a4924da4c92492492592492532496db49b492492,[0x3cf09c238cd2c114d9ce4f2d9f1122876fab52b3b6760ff]),(0x9249249480249240009524948991480048920041b6db9246d2,[0x1c87cd466366ce57219c5a3db3f4d47b21fbecc21171711]),(0x9249249249249249249248926926124924924a2494924926d2,[0x49ca2f2f6bda34f855da2239e8bc75cba98726641ba06b3])] u24 (by decide +kernel)
theorem u30 : LongThrough key12 d70 t3 30 :=
  pushLong [(0x924924924da4924924936092496d225249b4124804929124924ad,[0x9bece67162fa5d21ed7772666dc59cdc696fffc8bbfa72]),(0x924da4936d809249009024926d25804824024901b6db4926c0,[0xc161dfa72080c5fc54f72f3047adbce7aef348df5895ac]),(0xdb6936db69009256a49224924925124824800005b6db6db6c0,[0x3d820cd19dd1f9cab6e5f7e8b998af286a771cb83cc227f])] u27 (by decide +kernel)
theorem u33 : LongThrough key12 d70 t3 33 :=
  pushLong [(0x36db0936c36924926924d225324924b65b2090c101b6d26d8,[0x36ef74a48290e0482081190b17a234660ef0a993310c28d]),(0x9249252489249249240924924124924901b6c0000492492,[0x2e5674c3381ebc1c4962b5cc6e691e3f2096c3be58e6ef]),(0x92492492492492492489249249249249309249492492492,[0x4b2fd48878f73824b279d65fdd84dc5862eaf62673c84de])] u30 (by decide +kernel)
theorem u36 : LongThrough key12 d70 t3 36 :=
  pushLong [(0x924db6c24900024924da48924924940924824805b6db000,[0xe11e4e89275b465ded5e0fed6e704ace57b6008303077]),(0x496d92524d240024c92125925249244924824b24b049248,[0xf623ae1774164777ab336fdf4e5b47a7125fab5387afcd]),(0x924924b6c924929224949124924a49124924a491249289251,[0x35f6904da4bcb8ae3ca1477869d2872c5202111d3e22a31])] u33 (by decide +kernel)
theorem u39 : LongThrough key12 d70 t3 39 :=
  pushLong [(0x4924924924924924a2492492492492c9249249249249249,[0x46e3f0a4b629fa21717f6d3cd6b89ad37b08e1b67a2f0bd]),(0x24924924924a24924924924924924a249249249249249,[0x490c7b7562089b840718e06b6b578d56ce1dc7b435d17b5]),(0x24924924924924924924925224924924a249249249249249252,[0x1e71e9b81847e21017448e9a66c0946510d65f825165bab])] u36 (by decide +kernel)
theorem u42 : LongThrough key12 d70 t3 42 :=
  pushLong [(0x24948925248925224924924924b64c49224925924b249252,[0x49a91a6d00033f0fbc2fd8c8c8dcec88261573089547900]),(0x24949b6c94926c024924948924244a409252249002409252,[0xc24ee8ccd82cb63009f0a3b37cf4eb2fb2311a0daadac4]),(0x924225b0002496c36c92896d12d9209243249249200248,[0xe218fd428def04081c7201cf265ec48511633b7721c7c6])] u39 (by decide +kernel)
theorem u45 : LongThrough key12 d70 t3 45 :=
  pushLong [(0x24924924924949224924924924924924924924a492249249,[0x25f1cdfd466bbd3188337b98fab1b6b7a5f7294e8cf6785]),(0x2496c925224924924924924a491249249249449249249,[0x30079a4e77595b91c70e2847607150fc6ee82b83a6e4a45]),(0x2402492126d241b25a4912d92412036d26492480db000,[0x489a95794a43a22c6affd08587933930b8d42e8961c7751])] u42 (by decide +kernel)
theorem u48 : LongThrough key12 d70 t3 48 :=
  pushLong [(0x249249249249249249249449249249249289249249249249,[0x10d6df725db1418d623f61e962405b77e66bc02ca3c86ef]),(0x249249249249489249249249249249289249249249249,[0x2891539349e29dbd79f63a0d88637dd929871031ce178a4]),(0x492492492492492492489249249249249249249492492492,[0x90663fa8b93c2873213bbfac278f20c337c6bcc187fb3d])] u45 (by decide +kernel)
theorem u51 : LongThrough key12 d70 t3 51 :=
  pushLong [(0x924da4924924924924da4924924924dc489249249849249249249249492,[0x8ca4c900565afd1e537c0232097327afdb16a8379311b6]),(0x492912c964a4522492900900924d2722489c49009000009249009,[0x3c5620aca15a4e8faa9e9414af5b3deaca2227905a3ba72]),(0x9249249249249249249249249248924924924928924924925249b6d2,[0x3b18b11bbcb5036465d2da9713b93627ec063c1d2f855fc])] u48 (by decide +kernel)
theorem u54 : LongThrough key12 d70 t3 54 :=
  pushLong [(0x9249249249249249249249249248924924924a44924a249252492492,[0x4765bcfd971480902bfe685093d8d869a7fb14919d6944a]),(0xdb6924924036da4936924924db6c924925b6d825224024121b6db000,[0x245ccd445121099bd041dd5c711bf2b2b4cfb46134a6f0b]),(0x92492492492492492492492492249249249249249449249492492,[0x1a2615a689db1ea880b60995ba9f1c4f9b9a64382eac469])] u51 (by decide +kernel)
theorem u57 : LongThrough key12 d70 t3 57 :=
  pushLong [(0x92402095a92492092492492492249249211252489249210012412,[0x36c1d9fdffe2b4cfd4542212ff038515702674db931df57]),(0x92492492492492400090482492249249401240489049248492480,[0x221992e54a0385eb06062550b07e5e3f63a5807b0e8119a]),(0x249009048252492249009252249249241249200249249244849209,[0x2c4b5ae4a3d08cf78a4706c1cd81d14f84695601b98f6ee])] u54 (by decide +kernel)
theorem u60 : LongThrough key12 d70 t3 60 :=
  pushLong [(0x24924924924924924924924924924924924924924924a44a49b,[0x2cb6518801b317623d9727698d0ac4e4f157a2c7d6d63b4]),(0x2496c924925224924925b2492492492492492496d124a24a45b,[0x3395093f6c6ab4858132bed229dce33ce617fb220dd69b7]),(0x2492763b124924925b24924964924a4912d924924924964924a,[0x207380ca2b0edf38e639bdbb2c70e639ab5d2d91fd44dab])] u57 (by decide +kernel)
theorem u63 : LongThrough key12 d70 t3 63 :=
  pushLong [(0xb5b6e36db75b4924924924920db75b6e404924924924924924a249248000,[0x15df45e0aa94cece480866d37eb6f277a0f04735b422757]),(0x24925924924924964924225224924925c2492492492492492c9609,[0xba4a1fc53896df910948734b1d1480a5cf536047395ccd]),(0x6db6db6db6db01b0936da49314304924924c64904904b6402db6d2000,[0x12103d96eb234596f77336fd311769b5b6552fae1529245])] u60 (by decide +kernel)
theorem u66 : LongThrough key12 d70 t3 66 :=
  pushLong [(0x6db6d24924dbb1a49ecda49b48124a24924924924924a24b6da6db,[0x1c36b161a62a4bde6038c047ae86698b99156e72b8289e7]),(0xb5b6e36dd49249249b49b6dd6e46492492c924924a2492492db712400,[0x358e8b871d0d07c4afaa2515f18a30ad091d2315e2a68d3]),(0x92376d6d249249249276d6db7192492596492c945a2492cb712480,[0xb4075eff3bffc51d8af93187ae40b04996225835fac725])] u63 (by decide +kernel)
theorem u69 : LongThrough key12 d70 t3 69 :=
  pushLong [(0x6e48d80124900a8492cd802493124924c24ec4928924ec48123498,[0x33c74aebb987dfed76d11bacf64d84c0263e42a89a0c1bb]),(0x249249249349249249249249249349249249249249249249249249,[0xdd0f6f35f3e8e66528d5d580bd540244baf94a5f5f9ff7]),(0x2496db64b6db59c4c12d848962124b25a009009029249048080,[0x4b1f13041a0c07069180d4c1fde1d5e219c7fb55e6b2649])] u66 (by decide +kernel)
theorem u72 : LongThrough key12 d70 t3 72 :=
  pushLong [(0x24924924924924948924924924924924924924924924924c249489,[0x18932519a881cdce3eb4690e7edc347caaa4b56c84b99a8]),(0x24924924924a493249249249249249249449249249249249249,[0x265ca203d50f527938b5ddcd8b665089a3eceaf26eaaaad]),(0x249249249249289249249249249249259249259249249249249,[0x1a0ea3262b85c3402f70e854394bd81ef65dc3e29e72dca])] u69 (by decide +kernel)
theorem u75 : LongThrough key12 d70 t3 75 :=
  pushLong [(0x924926d36924924924924924926d36db6c924925124a2492492412494926db,[0x32a983aa30090ba61495eb5adeed44eeea5d202c41b3043]),(0x2496db6db24924949224949224924924924929244924925244a24924a492,[0x1d45fdf587bdb2a43d4a30060ffc9200b25941eae3e540f]),(0xb648dc8056c049249249a4920056c092304d24984c24925128a24924da04012,[0x2c8f38b0e2648a3a43d773ddf81b58867178281471a25cc,0x1ca02b663ec776d0b10cfb534d2b9cf5303271b29fb8624,0x2f8d8c5515577999c1d83720e2b1a237e87aa292270c5dd])] u72 (by decide +kernel)
theorem u78 : LongThrough key12 d70 t3 78 :=
  pushLong [(0x249249249009249248000248249009248249249249449249048049309252,[0x393b32ee2e781c3b23bae23ff67f87d11e9b9e88bd1502f,0x359e958cc297f4f68a49725b37b08e52dbd121872083873,0x2575d69313dd5441182086c5611aabf22b585d8e1d82185]),(0xdc91bb724924d349249bb746db2492596492496592492496edd1b6d2492,[0x3b4dd283712ce35c162f92d9fd33f321353856d31101f3]),(0x24924924948b65b2494894892480406924492492d92492c9049212,[0x1f8014236ff78bf6dfe8ca224b38cee6c9bd3ec1eafc4cd])] u75 (by decide +kernel)
theorem u80 : LongThrough key12 d70 t3 80 :=
  pushLong [(0x492492492492492492492492492249249249449249251249492492,[0x5186fa8622d6b4cc3b92e5efc6f92cc63bb92c6326e963]),(0x24924924924924924925224a24924924c249249249249249249289,[0x1fd3093ea751c59334658b5cd8661f0711b60442677d527])] u78 (by decide +kernel)
theorem u81 : LongThrough key12 d70 t3 81 :=
  pushLong [(0x4920db6906db4920904800906c0241248900000048001200000012,[0x384fbdc2e11ca39d57ed84bf495799eb09f793c7f2e3fd3,0x45187e20544702f5d9833c4580de07f5b2a100977dc645d,0x3acba08c8854e5a257e5a17f1abe276e917b0194c4e8ed4,0x1a4648cc669876740c08a80f8150218023d08c2a30a9e7f,0x3578a7e52d0cd31d5aa6b3e2f7573872b801cd41e3d3c3a,0x372720290b3324608c103e84137ff4ec5a39e2cb873f78b,0x421fa6e920281753dfe15d78193ec4712f16dd3feb3ffbf,0x23fa39565e1bab3aefe49d289b4a77374a039e6d50606bf,0x40be7430e0ddd57e4fe796eb1f734c21cd0e24ea7fe6fa7,0x13025819e66d16d5611769204bad46930a2126584d545dc,0x450261c0fe145a7fedf5ac17f4f3823f56052bca8d771a,0x2f077d2e1790fd1efdb0075d865725c9c8fcefe4691715f,0x41d7fb69fbdab4febb661b5de7a9ac0056ddf2d55390cc0,0x37e8b37fca226a9ecf82e2aad7f5ed954f3f3ecf50e5a4f,0x41847eeaf0b23d1e946e56afc683a53f0563ddc65922a16,0x1e9cdc7054c6e3d7d78582587cd8d192fc9e5fcfa9dcf30,0xb12e9ecd53dbdb8b8cfcf997de11b0ba8801d19a4bfda6,0x111a71243ebabc1c3b5dd2557a1134fd185b6eb8760ea9f,0xf5ac11adbc469b0ca7c3c30739b391dcad6303c64b7e23,0x32c4ba05a7263bc840f2bcbcf6c0267245b0b58a2857687])] u80 (by decide +kernel)
theorem u84 : LongThrough key12 d70 t3 84 :=
  pushLong [(0x24924938824124924a492289388241309249241249441249048246,[0x3adb122b72e805f9398d6f4eac1f6e9eb97e6577b775f14]),(0x6db6db6db6dbc924928d24924db6f124930b24924924924125b6d8490,[0xf2321ef7a0d08dccbf208a06f76cc009e11373c37ac006]),(0x24924920824124920904824124922492494492004482422424a4490,[0x185fec8fac667f3c833af129a56fb17448be465947954ac,0x33bd8de036906ef4e5ac77fbf48ba113090cf77beb15ce2])] u81 (by decide +kernel)
theorem u87 : LongThrough key12 d70 t3 87 :=
  pushLong [(0x56e36dd6d24924924820dd6db10126824924964924924964d6c2400,[0x42a6be111863a79f474b66b7c490ca77e7003311970439c]),(0x12112892d96c9249201249249849289201249249249251891251,[0x35b5f21997a42f3dd4282cfd5c987ae2578b502ac238652]),(0x1249259249249249249259249249249249249249249249249249,[0x43ad72798cd642a0dd5364d9f121a9ffcdf3c84c7d262b0])] u84 (by decide +kernel)
theorem u90 : LongThrough key12 d70 t3 90 :=
  pushLong [(0x723b52492492493b5b6d92492492492492492492ed6db692493,[0x2374b411c8e7874b466372b408fe44cd61ab71b5a48116c]),(0x24924924948944a24924924948924925924a449249491249249,[0x3fa5300819038ff4994e85a4b223a81d855b95b17369b44]),(0x24924924924924924949249248364924924920425b004249249,[0x12c89bdb3a8e6bf09efb228583d9084bf129370861fa8bf])] u87 (by decide +kernel)
theorem u93 : LongThrough key12 d70 t3 93 :=
  pushLong [(0x249249249249249249249249249249249249249249492249249,[0x20ed4f0a6180f4b78e87b5cc005a1a719b016dca8895fad]),(0x2492492494892494894892494a12492492da44c24984b24944a,[0x3462db62fd04a241af697ec8a451e1962b50fbf4533a157]),(0x2492492492492529122492496912492492492094da249249,[0x4b0ab8a28386888a61daaa07a8ad9c1a4957233d9adabb6])] u90 (by decide +kernel)
theorem u96 : LongThrough key12 d70 t3 96 :=
  pushLong [(0x252249249212262240480c492112912490d8249248109000,[0x21b9176042d5cf420467dd6960a42a54d273bacd595cec3]),(0x48a44944a24924924948a44964924924a400094252509249,[0x1b4d22a2484a6b2de668ef02f96d702ecc1b8315ac7d4d7]),(0x6db6db6db6db00049248049b2492402490012090d96dbd9b6db,[0x11fe703ff33f63b21a1a56b8d68cfc78a4eb7e2d8367f1d])] u93 (by decide +kernel)
theorem u99 : LongThrough key12 d70 t3 99 :=
  pushLong [(0x49b49b6d248049b4920090092492634492094e001b6d2000,[0x1fd6032bac1780ba4d35a9a49fec3bd7110b917d5208863]),(0x49249249249249249249224924924924924c2492926d2492,[0x41d1b08ab3ce47a57a0ef4d2c215687ddb5aa106fb97c70]),(0x249249249249249249249249249249249249249249249249249,[0x18450ac565c2c7bce658e26f4f4db41feef27a538cbc983])] u96 (by decide +kernel)
theorem u102 : LongThrough key12 d70 t3 102 :=
  pushLong [(0x249248049240240a4a44224865b04924924a2482492488db640,[0x48e519b8404a7d3987d9b30fce93ac9b88451d6bf69ccbe]),(0x25224924924945a2c6c0024921929124824004924864b600,[0x167814d1423555add7a4da43d3488967322020e66b5b0b3]),(0x924924924924941268124991b0012492492893006da480049,[0x2dcd07071543e27fdd79d34b4c25cac4e55b7669e7e5a9f])] u99 (by decide +kernel)
theorem u105 : LongThrough key12 d70 t3 105 :=
  pushLong [(0x2636486c949125b24a6486c92d92090482490406f3780000,[0x1fc83c3bf8966bfea4754e64a0288f19ce6fd30a6bed666]),(0x249249249249249249249249249249249249249249249249,[0x20b8c8e32be811c3cd284b547c099938be5102fb6070d98]),(0x6db6dc8d249b6920d30db6c925b6482d904a2180036db6006db6c0,[0x27b0b1faf854f5408e2943afc84b4d3710b4051d3a24bec,0x350994462ab13274a3d334da1b41170edb02e5b44098a91])] u102 (by decide +kernel)
theorem u108 : LongThrough key12 d70 t3 108 :=
  pushLong [(0x6db6db01249a49a4906d824964b24905928800905b0904db600,[0x201e4f8cfd43e9e7ea73e606ff6dbdbfdd9314d2f248250,0x3a8b0f9003232d13d73fafed9a3d75d885dd045eeee9f5d]),(0x1b6e36dd4924924d24980042492492c92592508092000224836dd,[0x18072dd5863a08136f0ada920152118cdbade9808428422,0x2ae28630dcc50d18917cb3eceef36953e23e636f8622e59]),(0x6ec8d80124924834906db26924924924920b2892db6d80c0000,[0x4a41c3b71550507e310cb4bc2e4c4c5a6a771d181875b5e,0x8efb149359d476240642d409e420bc41396f75ffc5200b])] u105 (by decide +kernel)
theorem u110 : LongThrough key12 d70 t3 110 :=
  pushLong [(0x36da49b48069009248049344928948924824104a4824db090012,[0x3d4a43711bf3fe70fda4ff12be1dd33b70a6dab9676d1eb]),(0x24126c00904824904900924094c1208481049203600093600,[0x3f8e8cfa81b2168393370f97ea32ef1e63512de814c8e2b,0x3454c67cfb5feee07d888953724c887adbf68e0dcff7bf3,0x1d49301016f91c049c5fd803bdc8a23f2d92826a445dc45,0x166f9d61d9112785b820bbaea0b271c15b99a9a83ce016f,0x1a6c78f963703a7b316cc61192fa65bd5cf9b1a1fce232,0x104f31cae8746ae015b5475af0dcfa42174baee3d49c04d])] u108 (by decide +kernel)
theorem u113 : LongThrough key12 d70 t3 113 :=
  pushLong [(0x6cda49b4900da6d249249264928925924b2490492000de6db692,[0x3da2b09a4017f697d6d2d279dacf6708ead44532830505e]),(0x36926c00da6da55b4936492522492492492480cb6db6d801b,[0x6b1346a08cfce98f13816970469e85e0e194ecb5aa9191]),(0x2400b424936926900124d12494892492494412122d8480012,[0xf080a0752c6ff886c072150f9f813e6eb44f7f2d031ec3])] u110 (by decide +kernel)
theorem u116 : LongThrough key12 d70 t3 116 :=
  pushLong [(0x249249249249249249249249249249249249249249251289,[0x63ed6ce1c36c4106604fdd1c2140725495b69233958cbc]),(0x24924924925b249249249249249249249649249249249249249,[0xb252f19097796e8ff75222a3d9c41957438237730d81e0]),(0x124b24949929244b49a5406d131124a2c140020224044bb40,[0x42e6a72c4091ccdda292414f57e71da1eeb3637c029984e])] u113 (by decide +kernel)
theorem u119 : LongThrough key12 d70 t3 119 :=
  pushLong [(0x12d92c96cb65e45a2d124a0896cb648241289200381600781008,[0x1043202b195efa1803e0fd8416fed6b745bb79513130fe0,0x29ba66ab276ad55d1c91441ed3fd5a7e7a3c5c190b45e57]),(0x124a2514c86412494d840a05164925204924000e060849048,[0x16a26fd62e63e9446fd6770c3fccdef8bf8f3f52d0abe84]),(0x2c92c924b2492492532c92498c8248249248248249241040,[0x46591dd4ba20a2600c379f5babd93494fdb624ce2758f51])] u116 (by decide +kernel)
theorem u120 : LongThrough key12 d70 t3 120 :=
  pushLong [(0x36dc81b6d20da4900900012092490090000000000dc9128dd6c0,[0x2f9b47d29a7c3182a3dbd8fbd1d2d8e488494ce584c8b8b,0xbfa2c20cdd8d79c8105adb5b28928d7ba26dd37c4eb630,0x3551bdb35b4a6e8eefe950d90be68161f0b20e1752bce15,0xd6d4f9f834bd503d48cca4e800834c9449ada0cf663b55,0x4106acb3182431330c47a7e3d780ac7a773cd8d5e33dd95,0x21c553b119c69d39162d47d16f9087cfe9a3fb8c9da86cc,0x3c0973ff736746e68d4ba0c8c77e3a58b97f6bc6067064d,0x3d4b7aec9b3273e24323de15105151e9832cfdd79f23992,0x133f8a234421d98973975f32aa31703a741c7a45edeea03,0x23fb71b0858efa9db9b1ae78267bc7a8774de4b9cf07599,0x1a22372e839d7a0dc05980e1eddd988272885eb785871df,0x1207612d3be071a1f8d63e7adfc3366bd21682f161c0dd9,0x36eac6d21c8a93432407d49ecd035b2523f5aa7cc01fa02])] u119 (by decide +kernel)
theorem u122 : LongThrough key12 d70 t3 122 :=
  pushLong [(0x36c36d86d30da49a49a6db0c86cb2492cb08945b25b6c349b61b,[0x1a5d3db2520ee8d25637488bc402e48a09425b187a8037]),(0x36db8dc6db6c00d249200348a45b64b25a4c92c92db6db6db,[0x417fbee482126a5afa89e869f5c2d0c0321dc96bc20836c])] u120 (by decide +kernel)
def r122 : Record := (0x800000100000180c00002c4048000200249000002000,[0x14a99c9117874f71a71f1922ac7ff3c2e4604be71281587,0x3e5fe4823cec43c28c67fc56be4589f00a59811cd0accfb,0xf4d23be8aad2686f5ac0d83ffd05126c88f563704574bf,0x8e6f91fcc9119b342e729f3b332eb53353d77c49e28cbd,0x1ed587b15f6ad45c52803461b3b92188e6524a0da513a3c,0x22331037a3e8005aa39f29901ca5166aa2c2bb5424ce0f2,0x24fc0e688530469d184c71dbece844b19aaa600f668e037,0x19650e41fbd58418cd4652b3b2a2dbc6d59c001de3fdeb5,0x16f4477c001607618aad33d290fbd3c9e135ba3b68f90a3,0x404f9e2872b4871b106015e8d35118feb901ea7261eb6b3,0x429285475d36274f52f728a1e987873c9b4173a3a1cfab6,0x34fe7aa1b9d6bf28c86fc52316aacfec19251f24d1a395e,0x6298844e0b41405cde036a08c996c891d3faa1df46a3d6,0x9adc9c25e000e481eb17c791e191e59198905546c444bb,0x35844a1320815a2d193c4677f88c13d0528952d9c16a86a,0x1acccad2631835f6c1ddd4f8a3c18af4f28d005d5880fbf,0x3ee9cb9fc9a65fff2c54dcfc6390bcbdfdd091dc0a135f4,0x2459b5771daa3fc692acbfc004242c5c0edb752f1b3e4db,0x25fa3c5ffadb28bcc797c60e932066ffcf7acbcfe7f253e,0x6297e2e957ab0834f58ebd671f711a01bf9cdbd2a522ce,0x9f9b111fbcddba260f6d9a51d0122f943afb4b1f164968,0x111a8721b29ad8cfa7119aba7b50d59e481fae144dbc013,0x30d1de7c151cd6d7989a1b8402c120e3b4bcad6f2259b32,0x1b523aff3c22c37f42ca64e2bb6a5eb9129068054bb9136,0x2bb5089a7d7fcb91abc4ea7bb83f4e87b40e03d977887c1,0x4320d48f1137eaf6c2672211b298972d432159a0643605a,0x19cae08560568b2fa60bc5fce5ea5830edb968fb7e31d6d,0x16585eec4d5889adc95c2b8958b6b15d4544b88e357f2fe,0xf647a16da9d3a90591bfe67ecb051e89fc977b0228679f,0x1dfe5879cf3d8450376a3c39fc441b75c6149f2b95e1bdb,0x6289cec202b736743a381d14376ee3fa6f3211e92c239a,0x1671afa4f79bcc452e60ba78d78863e5db2a827dfc6000a,0x7673a5c7b30883ad66403090cccd738a95f848dd457b9c,0x2b86dd160543a3a59124d7e65dbec58eca348b82b8210c9,0x3f4191a90fe9473c5bede3b1aa56e9a8b724d4b1f628f3c,0x19087b1da0f449b0229f8def489be685d9644709a460c58])
theorem h122 : front key12 (rows d70 122) t3 r122 = true := by decide +kernel
theorem u123 : LongThrough key12 d70 t3 123 :=
  pushWide r122 u122 h122 (by decide +kernel)
theorem u126 : LongThrough key12 d70 t3 126 :=
  pushLong [(0x603dd0090492093ddb0d9dc9249249249241249024693000,[0x24c18497f061cb17922fc9ee749f5482e5adc4a44ebf31f,0x328729ad57665bc3c86bedf290455cb08f3836768d86e0c]),(0x36d225c8d84992db4930d825801a41b6932590486db600,[0x357f76a5b3c1f73bfba5cb3f7c987b4416397f8d9a7ac76]),(0x124924924929224924949364924924b24964924965a499249,[0x2cb6f9ce6be9661b23eada369906fc4dbee96af37784dcd])] u123 (by decide +kernel)
theorem u129 : LongThrough key12 d70 t3 129 :=
  pushLong [(0x12492400496c12492502012c9601001049249249241249,[0x34912c1f4394ac3d1483fb361c574bb9971c2b92f79ee3b]),(0x1249249249249249251249251249251649249249249249249,[0x350be3763b0c54b8f90d8ccf2fed1d5ab530d82df762f5d]),(0x496c92d92522493d04092df61800100125b249249241240,[0x305ad3956fa57bcf92c82b6b24e60e864fdcea38bd27830])] u126 (by decide +kernel)
theorem u132 : LongThrough key12 d70 t3 132 :=
  pushLong [(0x36c14886c32930c129a4d868960100961a29b64829804a,[0x3c0ea13c532a6272619fa44693ec8bc686024b508df1a09]),(0x20124804925224925b24e259249451259b49249249049,[0xde39c144212b70924461f6003d1366d30a679b925507d3]),(0x9249249249249249249249249249249249249249249,[0x2adc61a4c0b86381506f786e39ff3b70369bcf938f908dd])] u129 (by decide +kernel)
theorem u135 : LongThrough key12 d70 t3 135 :=
  pushLong [(0x49249249249249489249249289249249249249449249,[0x3bc03279354935c5eba25a9629b75cb46757b801b45cce7]),(0x9649241249249249221249249249249251249309249,[0x42c0ad872b572d6b50c74fa06eab48b7d0c29810fca73a9]),(0xc925124924a44925124944924944924928a48924924a,[0x25e10ae21d7aef3b8798be16f206fc208ddcbda7cd80660])] u132 (by decide +kernel)
theorem u138 : LongThrough key12 d70 t3 138 :=
  pushLong [(0x1822403c964d4108b268ab09092809a0904e96582c249,[0x33f803b603042cb27ac49a5925aaa0a297c34eb31d9fade]),(0x4924924924925248a49244848924924924e251449249,[0x34bc5e370d7997254964148d1d0e59ba8ead9b6e7a7dec3]),(0xa05841324968260820925260a2d24534d905a4cb,[0x3fdbd0d12f5796fc1a2000df303ae3eaf671a06cf0833a6,0x238d8167a0b5eb8e36f5ebf32efc33fed03a58d65ce7ea7])] u135 (by decide +kernel)
theorem u141 : LongThrough key12 d70 t3 141 :=
  pushLong [(0x125b2792cc46440884926120124804920c114e1b0cb,[0x9028dd97b1331b0368d93cda1269e73dac492767fd86dc]),(0x4924a49492484989224924000924904924da12449092248,[0x2df0b8025e13f46569b320e627387d47481d3e39f24ed40]),(0x24924924924924924924924944924e64924944924e649249,[0xad43a27b52672cdacce18ed5adfa713f21e324f7d57ba2])] u138 (by decide +kernel)
theorem u144 : LongThrough key12 d70 t3 144 :=
  pushLong [(0x249249249249249249249249249249249249249249249249249,[0x474cd243c15271d81f0f77ee60988fe4bbb6a262c9807a1]),(0x249249249249249249249249249249249249249249249249249,[0x1ea16ecc8d7587a4e435634cc5625429b9fffadf9b86952]),(0x249249249249249249249249249249249249249249249249249,[0x7a5aea4384995a3a4f419c00424236c5370a25c057a782])] u141 (by decide +kernel)
theorem u147 : LongThrough key12 d70 t3 147 :=
  pushLong [(0x24924949b489249249249b4924924924924945224a249249,[0x1174e6a3f7d2880ea642e81628370566b423c8307c615b7]),(0x24924924924924924924924924924970924924925c249249,[0x197bf6c8e2cf7224aea9b0a1875199b6ee16c168f75ebca]),(0x249249249249249249249249249249249249249249249,[0x3be002ec1e6a46ef31257f1f7347d09c30d1b93dd406173])] u144 (by decide +kernel)
theorem u150 : LongThrough key12 d70 t3 150 :=
  pushLong [(0x2496c9249249249249249249249249649249249249649249,[0xa5eec7776056537e350738958dec875ae0e6b08b2e3c05]),(0x26424924924924924924924924932124924924c849240,[0x1e9efb55eaabb2dfde681b8e4112a9048b8dc7e6fa5a64]),(0x249249249249249292249249249259249249249449491,[0x2b89913a16c8fd2fe0a78a6eb3400e04085451c047522fa])] u147 (by decide +kernel)
theorem u153 : LongThrough key12 d70 t3 153 :=
  pushLong [(0x249249249249249349249249449249449249249a49449249,[0x16c7fe354575b70544a8c6845b45d61bb481325e9914b17]),(0x249124b6da490249249b6d000249092409249252480249492,[0xfafebbeedf294823ae8feed4fff45348ded9ad4b7c55f]),(0x12492492492492492492492496db6c9249492252249249,[0x169c8a7985e39340035edc96b4e0ce7eddb4b9f699aa58c])] u150 (by decide +kernel)
theorem u156 : LongThrough key12 d70 t3 156 :=
  pushLong [(0x124b649290489249240009249264600049249249249464900,[0x4c0fe4562b9ea5f06cb307fc78e826dcf4e2a835ec6e1ea]),(0x124924924924924924924924924924b249249249249249,[0x4a8f2ecc80e6a8e811399146f55ff17ffaeb925a78c1511]),(0x124924924924924924924925b24924da48249264252248d89,[0xa415843c864ebd328326258f64aea70dd69cfb033207c1])] u153 (by decide +kernel)
theorem u159 : LongThrough key12 d70 t3 159 :=
  pushLong [(0x249124a49124a492492495a024924482520900d8002249000,[0x12db0aa0afc73b26fdc0cc64268dc8e45b89cbca72b4feb]),(0x4922495ada490122493725a4924c8d922db49168004920924b64,[0xdd6cc2f8227ad5b107dd850d6419a83bc195f2e684763f]),(0x24936db724802495a0004924924a249249a49228000492b40,[0x27afe303524f6c76c3be25b83554bb3c851956bae5005f6])] u156 (by decide +kernel)
theorem u162 : LongThrough key12 d70 t3 162 :=
  pushLong [(0x249249249249249249249484924924924924929244a492512492,[0x16b1faf72c0b76aae493d82ff911a805479b18f13d81e89]),(0x2492494892492492492a9129124b24925244a492492492492,[0x35bb73bc18de46dcd2b79e52ae6f9bf1685b8dba07752e0]),(0x492492492492492412449248248248249049000012492490,[0x192d6c796d15df358b40ae239100ad773e96c4f6c3493fc])] u159 (by decide +kernel)
theorem u165 : LongThrough key12 d70 t3 165 :=
  pushLong [(0x249249249249249248249241249249049249209249049248,[0x1c3a0a77c67105444bc272ad8b4406e568258cf07a3885a]),(0x924949124249244909224a481249201252409249000000,[0x43ae9466149f6097ef4a6c29b5eb01703d84ad130880114]),(0x92492492524894524892d024924900b049249640098009000,[0x47ef088e9518fcb60754565e9fae886434790c676fe7b7a])] u162 (by decide +kernel)
theorem u168 : LongThrough key12 d70 t3 168 :=
  pushLong [(0x924924924924924c24924924924924926124928a909249,[0x2d0d15c75e4cdac57b4a06e6c0f4dcf9c8c672eb8683e30]),(0x924930925250924924924924930924924924944924a449249,[0xb24f8070cc9dbe5732a3af3b10cb6508115af042d3b461]),(0x1b64890925926484824890925a249014909089048040048,[0x6e66ede3297fd0bb75717f6eff98e7db3de40d05c9a179])] u165 (by decide +kernel)
theorem u171 : LongThrough key12 d70 t3 171 :=
  pushLong [(0x9248049489492251210089249249021249040248109120,[0xa71687f0162315a243a360de0cd5185bb06c2c5696df91]),(0x132124925124925244a24a24ab4925125144928924924924926d,[0xb27848e7470ba6abf05cc1e236e3f2ca84b30781163899]),(0x1249249249249249249249249451249249249249249489249249,[0x3c03cf15097c9c31dca593a7a1c0a67cb274fdd64a7983c])] u168 (by decide +kernel)
theorem u172 : LongThrough key12 d70 t3 172 :=
  pushLong [(0x1249249249249249aaa4ad251251264a49849849009249249492,[0x205a50176a6ee2c815d1af2d90f8ca847a0f52e447b7f21])] u171 (by decide +kernel)
theorem u173 : LongThrough key12 d70 t3 173 :=
  pushLong [(0x244da4a405a92400000489480b6d480005090009240b49480,[0xc224b2cac9e72ba9046539aab83cedabbac07a29602fa7,0x484ee82f5bb119506a92c8994669eba818571f63aca9332,0x4df614c26c086b945397a223919616215eb49686833fb97,0x48e4b72c91891d27c0e85cee7f3a6d4e3666bda14b31da4,0x3b87fc0126d8b945de0809d09e21e9974d2b99e283f50d,0x38eb844f603fbbdd2d71f99c374a694269a95f2281985e6,0x32ebfc05c3e365a179bf2143d7399eb936c98f75bbe4e0])] u172 (by decide +kernel)
theorem u176 : LongThrough key12 d70 t3 176 :=
  pushLong [(0x1249249249289249249249249249249249249249249249249,[0x1657f5c3e31d34f1a5c274a8b8b11b7f7f8844267bed00f]),(0x124a48129216a409a89a92495495b6d04924924d00926d000000,[0x241499cae14c54659ab257996251250d6274bd0c424efd3]),(0x124924924924c24924924924924924924924a24924924924a,[0xadb85aee11411b5f92a0302eea52910950b54aa223df45])] u173 (by decide +kernel)
theorem u179 : LongThrough key12 d70 t3 179 :=
  pushLong [(0x9249249249249249249249249289289249249249249249249,[0x2624d89894294f2c10289718e44eadff05aa1f0d7c05697]),(0x9249249249249249249249249249261249249249309249,[0x2cef554491ba508b2299646df1619a0f16eb411d1708e91]),(0x1b24990924822424920890944840124c84a242009240249,[0x4410c1696e4d468979ea34597909acaa91db145cb65b460])] u176 (by decide +kernel)
theorem u182 : LongThrough key12 d70 t3 182 :=
  pushLong [(0x124824925244925244924928925b24925124b649cd96c8,[0xb497a22cf10fe2a36e04405262bac3e96a397ee7603007]),(0x90190484892948498c004948930920c48c600249081241,[0x43682042621f0eaf96c3998d0a1c7c5c48d15bc79cd92e1]),(0x9249249249249249249249249249249249249249249249,[0x16f9ce291e410c9253e0063d2d2afd5a5148967d2968cf3])] u179 (by decide +kernel)
theorem u185 : LongThrough key12 d70 t3 185 :=
  pushLong [(0xdb6db6d24926924924db24925924924924b44925b6924db6db,[0x1d004679065c87554f1a39da8e8b42a5b91098c728c3ef1]),(0x124c909b59289249249249249249249049249241249249249248,[0x130773764c573db0d8d16644d149697b838a70dd2c61a29]),(0x124924924818124924909204a08a249249049001249241292261,[0x48c476087bdf01c0d49b181cac19d6c7e97846c6c3c7a2d])] u182 (by decide +kernel)
theorem u188 : LongThrough key12 d70 t3 188 :=
  pushLong [(0x5a49249249269249551249249200489249249249049249249249,[0x32f38fb5b8a221e8716189a9d7eed7e3c5f122e40a88653]),(0x1249249249240492448412489288249249200281249009200249,[0x17b960ca5fac77fdba0c68c9827b17097f876b2279e6df]),(0x124924a44b6922534da25249008924944a25244925a401244,[0x2c4ee65355a126e86e44a043a011ffd19805167b20d36cd])] u185 (by decide +kernel)
theorem u191 : LongThrough key12 d70 t3 191 :=
  pushLong [(0x124924a4494a12912920092c008924904990b44a4c004a494,[0x2c3c86589f0f79b5fef9cd1a5e4fdb59f780abdb1316e83]),(0x1249249a4924944844a24924008924924924904924964924c,[0x1ece0221803db185ab1ebf74d5954d04830c391159c1f3f]),(0x251264924c0090482494892412002612d1209241209201248,[0x1b028268a4116c7f5eae5d794b9bf63bdff85ee8244529f])] u188 (by decide +kernel)
def r191 : Record := (0x36dc81b6c34920900d80c5a4802401b0002400000036da4037686c0,[0x1ff0457100b5a38243429ce269312906554ba9fe6ebcdec,0x2126d1f1082472b226f0677a308178b77fe4b0886e6ed73,0xe8f3fe05e061c706bb93553c91a3f04524d0c1703d116b,0x234db024b732ee10627f73d032c81cc6a46d6c1d59a60b4,0x2df677beb2fcd82c949266eafc78d2decbb38ccc3a01db3,0x219ae0f78a334e6fe79629106924b738965c835e161db93,0x10e09602d95271960c07fc7f45e177086fc180c3ac9941f,0x2366976ede9410c24c84b474562ef3cf048b0cec8991d8c,0x1d691a0c6fc7a33bac84d1977c503e61e23c1d5c0a7f0cc,0x1c099b7d418f90c88d2625492f5b8c5243ad5ee0786f61f,0x1a0e461b42014918cd888515ea507dc2617a071c915df85,0x493c3d591ddf522f11fb3880a1d28588b335570dc9a93ad,0x1a972ff15a282a595c00adb662ea5f8859aa4aa9ff4caaf,0xaecda0b9b8228406aeaca31de6629742f4cc87cd8c99f1,0x320a06fbd215c035128a7ce75e396414b16cdfb14f14312,0xbab96c850887a1b964fbab370da6e54dd4ecf0eb0c9a42,0x36b647f29afd6aef3a5b8756671514f5dc09358a268242a,0x1c391a46430245303a289754ac08f0dee58fb79bc4f44f3,0x153b37730effe444719643d663f9a39e655dc525b0e494c,0x2aefca9ce258e32720907db21ad35a645b111f277eb9507,0x3d76a0ef89af2f24dd1b9d366ef921aa9d00630e1d9118d,0x4b90d379c546027e2173e3575ffe56a91fba5a489327307,0x2b46aa801d1e9e0e2b3071767f5fe68f55f4cae4d55456f,0x34f041eb5a5c8111f3c230b01b2663a97c2fe470dcf2fc3,0x39e325cd83d4b9fabf5e713c8c8fe918d5f58b7377e139b,0x3c95cc1803c930af72d3a838a7366d564464d0792fb6fbc])
theorem h191 : front key12 (rows d70 191) t3 r191 = true := by decide +kernel
theorem u192 : LongThrough key12 d70 t3 192 :=
  pushWide r191 u191 h191 (by decide +kernel)
theorem u195 : LongThrough key12 d70 t3 195 :=
  pushLong [(0x36db6db4924924924936d92492492492492492492db6924db71b,[0x3aa4f54d185218b89ae41a9cd3d67c3b5f3132e2a674c33]),(0x36db6db6d272349369300121b6c90c06094826d86db6900db6c4,[0x320a30d0c1cf6c1297cffac1c2d6dad21b85de8cda6f7ab]),(0x24924ad496c9341249249204924924924926924a256c06c9049a,[0x3affcd59ed4d59829af2cd42628cb33a1c0137d7afae08c])] u192 (by decide +kernel)
theorem u198 : LongThrough key12 d70 t3 198 :=
  pushLong [(0x249269249249249249b849249249249249249a62402492492,[0x31518f14f8e2c5f059deb1319ec74a6de87c18dabc6c8e9]),(0x24924924924936d2492491249249249249249249493692492,[0x2de2f1da93acfdfa1a18036946cf0105774e227fbd2f72b]),(0x249249249249249249289024924924924a409249292000492492,[0xa1efd0ba07613df474b28bde9e4d4760f768e6df033721])] u195 (by decide +kernel)
theorem u201 : LongThrough key12 d70 t3 201 :=
  pushLong [(0x24926924924924924db24924924924924924b4d2693492492,[0xf30a525cb4283d47dbed4f6eed7e8f486a7b0bb0b0dfb2]),(0x249249249249249249248924924924924924924a492492492,[0x1e48dd12fb5d03bb807220d2725d06aeaeb78ac2eda256]),(0x12492492492492092492492240261259291280242292000492000,[0x3b8ef4aa69bc5c497687e167c95171461c8852bfb0b46aa])] u198 (by decide +kernel)
theorem u204 : LongThrough key12 d70 t3 204 :=
  pushLong [(0x1249349b0924a249260024924924920124824d21b7686db6e0,[0x388a96c5c5ebb808d2404305674616afbba839b6bd21b0a]),(0x1249249249249249249248924a24a24924c64924a492492914,[0xbc62100cb2e4478e45d88f6797069363641f2b425a7687]),(0x24932125b2d92492914894892492492616c949124924925124924c,[0x1458c40137a3eb0860fc67f8846b15c801cc3dffde40a28])] u201 (by decide +kernel)
theorem u207 : LongThrough key12 d70 t3 207 :=
  pushLong [(0x124b2496d92c92492c904a489048049209249241202241209000,[0x13515d5c02950f08e0df8130cccc7022f4d2fdbf594126f]),(0x124a24924924924924a24924a291249249249449249349849,[0x19ca7bbd3d4db7618c4fcd4535f10bd700f1bc0acd7560b]),(0x124928924924924924984a24948924924924a24924a24924a,[0xa0920b0a2e6cf598c85b8511ac2423e452a918737bb289])] u204 (by decide +kernel)
theorem u209 : LongThrough key12 d70 t3 209 :=
  pushLong [(0x92492512492492494a1291258009249248208249200240248,[0xb010dfa91707932891b308c4bee301a9c6443ff68b747c]),(0x9309248248261049209449250258241241248248248288248308,[0x4666661d5ab998b7dd3bf68ec19a3c600ddea8a09d098a0,0x2604c688b93fa829116e4052bb301de2c74f3d3ce60a586])] u207 (by decide +kernel)
def r209 : Record := (0x40074280084008540040200000002c040000000200000000,[0x304411082f87dd02ec3c91a7f35e6b6aaa16f0bcef6684b,0x199b5f6a3feeadf8af72371507d9aa68f892020192750a2,0x2007bb047890d3426e80965e810017f2bfe0023e51b31d7,0x34fad6faf095f89fdf27cbbc5a77f08b5aac6237ca717b3,0x2b44159d45bdda477663ff792076e5b2ac20b7fc46a8ad,0x2dc59c2e9f31d3d5ef30e08f30f3c5aec7a47de29a761b7,0x30cbc55f9b20319c6f6c06f2377b46d690d10591da9fc90,0x1425a76979e9f336cbb5dbf05a484d70154de78843b4acb,0x252580dde1bd223d8e3700a099ced71adcf90b08fd93566,0x2efa8e7f6695dc6f51faa6e63c103bab60c98e4f680ceee,0x205130072278d22a61c3cb9b9bc04f85e75c753ae9c44ff,0x12e17be5fe9b557ea3f7acd5293cd63550966f8250f5a10,0xebeea3c546ef274947bfb62bcd78579731ffa8c2c0b0ab,0x1082538f1d136248a155314f6ebfde92a9b9255f60057ab,0x40b03349fee702a7d5b390aa2c23debb37f0d65398be069,0x40f7cfedce25e75e7c6b00cbc27e87fbf5cfcada053d196,0x100e4153d0eef9771015c1ed80249b771839a217f42ff5a,0x39f1d3508fa290066f061ba9220c3cd8c5d94cdca4e328b,0x121af922c7827b3691efac2d224f2ca4cbf001709055c79,0x2f2b58b5b639227832d695c95a75b635736669f8bc0e262,0x3518ad62d57d8b65ca50d31b129b6731fdf7dc25bc4ce0f,0xf186caba2dc836f4822ebd95a610619a49068e50c2a65a,0xbdc699027c26dbb80045b7f32245cb272599d713a3dfb,0x3586a828d798e3d80000e94cb47d2ce0baf7b3dfc326aef,0x2af56dbe6830efe5474bce97245ac696afca0d6c1ab3a40,0x27dc7ff58356055c82d2f11070ea772e94fbd03de7b69c1,0x272342ee582a30db6eee3142463c89d19dbbc66c530651,0x2afb40c5c553691bcd8f15c856b683e2e0680507a05267e,0x571e2f70c1dfd01a049d36f1396abf1c24efa327966b24])
theorem h209 : front key12 (rows d70 209) t3 r209 = true := by decide +kernel
theorem u210 : LongThrough key12 d70 t3 210 :=
  pushWide r209 u209 h209 (by decide +kernel)
theorem u213 : LongThrough key12 d70 t3 213 :=
  pushLong [(0x249249249a4db492490541249248248249249241290092492000,[0x3822d6a229abcdd3a0322651ab5ae1d433f9011226e87ee]),(0x24924924925224924924092492492ca2492493124a3694492522,[0x2b990b8cc45dda1a6ae31811b64773b3a8ebbc4ce528eb2]),(0x12b5249b6d2922493482009241249241249249010002403492920,[0x461fafb8749bf1af774e24b366cf810c1d0a5574231aaf6])] u210 (by decide +kernel)
theorem u214 : LongThrough key12 d70 t3 214 :=
  pushLong [(0x36db6db6d26d24924924c924924920924920975b6db4926db6db,[0x14435c7f00e3de1682befe18212fd5126ba0aeafbd0497a])] u213 (by decide +kernel)
def r214 : Record := (0x7000e18000520000010018c41000048040001080270000480000,[0x35af59049f33e4124f8cf587a6d0474ba1ba828d8d61354,0x4472ddf85ab6c0d323d2c09030bac6389ff264935aef184,0x1260879cbdc24e5a508451fc672f2fd644060c5e8de71e0,0x1dc95979bbdd63b2a8282d70d6f7077674c7a4ed5b3533,0x42e17a30e884bf8c296801c3fc8d95b5a31e69ef8934e0d,0x39e46dd8e262260053e203b52cf8fe34e328a06cf825b7b,0x3473845366c7c78d82db884b86854cdbb2588ee94a0a6d6,0x124e0d18b0ec4edfe0739e53e78a21ad7144c033a01d3d2,0x302de003c39a74a68af38614cc7b2ebb1beeb5bfd067cee,0x7b389258d524570679af5916e74e895d2fe795bc0430cc,0x353c58b7ffc830a08ef6cf557d6bc8bc086f1a081385d3,0x2c80f8fdf521588c73a7ad5c016b39f4e8c9c1065c642c6,0x3959228a47047b1ea49692136c542bf41ac67a6d46ff5b3,0x1be0498680d40f2b3de8b2621105eb5f270341b9cb5c6db,0x4497beadcc996c382c1db406e7804021d640d2ea9694c5b,0x3ba94128e1af65bdb94f8463b00cf499e19db7555eb596c,0x4625dea415efec8e2d30e58f828c92699306ca21dd6047c,0x30759d73d2314c3132952e123bf00503e531af4aa6a1cdd,0x2a1134cc11ac89396d48ca05428d051fbd39bb513788ea,0x1d11496fcc97477df7e759ed2daf299cb47288e7737c87c,0xf31b3252a38e39cd54339d3e2e123436e73a434616c73d,0x3f0284035b7118ad0c043bcb45bb93363dea67e625d5b57,0x74e141b87a85fb9c59930f9c86834ec94d33edcecf1e6e,0x4613a0b81ec87f5f6474794e8a0367307145f9da798c2af,0x29ca36e9a16df77db5995b300ac3458850158c78b7366c5,0x1e8814f214b26d5003fcbf3fffbf4eb74b2cd841eddceb,0x2c1d2045f5d8939e9a9a2ede40c47cb80170f73c53699f6,0x1b9e8938791077c91d42cae04c5caa1830f33221c8379f6,0x3f45cb24a7a8a88eafd6f7dbd5e0ce9586c151c643fe557,0xae3d610beb487f7e43605fe634a542ba0135d7195e289a,0x431f5ce340040f2d23e60586c1477ea2b432b3989765214,0x433306794fcdc253ec91dc1fc530b25a392169ddbdbdcd7,0x2522590842d05fa1902eb05091fc80a59d5989bc81b47a1,0x97eb9192cabeecb7e48edec4ac89929db1196ee1dc07f5,0x200c969d29bdff56d6a0ab982c924fe825b9cc0926ad99,0x2c63ba23e9cf938c0781de0374c84f08097f6e3ba66a56e,0x12bfc3faee8fd62b43341cb72ae04761af48e12b2f81f6d,0x111400fb26d43ac6373063dc300d2621a4d15c8a5f920f8,0xe5468131007808f37adc944c6006160c064fdb5c96480c,0x356681e29773c6fabdd9d1a447ad2e3d7abba10c089bbe3,0x6330be627bdfaab0d7fd5365377723207daf25ae51dd97,0x3256988650d7b053d82bfea225c4cf17c3e0ab7d10ee181,0x3c1a5624edb559dc7f84fcb82c2910400dc929fdaae15b0,0x1e27c8ca8c7391ed2aab2194843c0c5a44f7f5601a208f5,0x19fd1b105b6419ed04b14f2045f7bc0deb2153d7b28967d,0xbc1739f665e32a749af5b6646468f5fe9deadc51a8e519])
theorem h214 : front key12 (rows d70 214) t3 r214 = true := by decide +kernel
theorem u215 : LongThrough key12 d70 t3 215 :=
  pushWide r214 u214 h214 (by decide +kernel)
theorem u216 : LongThrough key12 d70 t3 216 :=
  pushLong [(0x2c9236db6dc4924924924956c9249249249249249249cdb492d6d924,[0x4656959af271968a150bc91ab3f690b45ac88f96b90347f])] u215 (by decide +kernel)
def r216 : Record := (0x18b230180024800830d0800d68808061002269080000000000000,[0x1c9ebed333e9cf5145f77eb545f078a46de34a6756af00e,0x39f4fcaac683adc9d7f3942134f6235a7fd5e2d24f6b2eb,0x2d4a787941c7d64db080b4893534640a21a89b55a12e7cf,0x40f4dec1b2e9912b40ff566547dd7c526ccc0e3c261587d,0xb81c5e4b48ef5f1f56d82a19bc912c49bc47d6f2860f0a,0x10afaf83b90ca4fd101d72e6205174d10489da4e70c3a6b,0x10c9809ccd78b599a90897d9a2ba99d55a69d1fca133265,0x1fd100ee8e4333098c079e0f1a2dc93568553cdd0e956be,0x2dc13aeb90ec853fecd081364463f70887c33ec29cf287c,0x1d43c8f2782f18ecab4dd6ea510110dae70ddc2e70f9cbf,0x3518e94c4550b1d3ce0cecc34358ee5fe4caf5fc958548b,0x1cf4e3f6d809ccb459ea2f6e422187cbb0b3516d30f3c7b,0x5ea1e2f35be8567966564e8b9d665be4157386d4524caf,0x22cb7a2134670f87ec40ec57f7746a1546919b88edc25dc,0x113b40c84e0d021b9909d9f6130ae5c8c8f76fd5fe91c55,0x265a291060cb1f90fb50e0f29d57e5abd353c259f25b5c4,0x34929f12d66e22920eba1548c652661ea5d62b2ea93493,0xd31448ac8f41716eae547e8ed0a56b03af6253abb2e2bd,0x2dc56750dec82985839f5f34e84e288f260c8cdd9386b15,0x21dca31c884906f9dca0b11a77a56d9162652790577e6f1,0x24d643407b12541e600e6b685b3e3d03b87283d2ceab15a,0x32b978fa2ba51d018af1bd4a134eaf8da2b59e494ca0c55,0x329b70dccbb1f79c787e7cdcf84eb757fc9b03a4afdacd5])
theorem h216 : front key12 (rows d70 216) t3 r216 = true := by decide +kernel
theorem u217 : LongThrough key12 d70 t3 217 :=
  pushWide r216 u216 h216 (by decide +kernel)
theorem u220 : LongThrough key12 d70 t3 220 :=
  pushLong [(0x1249349b6d24d369249000924924924924904924adb8d5271a,[0x3d10464e0e73171220d6182d71b99eb64f47475fbbf0d13]),(0x124924924924924a249800924924924a24a24904a4e34d2492,[0x1b9c1c7703b43aee6f784092ad98ace8d094dac8ac57dcb]),(0x1249249249249249249248924924924924924924a492492552,[0x3ea9d14331f7d56fad0aa221cfe6781dde4fe8b22aecf2b])] u217 (by decide +kernel)
theorem u223 : LongThrough key12 d70 t3 223 :=
  pushLong [(0x124924924a489249849249251259269249289249a52449,[0x13d12d3909fd1602856a7ad8ed7e2014ed9d831479b4695]),(0x364964b24920924925b69124124924924b6d2449249251,[0x19a2af8b9b4f15bd0d3d4c66fed666bbb860c799a3763b5]),(0x129244a48a402d8904829025224104a3b1252440090009092,[0x115f9570364f62cb344740a519f4604c76e1daee96324e7])] u220 (by decide +kernel)
theorem u226 : LongThrough key12 d70 t3 226 :=
  pushLong [(0x1249249249249249249249249249249249249249489449,[0x6d1b45f709e50cacbbfac6d3bd56fad95c9d807d6b61d5]),(0x124925924a489249292649249309649721309849849649241,[0x35be2d9c73514643e60281cb99be79ae8b0eaf06813c756]),(0x129264c84a249c48048249913008009249209248509200,[0x37b510953b06ebd389600ba7c8316960c2d5b486d0685f])] u223 (by decide +kernel)
theorem u228 : LongThrough key12 d70 t3 228 :=
  pushLong [(0x124a4948924924a9210009240902402452409001012095,[0x4b03195e36daa79526ff81715f7a454c549b6f68bba3f2e,0xa482c5fdc5e86dfe76f01270310a1cf5129a170939688c,0xf3af3b5007730c6f2e62653726eb6626eec2d809bd6bf1]),(0x124b649209249249249241249209249249249049240249240249,[0x482bedc19c26d279de62c233a73f6f8ab8dff029285bc75])] u226 (by decide +kernel)
theorem u229 : LongThrough key12 d70 t3 229 :=
  pushLong [(0x484b64b60124824900124920120990b640249009018249240,[0x1e943e02fce2e60e640846aaeb10ba4a28685b4d3a50faf,0x49bb5cb25c5d850438162e9668425d0a696843a222df857,0x2d0f51fe607572ce793841a8e29254da73a3339e9d43267,0x2f674a07c44882d1b3caa0743363777db1b183ee30c64a7])] u228 (by decide +kernel)
theorem u230 : LongThrough key12 d70 t3 230 :=
  pushLong [(0x1249249200b4924024000136b6002490d904804900924026d240,[0x2a6204d0d2b6537d8b5eeae5bd5c4f575c5e37f90e50282,0x31a44c3b55a10c5b103b0b188cce59dbaea2c411e7d09da,0x393acd7a7e33c64585fa1c6d887894a802d56ac90ce4119,0x32f02ae992914102e86f92300c079c17c082679c341bb07,0x34290a27d6dea8402db412b5031deb5f85607eb46090d22,0x2ce240dd8340fe2f37d3bff3b02857b7ca7ef94781ecd6a,0x1d1e0880878ae822c54ad24e947349eb965b51645c94fd7,0x245e9ebf2b936453761b676c9c13f8b2d5d4867eb28dcd5,0x49efb0b577249231a648900ce8b73b96ab181e5e34c0e2])] u229 (by decide +kernel)
theorem u233 : LongThrough key12 d70 t3 233 :=
  pushLong [(0x124da4925225220824804936926d009205009009248249249,[0xe54a03e91a289f2ec3655fd4d713ec3cb9774957591f96]),(0x9249249249249249249449249249289251249249249252249,[0x150e8de4b449bb6f6329f1782b1b5cbc3dbf41840871ac4]),(0x92516c904a02124aa0624938810375924d24d25d0006e0,[0x4a9520f46f86c2f3b727c4574147b4e4cb0b8e47dbbb287])] u230 (by decide +kernel)
theorem u236 : LongThrough key12 d70 t3 236 :=
  pushLong [(0x925027124904924b249b75a58040001249201209209248,[0x25cc35cc5a446334554c61046c4318dd457bf9d23bd31f0]),(0x924920924924ab5129209124924b202292049241249009000,[0xea75d50258ea2acdac429dbb6d5723f5ff90c8d01e350e]),(0x948924924928924925124924a369249449249249649249,[0x267771865d6e64c210224de42cb58c668048f6a46d661a8])] u233 (by decide +kernel)
theorem u239 : LongThrough key12 d70 t3 239 :=
  pushLong [(0x9249249249248248049001249240009249249209249249240,[0x47b8fefb67e5585a109e9bdc1dad796d5bf84af0823aabc]),(0x92492492412492492492096c948924804b649212248249,[0x4806f0c5063a7dd7703f6a6f0f98a5261eae1c328a5ff0f]),(0x2424924925804920924924920000924c848480249409249,[0x112d89f881e7d6f3e71aeb49931945e72ba2acc79ae178f])] u236 (by decide +kernel)
theorem u240 : LongThrough key12 d70 t3 240 :=
  pushLong [(0x924a45145224a29128a489251e4b24924e25164914930a,[0x1d927c59bd2d3c8f09d593ce07ab06b0aa4d029d286dc0b])] u239 (by decide +kernel)
theorem u241 : LongThrough key12 d70 t3 241 :=
  pushLong [(0x319114540424a7008028021809840044808004005030049,[0x2473956e777bba77037bb5868106c3c333967b2468e9a7f,0x1df247aa148f74045eca79c11602f4aab9b410e280e3dd1,0x3759f5ae5ec606188efd4de4efbe6e2c96778ddae485102,0x2693b8fe73118b0ec3f5f0d4227665e3d7c13ca495a5b23,0x3b8f9b503b43390c4382bee8486fe0439df31d7b9b47b8d,0x1caf6dd512affc797169f7198427c3d1a1c7e22a1ed117f,0x7b15514357cc09e97d16c141603924642ee631fbb0abd6,0x1aef801d4fcb701ccab7131c24f35140d1a9c7b6b0ab273,0x20d14a95eb88e1bdbc46229637915911da5507655cf8c6a])] u240 (by decide +kernel)
def r241 : Record := (0x0,[0x250cf2210f9d3a0dcd9d4ace712031e52f1e8ccbcb86041,0x1c325985dfd2bed4f9329f916009e3b31ca22cffed53963,0x33d0b4c4b50c322abe97d45c69aadb09d09741f43a338e1,0x3f9af2111a6d624d7f5c23f9ea17fe6789cb20e1e3b8797,0x33ab1d4acac7ab35f0daa9864994d8cb6e8682a159927c0,0x203954e20945a4b981750bf1dcade4ecb1e71a5db9e6d5a,0xcbad9ed7709cf073871203993a0196b1816ca4bf3cb609,0x33cf1a6779c8fea424735e491d05708cfef93e02a1375d1,0x37bb1f37b93bb270d54dbee9fdf9209b0c43814192bddf0,0x43f2f29ff00d6c60857c357d19f6fda804d09022ab3884e,0x73f3e83f5c27662787580fd03f96f9602a083a4e0a68ff,0x2c356f54217a3c057f68e6b6757bd94c8338b5641bc0ed1,0x1030969f8de1e6dd98d7dabd52266936b316beb47b0dbb2,0x4358f2b2fbb1641ba7ee68b5426a5987d270ffdb0042471,0x292e16351ac5a1284a9c286c304995fead63d5e9e6127d0,0x225706be84f05b5359e276e71779d50f62e2c01964bb49f,0x354c362f6e02068af95ea092fe75bc8f4f63df226e9e0cc,0x3554c9277244c6f2ac20562d4e27b6651f74f92c5573a8c,0x27da2e5df87d7abe3da8e5ce515f971d724f130b79a3a8f,0x38ad32be41622d7027bf16a2d51d20d661d65a4c1c97af0,0x1d1b76df40299319dd1ce5da9874305ad295e67b6caad97,0x2af7f07b5bddc2b2038ee63e16613f85e55c73891fee594,0x156a3af796d0c47f160e7ea0f483874a2107c4b0016db79,0x33aca80779ce8ca80b7a19966d35f70ea801adb757f761c,0x2b63c34dcf4144933f0ff2457e12bde4e9c3bb9aefbc48e,0x1583e24f1fb3cafb441bba19bf47edce4c0c5079f8f81f0,0x90f3f53b3c17fd343c51d7e4e88832d403339b735d9cba,0x31bed4664bd3f0d71d12f4595e056364c28b36b7c210043,0x1ac69cca8415eac269efcb82b7ff83b4a5fcf761530d0e1,0x390ddab4c53350d5b98da6e2288837d5e855a5839cd6afd,0x39f08438a17b38b09c2a2ea1d8c3a1fc2f64f3db3109cb7,0x1e6ff4579bea43693db261f97acea64a5c66a004cbabc93,0x25daa0f3065cfc62987769deb4e465e4864120d3b2a2895,0x3b91b9d5e6a08b48eba338c097025e03c87c6fdd3fe394c,0x1a0c5939a577945576edc03502cc741785c84ac12dc7657,0x1cfefeac9b4ae6cf3127a46c6db2437862ef6849009a51f,0x2a3a0869886325c4a0cee55a7a977e5c126760322aaa0fd,0x434778ac6192a18b96e06c75d4a37df7fc43c03389fba22,0x35fb99d8fc83a3a5243c383f302d1aaeb8f2193f445c89,0x3a188ce1e7262d10673c65aa133eeee66897ab49c4272a2,0x2c151ae2247b261185b48ab3fa6177fc38f71b612340f98,0x31faa01253d1147d2ea4768b9ababbe382bb177f8c2dd96,0x336649bcd037fb1daa7d7b4b07212794401f63c135e4105,0x393afddf0ace4dc1cb683dc6dde0bf128985cb30174c109,0x6af89cf0ab15b60c6bd283fca38d13a828e4439a81cfa9])
theorem h241 : front key12 (rows d70 241) t3 r241 = true := by decide +kernel
theorem u242 : LongThrough key12 d70 t3 242 :=
  pushWide r241 u241 h241 (by decide +kernel)
theorem u245 : LongThrough key12 d70 t3 245 :=
  pushLong [(0x38248c416912094410592092c8409209248649051209c48,[0x1549e617dd5331c1a989222accd776fa1c808340f3dcf1]),(0x948924968949124a25249225925144928929124a569489254,[0x4af1aff3b5f868cae8572dd87b6300d7d0f4ecc39912f5d]),(0x124924924d249249b49249344924924924924924924a492b52492,[0x10e92c76e861be4497ceb583b62e0468074e34ec1cf00b])] u242 (by decide +kernel)
theorem u247 : LongThrough key12 d70 t3 247 :=
  pushLong [(0x1249bb64b6b683492b40092495aca249249290048000b6d480,[0x1710ae53df6e03262911d64d9d91f46071ab99e8730f48f]),(0x1249c4b6c9249249202444920b689248250490452402436010,[0x43a6eb36a47ca0f84e1d40509b6e9d96455190e8bdb679])] u245 (by decide +kernel)
theorem u248 : LongThrough key12 d70 t3 248 :=
  pushLong [(0x36b5b02d486c90b40d9b0121b1203628240240090005b68036480,[0x480fdec5a31455896e063d33567caaad3929d6c07ce8563,0x8700a890de80efedd57a5fbf135f273ee134353e97fd6e,0x23a71f352c9b9da9ab9f2f69544eac23763fa8618179b57,0x4b14635c4bbf9edd23e8a67e59e0b9f65c3b6e4590f7605,0x2bfa55aad5f975e8a01c3140e75db4d87510953452f941b,0x14fcd6dce2b4f4e21f662ce472fe9f6c7d2a77b225af12,0x1329d285f13ff6a68073b5ed8a244538d7d85d536b40719,0xeff3e064bd3e6496cf34e2e8fa7a7ffc069ceb484d506d,0x52c1d215c4f7edb1af42c5a6153b107ddf8a6de79fb493,0x34652826c2a3e9bac2c2fc8222690efa5076e177986b7e8,0xb21b2432e6c11c8467126772e72c5d45235be160864360,0x4b41b179fd4a6544250b8052d3e844866f590b2d9eb1972,0x3da5991efd9acbe4a12a154133aed189b5bfee14706b124,0x4970e344e8edaf384433f8c7072f38086e75f3237d724d7])] u247 (by decide +kernel)
theorem u251 : LongThrough key12 d70 t3 251 :=
  pushLong [(0x12b52024095b68492a2da0120254a26d240049045b6da00480,[0x2cacbde42dcc3d08c363066c281ed57f08789de2b0aae8a,0x1b2d5c1dbe33a23390d5aad2e51d37d2122e2755aaa3abc,0x40f768808ab26c34fa07fd0075aa068aeb8a63c97c6c57f]),(0x246c924929124945990920324024a44924924934964928a849389,[0x16a7dc3b8dfc6f741af79974a7995f91beb0b151e82724f]),(0x92492490180492492492092492592490492700012083b3640,[0x4aec52ee88a80abc2aa720f812eca60cea515033d50f2e6])] u248 (by decide +kernel)
theorem u254 : LongThrough key12 d70 t3 254 :=
  pushLong [(0x9249249249249252249249249249489249249249249249249,[0x4755c4416fca60142f9e122b9edd2777bb72da7a46771e]),(0x9249240249209249248900d80240049249281049249249,[0x331eaeee5a28f0d6e7b9c0c296b446be930b2cffe2ad19f]),(0x9249249249249249249249249249249249249249249249249,[0x1645b1004f6c7ce6e0a449804d56411cb70ec67c614baa4])] u251 (by decide +kernel)
theorem u257 : LongThrough key12 d70 t3 257 :=
  pushLong [(0x9249249249249249249249249249249249249249249249249,[0x1200e02ab7a0fd4ed09893ade99a3635028ed0af7d6d845]),(0x9249249249249249249249249249251249249249249249,[0x35f119b5a69912ead428106b62da739c86835be5bcd8a30]),(0x9249249249209240264249249324009801249209201248001,[0x188ba378482d71a634b3414d35df121e93ffa4c088834a6])] u254 (by decide +kernel)
theorem u260 : LongThrough key12 d70 t3 260 :=
  pushLong [(0x924b64921a24824900900929620900ec4904a401049248,[0x26550f1436344deea60183175acc7ab51f5b9749846cb8c]),(0x924920124924924824902d249249209248248001249249201,[0x31d32a7084d90fa5f08fabdc361c692c24ec042e853792]),(0x924124925b24124924925bc4a44124824b649248249248,[0x1dbb1c01463c9c2f2319c4e68a7687c45864678341afe0a])] u257 (by decide +kernel)
theorem u262 : LongThrough key12 d70 t3 262 :=
  pushLong [(0x9249249249249249249249249249269249249249249249289,[0x1e40c59ab5e0d37e22ae7a43b9827dba54f970751a05960]),(0x30089260449300249240111251249241200081a81a02440000,[0xfbb6d199a5b8c5709eecfb7778f809fa210b5d774924e,0xad191c775d841f417868422418b7531a65b8a2d190c849,0x26086a6aa3106a7307f29a7273a58177d282fcd70585409,0x3d780a23154c54939538310a5832edc16b3047f00431339,0x14954d66d69411f31e0606faaf98dc7e9f3a805db6234d4])] u260 (by decide +kernel)
theorem u265 : LongThrough key12 d70 t3 265 :=
  pushLong [(0x924924984924924924a24c259249249249249249249249249,[0xa77b9bdd0d46be944030e3f8d260b6e8a61c3927730dfc]),(0x96cb6d929d01204b9048092d921804c04c259300008920900,[0x9708f101369c634eeb4643430e54b0bcb2a27bc118d958,0x358a2a2c39afa627c9762475d0018560adaba7937cc9d73,0x2d95b67c1f60e74634a310f5702f3166d8bc820097036ed]),(0x96c904934900924124924804820920c848001248849249,[0x3df1e81766981b6b26383ef75ddb39f9a0a10cc92f4152,0x3716584b2d82820ee8ed1b0e00a6a70ead4b37ad2277db0])] u262 (by decide +kernel)
theorem u266 : LongThrough key12 d70 t3 266 :=
  pushLong [(0x220e1721910a0811100d27b04884020e908002200424320,[0x2c65593c42e3b8c5fe1e07ef41c2a1d324998997084c109,0x434c12fc2f1725a46e5dc41ee697d70644bd2259605dcf7,0x16a45103547edb8474f428cee13d7af4c0b7753382d56e7,0x796ec9ed7ff58ef6b2744e1158beb876f697d2b964ac2f,0x268ff63f3f8d0feb64f083e02d4230ce2f6fee149334670])] u265 (by decide +kernel)
theorem u267 : LongThrough key12 d70 t3 267 :=
  pushLong [(0x2228c451812090c00881881e51288480848001509508a90000,[0x2956f10757b2ae236bb195023da4f5da6e96a189de28751,0x1db24cbf137aa3b7de6db9d39c3a714178388c61a262c1a,0x8b55d952b4dce9b65c41b75d9479c39b1c80e76121bf92,0x14746ee976ba45864e94b543f76c98107d4ea222b9683c7])] u266 (by decide +kernel)
theorem u269 : LongThrough key12 d70 t3 269 :=
  pushLong [(0x524ca4980924900c24c24184c20900120444c448090000,[0x348aa7abd24604cf645430b6afcf65728f2892810890c05,0x3dad7dfc5fb7f4b0842cc2aedb00338f445740e84e827b4,0x14dc77017841f8eb80f6cae85c24b12ff3bc52cd7be7930,0x3e9af26f612afc7ad9cd4f9ecdc022db21a06d0ef3ca483]),(0x124104924884c249249249249249249249a6a401209248,[0x359083aa4f2d42216bae7955a041e9f11feeb918da927ed])] u267 (by decide +kernel)
theorem u271 : LongThrough key12 d70 t3 271 :=
  pushLong [(0x924808a32106422132404c249051249041848709252260240,[0x7b16643f01de1e50b858747e389da7acb402967c03ccb3]),(0x411482600902a9201368002851a44368049292420048,[0xdea889cba6d3650111841abfa253a88283bba911c3ef24,0x16b682432b272435a799a4339b08b2c0049c5f74e1eef2c,0x2743255bc1e8457b85bed831d9350785a3ce18b4c01b393,0x1dc99cb48cb2e41db07ecf904af5926453cb10739646720,0x3ae2e6ddaff31d021a86988e6ae358603a0ee3d2b3363db])] u269 (by decide +kernel)
theorem u274 : LongThrough key12 d70 t3 274 :=
  pushLong [(0x4924924926424a4cb24924924924924024924124a509049249,[0xe6b91d27f7c5367b97f6216d2dfb443c1810f251ff5c3a]),(0x4924810985b8480d892424904c30970925b60004084c924,[0x3ade65b72e1a0c3b13f48a1798acf3dbc968857cdaa5603]),(0x492db6094924496e5b236dc24904c22480991b001243048000,[0x1e7685b5be835e46755fb223c9b2f7910c9cb01c72d5176])] u271 (by decide +kernel)
theorem u277 : LongThrough key12 d70 t3 277 :=
  pushLong [(0x4924925244a48924924924924a249249249261252249249,[0x39d072eeb17b2942bb9a8d2e2533d836c443d9370465f34]),(0x4b6092520494d244804972425924c30930925b0c0849880000,[0x5379b82e14321c34b8317a6cafc9f3eb33e2b39bbe3ab3]),(0x4924925224926924c8d8006249248049b4024920924914da00,[0x345521e0e58ea785aead77cfc5738daa77ec0be4a8218cc])] u274 (by decide +kernel)
theorem u280 : LongThrough key12 d70 t3 280 :=
  pushLong [(0x4924024a44b249248248249249259241249249291241248,[0x211cb14e2f348c5e4c1395b8f1079eeb9133618aefcd153]),(0x1b4924924ab76b6062492492692482092486ed6c0c92480000,[0x354c6ee7007800db980da664a9d728e5c137c2a1c273acb]),(0x1b49b49249376b6c96c92492d920924921bb5b6924836d8,[0x1221fd1642a58f50b5fd3eed8df72a75c422914b0a423d2])] u277 (by decide +kernel)
theorem u283 : LongThrough key12 d70 t3 283 :=
  pushLong [(0xdb4925124946dc6db24930924920924c0498db8db6a0493603,[0xb96b57bd0fb5a6036a91f813c50e59a8514f28cdf4664f]),(0x4d24dbadc75b60b24b6eb64b20bac1223adb158483000,[0x31af75cff45bfef3716d252444eaa9ce1a0c52a53f03c7f,0xab9d9028fca7b64358cb75cae43c3f124e7d7d2d91b435]),(0x924924a48949244a24a4976492492492092932533229cf249,[0x164a034aa45f5cc8d5af0218e2f3799f1497fdaff119ffb])] u280 (by decide +kernel)
theorem u285 : LongThrough key12 d70 t3 285 :=
  pushLong [(0x1041c71861c71861249249249249249249249249249249249209,[0x42c4f321deacdf48d6243fd94a5cd8d66107a957edaa30f]),(0xa44924a24924a24a51448245245220924924900124e380200110,[0x4533c8dc2dcf59823a737b94bdfb2e843d1a94b3bd66dc5])] u283 (by decide +kernel)
def r285 : Record := (0x4008008001000000000209000000040208248040000209000,[0x419d9da4dca86c6668c533399c368ffed46a8a55bcbd2e4,0x876b7b5793fe099387936359d3245b83ae40cce3070ad3,0x9c24f290ff681c97fa20861db330ff2f3b93a6aeb66793,0x39c0d9f4270ce690457e9e55ed7e0b1a3064e0cbfefd127,0x9c644a55d758cdb22babb921b10dce81a7596327a39533,0x1a7f4aa1703a4e4d00dcb749a189947957ead52bb4db531,0xa48140f2344876f282552008342040653c7266553ff7e6,0x18d3a0c694d6cd9df488489b00bca929cbc4bb013d3d3d,0x3c4680483002e2828869f8ece756a127136db1571bab897,0x399ca7073a257dfe9eb853d307f72059f50ff46c78a6b52,0x3c42d6aae48ad4316fe1fb0cbc5582acfbbcf00188979a,0x1dd9e7bbf9862549d06d9ab8a6b4b47084329aef7ff5659,0x266ee05e76df7a069b65c919914993ceeb5465853b3e983,0x37f70a59e2806d5f0f772f546225a5dd1061131db244b2e,0x9a742f62b6701f53228c7666b2ec7709e33df22168ef00,0x17cd417eca072de1eaf915d9058c0584cc9515a9c620f06,0x24913776c170f8118a703449ead604be34a222ba71a2afa,0x1904fe7670969d80996a4da493db9690e08edeb5901e850,0x16032afd64592de53b5defcb0a19237eb61ea9486a75652,0x1823e813d642ff3bf033bea51d8b50821aee700e89e9f8c,0x27d9837e23cf98ea99e470cde22fab83245cd9de43bdcad,0x35ae1d1ac30c3f153150dcfe074d9e318a76241e2dfe35d,0x2d6a887a09d5f6452182eff4d10fda7c62fcde2e200d529,0x3ac0ea2b893c5843ec0a4b5a5d4b0b904771af4daf44d17,0x1a1aa4e6719943361ebeeb7b1b219efab30bd8177a26d81,0x1f95cc22c39ba83d3a8d17ddac28c7cb64af9fdc54e88e6,0x215ad9dc2900117450015d0171e8e5b2238a545f2256d92,0x2cd284941c5b182d64b05d9aade0210f2daeac33e8aca91,0x2c8db09c1cdc64f3f94625fd48e73e107ad1f4fca68f20a,0x331e4c3afd62d7e68a1cfaeb9099537cf47307766e1ab8b,0x36b204af60aeb3c5e56a9b6f4171e86a28b03ada7be6fc5,0x2b63efbbd542fba72152c8a605789fdccafec5d33946a6f,0x2166b5af513e92c5bbee7a3b8b9a653a1847107ca58fb75,0x1dcfee782d37060aaef135390ad8999ffa183cb8eb3efc,0x2cc7a58a0483fff67fa112f9fca463210ed68102d82bab,0x3bba3d5a013ac307ddc1dd97ef81cab2f895f6e16eac930,0x2dc1bd75c010becb9fc01c683faf5daf41d2eee005fb1b4])
theorem h285 : front key12 (rows d70 285) t3 r285 = true := by decide +kernel
theorem u286 : LongThrough key12 d70 t3 286 :=
  pushWide r285 u285 h285 (by decide +kernel)
theorem u289 : LongThrough key12 d70 t3 289 :=
  pushLong [(0x124984926128844044218a54a5492482482a1909249012041,[0x42cf74c521bb129a470ff66585d098ff27b507aaec2b2d9]),(0x2185965e249db1209048c71649276048241231208000c71d89,[0x2101ad63ee709bc85bf0b39a0d10b2424c29b52609833f4]),(0x924924925225125125144924924990928928929124a249249,[0x1dfc718e6ffcc991a074032af2892ebd93c678ca688187c])] u286 (by decide +kernel)
theorem u292 : LongThrough key12 d70 t3 292 :=
  pushLong [(0x9249249249249249249249249249249249249249249249289,[0x2ba3567b414ee81e560d3021f08c16a526783addc808773]),(0x24492496912db249200249212e02449241249208e0138e180,[0x287b67041019cbc8c7624d3f5e51e2048ac3d5e65f31c03]),(0x1249249249249249249249249249249249249251249249249,[0x2835aafb0b7eccfe2c7dc3bd3959a061d6ec1564726ff8])] u289 (by decide +kernel)
theorem u295 : LongThrough key12 d70 t3 295 :=
  pushLong [(0x92492486c9249251248064908240249248249264040100249209,[0xb1fdec4e0d773aa45679d5d95a1548923b95163b352503]),(0x924924024924924a251249c07009249249249040050249200,[0x455513a33241ec788e0cd3c05f3abed273ffe2ebb1d726]),(0x1c613592e1261d49489452249389249248249440258248348248,[0x465282c0333bd2d8e76fe1174d69dc629d5fa1e4e02770])] u292 (by decide +kernel)
theorem u296 : LongThrough key12 d70 t3 296 :=
  pushLong [(0x2c00bf98105900818820e08000028040000001043040000024,[0xe10d75e9c7c5fbd7cc88af9c35f6750906f654fcf68ab,0x32eb4be36921dfe6ed296e2daeb2a08b9938038d09492ef,0x1440b371ed9aad9cd6c70ddb90dc6f7f3578b7dd07db8c7,0x39644dcfc4c75a3de548619f476a2e46cc8118aaf49cf65,0x2de0eb9bd5e062b2a176ca6fdfc5ad69fb80a81b3dcac02,0x8bdfdfe3bac04d04768ee5ebe679cfb3345377bd50d5e9,0x32bae669d85e48ce68dc61678d6d9a700e0ee9fcbdb0d52,0x1e3f9985cd25c5c2cd098b6052846a89f0f806a9b705291,0x35b7c8b20c3923f34bca5e1a26de57bec9c523cc38e62af,0x3a37710de666be0e9cee5312419bf1609d801055b3b8fd9,0x15f2e2d345b5611d4acea0226503ca7b3e1eaa10708a7ff,0x4eba3bf35c0d4bbca5dc638e35ae1a0d0085311b0a4cff,0x1e18c70c0c4e3a374cd5615841f2ca3b42cef2d8aa7a710,0x418bd7bfd9e5d8c4a0cd6674789873b0edefc458e3f26a0,0x2f515172a63d02bb526a009021cec51d6c0e1ebfce70cd8,0x11060fe25fe839e9cde027efc4aded49663f428e3826340,0x35ad73e97853589fa316acfec0f24ff22bb820a758137d,0x24346354977ab2a3a93b161b2be59b42d181476714b6241,0x16c61311420016443741c1259a4ffd8bbae3c167785a67a,0x39d37b09ba0568a1b37dba04c6f923299dd0b63c9fbdbc2,0x4310ad012d9943b055f1929940b7898300534f8be4e6330])] u295 (by decide +kernel)
theorem u297 : LongThrough key12 d70 t3 297 :=
  pushLong [(0x9249249249249249249249241249249249249248249249249249,[0x228147707dc2931757bdee00d74821d15f01d5d2a20e933])] u296 (by decide +kernel)
def r297 : Record := (0xa090000180000180c0001000000048000008040040000040,[0xb1b4cd82e6b4ae28f7eacdca4979666f37e13b95ac26e8,0x3ada016e66ce3aa201d6f198a42792362a9b744a48b6497,0x48f0879ca3ce41665328287f2b9b7ea5de8db252a047cb,0x9dc430b1e83ce5666d4079351ef209ff95ce4e5c13a79e,0x22b2310b05912ddcc13a38954221af8c77b48e87c0db10f,0x27fb607de5dba5fb207b78b37fd640078b06a8d2ac72219,0x3580436cce7d462c5f82907a15afb616193ae2da14d009,0x1e0bfcef1425441c51c867378adc1911a92f67bbb535717,0x23db0b8fa6c56051f96ecb13bd4ecb45445b30d0b4fcd5e,0x37e4b789a97173b9f46b9d76ca5a88455cdf14406b866e7,0x248f04da1fd414052701488ed18cd36e650078642741c1a,0xb769662eace3ec44f474dc76d0b7f62b9e0d3313a05213,0x276bd971fe22278718b5c8839c2ecdfdbb9abd46005c022,0x11d5c3cf2c8a23f0903172f44e661c27d126a29d04c142c,0x4372b3589786a4ce6f646a45f39fc6aa6cc77a73b5cd440,0x31fe8e4243ea7b6901757ea5fb7e5197a1608ddd32a47a7,0x39f496b0b934a53bbaafffe0cca155a6e14b3b6d71bb26c,0x218f25f29aad90cbcd1a22d239a574acaed9160ee0be635,0x31f40d56b72586a5028c720e2bd05913ce235713aa7be0d,0x344c40be64bbe8a0a78f6aa262cab9606470d5a54f0a61b,0x22c6c1e294746dfccdedcc349349333e930104cc4593c54,0x2624b474c4e435814ba4b9dd9449c2796980e7addbfa775,0x1b6275d2a50352d8c93f6391f8f345b3532cc79029cc773,0x36e2a06f9c1034f3668deedf05ee5db96163c302371b374,0x1eb3c298203c365a32c241b952cbdc1795b8cf20cd76019,0x1db6a604ded4d0477d98c3d85fd9cd1d9784f19925f8938,0x39bb4217f79025b297bf316987e7d60af63e9e3c4d885d4,0xa450b4ce9022010787b25b06535ae94ba1243aa45fae2f,0x3f0f8c2f8c5347846a400485f4994a1df2da00d8663a554,0x4070e466cec092c0b1b59b7488b956e5390ee008c1736f6,0x23fedc45f10d20df8baf7d547ab179fb55b72f9a9e6ecfa,0x440d8aec8e24e476b09f3753d73d3179d2e521ef7d5886,0x2281a2fcf904b1b05a988b63a1d6ebcbe0eb7fa17a482d6,0x3cc42259c3da22ab5ef82c01c9587bcfcbc40c1942fb7f4,0x44bd68dea7cb2745486076723a1706166ee470f23f2c30])
theorem h297 : front key12 (rows d70 297) t3 r297 = true := by decide +kernel
theorem u298 : LongThrough key12 d70 t3 298 :=
  pushWide r297 u297 h297 (by decide +kernel)
def r298 : Record := (0xee6c01004840120009c0980000000102420000c00005000,[0x19107686d6a36d6fdc52cc5061aebf19025c4b477624653,0x43be30102779efa18bf16af619e825c38944b3d603f3daf,0x3ada2ef2eadff74a6ca2bd47ad6969b3d046c911580557,0x24d5ba71f04e1597ddcbebf854ece57bb7bfd2b4bef0912,0x18ca5717be811c5b49222568895d304b92a7ff002431dc2,0x450cbb78db9c63c8744c96d32f27ca1a5061e7eaeb981db,0x31b493d03dc01742fdd46c40544146541333884eb16c2d,0x1dc01d655cc7b7c9a7182253a6782fd1295d4f13816e1c3,0x3a35d12fab56768507415fc9cac13b225dffd5746b794f3,0x6488a6a495e6189da90bee474dd0f12d3256182af4ddd6,0x3276c3be11d030b9311f656dfb93501b9bbbc3ecc9054ee,0x157f0bf6cfe1bdef07d34d01ef23d9a5a180738f92f350d,0xbb9b340b0535360f5c2421b86869145748906624105f86,0x1e4af15483538d876750d9e0b5432421c052209f5c365dd,0x43df13794fc3f22ee6e44ba09bffa0934670688a271f46f,0x2d37ef14a340ed7939cf6e67831c0711b0ee314d10efad2,0x4125073c8ae84d53d4687f9f06717450a63d6f4cc468158,0x2d327e44ccf79b6e819af83c6c3ca252ca967d23b0ff0b6,0x2dee8113bbee84b95595d99b2eb9efe784e6178b85585e0,0x3c4fd32d065cbb6f9171b1f9701d0bd71b7f8dd87d123a3,0x9460c6a929c8b30e1af6ad2cfbff86a9eb2972731fc6f8,0x47befc05f381185e908a55f1c8abdbe3f0ab54cbf438c3,0x2eedd0d1b57e81749c23631cab987ea48b27c737138c4bb,0x10436c71167aa9565bd3af67c9a0362394d9eaa5ca63cef])
theorem h298 : front key12 (rows d70 298) t3 r298 = true := by decide +kernel
theorem u299 : LongThrough key12 d70 t3 299 :=
  pushWide r298 u298 h298 (by decide +kernel)
theorem u302 : LongThrough key12 d70 t3 302 :=
  pushLong [(0x9249241249201041249401449249009249249049240048e79249,[0x3be415c72799091975b43eb4fb023eeae5a400d2ab991d1,0x33ff89417802a54b353199a460d48e0870a4dd7a639fea3,0x312fc98b7432d8fc2e35fed621a34387b0fa4ed3a75305]),(0x9249240249049249241248249276f216c0000018008249209,[0x19cf7a2550920cbb464f92f8c79382fbd62ed7d6b3369c2,0x2087411bd040ae2ddbd6816daf0c5b625463cd17d38ea21,0x2e3780f07ae655704e5bb6a38babf0e20e581f0aef4fe6b]),(0x32cb64ed8a292909409071c4b24920120920124000038ed80,[0x3b809b8adfd13321d5476f0fdeee9b9420d68300670675,0xb97d250475c95f7aebcc9d330a8bfcb48ac945fad949b4])] u299 (by decide +kernel)
theorem u303 : LongThrough key12 d70 t3 303 :=
  pushLong [(0x19649249451258008249249249240249242449249040249249,[0x4ab4449f0590c9c1aed83852aa0cc42ef630e08d701a8a3])] u302 (by decide +kernel)
theorem u304 : LongThrough key12 d70 t3 304 :=
  pushLong [(0x38db60f60285026c30005c3c1e0280036c0080006780028000,[0x187774d615d993bdc2023f7dc09bc24ab156cdcfcf3ef8e,0x19cf7c247f70f4368eb28a99a12682f4b335d100b0b4b77,0x1e2b9eb5e9ea0b7745cecf7ed1ad3dded490ddad8a5e640,0x387944f5b1ded681d2bb30ad9048e912cb31e6c4656298b,0x50fcd3bd9f84a0e038160050087c720bb2efed7ee84022,0x3c956a6164aee5ab9b3cb8bb87294e6f353174b5ed18fd0,0x34465d281121dd548b3c9df3b9743b8159c57dc4ece9ef,0x344ec8dff454d49c243c3f606c6996879fe5a864b0b4027,0x1e0250d98f3422dda76a6dcd19868d68573d540e568a463,0x8862b9e426e0ff4f434b802ae1876c7d5eaddbad34760d,0x1ff91be41cc02957a9b10ea3732dd37dcceea4d8da0c65f,0x17f473c845065a3a216228d73cbb667830eadf024632a27,0x1549a75077250fee3fef052626d7623b58cdd0cae083eb2,0xf2e65bab906fbfcb329cd13fc7a727f3d43346608afc0f,0xdd346c471c9e1e02d323a9df7d3a6c981d347363253cd7,0x47e10a4f88c462ea1eb84282e0ecce6f63af10dc51a7dad])] u303 (by decide +kernel)
theorem u306 : LongThrough key12 d70 t3 306 :=
  pushLong [(0x124926d249249249249a4492492492492492c924c51a492492,[0x352771107c6f9f62baa7ad72a9b04cbecc5a496583d5402]),(0x1248368349a4900824906934492490492414492480520920aa802,[0x3516437c853f69a82bc6cb39813c4fc7edf972556ae2ac9])] u304 (by decide +kernel)
def r306 : Record := (0x6a90000000480152000001030000041240000000000000000,[0x23b574bd5e9aa12be9343839df3a4bdae3c61ea91969a57,0x3b81d695b54c83d8bcab2f00b2e15c0f625b7d622e2e043,0x4235d22fd1a3887e38cd68e518b378e178335014cb16e4c,0xe592c94773df70f8f187030cb1af10b6800885c73fc299,0x982f78b1e1e179f87c844b2f1488af05a07a0523b656f3,0x20411f1745d1066c4d7242e38bd2db0d193a2f2dc065eb5,0x146b255049d6b3c1dbafa8bec7df0d31de5f09dc9b5c0ab,0x3c1f808e83542e3270adfe9d26e9876b28a11a0215bdaf,0x311e9240ce521d02c7df3f9931285812f6a8986e012fcf0,0x2563b302bd3db2fb32a0a026d47146c7714d481359a4e93,0x39cbf7e4b207d2da865acc05a30c79cb0b36b5fc082e802,0x34f9c2b7affd0fa0a650fee5110456852bc308b2a47b4ce,0x43b6e8eef4c9ba3a3e003a7ad6a0f4cc3d4c17f915bb6b2,0xd031f90a0e70fb43cfc850f52dd9ae044df9c9e511a5b,0x20f6eaa86e14bd298a8ece644b798af344db43f1a155f7f,0x36b321f3dd41a5168041bbb58ad1d8bf550b953053c8067,0x441e11da69edb818a5c472a84841a6ea89c7e12a4164081,0x1b704747094a9b8b0d9a84c90f61b6f1439aa593ff3c292,0x398f98787bc45ba402a8ed5d07e9a07256649b122b2d98e,0x1ebad3d10945500864c8d871c922bc25fd6ca100c2917fc,0x2dca4a5213bccbf8e5f90dc13196746bb70c912cee954b3,0x1cce2b69812ae683a4627fa6ceae7d830f873aa11ae6853,0x3ac0df3bde688b7c1846226257a8a77ee349ca06c987d3e,0x1da54541045bac7841d9738b0843c92c2278c63601fed30,0xf4854eb532f6ce954cffd41a276848338745c5f872acb1,0x27d973c2294fbf8cf4eb99013aa00fcd5b95f571396cf71,0x12396992416b66ef4d2e45a76c1a8b6f0ccafa793ebce6f,0x403c56c2eee08ac2b601ff7a5705553565cf905b6773f5b,0x42a9d9aaa1794d3126a44f7730daad56e29428e104d5252,0x2819487123756aea95888f9729f4dd0a7d6b5feafcca293,0x3219cee60e2abe762a4c2cc8750e4a4f9153cdedcd32cd3,0x43ccd951834434bbaffc18c1c5b5fb1e44c746ee4b9b236,0x30fcfeb7993d3144b32347e88d60ca5f53f71b44e27f36e,0x171403af7236d2cf0b7f3aa4960acbd445580a89763be3])
theorem h306 : front key12 (rows d70 306) t3 r306 = true := by decide +kernel
theorem u307 : LongThrough key12 d70 t3 307 :=
  pushWide r306 u306 h306 (by decide +kernel)
theorem u310 : LongThrough key12 d70 t3 310 :=
  pushLong [(0x249249249249289249288c24c289248048089208014882092,[0x444e0869a7f1ff390d5555e8bfefdab62d501abbce4a617]),(0x821144c2499224a424a20820920129124000924960b249209,[0x34b437c26a730f0b76c82cdc8b3756c05cf28b90e672b7e]),(0x249249249249249249249124924924924924924939b69a692,[0x32fcd29f4357573750d9a4e323c6398bbf809bc2b8893c1])] u307 (by decide +kernel)
theorem u312 : LongThrough key12 d70 t3 312 :=
  pushLong [(0x1a6924a44924904926120912492ca489241212491400010400,[0xa9afe2cd3ac3e27259ad5103fa6145a39443ca7832e2ae]),(0x10d9a4b24284001106924820884c90b10482414093b6028410,[0x2bd20dde26dd92e410bf57fd6fa2b94f3fca25811eecf02,0x896dc814d9cd661b4506423bd74ca65efc7fc80a3b9f0d,0x33546f0c3744d53b0c957634b64e654c8e806dc13db90f2,0x3b240414b4eaf395c13758391eef0cd341ffbee76bd99e,0x39ac93a7621353fd1538fcd233bf13f84291844686f2523])] u310 (by decide +kernel)
theorem u315 : LongThrough key12 d70 t3 315 :=
  pushLong [(0x12492492492492492492492249249249249249249252492492492,[0x2b029d1432424ed0a22ad77a404114806b5ceea7b48e9a2]),(0x224924da91249241a00029124a681209249049250412084110,[0x1604fe3b956fd4a56b6665df82c697d0738422e9a5ecace]),(0x924924924924924924924924924924924924924a289251449,[0x12b3f679efbedde153b8dba13bcd12ce82275ae540d8202])] u312 (by decide +kernel)
theorem u317 : LongThrough key12 d70 t3 317 :=
  pushLong [(0x12492c948920124920124924812824094120322520040b2da4,[0x31c25f28dc11733d9ec27b02c4f100730d836c12dd8b117]),(0x9249249249249249249024924924924120924a292492492492,[0x32e3e23679dee67e8f17db17b884102afec889223f38719])] u315 (by decide +kernel)
theorem u318 : LongThrough key12 d70 t3 318 :=
  pushLong [(0x155bb8780028405142146a00208241200241249041207c00005000,[0x2ae5615c78358014836cc8d764e89b77b6316cbc9c46a63,0x181251d77e508270c0c960127bc1240fb8a0ec4ce2198cf,0x28cd185b64c574b6724ee43a17ad9f0d7a3b9621e17088,0x2f2e5ff3a9e2be880804081118e2cae27ab988aee09acff,0x19c9aa6dc9e7fab786ca7c7ca77241a897ec65667257b29,0x103b821a76dfb5f19f62c2ff217289c36a58ad569b878c2,0x62d1fcdcc4bfc1b5928abbdbc793cb27882dbb1af67d62,0x27cdd0f4db9f7dfff25bc5a009a3df771f7ab9523b19e2d,0x121906e4ca9a64ef07210ee8de0393e959dd5b59e776a43,0x2c58d129fb5475e3b2468d83aa0df3f2bbc80f51854df3b,0x2cf35baea3c21d5237e2ac8361a8f6264083ac63203d3b,0x195fbe7efa878ac22d6968affe2753456d7e67bc0216217,0x436d21937a75f5cfc4d552eacc6f85aea5dc9c7d2148500,0x462800fb3e26df2a88cd8ad890846584eb3a878394dc28c,0x31f6b82efbc0b4ca7105efcebe6a39bfe8696b7b397c05,0x3bc45fc074e329267c28ae890c44e793f60169b692d637e])] u317 (by decide +kernel)
theorem u319 : LongThrough key12 d70 t3 319 :=
  pushLong [(0x124ad49256a492492492492a4c849249249249f9224249256d492,[0x1fa9c7820d41514f9326578c96a1ae367e207607db29c26])] u318 (by decide +kernel)
def r319 : Record := (0x155000000010005540000a48c40c04000008000200000000000,[0x2146a151613ed997c2b0c853690f7cadd0e08966970ebda,0x1a75735c05f15f580fc0f7854e8832f555add7b496ab6e6,0x19ad02bd5a2c0599962bbc910d70ff440dc9d8905c059d7,0x1a6d63b7aa38bef4f2f9176e63599f145a54a69af23950d,0x2dd8261185303e8cac14abb601213f2bf7b8b87b891ec8b,0x387aaf4a07cae5eab8bdb38410459783338500b3141a6ef,0x3b0674c53712f1140932f78cb9a52f4d0a860adb8642bcc,0x43f204daf56a21c133d920459a346add7dbcb4e6201e6d9,0x2bb37df9c8a535c064436be5289ba2a19522e48e4d0f48e,0x320905e45bd2daef17e25549c3219887d7ea5c8a8bf6ee,0x2e185abec31a1b7f37501912e8fb72aec79062c71c402b7,0x1800ba2dab28006c42ac7a24347a945e365244fa7b4f6b1,0x3ae98af3711367f0d9b466b06c44a34a09d6b7ea2f06a91,0x11130c44d7b92f5d83526011fd6bb132f6e4adda4e5ff5d,0x359420676f0f8cadab9c6d6717e12716d7b4b75d2ad48d3,0x1806b921af91b14c6f94ea81c6accc2ce6d4bedbcf126e5,0x16b4108883a43e2cf59977e60daf3e0216c8eb3dfc1702b,0x281e0c694008fa7d3073ad2019138e3112ae3f7fc178e83,0x410a4f79ab5f9b627a814642b459118526e367bcfbc61f,0x205f38f4831c169bffad90f3070a75e705a61badc2ac0de,0x9a724eccb69d91f5d802243e6f8115fe940bd87ebcb39c,0x1a80be69cb02179953f67852426d0cdf703d90726e545a3,0x25cc3442b58376a5c49ba9d28dd1922f6fff99408423a8b,0xb85d6a20ed713aebd74546e80f98bde9bcc0f974232b53,0x21ce9a1c5d989856bc109a836f8dc26d4bd643a9be76ff,0x17d4ab9e6f3bfb609de12cb5fc57db3d619b0bdf5752493,0x1913e399f52f2eafd6eb286faa9587fcd32220a06387543,0x2b359556d98f374f1929a493d1aba93597ea91067cbe02d,0x2ca50013fa830a0bf849334b2389f0d4ed0b0cb08a55a2f,0x27312a4bf2238bb8ff636e7383b203ae60dcba298740b5,0x2150c067e31f109949859f5f6aa0f38193dfa3449070fd5])
theorem h319 : front key12 (rows d70 319) t3 r319 = true := by decide +kernel
theorem u320 : LongThrough key12 d70 t3 320 :=
  pushWide r319 u319 h319 (by decide +kernel)
theorem u321 : LongThrough key12 d70 t3 321 :=
  pushLong [(0x5224945124a2aa49249048a48a48c249240028248238000292,[0x3a6a6aeab6c16e73796084886c338bf3d6c7b7275bd105c])] u320 (by decide +kernel)
def r321 : Record := (0x80db30800000200800100000804c002882a010080000000010,[0x4a8145e15d1ecefb0520eba278b17aa933dd273ddf5f7d3,0x10f53986ae1207e508cc68e2cd56c25ac9a2f56618e4f0c,0x8803d0c3d2b76e16034dd583e748d5508c896c31288edd,0x12bae709c65368fd0127f37c5cba103f1aeec63fb423c06,0x777515678a52c3a18236052ad9cec5182d02975f959862,0x113bec90bd7941093b974f243f1d99ba1251913efdc4d11,0x12ccb78a8731f52d7f7ddd7558fcd56ee26ce2bf32a46f2,0x18a2c4d3077e247e9cbce1deb729dbbde0c364751d085f3,0x1dcc4306cf2cd21356fd7f9dda5fb8e6e841b8e06d7d19d,0x1e2da90fb46f4eb28c9d810d39c06f0d1f8f44120b3cf62,0x4a7347a222e2f6b31b394096503e3590ad0275fbf8bb93d,0x27451aca4d2b63cdc31aff17972c773268c8def13dcb9bf,0x493236b9d609b98d57ca58868615e44434183e7c116ed0f,0xe51e55482687aa16d9a91f0d42084d0d8e230c126b8a2d,0x3d7b5d790af10f859e1c7e1d4f0a66d53ce6fa567949f34,0xc03022694b2cfb6b5d0cef1ced7ad04abdaadc93534460,0x114baf7baf9cde7ee3272ef029f7e3c573c911354436796,0x4bc0348a4d1100ffecf5f4935ebf61f992f04fe7d824993,0x332ceedaef36d46a694e0e98000efd568d676c6325950e7,0x3ca266523fd343ac21bda18bc6101da0298dcd2ba72d137,0x122f8d95ebd3cbdf782ae1becc30e750d95e3c4c0292af3,0x1fea8232f9d9594980795bd84ea9b2d0d882295d05c50f,0x27d96b58a93ded96db55b00f40965bfe53a485e05b1caef,0x33627c6ee6e4ef8a999cd973eabb87c80f37fbcabc32dfc,0x480a8f0ca7d59e08d89c88ed2a431ee442297a0f5251a86,0x8d60cb2b891a34412c64c0d2f5d81686e9f236c16da11a,0x20d0cae2d40bc359bc291044afdbbb31bbfb3cb55ddfb37,0xdae4a96ef4b9f71f1783010d16ff51194aa60c1c11e12f,0x3a3c48aadaf38942a33bb71a796873934c9a449f112beaa,0x2a9db2e394837014d09bd8f1306366955d1f6ffa325892c])
theorem h321 : front key12 (rows d70 321) t3 r321 = true := by decide +kernel
theorem u322 : LongThrough key12 d70 t3 322 :=
  pushWide r321 u321 h321 (by decide +kernel)
theorem u324 : LongThrough key12 d70 t3 324 :=
  pushLong [(0x92a125420aa5521e252252a481249249212492092410090010,[0x4c2e7e00fd7c90beb499ed2f6b3d97ad7fa8bfc2b6d7ff0]),(0x5512aa2402a955d649648514524ca49800036009db6c00000,[0x32a8ad7700464cb0dacc450160320e181e6df300cd51587,0xa898208336c6a4992d99855a3c55fd0cc2f473453bcc98,0x4b5f6fc597e88aea2129fe5041ff62d0e2bbf2424ce00af,0x4a1f70d1b781ffddb0f243a5af77b0a1610514df2e4bd77])] u322 (by decide +kernel)
theorem u327 : LongThrough key12 d70 t3 327 :=
  pushLong [(0x248db6dba924924921806db2492492d9249248249603695000000,[0x448c663acc84c7d1b1496f19a66cc8e5b2de59f75fe61e4]),(0xdb6db49249249240000024924964b24924924924016a4006db,[0x2d6ae91cf54aa5cfbbd1621b4d6ca4bc0f77e1fef9a33fb]),(0x14900b2193692410c864d04924334165934904924b240269201,[0x273e81bf7253984860714ac24e90b3820c1eff176ead1d4])] u324 (by decide +kernel)
theorem u328 : LongThrough key12 d70 t3 328 :=
  pushLong [(0x1246036d89124924924924f624924924924924924925ec92576924,[0x454c4f265105841a51b57cb33ba5217260be453cc6ef57])] u327 (by decide +kernel)
def r328 : Record := (0x30c00000000000000292800c3301949009009000000000,[0x13403aa4a19993bf4b2014fb297f762675b8e244fc13d96,0xf128e8a2021f80495f4620c6d26fd04982b26de3c72a11,0x3ca378fd080948e2c66371e720ef93435fbef1869fea6b2,0x33ce83d8bd516c80d2906f37504b1d0968eb1d5f6279524,0x4c216a0555353e1c06541bea0ece71a08ad8510d1cb375a,0x3c3b5dd904a5a2c7ac1021ae21c09dea64efb426260a96d,0x1c3fb946ecfebd7720fb665ed062474d5343a332f5d3733,0x289079a4560684475278b30d52adebf291b67292a67a12a,0x9be513aa71f0f1c4884f16464436138af816567b5f0dcc,0x24ec84d36b6f731c19c154730be5e668a536e6899763311,0x2ad6c6e06284b0300ffd094fc62b1d82e24daf605c02eb7,0x3937c2ee8fd8def53d64b114f215963c956302015130a6d,0x395f6c073b4af3c23a39ca564e03297c26c491656452c34,0x2781dc094230620624e303f136d65f7f8d7ea00bbf0c53a,0x3dac58f65ac6d7d2fb467b1994fe0d76f2577a69cd15de6,0x288ba895f742bbd42d5dace275536c237cd77361869ac70,0x3b02258d7c2ee31fcbc0fed88e0ce680b913125708270a0,0x1c5c1232d9787d68c28d447277d1943fb6c457bf5aac2d4,0x31cbb1b571d25a2ce45b88bed451695a23a342b9510ddc,0xe9eaeb64367c512c2934175030d7b6f2ae5c3c18dcddfd,0x47f016eabea6b3d4dabdd56179f76133133b6efb9732030,0x1878e00fcab87258ec8fbca9ca691ad03b8b447a68f0ccb,0xa094bf2299cef8a084584fc4dd847f359fdb628e261994,0x251ff71e5910c315ab4606b0aace4ebb00da37988c846de,0x3bbbd52fa83a673e207742691728916a42a2b7290ba6812,0x4a903755477bf5638cbceb377e7d288a349c1c0bccdb22e,0x3d8337a0720546e34a254791806296b276a21185d220358])
theorem h328 : front key12 (rows d70 328) t3 r328 = true := by decide +kernel
theorem u329 : LongThrough key12 d70 t3 329 :=
  pushWide r328 u328 h328 (by decide +kernel)
def r329 : Record := (0x38000038000000020000038048041047200040001000000000,[0x3598e1aa017a1fdff952f288a0ed09e161252a8701c7993,0x3ca1fe95d08fde5a36c39e69d56b86b1feb38de8fbf507b,0x39f419ec5fa52b865aa2cdb0cfb02a0b7b762817d0cb81e,0x3aa97f6f1a2af9bc79943e9d5841b319e2c9422d0867f30,0x276acc361b971fdbbd3012289902095d086405cb1482d8c,0x4850ba86a384c61500fdb93de5ebf6605ce22a931e2e257,0x233649fd13c10c7036aa5656dca1c3fefc193505be3a828,0x4b3589951b8993a9c56733f570e8d17c7a1e4fb5ea0e1ec,0x2b5c6d2f1f1171b47477afb9c300d4f880983aa4b979ae2,0x1aa5ae6faf893ba865845631d822f000cf939d89040bb2b,0x11e6359fd425fce132ab223f87bd11084d5da980caa3e1e,0x201409c7f2d19e268a6bddb4be91f0a1f4e96a46c27a276,0x1254d41d4c5512a094fc09de0788d62fdab106c12fd70ef,0x1feed5e44a6fe342d1cf0bff335e4cc639d5895ddb3e421,0x2cc260de84c5a6379bed16e81e81080a96e86a9d5d614af,0x77eef398c68717affa477c8b4299eb376d35a05c12ee8b,0x2ccac8ad08d90c1f6350b128829d7b7270bd8d66f79668a,0x710e7a96e03a1330121f4231aecb4956738fc2fc8f3d42,0x34271a0c8e0e1a7d9307485e3d2fa70fc70185edb184e57,0x27ccef32a1b06e38c512d55a0e74c9dfef8802aaa9268dc,0x394ca5a961458bafd349807ec6478f833c4b82ece2c3f64,0x15c03cc3f8f6906b37473d39504c5f2cf431d3824ab9e93,0xad36b9ff7021c48fd1c5a9dfbdd73eba31cc64ddc9698f,0x33cd227c101404165f4aed506fd186efa55e2094cc541fd,0x39528a4d0b71cb92f5e9d4a50e00e94fb19c59c0ed41bc4,0x482fc4c7165b96725187068d7ca23d3fa04e62e4dce68b7,0x48365117a2ba068cae6d2580304b1dab496b20424d44d9e,0x230f0d09ab666967f719f62993c2f23ce1a1afad3e9be91,0x17daf5b2423a1c76ba150c20319253c3593d8f00bd9f4bb,0x1fcf24cb9eb92f6d1ca25870ac39926dd8a6881b9d1637d,0x2a5f8b46f839ee86648eeb5f858a0d6ed203fc93d20962e,0x24bc7228079634f399cc44b1e696bea99a9c7f98995febb,0xf7d23557148d4b5b59279b0fd0c5db1fdaeb09933c000,0x4894af25865cc2f659f861abe12a48841438ea85ec0116d,0x10191acfc9125f7047411dfe8fb994ae7c66e9d7bc2fd5e,0x4bc5d9a72b14f07c15d589af6c530c28e7ccfda709bbdec,0x17e311d6cdac65cb8ba49ce7a5fc7c9c2ae5aacb0245acc,0x2d5d44007b775b08cb682bcc96347215dc5461136af4a11])
theorem h329 : front key12 (rows d70 329) t3 r329 = true := by decide +kernel
theorem u330 : LongThrough key12 d70 t3 330 :=
  pushWide r329 u329 h329 (by decide +kernel)
theorem u331 : LongThrough key12 d70 t3 331 :=
  pushLong [(0x924924920225130926371b24920924004921b0da44a409240,[0x20afc37658a6a5ddf3f55220f384e60708a171738d969be])] u330 (by decide +kernel)
def r331 : Record := (0x1f80000c0c900904860430400000304012000036c0082000000,[0x3309dbc6d60750f66243a1c01c9f1fed93da17843b1e5ff,0x933fcbf9bfb62220b2e024510b903d8777f77c828a2360,0x3f84bfdabd0668dbbe0bd7c7a5d486f94b8d29cfe4e1772,0xa4b1a1457579598ca583f6a7157930c1860048f2c719b2,0x39ce02b91ecaefe1c3c29bea177b5b5e89aecd69985de77,0x11d84b10c3bb7fe8c16cd68e4f65ad8e0473c65288b6e86,0x4571d4fa8926e4e80638dda591e1f24b9aab9ee50b3c87e,0x451aaae4b1b2fbe7e9216d6b70aacce2290465dcfcd2214,0x34f2ae73ef52f527e37994b1bfd7548404762564a01b993,0x33df6d0a88b87d60cb3d5473bfd83d91a69724b2a4daf4d,0x4517cea19c929f926bbcd2255527314641ebfb6f9295797,0x145cc8299c772b13b4f5cffe057634e227031a592eed3e6,0x3d6ba8ee6d88f5372f1e7aa122c062df13dade9fc7dc830,0x16f5d527b586128dd933182d89116b8e1575f79a1b694fa,0x2c99c4fa0756852255e382ad4f0b52d0079eb819d429663,0xe9e4683cec65399ee4eccbfd384960da2d7ee8c9c2d884,0x2f1caec06128bd3afb7bc5de816d0c97856dc02ce82ca98,0x3266992e01114db69f75096291689d2bbd698cbb71c6ab,0x35b866fba44ab979e5a74639b33b0aee606f4aad9e4db83,0x352a1d36272be6da82316113777cb804895659a249a8e17,0x345ab378a654815cfbe448f4214af00fa0d8382a1cabb82,0x1635d1d0ed87ef0c2e8689b355d48fdcf3d28d62ce1f9b6,0x20ab434af05f7fab0ed871cb3057c2b63817a043f857d5,0x1e5d40898d9d03afb119d1ba1e0792fab45e83ddb26c2fb,0x34143768561cfe9a9da6f9a618d99766a39bd61cbb1e710,0x51a078cc9b24cb742e215be10612ada7a84e9c810d91a6])
theorem h331 : front key12 (rows d70 331) t3 r331 = true := by decide +kernel
theorem u332 : LongThrough key12 d70 t3 332 :=
  pushWide r331 u331 h331 (by decide +kernel)
theorem u333 : LongThrough key12 d70 t3 333 :=
  pushLong [(0x4925125904924b27124824924924927184820a289049248,[0x24fc6f7a2cc49d9463cac6ef7e30d985b831285b7cc4845])] u332 (by decide +kernel)
def r333 : Record := (0x1f00c0002904014000904020000020404800003000090410000,[0x162cbf7e42af996ba1d5b3348afbb63db00249d5740269b,0x276be3a57a621a31ab84841fc4b5e51d105fe522861541c,0xb913d8997ea39f8c2b8d51a882b6469e64b9c44dd68f3f,0x3944d2d264ca3f8c94801bc7f05cf094dbfe9e283cef413,0x1e96a0b9742a76781e5e5f6b9aa4a793d38fdb449a4478f,0x2043c9df5a82d4e3ec504e2df0d55a4eee5f7a17d4d3fe7,0x62646f10eba81afa6927af8291943bacc869bab739b7ce,0x1ba8daeffdece2ae99522a22cbf2e14ec7c61e360df6002,0x44ea5ce4f79cac7b157b900f0a9c5eef40cdef0c9ac5667,0x33bd43981f36a49106f0904771481bf0ae8f117b5021446,0x336a55b697bf7d07504660fa61c8273c0ba6234dbe6e1ac,0x45287a78300c3a4193c931ecfc365e8f053b33356d04e72,0x2468d8b81242c5c472e4a5fa75c24864d85b4487a1023e3,0x42a99855f0b94aa9be13cc5623596a8a800024cf8bef3ca,0x40318b234a7e2f14be392ed54dd5e26139a67b6bd34cbe8,0x42af458b02439e4d0170b0f118a6eb301d6cd36e2e8facb,0x32e8ffe88df29685d3f7542b45f74c22d83f93a695f501d,0x1da5f9d89daa012bc3e275d792ca6fcf19a5180ae01a415,0x35859d1c843e352ba782381367f3a414354b9d7663db333,0x256025fbc4ede9cef0aac56ebb4a8de850e943a3205788d,0x127e32fdca27e7098e152bbcef1a49a2ccee631994e7cb,0x64dac7b3dc362803540d27e1db9f7cf970ee7cd5d12c2b,0x2b7f00617f2d2ba48ee20aa0f816d3b232e3657d5f63332,0x2c5c7e22e36c80a20a682db5352f5cbe6afbd669cd2fda9,0x18c054c2707d757f9e211bd7d69dfaebdbd472d25674ce3,0x4223eb668f8157556905f36a8a8965eaa3a64c6ab8f4896])
theorem h333 : front key12 (rows d70 333) t3 r333 = true := by decide +kernel
theorem u334 : LongThrough key12 d70 t3 334 :=
  pushWide r333 u333 h333 (by decide +kernel)
theorem u335 : LongThrough key12 d70 t3 335 :=
  pushLong [(0x924928a4912912492496c92522492c925b84a44a44925b,[0x27db3253fe17e3d474c03dc894ea6456849854a10fcc6f6])] u334 (by decide +kernel)
def r335 : Record := (0x104d0010403000000000092000000600112400000,[0x2542a2c49df6d5539a31869af4da7ce9c364c9ed8a56f79,0x1201928e8248a90eceb7cd405b011551e63975ee09fb5ad,0x20a6862d5c0a15862ced8c1783bf7e7611fc3f7d236ee6,0x3c1e990a1b0ea859fa4581446047860639803ca92067b8f,0x2d31f9a3eea70519220bb39f8d93a98c3a3e0a724020ba8,0x4894e230347670529e008dc1552e05b387ccc222f7cbd12,0x394c47c868b679508ccbf8d90c7652241898f2988934913,0x3fbf9da45c57ecd03b121f9b337d4e6d2a048c97e9b24f7,0x49ca78e41e1ab742bf5d7296204327852ce03a8d4bae7ff,0x1d8599bb939febaf0bcf81e3fa916acf38aecf7a7046057,0x2169e2bd4cfd223aa7524a10f726c9d90fcffc03638915e,0x3c96a4af998b9c43188d6e0841dda243c3884ebec94bf02,0x497498d156390636d64969df546d8b03bf256bd030417e1,0x2125e2aa06cd611314ebda3f390d3abb7e91d9cd111275c,0xb7aea283bc59299b39929592551ed1b3281aa9d915e84c,0xde1ca11d444a4f8c2cdfd0e366ac35e7a08766e4f9f1f8,0x38d065a1dcad8a755debc4056874fb9d12c30b124d24779,0x318c2c4e23fc2b175845bacaaa69c8b39055d041b78f23f,0x882080ec2a60bece10ca0abff48e5c0b3c95c0da160817,0x2bfc9035345d5403f9997c66f95bc4444599d3bccc6391d,0x2036fadc6226d9f50944f620509b27deee867f2d1c9460e,0x315b1442ed01a399458fe19558d4b0c78c16ab9953f7a8,0x1d00eacdbd5853e5e5c197600fd3ae4b0bc6e15d7389552,0x2cb45f7f02923fba7cea629080648b808b2f77bd35306ad,0x35a2e8722b0365ee678797b736831b6c8c2dd6c9ac4d9e2,0x27a671d07c55bdbf9846332a7f5fcc8dbf65d7dbd3c1364,0x2b805a4435125700672dc7341d0b28fdb22f0f952ceb38d])
theorem h335 : front key12 (rows d70 335) t3 r335 = true := by decide +kernel
theorem u336 : LongThrough key12 d70 t3 336 :=
  pushWide r335 u335 h335 (by decide +kernel)
theorem u339 : LongThrough key12 d70 t3 339 :=
  pushLong [(0x10c85a20c3c93e18d0088879241241067318211008321088,[0x1db6e008262b299bbfbc57f52b937980cc86f1cf99bff34]),(0x4928924824944924a252409249249249251249241289249201,[0x1346b5b71d536199f1e76855ecd111ec2eae8974a0f20a0]),(0x4924924924924924924924924924924924924924924924a249,[0x1a159456a573ce6c86de7254e02808c2c88a00a674f0dff])] u336 (by decide +kernel)
def r339 : Record := (0x14900004000f005b58000007001040000048040008000208,[0x36e3ccd3ae787a763e9bf4cee293f89b9824f5c5fd2f507,0x39aa604a53308b109a3feb0a20af36ace679d85aef3bb87,0x2da5a697966029ec035ec8234a7cea7c27bdb1fa4543c51,0x19db328dbfe21083e3021ed437ad927e733dc98344ed41d,0x264f87c745b54a04f0d3be9dd802aac635bbaf18d2e4397,0x2f11ca0136f29d30990843d80184c5bcd9a4295fc6e130f,0x413b5d3755de75ad017a76d99989b0929b4de27e95f8d44,0x1048eecd2b40bf42d76032e2dc9d868637b4d6832bb13ec,0xaf2ce421cb3832e6ef9ef668623757300f8d7b492705ff,0x25794813673aa393230678788364db2de9003e5bb2fbd21,0x2dd30bbcbb735b4477c3b913eb412a2922f6e52bd90a4bf,0x1e355907327640850bc3b8a8f665cb57bef4b4aa8c13941,0x2c55924fb98d20558b673dc6148c7f0a41693a31573d463,0x2170efead2fa87bebf7a818be594973de9a808003a74dad,0xc224da08507ecea4c8453100bc8c74c8d5b1d9f9ab4fac,0x12ecb0a6e29f6392f22aabbb526f9b8c592bab9e7ed192b,0xf151b6f2d273109e108d9d2a37dc66530c5ef7e5cdb7a8,0x328993c41034b0975037091bf903f9f8d5dd07a8b765434,0x1fd50e17d4df90f59488517e93aad397ab02d763b0d123e,0xf5c7431969a6748270782be0135c237e920100366ce5de,0x2a1829a414e1d500f979859ca40a5ef2a7ef797844ebc6,0x46206d20bddc5faf387f74c1b5e14287089767b5eb168a,0x320dc7ba2abbbc60647752b35962dca1062ff6f6dac4fab,0x2bfef498d72ee90efc7eefc2c5c211419fff85c4a8afa2f])
theorem h339 : front key12 (rows d70 339) t3 r339 = true := by decide +kernel
theorem u340 : LongThrough key12 d70 t3 340 :=
  pushWide r339 u339 h339 (by decide +kernel)
theorem u342 : LongThrough key12 d70 t3 342 :=
  pushLong [(0x14922924124920020920900e27100918900444c448090200,[0x21c30ebf83e147415bc5447564fdecfd472511b0db09d92,0x407ff67539cfcfc2cd3b826879f79417a269e5d9268a210,0x3d2b6863d56787d74d266bd280ecbf7003318f716c9bb9a,0x36d5d4240def82860d366700c97d69af0dc40ae6a6162cd]),(0x9249249249248492c9617acb2cb0049009249249200000db6,[0xabb1516f6e16fa00f6bf31ca496f8e888a6a64be361af6,0x3c22834016725897af75455480e465c5e2a6c12448c23cd])] u340 (by decide +kernel)
theorem u344 : LongThrough key12 d70 t3 344 :=
  pushLong [(0x924924928a25125125124924926cb6948924924d249849,[0x3205be81dc037cb4b176c484c08134146c5a4bb8e8a4e7b]),(0x2b24160b44924269358934dc4e9e1252240c49a69240009000,[0x1e501e01e4bc6b9f803e60ce4709c76f3a1d564cb90b3c0])] u342 (by decide +kernel)
theorem u345 : LongThrough key12 d70 t3 345 :=
  pushLong [(0xe219201290140487f4000004b24120000000fc00205000000,[0x1e58e0de799dba94b588dba503021c68fee4b231020b5c9,0x2166650d83137aba82ce35a52738ca3d6ab353e1b819677,0x29ebb262226d2391fc7ac397c4c785d8f9740f54ce0c7a0,0x457c721be876c51913f92e1a3abc76b24eb3b835469a71,0x18ee4d09f0166770ff90a026944803c74ab796eeb24be92,0x440b91d164c51216277a901b5afbd10ff072eed4714fe5a,0x22c6fbcdfc2999c811b9eb6523b735d3ffa53774889ebcb,0x36b7191d89c5ce90d019481847db950aea5dc892724435a,0x33ba278ac2fb536a17d79dbb21c09c2da339492c6e665b8,0x195740d1a52df91a94cf419302d482618a20d199c27ff7a,0x3b78896770c81089e5a89b707b780d1ab7f75d752012bfc,0x358803d00eae25c5476f15f835702258ddb0527f3654164,0x1db290684c4a787430e27cc2ba0f79eaeb3f0afa6d04ea7,0x346174c4a0ff15a6e6f5046592e9c155eb2df3657ab023c,0x10b0fcde2dca9c121f223bbc562c18a03e003dd7a5869af,0x2a1cfcf225b445b3a920884451619a2b765e49eb34882f2,0x2f0788295b9bb9abeea0f8d0beeacfbf577488840ba5d34,0xc07522c7b492ba8f98aabc41849a98081b179daa7bd486])] u344 (by decide +kernel)
theorem u347 : LongThrough key12 d70 t3 347 :=
  pushLong [(0x924925b2492492d93896c0c4b6412482482492d9249249249,[0x3eabd0ae31850a4c45d8fe335d5ecd887aa4b54d30927e]),(0x4924964924924924920836e3cfc49249249249249249249,[0xad328e183ae66a042f5cb255d70bb37473f695054e588e])] u345 (by decide +kernel)
theorem u348 : LongThrough key12 d70 t3 348 :=
  pushLong [(0x19864000c08486536320803e1c4100801b6f600210010048,[0x2ca249821e60f9cc78145ff17f55f99158273a8c26672b3,0x2c2d4202e8414b3ed10ca061ee011461eeb4f529120b59f,0x430d2dc4d5ad8bc483421923c35d92b741f10e278063f7b,0x28d5d3e4fd8e43019a176055bc59385d478f3249786c41d,0x1643d3239d7d5ec1961f43ecd21919d0863e8a4fd8139b3,0x3d8688580db9239f46efb9dac7fd6dca8bb17567e97de0c,0x2eed37203fc631b9f61e46ece3809a050d915e64f33908c,0x2c3c87487696ad94e51bf39d51b67e7c3bf3f16c2d79f7f,0x42bc35796029dc4f37480828e59f177883293d461c82cdc,0x3af2028e1631e3cd87044d971cfe7853bab9cc9740d2c28])] u347 (by decide +kernel)
theorem u351 : LongThrough key12 d70 t3 351 :=
  pushLong [(0x924024904924a28105120de49249240009249249040049249,[0x2d55913a7f52702f3728cd03bd2b413c268cad74de6963]),(0x1510045089046dd85768bf446df81820854a6cfa8216f104,[0x234fb608929fba0e3f0971448a1fe1edca841624306c159]),(0x1925935a4d14595516db6d925a44b21864965a05165b203,[0xb7ed69e911946a81273648da8dacaa507b9032696011ee])] u348 (by decide +kernel)
def r351 : Record := (0x50010000000000000010000430c0000000000,[0x20fbfcf3b471fcab5deecabc888ba124ebdc69beb94adf4,0x16d2289e25753dbd03673f115a3d0300f1cf1e29fe3e602,0x28d4f02f970ee2c2537e6e035e83ce27e067b3b9340f783,0x1d78e4694f87e3434f05a3c82e01dd8755d9055cfab0bd5,0x39d16450782bf8dd92e6718314401d1f3f641db78e913af,0x2f1d2331ac191c76cea4e34535daf2e64d9edbb90c4e7e1,0x16f571a8c8a39e27cdd2239e30b0d78e17c645e859cd9b6,0xdf78b0d2c939d40de36a596f39963914d8d0321dac5a34,0x3d5bed8777278be33c47d956c7ee859a97ae940311e8cfa,0x51c1c631f8975ea45ca49822d38f36d3e6aba0309b23e4,0x3723d53f650ab3dd35d17ce98ff3440d69dd3c152e19f03,0x3ae28d406508666f5d332bdce30fc3f31f0296e33d5e16f,0x126abe902150bf48aa9cf748f2d34f4d17a50ca0bea3776,0x389959b2228462f43ce2a08a8ed3ef7230fdf0975b42e8d,0x48e4ad8d03963fe4483404e1e3086f0047e03dc23362354,0x1644e093e098ecb5648020c6f8a70ef9b66d2737d1a2fc9,0x9bebfbcbbc23e54ef643774349c6be7453c2881b56efec,0x19c2ecb4eb6b22694a1d20e8e799ff2a6d0f424f4ab9154,0x4ad482c282d9bbf99aafd7300f28038394c841298e9f117,0xc55b3d2a682d60d26bf3aba24d2bd56158b54577cb2f80,0xa6353fefd8813cfde27ce99bd7f2253305add5ea84a228,0x2570188ad5f239c2e0dcb6f3f03145b5ba2a72fd4d7b7e1,0x487b3a8d0b8c2a38d0e47f67e1d22a9077ead4dbb0cff0e,0x3ae8f80888a20eaa71714724a7a83279e7ff0d5619b1feb,0x35577fdf8e8da7f04013f17f69907f7a2faec0c34b14db,0x1a7788d6fa3e98a231d7ae79eaf872441c88c3e33bbd809,0x3bdec453bef788c1c0f55495b8acbe5f81d6023bfc60fe0,0x2deb75247fc9397a3a998e01f15ce6a9f9142b57ce9323a,0x4de474102bb68d2ce8f1420b1dca3e2a6d6ff40092a7341,0x260d38aa6564e184fe1a332ef8ebe6b2adfac65971da7fd,0x4be112a09302c4a11be409c0a68a964ad58790cb92574b5,0xb9b3c01afae796e7605c65ce0a1eeed3174e9b034a99cf,0x33305a1c80b0a734f6900206bf61465febb39dfe4987e57,0x289304e2ad2e433fbed452a3447948baf7121cce2e61833,0x2a3278b23095e87afd059c57b8f800a19ae89df7db44d03,0x1e05a347574278e421300337eb5fce4f9577f3752d33f6d,0x183da8540a0f19325be3cbedab828eff064d9c2fe96bfed,0x3fe5079a2b8462f5c75ecc7c52f833351923e39e722b517])
theorem h351 : front key12 (rows d70 351) t3 r351 = true := by decide +kernel
theorem u352 : LongThrough key12 d70 t3 352 :=
  pushWide r351 u351 h351 (by decide +kernel)
theorem u353 : LongThrough key12 d70 t3 353 :=
  pushLong [(0x38d80c00516c00c25000b40d861c402802ec05b45007041,[0x3053246dc2257b83e05da3278417902df71adfea3164c0d,0x20a746de68de81d0b96ff2202fee045a4efc3937647dd61,0x1ae074db65820ef11e725ec57e59d8debff4854e8ff91d4,0x1339baea6ae7519a41c6c36868259ebf241348b615ea35c,0x4c804f5036d927ebc6fd88a946b0f0ad2f43e4c96e2f519,0x24f9284797083438612f604bcf88883e04b2751190fd0a7,0x274278ba0bd6d3ce11e99844bd9b84fe77dba1b54bd286c,0x1916b7d6556a5bdec10c6d07a45d71eb16a8f690d117db1,0x15a69f06eac5e5227031bdfe196b8fe7ce05f2bc468312f,0x1ec74070bb7b66ce30ac3e73bfa94c55779997d0e1c1bf,0x2176d1e4ca4bb8afbefa84f3ff22ce759498d6126812f93,0x42325a3b02a01e58c4542911505ce1acad44b3d4f2d9fe4,0x1185b30c3c8bf9d2f4f841001e40eafc6eabd5ce43fc723,0x2adcc8686c75095a3670d77223f0470f29608826a973423])] u352 (by decide +kernel)
theorem u356 : LongThrough key12 d70 t3 356 :=
  pushLong [(0x9249249249249249249249c48241209240249201201291209,[0x119b66e811feabe65c720520261f682350c144c3f04d363]),(0x124924924924a28945124924924920924804924930c291009,[0x3393ca8bf47b56ab3bfdf6586dfb9d34c928f598549259b]),(0x12c925924904825924924924120924924f24924924924924,[0x3c9ef2a9d7369e3d6d2174ced2287f25373c1c401b699f6])] u353 (by decide +kernel)
def r356 : Record := (0x1000a12205008000008000200051008000000000080000,[0x24eae61657dc167376c01dce46fb022f20b987cab21c792,0x37e1dd4113360feb3f43de4da42fe546cc07cf95e67b88,0x117f509a7825691f5129579c801ea77a22c11945f985abc,0x1e13c4a38826ea243aac93bceae513261f4f5615f541f65,0x482a77a791d5ab9f9961761a03cdfa0555353c4c805a431,0x3b8915f08279fcbd543c396daf5975ec145251851eafc0d,0x24659eff22d3961f194a8525db28494027c57261072f25c,0x180d5bb9eef6a888d0aa10310f08b9308d19c59cd0397d5,0x2a3a9c092a71e6e277c10f46e7dad3663463c238aa2bce3,0x2dc44682a7259e8949ccb631d9da64dc41530f458601541,0x2dc2406b44a959fd25cdb493a4b73e40ea0d10a1e3df337,0x1379573e4f5ef5ea293f0d36e3f3b5bce74e11f03feb064,0xa6d2a0464e08fd4c56d5385eb6ad763d1acd4162b4f360,0x231bf3e1de10c1b0f60b60bae4daa15f130dfb4630358f3,0x1fca7f3e58af072905bc96150ecd0518487df38c9d866fd,0x38ae0ce2f2bce68574b2cc088651c0eb9869027dbe999f7,0x3d624ceb6ac5cbca0258cfaccd549a67c1673d92757e445,0x1a4069d30588af1138291bccc4e8e1edcd499bc0cea0630,0x47dbc8a14bf68cb4df39d214bf414a8a009fe75eddbe436,0x3a592dce934d44bde60a0baae30ff35a82e849995e1b127,0x3400db5244154def0ed1170704d5c3c39b93e6dfaacfce,0x234f18cbdb58d358beab5d8709d9c3e97ce5ebea6f4922a,0x4a5a2f768ac633b4223516e3ef8ed48306f8f51cb1951b7,0x2792a9263f61898323773ef4fe1e41f366643c5be09431a,0x1a3032d4cda4e51a194f3f9d6d21d7dc6070ab459a5fb63,0x13517e1ba50b535458e2c542c29e05983bf02113a5949b3,0x2e03ebf1560897e498787dfad7db197288cae45c58feb0d])
theorem h356 : front key12 (rows d70 356) t3 r356 = true := by decide +kernel
theorem u357 : LongThrough key12 d70 t3 357 :=
  pushWide r356 u356 h356 (by decide +kernel)
theorem u360 : LongThrough key12 d70 t3 360 :=
  pushLong [(0x904804145228a44904904124924124927120920a28a408,[0x1169fe92e594c8b2e67ddb3a5d0e7ea4d077f299225a39a]),(0x2b8e34924d26936db6c924b259249209e4925b6db7d249361b,[0x43d94aaebcc4bcdf34935ef71b4e0446c76bc91ac3ca913]),(0xaa849259577bfa9a0924e21921918926bbdfc32490000,[0x3bc20022fbd9c13793e43a9c59c463ea6da68a4ff468323])] u357 (by decide +kernel)
theorem u363 : LongThrough key12 d70 t3 363 :=
  pushLong [(0xc28a92582a15b76a49381a0924824922eb6ec92175000,[0x294ab6f5093f83101859a104ad467dd0ad942f49a6c75e6]),(0x2b6db49249a69491b6c924965924924c2492648db69249693d,[0x193a2c00567d01467c3ad8b43a12466235224a90baedcdd]),(0xdb4924a25136db6c924984c24920924925b6db6924966db,[0x3b25367d0c0989ad73ad56dd0be2fd4e2b6b092e74be6e7])] u360 (by decide +kernel)
theorem u366 : LongThrough key12 d70 t3 366 :=
  pushLong [(0x330124d249259803624b249249249249241cc01b2490580,[0x1678339415f7cbd40d494f240ff69f796091228ca68e832]),(0x249249249249249249249249249249249249249249249249249249,[0x2bbcbbc9bcf32abd20c8f5391910f8618ddff58ed0a8d9b]),(0x249249249249252249249489249249249249349249249249349,[0x213659eb98269b300efe7098a14683a29e7f8d8abb4dff])] u363 (by decide +kernel)
theorem u369 : LongThrough key12 d70 t3 369 :=
  pushLong [(0x249249249249249249249249249249249249249249249249249249,[0x236d32fb56410fac4c0114be52b090c9f19fb2ef9facc33]),(0x1249249249249249249249249249249249249249249449249249649,[0x7a5f3f4b8582e1343c78d81cefc75ac3889615b1f87d60]),(0x124924924924928924926db52489249249168009240009252000,[0xf0342d342045711e5ce36f22ba604235d46cc259ec535c])] u366 (by decide +kernel)
theorem u372 : LongThrough key12 d70 t3 372 :=
  pushLong [(0x4924124924120d48925b249209d89241249009241248b49200,[0x342eeba59b1bd772c059410d09d830a529d8d37ad1375a2,0x2d029beec04b0a9c5e65c5b8d13e5788c4bb18844126d76]),(0x124924924924a4124892496c924924924924964da49249249b49251,[0x4335f75ee68b47f186d65e8dd29d8734585e2e72ae0da41]),(0x249249249249249249249249249124924924924924924924a4924d2,[0x2f71e536934a63a6a2edc9af493b0249c25538c5b0b4b3a])] u369 (by decide +kernel)
theorem u375 : LongThrough key12 d70 t3 375 :=
  pushLong [(0x246db6dc89249249249292d6dbb6124924924924924924924b7124ad,[0x20227e03b177336ed141b7e7fb929a4afbbc1daf0ebbb29]),(0x924964924931225869426d243b61249241041049249048240000,[0x2acd73ca1c0a314aa977041aa66dfca9b20581f7cc2ce42]),(0x1b6dc8924924924a4b5b6ed84924924924924924924c96b6ddb12492,[0x2e39c0f996fac138c7b1719938ec2d469ff7155915a0ea2])] u372 (by decide +kernel)
theorem u378 : LongThrough key12 d70 t3 378 :=
  pushLong [(0x4fc7e3f124927e249251a69a91a9124924934d34934904924924924a,[0x105bfa5b74636a154f8d373ae09d27cb2817264ffbd154e]),(0x24924b68b65ba49289259241289259241249240269231200248048,[0xf0331931598f468a08bc7da3ac4762b4612bbabbc73831]),(0x592c92e92492a92482092482492008249248249209209251212090082,[0x29cb1e4a1e17b4b69ebb7b38484c9dfc0ba0667c65bc31d])] u375 (by decide +kernel)
theorem u381 : LongThrough key12 d70 t3 381 :=
  pushLong [(0x92492692492092492482492492249249249249249249249018000,[0x2c259718df6e1cdc757d1ac4a027161bc2344dbe215c072]),(0x28a28924928924928a292292449249249249249249209249249250,[0x3d6234a43645237818842702119579c218d1dfad3d3e3bb]),(0x41249349a5554924924920920912693482092492492012424c0010,[0xea5410849340a73e9b0a8b8a172626fda7ad963c211c03])] u378 (by decide +kernel)
theorem u384 : LongThrough key12 d70 t3 384 :=
  pushLong [(0x924974ba4974ba41249249249249145229144a289552492480090480,[0x3c7b4702d7d8efb133f6d9de9eb1b36501b52dfb6df4cd7]),(0x492492492492492492492492492249249249249249249249492492,[0x18e5a9282e1b59c6d565f4679e64ed618ec2061984fcf11]),(0x2492480092492512ca24944b28a2492c9248211249649241000,[0x34a7c7af94eaa088380d78fae93daf36c6da3824ef535ec])] u381 (by decide +kernel)
theorem u387 : LongThrough key12 d70 t3 387 :=
  pushLong [(0x9249249249249449252289249489249249a492492514893494a9,[0x166b23e0a04232fb849a04f80d07998d46e899090cee5f2]),(0x124928944928944924924924928a289289049249249249249252480,[0x115fa326b2feabb9edab3ab0cc1471dd0d87fb3a462acfa]),(0x9249249249249249249249249249249249249249249249249249,[0x422d4a45344892d75c3b29de3a0757016b1c8b7f052a1b9])] u384 (by decide +kernel)
theorem u390 : LongThrough key12 d70 t3 390 :=
  pushLong [(0x124924a4482412494514d1289441089240249241249048249249001,[0x16e995c315d6816c4b56027772fe1841b259c19f4cb4f33]),(0xbadd6b6db6dbb52492492492496cdb249249249249249249249fdb6925ad,[0x2bf4ec6026ffaf5f01a25bedab6c5e9c5348f2f78cac625]),(0x3cde6d861b0c34b24924eb69240007924924925d6c92492c92000d241b,[0x17cffcc38bb503ea491b29a0490f374182dd2aca5eae02c])] u387 (by decide +kernel)
theorem u393 : LongThrough key12 d70 t3 393 :=
  pushLong [(0x249249a4924924924924924d249128924924924924924924a4da5ad,[0x35308f6c53d71bfd5a0033ce70c0bb6a7d2e031fc63f6a2]),(0x592d75b6dbb20c924924924921a40db00024924924924904924924821a5ad,[0x3d20259e6b8d91a01359d57372c6a61206e9d243b7308b4]),(0x124964920924828904924901124901924924824920944b209048049,[0x16f09f2089c38a48e0794fbfb4ba962b947d694e7856849])] u390 (by decide +kernel)
theorem u394 : LongThrough key12 d70 t3 394 :=
  pushLong [(0x69256db6c3a2049249249249210404924924924920924924901b090400,[0x1fa327925f0eb4b2b1acf79331d69433a5e6fcd787eb613])] u393 (by decide +kernel)
def r394 : Record := (0xe80cb0600500010410080400401020248000209001001004000000,[0xeb13e3b9e03c9254b20de382b88dd1c671e4f15d803ed3,0x1aadf16d4a8ba8b81e870612be2641e2c15b409fd283c45,0x19da6460907faa0cbe122612ac315cdbd3d8119e2c861dc,0x1619459f9ff353e31077020ac91a9bcbdd38e57afe979a2,0x41ac5cade414465070fef562b653df8b74abeb2938b7e32,0x1fcc8949c0f8d7d17f02eac6d406adcf4eca52d2ecf93ac,0x3249627c2d2bf071dc0373ab7335c06c30370ec000e992,0x33acf1ea6698a53b13ba37fdf9218c5e7f6f884380a7d8d,0x2c391401a9de0477d49862c2a322833a22375f4a287c2d5,0x2d631e6487b2526710f0d2f82f02b81f6127ecf66218173,0x41be38ca780f29f931c3807deb7bb8b4fd72d7a78f0cbe2,0x33ff946ccff2bba5eb0c8e8e7aebb1999c6bc68b53b9a51,0x2dde26059526934a04aa82d0d929a54b7cc6c501ab9d416,0x172392df0d5e472449755efb69db94931535537d63dacc3,0x3487c8742a04b8e23fee6defba7b44d8006c4fb39a9ce57,0x1ed9e5dcfd9f8f38dd1d2d8ff0fe47926adbe5d89d595c6,0x77d6086fa4eb499d873d79a6e5408a86070c44f8597bde,0x36a32df561dd816c06dca6190b9a058656852e6eb63953a,0x3b24cb667a631f3002179c13e8edd57b7937a3e822563ec,0x21193a8b0ee8708397b137f165dfe3ef5d12c7f784d3d92,0x257adcb3b3c0e1c0132f08cb06754cb5765a4d1f789ed13,0x260e6f3a59bd2716c4cdbf46221bd4403759a41fd1b3a32,0x20aea4e7f55d65d90771a5944378c041d9a5bfee2cf8eb0,0x466dc5935e0abeaacbb4894e68958bf27be2484cdc342d5,0x2d7ff91a4c4bff0733ca5a3e2b0ef14fee2c206118cc09d,0xd1a461f5946f55800b595d7de179b38da909896e7bdc52,0x25bd93ea880d3d3ecd58443a4a4955479a7ac9b5218d238,0x1b5281c1dc4359c95e39ed98f0687470888416689128393,0x344c8038d68c012a4a1b9ce0eaeca44d9b9e7d6b29ca96f,0x87e4a59015b8aa9ef595005cdde9a3947de5f2a783c8de,0x13128c8115e50478abab361acee2ce980619ecb8d473ef0,0x1055ae2e0f7544fef87c7a3a2c0372613647351423578b3,0x440c63287723e76aefb459044cf715f986d326642753d2c,0x16692b5424c54c3da471c9a9d3815459cbc5bba4df6492d,0x164978979f510c4cfe7fe3ee5db1584c45fdda5ef732ab0,0x104806179021ce26557d8487070c96e286aa6c28d8acdb4,0x16d1c4e017c474dc8dba430e985abbdd44f7800541a0fc3,0x16d4f9088cdd5fca6e290ad9f10e4981583c15529eed6f7])
theorem h394 : front key12 (rows d70 394) t3 r394 = true := by decide +kernel
theorem u395 : LongThrough key12 d70 t3 395 :=
  pushWide r394 u394 h394 (by decide +kernel)
theorem u397 : LongThrough key12 d70 t3 397 :=
  pushLong [(0x1041049249249049249c89249249208049249249249248201241240,[0x33de9d006c3d7400e43375ded235120c6bef59c0c6d1122]),(0x208249249249249248249249048944a248491249249409092492490,[0x44771f42863bc05ac45ce32a65684246f4c5fa5a4bef84b])] u395 (by decide +kernel)
def r397 : Record := (0x603020412010080080000000001800000201011249249240000000,[0x70b707337701bc462e151ae431574c5ddac4e22ef9f797,0x2d2ed7afb21189cbc03b009c56f91920bbb4d686aad59e2,0x3192a265c15c8f073fb9762930aa9947f6b1c5f9ed21e51,0xe4d0013c7dfc2716c0b9af1937c2f09e3de0192b82b973,0x327deb98b57f83a6ef5165cd6ae92404e2da72937e963d7,0x32227829294ba8d00210f6f23029e7d699e80dd92dce015,0x12105c92ee1c149b2dbed0356942bd4989bd0ccf7a88fb9,0x398509736f6ea7944cfe7e75be6e3d71b16fb0afb29173f,0x2167088687fcac06a905ae6016054a112f6edc29841dbec,0x2fc3b03d5e8b9c6e5d898f2faf7c341ac313d9c7ffe6f0e,0x3344f43355c8a1e980d403e3bb7c8f73b7a516c2a13fec2,0xe485393e14e5f961737c115fdbcd6fb007bf569e25fa0c,0x25b70a1690910cdf0c7db3a8d98eee34eee06b53719c083,0x3ba3aa36cdedb7adb2c737a6b8613ad40385d49d76d8220,0x3cb9b154928b7285f5fede4fee28289703aab9e9f401249,0x4ad746f8ac24feb0260199d5d2bf1e0dd6bb6edd3a4dcb,0x43f479c5f9aeac95466808106f9bea77c7f31caa44825ee,0x334494467be2326d2acc852514eae20643faa7332607c49,0x335da582bab355be9b650a142cbb7c22e93cea64c8ecfae,0x86db6e9749010194b0f33bad3651d8c0391a27ea81da6d,0x2dbedc9652268f38d6aef0b41365417bd39746af09c5172,0x36e52b454a12744c4b6a027e26688b002d323eee9ef8e3,0x1c5c877ee94c9186fc28d9b754a60ddba7f665a57bd55f5,0x2dd6a658bd753e54f21f2109d33eecd9597f57473c87ae0,0x77b37019ffdc947d53b4239dacc6103f8c778d10622303,0x3ae40eb7f502e0ec410a2d00b372eeda19afd13505c7460,0x274b219ceded4ae2adcbc89de0316180cd0861d91b50f44,0x334ade919620be67be47c394c9cf186030acebc6d0859dd,0x429f6705dffe0db1ed139b16a0e257548b46693ac2eae26,0x3aedcac422b887b1256701d3f70d2e40694f6835cbae5cf,0x420859e2c1cafdac5bd5d5f4097064f2059ed0af38efbdd,0x912fb53d4273daa8742ff378c7fcfb9ffd31baac8c19cf,0x120dcf2eac9a33b0bc14ff07ec5e5d0315578b221abd105,0x1a6cd23626099c2d2e4401ddbd8f2c4623ece8f49d85ff0])
theorem h397 : front key12 (rows d70 397) t3 r397 = true := by decide +kernel
theorem u398 : LongThrough key12 d70 t3 398 :=
  pushWide r397 u397 h397 (by decide +kernel)
theorem u401 : LongThrough key12 d70 t3 401 :=
  pushLong [(0x5d736f379dd75e9249249a49240004924924924925144924b000032480,[0x2e2dbf83df539b769a5f2de451fff68f53c881fec095383]),(0x124924d2692492492492492492489249259c492012492492400d80c0,[0x3c3468aa355be517f334806edd18905eba4eac096435d0f]),(0x36db6000924924d24920006db16924924924924924a24924801b092,[0x4453a499952146e8fe18c0f65e827b3ad537f67e9cf7379,0x4cefa8374ea7454b70cdf568ae16d66b86dbf262e41ab49])] u398 (by decide +kernel)
theorem u404 : LongThrough key12 d70 t3 404 :=
  pushLong [(0x124924924945124924928a24944924924924924924924924924a,[0x15a2225ed423363b8c92edcc62e474244900cf2948bbf3c]),(0x124948c64924924a24924948944924a28928928925124924924a,[0x27675b86a71d82a0d962586c9329333fd5db66ba51c7207]),(0x1a6a289449a6929201124800200d3512494890492464a9289000,[0x2ae03a01ff877dc39ef8e7d19635b275752d1d6f3e508fe])] u401 (by decide +kernel)
def r404 : Record := (0x16e00c0440080012a11000c05001000a50040000230000000400,[0x36aef4abf1fcfcfff622be1b77ac532c9cc067d0116244f,0x28c5fb00c17e500c0f96d4618cc464b2547b71fd279f0a0,0x328a1ce366f29416dfb83345c1c8cf5a83b731ae4121397,0x27b02de7150c88d958105baf29458f1c1bdd061c26e926c,0x25a5fd8e1bb27e2b746f279b8ad3034c00d84aed7fb4e33,0x1616e0c6ac094a0fd5ef6a42e265b5026dbe8f8a9c0b120,0x42ceca99f86ba93de6e2953c7562a82c783f7c0856adb41,0xbbcade61f210bf82c1318af57c3497aae7ad4dd7f5f2cf,0x2bcdeef36cee38721f010c8a47d84e21f47d07a7a5d5113,0x371870ae38cbcc19eb5f56573f0bc6df8ce84747044dadb,0x4028da9b90a7bf1304127e4433b995abe4fc522a0cb7917,0x33d20c0ba62283fd5b9a1b691fb1aaebe7b2058eddde000,0x1e74a176337e1b690689cd6de63c9b2d09c8cd656b810b,0x333dfb97506f81b753cd41ad02e4945536918a36a801d0e,0x42cdf773c7a6a1a9f9d4bd079c27da0bd8104724a0f9bf7,0x3f8b76104e404e24f2e7b7c0917acde53d63707308630ac,0x33382c0478561d012b1818e74736ada4dda98259b18679d,0x413dc05f8e245fab740db835c88d409ff2dd028f239c3d3,0x134dc2c1dfedb8c1a5b5ba9c32271fec3be1f73ea64be97,0x3c494f804deaa9f34e4f1eeb003d77e74b65949567ce9bc,0x4374fc673f0ef065aad850697c67abd4d8067bf4410cd3e,0x42d08c09f1ddc6b20c6aee65716966bfa30ec41819226c9,0x1d29416c9c672f2854ee569609381d55d5f80a813ee063b,0x38f25adfa25972906c02798c61b4451f1c3fe970520406d,0x90ef788bfe6c09662d14d064d032cd566c1ba28f3859ad,0xee89040c69831a496e84677dba60c288fda81a902c2e33,0x20aa9df7b212c2b7f68e9c837e261c1ff511316371c1f2c,0x19145ef0b9b3e911529c574bcd4a585c075ba54cffdd4e6,0x1e30d19cc247bf24006f848c48ca604489212408662594c,0x36cee5a7db7d10d79b250d0e8e02819e64778715540cce7,0xbbf170ae791b3fca3b90a61fcbcb88e66df8f963933829,0x254401d37948913ff2bde38d47500fbc26406833a3a1874,0x2bfb856288d5b54850554a90c2de9e8bff14bf5f09b3361,0x42d5e89401eb0b2fe0fd9b6063098a8be8b660d8796f405])
theorem h404 : front key12 (rows d70 404) t3 r404 = true := by decide +kernel
theorem u405 : LongThrough key12 d70 t3 405 :=
  pushWide r404 u404 h404 (by decide +kernel)
theorem u408 : LongThrough key12 d70 t3 408 :=
  pushLong [(0x1249049249249249249049249241049200241041241249249009248,[0x133d58a9cd46e274440657bd338a6cb6feb19d39a6b6c1b]),(0x9249249249249249291249249249249249249249249249249249,[0x2a5d7b3d6a0bd17bed25fe02340de0ecb5f5f15e5aef9a0]),(0x9249208249241249249041249249249249249249249249249249,[0x332459e5fc0f87c6204ecd90dafec0a14c5a319302b11f9])] u405 (by decide +kernel)
theorem u411 : LongThrough key12 d70 t3 411 :=
  pushLong [(0x124826d368249255509249209209144924924925204905128b600000,[0x11859dab75839eeac7cd67b0bd1f1a7427e99e874bb185a]),(0x24adb6dbb224924924924a00c3001a4924924924925158924b010400,[0x11dcc162978b5da82b3807b7f771858e6cd934b71134aed]),(0x924964924924148821a50c058209249249041041249249248200,[0x2f4284469e5cbb708a64f903d78a81da18fb7647185ac9d])] u408 (by decide +kernel)
theorem u414 : LongThrough key12 d70 t3 414 :=
  pushLong [(0x1b6dc8924924924a4adb7612492492492492492493256dbb12492,[0x1c2fa1965d0e744053f18f59e6b5210025bfa5430152cf1]),(0x124b208208462a8b155a0c25924924925142164124900820a280,[0x2b7aa18ebcf6c60e1bffe22210a82529e47b4ba56ed8acc]),(0x124924924924924924924924924924924924924928924924924924d,[0x3b5cdfb3a794c054b4fb96ad047ec94a8c814c6cd9b3270])] u411 (by decide +kernel)
theorem u416 : LongThrough key12 d70 t3 416 :=
  pushLong [(0x924824004904848248016da5b600249201252003039e59245a89288,[0x143e163415ef7580e85d72202f9f0f36dace2d48a5b8c93,0x332380d193f5bfc95e13a000e692d6f631f49c2239ac5a1,0x105c8892fe34856b836516f8fa399b01a256d0c7b085583,0x3b7a9fd30b681cf3edbcb2bc55ac8f1d8c8cc819296fb62,0x114566407d00233d5da843ecd0adb294b062f00eb1527d3,0x2bfcfff470ca06e6bc63cb2f404c15180cdfdc0f541b553]),(0x24924924924924924924924924924924924924924924924924924d,[0xa2d231db6aa3d167ad60be9fde9b1d7f62e222dc6ad75a])] u414 (by decide +kernel)
theorem u419 : LongThrough key12 d70 t3 419 :=
  pushLong [(0x9249249249249249249249249249249249249249249249249249,[0x2643b005e3fdf3dad718be1470fb38d2797dadf6f1bd48d]),(0x904924800924924924938e24900924920904124638b049201248,[0x32de469acba59cde2bc7c0065a1f50f11c0061b3c295818]),(0x249249249249249249249249249224924924924924924924a492492,[0x31274e933db3d5f0d5cd1a4c2d140b9cf70dc25d91df434])] u416 (by decide +kernel)
theorem u422 : LongThrough key12 d70 t3 422 :=
  pushLong [(0x360006904824924db6db6db64824124924824924925b6db6db692490,[0x13a795996361523618749dc41bd93de9c1d8d0ce09f8a97]),(0x11b6dc494493492164adb76024c24b24904824924d36c95b6ec092aa8,[0x2418bdd5a9882d30169fb5d3ac69ba01e8289899074ed0e]),(0x2d6db6d8092492492492a286db00724924924924924a24924b6000c0,[0x3a7d6947cc9f0fc34ab6bb592f711407fc2030d08c27582])] u419 (by decide +kernel)
theorem u425 : LongThrough key12 d70 t3 425 :=
  pushLong [(0x4924924924924944924924924924924924924924d349249251289,[0x39fe8bb55472cee5da6da900668ade9cc350dd42db12157]),(0x1b6db4924924924db6db6c92492492492492492496db6db692493,[0x33769102be7617aa6ad2085f99250a92e5810c175aee74f]),(0x103d06484492492533c1e80910924924900927120999e0f4192090,[0x9b1a40451ca006e09719a0aa0602064519ced51349c7ba])] u422 (by decide +kernel)
theorem u428 : LongThrough key12 d70 t3 428 :=
  pushLong [(0x24924ec7624ec76249249249249249249492492492db6d924924924b6db6,[0x261020ea7e4e167383c69cfc8ab8a063604be4185ebc567]),(0x124925b2d92492522902492492492492492492494924492c925b6c9249252,[0x1e92cc820675e64efedada369ae2623abbb56e897114f5b]),(0x246db6dc8924924974929366dbda12492493c924938e24924c9b36ded12492,[0x20f5ad16386872bdfd4644c34f094136578233d29200e39])] u425 (by decide +kernel)
theorem u431 : LongThrough key12 d70 t3 431 :=
  pushLong [(0x924924924924924924924924924924925124924924924a249249,[0x30783ed4ca9b0e3f9e477824f99facab26f36663c46488d]),(0xdb6d80924924924900db00924924924924934924901b602492018,[0x154b03d7bad39e3520ce622845ae12a259e5a3a1e296d93]),(0x924924924924924924924924924c969249249264909249,[0x9084f17903a307ce5bf489b9c72236e81de501fd2bcc0b])] u428 (by decide +kernel)
theorem u434 : LongThrough key12 d70 t3 434 :=
  pushLong [(0x1b6c924949b48242400025b0091213692d8048b49909264,[0x39ca560515f2f7ae68346f889165b243f2b52bc6c6d1d20]),(0x490493092092492493092492c9851261249249249249249264,[0x14bea2d73b2130de5e25c3c1c71ea5aad914ae65ab3f3b8]),(0x4924924924924924924907c3e1249248371b89249240009,[0x1716386fd478bd9d924ef83ee455073cb92add00f69485c])] u431 (by decide +kernel)
theorem u436 : LongThrough key12 d70 t3 436 :=
  pushLong [(0x69a4932124924a2892c984926245184c2d9a4944d249264,[0xe2ec2aa76a8fbfc3313b87369ac5a16a6c410ee32f3253]),(0x924924924925128924924924924924924924a4a5249294,[0x35a63127cbf00863870446d559f63108cd76291c39d5e7a])] u434 (by decide +kernel)
theorem u438 : LongThrough key12 d70 t3 438 :=
  pushLong [(0x14403c2a0aa01422949e820300a481c080c51954b5009060,[0x4767e106f26d1f0b4b34be6c0d48b6b3bd5d2b3a5070ad,0x2bd8fd665e0c813175a9b6c03f942c903f90d81cfba0998,0x11b64193136cc24c393bf491f5209908988ceea748c934b,0x2a633a0e2bdc9f6498aa5e15672726ad6147d5da4286597,0x3ba0765011aec6b0b384f4572476829de1f6457c95385e4,0x13777630a61d5c5ab038e85e35aa660c6f399dab9031747]),(0x4924924a24924924924926412088924c84924a289249324,[0x1bfe4cc182ff9c74954884787872eb759acf8e82f0191ff])] u436 (by decide +kernel)
theorem u441 : LongThrough key12 d70 t3 441 :=
  pushLong [(0x2412410001090a121261304b25965929224b25925b09000,[0x584e60fdbf8b6473229ab9ccd307eee96ceef1959cf79a]),(0x71c8a289349291b90c30924924924944971b902894824924,[0x423c0c4d00a4da97991e303b0faa8f47f84ad3ccba22ee5]),(0x24b245312452459469b0b72c24820a24160924108a241008308,[0x27dae2b6a84841dd7efc14de6ed0cf999bd8092a0a92a3e])] u438 (by decide +kernel)
theorem u442 : LongThrough key12 d70 t3 442 :=
  pushLong [(0x85128944a24924925128944924924924a2492524a424a311,[0x1a6b3c5903f9087e67d93ac11fab5a83167262c879c0be4])] u441 (by decide +kernel)
theorem u443 : LongThrough key12 d70 t3 443 :=
  pushLong [(0x241009102000001a8904124920004927418102d005008821,[0x43c6e3fb772063b366e4fa493f7397fc2f8c32fba7af230,0x8acf3447bfbeaa342dccdcd7ac8a6a41db7dca24817684,0x34007f44fe16197ee1088946574c4bbf8279912677749f2,0x45069c894cf631f454d6b4518e3f420a9600791fb45a7b5,0x8e0ae4a6a557b1fbdef9184e0a2ad6a207c6adda2e0c2b,0xea3b27aea1e1343725e2772529c1aae810558296c69c2,0x4344f2604e6fb036cff6e5b2dd29130e6af3960ed98e7bf,0x451059ce98123d2fef17566296005714936bd45d1982481,0x406da2c2953b4f04af9a690b75380911751993b7edfaab8,0x35b284909a33738990669c8654b2b8dc6e239852b3d0503,0x1ba2d7c24287057e71f8b1fbb4e700924138c8a18190011,0x27c778d4edc2849246fe204f7c42992dbc2d91cdbd698e2])] u442 (by decide +kernel)
theorem u446 : LongThrough key12 d70 t3 446 :=
  pushLong [(0xa69a6920844928926130910984e04904910984c049049208,[0x2f1234ad97abb468f11e9382080eaf24e2ca0385c1b7f94]),(0x1b0012512a92568a08261849261260869264102892820d80,[0xd4397ee550a3ceb12c27c031cf9f064a41ec99b5e5faf1]),(0x12492492492492492492489249249249249449289492492492,[0x3a4a4b209d83f432d3ddbe232eb0a06b97fddd53a3bf084])] u443 (by decide +kernel)
theorem u449 : LongThrough key12 d70 t3 449 :=
  pushLong [(0x1125b6496d97a954964a2509090282050408248249012480090,[0x2f14e6267c46855f8380249104934599ecc5182a174bb23]),(0x8db6dca924924934958dbb092492492492492492496927ac92e,[0x23fc5dda7c1c11dfd68fc68b54cc2b17f4dbcfa223e460b]),(0xd92dc89244a4a44b48dfd81804210600921324109800924,[0x18d77bffb8afa4450e71aa4f58794eaa1f44ce5adf024df])] u446 (by decide +kernel)
theorem u452 : LongThrough key12 d70 t3 452 :=
  pushLong [(0x81c819a85152aa351195bb206c8492058adb21248802c128,[0x20881cf69699b496fe33e6a05d6eda12b7d217858a20130]),(0x1089088800924924949e4f0180c52240012190c924924100,[0x977a0ed184cff9fb3b1e0a9c03661974536c1ad26c7fe4]),(0x9249249249249249249249249249249249249249249276,[0x2bc172f7c92e32d375ad2bedf46daa4c4792553a3ab58c6])] u449 (by decide +kernel)
theorem u455 : LongThrough key12 d70 t3 455 :=
  pushLong [(0x36d80c96d92db7dbe036c4ed891f7c00df6df6f86fb0000,[0xe0a0968f6ed3407f3e09ca0feaea6bc110bb8c25b79e0e]),(0x249249249249249249249249249249249249249249249,[0x2488e695dd3cd53ba3e7cf1a7aa5f9df793e7aad2598542]),(0x24924924c249309249249249489249249052249249241,[0x4e2da324813933d4bab47ea20d0a445f5e0cd78d01b9891])] u452 (by decide +kernel)
theorem u458 : LongThrough key12 d70 t3 458 :=
  pushLong [(0x28924924a24924924924924932124928924c84924a249,[0x1b07370ba5c756619f07c25d4d05f7be85de630e49da2a7]),(0x4924b25105120b449048209851240249063241209248,[0x454063d3779c793d6fa548b01124e6e668651c1459802c5]),(0x4924924924928944924924925124924925126224a249,[0x48e50aa4272e028a48edb35a3c95bc70265eb05a8f6547c])] u455 (by decide +kernel)
theorem dense : ∀ m : ℕ, 7 ≤ m → m ≤ 10 → Finished m 0 := finishHigh k70 c3 u458

end
end Twelve20

namespace Twelve20
open Finset

-- The requested family of representatives may contain every admissible
-- input in this interval. Each such input then uses the identity permutation.
private theorem cover (V D W : Family → Prop)
    (done : ∀ G : Family, V G → D G → W G → Good G) :
    ∃ T : Finset Family, (∀ F ∈ T, V F ∧ D F) ∧
      (∀ F ∈ T, Good F) ∧ (∀ G : Family, V G → D G → W G →
        ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding)) := by
  classical
  refine ⟨univ.filter (fun F => V F ∧ D F ∧ W F), ?_, ?_, ?_⟩
  · intro F hf
    obtain ⟨_,v,d,_⟩ := mem_filter.mp hf
    exact ⟨v,d⟩
  · intro F hf
    obtain ⟨_,v,d,w⟩ := mem_filter.mp hf
    exact done F v d w
  · intro G v d w
    refine ⟨G, mem_filter.mpr ⟨mem_univ _,v,d,w⟩, Equiv.refl _, ?_⟩
    have map_identity : Finset.map (Equiv.refl (Fin 13)).toEmbedding = (id : Edge → Edge) := by
      funext t
      exact Finset.map_refl
    rw [map_identity, Finset.image_id]

-- The final 64 bits cannot affect the support and edge count beyond
-- the two boundary values of the interval.
private theorem keyBounds (s m t : ℕ) (few : 5 ≤ m) (many : m ≤ 10)
    (lo : 3493355288278943020665 ≤ (s * 16 + m) * 2^64 + t % (2^64))
    (hi : (s * 16 + m) * 2^64 + t % (2^64) < 3726245640830872555376) :
    s = 12 := by
  have tail := Nat.mod_lt t (show 0 < 2^64 by decide)
  rw [show (2 : ℕ)^64 = 18446744073709551616 by decide] at tail lo hi
  omega

private theorem levels (m q : ℕ) (lo : 5 ≤ m) (hi : m ≤ 10)
    (shape : q = 0 ∨ (q = 1 ∧ m ≤ 7) ∨ (q = 2 ∧ m ≤ 6)) : Finished m q := by
  rcases shape with rfl|⟨rfl,small⟩|⟨rfl,small⟩
  · have cases0 : m = 5 ∨ m = 6 ∨ 7 ≤ m := by omega
    rcases cases0 with rfl|rfl|big
    · exact done50
    · exact done60
    · exact dense m big hi
  · have cases1 : m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases cases1 with rfl|rfl|rfl
    · exact done51
    · exact done61
    · exact done71
  · have cases2 : m = 5 ∨ m = 6 := by omega
    rcases cases2 with rfl|rfl
    · exact done52
    · exact done62

end Twelve20
open Finset Twelve20

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1.H4 := by
  apply Twelve20.cover
  intro G valid denseG witness
  obtain ⟨x,hx,_,lo,hi⟩ := witness
  have n := card_erase_add_one hx.1
  have loG := denseG.1
  have hiG := denseG.2.1
  have mn : 5 ≤ (G.erase x).card := by omega
  have mx : (G.erase x).card ≤ 10 := by omega
  have support := keyBounds _ _ _ mn mx lo hi
  obtain ⟨sizes,shape⟩ := reshape G x hx.1 hx.2.1 valid.1 valid.2.2 mn
  exact outer G x hx.1 valid.2.1 denseG.2.2 support sizes (levels _ _ mn mx shape)
