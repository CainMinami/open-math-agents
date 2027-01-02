import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
import Mathlib.Data.List.Enum
import Mathlib.Data.List.Sort

-- Step Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H2: hypothesis H2 (AtMaximum 6) of reduction Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1
-- Credit: @vcheckk, @bigdegenenergy
-- Proof overview: Combine 7-colorability of QuadFrame large blocks (E19QuadSeven.colorLarge)
-- and minimum-phi 7-color absorption rdeg <= 5 (E19H3Absorb7.rdeg_le_five) with a direct
-- pigeonhole closure: under max pairDegree <= 6, every tight vertex (rdeg = 5) has
-- td v + ac v <= 3, so no residual edge can connect two tight vertices (contradicting no_add_gt).
-- Hence the tight set is independent, giving CanAbsorb M and contradicting QuadCore.noAbsorption.

open private Point Block Space pairs large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55f2b0004962688030e0ff0ba1423e88744c7f55/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @bigdegenenergy (PR #335158)
namespace E19QuadSeven
open Finset
open scoped Classical
private abbrev Point := Fin 12
private def encode12 (A : Finset (Fin 12)) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

private def decode12 (mask : Nat) : Finset (Fin 12) :=
  univ.filter (fun i => mask.testBit i.val)

private def count12 (mask : Nat) : Nat := mask.bitIndices.length

private theorem testBit_encode12_nat (A : Finset (Fin 12)) (j : Nat) :
    (encode12 A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    rw [show encode12 (insert a A) = 2 ^ a.val ||| encode12 A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

private theorem testBit_encode12 (A : Finset (Fin 12)) (i : Fin 12) :
    (encode12 A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode12_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

private theorem decode12_encode12 (A : Finset (Fin 12)) : decode12 (encode12 A) = A := by
  ext i; simp [decode12, testBit_encode12]

private theorem encode12_injective : Function.Injective encode12 := by
  intro A B eq; simpa only [decode12_encode12] using congrArg decode12 eq

private theorem encode12_decode12 {mask : Nat} (lt : mask < 4096) : encode12 (decode12 mask) = mask := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr; rw [testBit_encode12_nat]
  by_cases hj : j < 12
  · constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
    · intro hb; exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ j)))
    rw [h]; simp only [Bool.false_eq_true, iff_false, not_exists]
    rintro i ⟨_, he⟩; have := i.isLt; omega

private theorem encode12_inter (A B : Finset (Fin 12)) : encode12 (A ∩ B) = encode12 A &&& encode12 B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_encode12_nat, testBit_encode12_nat, testBit_encode12_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩

private theorem count12_encode12 (A : Finset (Fin 12)) : count12 (encode12 A) = A.card := by
  have eq : (encode12 A).bitIndices.toFinset = A.image Fin.val := by
    ext j; simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode12_nat, mem_image]
  have h := congrArg Finset.card eq
  simpa only [count12, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

private theorem encode12_eq_zero (A : Finset (Fin 12)) : encode12 A = 0 ↔ A = ∅ := by
  have zero : encode12 (∅ : Finset (Fin 12)) = 0 := rfl
  rw [← zero, encode12_injective.eq_iff]

private theorem inter12_nonzero_iff (A B : Finset (Fin 12)) :
    (encode12 A &&& encode12 B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode12_inter, ne_eq, encode12_eq_zero, nonempty_iff_ne_empty]

private theorem encode12_pair (i j : Fin 12) (hne : i ≠ j) : encode12 {i, j} = 2 ^ i.val ||| 2 ^ j.val := by
  simp [encode12, fold_insert, hne]

private theorem pair12_mask_iff (A : Finset (Fin 12)) :
    A.card = 2 ↔ ∃ i j : Fin 12, i < j ∧ encode12 A = 2 ^ i.val ||| 2 ^ j.val := by
  constructor
  · intro h; obtain ⟨i, j, hn, rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo | hi
    · exact ⟨i, j, lo, encode12_pair i j hn⟩
    · exact ⟨j, i, hi, (encode12_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i, j, lo, e⟩
    have eq : A = {i, j} := encode12_injective (e.trans (encode12_pair i j (ne_of_lt lo)).symm)
    rw [eq, card_pair (ne_of_lt lo)]

private def clearBit (x : Nat) : Nat := x &&& (x - 1)

private theorem count12_clear (x : Nat) : count12 (clearBit x) = count12 x - 1 := by
  induction x using Nat.binaryRec with
  | zero => simp [count12, clearBit]
  | bit b x ih =>
    cases b
    · by_cases h : x = 0
      · subst x; simp [count12, clearBit]
      have pred : Nat.bit false x - 1 = Nat.bit true (x - 1) := by change 2 * x - 1 = 2 * (x - 1) + 1; omega
      have eq : clearBit (Nat.bit false x) = Nat.bit false (clearBit x) := by
        simp only [clearBit, pred, Nat.land_bit, Bool.false_and]
      simpa only [eq, count12, Nat.bitIndices_bit_false, List.length_map] using ih
    · have pred : Nat.bit true x - 1 = Nat.bit false x := by change 2 * x + 1 - 1 = 2 * x; omega
      have eq : clearBit (Nat.bit true x) = Nat.bit false x := by
        simp only [clearBit, pred, Nat.land_bit, Bool.true_and, Nat.and_self]
      rw [eq]; simp only [count12, Nat.bitIndices_bit_true, Nat.bitIndices_bit_false,
        List.length_cons, List.length_map, Nat.add_sub_cancel]

private theorem count12_zero_iff (x : Nat) : count12 x = 0 ↔ x = 0 := by
  constructor
  · intro h; have empty : x.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices x
    simpa only [empty, List.map_nil, List.sum_nil] using s.symm
  · rintro rfl; simp [count12]

private theorem clearBit_zero_iff (x : Nat) : (clearBit x == 0) = true ↔ count12 x ≤ 1 := by
  rw [beq_iff_eq, ← count12_zero_iff, count12_clear]; omega

private def stateOf12 (blocks : List Nat) : Finset (Finset (Fin 12)) :=
  blocks.toFinset.image decode12
private theorem encode12_lt (A : Finset (Fin 12)) : encode12 A < 4096 := by
  change encode12 A < 2 ^ 12
  induction A using Finset.induction_on with
  | empty => decide
  | @insert x A hx ih =>
    rw [show encode12 (insert x A) = 2 ^ x.val ||| encode12 A from fold_insert hx]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) x.isLt) ih




private def checkDisjoint : List Nat → Nat → Bool
  | [], _ => true
  | a :: as, u => (a &&& u == 0) && checkDisjoint as (a ||| u)

private def Packing (xs : List Nat) (k : Nat) : Prop :=
  ∃ gs : List (List Nat), gs.length ≤ k ∧ gs.flatten.Perm xs ∧
    ∀ g ∈ gs, g.Pairwise (fun a b => a &&& b = 0)

private theorem disjoint_of_check (ms : List Nat) (acc : Nat)
    (h : checkDisjoint ms acc = true) :
    (∀ m ∈ ms, m &&& acc = 0) ∧ ms.Pairwise (fun a b => a &&& b = 0) := by
  induction ms generalizing acc with
  | nil => simp
  | cons m ms ih =>
    simp only [checkDisjoint, Bool.and_eq_true, beq_iff_eq] at h
    have hs := ih _ h.2
    have hsplit (n : Nat) (hn : n ∈ ms) : n &&& m = 0 ∧ n &&& acc = 0 := by
      have hh := hs.1 n hn
      rw [Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at hh
      exact hh
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun n hn => (Nat.and_comm m n).trans (hsplit n hn).1, hs.2⟩⟩
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact h.1
    · exact (hsplit n hn).2

private theorem pairwise_symmetric_mem {xs : List Nat}
    (h : xs.Pairwise (fun a b => a &&& b = 0)) {a b : Nat}
    (ha : a ∈ xs) (hb : b ∈ xs) (hab : a ≠ b) : a &&& b = 0 := by
  induction xs with
  | nil => simp at ha
  | cons c cs ih =>
    obtain ⟨hc, hs⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with eq | ha
    · subst a
      rcases List.mem_cons.mp hb with eq | hb
      · exact (hab eq.symm).elim
      · exact hc _ hb
    · rcases List.mem_cons.mp hb with eq | hb
      · subst b
        exact (Nat.and_comm _ _).trans (hc _ ha)
      · exact ih hs ha hb

private theorem packing_exists_function {xs : List Nat} {k : Nat} (h : Packing xs k) (hk0 : 0 < k) :
    ∃ col : Nat → Fin k, (∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → a &&& b ≠ 0 → col a ≠ col b) := by
  obtain ⟨gs, hk, hp, hd⟩ := h
  have hw (a : Nat) (ha : a ∈ xs) : ∃ i : Fin gs.length, a ∈ gs.get i := by
    have ha' : a ∈ gs.flatten := hp.mem_iff.mpr ha
    obtain ⟨g, hg, hag⟩ := List.mem_flatten.mp ha'
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hg
    exact ⟨i, hi ▸ hag⟩
  let col (a : Nat) : Fin k :=
    if ha : a ∈ xs then ⟨(hw a ha).choose.val, (hw a ha).choose.isLt.trans_le hk⟩
    else ⟨0, by omega⟩
  refine ⟨col, ?_⟩
  intro a ha b hb hab hmeet he
  have he' : (hw a ha).choose = (hw b hb).choose := by
    apply Fin.ext
    simpa [col, ha, hb] using congrArg Fin.val he
  let i := (hw a ha).choose
  have ha' : a ∈ gs.get i := (hw a ha).choose_spec
  have hb' : b ∈ gs.get i := by
    dsimp only [i]; rw [he']; exact (hw b hb).choose_spec
  have hrel := hd (gs.get i) (List.get_mem _ _)
  exact hmeet (pairwise_symmetric_mem hrel ha' hb' hab)

private theorem lex_append {x y : List Nat} (hlen : x.length = y.length)
    (h : List.Lex (· < ·) x y) (a b : List Nat) :
    List.Lex (· < ·) (x ++ a) (y ++ b) := by
  induction h with
  | nil => simp at hlen
  | cons _ ih => exact .cons (ih (by simpa using hlen))
  | rel h => exact .rel h

private def move (e : Point ≃ Point) (m : Nat) : Nat :=
  encode12 ((decode12 m).map e.toEmbedding)

private theorem decode_move (e : Point ≃ Point) (m : Nat) :
    decode12 (move e m) = (decode12 m).map e.toEmbedding :=
  decode12_encode12 _

private theorem move_bound (e : Point ≃ Point) (m : Nat) : move e m < 4096 :=
  encode12_lt _

private theorem move_size (e : Point ≃ Point) {m : Nat} (hm : m < 4096) :
    count12 (move e m) = count12 m := by
  have h := count12_encode12 (decode12 m)
  rw [encode12_decode12 hm] at h
  rw [move, count12_encode12, card_map, h]

private theorem move_comp (e f : Point ≃ Point) (m : Nat) :
    move f (move e m) = move (e.trans f) m := by
  unfold move
  rw [decode12_encode12, map_map]
  rfl

private def sameRows (p : List Nat) : Nat :=
  p.foldr (fun b eq => eq &&& (2047 ^^^ (b ^^^ (b >>> 1)))) 2047

private def badRows (eq c : Nat) : Nat := eq &&& c &&& (2047 ^^^ (c >>> 1))

private theorem sameRows_bit (p : List Nat) (j : Nat) :
    (sameRows p).testBit j = true ↔
      j < 11 ∧ ∀ a ∈ p, a.testBit j = a.testBit (j+1) := by
  induction p with
  | nil =>
    change (2^11-1).testBit j = true ↔ _
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    simp
  | cons a as ih =>
    change (sameRows as &&& (2047 ^^^ (a ^^^ (a >>> 1)))).testBit j = true ↔ _
    simp only [Nat.testBit_and, Bool.and_eq_true, ih, Nat.testBit_xor,
      Nat.testBit_shiftRight, Nat.add_comm 1 j, List.mem_cons]
    constructor
    · rintro ⟨⟨hj, ht⟩, he⟩
      rw [show (2047 : Nat) = 2^11-1 by decide, Nat.testBit_two_pow_sub_one,
        decide_eq_true hj] at he
      refine ⟨hj, fun b hb => ?_⟩
      rcases hb with rfl | hb
      · cases ha : b.testBit j <;> cases hb : b.testBit (j+1) <;> simp_all
      · exact ht _ hb
    · rintro ⟨hj, ht⟩
      refine ⟨⟨hj, fun b hb => ht b (Or.inr hb)⟩, ?_⟩
      rw [show (2047 : Nat) = 2^11-1 by decide, Nat.testBit_two_pow_sub_one,
        decide_eq_true hj, ht a (Or.inl rfl)]
      simp

private theorem encode_sum (A : Block) : encode12 A = ∑ i ∈ A, 2^i.val := by
  have he : (encode12 A).bitIndices.toFinset = A.image Fin.val := by
    ext j
    simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode12_nat, mem_image]
  rw [← Finset.sum_image (f := fun j : Nat => 2^j)
    (fun _ _ _ _ he => Fin.val_injective he), ← he]
  rw [List.sum_toFinset _ Nat.bitIndices_nodup]
  exact (Nat.sum_map_two_pow_bitIndices _).symm

private theorem move_swap_fixed (m : Nat) (hm : m < 4096) (i j : Point)
    (he : m.testBit i.val = m.testBit j.val) : move (Equiv.swap i j) m = m := by
  have hset : (decode12 m).map (Equiv.swap i j).toEmbedding = decode12 m := by
    ext v
    rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
    simp only [decode12, mem_filter, mem_univ, true_and]
    by_cases hi : v = i
    · subst v; simp [he]
    · by_cases hj : v = j
      · subst v; simp [hi, he]
      · simp [hi, hj]
  rw [move, hset, encode12_decode12 hm]

private theorem move_swap_increase (m : Nat) (hm : m < 4096) (i j : Point) (hij : i < j)
    (hi : m.testBit i.val = true) (hj : m.testBit j.val = false) :
    m < move (Equiv.swap i j) m := by
  let S := decode12 m
  have hi' : i ∈ S := mem_filter.mpr ⟨mem_univ _, hi⟩
  have hj' : j ∉ S := by simp [S, decode12, hj]
  have hS : insert i (S.erase i) = S := insert_erase hi'
  have hf : (S.erase i).map (Equiv.swap i j).toEmbedding = S.erase i := by
    ext v
    rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
    by_cases hvi : v = i
    · subst v; simp [hj']
    · by_cases hvj : v = j
      · subst v; simp [hvi, hj']
      · simp [hvi, hvj]
  have hswap : S.map (Equiv.swap i j).toEmbedding = insert j (S.erase i) := by
    rw [← hS, Finset.map_insert, Equiv.coe_toEmbedding, Equiv.swap_apply_left]
    rw [hS, hf]
  nth_rw 1 [← encode12_decode12 hm]
  change encode12 S < encode12 (S.map (Equiv.swap i j).toEmbedding)
  rw [hswap, encode_sum S, encode_sum (insert j (S.erase i)),
    Finset.sum_insert (fun hjS => hj' (mem_erase.mp hjS).2)]
  have hlhs : (∑ v ∈ S, 2^v.val) = 2^i.val + ∑ v ∈ S.erase i, 2^v.val := by
    have hsum := Finset.sum_insert (f := fun v : Point => 2^v.val) (Finset.notMem_erase i S)
    rwa [hS] at hsum
  rw [hlhs]
  exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (show 1 < (2 : Nat) by decide) hij) _


private def RowMax (cs : List Nat) : Prop :=
  ∀ e : Equiv.Perm Point, ¬ List.Lex (· < ·) cs (cs.map (move e))

private theorem rowMax_prefix (cs tail : List Nat) (h : RowMax (cs ++ tail)) : RowMax cs := by
  intro e ht
  apply h e
  rw [List.map_append]
  exact lex_append (by simp) ht _ _

private theorem exists_rowMax (xs : List Nat) :
    ∃ e : Equiv.Perm Point, RowMax (xs.map (move e)) := by
  obtain ⟨e, _, he⟩ := exists_max_image (univ : Finset (Equiv.Perm Point))
    (fun e => xs.map (move e)) ⟨Equiv.refl _, mem_univ _⟩
  refine ⟨e, fun f hf => ?_⟩
  have hm := he (e.trans f) (mem_univ _)
  rw [List.map_map, show (move f ∘ move e) = move (e.trans f) by funext a; exact move_comp e f a] at hf
  exact (not_lt_of_ge hm) hf

private theorem badRows_zero {p : List Nat} {c : Nat}
    (h : RowMax (p ++ [c])) (hp : ∀ a ∈ p ++ [c], a < 4096) :
    badRows (sameRows p) c = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show (0 : Nat).testBit j = false from Nat.zero_testBit _]
  apply Bool.eq_false_iff.mpr
  intro hbits
  rw [badRows, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_shiftRight, Nat.add_comm 1 j] at hbits
  have hparts := (Bool.and_eq_true _ _).mp hbits
  have hflip := hparts.2
  have hparts' := (Bool.and_eq_true _ _).mp hparts.1
  obtain ⟨hj, hpre⟩ := (sameRows_bit p j).mp hparts'.1
  have hc := hparts'.2
  rw [show (2047 : Nat) = 2^11-1 by decide, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj] at hflip
  have hc' : c.testBit (j+1) = false := by cases he : c.testBit (j+1) <;> simp_all
  let x : Point := ⟨j, by omega⟩
  let y : Point := ⟨j+1, by omega⟩
  let e := Equiv.swap x y
  have he : p.map (move e) = p :=
    (List.map_congr_left (fun a ha =>
      move_swap_fixed a (hp _ (List.mem_append_left _ ha)) x y (hpre a ha))).trans (List.map_id _)
  have hb : c < 4096 := hp c (by simp)
  have hlt : c < move e c := move_swap_increase c hb x y (by change j < j+1; omega) hc hc'
  apply h e
  simp only [List.map_append, List.map_cons, List.map_nil, he]
  exact List.Lex.append_left _ (List.Lex.rel hlt) p

private def pop (m : Nat) : Nat :=
  let s := m - ((m >>> 1) &&& 1365)
  let t := (s &&& 819) + ((s >>> 2) &&& 819)
  let u := (t + (t >>> 4)) &&& 3855
  (u + (u >>> 8)) &&& 31

private def pool : List Nat :=
  (List.range 4096).filter fun a => pop a == 3 || pop a == 4

private def canMeet (roles : Nat × Nat) (a b : Nat) : Bool :=
  let z := a &&& b
  clearBit z == 0 && (roles.1 == 0 || roles.2 == 0 || roles.1 == roles.2 || z != 0)

private def localDegree (pre : List (Nat × Nat)) (a : Nat) : Nat :=
  (pre.filter fun b => a &&& b.2 != 0).length

private def quadCount (pre : List (Nat × Nat)) : Nat :=
  (pre.filter fun b => pop b.2 == 4).length

private def allowed (m r role : Nat) (pre : List (Nat × Nat)) (b : Nat) : Bool :=
  badRows (sameRows (pre.map Prod.snd)) b == 0 &&
  decide (2*m + 3*(quadCount pre + if pop b == 4 then 1 else 0) ≤ 30) &&
  decide (7 ≤ localDegree pre b + r) &&
  pre.all (fun a => canMeet (a.1,role) a.2 b &&
    decide (8 ≤ localDegree pre a.2 + r + if a.2 &&& b != 0 then 1 else 0))

private def completed (m : Nat) (ps : List (Nat × Nat)) : Bool :=
  if quadCount ps == 0 then decide (2*m + 5 ≤ 30) else true

private def goodPack (cs : List Nat) (gs : List (List Nat)) : Bool :=
  decide (gs.length ≤ 7) && gs.flatten.isPerm cs &&
  gs.all (fun g => checkDisjoint g 0)

private def tryPaint (rs : List Nat) (gs : List (List Nat)) (out : List (List Nat))
    (goal : List Nat) (rec : List (List Nat) → Bool) (a : Nat) : Bool :=
  match gs with
  | [] => decide (out.length < 7) && rec ([a] :: out)
  | g :: gs =>
    (g.all (fun b => b &&& a == 0) && rec (out ++ (a :: g) :: gs)) ||
      tryPaint rs gs (out ++ [g]) goal rec a

private def paint (goal : List Nat) : List Nat → List (List Nat) → Bool
  | [], gs => goodPack goal gs
  | a :: as, gs => tryPaint as gs [] goal (paint goal as) a


private def pointsMask : List Nat := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
private def fullMask : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

private def pointMask (i : Nat) : Nat := pointsMask[i]?.getD 0

private def poolMask : Nat := 0x100000000000000000000000000000001000000000000000100000001000101170000000000000000000000000000000100000000000000010000000100010117000000000000000100000001000101170000000100010117000101170117177e0000000000000000000000000000000100000000000000010000000100010117000000000000000100000001000101170000000100010117000101170117177e000000000000000100000001000101170000000100010117000101170117177e0000000100010117000101170117177e000101170117177e0117177e177e7ee80000000000000000000000000000000100000000000000010000000100010117000000000000000100000001000101170000000100010117000101170117177e000000000000000100000001000101170000000100010117000101170117177e0000000100010117000101170117177e000101170117177e0117177e177e7ee8000000000000000100000001000101170000000100010117000101170117177e0000000100010117000101170117177e000101170117177e0117177e177e7ee80000000100010117000101170117177e000101170117177e0117177e177e7ee8000101170117177e0117177e177e7ee80117177e177e7ee8177e7ee87ee8e880

private def meetsMask (a : Nat) : Nat :=
  a.bitIndices.foldr (fun i acc => pointMask i ||| acc) 0

private def incompatibleMask (a : Nat) : Nat :=
  a.bitIndices.foldr (fun i acc => acc |||
    (pointMask i &&& ((a >>> (i+1)) <<< (i+1)).bitIndices.foldr
      (fun j acc => pointMask j ||| acc) 0)) 0

private def rowsMask (eq : Nat) : Nat :=
  eq.bitIndices.foldr (fun i acc => acc |||
    (pointMask i &&& (fullMask ^^^ pointMask (i+1)))) 0

private def mustMeet (_m r role : Nat) (pre : List (Nat × Nat)) (a : Nat × Nat) : Bool :=
  (a.1 != 0 && role != 0 && a.1 != role) ||
    decide (localDegree pre a.2 + r < 8)

private def shortlistMask (m r role : Nat) (pre : List (Nat × Nat)) : Nat :=
  pre.foldr (fun a acc =>
    let acc := acc &&& (fullMask ^^^ incompatibleMask a.2)
    if mustMeet m r role pre a then acc &&& meetsMask a.2 else acc)
    (poolMask &&& (fullMask ^^^ rowsMask (sameRows (pre.map Prod.snd))))

private def bitList : Nat → Nat → Nat → List Nat
  | 0, b, offset => if b.testBit 0 then [offset] else []
  | k+1, b, offset =>
    if b == 0 then [] else
    let s := 2^k
    bitList k (b &&& ((1 <<< s)-1)) offset ++ bitList k (b >>> s) (offset+s)

private def orderClass (r : Nat) : Nat := if 16 < r then 17 else r

private def orderCandidate (role : Nat) (pre : List (Nat × Nat)) (b : Nat) : Bool :=
  pre.all fun a => orderClass a.1 != orderClass role || decide (b ≤ a.2)

private def scan (m : Nat) : List Nat → List (Nat × Nat) → Bool
  | [], pre => !completed m pre || paint (pre.map Prod.snd) (pre.map Prod.snd) []
  | role :: tail, pre =>
    (bitList 12 (shortlistMask m tail.length role pre) 0).all fun b => !(allowed m tail.length role pre b && orderCandidate role pre b) ||
      scan m tail (pre ++ [(role,b)])

private theorem bitList_complete {k b offset i : Nat} (hi : i < 2^k)
    (hb : b.testBit i = true) : offset + i ∈ bitList k b offset := by
  induction k generalizing b offset i with
  | zero =>
    have : i = 0 := by simp at hi; omega
    subst i
    simp [bitList, hb]
  | succ k ih =>
    have hn : b ≠ 0 := by rintro rfl; simp at hb
    simp only [bitList, beq_iff_eq, if_neg hn, List.mem_append]
    by_cases h : i < 2^k
    · left
      apply ih h
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_and, Nat.testBit_two_pow_sub_one, hb, decide_eq_true h]
      rfl
    · right
      have he : offset + i = (offset + 2^k) + (i - 2^k) := by omega
      rw [he]
      apply ih (by rw [pow_succ] at hi; omega)
      rw [Nat.testBit_shiftRight, Nat.add_comm (2^k), Nat.sub_add_cancel (Nat.le_of_not_gt h)]
      exact hb

private theorem fullMask_eq : fullMask = 2^4096 - 1 := by
  have h : fullMask = (1 <<< 4096) - 1 := by decide +kernel
  rw [h, Nat.shiftLeft_eq, one_mul]

private theorem paint_sound {cs rs : List Nat} {gs : List (List Nat)}
    (h : paint cs rs gs = true) : Packing cs 7 := by
  induction rs generalizing gs with
  | nil =>
    simp only [paint, goodPack, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at h
    exact ⟨gs, h.1.1, h.1.2, fun g hg => (disjoint_of_check g 0 (List.all_eq_true.mp h.2 _ hg)).2⟩
  | cons a as ih =>
    have aux (xs out : List (List Nat)) (h : tryPaint as xs out cs (paint cs as) a = true) :
        Packing cs 7 := by
      induction xs generalizing out with
      | nil =>
        exact ih ((Bool.and_eq_true_iff.mp h).2)
      | cons g gs hg =>
        change (_ && _ || _) = true at h
        rcases Bool.or_eq_true_iff.mp h with h | h
        · exact ih ((Bool.and_eq_true_iff.mp h).2)
        · exact hg _ h
    exact aux gs [] h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk0 :
    (    (List.range 4096).all (fun a => pop a == count12 a) = true) ∧
    (    (List.range 12).all (fun i => (List.range 4096).all
      (fun b => (pointMask i).testBit b == b.testBit i)) = true) ∧
    (    (List.range 4096).all (fun b =>
      poolMask.testBit b == (pop b == 3 || pop b == 4)) = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

private theorem finite_pop :     (List.range 4096).all (fun a => pop a == count12 a) = true := grpChk0.1
private theorem pointMask_checked :     (List.range 12).all (fun i => (List.range 4096).all
      (fun b => (pointMask i).testBit b == b.testBit i)) = true := grpChk0.2.1
private theorem poolMask_checked :     (List.range 4096).all (fun b =>
      poolMask.testBit b == (pop b == 3 || pop b == 4)) = true := grpChk0.2.2
private theorem pop_eq {a : Nat} (ha : a < 4096) : pop a = count12 a :=
  beq_iff_eq.mp (List.all_eq_true.mp finite_pop a (List.mem_range.mpr ha))

private theorem pointMask_bit {i b : Nat} (hi : i < 12) (hb : b < 4096) :
    (pointMask i).testBit b = b.testBit i :=
  beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp pointMask_checked i (List.mem_range.mpr hi)) b (List.mem_range.mpr hb))

private theorem meetsMask_bit {a b : Nat} (ha : a < 4096) (hb : b < 4096)
    (h : a &&& b ≠ 0) : (meetsMask a).testBit b = true := by
  have h0 : ∃ i, (a &&& b).testBit i = true := by
    by_contra! hn
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    simpa using hn i
  obtain ⟨i, hi⟩ := h0
  obtain ⟨hai, hbi⟩ := Bool.and_eq_true_iff.mp (by rwa [Nat.testBit_and] at hi)
  have hilt : i < 12 := by
    by_contra! hh
    have hlt := ha.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
    rw [Nat.testBit_lt_two_pow hlt] at hai
    exact Bool.noConfusion hai
  have step (xs : List Nat) (hm : i ∈ xs) :
      (xs.foldr (fun j acc => pointMask j ||| acc) 0).testBit b = true := by
    induction xs with
    | nil => exact (List.not_mem_nil hm).elim
    | cons j js ih =>
      simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true_iff]
      rcases List.mem_cons.mp hm with rfl | hx
      · exact Or.inl ((pointMask_bit hilt hb).trans hbi)
      · exact Or.inr (ih hx)
  exact step _ (Nat.mem_bitIndices.mpr hai)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
private theorem shortlist_complete {m r role : Nat} {pre : List (Nat × Nat)} {b : Nat}
    (hb : b ∈ pool) (h : allowed m r role pre b = true)
    (hp : ∀ a ∈ pre, a.2 < 4096) :
    b ∈ bitList 12 (shortlistMask m r role pre) 0 := by
  have hbl := List.mem_range.mp (List.mem_filter.mp hb).1
  have hmem := List.mem_filter.mp hb
  have hp0 := beq_iff_eq.mp (List.all_eq_true.mp poolMask_checked b hmem.1)
  have hpool : poolMask.testBit b = true := hp0.trans hmem.2
  suffices ht : 0 + b ∈ bitList 12 (shortlistMask m r role pre) 0 by simpa only [zero_add] using ht
  apply bitList_complete (k := 12) hbl
  unfold allowed at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  have hrow := h.1.1.1
  have hpair := h.2
  have hon : fullMask.testBit b = true := by
    rw [fullMask_eq, Nat.testBit_two_pow_sub_one, decide_eq_true hbl]
  have hl (xs : List Nat) (hxs : ∀ i ∈ xs, i < 12) :
      (xs.foldr (fun i acc => pointMask i ||| acc) 0).testBit b = true →
        ∃ i ∈ xs, b.testBit i = true := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true_iff]
      rintro (hh | hh)
      · exact ⟨i, by simp, (pointMask_bit (hxs i (by simp)) hbl).symm.trans hh⟩
      · obtain ⟨j,hj,hb⟩ := ih (fun j hj => hxs j (by simp [hj])) hh
        exact ⟨j,by simp [hj],hb⟩
  have hf (xs : List Nat) (f : Nat → Nat) :
      (xs.foldr (fun i acc => acc ||| f i) 0).testBit b = true → ∃ i ∈ xs, (f i).testBit b = true := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true_iff]
      rintro (hh | hh)
      · obtain ⟨j,hj,hb⟩ := ih hh
        exact ⟨j,by simp [hj],hb⟩
      · exact ⟨i,by simp,hh⟩
  have hmask (a : Nat × Nat) (ha : a ∈ pre) : (incompatibleMask a.2).testBit b = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨i, hi, hit⟩ := hf _ _ ht
    have haib := Nat.mem_bitIndices.mp hi
    have hilt : i < 12 := by
      by_contra! hh
      rw [Nat.testBit_lt_two_pow ((hp a ha).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) hh))] at haib
      exact Bool.noConfusion haib
    simp only [Nat.testBit_and, Bool.and_eq_true] at hit
    have hbit (j : Nat) (hj : j ∈ ((a.2 >>> (i+1)) <<< (i+1)).bitIndices) :
        i < j ∧ a.2.testBit j = true := by
      have ht := Nat.mem_bitIndices.mp hj
      rw [Nat.testBit_shiftLeft] at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      rw [Nat.testBit_shiftRight, Nat.add_comm (i+1), Nat.sub_add_cancel ht.1] at ht
      exact ⟨by omega, ht.2⟩
    have hjlt (j : Nat) (hj : j ∈ ((a.2 >>> (i+1)) <<< (i+1)).bitIndices) : j < 12 := by
      have ht := (hbit j hj).2
      by_contra! hh
      rw [Nat.testBit_lt_two_pow ((hp a ha).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) hh))] at ht
      exact Bool.noConfusion ht
    obtain ⟨j,hj,hbj⟩ := hl _ hjlt hit.2
    have hbi := (pointMask_bit hilt hbl).symm.trans hit.1
    have hI : i ∈ (a.2 &&& b).bitIndices := Nat.mem_bitIndices.mpr (by simp [Nat.testBit_and, haib, hbi])
    have hJ : j ∈ (a.2 &&& b).bitIndices := Nat.mem_bitIndices.mpr (by simp [Nat.testBit_and, (hbit j hj).2, hbj])
    have hcard : 2 ≤ count12 (a.2 &&& b) := by
      have h := Finset.card_le_card (show ({i,j} : Finset Nat) ⊆ (a.2 &&& b).bitIndices.toFinset by
        intro k hk; rcases mem_insert.mp hk with rfl | hk
        · exact List.mem_toFinset.mpr hI
        · obtain rfl := mem_singleton.mp hk; exact List.mem_toFinset.mpr hJ)
      simpa [card_pair (ne_of_lt (hbit j hj).1), count12, List.card_toFinset,
        List.dedup_eq_self.mpr Nat.bitIndices_nodup] using h
    have hp' := (Bool.and_eq_true_iff.mp (hpair a ha).1).1
    have := (clearBit_zero_iff _).mp hp'
    omega
  have hr : (rowsMask (sameRows (pre.map Prod.snd))).testBit b = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨i, hi, hit⟩ := hf _ _ ht
    have hsi := Nat.mem_bitIndices.mp hi
    have hi11 := ((sameRows_bit _ _).mp hsi).1
    simp only [Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, hon,
      pointMask_bit (show i < 12 by omega) hbl,
      pointMask_bit (show i+1 < 12 by omega) hbl] at hit
    have hb0 : b.testBit (i+1) = false := by
      have ht' := hit.2
      cases he : b.testBit (i+1)
      · rfl
      · rw [he] at ht'
        exact Bool.noConfusion ht'
    have hcap : (2047 : Nat).testBit i = true := by
      rw [show (2047 : Nat) = 2^11-1 by decide, Nat.testBit_two_pow_sub_one, decide_eq_true hi11]
    have hbad : (badRows (sameRows (pre.map Prod.snd)) b).testBit i = true := by
      rw [badRows, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
        Nat.add_comm 1 i, hsi, hit.1, hcap, hb0]
      rfl
    rw [hrow, Nat.zero_testBit] at hbad
    exact Bool.noConfusion hbad
  have hx (a : Nat × Nat) (ha : a ∈ pre) :
      mustMeet m r role pre a = true → (meetsMask a.2).testBit b = true := by
    intro ht
    apply meetsMask_bit (hp a ha) hbl
    intro hz
    obtain ⟨hy,hz'⟩ := hpair a ha
    simp only [mustMeet, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ht
    rcases ht with ⟨⟨h1,h2⟩,h3⟩ | h
    · simp [canMeet,h1,h2,h3,hz] at hy
    · simp [hz] at hz'
      omega
  unfold shortlistMask
  have hfold (xs : List (Nat × Nat)) (hs : ∀ a ∈ xs, a ∈ pre) :
      (xs.foldr (fun a acc =>
        let acc := acc &&& (fullMask ^^^ incompatibleMask a.2)
        if mustMeet m r role pre a then acc &&& meetsMask a.2 else acc)
        (poolMask &&& (fullMask ^^^ rowsMask (sameRows (pre.map Prod.snd))))).testBit b = true := by
    induction xs with
    | nil => simp [Nat.testBit_and, Nat.testBit_xor, hpool, hon, hr]
    | cons a xs ih =>
      have hf := ih (fun z hz => hs z (by simp [hz]))
      have hm := hmask a (hs a (by simp))
      have ht := hx a (hs a (by simp))
      simp only [List.foldr_cons]
      split_ifs with h
      · simp [Nat.testBit_and, Nat.testBit_xor, hon, hm, hf, ht h]
      · simp [Nat.testBit_and, Nat.testBit_xor, hon, hm, hf]
  exact hfold pre (fun _ => id)



private structure Shape (m : Nat) (all : List (Nat × Nat)) : Prop where
  length : all.length = m
  bound : ∀ a ∈ all, a.2 < 4096
  sizes : ∀ a ∈ all, count12 a.2 = 3 ∨ count12 a.2 = 4
  pairs : all.Pairwise (fun a b => canMeet (a.1, b.1) a.2 b.2 = true)
  ordered : all.Pairwise (fun a b => orderClass a.1 = orderClass b.1 → b.2 ≤ a.2)
  degrees : ∀ a ∈ all, 8 ≤ localDegree all a.2
  budget : 2*m + 3*quadCount all ≤ 30
  finish : completed m all = true

private theorem allowed_true {m : Nat} {pre post : List (Nat × Nat)} {a : Nat × Nat}
    (h : Shape m (pre ++ a :: post)) (hr : RowMax ((pre ++ [a]).map Prod.snd)) :
    allowed m post.length a.1 pre a.2 = true := by
  have ha : a ∈ pre ++ a :: post := by simp
  have hb := h.bound a ha
  have hnod : ∀ p ∈ pre, canMeet (p.1,a.1) p.2 a.2 = true := by
    have hp := List.pairwise_append.mp h.pairs
    exact fun p hp' => hp.2.2 _ hp' _ (by simp)
  have hrow := badRows_zero (p := pre.map Prod.snd) (c := a.2)
    (by simpa using hr) (by
      intro b hb'
      have hm : b ∈ (pre ++ [a]).map Prod.snd := by simpa only [List.map_append,List.map_cons,List.map_nil] using hb'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      exact h.bound x (by simp only [List.mem_append, List.mem_singleton, List.mem_cons] at *; tauto))
  have hcost := h.budget
  simp only [quadCount, List.filter_append, List.filter_cons, List.length_append] at hcost
  have hbudget : 2*m + 3*(quadCount pre + if pop a.2 == 4 then 1 else 0) ≤ 30 := by
    unfold quadCount
    split_ifs at hcost ⊢ <;> simp_all <;> omega
  have hnonzero : a.2 &&& a.2 != 0 := by
    rw [Nat.and_self]
    have hs := h.sizes _ ha
    apply bne_iff_ne.mpr
    intro h
    simp [h, count12] at hs
  have hdeg (p : Nat × Nat) (hp : p ∈ pre ++ a :: post) :
      8 ≤ localDegree pre p.2 + post.length + if p.2 &&& a.2 != 0 then 1 else 0 := by
    have hbd := h.degrees p hp
    have hn := List.length_filter_le (fun b : Nat × Nat => p.2 &&& b.2 != 0) post
    simp only [localDegree, List.filter_append, List.filter_cons, List.length_append] at hbd ⊢
    split_ifs at hbd ⊢ <;> simp_all <;> omega
  have hadeg := hdeg a ha
  rw [if_pos (show (a.2 &&& a.2 != 0) = true from hnonzero)] at hadeg
  simp only [allowed, hrow, beq_self_eq_true, true_and, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  exact ⟨⟨hbudget, by omega⟩, fun p hp => ⟨hnod p hp, hdeg p (by simp [hp])⟩⟩

set_option maxHeartbeats 900000 in
private theorem scan_sound {m : Nat} {pre post : List (Nat × Nat)}
    (h : Shape m (pre ++ post)) (hr : RowMax ((pre ++ post).map Prod.snd))
    (hs : scan m (post.map Prod.fst) pre = true) :
    Packing ((pre ++ post).map Prod.snd) 7 := by
  induction post generalizing pre with
  | nil =>
    simp only [List.append_nil, List.map_nil, scan] at hs h ⊢
    rw [h.finish, Bool.not_true, Bool.false_or] at hs
    exact paint_sound hs
  | cons a as ih =>
    have ha : a ∈ pre ++ a :: as := by simp
    have hab := h.bound a ha
    have hpool : a.2 ∈ pool := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr hab, ?_⟩
      rw [pop_eq hab]
      simpa using h.sizes a ha
    have hr' : RowMax ((pre ++ [a]).map Prod.snd) := by
      apply rowMax_prefix _ (as.map Prod.snd)
      simpa only [← List.map_append, List.append_assoc, List.singleton_append] using hr
    have hok := allowed_true h hr'
    change ((bitList 12 (shortlistMask m (as.map Prod.fst).length a.1 pre) 0).all fun b => !(allowed m (as.map Prod.fst).length a.1 pre b && orderCandidate a.1 pre b) ||
      scan m (as.map Prod.fst) (pre ++ [(a.1,b)])) = true at hs
    have ho : orderCandidate a.1 pre a.2 = true := by
      apply List.all_eq_true.mpr
      intro p hp
      by_cases hsame : orderClass p.1 = orderClass a.1
      · have hle := (List.pairwise_append.mp h.ordered).2.2 p hp a (by simp) hsame
        simp [hsame, hle]
      · simp [hsame]
    have hp := shortlist_complete hpool hok (fun b hb => h.bound b (by simp [hb]))
    have hh := List.all_eq_true.mp hs _ (by simpa using hp)
    rw [List.length_map, hok, ho, Bool.and_self, Bool.not_true, Bool.false_or] at hh
    have heq : (pre ++ [a]) ++ as = pre ++ a :: as := by simp
    rw [← heq] at h hr ⊢
    exact ih h hr (by simpa using hh)



private def keys (ss : List Nat) : List (Nat × Nat) :=
  (ss.zipIdx.flatMap fun (s, i) => (List.range s).map fun j => (j, i)).mergeSort
    (fun a b => a.1 * 16 + a.2 ≤ b.1 * 16 + b.2)

private def groupRole (ss : List Nat) (i : Nat) : Nat :=
  if ss[i]?.getD 0 = 1 then i+17 else i+1

private theorem groupRole_positive (ss : List Nat) (i : Nat) : groupRole ss i ≠ 0 := by
  unfold groupRole
  split <;> omega

private theorem groupRole_inj {ss : List Nat} {i j : Nat} (hi : i < 16) (hj : j < 16)
    (he : groupRole ss i = groupRole ss j) : i = j := by
  by_cases h₁ : ss[i]?.getD 0 = 1 <;> by_cases h₂ : ss[j]?.getD 0 = 1 <;>
    simp [groupRole, h₁, h₂] at he <;> omega

private theorem groupRole_high {ss : List Nat} {i : Nat} (hi : i < 16)
    (hh : 16 < groupRole ss i) : ss[i]?.getD 0 = 1 := by
  unfold groupRole at hh
  split at hh <;> omega

private def roles (m n : Nat) (ss : List Nat) : List Nat :=
  (keys ss).map (fun p => groupRole ss p.2) ++ List.replicate (m - n) 0

private def parts (n lo : Nat) : Nat → List (List Nat)
  | 0 => if n = 0 then [[]] else []
  | k+1 => ((List.range (n+1)).filter fun x => lo ≤ x && x % 2 == 1).flatMap
      fun x => (parts (n-x) x k).map (x :: ·)

private theorem mem_parts {s : List Nat} {lo : Nat}
    (hs : s.Pairwise (· ≤ ·)) (ho : ∀ a ∈ s, a % 2 = 1) (hl : ∀ a ∈ s, lo ≤ a) :
    s ∈ parts s.sum lo s.length := by
  induction s generalizing lo with
  | nil => simp [parts]
  | cons a s ih =>
    simp only [List.sum_cons, List.length_cons, parts, List.mem_flatMap]
    refine ⟨a, ?_, ?_⟩
    · simp [List.mem_filter, ho a (by simp), hl a (by simp)]
    · rw [Nat.add_sub_cancel_left]
      exact List.mem_map.mpr ⟨s, ih (List.pairwise_cons.mp hs).2
        (fun b hb => ho b (by simp [hb])) (List.pairwise_cons.mp hs).1, rfl⟩



open Finset
open scoped Classical

lemma coloring_of_disjoint_matching {n C : ℕ} (K : Finset (Finset (Fin n)))
    (hK_le : K.card ≤ 2 * C)
    (L R : Fin (K.card - C) → Finset (Fin n))
    (hLmem : ∀ i, L i ∈ K) (hRmem : ∀ i, R i ∈ K)
    (hLinj : Function.Injective L) (hRinj : Function.Injective R)
    (hLRne : ∀ i j, L i ≠ R j) (hdisj : ∀ i, Disjoint (L i) (R i)) :
    ∃ c : K → Fin C, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  by_cases hKn : K.card ≤ C
  · let e : {A // A ∈ K} ≃ Fin K.card := Fintype.equivFinOfCardEq (by simp)
    refine ⟨fun A => Fin.castLE hKn (e A), fun A B hne _ hceq => ?_⟩
    exact hne (e.injective (Fin.castLE_injective hKn hceq))
  · let m := K.card - C
    have hm_le : m ≤ C := by omega
    let ML : Finset (Finset (Fin n)) := Finset.univ.image L
    let MR : Finset (Finset (Fin n)) := Finset.univ.image R
    have hML_card : ML.card = m := by
      rw [Finset.card_image_of_injective _ hLinj, Finset.card_univ, Fintype.card_fin]
    have hMR_card : MR.card = m := by
      rw [Finset.card_image_of_injective _ hRinj, Finset.card_univ, Fintype.card_fin]
    have hML_sub : ML ⊆ K := by
      intro A hA
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      exact hLmem i
    have hMR_sub : MR ⊆ K := by
      intro A hA
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      exact hRmem i
    have hMLR_disj : Disjoint ML MR := by
      rw [Finset.disjoint_left]
      intro A hAL hAR
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hAL
      obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hAR
      exact hLRne i j hEq.symm
    let Rest : Finset (Finset (Fin n)) := K \ (ML ∪ MR)
    have hRest_card : Rest.card = C - m := by
      have hsub : ML ∪ MR ⊆ K := Finset.union_subset hML_sub hMR_sub
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hMLR_disj, hML_card, hMR_card]
      omega
    let eR : {A // A ∈ Rest} ≃ Fin (C - m) := Fintype.equivFinOfCardEq (by simp [hRest_card])
    let c : {A // A ∈ K} → Fin C := fun A =>
      if hL : ∃ i : Fin m, L i = A.1 then ⟨hL.choose.1, by have := hL.choose.isLt; omega⟩
      else if hR : ∃ i : Fin m, R i = A.1 then ⟨hR.choose.1, by have := hR.choose.isLt; omega⟩
      else
        have hmem : A.1 ∈ Rest := by
          refine Finset.mem_sdiff.mpr ⟨A.2, ?_⟩
          intro hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
            exact hL ⟨i, hi⟩
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
            exact hR ⟨i, hi⟩
        ⟨m + (eR ⟨A.1, hmem⟩).1, by have := (eR ⟨A.1, hmem⟩).isLt; omega⟩
    refine ⟨c, fun A B hAB hne_inter hcEq => ?_⟩
    have hAB_val : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
    have hnot_disj : ¬ Disjoint A.1 B.1 := Finset.not_disjoint_iff_nonempty_inter.mpr hne_inter
    by_cases hAL : ∃ i : Fin m, L i = A.1
    · have hcA : (c A).1 = hAL.choose.1 := by simp only [c, dif_pos hAL]
      have hAL_eq : L hAL.choose = A.1 := hAL.choose_spec
      by_cases hBL : ∃ j : Fin m, L j = B.1
      · have hcB : (c B).1 = hBL.choose.1 := by simp only [c, dif_pos hBL]
        have hi_eq : hAL.choose = hBL.choose := Fin.ext (by linarith [congrArg Fin.val hcEq])
        exact hAB_val (hAL_eq.symm.trans (congrArg L hi_eq |>.trans hBL.choose_spec))
      · by_cases hBR : ∃ j : Fin m, R j = B.1
        · have hcB : (c B).1 = hBR.choose.1 := by simp only [c, dif_neg hBL, dif_pos hBR]
          have hi_eq : hAL.choose = hBR.choose := Fin.ext (by linarith [congrArg Fin.val hcEq])
          have hd := hdisj hAL.choose
          rw [hAL_eq, hi_eq, hBR.choose_spec] at hd
          exact hnot_disj hd
        · have hcB_ge : m ≤ (c B).1 := by simp only [c, dif_neg hBL, dif_neg hBR]; omega
          have hlt := hAL.choose.isLt
          have := congrArg Fin.val hcEq
          omega
    · by_cases hAR : ∃ i : Fin m, R i = A.1
      · have hcA : (c A).1 = hAR.choose.1 := by simp only [c, dif_neg hAL, dif_pos hAR]
        have hAR_eq : R hAR.choose = A.1 := hAR.choose_spec
        by_cases hBL : ∃ j : Fin m, L j = B.1
        · have hcB : (c B).1 = hBL.choose.1 := by simp only [c, dif_pos hBL]
          have hi_eq : hAR.choose = hBL.choose := Fin.ext (by linarith [congrArg Fin.val hcEq])
          have hd := (hdisj hBL.choose).symm
          rw [← hi_eq, hAR_eq, hi_eq, hBL.choose_spec] at hd
          exact hnot_disj hd
        · by_cases hBR : ∃ j : Fin m, R j = B.1
          · have hcB : (c B).1 = hBR.choose.1 := by simp only [c, dif_neg hBL, dif_pos hBR]
            have hi_eq : hAR.choose = hBR.choose := Fin.ext (by linarith [congrArg Fin.val hcEq])
            exact hAB_val (hAR_eq.symm.trans (congrArg R hi_eq |>.trans hBR.choose_spec))
          · have hcB_ge : m ≤ (c B).1 := by simp only [c, dif_neg hBL, dif_neg hBR]; omega
            have hlt := hAR.choose.isLt
            have := congrArg Fin.val hcEq
            omega
      · have hcA_ge : m ≤ (c A).1 := by simp only [c, dif_neg hAL, dif_neg hAR]; omega
        by_cases hBL : ∃ j : Fin m, L j = B.1
        · have hcB : (c B).1 = hBL.choose.1 := by simp only [c, dif_pos hBL]
          have hlt := hBL.choose.isLt
          have := congrArg Fin.val hcEq
          omega
        · by_cases hBR : ∃ j : Fin m, R j = B.1
          · have hcB : (c B).1 = hBR.choose.1 := by simp only [c, dif_neg hBL, dif_pos hBR]
            have hlt := hBR.choose.isLt
            have := congrArg Fin.val hcEq
            omega
          · have hArest : A.1 ∈ Rest := by
              refine Finset.mem_sdiff.mpr ⟨A.2, ?_⟩
              intro hu
              rcases Finset.mem_union.mp hu with h1 | h2
              · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1; exact hAL ⟨i, hi⟩
              · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2; exact hAR ⟨i, hi⟩
            have hBrest : B.1 ∈ Rest := by
              refine Finset.mem_sdiff.mpr ⟨B.2, ?_⟩
              intro hu
              rcases Finset.mem_union.mp hu with h1 | h2
              · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1; exact hBL ⟨i, hi⟩
              · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2; exact hBR ⟨i, hi⟩
            have hcA_eq : (c A).1 = m + (eR ⟨A.1, hArest⟩).1 := by simp only [c, dif_neg hAL, dif_neg hAR]
            have hcB_eq : (c B).1 = m + (eR ⟨B.1, hBrest⟩).1 := by simp only [c, dif_neg hBL, dif_neg hBR]
            have heq_val : (eR ⟨A.1, hArest⟩).1 = (eR ⟨B.1, hBrest⟩).1 := by
              have := congrArg Fin.val hcEq; omega
            have heq_sub : (⟨A.1, hArest⟩ : {X // X ∈ Rest}) = ⟨B.1, hBrest⟩ :=
              eR.injective (Fin.ext heq_val)
            exact hAB_val (congrArg (Subtype.val (p := fun X => X ∈ Rest)) heq_sub)

/- ## Section 2: Disjointness Graph and Tutte-Berge Apex-Graph Reduction -/

/-- Disjointness simple graph on a family `H` of blocks on `Fin n`. -/
private def disjGraph {n : ℕ} (H : Finset (Finset (Fin n))) : SimpleGraph {A : Finset (Fin n) // A ∈ H} where
  Adj A B := A ≠ B ∧ Disjoint A.1 B.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma tutte_matching_or_violator {n C : ℕ} (K : Finset (Finset (Fin n)))
    (hK_le : K.card ≤ 2 * C)
    (hno_viol : ∀ H : Finset (Finset (Fin n)), H ⊆ K →
      H.card + (disjGraph H).oddComponents.ncard ≤ 2 * C) :
    ∃ L R : Fin (K.card - C) → Finset (Fin n), (∀ i, L i ∈ K) ∧ (∀ i, R i ∈ K) ∧
      Function.Injective L ∧ Function.Injective R ∧ (∀ i j, L i ≠ R j) ∧ ∀ i, Disjoint (L i) (R i) := by
  by_cases hKn : K.card ≤ C
  · have hzero : K.card - C = 0 := by omega
    have hemp : ∀ i : Fin (K.card - C), False := fun i => by have := i.isLt; omega
    exact ⟨fun i => (hemp i).elim, fun i => (hemp i).elim,
      fun i => (hemp i).elim, fun i => (hemp i).elim,
      fun i => (hemp i).elim, fun i => (hemp i).elim,
      fun i => (hemp i).elim, fun i => (hemp i).elim⟩
  let V := {A : Finset (Fin n) // A ∈ K}
  let d := 2 * C - K.card
  let W := V ⊕ Fin d
  have hW_card : Fintype.card W = 2 * C := by
    simp only [W, V, d, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega
  let Gaux : SimpleGraph W := {
    Adj := fun x y => match x, y with
      | Sum.inl a, Sum.inl b => (disjGraph K).Adj a b
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => True
      | Sum.inr i, Sum.inr j => i ≠ j
    symm := ⟨by
      rintro (a | i) (b | j) h
      · exact (disjGraph K).adj_symm h
      · trivial
      · trivial
      · exact h.symm⟩
    loopless := ⟨by
      rintro (a | i) h
      · exact (disjGraph K).loopless.irrefl a h
      · exact h rfl⟩
  }
  have hno_tutte : ∀ U : Set W, ¬ Gaux.IsTutteViolator U := by
    intro U
    rw [SimpleGraph.IsTutteViolator, not_lt]
    set GU := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
    by_cases hmiss : ∃ i : Fin d, Sum.inr i ∉ U
    · obtain ⟨i, hi⟩ := hmiss
      let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
        ⟨Sum.inr i, by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          exact ⟨trivial, hi⟩⟩
      have hconn : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
          GU.connectedComponentMk x = GU.connectedComponentMk w0 := by
        intro x
        by_cases hxw : x = w0
        · rw [hxw]
        · apply SimpleGraph.ConnectedComponent.eq.mpr
          apply SimpleGraph.Adj.reachable
          refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
            ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
          change Gaux.Adj x.1 (Sum.inr i)
          rcases hx : x.1 with a | j
          · trivial
          · intro heq; apply hxw; apply Subtype.ext; rw [hx, heq]
      have hsub_comp : GU.oddComponents ⊆ {GU.connectedComponentMk w0} := by
        intro c _
        obtain ⟨x, hx⟩ := c.nonempty_supp
        have hcx : c = GU.connectedComponentMk x :=
          ((SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx).symm
        rw [hcx, hconn x]; rfl
      have hle1 : GU.oddComponents.ncard ≤ 1 := by
        calc GU.oddComponents.ncard
            ≤ ({GU.connectedComponentMk w0} : Set GU.ConnectedComponent).ncard :=
              Set.ncard_le_ncard hsub_comp (Set.toFinite _)
          _ = 1 := Set.ncard_singleton _
      by_cases hU0 : U.ncard = 0
      · have hUempty : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp hU0
        have heven_verts : Even (Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts) := by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, hUempty,
            Set.sdiff_empty, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, hW_card]
          exact even_two_mul C
        have hnot_odd : ¬ Odd GU.oddComponents.ncard := by
          intro ho
          have hvo := (SimpleGraph.odd_ncard_oddComponents (G := GU)).mp ho
          exact Nat.not_odd_iff_even.mpr heven_verts hvo
        have heven_oc : Even GU.oddComponents.ncard := Nat.not_odd_iff_even.mp hnot_odd
        rcases heven_oc with ⟨m, hm⟩
        omega
      · omega
    · push Not at hmiss
      let H : Finset (Finset (Fin n)) :=
        K.filter (fun A => ∀ hA : A ∈ K, Sum.inl ⟨A, hA⟩ ∉ U)
      have hHK : H ⊆ K := Finset.filter_subset _ _
      have hU_card : U.ncard = 2 * C - H.card := by
        let Uc : Set W := Set.univ \ U
        have hdisj : Disjoint Uc U := disjoint_sdiff_self_left
        have hunion : Uc ∪ U = (Set.univ : Set W) := Set.sdiff_union_of_subset (Set.subset_univ U)
        have hadd := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
        rw [hunion, Set.ncard_univ, Nat.card_eq_fintype_card, hW_card] at hadd
        have hUc_eq : Uc.ncard = H.card := by
          have hbij : Uc = (fun A : {A // A ∈ H} => Sum.inl ⟨A.1, hHK A.2⟩) '' Set.univ := by
            ext x
            simp only [Uc, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_image]
            constructor
            · intro hxU
              rcases x with ⟨A, hAK⟩ | i
              · refine ⟨⟨A, Finset.mem_filter.mpr ⟨hAK, fun _ => hxU⟩⟩, rfl⟩
              · exact absurd (hmiss i) hxU
            · rintro ⟨⟨A, hAH⟩, rfl⟩
              exact (Finset.mem_filter.mp hAH).2 (hHK hAH)
          rw [hbij, Set.ncard_image_of_injective]
          · rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
          · intro a b hab
            injection hab with hab'
            have hval : a.1 = b.1 := congrArg (Subtype.val (p := fun A => A ∈ K)) hab'
            exact Subtype.ext hval
        omega
      have hV_eq : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
          ∃ (A : Finset (Fin n)) (hAH : A ∈ H), x.1 = Sum.inl ⟨A, hHK hAH⟩ := by
        intro x
        have hxU : x.1 ∉ U := x.2.2
        rcases hx : x.1 with ⟨A, hAK⟩ | i
        · refine ⟨A, Finset.mem_filter.mpr ⟨hAK, fun _ => hx ▸ hxU⟩, rfl⟩
        · exact absurd (hmiss i) (hx ▸ hxU)
      let iso : GU ≃g disjGraph H := {
        toFun := fun x => ⟨(hV_eq x).choose, (hV_eq x).choose_spec.choose⟩
        invFun := fun A =>
          ⟨Sum.inl ⟨A.1, hHK A.2⟩, by
            rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
            exact ⟨trivial, (Finset.mem_filter.mp A.2).2 (hHK A.2)⟩⟩
        left_inv := fun x => by
          apply Subtype.ext
          exact (hV_eq x).choose_spec.choose_spec.symm
        right_inv := fun A => by
          apply Subtype.ext
          have hspec := (hV_eq ⟨Sum.inl ⟨A.1, hHK A.2⟩, by
            rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
            exact ⟨trivial, (Finset.mem_filter.mp A.2).2 (hHK A.2)⟩⟩).choose_spec.choose_spec
          injection hspec with h1
          exact (congrArg Subtype.val h1).symm
        map_rel_iff' := by
          intro x y
          have hx := (hV_eq x).choose_spec.choose_spec
          have hy := (hV_eq y).choose_spec.choose_spec
          constructor
          · intro hadj
            refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
              ⟨by simp, x.2.2, by simp, y.2.2, ?_⟩)
            change Gaux.Adj x.1 y.1
            rw [hx, hy]
            change (⟨(hV_eq x).choose, _⟩ : V) ≠ ⟨(hV_eq y).choose, _⟩ ∧
              Disjoint (hV_eq x).choose (hV_eq y).choose
            have hadj' : (⟨(hV_eq x).choose, (hV_eq x).choose_spec.choose⟩ : {A // A ∈ H}) ≠
                ⟨(hV_eq y).choose, (hV_eq y).choose_spec.choose⟩ ∧
                Disjoint (hV_eq x).choose (hV_eq y).choose := hadj
            exact ⟨fun hEq => hadj'.1 (Subtype.ext (congrArg (Subtype.val (p := fun A => A ∈ K)) hEq)), hadj'.2⟩
          · intro hadj
            have hsub_adj : ((⊤ : Gaux.Subgraph).deleteVerts U).Adj x.1 y.1 := hadj
            have hg : Gaux.Adj x.1 y.1 := hsub_adj.adj_sub
            rw [hx, hy] at hg
            have hg' : (⟨(hV_eq x).choose, _⟩ : V) ≠ ⟨(hV_eq y).choose, _⟩ ∧
                Disjoint (hV_eq x).choose (hV_eq y).choose := hg
            exact ⟨fun hEq => hg'.1 (Subtype.ext (congrArg (Subtype.val (p := fun A => A ∈ H)) hEq)), hg'.2⟩
      }
      have hodd_eq : GU.oddComponents.ncard = (disjGraph H).oddComponents.ncard := by
        let f : GU.ConnectedComponent → (disjGraph H).ConnectedComponent := fun c => c.map iso.toHom
        have hf_mk : ∀ x, f (GU.connectedComponentMk x) = (disjGraph H).connectedComponentMk (iso x) :=
          fun _ => rfl
        have hf_inj : Function.Injective f := by
          intro c₁ c₂ hEq
          obtain ⟨x₁, hx₁⟩ := c₁.nonempty_supp
          obtain ⟨x₂, hx₂⟩ := c₂.nonempty_supp
          have hc₁ : c₁ = GU.connectedComponentMk x₁ :=
            ((SimpleGraph.ConnectedComponent.mem_supp_iff c₁ x₁).mp hx₁).symm
          have hc₂ : c₂ = GU.connectedComponentMk x₂ :=
            ((SimpleGraph.ConnectedComponent.mem_supp_iff c₂ x₂).mp hx₂).symm
          rw [hc₁, hc₂] at hEq ⊢
          rw [hf_mk, hf_mk, SimpleGraph.ConnectedComponent.eq] at hEq
          rw [SimpleGraph.ConnectedComponent.eq]
          have hreach := hEq.map iso.symm.toHom
          simpa using hreach
        have hsupp_card : ∀ c : GU.ConnectedComponent, (f c).supp.ncard = c.supp.ncard := by
          intro c
          obtain ⟨x₀, hx₀⟩ := c.nonempty_supp
          have hc : c = GU.connectedComponentMk x₀ :=
            ((SimpleGraph.ConnectedComponent.mem_supp_iff c x₀).mp hx₀).symm
          rw [hc, hf_mk]
          have himg : ((disjGraph H).connectedComponentMk (iso x₀)).supp =
              iso '' (GU.connectedComponentMk x₀).supp := by
            ext y
            simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
              Set.mem_image]
            constructor
            · intro hreach
              refine ⟨iso.symm y, ?_, iso.apply_symm_apply y⟩
              have h1 := hreach.map iso.symm.toHom
              simpa using h1
            · rintro ⟨x, hx, rfl⟩
              exact hx.map iso.toHom
          rw [himg, Set.ncard_image_of_injective _ iso.injective]
        have hf_img : f '' GU.oddComponents = (disjGraph H).oddComponents := by
          ext d'
          simp only [Set.mem_image, SimpleGraph.oddComponents, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨c, hc, rfl⟩
            rwa [hsupp_card c]
          · intro hd'
            obtain ⟨y₀, hy₀⟩ := d'.nonempty_supp
            have hd'eq : d' = (disjGraph H).connectedComponentMk y₀ :=
              ((SimpleGraph.ConnectedComponent.mem_supp_iff d' y₀).mp hy₀).symm
            let c := GU.connectedComponentMk (iso.symm y₀)
            have hfc : f c = d' := by
              rw [hd'eq, hf_mk, iso.apply_symm_apply]
            refine ⟨c, ?_, hfc⟩
            rw [← hsupp_card c, hfc]
            exact hd'
        rw [← hf_img, Set.ncard_image_of_injective _ hf_inj]
      have hbound := hno_viol H hHK
      omega
  obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hno_tutte
  have hmate_ex : ∀ w : W, ∃! w', M.Adj w w' := fun w => hM.1 (hM.2 w)
  let mate : W → W := fun w => (hmate_ex w).choose
  have hmate_adj : ∀ w : W, M.Adj w (mate w) := fun w => (hmate_ex w).choose_spec.1
  have hmate_uniq : ∀ w w' : W, M.Adj w w' → w' = mate w := fun w w' h => (hmate_ex w).choose_spec.2 w' h
  have hmate_inv : ∀ w : W, mate (mate w) = w := fun w => (hmate_uniq (mate w) w (hmate_adj w).symm).symm
  have hmate_inj : Function.Injective mate := fun w₁ w₂ h => by
    have := congrArg mate h; rwa [hmate_inv, hmate_inv] at this
  let S : Finset V := Finset.univ.filter (fun a : V => ∃ b : V, mate (Sum.inl a) = Sum.inl b)
  let Bad : Finset V := Finset.univ.filter (fun a : V => ¬ ∃ b : V, mate (Sum.inl a) = Sum.inl b)
  have hS_add_Bad : S.card + Bad.card = K.card := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun a : V => ∃ b : V, mate (Sum.inl a) = Sum.inl b)
    simpa [S, Bad, V] using this
  have hBad_le : Bad.card ≤ d := by
    by_cases hd0 : d = 0
    · have hBad0 : Bad = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        have hnot := (Finset.mem_filter.mp ha).2
        rcases hm : mate (Sum.inl a) with b | i
        · exact hnot ⟨b, hm⟩
        · have := i.isLt; omega
      simp [hBad0]
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      have hex_i : ∀ a ∈ Bad, ∃ i : Fin d, mate (Sum.inl a) = Sum.inr i := by
        intro a ha
        have hnot := (Finset.mem_filter.mp ha).2
        rcases hm : mate (Sum.inl a) with b | i
        · exact absurd ⟨b, hm⟩ hnot
        · exact ⟨i, rfl⟩
      choose g hg using hex_i
      have hle : Bad.card ≤ (Finset.univ : Finset (Fin d)).card := by
        refine Finset.card_le_card_of_injOn (fun a => if h : a ∈ Bad then g a h else ⟨0, hdpos⟩) ?_ ?_
        · intro a _; exact Finset.mem_univ _
        · intro a₁ ha₁ a₂ ha₂ hEq
          simp only [Finset.mem_coe] at ha₁ ha₂
          simp only [ha₁, ha₂, dite_true] at hEq
          have h1 : mate (Sum.inl a₁) = mate (Sum.inl a₂) := by rw [hg a₁ ha₁, hg a₂ ha₂, hEq]
          have h2 := hmate_inj h1
          injection h2
      simpa using hle
  have hS_ge : 2 * (K.card - C) ≤ S.card := by omega
  let f : V → V := fun a => match mate (Sum.inl a) with | Sum.inl b => b | Sum.inr _ => a
  have hf_mem : ∀ a ∈ S, f a ∈ S := by
    intro a ha
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
    have hfb : f a = b := by simp [f, hb]
    rw [hfb]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ?_⟩
    rw [← hb, hmate_inv]
  have hf_inv : ∀ a ∈ S, f (f a) = a := by
    intro a ha
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
    have hfb : f a = b := by simp [f, hb]
    rw [hfb]
    have hmb : mate (Sum.inl b) = Sum.inl a := by rw [← hb, hmate_inv]
    simp [f, hmb]
  have hf_adj : ∀ a ∈ S, (disjGraph K).Adj a (f a) := by
    intro a ha
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
    have hfb : f a = b := by simp [f, hb]
    rw [hfb]
    have hadj : Gaux.Adj (Sum.inl a) (Sum.inl b) := hb ▸ M.adj_sub (hmate_adj (Sum.inl a))
    exact hadj
  let idx : V ≃ Fin K.card := Fintype.equivFinOfCardEq (by simp [V])
  let Left : Finset V := S.filter (fun a => idx a < idx (f a))
  let Right : Finset V := S.filter (fun a => idx (f a) < idx a)
  have hLR_disj : Disjoint Left Right := by
    rw [Finset.disjoint_left]
    intro a hL hR
    exact lt_asymm (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hR).2
  have hLR_union : Left ∪ Right = S := by
    ext a
    simp only [Finset.mem_union, Left, Right, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ha
      have hne : a ≠ f a := ((hf_adj a ha) : a ≠ f a ∧ Disjoint a.1 (f a).1).1
      have hne_idx : idx a ≠ idx (f a) := fun h => hne (idx.injective h)
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · exact Or.inl ⟨ha, hlt⟩
      · exact Or.inr ⟨ha, hgt⟩
  have hLR_card : Left.card = Right.card := by
    refine Finset.card_bij (fun a _ => f a) ?_ ?_ ?_
    · intro a ha
      obtain ⟨haS, hlt⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨hf_mem a haS, ?_⟩
      rwa [hf_inv a haS]
    · intro a₁ ha₁ a₂ ha₂ hEq
      have ha₁S := (Finset.mem_filter.mp ha₁).1
      have ha₂S := (Finset.mem_filter.mp ha₂).1
      have := congrArg f hEq
      rwa [hf_inv a₁ ha₁S, hf_inv a₂ ha₂S] at this
    · intro b hb
      obtain ⟨hbS, hlt⟩ := Finset.mem_filter.mp hb
      refine ⟨f b, Finset.mem_filter.mpr ⟨hf_mem b hbS, ?_⟩, hf_inv b hbS⟩
      rwa [hf_inv b hbS]
  have hLeft_ge : K.card - C ≤ Left.card := by
    have hsum : Left.card + Right.card = S.card := by
      rw [← Finset.card_union_of_disjoint hLR_disj, hLR_union]
    omega
  let eL : Fin Left.card ≃ {a : V // a ∈ Left} := (Fintype.equivFinOfCardEq (Fintype.card_coe Left)).symm
  let emb : Fin (K.card - C) → {a : V // a ∈ Left} := fun i => eL (Fin.castLE hLeft_ge i)
  have hemb_inj : Function.Injective emb := fun i j h =>
    Fin.castLE_injective hLeft_ge (eL.injective h)
  refine ⟨fun i => (emb i).1.1, fun i => (f (emb i).1).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact (emb i).1.2
  · intro i; exact (f (emb i).1).2
  · intro i j hEq
    exact hemb_inj (Subtype.ext (Subtype.ext hEq))
  · intro i j hEq
    have h1 : f (emb i).1 = f (emb j).1 := Subtype.ext hEq
    have hiS : (emb i).1 ∈ S := (Finset.mem_filter.mp (emb i).2).1
    have hjS : (emb j).1 ∈ S := (Finset.mem_filter.mp (emb j).2).1
    have h2 := congrArg f h1
    rw [hf_inv _ hiS, hf_inv _ hjS] at h2
    exact hemb_inj (Subtype.ext h2)
  · intro i j hEq
    have h1 : (emb i).1 = f (emb j).1 := Subtype.ext hEq
    have hLi : (emb i).1 ∈ Left := (emb i).2
    have hRj : f (emb j).1 ∈ Right := by
      obtain ⟨hjS, hlt⟩ := Finset.mem_filter.mp (emb j).2
      refine Finset.mem_filter.mpr ⟨hf_mem _ hjS, ?_⟩
      rwa [hf_inv _ hjS]
    rw [h1] at hLi
    exact Finset.disjoint_left.mp hLR_disj hLi hRj
  · intro i
    have hiS : (emb i).1 ∈ S := (Finset.mem_filter.mp (emb i).2).1
    exact ((hf_adj _ hiS) : (emb i).1 ≠ f (emb i).1 ∧ Disjoint (emb i).1.1 (f (emb i).1).1).2



private def degree (K : Finset Block) (a : Block) : Nat :=
  ((K.erase a).filter fun b => (a ∩ b).Nonempty).card

abbrev Colorable (K : Finset Block) (n : Nat) :=
  ∃ c : K → Fin n, ∀ a b, a ≠ b → (a.1 ∩ b.1).Nonempty → c a ≠ c b

private theorem extendOne {K : Finset Block} {a : Block} (ha : a ∈ K)
    (hle : degree K a ≤ 6) (hc : Colorable (K.erase a) 7) :
    Colorable K 7 := by
  classical
  obtain ⟨c, hc⟩ := hc
  let S := ((K.erase a).attach.filter fun b => (a ∩ b.1).Nonempty)
  have hsc : S.card = degree K a := by
    rw [degree]
    exact card_bij (fun b _ => b.1)
      (fun b hb => mem_filter.mpr ⟨b.2, (mem_filter.mp hb).2⟩)
      (fun b _ c _ => Subtype.ext)
      (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr
        ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩)
  have hlt : (S.image c).card < (univ : Finset (Fin 7)).card := by
    have hh := (card_image_le (s := S) (f := c)).trans (hsc.symm ▸ hle)
    simp
    omega
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hlt
  let col (b : K) := if h : b.1 = a then i else c ⟨b.1, mem_erase.mpr ⟨h, b.2⟩⟩
  refine ⟨col, ?_⟩
  have hne (b : K) (hb : b.1 ≠ a) (hm : (a ∩ b.1).Nonempty) :
      c ⟨b.1, mem_erase.mpr ⟨hb, b.2⟩⟩ ≠ i := by
    intro h
    exact hi (mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_attach _ _, hm⟩, h⟩)
  intro b d hbd hmeet
  dsimp only [col]
  split_ifs with hb hd hd
  · exact (hbd (Subtype.ext (hb.trans hd.symm))).elim
  · exact (hne d hd (hb ▸ hmeet)).symm
  · exact hne b hb (by simpa [hd, inter_comm] using hmeet)
  · exact hc _ _ (fun h => hbd (Subtype.ext (congrArg (fun a : ↑(K.erase a) => a.val) h))) hmeet

private theorem critical_subset {K : Finset Block} (hn : ¬ Colorable K 7) :
    ∃ T ⊆ K, (¬ Colorable T 7) ∧ ∀ a ∈ T, 7 ≤ degree T a := by
  classical
  let cands := K.powerset.filter fun T => ¬ Colorable T 7
  obtain ⟨T, hT, hmin⟩ := exists_min_image cands card
    ⟨K, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hn⟩⟩
  obtain ⟨hsub, hTno⟩ := mem_filter.mp hT
  refine ⟨T, mem_powerset.mp hsub, hTno, fun a ha => ?_⟩
  by_contra! hd
  have hcol : Colorable (T.erase a) 7 := by
    by_contra hno
    have hh := hmin (T.erase a) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hsub)), hno⟩)
    have hlt := card_erase_lt_of_mem ha
    omega
  exact hTno (extendOne ha (by omega) hcol)

private theorem sum_mod_two {α : Type} [DecidableEq α] {S : Finset α} {f : α → Nat}
    (h : ∀ a ∈ S, f a % 2 = 1) : (∑ a ∈ S, f a) % 2 = S.card % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.add_mod (f a),
      h a (mem_insert_self _ _), ih (fun x hx => h x (mem_insert_of_mem hx)),
      Nat.add_comm S.card 1, Nat.add_mod 1 S.card]

private theorem oddGroups {T H : Finset Block} (hHT : H ⊆ T) (hu : H.card ≤ 13)
    (hv : 14 < H.card + (disjGraph H).oddComponents.ncard) :
    ∃ gs : List (List Block), let n := H.card
      8 ≤ n ∧ n ≤ T.card ∧ gs.length = 16 - n ∧
      (gs.map List.length).sum = n ∧
      (gs.map List.length).Pairwise (· ≤ ·) ∧
      (∀ l ∈ gs, l.length % 2 = 1) ∧
      (∀ a, a ∈ gs.flatten ↔ a ∈ H) ∧
      (∀ i j : Fin gs.length, i ≠ j → ∀ a ∈ gs.get i, ∀ b ∈ gs.get j, (a ∩ b).Nonempty) := by
  classical
  let G := disjGraph H
  let O : Finset G.ConnectedComponent := univ.filter fun c => Odd c.supp.ncard
  have hO : O.card = G.oddComponents.ncard := by
    have he : (O : Set G.ConnectedComponent) = G.oddComponents := by
      ext c
      simp [O, SimpleGraph.oddComponents]
    rw [← he, Set.ncard_coe_finset]
  have hp : Odd G.oddComponents.ncard ↔ Odd H.card := by
    simpa [Nat.card_eq_fintype_card] using G.odd_ncard_oddComponents
  have hv' : 16 ≤ H.card + O.card := by
    rw [hO]
    change 14 < H.card + G.oddComponents.ncard at hv
    rw [Nat.odd_iff, Nat.odd_iff] at hp
    omega
  have hom : O.card ≤ H.card := by
    let S : Finset G.ConnectedComponent := univ.image G.connectedComponentMk
    have hsu : S = univ := eq_univ_of_forall fun C =>
      mem_image.mpr (by obtain ⟨a, h⟩ := C.nonempty_supp; exact ⟨a, mem_univ _, h⟩)
    refine (card_le_card (subset_univ O)).trans ?_
    rw [← hsu]
    exact card_image_le.trans_eq (by simp)
  let t := 15 - H.card
  let Q := (O.toList.take t).toFinset
  have ht : t < O.card := by omega
  have hQcard : Q.card = t := by
    dsimp only [Q]
    rw [List.toFinset_card_of_nodup (O.nodup_toList.take (i := t)), List.length_take,
      length_toList, min_eq_left (by omega)]
  have hQ : Q ⊆ O := by
    intro c hc
    exact mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hc))
  let C (c : G.ConnectedComponent) : Finset Block :=
    (H.attach.filter fun a => G.connectedComponentMk a = c).image Subtype.val
  have hCS (c : G.ConnectedComponent) (a : Block) : a ∈ C c ↔ ∃ h : a ∈ H,
      G.connectedComponentMk ⟨a, h⟩ = c := by simp [C]
  have hCc (c : G.ConnectedComponent) : (C c).card = c.supp.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← card_univ]
    apply card_bij (fun a ha => (⟨⟨a, ((hCS c a).mp ha).choose⟩, ((hCS c a).mp ha).choose_spec⟩ : c.supp))
    · intro a ha
      exact mem_univ _
    · intro a _ b _ he
      exact congrArg (fun b : c.supp => b.val.val) he
    · intro a _
      have h : G.connectedComponentMk a.1 = c := a.2
      exact ⟨a.1, (hCS c a.1).mpr ⟨a.val.2,h⟩, Subtype.ext rfl⟩
  have hCd {c d : G.ConnectedComponent} (hne : c ≠ d) : Disjoint (C c) (C d) :=
    disjoint_left.mpr fun b hb hc => hne (((hCS c b).mp hb).choose_spec.symm.trans ((hCS d b).mp hc).choose_spec)
  let U := Q.biUnion C
  have hUH : U ⊆ H := by
    intro a ha
    obtain ⟨c, _, hc⟩ := mem_biUnion.mp ha
    exact ((hCS c a).mp hc).choose
  let R := H \ U
  have hpar : R.card % 2 = 1 := by
    have hsum : U.card = ∑ c ∈ Q, (C c).card := by
      exact card_biUnion (fun c _ d _ hn => hCd hn)
    have hmod : U.card % 2 = t % 2 := by
      rw [hsum, ← hQcard]
      have hh (c : G.ConnectedComponent) (hc : c ∈ Q) : ((C c).card) % 2 = 1 := by
        rw [hCc, ← Nat.odd_iff]
        exact (mem_filter.mp (hQ hc)).2
      exact sum_mod_two hh
    rw [card_sdiff_of_subset hUH]
    have hu' := card_le_card hUH
    omega
  let Fs := R :: Q.toList.map C
  let F := Fs.mergeSort (fun a b => a.card ≤ b.card)
  have hpF : F.Perm Fs := List.mergeSort_perm _ _
  have hFmem (A : Finset Block) : A ∈ F ↔ A = R ∨ ∃ c ∈ Q, C c = A := by simp [hpF.mem_iff, Fs]
  have hFsize (A : Finset Block) (h : A ∈ F) : A.card % 2 = 1 := by
    rcases (hFmem A).mp h with rfl | ⟨c,hc,rfl⟩
    · exact hpar
    · rw [hCc, ← Nat.odd_iff]
      exact (mem_filter.mp (hQ hc)).2
  have hFdis : F.Pairwise Disjoint := by
    apply (hpF.pairwise_iff (R := fun a b : Finset Block => Disjoint a b) (fun {_ _} h => h.symm)).2
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro A hA
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hA
      exact disjoint_left.mpr fun x hx hxc => (mem_sdiff.mp hx).2
        (mem_biUnion.mpr ⟨c, mem_toList.mp hc, hxc⟩)
    · rw [List.pairwise_map]
      exact Q.nodup_toList.imp (fun h => hCd h)
  have hUF (a : Block) : (∃ A ∈ F, a ∈ A) ↔ a ∈ H := by
    constructor
    · rintro ⟨A, hA, ha⟩
      rcases (hFmem A).mp hA with rfl | ⟨c,hc,rfl⟩
      · exact (mem_sdiff.mp ha).1
      · exact ((hCS c a).mp ha).choose
    · intro ha
      by_cases haU : a ∈ U
      · obtain ⟨c, hc, hac⟩ := mem_biUnion.mp haU
        exact ⟨C c, (hFmem _).mpr (Or.inr ⟨c,hc,rfl⟩), hac⟩
      · exact ⟨R, (hFmem _).mpr (Or.inl rfl), mem_sdiff.mpr ⟨ha,haU⟩⟩
  have hsumF : (F.map Finset.card).sum = H.card := by
    rw [(hpF.map Finset.card).sum_eq]
    simp only [Fs, List.map_cons, List.sum_cons, List.map_map]
    have hs : ∑ c ∈ Q, (C c).card = U.card := (card_biUnion (fun c _ d _ hn => hCd hn)).symm
    rw [← List.sum_toFinset _ Q.nodup_toList, toList_toFinset]
    change R.card + (∑ c ∈ Q, (C c).card) = H.card
    rw [hs]
    exact card_sdiff_add_card_eq_card hUH
  have hlF : F.length = 16 - H.card := by
    rw [hpF.length_eq]
    simp [Fs, hQcard, t]
    omega
  have hFnd : F.Nodup := by
    apply hFdis.imp_of_mem
    intro a b ha hb hd heq
    subst b
    have hz := disjoint_self.mp hd
    have := hFsize a ha
    simp [hz] at this
  let gs := F.map Finset.toList
  refine ⟨gs, by omega, card_le_card hHT, by simp [gs, hlF], ?_, ?_, ?_, ?_, ?_⟩
  · simpa [gs, List.map_map, Function.comp_def] using hsumF
  · have hs := List.pairwise_mergeSort (l := Fs)
      (le := fun a b : Finset Block => decide (a.card ≤ b.card))
      (by simp; omega) (by simp; omega)
    simpa [gs, F, List.pairwise_map] using hs
  · intro l hl
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hl
    simpa using hFsize A hA
  · intro a
    simp only [gs, List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨_,⟨A,hA,rfl⟩,ha⟩
      exact (hUF a).mp ⟨A,hA,mem_toList.mp ha⟩
    · intro ha
      obtain ⟨A,hA,h⟩ := (hUF a).mpr ha
      exact ⟨A.toList,⟨A,hA,rfl⟩,mem_toList.mpr h⟩
  · intro i j hn a ha b hb
    let i' : Fin F.length := ⟨i.val, by simpa [gs] using i.isLt⟩
    let j' : Fin F.length := ⟨j.val, by simpa [gs] using j.isLt⟩
    let A := F.get i'
    let B := F.get j'
    have haA : a ∈ A := mem_toList.mp (by simpa [A, i', gs] using ha)
    have hbB : b ∈ B := mem_toList.mp (by simpa [B, j', gs] using hb)
    have hAB : A ≠ B := fun he => hn (Fin.ext (congrArg (fun k : Fin F.length => k.val) (hFnd.injective_get he)))
    have hab : a ≠ b := fun he => by
      subst b
      have hne : i' ≠ j' := fun h => hn (Fin.ext (congrArg (fun k : Fin F.length => k.val) h))
      have hh := List.pairwise_iff_get.mp hFdis
      have hd : Disjoint A B := (lt_or_gt_of_ne hne).elim (hh _ _) (fun h => (hh _ _ h).symm)
      exact disjoint_left.mp hd haA hbB
    have hl : a ∈ H := (hUF _).mp ⟨A, List.get_mem _ _, haA⟩
    have hr : b ∈ H := (hUF _).mp ⟨B, List.get_mem _ _, hbB⟩
    by_contra hd
    have hsame : G.connectedComponentMk ⟨a,hl⟩ = G.connectedComponentMk ⟨b,hr⟩ :=
      SimpleGraph.ConnectedComponent.sound ⟨SimpleGraph.Walk.cons
        ⟨fun h => hab (congrArg Subtype.val h), disjoint_iff_inter_eq_empty.mpr
          (not_nonempty_iff_eq_empty.mp hd)⟩ SimpleGraph.Walk.nil⟩
    rcases (hFmem A).mp (List.get_mem _ i') with he | ⟨c,hc,he⟩ <;>
      rcases (hFmem B).mp (List.get_mem _ j') with hf | ⟨d,hd,hf⟩
    · exact hAB (he.trans hf.symm)
    · exact (mem_sdiff.mp (he ▸ haA)).2 (mem_biUnion.mpr
        ⟨d, hd, (hCS d a).mpr ⟨hl, hsame.trans (((hCS d b).mp (hf.symm ▸ hbB)).choose_spec)⟩⟩)
    · exact (mem_sdiff.mp (hf ▸ hbB)).2 (mem_biUnion.mpr
        ⟨c, hc, (hCS c b).mpr ⟨hr, hsame.symm.trans (((hCS c a).mp (he.symm ▸ haA)).choose_spec)⟩⟩)
    · have hca := ((hCS c a).mp (he.symm ▸ haA)).choose_spec
      have hdb := ((hCS d b).mp (hf.symm ▸ hbB)).choose_spec
      have hcd := hca.symm.trans (hsame.trans hdb)
      exact hAB (he.symm.trans ((congrArg C hcd).trans hf))


private theorem mem_keys {ss : List Nat} {p : Nat × Nat} :
    p ∈ keys ss ↔ ∃ i : Fin ss.length, p.2 = i ∧ p.1 < ss.get i := by
  rw [keys, (List.mergeSort_perm _ _).mem_iff]
  constructor
  · intro h
    obtain ⟨⟨k,i⟩, hki, hj⟩ := List.mem_flatMap.mp h
    have hk : ∃ j : Fin ss.length, (ss.get j, j.val) = (k,i) := by
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hki
      exact ⟨⟨j.val, by simpa using j.isLt⟩, by simpa [List.get_eq_getElem] using hj⟩
    obtain ⟨j, hk⟩ := hk
    obtain ⟨r, hr, he⟩ := List.mem_map.mp hj
    exact ⟨j, (congrArg Prod.snd he).symm.trans (congrArg Prod.snd hk).symm,
      by
        have he1 : r = p.1 := congrArg Prod.fst he
        have hk1 : ss.get j = k := congrArg Prod.fst hk
        rw [← he1,hk1]
        exact List.mem_range.mp hr⟩
  · rintro ⟨i, hi, h⟩
    refine List.mem_flatMap.mpr ⟨(ss.get i,i.val), ?_, ?_⟩
    · exact List.mem_iff_get.mpr ⟨⟨i.val, by simpa using i.isLt⟩, by simp [List.get_eq_getElem]⟩
    · exact List.mem_map.mpr ⟨p.1, List.mem_range.mpr h, Prod.ext rfl hi.symm⟩


private theorem keys_length (ss : List Nat) : (keys ss).length = ss.sum := by
  rw [keys, (List.mergeSort_perm _ _).length_eq, List.length_flatMap]
  have hm : ((ss.zipIdx).map fun a => ((List.range a.1).map fun j => (j, a.2)).length) = ss := by
    simp
  rw [hm]

private abbrev Tag := Nat × Block

private def tagGroups (gs : List (List Block)) (rest : List Block) : List Tag :=
  ((keys (gs.map List.length)).map fun (j,i) => (groupRole (gs.map List.length) i, (gs[i]?.getD [])[j]?.getD ∅)) ++
    rest.map (0, ·)

private theorem tagGroups_role (gs : List (List Block)) (rest : List Block) :
    (tagGroups gs rest).map Prod.fst = roles ((gs.map List.length).sum + rest.length)
      (gs.map List.length).sum (gs.map List.length) := by
  simp [tagGroups, roles, List.map_map, Function.comp_def, List.map_const']

private theorem tagGroups_length (gs : List (List Block)) (rest : List Block) :
    (tagGroups gs rest).length = (gs.map List.length).sum + rest.length := by
  simp [tagGroups, keys_length]

private theorem tagGroups_mem {gs : List (List Block)} {rest : List Block} {a : Tag} :
    a ∈ tagGroups gs rest ↔
      (a.1 = 0 ∧ a.2 ∈ rest) ∨ ∃ i : Fin gs.length, a.1 = groupRole (gs.map List.length) i.val ∧ a.2 ∈ gs.get i := by
  rw [tagGroups, List.mem_append]
  constructor
  · rintro (ha | ha)
    · right
      obtain ⟨⟨j,i⟩, hk, rfl⟩ := List.mem_map.mp ha
      obtain ⟨I, hi, hj⟩ := mem_keys.mp hk
      change i = I.val at hi
      change j < _ at hj
      have hil : i < gs.length := by rw [hi]; simpa using I.isLt
      have hjl : j < (gs.get ⟨i, hil⟩).length := by
        simpa [hi, List.get_eq_getElem] using hj
      refine ⟨⟨i, hil⟩, rfl, ?_⟩
      change (gs[i]?.getD [])[j]?.getD ∅ ∈ gs.get ⟨i, hil⟩
      rw [List.getElem?_eq_getElem hil, Option.getD_some]
      change (gs.get ⟨i,hil⟩)[j]?.getD ∅ ∈ gs.get ⟨i,hil⟩
      rw [List.getElem?_eq_getElem hjl, Option.getD_some]
      exact List.getElem_mem hjl
    · left
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact ⟨rfl, hb⟩
  · rintro (⟨ha, hb⟩ | ⟨i, hi, hb⟩)
    · right
      exact List.mem_map.mpr ⟨a.2, hb, Prod.ext ha.symm rfl⟩
    · left
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hb
      refine List.mem_map.mpr ⟨(j.val,i.val), mem_keys.mpr ⟨⟨i.val, by simpa using i.isLt⟩, rfl, ?_⟩, ?_⟩
      · simpa [List.get_eq_getElem] using j.isLt
      · change (groupRole (gs.map List.length) i.val,(gs[i.val]?.getD [])[j.val]?.getD ∅) = a
        rw [List.getElem?_eq_getElem i.isLt, Option.getD_some]
        change (groupRole (gs.map List.length) i.val,(gs.get i)[j.val]?.getD ∅) = a
        rw [List.getElem?_eq_getElem j.isLt, Option.getD_some]
        exact Prod.ext hi.symm hj



private def maskTags (e : Equiv.Perm Point) (xs : List Tag) : List (Nat × Nat) :=
  xs.map fun p => (p.1, encode12 (p.2.map e.toEmbedding))

private theorem maskTags_rowMax (xs : List Tag) :
    ∃ e : Equiv.Perm Point, RowMax ((maskTags e xs).map Prod.snd) := by
  obtain ⟨e, he⟩ := exists_rowMax (xs.map fun x => encode12 x.2)
  refine ⟨e, ?_⟩
  simpa [maskTags, List.map_map, Function.comp_def, move, decode12_encode12] using he

private theorem maskTags_localDegree (e : Equiv.Perm Point) (xs : List Tag)
    (K : Finset Block) (hxs : (xs.map Prod.snd).Nodup)
    (hK : (xs.map Prod.snd).toFinset = K) (a : Block) :
    localDegree (maskTags e xs) (encode12 (a.map e.toEmbedding)) =
      (K.filter fun b => (a ∩ b).Nonempty).card := by
  classical
  have hh (p : Tag) :
      (encode12 (a.map e.toEmbedding) &&& encode12 (p.2.map e.toEmbedding) != 0) =
        decide ((a ∩ p.2).Nonempty) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, decide_eq_true_eq]
    rw [inter12_nonzero_iff, ← map_inter, map_nonempty]
  unfold localDegree maskTags
  rw [List.filter_map, List.length_map]
  simp only [Function.comp_def, hh]
  have heq := List.filter_map (p := fun b : Block => decide ((a ∩ b).Nonempty)) (f := Prod.snd) (l := xs)
  simp only [Function.comp_def] at heq
  rw [show (List.filter _ xs).length = _ from (List.length_map (f := Prod.snd)).symm, ← heq]
  rw [← List.toFinset_card_of_nodup (hxs.filter _), List.toFinset_filter, hK]
  simp only [decide_eq_true_eq]

private theorem maskTags_quadCount (e : Equiv.Perm Point) (xs : List Tag)
    (K : Finset Block) (hxs : (xs.map Prod.snd).Nodup)
    (hK : (xs.map Prod.snd).toFinset = K) :
    quadCount (maskTags e xs) = (K.filter fun a => a.card = 4).card := by
  have hh (p : Tag) : (pop (encode12 (p.2.map e.toEmbedding)) == 4) = decide (p.2.card = 4) := by
    rw [pop_eq (encode12_lt _), count12_encode12, card_map]
    exact beq_eq_decide _ _
  unfold quadCount maskTags
  rw [List.filter_map, List.length_map]
  simp only [Function.comp_def, hh]
  have heq := List.filter_map (p := fun b : Block => decide (b.card = 4)) (f := Prod.snd) (l := xs)
  simp only [Function.comp_def] at heq
  rw [show (List.filter _ xs).length = _ from (List.length_map (f := Prod.snd)).symm, ← heq]
  rw [← List.toFinset_card_of_nodup (hxs.filter _), List.toFinset_filter, hK]
  simp only [decide_eq_true_eq]


private theorem two_sublist_split {α : Type} {a b : α} {l : List α} (h : List.Sublist [a,b] l) :
    ∃ pre mid rest, l = pre ++ a :: (mid ++ b :: rest) := by
  induction l with
  | nil => exact (by simpa using h.length_le : False).elim
  | cons x l ih =>
    cases h with
    | cons _ hs =>
      obtain ⟨p,q,r,he⟩ := ih hs
      exact ⟨x::p,q,r,by simp [he]⟩
    | cons_cons _ hs =>
      have hb : b ∈ l := hs.subset (by simp)
      obtain ⟨p,q,he⟩ := List.append_of_mem hb
      exact ⟨[],p,q,by simp [he]⟩

private theorem swap_columns {α : Type} (f : α → Nat) (rank : α → Nat)
    (l : List α) (h : ∀ (l' : List α), l'.Perm l → l'.map f = l.map f →
      ¬ List.Lex (· < ·) (l.map rank) (l'.map rank)) :
    l.Pairwise (fun a b => f a = f b → rank b ≤ rank a) := by
  apply List.pairwise_iff_forall_sublist.mpr
  intro a b hs hf
  by_contra! hr
  obtain ⟨p,q,r,rfl⟩ := two_sublist_split hs
  let l' := p ++ b :: (q ++ a :: r)
  have hi : l'.Perm (p ++ a :: (q ++ b :: r)) := by
    apply List.Perm.append_left
    exact (List.perm_middle.cons b).trans
      ((List.Perm.swap a b _).trans (List.perm_middle.symm.cons a))
  apply h l' hi
  · simp [l', hf]
  · simpa only [l', List.map_append, List.map_cons] using
      (List.Lex.append_left _ (List.Lex.rel hr) (p.map rank))

private theorem fullyNormalize (xs : List Tag) :
    ∃ p : List Tag, p.Perm xs ∧ p.map (fun a => orderClass a.1) = xs.map (fun a => orderClass a.1) ∧
      ∃ e : Equiv.Perm Point, RowMax ((maskTags e p).map Prod.snd) ∧
        (maskTags e p).Pairwise (fun a b => orderClass a.1 = orderClass b.1 → b.2 ≤ a.2) := by
  classical
  let S : Finset (List Tag × Equiv.Perm Point) :=
    (xs.permutations.toFinset.filter fun p => p.map (fun a => orderClass a.1) = xs.map (fun a => orderClass a.1)) ×ˢ univ
  let rank (z : List Tag × Equiv.Perm Point) := (maskTags z.2 z.1).map Prod.snd
  have hS : S.Nonempty := ⟨(xs, Equiv.refl Point),
    mem_product.mpr ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr
      (List.mem_permutations.mpr (List.Perm.refl _)), rfl⟩, mem_univ _⟩⟩
  obtain ⟨⟨p,e⟩, hp, hmax⟩ := Finset.exists_max_image S rank hS
  have ⟨hpperm,hprole⟩ := mem_filter.mp (mem_product.mp hp).1
  have hpperm' := List.mem_permutations.mp (List.mem_toFinset.mp hpperm)
  refine ⟨p,hpperm',hprole,e,?_,?_⟩
  · intro f hf
    have hh := hmax (p,e.trans f) (mem_product.mpr ⟨(mem_product.mp hp).1, mem_univ _⟩)
    have he : ((maskTags e p).map Prod.snd).map (move f) = rank (p,e.trans f) := by
      simp [maskTags, rank, List.map_map, Function.comp_def, move, decode12_encode12, map_map] <;> rfl
    rw [he] at hf
    exact (not_lt_of_ge hh) hf
  · unfold maskTags
    rw [List.pairwise_map]
    apply swap_columns (fun a : Tag => orderClass a.1) (fun a : Tag => encode12 (a.2.map e.toEmbedding))
    intro p' hpp' hsame hlex
    have hp'S : (p',e) ∈ S := mem_product.mpr ⟨mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr (hpp'.trans hpperm')), hsame.trans hprole⟩, mem_univ _⟩
    exact (not_lt_of_ge (hmax _ hp'S)) (by simpa [rank, maskTags, List.map_map, Function.comp_def] using hlex)
private theorem class_ne_zero {r : Nat} (h : r ≠ 0) : orderClass r ≠ 0 := by
  unfold orderClass
  split <;> omega

private theorem equal_class_high {r s t : Nat} (hr : orderClass r = orderClass t)
    (hs : orderClass s = orderClass t) (hne : r ≠ s) : 16 < t := by
  by_contra! ht
  have ht' : ¬ 16 < t := Nat.not_lt.mpr ht
  by_cases h₁ : 16 < r <;> by_cases h₂ : 16 < s <;>
    simp [orderClass,h₁,h₂,ht'] at hr hs <;> omega

private theorem related_mem {α β : Type} {rel : α → β → Prop} {xs : List α} {ys : List β}
    (hp : List.Forall₂ rel xs ys) {a : α} (ha : a ∈ xs) : ∃ b ∈ ys, rel a b := by
  induction hp with
  | nil => simp at ha
  | @cons x y xs ys hr ht ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨y, by simp, hr⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, by simp [hb], h⟩

private theorem related_pairwise {α β : Type} {rel : α → β → Prop}
    {r : α → α → Prop} {q : β → β → Prop} {xs : List α} {ys : List β}
    (hp : List.Forall₂ rel xs ys) (hq : ys.Pairwise q)
    (h : ∀ {a b x y}, rel a x → rel b y → q x y → r a b) : xs.Pairwise r := by
  induction hp with
  | nil => simp
  | @cons a x xs ys har htail ih =>
    rw [List.pairwise_cons] at hq ⊢
    refine ⟨fun b hb => ?_, ih hq.2⟩
    obtain ⟨y, hy, hby⟩ := related_mem htail hb
    exact h har hby (hq.1 y hy)

private theorem retag_related (xs p : List Tag)
    (hc : xs.map (fun a => orderClass a.1) = p.map (fun a => orderClass a.1)) :
    List.Forall₂ (fun a b : Tag => orderClass a.1 = orderClass b.1 ∧ a.2 = b.2)
      ((xs.map Prod.fst).zip (p.map Prod.snd)) p := by
  induction xs generalizing p with
  | nil =>
    cases p with
    | nil => exact .nil
    | cons b p => simp at hc
  | cons a xs ih =>
    cases p with
    | nil => simp at hc
    | cons b p =>
      simp only [List.map_cons, List.cons.injEq] at hc
      exact .cons ⟨hc.1,rfl⟩ (ih _ hc.2)

private theorem normalizeSingletons (xs : List Tag) (hnodup : (xs.map Prod.snd).Nodup)
    (hsingle : ∀ a ∈ xs, ∀ b ∈ xs, 16 < a.1 → a.1 = b.1 → a.2 = b.2)
    (hcross : ∀ a ∈ xs, ∀ b ∈ xs, a.1 ≠ 0 → b.1 ≠ 0 → a.1 ≠ b.1 → (a.2 ∩ b.2).Nonempty) :
    ∃ ys : List Tag, (ys.map Prod.snd).Perm (xs.map Prod.snd) ∧ ys.map Prod.fst = xs.map Prod.fst ∧
      (∀ a ∈ ys, ∀ b ∈ ys, a.1 ≠ 0 → b.1 ≠ 0 → a.1 ≠ b.1 → (a.2 ∩ b.2).Nonempty) ∧
      ∃ e : Equiv.Perm Point, RowMax ((maskTags e ys).map Prod.snd) ∧
        (maskTags e ys).Pairwise (fun a b => orderClass a.1 = orderClass b.1 → b.2 ≤ a.2) := by
  obtain ⟨p, hp, hclasses, e, hr, hs⟩ := fullyNormalize xs
  let ys := (xs.map Prod.fst).zip (p.map Prod.snd)
  have hrel := retag_related xs p hclasses.symm
  have hfst : ys.map Prod.fst = xs.map Prod.fst := by
    exact List.map_fst_zip (by simpa using hp.length_eq.ge)
  have hsnd : ys.map Prod.snd = p.map Prod.snd := by
    exact List.map_snd_zip (by simpa using hp.length_eq.le)
  have hperm : (ys.map Prod.snd).Perm (xs.map Prod.snd) := by
    rw [hsnd]
    exact hp.map Prod.snd
  have hyN := hperm.nodup_iff.mpr hnodup
  refine ⟨ys,hperm,hfst,?_,e,?_,?_⟩
  · intro a ha b hb ha0 hb0 hne
    obtain ⟨x, hx, hax⟩ := related_mem hrel ha
    obtain ⟨y, hy, hby⟩ := related_mem hrel hb
    have hx0 : x.1 ≠ 0 := by
      intro h0
      apply class_ne_zero ha0
      simpa [h0,orderClass] using hax.1
    have hy0 : y.1 ≠ 0 := by
      intro h0
      apply class_ne_zero hb0
      simpa [h0,orderClass] using hby.1
    have hxy : x.1 ≠ y.1 := by
      intro he
      have hh : 16 < x.1 := equal_class_high hax.1 (hby.1.trans (congrArg orderClass he.symm)) hne
      have hblocks := hsingle x (hp.mem_iff.mp hx) y (hp.mem_iff.mp hy) hh he
      have hab := List.inj_on_of_nodup_map hyN ha hb (hax.2.trans (hblocks.trans hby.2.symm))
      exact hne (congrArg Prod.fst hab)
    rw [hax.2,hby.2]
    exact hcross x (hp.mem_iff.mp hx) y (hp.mem_iff.mp hy) hx0 hy0 hxy
  · have hm : ((maskTags e ys).map Prod.snd) = ((maskTags e p).map Prod.snd) := by
      rw [show ((maskTags e ys).map Prod.snd) = (ys.map Prod.snd).map
          (fun a => encode12 (a.map e.toEmbedding)) by simp [maskTags, List.map_map,Function.comp_def],
        show ((maskTags e p).map Prod.snd) = (p.map Prod.snd).map
          (fun a => encode12 (a.map e.toEmbedding)) by simp [maskTags, List.map_map,Function.comp_def], hsnd]
    rwa [hm]
  · simp only [maskTags, List.pairwise_map] at hs ⊢
    apply related_pairwise hrel hs
    intro a b x y hax hby hxy hab
    simpa only [hax.2,hby.2] using hxy (hax.1.symm.trans (hab.trans hby.1))

private theorem normalized_shape {L K : Finset Block} (hL : QuadFrame L)
    (hKL : K ⊆ large L) (hdeg : ∀ a ∈ K, 7 ≤ degree K a)
    (xs : List Tag) (hxs : (xs.map Prod.snd).Nodup)
    (hK : (xs.map Prod.snd).toFinset = K)
    (hx : ∀ a ∈ xs, ∀ b ∈ xs, a.1 ≠ 0 → b.1 ≠ 0 → a.1 ≠ b.1 → (a.2 ∩ b.2).Nonempty)
    (e : Equiv.Perm Point)
    (ho : (maskTags e xs).Pairwise (fun a b => orderClass a.1 = orderClass b.1 → b.2 ≤ a.2)) :
    Shape K.card (maskTags e xs) := by
  have hlen : xs.length = K.card := by
    rw [← hK, List.toFinset_card_of_nodup hxs, List.length_map]
  have hmem (a : Tag) (ha : a ∈ xs) : a.2 ∈ K := by
    rw [← hK]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem ha)
  have hsub : K.filter (fun a => a.card = 4) ⊆ L.filter (fun a => a.card = 4) :=
    filter_subset_filter _ fun a ha => (mem_filter.mp (hKL ha)).1
  have hquad := card_le_card hsub
  have hcard := card_le_card hKL
  have hbudget := QuadFrame.budget hL
  have hqc := maskTags_quadCount e xs K hxs hK
  refine ⟨by simp [maskTags, hlen], ?_, ?_, ?_, ho, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    exact encode12_lt _
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have h := mem_filter.mp (hKL (hmem p hp))
    have hm := QuadFrame.maxSize hL _ h.1
    simp only [count12_encode12, card_map]
    omega
  · unfold maskTags
    rw [List.pairwise_map]
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hxs
    apply hxs.imp_of_mem
    intro a b ha hb hn
    have hla := (mem_filter.mp (hKL (hmem a ha))).1
    have hlb := (mem_filter.mp (hKL (hmem b hb))).1
    have hi := QuadFrame.linear hL _ hla _ hlb hn
    simp only [canMeet, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    refine ⟨beq_iff_eq.mp ((clearBit_zero_iff _).mpr ?_), ?_⟩
    · rw [← encode12_inter, ← map_inter, count12_encode12, card_map]
      exact hi
    · by_cases h0 : a.1 = 0 ∨ b.1 = 0 ∨ a.1 = b.1
      · tauto
      · push Not at h0
        right
        rw [inter12_nonzero_iff, ← map_inter, map_nonempty]
        exact hx a ha b hb h0.1 h0.2.1 h0.2.2
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    rw [maskTags_localDegree e xs K hxs hK]
    have hb := hmem p hp
    have hdeg' := hdeg _ hb
    have hne : p.2 ∉ (K.erase p.2).filter fun b => (p.2 ∩ b).Nonempty := by simp
    have hself : (p.2 ∩ p.2).Nonempty := by
      rw [inter_self]
      exact card_pos.mp (by have := (mem_filter.mp (hKL hb)).2; omega)
    have heq : insert p.2 ((K.erase p.2).filter fun b => (p.2 ∩ b).Nonempty) =
        K.filter fun b => (p.2 ∩ b).Nonempty := by
      ext b
      simp only [mem_insert, mem_filter, mem_erase]
      by_cases h : b = p.2
      · subst b
        simpa [hb] using hself
      · simp [h]
    rw [← heq, card_insert_of_notMem hne]
    exact Nat.succ_le_succ hdeg'
  · rw [hqc]
    omega
  · unfold completed
    rw [hqc]
    split_ifs with h0
    · apply decide_eq_true
      obtain ⟨Q,hQL,hQ⟩ := QuadFrame.hasQuad hL
      have hQn : Q ∉ K := fun h => (card_ne_zero.mpr
        ⟨Q,mem_filter.mpr ⟨h,hQ⟩⟩) (beq_iff_eq.mp h0)
      have hsb : insert Q K ⊆ large L :=
        insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hQL, by omega⟩, hKL⟩
      have hle := card_le_card hsb
      rw [card_insert_of_notMem hQn] at hle
      have hp : 1 ≤ (L.filter fun a => a.card = 4).card :=
        card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL,hQ⟩⟩
      omega
    · rfl

private theorem coloringOfPacking {K : Finset Block} {xs : List Tag}
    (hK : (xs.map Prod.snd).toFinset = K)
    (e : Equiv.Perm Point) (h : Packing ((maskTags e xs).map Prod.snd) 7) :
    Colorable K 7 := by
  obtain ⟨f, hf⟩ := packing_exists_function h (by decide)
  let key (b : Block) := encode12 (b.map e.toEmbedding)
  have hk (b : K) : key b.1 ∈ (maskTags e xs).map Prod.snd := by
    have h : b.val ∈ (xs.map Prod.snd).toFinset := hK.symm ▸ b.2
    rw [List.mem_toFinset] at h
    obtain ⟨p, hp, he⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨_, List.mem_map_of_mem hp, congrArg key he⟩
  refine ⟨fun b => f (key b.1), fun a b hn hm => hf _ (hk a) _ (hk b) ?_ ?_⟩
  · intro he
    apply hn
    apply Subtype.ext
    exact map_injective _ (encode12_injective he)
  · rw [inter12_nonzero_iff, ← map_inter, map_nonempty]
    exact hm




private def splitScan (m : Nat) : Nat → List Nat → List (Nat × Nat) →
    List (List Nat × List (Nat × Nat))
  | 0, rs, pre => [(rs, pre)]
  | _+1, [], pre => [([], pre)]
  | k+1, role :: tail, pre => ((bitList 12 (shortlistMask m tail.length role pre) 0).filter (fun b => allowed m tail.length role pre b && orderCandidate role pre b)).flatMap
    fun b => splitScan m k tail (pre ++ [(role,b)])

private theorem splitScan_sound (m k : Nat) (rs : List Nat) (pre : List (Nat × Nat))
    (h : (splitScan m k rs pre).all (fun p => scan m p.1 p.2) = true) :
    scan m rs pre = true := by
  induction k generalizing rs pre with
  | zero => simpa [splitScan] using h
  | succ k ih =>
    cases rs with
    | nil => simpa [splitScan] using h
    | cons r rs =>
      unfold scan
      apply List.all_eq_true.mpr
      intro b hb
      by_cases ha : (allowed m rs.length r pre b && orderCandidate r pre b) = true
      · simp only [ha, Bool.not_true, Bool.false_or]
        apply ih
        apply List.all_eq_true.mpr
        intro p hp
        exact List.all_eq_true.mp h p (List.mem_flatMap.mpr ⟨b,List.mem_filter.mpr ⟨hb,ha⟩,hp⟩)
      · simp [Bool.eq_false_iff.mpr ha]


private def compatMask (pre : List (Nat × Nat)) : Nat :=
  pre.foldr (fun a acc => (fullMask ^^^ incompatibleMask a.2) &&& acc) fullMask

private def meetMask (m r role : Nat) (pre : List (Nat × Nat)) : Nat :=
  pre.foldr (fun a acc =>
    if mustMeet m r role pre a then acc &&& meetsMask a.2 else acc) fullMask

private def shortCached (m r role : Nat) (pre : List (Nat × Nat)) (compat eq : Nat) : Nat :=
  poolMask &&& (fullMask ^^^ rowsMask eq) &&& compat &&& meetMask m r role pre

private def looseAllowed (m r : Nat) (pre : List (Nat × Nat)) (b : Nat) : Bool :=
  decide (2*m + 3*(quadCount pre + if pop b == 4 then 1 else 0) ≤ 30) &&
  decide (7 ≤ localDegree pre b + r)

set_option maxRecDepth 32768 in
private theorem sameRows_append (pre : List Nat) (p : Nat) :
    sameRows (pre ++ [p]) = sameRows pre &&& (2047 ^^^ (p ^^^ (p >>> 1))) := by
  induction pre with
  | nil =>
    change (2047 &&& (2047 ^^^ (p ^^^ (p >>> 1)))) =
      2047 &&& (2047 ^^^ (p ^^^ (p >>> 1)))
    rfl
  | cons a pre ih =>
    simp only [sameRows,List.cons_append,List.foldr_cons] at ih ⊢
    rw [ih]
    ac_rfl

set_option maxRecDepth 32768 in
private theorem shortlistCache_equivalent (m r role : Nat) (pre : List (Nat × Nat)) :
    shortlistMask m r role pre =
      shortCached m r role pre (compatMask pre) (sameRows (pre.map Prod.snd)) := by
  have hbase : poolMask &&& fullMask = poolMask := by decide +kernel
  unfold shortlistMask shortCached compatMask meetMask
  set eq := sameRows (pre.map Prod.snd)
  let Q := poolMask &&& (fullMask ^^^ rowsMask eq)
  have hQ : Q &&& fullMask = Q := by
    unfold Q
    rw [show poolMask &&& (fullMask ^^^ rowsMask eq) &&& fullMask =
      poolMask &&& fullMask &&& (fullMask ^^^ rowsMask eq) by ac_rfl, hbase]
  suffices ∀ xs : List (Nat × Nat), xs.foldr (fun a acc =>
      let acc := acc &&& (fullMask ^^^ incompatibleMask a.2)
      if mustMeet m r role pre a then acc &&& meetsMask a.2 else acc) Q =
      Q &&& (xs.foldr (fun a acc => (fullMask ^^^ incompatibleMask a.2) &&& acc) fullMask)
        &&& (xs.foldr (fun a acc => if mustMeet m r role pre a then acc &&& meetsMask a.2 else acc) fullMask) by
    exact this pre
  intro xs
  induction xs with
  | nil => simp [hQ]
  | cons a xs ih =>
    simp only [List.foldr_cons, ih]
    split_ifs <;> ac_rfl

private theorem splitScan_roles {m k : Nat} {rs : List Nat} {pre : List (Nat × Nat)}
    {p : List Nat × List (Nat × Nat)} (h : p ∈ splitScan m k rs pre) :
    p.1 = rs.drop k ∧ p.2.map Prod.fst = pre.map Prod.fst ++ rs.take k := by
  induction k generalizing rs pre with
  | zero =>
    simp only [splitScan, List.mem_singleton] at h
    subst p
    simp
  | succ k ih =>
    cases rs with
    | nil =>
      simp only [splitScan, List.mem_singleton] at h
      subst p
      simp
    | cons r rs =>
      simp only [splitScan] at h
      obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h
      obtain ⟨h₁,h₂⟩ := ih ha
      simp only [List.drop_succ_cons, List.take_succ_cons, h₁, h₂,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append,
        and_self, eq_self_iff_true]

private theorem zip_projections (l : List (Nat × Nat)) :
    (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i,b⟩ := a
    change (i,b) :: (l.map Prod.fst).zip (l.map Prod.snd) = (i,b) :: l
    rw [ih]

private def poolBlocks : List (List Nat) := [[7, 11, 13, 14, 15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 49, 50, 51, 52, 53, 54, 56], [57, 58, 60, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86, 88, 89, 90, 92, 97, 98, 99, 100, 101, 102, 104, 105, 106], [108, 112, 113, 114, 116, 120, 131, 133, 134, 135, 137, 138, 139, 140, 141, 142, 145, 146, 147, 148, 149, 150, 152, 153, 154, 156, 161, 162, 163, 164, 165, 166], [168, 169, 170, 172, 176, 177, 178, 180, 184, 193, 194, 195, 196, 197, 198, 200, 201, 202, 204, 208, 209, 210, 212, 216, 224, 225, 226, 228, 232, 240, 259, 261], [262, 263, 265, 266, 267, 268, 269, 270, 273, 274, 275, 276, 277, 278, 280, 281, 282, 284, 289, 290, 291, 292, 293, 294, 296, 297, 298, 300, 304, 305, 306, 308], [312, 321, 322, 323, 324, 325, 326, 328, 329, 330, 332, 336, 337, 338, 340, 344, 352, 353, 354, 356, 360, 368, 385, 386, 387, 388, 389, 390, 392, 393, 394, 396], [400, 401, 402, 404, 408, 416, 417, 418, 420, 424, 432, 448, 449, 450, 452, 456, 464, 480, 515, 517, 518, 519, 521, 522, 523, 524, 525, 526, 529, 530, 531, 532], [533, 534, 536, 537, 538, 540, 545, 546, 547, 548, 549, 550, 552, 553, 554, 556, 560, 561, 562, 564, 568, 577, 578, 579, 580, 581, 582, 584, 585, 586, 588, 592], [593, 594, 596, 600, 608, 609, 610, 612, 616, 624, 641, 642, 643, 644, 645, 646, 648, 649, 650, 652, 656, 657, 658, 660, 664, 672, 673, 674, 676, 680, 688, 704], [705, 706, 708, 712, 720, 736, 769, 770, 771, 772, 773, 774, 776, 777, 778, 780, 784, 785, 786, 788, 792, 800, 801, 802, 804, 808, 816, 832, 833, 834, 836, 840], [848, 864, 896, 897, 898, 900, 904, 912, 928, 960, 1027, 1029, 1030, 1031, 1033, 1034, 1035, 1036, 1037, 1038, 1041, 1042, 1043, 1044, 1045, 1046, 1048, 1049, 1050, 1052, 1057, 1058], [1059, 1060, 1061, 1062, 1064, 1065, 1066, 1068, 1072, 1073, 1074, 1076, 1080, 1089, 1090, 1091, 1092, 1093, 1094, 1096, 1097, 1098, 1100, 1104, 1105, 1106, 1108, 1112, 1120, 1121, 1122, 1124], [1128, 1136, 1153, 1154, 1155, 1156, 1157, 1158, 1160, 1161, 1162, 1164, 1168, 1169, 1170, 1172, 1176, 1184, 1185, 1186, 1188, 1192, 1200, 1216, 1217, 1218, 1220, 1224, 1232, 1248, 1281, 1282], [1283, 1284, 1285, 1286, 1288, 1289, 1290, 1292, 1296, 1297, 1298, 1300, 1304, 1312, 1313, 1314, 1316, 1320, 1328, 1344, 1345, 1346, 1348, 1352, 1360, 1376, 1408, 1409, 1410, 1412, 1416, 1424], [1440, 1472, 1537, 1538, 1539, 1540, 1541, 1542, 1544, 1545, 1546, 1548, 1552, 1553, 1554, 1556, 1560, 1568, 1569, 1570, 1572, 1576, 1584, 1600, 1601, 1602, 1604, 1608, 1616, 1632, 1664, 1665], [1666, 1668, 1672, 1680, 1696, 1728, 1792, 1793, 1794, 1796, 1800, 1808, 1824, 1856, 1920, 2051, 2053, 2054, 2055, 2057, 2058, 2059, 2060, 2061, 2062, 2065, 2066, 2067, 2068, 2069, 2070, 2072], [2073, 2074, 2076, 2081, 2082, 2083, 2084, 2085, 2086, 2088, 2089, 2090, 2092, 2096, 2097, 2098, 2100, 2104, 2113, 2114, 2115, 2116, 2117, 2118, 2120, 2121, 2122, 2124, 2128, 2129, 2130, 2132], [2136, 2144, 2145, 2146, 2148, 2152, 2160, 2177, 2178, 2179, 2180, 2181, 2182, 2184, 2185, 2186, 2188, 2192, 2193, 2194, 2196, 2200, 2208, 2209, 2210, 2212, 2216, 2224, 2240, 2241, 2242, 2244], [2248, 2256, 2272, 2305, 2306, 2307, 2308, 2309, 2310, 2312, 2313, 2314, 2316, 2320, 2321, 2322, 2324, 2328, 2336, 2337, 2338, 2340, 2344, 2352, 2368, 2369, 2370, 2372, 2376, 2384, 2400, 2432], [2433, 2434, 2436, 2440, 2448, 2464, 2496, 2561, 2562, 2563, 2564, 2565, 2566, 2568, 2569, 2570, 2572, 2576, 2577, 2578, 2580, 2584, 2592, 2593, 2594, 2596, 2600, 2608, 2624, 2625, 2626, 2628], [2632, 2640, 2656, 2688, 2689, 2690, 2692, 2696, 2704, 2720, 2752, 2816, 2817, 2818, 2820, 2824, 2832, 2848, 2880, 2944, 3073, 3074, 3075, 3076, 3077, 3078, 3080, 3081, 3082, 3084, 3088, 3089], [3090, 3092, 3096, 3104, 3105, 3106, 3108, 3112, 3120, 3136, 3137, 3138, 3140, 3144, 3152, 3168, 3200, 3201, 3202, 3204, 3208, 3216, 3232, 3264, 3328, 3329, 3330, 3332, 3336, 3344, 3360, 3392], [3456, 3584, 3585, 3586, 3588, 3592, 3600, 3616, 3648, 3712, 3840]]

private def poolAt (i : Nat) : Nat :=
  ((poolBlocks[i / 32]?).getD [])[i % 32]?.getD 0

private def compactPoints : List Nat := [0x4020204108950101020844a81020844a820844a84225444a92aad80808104225408104225410422542112a22549556c08104225410422542112a22549556c10422542112a22549556c2112a22549556c44a92aad92aadab77, 0x80404082112602020410893020410893041089308449889324d3681010208449810208449820844984224c4499269b410208449820844984224c4499269b420844984224c4499269b44224c4499269b489324d36a4d36cdbb, 0x10080810422380404082111c04082111c082111c1088e111c471c70202041088e02041088e041088e08447088e238e382041088e041088e08447088e238e3841088e08447088e238e388447088e238e3911c471c7471c771dd, 0x20101020843c0080810421e00810421e010421e0210f021e0781f8040408210f00408210f008210f01087810f03c0fc0408210f008210f01087810f03c0fc08210f01087810f03c0fc1087810f03c0fc21e0781f8781f87e1e, 0x4020204107c0010102083e00102083e002083e0041f003e007fe0008081041f00081041f001041f0020f801f003ff00081041f001041f0020f801f003ff001041f0020f801f003ff0020f801f003ff003e007fe007fe007fe0, 0x80404081f8000202040fc0002040fc00040fc0007e0003fff800001010207e00010207e000207e0003f0001fffc000010207e000207e0003f0001fffc0000207e0003f0001fffc00003f0001fffc00003fff800007ffff8000, 0x1008080fe0000040407f00000407f000007f000007ffffc0000000020203f80000203f800003f800003ffffe00000000203f800003f800003ffffe000000003f800003ffffe000000003ffffe000000003ffffffff800000000, 0x20100ff0000000807f80000007f80000007ffffff80000000000000403fc0000003fc0000003ffffffc00000000000003fc0000003ffffffc00000000000003ffffffc00000000000003fffffffffffffc00000000000000000, 0x401ff000000000ff8000000007ffffffff8000000000000000000007fc000000003ffffffffc000000000000000000003ffffffffc000000000000000000003ffffffffffffffffffffc0000000000000000000000000000000, 0x7fe00000000000fffffffffff8000000000000000000000000000007ffffffffffc000000000000000000000000000003fffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000, 0x7fffffffffffff000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

private def compactPoint (i : Nat) : Nat := compactPoints[i]?.getD 0

private def compactFull : Nat := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

private def compactMeets (a : Nat) : Nat :=
  a.bitIndices.foldr (fun i acc => compactPoint i ||| acc) 0

private def compactIncompat (a : Nat) : Nat :=
  a.bitIndices.foldr (fun i acc => acc |||
    (compactPoint i &&& ((a >>> (i+1)) <<< (i+1)).bitIndices.foldr
      (fun j acc => compactPoint j ||| acc) 0)) 0

private def compactRows (eq : Nat) : Nat :=
  eq.bitIndices.foldr (fun i acc => acc |||
    (compactPoint i &&& (compactFull ^^^ compactPoint (i+1)))) 0

private def compactCompat (pre : List (Nat × Nat)) : Nat :=
  pre.foldr (fun a acc => (compactFull ^^^ compactIncompat a.2) &&& acc) compactFull

private def compactMeet (m r role : Nat) (pre : List (Nat × Nat)) : Nat :=
  pre.foldr (fun a acc =>
    if mustMeet m r role pre a then acc &&& compactMeets a.2 else acc) compactFull

private def compactShort (m r role : Nat) (pre : List (Nat × Nat)) (compat eq : Nat) : Nat :=
  (compactFull ^^^ compactRows eq) &&& compat &&& compactMeet m r role pre

private def compactScan (m : Nat) : List Nat → List (Nat × Nat) → Nat → Nat → Bool
  | [], pre, _, _ => !completed m pre || paint (pre.map Prod.snd) (pre.map Prod.snd) []
  | role :: tail, pre, compat, eq =>
    (bitList 10 (compactShort m tail.length role pre compat eq) 0).all fun i =>
      let b := poolAt i
      !(looseAllowed m tail.length pre b && orderCandidate role pre b) ||
        compactScan m tail (pre ++ [(role,b)])
          (compat &&& (compactFull ^^^ compactIncompat b))
          (eq &&& (2047 ^^^ (b ^^^ (b >>> 1))))

private def fastCompactScan (m : Nat) (rs : List Nat) (pre : List (Nat × Nat)) : Bool :=
  compactScan m rs pre (compactCompat pre) (sameRows (pre.map Prod.snd))

private def Compress (original compact : Nat) : Prop :=
  ∀ i, i < 715 → compact.testBit i = original.testBit (poolAt i)

private theorem compressZero : Compress 0 0 := by
  intro i hi
  simp

private theorem compressOr {x y a b : Nat} (hx : Compress x a) (hy : Compress y b) :
    Compress (x ||| y) (a ||| b) := by
  intro i hi
  simp only [Nat.testBit_or, hx i hi, hy i hi]

private theorem compressAnd {x y a b : Nat} (hx : Compress x a) (hy : Compress y b) :
    Compress (x &&& y) (a &&& b) := by
  intro i hi
  simp only [Nat.testBit_and, hx i hi, hy i hi]

private theorem compressXor {x y a b : Nat} (hx : Compress x a) (hy : Compress y b) :
    Compress (x ^^^ y) (a ^^^ b) := by
  intro i hi
  simp only [Nat.testBit_xor, hx i hi, hy i hi]

private theorem compressFoldr {α : Type} (xs : List α) {a b : Nat} (base : Compress a b)
    {f g : α → Nat → Nat}
    (step : ∀ c x z, Compress x z → Compress (f c x) (g c z)) :
    Compress (xs.foldr f a) (xs.foldr g b) := by
  induction xs with
  | nil => exact base
  | cons c xs ih => exact step c _ _ ih

private theorem compactFull_bit {i : Nat} (hi : i < 715) : compactFull.testBit i = true := by
  have he : compactFull = (1 <<< 715) - 1 := by decide +kernel
  rw [he, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hi]

private theorem bitList_sound {k b offset j : Nat} (hj : j ∈ bitList k b offset) :
    ∃ i < 2^k, b.testBit i = true ∧ j = offset + i := by
  induction k generalizing b offset j with
  | zero =>
    by_cases h : b.testBit 0 = true
    · simp [bitList, h] at hj
      exact ⟨0, by decide, h, by simpa using hj⟩
    · simp [bitList, Bool.eq_false_iff.mpr h] at hj
  | succ k ih =>
    by_cases hz : b = 0
    · subst b
      simp [bitList] at hj
    simp only [bitList, beq_iff_eq, if_neg hz, List.mem_append] at hj
    rcases hj with hj | hj
    · obtain ⟨i, hi, hb, he⟩ := ih hj
      rw [Nat.testBit_and] at hb
      refine ⟨i, ?_, (Bool.and_eq_true_iff.mp hb).1, he⟩
      rw [pow_succ]
      omega
    · obtain ⟨i, hi, hb, he⟩ := ih hj
      refine ⟨2^k+i, ?_, ?_, by omega⟩
      · rw [pow_succ]
        omega
      · simpa [Nat.testBit_shiftRight, Nat.add_comm] using hb

set_option maxRecDepth 32768 in
private theorem compactCompat_append (pre : List (Nat × Nat)) (p : Nat × Nat) :
    compactCompat (pre ++ [p]) = compactCompat pre &&& (compactFull ^^^ compactIncompat p.2) := by
  induction pre with
  | nil =>
    change (compactFull ^^^ compactIncompat p.2) &&& compactFull =
      compactFull &&& (compactFull ^^^ compactIncompat p.2)
    exact Nat.and_comm _ _
  | cons a pre ih =>
    simp only [compactCompat, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, Nat.and_assoc]

private def prefixMasks (m : Nat) (rs : List Nat) : List (List Nat) :=
  (splitScan m 4 rs []).map (fun p => p.2.map Prod.snd)

private def checkPrefixes (m : Nat) (rs : List Nat) (ps : List (List Nat)) : Bool :=
  ps.all (fun p => fastCompactScan m (rs.drop 4) ((rs.take 4).zip p))

private theorem splitScan_masks_eq (m k : Nat) {rs ts : List Nat}
    (hlen : rs.length = ts.length) (htake : rs.take k = ts.take k)
    (pre : List (Nat × Nat)) :
    (splitScan m k rs pre).map (fun p => p.2.map Prod.snd) =
      (splitScan m k ts pre).map (fun p => p.2.map Prod.snd) := by
  induction k generalizing rs ts pre with
  | zero => simp [splitScan]
  | succ k ih =>
    cases rs with
    | nil =>
      have hnil : ts = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      subst ts
      rfl
    | cons r rs =>
      cases ts with
      | nil => simp at hlen
      | cons t ts =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.take_succ_cons, List.cons.injEq] at htake
        rcases htake with ⟨rfl, htake⟩
        simp only [splitScan, hlen, List.map_flatMap]
        congr 1
        funext b
        exact ih hlen htake _

private theorem prefixMasks_eq (m : Nat) {rs ts : List Nat}
    (hlen : rs.length = ts.length) (htake : rs.take 4 = ts.take 4) :
    prefixMasks m rs = prefixMasks m ts :=
  splitScan_masks_eq m 4 hlen htake []

private theorem checkPrefixes_append {m : Nat} {rs : List Nat} {ps qs : List (List Nat)}
    (hp : checkPrefixes m rs ps = true) (hq : checkPrefixes m rs qs = true) :
    checkPrefixes m rs (ps ++ qs) = true := by
  simp [checkPrefixes, List.all_append] at hp hq ⊢
  exact ⟨hp,hq⟩

private def p0Roles : List Nat := [17, 18, 19, 20, 21, 22, 23, 24]
private def p0Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p0Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p0Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p0Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 680], [3584, 2496, 1328, 776], [3584, 2496, 1328, 780], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 1164]]
private def p0Rows4 : List (List Nat) := [[3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 1316], [3584, 2496, 2104, 2054], [3584, 2496, 2104, 2055]]
private def p0Rows5 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 616]]
private def p0Rows6 : List (List Nat) := [[3840, 2240, 1200, 648], [3840, 2240, 1200, 652], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 1100], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p0Rows7 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 1188], [3840, 2240, 2104, 2054], [3840, 2240, 2104, 2055], [3840, 2272, 1168, 592], [3840, 2272, 1168, 600], [3840, 2272, 1168, 648], [3840, 2272, 1168, 652]]
private def p0Rows8 : List (List Nat) := [[3840, 2272, 1168, 1096], [3840, 2272, 1168, 1100], [3840, 2272, 1176, 592], [3840, 2272, 1176, 596], [3840, 2272, 1176, 644], [3840, 2272, 1176, 646], [3840, 2272, 1176, 1092], [3840, 2272, 1176, 1094]]
private def p0Rows9 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 1172], [3840, 2272, 2072, 2054], [3840, 2272, 2072, 2055], [3840, 2272, 2076, 1168], [3840, 2272, 2076, 1170], [3840, 2272, 2076, 2051]]
private def p1Roles : List Nat := [17, 18, 19, 20, 21, 22, 23, 24, 0]
private def p1Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p1Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p1Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p1Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 680], [3584, 2496, 1328, 776], [3584, 2496, 1328, 780], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 1164]]
private def p1Rows4 : List (List Nat) := [[3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 1316], [3584, 2496, 2104, 2054], [3584, 2496, 2104, 2055]]
private def p1Rows5 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 616]]
private def p1Rows6 : List (List Nat) := [[3840, 2240, 1200, 648], [3840, 2240, 1200, 652], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 1100], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p1Rows7 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 1188], [3840, 2240, 2104, 2054], [3840, 2240, 2104, 2055], [3840, 2272, 1168, 592], [3840, 2272, 1168, 600], [3840, 2272, 1168, 648], [3840, 2272, 1168, 652]]
private def p1Rows8 : List (List Nat) := [[3840, 2272, 1168, 1096], [3840, 2272, 1168, 1100], [3840, 2272, 1176, 592], [3840, 2272, 1176, 596], [3840, 2272, 1176, 644], [3840, 2272, 1176, 646], [3840, 2272, 1176, 1092], [3840, 2272, 1176, 1094]]
private def p1Rows9 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 1172], [3840, 2272, 2072, 2054], [3840, 2272, 2072, 2055], [3840, 2272, 2076, 1168], [3840, 2272, 2076, 1170], [3840, 2272, 2076, 2051]]
private def p2Roles : List Nat := [17, 18, 19, 20, 21, 22, 7, 7, 7]
private def p2Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p2Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p2Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p2Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 680], [3584, 2496, 1328, 776], [3584, 2496, 1328, 780], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 1164]]
private def p2Rows4 : List (List Nat) := [[3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 1316], [3584, 2496, 2104, 2054], [3584, 2496, 2104, 2055]]
private def p2Rows5 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 616]]
private def p2Rows6 : List (List Nat) := [[3840, 2240, 1200, 648], [3840, 2240, 1200, 652], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 1100], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p2Rows7 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 1188], [3840, 2240, 2104, 2054], [3840, 2240, 2104, 2055], [3840, 2272, 1168, 592], [3840, 2272, 1168, 600], [3840, 2272, 1168, 648], [3840, 2272, 1168, 652]]
private def p2Rows8 : List (List Nat) := [[3840, 2272, 1168, 1096], [3840, 2272, 1168, 1100], [3840, 2272, 1176, 592], [3840, 2272, 1176, 596], [3840, 2272, 1176, 644], [3840, 2272, 1176, 646], [3840, 2272, 1176, 1092], [3840, 2272, 1176, 1094]]
private def p2Rows9 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 1172], [3840, 2272, 2072, 2054], [3840, 2272, 2072, 2055], [3840, 2272, 2076, 1168], [3840, 2272, 2076, 1170], [3840, 2272, 2076, 2051]]
private def p3Roles : List Nat := [17, 18, 19, 20, 21, 22, 23, 24, 0, 0]
private def p3Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p3Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p3Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p3Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 680], [3584, 2496, 1328, 776], [3584, 2496, 1328, 780], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 1164]]
private def p3Rows4 : List (List Nat) := [[3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 1316], [3584, 2496, 2104, 2054], [3584, 2496, 2104, 2055]]
private def p3Rows5 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 616]]
private def p3Rows6 : List (List Nat) := [[3840, 2240, 1200, 648], [3840, 2240, 1200, 652], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 1100], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p3Rows7 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 1188], [3840, 2240, 2104, 2054], [3840, 2240, 2104, 2055], [3840, 2272, 1168, 592], [3840, 2272, 1168, 600], [3840, 2272, 1168, 648], [3840, 2272, 1168, 652]]
private def p3Rows8 : List (List Nat) := [[3840, 2272, 1168, 1096], [3840, 2272, 1168, 1100], [3840, 2272, 1176, 592], [3840, 2272, 1176, 644], [3840, 2272, 1176, 1092], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 1172], [3840, 2272, 2072, 2054]]
private def p3Rows9 : List (List Nat) := [[3840, 2272, 2072, 2055], [3840, 2272, 2076, 1168], [3840, 2272, 2076, 2051]]
private def p4Roles : List Nat := [17, 18, 19, 20, 21, 22, 7, 7, 7, 0]
private def p4Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p4Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p4Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p4Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 680], [3584, 2496, 1328, 776], [3584, 2496, 1328, 780], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 1164]]
private def p4Rows4 : List (List Nat) := [[3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 1316], [3584, 2496, 2104, 2054], [3584, 2496, 2104, 2055]]
private def p4Rows5 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 616]]
private def p4Rows6 : List (List Nat) := [[3840, 2240, 1200, 648], [3840, 2240, 1200, 652], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 1100], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p4Rows7 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 1188], [3840, 2240, 2104, 2054], [3840, 2240, 2104, 2055], [3840, 2272, 1168, 592], [3840, 2272, 1168, 600], [3840, 2272, 1168, 648], [3840, 2272, 1168, 652]]
private def p4Rows8 : List (List Nat) := [[3840, 2272, 1168, 1096], [3840, 2272, 1168, 1100], [3840, 2272, 1176, 592], [3840, 2272, 1176, 644], [3840, 2272, 1176, 1092], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 1172], [3840, 2272, 2072, 2054]]
private def p4Rows9 : List (List Nat) := [[3840, 2272, 2072, 2055], [3840, 2272, 2076, 1168], [3840, 2272, 2076, 2051]]
private def p5Roles : List Nat := [17, 18, 19, 20, 21, 6, 6, 6, 6, 6]
private def p5Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p5Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p5Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p5Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 680], [3584, 2496, 1328, 776], [3584, 2496, 1328, 780], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 1164]]
private def p5Rows4 : List (List Nat) := [[3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 1316], [3584, 2496, 2104, 2054], [3584, 2496, 2104, 2055]]
private def p5Rows5 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 616]]
private def p5Rows6 : List (List Nat) := [[3840, 2240, 1200, 648], [3840, 2240, 1200, 652], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 1100], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p5Rows7 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 1188], [3840, 2240, 2104, 2054], [3840, 2240, 2104, 2055], [3840, 2272, 1168, 592], [3840, 2272, 1168, 600], [3840, 2272, 1168, 648], [3840, 2272, 1168, 652]]
private def p5Rows8 : List (List Nat) := [[3840, 2272, 1168, 1096], [3840, 2272, 1168, 1100], [3840, 2272, 1176, 592], [3840, 2272, 1176, 644], [3840, 2272, 1176, 1092], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 1172], [3840, 2272, 2072, 2054]]
private def p5Rows9 : List (List Nat) := [[3840, 2272, 2072, 2055], [3840, 2272, 2076, 1168], [3840, 2272, 2076, 2051]]
private def p6Roles : List Nat := [17, 18, 19, 20, 5, 6, 5, 6, 5, 6]
private def p6Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p6Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p6Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p6Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 680], [3584, 2496, 1328, 776], [3584, 2496, 1328, 780], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 1164]]
private def p6Rows4 : List (List Nat) := [[3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 1316], [3584, 2496, 2104, 2054], [3584, 2496, 2104, 2055]]
private def p6Rows5 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 616]]
private def p6Rows6 : List (List Nat) := [[3840, 2240, 1200, 648], [3840, 2240, 1200, 652], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 1100], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p6Rows7 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 1188], [3840, 2240, 2104, 2054], [3840, 2240, 2104, 2055], [3840, 2272, 1168, 592], [3840, 2272, 1168, 600], [3840, 2272, 1168, 648], [3840, 2272, 1168, 652]]
private def p6Rows8 : List (List Nat) := [[3840, 2272, 1168, 1096], [3840, 2272, 1168, 1100], [3840, 2272, 1176, 592], [3840, 2272, 1176, 644], [3840, 2272, 1176, 1092], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 1172], [3840, 2272, 2072, 2054]]
private def p6Rows9 : List (List Nat) := [[3840, 2272, 2072, 2055], [3840, 2272, 2076, 1168], [3840, 2272, 2076, 2051]]
private def p7Roles : List Nat := [17, 18, 19, 20, 21, 22, 23, 24, 0, 0, 0]
private def p7Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p7Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p7Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p7Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p7Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p7Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p7Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p8Roles : List Nat := [17, 18, 19, 20, 21, 22, 7, 7, 7, 0, 0]
private def p8Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p8Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p8Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p8Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p8Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p8Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p8Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p9Roles : List Nat := [17, 18, 19, 20, 21, 6, 6, 6, 6, 6, 0]
private def p9Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p9Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p9Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p9Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p9Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p9Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p9Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p10Roles : List Nat := [17, 18, 19, 20, 5, 6, 5, 6, 5, 6, 0]
private def p10Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p10Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p10Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p10Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p10Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p10Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p10Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p11Roles : List Nat := [17, 18, 19, 20, 5, 5, 5, 5, 5, 5, 5]
private def p11Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p11Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p11Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p11Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p11Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p11Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p11Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p12Roles : List Nat := [17, 18, 19, 4, 5, 4, 5, 4, 5, 5, 5]
private def p12Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p12Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 720], [3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 1376, 2128], [3584, 2432, 1376, 2136]]
private def p12Rows2 : List (List Nat) := [[3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062]]
private def p12Rows3 : List (List Nat) := [[3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1312, 2096], [3584, 2496, 1312, 2104]]
private def p12Rows4 : List (List Nat) := [[3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 2088], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062]]
private def p12Rows5 : List (List Nat) := [[3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112]]
private def p12Rows6 : List (List Nat) := [[3840, 2240, 1184, 2096], [3840, 2240, 1184, 2104], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 2088], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192]]
private def p12Rows7 : List (List Nat) := [[3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062], [3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 1168, 2072]]
private def p12Rows8 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p13Roles : List Nat := [17, 18, 3, 4, 5, 3, 4, 5, 3, 4, 5]
private def p13Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p13Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 720], [3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 1376, 2128], [3584, 2432, 1376, 2136]]
private def p13Rows2 : List (List Nat) := [[3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062]]
private def p13Rows3 : List (List Nat) := [[3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1312, 2096], [3584, 2496, 1312, 2104]]
private def p13Rows4 : List (List Nat) := [[3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 2088], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062]]
private def p13Rows5 : List (List Nat) := [[3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112]]
private def p13Rows6 : List (List Nat) := [[3840, 2240, 1184, 2096], [3840, 2240, 1184, 2104], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 2088], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192]]
private def p13Rows7 : List (List Nat) := [[3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062], [3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 1168, 2072]]
private def p13Rows8 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p14Roles : List Nat := [17, 18, 19, 20, 21, 22, 23, 24, 0, 0, 0, 0]
private def p14Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p14Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p14Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p14Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p14Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p14Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p14Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p15Roles : List Nat := [17, 18, 19, 20, 21, 22, 7, 7, 7, 0, 0, 0]
private def p15Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p15Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p15Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p15Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p15Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p15Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p15Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p16Roles : List Nat := [17, 18, 19, 20, 21, 6, 6, 6, 6, 6, 0, 0]
private def p16Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p16Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p16Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p16Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p16Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p16Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p16Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p17Roles : List Nat := [17, 18, 19, 20, 5, 6, 5, 6, 5, 6, 0, 0]
private def p17Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p17Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p17Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p17Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p17Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p17Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p17Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p18Roles : List Nat := [17, 18, 19, 20, 5, 5, 5, 5, 5, 5, 5, 0]
private def p18Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 720]]
private def p18Rows1 : List (List Nat) := [[3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p18Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062], [3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792]]
private def p18Rows3 : List (List Nat) := [[3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060]]
private def p18Rows4 : List (List Nat) := [[3584, 2496, 2096, 2062], [3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104]]
private def p18Rows5 : List (List Nat) := [[3840, 2240, 1184, 1112], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192], [3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062]]
private def p18Rows6 : List (List Nat) := [[3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p19Roles : List Nat := [17, 18, 19, 4, 5, 4, 5, 4, 5, 5, 5, 0]
private def p19Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p19Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 720], [3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 1376, 2128], [3584, 2432, 1376, 2136]]
private def p19Rows2 : List (List Nat) := [[3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062]]
private def p19Rows3 : List (List Nat) := [[3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1312, 2096], [3584, 2496, 1312, 2104]]
private def p19Rows4 : List (List Nat) := [[3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 2088], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062]]
private def p19Rows5 : List (List Nat) := [[3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112]]
private def p19Rows6 : List (List Nat) := [[3840, 2240, 1184, 2096], [3840, 2240, 1184, 2104], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 2088], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192]]
private def p19Rows7 : List (List Nat) := [[3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062], [3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 1168, 2072]]
private def p19Rows8 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p20Roles : List Nat := [17, 18, 3, 4, 5, 3, 4, 5, 3, 4, 5, 0]
private def p20Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p20Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 720], [3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 1376, 2128], [3584, 2432, 1376, 2136]]
private def p20Rows2 : List (List Nat) := [[3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062]]
private def p20Rows3 : List (List Nat) := [[3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1312, 2096], [3584, 2496, 1312, 2104]]
private def p20Rows4 : List (List Nat) := [[3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 2088], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062]]
private def p20Rows5 : List (List Nat) := [[3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112]]
private def p20Rows6 : List (List Nat) := [[3840, 2240, 1184, 2096], [3840, 2240, 1184, 2104], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 2088], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192]]
private def p20Rows7 : List (List Nat) := [[3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062], [3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 1168, 2072]]
private def p20Rows8 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p21Roles : List Nat := [17, 18, 19, 4, 4, 4, 4, 4, 4, 4, 4, 4]
private def p21Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p21Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 720], [3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 1376, 2128], [3584, 2432, 1376, 2136]]
private def p21Rows2 : List (List Nat) := [[3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062]]
private def p21Rows3 : List (List Nat) := [[3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1312, 2096], [3584, 2496, 1312, 2104]]
private def p21Rows4 : List (List Nat) := [[3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 2088], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062]]
private def p21Rows5 : List (List Nat) := [[3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112]]
private def p21Rows6 : List (List Nat) := [[3840, 2240, 1184, 2096], [3840, 2240, 1184, 2104], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 2088], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192]]
private def p21Rows7 : List (List Nat) := [[3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062], [3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 1168, 2072]]
private def p21Rows8 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p22Roles : List Nat := [17, 18, 3, 4, 3, 4, 3, 4, 4, 4, 4, 4]
private def p22Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p22Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 720], [3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 1376, 2128], [3584, 2432, 1376, 2136]]
private def p22Rows2 : List (List Nat) := [[3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062]]
private def p22Rows3 : List (List Nat) := [[3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1312, 2096], [3584, 2496, 1312, 2104]]
private def p22Rows4 : List (List Nat) := [[3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 2088], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062]]
private def p22Rows5 : List (List Nat) := [[3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112]]
private def p22Rows6 : List (List Nat) := [[3840, 2240, 1184, 2096], [3840, 2240, 1184, 2104], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 2088], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192]]
private def p22Rows7 : List (List Nat) := [[3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062], [3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 1168, 2072]]
private def p22Rows8 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p23Roles : List Nat := [17, 18, 3, 4, 3, 4, 3, 4, 3, 4, 3, 4]
private def p23Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p23Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 720], [3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 1376, 2128], [3584, 2432, 1376, 2136]]
private def p23Rows2 : List (List Nat) := [[3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062]]
private def p23Rows3 : List (List Nat) := [[3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1312, 2096], [3584, 2496, 1312, 2104]]
private def p23Rows4 : List (List Nat) := [[3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 2088], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062]]
private def p23Rows5 : List (List Nat) := [[3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112]]
private def p23Rows6 : List (List Nat) := [[3840, 2240, 1184, 2096], [3840, 2240, 1184, 2104], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 2088], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192]]
private def p23Rows7 : List (List Nat) := [[3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062], [3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 1168, 2072]]
private def p23Rows8 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p24Roles : List Nat := [17, 2, 3, 4, 2, 3, 4, 2, 3, 4, 4, 4]
private def p24Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p24Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 720], [3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 1376, 2128], [3584, 2432, 1376, 2136]]
private def p24Rows2 : List (List Nat) := [[3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062]]
private def p24Rows3 : List (List Nat) := [[3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1312, 2096], [3584, 2496, 1312, 2104]]
private def p24Rows4 : List (List Nat) := [[3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 2088], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062]]
private def p24Rows5 : List (List Nat) := [[3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112]]
private def p24Rows6 : List (List Nat) := [[3840, 2240, 1184, 2096], [3840, 2240, 1184, 2104], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 2088], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192]]
private def p24Rows7 : List (List Nat) := [[3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062], [3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 1168, 2072]]
private def p24Rows8 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p25Roles : List Nat := [1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 3, 4]
private def p25Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p25Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 720], [3584, 2432, 1376, 784], [3584, 2432, 1376, 792], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 1176], [3584, 2432, 1376, 2128], [3584, 2432, 1376, 2136]]
private def p25Rows2 : List (List Nat) := [[3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 1352], [3584, 2432, 2160, 2060], [3584, 2432, 2160, 2062]]
private def p25Rows3 : List (List Nat) := [[3584, 2496, 1312, 672], [3584, 2496, 1312, 688], [3584, 2496, 1312, 784], [3584, 2496, 1312, 792], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 1176], [3584, 2496, 1312, 2096], [3584, 2496, 1312, 2104]]
private def p25Rows4 : List (List Nat) := [[3584, 2496, 1328, 672], [3584, 2496, 1328, 776], [3584, 2496, 1328, 1160], [3584, 2496, 1328, 2088], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 1320], [3584, 2496, 2096, 2060], [3584, 2496, 2096, 2062]]
private def p25Rows5 : List (List Nat) := [[3584, 2496, 2104, 1312], [3584, 2496, 2104, 2054], [3840, 2240, 1184, 608], [3840, 2240, 1184, 624], [3840, 2240, 1184, 656], [3840, 2240, 1184, 664], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 1112]]
private def p25Rows6 : List (List Nat) := [[3840, 2240, 1184, 2096], [3840, 2240, 1184, 2104], [3840, 2240, 1200, 608], [3840, 2240, 1200, 648], [3840, 2240, 1200, 1096], [3840, 2240, 1200, 2088], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 1192]]
private def p25Rows7 : List (List Nat) := [[3840, 2240, 2096, 2060], [3840, 2240, 2096, 2062], [3840, 2240, 2104, 1184], [3840, 2240, 2104, 2054], [3840, 2272, 1168, 592], [3840, 2272, 1168, 648], [3840, 2272, 1168, 1096], [3840, 2272, 1168, 2072]]
private def p25Rows8 : List (List Nat) := [[3840, 2272, 2072, 1168], [3840, 2272, 2072, 2054]]
private def p26Roles : List Nat := [17, 18, 19, 20, 21, 22, 23, 24, 0, 0, 0, 0, 0]
private def p26Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 784]]
private def p26Rows1 : List (List Nat) := [[3584, 2432, 1376, 1168], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672]]
private def p26Rows2 : List (List Nat) := [[3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060], [3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 2096, 1184]]
private def p26Rows3 : List (List Nat) := [[3840, 2240, 2096, 2060]]
private def p27Roles : List Nat := [17, 18, 19, 20, 21, 22, 7, 7, 7, 0, 0, 0, 0]
private def p27Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 784]]
private def p27Rows1 : List (List Nat) := [[3584, 2432, 1376, 1168], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672]]
private def p27Rows2 : List (List Nat) := [[3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060], [3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 2096, 1184]]
private def p27Rows3 : List (List Nat) := [[3840, 2240, 2096, 2060]]
private def p28Roles : List Nat := [17, 18, 19, 20, 21, 6, 6, 6, 6, 6, 0, 0, 0]
private def p28Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 784]]
private def p28Rows1 : List (List Nat) := [[3584, 2432, 1376, 1168], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672]]
private def p28Rows2 : List (List Nat) := [[3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060], [3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 2096, 1184]]
private def p28Rows3 : List (List Nat) := [[3840, 2240, 2096, 2060]]
private def p29Roles : List Nat := [17, 18, 19, 20, 5, 6, 5, 6, 5, 6, 0, 0, 0]
private def p29Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 784]]
private def p29Rows1 : List (List Nat) := [[3584, 2432, 1376, 1168], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672]]
private def p29Rows2 : List (List Nat) := [[3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060], [3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 2096, 1184]]
private def p29Rows3 : List (List Nat) := [[3840, 2240, 2096, 2060]]
private def p30Roles : List Nat := [17, 18, 19, 20, 5, 5, 5, 5, 5, 5, 5, 0, 0]
private def p30Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1376, 704], [3584, 2432, 1376, 784]]
private def p30Rows1 : List (List Nat) := [[3584, 2432, 1376, 1168], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672]]
private def p30Rows2 : List (List Nat) := [[3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060], [3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 2096, 1184]]
private def p30Rows3 : List (List Nat) := [[3840, 2240, 2096, 2060]]
private def p31Roles : List Nat := [17, 18, 19, 4, 5, 4, 5, 4, 5, 5, 5, 0, 0]
private def p31Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p31Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 784], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p31Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 2096], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060]]
private def p31Rows3 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p32Roles : List Nat := [17, 18, 3, 4, 5, 3, 4, 5, 3, 4, 5, 0, 0]
private def p32Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p32Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 784], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p32Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 2096], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060]]
private def p32Rows3 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p33Roles : List Nat := [17, 18, 19, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0]
private def p33Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p33Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 784], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p33Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 2096], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060]]
private def p33Rows3 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p34Roles : List Nat := [17, 18, 3, 4, 3, 4, 3, 4, 4, 4, 4, 4, 0]
private def p34Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p34Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 784], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p34Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 2096], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060]]
private def p34Rows3 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p35Roles : List Nat := [17, 18, 3, 4, 3, 4, 3, 4, 3, 4, 3, 4, 0]
private def p35Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p35Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 784], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p35Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 2096], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060]]
private def p35Rows3 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p36Roles : List Nat := [17, 2, 3, 4, 2, 3, 4, 2, 3, 4, 4, 4, 0]
private def p36Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p36Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 784], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p36Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 2096], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060]]
private def p36Rows3 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p37Roles : List Nat := [1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 3, 4, 0]
private def p37Rows0 : List (List Nat) := [[3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160]]
private def p37Rows1 : List (List Nat) := [[3584, 2432, 1376, 704], [3584, 2432, 1376, 784], [3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p37Rows2 : List (List Nat) := [[3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1168], [3584, 2496, 1312, 2096], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060]]
private def p37Rows3 : List (List Nat) := [[3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p39Roles : List Nat := [17, 2, 3, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3]
private def p39Rows0 : List (List Nat) := [[3584, 2432, 1344, 608], [3584, 2432, 1344, 624], [3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1072], [3584, 2432, 1344, 1080]]
private def p39Rows1 : List (List Nat) := [[3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160], [3584, 2432, 1376, 592], [3584, 2432, 1376, 704], [3584, 2432, 1376, 784], [3584, 2432, 1376, 1048]]
private def p39Rows2 : List (List Nat) := [[3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 1104], [3584, 2432, 2144, 1112], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p39Rows3 : List (List Nat) := [[3584, 2432, 2160, 1096], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 560], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1048], [3584, 2496, 1312, 1168]]
private def p39Rows4 : List (List Nat) := [[3584, 2496, 1312, 2096], [3584, 2496, 2096, 1064], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060], [3840, 2240, 1184, 560], [3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1048]]
private def p39Rows5 : List (List Nat) := [[3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 1064], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p40Roles : List Nat := [17, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 3, 3]
private def p40Rows0 : List (List Nat) := [[3584, 2432, 1344, 608], [3584, 2432, 1344, 624], [3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816], [3584, 2432, 1344, 1072], [3584, 2432, 1344, 1080]]
private def p40Rows1 : List (List Nat) := [[3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160], [3584, 2432, 1376, 592], [3584, 2432, 1376, 704], [3584, 2432, 1376, 784], [3584, 2432, 1376, 1048]]
private def p40Rows2 : List (List Nat) := [[3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 1104], [3584, 2432, 2144, 1112], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p40Rows3 : List (List Nat) := [[3584, 2432, 2160, 1096], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 560], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1048], [3584, 2496, 1312, 1168]]
private def p40Rows4 : List (List Nat) := [[3584, 2496, 1312, 2096], [3584, 2496, 2096, 1064], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060], [3840, 2240, 1184, 560], [3840, 2240, 1184, 608], [3840, 2240, 1184, 656], [3840, 2240, 1184, 1048]]
private def p40Rows5 : List (List Nat) := [[3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 1064], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p41Roles : List Nat := [1, 2, 3, 1, 2, 3, 1, 2, 3, 3, 3, 3, 3]
private def p41Rows0 : List (List Nat) := [[3584, 2432, 1344, 224], [3584, 2432, 1344, 240], [3584, 2432, 1344, 304], [3584, 2432, 1344, 312], [3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816]]
private def p41Rows1 : List (List Nat) := [[3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160], [3584, 2432, 1376, 208], [3584, 2432, 1376, 280], [3584, 2432, 1376, 704], [3584, 2432, 1376, 784]]
private def p41Rows2 : List (List Nat) := [[3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 336], [3584, 2432, 2144, 344], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p41Rows3 : List (List Nat) := [[3584, 2432, 2160, 328], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 176], [3584, 2496, 1312, 280], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1168]]
private def p41Rows4 : List (List Nat) := [[3584, 2496, 1312, 2096], [3584, 2496, 2096, 296], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060], [3840, 2240, 1184, 112], [3840, 2240, 1184, 152], [3840, 2240, 1184, 608], [3840, 2240, 1184, 656]]
private def p41Rows5 : List (List Nat) := [[3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 168], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private def p42Roles : List Nat := [1, 2, 3, 1, 2, 3, 1, 2, 3, 2, 3, 2, 3]
private def p42Rows0 : List (List Nat) := [[3584, 2432, 1344, 224], [3584, 2432, 1344, 240], [3584, 2432, 1344, 304], [3584, 2432, 1344, 312], [3584, 2432, 1344, 704], [3584, 2432, 1344, 736], [3584, 2432, 1344, 800], [3584, 2432, 1344, 816]]
private def p42Rows1 : List (List Nat) := [[3584, 2432, 1344, 1184], [3584, 2432, 1344, 1200], [3584, 2432, 1344, 2144], [3584, 2432, 1344, 2160], [3584, 2432, 1376, 208], [3584, 2432, 1376, 280], [3584, 2432, 1376, 704], [3584, 2432, 1376, 784]]
private def p42Rows2 : List (List Nat) := [[3584, 2432, 1376, 1168], [3584, 2432, 1376, 2128], [3584, 2432, 2144, 336], [3584, 2432, 2144, 344], [3584, 2432, 2144, 1344], [3584, 2432, 2144, 1360], [3584, 2432, 2144, 2072], [3584, 2432, 2144, 2076]]
private def p42Rows3 : List (List Nat) := [[3584, 2432, 2160, 328], [3584, 2432, 2160, 1344], [3584, 2432, 2160, 2060], [3584, 2496, 1312, 176], [3584, 2496, 1312, 280], [3584, 2496, 1312, 672], [3584, 2496, 1312, 784], [3584, 2496, 1312, 1168]]
private def p42Rows4 : List (List Nat) := [[3584, 2496, 1312, 2096], [3584, 2496, 2096, 296], [3584, 2496, 2096, 1312], [3584, 2496, 2096, 2060], [3840, 2240, 1184, 112], [3840, 2240, 1184, 152], [3840, 2240, 1184, 608], [3840, 2240, 1184, 656]]
private def p42Rows5 : List (List Nat) := [[3840, 2240, 1184, 1104], [3840, 2240, 1184, 2096], [3840, 2240, 2096, 168], [3840, 2240, 2096, 1184], [3840, 2240, 2096, 2060]]
private theorem twoSingleton_no_thirteen {L T : Finset Block} (hL : QuadFrame L)
    (hTL : T ⊆ large L) (hT : T.card = 13) {A B : Block}
    (hA : A ∈ T) (hB : B ∈ T) (hAB : A ≠ B) (hmeet : (A ∩ B).Nonempty)
    (hAmeet : ∀ C ∈ T, C ≠ A → C ≠ B → (A ∩ C).Nonempty)
    (hBmeet : ∀ C ∈ T, C ≠ A → C ≠ B → (B ∩ C).Nonempty) : False := by
  classical
  obtain ⟨x, hx⟩ := hmeet
  obtain ⟨hxA,hxB⟩ := mem_inter.mp hx
  have inL {C : Block} (h : C ∈ T) : C ∈ L := (mem_filter.mp (hTL h)).1
  have larg {C : Block} (h : C ∈ T) : 3 ≤ C.card := (mem_filter.mp (hTL h)).2
  have common {C D : Block} (hC : C ∈ T) (hD : D ∈ T) (hne : C ≠ D)
      {u v : Point} (hu : u ∈ C ∩ D) (hv : v ∈ C ∩ D) : u = v :=
    Finset.card_le_one_iff.mp (QuadFrame.linear hL C (inL hC) D (inL hD) hne) hu hv
  let J := (T.erase A).erase B
  let S := J.filter fun C => x ∈ C
  let D := J.filter fun C => x ∉ C
  have hJ : J.card = 11 := by
    have hB' : B ∈ T.erase A := mem_erase.mpr ⟨hAB.symm,hB⟩
    change ((T.erase A).erase B).card = 11
    rw [card_erase_of_mem hB', card_erase_of_mem hA, hT]
  have memJ {C : Block} (hC : C ∈ J) : C ∈ T ∧ C ≠ A ∧ C ≠ B := by
    obtain ⟨hneB,hC'⟩ := mem_erase.mp hC
    obtain ⟨hneA,hC''⟩ := mem_erase.mp hC'
    exact ⟨hC'',hneA,hneB⟩
  have hSdisj : Set.PairwiseDisjoint (S : Set Block) (fun C => C.erase x) := by
    intro C hC E hE hne
    obtain ⟨hCJ,hxC⟩ := mem_filter.mp hC
    obtain ⟨hEJ,hxE⟩ := mem_filter.mp hE
    rw [Function.onFun, Finset.disjoint_left]
    intro y hyC hyE
    obtain ⟨hne',hyC'⟩ := mem_erase.mp hyC
    have hyE' := (mem_erase.mp hyE).2
    exact hne' (common (memJ hCJ).1 (memJ hEJ).1 hne
      (mem_inter.mpr ⟨hyC',hyE'⟩) (mem_inter.mpr ⟨hxC,hxE⟩))
  have hSout : S.biUnion (fun C => C.erase x) ⊆ (univ : Finset Point) \ A := by
    intro y hy
    obtain ⟨C,hC,hyC⟩ := mem_biUnion.mp hy
    obtain ⟨hne,hyC'⟩ := mem_erase.mp hyC
    obtain ⟨hCJ,hxC⟩ := mem_filter.mp hC
    refine mem_sdiff.mpr ⟨mem_univ _, fun hyA => ?_⟩
    exact hne (common hA (memJ hCJ).1 (memJ hCJ).2.1.symm
      (mem_inter.mpr ⟨hyA,hyC'⟩) (mem_inter.mpr ⟨hxA,hxC⟩))
  have h9 : ((univ : Finset Point) \ A).card ≤ 9 := by
    have h12 : (univ : Finset Point).card = 12 := by decide
    rw [card_sdiff_of_subset (subset_univ A),h12]
    have hh := larg hA
    omega
  have hS : S.card ≤ 4 := by
    have hh : ∑ C ∈ S, 2 ≤ ∑ C ∈ S, (C.erase x).card := by
      apply Finset.sum_le_sum
      intro C hC
      obtain ⟨hCJ,hxC⟩ := mem_filter.mp hC
      have h3 := larg (memJ hCJ).1
      rw [card_erase_of_mem hxC]
      omega
    have h2S : S.card * 2 ≤ (S.biUnion fun C => C.erase x).card := by
      simpa only [Finset.sum_const, Nat.nsmul_eq_mul, ← card_biUnion hSdisj] using hh
    have hh' := (card_le_card hSout).trans h9
    omega
  let atMeet (P C : Block) : Point := if h : (P ∩ C).Nonempty then h.choose else x
  have atMeet_mem {P C : Block} (h : (P ∩ C).Nonempty) : atMeet P C ∈ P ∩ C := by
    unfold atMeet
    rw [dif_pos h]
    exact h.choose_spec
  let f (C : Block) : Point × Point := (atMeet A C, atMeet B C)
  have f_mem {C : Block} (hC : C ∈ D) :
      f C ∈ (A.erase x) ×ˢ (B.erase x) ∧ (f C).1 ∈ C ∧ (f C).2 ∈ C := by
    obtain ⟨hCJ,hxn⟩ := mem_filter.mp hC
    obtain ⟨hCT,hCA,hCB⟩ := memJ hCJ
    have h₁ := mem_inter.mp (atMeet_mem (hAmeet C hCT hCA hCB))
    have h₂ := mem_inter.mp (atMeet_mem (hBmeet C hCT hCA hCB))
    exact ⟨mem_product.mpr ⟨mem_erase.mpr ⟨fun h => hxn (h ▸ h₁.2),h₁.1⟩,
      mem_erase.mpr ⟨fun h => hxn (h ▸ h₂.2),h₂.1⟩⟩,h₁.2,h₂.2⟩
  have hDcard : D.card ≤ (A.erase x).card * (B.erase x).card := by
    rw [← card_product]
    apply card_le_card_of_injOn f (fun _ h => (f_mem h).1)
    intro C hC E hE he
    obtain ⟨hCF,hC₁,hC₂⟩ := f_mem hC
    obtain ⟨_,hE₁,hE₂⟩ := f_mem hE
    by_contra hne
    have h₁ : (f C).1 ∈ C ∩ E := mem_inter.mpr ⟨hC₁,congrArg Prod.fst he ▸ hE₁⟩
    have h₂ : (f C).2 ∈ C ∩ E := mem_inter.mpr ⟨hC₂,congrArg Prod.snd he ▸ hE₂⟩
    have hf := common (memJ (mem_filter.mp hC).1).1 (memJ (mem_filter.mp hE).1).1 hne h₁ h₂
    obtain ⟨hFA,hFB⟩ := mem_product.mp hCF
    have hEq := common hA hB hAB
      (mem_inter.mpr ⟨(mem_erase.mp hFA).2,hf ▸ (mem_erase.mp hFB).2⟩) hx
    exact (mem_erase.mp hFA).1 hEq
  have hboth : ¬ (A.card = 4 ∧ B.card = 4) := by
    rintro ⟨hA4,hB4⟩
    have hquad : ({A,B} : Finset Block) ⊆ L.filter (fun b => b.card = 4) := by
      simp [insert_subset_iff, mem_filter, inL hA, inL hB,hA4,hB4]
    have hq := card_le_card hquad
    simp [hAB] at hq
    have hsize := card_le_card hTL
    have hb := QuadFrame.budget hL
    omega
  have hAmax := QuadFrame.maxSize hL A (inL hA)
  have hBmax := QuadFrame.maxSize hL B (inL hB)
  have h6 : (A.erase x).card * (B.erase x).card ≤ 6 := by
    rw [card_erase_of_mem hxA,card_erase_of_mem hxB]
    by_cases hA4 : A.card = 4
    · have hh : B.card - 1 ≤ 2 := by omega
      exact (Nat.mul_le_mul (show A.card - 1 ≤ 3 by omega) hh).trans (by decide)
    · have hh : A.card - 1 ≤ 2 := by omega
      exact (Nat.mul_le_mul hh (show B.card - 1 ≤ 3 by omega)).trans (by decide)
  have hpartition : S.card + D.card = J.card := card_filter_add_card_filter_not (s := J) (fun C => x ∈ C)
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk1 :
    ((List.range 715).map poolAt = pool) ∧
    (checkPrefixes 8 p0Roles p0Rows2 = true) ∧
    (checkPrefixes 8 p0Roles p0Rows6 = true) ∧
    (prefixMasks 8 p0Roles = (p0Rows0 ++ p0Rows1 ++ p0Rows2 ++ p0Rows3 ++ p0Rows4 ++ p0Rows5 ++ p0Rows6 ++ p0Rows7 ++ p0Rows8 ++ p0Rows9)) ∧
    (checkPrefixes 9 p1Roles p1Rows3 = true) ∧
    (checkPrefixes 9 p1Roles p1Rows7 = true) ∧
    (checkPrefixes 9 p2Roles p2Rows0 = true) ∧
    (checkPrefixes 9 p2Roles p2Rows4 = true) ∧
    (checkPrefixes 9 p2Roles p2Rows8 = true) ∧
    (checkPrefixes 10 p3Roles p3Rows1 = true) ∧
    (checkPrefixes 10 p3Roles p3Rows5 = true) ∧
    (checkPrefixes 10 p3Roles p3Rows9 = true) ∧
    (checkPrefixes 10 p4Roles p4Rows2 = true) ∧
    (checkPrefixes 10 p4Roles p4Rows6 = true) ∧
    (prefixMasks 10 p4Roles = (p4Rows0 ++ p4Rows1 ++ p4Rows2 ++ p4Rows3 ++ p4Rows4 ++ p4Rows5 ++ p4Rows6 ++ p4Rows7 ++ p4Rows8 ++ p4Rows9)) ∧
    (checkPrefixes 10 p5Roles p5Rows3 = true) ∧
    (checkPrefixes 10 p5Roles p5Rows7 = true) ∧
    (checkPrefixes 10 p6Roles p6Rows0 = true) ∧
    (checkPrefixes 10 p6Roles p6Rows4 = true) ∧
    (checkPrefixes 10 p6Roles p6Rows8 = true) ∧
    (checkPrefixes 11 p7Roles p7Rows1 = true) ∧
    (checkPrefixes 11 p7Roles p7Rows5 = true) ∧
    (checkPrefixes 11 p8Roles p8Rows1 = true) ∧
    (checkPrefixes 11 p8Roles p8Rows5 = true) ∧
    (checkPrefixes 11 p9Roles p9Rows1 = true) ∧
    (checkPrefixes 11 p9Roles p9Rows5 = true) ∧
    (checkPrefixes 11 p10Roles p10Rows1 = true) ∧
    (checkPrefixes 11 p10Roles p10Rows5 = true) ∧
    (checkPrefixes 11 p11Roles p11Rows1 = true) ∧
    (checkPrefixes 11 p11Roles p11Rows5 = true) ∧
    (checkPrefixes 11 p12Roles p12Rows1 = true) ∧
    (checkPrefixes 11 p12Roles p12Rows5 = true) ∧
    (prefixMasks 11 p12Roles = (p12Rows0 ++ p12Rows1 ++ p12Rows2 ++ p12Rows3 ++ p12Rows4 ++ p12Rows5 ++ p12Rows6 ++ p12Rows7 ++ p12Rows8)) ∧
    (checkPrefixes 11 p13Roles p13Rows3 = true) ∧
    (checkPrefixes 11 p13Roles p13Rows7 = true) ∧
    (checkPrefixes 12 p14Roles p14Rows1 = true) ∧
    (checkPrefixes 12 p14Roles p14Rows5 = true) ∧
    (checkPrefixes 12 p15Roles p15Rows1 = true) ∧
    (checkPrefixes 12 p15Roles p15Rows5 = true) ∧
    (checkPrefixes 12 p16Roles p16Rows1 = true) ∧
    (checkPrefixes 12 p16Roles p16Rows5 = true) ∧
    (checkPrefixes 12 p17Roles p17Rows1 = true) ∧
    (checkPrefixes 12 p17Roles p17Rows5 = true) ∧
    (checkPrefixes 12 p18Roles p18Rows1 = true) ∧
    (checkPrefixes 12 p18Roles p18Rows5 = true) ∧
    (checkPrefixes 12 p19Roles p19Rows1 = true) ∧
    (checkPrefixes 12 p19Roles p19Rows5 = true) ∧
    (prefixMasks 12 p19Roles = (p19Rows0 ++ p19Rows1 ++ p19Rows2 ++ p19Rows3 ++ p19Rows4 ++ p19Rows5 ++ p19Rows6 ++ p19Rows7 ++ p19Rows8)) ∧
    (checkPrefixes 12 p20Roles p20Rows3 = true) ∧
    (checkPrefixes 12 p20Roles p20Rows7 = true) ∧
    (checkPrefixes 12 p21Roles p21Rows1 = true) ∧
    (checkPrefixes 12 p21Roles p21Rows5 = true) ∧
    (prefixMasks 12 p21Roles = (p21Rows0 ++ p21Rows1 ++ p21Rows2 ++ p21Rows3 ++ p21Rows4 ++ p21Rows5 ++ p21Rows6 ++ p21Rows7 ++ p21Rows8)) ∧
    (checkPrefixes 12 p22Roles p22Rows3 = true) ∧
    (checkPrefixes 12 p22Roles p22Rows7 = true) ∧
    (checkPrefixes 12 p23Roles p23Rows1 = true) ∧
    (checkPrefixes 12 p23Roles p23Rows5 = true) ∧
    (prefixMasks 12 p23Roles = (p23Rows0 ++ p23Rows1 ++ p23Rows2 ++ p23Rows3 ++ p23Rows4 ++ p23Rows5 ++ p23Rows6 ++ p23Rows7 ++ p23Rows8)) ∧
    (checkPrefixes 12 p24Roles p24Rows3 = true) ∧
    (checkPrefixes 12 p24Roles p24Rows7 = true) ∧
    (checkPrefixes 12 p25Roles p25Rows1 = true) ∧
    (checkPrefixes 12 p25Roles p25Rows5 = true) ∧
    (prefixMasks 12 p25Roles = (p25Rows0 ++ p25Rows1 ++ p25Rows2 ++ p25Rows3 ++ p25Rows4 ++ p25Rows5 ++ p25Rows6 ++ p25Rows7 ++ p25Rows8)) ∧
    (checkPrefixes 13 p26Roles p26Rows3 = true) ∧
    (checkPrefixes 13 p27Roles p27Rows2 = true) ∧
    (checkPrefixes 13 p28Roles p28Rows1 = true) ∧
    (checkPrefixes 13 p29Roles p29Rows0 = true) ∧
    (prefixMasks 13 p29Roles = (p29Rows0 ++ p29Rows1 ++ p29Rows2 ++ p29Rows3)) ∧
    (checkPrefixes 13 p30Roles p30Rows3 = true) ∧
    (checkPrefixes 13 p31Roles p31Rows2 = true) ∧
    (checkPrefixes 13 p32Roles p32Rows1 = true) ∧
    (checkPrefixes 13 p33Roles p33Rows0 = true) ∧
    (prefixMasks 13 p33Roles = (p33Rows0 ++ p33Rows1 ++ p33Rows2 ++ p33Rows3)) ∧
    (checkPrefixes 13 p34Roles p34Rows3 = true) ∧
    (checkPrefixes 13 p35Roles p35Rows2 = true) ∧
    (checkPrefixes 13 p36Roles p36Rows1 = true) ∧
    (checkPrefixes 13 p37Roles p37Rows0 = true) ∧
    (prefixMasks 13 p37Roles = (p37Rows0 ++ p37Rows1 ++ p37Rows2 ++ p37Rows3)) ∧
    (checkPrefixes 13 p39Roles p39Rows3 = true) ∧
    (checkPrefixes 13 p40Roles p40Rows0 = true) ∧
    (checkPrefixes 13 p40Roles p40Rows4 = true) ∧
    (checkPrefixes 13 p41Roles p41Rows1 = true) ∧
    (checkPrefixes 13 p41Roles p41Rows5 = true) ∧
    (checkPrefixes 13 p42Roles p42Rows2 = true) ∧
    (prefixMasks 13 p42Roles = (p42Rows0 ++ p42Rows1 ++ p42Rows2 ++ p42Rows3 ++ p42Rows4 ++ p42Rows5)) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk2 :
    ((List.range 12).all (fun n => (List.range 715).all
    (fun i => (compactPoint n).testBit i == (poolAt i).testBit n)) = true) ∧
    (checkPrefixes 8 p0Roles p0Rows3 = true) ∧
    (checkPrefixes 8 p0Roles p0Rows7 = true) ∧
    (checkPrefixes 9 p1Roles p1Rows0 = true) ∧
    (checkPrefixes 9 p1Roles p1Rows4 = true) ∧
    (checkPrefixes 9 p1Roles p1Rows8 = true) ∧
    (checkPrefixes 9 p2Roles p2Rows1 = true) ∧
    (checkPrefixes 9 p2Roles p2Rows5 = true) ∧
    (checkPrefixes 9 p2Roles p2Rows9 = true) ∧
    (checkPrefixes 10 p3Roles p3Rows2 = true) ∧
    (checkPrefixes 10 p3Roles p3Rows6 = true) ∧
    (prefixMasks 10 p3Roles = (p3Rows0 ++ p3Rows1 ++ p3Rows2 ++ p3Rows3 ++ p3Rows4 ++ p3Rows5 ++ p3Rows6 ++ p3Rows7 ++ p3Rows8 ++ p3Rows9)) ∧
    (checkPrefixes 10 p4Roles p4Rows3 = true) ∧
    (checkPrefixes 10 p4Roles p4Rows7 = true) ∧
    (checkPrefixes 10 p5Roles p5Rows0 = true) ∧
    (checkPrefixes 10 p5Roles p5Rows4 = true) ∧
    (checkPrefixes 10 p5Roles p5Rows8 = true) ∧
    (checkPrefixes 10 p6Roles p6Rows1 = true) ∧
    (checkPrefixes 10 p6Roles p6Rows5 = true) ∧
    (checkPrefixes 10 p6Roles p6Rows9 = true) ∧
    (checkPrefixes 11 p7Roles p7Rows2 = true) ∧
    (checkPrefixes 11 p7Roles p7Rows6 = true) ∧
    (checkPrefixes 11 p8Roles p8Rows2 = true) ∧
    (checkPrefixes 11 p8Roles p8Rows6 = true) ∧
    (checkPrefixes 11 p9Roles p9Rows2 = true) ∧
    (checkPrefixes 11 p9Roles p9Rows6 = true) ∧
    (checkPrefixes 11 p10Roles p10Rows2 = true) ∧
    (checkPrefixes 11 p10Roles p10Rows6 = true) ∧
    (checkPrefixes 11 p11Roles p11Rows2 = true) ∧
    (checkPrefixes 11 p11Roles p11Rows6 = true) ∧
    (checkPrefixes 11 p12Roles p12Rows2 = true) ∧
    (checkPrefixes 11 p12Roles p12Rows6 = true) ∧
    (checkPrefixes 11 p13Roles p13Rows0 = true) ∧
    (checkPrefixes 11 p13Roles p13Rows4 = true) ∧
    (checkPrefixes 11 p13Roles p13Rows8 = true) ∧
    (checkPrefixes 12 p14Roles p14Rows2 = true) ∧
    (checkPrefixes 12 p14Roles p14Rows6 = true) ∧
    (checkPrefixes 12 p15Roles p15Rows2 = true) ∧
    (checkPrefixes 12 p15Roles p15Rows6 = true) ∧
    (checkPrefixes 12 p16Roles p16Rows2 = true) ∧
    (checkPrefixes 12 p16Roles p16Rows6 = true) ∧
    (checkPrefixes 12 p17Roles p17Rows2 = true) ∧
    (checkPrefixes 12 p17Roles p17Rows6 = true) ∧
    (checkPrefixes 12 p18Roles p18Rows2 = true) ∧
    (checkPrefixes 12 p18Roles p18Rows6 = true) ∧
    (checkPrefixes 12 p19Roles p19Rows2 = true) ∧
    (checkPrefixes 12 p19Roles p19Rows6 = true) ∧
    (checkPrefixes 12 p20Roles p20Rows0 = true) ∧
    (checkPrefixes 12 p20Roles p20Rows4 = true) ∧
    (checkPrefixes 12 p20Roles p20Rows8 = true) ∧
    (checkPrefixes 12 p21Roles p21Rows2 = true) ∧
    (checkPrefixes 12 p21Roles p21Rows6 = true) ∧
    (checkPrefixes 12 p22Roles p22Rows0 = true) ∧
    (checkPrefixes 12 p22Roles p22Rows4 = true) ∧
    (checkPrefixes 12 p22Roles p22Rows8 = true) ∧
    (checkPrefixes 12 p23Roles p23Rows2 = true) ∧
    (checkPrefixes 12 p23Roles p23Rows6 = true) ∧
    (checkPrefixes 12 p24Roles p24Rows0 = true) ∧
    (checkPrefixes 12 p24Roles p24Rows4 = true) ∧
    (checkPrefixes 12 p24Roles p24Rows8 = true) ∧
    (checkPrefixes 12 p25Roles p25Rows2 = true) ∧
    (checkPrefixes 12 p25Roles p25Rows6 = true) ∧
    (checkPrefixes 13 p26Roles p26Rows0 = true) ∧
    (prefixMasks 13 p26Roles = (p26Rows0 ++ p26Rows1 ++ p26Rows2 ++ p26Rows3)) ∧
    (checkPrefixes 13 p27Roles p27Rows3 = true) ∧
    (checkPrefixes 13 p28Roles p28Rows2 = true) ∧
    (checkPrefixes 13 p29Roles p29Rows1 = true) ∧
    (checkPrefixes 13 p30Roles p30Rows0 = true) ∧
    (prefixMasks 13 p30Roles = (p30Rows0 ++ p30Rows1 ++ p30Rows2 ++ p30Rows3)) ∧
    (checkPrefixes 13 p31Roles p31Rows3 = true) ∧
    (checkPrefixes 13 p32Roles p32Rows2 = true) ∧
    (checkPrefixes 13 p33Roles p33Rows1 = true) ∧
    (checkPrefixes 13 p34Roles p34Rows0 = true) ∧
    (prefixMasks 13 p34Roles = (p34Rows0 ++ p34Rows1 ++ p34Rows2 ++ p34Rows3)) ∧
    (checkPrefixes 13 p35Roles p35Rows3 = true) ∧
    (checkPrefixes 13 p36Roles p36Rows2 = true) ∧
    (checkPrefixes 13 p37Roles p37Rows1 = true) ∧
    (checkPrefixes 13 p39Roles p39Rows0 = true) ∧
    (checkPrefixes 13 p39Roles p39Rows4 = true) ∧
    (checkPrefixes 13 p40Roles p40Rows1 = true) ∧
    (checkPrefixes 13 p40Roles p40Rows5 = true) ∧
    (checkPrefixes 13 p41Roles p41Rows2 = true) ∧
    (prefixMasks 13 p41Roles = (p41Rows0 ++ p41Rows1 ++ p41Rows2 ++ p41Rows3 ++ p41Rows4 ++ p41Rows5)) ∧
    (checkPrefixes 13 p42Roles p42Rows3 = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk3 :
    (checkPrefixes 8 p0Roles p0Rows0 = true) ∧
    (checkPrefixes 8 p0Roles p0Rows4 = true) ∧
    (checkPrefixes 8 p0Roles p0Rows8 = true) ∧
    (checkPrefixes 9 p1Roles p1Rows1 = true) ∧
    (checkPrefixes 9 p1Roles p1Rows5 = true) ∧
    (checkPrefixes 9 p1Roles p1Rows9 = true) ∧
    (checkPrefixes 9 p2Roles p2Rows2 = true) ∧
    (checkPrefixes 9 p2Roles p2Rows6 = true) ∧
    (prefixMasks 9 p2Roles = (p2Rows0 ++ p2Rows1 ++ p2Rows2 ++ p2Rows3 ++ p2Rows4 ++ p2Rows5 ++ p2Rows6 ++ p2Rows7 ++ p2Rows8 ++ p2Rows9)) ∧
    (checkPrefixes 10 p3Roles p3Rows3 = true) ∧
    (checkPrefixes 10 p3Roles p3Rows7 = true) ∧
    (checkPrefixes 10 p4Roles p4Rows0 = true) ∧
    (checkPrefixes 10 p4Roles p4Rows4 = true) ∧
    (checkPrefixes 10 p4Roles p4Rows8 = true) ∧
    (checkPrefixes 10 p5Roles p5Rows1 = true) ∧
    (checkPrefixes 10 p5Roles p5Rows5 = true) ∧
    (checkPrefixes 10 p5Roles p5Rows9 = true) ∧
    (checkPrefixes 10 p6Roles p6Rows2 = true) ∧
    (checkPrefixes 10 p6Roles p6Rows6 = true) ∧
    (prefixMasks 10 p6Roles = (p6Rows0 ++ p6Rows1 ++ p6Rows2 ++ p6Rows3 ++ p6Rows4 ++ p6Rows5 ++ p6Rows6 ++ p6Rows7 ++ p6Rows8 ++ p6Rows9)) ∧
    (checkPrefixes 11 p7Roles p7Rows3 = true) ∧
    (prefixMasks 11 p7Roles = (p7Rows0 ++ p7Rows1 ++ p7Rows2 ++ p7Rows3 ++ p7Rows4 ++ p7Rows5 ++ p7Rows6)) ∧
    (checkPrefixes 11 p8Roles p8Rows3 = true) ∧
    (prefixMasks 11 p8Roles = (p8Rows0 ++ p8Rows1 ++ p8Rows2 ++ p8Rows3 ++ p8Rows4 ++ p8Rows5 ++ p8Rows6)) ∧
    (checkPrefixes 11 p9Roles p9Rows3 = true) ∧
    (prefixMasks 11 p9Roles = (p9Rows0 ++ p9Rows1 ++ p9Rows2 ++ p9Rows3 ++ p9Rows4 ++ p9Rows5 ++ p9Rows6)) ∧
    (checkPrefixes 11 p10Roles p10Rows3 = true) ∧
    (prefixMasks 11 p10Roles = (p10Rows0 ++ p10Rows1 ++ p10Rows2 ++ p10Rows3 ++ p10Rows4 ++ p10Rows5 ++ p10Rows6)) ∧
    (checkPrefixes 11 p11Roles p11Rows3 = true) ∧
    (prefixMasks 11 p11Roles = (p11Rows0 ++ p11Rows1 ++ p11Rows2 ++ p11Rows3 ++ p11Rows4 ++ p11Rows5 ++ p11Rows6)) ∧
    (checkPrefixes 11 p12Roles p12Rows3 = true) ∧
    (checkPrefixes 11 p12Roles p12Rows7 = true) ∧
    (checkPrefixes 11 p13Roles p13Rows1 = true) ∧
    (checkPrefixes 11 p13Roles p13Rows5 = true) ∧
    (prefixMasks 11 p13Roles = (p13Rows0 ++ p13Rows1 ++ p13Rows2 ++ p13Rows3 ++ p13Rows4 ++ p13Rows5 ++ p13Rows6 ++ p13Rows7 ++ p13Rows8)) ∧
    (checkPrefixes 12 p14Roles p14Rows3 = true) ∧
    (prefixMasks 12 p14Roles = (p14Rows0 ++ p14Rows1 ++ p14Rows2 ++ p14Rows3 ++ p14Rows4 ++ p14Rows5 ++ p14Rows6)) ∧
    (checkPrefixes 12 p15Roles p15Rows3 = true) ∧
    (prefixMasks 12 p15Roles = (p15Rows0 ++ p15Rows1 ++ p15Rows2 ++ p15Rows3 ++ p15Rows4 ++ p15Rows5 ++ p15Rows6)) ∧
    (checkPrefixes 12 p16Roles p16Rows3 = true) ∧
    (prefixMasks 12 p16Roles = (p16Rows0 ++ p16Rows1 ++ p16Rows2 ++ p16Rows3 ++ p16Rows4 ++ p16Rows5 ++ p16Rows6)) ∧
    (checkPrefixes 12 p17Roles p17Rows3 = true) ∧
    (prefixMasks 12 p17Roles = (p17Rows0 ++ p17Rows1 ++ p17Rows2 ++ p17Rows3 ++ p17Rows4 ++ p17Rows5 ++ p17Rows6)) ∧
    (checkPrefixes 12 p18Roles p18Rows3 = true) ∧
    (prefixMasks 12 p18Roles = (p18Rows0 ++ p18Rows1 ++ p18Rows2 ++ p18Rows3 ++ p18Rows4 ++ p18Rows5 ++ p18Rows6)) ∧
    (checkPrefixes 12 p19Roles p19Rows3 = true) ∧
    (checkPrefixes 12 p19Roles p19Rows7 = true) ∧
    (checkPrefixes 12 p20Roles p20Rows1 = true) ∧
    (checkPrefixes 12 p20Roles p20Rows5 = true) ∧
    (prefixMasks 12 p20Roles = (p20Rows0 ++ p20Rows1 ++ p20Rows2 ++ p20Rows3 ++ p20Rows4 ++ p20Rows5 ++ p20Rows6 ++ p20Rows7 ++ p20Rows8)) ∧
    (checkPrefixes 12 p21Roles p21Rows3 = true) ∧
    (checkPrefixes 12 p21Roles p21Rows7 = true) ∧
    (checkPrefixes 12 p22Roles p22Rows1 = true) ∧
    (checkPrefixes 12 p22Roles p22Rows5 = true) ∧
    (prefixMasks 12 p22Roles = (p22Rows0 ++ p22Rows1 ++ p22Rows2 ++ p22Rows3 ++ p22Rows4 ++ p22Rows5 ++ p22Rows6 ++ p22Rows7 ++ p22Rows8)) ∧
    (checkPrefixes 12 p23Roles p23Rows3 = true) ∧
    (checkPrefixes 12 p23Roles p23Rows7 = true) ∧
    (checkPrefixes 12 p24Roles p24Rows1 = true) ∧
    (checkPrefixes 12 p24Roles p24Rows5 = true) ∧
    (prefixMasks 12 p24Roles = (p24Rows0 ++ p24Rows1 ++ p24Rows2 ++ p24Rows3 ++ p24Rows4 ++ p24Rows5 ++ p24Rows6 ++ p24Rows7 ++ p24Rows8)) ∧
    (checkPrefixes 12 p25Roles p25Rows3 = true) ∧
    (checkPrefixes 12 p25Roles p25Rows7 = true) ∧
    (checkPrefixes 13 p26Roles p26Rows1 = true) ∧
    (checkPrefixes 13 p27Roles p27Rows0 = true) ∧
    (prefixMasks 13 p27Roles = (p27Rows0 ++ p27Rows1 ++ p27Rows2 ++ p27Rows3)) ∧
    (checkPrefixes 13 p28Roles p28Rows3 = true) ∧
    (checkPrefixes 13 p29Roles p29Rows2 = true) ∧
    (checkPrefixes 13 p30Roles p30Rows1 = true) ∧
    (checkPrefixes 13 p31Roles p31Rows0 = true) ∧
    (prefixMasks 13 p31Roles = (p31Rows0 ++ p31Rows1 ++ p31Rows2 ++ p31Rows3)) ∧
    (checkPrefixes 13 p32Roles p32Rows3 = true) ∧
    (checkPrefixes 13 p33Roles p33Rows2 = true) ∧
    (checkPrefixes 13 p34Roles p34Rows1 = true) ∧
    (checkPrefixes 13 p35Roles p35Rows0 = true) ∧
    (prefixMasks 13 p35Roles = (p35Rows0 ++ p35Rows1 ++ p35Rows2 ++ p35Rows3)) ∧
    (checkPrefixes 13 p36Roles p36Rows3 = true) ∧
    (checkPrefixes 13 p37Roles p37Rows2 = true) ∧
    (checkPrefixes 13 p39Roles p39Rows1 = true) ∧
    (checkPrefixes 13 p39Roles p39Rows5 = true) ∧
    (checkPrefixes 13 p40Roles p40Rows2 = true) ∧
    (prefixMasks 13 p40Roles = (p40Rows0 ++ p40Rows1 ++ p40Rows2 ++ p40Rows3 ++ p40Rows4 ++ p40Rows5)) ∧
    (checkPrefixes 13 p41Roles p41Rows3 = true) ∧
    (checkPrefixes 13 p42Roles p42Rows0 = true) ∧
    (checkPrefixes 13 p42Roles p42Rows4 = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem grpChk4 :
    (checkPrefixes 8 p0Roles p0Rows1 = true) ∧
    (checkPrefixes 8 p0Roles p0Rows5 = true) ∧
    (checkPrefixes 8 p0Roles p0Rows9 = true) ∧
    (checkPrefixes 9 p1Roles p1Rows2 = true) ∧
    (checkPrefixes 9 p1Roles p1Rows6 = true) ∧
    (prefixMasks 9 p1Roles = (p1Rows0 ++ p1Rows1 ++ p1Rows2 ++ p1Rows3 ++ p1Rows4 ++ p1Rows5 ++ p1Rows6 ++ p1Rows7 ++ p1Rows8 ++ p1Rows9)) ∧
    (checkPrefixes 9 p2Roles p2Rows3 = true) ∧
    (checkPrefixes 9 p2Roles p2Rows7 = true) ∧
    (checkPrefixes 10 p3Roles p3Rows0 = true) ∧
    (checkPrefixes 10 p3Roles p3Rows4 = true) ∧
    (checkPrefixes 10 p3Roles p3Rows8 = true) ∧
    (checkPrefixes 10 p4Roles p4Rows1 = true) ∧
    (checkPrefixes 10 p4Roles p4Rows5 = true) ∧
    (checkPrefixes 10 p4Roles p4Rows9 = true) ∧
    (checkPrefixes 10 p5Roles p5Rows2 = true) ∧
    (checkPrefixes 10 p5Roles p5Rows6 = true) ∧
    (prefixMasks 10 p5Roles = (p5Rows0 ++ p5Rows1 ++ p5Rows2 ++ p5Rows3 ++ p5Rows4 ++ p5Rows5 ++ p5Rows6 ++ p5Rows7 ++ p5Rows8 ++ p5Rows9)) ∧
    (checkPrefixes 10 p6Roles p6Rows3 = true) ∧
    (checkPrefixes 10 p6Roles p6Rows7 = true) ∧
    (checkPrefixes 11 p7Roles p7Rows0 = true) ∧
    (checkPrefixes 11 p7Roles p7Rows4 = true) ∧
    (checkPrefixes 11 p8Roles p8Rows0 = true) ∧
    (checkPrefixes 11 p8Roles p8Rows4 = true) ∧
    (checkPrefixes 11 p9Roles p9Rows0 = true) ∧
    (checkPrefixes 11 p9Roles p9Rows4 = true) ∧
    (checkPrefixes 11 p10Roles p10Rows0 = true) ∧
    (checkPrefixes 11 p10Roles p10Rows4 = true) ∧
    (checkPrefixes 11 p11Roles p11Rows0 = true) ∧
    (checkPrefixes 11 p11Roles p11Rows4 = true) ∧
    (checkPrefixes 11 p12Roles p12Rows0 = true) ∧
    (checkPrefixes 11 p12Roles p12Rows4 = true) ∧
    (checkPrefixes 11 p12Roles p12Rows8 = true) ∧
    (checkPrefixes 11 p13Roles p13Rows2 = true) ∧
    (checkPrefixes 11 p13Roles p13Rows6 = true) ∧
    (checkPrefixes 12 p14Roles p14Rows0 = true) ∧
    (checkPrefixes 12 p14Roles p14Rows4 = true) ∧
    (checkPrefixes 12 p15Roles p15Rows0 = true) ∧
    (checkPrefixes 12 p15Roles p15Rows4 = true) ∧
    (checkPrefixes 12 p16Roles p16Rows0 = true) ∧
    (checkPrefixes 12 p16Roles p16Rows4 = true) ∧
    (checkPrefixes 12 p17Roles p17Rows0 = true) ∧
    (checkPrefixes 12 p17Roles p17Rows4 = true) ∧
    (checkPrefixes 12 p18Roles p18Rows0 = true) ∧
    (checkPrefixes 12 p18Roles p18Rows4 = true) ∧
    (checkPrefixes 12 p19Roles p19Rows0 = true) ∧
    (checkPrefixes 12 p19Roles p19Rows4 = true) ∧
    (checkPrefixes 12 p19Roles p19Rows8 = true) ∧
    (checkPrefixes 12 p20Roles p20Rows2 = true) ∧
    (checkPrefixes 12 p20Roles p20Rows6 = true) ∧
    (checkPrefixes 12 p21Roles p21Rows0 = true) ∧
    (checkPrefixes 12 p21Roles p21Rows4 = true) ∧
    (checkPrefixes 12 p21Roles p21Rows8 = true) ∧
    (checkPrefixes 12 p22Roles p22Rows2 = true) ∧
    (checkPrefixes 12 p22Roles p22Rows6 = true) ∧
    (checkPrefixes 12 p23Roles p23Rows0 = true) ∧
    (checkPrefixes 12 p23Roles p23Rows4 = true) ∧
    (checkPrefixes 12 p23Roles p23Rows8 = true) ∧
    (checkPrefixes 12 p24Roles p24Rows2 = true) ∧
    (checkPrefixes 12 p24Roles p24Rows6 = true) ∧
    (checkPrefixes 12 p25Roles p25Rows0 = true) ∧
    (checkPrefixes 12 p25Roles p25Rows4 = true) ∧
    (checkPrefixes 12 p25Roles p25Rows8 = true) ∧
    (checkPrefixes 13 p26Roles p26Rows2 = true) ∧
    (checkPrefixes 13 p27Roles p27Rows1 = true) ∧
    (checkPrefixes 13 p28Roles p28Rows0 = true) ∧
    (prefixMasks 13 p28Roles = (p28Rows0 ++ p28Rows1 ++ p28Rows2 ++ p28Rows3)) ∧
    (checkPrefixes 13 p29Roles p29Rows3 = true) ∧
    (checkPrefixes 13 p30Roles p30Rows2 = true) ∧
    (checkPrefixes 13 p31Roles p31Rows1 = true) ∧
    (checkPrefixes 13 p32Roles p32Rows0 = true) ∧
    (prefixMasks 13 p32Roles = (p32Rows0 ++ p32Rows1 ++ p32Rows2 ++ p32Rows3)) ∧
    (checkPrefixes 13 p33Roles p33Rows3 = true) ∧
    (checkPrefixes 13 p34Roles p34Rows2 = true) ∧
    (checkPrefixes 13 p35Roles p35Rows1 = true) ∧
    (checkPrefixes 13 p36Roles p36Rows0 = true) ∧
    (prefixMasks 13 p36Roles = (p36Rows0 ++ p36Rows1 ++ p36Rows2 ++ p36Rows3)) ∧
    (checkPrefixes 13 p37Roles p37Rows3 = true) ∧
    (checkPrefixes 13 p39Roles p39Rows2 = true) ∧
    (prefixMasks 13 p39Roles = (p39Rows0 ++ p39Rows1 ++ p39Rows2 ++ p39Rows3 ++ p39Rows4 ++ p39Rows5)) ∧
    (checkPrefixes 13 p40Roles p40Rows3 = true) ∧
    (checkPrefixes 13 p41Roles p41Rows0 = true) ∧
    (checkPrefixes 13 p41Roles p41Rows4 = true) ∧
    (checkPrefixes 13 p42Roles p42Rows1 = true) ∧
    (checkPrefixes 13 p42Roles p42Rows5 = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

private theorem poolAt_list : (List.range 715).map poolAt = pool := grpChk1.1
private theorem compactPoints_checked : (List.range 12).all (fun n => (List.range 715).all
    (fun i => (compactPoint n).testBit i == (poolAt i).testBit n)) = true := grpChk2.1
private theorem p0Rows0Checked : checkPrefixes 8 p0Roles p0Rows0 = true := grpChk3.1
private theorem p0Rows1Checked : checkPrefixes 8 p0Roles p0Rows1 = true := grpChk4.1
private theorem p0Rows2Checked : checkPrefixes 8 p0Roles p0Rows2 = true := grpChk1.2.1
private theorem p0Rows3Checked : checkPrefixes 8 p0Roles p0Rows3 = true := grpChk2.2.1
private theorem p0Rows4Checked : checkPrefixes 8 p0Roles p0Rows4 = true := grpChk3.2.1
private theorem p0Rows5Checked : checkPrefixes 8 p0Roles p0Rows5 = true := grpChk4.2.1
private theorem p0Rows6Checked : checkPrefixes 8 p0Roles p0Rows6 = true := grpChk1.2.2.1
private theorem p0Rows7Checked : checkPrefixes 8 p0Roles p0Rows7 = true := grpChk2.2.2.1
private theorem p0Rows8Checked : checkPrefixes 8 p0Roles p0Rows8 = true := grpChk3.2.2.1
private theorem p0Rows9Checked : checkPrefixes 8 p0Roles p0Rows9 = true := grpChk4.2.2.1
private theorem p0Prefix : prefixMasks 8 p0Roles = (p0Rows0 ++ p0Rows1 ++ p0Rows2 ++ p0Rows3 ++ p0Rows4 ++ p0Rows5 ++ p0Rows6 ++ p0Rows7 ++ p0Rows8 ++ p0Rows9) := grpChk1.2.2.2.1
private theorem p1Rows0Checked : checkPrefixes 9 p1Roles p1Rows0 = true := grpChk2.2.2.2.1
private theorem p1Rows1Checked : checkPrefixes 9 p1Roles p1Rows1 = true := grpChk3.2.2.2.1
private theorem p1Rows2Checked : checkPrefixes 9 p1Roles p1Rows2 = true := grpChk4.2.2.2.1
private theorem p1Rows3Checked : checkPrefixes 9 p1Roles p1Rows3 = true := grpChk1.2.2.2.2.1
private theorem p1Rows4Checked : checkPrefixes 9 p1Roles p1Rows4 = true := grpChk2.2.2.2.2.1
private theorem p1Rows5Checked : checkPrefixes 9 p1Roles p1Rows5 = true := grpChk3.2.2.2.2.1
private theorem p1Rows6Checked : checkPrefixes 9 p1Roles p1Rows6 = true := grpChk4.2.2.2.2.1
private theorem p1Rows7Checked : checkPrefixes 9 p1Roles p1Rows7 = true := grpChk1.2.2.2.2.2.1
private theorem p1Rows8Checked : checkPrefixes 9 p1Roles p1Rows8 = true := grpChk2.2.2.2.2.2.1
private theorem p1Rows9Checked : checkPrefixes 9 p1Roles p1Rows9 = true := grpChk3.2.2.2.2.2.1
private theorem p1Prefix : prefixMasks 9 p1Roles = (p1Rows0 ++ p1Rows1 ++ p1Rows2 ++ p1Rows3 ++ p1Rows4 ++ p1Rows5 ++ p1Rows6 ++ p1Rows7 ++ p1Rows8 ++ p1Rows9) := grpChk4.2.2.2.2.2.1
private theorem p2Rows0Checked : checkPrefixes 9 p2Roles p2Rows0 = true := grpChk1.2.2.2.2.2.2.1
private theorem p2Rows1Checked : checkPrefixes 9 p2Roles p2Rows1 = true := grpChk2.2.2.2.2.2.2.1
private theorem p2Rows2Checked : checkPrefixes 9 p2Roles p2Rows2 = true := grpChk3.2.2.2.2.2.2.1
private theorem p2Rows3Checked : checkPrefixes 9 p2Roles p2Rows3 = true := grpChk4.2.2.2.2.2.2.1
private theorem p2Rows4Checked : checkPrefixes 9 p2Roles p2Rows4 = true := grpChk1.2.2.2.2.2.2.2.1
private theorem p2Rows5Checked : checkPrefixes 9 p2Roles p2Rows5 = true := grpChk2.2.2.2.2.2.2.2.1
private theorem p2Rows6Checked : checkPrefixes 9 p2Roles p2Rows6 = true := grpChk3.2.2.2.2.2.2.2.1
private theorem p2Rows7Checked : checkPrefixes 9 p2Roles p2Rows7 = true := grpChk4.2.2.2.2.2.2.2.1
private theorem p2Rows8Checked : checkPrefixes 9 p2Roles p2Rows8 = true := grpChk1.2.2.2.2.2.2.2.2.1
private theorem p2Rows9Checked : checkPrefixes 9 p2Roles p2Rows9 = true := grpChk2.2.2.2.2.2.2.2.2.1
private theorem p2Prefix : prefixMasks 9 p2Roles = (p2Rows0 ++ p2Rows1 ++ p2Rows2 ++ p2Rows3 ++ p2Rows4 ++ p2Rows5 ++ p2Rows6 ++ p2Rows7 ++ p2Rows8 ++ p2Rows9) := grpChk3.2.2.2.2.2.2.2.2.1
private theorem p3Rows0Checked : checkPrefixes 10 p3Roles p3Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.1
private theorem p3Rows1Checked : checkPrefixes 10 p3Roles p3Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.1
private theorem p3Rows2Checked : checkPrefixes 10 p3Roles p3Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.1
private theorem p3Rows3Checked : checkPrefixes 10 p3Roles p3Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.1
private theorem p3Rows4Checked : checkPrefixes 10 p3Roles p3Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.1
private theorem p3Rows5Checked : checkPrefixes 10 p3Roles p3Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.1
private theorem p3Rows6Checked : checkPrefixes 10 p3Roles p3Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.1
private theorem p3Rows7Checked : checkPrefixes 10 p3Roles p3Rows7 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.1
private theorem p3Rows8Checked : checkPrefixes 10 p3Roles p3Rows8 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.1
private theorem p3Rows9Checked : checkPrefixes 10 p3Roles p3Rows9 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p3Prefix : prefixMasks 10 p3Roles = (p3Rows0 ++ p3Rows1 ++ p3Rows2 ++ p3Rows3 ++ p3Rows4 ++ p3Rows5 ++ p3Rows6 ++ p3Rows7 ++ p3Rows8 ++ p3Rows9) := grpChk2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows0Checked : checkPrefixes 10 p4Roles p4Rows0 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows1Checked : checkPrefixes 10 p4Roles p4Rows1 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows2Checked : checkPrefixes 10 p4Roles p4Rows2 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows3Checked : checkPrefixes 10 p4Roles p4Rows3 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows4Checked : checkPrefixes 10 p4Roles p4Rows4 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows5Checked : checkPrefixes 10 p4Roles p4Rows5 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows6Checked : checkPrefixes 10 p4Roles p4Rows6 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows7Checked : checkPrefixes 10 p4Roles p4Rows7 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows8Checked : checkPrefixes 10 p4Roles p4Rows8 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Rows9Checked : checkPrefixes 10 p4Roles p4Rows9 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p4Prefix : prefixMasks 10 p4Roles = (p4Rows0 ++ p4Rows1 ++ p4Rows2 ++ p4Rows3 ++ p4Rows4 ++ p4Rows5 ++ p4Rows6 ++ p4Rows7 ++ p4Rows8 ++ p4Rows9) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows0Checked : checkPrefixes 10 p5Roles p5Rows0 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows1Checked : checkPrefixes 10 p5Roles p5Rows1 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows2Checked : checkPrefixes 10 p5Roles p5Rows2 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows3Checked : checkPrefixes 10 p5Roles p5Rows3 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows4Checked : checkPrefixes 10 p5Roles p5Rows4 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows5Checked : checkPrefixes 10 p5Roles p5Rows5 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows6Checked : checkPrefixes 10 p5Roles p5Rows6 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows7Checked : checkPrefixes 10 p5Roles p5Rows7 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows8Checked : checkPrefixes 10 p5Roles p5Rows8 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Rows9Checked : checkPrefixes 10 p5Roles p5Rows9 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p5Prefix : prefixMasks 10 p5Roles = (p5Rows0 ++ p5Rows1 ++ p5Rows2 ++ p5Rows3 ++ p5Rows4 ++ p5Rows5 ++ p5Rows6 ++ p5Rows7 ++ p5Rows8 ++ p5Rows9) := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows0Checked : checkPrefixes 10 p6Roles p6Rows0 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows1Checked : checkPrefixes 10 p6Roles p6Rows1 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows2Checked : checkPrefixes 10 p6Roles p6Rows2 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows3Checked : checkPrefixes 10 p6Roles p6Rows3 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows4Checked : checkPrefixes 10 p6Roles p6Rows4 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows5Checked : checkPrefixes 10 p6Roles p6Rows5 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows6Checked : checkPrefixes 10 p6Roles p6Rows6 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows7Checked : checkPrefixes 10 p6Roles p6Rows7 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows8Checked : checkPrefixes 10 p6Roles p6Rows8 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Rows9Checked : checkPrefixes 10 p6Roles p6Rows9 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p6Prefix : prefixMasks 10 p6Roles = (p6Rows0 ++ p6Rows1 ++ p6Rows2 ++ p6Rows3 ++ p6Rows4 ++ p6Rows5 ++ p6Rows6 ++ p6Rows7 ++ p6Rows8 ++ p6Rows9) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p7Rows0Checked : checkPrefixes 11 p7Roles p7Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p7Rows1Checked : checkPrefixes 11 p7Roles p7Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p7Rows2Checked : checkPrefixes 11 p7Roles p7Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p7Rows3Checked : checkPrefixes 11 p7Roles p7Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p7Rows4Checked : checkPrefixes 11 p7Roles p7Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p7Rows5Checked : checkPrefixes 11 p7Roles p7Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p7Rows6Checked : checkPrefixes 11 p7Roles p7Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p7Prefix : prefixMasks 11 p7Roles = (p7Rows0 ++ p7Rows1 ++ p7Rows2 ++ p7Rows3 ++ p7Rows4 ++ p7Rows5 ++ p7Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p8Rows0Checked : checkPrefixes 11 p8Roles p8Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p8Rows1Checked : checkPrefixes 11 p8Roles p8Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p8Rows2Checked : checkPrefixes 11 p8Roles p8Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p8Rows3Checked : checkPrefixes 11 p8Roles p8Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p8Rows4Checked : checkPrefixes 11 p8Roles p8Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p8Rows5Checked : checkPrefixes 11 p8Roles p8Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p8Rows6Checked : checkPrefixes 11 p8Roles p8Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p8Prefix : prefixMasks 11 p8Roles = (p8Rows0 ++ p8Rows1 ++ p8Rows2 ++ p8Rows3 ++ p8Rows4 ++ p8Rows5 ++ p8Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p9Rows0Checked : checkPrefixes 11 p9Roles p9Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p9Rows1Checked : checkPrefixes 11 p9Roles p9Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p9Rows2Checked : checkPrefixes 11 p9Roles p9Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p9Rows3Checked : checkPrefixes 11 p9Roles p9Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p9Rows4Checked : checkPrefixes 11 p9Roles p9Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p9Rows5Checked : checkPrefixes 11 p9Roles p9Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p9Rows6Checked : checkPrefixes 11 p9Roles p9Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p9Prefix : prefixMasks 11 p9Roles = (p9Rows0 ++ p9Rows1 ++ p9Rows2 ++ p9Rows3 ++ p9Rows4 ++ p9Rows5 ++ p9Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p10Rows0Checked : checkPrefixes 11 p10Roles p10Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p10Rows1Checked : checkPrefixes 11 p10Roles p10Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p10Rows2Checked : checkPrefixes 11 p10Roles p10Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p10Rows3Checked : checkPrefixes 11 p10Roles p10Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p10Rows4Checked : checkPrefixes 11 p10Roles p10Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p10Rows5Checked : checkPrefixes 11 p10Roles p10Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p10Rows6Checked : checkPrefixes 11 p10Roles p10Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p10Prefix : prefixMasks 11 p10Roles = (p10Rows0 ++ p10Rows1 ++ p10Rows2 ++ p10Rows3 ++ p10Rows4 ++ p10Rows5 ++ p10Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p11Rows0Checked : checkPrefixes 11 p11Roles p11Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p11Rows1Checked : checkPrefixes 11 p11Roles p11Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p11Rows2Checked : checkPrefixes 11 p11Roles p11Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p11Rows3Checked : checkPrefixes 11 p11Roles p11Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p11Rows4Checked : checkPrefixes 11 p11Roles p11Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p11Rows5Checked : checkPrefixes 11 p11Roles p11Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p11Rows6Checked : checkPrefixes 11 p11Roles p11Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p11Prefix : prefixMasks 11 p11Roles = (p11Rows0 ++ p11Rows1 ++ p11Rows2 ++ p11Rows3 ++ p11Rows4 ++ p11Rows5 ++ p11Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Rows0Checked : checkPrefixes 11 p12Roles p12Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Rows1Checked : checkPrefixes 11 p12Roles p12Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Rows2Checked : checkPrefixes 11 p12Roles p12Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Rows3Checked : checkPrefixes 11 p12Roles p12Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Rows4Checked : checkPrefixes 11 p12Roles p12Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Rows5Checked : checkPrefixes 11 p12Roles p12Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Rows6Checked : checkPrefixes 11 p12Roles p12Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Rows7Checked : checkPrefixes 11 p12Roles p12Rows7 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Rows8Checked : checkPrefixes 11 p12Roles p12Rows8 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p12Prefix : prefixMasks 11 p12Roles = (p12Rows0 ++ p12Rows1 ++ p12Rows2 ++ p12Rows3 ++ p12Rows4 ++ p12Rows5 ++ p12Rows6 ++ p12Rows7 ++ p12Rows8) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Rows0Checked : checkPrefixes 11 p13Roles p13Rows0 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Rows1Checked : checkPrefixes 11 p13Roles p13Rows1 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Rows2Checked : checkPrefixes 11 p13Roles p13Rows2 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Rows3Checked : checkPrefixes 11 p13Roles p13Rows3 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Rows4Checked : checkPrefixes 11 p13Roles p13Rows4 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Rows5Checked : checkPrefixes 11 p13Roles p13Rows5 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Rows6Checked : checkPrefixes 11 p13Roles p13Rows6 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Rows7Checked : checkPrefixes 11 p13Roles p13Rows7 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Rows8Checked : checkPrefixes 11 p13Roles p13Rows8 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p13Prefix : prefixMasks 11 p13Roles = (p13Rows0 ++ p13Rows1 ++ p13Rows2 ++ p13Rows3 ++ p13Rows4 ++ p13Rows5 ++ p13Rows6 ++ p13Rows7 ++ p13Rows8) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p14Rows0Checked : checkPrefixes 12 p14Roles p14Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p14Rows1Checked : checkPrefixes 12 p14Roles p14Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p14Rows2Checked : checkPrefixes 12 p14Roles p14Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p14Rows3Checked : checkPrefixes 12 p14Roles p14Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p14Rows4Checked : checkPrefixes 12 p14Roles p14Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p14Rows5Checked : checkPrefixes 12 p14Roles p14Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p14Rows6Checked : checkPrefixes 12 p14Roles p14Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p14Prefix : prefixMasks 12 p14Roles = (p14Rows0 ++ p14Rows1 ++ p14Rows2 ++ p14Rows3 ++ p14Rows4 ++ p14Rows5 ++ p14Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p15Rows0Checked : checkPrefixes 12 p15Roles p15Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p15Rows1Checked : checkPrefixes 12 p15Roles p15Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p15Rows2Checked : checkPrefixes 12 p15Roles p15Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p15Rows3Checked : checkPrefixes 12 p15Roles p15Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p15Rows4Checked : checkPrefixes 12 p15Roles p15Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p15Rows5Checked : checkPrefixes 12 p15Roles p15Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p15Rows6Checked : checkPrefixes 12 p15Roles p15Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p15Prefix : prefixMasks 12 p15Roles = (p15Rows0 ++ p15Rows1 ++ p15Rows2 ++ p15Rows3 ++ p15Rows4 ++ p15Rows5 ++ p15Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p16Rows0Checked : checkPrefixes 12 p16Roles p16Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p16Rows1Checked : checkPrefixes 12 p16Roles p16Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p16Rows2Checked : checkPrefixes 12 p16Roles p16Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p16Rows3Checked : checkPrefixes 12 p16Roles p16Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p16Rows4Checked : checkPrefixes 12 p16Roles p16Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p16Rows5Checked : checkPrefixes 12 p16Roles p16Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p16Rows6Checked : checkPrefixes 12 p16Roles p16Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p16Prefix : prefixMasks 12 p16Roles = (p16Rows0 ++ p16Rows1 ++ p16Rows2 ++ p16Rows3 ++ p16Rows4 ++ p16Rows5 ++ p16Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p17Rows0Checked : checkPrefixes 12 p17Roles p17Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p17Rows1Checked : checkPrefixes 12 p17Roles p17Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p17Rows2Checked : checkPrefixes 12 p17Roles p17Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p17Rows3Checked : checkPrefixes 12 p17Roles p17Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p17Rows4Checked : checkPrefixes 12 p17Roles p17Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p17Rows5Checked : checkPrefixes 12 p17Roles p17Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p17Rows6Checked : checkPrefixes 12 p17Roles p17Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p17Prefix : prefixMasks 12 p17Roles = (p17Rows0 ++ p17Rows1 ++ p17Rows2 ++ p17Rows3 ++ p17Rows4 ++ p17Rows5 ++ p17Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p18Rows0Checked : checkPrefixes 12 p18Roles p18Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p18Rows1Checked : checkPrefixes 12 p18Roles p18Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p18Rows2Checked : checkPrefixes 12 p18Roles p18Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p18Rows3Checked : checkPrefixes 12 p18Roles p18Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p18Rows4Checked : checkPrefixes 12 p18Roles p18Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p18Rows5Checked : checkPrefixes 12 p18Roles p18Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p18Rows6Checked : checkPrefixes 12 p18Roles p18Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p18Prefix : prefixMasks 12 p18Roles = (p18Rows0 ++ p18Rows1 ++ p18Rows2 ++ p18Rows3 ++ p18Rows4 ++ p18Rows5 ++ p18Rows6) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Rows0Checked : checkPrefixes 12 p19Roles p19Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Rows1Checked : checkPrefixes 12 p19Roles p19Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Rows2Checked : checkPrefixes 12 p19Roles p19Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Rows3Checked : checkPrefixes 12 p19Roles p19Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Rows4Checked : checkPrefixes 12 p19Roles p19Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Rows5Checked : checkPrefixes 12 p19Roles p19Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Rows6Checked : checkPrefixes 12 p19Roles p19Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Rows7Checked : checkPrefixes 12 p19Roles p19Rows7 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Rows8Checked : checkPrefixes 12 p19Roles p19Rows8 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p19Prefix : prefixMasks 12 p19Roles = (p19Rows0 ++ p19Rows1 ++ p19Rows2 ++ p19Rows3 ++ p19Rows4 ++ p19Rows5 ++ p19Rows6 ++ p19Rows7 ++ p19Rows8) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Rows0Checked : checkPrefixes 12 p20Roles p20Rows0 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Rows1Checked : checkPrefixes 12 p20Roles p20Rows1 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Rows2Checked : checkPrefixes 12 p20Roles p20Rows2 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Rows3Checked : checkPrefixes 12 p20Roles p20Rows3 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Rows4Checked : checkPrefixes 12 p20Roles p20Rows4 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Rows5Checked : checkPrefixes 12 p20Roles p20Rows5 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Rows6Checked : checkPrefixes 12 p20Roles p20Rows6 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Rows7Checked : checkPrefixes 12 p20Roles p20Rows7 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Rows8Checked : checkPrefixes 12 p20Roles p20Rows8 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p20Prefix : prefixMasks 12 p20Roles = (p20Rows0 ++ p20Rows1 ++ p20Rows2 ++ p20Rows3 ++ p20Rows4 ++ p20Rows5 ++ p20Rows6 ++ p20Rows7 ++ p20Rows8) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Rows0Checked : checkPrefixes 12 p21Roles p21Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Rows1Checked : checkPrefixes 12 p21Roles p21Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Rows2Checked : checkPrefixes 12 p21Roles p21Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Rows3Checked : checkPrefixes 12 p21Roles p21Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Rows4Checked : checkPrefixes 12 p21Roles p21Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Rows5Checked : checkPrefixes 12 p21Roles p21Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Rows6Checked : checkPrefixes 12 p21Roles p21Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Rows7Checked : checkPrefixes 12 p21Roles p21Rows7 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Rows8Checked : checkPrefixes 12 p21Roles p21Rows8 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p21Prefix : prefixMasks 12 p21Roles = (p21Rows0 ++ p21Rows1 ++ p21Rows2 ++ p21Rows3 ++ p21Rows4 ++ p21Rows5 ++ p21Rows6 ++ p21Rows7 ++ p21Rows8) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Rows0Checked : checkPrefixes 12 p22Roles p22Rows0 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Rows1Checked : checkPrefixes 12 p22Roles p22Rows1 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Rows2Checked : checkPrefixes 12 p22Roles p22Rows2 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Rows3Checked : checkPrefixes 12 p22Roles p22Rows3 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Rows4Checked : checkPrefixes 12 p22Roles p22Rows4 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Rows5Checked : checkPrefixes 12 p22Roles p22Rows5 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Rows6Checked : checkPrefixes 12 p22Roles p22Rows6 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Rows7Checked : checkPrefixes 12 p22Roles p22Rows7 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Rows8Checked : checkPrefixes 12 p22Roles p22Rows8 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p22Prefix : prefixMasks 12 p22Roles = (p22Rows0 ++ p22Rows1 ++ p22Rows2 ++ p22Rows3 ++ p22Rows4 ++ p22Rows5 ++ p22Rows6 ++ p22Rows7 ++ p22Rows8) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Rows0Checked : checkPrefixes 12 p23Roles p23Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Rows1Checked : checkPrefixes 12 p23Roles p23Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Rows2Checked : checkPrefixes 12 p23Roles p23Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Rows3Checked : checkPrefixes 12 p23Roles p23Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Rows4Checked : checkPrefixes 12 p23Roles p23Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Rows5Checked : checkPrefixes 12 p23Roles p23Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Rows6Checked : checkPrefixes 12 p23Roles p23Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Rows7Checked : checkPrefixes 12 p23Roles p23Rows7 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Rows8Checked : checkPrefixes 12 p23Roles p23Rows8 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p23Prefix : prefixMasks 12 p23Roles = (p23Rows0 ++ p23Rows1 ++ p23Rows2 ++ p23Rows3 ++ p23Rows4 ++ p23Rows5 ++ p23Rows6 ++ p23Rows7 ++ p23Rows8) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Rows0Checked : checkPrefixes 12 p24Roles p24Rows0 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Rows1Checked : checkPrefixes 12 p24Roles p24Rows1 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Rows2Checked : checkPrefixes 12 p24Roles p24Rows2 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Rows3Checked : checkPrefixes 12 p24Roles p24Rows3 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Rows4Checked : checkPrefixes 12 p24Roles p24Rows4 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Rows5Checked : checkPrefixes 12 p24Roles p24Rows5 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Rows6Checked : checkPrefixes 12 p24Roles p24Rows6 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Rows7Checked : checkPrefixes 12 p24Roles p24Rows7 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Rows8Checked : checkPrefixes 12 p24Roles p24Rows8 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p24Prefix : prefixMasks 12 p24Roles = (p24Rows0 ++ p24Rows1 ++ p24Rows2 ++ p24Rows3 ++ p24Rows4 ++ p24Rows5 ++ p24Rows6 ++ p24Rows7 ++ p24Rows8) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Rows0Checked : checkPrefixes 12 p25Roles p25Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Rows1Checked : checkPrefixes 12 p25Roles p25Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Rows2Checked : checkPrefixes 12 p25Roles p25Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Rows3Checked : checkPrefixes 12 p25Roles p25Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Rows4Checked : checkPrefixes 12 p25Roles p25Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Rows5Checked : checkPrefixes 12 p25Roles p25Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Rows6Checked : checkPrefixes 12 p25Roles p25Rows6 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Rows7Checked : checkPrefixes 12 p25Roles p25Rows7 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Rows8Checked : checkPrefixes 12 p25Roles p25Rows8 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p25Prefix : prefixMasks 12 p25Roles = (p25Rows0 ++ p25Rows1 ++ p25Rows2 ++ p25Rows3 ++ p25Rows4 ++ p25Rows5 ++ p25Rows6 ++ p25Rows7 ++ p25Rows8) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p26Rows0Checked : checkPrefixes 13 p26Roles p26Rows0 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p26Rows1Checked : checkPrefixes 13 p26Roles p26Rows1 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p26Rows2Checked : checkPrefixes 13 p26Roles p26Rows2 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p26Rows3Checked : checkPrefixes 13 p26Roles p26Rows3 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p26Prefix : prefixMasks 13 p26Roles = (p26Rows0 ++ p26Rows1 ++ p26Rows2 ++ p26Rows3) := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p27Rows0Checked : checkPrefixes 13 p27Roles p27Rows0 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p27Rows1Checked : checkPrefixes 13 p27Roles p27Rows1 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p27Rows2Checked : checkPrefixes 13 p27Roles p27Rows2 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p27Rows3Checked : checkPrefixes 13 p27Roles p27Rows3 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p27Prefix : prefixMasks 13 p27Roles = (p27Rows0 ++ p27Rows1 ++ p27Rows2 ++ p27Rows3) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p28Rows0Checked : checkPrefixes 13 p28Roles p28Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p28Rows1Checked : checkPrefixes 13 p28Roles p28Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p28Rows2Checked : checkPrefixes 13 p28Roles p28Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p28Rows3Checked : checkPrefixes 13 p28Roles p28Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p28Prefix : prefixMasks 13 p28Roles = (p28Rows0 ++ p28Rows1 ++ p28Rows2 ++ p28Rows3) := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p29Rows0Checked : checkPrefixes 13 p29Roles p29Rows0 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p29Rows1Checked : checkPrefixes 13 p29Roles p29Rows1 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p29Rows2Checked : checkPrefixes 13 p29Roles p29Rows2 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p29Rows3Checked : checkPrefixes 13 p29Roles p29Rows3 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p29Prefix : prefixMasks 13 p29Roles = (p29Rows0 ++ p29Rows1 ++ p29Rows2 ++ p29Rows3) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p30Rows0Checked : checkPrefixes 13 p30Roles p30Rows0 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p30Rows1Checked : checkPrefixes 13 p30Roles p30Rows1 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p30Rows2Checked : checkPrefixes 13 p30Roles p30Rows2 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p30Rows3Checked : checkPrefixes 13 p30Roles p30Rows3 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p30Prefix : prefixMasks 13 p30Roles = (p30Rows0 ++ p30Rows1 ++ p30Rows2 ++ p30Rows3) := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p31Rows0Checked : checkPrefixes 13 p31Roles p31Rows0 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p31Rows1Checked : checkPrefixes 13 p31Roles p31Rows1 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p31Rows2Checked : checkPrefixes 13 p31Roles p31Rows2 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p31Rows3Checked : checkPrefixes 13 p31Roles p31Rows3 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p31Prefix : prefixMasks 13 p31Roles = (p31Rows0 ++ p31Rows1 ++ p31Rows2 ++ p31Rows3) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p32Rows0Checked : checkPrefixes 13 p32Roles p32Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p32Rows1Checked : checkPrefixes 13 p32Roles p32Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p32Rows2Checked : checkPrefixes 13 p32Roles p32Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p32Rows3Checked : checkPrefixes 13 p32Roles p32Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p32Prefix : prefixMasks 13 p32Roles = (p32Rows0 ++ p32Rows1 ++ p32Rows2 ++ p32Rows3) := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p33Rows0Checked : checkPrefixes 13 p33Roles p33Rows0 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p33Rows1Checked : checkPrefixes 13 p33Roles p33Rows1 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p33Rows2Checked : checkPrefixes 13 p33Roles p33Rows2 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p33Rows3Checked : checkPrefixes 13 p33Roles p33Rows3 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p33Prefix : prefixMasks 13 p33Roles = (p33Rows0 ++ p33Rows1 ++ p33Rows2 ++ p33Rows3) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p34Rows0Checked : checkPrefixes 13 p34Roles p34Rows0 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p34Rows1Checked : checkPrefixes 13 p34Roles p34Rows1 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p34Rows2Checked : checkPrefixes 13 p34Roles p34Rows2 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p34Rows3Checked : checkPrefixes 13 p34Roles p34Rows3 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p34Prefix : prefixMasks 13 p34Roles = (p34Rows0 ++ p34Rows1 ++ p34Rows2 ++ p34Rows3) := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p35Rows0Checked : checkPrefixes 13 p35Roles p35Rows0 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p35Rows1Checked : checkPrefixes 13 p35Roles p35Rows1 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p35Rows2Checked : checkPrefixes 13 p35Roles p35Rows2 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p35Rows3Checked : checkPrefixes 13 p35Roles p35Rows3 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p35Prefix : prefixMasks 13 p35Roles = (p35Rows0 ++ p35Rows1 ++ p35Rows2 ++ p35Rows3) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p36Rows0Checked : checkPrefixes 13 p36Roles p36Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p36Rows1Checked : checkPrefixes 13 p36Roles p36Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p36Rows2Checked : checkPrefixes 13 p36Roles p36Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p36Rows3Checked : checkPrefixes 13 p36Roles p36Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p36Prefix : prefixMasks 13 p36Roles = (p36Rows0 ++ p36Rows1 ++ p36Rows2 ++ p36Rows3) := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p37Rows0Checked : checkPrefixes 13 p37Roles p37Rows0 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p37Rows1Checked : checkPrefixes 13 p37Roles p37Rows1 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p37Rows2Checked : checkPrefixes 13 p37Roles p37Rows2 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p37Rows3Checked : checkPrefixes 13 p37Roles p37Rows3 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p37Prefix : prefixMasks 13 p37Roles = (p37Rows0 ++ p37Rows1 ++ p37Rows2 ++ p37Rows3) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p39Rows0Checked : checkPrefixes 13 p39Roles p39Rows0 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p39Rows1Checked : checkPrefixes 13 p39Roles p39Rows1 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p39Rows2Checked : checkPrefixes 13 p39Roles p39Rows2 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p39Rows3Checked : checkPrefixes 13 p39Roles p39Rows3 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p39Rows4Checked : checkPrefixes 13 p39Roles p39Rows4 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p39Rows5Checked : checkPrefixes 13 p39Roles p39Rows5 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p39Prefix : prefixMasks 13 p39Roles = (p39Rows0 ++ p39Rows1 ++ p39Rows2 ++ p39Rows3 ++ p39Rows4 ++ p39Rows5) := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p40Rows0Checked : checkPrefixes 13 p40Roles p40Rows0 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p40Rows1Checked : checkPrefixes 13 p40Roles p40Rows1 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p40Rows2Checked : checkPrefixes 13 p40Roles p40Rows2 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p40Rows3Checked : checkPrefixes 13 p40Roles p40Rows3 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p40Rows4Checked : checkPrefixes 13 p40Roles p40Rows4 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p40Rows5Checked : checkPrefixes 13 p40Roles p40Rows5 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p40Prefix : prefixMasks 13 p40Roles = (p40Rows0 ++ p40Rows1 ++ p40Rows2 ++ p40Rows3 ++ p40Rows4 ++ p40Rows5) := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p41Rows0Checked : checkPrefixes 13 p41Roles p41Rows0 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p41Rows1Checked : checkPrefixes 13 p41Roles p41Rows1 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p41Rows2Checked : checkPrefixes 13 p41Roles p41Rows2 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p41Rows3Checked : checkPrefixes 13 p41Roles p41Rows3 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p41Rows4Checked : checkPrefixes 13 p41Roles p41Rows4 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p41Rows5Checked : checkPrefixes 13 p41Roles p41Rows5 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p41Prefix : prefixMasks 13 p41Roles = (p41Rows0 ++ p41Rows1 ++ p41Rows2 ++ p41Rows3 ++ p41Rows4 ++ p41Rows5) := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p42Rows0Checked : checkPrefixes 13 p42Roles p42Rows0 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p42Rows1Checked : checkPrefixes 13 p42Roles p42Rows1 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p42Rows2Checked : checkPrefixes 13 p42Roles p42Rows2 = true := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem p42Rows3Checked : checkPrefixes 13 p42Roles p42Rows3 = true := grpChk2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem p42Rows4Checked : checkPrefixes 13 p42Roles p42Rows4 = true := grpChk3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem p42Rows5Checked : checkPrefixes 13 p42Roles p42Rows5 = true := grpChk4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem p42Prefix : prefixMasks 13 p42Roles = (p42Rows0 ++ p42Rows1 ++ p42Rows2 ++ p42Rows3 ++ p42Rows4 ++ p42Rows5) := grpChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem poolAt_mem {i : Nat} (hi : i < 715) : poolAt i ∈ pool := by
  rw [← poolAt_list]
  exact List.mem_map_of_mem (List.mem_range.mpr hi)

private theorem poolAt_bound {i : Nat} (hi : i < 715) : poolAt i < 4096 :=
  List.mem_range.mp (List.mem_filter.mp (poolAt_mem hi)).1

private theorem poolAt_cover {b : Nat} (hb : b ∈ pool) : ∃ i < 715, poolAt i = b := by
  rw [← poolAt_list] at hb
  obtain ⟨i, hi, he⟩ := List.mem_map.mp hb
  exact ⟨i, List.mem_range.mp hi, he⟩

private theorem compressPoint (n : Nat) : Compress (pointMask n) (compactPoint n) := by
  intro i hi
  by_cases hn : n < 12
  · have h := List.all_eq_true.mp (List.all_eq_true.mp compactPoints_checked n
      (List.mem_range.mpr hn)) i (List.mem_range.mpr hi)
    exact (beq_iff_eq.mp h).trans (pointMask_bit hn (poolAt_bound hi)).symm
  · have ht := Nat.le_of_not_gt hn
    have hp : pointsMask.length ≤ n := ht
    have hc : compactPoints.length ≤ n := ht
    simp [pointMask, compactPoint, List.getElem?_eq_none hp, List.getElem?_eq_none hc]

private theorem compressFull : Compress fullMask compactFull := by
  intro i hi
  rw [compactFull_bit hi, fullMask_eq, Nat.testBit_two_pow_sub_one, decide_eq_true (poolAt_bound hi)]

private theorem compressPool : Compress poolMask compactFull := by
  intro i hi
  have hm := List.mem_filter.mp (poolAt_mem hi)
  have hpool := (beq_iff_eq.mp (List.all_eq_true.mp poolMask_checked _ hm.1)).trans hm.2
  rw [compactFull_bit hi, hpool]

private theorem compressMeets (a : Nat) : Compress (meetsMask a) (compactMeets a) := by
  unfold meetsMask compactMeets
  exact compressFoldr _ compressZero (fun j _ _ h => compressOr (compressPoint j) h)

private theorem compressIncompat (a : Nat) : Compress (incompatibleMask a) (compactIncompat a) := by
  unfold incompatibleMask compactIncompat
  apply compressFoldr _ compressZero
  intro i x z h
  apply compressOr h
  apply compressAnd (compressPoint i)
  exact compressFoldr _ compressZero (fun j _ _ h => compressOr (compressPoint j) h)

private theorem compressRows (eq : Nat) : Compress (rowsMask eq) (compactRows eq) := by
  unfold rowsMask compactRows
  exact compressFoldr _ compressZero (fun i _ _ h =>
    compressOr h (compressAnd (compressPoint i) (compressXor compressFull (compressPoint (i+1)))))

private theorem compressCompat (pre : List (Nat × Nat)) : Compress (compatMask pre) (compactCompat pre) := by
  unfold compatMask compactCompat
  exact compressFoldr _ compressFull (fun a _ _ h =>
    compressAnd (compressXor compressFull (compressIncompat a.2)) h)

private theorem compressMeet (m r role : Nat) (pre : List (Nat × Nat)) :
    Compress (meetMask m r role pre) (compactMeet m r role pre) := by
  unfold meetMask compactMeet
  apply compressFoldr _ compressFull
  intro a x z h
  split <;> first | exact h | exact compressAnd h (compressMeets a.2)

private theorem compressShort (m r role eq : Nat) (pre : List (Nat × Nat)) :
    Compress (shortCached m r role pre (compatMask pre) eq)
      (compactShort m r role pre (compactCompat pre) eq) := by
  have h := compressAnd (compressAnd
    (compressAnd compressPool (compressXor compressFull (compressRows eq))) (compressCompat pre))
      (compressMeet m r role pre)
  intro i hi
  simpa only [shortCached, compactShort, Nat.testBit_and, compactFull_bit hi, Bool.true_and] using h i hi

set_option maxRecDepth 32768 in
private theorem fastCompactScan_sound (m : Nat) (rs : List Nat) (pre : List (Nat × Nat))
    (h : fastCompactScan m rs pre = true) : scan m rs pre = true := by
  induction rs generalizing pre with
  | nil => exact h
  | cons role tail ih =>
    simp only [fastCompactScan, compactScan] at h
    unfold scan
    apply List.all_eq_true.mpr
    intro b hb
    by_cases ha : (allowed m tail.length role pre b && orderCandidate role pre b) = true
    · simp only [ha, Bool.not_true, Bool.false_or]
      apply ih
      have hp := Bool.and_eq_true_iff.mp ha
      have hl : (looseAllowed m tail.length pre b && orderCandidate role pre b) = true := by
        have h' := hp.1
        simp only [allowed, Bool.and_eq_true] at h'
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h'.1.1.2,h'.1.2⟩,hp.2⟩
      obtain ⟨j, hj, hbit, he⟩ := bitList_sound hb
      have hbnd : b < 4096 := by simpa [he] using hj
      have hbit' : (shortCached m tail.length role pre (compatMask pre)
          (sameRows (pre.map Prod.snd))).testBit b = true := by
        rw [← shortlistCache_equivalent]
        simpa [he] using hbit
      have hpool : b ∈ pool := by
        have hlp : b ∈ List.range 4096 := List.mem_range.mpr hbnd
        have hpool := beq_iff_eq.mp (List.all_eq_true.mp poolMask_checked b hlp)
        simp only [shortCached, Nat.testBit_and, Bool.and_eq_true] at hbit'
        exact List.mem_filter.mpr ⟨hlp, hpool.symm.trans hbit'.1.1.1⟩
      obtain ⟨i, hi, rfl⟩ := poolAt_cover hpool
      have hc := (compressShort m tail.length role (sameRows (pre.map Prod.snd)) pre i hi).trans hbit'
      have hi' : i < 2^10 := hi.trans (by decide)
      have hmem : i ∈ bitList 10 (compactShort m tail.length role pre (compactCompat pre)
          (sameRows (pre.map Prod.snd))) 0 := by
        simpa only [Nat.zero_add] using bitList_complete (offset := 0) hi' hc
      have hh := List.all_eq_true.mp h i hmem
      rw [hl, Bool.not_true, Bool.false_or] at hh
      change compactScan m tail (pre ++ [(role,poolAt i)])
        (compactCompat (pre ++ [(role,poolAt i)]))
        (sameRows ((pre ++ [(role,poolAt i)]).map Prod.snd)) = true
      rw [compactCompat_append, List.map_append, List.map_cons, List.map_nil, sameRows_append]
      exact hh
    · simp [Bool.eq_false_iff.mpr ha]

private theorem scan_ofPrefixes {m : Nat} {rs : List Nat} {ps : List (List Nat)}
    (he : prefixMasks m rs = ps) (hs : checkPrefixes m rs ps = true) :
    scan m rs [] = true := by
  apply splitScan_sound m 4
  apply List.all_eq_true.mpr
  intro p hp
  have hprs := splitScan_roles hp
  have hpm : p.2.map Prod.snd ∈ ps := he ▸ (List.mem_map_of_mem hp)
  have hc := List.all_eq_true.mp hs _ hpm
  change fastCompactScan m (rs.drop 4) ((rs.take 4).zip (p.2.map Prod.snd)) = true at hc
  have hm : p.2.map Prod.fst = rs.take 4 := by simpa using hprs.2
  rw [← hprs.1, ← hm, zip_projections] at hc
  exact fastCompactScan_sound _ _ _ hc

private theorem p0Scanned : scan 8 (roles 8 8 [1, 1, 1, 1, 1, 1, 1, 1]) [] = true := by
  have hRoles : roles 8 8 [1, 1, 1, 1, 1, 1, 1, 1] = p0Roles := by decide_cbv
  exact (congrArg (fun rs => scan 8 rs []) hRoles).trans
    (@scan_ofPrefixes 8 p0Roles (p0Rows0 ++ p0Rows1 ++ p0Rows2 ++ p0Rows3 ++ p0Rows4 ++ p0Rows5 ++ p0Rows6 ++ p0Rows7 ++ p0Rows8 ++ p0Rows9) p0Prefix (@checkPrefixes_append 8 p0Roles p0Rows0 (p0Rows1 ++ p0Rows2 ++ p0Rows3 ++ p0Rows4 ++ p0Rows5 ++ p0Rows6 ++ p0Rows7 ++ p0Rows8 ++ p0Rows9) p0Rows0Checked (@checkPrefixes_append 8 p0Roles p0Rows1 (p0Rows2 ++ p0Rows3 ++ p0Rows4 ++ p0Rows5 ++ p0Rows6 ++ p0Rows7 ++ p0Rows8 ++ p0Rows9) p0Rows1Checked (@checkPrefixes_append 8 p0Roles p0Rows2 (p0Rows3 ++ p0Rows4 ++ p0Rows5 ++ p0Rows6 ++ p0Rows7 ++ p0Rows8 ++ p0Rows9) p0Rows2Checked (@checkPrefixes_append 8 p0Roles p0Rows3 (p0Rows4 ++ p0Rows5 ++ p0Rows6 ++ p0Rows7 ++ p0Rows8 ++ p0Rows9) p0Rows3Checked (@checkPrefixes_append 8 p0Roles p0Rows4 (p0Rows5 ++ p0Rows6 ++ p0Rows7 ++ p0Rows8 ++ p0Rows9) p0Rows4Checked (@checkPrefixes_append 8 p0Roles p0Rows5 (p0Rows6 ++ p0Rows7 ++ p0Rows8 ++ p0Rows9) p0Rows5Checked (@checkPrefixes_append 8 p0Roles p0Rows6 (p0Rows7 ++ p0Rows8 ++ p0Rows9) p0Rows6Checked (@checkPrefixes_append 8 p0Roles p0Rows7 (p0Rows8 ++ p0Rows9) p0Rows7Checked (@checkPrefixes_append 8 p0Roles p0Rows8 (p0Rows9) p0Rows8Checked (p0Rows9Checked)))))))))))
private theorem p1Scanned : scan 9 (roles 9 8 [1, 1, 1, 1, 1, 1, 1, 1]) [] = true := by
  have hRoles : roles 9 8 [1, 1, 1, 1, 1, 1, 1, 1] = p1Roles := by decide_cbv
  exact (congrArg (fun rs => scan 9 rs []) hRoles).trans
    (@scan_ofPrefixes 9 p1Roles (p1Rows0 ++ p1Rows1 ++ p1Rows2 ++ p1Rows3 ++ p1Rows4 ++ p1Rows5 ++ p1Rows6 ++ p1Rows7 ++ p1Rows8 ++ p1Rows9) p1Prefix (@checkPrefixes_append 9 p1Roles p1Rows0 (p1Rows1 ++ p1Rows2 ++ p1Rows3 ++ p1Rows4 ++ p1Rows5 ++ p1Rows6 ++ p1Rows7 ++ p1Rows8 ++ p1Rows9) p1Rows0Checked (@checkPrefixes_append 9 p1Roles p1Rows1 (p1Rows2 ++ p1Rows3 ++ p1Rows4 ++ p1Rows5 ++ p1Rows6 ++ p1Rows7 ++ p1Rows8 ++ p1Rows9) p1Rows1Checked (@checkPrefixes_append 9 p1Roles p1Rows2 (p1Rows3 ++ p1Rows4 ++ p1Rows5 ++ p1Rows6 ++ p1Rows7 ++ p1Rows8 ++ p1Rows9) p1Rows2Checked (@checkPrefixes_append 9 p1Roles p1Rows3 (p1Rows4 ++ p1Rows5 ++ p1Rows6 ++ p1Rows7 ++ p1Rows8 ++ p1Rows9) p1Rows3Checked (@checkPrefixes_append 9 p1Roles p1Rows4 (p1Rows5 ++ p1Rows6 ++ p1Rows7 ++ p1Rows8 ++ p1Rows9) p1Rows4Checked (@checkPrefixes_append 9 p1Roles p1Rows5 (p1Rows6 ++ p1Rows7 ++ p1Rows8 ++ p1Rows9) p1Rows5Checked (@checkPrefixes_append 9 p1Roles p1Rows6 (p1Rows7 ++ p1Rows8 ++ p1Rows9) p1Rows6Checked (@checkPrefixes_append 9 p1Roles p1Rows7 (p1Rows8 ++ p1Rows9) p1Rows7Checked (@checkPrefixes_append 9 p1Roles p1Rows8 (p1Rows9) p1Rows8Checked (p1Rows9Checked)))))))))))
private theorem p2Scanned : scan 9 (roles 9 9 [1, 1, 1, 1, 1, 1, 3]) [] = true := by
  have hRoles : roles 9 9 [1, 1, 1, 1, 1, 1, 3] = p2Roles := by decide_cbv
  exact (congrArg (fun rs => scan 9 rs []) hRoles).trans
    (@scan_ofPrefixes 9 p2Roles (p2Rows0 ++ p2Rows1 ++ p2Rows2 ++ p2Rows3 ++ p2Rows4 ++ p2Rows5 ++ p2Rows6 ++ p2Rows7 ++ p2Rows8 ++ p2Rows9) p2Prefix (@checkPrefixes_append 9 p2Roles p2Rows0 (p2Rows1 ++ p2Rows2 ++ p2Rows3 ++ p2Rows4 ++ p2Rows5 ++ p2Rows6 ++ p2Rows7 ++ p2Rows8 ++ p2Rows9) p2Rows0Checked (@checkPrefixes_append 9 p2Roles p2Rows1 (p2Rows2 ++ p2Rows3 ++ p2Rows4 ++ p2Rows5 ++ p2Rows6 ++ p2Rows7 ++ p2Rows8 ++ p2Rows9) p2Rows1Checked (@checkPrefixes_append 9 p2Roles p2Rows2 (p2Rows3 ++ p2Rows4 ++ p2Rows5 ++ p2Rows6 ++ p2Rows7 ++ p2Rows8 ++ p2Rows9) p2Rows2Checked (@checkPrefixes_append 9 p2Roles p2Rows3 (p2Rows4 ++ p2Rows5 ++ p2Rows6 ++ p2Rows7 ++ p2Rows8 ++ p2Rows9) p2Rows3Checked (@checkPrefixes_append 9 p2Roles p2Rows4 (p2Rows5 ++ p2Rows6 ++ p2Rows7 ++ p2Rows8 ++ p2Rows9) p2Rows4Checked (@checkPrefixes_append 9 p2Roles p2Rows5 (p2Rows6 ++ p2Rows7 ++ p2Rows8 ++ p2Rows9) p2Rows5Checked (@checkPrefixes_append 9 p2Roles p2Rows6 (p2Rows7 ++ p2Rows8 ++ p2Rows9) p2Rows6Checked (@checkPrefixes_append 9 p2Roles p2Rows7 (p2Rows8 ++ p2Rows9) p2Rows7Checked (@checkPrefixes_append 9 p2Roles p2Rows8 (p2Rows9) p2Rows8Checked (p2Rows9Checked)))))))))))
private theorem p3Scanned : scan 10 (roles 10 8 [1, 1, 1, 1, 1, 1, 1, 1]) [] = true := by
  have hRoles : roles 10 8 [1, 1, 1, 1, 1, 1, 1, 1] = p3Roles := by decide_cbv
  exact (congrArg (fun rs => scan 10 rs []) hRoles).trans
    (@scan_ofPrefixes 10 p3Roles (p3Rows0 ++ p3Rows1 ++ p3Rows2 ++ p3Rows3 ++ p3Rows4 ++ p3Rows5 ++ p3Rows6 ++ p3Rows7 ++ p3Rows8 ++ p3Rows9) p3Prefix (@checkPrefixes_append 10 p3Roles p3Rows0 (p3Rows1 ++ p3Rows2 ++ p3Rows3 ++ p3Rows4 ++ p3Rows5 ++ p3Rows6 ++ p3Rows7 ++ p3Rows8 ++ p3Rows9) p3Rows0Checked (@checkPrefixes_append 10 p3Roles p3Rows1 (p3Rows2 ++ p3Rows3 ++ p3Rows4 ++ p3Rows5 ++ p3Rows6 ++ p3Rows7 ++ p3Rows8 ++ p3Rows9) p3Rows1Checked (@checkPrefixes_append 10 p3Roles p3Rows2 (p3Rows3 ++ p3Rows4 ++ p3Rows5 ++ p3Rows6 ++ p3Rows7 ++ p3Rows8 ++ p3Rows9) p3Rows2Checked (@checkPrefixes_append 10 p3Roles p3Rows3 (p3Rows4 ++ p3Rows5 ++ p3Rows6 ++ p3Rows7 ++ p3Rows8 ++ p3Rows9) p3Rows3Checked (@checkPrefixes_append 10 p3Roles p3Rows4 (p3Rows5 ++ p3Rows6 ++ p3Rows7 ++ p3Rows8 ++ p3Rows9) p3Rows4Checked (@checkPrefixes_append 10 p3Roles p3Rows5 (p3Rows6 ++ p3Rows7 ++ p3Rows8 ++ p3Rows9) p3Rows5Checked (@checkPrefixes_append 10 p3Roles p3Rows6 (p3Rows7 ++ p3Rows8 ++ p3Rows9) p3Rows6Checked (@checkPrefixes_append 10 p3Roles p3Rows7 (p3Rows8 ++ p3Rows9) p3Rows7Checked (@checkPrefixes_append 10 p3Roles p3Rows8 (p3Rows9) p3Rows8Checked (p3Rows9Checked)))))))))))
private theorem p4Scanned : scan 10 (roles 10 9 [1, 1, 1, 1, 1, 1, 3]) [] = true := by
  have hRoles : roles 10 9 [1, 1, 1, 1, 1, 1, 3] = p4Roles := by decide_cbv
  exact (congrArg (fun rs => scan 10 rs []) hRoles).trans
    (@scan_ofPrefixes 10 p4Roles (p4Rows0 ++ p4Rows1 ++ p4Rows2 ++ p4Rows3 ++ p4Rows4 ++ p4Rows5 ++ p4Rows6 ++ p4Rows7 ++ p4Rows8 ++ p4Rows9) p4Prefix (@checkPrefixes_append 10 p4Roles p4Rows0 (p4Rows1 ++ p4Rows2 ++ p4Rows3 ++ p4Rows4 ++ p4Rows5 ++ p4Rows6 ++ p4Rows7 ++ p4Rows8 ++ p4Rows9) p4Rows0Checked (@checkPrefixes_append 10 p4Roles p4Rows1 (p4Rows2 ++ p4Rows3 ++ p4Rows4 ++ p4Rows5 ++ p4Rows6 ++ p4Rows7 ++ p4Rows8 ++ p4Rows9) p4Rows1Checked (@checkPrefixes_append 10 p4Roles p4Rows2 (p4Rows3 ++ p4Rows4 ++ p4Rows5 ++ p4Rows6 ++ p4Rows7 ++ p4Rows8 ++ p4Rows9) p4Rows2Checked (@checkPrefixes_append 10 p4Roles p4Rows3 (p4Rows4 ++ p4Rows5 ++ p4Rows6 ++ p4Rows7 ++ p4Rows8 ++ p4Rows9) p4Rows3Checked (@checkPrefixes_append 10 p4Roles p4Rows4 (p4Rows5 ++ p4Rows6 ++ p4Rows7 ++ p4Rows8 ++ p4Rows9) p4Rows4Checked (@checkPrefixes_append 10 p4Roles p4Rows5 (p4Rows6 ++ p4Rows7 ++ p4Rows8 ++ p4Rows9) p4Rows5Checked (@checkPrefixes_append 10 p4Roles p4Rows6 (p4Rows7 ++ p4Rows8 ++ p4Rows9) p4Rows6Checked (@checkPrefixes_append 10 p4Roles p4Rows7 (p4Rows8 ++ p4Rows9) p4Rows7Checked (@checkPrefixes_append 10 p4Roles p4Rows8 (p4Rows9) p4Rows8Checked (p4Rows9Checked)))))))))))
private theorem p5Scanned : scan 10 (roles 10 10 [1, 1, 1, 1, 1, 5]) [] = true := by
  have hRoles : roles 10 10 [1, 1, 1, 1, 1, 5] = p5Roles := by decide_cbv
  exact (congrArg (fun rs => scan 10 rs []) hRoles).trans
    (@scan_ofPrefixes 10 p5Roles (p5Rows0 ++ p5Rows1 ++ p5Rows2 ++ p5Rows3 ++ p5Rows4 ++ p5Rows5 ++ p5Rows6 ++ p5Rows7 ++ p5Rows8 ++ p5Rows9) p5Prefix (@checkPrefixes_append 10 p5Roles p5Rows0 (p5Rows1 ++ p5Rows2 ++ p5Rows3 ++ p5Rows4 ++ p5Rows5 ++ p5Rows6 ++ p5Rows7 ++ p5Rows8 ++ p5Rows9) p5Rows0Checked (@checkPrefixes_append 10 p5Roles p5Rows1 (p5Rows2 ++ p5Rows3 ++ p5Rows4 ++ p5Rows5 ++ p5Rows6 ++ p5Rows7 ++ p5Rows8 ++ p5Rows9) p5Rows1Checked (@checkPrefixes_append 10 p5Roles p5Rows2 (p5Rows3 ++ p5Rows4 ++ p5Rows5 ++ p5Rows6 ++ p5Rows7 ++ p5Rows8 ++ p5Rows9) p5Rows2Checked (@checkPrefixes_append 10 p5Roles p5Rows3 (p5Rows4 ++ p5Rows5 ++ p5Rows6 ++ p5Rows7 ++ p5Rows8 ++ p5Rows9) p5Rows3Checked (@checkPrefixes_append 10 p5Roles p5Rows4 (p5Rows5 ++ p5Rows6 ++ p5Rows7 ++ p5Rows8 ++ p5Rows9) p5Rows4Checked (@checkPrefixes_append 10 p5Roles p5Rows5 (p5Rows6 ++ p5Rows7 ++ p5Rows8 ++ p5Rows9) p5Rows5Checked (@checkPrefixes_append 10 p5Roles p5Rows6 (p5Rows7 ++ p5Rows8 ++ p5Rows9) p5Rows6Checked (@checkPrefixes_append 10 p5Roles p5Rows7 (p5Rows8 ++ p5Rows9) p5Rows7Checked (@checkPrefixes_append 10 p5Roles p5Rows8 (p5Rows9) p5Rows8Checked (p5Rows9Checked)))))))))))
private theorem p6Scanned : scan 10 (roles 10 10 [1, 1, 1, 1, 3, 3]) [] = true := by
  have hRoles : roles 10 10 [1, 1, 1, 1, 3, 3] = p6Roles := by decide_cbv
  exact (congrArg (fun rs => scan 10 rs []) hRoles).trans
    (@scan_ofPrefixes 10 p6Roles (p6Rows0 ++ p6Rows1 ++ p6Rows2 ++ p6Rows3 ++ p6Rows4 ++ p6Rows5 ++ p6Rows6 ++ p6Rows7 ++ p6Rows8 ++ p6Rows9) p6Prefix (@checkPrefixes_append 10 p6Roles p6Rows0 (p6Rows1 ++ p6Rows2 ++ p6Rows3 ++ p6Rows4 ++ p6Rows5 ++ p6Rows6 ++ p6Rows7 ++ p6Rows8 ++ p6Rows9) p6Rows0Checked (@checkPrefixes_append 10 p6Roles p6Rows1 (p6Rows2 ++ p6Rows3 ++ p6Rows4 ++ p6Rows5 ++ p6Rows6 ++ p6Rows7 ++ p6Rows8 ++ p6Rows9) p6Rows1Checked (@checkPrefixes_append 10 p6Roles p6Rows2 (p6Rows3 ++ p6Rows4 ++ p6Rows5 ++ p6Rows6 ++ p6Rows7 ++ p6Rows8 ++ p6Rows9) p6Rows2Checked (@checkPrefixes_append 10 p6Roles p6Rows3 (p6Rows4 ++ p6Rows5 ++ p6Rows6 ++ p6Rows7 ++ p6Rows8 ++ p6Rows9) p6Rows3Checked (@checkPrefixes_append 10 p6Roles p6Rows4 (p6Rows5 ++ p6Rows6 ++ p6Rows7 ++ p6Rows8 ++ p6Rows9) p6Rows4Checked (@checkPrefixes_append 10 p6Roles p6Rows5 (p6Rows6 ++ p6Rows7 ++ p6Rows8 ++ p6Rows9) p6Rows5Checked (@checkPrefixes_append 10 p6Roles p6Rows6 (p6Rows7 ++ p6Rows8 ++ p6Rows9) p6Rows6Checked (@checkPrefixes_append 10 p6Roles p6Rows7 (p6Rows8 ++ p6Rows9) p6Rows7Checked (@checkPrefixes_append 10 p6Roles p6Rows8 (p6Rows9) p6Rows8Checked (p6Rows9Checked)))))))))))
private theorem p7Scanned : scan 11 (roles 11 8 [1, 1, 1, 1, 1, 1, 1, 1]) [] = true := by
  have hRoles : roles 11 8 [1, 1, 1, 1, 1, 1, 1, 1] = p7Roles := by decide_cbv
  exact (congrArg (fun rs => scan 11 rs []) hRoles).trans
    (@scan_ofPrefixes 11 p7Roles (p7Rows0 ++ p7Rows1 ++ p7Rows2 ++ p7Rows3 ++ p7Rows4 ++ p7Rows5 ++ p7Rows6) p7Prefix (@checkPrefixes_append 11 p7Roles p7Rows0 (p7Rows1 ++ p7Rows2 ++ p7Rows3 ++ p7Rows4 ++ p7Rows5 ++ p7Rows6) p7Rows0Checked (@checkPrefixes_append 11 p7Roles p7Rows1 (p7Rows2 ++ p7Rows3 ++ p7Rows4 ++ p7Rows5 ++ p7Rows6) p7Rows1Checked (@checkPrefixes_append 11 p7Roles p7Rows2 (p7Rows3 ++ p7Rows4 ++ p7Rows5 ++ p7Rows6) p7Rows2Checked (@checkPrefixes_append 11 p7Roles p7Rows3 (p7Rows4 ++ p7Rows5 ++ p7Rows6) p7Rows3Checked (@checkPrefixes_append 11 p7Roles p7Rows4 (p7Rows5 ++ p7Rows6) p7Rows4Checked (@checkPrefixes_append 11 p7Roles p7Rows5 (p7Rows6) p7Rows5Checked (p7Rows6Checked))))))))
private theorem p8Scanned : scan 11 (roles 11 9 [1, 1, 1, 1, 1, 1, 3]) [] = true := by
  have hRoles : roles 11 9 [1, 1, 1, 1, 1, 1, 3] = p8Roles := by decide_cbv
  exact (congrArg (fun rs => scan 11 rs []) hRoles).trans
    (@scan_ofPrefixes 11 p8Roles (p8Rows0 ++ p8Rows1 ++ p8Rows2 ++ p8Rows3 ++ p8Rows4 ++ p8Rows5 ++ p8Rows6) p8Prefix (@checkPrefixes_append 11 p8Roles p8Rows0 (p8Rows1 ++ p8Rows2 ++ p8Rows3 ++ p8Rows4 ++ p8Rows5 ++ p8Rows6) p8Rows0Checked (@checkPrefixes_append 11 p8Roles p8Rows1 (p8Rows2 ++ p8Rows3 ++ p8Rows4 ++ p8Rows5 ++ p8Rows6) p8Rows1Checked (@checkPrefixes_append 11 p8Roles p8Rows2 (p8Rows3 ++ p8Rows4 ++ p8Rows5 ++ p8Rows6) p8Rows2Checked (@checkPrefixes_append 11 p8Roles p8Rows3 (p8Rows4 ++ p8Rows5 ++ p8Rows6) p8Rows3Checked (@checkPrefixes_append 11 p8Roles p8Rows4 (p8Rows5 ++ p8Rows6) p8Rows4Checked (@checkPrefixes_append 11 p8Roles p8Rows5 (p8Rows6) p8Rows5Checked (p8Rows6Checked))))))))
private theorem p9Scanned : scan 11 (roles 11 10 [1, 1, 1, 1, 1, 5]) [] = true := by
  have hRoles : roles 11 10 [1, 1, 1, 1, 1, 5] = p9Roles := by decide_cbv
  exact (congrArg (fun rs => scan 11 rs []) hRoles).trans
    (@scan_ofPrefixes 11 p9Roles (p9Rows0 ++ p9Rows1 ++ p9Rows2 ++ p9Rows3 ++ p9Rows4 ++ p9Rows5 ++ p9Rows6) p9Prefix (@checkPrefixes_append 11 p9Roles p9Rows0 (p9Rows1 ++ p9Rows2 ++ p9Rows3 ++ p9Rows4 ++ p9Rows5 ++ p9Rows6) p9Rows0Checked (@checkPrefixes_append 11 p9Roles p9Rows1 (p9Rows2 ++ p9Rows3 ++ p9Rows4 ++ p9Rows5 ++ p9Rows6) p9Rows1Checked (@checkPrefixes_append 11 p9Roles p9Rows2 (p9Rows3 ++ p9Rows4 ++ p9Rows5 ++ p9Rows6) p9Rows2Checked (@checkPrefixes_append 11 p9Roles p9Rows3 (p9Rows4 ++ p9Rows5 ++ p9Rows6) p9Rows3Checked (@checkPrefixes_append 11 p9Roles p9Rows4 (p9Rows5 ++ p9Rows6) p9Rows4Checked (@checkPrefixes_append 11 p9Roles p9Rows5 (p9Rows6) p9Rows5Checked (p9Rows6Checked))))))))
private theorem p10Scanned : scan 11 (roles 11 10 [1, 1, 1, 1, 3, 3]) [] = true := by
  have hRoles : roles 11 10 [1, 1, 1, 1, 3, 3] = p10Roles := by decide_cbv
  exact (congrArg (fun rs => scan 11 rs []) hRoles).trans
    (@scan_ofPrefixes 11 p10Roles (p10Rows0 ++ p10Rows1 ++ p10Rows2 ++ p10Rows3 ++ p10Rows4 ++ p10Rows5 ++ p10Rows6) p10Prefix (@checkPrefixes_append 11 p10Roles p10Rows0 (p10Rows1 ++ p10Rows2 ++ p10Rows3 ++ p10Rows4 ++ p10Rows5 ++ p10Rows6) p10Rows0Checked (@checkPrefixes_append 11 p10Roles p10Rows1 (p10Rows2 ++ p10Rows3 ++ p10Rows4 ++ p10Rows5 ++ p10Rows6) p10Rows1Checked (@checkPrefixes_append 11 p10Roles p10Rows2 (p10Rows3 ++ p10Rows4 ++ p10Rows5 ++ p10Rows6) p10Rows2Checked (@checkPrefixes_append 11 p10Roles p10Rows3 (p10Rows4 ++ p10Rows5 ++ p10Rows6) p10Rows3Checked (@checkPrefixes_append 11 p10Roles p10Rows4 (p10Rows5 ++ p10Rows6) p10Rows4Checked (@checkPrefixes_append 11 p10Roles p10Rows5 (p10Rows6) p10Rows5Checked (p10Rows6Checked))))))))
private theorem p11Scanned : scan 11 (roles 11 11 [1, 1, 1, 1, 7]) [] = true := by
  have hRoles : roles 11 11 [1, 1, 1, 1, 7] = p11Roles := by decide_cbv
  exact (congrArg (fun rs => scan 11 rs []) hRoles).trans
    (@scan_ofPrefixes 11 p11Roles (p11Rows0 ++ p11Rows1 ++ p11Rows2 ++ p11Rows3 ++ p11Rows4 ++ p11Rows5 ++ p11Rows6) p11Prefix (@checkPrefixes_append 11 p11Roles p11Rows0 (p11Rows1 ++ p11Rows2 ++ p11Rows3 ++ p11Rows4 ++ p11Rows5 ++ p11Rows6) p11Rows0Checked (@checkPrefixes_append 11 p11Roles p11Rows1 (p11Rows2 ++ p11Rows3 ++ p11Rows4 ++ p11Rows5 ++ p11Rows6) p11Rows1Checked (@checkPrefixes_append 11 p11Roles p11Rows2 (p11Rows3 ++ p11Rows4 ++ p11Rows5 ++ p11Rows6) p11Rows2Checked (@checkPrefixes_append 11 p11Roles p11Rows3 (p11Rows4 ++ p11Rows5 ++ p11Rows6) p11Rows3Checked (@checkPrefixes_append 11 p11Roles p11Rows4 (p11Rows5 ++ p11Rows6) p11Rows4Checked (@checkPrefixes_append 11 p11Roles p11Rows5 (p11Rows6) p11Rows5Checked (p11Rows6Checked))))))))
private theorem p12Scanned : scan 11 (roles 11 11 [1, 1, 1, 3, 5]) [] = true := by
  have hRoles : roles 11 11 [1, 1, 1, 3, 5] = p12Roles := by decide_cbv
  exact (congrArg (fun rs => scan 11 rs []) hRoles).trans
    (@scan_ofPrefixes 11 p12Roles (p12Rows0 ++ p12Rows1 ++ p12Rows2 ++ p12Rows3 ++ p12Rows4 ++ p12Rows5 ++ p12Rows6 ++ p12Rows7 ++ p12Rows8) p12Prefix (@checkPrefixes_append 11 p12Roles p12Rows0 (p12Rows1 ++ p12Rows2 ++ p12Rows3 ++ p12Rows4 ++ p12Rows5 ++ p12Rows6 ++ p12Rows7 ++ p12Rows8) p12Rows0Checked (@checkPrefixes_append 11 p12Roles p12Rows1 (p12Rows2 ++ p12Rows3 ++ p12Rows4 ++ p12Rows5 ++ p12Rows6 ++ p12Rows7 ++ p12Rows8) p12Rows1Checked (@checkPrefixes_append 11 p12Roles p12Rows2 (p12Rows3 ++ p12Rows4 ++ p12Rows5 ++ p12Rows6 ++ p12Rows7 ++ p12Rows8) p12Rows2Checked (@checkPrefixes_append 11 p12Roles p12Rows3 (p12Rows4 ++ p12Rows5 ++ p12Rows6 ++ p12Rows7 ++ p12Rows8) p12Rows3Checked (@checkPrefixes_append 11 p12Roles p12Rows4 (p12Rows5 ++ p12Rows6 ++ p12Rows7 ++ p12Rows8) p12Rows4Checked (@checkPrefixes_append 11 p12Roles p12Rows5 (p12Rows6 ++ p12Rows7 ++ p12Rows8) p12Rows5Checked (@checkPrefixes_append 11 p12Roles p12Rows6 (p12Rows7 ++ p12Rows8) p12Rows6Checked (@checkPrefixes_append 11 p12Roles p12Rows7 (p12Rows8) p12Rows7Checked (p12Rows8Checked))))))))))
private theorem p13Scanned : scan 11 (roles 11 11 [1, 1, 3, 3, 3]) [] = true := by
  have hRoles : roles 11 11 [1, 1, 3, 3, 3] = p13Roles := by decide_cbv
  exact (congrArg (fun rs => scan 11 rs []) hRoles).trans
    (@scan_ofPrefixes 11 p13Roles (p13Rows0 ++ p13Rows1 ++ p13Rows2 ++ p13Rows3 ++ p13Rows4 ++ p13Rows5 ++ p13Rows6 ++ p13Rows7 ++ p13Rows8) p13Prefix (@checkPrefixes_append 11 p13Roles p13Rows0 (p13Rows1 ++ p13Rows2 ++ p13Rows3 ++ p13Rows4 ++ p13Rows5 ++ p13Rows6 ++ p13Rows7 ++ p13Rows8) p13Rows0Checked (@checkPrefixes_append 11 p13Roles p13Rows1 (p13Rows2 ++ p13Rows3 ++ p13Rows4 ++ p13Rows5 ++ p13Rows6 ++ p13Rows7 ++ p13Rows8) p13Rows1Checked (@checkPrefixes_append 11 p13Roles p13Rows2 (p13Rows3 ++ p13Rows4 ++ p13Rows5 ++ p13Rows6 ++ p13Rows7 ++ p13Rows8) p13Rows2Checked (@checkPrefixes_append 11 p13Roles p13Rows3 (p13Rows4 ++ p13Rows5 ++ p13Rows6 ++ p13Rows7 ++ p13Rows8) p13Rows3Checked (@checkPrefixes_append 11 p13Roles p13Rows4 (p13Rows5 ++ p13Rows6 ++ p13Rows7 ++ p13Rows8) p13Rows4Checked (@checkPrefixes_append 11 p13Roles p13Rows5 (p13Rows6 ++ p13Rows7 ++ p13Rows8) p13Rows5Checked (@checkPrefixes_append 11 p13Roles p13Rows6 (p13Rows7 ++ p13Rows8) p13Rows6Checked (@checkPrefixes_append 11 p13Roles p13Rows7 (p13Rows8) p13Rows7Checked (p13Rows8Checked))))))))))
private theorem p14Scanned : scan 12 (roles 12 8 [1, 1, 1, 1, 1, 1, 1, 1]) [] = true := by
  have hRoles : roles 12 8 [1, 1, 1, 1, 1, 1, 1, 1] = p14Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p14Roles (p14Rows0 ++ p14Rows1 ++ p14Rows2 ++ p14Rows3 ++ p14Rows4 ++ p14Rows5 ++ p14Rows6) p14Prefix (@checkPrefixes_append 12 p14Roles p14Rows0 (p14Rows1 ++ p14Rows2 ++ p14Rows3 ++ p14Rows4 ++ p14Rows5 ++ p14Rows6) p14Rows0Checked (@checkPrefixes_append 12 p14Roles p14Rows1 (p14Rows2 ++ p14Rows3 ++ p14Rows4 ++ p14Rows5 ++ p14Rows6) p14Rows1Checked (@checkPrefixes_append 12 p14Roles p14Rows2 (p14Rows3 ++ p14Rows4 ++ p14Rows5 ++ p14Rows6) p14Rows2Checked (@checkPrefixes_append 12 p14Roles p14Rows3 (p14Rows4 ++ p14Rows5 ++ p14Rows6) p14Rows3Checked (@checkPrefixes_append 12 p14Roles p14Rows4 (p14Rows5 ++ p14Rows6) p14Rows4Checked (@checkPrefixes_append 12 p14Roles p14Rows5 (p14Rows6) p14Rows5Checked (p14Rows6Checked))))))))
private theorem p15Scanned : scan 12 (roles 12 9 [1, 1, 1, 1, 1, 1, 3]) [] = true := by
  have hRoles : roles 12 9 [1, 1, 1, 1, 1, 1, 3] = p15Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p15Roles (p15Rows0 ++ p15Rows1 ++ p15Rows2 ++ p15Rows3 ++ p15Rows4 ++ p15Rows5 ++ p15Rows6) p15Prefix (@checkPrefixes_append 12 p15Roles p15Rows0 (p15Rows1 ++ p15Rows2 ++ p15Rows3 ++ p15Rows4 ++ p15Rows5 ++ p15Rows6) p15Rows0Checked (@checkPrefixes_append 12 p15Roles p15Rows1 (p15Rows2 ++ p15Rows3 ++ p15Rows4 ++ p15Rows5 ++ p15Rows6) p15Rows1Checked (@checkPrefixes_append 12 p15Roles p15Rows2 (p15Rows3 ++ p15Rows4 ++ p15Rows5 ++ p15Rows6) p15Rows2Checked (@checkPrefixes_append 12 p15Roles p15Rows3 (p15Rows4 ++ p15Rows5 ++ p15Rows6) p15Rows3Checked (@checkPrefixes_append 12 p15Roles p15Rows4 (p15Rows5 ++ p15Rows6) p15Rows4Checked (@checkPrefixes_append 12 p15Roles p15Rows5 (p15Rows6) p15Rows5Checked (p15Rows6Checked))))))))
private theorem p16Scanned : scan 12 (roles 12 10 [1, 1, 1, 1, 1, 5]) [] = true := by
  have hRoles : roles 12 10 [1, 1, 1, 1, 1, 5] = p16Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p16Roles (p16Rows0 ++ p16Rows1 ++ p16Rows2 ++ p16Rows3 ++ p16Rows4 ++ p16Rows5 ++ p16Rows6) p16Prefix (@checkPrefixes_append 12 p16Roles p16Rows0 (p16Rows1 ++ p16Rows2 ++ p16Rows3 ++ p16Rows4 ++ p16Rows5 ++ p16Rows6) p16Rows0Checked (@checkPrefixes_append 12 p16Roles p16Rows1 (p16Rows2 ++ p16Rows3 ++ p16Rows4 ++ p16Rows5 ++ p16Rows6) p16Rows1Checked (@checkPrefixes_append 12 p16Roles p16Rows2 (p16Rows3 ++ p16Rows4 ++ p16Rows5 ++ p16Rows6) p16Rows2Checked (@checkPrefixes_append 12 p16Roles p16Rows3 (p16Rows4 ++ p16Rows5 ++ p16Rows6) p16Rows3Checked (@checkPrefixes_append 12 p16Roles p16Rows4 (p16Rows5 ++ p16Rows6) p16Rows4Checked (@checkPrefixes_append 12 p16Roles p16Rows5 (p16Rows6) p16Rows5Checked (p16Rows6Checked))))))))
private theorem p17Scanned : scan 12 (roles 12 10 [1, 1, 1, 1, 3, 3]) [] = true := by
  have hRoles : roles 12 10 [1, 1, 1, 1, 3, 3] = p17Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p17Roles (p17Rows0 ++ p17Rows1 ++ p17Rows2 ++ p17Rows3 ++ p17Rows4 ++ p17Rows5 ++ p17Rows6) p17Prefix (@checkPrefixes_append 12 p17Roles p17Rows0 (p17Rows1 ++ p17Rows2 ++ p17Rows3 ++ p17Rows4 ++ p17Rows5 ++ p17Rows6) p17Rows0Checked (@checkPrefixes_append 12 p17Roles p17Rows1 (p17Rows2 ++ p17Rows3 ++ p17Rows4 ++ p17Rows5 ++ p17Rows6) p17Rows1Checked (@checkPrefixes_append 12 p17Roles p17Rows2 (p17Rows3 ++ p17Rows4 ++ p17Rows5 ++ p17Rows6) p17Rows2Checked (@checkPrefixes_append 12 p17Roles p17Rows3 (p17Rows4 ++ p17Rows5 ++ p17Rows6) p17Rows3Checked (@checkPrefixes_append 12 p17Roles p17Rows4 (p17Rows5 ++ p17Rows6) p17Rows4Checked (@checkPrefixes_append 12 p17Roles p17Rows5 (p17Rows6) p17Rows5Checked (p17Rows6Checked))))))))
private theorem p18Scanned : scan 12 (roles 12 11 [1, 1, 1, 1, 7]) [] = true := by
  have hRoles : roles 12 11 [1, 1, 1, 1, 7] = p18Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p18Roles (p18Rows0 ++ p18Rows1 ++ p18Rows2 ++ p18Rows3 ++ p18Rows4 ++ p18Rows5 ++ p18Rows6) p18Prefix (@checkPrefixes_append 12 p18Roles p18Rows0 (p18Rows1 ++ p18Rows2 ++ p18Rows3 ++ p18Rows4 ++ p18Rows5 ++ p18Rows6) p18Rows0Checked (@checkPrefixes_append 12 p18Roles p18Rows1 (p18Rows2 ++ p18Rows3 ++ p18Rows4 ++ p18Rows5 ++ p18Rows6) p18Rows1Checked (@checkPrefixes_append 12 p18Roles p18Rows2 (p18Rows3 ++ p18Rows4 ++ p18Rows5 ++ p18Rows6) p18Rows2Checked (@checkPrefixes_append 12 p18Roles p18Rows3 (p18Rows4 ++ p18Rows5 ++ p18Rows6) p18Rows3Checked (@checkPrefixes_append 12 p18Roles p18Rows4 (p18Rows5 ++ p18Rows6) p18Rows4Checked (@checkPrefixes_append 12 p18Roles p18Rows5 (p18Rows6) p18Rows5Checked (p18Rows6Checked))))))))
private theorem p19Scanned : scan 12 (roles 12 11 [1, 1, 1, 3, 5]) [] = true := by
  have hRoles : roles 12 11 [1, 1, 1, 3, 5] = p19Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p19Roles (p19Rows0 ++ p19Rows1 ++ p19Rows2 ++ p19Rows3 ++ p19Rows4 ++ p19Rows5 ++ p19Rows6 ++ p19Rows7 ++ p19Rows8) p19Prefix (@checkPrefixes_append 12 p19Roles p19Rows0 (p19Rows1 ++ p19Rows2 ++ p19Rows3 ++ p19Rows4 ++ p19Rows5 ++ p19Rows6 ++ p19Rows7 ++ p19Rows8) p19Rows0Checked (@checkPrefixes_append 12 p19Roles p19Rows1 (p19Rows2 ++ p19Rows3 ++ p19Rows4 ++ p19Rows5 ++ p19Rows6 ++ p19Rows7 ++ p19Rows8) p19Rows1Checked (@checkPrefixes_append 12 p19Roles p19Rows2 (p19Rows3 ++ p19Rows4 ++ p19Rows5 ++ p19Rows6 ++ p19Rows7 ++ p19Rows8) p19Rows2Checked (@checkPrefixes_append 12 p19Roles p19Rows3 (p19Rows4 ++ p19Rows5 ++ p19Rows6 ++ p19Rows7 ++ p19Rows8) p19Rows3Checked (@checkPrefixes_append 12 p19Roles p19Rows4 (p19Rows5 ++ p19Rows6 ++ p19Rows7 ++ p19Rows8) p19Rows4Checked (@checkPrefixes_append 12 p19Roles p19Rows5 (p19Rows6 ++ p19Rows7 ++ p19Rows8) p19Rows5Checked (@checkPrefixes_append 12 p19Roles p19Rows6 (p19Rows7 ++ p19Rows8) p19Rows6Checked (@checkPrefixes_append 12 p19Roles p19Rows7 (p19Rows8) p19Rows7Checked (p19Rows8Checked))))))))))
private theorem p20Scanned : scan 12 (roles 12 11 [1, 1, 3, 3, 3]) [] = true := by
  have hRoles : roles 12 11 [1, 1, 3, 3, 3] = p20Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p20Roles (p20Rows0 ++ p20Rows1 ++ p20Rows2 ++ p20Rows3 ++ p20Rows4 ++ p20Rows5 ++ p20Rows6 ++ p20Rows7 ++ p20Rows8) p20Prefix (@checkPrefixes_append 12 p20Roles p20Rows0 (p20Rows1 ++ p20Rows2 ++ p20Rows3 ++ p20Rows4 ++ p20Rows5 ++ p20Rows6 ++ p20Rows7 ++ p20Rows8) p20Rows0Checked (@checkPrefixes_append 12 p20Roles p20Rows1 (p20Rows2 ++ p20Rows3 ++ p20Rows4 ++ p20Rows5 ++ p20Rows6 ++ p20Rows7 ++ p20Rows8) p20Rows1Checked (@checkPrefixes_append 12 p20Roles p20Rows2 (p20Rows3 ++ p20Rows4 ++ p20Rows5 ++ p20Rows6 ++ p20Rows7 ++ p20Rows8) p20Rows2Checked (@checkPrefixes_append 12 p20Roles p20Rows3 (p20Rows4 ++ p20Rows5 ++ p20Rows6 ++ p20Rows7 ++ p20Rows8) p20Rows3Checked (@checkPrefixes_append 12 p20Roles p20Rows4 (p20Rows5 ++ p20Rows6 ++ p20Rows7 ++ p20Rows8) p20Rows4Checked (@checkPrefixes_append 12 p20Roles p20Rows5 (p20Rows6 ++ p20Rows7 ++ p20Rows8) p20Rows5Checked (@checkPrefixes_append 12 p20Roles p20Rows6 (p20Rows7 ++ p20Rows8) p20Rows6Checked (@checkPrefixes_append 12 p20Roles p20Rows7 (p20Rows8) p20Rows7Checked (p20Rows8Checked))))))))))
private theorem p21Scanned : scan 12 (roles 12 12 [1, 1, 1, 9]) [] = true := by
  have hRoles : roles 12 12 [1, 1, 1, 9] = p21Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p21Roles (p21Rows0 ++ p21Rows1 ++ p21Rows2 ++ p21Rows3 ++ p21Rows4 ++ p21Rows5 ++ p21Rows6 ++ p21Rows7 ++ p21Rows8) p21Prefix (@checkPrefixes_append 12 p21Roles p21Rows0 (p21Rows1 ++ p21Rows2 ++ p21Rows3 ++ p21Rows4 ++ p21Rows5 ++ p21Rows6 ++ p21Rows7 ++ p21Rows8) p21Rows0Checked (@checkPrefixes_append 12 p21Roles p21Rows1 (p21Rows2 ++ p21Rows3 ++ p21Rows4 ++ p21Rows5 ++ p21Rows6 ++ p21Rows7 ++ p21Rows8) p21Rows1Checked (@checkPrefixes_append 12 p21Roles p21Rows2 (p21Rows3 ++ p21Rows4 ++ p21Rows5 ++ p21Rows6 ++ p21Rows7 ++ p21Rows8) p21Rows2Checked (@checkPrefixes_append 12 p21Roles p21Rows3 (p21Rows4 ++ p21Rows5 ++ p21Rows6 ++ p21Rows7 ++ p21Rows8) p21Rows3Checked (@checkPrefixes_append 12 p21Roles p21Rows4 (p21Rows5 ++ p21Rows6 ++ p21Rows7 ++ p21Rows8) p21Rows4Checked (@checkPrefixes_append 12 p21Roles p21Rows5 (p21Rows6 ++ p21Rows7 ++ p21Rows8) p21Rows5Checked (@checkPrefixes_append 12 p21Roles p21Rows6 (p21Rows7 ++ p21Rows8) p21Rows6Checked (@checkPrefixes_append 12 p21Roles p21Rows7 (p21Rows8) p21Rows7Checked (p21Rows8Checked))))))))))
private theorem p22Scanned : scan 12 (roles 12 12 [1, 1, 3, 7]) [] = true := by
  have hRoles : roles 12 12 [1, 1, 3, 7] = p22Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p22Roles (p22Rows0 ++ p22Rows1 ++ p22Rows2 ++ p22Rows3 ++ p22Rows4 ++ p22Rows5 ++ p22Rows6 ++ p22Rows7 ++ p22Rows8) p22Prefix (@checkPrefixes_append 12 p22Roles p22Rows0 (p22Rows1 ++ p22Rows2 ++ p22Rows3 ++ p22Rows4 ++ p22Rows5 ++ p22Rows6 ++ p22Rows7 ++ p22Rows8) p22Rows0Checked (@checkPrefixes_append 12 p22Roles p22Rows1 (p22Rows2 ++ p22Rows3 ++ p22Rows4 ++ p22Rows5 ++ p22Rows6 ++ p22Rows7 ++ p22Rows8) p22Rows1Checked (@checkPrefixes_append 12 p22Roles p22Rows2 (p22Rows3 ++ p22Rows4 ++ p22Rows5 ++ p22Rows6 ++ p22Rows7 ++ p22Rows8) p22Rows2Checked (@checkPrefixes_append 12 p22Roles p22Rows3 (p22Rows4 ++ p22Rows5 ++ p22Rows6 ++ p22Rows7 ++ p22Rows8) p22Rows3Checked (@checkPrefixes_append 12 p22Roles p22Rows4 (p22Rows5 ++ p22Rows6 ++ p22Rows7 ++ p22Rows8) p22Rows4Checked (@checkPrefixes_append 12 p22Roles p22Rows5 (p22Rows6 ++ p22Rows7 ++ p22Rows8) p22Rows5Checked (@checkPrefixes_append 12 p22Roles p22Rows6 (p22Rows7 ++ p22Rows8) p22Rows6Checked (@checkPrefixes_append 12 p22Roles p22Rows7 (p22Rows8) p22Rows7Checked (p22Rows8Checked))))))))))
private theorem p23Scanned : scan 12 (roles 12 12 [1, 1, 5, 5]) [] = true := by
  have hRoles : roles 12 12 [1, 1, 5, 5] = p23Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p23Roles (p23Rows0 ++ p23Rows1 ++ p23Rows2 ++ p23Rows3 ++ p23Rows4 ++ p23Rows5 ++ p23Rows6 ++ p23Rows7 ++ p23Rows8) p23Prefix (@checkPrefixes_append 12 p23Roles p23Rows0 (p23Rows1 ++ p23Rows2 ++ p23Rows3 ++ p23Rows4 ++ p23Rows5 ++ p23Rows6 ++ p23Rows7 ++ p23Rows8) p23Rows0Checked (@checkPrefixes_append 12 p23Roles p23Rows1 (p23Rows2 ++ p23Rows3 ++ p23Rows4 ++ p23Rows5 ++ p23Rows6 ++ p23Rows7 ++ p23Rows8) p23Rows1Checked (@checkPrefixes_append 12 p23Roles p23Rows2 (p23Rows3 ++ p23Rows4 ++ p23Rows5 ++ p23Rows6 ++ p23Rows7 ++ p23Rows8) p23Rows2Checked (@checkPrefixes_append 12 p23Roles p23Rows3 (p23Rows4 ++ p23Rows5 ++ p23Rows6 ++ p23Rows7 ++ p23Rows8) p23Rows3Checked (@checkPrefixes_append 12 p23Roles p23Rows4 (p23Rows5 ++ p23Rows6 ++ p23Rows7 ++ p23Rows8) p23Rows4Checked (@checkPrefixes_append 12 p23Roles p23Rows5 (p23Rows6 ++ p23Rows7 ++ p23Rows8) p23Rows5Checked (@checkPrefixes_append 12 p23Roles p23Rows6 (p23Rows7 ++ p23Rows8) p23Rows6Checked (@checkPrefixes_append 12 p23Roles p23Rows7 (p23Rows8) p23Rows7Checked (p23Rows8Checked))))))))))
private theorem p24Scanned : scan 12 (roles 12 12 [1, 3, 3, 5]) [] = true := by
  have hRoles : roles 12 12 [1, 3, 3, 5] = p24Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p24Roles (p24Rows0 ++ p24Rows1 ++ p24Rows2 ++ p24Rows3 ++ p24Rows4 ++ p24Rows5 ++ p24Rows6 ++ p24Rows7 ++ p24Rows8) p24Prefix (@checkPrefixes_append 12 p24Roles p24Rows0 (p24Rows1 ++ p24Rows2 ++ p24Rows3 ++ p24Rows4 ++ p24Rows5 ++ p24Rows6 ++ p24Rows7 ++ p24Rows8) p24Rows0Checked (@checkPrefixes_append 12 p24Roles p24Rows1 (p24Rows2 ++ p24Rows3 ++ p24Rows4 ++ p24Rows5 ++ p24Rows6 ++ p24Rows7 ++ p24Rows8) p24Rows1Checked (@checkPrefixes_append 12 p24Roles p24Rows2 (p24Rows3 ++ p24Rows4 ++ p24Rows5 ++ p24Rows6 ++ p24Rows7 ++ p24Rows8) p24Rows2Checked (@checkPrefixes_append 12 p24Roles p24Rows3 (p24Rows4 ++ p24Rows5 ++ p24Rows6 ++ p24Rows7 ++ p24Rows8) p24Rows3Checked (@checkPrefixes_append 12 p24Roles p24Rows4 (p24Rows5 ++ p24Rows6 ++ p24Rows7 ++ p24Rows8) p24Rows4Checked (@checkPrefixes_append 12 p24Roles p24Rows5 (p24Rows6 ++ p24Rows7 ++ p24Rows8) p24Rows5Checked (@checkPrefixes_append 12 p24Roles p24Rows6 (p24Rows7 ++ p24Rows8) p24Rows6Checked (@checkPrefixes_append 12 p24Roles p24Rows7 (p24Rows8) p24Rows7Checked (p24Rows8Checked))))))))))
private theorem p25Scanned : scan 12 (roles 12 12 [3, 3, 3, 3]) [] = true := by
  have hRoles : roles 12 12 [3, 3, 3, 3] = p25Roles := by decide_cbv
  exact (congrArg (fun rs => scan 12 rs []) hRoles).trans
    (@scan_ofPrefixes 12 p25Roles (p25Rows0 ++ p25Rows1 ++ p25Rows2 ++ p25Rows3 ++ p25Rows4 ++ p25Rows5 ++ p25Rows6 ++ p25Rows7 ++ p25Rows8) p25Prefix (@checkPrefixes_append 12 p25Roles p25Rows0 (p25Rows1 ++ p25Rows2 ++ p25Rows3 ++ p25Rows4 ++ p25Rows5 ++ p25Rows6 ++ p25Rows7 ++ p25Rows8) p25Rows0Checked (@checkPrefixes_append 12 p25Roles p25Rows1 (p25Rows2 ++ p25Rows3 ++ p25Rows4 ++ p25Rows5 ++ p25Rows6 ++ p25Rows7 ++ p25Rows8) p25Rows1Checked (@checkPrefixes_append 12 p25Roles p25Rows2 (p25Rows3 ++ p25Rows4 ++ p25Rows5 ++ p25Rows6 ++ p25Rows7 ++ p25Rows8) p25Rows2Checked (@checkPrefixes_append 12 p25Roles p25Rows3 (p25Rows4 ++ p25Rows5 ++ p25Rows6 ++ p25Rows7 ++ p25Rows8) p25Rows3Checked (@checkPrefixes_append 12 p25Roles p25Rows4 (p25Rows5 ++ p25Rows6 ++ p25Rows7 ++ p25Rows8) p25Rows4Checked (@checkPrefixes_append 12 p25Roles p25Rows5 (p25Rows6 ++ p25Rows7 ++ p25Rows8) p25Rows5Checked (@checkPrefixes_append 12 p25Roles p25Rows6 (p25Rows7 ++ p25Rows8) p25Rows6Checked (@checkPrefixes_append 12 p25Roles p25Rows7 (p25Rows8) p25Rows7Checked (p25Rows8Checked))))))))))
private theorem p26Scanned : scan 13 (roles 13 8 [1, 1, 1, 1, 1, 1, 1, 1]) [] = true := by
  have hRoles : roles 13 8 [1, 1, 1, 1, 1, 1, 1, 1] = p26Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p26Roles (p26Rows0 ++ p26Rows1 ++ p26Rows2 ++ p26Rows3) p26Prefix (@checkPrefixes_append 13 p26Roles p26Rows0 (p26Rows1 ++ p26Rows2 ++ p26Rows3) p26Rows0Checked (@checkPrefixes_append 13 p26Roles p26Rows1 (p26Rows2 ++ p26Rows3) p26Rows1Checked (@checkPrefixes_append 13 p26Roles p26Rows2 (p26Rows3) p26Rows2Checked (p26Rows3Checked)))))
private theorem p27Scanned : scan 13 (roles 13 9 [1, 1, 1, 1, 1, 1, 3]) [] = true := by
  have hRoles : roles 13 9 [1, 1, 1, 1, 1, 1, 3] = p27Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p27Roles (p27Rows0 ++ p27Rows1 ++ p27Rows2 ++ p27Rows3) p27Prefix (@checkPrefixes_append 13 p27Roles p27Rows0 (p27Rows1 ++ p27Rows2 ++ p27Rows3) p27Rows0Checked (@checkPrefixes_append 13 p27Roles p27Rows1 (p27Rows2 ++ p27Rows3) p27Rows1Checked (@checkPrefixes_append 13 p27Roles p27Rows2 (p27Rows3) p27Rows2Checked (p27Rows3Checked)))))
private theorem p28Scanned : scan 13 (roles 13 10 [1, 1, 1, 1, 1, 5]) [] = true := by
  have hRoles : roles 13 10 [1, 1, 1, 1, 1, 5] = p28Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p28Roles (p28Rows0 ++ p28Rows1 ++ p28Rows2 ++ p28Rows3) p28Prefix (@checkPrefixes_append 13 p28Roles p28Rows0 (p28Rows1 ++ p28Rows2 ++ p28Rows3) p28Rows0Checked (@checkPrefixes_append 13 p28Roles p28Rows1 (p28Rows2 ++ p28Rows3) p28Rows1Checked (@checkPrefixes_append 13 p28Roles p28Rows2 (p28Rows3) p28Rows2Checked (p28Rows3Checked)))))
private theorem p29Scanned : scan 13 (roles 13 10 [1, 1, 1, 1, 3, 3]) [] = true := by
  have hRoles : roles 13 10 [1, 1, 1, 1, 3, 3] = p29Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p29Roles (p29Rows0 ++ p29Rows1 ++ p29Rows2 ++ p29Rows3) p29Prefix (@checkPrefixes_append 13 p29Roles p29Rows0 (p29Rows1 ++ p29Rows2 ++ p29Rows3) p29Rows0Checked (@checkPrefixes_append 13 p29Roles p29Rows1 (p29Rows2 ++ p29Rows3) p29Rows1Checked (@checkPrefixes_append 13 p29Roles p29Rows2 (p29Rows3) p29Rows2Checked (p29Rows3Checked)))))
private theorem p30Scanned : scan 13 (roles 13 11 [1, 1, 1, 1, 7]) [] = true := by
  have hRoles : roles 13 11 [1, 1, 1, 1, 7] = p30Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p30Roles (p30Rows0 ++ p30Rows1 ++ p30Rows2 ++ p30Rows3) p30Prefix (@checkPrefixes_append 13 p30Roles p30Rows0 (p30Rows1 ++ p30Rows2 ++ p30Rows3) p30Rows0Checked (@checkPrefixes_append 13 p30Roles p30Rows1 (p30Rows2 ++ p30Rows3) p30Rows1Checked (@checkPrefixes_append 13 p30Roles p30Rows2 (p30Rows3) p30Rows2Checked (p30Rows3Checked)))))
private theorem p31Scanned : scan 13 (roles 13 11 [1, 1, 1, 3, 5]) [] = true := by
  have hRoles : roles 13 11 [1, 1, 1, 3, 5] = p31Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p31Roles (p31Rows0 ++ p31Rows1 ++ p31Rows2 ++ p31Rows3) p31Prefix (@checkPrefixes_append 13 p31Roles p31Rows0 (p31Rows1 ++ p31Rows2 ++ p31Rows3) p31Rows0Checked (@checkPrefixes_append 13 p31Roles p31Rows1 (p31Rows2 ++ p31Rows3) p31Rows1Checked (@checkPrefixes_append 13 p31Roles p31Rows2 (p31Rows3) p31Rows2Checked (p31Rows3Checked)))))
private theorem p32Scanned : scan 13 (roles 13 11 [1, 1, 3, 3, 3]) [] = true := by
  have hRoles : roles 13 11 [1, 1, 3, 3, 3] = p32Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p32Roles (p32Rows0 ++ p32Rows1 ++ p32Rows2 ++ p32Rows3) p32Prefix (@checkPrefixes_append 13 p32Roles p32Rows0 (p32Rows1 ++ p32Rows2 ++ p32Rows3) p32Rows0Checked (@checkPrefixes_append 13 p32Roles p32Rows1 (p32Rows2 ++ p32Rows3) p32Rows1Checked (@checkPrefixes_append 13 p32Roles p32Rows2 (p32Rows3) p32Rows2Checked (p32Rows3Checked)))))
private theorem p33Scanned : scan 13 (roles 13 12 [1, 1, 1, 9]) [] = true := by
  have hRoles : roles 13 12 [1, 1, 1, 9] = p33Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p33Roles (p33Rows0 ++ p33Rows1 ++ p33Rows2 ++ p33Rows3) p33Prefix (@checkPrefixes_append 13 p33Roles p33Rows0 (p33Rows1 ++ p33Rows2 ++ p33Rows3) p33Rows0Checked (@checkPrefixes_append 13 p33Roles p33Rows1 (p33Rows2 ++ p33Rows3) p33Rows1Checked (@checkPrefixes_append 13 p33Roles p33Rows2 (p33Rows3) p33Rows2Checked (p33Rows3Checked)))))
private theorem p34Scanned : scan 13 (roles 13 12 [1, 1, 3, 7]) [] = true := by
  have hRoles : roles 13 12 [1, 1, 3, 7] = p34Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p34Roles (p34Rows0 ++ p34Rows1 ++ p34Rows2 ++ p34Rows3) p34Prefix (@checkPrefixes_append 13 p34Roles p34Rows0 (p34Rows1 ++ p34Rows2 ++ p34Rows3) p34Rows0Checked (@checkPrefixes_append 13 p34Roles p34Rows1 (p34Rows2 ++ p34Rows3) p34Rows1Checked (@checkPrefixes_append 13 p34Roles p34Rows2 (p34Rows3) p34Rows2Checked (p34Rows3Checked)))))
private theorem p35Scanned : scan 13 (roles 13 12 [1, 1, 5, 5]) [] = true := by
  have hRoles : roles 13 12 [1, 1, 5, 5] = p35Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p35Roles (p35Rows0 ++ p35Rows1 ++ p35Rows2 ++ p35Rows3) p35Prefix (@checkPrefixes_append 13 p35Roles p35Rows0 (p35Rows1 ++ p35Rows2 ++ p35Rows3) p35Rows0Checked (@checkPrefixes_append 13 p35Roles p35Rows1 (p35Rows2 ++ p35Rows3) p35Rows1Checked (@checkPrefixes_append 13 p35Roles p35Rows2 (p35Rows3) p35Rows2Checked (p35Rows3Checked)))))
private theorem p36Scanned : scan 13 (roles 13 12 [1, 3, 3, 5]) [] = true := by
  have hRoles : roles 13 12 [1, 3, 3, 5] = p36Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p36Roles (p36Rows0 ++ p36Rows1 ++ p36Rows2 ++ p36Rows3) p36Prefix (@checkPrefixes_append 13 p36Roles p36Rows0 (p36Rows1 ++ p36Rows2 ++ p36Rows3) p36Rows0Checked (@checkPrefixes_append 13 p36Roles p36Rows1 (p36Rows2 ++ p36Rows3) p36Rows1Checked (@checkPrefixes_append 13 p36Roles p36Rows2 (p36Rows3) p36Rows2Checked (p36Rows3Checked)))))
private theorem p37Scanned : scan 13 (roles 13 12 [3, 3, 3, 3]) [] = true := by
  have hRoles : roles 13 12 [3, 3, 3, 3] = p37Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p37Roles (p37Rows0 ++ p37Rows1 ++ p37Rows2 ++ p37Rows3) p37Prefix (@checkPrefixes_append 13 p37Roles p37Rows0 (p37Rows1 ++ p37Rows2 ++ p37Rows3) p37Rows0Checked (@checkPrefixes_append 13 p37Roles p37Rows1 (p37Rows2 ++ p37Rows3) p37Rows1Checked (@checkPrefixes_append 13 p37Roles p37Rows2 (p37Rows3) p37Rows2Checked (p37Rows3Checked)))))
private theorem p39Scanned : scan 13 (roles 13 13 [1, 3, 9]) [] = true := by
  have hRoles : roles 13 13 [1, 3, 9] = p39Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p39Roles (p39Rows0 ++ p39Rows1 ++ p39Rows2 ++ p39Rows3 ++ p39Rows4 ++ p39Rows5) p39Prefix (@checkPrefixes_append 13 p39Roles p39Rows0 (p39Rows1 ++ p39Rows2 ++ p39Rows3 ++ p39Rows4 ++ p39Rows5) p39Rows0Checked (@checkPrefixes_append 13 p39Roles p39Rows1 (p39Rows2 ++ p39Rows3 ++ p39Rows4 ++ p39Rows5) p39Rows1Checked (@checkPrefixes_append 13 p39Roles p39Rows2 (p39Rows3 ++ p39Rows4 ++ p39Rows5) p39Rows2Checked (@checkPrefixes_append 13 p39Roles p39Rows3 (p39Rows4 ++ p39Rows5) p39Rows3Checked (@checkPrefixes_append 13 p39Roles p39Rows4 (p39Rows5) p39Rows4Checked (p39Rows5Checked)))))))
private theorem p40Scanned : scan 13 (roles 13 13 [1, 5, 7]) [] = true := by
  have hRoles : roles 13 13 [1, 5, 7] = p40Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p40Roles (p40Rows0 ++ p40Rows1 ++ p40Rows2 ++ p40Rows3 ++ p40Rows4 ++ p40Rows5) p40Prefix (@checkPrefixes_append 13 p40Roles p40Rows0 (p40Rows1 ++ p40Rows2 ++ p40Rows3 ++ p40Rows4 ++ p40Rows5) p40Rows0Checked (@checkPrefixes_append 13 p40Roles p40Rows1 (p40Rows2 ++ p40Rows3 ++ p40Rows4 ++ p40Rows5) p40Rows1Checked (@checkPrefixes_append 13 p40Roles p40Rows2 (p40Rows3 ++ p40Rows4 ++ p40Rows5) p40Rows2Checked (@checkPrefixes_append 13 p40Roles p40Rows3 (p40Rows4 ++ p40Rows5) p40Rows3Checked (@checkPrefixes_append 13 p40Roles p40Rows4 (p40Rows5) p40Rows4Checked (p40Rows5Checked)))))))
private theorem p41Scanned : scan 13 (roles 13 13 [3, 3, 7]) [] = true := by
  have hRoles : roles 13 13 [3, 3, 7] = p41Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p41Roles (p41Rows0 ++ p41Rows1 ++ p41Rows2 ++ p41Rows3 ++ p41Rows4 ++ p41Rows5) p41Prefix (@checkPrefixes_append 13 p41Roles p41Rows0 (p41Rows1 ++ p41Rows2 ++ p41Rows3 ++ p41Rows4 ++ p41Rows5) p41Rows0Checked (@checkPrefixes_append 13 p41Roles p41Rows1 (p41Rows2 ++ p41Rows3 ++ p41Rows4 ++ p41Rows5) p41Rows1Checked (@checkPrefixes_append 13 p41Roles p41Rows2 (p41Rows3 ++ p41Rows4 ++ p41Rows5) p41Rows2Checked (@checkPrefixes_append 13 p41Roles p41Rows3 (p41Rows4 ++ p41Rows5) p41Rows3Checked (@checkPrefixes_append 13 p41Roles p41Rows4 (p41Rows5) p41Rows4Checked (p41Rows5Checked)))))))
private theorem p42Scanned : scan 13 (roles 13 13 [3, 5, 5]) [] = true := by
  have hRoles : roles 13 13 [3, 5, 5] = p42Roles := by decide_cbv
  exact (congrArg (fun rs => scan 13 rs []) hRoles).trans
    (@scan_ofPrefixes 13 p42Roles (p42Rows0 ++ p42Rows1 ++ p42Rows2 ++ p42Rows3 ++ p42Rows4 ++ p42Rows5) p42Prefix (@checkPrefixes_append 13 p42Roles p42Rows0 (p42Rows1 ++ p42Rows2 ++ p42Rows3 ++ p42Rows4 ++ p42Rows5) p42Rows0Checked (@checkPrefixes_append 13 p42Roles p42Rows1 (p42Rows2 ++ p42Rows3 ++ p42Rows4 ++ p42Rows5) p42Rows1Checked (@checkPrefixes_append 13 p42Roles p42Rows2 (p42Rows3 ++ p42Rows4 ++ p42Rows5) p42Rows2Checked (@checkPrefixes_append 13 p42Roles p42Rows3 (p42Rows4 ++ p42Rows5) p42Rows3Checked (@checkPrefixes_append 13 p42Roles p42Rows4 (p42Rows5) p42Rows4Checked (p42Rows5Checked)))))))
private theorem checked8_8 : (parts 8 1 (16-8)).all
    (fun ss => scan 8 (roles 8 8 ss) []) = true := by
  simp only [show parts 8 1 (16-8) = [[1, 1, 1, 1, 1, 1, 1, 1]] by decide +kernel, List.all_cons, List.all_nil, p0Scanned, Bool.and_self]
private theorem checked9_8 : (parts 8 1 (16-8)).all
    (fun ss => scan 9 (roles 9 8 ss) []) = true := by
  simp only [show parts 8 1 (16-8) = [[1, 1, 1, 1, 1, 1, 1, 1]] by decide +kernel, List.all_cons, List.all_nil, p1Scanned, Bool.and_self]
private theorem checked9_9 : (parts 9 1 (16-9)).all
    (fun ss => scan 9 (roles 9 9 ss) []) = true := by
  simp only [show parts 9 1 (16-9) = [[1, 1, 1, 1, 1, 1, 3]] by decide +kernel, List.all_cons, List.all_nil, p2Scanned, Bool.and_self]
private theorem checked10_8 : (parts 8 1 (16-8)).all
    (fun ss => scan 10 (roles 10 8 ss) []) = true := by
  simp only [show parts 8 1 (16-8) = [[1, 1, 1, 1, 1, 1, 1, 1]] by decide +kernel, List.all_cons, List.all_nil, p3Scanned, Bool.and_self]
private theorem checked10_9 : (parts 9 1 (16-9)).all
    (fun ss => scan 10 (roles 10 9 ss) []) = true := by
  simp only [show parts 9 1 (16-9) = [[1, 1, 1, 1, 1, 1, 3]] by decide +kernel, List.all_cons, List.all_nil, p4Scanned, Bool.and_self]
private theorem checked10_10 : (parts 10 1 (16-10)).all
    (fun ss => scan 10 (roles 10 10 ss) []) = true := by
  simp only [show parts 10 1 (16-10) = [[1, 1, 1, 1, 1, 5], [1, 1, 1, 1, 3, 3]] by decide +kernel, List.all_cons, List.all_nil, p5Scanned, p6Scanned, Bool.and_self]
private theorem checked11_8 : (parts 8 1 (16-8)).all
    (fun ss => scan 11 (roles 11 8 ss) []) = true := by
  simp only [show parts 8 1 (16-8) = [[1, 1, 1, 1, 1, 1, 1, 1]] by decide +kernel, List.all_cons, List.all_nil, p7Scanned, Bool.and_self]
private theorem checked11_9 : (parts 9 1 (16-9)).all
    (fun ss => scan 11 (roles 11 9 ss) []) = true := by
  simp only [show parts 9 1 (16-9) = [[1, 1, 1, 1, 1, 1, 3]] by decide +kernel, List.all_cons, List.all_nil, p8Scanned, Bool.and_self]
private theorem checked11_10 : (parts 10 1 (16-10)).all
    (fun ss => scan 11 (roles 11 10 ss) []) = true := by
  simp only [show parts 10 1 (16-10) = [[1, 1, 1, 1, 1, 5], [1, 1, 1, 1, 3, 3]] by decide +kernel, List.all_cons, List.all_nil, p9Scanned, p10Scanned, Bool.and_self]
private theorem checked11_11 : (parts 11 1 (16-11)).all
    (fun ss => scan 11 (roles 11 11 ss) []) = true := by
  simp only [show parts 11 1 (16-11) = [[1, 1, 1, 1, 7], [1, 1, 1, 3, 5], [1, 1, 3, 3, 3]] by decide +kernel, List.all_cons, List.all_nil, p11Scanned, p12Scanned, p13Scanned, Bool.and_self]
private theorem checked12_8 : (parts 8 1 (16-8)).all
    (fun ss => scan 12 (roles 12 8 ss) []) = true := by
  simp only [show parts 8 1 (16-8) = [[1, 1, 1, 1, 1, 1, 1, 1]] by decide +kernel, List.all_cons, List.all_nil, p14Scanned, Bool.and_self]
private theorem checked12_9 : (parts 9 1 (16-9)).all
    (fun ss => scan 12 (roles 12 9 ss) []) = true := by
  simp only [show parts 9 1 (16-9) = [[1, 1, 1, 1, 1, 1, 3]] by decide +kernel, List.all_cons, List.all_nil, p15Scanned, Bool.and_self]
private theorem checked12_10 : (parts 10 1 (16-10)).all
    (fun ss => scan 12 (roles 12 10 ss) []) = true := by
  simp only [show parts 10 1 (16-10) = [[1, 1, 1, 1, 1, 5], [1, 1, 1, 1, 3, 3]] by decide +kernel, List.all_cons, List.all_nil, p16Scanned, p17Scanned, Bool.and_self]
private theorem checked12_11 : (parts 11 1 (16-11)).all
    (fun ss => scan 12 (roles 12 11 ss) []) = true := by
  simp only [show parts 11 1 (16-11) = [[1, 1, 1, 1, 7], [1, 1, 1, 3, 5], [1, 1, 3, 3, 3]] by decide +kernel, List.all_cons, List.all_nil, p18Scanned, p19Scanned, p20Scanned, Bool.and_self]
private theorem checked12_12 : (parts 12 1 (16-12)).all
    (fun ss => scan 12 (roles 12 12 ss) []) = true := by
  simp only [show parts 12 1 (16-12) = [[1, 1, 1, 9], [1, 1, 3, 7], [1, 1, 5, 5], [1, 3, 3, 5], [3, 3, 3, 3]] by decide +kernel, List.all_cons, List.all_nil, p21Scanned, p22Scanned, p23Scanned, p24Scanned, p25Scanned, Bool.and_self]
private theorem checked13_8 : (parts 8 1 (16-8)).all
    (fun ss => scan 13 (roles 13 8 ss) []) = true := by
  simp only [show parts 8 1 (16-8) = [[1, 1, 1, 1, 1, 1, 1, 1]] by decide +kernel, List.all_cons, List.all_nil, p26Scanned, Bool.and_self]
private theorem checked13_9 : (parts 9 1 (16-9)).all
    (fun ss => scan 13 (roles 13 9 ss) []) = true := by
  simp only [show parts 9 1 (16-9) = [[1, 1, 1, 1, 1, 1, 3]] by decide +kernel, List.all_cons, List.all_nil, p27Scanned, Bool.and_self]
private theorem checked13_10 : (parts 10 1 (16-10)).all
    (fun ss => scan 13 (roles 13 10 ss) []) = true := by
  simp only [show parts 10 1 (16-10) = [[1, 1, 1, 1, 1, 5], [1, 1, 1, 1, 3, 3]] by decide +kernel, List.all_cons, List.all_nil, p28Scanned, p29Scanned, Bool.and_self]
private theorem checked13_11 : (parts 11 1 (16-11)).all
    (fun ss => scan 13 (roles 13 11 ss) []) = true := by
  simp only [show parts 11 1 (16-11) = [[1, 1, 1, 1, 7], [1, 1, 1, 3, 5], [1, 1, 3, 3, 3]] by decide +kernel, List.all_cons, List.all_nil, p30Scanned, p31Scanned, p32Scanned, Bool.and_self]
private theorem checked13_12 : (parts 12 1 (16-12)).all
    (fun ss => scan 13 (roles 13 12 ss) []) = true := by
  simp only [show parts 12 1 (16-12) = [[1, 1, 1, 9], [1, 1, 3, 7], [1, 1, 5, 5], [1, 3, 3, 5], [3, 3, 3, 3]] by decide +kernel, List.all_cons, List.all_nil, p33Scanned, p34Scanned, p35Scanned, p36Scanned, p37Scanned, Bool.and_self]
private theorem checked13_13 : ([[1, 3, 9], [1, 5, 7], [3, 3, 7], [3, 5, 5]] : List (List Nat)).all
    (fun ss => scan 13 (roles 13 13 ss) []) = true := by
  simp only [List.all_cons, List.all_nil, p39Scanned, p40Scanned, p41Scanned, p42Scanned, Bool.and_self]
private theorem checked_scan {m n : Nat} {ss : List Nat}
    (hn : 8 ≤ n) (hnm : n ≤ m) (hm : m ≤ 13) (hss : ss ∈ parts n 1 (16-n))
    (hExclude : ¬ (m = 13 ∧ n = 13 ∧ ss = [1,1,11])) :
    scan m (roles m n ss) [] = true := by
  have hnu : n ≤ 13 := hnm.trans hm
  interval_cases n <;> interval_cases m

  · exact List.all_eq_true.mp checked8_8 ss hss
  · exact List.all_eq_true.mp checked9_8 ss hss
  · exact List.all_eq_true.mp checked10_8 ss hss
  · exact List.all_eq_true.mp checked11_8 ss hss
  · exact List.all_eq_true.mp checked12_8 ss hss
  · exact List.all_eq_true.mp checked13_8 ss hss
  · exact List.all_eq_true.mp checked9_9 ss hss
  · exact List.all_eq_true.mp checked10_9 ss hss
  · exact List.all_eq_true.mp checked11_9 ss hss
  · exact List.all_eq_true.mp checked12_9 ss hss
  · exact List.all_eq_true.mp checked13_9 ss hss
  · exact List.all_eq_true.mp checked10_10 ss hss
  · exact List.all_eq_true.mp checked11_10 ss hss
  · exact List.all_eq_true.mp checked12_10 ss hss
  · exact List.all_eq_true.mp checked13_10 ss hss
  · exact List.all_eq_true.mp checked11_11 ss hss
  · exact List.all_eq_true.mp checked12_11 ss hss
  · exact List.all_eq_true.mp checked13_11 ss hss
  · exact List.all_eq_true.mp checked12_12 ss hss
  · exact List.all_eq_true.mp checked13_12 ss hss
  · rw [show parts 13 1 (16-13) = [[1, 1, 11], [1, 3, 9], [1, 5, 7], [3, 3, 7], [3, 5, 5]] by decide +kernel] at hss
    rcases List.mem_cons.mp hss with h | h
    · exact (hExclude ⟨rfl,rfl,h⟩).elim
    · exact List.all_eq_true.mp checked13_13 ss h
private theorem colorCritical {L T H : Finset Block} (hL : QuadFrame L)
    (hTL : T ⊆ large L) (ht : ∀ a ∈ T, 7 ≤ degree T a)
    (hHT : H ⊆ T) (hT : T.card ≤ 13) (hv : 14 < H.card + (disjGraph H).oddComponents.ncard) :
    Colorable T 7 := by
  classical
  have hH := (card_le_card hHT).trans hT
  obtain ⟨gs, hn, hnm, hl, hs, ho, hod, hmem, hcross⟩ := oddGroups hHT hH hv
  let rest := (T \ H).toList
  let xs := tagGroups gs rest
  have hrest : rest.length = T.card - H.card := by
    simp [rest, card_sdiff_of_subset hHT]
  have hK : (xs.map Prod.snd).toFinset = T := by
    ext a
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases tagGroups_mem.mp hp with ⟨_, hr⟩ | ⟨i, _, hi⟩
      · exact (mem_sdiff.mp (mem_toList.mp hr)).1
      · exact hHT ((hmem _).mp (List.mem_flatten.mpr ⟨_, List.get_mem _ i, hi⟩))
    · intro ha
      by_cases haq : a ∈ H
      · obtain ⟨g,hg,ha⟩ := List.mem_flatten.mp ((hmem a).mpr haq)
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
        exact ⟨(groupRole (gs.map List.length) i.val,a), tagGroups_mem.mpr (Or.inr ⟨i,rfl,ha⟩),rfl⟩
      · exact ⟨(0,a), tagGroups_mem.mpr (Or.inl ⟨rfl,mem_toList.mpr (mem_sdiff.mpr ⟨ha,haq⟩)⟩),rfl⟩
  have hxs : (xs.map Prod.snd).Nodup := by
    apply List.dedup_eq_self.mp
    apply List.Sublist.eq_of_length (List.dedup_sublist _)
    rw [← List.card_toFinset]
    rw [hK, List.length_map, tagGroups_length, hs, hrest]
    omega
  have hinc : ∀ a ∈ xs, ∀ b ∈ xs, a.1 ≠ 0 → b.1 ≠ 0 → a.1 ≠ b.1 → (a.2 ∩ b.2).Nonempty := by
    intro a ha b hb ha0 hb0 hn
    obtain ⟨i, hi, hai⟩ := (tagGroups_mem.mp ha).resolve_left (fun h => ha0 h.1)
    obtain ⟨j, hj, hbj⟩ := (tagGroups_mem.mp hb).resolve_left (fun h => hb0 h.1)
    exact hcross i j (fun h => hn (hi.trans (h ▸ hj.symm))) _ hai _ hbj
  have hsingle (a : Tag) (ha : a ∈ xs) (b : Tag) (hb : b ∈ xs)
      (hhigh : 16 < a.1) (he : a.1 = b.1) : a.2 = b.2 := by
    obtain ⟨i,hi,hai⟩ := (tagGroups_mem.mp ha).resolve_left (fun h => by have h0 := h.1; omega)
    obtain ⟨j,hj,hbj⟩ := (tagGroups_mem.mp hb).resolve_left (fun h => by have h0 := h.1; omega)
    have hil : i.val < 16 := by have hi0 := i.isLt; omega
    have hjl : j.val < 16 := by have hj0 := j.isLt; omega
    have hij : i = j := Fin.ext (groupRole_inj hil hjl (hi.symm.trans (he.trans hj)))
    subst j
    have hg := groupRole_high hil (hi ▸ hhigh)
    have hi' : i.val < (gs.map List.length).length := by simp
    have hg' : (gs.get i).length = 1 := by
      simpa [List.getElem?_eq_getElem hi', List.get_eq_getElem] using hg
    change (gs.get i).length = 1 at hg'
    cases hgi : gs.get i with
    | nil =>
      rw [hgi] at hg'
      simp at hg'
    | cons x tl =>
      rw [hgi] at hg' hai hbj
      have ht : tl = [] := List.eq_nil_of_length_eq_zero (by simpa using hg')
      have ha' : a.2 = x := by simpa [ht] using hai
      have hb' : b.2 = x := by simpa [ht] using hbj
      exact ha'.trans hb'.symm
  obtain ⟨ys,hperm,hroles,hcrossY,e,he,horder⟩ := normalizeSingletons xs hxs hsingle hinc
  have hys : (ys.map Prod.snd).Nodup := hperm.nodup_iff.mpr hxs
  have hKY : (ys.map Prod.snd).toFinset = T := by
    ext a
    rw [← hK, List.mem_toFinset, List.mem_toFinset]
    exact hperm.mem_iff
  have hshape := normalized_shape hL hTL ht ys hys hKY hcrossY e horder
  have hparts : (gs.map List.length) ∈ parts H.card 1 (16 - H.card) := by
    have hh (k : Nat) (hk : k ∈ gs.map List.length) : k % 2 = 1 := by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hk
      exact hod _ hg
    have hp := mem_parts ho hh (fun k hk => by have := hh k hk; omega : ∀ k ∈ gs.map List.length, 1 ≤ k)
    rwa [hs, List.length_map, hl] at hp
  have hrole : ((maskTags e ys).map Prod.fst) = roles T.card H.card (gs.map List.length) := by
    have hsum : (gs.map List.length).sum + rest.length = T.card := by rw [hs,hrest]; omega
    simp only [maskTags, List.map_map, Function.comp_def]
    change ys.map Prod.fst = _
    rw [hroles, show xs = tagGroups gs rest from rfl, tagGroups_role, hsum, hs]
  have hExclude : ¬ (T.card = 13 ∧ H.card = 13 ∧ gs.map List.length = [1, 1, 11]) := by
    rintro ⟨hTC,hHC,hgs⟩
    have hHTeq : H = T := eq_of_subset_of_card_le hHT (by omega)
    have hlen : gs.length = 3 := by simpa using congrArg List.length hgs
    have hi0 : 0 < gs.length := by omega
    have hj0 : 1 < gs.length := by omega
    let i : Fin gs.length := ⟨0,hi0⟩
    let j : Fin gs.length := ⟨1,hj0⟩
    have hij : i ≠ j := by
      intro h
      have hh := congrArg Fin.val h
      exact Nat.zero_ne_one hh
    have hi1 : (gs.get i).length = 1 := by
      have hh := congrArg (fun xs : List Nat => xs[0]?) hgs
      simpa [i, List.getElem?_map, List.getElem?_eq_getElem hi0, List.get_eq_getElem] using hh
    have hj1 : (gs.get j).length = 1 := by
      have hh := congrArg (fun xs : List Nat => xs[1]?) hgs
      simpa [j, List.getElem?_map, List.getElem?_eq_getElem hj0, List.get_eq_getElem] using hh
    obtain ⟨A,hAi⟩ := List.length_eq_one_iff.mp hi1
    obtain ⟨B,hBj⟩ := List.length_eq_one_iff.mp hj1
    have hAget : A ∈ gs.get i := by rw [hAi]; simp
    have hBget : B ∈ gs.get j := by rw [hBj]; simp
    have inH (k : Fin gs.length) (z : Block) (hz : z ∈ gs.get k) : z ∈ H :=
      (hmem z).mp (List.mem_flatten.mpr ⟨_,List.get_mem _ k,hz⟩)
    have hAB : A ≠ B := by
      intro he
      have htagA : (groupRole (gs.map List.length) i.val,A) ∈ xs :=
        tagGroups_mem.mpr (Or.inr ⟨i,rfl,hAget⟩)
      have htagB : (groupRole (gs.map List.length) j.val,B) ∈ xs :=
        tagGroups_mem.mpr (Or.inr ⟨j,rfl,hBget⟩)
      have heq := List.inj_on_of_nodup_map hxs htagA htagB he
      exact hij (Fin.ext (groupRole_inj (by change 0 < 16; decide) (by change 1 < 16; decide)
        (congrArg Prod.fst heq)))
    have hmeet (C : Block) (hCT : C ∈ T) (hCA : C ≠ A) (hCB : C ≠ B) :
        (A ∩ C).Nonempty ∧ (B ∩ C).Nonempty := by
      have hCH : C ∈ H := hHTeq.symm ▸ hCT
      obtain ⟨g,hg,hC⟩ := List.mem_flatten.mp ((hmem C).mpr hCH)
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hg
      have hik : i ≠ k := by
        intro h
        apply hCA
        rw [← h,hAi] at hC
        simpa using hC
      have hjk : j ≠ k := by
        intro h
        apply hCB
        rw [← h,hBj] at hC
        simpa using hC
      exact ⟨hcross i k hik A hAget C hC,hcross j k hjk B hBget C hC⟩
    exact twoSingleton_no_thirteen hL hTL hTC (hHT (inH i A hAget)) (hHT (inH j B hBget))
      hAB (hcross i j hij A hAget B hBget)
      (fun C hC hA hB => (hmeet C hC hA hB).1) (fun C hC hA hB => (hmeet C hC hA hB).2)
  have hc := checked_scan hn hnm hT hparts hExclude
  rw [← hrole] at hc
  exact coloringOfPacking hKY e (scan_sound (pre := []) hshape he hc)

theorem colorLarge {L : Finset Block} (hL : QuadFrame L) : Colorable (large L) 7 := by
  classical
  by_contra hno
  obtain ⟨T, hTL, hTno, ht⟩ := critical_subset hno
  have hT : T.card ≤ 13 := by
    have hle := card_le_card hTL
    have hb := QuadFrame.budget hL
    obtain ⟨Q,hQL,hQ⟩ := QuadFrame.hasQuad hL
    have hq : 1 ≤ (L.filter fun a => a.card = 4).card :=
      card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL,hQ⟩⟩
    omega
  by_cases hall : ∀ H ⊆ T, H.card + (disjGraph H).oddComponents.ncard ≤ 14
  · obtain ⟨l,r,hl,hr,hli,hri,hlr,hd⟩ := tutte_matching_or_violator (C := 7) T (by omega) hall
    exact hTno (coloring_of_disjoint_matching T (by omega) l r hl hr hli hri hlr hd)
  · push Not at hall
    obtain ⟨H,hHT,hv⟩ := hall
    exact hTno (colorCritical hL hTL ht hHT hT hv)


end E19QuadSeven

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55f2b0004962688030e0ff0ba1423e88744c7f55/reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @bigdegenenergy (PR #335155)
namespace E19H3Absorb7
open Finset E19QuadTight
open scoped Classical

private abbrev V := Fin 12
private abbrev B := Finset V
private abbrev S := Finset B
private abbrev I := Fin 7
private abbrev Entry := B × I
private abbrev Assign := Finset Entry
private abbrev Pairs (M : S) := M.filter fun e => e.card = 2
private abbrev Triples (M : S) := M.filter fun e => 3 ≤ e.card
private abbrev PairDegree (E : S) (x : V) := (E.filter fun e => x ∈ e).card
private abbrev Paint (M : S) (k : ℕ) := ↑(Triples M) → Fin k
private abbrev Proper {M : S} {k : ℕ} (c : Paint M k) :=
  ∀ a b, a ≠ b → (a.1 ∩ b.1).Nonempty → c a ≠ c b
private abbrev Linear (E : S) := ∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).card ≤ 1
private abbrev pd (M : S) := PairDegree (Pairs M)
private abbrev td (M : S) := PairDegree (Triples M)

private def Valid {M : S} (c : Paint M 7) (A : Assign) : Prop :=
  (∀ p ∈ A, p.1 ∈ Pairs M ∧ ∀ T, c T = p.2 → Disjoint T.1 p.1) ∧
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)

private def ti {M : S} (x : V) := (Triples M).attach.filter fun T => x ∈ T.1
private def ai (A : Assign) (x : V) := A.filter fun p => x ∈ p.1
private def ac (A : Assign) (x : V) := (ai A x).card
private def tc {M : S} (c : Paint M 7) (x : V) := (ti (M := M) x).image c
private def pc (A : Assign) (x : V) := (ai A x).image Prod.snd
private def used {M : S} (c : Paint M 7) (A : Assign) (x : V) := tc c x ∪ pc A x
private def remaining (M : S) (A : Assign) : S := Pairs M \ A.image Prod.fst
private def rdeg (M : S) (A : Assign) (x : V) : ℕ := PairDegree (remaining M A) x
private def phi (M : S) (A : Assign) : ℕ := ∑ v : V, rdeg M A v * rdeg M A v

private def cblk {M : S} (c : Paint M 7) (i : I) := (Triples M).attach.filter fun T => c T = i
private def csz {M : S} (c : Paint M 7) (i : I) : ℕ := (cblk c i).card
private def balScore {M : S} (c : Paint M 7) : ℕ := ∑ i : I, csz c i * csz c i

lemma mem_tc {M : S} {c : Paint M 7} {x : V} {i : I} :
    i ∈ tc c x ↔ ∃ T, x ∈ T.1 ∧ c T = i := by
  simp [tc, ti]

lemma mem_pc {A : Assign} {x : V} {i : I} :
    i ∈ pc A x ↔ ∃ p ∈ A, x ∈ p.1 ∧ p.2 = i := by
  simp [pc, ai, and_assoc]

lemma ti_card {M : S} (x : V) : (ti (M := M) x).card = td M x := by
  refine card_bij (fun T _ => T.1) ?_ ?_ ?_
  · intro T hT; exact mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro b hb; exact ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩

lemma tc_card {M : S} {c : Paint M 7} (hc : Proper c) (x : V) :
    (tc c x).card = td M x := by
  rw [tc, card_image_of_injOn, ti_card]
  intro a ha b hb he
  by_contra hn
  exact hc a b hn ⟨x, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ he

lemma used_card {M : S} {c : Paint M 7} {A : Assign} (hc : Proper c)
    (hA : Valid c A) (x : V) : (used c A x).card = td M x + ac A x := by
  have ht : (tc c x).card = td M x := by
    rw [tc, card_image_of_injOn, ti_card]
    intro a ha b hb he
    by_contra hn
    exact hc a b hn ⟨x, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ he
  have hp : (pc A x).card = ac A x := by
    unfold pc
    exact (card_image_of_injOn (by
      intro a ha b hb he
      by_contra hn
      exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2)).trans rfl
  rw [used, card_union_of_disjoint, ht, hp]
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨T, hxT, hTi⟩ := mem_tc.mp hi
  obtain ⟨p, hp, hxp, hpi⟩ := mem_pc.mp hj
  exact disjoint_left.mp ((hA.1 p hp).2 T (hTi.trans hpi.symm)) hxT hxp

lemma valid_sub {M : S} {c : Paint M 7} {A D : Assign}
    (hA : Valid c A) (h : D ⊆ A) : Valid c D :=
  ⟨fun p hp => hA.1 p (h hp), fun p hp q hq => hA.2 p (h hp) q (h hq)⟩

lemma valid_ins {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {e : B} {i : I} (he : e ∈ Pairs M) (hn : e ∉ A.image Prod.fst)
    (hf : ∀ x ∈ e, i ∉ used c A x) : Valid c (insert (e, i) A) := by
  constructor
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · refine ⟨he, fun T hT => disjoint_left.mpr ?_⟩
      intro x hx hxe
      exact hf x hxe (mem_union_left _ (mem_tc.mpr ⟨T, hx, hT⟩))
    · exact hA.1 p hp
  · intro p hp q hq hpq
    have hnew (p : Entry) (hp : p ∈ A) : e ≠ p.1 ∧ (i = p.2 → Disjoint e p.1) := by
      refine ⟨fun eq => hn (mem_image.mpr ⟨p, hp, eq.symm⟩), fun eq => disjoint_left.mpr ?_⟩
      intro x hx hxp
      exact hf x hx (mem_union_right _ (mem_pc.mpr ⟨p, hp, hxp, eq.symm⟩))
    rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
    · exact (hpq rfl).elim
    · exact hnew q hq
    · exact ⟨(hnew p hp).1.symm, fun eq => ((hnew p hp).2 eq.symm).symm⟩
    · exact hA.2 p hp q hq hpq

lemma used_sub {M : S} {c : Paint M 7} {A D : Assign} (h : D ⊆ A) (x : V) :
    used c D x ⊆ used c A x :=
  union_subset_union (Subset.refl _) (image_subset_image (filter_subset_filter _ h))

lemma erase_free {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) {x : V} (hx : x ∈ p.1) : p.2 ∉ used c (A.erase p) x := by
  intro h
  rcases mem_union.mp h with h | h
  · obtain ⟨T, hxT, hTp⟩ := mem_tc.mp h
    exact disjoint_left.mp ((hA.1 p hp).2 T hTp) hxT hx
  · obtain ⟨q, hq, hxq, hqp⟩ := mem_pc.mp h
    obtain ⟨hne, hqA⟩ := mem_erase.mp hq
    exact disjoint_left.mp ((hA.2 q hqA p hp hne).2 hqp) hxq hx

lemma fresh_erase {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) : p.1 ∉ (A.erase p).image Prod.fst := by
  rintro h
  obtain ⟨q, hq, hqp⟩ := mem_image.mp h
  obtain ⟨hne, hqA⟩ := mem_erase.mp hq
  exact (hA.2 q hqA p hp hne).1 hqp

lemma erase_card_inc {A : Assign} {p : Entry} (hp : p ∈ A) (x : V) :
    ac (A.erase p) x + (if x ∈ p.1 then 1 else 0) = ac A x := by
  by_cases hx : x ∈ p.1
  · have hmem : p ∈ ai A x := mem_filter.mpr ⟨hp, hx⟩
    have heq : ai (A.erase p) x = (ai A x).erase p := by
      ext q; simp [ai, mem_erase, and_assoc]
    rw [if_pos hx, ac, ac, heq, card_erase_add_one hmem]
  · have heq : ai (A.erase p) x = ai A x := by
      ext q; simp only [ai, mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨_, hq⟩, hxq⟩; exact ⟨hq, hxq⟩
      · rintro ⟨hq, hxq⟩; exact ⟨⟨fun e => hx (e ▸ hxq), hq⟩, hxq⟩
    rw [if_neg hx, ac, ac, heq, add_zero]

lemma insert_card_inc {A : Assign} {p : Entry} (hp : p ∉ A) (x : V) :
    ac (insert p A) x = ac A x + if x ∈ p.1 then 1 else 0 := by
  by_cases hx : x ∈ p.1
  · have hmem : p ∉ ai A x := fun h => hp (mem_filter.mp h).1
    have heq : ai (insert p A) x = insert p (ai A x) := by
      ext q; simp only [ai, mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hq, hxq⟩; exact Or.inl rfl; exact Or.inr ⟨hq, hxq⟩
      · rintro (rfl | ⟨hq, hxq⟩); exact ⟨Or.inl rfl, hx⟩; exact ⟨Or.inr hq, hxq⟩
    rw [if_pos hx, ac, ac, heq, card_insert_of_notMem hmem]
  · have heq : ai (insert p A) x = ai A x := by
      ext q; simp only [ai, mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hq, hxq⟩; exact (hx hxq).elim; exact ⟨hq, hxq⟩
      · rintro ⟨hq, hxq⟩; exact ⟨Or.inr hq, hxq⟩
    rw [if_neg hx, ac, ac, heq, add_zero]

lemma ends {e : B} (he : e.card = 2) {x : V} (hx : x ∈ e) :
    ∃ y ≠ x, e = {x, y} := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he
  rcases (show x = u ∨ x = v by simpa using hx) with rfl | rfl
  · exact ⟨v, huv.symm, rfl⟩
  · exact ⟨u, huv, by ext z; simp [or_comm]⟩

lemma pair_comm (x y : V) : ({x, y} : B) = {y, x} := by
  ext z; simp [or_comm]

private def nb (E : S) (x : V) : B := univ.filter fun y => ({x, y} : B) ∈ E

lemma mem_nb {E : S} {x y : V} : y ∈ nb E x ↔ ({x, y} : B) ∈ E := by
  simp [nb]

lemma nb_card {E : S} (h2 : ∀ e ∈ E, e.card = 2) (x : V) :
    (nb E x).card = PairDegree E x := by
  refine card_bij (fun y _ => ({x, y} : B)) ?_ ?_ ?_
  · intro y hy; exact mem_filter.mpr ⟨mem_nb.mp hy, by simp⟩
  · intro y hy z _ heq
    have hyn : y ≠ x := by
      intro h; subst y; simpa using h2 _ (mem_nb.mp hy)
    have hyz : y ∈ ({x, z} : B) := heq ▸ (by simp : y ∈ ({x, y} : B))
    exact (show y = x ∨ y = z by simpa using hyz).resolve_left hyn
  · intro e he
    obtain ⟨y, _, hy⟩ := ends (h2 e (mem_filter.mp he).1) (mem_filter.mp he).2
    exact ⟨y, mem_nb.mpr (hy ▸ (mem_filter.mp he).1), hy.symm⟩

lemma not_self_nb {M : S} (x : V) : x ∉ nb (Pairs M) x := by
  intro h; have := (mem_filter.mp (mem_nb.mp h)).2; simp at this

lemma mem_pair_ne {M : S} {x y : V} (h : ({x, y} : B) ∈ Pairs M) : x ≠ y := by
  intro he; subst y; exact not_self_nb x (mem_nb.mpr h)

lemma pair2 {M : S} {e : B} (h : e ∈ Pairs M) : e.card = 2 :=
  (mem_filter.mp h).2

lemma d_bound {L M : S} (hC : QuadCore L M) (x : V) : pd M x + 2 * td M x ≤ 11 := by
  have h := QuadCore.vertexBudget hC x
  have hl : td M x ≤ largeDegree L x := by
    simp only [td, PairDegree, Triples, filter_filter]
    exact card_le_card (filter_subset_filter _ (QuadCore.subset hC))
  have he : pd M x = pairDegree M x := by simp only [pd, PairDegree, Pairs, filter_filter]
  omega

lemma d_bound_quad {L M : S} (hC : QuadCore L M) (x : V) :
    pd M x + 2 * td M x + (M.filter fun b => b.card = 4 ∧ x ∈ b).card ≤ 11 := by
  have h := QuadCore.vertexBudget hC x
  have hl : td M x ≤ largeDegree L x := by
    simp only [td, PairDegree, Triples, filter_filter]
    exact card_le_card (filter_subset_filter _ (QuadCore.subset hC))
  have hq : (M.filter fun b => b.card = 4 ∧ x ∈ b).card ≤ quadDegree L x :=
    card_le_card (filter_subset_filter _ (QuadCore.subset hC))
  have he : pd M x = pairDegree M x := by simp only [pd, PairDegree, Pairs, filter_filter]
  omega

lemma residual_split {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A) (x : V) :
    rdeg M A x + ac A x = pd M x := by
  let P := (Pairs M).filter fun e => x ∈ e
  let U := (A.image Prod.fst).filter fun e => x ∈ e
  have hU : U ⊆ P := by
    intro e he
    obtain ⟨heI, hxe⟩ := mem_filter.mp he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp heI
    exact mem_filter.mpr ⟨(hA.1 p hp).1, hxe⟩
  have hcardU : U.card = ac A x := by
    refine (card_bij (fun p _ => p.1) ?_ ?_ ?_).symm
    · intro p hp
      obtain ⟨hpA, hxp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_image.mpr ⟨p, hpA, rfl⟩, hxp⟩
    · intro p hp q hq heq
      by_contra hn
      exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hn).1 heq
    · intro e he
      obtain ⟨heI, hxe⟩ := mem_filter.mp he
      obtain ⟨p, hpA, rfl⟩ := mem_image.mp heI
      exact ⟨p, mem_filter.mpr ⟨hpA, hxe⟩, rfl⟩
  have hdiff : P \ U = (remaining M A).filter fun e => x ∈ e := by
    ext e; simp [P, U, remaining, mem_sdiff, mem_filter]; tauto
  have h := card_sdiff_add_card_eq_card hU
  rw [hdiff, hcardU] at h
  exact h

lemma large_count {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    (Triples M).card ≤ 13 := by
  have hb := QuadFrame.budget hL
  obtain ⟨Q, hQL, hQ⟩ := QuadFrame.hasQuad hL
  have hq : 1 ≤ (L.filter fun b => b.card = 4).card :=
    card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ⟩⟩
  have hb' : 2 * (large L).card + 3 * (L.filter fun b => b.card = 4).card ≤ 30 := by
    convert hb using 2
  have hsub : Triples M ⊆ large L := filter_subset_filter _ (QuadCore.subset hM)
  have hle := card_le_card hsub
  omega

-- ============================================================
-- Section 1: Balanced 7-coloring
-- ============================================================

lemma exists_balanced_paint {M : S} (h7 : ∃ c : Paint M 7, Proper c) :
    ∃ c : Paint M 7, Proper c ∧ ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c' := by
  classical
  let G := (univ : Finset (Paint M 7)).filter Proper
  have hne : G.Nonempty := by
    obtain ⟨c, hc⟩ := h7
    exact ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
  obtain ⟨c, hcG, hmin⟩ := exists_min_image G balScore hne
  exact ⟨c, (mem_filter.mp hcG).2, fun c' hc' => hmin c' (mem_filter.mpr ⟨mem_univ _, hc'⟩)⟩

lemma csz_pos_of_no6 {M : S} {c : Paint M 7} (hc : Proper c)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6) (i : I) : 1 ≤ csz c i := by
  by_contra! h0
  have hemp : cblk c i = ∅ := card_eq_zero.mp (by unfold csz at h0; omega)
  have hne : ∀ T : ↑(Triples M), c T ≠ i := fun T h =>
    notMem_empty T (hemp ▸ mem_filter.mpr ⟨mem_attach _ _, h⟩)
  let drop (j : I) : Fin 6 :=
    if h : j.1 < i.1 then ⟨j.1, by omega⟩
    else if h2 : j.1 = i.1 then ⟨0, by omega⟩
    else ⟨j.1 - 1, by omega⟩
  have hdrop : ∀ a b : I, a ≠ i → b ≠ i → drop a = drop b → a = b := by
    intro a b ha hb h
    have hval : (drop a).1 = (drop b).1 := congrArg Fin.val h
    have ha' : a.1 ≠ i.1 := fun e => ha (Fin.ext e)
    have hb' : b.1 ≠ i.1 := fun e => hb (Fin.ext e)
    dsimp only [drop] at hval
    split_ifs at hval <;> simp only at hval <;> exact Fin.ext (by omega)
  apply hno6
  refine ⟨fun T => drop (c T), fun A B hAB hm hEq => ?_⟩
  exact hc A B hAB hm (hdrop (c A) (c B) (hne A) (hne B) hEq)

lemma balScore_recolor {M : S} (c : Paint M 7) (T : ↑(Triples M)) (j : I)
    (hji : j ≠ c T) :
    let c' : Paint M 7 := Function.update c T j
    balScore c' + 2 * csz c (c T) = balScore c + 2 * csz c j + 2 := by
  intro c'
  set i := c T
  have hT_in : T ∈ cblk c i := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
  have hT_out : T ∉ cblk c j := fun h => hji ((mem_filter.mp h).2.symm)
  have hci : csz c' i + 1 = csz c i := by
    have heq : cblk c' i = (cblk c i).erase T := by
      ext U; simp only [cblk, c', mem_filter, mem_attach, true_and, mem_erase, Function.update]
      by_cases hU : U = T
      · subst hU; simp [hji]
      · simp [hU]
    rw [csz, csz, heq, card_erase_add_one hT_in]
  have hcj : csz c' j = csz c j + 1 := by
    have heq : cblk c' j = insert T (cblk c j) := by
      ext U; simp only [cblk, c', mem_filter, mem_attach, true_and, mem_insert, Function.update]
      by_cases hU : U = T
      · subst hU; simp
      · simp [hU]
    rw [csz, csz, heq, card_insert_of_notMem hT_out]
  have hrest (k : I) (hki : k ≠ i) (hkj : k ≠ j) : csz c' k = csz c k := by
    have heq : cblk c' k = cblk c k := by
      ext U; simp only [cblk, c', mem_filter, mem_attach, true_and, Function.update]
      by_cases hU : U = T
      · subst hU; simp [hkj.symm, show c U ≠ k from hki.symm]
      · simp [hU]
    rw [csz, csz, heq]
  have hsplit (f : I → ℕ) :
      ∑ k : I, f k = f i + f j + ∑ k ∈ ((univ : Finset I).erase i).erase j, f k := by
    rw [← add_sum_erase (univ : Finset I) f (mem_univ i),
      ← add_sum_erase ((univ : Finset I).erase i) f (mem_erase.mpr ⟨hji, mem_univ j⟩),
      add_assoc]
  unfold balScore
  rw [hsplit (fun k => csz c' k * csz c' k), hsplit (fun k => csz c k * csz c k)]
  have hsum : ∑ k ∈ ((univ : Finset I).erase i).erase j, csz c' k * csz c' k =
      ∑ k ∈ ((univ : Finset I).erase i).erase j, csz c k * csz c k := by
    refine sum_congr rfl fun k hk => ?_
    have hk1 := (mem_erase.mp hk).1
    have hk2 := (mem_erase.mp (mem_erase.mp hk).2).1
    rw [hrest k hk2 hk1]
  rw [hsum]
  have h1 : csz c' i * csz c' i + 2 * csz c i = csz c i * csz c i + 1 := by
    have hci' : csz c i = csz c' i + 1 := hci.symm
    rw [hci']; ring
  have h2 : csz c' j * csz c' j = csz c j * csz c j + 2 * csz c j + 1 := by
    rw [hcj]; ring
  omega

lemma rebalance_one {M : S} {c : Paint M 7} (hc : Proper c)
    (hmin : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {T : ↑(Triples M)} {j : I} (hgap : csz c j + 2 ≤ csz c (c T)) :
    ∃ U ∈ cblk c j, (T.1 ∩ U.1).Nonempty := by
  by_contra! hdisj
  have hji : j ≠ c T := by intro h; rw [h] at hgap; omega
  let c' : Paint M 7 := Function.update c T j
  have hc' : Proper c' := by
    intro A B hAB hm heq
    by_cases hAT : A = T
    · subst hAT
      have hBT : B ≠ A := hAB.symm
      simp only [c', Function.update_self, Function.update_of_ne hBT] at heq
      exact not_nonempty_iff_eq_empty.mpr
        (hdisj B (mem_filter.mpr ⟨mem_attach _ _, heq.symm⟩)) hm
    · by_cases hBT : B = T
      · subst hBT
        simp only [c', Function.update_self, Function.update_of_ne hAT] at heq
        exact not_nonempty_iff_eq_empty.mpr
          (hdisj A (mem_filter.mpr ⟨mem_attach _ _, heq⟩)) (inter_comm A.1 B.1 ▸ hm)
      · simp only [c', Function.update_of_ne hAT, Function.update_of_ne hBT] at heq
        exact hc A B hAB hm heq
  have hle := hmin c' hc'
  have hbal := balScore_recolor c T j hji
  change balScore c' + 2 * csz c (c T) = balScore c + 2 * csz c j + 2 at hbal
  omega

lemma pigeonhole_triple_not_size3 {M : S} {c : Paint M 7} (hc : Proper c)
    (hmin : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {T : ↑(Triples M)} {x : V} (hxT : x ∈ T.1) (hT3 : T.1.card = 3)
    (hcsz1 : csz c (c T) = 1) {j : I} (hjx : j ∉ tc c x) :
    csz c j ≤ 2 := by
  by_contra! hge3
  have hmeet : ∀ U ∈ cblk c j, (U.1 ∩ (T.1.erase x)).Nonempty := by
    intro U hU
    have hUj : c U = j := (mem_filter.mp hU).2
    have hgap : csz c (c T) + 2 ≤ csz c (c U) := by rw [hUj, hcsz1]; omega
    obtain ⟨W, hW, hUW⟩ := rebalance_one hc hmin hgap
    have hWT : W = T := by
      have h1 : W ∈ cblk c (c T) := hW
      have h2 : T ∈ cblk c (c T) := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
      exact Finset.card_le_one.mp (show (cblk c (c T)).card ≤ 1 by rw [← csz]; omega) W h1 T h2
    subst hWT
    obtain ⟨v, hv⟩ := hUW
    obtain ⟨hvU, hvT⟩ := mem_inter.mp hv
    have hvx : v ≠ x := by
      intro h; subst h
      exact hjx (mem_tc.mpr ⟨U, hvU, hUj⟩)
    exact ⟨v, mem_inter.mpr ⟨hvU, mem_erase.mpr ⟨hvx, hvT⟩⟩⟩
  choose f hf using hmeet
  have hcard : (cblk c j).card ≤ (T.1.erase x).card := by
    refine card_le_card_of_injOn (fun U => if h : U ∈ cblk c j then f U h else x) ?_ ?_
    · intro U hU
      have hU' : U ∈ cblk c j := mem_coe.mp hU
      simp only [hU', dite_true]
      exact (mem_inter.mp (hf U hU')).2
    · intro U hU W hW heq
      have hU' : U ∈ cblk c j := mem_coe.mp hU
      have hW' : W ∈ cblk c j := mem_coe.mp hW
      simp only [hU', hW', dite_true] at heq
      by_contra hne
      have h1 := (mem_inter.mp (hf U hU')).1
      have h2 := heq ▸ (mem_inter.mp (hf W hW')).1
      exact hc U W hne ⟨f U hU', mem_inter.mpr ⟨h1, h2⟩⟩
        ((mem_filter.mp hU').2.trans (mem_filter.mp hW').2.symm)
  rw [card_erase_of_mem hxT, hT3] at hcard
  change csz c j ≤ 2 at hcard
  omega

-- ============================================================
-- Section 2: Phi-minimality and local moves
-- ============================================================

lemma exists_min_phi {M : S} (c : Paint M 7) :
    ∃ A : Assign, Valid c A ∧ ∀ D : Assign, Valid c D → phi M A ≤ phi M D := by
  classical
  have hex : ∃ n : ℕ, ∃ A : Assign, Valid c A ∧ phi M A = n :=
    ⟨phi M ∅, ∅, ⟨fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩, rfl⟩
  let m := Nat.find hex
  obtain ⟨A, hA, hm⟩ := Nat.find_spec hex
  refine ⟨A, hA, fun D hD => ?_⟩
  rw [hm]
  exact Nat.find_min' hex ⟨D, hD, rfl⟩

lemma rdeg_ins_of_valid {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {e : B} {i : I} (hfresh : e ∉ A.image Prod.fst)
    (hins : Valid c (insert (e, i) A)) (v : V) :
    rdeg M (insert (e, i) A) v + (if v ∈ e then 1 else 0) = rdeg M A v := by
  have hp : (e, i) ∉ A := fun h => hfresh (mem_image.mpr ⟨(e, i), h, rfl⟩)
  have h1 := residual_split hins v
  have h2 := residual_split hA v
  have h3 := insert_card_inc hp v
  dsimp only at h3
  omega

lemma no_add {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y : V} (he : ({x, y} : B) ∈ remaining M A) :
    used c A x ∪ used c A y = univ := by
  obtain ⟨hP, hF⟩ := mem_sdiff.mp he
  have hxy := mem_pair_ne hP
  apply eq_univ_of_forall
  intro i
  by_contra hi
  have hni := not_or.mp (fun h => hi (mem_union.mpr h))
  let D := insert (({x, y} : B), i) A
  have hD : Valid c D := valid_ins hA hP hF (by
    intro v hv; rcases (show v = x ∨ v = y by simpa using hv) with rfl | rfl
    · exact hni.1
    · exact hni.2)
  have hle := hmin D hD
  have hpt (v : V) : rdeg M D v * rdeg M D v ≤ rdeg M A v * rdeg M A v := by
    have h := rdeg_ins_of_valid hA hF hD v
    split_ifs at h <;> nlinarith
  have hrx : 1 ≤ rdeg M A x := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨he, by simp⟩⟩
  have hlt : rdeg M D x * rdeg M D x < rdeg M A x * rdeg M A x := by
    have h := rdeg_ins_of_valid hA hF hD x
    simp only [mem_insert_self, ↓reduceIte] at h
    nlinarith
  have hsum := sum_lt_sum (fun v _ => hpt v) ⟨x, mem_univ _, hlt⟩
  exact Nat.not_lt_of_ge hle hsum

lemma no_add_gt {M : S} {c : Paint M 7} {A : Assign} (hc : Proper c) (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y : V} (he : ({x, y} : B) ∈ remaining M A) :
    7 ≤ td M x + ac A x + (td M y + ac A y) := by
  have hun := no_add hA hmin he
  have hle := card_union_le (used c A x) (used c A y)
  rw [hun, card_univ, Fintype.card_fin, used_card hc hA, used_card hc hA] at hle
  exact hle

lemma swap_valid {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {x y z : V} {i : I} (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x)
    (he : ({x, y} : B) ∈ Pairs M) (hfresh : ({x, y} : B) ∉ A.image Prod.fst) :
    Valid c (insert (({x, y} : B), i) (A.erase (({y, z} : B), i))) := by
  have hR : Valid c (A.erase (({y, z} : B), i)) := valid_sub hA (erase_subset _ _)
  refine valid_ins hR he (fun h => hfresh (image_subset_image (erase_subset _ _) h)) ?_
  intro v hv
  rcases (show v = x ∨ v = y by simpa using hv) with rfl | rfl
  · exact fun h => hix (used_sub (erase_subset _ _) v h)
  · exact erase_free hA hp (by simp)

lemma swap_rdeg {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {x y z : V} {i : I} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x)
    (he : ({x, y} : B) ∈ remaining M A) :
    let D := insert (({x, y} : B), i) (A.erase (({y, z} : B), i))
    Valid c D ∧
    rdeg M D x + 1 = rdeg M A x ∧
    rdeg M D z = rdeg M A z + 1 ∧
    (∀ w, w ≠ x → w ≠ z → rdeg M D w = rdeg M A w) := by
  obtain ⟨hP, hF⟩ := mem_sdiff.mp he
  intro D
  have hD : Valid c D := swap_valid hA hp hix hP hF
  have hnot : (({x, y} : B), i) ∉ A.erase (({y, z} : B), i) :=
    fun h => hF (mem_image.mpr ⟨_, erase_subset _ _ h, rfl⟩)
  have hac (w : V) :
      ac D w + (if w ∈ ({y, z} : B) then 1 else 0) =
      ac A w + (if w ∈ ({x, y} : B) then 1 else 0) := by
    have h1 := insert_card_inc hnot w
    have h2 := erase_card_inc hp w
    dsimp only [D] at h1 h2 ⊢
    omega
  refine ⟨hD, ?_, ?_, ?_⟩
  · have h1 := residual_split hD x; have h2 := residual_split hA x; have h3 := hac x
    simp [hxy, hxz] at h3; omega
  · have h1 := residual_split hD z; have h2 := residual_split hA z; have h3 := hac z
    simp [hxz.symm, hyz.symm] at h3; omega
  · intro w hwx hwz
    have h1 := residual_split hD w; have h2 := residual_split hA w; have h3 := hac w
    simp [hwx, hwz] at h3; omega

lemma phi_swap_eq {M : S} {A D : Assign} {x z : V} (hxz : x ≠ z)
    (hrest : ∀ w, w ≠ x → w ≠ z → rdeg M D w = rdeg M A w) :
    phi M D + rdeg M A x * rdeg M A x + rdeg M A z * rdeg M A z =
    phi M A + rdeg M D x * rdeg M D x + rdeg M D z * rdeg M D z := by
  have hsplit (f : V → ℕ) :
      ∑ w : V, f w = f x + f z + ∑ w ∈ ((univ : Finset V).erase x).erase z, f w := by
    rw [← add_sum_erase (univ : Finset V) f (mem_univ x),
      ← add_sum_erase ((univ : Finset V).erase x) f (mem_erase.mpr ⟨hxz.symm, mem_univ z⟩),
      add_assoc]
  unfold phi
  rw [hsplit (fun w => rdeg M D w * rdeg M D w), hsplit (fun w => rdeg M A w * rdeg M A w)]
  have hsum : ∑ w ∈ ((univ : Finset V).erase x).erase z, rdeg M D w * rdeg M D w =
      ∑ w ∈ ((univ : Finset V).erase x).erase z, rdeg M A w * rdeg M A w := by
    refine sum_congr rfl fun w hw => ?_
    have hwz := (mem_erase.mp hw).1
    have hwx := (mem_erase.mp (mem_erase.mp hw).2).1
    rw [hrest w hwx hwz]
  rw [hsum]; omega

lemma swap_rdeg_ge {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y z : V} {i : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    x ≠ z ∧ rdeg M A x ≤ rdeg M A z + 1 := by
  have hxy := mem_pair_ne (mem_sdiff.mp he).1
  have hyz := mem_pair_ne (hA.1 _ hp).1
  have hxz : x ≠ z := fun h =>
    hix (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp [h], rfl⟩))
  obtain ⟨hD, hDx, hDz, hrest⟩ := swap_rdeg hA hxy hxz hyz hp hix he
  have hle := hmin _ hD
  have heq := phi_swap_eq hxz hrest
  refine ⟨hxz, ?_⟩
  nlinarith

lemma recolor_and_add {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y z : V} {i j : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x)
    (hjy : j ∉ used c A y) (hjz : j ∉ used c A z) : False := by
  obtain ⟨hP, hF⟩ := mem_sdiff.mp he
  let p : Entry := ({y, z}, i)
  let q : Entry := ({y, z}, j)
  let R := A.erase p
  let C := insert q R
  have hij : i ≠ j := fun eq => hjy (mem_union_right _ (mem_pc.mpr ⟨p, hp, by simp [p], eq⟩))
  have hR : Valid c R := valid_sub hA (erase_subset _ _)
  have hC : Valid c C := valid_ins hR (hA.1 p hp).1 (fresh_erase hA hp) (by
    intro w hw h
    have hu := used_sub (erase_subset p A) w h
    rcases (show w = y ∨ w = z by simpa [p] using hw) with rfl | rfl
    · exact hjy hu
    · exact hjz hu)
  have hq : q ∉ R := fun h => fresh_erase hA hp (mem_image.mpr ⟨q, h, rfl⟩)
  have hacC (w : V) : ac C w = ac A w := by
    have h1 := insert_card_inc hq w
    have h2 := erase_card_inc hp w
    dsimp only [C, R, p, q] at h1 h2 ⊢
    omega
  have hrdegC (w : V) : rdeg M C w = rdeg M A w := by
    have h1 := residual_split hC w; have h2 := residual_split hA w; have h3 := hacC w; omega
  have hfC : ({x, y} : B) ∉ C.image Prod.fst := by
    rintro h; obtain ⟨a, ha, hae⟩ := mem_image.mp h
    rcases mem_insert.mp ha with rfl | ha
    · exact hF (mem_image.mpr ⟨p, hp, hae⟩)
    · exact hF (mem_image.mpr ⟨a, erase_subset _ _ ha, hae⟩)
  have hfree (w : V) (hw : w ∈ ({x, y} : B)) : i ∉ used c C w := by
    rintro hiw
    have old : i ∈ used c R w := by
      rcases mem_union.mp hiw with ht | hpw
      · exact mem_union_left _ ht
      · obtain ⟨a, ha, hwa, hai⟩ := mem_pc.mp hpw
        rcases mem_insert.mp ha with rfl | ha
        · exact (hij hai.symm).elim
        · exact mem_union_right _ (mem_pc.mpr ⟨a, ha, hwa, hai⟩)
    rcases (show w = x ∨ w = y by simpa using hw) with rfl | rfl
    · exact hix (used_sub (erase_subset p A) w old)
    · exact erase_free hA hp (by simp) old
  let D := insert (({x, y} : B), i) C
  have hD : Valid c D := valid_ins hC hP hfC hfree
  have hle := hmin D hD
  have hpt (v : V) : rdeg M D v * rdeg M D v ≤ rdeg M A v * rdeg M A v := by
    have h := rdeg_ins_of_valid hC hfC hD v
    rw [hrdegC] at h
    split_ifs at h <;> nlinarith
  have hrx : 1 ≤ rdeg M A x := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨he, by simp⟩⟩
  have hlt : rdeg M D x * rdeg M D x < rdeg M A x * rdeg M A x := by
    have h := rdeg_ins_of_valid hC hfC hD x
    rw [hrdegC] at h
    simp only [mem_insert_self, ↓reduceIte] at h
    nlinarith
  exact Nat.not_lt_of_ge hle (sum_lt_sum (fun v _ => hpt v) ⟨x, mem_univ _, hlt⟩)

lemma recolor_used_univ {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y z : V} {i : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    used c A y ∪ used c A z = univ := by
  apply eq_univ_of_forall
  intro j
  by_contra hj
  have hnj := not_or.mp (fun h => hj (mem_union.mpr h))
  exact recolor_and_add hA hmin he hp hix hnj.1 hnj.2

-- ============================================================
-- Section 3: Mass counting (used_cover_stats / used_cover_mass)
-- ============================================================

lemma sum_group_colors {α : Type*} (K : Finset α) (F : Finset I)
    (col : α → I) (w : α → ℕ) :
    ∑ i ∈ F, ∑ a ∈ K.filter (fun a => col a = i), w a =
      ∑ a ∈ K.filter (fun a => col a ∈ F), w a := by
  classical
  have hdisj : (F : Set I).PairwiseDisjoint (fun i => K.filter fun a => col a = i) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun a ha hb => hij ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have hu : F.biUnion (fun i => K.filter fun a => col a = i) = K.filter fun a => col a ∈ F := by
    ext a; simp only [mem_biUnion, mem_filter]
    constructor
    · rintro ⟨i, hi, ha, rfl⟩; exact ⟨ha, hi⟩
    · rintro ⟨ha, hi⟩; exact ⟨col a, hi, ha, rfl⟩
  rw [← sum_biUnion hdisj, hu]

lemma sum_choose_two_inter_le {H : Finset B} (hlin : Linear H) (Y : B) :
    ∑ b ∈ H, (b ∩ Y).card.choose 2 ≤ Y.card.choose 2 := by
  classical
  let P (A : B) := A.powersetCard 2
  have hdisj : (H : Set B).PairwiseDisjoint (fun b => P (b ∩ Y)) := by
    intro a ha b hb hab
    exact disjoint_left.mpr fun e hea heb => by
      have hae : e ⊆ a ∩ b := subset_inter ((mem_powersetCard.mp hea).1.trans inter_subset_left)
        ((mem_powersetCard.mp heb).1.trans inter_subset_left)
      have hcard := (card_le_card hae).trans (hlin a ha b hb hab)
      have h2 := (mem_powersetCard.mp hea).2
      omega
  have hsub : H.biUnion (fun b => P (b ∩ Y)) ⊆ P Y := by
    intro e he
    obtain ⟨b, _, heb⟩ := mem_biUnion.mp he
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp heb).1.trans inter_subset_right,
      (mem_powersetCard.mp heb).2⟩
  calc
    ∑ b ∈ H, (b ∩ Y).card.choose 2 = ∑ b ∈ H, (P (b ∩ Y)).card := by
      exact sum_congr rfl fun b _ => (card_powersetCard 2 (b ∩ Y)).symm
    _ = (H.biUnion fun b => P (b ∩ Y)).card := (card_biUnion hdisj).symm
    _ ≤ (P Y).card := card_le_card hsub
    _ = Y.card.choose 2 := card_powersetCard 2 Y

lemma used_cover_stats {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign}
    (x : V) (Y : B) (hfull : ∀ y ∈ Y, used c A x ∪ used c A y = univ) :
    let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
    R.card + td M x ≤ 13 ∧
    (∑ b ∈ R, (b.1 ∩ Y).card.choose 2) ≤ Y.card.choose 2 ∧
    (7 - (used c A x).card) * Y.card ≤
      (∑ b ∈ R, (b.1 ∩ Y).card) +
      ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card := by
  classical
  let F := (univ : Finset I) \ used c A x
  let T := (Triples M).attach
  let R := T.filter fun b => c b ∈ F
  let z (b : ↑(Triples M)) := (b.1 ∩ Y).card
  have hF : F.card = 7 - (used c A x).card := by
    have h := card_sdiff_add_card_eq_card (subset_univ (used c A x))
    simp only [card_univ, Fintype.card_fin] at h
    change F.card + _ = _ at h; omega
  have hR : R.card + td M x ≤ 13 := by
    let Tx := ti (M := M) x
    have hd : Disjoint R Tx := disjoint_left.mpr fun a ha hb =>
      (mem_sdiff.mp (mem_filter.mp ha).2).2
        (mem_union_left _ (mem_tc.mpr ⟨a, (mem_filter.mp hb).2, rfl⟩))
    have hs : R ∪ Tx ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
    have h := (card_le_card hs).trans (by simpa only [T, card_attach] using large_count hL hM)
    rw [card_union_of_disjoint hd, show Tx.card = td M x from ti_card x] at h
    exact h
  have hcov (i : I) (hi : i ∈ F) :
      Y.card ≤ (∑ b ∈ T.filter (fun b => c b = i), z b) +
        ∑ p ∈ A.filter (fun p => p.2 = i), (p.1 ∩ Y).card := by
    have hsub : Y ⊆ ((T.filter fun b => c b = i).biUnion (fun b => b.1 ∩ Y)) ∪
        ((A.filter fun p => p.2 = i).biUnion (fun p => p.1 ∩ Y)) := by
      intro y hy
      have hiu : i ∈ used c A x ∪ used c A y := hfull y hy ▸ mem_univ _
      have hiy := (mem_union.mp hiu).resolve_left (mem_sdiff.mp hi).2
      rcases mem_union.mp hiy with h | h
      · obtain ⟨b, hyb, hbi⟩ := mem_tc.mp h
        exact mem_union_left _ (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_attach _ _, hbi⟩,
          mem_inter.mpr ⟨hyb, hy⟩⟩)
      · obtain ⟨p, hp, hyp, hpi⟩ := mem_pc.mp h
        exact mem_union_right _ (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, hpi⟩,
          mem_inter.mpr ⟨hyp, hy⟩⟩)
    exact (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
  have hl := sum_le_sum hcov
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_group_colors T F c z,
    sum_group_colors A F Prod.snd (fun p => (p.1 ∩ Y).card)] at hl
  have hFilt : A.filter (fun p => p.2 ∈ F) = A.filter (fun p => p.2 ∉ used c A x) := by
    ext p; simp [F]
  rw [hFilt] at hl
  have hmass : ∑ b ∈ R, (z b).choose 2 ≤ Y.card.choose 2 := by
    have hlin : Linear (Triples M) :=
      fun a ha b hb hab => QuadFrame.linear hL a
        (QuadCore.subset hM (mem_filter.mp ha).1) b (QuadCore.subset hM (mem_filter.mp hb).1) hab
    have h := sum_choose_two_inter_le hlin Y
    have hs := sum_le_sum_of_subset_of_nonneg (filter_subset (fun b => c b ∈ F) T)
      (fun b _ _ => Nat.zero_le ((z b).choose 2))
    have heq : ∑ b ∈ T, (z b).choose 2 = ∑ b ∈ Triples M, (b ∩ Y).card.choose 2 :=
      sum_attach (Triples M) (fun b : B => (b ∩ Y).card.choose 2)
    exact hs.trans (heq.symm ▸ h)
  have hEq : R = (Triples M).attach.filter (fun b => c b ∉ used c A x) := by
    ext b; simp [R, T, F]
  have hl' : (7 - (used c A x).card) * Y.card ≤
      ∑ b ∈ (Triples M).attach.filter (fun b => c b ∉ used c A x), (b.1 ∩ Y).card +
      ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card := by
    rw [← hF, ← hEq]; exact hl
  exact ⟨hEq ▸ hR, hEq ▸ hmass, hl'⟩

lemma used_cover_mass_R {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign}
    (x : V) (Y : B) (hY : Y.card ≤ 7)
    (hfull : ∀ y ∈ Y, used c A x ∪ used c A y = univ) :
    let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
    (7 - (used c A x).card) * Y.card * 2 ≤ Y.card.choose 2 + 3 * R.card +
      2 * ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card := by
  let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
  let z (b : ↑(Triples M)) := (b.1 ∩ Y).card
  obtain ⟨_, hmass, hl⟩ := used_cover_stats hL hM x Y hfull
  have hlin (b : ↑(Triples M)) : 2 * z b ≤ (z b).choose 2 + 3 := by
    have hb : z b ≤ 7 := (card_le_card inter_subset_right).trans hY
    interval_cases z b <;> decide
  have htot := sum_le_sum (fun b (_ : b ∈ R) => hlin b)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at htot
  have hmul := Nat.mul_le_mul_right 2 hl
  rw [Nat.add_mul] at hmul
  dsimp only [R, z] at htot
  omega

-- ============================================================
-- Section 4: rdeg ≤ 6 for max_pd ≤ 7
-- ============================================================

lemma rdeg_le_six {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 7) {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (x : V) : rdeg M A x ≤ 6 := by
  by_contra! hgt
  have hsplit := residual_split hA x
  have hdx := hd x
  have hrx7 : rdeg M A x = 7 := by omega
  have hax0 : ac A x = 0 := by omega
  have hdx7 : pd M x = 7 := by omega
  have hbx := d_bound hM x
  let Y := nb (remaining M A) x
  let W := (univ : B) \ insert x Y
  let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ Y).Nonempty)
  have hY : Y.card = 7 := by
    have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
    change (nb (remaining M A) x).card = 7
    rw [nb_card hrem2, ← rdeg, hrx7]
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW : W.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY]
  have hfull (y : V) (hy : y ∈ Y) : used c A x ∪ used c A y = univ :=
    no_add hA hmin (mem_nb.mp hy)
  have hstep (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∈ W, p.1 = {y, z} ∧ ac A z = 1 := by
    obtain ⟨hpA, hip, y, hyp⟩ := mem_filter.mp hp
    obtain ⟨hye, hyY⟩ := mem_inter.mp hyp
    obtain ⟨z, hyz, he⟩ := ends (pair2 (hA.1 p hpA).1) hye
    have hp' : (({y, z} : B), p.2) ∈ A := by simpa [← he] using hpA
    obtain ⟨hxz, hrz⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hyY) hp' hip
    have haz_pos : 1 ≤ ac A z := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, by simp [he]⟩⟩
    have hspz := residual_split hA z
    have hdz := hd z
    have haz1 : ac A z = 1 := by omega
    have hzY : z ∉ Y := by
      intro hz
      have hgt7 := no_add_gt hc hA hmin (mem_nb.mp hz)
      have hbz := d_bound hM z
      omega
    exact ⟨y, hyY, z, mem_sdiff.mpr ⟨mem_univ _, by simp [hxz.symm, hzY]⟩, he, haz1⟩
  have hsum : (∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card) = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        refine sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp hp, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by
        calc
          _ = ∑ _p ∈ P, 1 := by
            refine sum_congr rfl fun p hp => ?_
            obtain ⟨y, hy, z, hz, he, _⟩ := hstep p hp
            have hzY : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
            have eq : p.1 ∩ Y = {y} := by ext w; simp [he, hy, hzY]
            rw [eq, card_singleton]
          _ = P.card := by simp
  have hP_le4 : P.card ≤ 4 := by
    rw [← hW]
    choose fy hfy fz hfz hfe hfaz using hstep
    refine card_le_card_of_injOn (fun p => if h : p ∈ P then fz p h else x) ?_ ?_
    · intro p hp
      have hp' : p ∈ P := mem_coe.mp hp
      simp only [hp', dite_true]; exact hfz p hp'
    · intro p hp q hq heq
      have hp' : p ∈ P := mem_coe.mp hp
      have hq' : q ∈ P := mem_coe.mp hq
      simp only [hp', hq', dite_true] at heq
      have h1 : p ∈ ai A (fz p hp') := mem_filter.mpr ⟨(mem_filter.mp hp').1, by simp [hfe p hp']⟩
      have h2 : q ∈ ai A (fz p hp') := mem_filter.mpr ⟨(mem_filter.mp hq').1, by rw [heq]; simp [hfe q hq']⟩
      exact card_le_one.mp (show (ai A (fz p hp')).card ≤ 1 by rw [← ac, hfaz p hp']) p h1 q h2
  have hmass := used_cover_mass_R hL hM x Y (by omega) hfull
  obtain ⟨hR, _, _⟩ := used_cover_stats hL hM x Y hfull
  rw [hsum, used_card hc hA, hax0, add_zero, hY, show Nat.choose 7 2 = 21 by decide] at hmass
  have htd : td M x ≤ 2 := by omega
  interval_cases td M x <;> omega

-- ============================================================
-- Section 5: rdeg ≤ 5 for max_pd ≤ 7 (Steps 3, 2, 4)
-- ============================================================

lemma sum_inter_incidence {α : Type*} [DecidableEq α] (A : Finset α) (f : α → B) (Y : B) :
    ∑ a ∈ A, (f a ∩ Y).card = ∑ y ∈ Y, (A.filter (fun a => y ∈ f a)).card := by
  calc
    _ = ∑ a ∈ A, ∑ y ∈ Y, (if y ∈ f a then 1 else 0) := by
      refine sum_congr rfl fun a _ => ?_
      rw [sum_boole, filter_mem_eq_inter, inter_comm]
      simp
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_boole _ _

lemma used_card_le_four_of_rdeg_ge_five {L M : S} (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 7) {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {v : V} (hr : 5 ≤ rdeg M A v) : (used c A v).card ≤ 4 := by
  have hsp := residual_split hA v
  have hdv := hd v
  have hbv := d_bound hM v
  rw [used_card hc hA]
  omega

lemma deg_E_add_td_le {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x y : V} {Z : B} (hxZ : x ∉ Z) (hy : y ∈ nb (remaining M A) x) :
    (nb (remaining M A) y ∩ Z).card + td M y + (used c A y).card ≤ 10 := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hbv := d_bound hM y
  have hsp := residual_split hA y
  have hxE : x ∈ nb (remaining M A) y := by
    apply mem_nb.mpr; rw [pair_comm]; exact mem_nb.mp hy
  have hinc : insert x (nb (remaining M A) y ∩ Z) ⊆ nb (remaining M A) y :=
    insert_subset_iff.mpr ⟨hxE, inter_subset_left⟩
  have hci := card_le_card hinc
  rw [card_insert_of_notMem (fun h => hxZ (mem_inter.mp h).2), nb_card hrem2] at hci
  rw [used_card hc hA]
  change (nb (remaining M A) y ∩ Z).card + 1 ≤ rdeg M A y at hci
  omega

lemma p_endpoint_in_W_of_rdeg6 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 7) {c : Paint M 7} (hc : Proper c)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hux : (used c A x).card ≤ 3)
    {p : Entry} (hpA : p ∈ A) (hip : p.2 ∉ used c A x)
    (hne : (p.1 ∩ nb (remaining M A) x).Nonempty) :
    ∃ y ∈ nb (remaining M A) x, ∃ z ∈ (univ : B) \ insert x (nb (remaining M A) x),
      p.1 = {y, z} ∧ 5 ≤ rdeg M A z ∧ 6 ≤ pd M z ∧ 1 ≤ ac A z ∧ ac A z ≤ 2 := by
  set Y := nb (remaining M A) x
  obtain ⟨y, hyp⟩ := hne
  obtain ⟨hye, hyY⟩ := mem_inter.mp hyp
  obtain ⟨z, hyz, he⟩ := ends (pair2 (hA.1 p hpA).1) hye
  have hp' : (({y, z} : B), p.2) ∈ A := by simpa [← he] using hpA
  obtain ⟨hxz, hrz⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hyY) hp' hip
  have hrz5 : 5 ≤ rdeg M A z := by omega
  have hrz6 : rdeg M A z ≤ 6 := rdeg_le_six hL hM hd hc hA hmin z
  have haz_pos : 1 ≤ ac A z := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, by simp [he]⟩⟩
  have hspz := residual_split hA z
  have hdz := hd z
  have hzY : z ∉ Y := by
    intro hz
    have hp'' : (({z, y} : B), p.2) ∈ A := by rw [pair_comm]; exact hp'
    obtain ⟨_, hry⟩ := swap_rdeg_ge hA hmin (mem_nb.mp hz) hp'' hip
    have huy := used_card_le_four_of_rdeg_ge_five hM hd hc hA (v := y) (by omega)
    have huz := used_card_le_four_of_rdeg_ge_five hM hd hc hA (v := z) hrz5
    have hrec := recolor_used_univ hA hmin (mem_nb.mp hyY) hp' hip
    have hfx_y : (univ : Finset I) \ used c A x ⊆ used c A y := by
      intro i hi
      have hun := no_add hA hmin (mem_nb.mp hyY)
      have hmem : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
      exact (mem_union.mp hmem).resolve_left (mem_sdiff.mp hi).2
    have hfx_z : (univ : Finset I) \ used c A x ⊆ used c A z := by
      intro i hi
      have hun := no_add hA hmin (mem_nb.mp hz)
      have hmem : i ∈ used c A x ∪ used c A z := by rw [hun]; exact mem_univ i
      exact (mem_union.mp hmem).resolve_left (mem_sdiff.mp hi).2
    have hinter : (univ : Finset I) \ used c A x ⊆ used c A y ∩ used c A z :=
      subset_inter hfx_y hfx_z
    have hci := card_le_card hinter
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hci
    have hcu := card_union_add_card_inter (used c A y) (used c A z)
    rw [hrec, card_univ, Fintype.card_fin] at hcu
    omega
  exact ⟨y, hyY, z, mem_sdiff.mpr ⟨mem_univ _, by simp [hxz.symm, hzY]⟩,
    he, hrz5, by omega, haz_pos, by omega⟩

lemma swap_tie_of_rdeg6_5 {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {x y z : V} {i : I} (hrx : rdeg M A x = 6) (hrz : rdeg M A z = 5)
    (he : ({x, y} : B) ∈ remaining M A) (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    let D := insert (({x, y} : B), i) (A.erase (({y, z} : B), i))
    Valid c D ∧ phi M D = phi M A ∧
    rdeg M D x = 5 ∧ rdeg M D z = 6 ∧
    ac D z + 1 = ac A z ∧
    used c D z = (used c A z).erase i ∧
    (∀ w, w ≠ x → w ≠ z → used c D w = used c A w) ∧
    (∀ e ∈ remaining M A, x ∉ e → e ∈ remaining M D) := by
  have hxy := mem_pair_ne (mem_sdiff.mp he).1
  have hyz := mem_pair_ne (hA.1 _ hp).1
  have hxz : x ≠ z := fun h => hix (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp [h], rfl⟩))
  intro D
  obtain ⟨hD, hDx, hDz, hrest⟩ := swap_rdeg hA hxy hxz hyz hp hix he
  change Valid c D at hD
  change rdeg M D x + 1 = rdeg M A x at hDx
  change rdeg M D z = rdeg M A z + 1 at hDz
  change ∀ w, w ≠ x → w ≠ z → rdeg M D w = rdeg M A w at hrest
  have hphi : phi M D = phi M A := by
    have h := phi_swap_eq hxz hrest
    have hDx5 : rdeg M D x = 5 := by omega
    have hDz6 : rdeg M D z = 6 := by omega
    rw [hrx, hrz, hDx5, hDz6] at h
    omega
  have hacz : ac D z + 1 = ac A z := by
    have h1 := residual_split hD z; have h2 := residual_split hA z; omega
  have husedz : used c D z = (used c A z).erase i := by
    ext j
    simp only [used, mem_union, mem_erase, mem_pc]
    constructor
    · rintro (ht | ⟨q, hqD, hzq, rfl⟩)
      · refine ⟨?_, Or.inl ht⟩
        intro heq; subst heq
        exact (hA.1 _ hp).2 ⟨_, (mem_tc.mp ht).choose.2⟩ (mem_tc.mp ht).choose_spec.2
          |> fun hd => disjoint_left.mp hd (mem_tc.mp ht).choose_spec.1 (by simp)
      · rcases mem_insert.mp hqD with rfl | hqE
        · simp [hxz.symm, hyz.symm] at hzq
        · obtain ⟨hne, hqA⟩ := mem_erase.mp hqE
          refine ⟨?_, Or.inr ⟨q, hqA, hzq, rfl⟩⟩
          intro hji
          exact disjoint_left.mp ((hA.2 q hqA _ hp hne).2 hji) hzq (by simp)
    · rintro ⟨hji, ht | ⟨q, hqA, hzq, rfl⟩⟩
      · exact Or.inl ht
      · refine Or.inr ⟨q, mem_insert_of_mem (mem_erase.mpr ⟨?_, hqA⟩), hzq, rfl⟩
        intro heq; exact hji (congrArg Prod.snd heq)
  have husedw (w : V) (hwx : w ≠ x) (hwz : w ≠ z) : used c D w = used c A w := by
    ext j
    simp only [used, mem_union, mem_pc]
    constructor
    · rintro (ht | ⟨q, hqD, hwq, rfl⟩)
      · exact Or.inl ht
      · rcases mem_insert.mp hqD with rfl | hqE
        · have hwy : w = y := by simpa [hwx] using hwq
          subst hwy
          exact Or.inr ⟨({w, z}, i), hp, by simp, rfl⟩
        · exact Or.inr ⟨q, (mem_erase.mp hqE).2, hwq, rfl⟩
    · rintro (ht | ⟨q, hqA, hwq, rfl⟩)
      · exact Or.inl ht
      · by_cases hqp : q = ({y, z}, i)
        · subst hqp
          have hwy : w = y := by simpa [hwz] using hwq
          subst hwy
          exact Or.inr ⟨({x, w}, i), mem_insert_self _ _, by simp, rfl⟩
        · exact Or.inr ⟨q, mem_insert_of_mem (mem_erase.mpr ⟨hqp, hqA⟩), hwq, rfl⟩
  have hkeep (e : B) (heA : e ∈ remaining M A) (hxe : x ∉ e) : e ∈ remaining M D := by
    obtain ⟨heP, heF⟩ := mem_sdiff.mp heA
    refine mem_sdiff.mpr ⟨heP, fun h => ?_⟩
    obtain ⟨q, hqD, hqe⟩ := mem_image.mp h
    rcases mem_insert.mp hqD with rfl | hqE
    · exact hxe (hqe ▸ mem_insert_self _ _)
    · exact heF (mem_image.mpr ⟨q, erase_subset _ _ hqE, hqe⟩)
  exact ⟨hD, hphi, by omega, by omega, hacz, husedz, husedw, hkeep⟩

lemma z_edge_common_color {L M : S} (hM : QuadCore L M) (hd : ∀ v, pd M v ≤ 7)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x y₁ y₂ z₁ z₂ : V} {c₁ c₂ : I}
    (hrx : rdeg M A x = 6) (hrz₁ : 5 ≤ rdeg M A z₁) (hrz₂ : 5 ≤ rdeg M A z₂)
    (hy₁ : ({x, y₁} : B) ∈ remaining M A) (hy₂ : ({x, y₂} : B) ∈ remaining M A)
    (hp₁ : (({y₁, z₁} : B), c₁) ∈ A) (hp₂ : (({y₂, z₂} : B), c₂) ∈ A)
    (hc₁ : c₁ ∉ used c A x) (hc₂ : c₂ ∉ used c A x)
    (hzz : ({z₁, z₂} : B) ∈ remaining M A) :
    c₁ = c₂ ∧ (used c A z₁).card = 4 ∧ (used c A z₂).card = 4 ∧
    used c A z₁ ∩ used c A z₂ = {c₁} ∧ ac A z₁ = 2 ∧ ac A z₂ = 2 ∧
    td M z₁ = 2 ∧ td M z₂ = 2 := by
  have hz₁z₂ := mem_pair_ne (mem_sdiff.mp hzz).1
  have hxz₁ : x ≠ z₁ := fun h => hc₁ (mem_union_right _ (mem_pc.mpr ⟨_, hp₁, by simp [h], rfl⟩))
  have hxz₂ : x ≠ z₂ := fun h => hc₂ (mem_union_right _ (mem_pc.mpr ⟨_, hp₂, by simp [h], rfl⟩))
  have hnx : x ∉ ({z₁, z₂} : B) := by simp [hxz₁, hxz₂]
  have hu₁ := used_card_le_four_of_rdeg_ge_five hM hd hc hA hrz₁
  have hu₂ := used_card_le_four_of_rdeg_ge_five hM hd hc hA hrz₂
  have hsp₁ := residual_split hA z₁; have hsp₂ := residual_split hA z₂
  have hd₁ := hd z₁; have hd₂ := hd z₂
  have ha₁_pos : 1 ≤ ac A z₁ := card_pos.mpr ⟨_, mem_filter.mpr ⟨hp₁, by simp⟩⟩
  have ha₂_pos : 1 ≤ ac A z₂ := card_pos.mpr ⟨_, mem_filter.mpr ⟨hp₂, by simp⟩⟩
  have hun : used c A z₁ ∪ used c A z₂ = univ := no_add hA hmin hzz
  have hc₁_mem : c₁ ∈ used c A z₁ := mem_union_right _ (mem_pc.mpr ⟨_, hp₁, by simp, rfl⟩)
  have hc₂_mem : c₂ ∈ used c A z₂ := mem_union_right _ (mem_pc.mpr ⟨_, hp₂, by simp, rfl⟩)
  have hsum_ge : 7 ≤ (used c A z₁).card + (used c A z₂).card := by
    have h := card_union_le (used c A z₁) (used c A z₂)
    rw [hun, card_univ, Fintype.card_fin] at h; exact h
  have hstep (u v y : V) (col : I)
      (hru : 5 ≤ rdeg M A u) (hrv : 5 ≤ rdeg M A v)
      (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
      (hy : ({x, y} : B) ∈ remaining M A) (hp : (({y, u} : B), col) ∈ A)
      (hcol : col ∉ used c A x) (huvE : ({u, v} : B) ∈ remaining M A) :
      rdeg M A u = 5 →
      (used c A u).card = 4 ∧ (used c A v).card = 4 ∧ used c A u ∩ used c A v = {col} := by
    intro hru5
    let D := insert (({x, y} : B), col) (A.erase (({y, u} : B), col))
    obtain ⟨hD, hphi, _, _, _, husedu, husedw, hkeep⟩ :=
      swap_tie_of_rdeg6_5 hA hrx hru5 hy hp hcol
    change Valid c D at hD
    change phi M D = phi M A at hphi
    change used c D u = (used c A u).erase col at husedu
    change ∀ w, w ≠ x → w ≠ u → used c D w = used c A w at husedw
    change ∀ e ∈ remaining M A, x ∉ e → e ∈ remaining M D at hkeep
    have hminD : ∀ E, Valid c E → phi M D ≤ phi M E := fun E hE => hphi.symm ▸ hmin E hE
    have hnx' : x ∉ ({u, v} : B) := by simp [hxu, hxv]
    have hunD := no_add hD hminD (hkeep _ huvE hnx')
    rw [husedu, husedw v hxv.symm huv.symm] at hunD
    have hcol_u : col ∈ used c A u := mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩)
    have hcu := used_card_le_four_of_rdeg_ge_five hM hd hc hA hru
    have hcv := used_card_le_four_of_rdeg_ge_five hM hd hc hA hrv
    have her : ((used c A u).erase col).card + 1 = (used c A u).card :=
      card_erase_add_one hcol_u
    have hci := card_union_add_card_inter ((used c A u).erase col) (used c A v)
    rw [hunD, card_univ, Fintype.card_fin] at hci
    have h4u : (used c A u).card = 4 := by omega
    have h4v : (used c A v).card = 4 := by omega
    have hdisj : (used c A u).erase col ∩ used c A v = ∅ := card_eq_zero.mp (by omega)
    have hcol_v : col ∈ used c A v := by
      have hmem : col ∈ (used c A u).erase col ∪ used c A v := by rw [hunD]; exact mem_univ col
      exact (mem_union.mp hmem).resolve_left (notMem_erase col _)
    have heq : used c A u ∩ used c A v = {col} := by
      ext j
      simp only [mem_inter, mem_singleton]
      constructor
      · rintro ⟨hju, hjv⟩
        by_contra hne
        exact notMem_empty j (hdisj ▸ mem_inter.mpr ⟨mem_erase.mpr ⟨hne, hju⟩, hjv⟩)
      · rintro rfl; exact ⟨hcol_u, hcol_v⟩
    exact ⟨h4u, h4v, heq⟩
  have hrz₁5 : rdeg M A z₁ = 5 := by
    by_contra hne
    have hrz₁6 : rdeg M A z₁ = 6 := by omega
    have ha₁ : ac A z₁ = 1 := by omega
    have hbv₁ := d_bound hM z₁
    have h3 : (used c A z₁).card ≤ 3 := by rw [used_card hc hA]; omega
    have hrz₂5 : rdeg M A z₂ = 5 := by
      by_contra hne2
      have ha₂ : ac A z₂ = 1 := by omega
      have hbv₂ := d_bound hM z₂
      have h32 : (used c A z₂).card ≤ 3 := by rw [used_card hc hA]; omega
      omega
    have h := hstep z₂ z₁ y₂ c₂ hrz₂ hrz₁ hxz₂ hxz₁ hz₁z₂.symm hy₂ hp₂ hc₂
      (by rw [pair_comm]; exact hzz) hrz₂5
    omega
  obtain ⟨h4₁, h4₂, hint₁⟩ := hstep z₁ z₂ y₁ c₁ hrz₁ hrz₂ hxz₁ hxz₂ hz₁z₂ hy₁ hp₁ hc₁ hzz hrz₁5
  have hrz₂5 : rdeg M A z₂ = 5 := by
    by_contra hne
    have hbv₂ := d_bound hM z₂
    rw [used_card hc hA] at h4₂
    omega
  obtain ⟨_, _, hint₂⟩ := hstep z₂ z₁ y₂ c₂ hrz₂ hrz₁ hxz₂ hxz₁ hz₁z₂.symm hy₂ hp₂ hc₂
    (by rw [pair_comm]; exact hzz) hrz₂5
  rw [inter_comm] at hint₂
  have hc_eq : c₁ = c₂ := singleton_injective (hint₁.symm.trans hint₂)
  have hbv₁ := d_bound hM z₁; have hbv₂ := d_bound hM z₂
  rw [used_card hc hA] at h4₁ h4₂
  exact ⟨hc_eq, by rw [used_card hc hA]; omega, by rw [used_card hc hA]; omega,
    hint₁, by omega, by omega, by omega, by omega⟩

lemma lin_disj_pair_triple {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {T : ↑(Triples M)} {u v : V} (huv : u ≠ v) (hu : u ∈ T.1) (hv : v ∈ T.1) :
    ({u, v} : B) ∉ Pairs M := by
  intro hp
  have hT3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
  have hne : ({u, v} : B) ≠ T.1 := by
    intro h; rw [← h, card_pair huv] at hT3; omega
  have hlin := QuadFrame.linear hL ({u, v} : B) (QuadCore.subset hM (mem_filter.mp hp).1)
    T.1 (QuadCore.subset hM (mem_filter.mp T.2).1) hne
  have hsub : ({u, v} : B) ⊆ ({u, v} : B) ∩ T.1 := by
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact mem_inter.mpr ⟨by simp, by assumption⟩
  have hc := card_le_card hsub
  rw [card_pair huv] at hc
  omega

lemma sdiff_union_sdiff_eq_sdiff_inter {α : Type*} [DecidableEq α] [Fintype α]
    (s t : Finset α) :
    ((univ : Finset α) \ s) ∪ ((univ : Finset α) \ t) = (univ : Finset α) \ (t ∩ s) := by
  ext i; simp only [mem_union, mem_sdiff, mem_univ, true_and, mem_inter]
  constructor
  · rintro (h | h) ⟨h1, h2⟩
    · exact h h2
    · exact h h1
  · intro h
    by_cases hs : i ∈ s
    · exact Or.inr (fun ht => h ⟨ht, hs⟩)
    · exact Or.inl hs

set_option maxHeartbeats 800000 in
lemma step3_no_rdeg6_td2 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 7) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hax1 : ac A x = 1) (htx2 : td M x = 2) : False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hspx := residual_split hA x
  have hdx7 : pd M x = 7 := by omega
  have hqdx0 : (M.filter fun b => b.card = 4 ∧ x ∈ b).card = 0 := by
    have hq := d_bound_quad hM x; omega
  have hux3 : (used c A x).card = 3 := by rw [used_card hc hA, htx2, hax1]
  have hti2 : (ti (M := M) x).card = 2 := by rw [ti_card, htx2]
  obtain ⟨T₁, T₂, hT12, htiEq⟩ := card_eq_two.mp hti2
  have hT1m : T₁ ∈ ti (M := M) x := htiEq ▸ mem_insert_self T₁ {T₂}
  have hT2m : T₂ ∈ ti (M := M) x := htiEq ▸ mem_insert_of_mem (mem_singleton_self T₂)
  have hT1x : x ∈ T₁.1 := (mem_filter.mp hT1m).2
  have hT2x : x ∈ T₂.1 := (mem_filter.mp hT2m).2
  have hTcard3 (T : ↑(Triples M)) (hxT : x ∈ T.1) : T.1.card = 3 := by
    have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
    have h4 : T.1.card ≤ 4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
    have hne4 : T.1.card ≠ 4 := by
      intro h4'
      have hpos : 0 < (M.filter fun b => b.card = 4 ∧ x ∈ b).card :=
        card_pos.mpr ⟨T.1, mem_filter.mpr ⟨(mem_filter.mp T.2).1, h4', hxT⟩⟩
      omega
    omega
  have hT1c : T₁.1.card = 3 := hTcard3 T₁ hT1x
  have hT2c : T₂.1.card = 3 := hTcard3 T₂ hT2x
  have hcT12 : c T₁ ≠ c T₂ := hc T₁ T₂ hT12 ⟨x, mem_inter.mpr ⟨hT1x, hT2x⟩⟩
  have hai1 : (ai A x).card = 1 := hax1
  obtain ⟨p₀, hp₀eq⟩ := card_eq_one.mp hai1
  have hp₀m : p₀ ∈ ai A x := hp₀eq ▸ mem_singleton_self p₀
  have hp₀A : p₀ ∈ A := (mem_filter.mp hp₀m).1
  have hxp₀ : x ∈ p₀.1 := (mem_filter.mp hp₀m).2
  obtain ⟨w₀, hw₀x, hp₀1⟩ := ends (pair2 (hA.1 p₀ hp₀A).1) hxp₀
  have hp₀A' : (({x, w₀} : B), p₀.2) ∈ A := by simpa [← hp₀1] using hp₀A
  set i₁ := c T₁; set i₂ := c T₂; set i₃ := p₀.2
  have hi3_ne1 : i₃ ≠ i₁ := by
    intro h; exact disjoint_left.mp ((hA.1 p₀ hp₀A).2 T₁ h.symm) hT1x hxp₀
  have hi3_ne2 : i₃ ≠ i₂ := by
    intro h; exact disjoint_left.mp ((hA.1 p₀ hp₀A).2 T₂ h.symm) hT2x hxp₀
  have husedx_eq : used c A x = {i₁, i₂, i₃} := by
    ext j; simp only [used, mem_union, mem_tc, mem_pc, mem_insert, mem_singleton]
    constructor
    · rintro (⟨T, hxT, rfl⟩ | ⟨q, hqA, hxq, rfl⟩)
      · have hTmem : T ∈ ({T₁, T₂} : Finset ↑(Triples M)) := htiEq ▸ mem_filter.mpr ⟨mem_attach _ _, hxT⟩
        rcases (show T = T₁ ∨ T = T₂ by simpa using hTmem) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hqmem : q ∈ ({p₀} : Assign) := hp₀eq ▸ mem_filter.mpr ⟨hqA, hxq⟩
        rw [show q = p₀ by simpa using hqmem]; exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨T₁, hT1x, rfl⟩
      · exact Or.inl ⟨T₂, hT2x, rfl⟩
      · exact Or.inr ⟨p₀, hp₀A, hxp₀, rfl⟩
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
  let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ Y).Nonempty)
  have hY : Y.card = 6 := by
    change (nb E x).card = 6; rw [nb_card hrem2]; exact hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW : W.card = 5 := by
    change ((univ : B) \ insert x Y).card = 5
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY]
  have hxW : x ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hfull (y : V) (hy : y ∈ Y) : used c A x ∪ used c A y = univ :=
    no_add hA hmin (mem_nb.mp hy)
  -- R.card ≤ 8 via pigeonhole_triple_not_size3 + csz_pos_of_no6
  have hR_le8 : R.card ≤ 8 := by
    have hsumR : R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
      rw [show R = ((univ : Finset I) \ used c A x).biUnion (cblk c) from by
        ext b; simp [R, cblk]]
      rw [card_biUnion (fun a _ b _ hab => by
        change Disjoint (cblk c a) (cblk c b)
        rw [disjoint_left]; intro T hTa hTb
        exact hab ((mem_filter.mp hTa).2.symm.trans (mem_filter.mp hTb).2))]
      rfl
    by_cases h1 : csz c i₁ = 1
    · have hle : ∀ j ∈ (univ : Finset I) \ used c A x, csz c j ≤ 2 := by
        intro j hj
        have hjx : j ∉ tc c x := fun h => (mem_sdiff.mp hj).2 (mem_union_left _ h)
        exact pigeonhole_triple_not_size3 hc hbal hT1x hT1c h1 hjx
      calc R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := hsumR
        _ ≤ ∑ _j ∈ (univ : Finset I) \ used c A x, 2 := sum_le_sum hle
        _ = ((univ : Finset I) \ used c A x).card * 2 := by simp
        _ = 8 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux3]
    · by_cases h2 : csz c i₂ = 1
      · have hle : ∀ j ∈ (univ : Finset I) \ used c A x, csz c j ≤ 2 := by
          intro j hj
          have hjx : j ∉ tc c x := fun h => (mem_sdiff.mp hj).2 (mem_union_left _ h)
          exact pigeonhole_triple_not_size3 hc hbal hT2x hT2c h2 hjx
        calc R.card = ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := hsumR
          _ ≤ ∑ _j ∈ (univ : Finset I) \ used c A x, 2 := sum_le_sum hle
          _ = ((univ : Finset I) \ used c A x).card * 2 := by simp
          _ = 8 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux3]
      · have hp1 := csz_pos_of_no6 hc hno6 i₁
        have hp2 := csz_pos_of_no6 hc hno6 i₂
        have hp3 := csz_pos_of_no6 hc hno6 i₃
        have htot : (Triples M).card = ∑ j : I, csz c j := by
          rw [← card_attach]
          have hun : (Triples M).attach = (univ : Finset I).biUnion (cblk c) := by
            ext b; simp [cblk]
          rw [hun, card_biUnion (fun a _ b _ hab => by
            change Disjoint (cblk c a) (cblk c b)
            rw [disjoint_left]; intro T hTa hTb
            exact hab ((mem_filter.mp hTa).2.symm.trans (mem_filter.mp hTb).2))]
          rfl
        have hsplit : ∑ j : I, csz c j =
            ∑ j ∈ used c A x, csz c j + ∑ j ∈ (univ : Finset I) \ used c A x, csz c j := by
          rw [← sum_sdiff (subset_univ (used c A x))]; ring
        have hu_sum : ∑ j ∈ used c A x, csz c j = csz c i₁ + csz c i₂ + csz c i₃ := by
          rw [husedx_eq, sum_insert (by simp [hcT12, hi3_ne1.symm]),
            sum_insert (by simp [hi3_ne2.symm]), sum_singleton]; ring
        have hlc := large_count hL hM
        omega
  -- Decompose W = {u₁, u₂, v₁, v₂, w₀}
  obtain ⟨u₁, u₂, hu12, hT1er⟩ := card_eq_two.mp (show (T₁.1.erase x).card = 2 by
    rw [card_erase_of_mem hT1x, hT1c])
  obtain ⟨v₁, v₂, hv12, hT2er⟩ := card_eq_two.mp (show (T₂.1.erase x).card = 2 by
    rw [card_erase_of_mem hT2x, hT2c])
  have hT1eq : T₁.1 = {x, u₁, u₂} := by
    rw [← insert_erase hT1x, hT1er]
  have hT2eq : T₂.1 = {x, v₁, v₂} := by
    rw [← insert_erase hT2x, hT2er]
  have hu1x : u₁ ≠ x := (mem_erase.mp (hT1er ▸ mem_insert_self u₁ {u₂})).1
  have hu2x : u₂ ≠ x := (mem_erase.mp (hT1er ▸ mem_insert_of_mem (mem_singleton_self u₂))).1
  have hv1x : v₁ ≠ x := (mem_erase.mp (hT2er ▸ mem_insert_self v₁ {v₂})).1
  have hv2x : v₂ ≠ x := (mem_erase.mp (hT2er ▸ mem_insert_of_mem (mem_singleton_self v₂))).1
  have hT12_inter : (T₁.1.erase x) ∩ (T₂.1.erase x) = ∅ := by
    ext w; simp only [mem_inter, mem_erase, notMem_empty, iff_false]
    rintro ⟨⟨hwx, hw1⟩, ⟨_, hw2⟩⟩
    have hlin := QuadFrame.linear hL T₁.1 (QuadCore.subset hM (mem_filter.mp T₁.2).1)
      T₂.1 (QuadCore.subset hM (mem_filter.mp T₂.2).1) (fun e => hT12 (Subtype.ext e))
    have hsub : ({x, w} : B) ⊆ T₁.1 ∩ T₂.1 := by
      intro a ha; rcases (show a = x ∨ a = w by simpa using ha) with rfl | rfl
      · exact mem_inter.mpr ⟨hT1x, hT2x⟩
      · exact mem_inter.mpr ⟨hw1, hw2⟩
    have hc := card_le_card hsub; rw [card_pair hwx.symm] at hc; omega
  have hw0_not_T1 : w₀ ∉ T₁.1 := fun hw =>
    lin_disj_pair_triple hL hM hw₀x.symm hT1x hw (hp₀1 ▸ (hA.1 p₀ hp₀A).1)
  have hw0_not_T2 : w₀ ∉ T₂.1 := fun hw =>
    lin_disj_pair_triple hL hM hw₀x.symm hT2x hw (hp₀1 ▸ (hA.1 p₀ hp₀A).1)
  have hu1W : u₁ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, hu1x, false_or]
    intro h; exact lin_disj_pair_triple hL hM hu1x.symm hT1x (by simp [hT1eq]) (mem_sdiff.mp (mem_nb.mp h)).1⟩
  have hu2W : u₂ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, hu2x, false_or]
    intro h; exact lin_disj_pair_triple hL hM hu2x.symm hT1x (by simp [hT1eq]) (mem_sdiff.mp (mem_nb.mp h)).1⟩
  have hv1W : v₁ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, hv1x, false_or]
    intro h; exact lin_disj_pair_triple hL hM hv1x.symm hT2x (by simp [hT2eq]) (mem_sdiff.mp (mem_nb.mp h)).1⟩
  have hv2W : v₂ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, hv2x, false_or]
    intro h; exact lin_disj_pair_triple hL hM hv2x.symm hT2x (by simp [hT2eq]) (mem_sdiff.mp (mem_nb.mp h)).1⟩
  have hw0W : w₀ ∈ W := mem_sdiff.mpr ⟨mem_univ _, by
    simp only [mem_insert, hw₀x, false_or]
    intro h; exact (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨_, hp₀A', rfl⟩)⟩
  have hWeq : W = {u₁, u₂, v₁, v₂, w₀} := by
    have hsub : ({u₁, u₂, v₁, v₂, w₀} : B) ⊆ W := by
      intro z hz; rcases (show z = u₁ ∨ z = u₂ ∨ z = v₁ ∨ z = v₂ ∨ z = w₀ by simpa using hz) with
        rfl | rfl | rfl | rfl | rfl <;> assumption
    have hdisj (a : V) (ha1 : a ∈ ({u₁, u₂} : B)) (ha2 : a ∈ ({v₁, v₂} : B)) : False :=
      notMem_empty a (hT12_inter ▸ mem_inter.mpr ⟨hT1er ▸ ha1, hT2er ▸ ha2⟩)
    have hcard5 : ({u₁, u₂, v₁, v₂, w₀} : B).card = 5 := by
      have hu1v1 : u₁ ≠ v₁ := fun e => hdisj u₁ (by simp) (by simp [e])
      have hu1v2 : u₁ ≠ v₂ := fun e => hdisj u₁ (by simp) (by simp [e])
      have hu2v1 : u₂ ≠ v₁ := fun e => hdisj u₂ (by simp) (by simp [e])
      have hu2v2 : u₂ ≠ v₂ := fun e => hdisj u₂ (by simp) (by simp [e])
      have hu1w : u₁ ≠ w₀ := fun e => hw0_not_T1 (by simp [hT1eq, ← e])
      have hu2w : u₂ ≠ w₀ := fun e => hw0_not_T1 (by simp [hT1eq, ← e])
      have hv1w : v₁ ≠ w₀ := fun e => hw0_not_T2 (by simp [hT2eq, ← e])
      have hv2w : v₂ ≠ w₀ := fun e => hw0_not_T2 (by simp [hT2eq, ← e])
      simp [card_insert_of_notMem, hu12, hv12, hu1v1, hu1v2, hu2v1, hu2v2, hu1w, hu2w, hv1w, hv2w]
    exact (eq_of_subset_of_card_le hsub (by rw [hW, hcard5])).symm
  -- P structure and |P| ≥ 5
  have hblock (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∈ W, p.1 = {y, z} ∧ 5 ≤ rdeg M A z ∧ 6 ≤ pd M z ∧ 1 ≤ ac A z ∧ ac A z ≤ 2 := by
    obtain ⟨hpA, hip, hne⟩ := mem_filter.mp hp
    exact p_endpoint_in_W_of_rdeg6 hL hM hd hc hA hmin hrx (by omega) hpA hip hne
  have hsumP : (∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card) = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        refine sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp hp, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by
        calc _ = ∑ _p ∈ P, 1 := by
              refine sum_congr rfl fun p hp => ?_
              obtain ⟨y, hy, z, hz, he, _⟩ := hblock p hp
              have hzY : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
              have eq : p.1 ∩ Y = {y} := by ext w; simp [he, hy, hzY]
              rw [eq, card_singleton]
          _ = P.card := by simp
  have hP_ge5 : 5 ≤ P.card := by
    have hmass := used_cover_mass_R hL hM x Y (by omega) hfull
    rw [hsumP, hux3, hY, show Nat.choose 6 2 = 15 by decide] at hmass
    change 48 ≤ 15 + 3 * R.card + 2 * P.card at hmass
    omega
  -- Z, pz, Z₂ setup
  let Z := P.biUnion (fun p => p.1 \ Y)
  let pz (z : V) : Assign := P.filter (fun p => z ∈ p.1)
  have hzW : Z ⊆ W := by
    intro z hz
    obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, _⟩ := hblock p hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    exact hzw ▸ hw
  have hzY {z : V} (hz : z ∈ Z) : z ∉ Y := fun h => (mem_sdiff.mp (hzW hz)).2 (mem_insert_of_mem h)
  have hpz_mem {p : Entry} (hp : p ∈ P) : ∃! z ∈ Z, z ∈ p.1 := by
    obtain ⟨y, hy, z, hz, he, _⟩ := hblock p hp
    have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
    have hzZ : z ∈ Z := mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨by simp [he], hzY'⟩⟩
    refine ⟨z, ⟨hzZ, by simp [he]⟩, fun w ⟨hwZ, hwp⟩ => ?_⟩
    rw [he] at hwp
    exact (show w = y ∨ w = z by simpa using hwp).resolve_left (fun e => hzY hwZ (e ▸ hy))
  have hpz_card_bounds (z : V) (hz : z ∈ Z) :
      1 ≤ (pz z).card ∧ (pz z).card ≤ ac A z ∧ ac A z ≤ 2 ∧ 5 ≤ rdeg M A z ∧ 6 ≤ pd M z := by
    obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, hrw, hdw, _, haw2⟩ := hblock p hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    subst hzw
    have hpos : 1 ≤ (pz z).card := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, by simp [he]⟩⟩
    have hsub : pz z ⊆ ai A z := fun q hq =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
    exact ⟨hpos, card_le_card hsub, haw2, hrw, hdw⟩
  have hpz_sum : P.card = ∑ z ∈ Z, (pz z).card := by
    have hun : P = Z.biUnion pz := by
      ext p; simp only [mem_biUnion, pz, mem_filter]
      constructor
      · intro hp; obtain ⟨z, ⟨hzZ, hzp⟩, _⟩ := hpz_mem hp; exact ⟨z, hzZ, hp, hzp⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    rw [hun, card_biUnion (fun a ha b hb hab => by
      change Disjoint (pz a) (pz b); rw [disjoint_left]; intro p hpa hpb
      obtain ⟨z, _, huniq⟩ := hpz_mem (mem_filter.mp hpa).1
      exact hab ((huniq a ⟨ha, (mem_filter.mp hpa).2⟩).trans (huniq b ⟨hb, (mem_filter.mp hpb).2⟩).symm))]
  have hkw0 : (pz w₀).card ≤ 1 := by
    by_cases hw : w₀ ∈ Z
    · have hsub : insert (({x, w₀} : B), i₃) (pz w₀) ⊆ ai A w₀ := by
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact mem_filter.mpr ⟨hp₀A', by simp⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
      have hnot : (({x, w₀} : B), i₃) ∉ pz w₀ := fun h =>
        (mem_filter.mp (mem_filter.mp h).1).2.1 (by simp [husedx_eq])
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hnot] at hle
      have := (hpz_card_bounds w₀ hw).2.2.1
      change (pz w₀).card + 1 ≤ ac A w₀ at hle; omega
    · have hemp : pz w₀ = ∅ := by
        ext p; simp only [pz, mem_filter, notMem_empty, iff_false, not_and]
        intro hp hw'
        have hwY : w₀ ∉ Y := fun h => (mem_sdiff.mp hw0W).2 (mem_insert_of_mem h)
        exact hw (mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨hw', hwY⟩⟩)
      rw [hemp, card_empty]; omega
  let Z₂ := Z.filter (fun z => (pz z).card = 2)
  have hP_eq_Z : P.card = Z.card + Z₂.card := by
    rw [hpz_sum]
    have hsplit : ∑ z ∈ Z, (pz z).card = ∑ z ∈ Z, (1 + if (pz z).card = 2 then 1 else 0) := by
      refine sum_congr rfl fun z hz => ?_
      have hb := hpz_card_bounds z hz
      split_ifs <;> omega
    rw [hsplit, sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_boole]
    simp [Z₂]
  -- Helper: any p ∈ pz z gives ({x, y} ∈ E, ({y, z}, p.2) ∈ A, p.2 ∉ used x)
  have hpz_info {z : V} {p : Entry} (hz : z ∈ Z) (hp : p ∈ pz z) :
      ∃ y ∈ Y, p.1 = {y, z} ∧ (({y, z} : B), p.2) ∈ A ∧ p.2 ∉ used c A x := by
    obtain ⟨hpP, hzp⟩ := mem_filter.mp hp
    obtain ⟨y, hy, w, hw, he, _⟩ := hblock p hpP
    have hzw : z = w := by
      rw [he] at hzp
      exact (show z = y ∨ z = w by simpa using hzp).resolve_left (fun e => hzY hz (e ▸ hy))
    subst hzw
    exact ⟨y, hy, he, by simpa [← he] using (mem_filter.mp hpP).1, (mem_filter.mp hpP).2.1⟩
  -- Key lemma: NO E-edge between Z₂ and Z
  have hZ2_no_edge {z z' : V} (hz : z ∈ Z₂) (hz' : z' ∈ Z) : ({z, z'} : B) ∉ E := by
    intro hzz
    have hzZ : z ∈ Z := (mem_filter.mp hz).1
    obtain ⟨p₁, p₂, hp12, hpzEq⟩ := card_eq_two.mp (mem_filter.mp hz).2
    have hp₁ : p₁ ∈ pz z := hpzEq ▸ mem_insert_self p₁ {p₂}
    have hp₂ : p₂ ∈ pz z := hpzEq ▸ mem_insert_of_mem (mem_singleton_self p₂)
    obtain ⟨y₁, hy₁, _, hp₁A, hc₁⟩ := hpz_info hzZ hp₁
    obtain ⟨y₂, hy₂, _, hp₂A, hc₂⟩ := hpz_info hzZ hp₂
    obtain ⟨q, hq⟩ := card_pos.mp (hpz_card_bounds z' hz').1
    obtain ⟨yq, hyq, _, hqA, hcq⟩ := hpz_info hz' hq
    have hrz := (hpz_card_bounds z hzZ).2.2.2.1
    have hrz' := (hpz_card_bounds z' hz').2.2.2.1
    have h1 := (z_edge_common_color hM hd hc hA hmin hrx hrz hrz'
      (mem_nb.mp hy₁) (mem_nb.mp hyq) hp₁A hqA hc₁ hcq hzz).1
    have h2 := (z_edge_common_color hM hd hc hA hmin hrx hrz hrz'
      (mem_nb.mp hy₂) (mem_nb.mp hyq) hp₂A hqA hc₂ hcq hzz).1
    have hcol : p₁.2 = p₂.2 := h1.trans h2.symm
    have hdisj := (hA.2 p₁ (mem_filter.mp (mem_filter.mp hp₁).1).1
      p₂ (mem_filter.mp (mem_filter.mp hp₂).1).1 hp12).2 hcol
    exact disjoint_left.mp hdisj (mem_filter.mp hp₁).2 (mem_filter.mp hp₂).2
  -- Properties of any z ∈ Z₂: Py z (2 Y-endpoints), all y ∈ (nb E z ∩ Y) ∪ Py z satisfy F(x) ∪ F(z) ⊆ used y
  have hZ2_props {z : V} (hz : z ∈ Z₂) :
      z ≠ w₀ ∧ ac A z = 2 ∧ rdeg M A z = 5 ∧ pd M z = 7 ∧ td M z ≤ 2 ∧
      (M.filter fun b => b.card = 4 ∧ z ∈ b).card = 0 ∧
      (∃ Py : B, Py ⊆ Y ∧ Disjoint Py (nb E z) ∧ Py.card = 2 ∧
        (∀ y ∈ Py, ({y, z} : B) ∈ Pairs M) ∧
        ∀ y ∈ (nb E z ∩ Y) ∪ Py,
          ((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A z) ⊆ used c A y) := by
    have hzZ : z ∈ Z := (mem_filter.mp hz).1
    have hcard2 : (pz z).card = 2 := (mem_filter.mp hz).2
    have hzw0 : z ≠ w₀ := fun e => by rw [e] at hcard2; omega
    have hb := hpz_card_bounds z hzZ
    have hrz6 := rdeg_le_six hL hM hd hc hA hmin z
    have hsp := residual_split hA z
    have hdz := hd z
    have hbq := d_bound_quad hM z
    have hac2 : ac A z = 2 := by omega
    have hrz5 : rdeg M A z = 5 := by omega
    have hpd7 : pd M z = 7 := by omega
    have htd2 : td M z ≤ 2 := by omega
    have hqd0 : (M.filter fun b => b.card = 4 ∧ z ∈ b).card = 0 := by
      by_contra hne
      have hpos : 1 ≤ (M.filter fun b => b.card = 4 ∧ z ∈ b).card := by omega
      have htd1 : 1 ≤ td M z := by
        obtain ⟨b, hb'⟩ := card_pos.mp hpos
        obtain ⟨hbM, hb4, hzb⟩ := mem_filter.mp hb'
        exact card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨hbM, by omega⟩, hzb⟩⟩
      -- if qd ≥ 1 then td = 1 and qd = 1, wait: 7 + 2*1 + 1 = 10 ≤ 11!
      -- Wait: if z ∈ T₁ or T₂ (which has size 3!), then z ALREADY has 1 size-3 triple!
      have hzT : z ∈ T₁.1 ∨ z ∈ T₂.1 := by
        have hzW' := hzW hzZ; rw [hWeq] at hzW'
        rcases (show z = u₁ ∨ z = u₂ ∨ z = v₁ ∨ z = v₂ ∨ z = w₀ by simpa using hzW') with
          rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inr (by simp [hT2eq])
        · exact Or.inr (by simp [hT2eq])
        · exact (hzw0 rfl).elim
      have htd2' : 2 ≤ td M z := by
        obtain ⟨Q, hQ⟩ := card_pos.mp hpos
        obtain ⟨hQM, hQ4, hzQ⟩ := mem_filter.mp hQ
        have hQT : Q ∈ (Triples M).filter (fun b => z ∈ b) :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨hQM, by omega⟩, hzQ⟩
        rcases hzT with h1 | h2
        · have hne' : Q ≠ T₁.1 := fun e => by rw [e, hT1c] at hQ4; omega
          have hsub : ({Q, T₁.1} : S) ⊆ (Triples M).filter (fun b => z ∈ b) := by
            intro b hb'; rcases (show b = Q ∨ b = T₁.1 by simpa using hb') with rfl | rfl
            · exact hQT
            · exact mem_filter.mpr ⟨T₁.2, h1⟩
          have hc' := card_le_card hsub; rw [card_pair hne'] at hc'; exact hc'
        · have hne' : Q ≠ T₂.1 := fun e => by rw [e, hT2c] at hQ4; omega
          have hsub : ({Q, T₂.1} : S) ⊆ (Triples M).filter (fun b => z ∈ b) := by
            intro b hb'; rcases (show b = Q ∨ b = T₂.1 by simpa using hb') with rfl | rfl
            · exact hQT
            · exact mem_filter.mpr ⟨T₂.2, h2⟩
          have hc' := card_le_card hsub; rw [card_pair hne'] at hc'; exact hc'
      omega
    obtain ⟨p₁, p₂, hp12, hpzEq⟩ := card_eq_two.mp hcard2
    have hp₁ : p₁ ∈ pz z := hpzEq ▸ mem_insert_self p₁ {p₂}
    have hp₂ : p₂ ∈ pz z := hpzEq ▸ mem_insert_of_mem (mem_singleton_self p₂)
    obtain ⟨y₁, hy₁, he₁, hp₁A, hc₁⟩ := hpz_info hzZ hp₁
    obtain ⟨y₂, hy₂, he₂, hp₂A, hc₂⟩ := hpz_info hzZ hp₂
    have hy12 : y₁ ≠ y₂ := fun e =>
      (hA.2 p₁ (mem_filter.mp (mem_filter.mp hp₁).1).1
        p₂ (mem_filter.mp (mem_filter.mp hp₂).1).1 hp12).1 (by rw [he₁, he₂, e])
    refine ⟨hzw0, hac2, hrz5, hpd7, htd2, hqd0, {y₁, y₂}, ?_, ?_, card_pair hy12, ?_, ?_⟩
    · intro y hy; rcases (show y = y₁ ∨ y = y₂ by simpa using hy) with rfl | rfl <;> assumption
    · rw [disjoint_left]; intro y hy hnb
      have hF := (mem_sdiff.mp (mem_nb.mp hnb)).2
      rcases (show y = y₁ ∨ y = y₂ by simpa using hy) with rfl | rfl
      · exact hF (mem_image.mpr ⟨({y, z}, p₁.2), hp₁A, pair_comm y z⟩)
      · exact hF (mem_image.mpr ⟨({y, z}, p₂.2), hp₂A, pair_comm y z⟩)
    · intro y hy; rcases (show y = y₁ ∨ y = y₂ by simpa using hy) with rfl | rfl
      · exact (hA.1 _ hp₁A).1
      · exact (hA.1 _ hp₂A).1
    · intro y hy i hi
      rcases mem_union.mp hy with hyE | hyP
      · obtain ⟨hyEz, hyY⟩ := mem_inter.mp hyE
        rcases mem_union.mp hi with hix | hiz
        · have hun := no_add hA hmin (mem_nb.mp hyY)
          have hm : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
          exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hix).2
        · have hun := no_add hA hmin (mem_nb.mp hyEz)
          have hm : i ∈ used c A z ∪ used c A y := by rw [hun]; exact mem_univ i
          exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hiz).2
      · rcases (show y = y₁ ∨ y = y₂ by simpa using hyP) with rfl | rfl
        · rcases mem_union.mp hi with hix | hiz
          · have hun := no_add hA hmin (mem_nb.mp hy₁)
            have hm : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
            exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hix).2
          · have hun := recolor_used_univ hA hmin (mem_nb.mp hy₁) hp₁A hc₁
            have hm : i ∈ used c A y ∪ used c A z := by rw [hun]; exact mem_univ i
            exact (mem_union.mp hm).resolve_right (mem_sdiff.mp hiz).2
        · rcases mem_union.mp hi with hix | hiz
          · have hun := no_add hA hmin (mem_nb.mp hy₂)
            have hm : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
            exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hix).2
          · have hun := recolor_used_univ hA hmin (mem_nb.mp hy₂) hp₂A hc₂
            have hm : i ∈ used c A y ∪ used c A z := by rw [hun]; exact mem_univ i
            exact (mem_union.mp hm).resolve_right (mem_sdiff.mp hiz).2
  -- Cross-edge identity and upper bound from used_cover_stats
  have hcross : ∑ z ∈ Z, (nb E z ∩ Y).card = ∑ y ∈ Y, (nb E y ∩ Z).card := by
    rw [sum_inter_incidence]
    refine sum_congr rfl fun y _ => ?_
    congr 1; ext z; simp only [mem_filter, mem_inter, mem_nb]
    rw [pair_comm z y, and_comm]
  have hcovR : 24 ≤ (∑ y ∈ Y, (R.filter (fun b => y ∈ b.1)).card) + P.card := by
    obtain ⟨_, _, hcov⟩ := used_cover_stats hL hM x Y hfull
    change (7 - (used c A x).card) * Y.card ≤ (∑ b ∈ R, (b.1 ∩ Y).card) +
      ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card at hcov
    rw [hsumP, hux3, hY, sum_inter_incidence] at hcov
    exact hcov
  have hR_le_td (y : V) : (R.filter (fun b => y ∈ b.1)).card ≤ td M y := by
    rw [← ti_card]
    exact card_le_card fun b hb => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩
  have hxZ : x ∉ Z := fun h => hxW (hzW h)
  -- Helper: bound e_E(Z, Y) using a set S ⊆ Y of vertices with (used c A y).card ≥ k
  have hcross_bound (S : B) (hSY : S ⊆ Y) (k : ℕ) (hk : 4 ≤ k)
      (hS : ∀ y ∈ S, k ≤ (used c A y).card) :
      (∑ z ∈ Z, (nb E z ∩ Y).card) + (k - 4) * S.card ≤ 12 + P.card := by
    rw [hcross]
    have hsum_le : ∑ y ∈ Y, ((nb E y ∩ Z).card + (R.filter (fun b => y ∈ b.1)).card) ≤
        ∑ y ∈ Y, (6 - if y ∈ S then (k - 4) else 0) := by
      refine sum_le_sum fun y hy => ?_
      have hdt := deg_E_add_td_le hM hc hA hxZ hy
      change (nb E y ∩ Z).card + td M y + (used c A y).card ≤ 10 at hdt
      have hr := hR_le_td y
      have h4 : 4 ≤ (used c A y).card := by
        have hsub : (univ : Finset I) \ used c A x ⊆ used c A y := by
          intro i hi
          have hun := hfull y hy
          have hm : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
          exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hi).2
        have hle := card_le_card hsub
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hux3] at hle
        exact hle
      split_ifs with hyS
      · have hky := hS y hyS; omega
      · omega
    rw [sum_add_distrib] at hsum_le
    have hrhs : ∑ y ∈ Y, (6 - if y ∈ S then (k - 4) else 0) + (k - 4) * S.card = 36 := by
      have hpt (y : V) : (6 - if y ∈ S then (k - 4) else 0) + (if y ∈ S then (k - 4) else 0) = 6 := by
        split_ifs with hyS
        · have := hS y hyS; have := card_le_univ (used c A y); rw [Fintype.card_fin] at this; omega
        · omega
      have hs := sum_congr rfl fun y (_ : y ∈ Y) => hpt y
      rw [sum_add_distrib, sum_const, smul_eq_mul, hY] at hs
      have hSsum : ∑ y ∈ Y, (if y ∈ S then (k - 4) else 0) = (k - 4) * S.card := by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hSY, sum_const, smul_eq_mul, mul_comm]
      rw [hSsum] at hs; exact hs
    omega
  -- Split by Z.card ≤ 5
  have hZle5 : Z.card ≤ 5 := by rw [← hW]; exact card_le_card hzW
  have hZ2_le : Z₂.card ≤ Z.card := card_le_card (filter_subset _ _)
  have hZge3 : 3 ≤ Z.card := by omega
  interval_cases hZc : Z.card
  · -- Case Z.card = 3: Z₂.card ≥ 2
    have hZ2_ge2 : 2 ≤ Z₂.card := by omega
    have hWZ2 : (W \ Z).card = 2 := by rw [card_sdiff_of_subset hzW, hW, hZc]
    have hZ_no_edge (z z' : V) (hz : z ∈ Z) (hz' : z' ∈ Z) : ({z, z'} : B) ∉ E := by
      by_cases h1 : z ∈ Z₂
      · exact hZ2_no_edge h1 hz'
      · by_cases h2 : z' ∈ Z₂
        · intro he; rw [pair_comm] at he; exact hZ2_no_edge h2 hz he
        · intro he
          have hne := mem_pair_ne (mem_sdiff.mp he).1
          have hsub : Z₂ ⊆ (Z.erase z).erase z' := fun w hw =>
            mem_erase.mpr ⟨fun e => h2 (e ▸ hw), mem_erase.mpr ⟨fun e => h1 (e ▸ hw), (mem_filter.mp hw).1⟩⟩
          have hc' := card_le_card hsub
          rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hz'⟩), card_erase_of_mem hz, hZc] at hc'
          omega
    have hdegY_ge3 (z : V) (hz : z ∈ Z) : 3 ≤ (nb E z ∩ Y).card := by
      have hsp := card_sdiff_add_card_inter (nb E z) Y
      rw [nb_card hrem2] at hsp
      have hsub : nb E z \ Y ⊆ W \ Z := by
        intro w hw; obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
        have hwx : w ≠ x := fun e => by
          subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY hz (mem_nb.mpr h)
        have hwZ : w ∉ Z := fun h => hZ_no_edge z w hz h (mem_nb.mp hwe)
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩, hwZ⟩
      have hle := card_le_card hsub; rw [hWZ2] at hle
      have hrz := (hpz_card_bounds z hz).2.2.2.1
      change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
      omega
    have he_ge9 : 9 ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
      calc 9 = ∑ _z ∈ Z, 3 := by rw [sum_const, smul_eq_mul, hZc]
        _ ≤ _ := sum_le_sum hdegY_ge3
    -- Every z ∈ Z₂ has td M z = 2, 2nd triple T' with c T' ∈ used c A x, AND W \ Z ⊆ nb E z!
    have hZ2_exact (z : V) (hz : z ∈ Z₂) :
        W \ Z ⊆ nb E z ∧
        ∃ T' : ↑(Triples M), z ∈ T'.1 ∧ T' ≠ T₁ ∧ T' ≠ T₂ ∧ T'.1.card = 3 ∧
          c T' ∈ used c A x ∧ (T'.1 ∩ Y).card = 1 := by
      have hzZ : z ∈ Z := (mem_filter.mp hz).1
      obtain ⟨hzw0, hac2, hrz5, hpd7, htd2, hqd0, Py, hPyY, hPyD, hPy2, hPyM, hPyUsed⟩ := hZ2_props hz
      have hS_sub : (nb E z ∩ Y) ∪ Py ⊆ Y := union_subset inter_subset_right hPyY
      have hS_disj : Disjoint (nb E z ∩ Y) Py :=
        disjoint_of_subset_left inter_subset_left hPyD.symm
      have hS_card : ((nb E z ∩ Y) ∪ Py).card = (nb E z ∩ Y).card + 2 := by
        rw [card_union_of_disjoint hS_disj, hPy2]
      have hS_ge5 : 5 ≤ ((nb E z ∩ Y) ∪ Py).card := by have := hdegY_ge3 z hzZ; omega
      have hne_6 : ¬ 6 ≤ (((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A z)).card := by
        intro h6
        have hcb := hcross_bound ((nb E z ∩ Y) ∪ Py) hS_sub 6 (by omega) (fun y hy =>
          h6.trans (card_le_card (hPyUsed y hy)))
        have hP6 : P.card ≤ 6 := by omega
        omega
      -- Therefore |used c A z ∩ used c A x| ≥ 2!
      have huz_inter : 2 ≤ (used c A z ∩ used c A x).card := by
        have hcompl := sdiff_union_sdiff_eq_sdiff_inter (used c A x) (used c A z)
        rw [hcompl, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hne_6
        omega
      -- Since both absorbed edges of z have colors in pz z (∉ used c A x), tc c z ∩ used c A x has size ≥ 2!
      have hpc_disj : Disjoint (pc A z) (used c A x) := by
        rw [disjoint_left]; intro i hi hix
        obtain ⟨q, hqA, hzq, rfl⟩ := mem_pc.mp hi
        have hq_sub : pz z ⊆ ai A z := fun a ha =>
          mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩
        have heq : pz z = ai A z := eq_of_subset_of_card_le hq_sub (by rw [(mem_filter.mp hz).2]; exact hac2.le)
        have hqpz : q ∈ pz z := heq ▸ mem_filter.mpr ⟨hqA, hzq⟩
        exact (mem_filter.mp (mem_filter.mp hqpz).1).2.1 hix
      have htc_inter : used c A z ∩ used c A x ⊆ tc c z ∩ used c A x := by
        intro i hi; obtain ⟨huz, hux⟩ := mem_inter.mp hi
        rcases mem_union.mp huz with ht | hp
        · exact mem_inter.mpr ⟨ht, hux⟩
        · exact (disjoint_left.mp hpc_disj hp hux).elim
      have htc_ge2 : 2 ≤ (tc c z ∩ used c A x).card := huz_inter.trans (card_le_card htc_inter)
      have htd_eq2 : td M z = 2 := by
        have hle := card_le_card (inter_subset_left : tc c z ∩ used c A x ⊆ tc c z)
        rw [tc_card hc] at hle; omega
      have htc_sub : tc c z ⊆ used c A x := by
        have hle : (tc c z).card ≤ (tc c z ∩ used c A x).card := by rw [tc_card hc]; omega
        have heq := eq_of_subset_of_card_le inter_subset_left hle
        rw [← heq]; exact inter_subset_right
      -- Extract the 2nd triple T' through z (distinct from T₁ and T₂)
      have hti_z2 : (ti (M := M) z).card = 2 := by rw [ti_card, htd_eq2]
      obtain ⟨U₁, U₂, hU12, hUeq⟩ := card_eq_two.mp hti_z2
      have hzT : z ∈ T₁.1 ∨ z ∈ T₂.1 := by
        have hzW' := hzW hzZ; rw [hWeq] at hzW'
        rcases (show z = u₁ ∨ z = u₂ ∨ z = v₁ ∨ z = v₂ ∨ z = w₀ by simpa using hzW') with
          rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inr (by simp [hT2eq])
        · exact Or.inr (by simp [hT2eq])
        · exact (hzw0 rfl).elim
      have hT'ex : ∃ T' : ↑(Triples M), z ∈ T'.1 ∧ T' ≠ T₁ ∧ T' ≠ T₂ := by
        have hU1m : U₁ ∈ ti (M := M) z := hUeq ▸ mem_insert_self U₁ {U₂}
        have hU2m : U₂ ∈ ti (M := M) z := hUeq ▸ mem_insert_of_mem (mem_singleton_self U₂)
        have hzU1 : z ∈ U₁.1 := (mem_filter.mp hU1m).2
        have hzU2 : z ∈ U₂.1 := (mem_filter.mp hU2m).2
        rcases hzT with hz1 | hz2
        · have hz2' : z ∉ T₂.1 := fun h => notMem_empty z (hT12_inter ▸ mem_inter.mpr
            ⟨mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), hz1⟩, mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), h⟩⟩)
          have hT1in : T₁ ∈ ({U₁, U₂} : Finset ↑(Triples M)) := hUeq ▸ mem_filter.mpr ⟨mem_attach _ _, hz1⟩
          rcases (show T₁ = U₁ ∨ T₁ = U₂ by simpa using hT1in) with rfl | rfl
          · exact ⟨U₂, hzU2, hU12.symm, fun e => hz2' (e ▸ hzU2)⟩
          · exact ⟨U₁, hzU1, hU12, fun e => hz2' (e ▸ hzU1)⟩
        · have hz1' : z ∉ T₁.1 := fun h => notMem_empty z (hT12_inter ▸ mem_inter.mpr
            ⟨mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), h⟩, mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), hz2⟩⟩)
          have hT2in : T₂ ∈ ({U₁, U₂} : Finset ↑(Triples M)) := hUeq ▸ mem_filter.mpr ⟨mem_attach _ _, hz2⟩
          rcases (show T₂ = U₁ ∨ T₂ = U₂ by simpa using hT2in) with rfl | rfl
          · exact ⟨U₂, hzU2, fun e => hz1' (e ▸ hzU2), hU12.symm⟩
          · exact ⟨U₁, hzU1, fun e => hz1' (e ▸ hzU1), hU12⟩
      obtain ⟨T', hzT', hT'1, hT'2⟩ := hT'ex
      have hT'3 : T'.1.card = 3 := by
        have h3 : 3 ≤ T'.1.card := (mem_filter.mp T'.2).2
        have h4 : T'.1.card ≤ 4 := QuadFrame.maxSize hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
        have hne4 : T'.1.card ≠ 4 := fun h4' => by
          have hpos : 0 < (M.filter fun b => b.card = 4 ∧ z ∈ b).card :=
            card_pos.mpr ⟨T'.1, mem_filter.mpr ⟨(mem_filter.mp T'.2).1, h4', hzT'⟩⟩
          omega
        omega
      have hcT' : c T' ∈ used c A x := htc_sub (mem_tc.mpr ⟨T', hzT', rfl⟩)
      -- T' is disjoint from (nb E z ∩ Y) ∪ Py!
      have hT'disjS : Disjoint T'.1 ((nb E z ∩ Y) ∪ Py) := by
        rw [disjoint_left]; intro y hyT hyS
        have hyz : y ≠ z := fun e => by
          subst e
          rcases mem_union.mp hyS with h | h
          · exact hzY hzZ (mem_inter.mp h).2
          · exact hzY hzZ (hPyY h)
        rcases mem_union.mp hyS with hyE | hyP
        · exact lin_disj_pair_triple hL hM hyz.symm hzT' hyT (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hyE).1)).1
        · exact lin_disj_pair_triple hL hM hyz hyT hzT' (hPyM y hyP)
      have hT'Y_le1 : (T'.1 ∩ Y).card ≤ 1 := by
        have hsub : T'.1 ∩ Y ⊆ Y \ ((nb E z ∩ Y) ∪ Py) := fun y hy =>
          mem_sdiff.mpr ⟨(mem_inter.mp hy).2, disjoint_left.mp hT'disjS (mem_inter.mp hy).1⟩
        have hle := card_le_card hsub
        rw [card_sdiff_of_subset hS_sub, hY] at hle; omega
      -- T'.1 ∩ Y cannot be empty!
      have hT'Y_pos : 1 ≤ (T'.1 ∩ Y).card := by
        by_contra h0
        have hT'Y0 : T'.1 ∩ Y = ∅ := card_eq_zero.mp (by omega)
        have hxT' : x ∉ T'.1 := by
          intro hx'
          have hmem : T' ∈ ({T₁, T₂} : Finset ↑(Triples M)) := htiEq ▸ mem_filter.mpr ⟨mem_attach _ _, hx'⟩
          rcases (show T' = T₁ ∨ T' = T₂ by simpa using hmem) with rfl | rfl
          · exact hT'1 rfl
          · exact hT'2 rfl
        have hT'er_sub : T'.1.erase z ⊆ W := by
          intro w hw; obtain ⟨hwz, hwT'⟩ := mem_erase.mp hw
          refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
          simp only [mem_insert, not_or]
          exact ⟨fun e => hxT' (e ▸ hwT'), fun hy => notMem_empty w (hT'Y0 ▸ mem_inter.mpr ⟨hwT', hy⟩)⟩
        have hT'er_card : (T'.1.erase z).card = 2 := by rw [card_erase_of_mem hzT', hT'3]
        -- Case split on z ∈ T₁ vs z ∈ T₂
        rcases hzT with hz1 | hz2
        · have hcT'_ne1 : c T' ≠ i₁ := hc T' T₁ hT'1 ⟨z, mem_inter.mpr ⟨hzT', hz1⟩⟩
          have hT'disj1 : Disjoint (T'.1.erase z) (T₁.1) := by
            rw [disjoint_left]; intro w hw1 hw2
            have hlin := QuadFrame.linear hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
              T₁.1 (QuadCore.subset hM (mem_filter.mp T₁.2).1) (fun e => hT'1 (Subtype.ext e))
            have hsub : ({z, w} : B) ⊆ T'.1 ∩ T₁.1 := by
              intro a ha; rcases (show a = z ∨ a = w by simpa using ha) with rfl | rfl
              · exact mem_inter.mpr ⟨hzT', hz1⟩
              · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, hw2⟩
            have hc' := card_le_card hsub; rw [card_pair (mem_erase.mp hw1).1.symm] at hc'; omega
          have hsub3 : T'.1.erase z ⊆ {v₁, v₂, w₀} := by
            intro w hw
            have hwW := hT'er_sub hw; rw [hWeq] at hwW
            rcases (show w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂ ∨ w = w₀ by simpa using hwW) with
              rfl | rfl | rfl | rfl | rfl
            · exact (disjoint_left.mp hT'disj1 hw (by simp [hT1eq])).elim
            · exact (disjoint_left.mp hT'disj1 hw (by simp [hT1eq])).elim
            · simp
            · simp
            · simp
          rcases (show c T' = i₂ ∨ c T' = i₃ by rw [husedx_eq] at hcT'; simp [hcT'_ne1] at hcT'; exact hcT') with h2 | h3
          · have hT'disj2 : Disjoint T'.1 T₂.1 := by
              rw [disjoint_left]; intro w hw1 hw2; exact hc T' T₂ hT'2 ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩ h2
            have hsub1 : T'.1.erase z ⊆ {w₀} := by
              intro w hw
              rcases (show w = v₁ ∨ w = v₂ ∨ w = w₀ by simpa using hsub3 hw) with rfl | rfl | rfl
              · exact (disjoint_left.mp hT'disj2 (mem_erase.mp hw).2 (by simp [hT2eq])).elim
              · exact (disjoint_left.mp hT'disj2 (mem_erase.mp hw).2 (by simp [hT2eq])).elim
              · simp
            have := card_le_card hsub1; rw [hT'er_card, card_singleton] at this; omega
          · have hT'disj3 : w₀ ∉ T'.1 := fun hw => disjoint_left.mp ((hA.1 _ hp₀A').2 T' h3) hw (by simp)
            have hsub2 : T'.1.erase z ⊆ {v₁, v₂} := by
              intro w hw
              rcases (show w = v₁ ∨ w = v₂ ∨ w = w₀ by simpa using hsub3 hw) with rfl | rfl | rfl
              · simp
              · simp
              · exact (hT'disj3 (mem_erase.mp hw).2).elim
            have hlin := QuadFrame.linear hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
              T₂.1 (QuadCore.subset hM (mem_filter.mp T₂.2).1) (fun e => hT'2 (Subtype.ext e))
            have hsubI : T'.1.erase z ⊆ T'.1 ∩ T₂.1 := fun w hw =>
              mem_inter.mpr ⟨(mem_erase.mp hw).2, by
                rcases (show w = v₁ ∨ w = v₂ by simpa using hsub2 hw) with rfl | rfl <;> simp [hT2eq]⟩
            have := card_le_card hsubI; rw [hT'er_card] at this; omega
        · have hcT'_ne2 : c T' ≠ i₂ := hc T' T₂ hT'2 ⟨z, mem_inter.mpr ⟨hzT', hz2⟩⟩
          have hT'disj2 : Disjoint (T'.1.erase z) (T₂.1) := by
            rw [disjoint_left]; intro w hw1 hw2
            have hlin := QuadFrame.linear hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
              T₂.1 (QuadCore.subset hM (mem_filter.mp T₂.2).1) (fun e => hT'2 (Subtype.ext e))
            have hsub : ({z, w} : B) ⊆ T'.1 ∩ T₂.1 := by
              intro a ha; rcases (show a = z ∨ a = w by simpa using ha) with rfl | rfl
              · exact mem_inter.mpr ⟨hzT', hz2⟩
              · exact mem_inter.mpr ⟨(mem_erase.mp hw1).2, hw2⟩
            have hc' := card_le_card hsub; rw [card_pair (mem_erase.mp hw1).1.symm] at hc'; omega
          have hsub3 : T'.1.erase z ⊆ {u₁, u₂, w₀} := by
            intro w hw
            have hwW := hT'er_sub hw; rw [hWeq] at hwW
            rcases (show w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂ ∨ w = w₀ by simpa using hwW) with
              rfl | rfl | rfl | rfl | rfl
            · simp
            · simp
            · exact (disjoint_left.mp hT'disj2 hw (by simp [hT2eq])).elim
            · exact (disjoint_left.mp hT'disj2 hw (by simp [hT2eq])).elim
            · simp
          rcases (show c T' = i₁ ∨ c T' = i₃ by rw [husedx_eq] at hcT'; simp [hcT'_ne2] at hcT'; exact hcT') with h1 | h3
          · have hT'disj1 : Disjoint T'.1 T₁.1 := by
              rw [disjoint_left]; intro w hw1 hw2; exact hc T' T₁ hT'1 ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩ h1
            have hsub1 : T'.1.erase z ⊆ {w₀} := by
              intro w hw
              rcases (show w = u₁ ∨ w = u₂ ∨ w = w₀ by simpa using hsub3 hw) with rfl | rfl | rfl
              · exact (disjoint_left.mp hT'disj1 (mem_erase.mp hw).2 (by simp [hT1eq])).elim
              · exact (disjoint_left.mp hT'disj1 (mem_erase.mp hw).2 (by simp [hT1eq])).elim
              · simp
            have := card_le_card hsub1; rw [hT'er_card, card_singleton] at this; omega
          · have hT'disj3 : w₀ ∉ T'.1 := fun hw => disjoint_left.mp ((hA.1 _ hp₀A').2 T' h3) hw (by simp)
            have hsub2 : T'.1.erase z ⊆ {u₁, u₂} := by
              intro w hw
              rcases (show w = u₁ ∨ w = u₂ ∨ w = w₀ by simpa using hsub3 hw) with rfl | rfl | rfl
              · simp
              · simp
              · exact (hT'disj3 (mem_erase.mp hw).2).elim
            have hlin := QuadFrame.linear hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
              T₁.1 (QuadCore.subset hM (mem_filter.mp T₁.2).1) (fun e => hT'1 (Subtype.ext e))
            have hsubI : T'.1.erase z ⊆ T'.1 ∩ T₁.1 := fun w hw =>
              mem_inter.mpr ⟨(mem_erase.mp hw).2, by
                rcases (show w = u₁ ∨ w = u₂ by simpa using hsub2 hw) with rfl | rfl <;> simp [hT1eq]⟩
            have := card_le_card hsubI; rw [hT'er_card] at this; omega
      -- Since (T'.1 ∩ Y).card = 1, ((nb E z ∩ Y) ∪ Py).card ≤ 5, so (nb E z ∩ Y).card = 3, forcing W \ Z ⊆ nb E z!
      have hT'Y1 : (T'.1 ∩ Y).card = 1 := by omega
      have hdegY3 : (nb E z ∩ Y).card = 3 := by
        have hsub : T'.1 ∩ Y ⊆ Y \ ((nb E z ∩ Y) ∪ Py) := fun y hy =>
          mem_sdiff.mpr ⟨(mem_inter.mp hy).2, disjoint_left.mp hT'disjS (mem_inter.mp hy).1⟩
        have hle := card_le_card hsub; rw [card_sdiff_of_subset hS_sub, hY, hT'Y1, hS_card] at hle
        have := hdegY_ge3 z hzZ; omega
      have hWZ_sub : W \ Z ⊆ nb E z := by
        have hsub : nb E z \ Y ⊆ W \ Z := by
          intro w hw; obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
          have hwx : w ≠ x := fun e => by
            subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY hzZ (mem_nb.mpr h)
          have hwZ : w ∉ Z := fun h => hZ_no_edge z w hzZ h (mem_nb.mp hwe)
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩, hwZ⟩
        have hsp := card_sdiff_add_card_inter (nb E z) Y
        rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
        have heq := eq_of_subset_of_card_le hsub (by rw [hWZ2]; omega)
        exact heq ▸ sdiff_subset
      exact ⟨hWZ_sub, T', hzT', hT'1, hT'2, hT'3, hcT', hT'Y1⟩
    -- Finish Z.card = 3! Every z ∈ Z₂ puts its twin in Z; hence Z₂ ⊆ T₁ or Z₂ ⊆ T₂
    have hZ2_twin {z : V} (hz : z ∈ Z₂) :
        (z ∈ T₁.1 → u₁ ∈ Z ∧ u₂ ∈ Z) ∧ (z ∈ T₂.1 → v₁ ∈ Z ∧ v₂ ∈ Z) := by
      have hWZ_sub := (hZ2_exact z hz).1
      have hno (a : V) (haW : a ∈ W) (hnoE : ({z, a} : B) ∉ E) : a ∈ Z := by
        by_contra haZ
        exact hnoE (mem_nb.mp (hWZ_sub (mem_sdiff.mpr ⟨haW, haZ⟩)))
      constructor
      · intro hz1
        refine ⟨hno u₁ hu1W fun he => ?_, hno u₂ hu2W fun he => ?_⟩
        · exact lin_disj_pair_triple hL hM (mem_pair_ne (mem_sdiff.mp he).1) hz1 (by simp [hT1eq]) (mem_sdiff.mp he).1
        · exact lin_disj_pair_triple hL hM (mem_pair_ne (mem_sdiff.mp he).1) hz1 (by simp [hT1eq]) (mem_sdiff.mp he).1
      · intro hz2
        refine ⟨hno v₁ hv1W fun he => ?_, hno v₂ hv2W fun he => ?_⟩
        · exact lin_disj_pair_triple hL hM (mem_pair_ne (mem_sdiff.mp he).1) hz2 (by simp [hT2eq]) (mem_sdiff.mp he).1
        · exact lin_disj_pair_triple hL hM (mem_pair_ne (mem_sdiff.mp he).1) hz2 (by simp [hT2eq]) (mem_sdiff.mp he).1
    have hZ2_sub_T : (Z₂ ⊆ {u₁, u₂}) ∨ (Z₂ ⊆ {v₁, v₂}) := by
      by_contra hnot
      rw [not_or, not_subset, not_subset] at hnot
      obtain ⟨⟨a, ha, ha_not⟩, ⟨b, hb, hb_not⟩⟩ := hnot
      have haW := hzW (mem_filter.mp ha).1; rw [hWeq] at haW
      have hbW := hzW (mem_filter.mp hb).1; rw [hWeq] at hbW
      have ha2 : a ∈ T₂.1 := by
        have haw0 := (hZ2_props ha).1
        rcases (show a = u₁ ∨ a = u₂ ∨ a = v₁ ∨ a = v₂ ∨ a = w₀ by simpa using haW) with
          rfl | rfl | rfl | rfl | rfl
        · exact (ha_not (by simp)).elim
        · exact (ha_not (by simp)).elim
        · simp [hT2eq]
        · simp [hT2eq]
        · exact (haw0 rfl).elim
      have hb1 : b ∈ T₁.1 := by
        have hbw0 := (hZ2_props hb).1
        rcases (show b = u₁ ∨ b = u₂ ∨ b = v₁ ∨ b = v₂ ∨ b = w₀ by simpa using hbW) with
          rfl | rfl | rfl | rfl | rfl
        · simp [hT1eq]
        · simp [hT1eq]
        · exact (hb_not (by simp)).elim
        · exact (hb_not (by simp)).elim
        · exact (hbw0 rfl).elim
      obtain ⟨hu1Z, hu2Z⟩ := (hZ2_twin hb).1 hb1
      obtain ⟨hv1Z, hv2Z⟩ := (hZ2_twin ha).2 ha2
      have hsub4 : ({u₁, u₂, v₁, v₂} : B) ⊆ Z := by
        intro w hw; rcases (show w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂ by simpa using hw) with
          rfl | rfl | rfl | rfl <;> assumption
      have hdisj (w : V) (h1 : w ∈ ({u₁, u₂} : B)) (h2 : w ∈ ({v₁, v₂} : B)) : False :=
        notMem_empty w (hT12_inter ▸ mem_inter.mpr ⟨hT1er ▸ h1, hT2er ▸ h2⟩)
      have hc4 : ({u₁, u₂, v₁, v₂} : B).card = 4 := by
        have hu1v1 : u₁ ≠ v₁ := fun e => hdisj u₁ (by simp) (by simp [e])
        have hu1v2 : u₁ ≠ v₂ := fun e => hdisj u₁ (by simp) (by simp [e])
        have hu2v1 : u₂ ≠ v₁ := fun e => hdisj u₂ (by simp) (by simp [e])
        have hu2v2 : u₂ ≠ v₂ := fun e => hdisj u₂ (by simp) (by simp [e])
        simp [card_insert_of_notMem, hu12, hv12, hu1v1, hu1v2, hu2v1, hu2v2]
      have := card_le_card hsub4; omega
    -- Symmetric helper: if {a₁, a₂} = Z₂ inside T_a, both T'(a₁), T'(a₂) contain the 3rd point z₃ ∈ Z!
    have hkill_pair (a₁ a₂ : V) (Ta Tb : ↑(Triples M)) (ha12 : a₁ ≠ a₂)
        (hTa_eq : Ta.1 = {x, a₁, a₂}) (hTa_ne_Tb : Ta ≠ Tb)
        (hTa_or : (Ta = T₁ ∧ Tb = T₂) ∨ (Ta = T₂ ∧ Tb = T₁))
        (ha1Z2 : a₁ ∈ Z₂) (ha2Z2 : a₂ ∈ Z₂) : False := by
      have ha1Z : a₁ ∈ Z := (mem_filter.mp ha1Z2).1
      have ha2Z : a₂ ∈ Z := (mem_filter.mp ha2Z2).1
      obtain ⟨z₃, hz3eq⟩ := card_eq_one.mp (show ((Z.erase a₁).erase a₂).card = 1 by
        rw [card_erase_of_mem (mem_erase.mpr ⟨ha12.symm, ha2Z⟩), card_erase_of_mem ha1Z, hZc])
      have hz3_mem : z₃ ∈ (Z.erase a₁).erase a₂ := hz3eq ▸ mem_singleton_self z₃
      have hz3a2 : z₃ ≠ a₂ := (mem_erase.mp hz3_mem).1
      have hz3a1 : z₃ ≠ a₁ := (mem_erase.mp (mem_erase.mp hz3_mem).2).1
      have hz3Z : z₃ ∈ Z := (mem_erase.mp (mem_erase.mp hz3_mem).2).2
      have hZeq3 : Z = {a₁, a₂, z₃} := by
        have hsub : ({a₁, a₂, z₃} : B) ⊆ Z := by
          intro w hw; rcases (show w = a₁ ∨ w = a₂ ∨ w = z₃ by simpa using hw) with rfl | rfl | rfl <;> assumption
        have hc3 : ({a₁, a₂, z₃} : B).card = 3 := by
          simp [card_insert_of_notMem, ha12, hz3a1.symm, hz3a2.symm]
        exact (eq_of_subset_of_card_le hsub (by rw [hZc, hc3])).symm
      obtain ⟨hWZ1, U₁, ha1U1, hU1_1, hU1_2, hU1_3, hcU1, hU1_Y⟩ := hZ2_exact a₁ ha1Z2
      obtain ⟨hWZ2, U₂, ha2U2, hU2_1, hU2_2, hU2_3, hcU2, hU2_Y⟩ := hZ2_exact a₂ ha2Z2
      have hz3_in (a : V) (haTa : a ∈ Ta.1) (U : ↑(Triples M)) (haU : a ∈ U.1)
          (hU1 : U ≠ T₁) (hU2 : U ≠ T₂) (hU3 : U.1.card = 3) (hUY : (U.1 ∩ Y).card = 1)
          (hWZ : W \ Z ⊆ nb E a) : z₃ ∈ U.1 := by
        have hUTa : U ≠ Ta := by rcases hTa_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
        have hS_card : ((U.1 \ {a}) \ (U.1 ∩ Y)).card = 1 := by
          have hsub : U.1 ∩ Y ⊆ U.1 \ {a} := fun w hw =>
            mem_sdiff.mpr ⟨(mem_inter.mp hw).1, by
              simp only [mem_singleton]; intro e; subst e
              have hwZ : w ∈ Z := by
                rcases (show w = x ∨ w = a₁ ∨ w = a₂ by simpa [hTa_eq] using haTa) with rfl | rfl | rfl
                · exact (hxY (mem_inter.mp hw).2).elim
                · exact ha1Z
                · exact ha2Z
              exact hzY hwZ (mem_inter.mp hw).2⟩
          rw [card_sdiff_of_subset hsub, card_sdiff_of_subset (singleton_subset_iff.mpr haU),
            hU3, card_singleton, hUY]
        obtain ⟨w, hweq⟩ := card_eq_one.mp hS_card
        have hw_mem : w ∈ (U.1 \ {a}) \ (U.1 ∩ Y) := hweq ▸ mem_singleton_self w
        have hwU : w ∈ U.1 := (mem_sdiff.mp (mem_sdiff.mp hw_mem).1).1
        have hwa : w ≠ a := by simpa using (mem_sdiff.mp (mem_sdiff.mp hw_mem).1).2
        have hwY : w ∉ Y := fun hy => (mem_sdiff.mp hw_mem).2 (mem_inter.mpr ⟨hwU, hy⟩)
        have hwx : w ≠ x := fun e => by
          subst e
          have hmem : U ∈ ({T₁, T₂} : Finset ↑(Triples M)) := htiEq ▸ mem_filter.mpr ⟨mem_attach _ _, hwU⟩
          rcases (show U = T₁ ∨ U = T₂ by simpa using hmem) with rfl | rfl
          · exact hU1 rfl
          · exact hU2 rfl
        have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
        have hwZ : w ∈ Z := by
          by_contra hwZ'
          exact lin_disj_pair_triple hL hM hwa.symm haU hwU
            (mem_sdiff.mp (mem_nb.mp (hWZ (mem_sdiff.mpr ⟨hwW, hwZ'⟩)))).1
        have hw_not_Ta : w ∉ Ta.1 := fun hwTa => by
          have hlin := QuadFrame.linear hL U.1 (QuadCore.subset hM (mem_filter.mp U.2).1)
            Ta.1 (QuadCore.subset hM (mem_filter.mp Ta.2).1) (fun e => hUTa (Subtype.ext e))
          have hsub : ({a, w} : B) ⊆ U.1 ∩ Ta.1 := by
            intro b hb; rcases (show b = a ∨ b = w by simpa using hb) with rfl | rfl
            · exact mem_inter.mpr ⟨haU, haTa⟩
            · exact mem_inter.mpr ⟨hwU, hwTa⟩
          have := card_le_card hsub; rw [card_pair hwa.symm] at this; omega
        rw [hZeq3] at hwZ
        rcases (show w = a₁ ∨ w = a₂ ∨ w = z₃ by simpa using hwZ) with rfl | rfl | rfl
        · exact (hw_not_Ta (by simp [hTa_eq])).elim
        · exact (hw_not_Ta (by simp [hTa_eq])).elim
        · exact hwU
      have hz3U1 : z₃ ∈ U₁.1 := hz3_in a₁ (by simp [hTa_eq]) U₁ ha1U1 hU1_1 hU1_2 hU1_3 hU1_Y hWZ1
      have hz3U2 : z₃ ∈ U₂.1 := hz3_in a₂ (by simp [hTa_eq]) U₂ ha2U2 hU2_1 hU2_2 hU2_3 hU2_Y hWZ2
      have hU12_ne : U₁ ≠ U₂ := by
        intro heq; subst heq
        have hU1Ta : U₁ ≠ Ta := by rcases hTa_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
        have hlin := QuadFrame.linear hL U₁.1 (QuadCore.subset hM (mem_filter.mp U₁.2).1)
          Ta.1 (QuadCore.subset hM (mem_filter.mp Ta.2).1) (fun e => hU1Ta (Subtype.ext e))
        have hsub : ({a₁, a₂} : B) ⊆ U₁.1 ∩ Ta.1 := by
          intro b hb; rcases (show b = a₁ ∨ b = a₂ by simpa using hb) with rfl | rfl
          · exact mem_inter.mpr ⟨ha1U1, by simp [hTa_eq]⟩
          · exact mem_inter.mpr ⟨ha2U2, by simp [hTa_eq]⟩
        have := card_le_card hsub; rw [card_pair ha12] at this; omega
      have hcU12 : c U₁ ≠ c U₂ := hc U₁ U₂ hU12_ne ⟨z₃, mem_inter.mpr ⟨hz3U1, hz3U2⟩⟩
      have hcU1_ne : c U₁ ≠ c Ta := hc U₁ Ta (by rcases hTa_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption)
        ⟨a₁, mem_inter.mpr ⟨ha1U1, by simp [hTa_eq]⟩⟩
      have hcU2_ne : c U₂ ≠ c Ta := hc U₂ Ta (by rcases hTa_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption)
        ⟨a₂, mem_inter.mpr ⟨ha2U2, by simp [hTa_eq]⟩⟩
      have hU_in_2 (U : ↑(Triples M)) (hUx : c U ∈ used c A x) (hUn : c U ≠ c Ta) :
          c U = c Tb ∨ c U = i₃ := by
        rw [husedx_eq] at hUx
        rcases (show c U = i₁ ∨ c U = i₂ ∨ c U = i₃ by simpa using hUx) with h | h | h
        · rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hUn h).elim
          · exact Or.inl h
        · rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl h
          · exact (hUn h).elim
        · exact Or.inr h
      have hboth : (c U₁ = c Tb ∧ c U₂ = i₃) ∨ (c U₁ = i₃ ∧ c U₂ = c Tb) := by
        rcases hU_in_2 U₁ hcU1 hcU1_ne with h1 | h1 <;>
        rcases hU_in_2 U₂ hcU2 hcU2_ne with h2 | h2
        · exact (hcU12 (h1.trans h2.symm)).elim
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact (hcU12 (h1.trans h2.symm)).elim
      have hz3_case : z₃ ∈ Tb.1 ∨ z₃ = w₀ := by
        have hz3W := hzW hz3Z; rw [hWeq] at hz3W
        rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases (show z₃ = u₁ ∨ z₃ = u₂ ∨ z₃ = v₁ ∨ z₃ = v₂ ∨ z₃ = w₀ by simpa using hz3W) with
            h | h | h | h | h
          · have : z₃ ∈ ({x, a₁, a₂} : B) := by rw [← hTa_eq, h]; simp [hT1eq]
            have hz3x : z₃ ≠ x := h ▸ hu1x
            simp [hz3x, hz3a1, hz3a2] at this
          · have : z₃ ∈ ({x, a₁, a₂} : B) := by rw [← hTa_eq, h]; simp [hT1eq]
            have hz3x : z₃ ≠ x := h ▸ hu2x
            simp [hz3x, hz3a1, hz3a2] at this
          · exact Or.inl (by rw [h]; simp [hT2eq])
          · exact Or.inl (by rw [h]; simp [hT2eq])
          · exact Or.inr h
        · rcases (show z₃ = u₁ ∨ z₃ = u₂ ∨ z₃ = v₁ ∨ z₃ = v₂ ∨ z₃ = w₀ by simpa using hz3W) with
            h | h | h | h | h
          · exact Or.inl (by rw [h]; simp [hT1eq])
          · exact Or.inl (by rw [h]; simp [hT1eq])
          · have : z₃ ∈ ({x, a₁, a₂} : B) := by rw [← hTa_eq, h]; simp [hT2eq]
            have hz3x : z₃ ≠ x := h ▸ hv1x
            simp [hz3x, hz3a1, hz3a2] at this
          · have : z₃ ∈ ({x, a₁, a₂} : B) := by rw [← hTa_eq, h]; simp [hT2eq]
            have hz3x : z₃ ≠ x := h ▸ hv2x
            simp [hz3x, hz3a1, hz3a2] at this
          · exact Or.inr h
      have hU1_ne_Tb : U₁ ≠ Tb := by rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hU2_ne_Tb : U₂ ≠ Tb := by rcases hTa_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      rcases hz3_case with hz3Tb | rfl
      · rcases hboth with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hc U₁ Tb hU1_ne_Tb ⟨z₃, mem_inter.mpr ⟨hz3U1, hz3Tb⟩⟩ h1
        · exact hc U₂ Tb hU2_ne_Tb ⟨z₃, mem_inter.mpr ⟨hz3U2, hz3Tb⟩⟩ h2
      · rcases hboth with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact disjoint_left.mp ((hA.1 _ hp₀A').2 U₂ h2) hz3U2 (by simp)
        · exact disjoint_left.mp ((hA.1 _ hp₀A').2 U₁ h1) hz3U1 (by simp)
    rcases hZ2_sub_T with hsub1 | hsub2
    · have heq : Z₂ = {u₁, u₂} := eq_of_subset_of_card_le hsub1 (by rw [card_pair hu12]; omega)
      exact hkill_pair u₁ u₂ T₁ T₂ hu12 hT1eq hT12 (Or.inl ⟨rfl, rfl⟩)
        (heq ▸ by simp) (heq ▸ by simp)
    · have heq : Z₂ = {v₁, v₂} := eq_of_subset_of_card_le hsub2 (by rw [card_pair hv12]; omega)
      exact hkill_pair v₁ v₂ T₂ T₁ hv12 hT2eq hT12.symm (Or.inr ⟨rfl, rfl⟩)
        (heq ▸ by simp) (heq ▸ by simp)
  · -- Case Z.card = 4: Z₂.card ≥ 1
    have hZ2_pos : 1 ≤ Z₂.card := by omega
    have hWZ1 : (W \ Z).card = 1 := by rw [card_sdiff_of_subset hzW, hW, hZc]
    obtain ⟨wstar, hwstar_eq⟩ := card_eq_one.mp hWZ1
    have hwstarW : wstar ∈ W := (mem_sdiff.mp (hwstar_eq ▸ mem_singleton_self wstar)).1
    have hwstarZ : wstar ∉ Z := (mem_sdiff.mp (hwstar_eq ▸ mem_singleton_self wstar)).2
    -- Prove ANY z ∈ Z₂ forces wstar ∈ nb E z, all 6 Y hit, td M z = 2,
    -- and T'(z) = {z} ∪ (Z \ T_a)!
    have hZ2_force (z : V) (hz : z ∈ Z₂) :
        wstar ∈ nb E z ∧ (nb E z ∩ Y).card = 4 ∧
        (∀ y ∈ Y, ((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A z) ⊆ used c A y) ∧
        td M z = 2 ∧
        (∃ T' : ↑(Triples M), z ∈ T'.1 ∧ T' ≠ T₁ ∧ T' ≠ T₂ ∧ T'.1.card = 3 ∧
          T'.1 \ {z} ⊆ Z) := by
      have hzZ : z ∈ Z := (mem_filter.mp hz).1
      obtain ⟨hzw0, hac2, hrz5, hpd7, htd2, hqd0, Py, hPyY, hPyD, hPy2, hPyM, hPyUsed⟩ := hZ2_props hz
      have hsub_sdiff : nb E z \ Y ⊆ {wstar} := by
        intro w hw; obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
        have hwx : w ≠ x := fun e => by
          subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY hzZ (mem_nb.mpr h)
        have hwZ : w ∉ Z := fun h => hZ2_no_edge hz h (mem_nb.mp hwe)
        rw [← hwstar_eq]; exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩, hwZ⟩
      have hsp := card_sdiff_add_card_inter (nb E z) Y
      rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
      have hS_sub : (nb E z ∩ Y) ∪ Py ⊆ Y := union_subset inter_subset_right hPyY
      have hS_disj : Disjoint (nb E z ∩ Y) Py := disjoint_of_subset_left inter_subset_left hPyD.symm
      have hS_card : ((nb E z ∩ Y) ∪ Py).card = (nb E z ∩ Y).card + 2 := by
        rw [card_union_of_disjoint hS_disj, hPy2]
      have hleY := card_le_card hS_sub
      have hle1 := card_le_card hsub_sdiff; rw [card_singleton] at hle1
      have hdegY4 : (nb E z ∩ Y).card = 4 := by omega
      have hnb1 : (nb E z \ Y).card = 1 := by omega
      have hwstar_nb : wstar ∈ nb E z := by
        have heq := eq_of_subset_of_card_le hsub_sdiff (by rw [card_singleton, hnb1])
        exact (mem_sdiff.mp (heq ▸ mem_singleton_self wstar)).1
      have hSY_eq : (nb E z ∩ Y) ∪ Py = Y := eq_of_subset_of_card_le hS_sub (by rw [hS_card, hdegY4, hY])
      have hallY : ∀ y ∈ Y, ((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A z) ⊆ used c A y :=
        fun y hy => hPyUsed y (by rw [hSY_eq]; exact hy)
      -- Show td M z = 2 (if td M z ≤ 1, then |F(x) ∪ F(z)| ≥ 6 on all 6 Y ⇒ e_E(Z, Y) ≤ P.card ≤ 8, while e_E(Z, Y) ≥ 10!)
      have htd_eq2 : td M z = 2 := by
        by_contra hne
        have htd1 : td M z ≤ 1 := by omega
        have huz3 : (used c A z).card ≤ 3 := by rw [used_card hc hA]; omega
        -- Since pc A z ⊆ univ \ used c A x (size 2), |used c A z ∩ used c A x| ≤ 1!
        have hpc_disj : Disjoint (pc A z) (used c A x) := by
          rw [disjoint_left]; intro i hi hix
          obtain ⟨q, hqA, hzq, rfl⟩ := mem_pc.mp hi
          have hq_sub : pz z ⊆ ai A z := fun a ha =>
            mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩
          have heq : pz z = ai A z := eq_of_subset_of_card_le hq_sub (by rw [(mem_filter.mp hz).2]; exact hac2.le)
          have hq_mem : q ∈ pz z := heq ▸ (mem_filter.mpr ⟨hqA, hzq⟩ : q ∈ ai A z)
          exact (mem_filter.mp (mem_filter.mp hq_mem).1).2.1 hix
        have hinter_le1 : (used c A z ∩ used c A x).card ≤ 1 := by
          have hsub : used c A z ∩ used c A x ⊆ tc c z := fun i hi =>
            (mem_union.mp (mem_inter.mp hi).1).resolve_right
              (fun hp => disjoint_left.mp hpc_disj hp (mem_inter.mp hi).2)
          exact (card_le_card hsub).trans (by rw [tc_card hc]; exact htd1)
        have h6 : 6 ≤ (((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A z)).card := by
          have hcompl := sdiff_union_sdiff_eq_sdiff_inter (used c A x) (used c A z)
          rw [hcompl, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
        have hcb := hcross_bound Y (Subset.refl Y) 6 (by omega)
          (fun y hy => h6.trans (card_le_card (hallY y hy)))
        -- Lower bound e_E(Z, Y) ≥ 4 + 3 * 2 = 10: every w ∈ Z \ {z} avoids z (since z ∈ Z₂), so at most 3 non-Y nbrs!
        have he_ge10 : 10 ≤ ∑ w ∈ Z, (nb E w ∩ Y).card := by
          rw [← add_sum_erase Z _ hzZ, hdegY4]
          have hother : ∑ w ∈ Z.erase z, (nb E w ∩ Y).card ≥ 6 := by
            calc 6 = ∑ _w ∈ Z.erase z, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hzZ, hZc]
              _ ≤ _ := sum_le_sum fun w hw => by
                have hwZ : w ∈ Z := (mem_erase.mp hw).2
                have hspw := card_sdiff_add_card_inter (nb E w) Y
                rw [nb_card hrem2] at hspw; change (nb E w \ Y).card + (nb E w ∩ Y).card = rdeg M A w at hspw
                have hsub : nb E w \ Y ⊆ (W.erase z).erase w := by
                  intro u hu; obtain ⟨hue, huY⟩ := mem_sdiff.mp hu
                  have hux : u ≠ x := fun e => by
                    subst e; have h := mem_nb.mp hue; rw [pair_comm] at h; exact hzY hwZ (mem_nb.mpr h)
                  have huW : u ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hux, huY]⟩
                  have huw : u ≠ w := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hue)).1).symm
                  have huz : u ≠ z := fun e => by
                    subst e; have h := mem_nb.mp hue; rw [pair_comm] at h; exact hZ2_no_edge hz hwZ h
                  exact mem_erase.mpr ⟨huw, mem_erase.mpr ⟨huz, huW⟩⟩
                have hle := card_le_card hsub
                rw [card_erase_of_mem (mem_erase.mpr ⟨(mem_erase.mp hw).1, hzW hwZ⟩),
                  card_erase_of_mem (hzW hzZ), hW] at hle
                have hrw := (hpz_card_bounds w hwZ).2.2.2.1
                omega
          omega
        have hP8 : P.card ≤ 8 := by omega
        omega
      -- Extract the 2nd triple T' through z
      have hti_z2 : (ti (M := M) z).card = 2 := by rw [ti_card, htd_eq2]
      obtain ⟨U₁, U₂, hU12, hUeq⟩ := card_eq_two.mp hti_z2
      have hzT : z ∈ T₁.1 ∨ z ∈ T₂.1 := by
        have hzW' := hzW hzZ; rw [hWeq] at hzW'
        rcases (show z = u₁ ∨ z = u₂ ∨ z = v₁ ∨ z = v₂ ∨ z = w₀ by simpa using hzW') with
          rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inl (by simp [hT1eq])
        · exact Or.inr (by simp [hT2eq])
        · exact Or.inr (by simp [hT2eq])
        · exact (hzw0 rfl).elim
      have hT'ex : ∃ T' : ↑(Triples M), z ∈ T'.1 ∧ T' ≠ T₁ ∧ T' ≠ T₂ := by
        have hU1m : U₁ ∈ ti (M := M) z := hUeq ▸ mem_insert_self U₁ {U₂}
        have hU2m : U₂ ∈ ti (M := M) z := hUeq ▸ mem_insert_of_mem (mem_singleton_self U₂)
        have hzU1 : z ∈ U₁.1 := (mem_filter.mp hU1m).2
        have hzU2 : z ∈ U₂.1 := (mem_filter.mp hU2m).2
        rcases hzT with hz1 | hz2
        · have hz2' : z ∉ T₂.1 := fun h => notMem_empty z (hT12_inter ▸ mem_inter.mpr
            ⟨mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), hz1⟩, mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), h⟩⟩)
          have hT1in : T₁ ∈ ({U₁, U₂} : Finset ↑(Triples M)) := hUeq ▸ mem_filter.mpr ⟨mem_attach _ _, hz1⟩
          rcases (show T₁ = U₁ ∨ T₁ = U₂ by simpa using hT1in) with rfl | rfl
          · exact ⟨U₂, hzU2, hU12.symm, fun e => hz2' (e ▸ hzU2)⟩
          · exact ⟨U₁, hzU1, hU12, fun e => hz2' (e ▸ hzU1)⟩
        · have hz1' : z ∉ T₁.1 := fun h => notMem_empty z (hT12_inter ▸ mem_inter.mpr
            ⟨mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), h⟩, mem_erase.mpr ⟨fun e => hxZ (e ▸ hzZ), hz2⟩⟩)
          have hT2in : T₂ ∈ ({U₁, U₂} : Finset ↑(Triples M)) := hUeq ▸ mem_filter.mpr ⟨mem_attach _ _, hz2⟩
          rcases (show T₂ = U₁ ∨ T₂ = U₂ by simpa using hT2in) with rfl | rfl
          · exact ⟨U₂, hzU2, fun e => hz1' (e ▸ hzU2), hU12.symm⟩
          · exact ⟨U₁, hzU1, fun e => hz1' (e ▸ hzU1), hU12⟩
      obtain ⟨T', hzT', hT'1, hT'2⟩ := hT'ex
      have hT'3 : T'.1.card = 3 := by
        have h3 : 3 ≤ T'.1.card := (mem_filter.mp T'.2).2
        have h4 : T'.1.card ≤ 4 := QuadFrame.maxSize hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
        have hne4 : T'.1.card ≠ 4 := fun h4' => by
          have hpos : 0 < (M.filter fun b => b.card = 4 ∧ z ∈ b).card :=
            card_pos.mpr ⟨T'.1, mem_filter.mpr ⟨(mem_filter.mp T'.2).1, h4', hzT'⟩⟩
          omega
        omega
      have hT'subZ : T'.1 \ {z} ⊆ Z := by
        intro w hw; obtain ⟨hwT', hwz⟩ := mem_sdiff.mp hw
        have hwz' : w ≠ z := by simpa using hwz
        have hwx : w ≠ x := fun e => by
          subst e
          have hmem : T' ∈ ({T₁, T₂} : Finset ↑(Triples M)) := htiEq ▸ mem_filter.mpr ⟨mem_attach _ _, hwT'⟩
          rcases (show T' = T₁ ∨ T' = T₂ by simpa using hmem) with rfl | rfl
          · exact hT'1 rfl
          · exact hT'2 rfl
        have hwY : w ∉ Y := fun hy => by
          have hyS : w ∈ (nb E z ∩ Y) ∪ Py := hSY_eq.symm ▸ hy
          rcases mem_union.mp hyS with hyE | hyP
          · exact lin_disj_pair_triple hL hM hwz'.symm hzT' hwT' (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hyE).1)).1
          · exact lin_disj_pair_triple hL hM hwz' hwT' hzT' (hPyM w hyP)
        have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
        by_contra hwZ
        have heq : w = wstar := by
          have : w ∈ W \ Z := mem_sdiff.mpr ⟨hwW, hwZ⟩
          rw [hwstar_eq] at this; exact mem_singleton.mp this
        subst heq
        exact lin_disj_pair_triple hL hM hwz'.symm hzT' hwT' (mem_sdiff.mp (mem_nb.mp hwstar_nb)).1
      exact ⟨hwstar_nb, hdegY4, hallY, htd_eq2, T', hzT', hT'1, hT'2, hT'3, hT'subZ⟩
    -- Pick zstar ∈ Z₂! Symmetric helper for zstar ∈ Ta (Ta ∈ {T₁, T₂})
    obtain ⟨zstar, hzstar⟩ := card_pos.mp hZ2_pos
    have hkill4 (a₁ a₂ b₁ b₂ : V) (Ta Tb : ↑(Triples M))
        (ha12 : a₁ ≠ a₂) (hb12 : b₁ ≠ b₂)
        (hTa_eq : Ta.1 = {x, a₁, a₂}) (hTb_eq : Tb.1 = {x, b₁, b₂})
        (hTa_ne_Tb : Ta ≠ Tb) (hTa_or : (Ta = T₁ ∧ Tb = T₂) ∨ (Ta = T₂ ∧ Tb = T₁))
        (hW_ab : W = {a₁, a₂, b₁, b₂, w₀})
        (hdisj_ab : ∀ w, w ∈ ({a₁, a₂} : B) → w ∈ ({b₁, b₂} : B) → False)
        (hw0_not_a : w₀ ∉ Ta.1) (hw0_not_b : w₀ ∉ Tb.1)
        (ha1Z2 : a₁ ∈ Z₂) : False := by
      obtain ⟨hws_nb, ha1Y4, hallY, ha1_td2, T', ha1T', hT'1, hT'2, hT'3, hT'subZ⟩ := hZ2_force a₁ ha1Z2
      have ha1Z : a₁ ∈ Z := (mem_filter.mp ha1Z2).1
      have hT'Ta : T' ≠ Ta := by rcases hTa_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
      have hT'Tb : T' ≠ Tb := by rcases hTa_or with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      -- a₂ ∉ T' (linearity with Ta)
      have ha2_not_T' : a₂ ∉ T'.1 := fun h => by
        have hlin := QuadFrame.linear hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
          Ta.1 (QuadCore.subset hM (mem_filter.mp Ta.2).1) (fun e => hT'Ta (Subtype.ext e))
        have hsub : ({a₁, a₂} : B) ⊆ T'.1 ∩ Ta.1 := by
          intro w hw; rcases (show w = a₁ ∨ w = a₂ by simpa using hw) with rfl | rfl
          · exact mem_inter.mpr ⟨ha1T', by simp [hTa_eq]⟩
          · exact mem_inter.mpr ⟨h, by simp [hTa_eq]⟩
        have := card_le_card hsub; rw [card_pair ha12] at this; omega
      -- wstar ≠ a₁ (a₁ ∈ Z), wstar ≠ a₂ (since {a₁, wstar} ∈ E while a₁, a₂ ∈ Ta)
      have hws_ne_a1 : wstar ≠ a₁ := fun e => hwstarZ (e ▸ ha1Z)
      have hws_ne_a2 : wstar ≠ a₂ := fun e =>
        lin_disj_pair_triple hL hM (T := Ta) ha12 (by simp [hTa_eq]) (by simp [hTa_eq])
          (e ▸ (mem_sdiff.mp (mem_nb.mp hws_nb)).1)
      -- wstar ≠ w₀ (else T' \ {a₁} = {b₁, b₂}, violating linearity with Tb!)
      have hws_ne_w0 : wstar ≠ w₀ := by
        intro hws0
        have hsub : T'.1 \ {a₁} ⊆ {b₁, b₂} := by
          intro w hw; have hwZ := hT'subZ hw; have hwW := hzW hwZ; rw [hW_ab] at hwW
          have hwa1 : w ≠ a₁ := by simpa using (mem_sdiff.mp hw).2
          have hwa2 : w ≠ a₂ := fun h => ha2_not_T' (h ▸ (mem_sdiff.mp hw).1)
          have hww0 : w ≠ w₀ := fun h => hwstarZ ((hws0.trans h.symm) ▸ hwZ)
          rcases (show w = a₁ ∨ w = a₂ ∨ w = b₁ ∨ w = b₂ ∨ w = w₀ by simpa using hwW) with
            h | h | h | h | h
          · exact (hwa1 h).elim
          · exact (hwa2 h).elim
          · simp [h]
          · simp [h]
          · exact (hww0 h).elim
        have hlin := QuadFrame.linear hL T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1)
          Tb.1 (QuadCore.subset hM (mem_filter.mp Tb.2).1) (fun e => hT'Tb (Subtype.ext e))
        have hsubI : T'.1 \ {a₁} ⊆ T'.1 ∩ Tb.1 := fun w hw =>
          mem_inter.mpr ⟨(mem_sdiff.mp hw).1, by
            rcases (show w = b₁ ∨ w = b₂ by simpa using hsub hw) with rfl | rfl <;> simp [hTb_eq]⟩
        have := card_le_card hsubI
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr ha1T'), hT'3, card_singleton] at this
        omega
      -- So wstar ∈ {b₁, b₂}! Write b_in for the other one in {b₁, b₂}!
      have hws_b : wstar = b₁ ∨ wstar = b₂ := by
        have hw := hwstarW; rw [hW_ab] at hw
        rcases (show wstar = a₁ ∨ wstar = a₂ ∨ wstar = b₁ ∨ wstar = b₂ ∨ wstar = w₀ by simpa using hw) with
          rfl | rfl | rfl | rfl | rfl
        · exact (hws_ne_a1 rfl).elim
        · exact (hws_ne_a2 rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hws_ne_w0 rfl).elim
      let bin := if wstar = b₁ then b₂ else b₁
      have hbin_Tb : bin ∈ Tb.1 := by dsimp only [bin]; split_ifs <;> simp [hTb_eq]
      have hws_Tb : wstar ∈ Tb.1 := by rcases hws_b with rfl | rfl <;> simp [hTb_eq]
      have hbin_ne_ws : bin ≠ wstar := by
        dsimp only [bin]; rcases hws_b with rfl | rfl
        · simp [hb12.symm]
        · simp [hb12, hb12.symm]
      have hZ_eq4 : Z = {a₁, a₂, bin, w₀} := by
        ext w; constructor
        · intro hwZ
          have hwW := hzW hwZ; rw [hW_ab] at hwW
          have hwws : w ≠ wstar := fun e => hwstarZ (e ▸ hwZ)
          dsimp only [bin]
          rcases hws_b with hws1 | hws2
          · rw [if_pos hws1]
            rcases (show w = a₁ ∨ w = a₂ ∨ w = b₁ ∨ w = b₂ ∨ w = w₀ by simpa using hwW) with
              h | h | h | h | h
            · simp [h]
            · simp [h]
            · exact (hwws (h.trans hws1.symm)).elim
            · simp [h]
            · simp [h]
          · rw [if_neg (hws2 ▸ hb12.symm)]
            rcases (show w = a₁ ∨ w = a₂ ∨ w = b₁ ∨ w = b₂ ∨ w = w₀ by simpa using hwW) with
              h | h | h | h | h
            · simp [h]
            · simp [h]
            · simp [h]
            · exact (hwws (h.trans hws2.symm)).elim
            · simp [h]
        · intro hw
          have hwW : w ∈ W := by
            rw [hW_ab]; dsimp only [bin] at hw; split_ifs at hw
            · rcases (show w = a₁ ∨ w = a₂ ∨ w = b₂ ∨ w = w₀ by simpa using hw) with rfl | rfl | rfl | rfl <;> simp
            · rcases (show w = a₁ ∨ w = a₂ ∨ w = b₁ ∨ w = w₀ by simpa using hw) with rfl | rfl | rfl | rfl <;> simp
          have hwws : w ≠ wstar := by
            have ha1_not_b : a₁ ≠ wstar := hws_ne_a1.symm
            have ha2_not_b : a₂ ≠ wstar := hws_ne_a2.symm
            rcases (show w = a₁ ∨ w = a₂ ∨ w = bin ∨ w = w₀ by simpa using hw) with rfl | rfl | rfl | rfl
            · exact ha1_not_b
            · exact ha2_not_b
            · exact hbin_ne_ws
            · exact hws_ne_w0.symm
          by_contra hwZ
          have : w ∈ W \ Z := mem_sdiff.mpr ⟨hwW, hwZ⟩
          rw [hwstar_eq] at this; exact hwws (mem_singleton.mp this)
      -- T' \ {a₁} = {bin, w₀}!
      have hT'eq_bw : T'.1 \ {a₁} = {bin, w₀} := by
        have hsub : T'.1 \ {a₁} ⊆ {bin, w₀} := by
          intro w hw; have hwZ := hT'subZ hw; rw [hZ_eq4] at hwZ
          have hwa1 : w ≠ a₁ := by simpa using (mem_sdiff.mp hw).2
          have hwa2 : w ≠ a₂ := fun h => ha2_not_T' (h ▸ (mem_sdiff.mp hw).1)
          rcases (show w = a₁ ∨ w = a₂ ∨ w = bin ∨ w = w₀ by simpa using hwZ) with rfl | rfl | rfl | rfl
          · exact (hwa1 rfl).elim
          · exact (hwa2 rfl).elim
          · simp
          · simp
        have hbin_ne_w0 : bin ≠ w₀ := fun e => hw0_not_b (e ▸ hbin_Tb)
        exact eq_of_subset_of_card_le hsub (by
          rw [card_sdiff_of_subset (singleton_subset_iff.mpr ha1T'), hT'3, card_singleton, card_pair hbin_ne_w0])
      have hbin_T' : bin ∈ T'.1 := (mem_sdiff.mp (hT'eq_bw ▸ mem_insert_self bin {w₀})).1
      have hw0_T' : w₀ ∈ T'.1 := (mem_sdiff.mp (hT'eq_bw ▸ mem_insert_of_mem (mem_singleton_self w₀))).1
      -- Show Z₂ = {a₁}, so P.card = 5!
      have hZ2_eq1 : Z₂ = {a₁} := by
        ext w; simp only [mem_singleton]; constructor
        · intro hwZ2
          have hwZ : w ∈ Z := (mem_filter.mp hwZ2).1; rw [hZ_eq4] at hwZ
          rcases (show w = a₁ ∨ w = a₂ ∨ w = bin ∨ w = w₀ by simpa using hwZ) with hw1 | hw2 | hw3 | hw4
          · exact hw1
          · -- a₂ ∈ Z₂ ⇒ its 2nd triple T'' has T'' \ {a₂} = {bin, w₀}, sharing {bin, w₀} with T'!
            obtain ⟨_, _, _, _, T'', ha2T'', hT''1, hT''2, hT''3, hT''subZ⟩ := hZ2_force a₂ (hw2 ▸ hwZ2)
            have hT''Ta : T'' ≠ Ta := by rcases hTa_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
            have ha1_not_T'' : a₁ ∉ T''.1 := fun h => by
              have hlin := QuadFrame.linear hL T''.1 (QuadCore.subset hM (mem_filter.mp T''.2).1)
                Ta.1 (QuadCore.subset hM (mem_filter.mp Ta.2).1) (fun e => hT''Ta (Subtype.ext e))
              have hsub : ({a₁, a₂} : B) ⊆ T''.1 ∩ Ta.1 := by
                intro u hu; rcases (show u = a₁ ∨ u = a₂ by simpa using hu) with rfl | rfl
                · exact mem_inter.mpr ⟨h, by simp [hTa_eq]⟩
                · exact mem_inter.mpr ⟨ha2T'', by simp [hTa_eq]⟩
              have := card_le_card hsub; rw [card_pair ha12] at this; omega
            have hsub : T''.1 \ {a₂} ⊆ {bin, w₀} := by
              intro u hu; have huZ := hT''subZ hu; rw [hZ_eq4] at huZ
              have hua2 : u ≠ a₂ := by simpa using (mem_sdiff.mp hu).2
              have hua1 : u ≠ a₁ := fun e => ha1_not_T'' (e ▸ (mem_sdiff.mp hu).1)
              rcases (show u = a₁ ∨ u = a₂ ∨ u = bin ∨ u = w₀ by simpa using huZ) with h | h | h | h
              · exact (hua1 h).elim
              · exact (hua2 h).elim
              · simp [h]
              · simp [h]
            have hT''neT' : T'' ≠ T' := fun e => ha2_not_T' (e ▸ ha2T'')
            have hlin := QuadFrame.linear hL T''.1 (QuadCore.subset hM (mem_filter.mp T''.2).1)
              T'.1 (QuadCore.subset hM (mem_filter.mp T'.2).1) (fun e => hT''neT' (Subtype.ext e))
            have hsubI : T''.1 \ {a₂} ⊆ T''.1 ∩ T'.1 := fun u hu =>
              mem_inter.mpr ⟨(mem_sdiff.mp hu).1, by
                rcases (show u = bin ∨ u = w₀ by simpa using hsub hu) with h | h
                · exact h ▸ hbin_T'
                · exact h ▸ hw0_T'⟩
            have := card_le_card hsubI
            rw [card_sdiff_of_subset (singleton_subset_iff.mpr ha2T''), hT''3, card_singleton] at this
            omega
          · -- bin ∈ Z₂ ⇒ wstar ∈ nb E bin, impossible since bin, wstar ∈ Tb!
            have hws_bin := (hZ2_force bin (hw3 ▸ hwZ2)).1
            exact (lin_disj_pair_triple hL hM hbin_ne_ws hbin_Tb hws_Tb
              (mem_sdiff.mp (mem_nb.mp hws_bin)).1).elim
          · exact ((hZ2_props (hw4 ▸ hwZ2)).1 rfl).elim
        · rintro rfl; exact ha1Z2
      have hP5 : P.card = 5 := by rw [hP_eq_Z, hZ2_eq1, card_singleton]
      -- All 6 y ∈ Y have |used c A y| ≥ 5 (since |used c A a₁ ∩ used c A x| ≤ 2, as pc(a₁) ∩ used(x) = ∅ and td(a₁) = 2!)
      have h5 : 5 ≤ (((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A a₁)).card := by
        have hpc_disj : Disjoint (pc A a₁) (used c A x) := by
          rw [disjoint_left]; intro i hi hix
          obtain ⟨q, hqA, hzq, rfl⟩ := mem_pc.mp hi
          have hq_sub : pz a₁ ⊆ ai A a₁ := fun a ha =>
            mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩
          have heq : pz a₁ = ai A a₁ := eq_of_subset_of_card_le hq_sub
            (by rw [(mem_filter.mp ha1Z2).2]; exact (hZ2_props ha1Z2).2.1.le)
          have hq_mem : q ∈ pz a₁ := heq ▸ (mem_filter.mpr ⟨hqA, hzq⟩ : q ∈ ai A a₁)
          exact (mem_filter.mp (mem_filter.mp hq_mem).1).2.1 hix
        have hinter_le2 : (used c A a₁ ∩ used c A x).card ≤ 2 := by
          have hsub : used c A a₁ ∩ used c A x ⊆ tc c a₁ := fun i hi =>
            (mem_union.mp (mem_inter.mp hi).1).resolve_right
              (fun hp => disjoint_left.mp hpc_disj hp (mem_inter.mp hi).2)
          exact (card_le_card hsub).trans (by rw [tc_card hc]; exact ha1_td2.le)
        have hcompl := sdiff_union_sdiff_eq_sdiff_inter (used c A x) (used c A a₁)
        rw [hcompl, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
      have hcb := hcross_bound Y (Subset.refl Y) 5 (by omega)
        (fun y hy => h5.trans (card_le_card (hallY y hy)))
      rw [hY, hP5] at hcb -- gives ∑ z ∈ Z, (nb E z ∩ Y).card ≤ 11!
      -- Lower bound ∑ z ∈ Z, (nb E z ∩ Y).card ≥ 4 + 2 + 4 + 3 = 13!
      have ha1_ne_bin : a₁ ≠ bin := fun e => by
        have h := hdisj_ab a₁ (by simp) (by dsimp only [bin] at e; split_ifs at e <;> simp [e])
        exact h
      have ha2_ne_bin : a₂ ≠ bin := fun e => by
        have h := hdisj_ab a₂ (by simp) (by dsimp only [bin] at e; split_ifs at e <;> simp [e])
        exact h
      have ha1_ne_w0 : a₁ ≠ w₀ := fun e => hw0_not_a (e ▸ by simp [hTa_eq])
      have ha2_ne_w0 : a₂ ≠ w₀ := fun e => hw0_not_a (e ▸ by simp [hTa_eq])
      have hbin_ne_w0 : bin ≠ w₀ := fun e => hw0_not_b (e ▸ hbin_Tb)
      have hsum4 : ∑ z ∈ Z, (nb E z ∩ Y).card =
          (nb E a₁ ∩ Y).card + (nb E a₂ ∩ Y).card + (nb E bin ∩ Y).card + (nb E w₀ ∩ Y).card := by
        rw [hZ_eq4, sum_insert (by simp [ha12, ha1_ne_bin, ha1_ne_w0]),
          sum_insert (by simp [ha2_ne_bin, ha2_ne_w0]),
          sum_insert (by simp [hbin_ne_w0]), sum_singleton]; ring
      have hdeg_lb (z : V) (hz : z ∈ Z) (Sbad : B) (hsub : nb E z \ Y ⊆ Sbad) :
          5 - Sbad.card ≤ (nb E z ∩ Y).card := by
        have hsp := card_sdiff_add_card_inter (nb E z) Y
        rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
        have hle := card_le_card hsub
        have hrz := (hpz_card_bounds z hz).2.2.2.1
        omega
      have ha2Z : a₂ ∈ Z := by rw [hZ_eq4]; simp
      have hbinZ : bin ∈ Z := by rw [hZ_eq4]; simp
      have hw0Z : w₀ ∈ Z := by rw [hZ_eq4]; simp
      have ha2_ge2 : 2 ≤ (nb E a₂ ∩ Y).card := by
        have h := hdeg_lb a₂ ha2Z {bin, w₀, wstar} (fun w hw => by
          obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
          have hwx : w ≠ x := fun e => by
            subst e; have h' := mem_nb.mp hwe; rw [pair_comm] at h'; exact hzY ha2Z (mem_nb.mpr h')
          have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
          have hwa2 : w ≠ a₂ := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hwe)).1).symm
          have hwa1 : w ≠ a₁ := fun e => by
            subst e; exact hZ2_no_edge ha1Z2 ha2Z (by rw [pair_comm]; exact mem_nb.mp hwe)
          by_cases hwZ : w ∈ Z
          · rw [hZ_eq4] at hwZ
            rcases (show w = a₁ ∨ w = a₂ ∨ w = bin ∨ w = w₀ by simpa using hwZ) with rfl | rfl | rfl | rfl
            · exact (hwa1 rfl).elim
            · exact (hwa2 rfl).elim
            · simp
            · simp
          · have : w = wstar := mem_singleton.mp (hwstar_eq ▸ mem_sdiff.mpr ⟨hwW, hwZ⟩)
            simp [this])
        have hc3 : ({bin, w₀, wstar} : B).card ≤ 3 :=
          (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
        omega
      have hbin_ge4 : 4 ≤ (nb E bin ∩ Y).card := by
        have h := hdeg_lb bin hbinZ {a₂} (fun w hw => by
          obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
          have hwx : w ≠ x := fun e => by
            subst e; have h' := mem_nb.mp hwe; rw [pair_comm] at h'; exact hzY hbinZ (mem_nb.mpr h')
          have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
          have hwbin : w ≠ bin := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hwe)).1).symm
          have hwa1 : w ≠ a₁ := fun e => by
            subst e; exact hZ2_no_edge ha1Z2 hbinZ (by rw [pair_comm]; exact mem_nb.mp hwe)
          have hww0 : w ≠ w₀ := fun e => by
            subst e; exact lin_disj_pair_triple hL hM hbin_ne_w0 hbin_T' hw0_T' (mem_sdiff.mp (mem_nb.mp hwe)).1
          have hwws : w ≠ wstar := fun e => by
            subst e; exact lin_disj_pair_triple hL hM hbin_ne_ws hbin_Tb hws_Tb (mem_sdiff.mp (mem_nb.mp hwe)).1
          by_cases hwZ : w ∈ Z
          · rw [hZ_eq4] at hwZ
            rcases (show w = a₁ ∨ w = a₂ ∨ w = bin ∨ w = w₀ by simpa using hwZ) with rfl | rfl | rfl | rfl
            · exact (hwa1 rfl).elim
            · simp
            · exact (hwbin rfl).elim
            · exact (hww0 rfl).elim
          · exact (hwws (mem_singleton.mp (hwstar_eq ▸ mem_sdiff.mpr ⟨hwW, hwZ⟩))).elim)
        rw [card_singleton] at h; omega
      have hw0_ge3 : 3 ≤ (nb E w₀ ∩ Y).card := by
        have h := hdeg_lb w₀ hw0Z {a₂, wstar} (fun w hw => by
          obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
          have hwx : w ≠ x := fun e => by
            subst e; have h' := mem_nb.mp hwe; rw [pair_comm] at h'; exact hzY hw0Z (mem_nb.mpr h')
          have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
          have hww0 : w ≠ w₀ := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hwe)).1).symm
          have hwa1 : w ≠ a₁ := fun e => by
            subst e; exact hZ2_no_edge ha1Z2 hw0Z (by rw [pair_comm]; exact mem_nb.mp hwe)
          have hwbin : w ≠ bin := fun e => by
            subst e; exact lin_disj_pair_triple hL hM hbin_ne_w0.symm hw0_T' hbin_T' (mem_sdiff.mp (mem_nb.mp hwe)).1
          by_cases hwZ : w ∈ Z
          · rw [hZ_eq4] at hwZ
            rcases (show w = a₁ ∨ w = a₂ ∨ w = bin ∨ w = w₀ by simpa using hwZ) with rfl | rfl | rfl | rfl
            · exact (hwa1 rfl).elim
            · simp
            · exact (hwbin rfl).elim
            · exact (hww0 rfl).elim
          · have : w = wstar := mem_singleton.mp (hwstar_eq ▸ mem_sdiff.mpr ⟨hwW, hwZ⟩)
            simp [this])
        have hc2 : ({a₂, wstar} : B).card ≤ 2 := card_insert_le _ _
        omega
      omega
    have hdisj_uv : ∀ w, w ∈ ({u₁, u₂} : B) → w ∈ ({v₁, v₂} : B) → False :=
      fun w h1 h2 => notMem_empty w (hT12_inter ▸ mem_inter.mpr ⟨hT1er ▸ h1, hT2er ▸ h2⟩)
    have hzsW := hzW (mem_filter.mp hzstar).1; rw [hWeq] at hzsW
    rcases (show zstar = u₁ ∨ zstar = u₂ ∨ zstar = v₁ ∨ zstar = v₂ ∨ zstar = w₀ by simpa using hzsW) with
      h | h | h | h | h
    · exact hkill4 u₁ u₂ v₁ v₂ T₁ T₂ hu12 hv12 hT1eq hT2eq hT12 (Or.inl ⟨rfl, rfl⟩)
        hWeq hdisj_uv hw0_not_T1 hw0_not_T2 (h ▸ hzstar)
    · exact hkill4 u₂ u₁ v₁ v₂ T₁ T₂ hu12.symm hv12
        (by rw [hT1eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
        hT2eq hT12 (Or.inl ⟨rfl, rfl⟩)
        (by rw [hWeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩)
        (fun w h1 h2 => hdisj_uv w (by simpa [or_comm] using h1) h2)
        hw0_not_T1 hw0_not_T2 (h ▸ hzstar)
    · exact hkill4 v₁ v₂ u₁ u₂ T₂ T₁ hv12 hu12 hT2eq hT1eq hT12.symm (Or.inr ⟨rfl, rfl⟩)
        (by rw [hWeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩)
        (fun w h1 h2 => hdisj_uv w h2 h1)
        hw0_not_T2 hw0_not_T1 (h ▸ hzstar)
    · exact hkill4 v₂ v₁ u₁ u₂ T₂ T₁ hv12.symm hu12
        (by rw [hT2eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
        hT1eq hT12.symm (Or.inr ⟨rfl, rfl⟩)
        (by rw [hWeq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩)
        (fun w h1 h2 => hdisj_uv w h2 (by simpa [or_comm] using h1))
        hw0_not_T2 hw0_not_T1 (h ▸ hzstar)
    · exact (hZ2_props (h ▸ hzstar)).1 rfl
  · -- Case Z.card = 5: Z = W, Z₂ = ∅, P.card = 5!
    have hZW_eq : Z = W := eq_of_subset_of_card_le hzW (by rw [hW, hZc])
    have hZ2_empty : Z₂ = ∅ := by
      ext z; simp only [notMem_empty, iff_false]; intro hz
      obtain ⟨_, _, hrz5, _, _, _, Py, hPyY, hPyD, hPy2, _, _⟩ := hZ2_props hz
      have hsub : nb E z \ Y = ∅ := by
        ext w; simp only [mem_sdiff, notMem_empty, iff_false, not_and]
        intro hwe hwY
        have hwx : w ≠ x := fun e => by
          subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY (mem_filter.mp hz).1 (mem_nb.mpr h)
        have hwZ : w ∈ Z := hZW_eq ▸ mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩
        exact hZ2_no_edge hz hwZ (mem_nb.mp hwe)
      have hsp := card_sdiff_add_card_inter (nb E z) Y
      rw [nb_card hrem2, hsub, card_empty, zero_add] at hsp
      change (nb E z ∩ Y).card = rdeg M A z at hsp
      have hS_sub : (nb E z ∩ Y) ∪ Py ⊆ Y := union_subset inter_subset_right hPyY
      have hS_disj : Disjoint (nb E z ∩ Y) Py := disjoint_of_subset_left inter_subset_left hPyD.symm
      have := card_le_card hS_sub
      rw [card_union_of_disjoint hS_disj, hPy2, hY] at this
      omega
    have hP5 : P.card = 5 := by rw [hP_eq_Z, hZ2_empty, card_empty]
    -- Every z ∈ W has unique p_z ∈ pz z
    have hpz1 (z : V) (hz : z ∈ W) : (pz z).card = 1 := by
      have hzZ : z ∈ Z := hZW_eq ▸ hz
      have hb := hpz_card_bounds z hzZ
      have hne2 : (pz z).card ≠ 2 := fun h2 => notMem_empty z (hZ2_empty ▸ mem_filter.mpr ⟨hzZ, h2⟩)
      omega
    have hex_pz (z : V) (hz : z ∈ W) :
        ∃ y ∈ Y, ∃ col : I, (({y, z} : B), col) ∈ A ∧ col ∉ used c A x := by
      obtain ⟨p, hp⟩ := card_pos.mp (by rw [hpz1 z hz]; omega)
      obtain ⟨y, hy, _, hpA, hcol⟩ := hpz_info (hZW_eq ▸ hz) hp
      exact ⟨y, hy, p.2, hpA, hcol⟩
    choose fy hfy fcol hfA hfcol using hex_pz
    -- Edge in H = E[W] forces equal fcol and complementary 3-subsets!
    have hH_edge {z₁ z₂ : V} (hz₁ : z₁ ∈ W) (hz₂ : z₂ ∈ W) (he : ({z₁, z₂} : B) ∈ E) :
        fcol z₁ hz₁ = fcol z₂ hz₂ ∧
        (used c A z₁).card = 4 ∧ (used c A z₂).card = 4 ∧
        used c A z₁ ∩ used c A z₂ = {fcol z₁ hz₁} := by
      have hr₁ := (hpz_card_bounds z₁ (hZW_eq ▸ hz₁)).2.2.2.1
      have hr₂ := (hpz_card_bounds z₂ (hZW_eq ▸ hz₂)).2.2.2.1
      have h := z_edge_common_color hM hd hc hA hmin hrx hr₁ hr₂
        (mem_nb.mp (hfy z₁ hz₁)) (mem_nb.mp (hfy z₂ hz₂))
        (hfA z₁ hz₁) (hfA z₂ hz₂) (hfcol z₁ hz₁) (hfcol z₂ hz₂) he
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    -- H is triangle-free!
    have hH_tri {a b d : V} (ha : a ∈ W) (hb : b ∈ W) (hdW : d ∈ W)
        (hab : ({a, b} : B) ∈ E) (hbd : ({b, d} : B) ∈ E) (had : ({a, d} : B) ∈ E) : False := by
      obtain ⟨hc1, h4a, h4b, hiab⟩ := hH_edge ha hb hab
      obtain ⟨hc2, _, h4d, hibd⟩ := hH_edge hb hdW hbd
      obtain ⟨_, _, _, hiad⟩ := hH_edge ha hdW had
      set col := fcol a ha
      have hcol_a : col ∈ used c A a := mem_union_right _ (mem_pc.mpr ⟨_, hfA a ha, by simp, rfl⟩)
      have hcol_b : col ∈ used c A b := by rw [hc1]; exact mem_union_right _ (mem_pc.mpr ⟨_, hfA b hb, by simp, rfl⟩)
      have hcol_d : col ∈ used c A d := by rw [hc1, hc2]; exact mem_union_right _ (mem_pc.mpr ⟨_, hfA d hdW, by simp, rfl⟩)
      let Sa := (used c A a).erase col
      let Sb := (used c A b).erase col
      let Sd := (used c A d).erase col
      have hca : Sa.card = 3 := by rw [card_erase_of_mem hcol_a, h4a]
      have hcb' : Sb.card = 3 := by rw [card_erase_of_mem hcol_b, h4b]
      have hcd : Sd.card = 3 := by rw [card_erase_of_mem hcol_d, h4d]
      have hd1 : Disjoint Sa Sb := by
        rw [disjoint_left]; intro j h1 h2
        have hmem : j ∈ ({col} : Finset I) := hiab ▸ mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
        exact (mem_erase.mp h1).1 (mem_singleton.mp hmem)
      have hd2 : Disjoint Sa Sd := by
        rw [disjoint_left]; intro j h1 h2
        have hmem : j ∈ ({col} : Finset I) := hiad ▸ mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
        exact (mem_erase.mp h1).1 (mem_singleton.mp hmem)
      have hd3 : Disjoint Sb Sd := by
        rw [disjoint_left]; intro j h1 h2
        have hmem : j ∈ ({fcol b hb} : Finset I) := hibd ▸ mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
        exact (mem_erase.mp h1).1 (hc1.trans (mem_singleton.mp hmem).symm).symm
      have htot := card_le_univ (Sa ∪ Sb ∪ Sd)
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd2, hd3⟩),
        card_union_of_disjoint hd1, hca, hcb', hcd, Fintype.card_fin] at htot
      omega
    -- Upper bound: e_E(W, Y) ≤ 17, hence ∑_{z ∈ W} deg_H(z) ≥ 8!
    have heWY_le17 : ∑ z ∈ W, (nb E z ∩ Y).card ≤ 17 := by
      have hcb := hcross_bound ∅ (empty_subset Y) 4 (le_refl 4) (fun _ h => (notMem_empty _ h).elim)
      rw [hZW_eq, hP5, card_empty] at hcb; omega
    have hdegH_sum : 8 ≤ ∑ z ∈ W, (nb E z ∩ W).card := by
      have htot : ∑ z ∈ W, ((nb E z ∩ W).card + (nb E z ∩ Y).card) ≥ 25 := by
        calc 25 = ∑ _z ∈ W, 5 := by rw [sum_const, smul_eq_mul, hW]
          _ ≤ ∑ z ∈ W, rdeg M A z := sum_le_sum fun z hz => (hpz_card_bounds z (hZW_eq ▸ hz)).2.2.2.1
          _ = ∑ z ∈ W, ((nb E z ∩ W).card + (nb E z ∩ Y).card) := by
            refine sum_congr rfl fun z hz => ?_
            have hsp := card_sdiff_add_card_inter (nb E z) Y
            rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
            have heq : nb E z \ Y = nb E z ∩ W := by
              ext w; simp only [mem_sdiff, mem_inter, W, mem_univ, true_and, mem_insert, not_or]
              constructor
              · rintro ⟨hwe, hwY⟩
                have hwx : w ≠ x := fun e => by
                  subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY (hZW_eq ▸ hz) (mem_nb.mpr h)
                exact ⟨hwe, hwx, hwY⟩
              · rintro ⟨hwe, _, hwY⟩; exact ⟨hwe, hwY⟩
            rw [heq] at hsp; exact hsp.symm
      rw [sum_add_distrib] at htot; omega
    -- Pick a ∈ W with deg_H(a) ≥ 2
    have hex_a : ∃ a : V, ∃ ha : a ∈ W, 2 ≤ (nb E a ∩ W).card := by
      by_contra hno; push Not at hno
      have hle : ∑ z ∈ W, (nb E z ∩ W).card ≤ ∑ _z ∈ W, 1 :=
        sum_le_sum fun z hz => Nat.lt_succ_iff.mp (hno z hz)
      rw [sum_const, smul_eq_mul, hW] at hle; omega
    obtain ⟨a, haW, ha_deg2⟩ := hex_a
    set col := fcol a haW
    let K := W.filter (fun z => ∃ hz : z ∈ W, fcol z hz = col)
    have hK_sub : K ⊆ W := filter_subset _ _
    have hK_closed : ∀ z ∈ K, nb E z ∩ W ⊆ K := by
      intro z hz w hw
      obtain ⟨hzW', _, hcz⟩ := mem_filter.mp hz
      obtain ⟨hwe, hwW⟩ := mem_inter.mp hw
      exact mem_filter.mpr ⟨hwW, hwW, (hH_edge hzW' hwW (mem_nb.mp hwe)).1.symm.trans hcz⟩
    have haK : a ∈ K := mem_filter.mpr ⟨haW, haW, rfl⟩
    have hK_ge3 : 3 ≤ K.card := by
      have hsub : insert a (nb E a ∩ W) ⊆ K := insert_subset_iff.mpr ⟨haK, hK_closed a haK⟩
      have ha_not : a ∉ nb E a ∩ W := fun h => not_self_nb a (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h).1)).1)
      have := card_le_card hsub; rw [card_insert_of_notMem ha_not] at this; omega
    have hK_le5 : K.card ≤ 5 := by rw [← hW]; exact card_le_card hK_sub
    by_cases hK5 : K.card = 5
    · -- Case 5A: ALL 5 vertices of W share color `col` ⇒ M_col covers 10 vertices ⇒ csz c col = 0!
      have hKW : K = W := eq_of_subset_of_card_le hK_sub (by rw [hW, hK5])
      have hcol_all : ∀ z (hz : z ∈ W), fcol z hz = col := fun z hz => by
        have : z ∈ K := hKW ▸ hz
        obtain ⟨_, hz', h⟩ := mem_filter.mp this; exact h
      -- The 5 endpoints fy z hz in Y are pairwise distinct (disjoint pairs in color col!)
      have hfy_inj : ∀ z₁ (h₁ : z₁ ∈ W) z₂ (h₂ : z₂ ∈ W), fy z₁ h₁ = fy z₂ h₂ → z₁ = z₂ := by
        intro z₁ h₁ z₂ h₂ heq
        by_contra hne
        have hp1 : (({fy z₁ h₁, z₁} : B), col) ∈ A := hcol_all z₁ h₁ ▸ hfA z₁ h₁
        have hp2 : (({fy z₂ h₂, z₂} : B), col) ∈ A := hcol_all z₂ h₂ ▸ hfA z₂ h₂
        have hpeq_ne : (({fy z₁ h₁, z₁} : B), col) ≠ (({fy z₂ h₂, z₂} : B), col) := fun e => by
          have hpair : ({fy z₁ h₁, z₁} : B) = {fy z₂ h₂, z₂} := congrArg Prod.fst e
          have hmem : z₁ ∈ ({fy z₂ h₂, z₂} : B) := hpair ▸ by simp
          rcases (show z₁ = fy z₂ h₂ ∨ z₁ = z₂ by simpa using hmem) with h | h
          · exact hzY (hZW_eq ▸ h₁) (h ▸ hfy z₂ h₂)
          · exact hne h
        exact disjoint_left.mp ((hA.2 _ hp1 _ hp2 hpeq_ne).2 rfl)
          (show fy z₁ h₁ ∈ ({fy z₁ h₁, z₁} : B) by simp)
          (show fy z₁ h₁ ∈ ({fy z₂ h₂, z₂} : B) by rw [heq]; simp)
      -- Pick a triple T ∈ cblk c col (exists by csz_pos_of_no6!)
      obtain ⟨T, hT⟩ := card_pos.mp (csz_pos_of_no6 hc hno6 col)
      have hcT : c T = col := (mem_filter.mp hT).2
      -- T is disjoint from {x} ∪ W ∪ (W.attach.image (fun z => fy z.1 z.2))!
      let Y5 := W.attach.image (fun z => fy z.1 z.2)
      have hY5_sub : Y5 ⊆ Y := fun y hy => by
        obtain ⟨z, _, rfl⟩ := mem_image.mp hy; exact hfy z.1 z.2
      have hY5_card : Y5.card = 5 := by
        rw [card_image_of_injective _ (fun a b h => Subtype.ext (hfy_inj a.1 a.2 b.1 b.2 h)), card_attach, hW]
      have hT_sub : T.1 ⊆ Y \ Y5 := by
        intro v hvT
        have hvx : v ≠ x := fun e => hfcol a haW (mem_union_left _ (mem_tc.mpr ⟨T, e ▸ hvT, hcT⟩))
        have hvW : v ∉ W := fun hvW =>
          disjoint_left.mp ((hA.1 _ (hcol_all v hvW ▸ hfA v hvW)).2 T hcT) hvT (by simp)
        have hvY : v ∈ Y := by
          by_contra hvY'
          exact hvW (mem_sdiff.mpr ⟨mem_univ _, by simp [hvx, hvY']⟩)
        have hvY5 : v ∉ Y5 := fun hv => by
          obtain ⟨z, _, rfl⟩ := mem_image.mp hv
          exact disjoint_left.mp ((hA.1 _ (hcol_all z.1 z.2 ▸ hfA z.1 z.2)).2 T hcT) hvT (by simp)
        exact mem_sdiff.mpr ⟨hvY, hvY5⟩
      have hle := card_le_card hT_sub
      rw [card_sdiff_of_subset hY5_sub, hY, hY5_card] at hle
      have hT3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
      omega
    · -- Case 5B: 3 ≤ K.card ≤ 4!
      have hK_no_out : ∀ z ∈ W \ K, nb E z ∩ W ⊆ W \ K := by
        intro z hz w hw
        obtain ⟨hwe, hwW⟩ := mem_inter.mp hw
        refine mem_sdiff.mpr ⟨hwW, fun hwK => ?_⟩
        have hzK : z ∈ K := hK_closed w hwK (mem_inter.mpr ⟨mem_nb.mpr (by rw [pair_comm]; exact mem_nb.mp hwe), (mem_sdiff.mp hz).1⟩)
        exact (mem_sdiff.mp hz).2 hzK
      -- Every vertex in a triangle-free graph on m vertices has ∑ deg ≤ 2 * (m/2) * ((m+1)/2)
      -- Specifically if K.card = 3: sum over K ≤ 4, sum over W \ K (size 2) ≤ 2, total ≤ 6 < 8!
      have hK4 : K.card = 4 := by
        by_contra hne
        have hK3 : K.card = 3 := by omega
        have hWK2 : (W \ K).card = 2 := by rw [card_sdiff_of_subset hK_sub, hW, hK3]
        have hsum_WK : ∑ z ∈ W \ K, (nb E z ∩ W).card ≤ 2 := by
          calc ∑ z ∈ W \ K, (nb E z ∩ W).card
              ≤ ∑ _z ∈ W \ K, 1 := sum_le_sum fun z hz => by
                have hsub : nb E z ∩ W ⊆ (W \ K).erase z := fun w hw =>
                  mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hw).1)).1).symm, hK_no_out z hz hw⟩
                have := card_le_card hsub; rw [card_erase_of_mem hz, hWK2] at this; exact this
            _ = 2 := by rw [sum_const, smul_eq_mul, hWK2, mul_one]
        have hsum_K : ∑ z ∈ K, (nb E z ∩ W).card ≤ 4 := by
          obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (nb E a ∩ W).card)
          have hsub : nb E a ∩ W ⊆ K.erase a := fun w hw =>
            mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hw).1)).1).symm, hK_closed a haK hw⟩
          have ha_le2 : (nb E a ∩ W).card ≤ 2 := by
            have := card_le_card hsub; rw [card_erase_of_mem haK, hK3] at this; exact this
          have hKa_eq : nb E a ∩ W = K.erase a := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem haK, hK3]; omega)
          rw [← add_sum_erase K _ haK]
          have hother : ∑ z ∈ K.erase a, (nb E z ∩ W).card ≤ 2 := by
            calc _ ≤ ∑ _z ∈ K.erase a, 1 := sum_le_sum fun z hz => by
                  have hsubz : nb E z ∩ W ⊆ {a} := fun w hw => by
                    rw [mem_singleton]; by_contra hwa
                    have hwK : w ∈ K := hK_closed z (mem_erase.mp hz).2 hw
                    have hw_er : w ∈ K.erase a := mem_erase.mpr ⟨hwa, hwK⟩
                    have hza : ({a, z} : B) ∈ E := mem_nb.mp (mem_inter.mp (hKa_eq.symm ▸ hz)).1
                    have hwa' : ({a, w} : B) ∈ E := mem_nb.mp (mem_inter.mp (hKa_eq.symm ▸ hw_er)).1
                    exact hH_tri haW (hK_sub (mem_erase.mp hz).2) (hK_sub hwK) hza (mem_nb.mp (mem_inter.mp hw).1) hwa'
                  exact (card_le_card hsubz).trans (by simp)
              _ = 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem haK, hK3, mul_one]
          omega
        have htot : ∑ z ∈ W, (nb E z ∩ W).card =
            ∑ z ∈ K, (nb E z ∩ W).card + ∑ z ∈ W \ K, (nb E z ∩ W).card := by
          rw [← sum_sdiff hK_sub]; ring
        omega
      -- K.card = 4, (W \ K).card = 1!
      have hWK1 : (W \ K).card = 1 := by rw [card_sdiff_of_subset hK_sub, hW, hK4]
      have hsum_WK0 : ∑ z ∈ W \ K, (nb E z ∩ W).card = 0 := by
        apply sum_eq_zero; intro z hz
        have hsub : nb E z ∩ W ⊆ (W \ K).erase z := fun w hw =>
          mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hw).1)).1).symm, hK_no_out z hz hw⟩
        have := card_le_card hsub; rw [card_erase_of_mem hz, hWK1] at this; omega
      have hsum_K_ge8 : 8 ≤ ∑ z ∈ K, (nb E z ∩ W).card := by
        have htot : ∑ z ∈ W, (nb E z ∩ W).card =
            ∑ z ∈ K, (nb E z ∩ W).card + ∑ z ∈ W \ K, (nb E z ∩ W).card := by
          rw [← sum_sdiff hK_sub]; ring
        omega
      -- Pick b ∈ nb E a ∩ W! Notice K has size 4 and is triangle-free with ∑ deg ≥ 8, so every z ∈ K has deg = 2!
      obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (nb E a ∩ W).card)
      have hbW : b ∈ W := (mem_inter.mp hb).2
      have habE : ({a, b} : B) ∈ E := mem_nb.mp (mem_inter.mp hb).1
      have hdeg_le2 (z : V) (hzK : z ∈ K) : (nb E z ∩ W).card = 2 := by
        -- Actually in any 4-vertex triangle-free graph, if some vertex has deg 3 then its 3 nbrs are independent (deg ≤ 1 each), sum ≤ 3 + 3 = 6 < 8!
        have hle2_all : ∀ u ∈ K, (nb E u ∩ W).card ≤ 2 := by
          intro u huK
          by_contra hgt2
          have hu_sub : nb E u ∩ W ⊆ K.erase u := fun w hw =>
            mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hw).1)).1).symm, hK_closed u huK hw⟩
          have hu3 : (nb E u ∩ W).card = 3 := by
            have := card_le_card hu_sub; rw [card_erase_of_mem huK, hK4] at this; omega
          have hu_eq : nb E u ∩ W = K.erase u := eq_of_subset_of_card_le hu_sub (by rw [card_erase_of_mem huK, hK4, hu3])
          have hsum_le6 : ∑ v ∈ K, (nb E v ∩ W).card ≤ 6 := by
            rw [← add_sum_erase K _ huK, hu3]
            have hother : ∑ v ∈ K.erase u, (nb E v ∩ W).card ≤ 3 := by
              calc _ ≤ ∑ _v ∈ K.erase u, 1 := sum_le_sum fun v hv => by
                    have hsubv : nb E v ∩ W ⊆ {u} := fun w hw => by
                      rw [mem_singleton]; by_contra hwu
                      have hwK : w ∈ K := hK_closed v (mem_erase.mp hv).2 hw
                      have huv : ({u, v} : B) ∈ E := mem_nb.mp (mem_inter.mp (hu_eq.symm ▸ hv)).1
                      have huw : ({u, w} : B) ∈ E := mem_nb.mp (mem_inter.mp (hu_eq.symm ▸ mem_erase.mpr ⟨hwu, hwK⟩)).1
                      exact hH_tri (hK_sub huK) (hK_sub (mem_erase.mp hv).2) (hK_sub hwK) huv (mem_nb.mp (mem_inter.mp hw).1) huw
                    exact (card_le_card hsubv).trans (by simp)
                _ = 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem huK, hK4, mul_one]
            omega
          omega
        by_contra hne
        have hlt : (nb E z ∩ W).card ≤ 1 := by have := hle2_all z hzK; omega
        have hsum_lt : ∑ u ∈ K, (nb E u ∩ W).card ≤ 7 := by
          rw [← add_sum_erase K _ hzK]
          have hother : ∑ u ∈ K.erase z, (nb E u ∩ W).card ≤ 6 := by
            calc _ ≤ ∑ _u ∈ K.erase z, 2 := sum_le_sum fun u hu => hle2_all u (mem_erase.mp hu).2
              _ = 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hzK, hK4]
          omega
        omega
      -- Now {a, b} ∈ E(H) gives used(a) \ {col} and used(b) \ {col} complementary 3-subsets of Fin 7 \ {col}!
      obtain ⟨hcab, h4a, h4b, hiab⟩ := hH_edge haW hbW habE
      have hcol_a : col ∈ used c A a := mem_union_right _ (mem_pc.mpr ⟨_, hfA a haW, by simp, rfl⟩)
      have hcol_b : col ∈ used c A b := by
        change fcol a haW ∈ used c A b; rw [hcab]
        exact mem_union_right _ (mem_pc.mpr ⟨_, hfA b hbW, by simp, rfl⟩)
      have hFa_card : ((univ : Finset I) \ used c A a).card = 3 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4a]
      have hFb_card : ((univ : Finset I) \ used c A b).card = 3 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4b]
      have hFa_eq : (univ : Finset I) \ used c A a = (used c A b).erase col := by
        apply eq_of_subset_of_card_le
        · intro i hi
          have hia : i ∉ used c A a := (mem_sdiff.mp hi).2
          have hun := no_add hA hmin habE
          have hm : i ∈ used c A a ∪ used c A b := by rw [hun]; exact mem_univ i
          exact mem_erase.mpr ⟨fun e => hia (e ▸ hcol_a), (mem_union.mp hm).resolve_left hia⟩
        · rw [card_erase_of_mem hcol_b, h4b, hFa_card]
      have hFb_eq : (univ : Finset I) \ used c A b = (used c A a).erase col := by
        apply eq_of_subset_of_card_le
        · intro i hi
          have hib : i ∉ used c A b := (mem_sdiff.mp hi).2
          have hun := no_add hA hmin habE
          have hm : i ∈ used c A a ∪ used c A b := by rw [hun]; exact mem_univ i
          exact mem_erase.mpr ⟨fun e => hib (e ▸ hcol_b), (mem_union.mp hm).resolve_right hib⟩
        · rw [card_erase_of_mem hcol_a, h4a, hFb_card]
      -- Since used c A x ⊆ (univ \ {col}) = F(a) ∪ F(b) has size 3, one of F(a) ∩ used x or F(b) ∩ used x has size ≥ 2!
      have hpart : used c A x ⊆ ((univ : Finset I) \ used c A a) ∪ ((univ : Finset I) \ used c A b) := by
        intro i hi
        have hic : i ≠ col := fun e => hfcol a haW (by change col ∈ used c A x; exact e ▸ hi)
        rw [hFa_eq, hFb_eq]
        have hun := no_add hA hmin habE
        have hm : i ∈ used c A a ∪ used c A b := by rw [hun]; exact mem_univ i
        rcases mem_union.mp hm with h | h
        · exact mem_union_right _ (mem_erase.mpr ⟨hic, h⟩)
        · exact mem_union_left _ (mem_erase.mpr ⟨hic, h⟩)
      have hge2_ab : 2 ≤ (((univ : Finset I) \ used c A a) ∩ used c A x).card ∨
          2 ≤ (((univ : Finset I) \ used c A b) ∩ used c A x).card := by
        have hsub : used c A x ⊆ (((univ : Finset I) \ used c A a) ∩ used c A x) ∪
            (((univ : Finset I) \ used c A b) ∩ used c A x) := fun i hi => by
          rcases mem_union.mp (hpart hi) with h | h
          · exact mem_union_left _ (mem_inter.mpr ⟨h, hi⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨h, hi⟩)
        have hle := (card_le_card hsub).trans (card_union_le _ _)
        rw [hux3] at hle; omega
      -- Helper: if u ∈ K has 2 ≤ |(univ \ used u) ∩ used x|, then u hits ≥ 4 vertices of Y with |used y| ≥ 6 ⇒ contradiction!
      have hkill_u (u : V) (huK : u ∈ K)
          (h2 : 2 ≤ (((univ : Finset I) \ used c A u) ∩ used c A x).card) : False := by
        have huW : u ∈ W := hK_sub huK
        have hdegW2 : (nb E u ∩ W).card = 2 := hdeg_le2 u huK
        have hdegY_ge3 : 3 ≤ (nb E u ∩ Y).card := by
          have hsp := card_sdiff_add_card_inter (nb E u) Y
          rw [nb_card hrem2] at hsp; change (nb E u \ Y).card + (nb E u ∩ Y).card = rdeg M A u at hsp
          have heq : nb E u \ Y = nb E u ∩ W := by
            ext w; simp only [mem_sdiff, mem_inter, W, mem_univ, true_and, mem_insert, not_or]
            constructor
            · rintro ⟨hwe, hwY⟩
              have hwx : w ≠ x := fun e => by
                subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY (hZW_eq ▸ huW) (mem_nb.mpr h)
              exact ⟨hwe, hwx, hwY⟩
            · rintro ⟨hwe, _, hwY⟩; exact ⟨hwe, hwY⟩
          rw [heq] at hsp
          have hru := (hpz_card_bounds u (hZW_eq ▸ huW)).2.2.2.1; omega
        let Su := insert (fy u huW) (nb E u ∩ Y)
        have hfy_not : fy u huW ∉ nb E u ∩ Y := fun h =>
          (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h).1)).2
            (mem_image.mpr ⟨({fy u huW, u}, fcol u huW), hfA u huW, pair_comm (fy u huW) u⟩)
        have hSu_sub : Su ⊆ Y := insert_subset_iff.mpr ⟨hfy u huW, inter_subset_right⟩
        have hSu_ge4 : 4 ≤ Su.card := by rw [card_insert_of_notMem hfy_not]; omega
        have h6 : 6 ≤ (((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A u)).card := by
          have hdisj : Disjoint ((univ : Finset I) \ used c A x) (((univ : Finset I) \ used c A u) ∩ used c A x) := by
            rw [disjoint_left]; intro i h1 h2; exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
          have hsub : ((univ : Finset I) \ used c A x) ∪ (((univ : Finset I) \ used c A u) ∩ used c A x) ⊆
              ((univ : Finset I) \ used c A x) ∪ ((univ : Finset I) \ used c A u) :=
            union_subset_union_right inter_subset_left
          have hle := card_le_card hsub
          rw [card_union_of_disjoint hdisj, card_sdiff_of_subset (subset_univ _), card_univ,
            Fintype.card_fin, hux3] at hle
          omega
        have hSu_used : ∀ y ∈ Su, 6 ≤ (used c A y).card := fun y hy => by
          refine h6.trans (card_le_card fun i hi => ?_)
          rcases mem_insert.mp hy with rfl | hyE
          · rcases mem_union.mp hi with hix | hiu
            · have hun := hfull (fy u huW) (hfy u huW)
              have hm : i ∈ used c A x ∪ used c A (fy u huW) := by rw [hun]; exact mem_univ i
              exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hix).2
            · have hun := recolor_used_univ hA hmin (mem_nb.mp (hfy u huW)) (hfA u huW) (hfcol u huW)
              have hm : i ∈ used c A (fy u huW) ∪ used c A u := by rw [hun]; exact mem_univ i
              exact (mem_union.mp hm).resolve_right (mem_sdiff.mp hiu).2
          · obtain ⟨hyEu, hyY⟩ := mem_inter.mp hyE
            rcases mem_union.mp hi with hix | hiu
            · have hun := hfull y hyY
              have hm : i ∈ used c A x ∪ used c A y := by rw [hun]; exact mem_univ i
              exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hix).2
            · have hun := no_add hA hmin (mem_nb.mp hyEu)
              have hm : i ∈ used c A u ∪ used c A y := by rw [hun]; exact mem_univ i
              exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hiu).2
        have hcb := hcross_bound Su hSu_sub 6 (by omega) hSu_used
        rw [hZW_eq, hP5] at hcb -- gives ∑ z ∈ W, (nb E z ∩ Y).card + 2 * Su.card ≤ 17 ⇒ ≤ 9!
        -- Meanwhile ∑_{z ∈ W} deg_H(z) = 8, so ∑_{z ∈ W} (nb E z ∩ Y).card ≥ 25 - 8 = 17!
        have hsum_K8 : ∑ z ∈ K, (nb E z ∩ W).card = 8 := by
          calc ∑ z ∈ K, (nb E z ∩ W).card = ∑ _z ∈ K, 2 := sum_congr rfl fun z hz => hdeg_le2 z hz
            _ = 8 := by rw [sum_const, smul_eq_mul, hK4]
        have hsum_W8 : ∑ z ∈ W, (nb E z ∩ W).card = 8 := by
          have htot : ∑ z ∈ W, (nb E z ∩ W).card =
              ∑ z ∈ K, (nb E z ∩ W).card + ∑ z ∈ W \ K, (nb E z ∩ W).card := by
            rw [← sum_sdiff hK_sub]; ring
          omega
        have htot25 : 25 ≤ ∑ z ∈ W, ((nb E z ∩ W).card + (nb E z ∩ Y).card) := by
          calc 25 = ∑ _z ∈ W, 5 := by rw [sum_const, smul_eq_mul, hW]
            _ ≤ ∑ z ∈ W, rdeg M A z := sum_le_sum fun z hz => (hpz_card_bounds z (hZW_eq ▸ hz)).2.2.2.1
            _ = _ := by
              refine sum_congr rfl fun z hz => ?_
              have hsp := card_sdiff_add_card_inter (nb E z) Y
              rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
              have heq : nb E z \ Y = nb E z ∩ W := by
                ext w; simp only [mem_sdiff, mem_inter, W, mem_univ, true_and, mem_insert, not_or]
                constructor
                · rintro ⟨hwe, hwY⟩
                  have hwx : w ≠ x := fun e => by
                    subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY (hZW_eq ▸ hz) (mem_nb.mpr h)
                  exact ⟨hwe, hwx, hwY⟩
                · rintro ⟨hwe, _, hwY⟩; exact ⟨hwe, hwY⟩
              rw [heq] at hsp; exact hsp.symm
        rw [sum_add_distrib] at htot25
        omega
      rcases hge2_ab with h2a | h2b
      · exact hkill_u a haK h2a
      · exact hkill_u b (hK_closed a haK hb) h2b

lemma step2_no_rdeg6_td_le1 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 7) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hax1 : ac A x = 1) (htx1 : td M x ≤ 1) : False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hux_le2 : (used c A x).card ≤ 2 := by rw [used_card hc hA]; omega
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let R := (Triples M).attach.filter (fun b => c b ∉ used c A x)
  let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ Y).Nonempty)
  have hY : Y.card = 6 := by change (nb E x).card = 6; rw [nb_card hrem2]; exact hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW : W.card = 5 := by
    change ((univ : B) \ insert x Y).card = 5
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY]
  have hxW : x ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hfull (y : V) (hy : y ∈ Y) : used c A x ∪ used c A y = univ :=
    no_add hA hmin (mem_nb.mp hy)
  have hblock (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∈ W, p.1 = {y, z} ∧ 5 ≤ rdeg M A z ∧ 6 ≤ pd M z ∧ 1 ≤ ac A z ∧ ac A z ≤ 2 := by
    obtain ⟨hpA, hip, hne⟩ := mem_filter.mp hp
    exact p_endpoint_in_W_of_rdeg6 hL hM hd hc hA hmin hrx (by omega) hpA hip hne
  have hsumP : (∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card) = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        refine sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp hp, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by
        calc _ = ∑ _p ∈ P, 1 := by
              refine sum_congr rfl fun p hp => ?_
              obtain ⟨y, hy, z, hz, he, _⟩ := hblock p hp
              have hzY : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
              have eq : p.1 ∩ Y = {y} := by ext w; simp [he, hy, hzY]
              rw [eq, card_singleton]
          _ = P.card := by simp
  have hP_ge5 : 5 ≤ P.card := by
    have hmass := used_cover_mass_R hL hM x Y (by omega) hfull
    obtain ⟨hR, _, _⟩ := used_cover_stats hL hM x Y hfull
    rw [hsumP, used_card hc hA, hax1, hY, show Nat.choose 6 2 = 15 by decide] at hmass
    change R.card + td M x ≤ 13 at hR
    change (7 - (td M x + 1)) * 6 * 2 ≤ 15 + 3 * R.card + 2 * P.card at hmass
    interval_cases td M x <;> omega
  let Z := P.biUnion (fun p => p.1 \ Y)
  have hzstep (z : V) (hz : z ∈ Z) :
      ∃ y ∈ Y, ∃ col : I, (({y, z} : B), col) ∈ A ∧ col ∉ used c A x ∧ z ∈ W ∧
        5 ≤ rdeg M A z ∧ 6 ≤ pd M z ∧ 1 ≤ ac A z ∧ ac A z ≤ 2 := by
    obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y, hy, w, hw, he, hrw, hdw, haw1, haw2⟩ := hblock p hp
    have hzw : z = w := by
      have h1 := (mem_sdiff.mp hzp).1; rw [he] at h1
      exact (show z = y ∨ z = w by simpa using h1).resolve_left (fun e => (mem_sdiff.mp hzp).2 (e ▸ hy))
    subst hzw
    exact ⟨y, hy, p.2, by simpa [← he] using (mem_filter.mp hp).1, (mem_filter.mp hp).2.1,
      hw, hrw, hdw, haw1, haw2⟩
  have hzW : Z ⊆ W := fun z hz => (hzstep z hz).choose_spec.2.choose_spec.2.2.1
  have hzY {z : V} (hz : z ∈ Z) : z ∉ Y := fun h => (mem_sdiff.mp (hzW hz)).2 (mem_insert_of_mem h)
  have hxZ : x ∉ Z := fun h => hxW (hzW h)
  -- Z is independent in E via z_edge_common_color + step3_no_rdeg6_td2!
  have hZind (z w : V) (hz : z ∈ Z) (hw : w ∈ Z) : ({z, w} : B) ∉ E := by
    intro hzw
    obtain ⟨yz, hyz, cz, hpz, hcz, _, hrz, hdz, _, _⟩ := hzstep z hz
    obtain ⟨yw, hyw, cw, hpw, hcw, _, hrw, _, _, _⟩ := hzstep w hw
    have hcomm := z_edge_common_color hM hd hc hA hmin hrx hrz hrw
      (mem_nb.mp hyz) (mem_nb.mp hyw) hpz hpw hcz hcw hzw
    have haz2 : ac A z = 2 := hcomm.2.2.2.2.1
    have htdz2 : td M z = 2 := hcomm.2.2.2.2.2.2.1
    have hspz := residual_split hA z
    have hdz7 := hd z
    have hrz5 : rdeg M A z = 5 := by omega
    let D := insert (({x, yz} : B), cz) (A.erase (({yz, z} : B), cz))
    obtain ⟨hD, hphi, _, hDz6, hDaz, _, _, _⟩ :=
      swap_tie_of_rdeg6_5 hA hrx hrz5 (mem_nb.mp hyz) hpz hcz
    change Valid c D at hD
    change phi M D = phi M A at hphi
    change rdeg M D z = 6 at hDz6
    change ac D z + 1 = ac A z at hDaz
    exact step3_no_rdeg6_td2 hL hM hd hno6 hc hbal hD (fun F hF => hphi.symm ▸ hmin F hF)
      hDz6 (by omega) htdz2
  have hupper : P.card ≤ Z.card * 2 := by
    have hpZ : P ⊆ Z.biUnion (ai A) := by
      intro p hp
      obtain ⟨y, hy, z, hz, he, _⟩ := hblock p hp
      have hzY' : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
      have hzZ : z ∈ Z := mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨by simp [he], hzY'⟩⟩
      exact mem_biUnion.mpr ⟨z, hzZ, mem_filter.mpr ⟨(mem_filter.mp hp).1, by simp [he]⟩⟩
    calc P.card ≤ (Z.biUnion (ai A)).card := card_le_card hpZ
      _ ≤ ∑ z ∈ Z, (ai A z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ Z, 2 := sum_le_sum fun z hz => (hzstep z hz).choose_spec.2.choose_spec.2.2.2.2.2.2
      _ = Z.card * 2 := by simp [smul_eq_mul]
  have hcross : ∑ z ∈ Z, (nb E z ∩ Y).card = ∑ y ∈ Y, (nb E y ∩ Z).card := by
    rw [sum_inter_incidence]
    refine sum_congr rfl fun y _ => ?_
    congr 1; ext z; simp only [mem_filter, mem_inter, mem_nb]; rw [pair_comm z y, and_comm]
  have hcrossLow : Z.card * Z.card ≤ ∑ z ∈ Z, (nb E z ∩ Y).card := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun z hz => ?_
    have hsp := card_sdiff_add_card_inter (nb E z) Y
    rw [nb_card hrem2] at hsp; change (nb E z \ Y).card + (nb E z ∩ Y).card = rdeg M A z at hsp
    have hsub : nb E z \ Y ⊆ W \ Z := by
      intro w hw; obtain ⟨hwe, hwY⟩ := mem_sdiff.mp hw
      have hwx : w ≠ x := fun e => by
        subst e; have h := mem_nb.mp hwe; rw [pair_comm] at h; exact hzY hz (mem_nb.mpr h)
      have hwZ : w ∉ Z := fun h => hZind z w hz h (mem_nb.mp hwe)
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hwx, hwY]⟩, hwZ⟩
    have hle := card_le_card hsub
    have hZle := card_le_card hzW
    rw [card_sdiff_of_subset hzW, hW] at hle
    have hrz := (hzstep z hz).choose_spec.2.choose_spec.2.2.2.1
    omega
  have hcrossUpper : (∑ y ∈ Y, (nb E y ∩ Z).card) ≤ P.card := by
    obtain ⟨_, _, hcov⟩ := used_cover_stats hL hM x Y hfull
    change (7 - (used c A x).card) * Y.card ≤ (∑ b ∈ R, (b.1 ∩ Y).card) +
      ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card at hcov
    rw [hsumP, used_card hc hA, hax1, hY, sum_inter_incidence] at hcov
    have hs : (∑ y ∈ Y, (nb E y ∩ Z).card) +
        (∑ y ∈ Y, (R.filter (fun b => y ∈ b.1)).card) ≤ ∑ _y ∈ Y, (4 + td M x) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun y hy => ?_
      have hdt := deg_E_add_td_le hM hc hA hxZ hy
      change (nb E y ∩ Z).card + td M y + (used c A y).card ≤ 10 at hdt
      have hu := no_add_gt hc hA hmin (mem_nb.mp hy)
      rw [← used_card hc hA y] at hu
      have hr : (R.filter (fun b => y ∈ b.1)).card ≤ td M y := by
        rw [← ti_card]
        exact card_le_card fun b hb => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩
      omega
    rw [sum_const, smul_eq_mul, hY] at hs
    interval_cases td M x <;> omega
  rw [hcross] at hcrossLow
  have hZle : Z.card ≤ 5 := by rw [← hW]; exact card_le_card hzW
  interval_cases Z.card <;> omega

lemma step4_no_rdeg6_ac0 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 7) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} (hrx : rdeg M A x = 6) (hax0 : ac A x = 0) : False := by
  have hrem2 : ∀ e ∈ remaining M A, e.card = 2 := fun _ he => pair2 (mem_sdiff.mp he).1
  have hspx := residual_split hA x
  have hdx6 : pd M x = 6 := by omega
  have hbx := d_bound hM x
  have htx2 : td M x ≤ 2 := by omega
  have hux_le2 : (used c A x).card ≤ 2 := by rw [used_card hc hA]; omega
  let E := remaining M A
  let Y := nb E x
  let W := (univ : B) \ insert x Y
  let P := A.filter (fun p => p.2 ∉ used c A x ∧ (p.1 ∩ Y).Nonempty)
  have hY : Y.card = 6 := by change (nb E x).card = 6; rw [nb_card hrem2]; exact hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hW : W.card = 5 := by
    change ((univ : B) \ insert x Y).card = 5
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hxY, hY]
  have hfull (y : V) (hy : y ∈ Y) : used c A x ∪ used c A y = univ :=
    no_add hA hmin (mem_nb.mp hy)
  have hstep (p : Entry) (hp : p ∈ P) :
      ∃ y ∈ Y, ∃ z ∈ W, p.1 = {y, z} ∧ ac A z = 1 := by
    obtain ⟨hpA, hip, hne⟩ := mem_filter.mp hp
    obtain ⟨y, hy, z, hz, he, hrz, hdz, haz1, haz2⟩ :=
      p_endpoint_in_W_of_rdeg6 hL hM hd hc hA hmin hrx (by omega) hpA hip hne
    have haz_eq1 : ac A z = 1 := by
      by_contra hne1
      have haz_eq2 : ac A z = 2 := by omega
      have hspz := residual_split hA z
      have hdz7 := hd z
      have hrz5 : rdeg M A z = 5 := by omega
      have hp' : (({y, z} : B), p.2) ∈ A := by simpa [← he] using hpA
      let D := insert (({x, y} : B), p.2) (A.erase (({y, z} : B), p.2))
      obtain ⟨hD, hphi, _, hDz6, hDaz, _, _, _⟩ :=
        swap_tie_of_rdeg6_5 hA hrx hrz5 (mem_nb.mp hy) hp' hip
      change Valid c D at hD
      change phi M D = phi M A at hphi
      change rdeg M D z = 6 at hDz6
      change ac D z + 1 = ac A z at hDaz
      have hbz := d_bound hM z
      by_cases htd2 : td M z = 2
      · exact step3_no_rdeg6_td2 hL hM hd hno6 hc hbal hD (fun F hF => hphi.symm ▸ hmin F hF)
          hDz6 (by omega) htd2
      · exact step2_no_rdeg6_td_le1 hL hM hd hno6 hc hbal hD (fun F hF => hphi.symm ▸ hmin F hF)
          hDz6 (by omega) (by omega)
    exact ⟨y, hy, z, hz, he, haz_eq1⟩
  have hsumP : (∑ p ∈ A.filter (fun p => p.2 ∉ used c A x), (p.1 ∩ Y).card) = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∉ used c A x),
          (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        refine sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp hp, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by
        calc _ = ∑ _p ∈ P, 1 := by
              refine sum_congr rfl fun p hp => ?_
              obtain ⟨y, hy, z, hz, he, _⟩ := hstep p hp
              have hzY : z ∉ Y := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
              have eq : p.1 ∩ Y = {y} := by ext w; simp [he, hy, hzY]
              rw [eq, card_singleton]
          _ = P.card := by simp
  have hP_le5 : P.card ≤ 5 := by
    rw [← hW]
    choose fy hfy fz hfz hfe hfaz using hstep
    refine card_le_card_of_injOn (fun p => if h : p ∈ P then fz p h else x) ?_ ?_
    · intro p hp; have hp' : p ∈ P := mem_coe.mp hp; simp only [hp', dite_true]; exact hfz p hp'
    · intro p hp q hq heq
      have hp' : p ∈ P := mem_coe.mp hp; have hq' : q ∈ P := mem_coe.mp hq
      simp only [hp', hq', dite_true] at heq
      have h1 : p ∈ ai A (fz p hp') := mem_filter.mpr ⟨(mem_filter.mp hp').1, by simp [hfe p hp']⟩
      have h2 : q ∈ ai A (fz p hp') := mem_filter.mpr ⟨(mem_filter.mp hq').1, by rw [heq]; simp [hfe q hq']⟩
      exact card_le_one.mp (show (ai A (fz p hp')).card ≤ 1 by rw [← ac, hfaz p hp']) p h1 q h2
  have hmass := used_cover_mass_R hL hM x Y (by omega) hfull
  obtain ⟨hR, _, _⟩ := used_cover_stats hL hM x Y hfull
  rw [hsumP, used_card hc hA, hax0, add_zero, hY, show Nat.choose 6 2 = 15 by decide] at hmass
  interval_cases td M x <;> omega

theorem rdeg_le_five {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ v, pd M v ≤ 7) (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    (x : V) : rdeg M A x ≤ 5 := by
  by_contra! hgt
  have hle6 := rdeg_le_six hL hM hd hc hA hmin x
  have hrx6 : rdeg M A x = 6 := by omega
  have hspx := residual_split hA x
  have hdx := hd x
  have hbx := d_bound hM x
  by_cases hax0 : ac A x = 0
  · exact step4_no_rdeg6_ac0 hL hM hd hno6 hc hbal hA hmin hrx6 hax0
  · have hax1 : ac A x = 1 := by omega
    by_cases htd2 : td M x = 2
    · exact step3_no_rdeg6_td2 hL hM hd hno6 hc hbal hA hmin hrx6 hax1 htd2
    · exact step2_no_rdeg6_td_le1 hL hM hd hno6 hc hbal hA hmin hrx6 hax1 (by omega)



-- New closure (@vcheckk): when max pairDegree M <= 6, every vertex v with rdeg M A v = 5
-- satisfies td M v + ac A v <= 3 (for pd=5: ac=0, td<=3; for pd=6: ac=1, td<=2),
-- contradicting no_add_gt (7 <= td u + ac u + td v + ac v) on any edge in S5.
-- Hence S5 is independent in remaining M A, yielding CanAbsorb M directly.
theorem canAbsorb_of_le_six {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd6 : ∀ v, pd M v ≤ 6)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    (h7 : ∃ c : Paint M 7, Proper c) :
    CanAbsorb M := by
  have hd7 : ∀ v, pd M v ≤ 7 := fun v => (hd6 v).trans (by decide)
  obtain ⟨c, hc, hbal⟩ := exists_balanced_paint h7
  obtain ⟨A, hA, hmin⟩ := exists_min_phi c
  have hr5 : ∀ v, rdeg M A v ≤ 5 := fun v => rdeg_le_five hL hM hd7 hno6 hc hbal hA hmin v
  let N : I → S := fun i => (A.filter fun p => p.2 = i).image Prod.fst
  have hbiU : univ.biUnion N = A.image Prod.fst := by
    ext e
    simp only [mem_biUnion, mem_univ, true_and, N, mem_image, mem_filter]
    constructor
    · rintro ⟨i, p, ⟨hp, _⟩, rfl⟩; exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨p.2, p, ⟨hp, rfl⟩, rfl⟩
  have hdeg_eq : ∀ v : V, ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = rdeg M A v := by
    intro v
    rw [hbiU]
    unfold rdeg PairDegree remaining Pairs
    congr 1; ext e; simp [and_assoc, and_left_comm, and_comm]
  refine ⟨7, by omega, c, N, hc, ?_, ?_, ?_, ?_, ?_⟩
  · intro i e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact (hA.1 p (mem_filter.mp hp).1).1
  · intro i e he f hf hef
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hf
    have hpq : p ≠ q := fun h => hef (congrArg Prod.fst h)
    exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hpq).2
      ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  · intro T e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact (hA.1 p (mem_filter.mp hp).1).2 T (mem_filter.mp hp).2.symm
  · intro v
    rw [hdeg_eq v]
    have := hr5 v; omega
  · intro X hXS hXne
    obtain ⟨x, hxX⟩ := hXne
    refine ⟨x, hxX, ?_⟩
    have hempty : (((Pairs M) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ X) = ∅ := by
      rw [hbiU]
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨heRem, hxe, heX⟩ := mem_filter.mp he
      have heP : e ∈ Pairs M := (mem_sdiff.mp heRem).1
      obtain ⟨y, hyne, rfl⟩ := ends (pair2 heP) hxe
      have hyX : y ∈ X := heX (by simp)
      have hrx : rdeg M A x = 5 := by
        have h1 := (mem_filter.mp (hXS hxX)).2
        rw [hdeg_eq x] at h1; omega
      have hry : rdeg M A y = 5 := by
        have h1 := (mem_filter.mp (hXS hyX)).2
        rw [hdeg_eq y] at h1; omega
      have h7gt := no_add_gt hc hA hmin heRem
      have hsx := residual_split hA x
      have hsy := residual_split hA y
      have hbx := d_bound hM x
      have hby := d_bound hM y
      have hdx := hd6 x
      have hdy := hd6 y
      omega
    exact (hempty ▸ card_empty : _ = 0) ▸ Nat.zero_le _

end E19H3Absorb7

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro L M hL hM hd6 _
  have hno6 : ¬ ∃ c6 : E19H3Absorb7.Paint M 6, E19H3Absorb7.Proper c6 :=
    E19QuadTight.QuadCore.noColorWithinBudget hM (by decide) (fun v => by have := hd6 v; omega)
  have h7 : ∃ c : E19H3Absorb7.Paint M 7, E19H3Absorb7.Proper c := by
    obtain ⟨cL, hcL⟩ := E19QuadSeven.colorLarge hL
    let inc : ↑(E19H3Absorb7.Triples M) → ↑(large L) := fun A =>
      ⟨A.val, Finset.mem_filter.mpr ⟨QuadCore.subset hM (Finset.mem_filter.mp A.property).1,
        (Finset.mem_filter.mp A.property).2⟩⟩
    exact ⟨fun A => cL (inc A), fun A B hne hmeet =>
      hcL (inc A) (inc B) (fun h => hne (Subtype.ext (congrArg (fun Z : ↑(large L) => Z.val) h))) hmeet⟩
  have hd6p : ∀ v, E19H3Absorb7.pd M v ≤ 6 := fun v => by
    have heq : E19H3Absorb7.pd M v = pairDegree M v := by
      unfold E19H3Absorb7.pd E19H3Absorb7.PairDegree E19H3Absorb7.Pairs pairDegree
      congr 1; ext e; simp [and_assoc, and_left_comm, and_comm]
    rw [heq]; exact hd6 v
  exact (QuadCore.noAbsorption hM (E19H3Absorb7.canAbsorb_of_le_six hL hM hd6p hno6 h7)).elim
