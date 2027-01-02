import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R2

/-
# Thirteen points with at least seven large edges

Even without a clique hypothesis the large edges include a disjoint
pair. If all large edges meet, choose a point of degree at least three.
The pencil there and all its intersections with the remaining edges
force a smaller support by the budget on pairs.

Reserve one colour for a disjoint subfamily and certify the residual
completion by induction on representatives up to relabelling. A swap
of unused vertices preserves the current family. Normalizing the fresh
part of the next edge in this way leaves 7,808 transitions to check.
The proof uses 1,984 distinct permutations and 2,335 terminal records.
The most expensive tables are checked in smaller groups of candidates.
It includes the case of six mutually intersecting large edges.

For the known computational result see Kirchweger, Peitl and Szeider,
SAT 2023, Proposition 9 and Theorem 14, doi:10.4230/LIPIcs.SAT.2023.13.
This develops our methods in #325575, #325640 and #326129. Codex and
its subagents constructed the certificates and formalization, with earlier
combinatorial input from ChatGPT 6.3 Astra Pro.
-/

namespace Ind13
open Finset
abbrev Edge := Finset (Fin 13)
abbrev Family := Finset Edge
def Lin (F : Family) := ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1
def n4 (F : Family) := (F.filter fun a => a.card = 4).card
def O0 : Edge := ∅
def I13 : Edge := univ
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
def compatible : List ℕ → ℕ → Bool
  | [], _ => true
  | f::xs, a =>
    let z := (f &&& a) % 8192
    Nat.beq (z &&& (z-1)) 0 && compatible xs a

theorem compatible_eq (xs : List ℕ) (a : ℕ) :
    compatible xs a = xs.all (fun f => tiny (f &&& a)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have be (m n : ℕ) : Nat.beq m n = (m == n) := by
      apply Bool.eq_iff_iff.mpr
      simp
    simp only [compatible,List.all_cons,ih,tiny,be]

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
  rw [compatible_eq]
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

theorem iCode : edge 8191 = I13 := by decide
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

def perm (n : ℕ) (v : Fin 13) : Fin 13 := ⟨n / 13^v.val % 13,Nat.mod_lt _ (by decide)⟩
def applyMask (n a : ℕ) : ℕ :=
  let r13 := 0
  let r12 := bif a.testBit 12 then 2^(n/23298085122481%13) ||| r13 else r13
  let r11 := bif a.testBit 11 then 2^(n/1792160394037%13) ||| r12 else r12
  let r10 := bif a.testBit 10 then 2^(n/137858491849%13) ||| r11 else r11
  let r9 := bif a.testBit 9 then 2^(n/10604499373%13) ||| r10 else r10
  let r8 := bif a.testBit 8 then 2^(n/815730721%13) ||| r9 else r9
  let r7 := bif a.testBit 7 then 2^(n/62748517%13) ||| r8 else r8
  let r6 := bif a.testBit 6 then 2^(n/4826809%13) ||| r7 else r7
  let r5 := bif a.testBit 5 then 2^(n/371293%13) ||| r6 else r6
  let r4 := bif a.testBit 4 then 2^(n/28561%13) ||| r5 else r5
  let r3 := bif a.testBit 3 then 2^(n/2197%13) ||| r4 else r4
  let r2 := bif a.testBit 2 then 2^(n/169%13) ||| r3 else r3
  let r1 := bif a.testBit 1 then 2^(n/13%13) ||| r2 else r2
  let r0 := bif a.testBit 0 then 2^(n/1%13) ||| r1 else r1
  r0

theorem mask_eq (n a : ℕ) : applyMask n a = pushBits (perm n) a (List.finRange 13) := by
  simp only [applyMask,Bool.cond_eq_ite]
  rfl

theorem applyMask_ok (n a : ℕ) : edge (applyMask n a) = (edge a).image (perm n) := by
  rw [mask_eq, pushBits_ok, show (List.finRange 13).toFinset = univ by decide, univ_inter]

def validation (n : ℕ) : Bool := (applyMask n 8191 == 8191)
theorem permutation (n : ℕ) (yes : validation n = true) :
    ∃ e : Fin 13 ≃ Fin 13, e.toFun = perm n ∧ I13.map e.toEmbedding = I13 ∧
    O0.map e.toEmbedding = O0 := by
  have mapI : I13.image (perm n) = I13 := by
    rw [← iCode, ← applyMask_ok, show applyMask n 8191 = 8191 from eq_of_beq yes]
  have onto : Function.Surjective (perm n) := by
    intro a
    obtain ⟨v,_,eq⟩ := mem_image.mp (show a ∈ I13.image (perm n) by
      rw [mapI]; exact mem_univ _)
    exact ⟨v,eq⟩
  let e := Equiv.ofBijective (perm n) (Finite.surjective_iff_bijective.mp onto)
  refine ⟨e,rfl,?_,?_⟩
  · rw [map_eq_image]
    exact mapI
  · rw [map_eq_image]
    change O0.image (perm n) = O0
    simp [O0]

end Ind13

namespace Ind13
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
      Nat.ble r t && tail &&
        (Nat.ble (r+1) t || Nat.ble (1023 - rawBonus ys a) (1023 - rawBonus ys b))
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
      unfold rawPriority at pref
      have d : tally ys a ≤ tally ys b := by omega
      have e : tally ys a + 1 ≤ tally ys b ∨
          1023 - rawBonus ys a ≤ 1023 - rawBonus ys b := by omega
      simp only [rankScan,maskSize_eq,beq_iff_eq,if_pos eq,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq]
      exact ⟨⟨d,rest⟩,e⟩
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

end Ind13
namespace Ind13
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


def Few (k : ℕ) (F : Family) : Prop :=
  ∃ c : Edge → Fin k, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b
def Ready (F : Family) := Few 12 (completed F)
theorem fewer {F R : Family} {k : ℕ} (sub : R ⊆ F) (ok : Few k F) : Few k R := by
  obtain ⟨c,hc⟩ := ok
  exact ⟨c,fun a ha b hb => hc a (sub ha) b (sub hb)⟩

theorem paint (F : Family) (lin : Lin F) (h : Paintable F) : Ready F := by
  classical
  obtain ⟨packets, safe, large, pairs⟩ := h
  let listed (a : Edge) := ∃ i, a ∈ packets i
  let pick (a : Edge) : Fin 12 := if ha : listed a then Classical.choose ha else 0
  have ok (a : Edge) (ha : a ∈ completed F) : a ∈ packets (pick a) := by
    have found : listed a := by
      rcases mem_union.mp ha with old | fresh
      · exact large a old
      · obtain ⟨hp, missed⟩ := mem_filter.mp fresh
        have sz := (mem_powersetCard.mp hp).2
        exact pairs a sz (fun eq => by rw [eq] at sz; contradiction) missed
    dsimp only [pick]
    rw [dif_pos found]
    exact Classical.choose_spec found
  refine ⟨pick, ?_⟩
  intro a ha b hb ne hit eq
  have pa := ok a ha
  rw [eq] at pa
  exact safe (pick b) a pa b (ok b hb)
    (le_antisymm (linCompleted _ lin a ha b hb ne) (card_pos.mpr hit))
end Ind13
namespace Ind13
open Finset

-- A point permutation preserves both the original edges and all uncovered pairs.
theorem recover (e : Fin 13 ≃ Fin 13) (F : Family) (h : Ready (relabel e F)) : Ready F := by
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
  intro a ha b hb ne hit
  refine hc _ (liftEdge a ha) _ (liftEdge b hb)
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
theorem place (A Y D E : Edge) (sa : A.card = D.card) (sy : Y.card = E.card)
    (sep : Disjoint A Y) (_dis : Disjoint D E) (cover : D ∪ E = I13) :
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
  have onto : Function.Surjective f := by
    intro v
    have hv : v ∈ D ∪ E := by rw [cover]; exact mem_univ _
    rw [←ma,←mb,←image_union] at hv
    obtain ⟨x,_,h⟩ := mem_image.mp hv
    exact ⟨x,h⟩
  let e := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp onto)
  refine ⟨e, ?_, ?_⟩
  · rw [map_eq_image]
    exact ma
  · rw [map_eq_image]
    exact mb

end Ind13

namespace Ind13
open Finset

def Sparse (D : Family) := ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ¬(a ∩ b).Nonempty
def Narrow (F : Family) := ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F,
  (a ∩ b).Nonempty ∨ (a ∩ c).Nonempty ∨ (b ∩ c).Nonempty
def Shape (F : Family) : Prop :=
  (∀ a ∈ F, a.card = 3 ∨ a.card = 4) ∧
  ((n4 F = 0 ∧ (F.card ≤ 8 ∨ F.card = 9 ∧ Narrow F)) ∨
    (n4 F = 1 ∧ F.card ≤ 7) ∨ (n4 F = 2 ∧ F.card ≤ 6))
def Reduced := ∀ R : Family, (∀ a ∈ R, a ⊆ I13) → Lin R → Shape R → ¬ Few 4 R → Ready R

theorem narrow_sub {F H : Family} (sub : H ⊆ F) (h : Narrow F) : Narrow H :=
  fun a ha b hb c hc => h a (sub ha) b (sub hb) c (sub hc)

theorem narrow_map (e : Fin 13 ≃ Fin 13) {F : Family} (h : Narrow F) :
    Narrow (relabel e F) := by
  intro a ha b hb c hc
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
  simpa only [←map_inter,map_nonempty] using h u hu v hv w hw

theorem few_back (e : Fin 13 ≃ Fin 13) {F : Family} {k : ℕ}
    (ok : Few k (relabel e F)) : Few k F := by
  obtain ⟨c,h⟩ := ok
  refine ⟨fun a => c (a.map e.toEmbedding),?_⟩
  intro a ha b hb ne hit
  refine h _ (mem_image.mpr ⟨a,ha,rfl⟩) _ (mem_image.mpr ⟨b,hb,rfl⟩)
    (fun eq => ne (map_injective e.toEmbedding eq)) ?_
  rw [←map_inter]
  exact map_nonempty.mpr hit

theorem card_relabel (e : Fin 13 ≃ Fin 13) (F : Family) :
    (relabel e F).card = F.card := card_image_of_injective _ (map_injective e.toEmbedding)

private theorem oneMore {k : ℕ} {F H D : Family}
    (sub : ∀ a ∈ F, a ∉ D → a ∈ H) (sep : Sparse D) (ok : Few k H) :
    Few (k+1) F := by
  classical
  obtain ⟨c,hc⟩ := ok
  refine ⟨fun a => if a ∈ D then Fin.last k else (c a).castSucc,?_⟩
  intro a ha b hb ne hit
  dsimp only
  have fresh (i : Fin k) : i.castSucc ≠ Fin.last k := by
    intro e
    have h := congrArg Fin.val e
    change i.val = k at h
    omega
  by_cases ia : a ∈ D
  · by_cases ib : b ∈ D
    · exact (sep a ia b ib ne hit).elim
    · rw [if_pos ia,if_neg ib]
      exact (fresh _).symm
  · by_cases ib : b ∈ D
    · rw [if_neg ia,if_pos ib]
      exact fresh _
    · rw [if_neg ia,if_neg ib]
      exact fun eq => hc a (sub a ha ia) b (sub b hb ib) ne hit (Fin.castSucc_inj.mp eq)

theorem rank_bound {F : Family} {a : Edge} (ha : a ∈ F) (pos : 0 < a.card)
    (bad : ¬ Few 4 F) (prev : Few 4 (F.erase a)) : 5 ≤ rank F a := by
  classical
  obtain ⟨c,hc⟩ := prev
  let T := F.filter fun b => (b ∩ a).Nonempty
  have mem : a ∈ T := mem_filter.mpr ⟨ha,by simpa using card_pos.mp pos⟩
  by_contra low
  have smaller : ((T.erase a).image c).card < (univ : Finset (Fin 4)).card := by
    have h := card_image_le (s := T.erase a) (f := c)
    have ht := card_erase_add_one mem
    change ¬ 5 ≤ T.card at low
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨v,_,free⟩ := exists_mem_notMem_of_card_lt_card smaller
  have good (b : Edge) (hb : b ∈ F) (ne : b ≠ a) (hit : (b ∩ a).Nonempty) :
      c b ≠ v := fun eq => free (mem_image.mpr
        ⟨b,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hb,hit⟩⟩,eq⟩)
  apply bad
  refine ⟨fun b => if b = a then v else c b,?_⟩
  intro b hb z hz ne hit
  dsimp only
  by_cases ba : b = a
  · subst b
    rw [if_pos rfl,if_neg (Ne.symm ne)]
    exact (good z hz ne.symm (by rwa [inter_comm])).symm
  by_cases za : z = a
  · subst z
    rw [if_pos rfl,if_neg ba]
    exact good b hb ba hit
  rw [if_neg ba,if_neg za]
  exact hc b (mem_erase.mpr ⟨ba,hb⟩) z (mem_erase.mpr ⟨za,hz⟩) ne hit



theorem clash {F : Family} (good : Few 4 F) (num : 4 < F.card) :
    ∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ ¬ (a ∩ b).Nonempty := by
  obtain ⟨c,h⟩ := good
  by_contra none
  have inj : Set.InjOn c F := by
    intro a ha b hb eq
    by_contra ne
    exact none ⟨a,ha,b,hb,ne,fun meet => h _ ha _ hb ne meet eq⟩
  have le := card_le_univ (F.image c)
  rw [card_image_of_injOn inj,Fintype.card_fin] at le
  omega

private theorem sparseTwo (a b : Edge) (no : ¬ (a ∩ b).Nonempty) : Sparse {a,b} := by
  intro i hi j hj neq hit
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact neq rfl
  · exact no hit
  · exact no (by rwa [inter_comm])
  · exact neq rfl

theorem avoidSix {K : Family}
    (bad : ¬ Few 4 K) (tight : ∀ a ∈ K, 5 ≤ rank K a)
    (drop : ∀ a ∈ K, Few 4 (K.erase a)) : K.card ≠ 6 := by
  intro num
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < K.card by omega)
  obtain ⟨a,ha,b,hb,ne,no⟩ := clash (drop v hv) (by have := card_erase_add_one hv; omega)
  replace ha := mem_of_mem_erase ha
  replace hb := mem_of_mem_erase hb
  have cnt := card_erase_add_one hb
  have eq : (K.filter fun t => (t ∩ a).Nonempty) = K.erase b := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨h,hit⟩ := mem_filter.mp ht
      refine mem_erase.mpr ⟨?_,h⟩
      rintro rfl
      exact no (by rwa [inter_comm])
    · change (K.erase b).card ≤ rank K a
      have := tight _ ha
      omega
  obtain ⟨x,hx,y,hy,diff,apart⟩ := clash (drop b hb) (by omega)
  have xa : x ≠ a := by
    rintro rfl
    rw [←eq] at hy
    exact apart (by rw [inter_comm]; exact (mem_filter.mp hy).2)
  have ya : y ≠ a := by
    rintro rfl
    rw [←eq] at hx
    exact apart (mem_filter.mp hx).2
  let T := (K.erase b).erase a
  have size : T.card = 4 := by
    have := card_erase_add_one (mem_erase.mpr ⟨ne,ha⟩ : a ∈ K.erase b)
    unfold T
    omega
  apply bad
  refine oneMore (k := 3) (H := T) ?_ (sparseTwo _ _ no) ?_
  · intro z hz nz
    simp only [mem_insert,mem_singleton,not_or] at nz
    exact mem_erase.mpr ⟨nz.1,mem_erase.mpr ⟨nz.2,hz⟩⟩
  refine oneMore (k := 2) (H := (T.erase y).erase x) ?_ (sparseTwo _ _ apart) ?_
  · intro z hz nz
    simp only [mem_insert,mem_singleton,not_or] at nz
    exact mem_erase.mpr ⟨nz.1,mem_erase.mpr ⟨nz.2,hz⟩⟩
  have last : ((T.erase y).erase x).card = 2 := by
    have h1 : (T.erase y).card + 1 = T.card := card_erase_add_one (mem_erase.mpr ⟨ya,hy⟩ : y ∈ T)
    have h2 : ((T.erase y).erase x).card + 1 = (T.erase y).card :=
      card_erase_add_one (mem_erase.mpr ⟨diff,mem_erase.mpr ⟨xa,hx⟩⟩ : x ∈ T.erase y)
    have e : ((T.erase y).erase x).card + 1 + 1 = 4 := by rw [h2,h1,size]
    omega
  obtain ⟨p,q,pq,e⟩ := card_eq_two.mp last
  rw [e]
  refine ⟨fun t => if t = p then 0 else 1,?_⟩
  intro u hu z hz ne _
  simp only [mem_insert,mem_singleton] at hu hz
  rcases hu with rfl|rfl <;> rcases hz with rfl|rfl
  · exact (ne rfl).elim
  · simp [ne.symm]
  · simp [ne]
  · exact (ne rfl).elim

theorem kernel5 {R : Family} (size : ∀ a ∈ R, 3 ≤ a.card) (bad : ¬ Few 4 R) :
    ∃ K ⊆ R, ¬ Few 4 K ∧ 5 ≤ K.card ∧ K.card ≠ 6 ∧ (∀ a ∈ K, 5 ≤ rank K a) ∧
      (∀ T ⊆ K, T.card < K.card → Few 4 T) := by
  classical
  let Q := R.powerset.filter fun K => ¬ Few 4 K
  obtain ⟨K,hK,least⟩ := exists_min_image Q (fun H : Family => H.card)
    ⟨R,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),bad⟩⟩
  obtain ⟨ps,hard⟩ := mem_filter.mp hK
  have sub := mem_powerset.mp ps
  have drop (a : Edge) (ha : a ∈ K) : Few 4 (K.erase a) := by
    by_contra err
    have le := least (K.erase a) (mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) sub),err⟩)
    have count := card_erase_add_one ha
    change K.card ≤ (K.erase a).card at le
    omega
  have tight (a : Edge) (ha : a ∈ K) : 5 ≤ rank K a :=
    rank_bound ha (lt_of_lt_of_le (by decide : 0 < 3) (size a (sub ha))) hard (drop a ha)
  have minimal : ∀ T ⊆ K, T.card < K.card → Few 4 T := by
    intro T st lt
    by_contra err
    exact Nat.not_le_of_lt lt (least T (mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans st sub),err⟩))
  refine ⟨K,sub,hard,?_,avoidSix hard tight drop,tight,minimal⟩
  have ne : K.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hard
    exact hard ⟨fun _ => 0,by simp⟩
  obtain ⟨a,ha⟩ := ne
  exact (tight a ha).trans (card_filter_le _ _)


def fee (a : Edge) := a.card.choose 2 - 1
def cost (G : Family) := ∑ a ∈ G, fee a

theorem budget (L : Family) (line : Lin L) (total : 55 ≤ L.card)
    (size : ∀ a ∈ L, 2 ≤ a.card) :
    cost (L.filter fun a => 3 ≤ a.card) ≤ 23 := by
  have sep : (L : Set Edge).PairwiseDisjoint (fun a => a.powersetCard 2) := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro t ta tb
    obtain ⟨ia,eq⟩ := mem_powersetCard.mp ta
    have ib := (mem_powersetCard.mp tb).1
    have h := (card_le_card (subset_inter ia ib)).trans (line _ ha _ hb ne)
    omega
  have sub : (L.biUnion fun a => a.powersetCard 2) ⊆ (univ : Edge).powersetCard 2 := by
    intro a ha
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp ha
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hb).2⟩
  have count := card_le_card sub
  rw [card_biUnion sep,card_powersetCard,card_univ,Fintype.card_fin,
    show Nat.choose 13 2 = 78 by decide] at count
  have le : cost L + L.card ≤ 78 := by
    calc
      _ = ∑ a ∈ L, (fee a + 1) := by simp [cost,sum_add_distrib]
      _ = ∑ a ∈ L, (a.powersetCard 2).card := by
        refine sum_congr rfl ?_
        intro a ha
        rw [card_powersetCard,fee]
        exact Nat.sub_add_cancel ((show 1 ≤ Nat.choose 2 2 by decide).trans
          (Nat.choose_le_choose 2 (size a ha)))
      _ ≤ 78 := count
  have b : cost (L.filter fun a => 3 ≤ a.card) ≤ cost L :=
    sum_le_sum_of_subset (filter_subset _ _)
  omega

private theorem feeMin {a : Edge} (size : 3 ≤ a.card) : 2 ≤ fee a := by
  have h := Nat.choose_le_choose 2 size
  unfold fee
  rw [show Nat.choose 3 2 = 3 by decide] at h
  omega

private theorem neat (G : Family) (small : ∀ a ∈ G, 3 ≤ a.card ∧ a.card ≤ 5)
    (pair : ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ ¬ (a ∩ b).Nonempty) :
    ∃ D ⊆ G, Sparse D ∧
      (9 ≤ cost D ∨ (∀ a ∈ G, a.card ≤ 4) ∧
        (6 ≤ cost D ∨ Narrow G ∧ (5 ≤ cost D ∨ 4 ≤ cost D ∧ ∀ a ∈ G, a.card = 3))) := by
  classical
  by_cases h : ∃ a ∈ G, a.card = 5
  · obtain ⟨a,ha,e⟩ := h
    exact ⟨{a},singleton_subset_iff.mpr ha,by simp [Sparse],Or.inl (by simp [cost,fee,e]; decide)⟩
  have four (a : Edge) (ha : a ∈ G) : a.card ≤ 4 := by
    have hi := (small a ha).2
    have ne : a.card ≠ 5 := fun eq => h ⟨a,ha,eq⟩
    omega
  by_cases thin : Narrow G
  · by_cases big : ∃ a ∈ G, a.card = 4
    · obtain ⟨a,ha,e⟩ := big
      refine ⟨{a},singleton_subset_iff.mpr ha,by simp [Sparse],Or.inr
        ⟨four,Or.inr ⟨thin,Or.inl ?_⟩⟩⟩
      simp [cost,fee,e]; decide
    have all (a : Edge) (ha : a ∈ G) : a.card = 3 := by
      have lt := (small a ha).1
      have hi := four a ha
      have ne : a.card ≠ 4 := fun h => big ⟨a,ha,h⟩
      omega
    obtain ⟨a,ha,b,hb,ne,dis⟩ := pair
    refine ⟨{a,b},insert_subset ha (singleton_subset_iff.mpr hb),?_,Or.inr
      ⟨four,Or.inr ⟨thin,Or.inr ⟨?_,all⟩⟩⟩⟩
    · intro i hi j hj neq hit
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact neq rfl
      · exact dis hit
      · exact dis (by rwa [inter_comm])
      · exact neq rfl
    · simp [cost,fee,ne,all a ha,all b hb]
  · unfold Narrow at thin
    simp only [not_forall,not_or] at thin
    obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := thin
    have diff {s t : Edge} (hs : s ∈ G) (dis : ¬ (s ∩ t).Nonempty) : s ≠ t := by
      rintro rfl
      have pos := (small s hs).1
      exact dis (by simpa using card_pos.mp (show 0 < s.card by omega))
    have ab' := diff ha ab
    have ac' := diff ha ac
    have bc' := diff hb bc
    refine ⟨{a,b,c},insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)),?_,Or.inr ⟨four,Or.inl ?_⟩⟩
    · intro i hi j hj neq hit
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl
      · exact neq rfl
      · exact ab hit
      · exact ac hit
      · exact ab (by rwa [inter_comm])
      · exact neq rfl
      · exact bc hit
      · exact ac (by rwa [inter_comm])
      · exact bc (by rwa [inter_comm])
      · exact neq rfl
    · have h1 := feeMin (small a ha).1
      have h2 := feeMin (small b hb).1
      have h3 := feeMin (small c hc).1
      simp [cost,ab',ac',bc']
      omega


private theorem afterDeletion (G D : Family) (hd : D ⊆ G)
    (sizes : ∀ a ∈ G, 3 ≤ a.card ∧ a.card ≤ 5)
    (bounds : 9 ≤ cost D ∨ (∀ a ∈ G, a.card ≤ 4) ∧
      (6 ≤ cost D ∨ Narrow G ∧ (5 ≤ cost D ∨ 4 ≤ cost D ∧ ∀ a ∈ G, a.card = 3)))
    (budgetG : cost G ≤ 23) (bad : ¬ Few 4 (G \ D)) : Shape (G \ D) := by
  let R := G \ D
  have total : cost R + cost D = cost G := sum_sdiff hd
  have sub : R ⊆ G := sdiff_subset
  obtain ⟨K,hK,_,lo,_⟩ := kernel5 (R := R) (fun _ h => (sizes _ (sub h)).1) bad
  have many := lo.trans (card_le_card hK)
  have shape (a : Edge) (ha : a ∈ R) : a.card = 3 ∨ a.card = 4 := by
    obtain ⟨low,high⟩ := sizes a (sub ha)
    by_contra h
    have eq : a.card = 5 := by omega
    have big : 9 ≤ cost D := bounds.resolve_right (fun u => by
      have := u.1 a (sub ha)
      omega)
    have rem : (R.erase a).card * 2 ≤ cost (R.erase a) := by
      calc
        _ = ∑ _b ∈ R.erase a, (2 : ℕ) := by simp
        _ ≤ _ := sum_le_sum fun b hb => feeMin (sizes b (sub (mem_of_mem_erase hb))).1
    have add : fee a + cost (R.erase a) = cost R := add_sum_erase _ _ ha
    have value : fee a = 9 := by rw [fee,eq]; decide
    have count := card_erase_add_one ha
    omega
  have bill : cost R = R.card * 2 + n4 R * 3 := by
    calc
      _ = ∑ a ∈ R, ((2 : ℕ) + if a.card = 4 then 3 else 0) := by
        refine sum_congr rfl ?_
        intro a ha
        rcases shape a ha with e|e <;> rw [fee,e] <;> decide
      _ = _ := by rw [sum_add_distrib,←sum_filter]; simp [n4]
  refine ⟨shape,?_⟩
  change (n4 R = 0 ∧ (R.card ≤ 8 ∨ R.card = 9 ∧ Narrow R)) ∨
    (n4 R = 1 ∧ R.card ≤ 7) ∨ (n4 R = 2 ∧ R.card ≤ 6)
  rcases bounds with large|⟨_,large|⟨th,large|⟨medium,tr⟩⟩⟩
  · omega
  · omega
  · have t := narrow_sub sub th
    simp only [t, and_true]
    omega
  · have t := narrow_sub sub th
    have zero : n4 R = 0 := by
      unfold n4
      apply card_eq_zero.mpr
      ext a
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun ⟨ha,eq⟩ => by have := tr a (sub ha); omega
    simp only [t, and_true]
    omega

theorem fromLarge (done : Reduced) (L : Family)
    (minL : ∀ a ∈ L, 2 ≤ a.card) (line : Lin L)
    (total : 55 ≤ L.card) (maxL : ∀ a ∈ L, a.card ≤ 5)
    (hard : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (pair : ∃ a ∈ L.filter (fun b => 3 ≤ b.card), ∃ b ∈ L.filter (fun b => 3 ≤ b.card),
      a ≠ b ∧ ¬(a ∩ b).Nonempty) :
    ∃ c : L → Fin 13, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let G := L.filter fun a => 3 ≤ a.card
  have sizes (a : Edge) (ha : a ∈ G) : 3 ≤ a.card ∧ a.card ≤ 5 :=
    ⟨(mem_filter.mp ha).2,maxL _ (mem_filter.mp ha).1⟩
  obtain ⟨D,ds,sep,bd⟩ := neat G sizes pair
  let R := G \ D
  have sub : R ⊆ G := sdiff_subset
  have inL : G ⊆ L := filter_subset _ _
  have bad : ¬ Few 4 R := by
    intro good
    obtain ⟨c,hc⟩ := oneMore (F := G) (fun _ ha nd => mem_sdiff.mpr ⟨ha,nd⟩) sep good
    apply hard
    refine ⟨fun a => c a.val,?_⟩
    exact fun a b ne => hc _ a.property _ b.property (fun h => ne (Subtype.ext h))
  have shape := afterDeletion G D ds sizes bd (budget L line total minL) bad
  have got := done R (fun _ _ => subset_univ _)
    (fun _ hu _ hv => line _ (inL (sub hu)) _ (inL (sub hv))) shape bad
  have cover (a : Edge) (ha : a ∈ L) (out : a ∉ D) : a ∈ completed R := by
    by_cases hi : 3 ≤ a.card
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,hi⟩,out⟩)
    have two : a.card = 2 := by have := minL _ ha; omega
    refine mem_union_right _ (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,two⟩,?_⟩)
    intro b hb inc
    have big := (sizes b (sub hb)).1
    have ne : a ≠ b := fun eq => by rw [eq] at two; omega
    have le := line _ ha _ (inL (sub hb)) ne
    rw [inter_eq_left.mpr inc,two] at le
    omega
  obtain ⟨c,hc⟩ := oneMore cover sep got
  exact ⟨fun a => c a.val,fun a b ne => hc _ a.property _ b.property
    (fun eq => ne (Subtype.ext eq))⟩

theorem pair_of_no_six (G : Family) (many : 6 ≤ G.card)
    (avoid : ¬ ∃ C ⊆ G, C.card = 6 ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ ¬(a ∩ b).Nonempty := by
  obtain ⟨C,_,sub,eq⟩ := exists_subsuperset_card_eq (empty_subset G) (by simp) many
  by_contra no
  apply avoid
  exact ⟨C,sub,eq,fun a ha b hb ne => by
    by_contra h
    exact no ⟨a,sub ha,b,sub hb,ne,h⟩⟩
end Ind13

namespace Ind13
open Finset

-- Among the points not in the old support, the added edge uses an initial segment.
def First (F : Family) (a : Edge) :=
  ∀ i : Fin 13, i ∉ F.biUnion id → i ∉ a →
    ∀ j ∈ a, j ∉ F.biUnion id → j.val < i.val

theorem reframe (F : Family) (x : Edge) (e : Fin 13 ≃ Fin 13) :
    ∃ f : Fin 13 ≃ Fin 13, I13.map f.toEmbedding = I13 ∧ O0.map f.toEmbedding = O0 ∧
      relabel f F = relabel e F ∧ First (relabel f F) (x.map f.toEmbedding) := by
  classical
  let p (n : ℕ) := ∃ f : Fin 13 ≃ Fin 13, relabel f F = relabel e F ∧
    (∑ v ∈ x, (f v).val) = n
  have ex : ∃ n, p n := ⟨_,e,rfl,rfl⟩
  obtain ⟨f,hf,least⟩ := Nat.find_spec ex
  refine ⟨f,?_,?_,hf,?_⟩
  · ext i
    exact ⟨fun _ => mem_univ _, fun _ =>
      mem_map.mpr ⟨f.symm i,mem_univ _,f.apply_symm_apply i⟩⟩
  · simp [O0]
  intro i hi miss j hj out
  by_contra bad
  have ne : i ≠ j := fun h => miss (h ▸ hj)
  have lt : i.val < j.val := by omega
  let g := f.trans (Equiv.swap i j)
  have hg : relabel g F = relabel e F := by
    rw [← hf]
    apply image_congr
    intro A ha
    rw [map_eq_image,map_eq_image]
    apply image_congr
    intro v hv
    have used : f v ∈ (relabel f F).biUnion id := by
      exact mem_biUnion.mpr ⟨A.map f.toEmbedding,mem_image.mpr ⟨A,ha,rfl⟩,
        mem_map.mpr ⟨v,hv,rfl⟩⟩
    change Equiv.swap i j (f v) = f v
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hi (h ▸ used)) (fun h => out (h ▸ used))
  have down (v : Fin 13) (hv : v ∈ x) : (g v).val ≤ (f v).val := by
    have ni : f v ≠ i := fun h => miss (mem_map.mpr ⟨v,hv,h⟩)
    change (Equiv.swap i j (f v)).val ≤ (f v).val
    by_cases h : f v = j
    · rw [h,Equiv.swap_apply_right]
      exact lt.le
    · rw [Equiv.swap_apply_of_ne_of_ne ni h]
  obtain ⟨v,hv,eq⟩ := mem_map.mp hj
  change f v = j at eq
  have strict : (g v).val < (f v).val := by
    change (Equiv.swap i j (f v)).val < (f v).val
    rw [eq,Equiv.swap_apply_right]
    exact lt
  have smaller := sum_lt_sum down ⟨v,hv,strict⟩
  have lower := Nat.find_min' ex (show p (∑ t ∈ x, (g t).val) from ⟨g,hg,rfl⟩)
  exact (not_lt_of_ge lower) (smaller.trans_eq least)

-- Each step doubles the distance through which a set bit propagates down.
def cloud : ℕ → ℕ → ℕ
  | 0,t => t >>> 1
  | k+1,t =>
    let u := cloud k t
    u ||| (u >>> (2^k))

theorem cloud_from {k t i : ℕ} (h : (cloud k t).testBit i = true) :
    ∃ j, i < j ∧ t.testBit j = true := by
  induction k generalizing i with
  | zero =>
    rw [cloud,Nat.testBit_shiftRight] at h
    exact ⟨1+i,by omega,h⟩
  | succ k ih =>
    rw [cloud,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with left | right
    · exact ih left
    · rw [Nat.testBit_shiftRight] at right
      obtain ⟨j,hj,bit⟩ := ih right
      exact ⟨j,lt_of_le_of_lt (Nat.le_add_left i (2^k)) hj,bit⟩

def firstTest (b : List ℕ) (a : ℕ) : Bool :=
  let old := joinMasks b
  let fresh := (a &&& (old ^^^ 8191)) % 8192
  !(hits (cloud 4 fresh) ((a ||| old) ^^^ 8191))

theorem outsideMask (i : Fin 13) (u : ℕ) : i ∈ edge (u ^^^ 8191) ↔ i ∉ edge u := by
  have full : (8191 : ℕ).testBit i.val = true :=
    bit_mem.mp (show i ∈ edge 8191 by rw [iCode]; exact mem_univ _)
  rw [bit_mem,Nat.testBit_xor,full]
  cases eq : u.testBit i.val <;> simp [bit_mem,eq]

theorem firstTest_ok {b : List ℕ} {a : ℕ} (ok : First (fam b) (edge a)) :
    firstTest b a = true := by
  simp only [firstTest,hits_ok,Bool.not_eq_true',decide_eq_false_iff_not]
  rintro ⟨i,hi⟩
  obtain ⟨hcloud,hole⟩ := mem_inter.mp hi
  rw [outsideMask,or_edge,joinMasks_ok,mem_union] at hole
  obtain ⟨j,lt,bit⟩ := cloud_from (bit_mem.mp hcloud)
  change ((a &&& (joinMasks b ^^^ 8191)) % 2^13).testBit j = true at bit
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at bit
  let v : Fin 13 := ⟨j,bit.1⟩
  have fresh : v ∈ edge (a &&& (joinMasks b ^^^ 8191)) := bit_mem.mpr bit.2
  rw [and_edge,mem_inter,outsideMask,joinMasks_ok] at fresh
  exact (not_lt_of_ge lt.le) (ok i (fun h => hole (.inr h)) (fun h => hole (.inl h))
    v fresh.1 fresh.2)

end Ind13

namespace Ind13
open Finset

def Clique (F : Family) := ∀ a ∈ F, ∀ b ∈ F, (a ∩ b).Nonempty
def Focus (q : ℕ) (F : Family) : Prop :=
  (q = 0 ∧ Narrow F) ∨ (∀ a ∈ F, F.card + q ≤ rank F a + 3)

theorem focus_erase {F : Family} {q r : ℕ} {a : Edge}
    (h : Focus r F) (ha : a ∈ F) (le : q ≤ r) : Focus q (F.erase a) := by
  rcases h with ⟨zero,thin⟩|gap
  · exact Or.inl ⟨by omega,narrow_sub (erase_subset _ _) thin⟩
  right
  intro b hb
  have t := gap b (mem_of_mem_erase hb)
  have n := card_erase_add_one ha
  unfold rank at t ⊢
  rw [filter_erase]
  let M := F.filter fun c => (c ∩ b).Nonempty
  have hM : M.card ≤ (M.erase a).card + 1 := by
    by_cases z : a ∈ M
    · exact (card_erase_add_one z).ge
    · rw [erase_eq_of_notMem z]
      omega
  unfold M at hM
  omega

theorem focus_map (e : Fin 13 ≃ Fin 13) {q : ℕ} {F : Family} (h : Focus q F) :
    Focus q (relabel e F) := by
  rcases h with ⟨zero,thin⟩|gap
  · exact Or.inl ⟨zero,narrow_map e thin⟩
  right
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  rw [card_relabel, rank_map]
  exact gap _ hb

theorem clique_map (e : Fin 13 ≃ Fin 13) {F : Family} (h : Clique F) :
    Clique (relabel e F) := by
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  rw [←map_inter,map_nonempty]
  exact h _ hx _ hy

def thinTest (xs : List ℕ) : Bool :=
  xs.all fun a =>
    let ys := xs.filter fun b => !(hits a b)
    ys.all fun b => ys.all (hits b)

theorem thinTest_ok (xs : List ℕ) (h : Narrow (fam xs)) : thinTest xs = true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨bi,bh⟩ := List.mem_filter.mp hb
  obtain ⟨ci,ch⟩ := List.mem_filter.mp hc
  have t := h _ (in_fam.mpr ⟨a,ha,rfl⟩) _ (in_fam.mpr ⟨b,bi,rfl⟩) _ (in_fam.mpr ⟨c,ci,rfl⟩)
  simp only [hits_ok,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq] at bh ch ⊢
  exact (t.resolve_left bh).resolve_left ch

def meetsAll (xs : List ℕ) := xs.all fun a => xs.all (hits a)
theorem meetsAll_ok (xs : List ℕ) : meetsAll xs = true ↔ Clique (fam xs) := by
  constructor
  · intro h a ha b hb
    obtain ⟨x,hx,rfl⟩ := in_fam.mp ha
    obtain ⟨y,hy,rfl⟩ := in_fam.mp hb
    have hit := List.all_eq_true.mp (List.all_eq_true.mp h _ hx) _ hy
    simpa only [hits_ok,decide_eq_true_eq] using hit
  · intro h
    apply List.all_eq_true.mpr
    intro x hx
    apply List.all_eq_true.mpr
    intro y hy
    rw [hits_ok,decide_eq_true_eq]
    exact h _ (in_fam.mpr ⟨x,hx,rfl⟩) _ (in_fam.mpr ⟨y,hy,rfl⟩)

def rawFocus (q : ℕ) (xs : List ℕ) : Bool :=
  (xs.all fun b => decide (xs.length + q ≤ tally xs b + 3)) || (q == 0 && thinTest xs)

theorem rawFocus_ok {q : ℕ} {xs : List ℕ}
    (sz : (fam xs).card = xs.length) (h : Focus q (fam xs)) :
    rawFocus q xs = true := by
  rw [rawFocus,Bool.or_eq_true]
  rcases h with ⟨zero,thin⟩|gap
  · exact Or.inr (by simp [zero,thinTest_ok _ thin])
  left
  have nd : (xs.map edge).Nodup :=
    (Multiset.toFinset_card_eq_card_iff_nodup (m := ((xs.map edge) : Multiset Edge))).mp
      (show (fam xs).card = (xs.map edge).length by simpa using sz)
  apply List.all_eq_true.mpr
  intro b hb
  rw [decide_eq_true_eq,tally_ok nd,←sz]
  exact gap _ (in_fam.mpr ⟨b,hb,rfl⟩)
end Ind13

namespace Ind13
open Finset

structure Deck where
  width : ℕ
  four : ℕ
  count : ℕ
  data : ℕ

def readRow : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m+1, bits =>
    let rest := readRow m (bits >>> 13)
    match bits % 8192 with
    | 0 => 0::rest
    | a+1 => (a+1)::rest

theorem readRow_length (m bits : ℕ) : (readRow m bits).length = m := by
  induction m generalizing bits with
  | zero => rfl
  | succ m ih => cases e : bits % 8192 <;> simp [readRow,e,ih]

def rows (K : Deck) (i : ℕ) : List ℕ :=
  readRow K.width (K.data >>> (13*i*K.width))

def Moves (F : Family) (L : Deck) : Prop :=
  ∃ e : Fin 13 ≃ Fin 13, I13.map e.toEmbedding = I13 ∧ O0.map e.toEmbedding = O0 ∧
    ∃ i < L.count, relabel e F = fam (rows L i)

def Use (K L : Deck) (xs : List ℕ) (a : ℕ) : Prop :=
  First (fam xs) (edge a) ∧ (((K.width = 5 → K.four = L.four) ∧ Preferred (insert (edge a) (fam xs)) (edge a) ∧
    Focus L.four (insert (edge a) (fam xs))) ∨ (xs.length = 5 ∧ Clique (fam xs)))

def route (K L : Deck) (xs : List ℕ) (a : ℕ) : Bool :=
  firstTest xs a && ((xs.length == 5 && meetsAll xs) ||
    ((!(K.width == 5) || K.four == L.four) && leastTest xs a && rawFocus L.four (a::xs)))

theorem route_ok {K L : Deck} {xs : List ℕ} {a : ℕ}
    (sz : (insert (edge a) (fam xs)).card = xs.length + 1) (h : Use K L xs a) :
    route K L xs a = true := by
  obtain ⟨first,h⟩ := h
  rw [route,firstTest_ok first,Bool.true_and,Bool.or_eq_true]
  rcases h with ⟨eq,pref,focus⟩|⟨num,cl⟩
  · right
    rw [Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨?_, leastTest_ok _ _ pref sz⟩, ?_⟩
    · by_cases g : K.width = 5
      · simp [eq g]
      · simp [g]
    · apply rawFocus_ok
      · simpa [fam] using sz
      · simpa [fam] using focus
  · left
    simp [num,(meetsAll_ok _).mpr cl]


def Expands (K L : Deck) (S : List ℕ) : Prop :=
  ∀ i < K.count, ∀ a ∈ S, (∀ b ∈ fam (rows K i), (b ∩ edge a).card ≤ 1) →
    (insert (edge a) (fam (rows K i))).card = (rows K i).length + 1 →
    Use K L (rows K i) a →
    Moves (insert (edge a) (fam (rows K i))) L

def Complete (d : ℕ) (S : List ℕ) : Prop :=
  ∀ a : Edge, a ⊆ I13 → a.card = d → ∃ c ∈ S, edge c = a

def buildAll (d : ℕ) (S : List ℕ) : Bool :=
  (List.range 8192).all fun n => !(decide ((edge n).card = d)) || S.contains n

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
  have eq' : edge (z % 8192) = a := by
    change edge (z % 2^13) = a
    ext i
    rw [bit_mem,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,←bit_mem,eq]
    exact ⟨And.right,fun hi => ⟨(show ∀ v ∈ I13, v.val < 13 by decide) i (sub hi),hi⟩⟩
  have ok := List.all_eq_true.mp h (z%8192) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  refine ⟨z%8192,?_,eq'⟩
  simpa only [eq',size,decide_true,Bool.not_true,Bool.false_or,List.contains_iff_mem] using ok

theorem fam_subset {xs ys : List ℕ} (h : xs.all ys.contains = true) :
    fam xs ⊆ fam ys := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := in_fam.mp ha
  exact in_fam.mpr ⟨x,List.contains_iff_mem.mp (List.all_eq_true.mp h x hx),rfl⟩

-- A dictionary of base-13 permutations. Every use checks bijectivity.
def moves13 : ℕ := 0x88c6725d516b4463392ea6baa22de87999d75118cb7d90a1a88c54ea2f0a5446339073c3da2319c97367ed118ce476a67a88c66e5c4d3b44632dced60ea2318f93f9df5118ce4baa23a88c670a3691544631e362e1fa2319c796f985118ce146d18e88c54aa1ec754463392ea498a23196fa79e9d118ce476a66e88c6725ab405446338df940da2318f9406bed118c120d23d68805dc536eb54461e6d8c6dda22de2dd66bfd118ce4b5676e88c670a0cba9446338f62367a2319b9712515118cb7950db288c6723adbcd44633763c0f7a23153a01ec1d118ce14196c288a415a4617b4463392d55e5a2319b97133b5118ce41b133688b55a71a5d14463392d59ffa23153399ab8d118ce41cf05a88c3cdaef0554463385065d7a2319c28bc695118cb7d3c76288c65bec0d9d446138163649a23153a814cfd118c1ec10c4e88c54ea279354461da906f3ba2318add443cd118ce42d6f5288c63e4fa38b44633851b28fa23153a814bc5118cb79505c688c54e80f27744428e982a8ca2319c97477b5118ce4ba3b3e88c65bec84bf4461e6d8c6b6a23189f7d3a75118ce0bed8be88c65b4e5bbd4462a550f43fa22de80b1fc1d116f164d841e88c67216af6f4463391d8fdfa231487055fa5118ce4769e8e88c54ea2ecaf44632df6408ba225514b5ddb51101d031cbd688c6723aa8014463364fe3bfa2319c85add6d118ce3cb74d688c65bca86df4461501d9e1fa23049413176d118a9d40960a88c54ce66a9b44632da6f226a22de865e39b5100971321bde88c4143129bf445bd0f2f7f6a2319a12dec25116edbb1fade88c671ec7a4d4463385061baa23196fb1f34d118cb7d3ceb288c41477c381446154fb967aa230f16be156d11879b5dd03688c3cd4b932b4440c26f1d8da21cad19d4435118cb7397a7a7efed3dcce2d44520aaac445a2318f014fe95118ce476a5de88c670a360db4463372e269aa2319c6fac2ad118553e91f1e88c2a1f52495446154fa47a0a230494131635116f42dda8a688c521beba8344632dbdbd38a22de6ea596651124abc36576885e8b5ff5fb44632dbdbd11a230ff5195f9d118ce4b94cfa88c671ec4681446338f5abf7a2319c968035d118cdd8f052288c66ca264e544632c3c5a09a23196e97ad2d118cb6e9e40688c609f2e93d4461e1face82a230f36bbc01d1185407677e288c2a9f487554461501d9a02a15198ba4bd6d118cb73b579e88c3b564da374460b5c37f9fa22de87998d9d118c8783903e88c6437dcbb744631f2808e5a231533a42005118a43343dde88c5d4f95b7b3f7801b2f20fa2310509feec51184c03cc03688c623dbad01446304e8ecf7a2017178a895d10ff88b7cf7288c5d5258b4f4461feb41172a2319c9754595118ce4baa19288c671e320fb446338cf924fa2319c83913f5118ce41c895e88c671ec79ff446338f5c5b6a2319c8355875118ce41cf0ea88c66ca264974463372e2280a2319b28972ad118ce4769e8288c3cdb1858144632dd2f57ea2319c70f00cd118c13e8173688c5f3833f3d44631f280d56a231827cf5f3d118ce4763ee288c627ded72d446154fb9653a230a87d4911d118553ee497688c2a1f51c5b446092825ed0a23000529736d118a99d2109e88c65812b97d44632b4e669da23195963436511878cb2f73e8892cd634c7944620a2ae2a6a2290569184b5118a99ccc55e88c521232e9944632df628a0a22d569c4b985116f4388d25e88c6725ca62f4462a72a0bd7a1217337d32950a8cb5ce4df68485c4dd4445429f3671edf5a11f75b67e4d50e0f79f2447688c66c9fc38944632bf70f1ea230ed4836a05118a953e8daa88c65878afcf44632c095a99a2318ad4c4afd118c4fbe82ee88c671e320ad44520aaa4cd5a22551376be75116f42907c1a88c6719cf66f446310311506a2318d3b893251180118099d288a685f9b745445edb777df9a2319c975139d118ce33a53da88c65878b46144632c095ce8a23190f074165118cb7d3beda88c65ba5e31144632db92a4ea23196cb96105118cd485e7d688c609f3d81d4462f9c185dfa2318f6c9a46d118c4e83397a88c60983347d4462f989340fa23189f7d393d118be70616e288c63db268cd446313a0ce37a2318260cd0bd118be624cfa288c609f40b4d4462f9c19f77a2318f6c40b2d118c4e806cda88c60981ce2d4462f98880e7a231827cc72ed118be704a0ba88c63db0cf4d446313a00177a231826066abd118be6219ca288c5f3821cdf4462f94ae2c6a231823924ef5118be4e78ebe88c66c204fa7446000a5328aa230f16be1435118787eb396e88c0014a64c74461e2d7be90a230f0fd6532d118797ef4aca88c2a83d449f4461e5fa83ffa230aa0ea9ce5118a91d0083e88c54aa1ec2744520ad0e20aa225514ab681d11482abb8f72889544e6ddab44520ad0e1e3a229055771dad11482b48b28288a415a1bbdb44520aaedfbfa23153a03ba05118ce46c304688c65b72544f4440740c72cea230044b688e487d1977889ca88c4ce0e02f744601f08443fa15198b9a47d5090b99b95e7e8546592d3ea54242e191adf7a14f524a5ec9508f9663f30de854662e92f0d4242e66fa62ba15196b9c9ab5090b89ba87ee853e6ce3db9d423eeb6cfc73a15198ba49c85090b99be88d685465ae71ec14242e26e9e05a14f9b38f4ec508fbadb3e1f6870273a19adb4463364fe398a23152a7d3b05118cdd4b077688c629bb284f444bd18982aba23153a03c9c5118a961a42527efebd6c01cf44620a1892e4a229eb6d47225118a9c56bb3688b78b75238f445bc56bb8d7a2318241869ed118cd0481d2288a410740b0d4463217ddf92a2318e2b5803511872036b92688c2d13c17dd445bb5fab918a220515bdaded10ce5cc84bca885e08406895445fd35f6504a223eb2e40ec510c671a8972e88632cbdf5914447d2e7e028a230f36bbb17d118a91caccd688a7a9b41859445aaa5b5c7ea2318f93dbefd10c3ed18f5c288c5d4d6b25f4402d4231c22a23153a814ce5116f4053c33688c65bc9dba3431388d58890a2319c85adc1d118ce0af290288c67056727144381e29f778a2319a90bce75118cdd8f048688c66a42ebb14463391da581a2319bb1de95d118bab2f099688c5bf26b86d44631f242161a2319b37f313d118a9d45e0ae88c54ea2e86b4462a550f21da2319bb091efd118cac9cb68e88c4109df84544620a3bdfc5a23190efcca95118c877e557288975c4ccf91444bae2667a1a225514b5dc7d112a8a55b372889544e6dd5d445bd0f33387a22de2dd66ac5112a8a5ade668895452ad1cd444aa2736ab8a22de87997c8d116f16eb258a88b78afe07f5445bd0b61b76a22de2bedaa3d116f4250752288b78ab76e33445bd0f1e4fba22de867f366d114f01a7079a88c671e31c6944620a1894b8a23153a8bc27d10bde792109a885023521e3f4440c220449da21cacf267cb510bde6b0c95a885022e17a9f44390bd0fdeea2179d3bca675109f48f07f1e885ef3c93bcb442811a928dea22061378eb3510e568cea17e885ef3c907ff442811a90ef8a2206110223b510e567933dbe885ef358645f44281170bd28a21c85e87ee3d10bce9de529e884fa4783f41442f79e49dbea21408d4945bd1103087e45d68872b3c838dd442f79ab7f2ea21408b80513d1101d02eff36887217a0958d442f3a76e1a6a213e91db64fd10bde79099d68850235162dd4440c21f77b6a21cacf20157d10bde6ad95be885022dfe0d14440740ba60ea21c85e81883d10bce9db1f9e884fa476a5c1442f79e40cb6a21408d44bd7d1101cdb837b68872166531cd442f39d92fc6a213e8cedd5fd10bde5b7843688502264d80d4440735d0ed6a21c8590cce7d10bce720c2be884fa3197751442f795ce1f6a2140890b677d10bc454dd0b6884f522ffe4d442f061b0dfea213ceefcc7bd116f43cc67be88c670539d494460a63905e6a23196deeb7bd118ce37de89e88817bace07d44628e05d317a231533a2437d116ab44599b688b55434a40d445a60d97afba22d544326df51169781111da88bfa77bd8c742a3317348d3a12173372bbc50a8cb25a7cae8485c3235ba1429ea494bd6ba11f2cc7e60850a8cc5cd13768485ccdca70542a32c969b35a12170c8d4ed50a7a9252e5d6847cb31f9035432393779fc2a151984bd1c15090b964ac89e8641dd97b82542a14d418572a120811e4a0bd0e0f79ed09aa864726eca21f42a3309654cfa12172c8b1ba50e04e73dfaea8641dd951abf42a14d4036bfa120811da2b250e04cf3d1c968641d194ab9542a1473fff2aa1207e1d86e7d0e04cbc94bea8641cfdac33f42a146630affa1207daf0cd2511824207835688c670a0c7b94462083cae58a2319c2831c75116f4058f622887385e305954453d6d93f91a229eb6c9fb55114f5b64edd288c6569cc8f744632b2c6647a2318a5dcaf9d112f45e20e4688c4109df7f1444bcf9c9ce3a225e75fd448d116a206f3ebe88c54e7bb7094462076cccdda21c088255c0d10e7a3f71e9e8891271772d7444b1110d13696d16a5de5a6ca2fc15ee26ba72173c46ebfb3427cee3345e9c85c97587e74d09f0eab38be71d282d50c1b3405722a446e9c70ec9788834cff827bb3d9e72086bd001ed342066a7bf579c821557cd63cd0816dbd64a288c3fdbdbffb446290cd0d7ca229e0343999d116f16e5fb3288c66a42eff5446321bafd94a230b611b635d118c82eaf22288c641756d2f444aa26f4f3ea2290568fa82d112a8a59fffa88a41506382b444aa247a70ea220613770ead10e568cdb33a88c609d0eb0f445bd0cb4fc6a2318f93f9cbd118ce2efd73e88c67039b65f44616c21711da228e9fb39ead1185a6418a5688c643be7fc54463287d252ea231781c5475d118571a5530a88c024ebc715445fda20c1eba231880760c451146fd2a49f688bd9e7807714462723e8a49a22f73020dd95118941a6c7ba8897a2a22e39444bd18968c5a22051ddfe65d118ce338fd6288afb53580a1428dcbe7fb99a21781fdb0a1505b3ab649e2288c65bde5731443e7bd51188a22de60d553c510f9e4f67eee8841b37353f14420d5688749a0a8b288c4b45117f98fa963288bd21ee837d445fe483ec32a22f480cdc23d111f592e0b068805d8526a854463364fdfa2a22d559c286851169cd453c9e88c3b520ddd5444961d3adbaa230f1965bef511875fe64aea8894cdefda0b44492a13e532a22d552dac445114d087f9e7a88c17d0e0a6b443a4e4fa5aba230ff81bdc8d1167d8f5394288c14c28c77f44620880a86ea22039f2833ed10bd16223a167efed3dc9aaf4462f9891a50a23189c7e7a3d08b4e16ed6f688b78ad6fa3f4402ee18b843a23196cb0a845118a9c63cc1288c2d3128bc144406c221f7aa20169989e625100af2ad46e2860fb21f049d441df51ccc51a2205b579b805116f4387e37e88c6720d55cf4402e2c9e4b3a0519f978925d107854f3c4c68465aab0d48b445143947647a231992c8f09d1185a1ae7ec685667ba12e6b4453c0313c71a220327ea26651084b40fff5e883a7840465f443700035a76a0a90fc344b1510774f0b9ae288c66ce8fea74463390b5bd1a2319b3a3fa85118ce4b566c688c66ce8fe054463392d53c0a2319c85aac95118cd9d1e44688c6705f6cb94463392a80dba2319c7b1e91d118cd944c9be88c65878ac2744381e29f775a21c0f14fb93d10e078a7c4da88c671cc3b07446338e66607a2319c969319d118ce4b3327e88c6724f238f4463381a63dfa2318f6fdeddd118c7c8e416688c670340c0f44631edf5fe3a2309bd4a57b5118cdfc1483e88c668f84717445fe13faaeea22ff0315b61d117a3ba7245a88bbfa1931674462a47401e8a2315239fef95118ce46c2f9e88c6725aaf734463390b5982a2319c85add3d112495a3a73a88c41103f2d54449667ea8f4a23105157055d118c86b2701e88c6435930234463372e249fa221e5ad1a1a5110f2d68d036888796b4602f444966b1a615a225d71331d5d11259ac6887e88c65b52f3d544620a3a92e6a23153399aba5118ce46c30d688c66a40562b44633520271fa20f18acf142d105b2479b5fa88b7a175903f445b9cbe90c6a22dc8c3154bd118a392202f688c64372048d44631f20d709a228eb5f3865d118ce339ec4288c521c0e079445a8b6833bca22d45a045c6511882851d48688c41406ec1544600897799aa22d5693e9e8d1101d031cbca8880d1a81987442f45affafaa213eeba42f9d08ca2e3bf806845d1d0555fd446304df4e69a231823c5c515118c137bdbde88c608f0f591422e2ba01d95a22d553d082d5116aa18126ca88c63db268c1422e33e2855ba0e141360e12d0588dd9cab2a838504d837fd416237672aa3a0e141360c0450588dd9c9ab688c66e59afd544609281143aa23047d276555118cdcb35f0e88c12502282744608fa4ec83a2319b9669e6d11824a04407688c11f49d11b445a8b7ea141a1c09cbde8fbd118cd93f85da88a7a9b4180b4453d3fd17daa21ce44bc210511882207e50e88979f9f345d4462079405d7a225e770d361511881dc81e9a88c54ca50b99446290cd0f26a230f1965dd6d11875e7d583e88c3cb4b10bf4461e22c7cc0a21c089bd466510e7a58f08d288c182a1b5b74460c0fbdf62a16552bade9fd0b2a9592f89688b78b759709444bd18980b0a23048d20ff45118245c48a7688c270052a6f44495b79400da1f08591a18cd0f668b9f384a88929ec7cb674441e72870aca22caddf4b30d11259752c84688778830adc9444baa256395a224b0e9d6ef51185adac4ffa88877868cc4b4442979d1134a230b5b588045110ef0d188be88852f3a1a7d42c024378451a15141a4d81ad116558191cee88863aa7d04d445956064345a2218ea9f218511858443c2b688c2beab734944615d223a41a230ae215458511824a098a7288c2c221d96f44615f55b5aea230ae911b25d1185710a92ea88c12504b95744494a62a074a230a80ecef951185407667f288c66aff1e674462fd659048a227c9665e79d10aa268dcf428252c0dd5fdb446328274624a2317806a39cd111bb918dfa28843ca39dd8b41296019b47aa227b405838bd10a97b86f7d2825285608f5b444698c2cc30a210c7ccc186d04a42a59230a8208e341faeb40df6877b452a231942a2a325118bc0e955e6888ddce68c514421e549fd05a094b02d3c7b5118c6bf02d5688c5c5c418d5443e49ecc11da20ca061bbfd504a58015f60e888d6d5c85614421ad84f98da0949acc618d510f79d981f268831bc797d4d4128fd7ec42fa07de6ad9e735035b10c7cf0e889ecf6d18bf442a5e8d433ca094a137c198d111a61b945e288431e8a10ab41290a558446a08238b01c7cd037da0dbbf5a888d6c5973714421ad037095a0949a8b9d11510f79b91fb468831bb766b5d4128fcfd3b37a07de66cd9f75035b0ec1ab2e8208592fcfcb40df236e9ec2a07daea7d67f5035950998f6e88c66aff1ce14462fd658f85a227c9665e18510aa268dcc368252c0dd5e55446328274561a2317806a33b5111bb918dc968843ca39dc0541296019b3b7a227b405832a510a97b86f4c6825285608dd5444698c2cb6da210c7ccc125504a42a591ffe8208e341f96540df6877b38fa231942a29d0d118bc0e952da888ddce68acb4421e549fc42a094b02d3c19d118c6bf02a4a88c5c5c4174f443e49ecc05aa20ca061bb9bd04a58015f302888d6d5c83db4421ad84f8caa0949acc612bd10f79d981c1a8831bc797bc74128fd7ec36ca07de6ad9e11d035b10c7cc02889ecf6d1739442a5e8d4279a094a137c1375111a61b942d688431e8a0f2541290a558383a08238b01c1b5037da0dbbc4e888d6c5971eb4421ad036fd2a0949a8b9cafd10f79b91f83a8831bb7669d74128fcfd3a74a07de66cd995d035b0ec1a8228208592fce4540df236e9dffa07daea7d61dd035950998c62889ecf6bdd17442a5e8ca568a094a137819cd111a61b6ce9288431e88d50341290a55044ea08238afdc80d037da0d9bf7a888d6c5837c94421ad02d2c1a0949a8b5d15510f79b8f83f68831bb752fb54128fcfcbb3fa07de66c99fb5035b0ebfab4e8208592ecfdb40df236e1ecaa07daea796835035950978f8e889ecf6adba1442a5e8c24ada094a137413f5111a61b4cba688431e87d38d41290a548393a08238af9c235037da0d7bc8e888d6c5736534421ad025206a0949a8b1cb7d10f79b8d810a8831bb742e3f4128fcfc3a84a07de66c599dd035b0ebda8628208592dce6540df236d9e0fa07daea75625d035950958ca282085837017b40df22f2379aa07dae69a2eb503594ea7f2ce8208578d0a9540df229d3c27a07dae3f2531d03594d54050288be6d83f4bd445f36c0ab9fa2319a8b5084d118bdf8af4d288c66aaecb0b4462f7d13d62a2317bd0fc5c5118bdd338e1a88c5eec0e0094462f7a1348096d16a5d3e4d4a2fc15e8ebee5b45a930fcd928bf05583ccd96d16a5de5934a2fc15ee261e5b45a974f8e728bf057a3ad496d16a4c3f22ca2fc1560f29a72173c46ebad3427cee334379c85c97587d3cd09f0eab382271d282d50bcd3405722a44479c70ec97886fccff827bb3d025b45a9778e6128bf057b859196d16a5d3c3eca2fc15e8db7a5b45a930f49f28bf055838b09c85cf11b8f04d09f3b8cc106721725d617633427c3aaca129c74a0b540f84d015c8a9014671c3b25e19d333fe09eecb4a9c85cef3d63c4d09f3a9dab667217255e8c933427c36f04aa9c74a0975e444d015c7b9eba671c3b1e68f0333fe09b305e29c85cef32ee2cd09f3a98709a7217255bef2d3427c36db5f79c74a096b6eacd015c7b4b0da71c3b1e3f19d33fe09b1b72f9c85cee22fcbcd09f3a1077e272172517f2d13427c34bb7c99c74a085b7d3cd015c72cb82271c3b19ff54133fe098fb901a22de85bb4175116f4299ac4a873675d2a1f1446338f2df09a2319c796d89d1187fb7b780a88b78b72f9a34453d69ec4bfa2314851c9de5114f5a7b0b1288c5214723834332df5aedd5a23196e979d55118cb74692a688c65bca7ea544632de2a1c5a2319c67c7195118a9c56b34a88c54e28bba3444bd18833d1a23196dc9318d116ab494d9ae88a7ad6e82c7445344d8c24da22de8711a385116ab494d91288a7ad6e8279445344d8c226a22de871183d5116ab494c93a88a7ad6e7a8d445344d8be30a22de67302775116f33980bce88c54e5c56954462a72cdc91a23153a03c755118a9cf76e0688c6437dd3f744616c2758d2a1b9e96dc3c7d094bc732cdfa88c4ebfa391d4460c0658b65a181bce0572b5078a62c7691686e37e60002f4250de212c06a1802e1fb1915077decc23c4688c64375fbc544616c236cb9a1b9e96bcdbb5094bc7231d9688c4ebf260eb4460c0619f4ca181bcde611ed078a62b7b8b286e37e5827fd4250de1d3feda1802e1dbb84d077decb28be286e37614c0a74250d9fb8c42a1802c0ce1af5077ddc2bbd3686e370e707a54250d764afc1a1802ac1736ed077dd1d04b3288c6437dd35b44616c275884a1b9e96dc3a0d094bc732ccc288c4ebfa38814460c0658b17a181bce057045078a62c767de86e37e5fff934250de212bb8a1802e1fb16a5077decc23b0e86e7a5af36514252f1c8c717a2313afc9813d118301867bfa8606f37983df41e298adeddea1b8df9609d8509437874fe7e8600b876ed7741df7b2ca2aaa1b8dd853002d094367ee2fd28600b033862141df770aeeffa1b8dc39c1c2509435d92bdce8600ab05cd1f41df7474127ea23190df71de51185b09d4a4e86e7a5b702a14252f1ccad3fa2313afe8b27d11830196149a8606f381502f41e298b1d406a1b8df97fcec509437884971e8600b87eb9c741df7b3088d2a23190dd7bd1d1185b08d99ea86e7a5af2a6f4252f1c8c126a2313afc951b51183018664368606f37977fd41e298ade7eda1b8df9606dfd09437874e6ba8600b876e19541df7b2c9cb9a1b8dd852d0a5094367ee180e8600b0337a3f41df770ae90ea1b8dc39bec9d09435d92a60a8600ab05c13d41df74740c8da225d6f9b541d0b2a077e945e87b3724b3a5742588d11d7bfa1ed55685619d0965faf39b1e86d16c05bdb741e789ef196fa225d6f717dbd0b2a0769a92e87b37240c4bf42588d0c9cf3a1ed5565b8b3d0965fadeafee86d16bfb481f41e789e9dea3a2318f9406965118c7ca01cee88c3c663f1d94461e5a04dc0a2318f11f02ad117cda7ab5c688be7798cb61445f3e2860d8a2318f11ecf7d118c7b80942288c2d29127bf44613c66f928a2309c0b1a01d1185a63240e288c27955eb034461380534e3a2309de70070d1184ede415a288c670578803446160eb004ba230aebb97bc511857488cffe81b768b2bf1f44632c04221f911cf8a6c2b2c755888350f1a2da21b6f728d11ed3e7777a7911cf87f563ac755886f9ab5a2da21afeceed11ed3e3f25d7911cd1756d66c75574eaa64ba2da19c9593dd11ecff0a884f90fa74bc7d76c744468e2e53a2d2bcc64a65d11b216f2118f911cf8a6c29f4755888350e7e2da21b6f723f11ed3e777780911cf87f56274755886f9aabe2da21afece9f11ed3e3f25b0911cd1756d53475574eaa641e2da19c95938f11ecff0a882890fa74bc7d634744468e2e49e2d2bcc64a60f11b216f21168911cf87efca6c755886f6deba2da21afd689d11ed3e3e72af911cd17513d2c75574ea7981a2da19c942d8d11ecff09d52790fa74bc23e2c744468e0189a2d2bcc63400d11b216f15e67911cf87eefc74755886f677be2da21afd351f11ed3e3e58f0911cd17506f3475574ea7311e2da19c93fa0f11ecff09bb6890fa74bc17034744468dfb19e2d2bcc630c8f11b216f144a8911cd1263ae2c75574c30d09a2da19b58c9cd11ecfe6c234790fa746d4af2c74446669511a2d2bcb27dc4d11b21653ac87911cd11dbb57475574becd43e2da19b36cb9f11ecfe5b243090fa7464cb6747444662554be2d2bcb05de1f11b21642ad7090fa335cc6e6c74425de530ba2d2ac6e5cc1d11b19432a46f90fa2dc093cf47442310397fe2d2ab074ffbf11b188fa3e40a229056098d35112a8a16f27e88a3ad89f49b444a6e898546a228e5c64a0f511298d447c5e88c609f2e8ef439b3ae93712a231753e3902d100bb8a6dcce88c65bca5361446338f5c58fa231486fae9f5118cb7d3cf4288c2786fa293446309426134a230b6110223d1184d8bf05b688c2b559370544633659cbe8a230b05710e8511845c20438288c228dfcb4144613c4e3eaaa2314546b9cad118c43f11e4a862063585e2d446290b93f7ca231485c64064b5bab421e97287e83b659a9943f402ba52b6a230172ed00f511803152bd2688c3fd685663445eb6664127a230d8c3e19ed117b60d5deea88c22dea7aa94450094c1e50a2318797b5af51144b9dbf63288a139339a5344512e00b7fda2284e11c3cd51144b9db075288a1393322e344512dd90fcda2284dfdefb55118c44871e0e88c4e65e798d446290cf5766a23138a83e8f50c40c6b3277a88a2556e7ccd445098da0e03a2212ca9c6fa5118cca871c6288c521724b2d44631e0330daa2318efe132951189c168394688c61e3bbac3445ee5010b6fa2313208aeb351109613d1b9a8884b0b514034440a2c2f8d8a22de865e387d116ab4459926889651d83749444058db2e4aa2309c029b995115a20803d9a88c65bebd9d144613804a62aa22bff0fec735115b0857d03288c41405c9b7445e05eacabea217887ea535d117b2159066a88965276d809443115e1b092a217a27ee0c4d109f7309320a885e89fad8734427dcc1f732a14331d64349510cb45c5dcb6885ecc62ab8944339732bb70a218a7cdfddb510cb45c41006885ecc61c53144314f9b5338a22fe9afa3945117abe0c184288622b46be45443115a298c8a0b6a02237b6d053e7d5a6d46884f37c97e87416d4043e087a0a7cfab0635d10bc107f7bea884f37c8d3e7414f49eb536ca213cddff61dd0512fb4e029288c05e109015446304e6694da2301783fd3fd118c13986f0a88c65bddef9944602f079704a2318272dc23d118cb7bc36f288c05e0ec623446304e58454a23196f76cf85118a0b02ae7a8884c171dc5b4440ab215d04a218ce6cfeb5d10bd5594ef7e886339b2dd0b442f5564acf9a223e73f353ad111cf284e84a885e221f5b97442e7ebb1c56a1efc243df8dd0afa8de3ac2a87bde5551d7142be119bbaa7a1efc3208b34d0afa94c9096287bde8c7cc0d42be135511f5a0788d064c06d053ebde7e0fe81dec8ea0dc9415160c0f59fa0788ade02225053eaca591da81dec048e6374459b36912caa22cdb6e970e5111f5332f3e2888e85df192b4447d6861446a223a25471f1d08a552a4ce16844e1a68e3f3422952126814a113854ed344505a2fa7d433e8880f14f7aad4440798453a9a21ff0b5e71bd10ff7b540b1a885ea42946f5443110f4e429a22b40111bacd11607dbae76a88b03e618c6d44025a4c04dfa200cde9eac1510011df5c64a88032fa5a2a54400457cef7aa230f2fde945d11824695ba6e88c3cdb189c5444bae251915a225e7c527a1d116ab16a402a88c6274f7d11444b25606bfea224b15850f2d118cad2f24de889609d4eee94448b974b1b8a2305ae1bfa751184baad5272889606611e3d4460b3e4f576a2259ed68f705118a91cac44e889652550da1446153c857fca230a9e42a03511830c2b265e8873d1fb8f554453d4da0a31a1c0044cc400d11802ea5325288c01752913d446130873b47a22d569c6765d118765e7cffa889601d2e689445aab3701f6a230ebcf06bd5118cd93f7dee88b79de562df3e37384188569eeb769e4b7dd0f8ad251eb3a8383e11dd78541e89ea5aa7ea22495786bb1510ec42da3e2288a7a9b17aa5444aff2f8aeea1654109512e50e685cbbc0ca8707bb3f39e54461dab26d69a225d0918d14d114f4fef249e88a7a7f78a63346f99c1051899a75c591883d10eeb730986a88a685f9af5942c1d385a6bda225d100072a50cc987b81e468664c3dc073744381e28a89ea23004893809d10e7199011d688b558b7bd7b443ba92665d0a22d569bc2075114f57f12d9a88a7a7f7929d4462a472af3fa21d27177d25510e92e6075ee88bfff9074374461541ea228a22de80b1fae5116ee695bc2288b7a1c46929445bcff44128a22ddcc1b86a5116f3ca12fc288b79e2e99ad445bb6ec93dea22dd6bf89b95116eb5b8516288b7576857694460be6506fea2304938afd9d118242dddba288c16d5d9e734460b25e0a14a15d47cd9fef50aea2d29eb8286f3a32ab0cd444316f6dd19a2218a9e7a4e5112c3d5ba2e688763997cfcf443b1a350af1a201770c5c205100970ee1f768805d8bd9f3944025a819f39a21dda9de01551182460dc24688776a6fa7874460917f842aa22de2007294d118c840fd00688b787ff2c9f44632102a527a225e7e7cd2ad118cd98378fa88c66c9fba5344608fb49876a230ed3497ffd11833840c22688c3cd4b8f3544602e3f1f42a230ae449f03d112c9719910a88c185af98ab4460be85b8a4a2259fd62924510ecc864a00a88877736d3d7444b0c87d3fda224ada32162d1185837282e685954777a9d342b83b342fcda16551c46bd0d0ae0ec04ca1688c3afe8af414439586385fca230ebcfae15510e5603a2a1a88a415a45d8544520ac12fa8a21cfabc8e47510e7d490846288c2d890086744616c1506e8a22052cd5bef5112c43774fba5b45a928bdab28bf05541d3696d16a5dc7caca2fc15ed37da5b45a8d96d4b28bf052c750696d16a49f3b2ca2fc154e971a72173c46748b3427cee2f8a69c85c9756a0b4d09f0eaa49de71d282d494ab3405722a08b69c70ec976aa74cff827ba4ebe88a41505c0bb444aa2476b5696d16a363d76ca2fc14b0e53a72173ba8c2ab3427ce941fb69c85c94dfd934d09f0d6ee61e71d28236e2cb340571db2fc69c70ec6ffe2f4cff8267eeafe885e8b5ff5ad3f7f69c6fa9e9fbfb4f73377d116e711f4fba88b70482716d4451bc96616ea2252a2d7633d118c7c5bd29e88c2d66584a54462eacba8a6a2214e3389d45114f57f12d8e88c5d575531f444232fd3f8fa23189c78e0fd1189a8e9ea6288c4971ba3b343108009d2aea1581a8270a9d0c41d345b1fe85605398f649443fe21a3da0a2187d99439a508c3f8d2fc4683a1665f9b6d4230fe0ebb0ba0e85984e4d850733b55b118a88851c767a51446304e8ecd0a22dc13f9a30d108a06b9256a88450234e531442232018b03a21118f1fcd4d0918c48e9c067eefecf517c143f3e9076d8ca1f9e780692a5100b8b81485288b76cebfb2f445b9c972427a2016a1170355118ce475509e88c54e5befe14462a73c7360a231538d20da5118ce42b3afe88c671bc4ef7446338f77217a2319c7b96ebd118ce2ffdcb688c609d20d1f446304e66923a23196df85f45117b98d1813288bd9f289e8943f236e73646a2314867c98f5118bc45bb72a88c66826abe538e8f34c8d8da231961c192b5118c83feb92e87e4767346cf44628c66b473a230fd44c20851184f2ba9ee688c643732ae1446321ac6865a231788b76d1d118ce020585688c517dee22d4440b6d6c571a2211bb9f912d116a117dcf4688a3fe956bcd4451f8699e04a230d8c9114bd1184f2772a6e88c044234c45446251df067aa22f5affc3c9d118c4e27f4a288a3ff331dad444a975e19cfa2319c95317fd118a9d34ca7288c52191244d44516cddfdb6a228b590bbfa50e05b8b9c1ea86f40be5f6e74440b6af1d41a221cdb035475114820dcb18a888776f7014d445000a1042aa2214640de9551101e0dde75288a3fee3cd4d44427903f8c5a2213a2b843b5110291cd6d9a8872786fccbf443903e6aa73a230b087a4455118828ee98228880b62cb04b422e2b78c7d0a0e6f039eb3ad08b6666e5db6839a9d2d4c25442f79d384e8a2275dc918165117d66d2861a885e0c337e79443267a75f64a0ba2fae92c5505db2969a07e8880e816482b443fe20bc1dfa113612716cfd0c1f643ef81a848e68457629428e402f416aa183d5dbeff15091bc1fab09a851c3c6e6bdb416d512c8f12a0b69207359851102dcda75e288729df650e34440c20f455fa21cace9e82c50c1eae40deca883c2ea65acf441e0bbb08f0a2254b9b74745116e7dd3383288a3aba0fabf444a570f1d4ca2201233d3a7d10c5228ce192888014bcdd5d44312e99ffc3a230ff793e29d118758188dda88c0192e7f65445ffea3616ba1f9f61a33d550f23e024fc5288803263bd0d444008703a60a12cbad0dae1509655f6dd52a8881492ceacb443fe22df38ba2305fe8e852d1180b8681cf688c54e80473b44613051397ca2219b629e0ed1108ebb3e87e8801ca147d6544332865ade1a221e451541c510fb3ef5017e87ff829f7bdd4433ba4355b4a2012e26259fd1009163297c688c4fcc9c7754460cbf36564a23015cb4eabd1183300f4dce88c0575027bd44581918b1b4a22c0c836400d10e539cf07e688816d7f4a1f44394e843008a2300935fc4a5118beab36e3a88c508d06a174462520f78efa2316be3d6cd5111af6baeae2888d4ce68fe743f40286c469a228923ed3af511442614b3168843690ae32b444253e47ae2968177c77e29cb28a92282be2843408ea79b33ebe41f6192ea228a1cec49bd118a4245f63688a2431bb4f74098d861776da229e00d49bfd117914169fb688c38e3ca4d74432344bd8eca2192e83751cd117af0a2036a84613ef3e04f42f6530c6d73a21bb23603b2d1084089bc47a8840dfc7bf93442865ad7a888b3d5731170cd0b94e7799cca2c3482bc4e0f44393a7c40b6a23138d5f5895117a0154d17688b42023cf43444b3f9afd93a2235e5fa2a2d117b98d2a5b288bff5cbe53744631d9e3a84a22ffd3f2daf5117ef85a7eee8843672bf8454451c7cb6470a221e3ab646bd1184c03c691288c2d00d52b744319926dc55a218cae0a363510c6502e5ef688c2d08939e74447ce73a5dba20fc5016883510c43b5a5fb688632ad3a8eb4447ccbdf6d2a2172d3cdd8a509196e43eb4e88411b9d0ccb441df33ddb7aa21019cec10fd108236dffd16884050c1c535409f54748a3da213f2e595efd027d51ff338e884fcbaa0c754453d6c95375a0535f50e1fdd10bd4b199e2e88a7ad16bf6d40a6be138e8ca217a913a66250c2316addf5688a3ab89727d4451c8beb453a218cb2730805118031c0f6de88441b9cf1954260e23ad72da12554a32547510e4ecf968ea82985b3987a74144c50b6b2da0535cf7438751078126a5ece88c4d3aa81d944631b6aafffa23183d7c906d1180884355b288632af6c4e5443195853ccda210b93c1a9cd1085c8d27bbe88a133980e8f443a6119a832a2205434234ed10e500b3465a88c14a63a81d4450c750b7c3a2309aa3660851102e7f925ba8895446d1c71444aa2368e11a218eac8d00bd11016324ce1e87e4d03600d7445344ec2312a22991827e63510997efd1812883ba7d7b657430eda71a173a2254b9b2bdcd1119f690783e843512bdca154460a62806cfa2101cc8130551077b09dc78282a3052f9c8144532342d69fa225e300f6f750265752c7e7a887cd2ae3c374176b3920642a221e3d986565110cd68028aa857c1623889f4427a8c180149f5f69f242305108b8d29e8ba8845c6938e0d444bc640037fa21095720e685111a4501193e8844b89a938b44218816fd2ca078ea40cc03d0c4bdb9d645a856557c4cf77430eccce5063a2280373df8e511879b46bfbe3a212d3bc1a7169562977ab388d8c9ab9c8a487d16a96f10e3a2116caf5491695575f148488d8c40f6972c865067f0f3b242f4a8e311f142c7fd11d710a2244ba4360cd111f56e87c2e
def decodeMove (w : ℕ) := (moves13 >>> (49*(w >>> 10))) % 562949953421312
def matchNext (src : List ℕ) (L : Deck) (w : ℕ) : Bool :=
  let i := w % 1024
  let n := decodeMove w
  let a := src.map (applyMask n)
  let b := rows L i
  decide (i < L.count) && validation n && a.all b.contains && b.all a.contains

theorem matchNext_ok (src : List ℕ) (L : Deck) (w : ℕ)
    (h : matchNext src L w = true) : Moves (fam src) L := by
  simp only [matchNext,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨e,he,hI,hO⟩ := permutation _ h.1.1.2
  refine ⟨e,hI,hO,w%1024,h.1.1.1,?_⟩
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
  exact eq.trans (Subset.antisymm (fam_subset h.1.2) (fam_subset h.2))

def replay (K : Deck) (xs : List ℕ) (L : Deck) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: tail, w =>
    bif compatible xs a && route K L xs a then
      matchNext (a::xs) L (w % 4194304) && replay K xs L tail (w >>> 22)
    else replay K xs L tail w

theorem replay_ok (K : Deck) (xs : List ℕ) (L : Deck) (S : List ℕ) (w : ℕ)
    (h : replay K xs L S w = true) :
    ∀ a ∈ S, (∀ b ∈ fam xs, (b ∩ edge a).card ≤ 1) →
      (insert (edge a) (fam xs)).card = xs.length + 1 →
      Use K L xs a →
      Moves (insert (edge a) (fam xs)) L := by
  induction S generalizing w with
  | nil => simp
  | cons b tail ih =>
    intro a ha ok sz used
    rcases List.mem_cons.mp ha with rfl|ht
    · rw [replay, Bool.cond_eq_ite, if_pos (show (compatible xs a && route K L xs a) = true from (Bool.and_eq_true _ _).mpr ⟨compatible_ok _ _ ok,route_ok sz used⟩), Bool.and_eq_true] at h
      simpa only [fam, List.map_cons, List.toFinset_cons] using matchNext_ok _ _ _ h.1
    · by_cases hb : (compatible xs b && route K L xs b) = true
      · rw [replay,Bool.cond_eq_ite,if_pos hb,Bool.and_eq_true] at h
        exact ih _ h.2 a ht ok sz used
      · rw [replay,Bool.cond_eq_ite,if_neg hb] at h
        exact ih _ h a ht ok sz used

def allMoves (K L : Deck) (S W : List ℕ) : Bool :=
  (List.range K.count).all fun i => replay K (rows K i) L S ((W[i]?).getD 0)

theorem allMoves_ok (K L : Deck) (S W : List ℕ)
    (h : allMoves K L S W = true) : Expands K L S := by
  intro i hi
  exact replay_ok _ _ _ _ _ (List.all_eq_true.mp h i (List.mem_range.mpr hi))

end Ind13

namespace Ind13
open Finset

def Cert (m q : ℕ) (K : Deck) : Prop :=
  ∀ F : Family, F.card = m → n4 F = q → Lin F →
    (∀ a ∈ F, a ⊆ I13 ∧ (a.card = 3 ∨ a.card = 4)) → Focus q F → Moves F K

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
    (shape : ∀ a ∈ F, a ⊆ I13 ∧ (a.card = 3 ∨ a.card = 4))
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
    (rem : (d = 3 ∧ r = q ∧ q ≤ m) ∨ (d = 4 ∧ r = q+1)) (width : K.width = m) (srcQ : K.four = q) (dstQ : L.four = r) (straight : m = 5 → q = r)
    (prev : Cert m q K) (complete : Complete d S)
    (step : Expands K L S) : Cert (m+1) r L := by
  intro F num four lin shape supp
  obtain ⟨a, ha, size, rest, best⟩ := lowChoice (takeForAdvance num four shape rem)
  have count : (F.erase a).card = m := by
    have h := card_erase_add_one ha
    omega
  obtain ⟨e₀, _, _, i, hi, eq₀⟩ := prev (F.erase a) count rest
    (fun b hb c hc => lin b (mem_of_mem_erase hb) c (mem_of_mem_erase hc))
    (fun b hb => shape b (mem_of_mem_erase hb)) (focus_erase supp ha (by omega))
  obtain ⟨e,hI,hO,re,first⟩ := reframe (F.erase a) a e₀
  have eq := re.trans eq₀
  have sub : a.map e.toEmbedding ⊆ I13 := by
    have h : a.map e.toEmbedding ⊆ I13.map e.toEmbedding :=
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
    simp [num,rows,readRow_length,width]
  obtain ⟨f, gI, gO, j, hj, res⟩ := step i hi t ht ok sz
    ⟨by rw [←eq,et]; exact first,Or.inl ⟨by omega, pref, by rw [ins,dstQ]; exact focus_map e supp⟩⟩
  rw [ins] at res
  refine ⟨e.trans f, ?_, ?_, j, hj, ?_⟩
  · change I13.map (e.toEmbedding.trans f.toEmbedding) = I13
    rw [← map_map, hI, gI]
  · change O0.map (e.toEmbedding.trans f.toEmbedding) = O0
    rw [← map_map, hO, gO]
  · rw [relay]
    exact res

end Ind13

namespace Ind13
open Finset

theorem startDeck {q d : ℕ} {K : Deck} {t : Edge}
    (caseD : (q = 0 ∧ d = 3) ∨ (q = 1 ∧ d = 4))
    (h : t ⊆ I13 ∧ t.card = d ∧ 0 < K.count ∧ fam (rows K 0) = {t}) :
    Cert 1 q K := by
  intro F num four _ shape _
  obtain ⟨a,rfl⟩ := card_eq_one.mp num
  obtain ⟨sub,sz⟩ := shape a (mem_singleton_self _)
  obtain ⟨tI,td,count,row⟩ := h
  have size : a.card = t.card := by
    change ((insert a (∅ : Family)).filter (fun b => b.card = 4)).card = q at four
    rw [filter_insert,filter_empty] at four
    rcases sz with eq|eq <;> simp [eq] at four <;> omega
  have rem : (I13 \ a).card = (I13 \ t).card := by
    rw [card_sdiff_of_subset sub,card_sdiff_of_subset tI,size]
  have apart (b : Edge) : Disjoint b (I13 \ b) :=
    disjoint_left.mpr fun _ hb hi => (mem_sdiff.mp hi).2 hb
  have full (b : Edge) (bi : b ⊆ I13) : b ∪ (I13 \ b) = I13 := by
    rw [union_comm,sdiff_union_of_subset bi]
  obtain ⟨e,ea,er⟩ := place _ _ _ _ size rem (apart a) (apart t) (full t tI)
  refine ⟨e,?_,by simp [O0],0,count,?_⟩
  · calc
      _ = (a ∪ (I13 \ a)).map e.toEmbedding := by rw [full a sub]
      _ = I13 := by rw [map_union,ea,er,full t tI]
  · rw [row,relabel,image_singleton,ea]

end Ind13

namespace Ind13
open Finset

-- Keep each kernel computation local to a short interval of source rows.
def Prefix (K L : Deck) (S : List ℕ) (n : ℕ) : Prop :=
  ∀ i < n, ∀ a ∈ S, (∀ b ∈ fam (rows K i), (b ∩ edge a).card ≤ 1) →
    (insert (edge a) (fam (rows K i))).card = (rows K i).length + 1 →
    Use K L (rows K i) a →
    Moves (insert (edge a) (fam (rows K i))) L

def batch (K L : Deck) (S : List ℕ) (s n : ℕ) (w : List ℕ) : Bool :=
  (List.range (n - s)).all fun j => replay K (rows K (s+j)) L S ((w[j]?).getD 0)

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
    exact replay_ok _ _ _ _ _ h

end Ind13

namespace Ind13
open Finset
def maskTest (u v : List ℕ) (a : ℕ) : Bool :=
  let d := (edge a).card
  (!(decide (d = 3)) || u.contains a) && (!(decide (d = 4)) || v.contains a)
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
theorem maskFinish {u v : List ℕ} (h : MaskCover u v 8192) :
    Complete 3 u ∧ Complete 4 v := by
  have pair (a : ℕ) (ha : a ∈ List.range 8192) :=
    (Bool.and_eq_true _ _).mp (h _ (List.mem_range.mp ha))
  constructor
  · apply buildAll_ok
    apply List.all_eq_true.mpr
    intro a ha
    exact (pair a ha).1
  · apply buildAll_ok
    apply List.all_eq_true.mpr
    intro a ha
    exact (pair a ha).2
end Ind13

namespace Ind13
open Finset
def pairCodes : List ℕ := [3,5,9,17,33,65,129,257,513,1025,2049,4097,6,10,18,34,66,130,258,514,1026,2050,4098,12,20,36,68,132,260,516,1028,2052,4100,24,40,72,136,264,520,1032,2056,4104,48,80,144,272,528,1040,2064,4112,96,160,288,544,1056,2080,4128,192,320,576,1088,2112,4160,384,640,1152,2176,4224,768,1280,2304,4352,1536,2560,4608,3072,5120,6144]
def star (_i : Fin 12) : ℕ := 0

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
def offset (a : ℕ) := 12 * (a % 295)
def pointSlot (a : ℕ) : ℕ := if a == 0 then 0 else 1 <<< offset a
def piece (a : ℕ) : ℕ :=
  let b := dropOne a
  let c := dropOne b
  let d := dropOne c
  (pointSlot (atom a) ||| pointSlot (atom b) ||| pointSlot (atom c) |||
    pointSlot (atom d) ||| (if c == 0 then pointSlot a else 0))
def indexSheet (s : Sheet) : ℕ :=
  s.foldr (fun item w => (piece item.1 <<< item.2.val) ||| w) 0
def proposed (w t : ℕ) : ℕ :=
  let get := fun a => (w >>> offset a) % 4096
  let free := fun v => 4095 ^^^ get v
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

theorem no_more (b : List ℕ) (n : ℕ) (h : valid (sheet b n) = true) :
    Paintable (fam b) :=
  paintSheet (xs := []) h (by simp)

theorem one_more (b : List ℕ) (n a : ℕ) (h : valid (sheet b n) = true)
    (ok : fits (sheet b n) a a = true) : Paintable (fam (a::b)) :=
  paintSheet (xs := [a]) h (by simpa using ok)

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
theorem fits_self {s : Sheet} {a b : ℕ} (h : fits s a b = true) (ha : safe a a = true) :
    fits s a a = true := by
  obtain ⟨i,hi⟩ := fits_left h
  simp [fits,hi,goodPair,ha]

def pairedOK (m : ℕ) (t : List (ℕ × ℕ)) : Bool :=
  t.all fun x => t.all fun y =>
    !((x.1 == y.1) || compatible [x.1] y.1) || !((m &&& paired x y) == 0)
def checkPair (b codes xs : List ℕ) := indexed b codes fun ns =>
  pairedOK (markers codes) (matrix ns xs)
theorem both_ready {b codes : List ℕ} {x y : ℕ}
    (ok : (!(markers codes &&& bothBits b codes x y == 0)) = true) :
    ∃ n ∈ codes, fits (sheet b n) x y = true := by
  let a := markers codes &&& bothBits b codes x y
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
  obtain ⟨n,hn,v⟩ := marker_ok yes.1
  exact ⟨n,hn,channel_ok v yes.2⟩

theorem singleCompatible {a c : ℕ} (h : (edge a ∩ edge c).card ≤ 1) :
    compatible [a] c = true := by
  apply compatible_ok
  intro y hy
  have eq : y = edge a := by simpa [fam] using hy
  rwa [eq]

theorem pairedOK_paint {b codes xs : List ℕ}
    (validH : (codes.all fun n => valid (sheet b n)) = true)
    (safeH : (xs.all fun x => safe x x) = true)
    (h : checkPair b codes xs = true)
    (x : ℕ) (hx : x ∈ xs) (y : ℕ) (hy : y ∈ xs)
    (shape : x = y ∨ (edge x ∩ edge y).card ≤ 1) : Paintable (fam (x::y::b)) := by
  rw [checkPair,indexed_eq,matrix_eq] at h
  have p := List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_map_of_mem hx))
    _ (List.mem_map_of_mem hy)
  have yes : (x == y || compatible [x] y) = true := by
    rcases shape with eq|gap
    · simp [eq]
    · simp [singleCompatible gap]
  change (!((x == y) || compatible [x] y) ||
    !((markers codes &&& bothBits b codes x y) == 0)) = true at p
  rw [yes,Bool.not_true,Bool.false_or] at p
  obtain ⟨n,hn,v⟩ := both_ready (b := b) (codes := codes) (x := x) (y := y) p
  apply paintSheet (xs := [x,y]) (List.all_eq_true.mp validH n hn)
  have sx := List.all_eq_true.mp safeH _ hx
  have sy := List.all_eq_true.mp safeH _ hy
  intro a ha c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hc
  rcases ha with rfl|rfl <;> rcases hc with rfl|rfl
  · exact fits_self v sx
  · exact v
  · exact fits_flip v
  · exact fits_self (fits_flip v) sy
end Ind13

namespace Ind13
open Finset

def Viable (F : Family) := ¬ Few 4 F ∧ (7 ≤ F.card → ∀ T ⊆ F, T.card = 5 → Few 4 T)

def Contest (F : Family) (a : Edge) := ∃ w ∈ F,
  rank F w + (if (w ∩ a).Nonempty then 1 else 0) ≤ rank F a + 1
def Extra (m q : ℕ) (F : Family) (a : Edge) :=
  (m = 8 → Narrow (insert a F) ∧ Preferred (insert a F) a) ∧
  (m = 6 → q = 0 → Contest F a)
def room (m q : ℕ) := if m = 5 then 0 else if m = 8 then 1 else 8 - (m+q)
def Target (m q : ℕ) (F R : Family) : Prop :=
  F ⊆ R ∧ F.card = m ∧ Lin R ∧ (R \ F).card ≤ room m q ∧
    (∀ a ∈ R \ F, a ⊆ I13 ∧ a.card = 3 ∧ Extra m q F a) ∧
    (m ≠ 8 ∨ (R \ F).card = 0 → Viable F)

theorem viable_map (e : Fin 13 ≃ Fin 13) {F : Family} (v : Viable F) :
    Viable (relabel e F) := by
  refine ⟨fun h => v.1 (few_back e h),?_⟩
  intro high T sub five
  rw [card_relabel] at high
  have rev : relabel e.symm (relabel e F) = F := by
    unfold relabel
    rw [image_image]
    have fix : (Finset.map e.symm.toEmbedding) ∘ (Finset.map e.toEmbedding) = id := by
      funext x
      simp [map_map]
    rw [fix,image_id]
  apply few_back e.symm
  apply v.2 high
  · have inc : relabel e.symm T ⊆ relabel e.symm (relabel e F) := image_subset_image sub
    rwa [rev] at inc
  · rwa [card_relabel]

theorem target_map (e : Fin 13 ≃ Fin 13) (inside : I13.map e.toEmbedding = I13)
    {m q : ℕ} {F R : Family} (h : Target m q F R) :
    Target m q (relabel e F) (relabel e R) := by
  obtain ⟨sub,sz,lin,few,rule,live⟩ := h
  have inc : relabel e F ⊆ relabel e R := image_subset_image sub
  have c : (relabel e R \ relabel e F).card = (R \ F).card := by
    rw [card_sdiff_of_subset inc,card_sdiff_of_subset sub,card_relabel,card_relabel]
  refine ⟨inc,(card_relabel _ _).trans sz,lin_map e R lin,by rw [c]; exact few,?_,?_⟩
  · intro a ha
    obtain ⟨ha,abs⟩ := mem_sdiff.mp ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    have out : b ∉ F := fun g => abs (mem_image.mpr ⟨b,g,rfl⟩)
    obtain ⟨i,d,std,ex⟩ := rule b (mem_sdiff.mpr ⟨hb,out⟩)
    refine ⟨?_,(card_map _).trans d,?_,?_⟩
    · rw [←inside]
      exact map_subset_map.mpr i
    · intro eq
      rw [show insert (b.map e.toEmbedding) (relabel e F) = relabel e (insert b F) by
        rw [relabel,relabel,image_insert]]
      exact ⟨narrow_map e (std eq).1,preferred_map _ _ _ (std eq).2⟩
    · intro eq zero
      obtain ⟨w,hw,ord⟩ := ex eq zero
      refine ⟨_,mem_image.mpr ⟨w,hw,rfl⟩,?_⟩
      simpa only [rank_map,←map_inter,map_nonempty] using ord
  · rw [c]
    exact fun g => viable_map e (live g)

def Covers (m q : ℕ) (K : Deck) :=
  ∀ i < K.count, ∀ R : Family, Target m q (fam (rows K i)) R → Paintable R

theorem carries {m q : ℕ} {K : Deck} {F R : Family} (h : Covers m q K)
    (move : Moves F K) (t : Target m q F R) : Ready R := by
  obtain ⟨e,hI,_,i,hi,eq⟩ := move
  have go := target_map e hI t
  rw [eq] at go
  exact recover _ _ (paint _ go.2.2.1 (h _ hi _ go))
end Ind13

namespace Ind13
open Finset

def hue (xs : List ℕ) (w a : ℕ) : Fin 4 :=
  ⟨(w >>> (2*xs.idxOf a)) % 4, Nat.mod_lt _ (by decide)⟩
def fourTest (xs : List ℕ) (w : ℕ) : Bool :=
  xs.all fun a => xs.all fun b =>
    (a == b) || !(hue xs w a == hue xs w b) || !(hits a b)

theorem four_ok {xs : List ℕ} {w : ℕ} (ok : fourTest xs w = true) : Few 4 (fam xs) := by
  classical
  let choose (a : Edge) := if h : a ∈ fam xs then Classical.choose (in_fam.mp h) else 0
  have spec (a : Edge) (h : a ∈ fam xs) : choose a ∈ xs ∧ edge (choose a) = a := by
    dsimp only [choose]
    rw [dif_pos h]
    exact Classical.choose_spec (in_fam.mp h)
  refine ⟨fun a => hue xs w (choose a),?_⟩
  intro a ha b hb ne meet eq
  obtain ⟨ma,ea⟩ : choose a ∈ xs ∧ edge (choose a) = a := spec a ha
  obtain ⟨mb,eb⟩ : choose b ∈ xs ∧ edge (choose b) = b := spec b hb
  have diff : choose a ≠ choose b := fun same => ne (ea.symm.trans ((congrArg edge same).trans eb))
  have test := List.all_eq_true.mp (List.all_eq_true.mp ok _ ma) _ mb
  change hue xs w (choose a) = hue xs w (choose b) at eq
  simp [diff,eq,hits_ok,ea,eb,meet] at test

def marked (xs : List ℕ) (w : ℕ) := xs.filter fun x => w.testBit (xs.idxOf x)
def deny (m : ℕ) (xs : List ℕ) (w : ℕ) :=
  if w.testBit 0 then
    let t := marked xs (w >>> 1)
    decide (7 ≤ m) && meetsAll t && decide ((fam t).card = 5)
  else fourTest xs (w >>> 1)
theorem deny_ok {m w : ℕ} {xs : List ℕ} (sz : (fam xs).card = m)
    (ok : deny m xs w = true) : ¬ Viable (fam xs) := by
  intro v
  unfold deny at ok
  split at ok
  · simp only [Bool.and_eq_true,decide_eq_true_eq,meetsAll_ok] at ok
    have sub : fam (marked xs (w >>> 1)) ⊆ fam xs := by
      intro a ha
      obtain ⟨n,hn,rfl⟩ := in_fam.mp ha
      exact in_fam.mpr ⟨n,(List.mem_filter.mp hn).1,rfl⟩
    obtain ⟨a,ha,b,hb,_,dis⟩ := clash (v.2 (sz.symm ▸ ok.1.1) _ sub ok.2) (by rw [ok.2]; decide)
    exact dis (ok.1.2 a ha b hb)
  · exact v.1 (four_ok ok)

def contender (b : List ℕ) (a : ℕ) := b.any fun w =>
  decide (tally b w + (if hits w a then 1 else 0) ≤ tally b a + 1)

theorem contender_ok {b : List ℕ} {a : ℕ} (sz : (fam b).card = b.length)
    (ok : Contest (fam b) (edge a)) : contender b a = true := by
  have nd : (b.map edge).Nodup :=
    (Multiset.toFinset_card_eq_card_iff_nodup (m := ((b.map edge) : Multiset Edge))).mp
      (show (fam b).card = (b.map edge).length by simpa using sz)
  obtain ⟨w,hw,g⟩ := ok
  obtain ⟨v,hv,rfl⟩ := in_fam.mp hw
  refine List.any_eq_true.mpr ⟨v,hv,?_⟩
  simpa only [decide_eq_true_eq,tally_ok nd,hits_ok] using g

-- For an already narrow row it suffices to test disjoint pairs of old
-- edges against the proposed extra edge. Cache each pair by its union.
def oldPairs (b : List ℕ) : List ℕ :=
  b.flatMap fun y =>
    (b.filter fun z => !(hits y z) && Nat.ble (y+1) z).map (fun z => y ||| z)

theorem oldPairs_ok (b : List ℕ) (x : ℕ) (thin : Narrow (insert (edge x) (fam b))) :
    (oldPairs b).all (hits x) = true := by
  apply List.all_eq_true.mpr
  intro m hm
  obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hm
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  obtain ⟨hz,dis⟩ := List.mem_filter.mp hz
  have miss := ((Bool.and_eq_true _ _).mp dis).1
  simp only [hits_ok,Bool.not_eq_true',decide_eq_false_iff_not] at miss
  have meet := thin _ (mem_insert_self _ _)
    _ (mem_insert.mpr (.inr (in_fam.mpr ⟨y,hy,rfl⟩)))
    _ (mem_insert.mpr (.inr (in_fam.mpr ⟨z,hz,rfl⟩)))
  rw [hits_ok,decide_eq_true_eq,or_edge]
  rcases meet with left | right | bad
  · obtain ⟨i,hi⟩ := left
    obtain ⟨hx,hiy⟩ := mem_inter.mp hi
    exact ⟨i,mem_inter.mpr ⟨hx,mem_union_left _ hiy⟩⟩
  · obtain ⟨i,hi⟩ := right
    obtain ⟨hx,hiz⟩ := mem_inter.mp hi
    exact ⟨i,mem_inter.mpr ⟨hx,mem_union_right _ hiz⟩⟩
  · exact (miss bad).elim


def pool (m q : ℕ) (b ts : List ℕ) : List ℕ :=
  if room m q == 0 then []
  else if m == 8 then
    if thinTest b then ts.filter fun a =>
      compatible b a && (oldPairs b).all (hits a) && leastTest b a
    else []
  else if m == 6 && q == 0 then
    ts.filter fun a => compatible b a && contender b a
  else ts.filter (compatible b)

theorem pool_ok {m q : ℕ} {b ts : List ℕ} {R : Family} (complete : Complete 3 ts)
    (len : b.length = m) (goal : Target m q (fam b) R) :
    ∀ a ∈ R \ fam b, ∃ x ∈ pool m q b ts, edge x = a := by
  obtain ⟨sub,sz,lin,few,rule,_⟩ := goal
  intro a ha
  obtain ⟨inside,triple,extra⟩ := rule _ ha
  obtain ⟨x,hx,rfl⟩ := complete _ inside triple
  have pos := card_pos.mpr (show (R \ fam b).Nonempty from ⟨_,ha⟩)
  have free : room m q ≠ 0 := by omega
  have mem := (mem_sdiff.mp ha).1
  have out := (mem_sdiff.mp ha).2
  have fit : compatible b x = true := compatible_ok _ _ fun y hy =>
    lin y (sub hy) _ mem (fun e => out (e ▸ hy))
  refine ⟨x,?_,rfl⟩
  by_cases top : m = 8
  · obtain ⟨thin,best⟩ := extra.1 top
    have n := thinTest_ok b (narrow_sub (subset_insert _ _) thin)
    have p := leastTest_ok _ _ best (by rw [card_insert_of_notMem out,sz,len])
    have h := oldPairs_ok b x thin
    simp [pool,room,top,n,hx,fit,p,h]
  by_cases pair : m = 6 ∧ q = 0
  · have e := contender_ok (sz.trans len.symm) (extra.2 pair.1 pair.2)
    simp [pool,room,pair.1,pair.2,hx,fit,e]
  · have h : (m == 6 && q == 0) = false := by simp; omega
    simp only [pool,beq_eq_false_iff_ne.mpr free,beq_eq_false_iff_ne.mpr top,h,if_false,
      Bool.false_eq_true,List.mem_filter]
    exact ⟨hx,fit⟩
end Ind13

namespace Ind13
open Finset

def solo (b codes direct : List ℕ) (a : ℕ) : Bool :=
  (codes.any fun n => fits (sheet b n) a a) ||
  (direct.any fun n => valid (sheet (a::b) n))
theorem solo_ok {b codes direct : List ℕ} {x : ℕ}
    (ok : (codes.all fun n => valid (sheet b n)) = true)
    (h : solo b codes direct x = true) : Paintable (fam (x::b)) := by
  rw [solo,Bool.or_eq_true,List.any_eq_true,List.any_eq_true] at h
  rcases h with ⟨n,hn,p⟩|⟨n,_,p⟩
  · exact one_more b n x (List.all_eq_true.mp ok _ hn) p
  · exact no_more _ _ p

def regular (special : ℕ) (xs : List ℕ) : List ℕ :=
  if special == 0 then xs else xs.filter fun x => !(x == special)

def twin (b xs codes : List ℕ) (special : ℕ) (more : List ℕ) :=
  let ys := regular special xs
  ((ys.all fun x => safe x x) && checkPair b codes ys) &&
    (special == 0 || ((!more.isEmpty) && (more.all fun n => valid (sheet (special::b) n)) &&
      xs.all fun x => !(compatible [special] x) || solo (special::b) more [] x))

theorem reordered (a c : ℕ) (b : List ℕ) : fam (a::c::b) = fam (c::a::b) := by
  simp only [fam,List.map_cons,List.toFinset_cons,insert_comm]

theorem twin_ok {b codes more xs : List ℕ} {special : ℕ}
    (validH : (codes.all fun n => valid (sheet b n)) = true)
    (ok : twin b xs codes special more = true)
    (a : ℕ) (ha : a ∈ xs) (c : ℕ) (hc : c ∈ xs)
    (shape : a = c ∨ (edge a ∩ edge c).card ≤ 1) :
    Paintable (fam (a::c::b)) := by
  simp only [twin,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨self,all⟩,no|alt⟩ := ok
  · rw [regular,if_pos (by simp [no])] at self all
    exact pairedOK_paint validH self all _ ha _ hc shape
  have extra (x : ℕ) (hx : x ∈ xs)
      (sc : special = x ∨ (edge special ∩ edge x).card ≤ 1) :
      Paintable (fam (x::special::b)) := by
    rcases sc with same|small
    · subst x
      obtain ⟨n,hn⟩ := List.exists_mem_of_ne_nil more (by intro h; simp [h] at alt)
      have eq : fam (special::special::b) = fam (special::b) := by simp [fam]
      rw [eq]
      exact no_more _ _ (List.all_eq_true.mp alt.1.2 _ hn)
    · have chk := List.all_eq_true.mp alt.2 _ hx
      have e := singleCompatible small
      simp only [e,Bool.not_true,Bool.false_or] at chk
      exact solo_ok alt.1.2 chk
  by_cases first : special = a
  · subst a
    rw [reordered]
    exact extra _ hc shape
  by_cases second : special = c
  · subst c
    exact extra _ ha (by rw [eq_comm (a:=special),inter_comm]; exact shape)
  have keep (x : ℕ) (hx : x ∈ xs) (ne : special ≠ x) : x ∈ regular special xs := by
    unfold regular
    split
    · exact hx
    · simp [hx,ne.symm]
  exact pairedOK_paint validH self all _ (keep a ha first) _ (keep c hc second) shape

abbrev Rec := ℕ × List ℕ × List ℕ
def verify (m q : ℕ) (b ts : List ℕ) (v : Rec) : Bool :=
  let xs := pool m q b ts
  let codes := v.2.1
  if codes.isEmpty then deny m b v.1 && (!(m == 8) || xs.isEmpty)
  else (codes.all fun n => valid (sheet b n)) &&
    if m == 6 && q == 0 then twin b xs codes v.1 v.2.2
    else xs.all (solo b codes v.2.2)

theorem verify_ok {m q : ℕ} {b ts : List ℕ} {R : Family} {v : Rec}
    (complete : Complete 3 ts) (len : b.length = m) (enough : 5 ≤ m)
    (goal : Target m q (fam b) R) (ok : verify m q b ts v = true) :
    Paintable R := by
  have sub := goal.1
  have sz := goal.2.1
  have few := goal.2.2.2.1
  have live := goal.2.2.2.2.2
  have elig := pool_ok complete len goal
  by_cases no : v.2.1.isEmpty = true
  · simp only [verify,no,if_true,Bool.and_eq_true,Bool.or_eq_true] at ok
    apply (deny_ok sz ok.1 (live ?_)).elim
    rcases ok.2 with minor|empty
    · exact Or.inl (by simpa using minor)
    right
    by_contra h
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨x,hx,_⟩ := elig _ ha
    rw [List.isEmpty_iff.mp empty] at hx
    contradiction
  simp only [verify,if_neg no] at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨validH,more⟩ := ok
  by_cases zero : (R \ fam b).card = 0
  · have e := Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp zero)) sub
    rw [e]
    obtain ⟨n,hn⟩ := List.exists_mem_of_ne_nil _ (show v.2.1 ≠ [] by
      intro eq
      simp [eq] at no)
    exact no_more _ _ (List.all_eq_true.mp validH _ hn)
  by_cases pair : (m == 6 && q == 0) = true
  · rw [if_pos pair] at more
    obtain ⟨six,z⟩ : m = 6 ∧ q = 0 := by simpa using pair
    have small : (R \ fam b).card ≤ 2 := by simpa [room,six,z] using few
    have two : ∃ x ∈ R \ fam b, ∃ y ∈ R \ fam b, R \ fam b = {x,y} := by
      rcases show (R \ fam b).card = 1 ∨ (R \ fam b).card = 2 by omega with h|h
      · obtain ⟨x,hx⟩ := card_eq_one.mp h
        exact ⟨x,by simp [hx],x,by simp [hx],by simp [hx]⟩
      · obtain ⟨x,y,_,eq⟩ := card_eq_two.mp h
        exact ⟨x,by simp [eq],y,by simp [eq],eq⟩
    obtain ⟨x,hx,y,hy,eq⟩ := two
    obtain ⟨a,ha,ea⟩ := elig _ hx
    have second : ∃ c ∈ pool m q b ts, edge c = y ∧
        (a = c ∨ (edge a ∩ edge c).card ≤ 1) := by
      by_cases same : x = y
      · exact ⟨a,ha,ea.trans same,Or.inl rfl⟩
      obtain ⟨c,hc,ec⟩ := elig _ hy
      refine ⟨c,hc,ec,Or.inr ?_⟩
      rw [ea,ec]
      exact goal.2.2.1 _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1 same
    obtain ⟨c,hc,ec,shape⟩ := second
    have e : R = fam (a::c::b) := by
      calc
        R = R \ fam b ∪ fam b := (sdiff_union_of_subset sub).symm
        _ = _ := by rw [eq]; simp [fam,ea,ec]
    rw [e]
    exact twin_ok validH more _ ha _ hc shape
  · rw [if_neg pair] at more
    have diff : ¬ (m = 6 ∧ q = 0) := by simpa using pair
    have one : (R \ fam b).card = 1 := by
      unfold room at few
      split at few
      · omega
      · split at few <;> omega
    obtain ⟨x,eq⟩ := card_eq_one.mp one
    obtain ⟨a,ha,ea⟩ := elig x (by simp [eq])
    have e : R = fam (a::b) := by
      calc
        R = R \ fam b ∪ fam b := (sdiff_union_of_subset sub).symm
        _ = _ := by rw [eq]; simp [fam,ea]
    rw [e]
    exact solo_ok validH (List.all_eq_true.mp more _ ha)

def Through (m q : ℕ) (K : Deck) (n : ℕ) : Prop :=
  ∀ i < n, ∀ R : Family, Target m q (fam (rows K i)) R → Paintable R
def checkBatch (m q : ℕ) (K : Deck) (ts : List ℕ) (s n : ℕ) (v : List Rec) :=
  (List.range (n - s)).all fun j =>
    verify m q (rows K (s+j)) ts ((v[j]?).getD (0,[],[]))

theorem before (m q : ℕ) (K : Deck) : Through m q K 0 := by intro i hi; omega
theorem verified {m q : ℕ} {K : Deck} {ts : List ℕ} {s n : ℕ} (v : List Rec)
    (complete : Complete 3 ts) (width : K.width = m) (enough : 5 ≤ m)
    (prev : Through m q K s) (ok : checkBatch m q K ts s n v = true) :
    Through m q K n := by
  intro i hi
  by_cases old : i < s
  · exact prev i old
  · intro R goal
    have h := List.all_eq_true.mp ok (i-s) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt old)] at h
    exact verify_ok complete (by simp [rows,readRow_length,width]) enough goal h
end Ind13

namespace Ind13
open Finset

def FitsBoard (F : Family) := ∀ a ∈ F, a ⊆ I13 ∧ (a.card = 3 ∨ a.card = 4)

def Settled (m q : ℕ) := ∀ F R : Family, Target m q F R →
  FitsBoard F → n4 F = q → Focus q F → Ready R

def Sixth (q d : ℕ) := ∀ (F R : Family) (w : Edge), F.card = 5 → n4 F = q →
  w ∉ F → w.card = d → Clique F → FitsBoard (insert w F) →
  Target 6 (q + (if d = 4 then 1 else 0)) (insert w F) R → Ready R

theorem settle {m q : ℕ} {K : Deck} (cert : Cert m q K) (covers : Covers m q K) :
    Settled m q := by
  intro F R goal sz four focus
  have sub := goal.1
  have L : Lin F := fun a ha b hb => goal.2.2.1 a (sub ha) b (sub hb)
  exact carries covers (cert F goal.2.1 four L sz focus) goal

theorem sixth {q d : ℕ} {K L : Deck} {ts : List ℕ} (wd : K.width = 5) (le : q ≤ 2)
    (cert : Cert 5 q K) (moves : Expands K L ts)
    (complete : Complete d ts) (cover : Covers 6 (q + (if d = 4 then 1 else 0)) L) :
    Sixth q d := by
  intro F R w five four out size cl fit goal
  have sub := goal.1
  have inc : F ⊆ insert w F := subset_insert _ _
  have lin : Lin F := fun a ha b hb => goal.2.2.1 a (sub (inc ha)) b (sub (inc hb))
  have focus : Focus q F := by
    right
    intro a ha
    have eq : (F.filter fun b => (b ∩ a).Nonempty) = F :=
      filter_eq_self.mpr (fun b hb => cl b hb a ha)
    rw [rank,eq]
    omega
  obtain ⟨e₀,_,_,i,hi,eq₀⟩ := cert F five four lin (fun b hb => fit b (inc hb)) focus
  obtain ⟨e,hI,hO,re,first⟩ := reframe F w e₀
  have eq := re.trans eq₀
  have hw : w ∈ insert w F := mem_insert_self _ _
  have inside : w.map e.toEmbedding ⊆ I13 := by
    rw [←hI]
    exact map_subset_map.mpr (fit _ hw).1
  obtain ⟨t,ht,et⟩ := complete _ inside ((card_map _).trans size)
  have ok : ∀ b ∈ fam (rows K i), (b ∩ edge t).card ≤ 1 := by
    rw [←eq,et]
    intro b hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    rw [←map_inter,card_map]
    exact goal.2.2.1 _ (sub (inc hy)) _ (sub hw) (fun h => out (h ▸ hy))
  have ins : insert (edge t) (fam (rows K i)) = relabel e (insert w F) := by
    rw [et,←eq,relabel,relabel,image_insert]
  have len : (rows K i).length = 5 := by simp [rows,readRow_length,wd]
  have full : (insert (edge t) (fam (rows K i))).card = (rows K i).length + 1 := by
    rw [ins,card_relabel,card_insert_of_notMem out,five,len]
  have hcl : Clique (fam (rows K i)) := eq ▸ clique_map e cl
  obtain ⟨f,gI,gO,j,hj,res⟩ := moves i hi t ht ok full ⟨by rw [←eq,et]; exact first,Or.inr ⟨len,hcl⟩⟩
  rw [ins] at res
  refine carries cover ?_ goal
  refine ⟨e.trans f,?_,?_,j,hj,?_⟩
  · change I13.map (e.toEmbedding.trans f.toEmbedding) = I13
    rw [←map_map,hI,gI]
  · change O0.map (e.toEmbedding.trans f.toEmbedding) = O0
    rw [←map_map,hO,gO]
  · rw [relay]
    exact res

theorem n4_mono {F R : Family} (sub : F ⊆ R) : n4 F ≤ n4 R :=
  card_le_card fun _ h => mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩

theorem n4_insert {w : Edge} {F : Family} (out : w ∉ F) :
    n4 (insert w F) = n4 F + (if w.card = 4 then 1 else 0) := by
  unfold n4
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [out])]
  · simp

theorem rank_insert {w : Edge} {F : Family} (out : w ∉ F) (a : Edge) :
    rank (insert w F) a = rank F a + (if (w ∩ a).Nonempty then 1 else 0) := by
  unfold rank
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [out])]
  · simp
end Ind13

namespace Ind13
open Finset

def Plain := ∀ m q : ℕ, 5 ≤ m → m ≠ 6 → m + q ≤ 8 → q ≤ 2 → Settled m q
def Augment := ∀ q d : ℕ, q + (if d = 4 then 1 else 0) ≤ 2 →
  (d = 3 ∨ d = 4) → Sixth q d

theorem counted {F R : Family} (sub : F ⊆ R) (a : Edge) (ha : a ∈ R \ F) :
    F.card + 1 ≤ R.card ∧ n4 F + (if a.card = 4 then 1 else 0) ≤ n4 R := by
  obtain ⟨mem,out⟩ := mem_sdiff.mp ha
  have inc : insert a F ⊆ R := insert_subset mem sub
  rw [←n4_insert out,←card_insert_of_notMem out]
  exact ⟨card_le_card inc,n4_mono inc⟩

theorem choose_next {R F : Family} (fit : FitsBoard R) (extra : (R \ F).Nonempty) :
    ∃ w ∈ R \ F, ∀ a ∈ R \ F, a.card ≤ w.card ∧ (w.card = 3 → rank F w ≤ rank F a) := by
  by_cases quad : ∃ w ∈ R \ F, w.card = 4
  · obtain ⟨w,hw,eq⟩ := quad
    refine ⟨w,hw,?_⟩
    intro a ha
    have := (fit a (mem_sdiff.mp ha).1).2
    omega
  obtain ⟨w,hw,least⟩ := exists_min_image _ (rank F) extra
  have t : w.card = 3 := (fit _ (mem_sdiff.mp hw).1).2.resolve_right (fun e => quad ⟨w,hw,e⟩)
  refine ⟨w,hw,?_⟩
  intro a ha
  have u : a.card = 3 := (fit _ (mem_sdiff.mp ha).1).2.resolve_right (fun e => quad ⟨a,ha,e⟩)
  exact ⟨by omega,fun _ => least a ha⟩

theorem augment_five (add : Augment) {F R : Family} (sub : F ⊆ R)
    (five : F.card = 5) (bad : ¬ Few 4 F) (tight : ∀ a ∈ F, 5 ≤ rank F a)
    (fit : FitsBoard R) (lin : Lin R) (total : R.card + n4 R ≤ 8) (maxq : n4 R ≤ 2)
    (extra : (R \ F).Nonempty) : Ready R := by
  obtain ⟨w,hw,least⟩ := choose_next fit extra
  have cl : Clique F := by
    intro a ha b hb
    have eq : (F.filter fun y => (y ∩ b).Nonempty) = F :=
      eq_of_subset_of_card_le (filter_subset _ _) (show F.card ≤ rank F b by
        rw [five]; exact tight _ hb)
    have m : a ∈ F.filter fun y => (y ∩ b).Nonempty := by rw [eq]; exact ha
    exact (mem_filter.mp m).2
  obtain ⟨mem,out⟩ := mem_sdiff.mp hw
  let K := insert w F
  have inc : K ⊆ R := insert_subset mem sub
  have card : K.card = 6 := by rw [show K = insert w F from rfl,card_insert_of_notMem out,five]
  have num : n4 K = n4 F + (if w.card = 4 then 1 else 0) := n4_insert out
  have le := n4_mono inc
  have low : F ⊆ K := subset_insert _ _
  have size := (fit _ mem).2
  refine add (n4 F) w.card (by omega) size F R w five rfl out rfl cl
    (fun a ha => fit a (inc ha)) ?_
  rw [←num]
  refine ⟨inc,card,lin,?_,?_,?_⟩
  · rw [card_sdiff_of_subset inc,card]
    simp only [room,show ¬6 = 5 by decide,show ¬6 = 8 by decide,if_false]
    omega
  · intro a ha
    obtain ⟨inR,notK⟩ := mem_sdiff.mp ha
    have orig : a ∈ R \ F := mem_sdiff.mpr ⟨inR,fun h => notK (low h)⟩
    obtain ⟨growBound,quad⟩ := counted inc a ha
    obtain ⟨small,leastRank⟩ := least a orig
    obtain ⟨inside,sz⟩ := fit _ inR
    have tri : a.card = 3 := by
      by_contra h
      have aw : a.card = 4 := sz.resolve_left h
      have ww : w.card = 4 := by omega
      rw [if_pos aw] at quad
      rw [if_pos ww] at num
      omega
    refine ⟨inside,tri,by omega,?_⟩
    intro _ zero
    have smallW : w.card = 3 := size.resolve_right fun eq => by rw [if_pos eq] at num; omega
    have h := leastRank smallW
    refine ⟨w,mem_insert_self _ _,?_⟩
    rw [rank_insert out,rank_insert out]
    split <;> split <;> omega
  · intro _
    exact ⟨fun h => bad (fewer low h),fun high => by change 7 ≤ K.card at high; omega⟩
end Ind13

namespace Ind13
open Finset

private theorem ninth (plain : Plain) {R : Family} (fit : FitsBoard R)
    (lin : Lin R) (num : R.card = 9) (zero : n4 R = 0) (thin : Narrow R) : Ready R := by
  have all (a : Edge) (ha : a ∈ R) : a.card = 3 := by
    refine (fit _ ha).2.resolve_right fun eq => ?_
    have po : 0 < n4 R := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,eq⟩⟩
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < R.card by omega)
  have small : n4 (R.erase z) = 0 := Nat.eq_zero_of_le_zero
    ((n4_mono (erase_subset _ _)).trans zero.le)
  obtain ⟨x,hx,cx,four,best⟩ := lowChoice (F := R) (d := 3) (q := 0) ⟨z,hz,all z hz,small⟩
  have size : (R.erase x).card = 8 := by have := card_erase_add_one hx; omega
  have sub := erase_subset x R
  have gap : (R \ R.erase x).card = 1 := by rw [card_sdiff_of_subset sub,num,size]
  refine plain 8 0 (by decide) (by decide) (by decide) (by decide) (R.erase x) R
    ?_ (fun a h => fit _ (sub h)) four (Or.inl ⟨rfl,narrow_sub sub thin⟩)
  refine ⟨sub,size,lin,by rw [gap]; decide,?_,by omega⟩
  intro a ha
  have eq : a = x := by
    obtain ⟨mem,out⟩ := mem_sdiff.mp ha
    exact Classical.byContradiction fun ne => out (mem_erase.mpr ⟨ne,mem⟩)
  subst a
  refine ⟨(fit _ hx).1,cx,?_,by omega⟩
  intro _
  rw [insert_erase hx]
  exact ⟨thin,best⟩

theorem reduce_done (plain : Plain) (add : Augment) : Reduced := by
  intro R inside lin shape bad
  obtain ⟨sizes,quota⟩ := shape
  have fit : FitsBoard R := fun a ha => ⟨inside a ha,sizes a ha⟩
  by_cases n : R.card = 9
  · obtain ⟨zero,h⟩ := quota.resolve_right (by omega)
    exact ninth plain fit lin n zero (h.resolve_left (by omega)).2
  have total : R.card + n4 R ≤ 8 := by omega
  have maxq : n4 R ≤ 2 := by omega
  obtain ⟨K,sub,hard,lo,ne,tight,minimal⟩ :=
    kernel5 (R := R) (fun a ha => by have := sizes a ha; omega) bad
  have card := card_le_card sub
  have count := n4_mono sub
  by_cases special : K.card = 5 ∧ 5 < R.card
  · have more : (R \ K).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset sub]; omega)
    exact augment_five add sub special.1 hard tight fit lin total maxq more
  refine plain K.card (n4 K) lo ne (by omega) (by omega) K R ?_
    (fun a h => fit a (sub h)) rfl (Or.inr ?_)
  · refine ⟨sub,rfl,lin,?_,?_,?_⟩
    · rw [card_sdiff_of_subset sub]
      unfold room
      split
      · omega
      · split <;> omega
    · intro a ha
      obtain ⟨growBound,quad⟩ := counted sub a ha
      obtain ⟨i,s⟩ := fit _ (mem_sdiff.mp ha).1
      have tri : a.card = 3 := s.resolve_right fun eq => by rw [if_pos eq] at quad; omega
      exact ⟨i,tri,by omega,by omega⟩
    · intro _
      exact ⟨hard,fun high T hT eq => minimal _ hT (by omega)⟩
  · intro a ha
    have := tight _ ha
    omega
end Ind13
namespace Ind13
open Finset

-- If every two edges meet, the other edges are covered by the stars
-- on any fixed edge. Seven edges of size at most five force degree three.
private theorem high_point (G : Family) (many : 7 ≤ G.card)
    (sizes : ∀ a ∈ G, 3 ≤ a.card ∧ a.card ≤ 5)
    (meet : ∀ a ∈ G, ∀ b ∈ G, a ≠ b → (a ∩ b).Nonempty) :
    ∃ v : Fin 13, 3 ≤ (G.filter fun a => v ∈ a).card := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < G.card by omega)
  let rest (v : Fin 13) := (G.filter fun a => v ∈ a).erase x
  have cover : G.erase x ⊆ x.biUnion rest := by
    intro a ha
    obtain ⟨ne,ag⟩ := mem_erase.mp ha
    obtain ⟨v,hv⟩ := meet a ag x hx ne
    obtain ⟨va,vx⟩ := mem_inter.mp hv
    exact mem_biUnion.mpr ⟨v,vx,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨ag,va⟩⟩⟩
  by_contra no
  have atMost (v : Fin 13) (hv : v ∈ x) : (rest v).card ≤ 1 := by
    have small : ¬ 3 ≤ (G.filter fun a => v ∈ a).card := fun h => no ⟨v,h⟩
    unfold rest
    rw [card_erase_of_mem (mem_filter.mpr ⟨hx,hv⟩)]
    omega
  have bound : (G.erase x).card ≤ ∑ _v ∈ x, (1 : ℕ) :=
    (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum atMost))
  simp only [card_erase_of_mem hx,sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at bound
  have := (sizes x hx).2
  omega

private theorem budget_size (G : Family) (many : 7 ≤ G.card)
    (sizes : ∀ a ∈ G, 3 ≤ a.card ∧ a.card ≤ 5) (budgetG : cost G ≤ 23) :
    ∑ a ∈ G, a.card ≤ 3 * G.card + 3 := by
  have localCost (a : Edge) (ha : a ∈ G) : a.card + a.card + a.card ≤ 7 + fee a := by
    obtain ⟨lo,hi⟩ := sizes a ha
    have eq : a.card = 3 ∨ a.card = 4 ∨ a.card = 5 := by omega
    unfold fee
    rcases eq with h|h|h <;> rw [h] <;> decide
  have bound : (∑ a ∈ G, a.card) + (∑ a ∈ G, a.card) + (∑ a ∈ G, a.card) ≤
      G.card * 7 + cost G := by
    have h := sum_le_sum localCost
    simpa only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,cost] using h
  omega

-- The petals through a common point are disjoint after removing that
-- point. Every outside edge must use a different point in each petal.
private theorem petal_meet (G C : Family) (v : Fin 13)
    (sub : C ⊆ G) (sep : (C : Set Edge).PairwiseDisjoint (fun a => a.erase v))
    (meet : ∀ a ∈ G, ∀ b ∈ G, a ≠ b → (a ∩ b).Nonempty)
    (b : Edge) (hb : b ∈ G \ C) (miss : v ∉ b) :
    C.card ≤ (b ∩ C.biUnion (fun a => a.erase v)).card := by
  let pieces (a : Edge) := b ∩ a.erase v
  have pair : (C : Set Edge).PairwiseDisjoint pieces := by
    intro a ha c hc ne
    exact (sep ha hc ne).mono inter_subset_right inter_subset_right
  have each (a : Edge) (ha : a ∈ C) : 1 ≤ (pieces a).card := by
    have ne : a ≠ b := fun e => (mem_sdiff.mp hb).2 (e ▸ ha)
    obtain ⟨w,hw⟩ := meet a (sub ha) b (mem_sdiff.mp hb).1 ne
    obtain ⟨wa,wb⟩ := mem_inter.mp hw
    exact card_pos.mpr ⟨w,mem_inter.mpr
      ⟨wb,mem_erase.mpr ⟨fun e => miss (e ▸ wb),wa⟩⟩⟩
  have inc : C.biUnion pieces ⊆ b ∩ C.biUnion (fun a => a.erase v) := by
    intro w hw
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp hw
    obtain ⟨wb,wp⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨wb,mem_biUnion.mpr ⟨a,ha,wp⟩⟩
  apply le_trans _ (card_le_card inc)
  rw [card_biUnion pair]
  simpa only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] using sum_le_sum each

theorem pair_of_thirteen (G : Family) (many : 7 ≤ G.card)
    (sizes : ∀ a ∈ G, 3 ≤ a.card ∧ a.card ≤ 5) (lin : Lin G)
    (budgetG : cost G ≤ 23) (full : (G.biUnion id).card = 13) :
    ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ ¬(a ∩ b).Nonempty := by
  by_contra no
  have meet (a : Edge) (ha : a ∈ G) (b : Edge) (hb : b ∈ G) (ne : a ≠ b) :
      (a ∩ b).Nonempty := by
    by_contra h
    exact no ⟨a,ha,b,hb,ne,h⟩
  obtain ⟨v,deg⟩ := high_point G many sizes meet
  let C := G.filter fun a => v ∈ a
  let D := G \ C
  let P := C.biUnion fun a => a.erase v
  have sub : C ⊆ G := filter_subset _ _
  have partition : D.card + C.card = G.card := card_sdiff_add_card_eq_card sub
  have center (a : Edge) (ha : a ∈ C) : v ∈ a := (mem_filter.mp ha).2
  have sep : (C : Set Edge).PairwiseDisjoint (fun a => a.erase v) := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro w wa wb
    have small := lin a (sub ha) b (sub hb) ne
    exact (mem_erase.mp wa).1 (card_le_one_iff.mp small
      (mem_inter.mpr ⟨(mem_erase.mp wa).2,(mem_erase.mp wb).2⟩)
      (mem_inter.mpr ⟨center a ha,center b hb⟩))
  have petals : P.card + C.card = ∑ a ∈ C, a.card := by
    have h : (∑ a ∈ C, ((a.erase v).card + 1)) = ∑ a ∈ C, a.card :=
      sum_congr rfl (fun a ha => card_erase_add_one (center a ha))
    simpa only [P,card_biUnion sep,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,
      Nat.mul_one] using h
  have six : C.card ≤ 6 := by
    have h : ∑ _a ∈ C, (3 : ℕ) ≤ ∑ a ∈ C, a.card :=
      sum_le_sum fun a ha => (sizes a (sub ha)).1
    simp only [sum_const,Nat.nsmul_eq_mul] at h
    have maxP := card_le_card (subset_univ P)
    rw [card_univ,Fintype.card_fin] at maxP
    omega
  have touch (b : Edge) (hb : b ∈ D) : C.card ≤ (b ∩ P).card := by
    refine petal_meet G C v sub sep meet b hb ?_
    intro hit
    exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,hit⟩)
  have five : C.card ≤ 5 := by
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < D.card by omega)
    exact (touch b hb).trans ((card_le_card inter_subset_left).trans
      (sizes b (mem_sdiff.mp hb).1).2)
  have budget : (∑ b ∈ D, (b \ P).card) + D.card * C.card ≤ ∑ b ∈ D, b.card := by
    have per (b : Edge) (hb : b ∈ D) : (b \ P).card + C.card ≤ b.card :=
      (Nat.add_le_add_left (touch b hb) _).trans_eq (card_sdiff_add_card_inter b P)
    simpa only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] using sum_le_sum per
  have cover : G.biUnion id ⊆ insert v P ∪ D.biUnion (fun b => b \ P) := by
    intro w hw
    obtain ⟨a,ha,wa⟩ := mem_biUnion.mp hw
    by_cases eq : w = v
    · exact mem_union_left _ (mem_insert.mpr (.inl eq))
    by_cases present : w ∈ P
    · exact mem_union_left _ (mem_insert.mpr (.inr present))
    have out : a ∉ C := fun h =>
      present (mem_biUnion.mpr ⟨a,h,mem_erase.mpr ⟨eq,wa⟩⟩)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨a,mem_sdiff.mpr ⟨ha,out⟩,mem_sdiff.mpr ⟨wa,present⟩⟩)
  have bound : (G.biUnion id).card ≤ P.card + 1 + ∑ b ∈ D, (b \ P).card :=
    (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_insert_le v P) card_biUnion_le))
  have total : (∑ b ∈ D, b.card) + ∑ a ∈ C, a.card = ∑ a ∈ G, a.card :=
    sum_sdiff sub
  have cap := budget_size G many sizes budgetG
  change 3 ≤ C.card at deg
  have cases : C.card = 3 ∨ C.card = 4 ∨ C.card = 5 := by omega
  rcases cases with h|h|h <;> rw [h] at budget <;> omega

end Ind13
namespace Ind13
open Finset

def viewTag (x : ℕ) := (x%8192,x>>>13)
def verifiedTags (b cs ts : List ℕ) : Prop :=
  ∀ x ∈ ts, rowTag b cs (x % 8192) = viewTag x
def testTags (b cs ts : List ℕ) :=
  indexed b cs fun ns => ts.all fun x => picks (x % 8192) ns == x >>> 13

theorem tile {b cs ts : List ℕ} (h : testTags b cs ts = true) :
    verifiedTags b cs ts := by
  rw [testTags,indexed_eq] at h
  intro x hx
  have e := eq_of_beq (List.all_eq_true.mp h _ hx)
  rw [picks_eq] at e
  exact Prod.ext rfl e

theorem tileJoin {b cs t u : List ℕ} (left : verifiedTags b cs t)
    (right : verifiedTags b cs u) : verifiedTags b cs (t ++ u) := by
  intro x hx
  rcases List.mem_append.mp hx with hl|hr
  · exact left x hl
  · exact right x hr

def wholeChart (cs xs ts : List ℕ) :=
  (ts.map (fun w => w%8192) == xs) && pairedOK (markers cs) (ts.map viewTag)
theorem chart_ok {b cs xs ts : List ℕ}
    (known : verifiedTags b cs ts) (h : wholeChart cs xs ts = true) : checkPair b cs xs = true := by
  rw [wholeChart,Bool.and_eq_true,beq_iff_eq] at h
  rw [checkPair,indexed_eq,matrix_eq,←h.1,List.map_map]
  have e : ts.map (rowTag b cs ∘ (fun w => w % 8192)) = ts.map viewTag :=
    List.map_congr_left (fun w hw => known w hw)
  rw [e]
  exact h.2

def twinShort (b xs _codes : List ℕ) (special : ℕ) (more : List ℕ) :=
  let ys := regular special xs
  ((ys.all fun x => safe x x) && true) &&
    (special == 0 || ((!more.isEmpty) && (more.all fun n => valid (sheet (special::b) n)) &&
      xs.all fun x => !(compatible [special] x) || solo (special::b) more [] x))


def frontOnly (b ts : List ℕ) (v : Rec) :=
  !v.2.1.isEmpty && (v.2.1.all fun n => valid (sheet b n)) &&
    twinShort b (pool 6 0 b ts) v.2.1 v.1 v.2.2

theorem front_ok {b ts : List ℕ} {v : Rec}
    (check : frontOnly b ts v = true)
    (chart : checkPair b v.2.1 (regular v.1 (pool 6 0 b ts)) = true) :
    verify 6 0 b ts v = true := by
  rw [frontOnly,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at check
  obtain ⟨⟨ne,good⟩,light⟩ := check
  have e : twin b (pool 6 0 b ts) v.2.1 v.1 v.2.2 = true := by
    simpa only [twinShort,twin,chart] using light
  simp [verify,ne,good,e]

theorem byTiles {K : Deck} {S T : List ℕ} {v : Rec} {i : ℕ}
    (complete : Complete 3 S) (width : K.width = 6)
    (prev : Through 6 0 K i)
    (known : verifiedTags (rows K i) v.2.1 T)
    (check : frontOnly (rows K i) S v = true)
    (chart : wholeChart v.2.1 (regular v.1 (pool 6 0 (rows K i) S)) T = true) :
    Through 6 0 K (i+1) := by
  intro j hj
  by_cases lt : j < i
  · exact prev _ lt
  have h : j = i := by omega
  subst j
  intro R goal
  exact verify_ok complete (by simp [rows,readRow_length,width]) (by decide)
    goal (front_ok check (chart_ok known chart))
end Ind13
namespace Ind13
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
section
def t3 : List ℕ := [7,11,19,35,67,131,259,515,1027,2051,4099,13,21,37,69,133,261,517,1029,2053,4101,25,41,73,137,265,521,1033,2057,4105,49,81,145,273,529,1041,2065,4113,97,161,289,545,1057,2081,4129,193,321,577,1089,2113,4161,385,641,1153,2177,4225,769,1281,2305,4353,1537,2561,4609,3073,5121,6145,14,22,38,70,134,262,518,1030,2054,4102,26,42,74,138,266,522,1034,2058,4106,50,82,146,274,530,1042,2066,4114,98,162,290,546,1058,2082,4130,194,322,578,1090,2114,4162,386,642,1154,2178,4226,770,1282,2306,4354,1538,2562,4610,3074,5122,6146,28,44,76,140,268,524,1036,2060,4108,52,84,148,276,532,1044,2068,4116,100,164,292,548,1060,2084,4132,196,324,580,1092,2116,4164,388,644,1156,2180,4228,772,1284,2308,4356,1540,2564,4612,3076,5124,6148,56,88,152,280,536,1048,2072,4120,104,168,296,552,1064,2088,4136,200,328,584,1096,2120,4168,392,648,1160,2184,4232,776,1288,2312,4360,1544,2568,4616,3080,5128,6152,112,176,304,560,1072,2096,4144,208,336,592,1104,2128,4176,400,656,1168,2192,4240,784,1296,2320,4368,1552,2576,4624,3088,5136,6160,224,352,608,1120,2144,4192,416,672,1184,2208,4256,800,1312,2336,4384,1568,2592,4640,3104,5152,6176,448,704,1216,2240,4288,832,1344,2368,4416,1600,2624,4672,3136,5184,6208,896,1408,2432,4480,1664,2688,4736,3200,5248,6272,1792,2816,4864,3328,5376,6400,3584,5632,6656,7168]
def t4 : List ℕ := [15,23,39,71,135,263,519,1031,2055,4103,27,43,75,139,267,523,1035,2059,4107,51,83,147,275,531,1043,2067,4115,99,163,291,547,1059,2083,4131,195,323,579,1091,2115,4163,387,643,1155,2179,4227,771,1283,2307,4355,1539,2563,4611,3075,5123,6147,29,45,77,141,269,525,1037,2061,4109,53,85,149,277,533,1045,2069,4117,101,165,293,549,1061,2085,4133,197,325,581,1093,2117,4165,389,645,1157,2181,4229,773,1285,2309,4357,1541,2565,4613,3077,5125,6149,57,89,153,281,537,1049,2073,4121,105,169,297,553,1065,2089,4137,201,329,585,1097,2121,4169,393,649,1161,2185,4233,777,1289,2313,4361,1545,2569,4617,3081,5129,6153,113,177,305,561,1073,2097,4145,209,337,593,1105,2129,4177,401,657,1169,2193,4241,785,1297,2321,4369,1553,2577,4625,3089,5137,6161,225,353,609,1121,2145,4193,417,673,1185,2209,4257,801,1313,2337,4385,1569,2593,4641,3105,5153,6177,449,705,1217,2241,4289,833,1345,2369,4417,1601,2625,4673,3137,5185,6209,897,1409,2433,4481,1665,2689,4737,3201,5249,6273,1793,2817,4865,3329,5377,6401,3585,5633,6657,7169,30,46,78,142,270,526,1038,2062,4110,54,86,150,278,534,1046,2070,4118,102,166,294,550,1062,2086,4134,198,326,582,1094,2118,4166,390,646,1158,2182,4230,774,1286,2310,4358,1542,2566,4614,3078,5126,6150,58,90,154,282,538,1050,2074,4122,106,170,298,554,1066,2090,4138,202,330,586,1098,2122,4170,394,650,1162,2186,4234,778,1290,2314,4362,1546,2570,4618,3082,5130,6154,114,178,306,562,1074,2098,4146,210,338,594,1106,2130,4178,402,658,1170,2194,4242,786,1298,2322,4370,1554,2578,4626,3090,5138,6162,226,354,610,1122,2146,4194,418,674,1186,2210,4258,802,1314,2338,4386,1570,2594,4642,3106,5154,6178,450,706,1218,2242,4290,834,1346,2370,4418,1602,2626,4674,3138,5186,6210,898,1410,2434,4482,1666,2690,4738,3202,5250,6274,1794,2818,4866,3330,5378,6402,3586,5634,6658,7170,60,92,156,284,540,1052,2076,4124,108,172,300,556,1068,2092,4140,204,332,588,1100,2124,4172,396,652,1164,2188,4236,780,1292,2316,4364,1548,2572,4620,3084,5132,6156,116,180,308,564,1076,2100,4148,212,340,596,1108,2132,4180,404,660,1172,2196,4244,788,1300,2324,4372,1556,2580,4628,3092,5140,6164,228,356,612,1124,2148,4196,420,676,1188,2212,4260,804,1316,2340,4388,1572,2596,4644,3108,5156,6180,452,708,1220,2244,4292,836,1348,2372,4420,1604,2628,4676,3140,5188,6212,900,1412,2436,4484,1668,2692,4740,3204,5252,6276,1796,2820,4868,3332,5380,6404,3588,5636,6660,7172,120,184,312,568,1080,2104,4152,216,344,600,1112,2136,4184,408,664,1176,2200,4248,792,1304,2328,4376,1560,2584,4632,3096,5144,6168,232,360,616,1128,2152,4200,424,680,1192,2216,4264,808,1320,2344,4392,1576,2600,4648,3112,5160,6184,456,712,1224,2248,4296,840,1352,2376,4424,1608,2632,4680,3144,5192,6216,904,1416,2440,4488,1672,2696,4744,3208,5256,6280,1800,2824,4872,3336,5384,6408,3592,5640,6664,7176,240,368,624,1136,2160,4208,432,688,1200,2224,4272,816,1328,2352,4400,1584,2608,4656,3120,5168,6192,464,720,1232,2256,4304,848,1360,2384,4432,1616,2640,4688,3152,5200,6224,912,1424,2448,4496,1680,2704,4752,3216,5264,6288,1808,2832,4880,3344,5392,6416,3600,5648,6672,7184,480,736,1248,2272,4320,864,1376,2400,4448,1632,2656,4704,3168,5216,6240,928,1440,2464,4512,1696,2720,4768,3232,5280,6304,1824,2848,4896,3360,5408,6432,3616,5664,6688,7200,960,1472,2496,4544,1728,2752,4800,3264,5312,6336,1856,2880,4928,3392,5440,6464,3648,5696,6720,7232,1920,2944,4992,3456,5504,6528,3712,5760,6784,7296,3840,5888,6912,7424,7680]
theorem u256 : MaskCover t3 t4 256 := maskMore (maskStart _ _) (by decide +kernel)
theorem u512 : MaskCover t3 t4 512 := maskMore u256 (by decide +kernel)
theorem u768 : MaskCover t3 t4 768 := maskMore u512 (by decide +kernel)
theorem u1024 : MaskCover t3 t4 1024 := maskMore u768 (by decide +kernel)
theorem u1280 : MaskCover t3 t4 1280 := maskMore u1024 (by decide +kernel)
theorem u1536 : MaskCover t3 t4 1536 := maskMore u1280 (by decide +kernel)
theorem u1792 : MaskCover t3 t4 1792 := maskMore u1536 (by decide +kernel)
theorem u2048 : MaskCover t3 t4 2048 := maskMore u1792 (by decide +kernel)
theorem u2304 : MaskCover t3 t4 2304 := maskMore u2048 (by decide +kernel)
theorem u2560 : MaskCover t3 t4 2560 := maskMore u2304 (by decide +kernel)
theorem u2816 : MaskCover t3 t4 2816 := maskMore u2560 (by decide +kernel)
theorem u3072 : MaskCover t3 t4 3072 := maskMore u2816 (by decide +kernel)
theorem u3328 : MaskCover t3 t4 3328 := maskMore u3072 (by decide +kernel)
theorem u3584 : MaskCover t3 t4 3584 := maskMore u3328 (by decide +kernel)
theorem u3840 : MaskCover t3 t4 3840 := maskMore u3584 (by decide +kernel)
theorem u4096 : MaskCover t3 t4 4096 := maskMore u3840 (by decide +kernel)
theorem u4352 : MaskCover t3 t4 4352 := maskMore u4096 (by decide +kernel)
theorem u4608 : MaskCover t3 t4 4608 := maskMore u4352 (by decide +kernel)
theorem u4864 : MaskCover t3 t4 4864 := maskMore u4608 (by decide +kernel)
theorem u5120 : MaskCover t3 t4 5120 := maskMore u4864 (by decide +kernel)
theorem u5376 : MaskCover t3 t4 5376 := maskMore u5120 (by decide +kernel)
theorem u5632 : MaskCover t3 t4 5632 := maskMore u5376 (by decide +kernel)
theorem u5888 : MaskCover t3 t4 5888 := maskMore u5632 (by decide +kernel)
theorem u6144 : MaskCover t3 t4 6144 := maskMore u5888 (by decide +kernel)
theorem u6400 : MaskCover t3 t4 6400 := maskMore u6144 (by decide +kernel)
theorem u6656 : MaskCover t3 t4 6656 := maskMore u6400 (by decide +kernel)
theorem u6912 : MaskCover t3 t4 6912 := maskMore u6656 (by decide +kernel)
theorem u7168 : MaskCover t3 t4 7168 := maskMore u6912 (by decide +kernel)
theorem u7424 : MaskCover t3 t4 7424 := maskMore u7168 (by decide +kernel)
theorem u7680 : MaskCover t3 t4 7680 := maskMore u7424 (by decide +kernel)
theorem u7936 : MaskCover t3 t4 7936 := maskMore u7680 (by decide +kernel)
theorem u8192 : MaskCover t3 t4 8192 := maskMore u7936 (by decide +kernel)
theorem c3 : Complete 3 t3 := (maskFinish u8192).1
theorem c4 : Complete 4 t4 := (maskFinish u8192).2
def d10 : Deck := ⟨1,0,1,0x7⟩
def d11 : Deck := ⟨1,1,1,0xf⟩
def d20 : Deck := ⟨2,0,2,0x1c001c032007⟩
def d21 : Deck := ⟨2,1,2,0x38003c06200f⟩
def d22 : Deck := ⟨2,2,2,0x78003c0e200f⟩
def d30 : Deck := ⟨3,0,5,0x700070007070006400e06200c801c0540190038184032007⟩
def d31 : Deck := ⟨3,1,7,0x380038003c320070007870006200f06800c401e0c2018803c0a4031007830406200f⟩
def d32 : Deck := ⟨3,2,4,0x8883c001e182038803c12407100786040e200f⟩
def d40 : Deck := ⟨4,0,16,0x7000700070007380038003200719003800320071c001880320070c4018803200705401880320070c201880320070e000a803200706200a803200702a00a803200701a00a80320071c001840320070c10184032007045018403200701501840320070c08184032007⟩
def d41 : Deck := ⟨4,1,21,0x320070006200f1a0034006200f190034006200f0b0034006200f188034006200f188030806200f0a8030806200f182030806200f0d0014806200f070014806200f0c8014806200f0c2014806200f052014806200f032014806200f04a014806200f188030406200f0a8030406200f181030406200f089030406200f029030406200f180830406200f⟩
def d42 : Deck := ⟨4,2,13,0x11104441e000f09104441e000f11084441e000f14806080e200f0c202480e200f09202480e200f05202480e200f18102480e200f09102480e200f14106040e200f10906040e200f04906040e200f30086040e200f⟩
def d50 : Deck := ⟨5,0,43,0x30086400e000c801cc40188031006400e2a00c4018803200730206200c40190038c1015006200c801c3080a8031006400e114054018803200718082a00c4019003990038002a00c801c6800c4015006400e31006200a80320070d0015005401900383800a802a00c801c380034015006400e0c101a00a80320076400e000c20190039a0030406100c801cc10182030806400e6040c1018403200714206080c2019003980830406100c801c70008a030806400e32004501840320070d002280c20190038c1011406100c801c30808a030806400e124045018403200705202280c2019003845011406100c801c60408a030806400e12204501840320071c000a80c2019003861005406100c801c12802a030806400e05401501840320070c100a80c2019003824805406100c801c0a402a030806400ee000c0818403200730106040c2019003882830206100c801c054181030806400e6010c08184032007⟩
def d51 : Deck := ⟨5,1,71,0x15006200c2018803c64015006100c401e2a00a8030806200f0d0054018403100798402a00c2018803c52015006100c401e3040a8030806200f112054018403100798042a00c2018803c5801a002900c401e6200d0014806200f19003800a403100786101c0052018803c54019002900c401e2600c8014806200f07006400a40310079840320052018803c50819002900c401e2880c2014806200f0e002900a40310078c40148052018803c3200a402900c401e148052014806200f06402900a403100786400c8052018803c30206402900c401e16004a014806200f07002500a40310078c40128052018803c25009402900c401e06804a014806200f08c02500a40310078c04128052018803ca8031006080c401e520188030406200f6080c401820310078c802a00c1018803c54015006080c401e1a00a8030406200f30805401820310078a402a00c1018803c60415006080c401e504181030406200f6010c081820310078d002240c1018803c64011206080c401e260089030406200f0b0044818203100798402240c1018803c4a011206080c401e304089030406200f122044818203100785102240c1018803c44811206080c401e602089030406200f121044818203100786800a40c1018803c62005206080c401e190029030406200f092014818203100782900a40c1018803c22805206080c401e094029030406200f181014818203100784880a40c1018803c14405206080c401e450180830406200f0a80c0418203100790486020c1018803c0a430106080c401ec01180830406200f⟩
def d52 : Deck := ⟨5,2,33,0x14409104441e000f0a108842220f00079048442111078003c42422108883c001e44111084441e000f15006101240710078620248092038803c3100a404901c401e0c805202480e200f0d00c081240710079440604092038803c24830204901c401e1c009102480e200f18804881240710078610244092038803c18812204901c401e21409102480e200f08a04881240710079808244092038803c48412204901c401e31014106040e200f2480a083020710078a10424181038803c9042120c081c401e28404906040e200f09202483020710078290124181038803c6040920c081c401e22204906040e200f09102483020710078a08c02181038803c1246010c081c401f80130086040e200f⟩
def d60 : Deck := ⟨6,0,149,0x15006200c401880320072820a8031006200c801c8282a00c401880320076008a8031006200c801ca203040540188032007128061015006200c801c2a018405401880320071a0045015006200c801c58011405401880320070e0045015006200c801cc0811405401880320072a00c0415006200c801c98030105401880320070e00c0415006200c801d84030105401880320072900c0415006200c801ca0830105401880320072420c0415006200c801c888301054018803200720a0c0415006200c801d8043010540188032007540190038002a00c801cb0034006200a803200716006800a802a00c801cc401a002a00a803200719003800a802a00c801c6040e002a00a803200718083800a802a00c801cc801c001a00a80320071a0030406802a00c801c6400c101a00a80320070b0030406802a00c801c6040c101a00a8032007a80320070006100c801d6006800c10184032007c401a0030406100c801d4086800c10184032007406180830406100c801d90038004501840320072c00c8011406100c801ca8032004501840320076100c8011406100c801cd001a004501840320071a0068011406100c801c5801a00450184032007310068011406100c801c6081a00450184032007142068011406100c801c4881a004501840320070a2068011406100c801c4281a0045018403200708a068011406100c801cc041a00450184032007181068011406100c801cd001840450184032007190061011406100c801cc0818404501840320071c0049011406100c801c5201240450184032007128049011406100c801c7000a404501840320070c8029011406100c801c2a00a40450184032007068029011406100c801c6100a40450184032007181029011406100c801c2240a40450184032007180829011406100c801ca4030204501840320072480c0811406100c801c86030204501840320076040c0811406100c801c84830204501840320070920c0811406100c801c8283020450184032007188048811406100c801c5201220450184032007128048811406100c801c1a01220450184032007304048811406100c801c49012204501840320070a4048811406100c801c450122045018403200710a048811406100c801c228122045018403200704a048811406100c801c0a81220450184032007106048811406100c801cc0212204501840320076400e0005406100c801cd001840150184032007148061005406100c801cc0818401501840320071c0025005406100c801c3800940150184032007182025005406100c801c3040540150184032007340060805406100c801c5201820150184032007128060805406100c801c1a01820150184032007304060805406100c801c508182015018403200710a060805406100c801c68009201501840320070e0024805406100c801c62009201501840320070a8024805406100c801c2600920150184032007184024805406100c801c2880920150184032007062024805406100c801c228092015018403200702a024805406100c801c21809201501840320071c0014805406100c801c3100520150184032007064014805406100c801c3080520150184032007046014805406100c801c09805201501840320070c0814805406100c801f4006020c08184032007504180830206100c801d4086020c08184032007c01180830206100c801dc0020a0c08184032007310082830206100c801c94020a0c08184032007150082830206100c801cc0820a0c08184032007212082830206100c801c82820a0c0818403200710a082830206100c801d80420a0c08184032007209082830206100c801cd0002a0c0818403200714200a830206100c801c42802a0c0818403200704a00a830206100c801c0a802a0c0818403200730100a830206100c801c50402a0c0818403200710900a830206100c801c12402a0c08184032007c01180430206100c801d0146010c08184032007015180430206100c801f0026010c08184032007⟩
def d61 : Deck := ⟨6,1,200,0x3c0014805406100c801c71005201501840320071c2014805406100c801f0146010c081840320071820a402a00c2018803c5403040a8030806200f1820b00340052018803c9082c00d0014806200f19006101c0052018803c5080e00c8014806200f1421840320052018803c6402840c8014806200f2500a10320052018803c4c02840c8014806200f1840a10320052018803c9102840c8014806200f1880700148052018803c4901c0052014806200f2900c40148052018803c580190052014806200f1900640148052018803c4c0190052014806200f0b00640148052018803cc20190052014806200f1440640148052018803c290190052014806200f1140640148052018803c482190052014806200f0c80320148052018803c540190032014806200f30806400c8052018803c580181032014806200f1500580128052018803c2500e004a014806200f0b00c40128052018803c1c031004a014806200f6080c40128052018803c25031004a014806200f2808c40128052018803c38012804a014806200f0d001a0128052018803c62006804a014806200f0c401a0128052018803dc0011804a014806200f3100460128052018803c4c011804a014806200f0700460128052018803cc2011804a014806200f3008460128052018803c48211804a014806200f0e00c04128052018803cc04540188030406200f48115006200c1018803c6041a00a8030406200f1810a402a00c1018803ca403020a8030406200f1500c082a00c1018803cc203020a8030406200f2820c082a00c1018803c4483020a8030406200f2c00d002240c1018803ca40340089030406200f1500d002240c1018803c8c0340089030406200f3080d002240c1018803ca08340089030406200f1420d002240c1018803c888340089030406200f1120d002240c1018803cc04340089030406200f29009802240c1018803c700160089030406200f15005802240c1018803c608160089030406200f10a05802240c1018803cc02160089030406200f13018402240c1018803c700250089030406200f2a009402240c1018803c640250089030406200f15009402240c1018803c340250089030406200f23009402240c1018803c2c0250089030406200f60809402240c1018803c920250089030406200f18209402240c1018803c508250089030406200f22209402240c1018803c448250089030406200f09209402240c1018803c148250089030406200f30109402240c1018803c844250089030406200f60089402240c1018803c610244089030406200f19005102240c1018803c340144089030406200f14805102240c1018803c4a0144089030406200f18405102240c1018803c150144089030406200f10c05102240c1018803c444144089030406200f30085102240c1018803c488602089030406200f0d009082240c1018803c920242089030406200f14809082240c1018803c8a0242089030406200f11209082240c1018803c248242089030406200f05209082240c1018803c828242089030406200f60089082240c1018803ca80310029030406200f0d00c400a40c1018803d820310029030406200f1a006400a40c1018803c540190029030406200f13006400a40c1018803c2c0190029030406200f30806400a40c1018803c508190029030406200f09206400a40c1018803c604190029030406200f1a004900a40c1018803c450124029030406200f0c802900a40c1018803c680114029030406200f0d004500a40c1018803c4c0114029030406200f0b004500a40c1018803cc20114029030406200f14804500a40c1018803c310114029030406200f12404500a40c1018803c290114029030406200f09404500a40c1018803c150114029030406200f14204500a40c1018803c488114029030406200f18104500a40c1018803ce00094029030406200f1a002500a40c1018803c640094029030406200f0b002500a40c1018803c620094029030406200f18402500a40c1018803c290094029030406200f09402500a40c1018803c0d0094029030406200f08c02500a40c1018803c604094029030406200f0c102500a40c1018803c244094029030406200f18082500a40c1018803c340302029030406200f15004880a40c1018803c4c0122029030406200f14804880a40c1018803c320122029030406200f0c204880a40c1018803c448122029030406200f05204880a40c1018803c428122029030406200f38002880a40c1018803c6200a2029030406200f0c802880a40c1018803c6080a2029030406200f08a02880a40c1018803c1280a2029030406200f18082880a40c1018803ca40450180830406200f25011406020c1018803d220450180830406200f44811406020c1018803c540150180830406200f24805406020c1018803c520150180830406200f20905406020c1018803ca80412180830406200f21210486020c1018803d028412180830406200f41110486020c1018803c340052180830406200f28801486020c1018803c920052180830406200f0c801486020c1018803c248052180830406200f05201486020c1018803c828052180830406200f08a01486020c1018803ca04052180830406200f21101486020c1018803c244052180830406200f82830046020c1018803c2a0c01180830406200f80930046020c1018803c0a4c01180830406200f⟩
def d62 : Deck := ⟨6,2,137,0x3c0011804a014806200f7100460128052018803ccc011804a014806200f1700460128052018803dc0211804a014806200f3208460128052018803de00094029030406200f3a002500a40c1018803ce40094029030406200f1b002500a40c1018803ce20094029030406200f38402500a40c1018803c690094029030406200f19402500a40c1018803ce04094029030406200f19102500a40c1018803ce02094029030406200f78002880a40c1018803ce200a2029030406200f38202880a40c1018803c6280a2029030406200f38082880a40c1018803e2a0c01180830406200f82930046020c1018803c31014409104441e000f1220508442111078003c50414211084441e000f1211048442111078003d04441211084441e000f1220848442111078003c28421211084441e000f2110848442111078003c24421211084441e000f1091104442111078003d10244111084441e000f1600620148092038803ce000c805202480e200f1c00320148092038803c6040c805202480e200f1808320148092038803c38012418102480e200f1500490604092038803ca2012418102480e200f1880610244092038803c5400c409102480e200f0c40310244092038803c2900c409102480e200f0c20850244092038803c28821409102480e200f2120850244092038803dc0011409102480e200f3800450244092038803cd0011409102480e200f1c00450244092038803cc1011409102480e200f1840450244092038803c51011409102480e200f0c40450244092038803c49011409102480e200f0a40450244092038803c19011409102480e200f3020450244092038803c50811409102480e200f1220450244092038803c18811409102480e200f1120450244092038803c14811409102480e200f3010450244092038803cc0211409102480e200f1408450244092038803c62060209102480e200f10a1808244092038803f80024209102480e200f6400908244092038803cb0024209102480e200f1c00908244092038803d82024209102480e200f2880908244092038803c62024209102480e200f6020908244092038803c90824209102480e200f0c20908244092038803c82824209102480e200f08a0908244092038803d80424209102480e200f6008908244092038803c90224209102480e200f1900a10424181038803c54048210906040e200f2881208424181038803d12048210906040e200f2500a10124181038803dc000a404906040e200f3800290124181038803cd000a404906040e200f3040290124181038803c6100a404906040e200f1440290124181038803c4900a404906040e200f0a40290124181038803c1900a404906040e200f3010290124181038803c6040a404906040e200f1210290124181038803c4440a404906040e200f3008290124181038803c54030204906040e200f2880c08124181038803c24830204906040e200f1600888124181038803c94022204906040e200f1880888124181038803c50822204906040e200f0920888124181038803ca0422204906040e200f7000488124181038803cd0012204906040e200f3200488124181038803c58012204906040e200f3080488124181038803c62012204906040e200f3020488124181038803c50812204906040e200f1220488124181038803c18812204906040e200f10a0488124181038803c22812204906040e200f3010488124181038803c48412204906040e200f3008488124181038803c92028230086040e200f1420248c02181038803c60409230086040e200f1110248c02181038803d50180130086040e200f1416004c02181038803c12580130086040e200f⟩
def d70 : Deck := ⟨7,0,430,0x92054018082a00c4019003b020a80301054018803200724215006020a8031006400e4240e00c0415006200c801c4281c018082a00c40190039048380301054018803200760087006020a8031006400e4142900c0415006200c801c42852018082a00c40190038150a40301054018803200740914806020a8031006400f8012900c0415006200c801d8403200700150054019003aa00c801c001a00a8032007c201900380034015006400e5801a0030406802a00c801d88034006080d005401900395006400c101a00a80320071c00580182034015006400e6400b0030406802a00c801c50416006080d005401900398042c00c101a00a8032007320160064008a030806400e9402c00c8011406100c801d84058019002280c20190039810b003200450184032007482160064008a030806400f880340068011406100c801c4286800d002280c201900388506801a004501840320072090b0034008a030806400ec01160068011406100c801c6806200d002280c2019003e080c401a0045018403200710a188034008a030806400e540182068011406100c801cc403040d002280c201900389406081a004501840320073040c1034008a030806400e602182068011406100c801ca082840d002280c201900390505081a004501840320072090a1034008a030806400ec01142068011406100c801c6201440d002280c20190038a402881a00450184032007128051034008a030806400e2140a2068011406100c801c4241440d002280c201900398042881a00450184032007160045034008a030806400e24208a068011406100c801cc021140d002280c20190039a006041a004501840320073100c0834008a030806400e510181068011406100c801c9203020d002280c201900389406041a004501840320072180c0834008a030806400e230181068011406100c801cc103020d002280c201900391206041a004501840320072820c0834008a030806400e484181068011406100c801c4883020d002280c201900390906041a0045018403200710a0c0834008a030806400e054181068011406100c801c8183020d002280c2019003b0086041a004501840320076008c0834008a030806400e540190061011406100c801c4a03200c202280c2019003981064018404501840320072480e0024808a030806400e2501c0049011406100c801cc1038009202280c2019003980870012404501840320076400e0014808a030806400e2500c8029011406100c801c48819005202280c201900389083200a40450184032007300864014808a030806400e3800a8029011406100c801c2240d005202280c20190038c041a00a404501840320072c00c2014808a030806400e520184029011406100c801c2a030805202280c2019003b0206100a40450184032007310044814808a030806400e320089029011406100c801c61011205202280c201900389102240a40450184032007301044814808a030806400ec80180829011406100c801cb0030105202280c201900385406020a404501840320072090c0414808a030806400e6402900c0811406100c801d44052018102280c20190039240a403020450184032007228148060408a030806400e8302900c0811406100c801d81052018102280c20190039110a403020450184032007412148060408a030806400e4142900c0811406100c801d20842418102280c20190039110248302045018403200720a049060408a030806400ec010920c0811406100c801c58031009102280c20190038d00520122045018403200720a0a4024408a030806400e380128048811406100c801c92025009102280c201900390504a012204501840320071c0034024408a030806400e340068048811406100c801c6200d009102280c20190038a101a01220450184032007122034024408a030806400e144068048811406100c801c4480d009102280c201900388501a0122045018403200708a034024408a030806400e20c068048811406100c801cc040d009102280c201900398041a012204501840320071a0182024408a030806400ea20304048811406100c801c52060809102280c20190038940c101220450184032007c04182024408a030806400e214304048811406100c801c70024809102280c201900398804901220450184032007250092024408a030806400e2a0124048811406100c801c60824809102280c20190038a1049012204501840320070c2092024408a030806400e444124048811406100c801c28824809102280c20190039090490122045018403200708a092024408a030806400e094124048811406100c801d80424809102280c2019003b0044901220450184032007122052024408a030806400e2240a4048811406100c801c22814809102280c20190038250290122045018403200701a052024408a030806400e6010a4048811406100c801c50214809102280c20190038450450122045018403200704a08a024408a030806400e054114048811406100c801d80222809102280c201900392044501220450184032007242085024408a030806400e44410a048811406100c801c48811409102280c2019003831022812204501840320071a0025024408a030806400e62004a048811406100c801c4a009409102280c2019003891012812204501840320070a2025024408a030806400e38002a048811406100c801c52005409102280c20190038a100a812204501840320070c2015024408a030806400e540106048811406100c801c68020c09102280c2019003b0804181220450184032007310083024408a030806400e290106048811406100c801c4a020c09102280c2019003b0204181220450184032007222083024408a030806400e144106048811406100c801c84820c09102280c2019003905041812204501840320074c0180424408a030806400e380300848811406100c801c52060109102280c20190038940c021220450184032007504180424408a030806400e284300848811406100c801c30860109102280c20190038850c02122045018403200708a180424408a030806400e094300848811406100c801c0a860109102280c2019003a030c021220450184032007c01180424408a030806400ea02300848811406100c801ea00c801c000a80c2019003ac00d001840150184032007c401a0030802a030806400e700148061005406100c801d9002900c200a80c2019003aa00c0818401501840320076400e0012802a030806400e6800e0025005406100c801c6401c004a00a80c20190039600608094015018403200714806080a802a030806400e2840c1015005406100c801cc0418202a00a80c2019003ac00d001820150184032007c401a0030402a030806400e700148060805406100c801d9002900c100a80c20190038d0052018201501840320072600a4030402a030806400e620148060805406100c801c8a02900c100a80c201900389105201820150184032007340094030402a030806400e680068060805406100c801c6200d00c100a80c20190038c201a01820150184032007144034030402a030806400e284068060805406100c801c4280d00c100a80c201900384501a01820150184032007106034030402a030806400e602068060805406100c801cc020d00c100a80c20190039c0050818201501840320076400a1030402a030806400e504142060805406100c801cb0034004900a80c2019003b1006800920150184032007320070012402a030806400e3100e0024805406100c801c6101c004900a80c2019003891038009201501840320072c00c4012402a030806400e540188024805406100c801ca4031004900a80c2019003b04062009201501840320071c0054012402a030806400e6400a8024805406100c801c58015004900a80c20190038c802a00920150184032007150054012402a030806400e6100a8024805406100c801c61015004900a80c20190038a202a00920150184032007124054012402a030806400e1840a8024805406100c801c48815004900a80c201900388902a00920150184032007106054012402a030806400e6020a8024805406100c801cc0215004900a80c20190038910260092015018403200706204c012402a030806400e20c098024805406100c801c09813004900a80c2019003980426009201501840320071c0051012402a030806400e6400a2024805406100c801c62014404900a80c20190038a1028809201501840320071a0031012402a030806400e148062024805406100c801c2280c404900a80c201900384301880920150184032007180831012402a030806400e38008a024805406100c801c68011404900a80c201900387002280920150184032007310045012402a030806400e32008a024805406100c801c51011404900a80c20190038a102280920150184032007122045012402a030806400e32002a024805406100c801c34005404900a80c201900386100a80920150184032007092015012402a030806400e0a402a024805406100c801c21805404900a80c20190038c080a80920150184032007180815012402a030806400e1c0086024805406100c801d90038002900a80c20190039a00310052015018403200716006200a402a030806400e2900c4014805406100c801cc1018802900a80c20190038a10310052015018403200709803200a402a030806400e304064014805406100c801c3080c802900a80c20190038450190052015018403200704a03200a402a030806400e301064014805406100c801c3020c802900a80c20190039a00308052015018403200730206100a402a030806400e380046014805406100c801c68008c02900a80c2019003870011805201501840320070c802300a402a030806400e308046014805406100c801c60808c02900a80c2019003851011805201501840320071c001300a402a030806400e184026014805406100c801c12804c02900a80c201900380d009805201501840320070c081300a402a030806400e6800c0814805406100c801c51018102900a80c20190038a10302052015018403200710606040a402a030806400e6020c0814805406100c801c50418102900a80c2019003f0014106020c08184032007e002810c04181030806400ea04c01180830206100c801f40062010506040c2019003aa00c4020a0c081840320072601880414181030806400e8a0310082830206100c801c90862010506040c2019003b80094020a0c081840320077000a80414181030806400e604150082830206100c801c4882a010506040c2019003885054020a0c0818403200702a0a80414181030806400e442150082830206100c801c8442a010506040c2019003904854020a0c08184032007d001810414181030806400ee0010a082830206100c801c94021410506040c2019003d80180420a0c081840320073023008414181030806400e414601082830206100c801dc0041210506040c2019003a28082420a0c081840320074061048414181030806400eb0034000a830206100c801f10068001506040c20190039c0050802a0c081840320076400a10054181030806400e50414200a830206100c801cc4009401506040c2019003aa00c0402a0c081840320071481808054181030806400e28430100a830206100c801f00460201506040c20190039c0050402a0c081840320076400a08054181030806400e31014100a830206100c801c92028201506040c2019003894050402a0c081840320070a80a08054181030806400e0d014100a830206100c801cc1028201506040c2019003942050402a0c081840320072240a08054181030806400e24814100a830206100c801c60828201506040c2019003921050402a0c0818403200710a0a08054181030806400e11414100a830206100c801c12828201506040c2019003815050402a0c081840320072060a08054181030806400e20c14100a830206100c801d80428201506040c2019003940850402a0c081840320072090a08054181030806400e68010900a830206100c801c98021201506040c20190038b0042402a0c081840320072480848054181030806400e60810900a830206100c801c50821201506040c2019003831042402a0c081840320072120848054181030806400e41410900a830206100c801c12821201506040c2019003903042402a0c081840320076010848054181030806400e34004900a830206100c801cc4009201506040c20190038c8012402a0c081840320071500248054181030806400e30804900a830206100c801c51009201506040c2019003892012402a0c081840320070a20248054181030806400e22404900a830206100c801c24809201506040c2019003829012402a0c081840320071060248054181030806400e10c04900a830206100c801c09809201506040c2019003980812402a0c081840320071210248054181030806400e14204900a830206100c801cc0209201506040c2019003e0810146010c081840320074502028c02181030806400f804405180430206100c801d04880a30086040c2019003a0510146010c081840320078112028c02181030806400f012405180430206100c801d50002a30086040c20190038a100546010c0818403200704a00a8c02181030806400e054015180430206100c801f00402a30086040c2019003a2080546010c0818403200714100a8c02181030806400e812015180430206100c801c0a402a30086040c201900380ab0026010c08184032007⟩
def d71 : Deck := ⟨7,1,314,0x91028430806400a403100789806102840c8014806200f19009203800a402900c401e6101440640148052018803c6401480c802900a40310078980290190052014806200f13006401900a402900c401e1600c80320148052018803c48219006402900a40310079500580181032014806200f2140a802c009402900c401e5016080c40128052018803c38012818802500a4031007898025031004a014806200f07004a062009402900c401e1c02808c40128052018803c4c01c009402500a40310078b0034006804a014806200f18806800d009402900c401e3100c401a0128052018803f02061008c02500a40310078904c2011804a014806200f0e0090423009402900c401e3041208460128052018803ca083020d005401820310079180a08340089030406200f290111068011206080c401e6102220d002240c1018803c8c06021a004481820310078850700160089030406200f2c00c102c011206080c401e2a018205802240c1018803c5402140b004481820310078890700250089030406200f0920e004a011206080c401e1242a009402240c1018803c608160128044818203100788902c0250089030406200f20a05804a011206080c401e44424809402240c1018803cc0449012804481820310079500608250089030406200f1500c104a011206080c401e1a018209402240c1018803c64028412804481820310078680508250089030406200f1840a104a011206080c401ec1022209402240c1018803c34022412804481820310078a80248250089030406200f23004904a011206080c401e2a030109402240c1018803c8c060212804481820310079110c04250089030406200f2c00c8028811206080c401e24819005102240c1018803c5201a00a204481820310078c20340144089030406200f121068028811206080c401e2220d005102240c1018803cb002900a204481820310078c80520144089030406200f1300a4028811206080c401e30814805102240c1018803c4902900a204481820310078c804a0144089030406200f0d0094028811206080c401e49012805102240c1018803c6102500a2044818203100784a04a0144089030406200f20c094028811206080c401e22212805102240c1018803c1442500a2044818203100798044a0144089030406200f124088828811206080c401e30830085102240c1018803c5081a012104481820310078890340242089030406200f1c0124048411206080c401e54024809082240c1018803c54049012104481820310079180920242089030406200f508124048411206080c401e28424809082240c1018803c88849012104481820310078680520242089030406200f0b00a4048411206080c401e22414809082240c1018803c14829012104481820310078190520242089030406200f20a0a4048411206080c401e50114809082240c1018803d12045012104481820310078a408a0242089030406200f40a114048411206080c401ec0122809082240c1018803d20245012104481820310078610448242089030406200f142049048411206080c401e30405209082240c1018803c89041412104481820310078a10828242089030406200f422105048411206080c401f40260089082240c1018803cc045401880148182031007a408a80310029030406200f112068062005206080c401e3020b006400a40c1018803c6802840c801481820310079280508190029030406200f3080a1032005206080c401e48814206400a40c1018803c4902840c801481820310078d00248190029030406200f150049032005206080c401e26009206400a40c1018803ca803020c801481820310078a80604190029030406200f1300c0832005206080c401e61018106400a40c1018803c54034009201481820310079440680124029030406200f0c40d0024805206080c401e2281a004900a40c1018803c50834009201481820310079408680124029030406200f130064014805206080c401e1600c802900a40c1018803c8c034008a01481820310079840680114029030406200f2240d0022805206080c401e1281a004500a40c1018803ca0434008a01481820310078a08680114029030406200f1a0068022805206080c401e2600d004500a40c1018803c4481a008a01481820310078c08340114029030406200f0c4058022805206080c401e0a80b004500a40c1018803c43016008a01481820310078c082c0114029030406200f130184022805206080c401e34014804500a40c1018803c34029008a01481820310078980520114029030406200f0b00a4022805206080c401ec1014804500a40c1018803c31029008a01481820310078920520114029030406200f0540a4022805206080c401e06814804500a40c1018803c90829008a01481820310078c08520114029030406200f0910a4022805206080c401e3020c404500a40c1018803c50418808a01481820310078680290114029030406200f148052022805206080c401e3020a404500a40c1018803c14414808a01481820310078980508114029030406200f3080a1022805206080c401e18814204500a40c1018803c49028408a014818203100782a0508114029030406200f2410a1022805206080c401e49012204500a40c1018803c52024408a01481820310079060488114029030406200f091091022805206080c401e0a212204500a40c1018803c49030208a01481820310078a802c0094029030406200f0b00c4012805206080c401ec1018802500a40c1018803c34014804a01481820310078c40290094029030406200f0d001a012805206080c401e12403402500a40c1018803c2c011804a01481820310079840230094029030406200f124046012805206080c401e12208c02500a40c1018803c60211804a01481820310078580304094029030406200f188060812805206080c401e0680c102500a40c1018803c43018204a01481820310078460304094029030406200f122060812805206080c401e1240c102500a40c1018803c60218204a01481820310078a80244094029030406200f0c4048812805206080c401e51018082500a40c1018803ca201a018101481820310078890340302029030406200f1a00a8024405206080c401e31015004880a40c1018803c9202a009101481820310078910540122029030406200f2120a8024405206080c401e21415004880a40c1018803c94026009101481820310078a404c0122029030406200f212098024405206080c401e21413004880a40c1018803c12826009101481820310079440520122029030406200f150064024405206080c401e2600c804880a40c1018803c42819009101481820310078a40308122029030406200f112061024405206080c401e2140c204880a40c1018803c4c00a409101481820310078a40148122029030406200f0c8029024405206080c401e18805204880a40c1018803c2900a4091014818203100788a0148122029030406200f08c029024405206080c401e24405204880a40c1018803c2880a409101481820310078850148122029030406200f130064014405206080c401e1600c802880a40c1018803c248190051014818203100788503200a2029030406200f180864014405206080c401e18808a02880a40c1018803c43011405101481820310078a102280a2029030406200f0b0025014405206080c401e06804a02880a40c1018803c230094051014818203100784901280a2029030406200f032025014405206080c401e50218082880a40c1018803e0249102280c041820310079048520150180830406200f32010482a030106080c401e46020905406020c1018803d1204120a80c04182031007a050824150180830406200f05110482a030106080c401e6802a010486020c1018803c9405402090c04182031007a140a80412180830406200f242150082430106080c401e4242a010486020c1018803d0845402090c041820310079900a20052180830406200f4a014400a430106080c401e1a028801486020c1018803c8c05100290c04182031007a840a20052180830406200f44814400a430106080c401e18428801486020c1018803c8885100290c041820310078490a20052180830406200f40a14400a430106080c401e48228801486020c1018803c8445100290c041820310078680920052180830406200f2a006400a430106080c401e2a00c801486020c1018803c4c01900290c041820310078580320052180830406200f30806400a430106080c401e1240c801486020c1018803c1481900290c041820310078190320052180830406200f20a06400a430106080c401e5020c801486020c1018803c9041900290c04182031007b004320052180830406200f2a004500a430106080c401e26008a01486020c1018803c2c01140290c041820310079240228052180830406200f14804500a430106080c401e24808a01486020c1018803c2901140290c0418203100781a0228052180830406200f20c04500a430106080c401e50208a01486020c1018803c1441140290c04182031007b004228052180830406200f0d014080a430106080c401e49028101486020c1018803c2485020290c041820310079050a04052180830406200f50114080a430106080c401e82228101486020c1018803c2484220290c041820310079500244052180830406200f28804880a430106080c401e29009101486020c1018803c3201220290c041820310078910244052180830406200f0a204880a430106080c401e21409101486020c1018803c1281220290c041820310079208244052180830406200f14104880a430106080c401ec0109101486020c1018803c9201506008c041820310078a402a0c01180830406200f288014980230106080c401e09402930046020c1018803ca040526008c0418203100782880a4c01180830406200f⟩
def d80 : Deck := ⟨8,0,958,0x2600850a4030105401880320072606004a4030105401880320076802a00c801c001a00a80320072c031006800c101a00a803200734015006400c101a00a803200752015006400c101a00a80320071c019002c00c101a00a8032007c2019002c00c101a00a80320071880a082c00c101a00a80320071c018042c00c101a00a803200752018042c00c101a00a8032007c1018042c00c101a00a803200751018042c00c101a00a803200751010485801a004501840320072a018206081a0045018403200751018206081a004501840320072a00b002281a0045018403200710a18806041a0045018403200760098806041a0045018403200722414406041a0045018403200728809406041a0045018403200724809406041a004501840320072a010c06041a0045018403200751010c06041a0045018403200730410c06041a0045018403200734008c06041a0045018403200730408c06041a0045018403200728408c06041a004501840320070a208c06041a0045018403200706208c06041a0045018403200702608c06041a0045018403200722108c06041a0045018403200721208506041a0045018403200734001506041a0045018403200794030046041a0045018403200719009403200a4045018403200718409403200a4045018403200718109403200a4045018403200730089403200a4045018403200728409103200a40450184032007c4018043200a4045018403200712204481a00a4045018403200710604481a00a4045018403200718084481a00a404501840320076400c041a00a404501840320072c00c041a00a404501840320076008c041a00a404501840320070a814806100a40450184032007c1018802240a404501840320071600c802240a404501840320076100c802240a404501840320072840c802240a404501840320071220c802240a404501840320073008c802240a404501840320073100c202240a404501840320072220c202240a40450184032007c4016006020a4045018403200744816006020a404501840320070a816006020a4045018403200720916006020a404501840320073201240a4030204501840320073401140a4030204501840320074c020c0a4030204501840320075103020a4030204501840320072480b0062012204501840320073040b0062012204501840320072880d0052012204501840320072880e004a012204501840320072480e004a012204501840320073040e004a012204501840320071120e001a0122045018403200710a0e001a012204501840320071060e001a012204501840320073010e001a012204501840320072220d001a012204501840320071120d001a012204501840320073010d001a012204501840320073008d001a012204501840320071420c401a012204501840320071060c401a012204501840320073008c401a0122045018403200711205101a0122045018403200710a05101a0122045018403200714204501a0122045018403200712204501a0122045018403200711204501a0122045018403200710604501a0122045018403200710a18081a012204501840320072880d00c1012204501840320072280d00c1012204501840320072220d00c10122045018403200710a0d00c1012204501840320071882880c1012204501840320071282880c10122045018403200710a2880c10122045018403200708a0e00490122045018403200704a0e0049012204501840320071c0188049012204501840320072a01880490122045018403200714818804901220450184032007228188049012204501840320074181880490122045018403200760418804901220450184032007222188049012204501840320074121880490122045018403200710a1880490122045018403200760098804901220450184032007460128049012204501840320072600a8049012204501840320071880a80490122045018403200710a0a80490122045018403200702a0a8049012204501840320072060a8049012204501840320072808a8049012204501840320072a00c1049012204501840320073100c1049012204501840320070c80c1049012204501840320072220c1049012204501840320072120c10490122045018403200704a0c1049012204501840320070c80a1049012204501840320071c005104901220450184032007148051049012204501840320070c80510490122045018403200760405104901220450184032007142051049012204501840320072120510490122045018403200710a0510490122045018403200704a051049012204501840320072090510490122045018403200724085104901220450184032007148109049012204501840320071480450490122045018403200722804504901220450184032007142045049012204501840320072220450490122045018403200782830084901220450184032007118091029012204501840320072820910290122045018403200712808902901220450184032007122045029012204501840320070620450290122045018403200711204502901220450184032007112025029012204501840320071c000d0290122045018403200718800d029012204501840320070c800d0290122045018403200712800d0290122045018403200730400d0290122045018403200712200d0290122045018403200706200d029012204501840320074c0180429012204501840320071c0180429012204501840320071121804290122045018403200750118042901220450184032007c00980429012204501840320072c00a0429012204501840320071820a0429012204501840320071120a04290122045018403200708a0a04290122045018403200704a0a04290122045018403200701a0a0429012204501840320073010a0429012204501840320072090a0429012204501840320076008a042901220450184032007062045045012204501840320070a2025045012204501840320071c0015045012204501840320070c2015045012204501840320071c030044501220450184032007a01300445012204501840320071c0120445012204501840320071a0120445012204501840320070e012044501220450184032007c101204450122045018403200761012044501220450184032007450120445012204501840320070c2120445012204501840320070621204450122045018403200704a1204450122045018403200760112044501220450184032007501120445012204501840320074211204450122045018403200740912044501220450184032007c00920445012204501840320071a018801281220450184032007c10188012812204501840320071c009401281220450184032007310094012812204501840320072c00a400a812204501840320071840a400a812204501840320071480d0041812204501840320070680d0041812204501840320072220d0041812204501840320072a0308041812204501840320072a018804181220450184032007c101880418122045018403200714818804181220450184032007128188041812204501840320076041880418122045018403200722218804181220450184032007600988041812204501840320071c0094041812204501840320072a009404181220450184032007218094041812204501840320072a030204181220450184032007a103020418122045018403200714805104181220450184032007604051041812204501840320072408510418122045018403200714810904181220450184032007c0410904181220450184032007440909041812204501840320072480e00c0212204501840320071280e00c0212204501840320070680e00c0212204501840320075040e00c0212204501840320074840e00c0212204501840320072420e00c02122045018403200708a0e00c02122045018403200704a0e00c0212204501840320074c00a40c0212204501840320071a00a40c0212204501840320070c20a40c02122045018403200708a0a40c0212204501840320070c20940c021220450184032007c010940c0212204501840320074c02820c0212204501840320076102820c0212204501840320079102820c021220450184032007c012820c0212204501840320072820a10c0212204501840320070a20a10c0212204501840320074120a10c02122045018403200708a0a10c0212204501840320072282808c0212204501840320070262808c021220450184032007d00540190038001501840320075806200d00184015018403200738032005201840150184032007c401a0038009401501840320073400c8038009401501840320075806200d001820150184032007380320052018201501840320072280d0052018201501840320073040d00520182015018403200738013005201820150184032007c401300520182015018403200728813005201820150184032007428130052018201501840320073041300520182015018403200720a130052018201501840320073801140520182015018403200764011405201820150184032007242091052018201501840320075801a004a01820150184032007c401a001a018201501840320073400c401a018201501840320072a00c401a018201501840320072840c401a018201501840320071220c401a018201501840320071120c401a018201501840320071060c401a018201501840320073008c401a018201501840320076400a201a018201501840320071900a201a018201501840320071880a201a018201501840320072180a201a018201501840320072840a201a018201501840320071120a201a018201501840320070920a201a0182015018403200710a0a201a018201501840320072060a201a018201501840320073010a201a018201501840320073008a201a018201501840320072808a201a018201501840320076400a101a018201501840320071880a101a018201501840320071840a101a0182015018403200720a0a101a018201501840320072060a101a018201501840320073010a101a0182015018403200719008501a018201501840320071a004501a0182015018403200719004501a0182015018403200715004501a0182015018403200718404501a0182015018403200714404501a0182015018403200712404501a0182015018403200714204501a0182015018403200712204501a0182015018403200711204501a0182015018403200710604501a0182015018403200754018081a01820150184032007380320050818201501840320076201600680092015018403200754019003800920150184032007c20190038009201501840320073400c4038009201501840320073200c403800920150184032007340091038009201501840320076200910380092015018403200754016006200920150184032007340150062009201501840320074c01500620092015018403200752015006200920150184032007320148062009201501840320074a01480620092015018403200730414806200920150184032007484148062009201501840320072a0304062009201501840320071c019002a00920150184032007c2019002a009201501840320072c00b002a009201501840320076200b002a009201501840320072c00c802a009201501840320073200c802a009201501840320072840c802a009201501840320072120c802a009201501840320073010c802a009201501840320073008c802a009201501840320071c018402a0092015018403200752018402a00920150184032007c0818402a0092015018403200710618402a009201501840320070c209202a0092015018403200711209202a0092015018403200760109202a0092015018403200730089202a0092015018403200724089202a0092015018403200719006102a0092015018403200714406102a0092015018403200711206102a0092015018403200710606102a009201501840320071c009102a0092015018403200762009102a0092015018403200719009102a0092015018403200715009102a0092015018403200721209102a0092015018403200720609102a0092015018403200730109102a009201501840320071c008902a0092015018403200732008902a0092015018403200760808902a009201501840320071c018082a0092015018403200752018082a009201501840320071c009102600920150184032007242091026009201501840320071a003102600920150184032007106031026009201501840320071c00130260092015018403200730801302600920150184032007142013026009201501840320070c2013026009201501840320071c018042600920150184032007508180426009201501840320071421804260092015018403200712218042600920150184032007c00980426009201501840320073200e002880920150184032007c20190028809201501840320072c00c4028809201501840320073200c4028809201501840320073200a1028809201501840320072c00d0018809201501840320076200d0018809201501840320071c0052018809201501840320073200520188092015018403200715005201880920150184032007118052018809201501840320071120520188092015018403200710a0520188092015018403200708a0520188092015018403200718105201880920150184032007180852018809201501840320071c0045018809201501840320071a00450188092015018403200718104501880920150184032007180843018809201501840320072c00d0022809201501840320073100d00228092015018403200715007002280920150184032007184070022809201501840320071c018802280920150184032007c10188022809201501840320072c00c8022809201501840320072a00c8022809201501840320070e00c8022809201501840320076100c8022809201501840320072500c8022809201501840320071440c8022809201501840320071240c8022809201501840320071420c8022809201501840320071a00a1022809201501840320073100a1022809201501840320072240a1022809201501840320071c0091022809201501840320072a009102280920150184032007310091022809201501840320072a00c800a809201501840320076100c800a809201501840320071a006800a8092015018403200716006800a8092015018403200731006800a8092015018403200718806800a8092015018403200714406800a8092015018403200714206800a8092015018403200718106800a809201501840320071a006100a8092015018403200719006100a8092015018403200730804900a8092015018403200718804900a8092015018403200714404900a809201501840320070c404900a8092015018403200712404900a8092015018403200718104900a8092015018403200714084900a8092015018403200718802900a809201501840320070a402900a8092015018403200706402900a809201501840320070d004300a809201501840320072a00c080a809201501840320072900c080a809201501840320070c20c080a809201501840320076010c080a8092015018403200712207002180920150184032007a80320070005201501840320075801a003100520150184032007c401a0031005201501840320073800b0031005201501840320076400b0031005201501840320071820b0031005201501840320072420b0031005201501840320073800a4031005201501840320076400a4031005201501840320071820a4031005201501840320072420a40310052015018403200754018203100520150184032007142182031005201501840320073800a1031005201501840320076400a1031005201501840320072820a1031005201501840320072c00c1019005201501840320076020c101900520150184032007302061019005201501840320071c004501900520150184032007150045019005201501840320070d00450190052015018403200714804501900520150184032007302045019005201501840320071420450190052015018403200718202501900520150184032007092025019005201501840320072c00c0419005201501840320070c80c0419005201501840320072840c0419005201501840320072820c0419005201501840320070c20c0419005201501840320076008c0419005201501840320073400604190052015018403200714806041900520150184032007118060419005201501840320070980604190052015018403200718406041900520150184032007182060419005201501840320071420604190052015018403200708a0604190052015018403200710606041900520150184032007301060419005201501840320071810604190052015018403200714106041900520150184032007300860419005201501840320075801a003080520150184032007c401a00308052015018403200754018103080520150184032007c02181030805201501840320076400e0011805201501840320072c00d0011805201501840320076200d0011805201501840320072820d001180520150184032007340070011805201501840320073200700118052015018403200714807001180520150184032007184070011805201501840320071820700118052015018403200718087001180520150184032007340064011805201501840320071a00640118052015018403200715006401180520150184032007182064011805201501840320072c00c2011805201501840320072a00c2011805201501840320072820c2011805201501840320072c00c1011805201501840320076020c1011805201501840320071c0051011805201501840320070c80510118052015018403200711805101180520150184032007304051011805201501840320071840510118052015018403200730205101180520150184032007140851011805201501840320076400e0009805201501840320073400610098052015018403200714806100980520150184032007302061009805201501840320071c002500980520150184032007190025009805201501840320070d00250098052015018403200718202500980520150184032007092025009805201501840320070c0825009805201501840320071c000d009805201501840320070c080d00980520150184032007340060409805201501840320071420604098052015018403200714106040980520150184032007300860409805201501840320075801a003020520150184032007c401a0030205201501840320073800a2030205201501840320076400a2030205201501840320071a00a2030205201501840320072600a2030205201501840320071880a2030205201501840320072480a2030205201501840320071820a2030205201501840320072420a20302052015018403200710a0a2030205201501840320073010a2030205201501840320073800a1030205201501840320076400a1030205201501840320072820a10302052015018403200754018083020520150184032007142180830205201501840320073800a0830205201501840320076400a0830205201501840320071840a0830205201501840320072440a0830205201501840320072240a0830205201501840320071820a0830205201501840320072420a0830205201501840320070860a0830205201501840320076008a0830205201501840320079202a00c4020a0c081840320074902a00c4020a0c081840320078502a00c4020a0c081840320079022a00c4020a0c081840320074122a00c4020a0c081840320076012a00c4020a0c08184032007d002280c4020a0c081840320075202280c4020a0c081840320076011210c4020a0c08184032007d00181054020a0c08184032007520181054020a0c08184032007290181054020a0c08184032007508181054020a0c08184032007224181054020a0c081840320070a2181054020a0c08184032007412181054020a0c0818403200702a181054020a0c08184032007406181054020a0c08184032007221181054020a0c08184032007209181054020a0c08184032007700091054020a0c08184032007308091054020a0c08184032007188091054020a0c08184032007242091054020a0c0818403200708a091054020a0c08184032007206091054020a0c08184032007221091054020a0c08184032007089091054020a0c08184032007600891054020a0c08184032007700085054020a0c08184032007320085054020a0c081840320071a0085054020a0c08184032007290085054020a0c081840320070a1085054020a0c08184032007209085054020a0c08184032007600885054020a0c08184032007248110854020a0c08184032007212110854020a0c08184032007700108854020a0c08184032007308108854020a0c08184032007188108854020a0c08184032007284108854020a0c08184032007444108854020a0c08184032007244108854020a0c08184032007302108854020a0c08184032007182108854020a0c08184032007242108854020a0c08184032007122108854020a0c0818403200710a108854020a0c0818403200704a108854020a0c08184032007206108854020a0c08184032007086108854020a0c08184032007026108854020a0c08184032007481108854020a0c08184032007421108854020a0c08184032007409108854020a0c08184032007c00908854020a0c08184032007700104854020a0c08184032007490104854020a0c08184032007290104854020a0c08184032007700128042820a0c081840320072a0128042820a0c08184032007700228082420a0c081840320074a0228082420a0c08184032007890228082420a0c081840320075806200d0002a0c08184032007380320050802a0c08184032007640141050802a0c08184032007540188012802a0c08184032007c10188012802a0c081840320076802a00c0402a0c081840320079802a00c0402a0c08184032007a402a00c0402a0c081840320075800a40c0402a0c081840320076400a40c0402a0c0818403200720a0a40c0402a0c081840320075800a10c0402a0c081840320076400a10c0402a0c081840320072820a10c0402a0c0818403200720a0a10c0402a0c081840320075406008c0402a0c08184032007380320050402a0c081840320072180c4050402a0c081840320070a20c4050402a0c0818403200702a0c4050402a0c08184032007380124050402a0c08184032007c40124050402a0c08184032007460124050402a0c08184032007290124050402a0c08184032007188124050402a0c081840320070a8124050402a0c08184032007418124050402a0c08184032007224124050402a0c0818403200710a124050402a0c0818403200708a124050402a0c0818403200702a124050402a0c08184032007224094050402a0c0818403200708a094050402a0c08184032007380054050402a0c08184032007182054050402a0c08184032007601054050402a0c08184032007224034050402a0c0818403200710a034050402a0c08184032007106034050402a0c08184032007086034050402a0c08184032007601034050402a0c08184032007281034050402a0c08184032007600834050402a0c08184032007580182050402a0c08184032007640182050402a0c081840320071a0182050402a0c08184032007260182050402a0c08184032007510182050402a0c08184032007290182050402a0c08184032007218182050402a0c08184032007424182050402a0c08184032007212182050402a0c0818403200710a182050402a0c08184032007406182050402a0c08184032007601182050402a0c08184032007380112050402a0c08184032007640112050402a0c08184032007182112050402a0c08184032007442112050402a0c08184032007601112050402a0c08184032007380092050402a0c08184032007260092050402a0c08184032007310092050402a0c08184032007190092050402a0c08184032007250092050402a0c08184032007188092050402a0c081840320070a8092050402a0c08184032007068092050402a0c08184032007098092050402a0c08184032007284092050402a0c08184032007244092050402a0c08184032007182092050402a0c08184032007242092050402a0c081840320070a2092050402a0c08184032007062092050402a0c08184032007092092050402a0c0818403200710a092050402a0c0818403200704a092050402a0c0818403200702a092050402a0c0818403200701a092050402a0c08184032007206092050402a0c08184032007281092050402a0c08184032007209092050402a0c08184032007600892050402a0c0818403200702a0c1050402a0c08184032007380121050402a0c08184032007c40121050402a0c08184032007182121050402a0c0818403200708a121050402a0c0818403200702a121050402a0c08184032007242085050402a0c081840320070a2085050402a0c08184032007212085050402a0c08184032007206085050402a0c08184032007640025050402a0c08184032007310025050402a0c081840320070a8025050402a0c08184032007218025050402a0c08184032007224025050402a0c08184032007182025050402a0c081840320070a2025050402a0c08184032007212025050402a0c08184032007206025050402a0c08184032007600825050402a0c08184032007380083050402a0c081840320071a0083050402a0c08184032007260083050402a0c08184032007310083050402a0c081840320070a8083050402a0c08184032007224083050402a0c08184032007242083050402a0c081840320070a2083050402a0c08184032007062083050402a0c08184032007212083050402a0c0818403200708a083050402a0c0818403200702a083050402a0c08184032007600883050402a0c08184032007380300850402a0c08184032007a40300850402a0c08184032007424140850402a0c08184032007106140850402a0c08184032007026140850402a0c08184032007c00940850402a0c081840320071a0104850402a0c08184032007460104850402a0c08184032007260104850402a0c081840320070a8104850402a0c08184032007418104850402a0c08184032007224104850402a0c08184032007062104850402a0c0818403200710a104850402a0c0818403200708a104850402a0c0818403200702a104850402a0c08184032007086104850402a0c08184032007026104850402a0c08184032007c00904850402a0c081840320075801a0042402a0c081840320072a01a0042402a0c081840320074601a0042402a0c081840320074a0130042402a0c081840320073800b0042402a0c081840320072a00b0042402a0c081840320073100b0042402a0c081840320072500b0042402a0c081840320073040b0042402a0c081840320072440b0042402a0c081840320072240b0042402a0c081840320070a20b0042402a0c08184032007380124042402a0c08184032007540124042402a0c081840320072a0124042402a0c08184032007460124042402a0c08184032007488124042402a0c08184032007304124042402a0c0818403200740a124042402a0c08184032007540182042402a0c08184032007260182042402a0c081840320073800a1042402a0c081840320072600a1042402a0c081840320070a20a1042402a0c081840320072120a1042402a0c0818403200720a0a1042402a0c081840320072060a1042402a0c08184032007340031042402a0c081840320072a0031042402a0c08184032007304031042402a0c08184032007310025042402a0c08184032007290025042402a0c08184032007206025042402a0c08184032007600825042402a0c08184032007260300842402a0c08184032007540188012402a0c081840320071a0188012402a0c08184032007c10188012402a0c081840320073400c8012402a0c081840320072a00c8012402a0c081840320071600c8012402a0c081840320076100c8012402a0c081840320072880c8012402a0c081840320071280c8012402a0c081840320071240c8012402a0c081840320071420c8012402a0c081840320070a20c8012402a0c081840320072120c8012402a0c0818403200710a0c8012402a0c081840320073010c8012402a0c081840320071a00a8012402a0c081840320076100a8012402a0c081840320072900a8012402a0c081840320071840a8012402a0c081840320072440a8012402a0c081840320071240a8012402a0c081840320070a40a8012402a0c081840320072120a8012402a0c081840320071060a8012402a0c081840320070860a8012402a0c081840320070260a8012402a0c081840320073010a8012402a0c081840320072210a8012402a0c081840320071210a8012402a0c081840320076008a8012402a0c081840320073008a8012402a0c081840320071280c2012402a0c081840320076400a2012402a0c081840320071a00a2012402a0c081840320072600a2012402a0c081840320073100a2012402a0c081840320071900a2012402a0c081840320071880a2012402a0c081840320071280a2012402a0c081840320072180a2012402a0c081840320071180a2012402a0c081840320072840a2012402a0c081840320072240a2012402a0c081840320070a20a2012402a0c081840320072120a2012402a0c081840320071120a2012402a0c0818403200710a0a2012402a0c0818403200708a0a2012402a0c0818403200702a0a2012402a0c081840320072060a2012402a0c081840320070260a2012402a0c081840320073010a2012402a0c081840320076008a2012402a0c08184032007340092012402a0c081840320072a0092012402a0c08184032007310092012402a0c08184032007188092012402a0c08184032007340089012402a0c081840320071a0089012402a0c08184032007610089012402a0c08184032007288089012402a0c08184032007188089012402a0c08184032007124089012402a0c08184032007242089012402a0c081840320070a2089012402a0c08184032007206089012402a0c081840320071a0049012402a0c08184032007310049012402a0c08184032007188049012402a0c081840320070a8049012402a0c08184032007144049012402a0c08184032007142049012402a0c08184032007062049012402a0c0818403200710a049012402a0c0818403200702a049012402a0c08184032007106049012402a0c08184032007300849012402a0c08184032007310029012402a0c08184032007190029012402a0c08184032007144029012402a0c08184032007124029012402a0c081840320070a4029012402a0c081840320070a2029012402a0c08184032007106029012402a0c08184032007086029012402a0c08184032007026029012402a0c08184032007121029012402a0c08184032007300829012402a0c0818403200720a083012402a0c0818403200710a043012402a0c0818403200702a043012402a0c08184032007340013012402a0c081840320071a0013012402a0c08184032007160013012402a0c08184032007188013012402a0c08184032007142013012402a0c08184032007112013012402a0c0818403200710a013012402a0c0818403200708a013012402a0c081840320071a0180812402a0c08184032007510180812402a0c08184032007112180812402a0c08184032007106180812402a0c08184032007c01180812402a0c081840320072a0090812402a0c08184032007260090812402a0c08184032007288090812402a0c08184032007188090812402a0c08184032007218090812402a0c08184032007184090812402a0c08184032007224090812402a0c081840320070a4090812402a0c081840320070a2090812402a0c08184032007062090812402a0c0818403200710a090812402a0c0818403200708a090812402a0c08184032007086090812402a0c08184032007600890812402a0c08184032007184050812402a0c08184032007124050812402a0c08184032007064050812402a0c08184032007086050812402a0c08184032007026050812402a0c08184032007300850812402a0c081840320071a0180412402a0c08184032007510180412402a0c08184032007112180412402a0c08184032007106180412402a0c08184032007086180412402a0c08184032007026180412402a0c08184032007c01180412402a0c08184032007501180412402a0c08184032007d0022810146010c08184032007c0222810146010c0818403200750222810146010c08184032007c4020910146010c08184032007c0820910146010c08184032007c1020510146010c08184032007c4040890146010c08184032007c0840890146010c08184032007c0240890146010c08184032007c1040490146010c08184032007c0240490146010c0818403200780640490146010c081840320076802a000546010c08184032007a402a000546010c08184032007c012a000546010c081840320074240a100546010c0818403200758022080546010c0818403200794022080546010c0818403200714822080546010c08184032007c0422080546010c0818403200750422080546010c0818403200714222080546010c0818403200790122080546010c081840320072840a080546010c081840320074440a080546010c081840320074240a080546010c081840320070a40a080546010c081840320070860a080546010c081840320070460a080546010c081840320070260a080546010c08184032007c010a080546010c081840320074090a080546010c081840320070890a080546010c081840320070290a080546010c0818403200754020480546010c08184032007c1020480546010c08184032007c0420480546010c0818403200702a20480546010c0818403200740620480546010c0818403200754001480546010c0818403200714201480546010c08184032007c0101480546010c0818403200754000ab0026010c0818403200714100ab0026010c0818403200704900ab0026010c0818403200702900ab0026010c08184032007⟩
theorem k10 : Cert 1 0 d10 := startDeck (d:=3) (t:=edge 7) (by decide) (by decide +kernel)
theorem k11 : Cert 1 1 d11 := startDeck (d:=4) (t:=edge 15) (by decide) (by decide +kernel)
theorem a20 : Expands d10 d20 t3 := pushBatch [0x7bf005c700071d001efc00] (beforeZero _ _ _) (by decide +kernel)
theorem k20 : Cert 2 0 d20 := advance (by decide) rfl rfl rfl (by decide) k10 c3 a20
theorem a21 : Expands d11 d21 t3 := pushBatch [0x1efc016d9001c700071d001efc00] (beforeZero _ _ _) (by decide +kernel)
theorem k21 : Cert 2 1 d21 := advance (by decide) rfl rfl rfl (by decide) k11 c3 a21
theorem a22 : Expands d11 d22 t4 := pushBatch [0x1efc016d9001c700071d001efc00] (beforeZero _ _ _) (by decide +kernel)
theorem k22 : Cert 2 2 d22 := advance (by decide) rfl rfl rfl (by decide) k11 c4 a22
theorem a30 : Expands d20 d30 t3 := pushBatch [0x7bf00dd00027b9009ed002780005ed0017bf009e04017bf005efc00,0x1efc04] (beforeZero _ _ _) (by decide +kernel)
theorem k30 : Cert 3 0 d30 := advance (by decide) rfl rfl rfl (by decide) k20 c3 a30
theorem a31 : Expands d21 d31 t3 := pushBatch [0x1efc047ab00defc037ae009e68017ae005ed0027a4005ed0017bf009eac017bf005efc00,0x7bf019e20057ab015efc05] (beforeZero _ _ _) (by decide +kernel)
theorem k31 : Cert 3 1 d31 := advance (by decide) rfl rfl rfl (by decide) k21 c3 a31
theorem a32 : Expands d22 d32 t3 := pushBatch [0x71a009c6c027b1009eb802777005e68017ae005ed00276d005e90017b4005efc02788005eac017bf005efc00,0x52800d4a40352a00db640352b00d9640352c00dc700352d00d4b80379600dc740352f00de20037ab00defc03] (beforeZero _ _ _) (by decide +kernel)
theorem k32 : Cert 3 2 d32 := advance (by decide) rfl rfl rfl (by decide) k22 c3 a32
theorem a40 : Expands d30 d40 t3 := pushBatch [0x7bf011b60037aa00dd000373e009c54027b900dc5802798009ed003717009e5002780009cfc01718005ed002750005ed0017bf00dd7c027ba009e04027a2005c64017bf009ee0017bf005efc00,0x7bf021498077b901dcf406657009efc07796019efc067bf015cf401658009e5801527009efc01,0x7bf0314940b71402de040b776029e040a7bf02dee00a7bf029efc09,0x7bf039cf00d7b8035efc0d,0x1efc0f] (beforeZero _ _ _) (by decide +kernel)
theorem k40 : Cert 4 0 d40 := advance (by decide) rfl rfl rfl (by decide) k30 c3 a40
theorem a41 : Expands d31 d41 t3 := pushBatch [0x73b015edc057ab015e48047ab011efc057b3011efc047ae00dc4402712009e680275e005e68017ae009d3c017ae005ed003713009e64027a4009e70017a4005ed0027b0005ed0017bf00dcec027b7009eac02792005eac017bf009ecc017bf005efc00,0x7ac031efc0c7bf02defc0a7be025c40087be021ef8077be019efc097ac021efc087bf01defc066d6009eb0016d7009efc01,0x52403dd380f7ab03de480e7ab039efc0f7b3039efc0e7be035efc0d,0x1ecc137bf04defc127b3045efc117bf041c3c0f523039d740e77e03dce80e77f039e980f6d7039ef00e,0x1b54147b3051efc14,0x5200514841452205195814,0x0] (beforeZero _ _ _) (by decide +kernel)
theorem k41 : Cert 4 1 d41 := advance (by decide) rfl rfl rfl (by decide) k31 c3 a41
theorem a42 : Expands d32 d42 t3 := pushBatch [0x6d100dc68036d200dc6c0373800dec40375d00deb803777009b4c01777005e68026d4005e68017ae009d74017ae005dfc037b400ddb40270e005db4017a4009d70017a4005ed00277f005ed0017bc00defc03788009ce401788005eac027ad005eac017bf009ef0017bf005efc00,0x70d021ec4087b1015ef80877401ddd0067be01def80676c011efc087b801dee0067bf01defc067b1011efc057b8011efc04775009efc01,0x739025e20097ad025eac097bc025efc09,0x6510319440b6520319480b7ae031eb80b6530299500c65402dd400c75002ded00c7b402d9540a73c031cf00b7b8031ee00b7bf031efc0b6d0029cf00a7b8029efc0a] (beforeZero _ _ _) (by decide +kernel)
theorem k42 : Cert 4 2 d42 := advance (by decide) rfl rfl rfl (by decide) k32 c3 a42
theorem a50_3 : Prefix d40 d50 t3 3 := pushBatch [0x7bf01193c0365000db60036b4009ad4027aa00dad8027a8009d00036b7009cdc0273e009ae0016b9005c54026ba005aec017b900daf0026bd009c58026be005afc01798009b00016c1005ed0036c2009b0c02717009b10016c5005e50026c6005b1c01780009b2001709005cfc01718005ed0026c9005c2801750005ed0017bf00dc2c0270c009d7c026ca005b2c017ba009b30016cd005e04026ce005b3c017a2005c64017bf009df4017a9005ee0017bf005efc00,0x1efc0b7aa029ea8077b9029e600974d019ee407798019efc0a7ba025ea8067bf025efc087aa015ee4067b9015efc077ba019efc067bf015efc01,0x7bf055ee0147b804defc147bf04dee4127b9045e7c1079f03dee4107b903dee40d79f031ee40c7bf049efc117b8041ee00f7bf041efc0f7bf039efc0d7b8031efc0c] (beforeZero _ _ _) (by decide +kernel)
theorem a50_11 : Prefix d40 d50 t3 11 := pushBatch [0x7bc069efc1a75f065ee819781065efc197bf061ef0177bf05defc16,0x1d6c1b7bc06defc1b,0x7bf07546c1c51c071cf41c51d0714780579607147c057bf071ea805,0x70807defc1f7bf0794581151703d4601165703d4641151a03d9381165803dea40e,0x1ecc217bf085e58207bf08145417,0x1b54227b3089efc22,0x0,0x513099450266b3091acc2379109993424791095934237bf099efc25714091efc2471408defc23] a50_3 (by decide +kernel)
theorem a50 : Expands d40 d50 t3 := pushBatch [0x7070a5e1c297b80a5dac287b80a1efc297bc0a1efc2878709defc27,0x0,0x50f0a94402a5110a94482a7400a9ee42a7b40a9efc2a,0x0,0x0] a50_11 (by decide +kernel)
theorem k50 : Cert 5 0 d50 := advance (by decide) rfl rfl rfl (by decide) k40 c3 a50
theorem a51_2 : Prefix d41 d51 t3 2 := pushBatch [0x1da804736011d2c04759011d3004793011e48046a900daa8037ab011e34037ab00dd68047a6011ecc046ab00dab0037bf011eec037bf00dc0402702009c4402732005ab401712009c0c016ae005e6802733005d600175e005e68017ae009c100170f005d3c017ae005abc02749009c4c02734005ac001799009c14016b1005e900274a005cd40179c005e90017b4009c180177e005ec0017b4005ac802769009cec0276a005cd8017b7009d2c01759005eac0274c005e4c01792005eac017bf009d68017a6005ecc017bf005efc00,0x7b7035efc0e7b7031efc0d7bf031e840b7a1025ef80b7be029e84087be025ef8087b702dedc097bf02defc0a7b7021efc097bf021efc077b7019efc067bf015efc01] (beforeZero _ _ _) (by decide +kernel)
theorem a51_7 : Prefix d41 d51 t3 7 := pushBatch [0x1ecc1a7bf069efc197b3061ecc177bf061efc177bf059ecc157bf055ef81478604de18127be04def8127be045efc147b304decc127bf04defc127bf045efc107b303defc0f,0x1dcc1c7be071eec1c7bf071efc1b,0x1edc227b707defc227bf085efc207b7079efc1f7bf079eb81d50d061c441764a055da01879a05d92c157b40754381871305da9c15785061e901764c055efc1d6a8061cec177af055e34187ab05deec15,0x1c00257b3095eec257bf095eec247bf091efc23,0x77c0b1ec02c7bf0b1efc2b7bf0a9e78297ac0a5df0287bf0a5ec0287bf0a1efc2779e099bf4096fe025e78087ac099bfc097a0025eb0087bf099ce8097bc025efc08] a51_2 (by decide +kernel)
theorem a51_14 : Prefix d41 d51 t3 14 := pushBatch [0x5090b9e902e7bf0b94282850b0a1ef82850c0b5e78087ac0b5924087bf0b5edc08,0x1efc3379c0c9e70317bf0c9efc3179c0c1efc307bf0bdbf014648049d5c146d6049e9811,0x1ef0347bf0d14201c,0x7a00e5eb0397bc0e5efc397bf0e1ef0377bf0ddefc367720d5ef8355050c9e10317100c5918327720c5ef8317bc0d5efc356fa0c9e80317ac0c5d6c327bc0c5efc31506059d5c15647055bec167a605541c15,0x7ac0edefc3b7750e1efc377be0e940c316440c5efc3a5040c591431757065b58177a6065b5c17,0x1ef03d7bf0f5efc3c,0x0] a51_7 (by decide +kernel)
theorem a51 : Expands d41 d51 t3 := pushBatch [0x74e115d38427bf115efc447bf10dd38417bf109efc417be1014083f7be0fdefc4074e0fdefc3f74e0f9efc3e,0x700119ecc467bb119efc46,0x4ff0f14003c5010f1cc423,0x1bec24,0x0,0x4fc1193f4464fe119908466fb11990c46,0x0] a51_14 (by decide +kernel)
theorem k51 : Cert 5 1 d51 := advance (by decide) rfl rfl rfl (by decide) k41 c3 a51
theorem a52_4 : Prefix d42 d52 t3 4 := pushBatch [0x18cc026d10098d00271a0098d4026d20098d80271b0098dc02738009d20027b10098e00275d0098e4027ae0098e80169e005b4c017770058ec0169f005b500179a0058f0016a0005d74017ae0058f40277f0098f8027b40098fc016a1005c380176d005900016a2005d70017a4005904016f9005dfc017b4005e94027bc009ef4027bf009a8c016a4005ce401788005a94016a6005eb4017ab005dc40179b005ef0017bf005efc00,0x1c34087b1021ec4057be021dd007774019ef8077be019db00476c00defc087b801dee0067bf01defc067b1011ec4037bf015ee0047b800defc047bf00defc01,0x4fb029c340a738029ec40a738025ec409772029ef80a7bc029efc0a7bc025efc09,0x1e200c78802deac0c7ab02defc0c7bf02dddc0a79a029eb80a76d029e900a7b40298c409632025ef409] (beforeZero _ _ _) (by decide +kernel)
theorem a52_10 : Prefix d42 d52 t3 10 := pushBatch [0x7bf051eb4137bf04def812790045ef811790041e400f7be041ef80f7bf049eb4117bf045eb4107ad03defc107bf03defc0e7bf035d1c047bb011efc03,0x78305dee0177bb05defc177bb059efc1669d055dd015773055ef815783055ee0157bb055efc1579b0258c009,0x7b1065efc197bf0618bc1176c045a701177f03dee0117ad03defc06,0x7b1069a6c157b1055efc1a75c055efc15,0x7b806defc1b7b105ddd01a7be0698b8154fa055dd40a,0x0] a52_4 (by decide +kernel)
theorem a52 : Expands d42 d52 t3 := pushBatch [0x6f807dd3c1f76807deb81f768079da01d7ae079eb81d76707dec01f78507ded01f785079e141d7b4079ed01d4f907decc1f78d07defc1f78d079e341d7bf079efc1d7b3071efc1c,0x786081ef8204f607d94c1f7b3081efc204f707d9541f64907d3e01f62d075cf01f7b807de341d,0x0] a52_10 (by decide +kernel)
theorem k52 : Cert 5 2 d52 := advance (by decide) rfl rfl rfl (by decide) k42 c3 a52
theorem a60_1 : Prefix d50 d60 t3 1 := pushBatch [0x13d0034f500d93c035f10097c80265000d7cc025f4009b60035f50097d8026b40097dc015f8005ad4025f90057e8017aa00d7ec025fc009ad8025fd0057f8017a80097fc01600005d0003601009808026b700980c01604005cdc026050058180173e00981c01608005ae0016b9005c5402609005828016ba005aec017b900d82c0260c009af00260d005838016bd00983c01610005c5802611005848016be005afc0179800984c01614005b00016c1005ed003615009858026c200985c01618005b0c02619005a68017170098680161b005b10016c5005e500261c005874016c6005b1c017800098780161f005b2001709005cfc01718005ed002620005884016c9005c2801750005ed0017bf00d88802623009c2c026240058940170c00989801770005d7c026270058a0016ca005b2c017ba0098a40162a005b30016cd005e040262b0058b0016ce005b3c017a2005c64017bf009d5401756005df4017a9005ee0017bf005efc00] (beforeZero _ _ _) (by decide +kernel)
theorem a60_5 : Prefix d50 d60 t3 5 := pushBatch [0x1ef00c7bf031dec0b7aa02dea80777b019ea80678f02dee40b798029d5009798025d3405766011d34047b901de3c067b9019e6005754011e60047bc02defc0b7ba029ed8097ba025ea80577b011ea8047bf029ef0097bf025efc087b9015e3c047b9011efc077bc019efc067ba015ed8047ba011efc057bc011efc04,0x1efc1677d055ea4157b8055dac1476b04dee0147b804defc157bc051ef0137bf051efc137b9049c1c11787045e7c117b9045ee40e7bf049df4117a9045ee0117bf045efc107bf03dee40d7bf039efc0d,0x1ef41a7bf0693c41970b0653c81970c0653cc1975f065d94197ba0657c019781065ef4197bf065ef4187bf061efc17,0x0] a60_1 (by decide +kernel)
theorem a60_10 : Prefix d50 d60 t3 10 := pushBatch [0x7bf085e88207ba081dd8207ba07defc207bf07defc1e7a2075ee81d776075ee81c7bf075efc1c79606defc1b,0x7a30b1efc2c7bf0ade8c2a7a30a5efc2a7bf0a5efc287bf09d3b8244ef0917bc237a3099efc267bf095e8c247a308defc247bf08defc224f0015e8c04775015efc04,0x7bc0cdefc337b60c9ee8327ba0bdef0327bf0c9efc317bc0c1efc307bf0bdef02e7bf0b9ee82d7bf0b53b40d,0x13b0347aa0d1dbc3474d08dee43479808dc20347aa08dee4237bf0d1ee8237bf08defc08,0x7bf0ddefc366f70c5ea8307b90d53ac2d7bf0d5dd42d] a60_5 (by decide +kernel)
theorem a60_16 : Prefix d50 d60 t3 16 := pushBatch [0x1ef03a7bf0e9ed8397ba0e5ef0397bf0e5efc38,0x1d6c3b7bc0edefc3b,0x1ec8477b6121ed84978c119ed84578c111efc497bf121ec8467bf11ded8467bf119ed8447b610defc457b2111efc447bf10defc4278c105ec8417b20f9ed8417b60fded8407b60f5efc417bf101efc3f7bf0f9efc3d7b20f1efc3c,0x5ee139e384e783141ee0507bb141efc507bf13dee04e7bf139efc4d5ee131e384c78e129ee04c78312dee04b7bf131eec4b7bf12defc4a,0x0,0x1efc5879415de50547bf15defc567bf1557b0467bf151e7c4675410de5053794149bd8407bf14d7b4407bf149efc51] a60_10 (by decide +kernel)
theorem a60_24 : Prefix d50 d60 t3 24 := pushBatch [0x7bf16dcc05a4e9139efc5a7bf165bd44e4ea131cc04b797131efc4b,0x7bf179ee05d7bf175e745a78b169bd44f7bf17139c4b4e812d7ac4a,0x0,0x7bf1a9efc697bf1a1efc677b9199ee4657b9191ee46369917dee4607b917defc667bf195efc647bf18d3985f7bf189efc617bf181efc5f,0x1eec6d7bf1b5eec6c7bf1b1efc6b,0x1efc6e4e51b5bd06d7971b5ef46d,0x4e11bd3886f4e31bd3906f75f1bdee86f7811bdefc6f,0x4df1bd3806f] a60_16 (by decide +kernel)
theorem a60_34 : Prefix d50 d60 t3 34 := pushBatch [0x0,0x0,0x1ef4727bf1c9efc717bd1c1efc70,0x7641cdeec737a71cdefc73,0x7b31ddefc777bf1d9ecc757bf1d5bcc747b91d1e00747bf1d17a80f,0x1b54787b31e1efc78,0x7081edefc7b76f1e936c637b91e9370637081e9374637bf1e9378637bf1e5ea461,0x1ef07d7bf1f5efc7c,0x0,0x1eec7e7bf1f936872] a60_24 (by decide +kernel)
theorem a60_41 : Prefix d50 d60 t3 41 := pushBatch [0x1e947f7bc1fdef47f7bf1fda6073,0x17a489791225eec897bf225efc887bb21defc877bf219eec857bf2157a484791211e448279120de44807bb211efc847bf20defc827bf205efc80,0x1e448d7bf235efc8c7bf22d79c886b321de448a4d9209efc8a5e8209e5c81,0x5e420d35c8f4d820dc288f7bf23defc8e5e520d798835e820de5c83,0x1bc890714241eec907bf24135870,0x0,0x178c925e3245a589269624da589169724da5c9278724da5c916f224defc936f2249efc926f2245efc91] a60_34 (by decide +kernel)
theorem a60 : Expands d50 d60 t3 := pushBatch [0x7a5251ef0947bd251efc94,0x0] a60_41 (by decide +kernel)
theorem k60 : Cert 6 0 d60 := advance (by decide) rfl rfl rfl (by decide) k50 c3 a60
theorem a61_1 : Prefix d51 d61 t3 1 := pushBatch [0x69000da44036ed00dbb80369200da4c0376a00d704025c2009cd8035c3009710026ef00dbc00374b00d714025c6009d64035c70097200269400da540374c00d724025ca009e4c035cb0097300279200d734025ce009aa4026aa009eac035cf0097400278d009eac026f100dcc40375a00d744025d2009e98035d3009a0c027b300d750025d5009aac026ac009efc035d6009bb0027bb009efc024d00053440170100575c005d8001c0801684001a1400711005764005da001cc8006ad001c4801686001a1c00703001ab80079a00576c005dc001ccc00758001d780079a001eb801688001a2400704001c3c0074f001eb8004d200534c016af005774005de001d240168a001a2c0071300577c005e0001cd0006b0001e640168c001a3400705001ac4007a4005784005e2001d2800735001e70007a4001ed00168e001a3c00706001df8007b0001ed0004d4005354016b2005a4000691001da4016ed001bb80073b005a4800693001da800736001edc016ef001bc00074b001d64007ab005a5000695001d3000793001e48007ab001efc016f1001cc40075a001e98007b3001efc00] (beforeZero _ _ _) (by decide +kernel)
theorem a61_4 : Prefix d51 d61 t3 4 := pushBatch [0x7af035edc0d7bb039efc0e7b7031ebc0b7b702deec0d7bf035efc0c7bb02defc0b77a029e840a7a1021de8077a101ddcc0a7be029ef8097be021dcc077be01debc0a7b7029edc087af01dedc077bb029efc0a7bf025efc087bb01defc077bb019efc067b7015ebc047b7011efc057bb011efc04,0x1c00127b3049eec127bf049ef8117be041efc117bf041efc0f,0x5c0055d6415769055efc16769051edc157b7051e98157bf055efc1470204dcc80e4c702dc481370302dccc0e4c802dd780e4c902deb81370402dd3c0b74904dcd00e4ca02de641370502dd280e4cb02de700e4cc02ded01370602dec00b76904dda80e4cd02dedc1374b02dd300e4ce02de480e4cf02defc1375a02decc0b] a61_1 (by decide +kernel)
theorem a61_9 : Prefix d51 d61 t3 9 := pushBatch [0x1ebc1a7b7069ebc187b7061eec1a7bf069efc197b705deec187bf061efc17701049c08126af049d24126b2049da412,0x1efc2176e081edc20792081edc1f7bf081efc1f7be079bac1d7a10756fc1d7a1071ef81d7be071efc1e76e075edc1d792075edc1c7bf075efc1c7ac06defc1b,0x7a00a5efc297bf0a1e80277bf09defc267be095e102478408def8247be08def8227bf095e80247a008defc247bf08defc224c6015e8004797015efc04,0x1eec2a7bf0a93140f,0x1efc387b00ddefc377bf0d9ec0357bf0d5efc347bf0cdec0327bf0c9efc317b00c1efc307bf0bdec02e7b00b5ec02c7b0071efc2e7bf0b5efc2c7bf071efc2b] a61_4 (by decide +kernel)
theorem a61_15 : Prefix d51 d61 t3 15 := pushBatch [0x1efc467bf115efc447bf10defc427bf105efc407bf0fdefc3e7bf0f5efc3c7bf0edefc3a72f0e5e70237bf0e56f8246ea08deec22797021efc07,0x1edc477bf11d3103c7a10f16f43c7be0f1a082379c08dedc237bf08defc09,0x7bf125efc48,0x1efc517bf141efc4f7bf139efc4d7be131de8447a110def84b7be11ddcc417bf131ebc447b710defc4b7bf11deec417bf129ebc287bb09defc26797031efc0b,0x1eec547bf151eec537bf14defc5277a125e84497af125edc49,0x1edc537bf14defc2a] a61_9 (by decide +kernel)
theorem a61_21 : Prefix d51 d61 t3 21 := pushBatch [0x1cb85d72e171e285d7af175efc5d7af171ebc5b78a171efc5c7bf16defc5a6e915dde85877a165de8567be165ef8587be15def85678a15debc587af165ebc567bf165efc587bf15defc5678a155efc55,0x5bc179e185e72d179ef85e779179ecc5e7bd179efc5e,0x0,0x1e64677bf19defc66799195efc657bf191efc63799185efc627bf185e6460785165aa0597bf181efc5f,0x1efc686a7179efc5e,0x7861a1ef8684c217930c5e] a61_15 (by decide +kernel)
theorem a61_28 : Prefix d51 d61 t3 28 := pushBatch [0x1efc7a7bf1e5efc787bf1ddefc767bf1d5efc747bf1cdefc727be1c5ef870786195ef86f7be191ef86e7be1b5ef86c7bf1c5efc707b3195efc6f7bf191efc6e7bf1b5efc6c7bf1adde45c7b316def45a7bf1a9efc69,0x7791edecc7b7bd1edefc7b,0x1efc807bf1fdecc767bf1d1ef87e786199ba0707681b9ef87d7bf1f9ecc666811c1e146e7bf1f5ecc5d7af16defc7c,0x7bf205efc7b,0x779205ef481,0x7bf22defc8a7bf225efc887bf21def8867be215ef8847be20defc867bf215efc847bf20defc82,0x0] a61_21 (by decide +kernel)
theorem a61_38 : Prefix d51 d61 t3 38 := pushBatch [0x0,0x1edc907b7239efc907bf23defc8e7be235e848c7be231efc8d7b7231efc8c5bb20930482,0x7ae245ed0917bf245bb017,0x5b8205da0815b9205e14815ba205e3481,0x7ae249ed0927bf249e5c19,0x0,0x16e07b5b91ed6e87b,0x0,0x0,0x7ae251eb8937b4251ed0937bf251efc93] a61_28 (by decide +kernel)
theorem a61_42 : Prefix d51 d61 t3 42 := pushBatch [0x1eec957bf255ccc48758121a0c10,0x7bf271e249b79e26dca89a7ac26dcac9a77c269b98997bf26dcb09a7b0269b9c997bf269dc8997bf265efc9878925db90966e52596d42f7892599fc2f7890bde789772a259a00965b60bde78965b70bde782f7ac25dcac9677c259b982f7ac259e102f7ac0bdefc9772c259ec0966e70bdefc967720bdefc2f,0x7ac27defc9f7bf279efc9d6fd0f9bf83e6ff0f5ce83d,0x7bf281d6048] a61_38 (by decide +kernel)
theorem a61_49 : Prefix d51 d61 t3 49 := pushBatch [0x12eca577c295ca4a57b0295eeca57bf295efca47bf28d9f0a279e2899f4a27ac289df09e7bb289efca27b0279efc9e67c285e78a15b11092f0416fd1052f4424be105bf84167d285eb0a15b21096cc416ff1056d0426fa105e80417bb285efca14bf1093004173a1059f84275b105ef041,0x7bf291e78a67ac299efca66fd10dbf8436ff10de804373a10def043,0x7ac29defca779e281e7895,0x1ef0a87bf2a16c011,0x1e80aa7ac2a9ef0aa7bf2a9efca94ba2a16bca8,0x79c2adefcab,0x4b81a12e468] a61_42 (by decide +kernel)
theorem a61_57 : Prefix d51 d61 t3 57 := pushBatch [0x7bf2d1efcb37bf2c9efcb17bf2c1efcaf7bf2b9efcab7bf2b5bf07e5ae19d920667571c591c647a61b9efcac,0x7bb2d5efcb5,0x1e70b77bf2dde70b67bf2d92d88c4b7231e9883,0x0,0x7ac2f1eb0bb7bf2f1efcbb7bf2e9efcb97bf2e12c8b64b32d96ac8d5ac2192d0865ad2112d484,0x4af2f5dc8bd72d2f5ef8bd7be2a5e94bd7bc2f5ef4bd7bf2f5efca94b01492c452,0x7be2f9efcbe,0x0] a61_49 (by decide +kernel)
theorem a61_67 : Prefix d51 d61 t3 67 := pushBatch [0x12b8b567e2d5bec7b,0x7ac2fdefcbf7752e92acb94ac2152b485,0x4aa2056a881,0x0,0x7be305ef8c07bf305efcc0,0x4a625129c944a824d2a493,0x74a305294c0,0x1efcc2,0x1ef8c349b2ed270bb49d2fd910bf7bf30d278bb49f2ed280bf6452fd284904a224128c8b4a423990c8e,0x495301258c0497301260c049924d26893] a61_57 (by decide +kernel)
theorem a61 : Expands d51 d61 t3 := pushBatch [0x48b30d230bc48d2f1238bc48f2f1240c34912f1248bc4932f1250bc,0x7be309efcc2,0x1220c148930522894,0x0] a61_67 (by decide +kernel)
theorem k61 : Cert 6 1 d61 := advance (by decide) rfl rfl rfl (by decide) k51 c3 a61
theorem a61e_1 : Prefix d50 d61 t4 1 := pushBatch [0x5f13117c8c45f33117d0c45f53117d8c46b4310fa0a33e928dad4c43ea28cfaca35fb3117f0c46b6310fb0a33ed28dea0c43ee28cfbca3601311808c46b7310fc0a33f128dcdcc43f228cfcca373e310fd0a33f528cfd8a33f7260fe0983f928cfe8983fb261c54c43fc28cff4a33fe28cffc98400261004a340226100c9860b311830c46bc311010a340528daf4c440628d01ca3716311020a340928d028a340b2610309840d28d0389840f261e60c441028d044a341228d04c98414261054a341626105c98615311858c46c2311060a341928db0cc441a28d06ca3717311070a341d28d078a341f2610809842128d08898423261e50c442428d094a342628d09c984282610a4a342a2610ac987803110b0a342d28d0b8a342f2610c09843128d0c8984332610d0a34352610d8984372610e09843928d0e89843b2610f09843d261ed0c443e28d0fca344028d1049844226110ca34442611149844628d11c984482611249844a26112ca344c2611349844e26113c9862231188cc470b311140a345128dc30c445228d14ca375f311150a345528d158a34572611609845928d1689845b261ee8c445c28d174a345e28d17c98460261184a346226118c98781311190a346528d198a34672611a09846928d1a89846b2611b0a346d2611b89846f2611c09847128d1c8984732611d098475261efcc447628d1dca347828d1e49847a2611eca347c2611f49847e28d1fc984802612049848226120ca34842612149848626121c98] (beforeZero _ _ _) (by decide +kernel)
theorem a61e_11 : Prefix d50 d61 t4 11 := pushBatch [0x0,0x0,0x0,0x0,0x7bf31de88c67ba319dd8c63de07defcc63df07defcc53e0138f844e3e2138f8c1c3e4138f941c3e6050f9c14,0x0,0x0,0x0,0x0,0x0] a61e_1 (by decide +kernel)
theorem a61e_23 : Prefix d50 d61 t4 23 := pushBatch [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0] a61e_11 (by decide +kernel)
theorem a61e_35 : Prefix d50 d61 t4 35 := pushBatch [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0] a61e_23 (by decide +kernel)
theorem a61e : Expands d50 d61 t4 := pushBatch [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0] a61e_35 (by decide +kernel)
theorem a62_1 : Prefix d52 d62 t3 1 := pushBatch [0x59c0096740267b009ef00259e00967c02753009efc023a6004e9c013a8004ea4013aa004eac01633005b44013ac004eb401634005c68013ae004ebc013b0004ec4013b2004ecc01635005b48013b4004ed401636005c6c013b6004edc013b8004ee4013ba004eec01637005ce0013bc004ef401748005ec4013be004efc013c0004f04013c2004f0c01638005d74013c4004f1401639005eb8013c6000f1c0063a001a78006d3001ddc003c8000f240063b001a7c006d4001e68003ca000f2c0063c001a800075d001eb8003cc004f34013ce004f3c013d0004f440163d005dfc013d2004f4c0163e005ed0013d4000f540063f001a840070e001db4003d6000f5c00640001a880075c001e90003d8000f6400641001be40077f001ed0005a0005684015a200568c015a4005694017a5005ef0015a600569c017bd005efc013da000f6c006a3001a9000739001e20003dc000f74006a5001a98007ad001eac005a80016a400771001e6c007bc001efc00] (beforeZero _ _ _) (by decide +kernel)
theorem a62_5 : Prefix d52 d62 t3 5 := pushBatch [0x3a4015c3405748015ec405748011ec40472d015ef8053a500ddb0037bd015efc0574800dec4037bd011efc046f400dee0037bd00defc03,0x6a4019e20066a6019eac0679b019efc0669e015ddc0569f015e68056a0015eb8056a1015db4056a2015e90056f9015ed0056a3011ce4046a5011eb404771011ef004,0x1efc157ad051efc147bf04deb4127bf049eb4117ad041efc117bf041ef80f790039ef80e7be035e400c7be031e400b790029ef80b7be029efc0f7ad039efc0e7bf035eb40c7bf031eb40b7ad029efc0b7bf029efc097bf021efc07,0x1efc1b7bf069efc197be061ef8177bf061efc177bf059efc03] a62_1 (by decide +kernel)
theorem a62_11 : Prefix d52 d62 t3 11 := pushBatch [0x7b8079efc1e7bf075dd01c7be071db0197b8071efc1c7b1065bd0167bd059efc04,0x1efc2c7bf0adefc2a7b10a5ec4287b109db8c236e3089ec4237b1089efc297bf0a1efc277bf099efc257bf091b8c2162f031ec42176c031e90237a4089e902169c031e902077f029efc237bf089efc217b8031efc207ad029efc1f,0x69b071ec41c75c071d70177bf071efc17,0x7b80b5efc2d7b1079db01b70e071d701c748069ee0187bf061efc05,0x7b80c1efc307bf0bdefc2e,0x1ee0317bf0c5ec430] a62_5 (by decide +kernel)
theorem a62_15 : Prefix d52 d62 t3 15 := pushBatch [0xe84303a20c18c4306320c0e8c2e,0x1ddc3179a0c5db4317a40c5ef42f,0x7bf101d8c3f7ad0fdca03e7bf0fde0c3e7bf0f9efc3d7630f166c3b7630edd8c3a7ad0f1ca03b7ad0edeb43a7bf0f1e0c3b7bf0edefc3a7be0e59e8387900e1668377be0e1a74377be0dd9e8363a00d59e8357900d9668357900d5ef83669d0d5ef8357bf0e5d8c387ad0e1ca0377bf0e1e0c377bf0ddd8c3659b0d5d8c357ad0d9ca0357ad0d5efc367830d5efc357bf0d1efc337630c9eb432728021efc32783021efc08,0x598109eb4427bd109efc4239f105e404172d105ef841598105eb4417bd105efc41599059d1c16679059eec16] a62_11 (by decide +kernel)
theorem a62_22 : Prefix d52 d62 t3 22 := pushBatch [0x1efc567bf155efc547bf14dec4527b1145ec4507b113dec44b7b1129ec4457bf149efc517bf141efc4f7bf139efc4d7bf131ec4497b1121ec4357bf12defc4a7bf125efc487bf11defc467bf115efc357bf111d1c207bf10defc0a,0x6781659e041678161efc597bf161efc577bf105d1c17,0x7bf171efc5b7bf169eb458,0x7ad175efc5d79016def85b7ad165efc59747061eec18,0x1ef85d790170e6c5939c105efc5d7ad170e745939e105efc42599069eec19,0x74706deec1b,0x1efc607bf17defc5e] a62_15 (by decide +kernel)
theorem a62_29 : Prefix d52 d62 t3 29 := pushBatch [0x774179ef85e7b8179efc5e79b0bce682e,0x1dd06077317dee0607bb17d8c030,0x7bf191efc63395189b8c627b1189ddc62396134e5c4d7a4188e604d77f135efc62399135eb44d7bf185efc24,0x1efc65393170e505c69c16dee05b,0x69b181ec460,0x3911818b860392179dd431,0xe186738719ce206776819ce24677ae19ce286738b19ce306778519ce34677b419ce386738f19ce406778d19dbd0677bf19defc66] a62_22 (by decide +kernel)
theorem a62 : Expands d52 d62 t3 := pushBatch [0x7861adef86b5971a965c677b31adefc6b6d01a9b40677b31a9efc6a7bf1a5efc687b319defc67,0xe106d3851b5ecc6d7bf1b5efc6c,0x7be1bdefc6f7bf1b9e346d,0x1efc703801ace046b3821ad8b46b3831ade346b] a62_29 (by decide +kernel)
theorem k62 : Cert 6 2 d62 := advance (by decide) rfl rfl rfl (by decide) k52 c3 a62
theorem a62e_1 : Prefix d51 d62 t4 1 := pushBatch [0x5c11c9708725c31c9710725c51c9718725c71c9720725c91c9728725cb1c9730725cd1c9738726a91c8c4866313199aa872314198c54665cf1c97407278d1c8c5866317199eac72318198c64665d11c9748725d31c9a0c725d41c9754726ab1c8c686631b199ab07231c198c74665d61c9bb0727bb1c8c786631f199efc72320198c84665d71c5760716841c5a14715d91c5768717321c4c88343230d1ab4713240d0c94346861c5a1c717031c4c98343270d1ab8713280d0ca4345db1c5770717331c4ca83432b0d1d607132c0d0cb43475e1c4cb83432f0d0cc0343310d1e68713320d0ccc343340d0cd4346881c5a24717041c4cd8343370d1c3c713380d0ce43474f1c4ce83433b0d0cf03433d0d1eb87133e0d0cfc343400d0d04345dd1c57787168a1c5a2c715df1c5780717341c4d08343430d1ac0713440d0d143468c1c5a34717051c4d18343470d1ac4713480d0d24345e11c57887174a1c4d283434b0d1cd47134c0d0d343479c1c4d383434f0d0d40343510d1e90713520d0d4c345950d16583468e1c5a3c717061c4d50343550d1df8713560d0d5c347b01c4d60343590d0d683435b0d1ed07135c0d0d743435e0d0d7c346901c5a44716ed1c5bb8716921c5a4c7176a1c4d80343610d1cd8713620d0d8c346ef1c5bc07174b1c4d90343650d1d64713660d0d9c346941c5a547174c1c4da0343690d1e4c7136a0d0dac347921c4db03436d0d0db83436f0d1eac713700d0dc4343720d0dcc346f11c5cc47175a1c4dd0343750d1e98713760d0ddc347b31c4de0343790d0de83437b0d1efc7137c0d0df43437e0d0dfc34] (beforeZero _ _ _) (by decide +kernel)
theorem a62e_8 : Prefix d51 d62 t4 8 := pushBatch [0x0,0x0,0x0,0x0,0x1efc7776e1d9edc767921d8c38687bf1d8c3c687be1d5bac747a11d16fc74593119ef874310119efc7576e1d1edc747921d1650467bf1d0c44467ac1cdefc73,0x0,0x0] a62e_1 (by decide +kernel)
theorem a62e_18 : Prefix d51 d62 t4 18 := pushBatch [0x1efc827b0205efc817bf201ec07f7bf1fdefc7e7bf1f5ec07c7bf1f1efc7b30913d64c4f30a0e9ec07a30b041ec079594029efc7a30c041efc7930d029efc78,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0] a62e_8 (by decide +kernel)
theorem a62e_30 : Prefix d51 d62 t4 30 := pushBatch [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0] a62e_18 (by decide +kernel)
theorem a62e_39 : Prefix d51 d62 t4 39 := pushBatch [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0] a62e_30 (by decide +kernel)
theorem a62e_46 : Prefix d51 d62 t4 46 := pushBatch [0x1efc8878921de788772a219eb08772b219df0866e6215efc8772c219ec0866e7215efc86772215efc852fa1c0bec66789211b90836e520cbf02778920cbf4272fe09cbfc2479e211ca88368020cc002779e20cc042759509d658247ac211cac8377c20cc08277ac20cc0c2730409d938247bf211cb0837b020cc14277bf20cc182730709cc2024,0x0,0x0,0x0,0x0,0x0,0x0] a62e_39 (by decide +kernel)
theorem a62e_58 : Prefix d51 d62 t4 58 := pushBatch [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0] a62e_46 (by decide +kernel)
theorem a62e_70 : Prefix d51 d62 t4 70 := pushBatch [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0] a62e_58 (by decide +kernel)
theorem a62e : Expands d51 d62 t4 := pushBatch [0x0] a62e_70 (by decide +kernel)
theorem a70_1 : Prefix d60 d70 t3 1 := pushBatch [0x2aa000aac002ac000ab4002ae000abc002b0000ac4002b2000acc002b4000ad4002b6000adc005f70017e0002b8000ae4005f90017e8002ba000aec002bc000af4002be000afc005fd0017f8002c0000b04005ff001800002c2000b0c002c4000b14002c6000b1c00603001810002c8000b2400605001818002ca000b2c00607001820006b8001ae4002cc000b3400609001828006ba001aec002ce000b3c002d0000b44002d2000b4c0060d001838002d4000b540060f001840002d6000b5c00611001848006be001afc002d8000b6400613001850006c0001b04002da000b6c002dc000b74002de000b7c00617001860002e0000b8400619001a68002e2000b8c0061a00186c006c4001b14002e4000b940061c001874006c6001b1c002e6000b9c0061e00187c006c8001c240073f001c60002e8000ba400620001884006c9001c2800750001ed0002ea000bac002ec000bb4002ee000bbc00624001894002f0000bc400626001dc0002f2000bcc006270018a0006ca001b2c002f4000bd4006290018a8006cc001b34002f6000bdc0062b0018b0006ce001b3c007a2001c64002f8000be400755001d580077d001ea4007b8001efc00] (beforeZero _ _ _) (by decide +kernel)
theorem a70_2 : Prefix d60 d70 t3 2 := pushBatch [0x1e94097bc025ef4097bf0259d80877b021b80087aa021ea80558e01163c0477b0119d80377b00dea8046e000dea803677021e3c08762021ee4086e101db880775401de600774d009ee4055900116440478f0119dc0378f00dee40476200dee403798009e94087bc021ef4087bf0216480775201ded8077ba01dea80277101de6c077bc01defc077bf019ea8017b9009ee4017bf015dc40479b011ef0047a500def0037bf011ef4037bf00dee8027bf009efc01] a70_1 (by decide +kernel)
theorem a70_5 : Prefix d60 d70 t3 5 := pushBatch [0x1d5410756041df4102a403ca940f7a9040a980f2a703dee0102a803caa40f76b03dee00f7bf041dc40f79b03def00f7bf03dee40e58c0356340d707035e1c0d79f035ee40d58c02d6340b70702de1c0b79f02dee40b7bf039d540d756035df40d7a9035ee00d7bf035efc0c7b9029d540b75602ddf40b7a902dee00b7bf02defc0a,0x0,0x1ed4217bf089ed4207bf085efc207bf07ded41c7b507962c197b5075cdc187bf079efc1d7bf071d5019798061ed41a7bf06ded4197bf069efc197bf061ed4177b5055ed4167bf05defc167bf055efc147b504defc137bf049efc11] a70_2 (by decide +kernel)
theorem a70_9 : Prefix d60 d70 t3 9 := pushBatch [0x7bc0b9efc2e7bc0b5ef02c7bf0b5efc2c7bc0adefc2b7bf0a9628277bc0a5efc297bc0a1efc287bf09defc267bc095efc257bf091efc23,0x7bf111efc437ba109ee8417ba0f5ee83c7bf109efc417bf101efc3f7bf0f9ee83b7ba0e9efc3d7bf0f1efc3b7bf0e9efc397bf0e1ee8377ba0d9ee8357ba0cdee8327bf0ddefc367bf0d5efc347bf0cdefc327bf0c5efc307ba0bdefc2f,0x1e94487bc121ef4487bf121de0477b611dd94477ba11de94477bc11def4477bf11de94467bc119ef4467bf119efc45,0x0] a70_5 (by decide +kernel)
theorem a70_19 : Prefix d60 d70 t3 19 := pushBatch [0x589125efc492a30a1e60287090a1ee4257ba0a1efc25,0x0,0x7bf131efc4b7aa11dee4477bf129efc46,0x1ef44e7bf139efc4d,0x1efc5176b141ee0507bc141efc505f013defc4f,0x7a7151efc547a714defc537a7149efc52,0x1efc5676b155ee0557bc155efc55,0x0,0x0,0x1efc572a2149efc53] a70_9 (by decide +kernel)
theorem a70_27 : Prefix d60 d70 t3 27 := pushBatch [0x1efc5f727179ea05e7a8171c9c587a8161ee45e787174a845a7b91759d45b675169e1c5a787165ee45a7b9165efc5e7a9175c9c5a7bf175ea05b7a8169efc5c7a916defc5b7b9161ea45a7a9165efc5a7bf165efc58,0x1efc60,0x1efc657bc191efc647bc18defc637bc189efc6278f185ee4617bc185efc61,0x0,0x726199ef466753199efc66,0x1efc672a0199efc66,0x1efc68,0x0] a70_19 (by decide +kernel)
theorem a70_32 : Prefix d60 d70 t3 32 := pushBatch [0x7bc1b9efc6e7461b5e886d7b61b5ee86d29f1b5dd86d7bc1b5efc6d7bc1b1efc6c7a21adee86b7761adefc6b7bf1a9ef0697bf1a5efc01,0x7bf1cd6206f6df1c9ee47229e1c5cf46f7bf1c9e88717bf1c5efc707961bdefc6f,0x7bf1e9efc797bf1e1e58777bf1ddefc767bf1d5efc7429d1addd46b,0x1ef07c7bf1f1efc7b,0x7612099d07e674201d84807bf20dd847e7bf209efc816741f5e88807a21fdefc807bf1fdd847d7961f9e587d7bf1f9efc7d] a70_27 (by decide +kernel)
theorem a70_39 : Prefix d60 d70 t3 39 := pushBatch [0x1ef0887bf221ef0877bf21ca7086796219ef0867bf219efc857bc211efc84,0x1d6c897bc225efc89,0x1efc8a,0x1dbc9276f245efc927bf245dbc8c587061dbc9076f23ddbc8e7bf241efc8f7bf239efc8d7bf231e8c187bf22ded416,0x1efc9a7bf265efc987bf25defc965850a9efc95586251efc947bf24d9cc2779b099dd425,0x1e8c9f7bf27de8c9e7bf279e8c9d7bf275efc9c7a326defc9b,0x7bf28defca27bf285efca0] a70_32 (by decide +kernel)
theorem a70_44 : Prefix d60 d70 t3 44 := pushBatch [0x0,0x6712a19c8a858129d9c8a42930759c4a4294075604a65822999c4a57662999c8a55ef235e8ca858229defca876629defca7295074a581829707561c187bf29960c8d7a3295efca57a3290a601d299074a68187bf290a6c1d584075cdc18,0x1efcb77bf2d9efcb57bf2d1efcb37bf2c9efcb17bf2c0a409d7bf2bdefcae7bf2b5efcac77b279600327bf2ade3c9c7bf2a8a443a7bf2a4a4835,0x1eecbb7bf2edeecba7bf2e9eecb97bf2e5efcb87bb285efca1,0x1e8cbf7bf2fde8cbe7bf2f9efcbd7a32f1efcbc] a70_39 (by decide +kernel)
theorem a70_53 : Prefix d60 d70 t3 53 := pushBatch [0x1eecc17bf305efcc0,0x0,0x1efcc47bf30defcc2,0x0,0x7bf339ee8cd7ba331ee8cb7bf335efccc7bf32defcca7ba325ee8c87ba31defcc97bf321efcc77bf319efcc5,0x7bc33defccf,0x1efcd67bf355efcd47bf34defcd27bf345efcd0,0x1ef4d87bf361efcd7,0x1ed8db7ba36def0db7bf36def0da7bf369efcd9] a70_44 (by decide +kernel)
theorem a70_61 : Prefix d60 d70 t3 61 := pushBatch [0x1eecdc7bf370a3c53,0x7bf379efcdd28d340a38d0,0x1efcdf,0x1e94e07bc381ef4e07bf380a3066,0x7bf389efce1,0x1ef4e47bf391efce3,0x764395eece57a7395efce5,0x7bf3cdef4f27bf3c9de0f17b63c5de0ef7b63bdef4f17bf3c5ef4f07bf3c1ef4ef7bf3bdde0ee7b63b9ef4ee7bf3b9efced7783b1ed8ec7b63a9ed8eb7b63a1ef4ec7bf3b1efceb7bf3a9efce97bf3a1efce77bd399efce6] a70_53 (by decide +kernel)
theorem a70_66 : Prefix d60 d70 t3 66 := pushBatch [0x7b23e5efcfe7bf3f5efcfc7bf3edefcfa7bf3e5efcf87b23ddec8f47bf3ddefcf67bf3d5efcf428a3a0a2ce8,0x7bf409ed9017bf405ed9007bf401efcff7b23b5efce9,0x7b2415efd077bf419efd057b2411efd047bf40ded8f67b23a9efcea,0x1e31097bf425efd0878c3adefceb,0x7bf42defd0a] a70_61 (by decide +kernel)
theorem a70_69 : Prefix d60 d70 t3 69 := pushBatch [0x67043dc910e284440a15107244355f90c2864419bd0e670441c950f287441c95102884319bd0d57f430a250c57e4415fd107b2439bdd107b643ded910724431e2d107bf441efd0f7bf4399bd0c7b24359c10c78c431ec90c7bf435c950c7b6431efd0c,0x1b791657d45db791775145d5f51379f459d451379f45dd4515751449ec9176de44defd177b2455efd167b244defd157bf451e7d137bf44dd45117b2449ec9117bf449efd11,0x1efd2579d491e752379d489efd247bf48defd2279d485e751f79d481e751c57b32de751e79d475e7519282165efd217bf481efd1f7bf479efd1d7bf470a0ccb79d46defd1b7bf469efd1957c165efd18] a70_66 (by decide +kernel)
theorem a70_77 : Prefix d60 d70 t3 77 := pushBatch [0x19b9287b24a1ef52b7bf4adef52a7bf4a9ef5297bf4a5ef5287bf4a1efd2766e499ec9267bd499efd26,0x7bf4ddefd36578489efd3557932d5e9207bf4d0a04c87bf4cdefd327bf4c5efd307bf4bdefd2e7bf4b5efd2c,0x1efd3a7b64e5ed9287bf4e5efd287b64e1efd38,0x19b9397bf4f1ed92b7bd4e5efd297b24edefd3b,0x1efd3d,0x0,0x78e501e393f7bf501efd3f78e4f9efd3e,0x7bb505efd41] a70_69 (by decide +kernel)
theorem a70_85 : Prefix d60 d70 t3 85 := pushBatch [0x0,0x0,0x0,0x1e394778e519efd4a78e525efd497bf521efd477bf519efd4578e511e394378e509efd447bf50defd42,0x1efd4e7bb535efd4d2793c49e8f17bb531efd4c27b3c49f0f127d3b89f8ee79452d5d8eb27f3b8a00ee5773adefd4b,0x275405efd537bf5489d8f97bf5449dd007bf5409e0ff7bf53de5d4b,0x9c90b27342c9d052,0x1eed577bf55deed567bf559eed557bf555efd545754989c526] a70_77 (by decide +kernel)
theorem a70_93 : Prefix d60 d70 t3 93 := pushBatch [0x9c15873e5655d159754455e51596f6455e7d595ed4557b1597bf565efd58,0x1efd5a794555efd55,0x6dd56c9a45d6dd579efd5e26a489b755d79d4d09acc826c4d1efd5d26d321b755c7bf5709b92f7bf56c9bc5d,0x1efd5f26455c995577bb569efd5a79755def5572664ec99d3b66d4ec9a13b,0x0,0x0,0x1cc163730585efd637bf589efd61730581efd60,0x0] a70_85 (by decide +kernel)
theorem a70_101 : Prefix d60 d70 t3 101 := pushBatch [0x989637bf599efd6526351dbd5487bf5917ad42,0x0,0x1efd782605cd5cd6c7bf5ddefd767bf5d5efd742615c9efd737bf5c9efd717bf5c1efd6f7bf5b9efd6d7bf5b1efd6b7bf5a9efd697bf5a1efd67,0x0,0x1bd97b7bf5ec97d7a7b95e9bd97a7bf5e9efd79,0x0,0x7bf605efd807bf5fda656d25e5c9efd7e7bf5f5efd7c,0x0] a70_93 (by decide +kernel)
theorem a70_106 : Prefix d60 d70 t3 106 := pushBatch [0x1b71822586009657725a60496d817b96019b1776995c9b71847625d5b71857bf614971757bf611b71837bd5b89756e7bf60defd82,0x66b629efd8a7bf625efd887bf61c95986257509efd86,0x94549572525ef58d7bf635efd8c762625ee58925259094d647bd625efd89254590955647bd62defd8b,0x66a6389218f66a63c9257b24a5b19b16c24b5b09316c66a5ec9356c24e5b1e0d7b7bf5edee58f24f5b09416c7bf63defd8e,0x15c5667bf635d898a246581ef58a247581efd90] a70_101 (by decide +kernel)
theorem a70_117 : Prefix d60 d70 t3 117 := pushBatch [0x1efd9223d5995c56623e5255c14923f6289018a24150c909432436299ad8a7bd645efd9124450c91543,0x0,0x0,0x23c659efd977bf659efd957b9651ee5937bf651efd93,0x0,0x0,0x0,0x0,0x0,0x0,0x0] a70_106 (by decide +kernel)
theorem a70_126 : Prefix d60 d70 t3 126 := pushBatch [0x7bf66defd9a56f6608c05c231665bcd992324c88cd1d234665ee5992354c88d91d237665e01992384c88e51d56f665efd9923a4c88ed1d7bf6617a85c,0x700671ecd9c7bb671efd9c,0x1eed9e7bf679efd9d,0x1e95a07bc681ef5a07bf681efd9f,0x0,0x0,0x8a14a229529efda122a5108ad4422c5108b54422e6448bd91,0x0,0x22665c89d97] a70_117 (by decide +kernel)
theorem a70_134 : Prefix d60 d70 t3 134 := pushBatch [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x56a6915a9a356b6915ada3745695d15a67456895b1a456c68d99da46666919a1a66666995b5a466768d999a356d68d5b9a456e68d99da66696999a1a4669691d15a47bf699efda5791691efda479168d9a1a366968dd15a37bf68defda2] a70_126 (by decide +kernel)
theorem a70_141 : Prefix d60 d70 t3 141 := pushBatch [0x21764c8619321964c8699321b64c8719321d64d5a59321e64c87d9322064c8859322264c88d9322464c89593,0x1595aa5676a979da65656a1599aa215699e45aa5666a159da82166995a1aa7bf6a9efda97916a15a1a87bf6a1efda7,0x20d64c8399320f64c841932116508499421365085194,0x1591ad5646b08319356964defdad7bf6b1efdab,0x0,0x0,0x2086508259420a65082d94] a70_134 (by decide +kernel)
theorem a70 : Expands d60 d70 t3 := pushBatch [0x2056b481994207651795ad,0x0,0x5e46ac80dab2046ad799ab,0x0,0x0,0x0,0x0,0x0] a70_141 (by decide +kernel)
theorem k70 : Cert 7 0 d70 := advance (by decide) rfl rfl rfl (by decide) k60 c3 a70
theorem a71_5 : Prefix d61 d71 t3 5 := pushBatch [0x808037af00d58c037b700dd90037bb00de9c037bf00de84027be009edc027bf009d90017bb005e9c017bf005efc00,0x0,0x7f8055c00147fc0575901480005769015da404563015edc057b7010804057a6015e9c057bf015efc0468400da140368600da1c0368800da240368a00da2c0368c00da340368e00da3c036ed00dbb8036ef00dbc0036f100dcc403,0x0,0x1efc10793039e4c0f793035efc0f7bf039efc0d665031ef80c7be02d99409665029ef80a7be025e4c0c7bf031efc0b793025e4c0a7bf029efc09793021efc087bf01defc06] (beforeZero _ _ _) (by decide +kernel)
theorem a71_11 : Prefix d61 d71 t3 11 := pushBatch [0x773045ef8117bb045efc11,0x7bf05dedc167bf059e84157a1051ef8157be051edc157b7051efc157bf051efc137b7049efc12,0x7bf08ddf8227bf089efc2177e081efc207bf07ddf81e7bf079efc1d77e071efc1c7bf06c7f00c77e069d240b77e0647f40a7bf069ebc0c7b702deec0a7bf065efc18,0x74a045cd411,0x0,0x735045efc11] a71_5 (by decide +kernel)
theorem a71_18 : Prefix d61 d71 t3 18 := pushBatch [0x1efc2f7bf0b9efc2d7bf0b1efc2b7320a9de8227a1085ef82a7be0a5ef8287be09ddcc1f7340a9ebc227b7085efc2a7bf0a5efc287bf09deec1f7bf099efc2576a035eec0e7bf035efc24,0x7bb0c1efc30,0x7bf0f1efc3b7bf0e9efc397bf0e1efc377be0d9ef8357be0d1ef8337bf0d9efc357bf0d1efc337bf0c9efc31,0x7b70c1efc30,0x0,0x0,0x0] a71_11 (by decide +kernel)
theorem a71_28 : Prefix d61 d71 t3 28 := pushBatch [0x1efc427a6105efc417a6101efc401fb0fdef83f7be0f9e983f7bf0fdefc3e7a60f5efc3d,0x1e98477bf11de98467bf119e98457bf115ef8447bf111da8177a610defc43,0x7ae121ed0487bf121efc04,0x1588306820c1db830,0x0,0x0,0x1eb8497b4125efc49,0x0,0x0,0x1eec4a7bf129efc00] a71_18 (by decide +kernel)
theorem a71_38 : Prefix d61 d71 t3 38 := pushBatch [0x1efc4f76e135efc4e7bf135db84c7bf131efc4b,0x1efc527bf145efc50,0x0,0x7bf15defc566eb151bac557be155ef85476e151db8557bf155efc547ac14defc53,0x0,0x0,0x0,0x7bf185efc607bf17defc5e7bf175efc5c7bf16defc5a7bf165efc587a002de4c0a,0x1e5c11,0x1e80647bf191e80637bf18defc62] a71_28 (by decide +kernel)
theorem a71_45 : Prefix d61 d71 t3 45 := pushBatch [0x1e80677bf19defc6678417def85f7be195e805f7bf17defc657a0035efc0d,0x1efc68,0x1e806d7bf1b5e806c7bf1b1efc667841ade10617be1adef8617be1a9e10697be1a5e806b7a0185efc6b7bf185efc6a7a01a5efc695600947e40f5be035584251fa03de4c0d,0x1efc737bf1c9efc717be1c1ef86f7be1b9efc707bf1bdefc6e5600c87e043,0x7b71d5efc757a11d1ef8747b71d1efc74,0x1eec767bf1d9efc02,0x7bf1e1efc77] a71_38 (by decide +kernel)
theorem a71_53 : Prefix d61 d71 t3 53 := pushBatch [0x1c8c7f7bf201efc7f7231f5c8c7e7231f1efc7e7bf1f5efc7c7bf1edefc7a7231e5efc79,0x0,0x7b0215efc857bf211ec0837bf20d9fc7c7891f1ca47d7b01f1ec0827bb1f5efc7c7bf209efc81,0x1efc877a1219e247c1f71f1efc867bf1f9e847e,0x0,0x1efc897bf221ec077,0x0,0x1ca48b7b022deec8b7bf22defc8a729221ec0887bb221efc887971d9ef476] a71_45 (by decide +kernel)
theorem a71_62 : Prefix d61 d71 t3 62 := pushBatch [0x7bf231efc8b7b0225ca478,0x0,0x0,0x0,0x7bf2347d811,0x1f1249ebc927af24557c927bf249efc917af241efc901f20687cc1a1f402d57c8e7af23dba8586fa161efc8f7bf2387d41a642069d240b,0x7bf261efc977bf259efc957bf2507bc141f018defc937bb18957815,0x1cbc8d,0x0] a71_53 (by decide +kernel)
theorem a71_69 : Prefix d61 d71 t3 69 := pushBatch [0x7bf271e849b7bf26d5885e79c179efc9a7bf265efc1d,0x1efc8d,0x1ee279efc967bf279efc9d,0x1efcaa7bf2a5efca87bf29defca67bf295efca47bf26defca37bf289efca17bd249efc9172f281e70617bf2807b46b6ea185eec657bf27de5c277bd081efc1f,0x7bd2adefcab,0x7bf29defcaf77a291efcae7bf2b5ebc9172f2b1e705f7bf2b1ba85f7bb1a9efc21,0x1efcab] a71_62 (by decide +kernel)
theorem a71_76 : Prefix d61 d71 t3 76 := pushBatch [0x7bf2cdefcb27bf2c5efcb07af1c1eec6e,0x7bf2cdefcb97bf2e1efcb77bf2d9cbcb07bf2d5efcb46fa1b958435,0x1efcbb7bf2e87b0a37a12b96f4ae77328d9906068217dd9c617af185eec607bf17defc29,0x0,0x7bf305efcc07bf2fdefcbe7bf2f5efcbc,0x7bf315efcc47bf30defcc21e92c47a8b11eb0c5e5c16,0x1efcc87bf31defcc67af2607a0b4] a71_69 (by decide +kernel)
theorem a71_88 : Prefix d61 d71 t3 88 := pushBatch [0x1efccd7bf331ebcc67bf32defcca7bf32479cb57bb19157834,0x6791a1eec68,0x1efcce,0x0,0x1e5c30,0x1e62ad98cab,0x0,0x7be33defccf,0x7bf345efcd0,0x7a7349efcd2,0x1efcd57bf351efcd3,0x1efcd6] a71_76 (by decide +kernel)
theorem a71_95 : Prefix d61 d71 t3 95 := pushBatch [0x7bf35debcd4,0x1efcd8,0x72e375ebcdd7af371e28dd7bf375efcdc77a36def8db7af36defcdb78a369cb8d978a365efcda7af365efcd9,0x78a391efce47bf38defcdc6e9385ba4e26e9381ef8e27be385ef8e07be37de28e178a389e28e07bf389efce17bf381efcdf78a379efcde,0x7bf3adefcea7bf3a5efce87bf39def8e67be395efce67bf3947943d,0x72e3adebce91e32f5ef8ed7be3b0790bd7bf3b5efcec,0x0] a71_88 (by decide +kernel)
theorem a71_103 : Prefix d61 d71 t3 103 := pushBatch [0x7bd3b9efcee,0x7bf3bc788d6,0x1e1355e64ef,0x1574ef,0x55d3bdefcee,0x1e64f87bf3e1efcf77993d9efcf67bf3d5e64f47993cdefcf47bf3cde64f21e0389e64f155c389efcf27bf3c5efcf0,0x1efcfd7bf3f1efcfb7bf3e9efcf91df2f1e14ec,0x799405efd017bf3ddefd007993f9e14e27993fdaa0e27bf3fdefcfe] a71_95 (by decide +kernel)
theorem a71_112 : Prefix d61 d71 t3 112 := pushBatch [0x7bf40c76cfd7bf3f1efd021dc2fc7747455c3b07783f,0x0,0x1d912476849,0x55b344760d0,0x744415d11067bf419efd051d5411ef904744411efd041d60f475c3d,0x1d9ccf,0x7bf421efd07,0x1efd09,0x6db429efd0a6db410748bc1d3399efd04779398750bc] a71_103 (by decide +kernel)
theorem a71_120 : Prefix d61 d71 t3 120 := pushBatch [0x1efd0d7bf431efd0b7863e5990ed744411de4e5,0x1efd107bf43defd0e7be42de18fa6db411d9c74,0x5bc449ef9121cb331ba0cc779449efd121cc331a04cc7bf444734c21ce30873c451d011474438,0x1c912472849,0x7be45471d127be451d78c77be44defd156db449efd1479c31defd131c8315e5c46,0x1ef9077bf41c718d0,0x7be425efd09,0x1ef9087bf42156cd1] a71_112 (by decide +kernel)
theorem a71_129 : Prefix d61 d71 t3 129 := pushBatch [0x6f833dd9ccf,0x7be441e18fd1c3429ef9167bf441eccfd1c4429efd16744419de4eb1c51d5bb040,0x7be461ef91775e305efd187bf45de70c1744415de4ea,0x0,0x0,0x1efd19,0x1efd1b7bf469ecd0e6e842c701041c12f47083f,0x7be465efd19,0x72d46dba10d768461ef91c7bd46da050d785461efd1c1be3ac6fc41] a71_120 (by decide +kernel)
theorem a71_142 : Prefix d61 d71 t3 142 := pushBatch [0x0,0x55a475efd1d,0x0,0x7bf47defd1e,0x19891f,0x1efd20,0x55947def91e66247defd1e,0x1ef9207bf481efd1d,0x15691d,0x7be47defd1f,0x0,0x6f520,0x0] a71_129 (by decide +kernel)
theorem a71_152 : Prefix d61 d71 t3 152 := pushBatch [0x1565206624815611d,0x0,0x16ed1d,0x6f8469e691a767469e911a55841598d05,0x1ef9211ba43d9290f6f843d92d0f7bf4859910f6a743dd9d0f64c43c6ed066634186f10667941995842,0x0,0x0,0x6d91c75a4706dd02701409d60be1b83946e4e5,0x7bf48ddc9227bf489d6c51,0x0] a71_142 (by decide +kernel)
theorem a71_160 : Prefix d61 d71 t3 160 := pushBatch [0x1efd251ab491b91241ac491b95245b52106b5247894919fc847892106b92472a4906bd246804916d8841b0491e79245b7211e78841b1491cad241b2491df1246e62106cd247ac491e10847ac2106d12472c4906d5247b0491b9c847bd491efd24772211efc84,0x1b91236e548de2523,0x0,0x0,0x0,0x1efd261aa25555c95,0x0,0x7bf4a1efd275b32d955cc9] a71_152 (by decide +kernel)
theorem a71_168 : Prefix d61 d71 t3 168 := pushBatch [0x1ec1297bf4a4698fa1a73e86a0f91a93e5d60be,0x1efd2a1a044d6a9135563296c4971a11bd6c8971a21bc68c441a40cc69433,0x7bf4b5ec12c7bf4b1efd2b77c498678b719f2dd558ca,0x6692e67c4b866d2e79e4b9e788a19c4b99f52e19d4b9eb12e7ac229d912e7bb4b9e9d2e7bf4b9efc8a,0x0,0x5b42ad9f8ab,0x1efd2b,0x7bf4bde9919] a71_160 (by decide +kernel)
theorem a71_177 : Prefix d61 d71 t3 177 := pushBatch [0x7bf4c06491719345865117195458658ed197398660ed1993996c03e,0x0,0x7a642064507,0x7bf4cdefd3218f4c4641317104c5efd31,0x1554cf,0x15512f,0x1e11357bf4d5efd3455342c6350218e42d6b902,0x625367674d1efd3655342c628bf18b42c630bf,0x1884bd5512f] a71_168 (by decide +kernel)
theorem a71_188 : Prefix d61 d71 t3 188 := pushBatch [0x15492c6464b1bf115757455e991418633461ccd,0x1e9909,0x1554cf,0x1834d9e11355524a5bf11a1843f5d5d0f7a6460614c0,0x0,0x1efd37,0x79c4dc60920,0x0,0x1efd38,0x1efd38,0x5ac4816b51f] a71_177 (by decide +kernel)
theorem a71_199 : Prefix d61 d71 t3 199 := pushBatch [0x1804dc6051e,0x79b4e5efd391764d9c41361774d9ef9365ab4845e11b17946c5e91b17b46d6bd3017c4285f50a17e4285fd0a,0x5c5391724d45cd351744405d510757435e990d,0x5c11f,0x0,0x0,0x0,0x0,0x0,0x0,0x0] a71_188 (by decide +kernel)
theorem a71 : Expands d61 d71 t3 := pushBatch [0x0] a71_199 (by decide +kernel)
theorem k71 : Cert 7 1 d71 := advance (by decide) rfl rfl rfl (by decide) k61 c3 a71
theorem a80_1 : Prefix d70 d80 t3 1 := pushBatch [0x16700359d00d9ec037bc00d6780359f00dd4c037bf00c5500215500855802157008560021590099d80277b0085680215b009b80027aa0085700115d0045780115f005d980174d0045800216100858802163008590021650099dc0278f00859802167009d88027b90085a001169005b84016e2005d50017980045a80116b0056380158f005dec017aa005ea80016c0045b4015900056440178f005ee4017b9001680025a1009688025a3009690025a5009e94027bc009698025a7009ef4027bf0085b80116f00564801752005ed8017ba0056a0015a9005dc40179b005ef0017bf005efc00] (beforeZero _ _ _) (by decide +kernel)
theorem a80_4 : Prefix d70 d80 t3 4 := pushBatch [0x1e94067bc019ef4067bf019e94057bc015ef4057bf015efc04,0x7a502def00b7bd02defc0b7bf029efc097bf021efc07,0x1d0c147700515401355104dd48157ba059ee81574304ddc013743059dc0167ba051d48137ba04de6c157bf059efc157bf051e6c137bf04dd0c1077004154012551049d4812752045ee8127ba045d0c12770049ee81079b049e6c117bf049efc117bf041efc0f743039dc00e770031ee80e752035ee80d7bf039e6c0d7bf035efc0c] a80_1 (by decide +kernel)
theorem a80_12 : Prefix d70 d80 t3 12 := pushBatch [0x7bd075efc1d7bd071efc1c76506dee81b7ba069d94197ba065ef41b7bf06defc1a7bd065efc197bd061efc187bd05defc17,0x0,0x0,0x0,0x153079a681e7ba079efc1e,0x7bf085e6c207bf081ea81f7b907defc1f,0x1d5424756091df4247a9091ee0247bf091efc2354f089efc22,0x1dc42779b09def0277bf09c548267bf099efc25] a80_4 (by decide +kernel)
theorem a80_18 : Prefix d70 d80 t3 18 := pushBatch [0x7550a1d582877d0a1ea4287b80a1efc2815108953c22,0x7710a9e6c2a7bc0a9efc2a7940a5efc29,0x0,0x7bd0b5efc2d7270b053c2b7270adea02c1500adea02b7b90b1d882b7b90adefc2c7bd0adefc2b,0x0,0x1d80347b50d1ef4357bf0d5ef4347bf0d05343314e0cdb84336e20cdd80337b50cdef4337bf0cdd80327b50c9ed4307b50c5ef4327bf0c9efc317bf0c1efc2f7bd0b9efc2e] a80_12 (by decide +kernel)
theorem a80_22 : Prefix d70 d80 t3 22 := pushBatch [0x54d0e95383a7220eded43a7b50eded83a7b60e5efc3b7220e9efc3a7bf0e55343754e0ddc88387b50dded4387b60ddefc387220ddefc377a30d9efc36,0x795125efc497bf121e5447795119efc477bf119efc457bf111e5443795109efc437bf109e54417bf105efc407950f9e543f7bf0fdefc3e7950f5efc3d7950f052c0d7bf0f05300d,0x1d804d7b5135ef44e7bf139ef44d7bf135d804c7b5131ef44c7bf131d804b7b512def44b7bf12defc4a,0x1efc567bf155efc547bf14defc527bf145efc507bf13defc30] a80_18 (by decide +kernel)
theorem a80_28 : Prefix d70 d80 t3 28 := pushBatch [0x1efc587bf15defc31,0x1efc59,0x1ed4647b518defc647bf18ded4617b5181ed4627aa0e5efc627bf185efc6014a0e5efc5f7b5179ed45c7b5175efc5e7bf175efc5c7b516defc5b7220e1efc5a,0x7bf1bdefc6e7bf1b5efc6c77b109efc6b7bf1a9efc697bf1a1efc677bf199ed4407950fdefc65,0x7bf1e1efc777bf1d9efc757bf1d1efc737bf1c9efc717bf1c1efc4c,0x7b51c5efc71] a80_22 (by decide +kernel)
theorem a80_32 : Prefix d70 d80 t3 32 := pushBatch [0x7bf1f1efc7b7bf1e9efc797601d5ed4747bf1cc5244b,0x7bf245efc907bf23defc8e7bf235efc8c7bf22d62c667bf229efc897bf221efc871451005187e7bf21851c427bf215efc847bf1adefc837bf209efc817bf201efc7f7bf1f9d804514810de54427bf1f5ee411,0x1efc92,0x7b5285efca27b5281efca17bf281ed49d7b527ded49c7b5279efc9f7bf279efc9d7bf271ed49b143255efc9b144255ed49a7b5261ed4997bf269efc997bf261efc977b5259ed4957bf259efc957bf251efc93] a80_28 (by decide +kernel)
theorem a80_41 : Prefix d70 d80 t3 41 := pushBatch [0x7bf2b9efcad7bf2b1efcab7bf2a9efca97bf2a1efca77bf299efca57bf291efca3,0x1ef4b17bf2c5ef4b07bf2c1efcaf,0x7b52c1efcb0,0x13f2c8500b21412c8508b27212c9ef0b27a72c9efcb2,0x0,0x6612d9984b57bf2d9efcb57bf2d1efcb3,0x0,0x0,0x1efcb97bf2e1efcb7] a80_32 (by decide +kernel)
theorem a80_47 : Prefix d70 d80 t3 47 := pushBatch [0x7bf2fdefcbe7bf2f5efcbc7bf2edefcba,0x7bc305efcc17bc301efcc07bc2ddefcb7,0x1efcc87bf31defcc67bf315efcc47bf30d628bc7bf309d88ba,0x7bf341efccf7bf339efccd7bf331efccb7bf329efcc9,0x1efcd1,0x1efcd47bf34defcd2] a80_41 (by decide +kernel)
theorem a80_52 : Prefix d70 d80 t3 52 := pushBatch [0x1e08e1782381efce17bf381efcdf782379efcde7bf375efcdc78236defcdb782361e08d9782369efcda7bf365efcd8782359e08d77bf35defcd6782355efcd5,0x660395c80e57ba395efce566038dc80e313d3904f8e4778391ee8e4660391c80e47ba38de94e47bf391efce3720389efce2,0x7a739defce77a7399efce6138311530c41393084e8c213b3084f0c2,0x7bf3d1efcf37bf3c9efcf17bf3c1efcef7bf3b9efced7bf3b1efceb7bf3a9efce97bf3904dcd978235defce8,0x0] a80_47 (by decide +kernel)
theorem a80_59 : Prefix d70 d80 t3 59 := pushBatch [0x0,0x1efcfe135379efcfd7bf3f1efcfb7bf3e9efcf91363b5efcf87bf3ddee8ec7bf3d9c80e47ba36defcf5,0x0,0x7bf409efd017bf401efcff,0x1efd077bf419efd057ba409ee9047bf409efd047bf40d530c4,0x7bf415efd08,0x7bf481efd1f7bf479efd1d7bf471efd1b7bf469efd197bf461efd177bf459efd157bf451efd137bf449efd117bf441efd0f7bf439efd0d7bf431efd0b7bf429efd09] a80_52 (by decide +kernel)
theorem a80_65 : Prefix d70 d80 t3 65 := pushBatch [0x1efd257bf491efd237bf489efd21,0x0,0x7bf4c5efd307bf4bdefd2e7bf4b5efd2c7bf4adefd2a7bf4a5efd287bf49defd26,0x1c7d3465f4d997d37131459c7d367ba4e1ee91971f4dc4c9167bf4e1efd1971f4cdee93765f4d5ee9367ba4d5efd3771f4d5efd367bf4d5efd347bf4cc4cd16134459efd32,0x1efd3b7bf4e9efd39,0x7ba4f5efd3d7ba4f1efd3c] a80_59 (by decide +kernel)
theorem a80_73 : Prefix d70 d80 t3 73 := pushBatch [0x7bf521efd477bf519ee92e7bf515efd447bf50defd427bf5044c1266e032defd407bf4fdefd3e,0x7ba4bd52d457bf511efd4b7bf529efd49,0x7a7531efd4c,0x1efd4c,0x12f535e954d67b535ef14d726535ef54d753535efd4d,0x1efd517bf541efd4f7ba539efd4e,0x1efd547bf54defd52,0x1efd577bf559efd55] a80_65 (by decide +kernel)
theorem a80_85 : Prefix d70 d80 t3 85 := pushBatch [0x1ef5597bf565efd58,0x7a5569efd5a,0x7a756defd5b,0x1efd5b,0x726571ef55c753571efd5c,0x721571efd5c,0x0,0x7bf57defd5e7a9575efd5d,0x76b57dee15f7bc57defd5f,0x0,0x0,0x0] a80_73 (by decide +kernel)
theorem a80_92 : Prefix d70 d80 t3 92 := pushBatch [0x7bf585efd6012d5784b95e,0x12c585dad6154a585ee161721585ef1617a7585efd61,0x0,0x1efd647a958dea5627bf58defd62,0x7bf5ddea1767a85c5ea16d7a85adea1667bf5d9efd7512b5d1ea1707a85a9ea1687bf5d1efd737bf5c9ea16f7a85b1efd717bf5c1efd6f7bf5b9ea1697a859defd6d7bf5b1efd6b7bf5a9efd697bf5a1efd677bf599efd65,0x7bf5e5efd78,0x0] a80_85 (by decide +kernel)
theorem a80_98 : Prefix d70 d80 t3 98 := pushBatch [0x1efd807a95fdefd7f7bf5f9ea57d7bf5f59856d6f35f1bcd6d7875b5ee57c7b95b56256d7805f1e016d7805edea56d7bf5f1efd6d7bf5edefd7a,0x1efd897a8621ea1847bf621efd877a8615ea1827875d5ea1866755c1efd867a860defd857bf611ea5707bf60defd6e7bf609efd81,0x1efd947a964defd937a9649efd927bf645ea5907bf641ea58e7bf63defd8e7a9635efd8d7bf631ea58b7bf62defd8a,0x0,0x0,0x12a655efd95] a80_92 (by decide +kernel)
theorem a80_106 : Prefix d70 d80 t3 106 := pushBatch [0x7bf65defd96,0x152996,0x19799d7bf6759799c7bf671efd9b7b96684a5997b9665ee5987bf669979997bf665efd98,0x0,0x0,0x0,0x0,0x7bf699efda57a2691e89a37ba691ee9a3776691dd9a37ba689efda47bf68defda27bf685efda012567de899f6df1fc4999f7ba67dea87f12767ddd99f1281fd9759f7bf67dee47f65d6799740c7bf679efc0c] a80_98 (by decide +kernel)
theorem a80_113 : Prefix d70 d80 t3 113 := pushBatch [0x7a56a1ef1a87bd6a1efda87a569def1a77bd69defda7,0x0,0x1efdab7bf6a9efda9,0x7bf6d5efdb47bf6cdefdb27bf6c5efdb07bf6bdefdae7bf6b5efdac,0x1ef5b77bf6ddefdb6,0x1ef1bb7bf6ed525b96df6e5525ba6df6e9e3dba7b96e9e3db97b96e5ef1ba7bf6e9ef1b97bf6e5efdb8,0x7bf6f5621bc1236f0491bc73d6f1965bc7966f1efdbc] a80_106 (by decide +kernel)
theorem a80_120 : Prefix d70 d80 t3 120 := pushBatch [0x1efdc31206f9efdc27bf705ee5c07b96fc485be7bf701efdbf1226f9efdbe,0x1ef1c67bf719d19c57a2715ef1c57bf715efdc4,0x1d6dc77bc71defdc7,0x1efdce74672dd19ca746735efdcd7bf731efdcb7bf729efdc911b2244708911d721e59c811e1a5d19c87bf72047c69,0x1eedd07bf741efdcf,0x1eedd37bf74deedd27bf748468077bb745efdd1,0x1efdd77bf759efdd57bf750465ad] a80_113 (by decide +kernel)
theorem a80_127 : Prefix d70 d80 t3 127 := pushBatch [0x7bf775efddc79676defddb7bf769efdd9796761efdd8,0x1eede07bf781efddf7bb779efdde,0x1efde1,0x1e95e37bc78def5e37bf78defde2,0x1ef5e57bf795efde4,0x1efdf27a27b9e89f17bf7c5efdf07bf7bdefdee7bf7b5efdec7a27a9e89eb7bf7adefdea7bf7a5efde87bf79defde6,0x1eedf87bf7e1521f67a27d9521f77a27ddeedf77bf7ddeedf67bf7d9eedf57bf7d5eedf47bf7d1efdf3] a80_120 (by decide +kernel)
theorem a80_136 : Prefix d70 d80 t3 136 := pushBatch [0x1d85fa7617e4461ef7bf7e9efdf9,0x7bf80045df77bf7fdefdfe7bf7f5d85f77bf7f1efdfb,0x761805efe01,0x1eee037bf80defe02,0x0,0x1efe067bf815efe04,0x1e96087bc821ef6087bf820458227a581def2077bd81defe07,0x7bf831efe0b7bf829efe09,0x7bf841efe0f7bf839efe0d] a80_127 (by decide +kernel)
theorem a80_143 : Prefix d70 d80 t3 143 := pushBatch [0x1ef6127bf849efe11,0x76484deee137a784defe13,0x11485045614583851e3e147a3851efe14,0x44c08,0x1eee187bf861eee177bf85c444731121cdeee167bf859efe15,0x1dbe197bf86444058584161efc57,0x10c86dcfe1c7bf870434397a386defe1b7bf8684385d10f175ed45d] a80_136 (by decide +kernel)
theorem a80_150 : Prefix d70 d80 t3 150 := pushBatch [0x742885d0a2074288dd0a227bf88defe227bf885efe207bf87dd0a1e7bf879d0a1d7bf875efc67,0x7bf895efe2410b1cdefe16,0x1efe2c7bf8adefe2a7bf8a5efe287bf89defe26,0x1eee2e7bf8b9efe2d,0x7bf8c5efe307bf8bc424c36732f042904,0x1088c9efe347bf8cdefe32,0x0] a80_143 (by decide +kernel)
theorem a80_159 : Prefix d70 d80 t3 159 := pushBatch [0x1efe3c7bf8edefe3a7bf8e5efe38585331efe377bf8d9efe3510632841d3d,0x1ef63e7bf8f9efe3d,0x7bf8e9efe407bf8fd51e375868d441636,0x7bf909efe41,0x1efe3e,0x0,0x7a390defe43,0x1efe467bf91440cec7bf910410ea,0x7bf93defe4e7bf93440249101475efe4c102465efe4b7bf929efe497bf921efe47] a80_150 (by decide +kernel)
theorem a80_168 : Prefix d70 d80 t3 168 := pushBatch [0x1eee517bf945efe50,0x795949efe52,0x7bf951efe53,0x1efe55,0x1efe56,0x1ef65b7bf96d52e59766965ef65a7bf969b84706e21c1ef6597bf965ef6587bf9603f8700ff1c1efe57,0x1efe5f766975d9a5c7bf9783ec500fc1403f44f7bf975efe5c,0xf91643e859,0x1e8e617bf985efe60] a80_159 (by decide +kernel)
theorem a80_177 : Prefix d70 d80 t3 177 := pushBatch [0x1efe63766989efe62,0x0,0x7bd995efe657bd991efe640f74843e121,0x0,0x1efe687bf99defe66,0x1efe6f7bf9b9efe6d7bf9b151e3f7bf9adefe6a7bf9a43d93f,0x1efe737959b1efe727bf9c5efe70,0x6da9e1b6a760f03b9b6a740f13d9efe780f23c5efe770f33b9600ec6da9d5efe760f43c5efe750f53d9efe74,0x0] a80_168 (by decide +kernel)
theorem a80_185 : Prefix d70 d80 t3 185 := pushBatch [0x5464083b4ff0ee2e83bd00,0x1ef67c7bf9f1ef67b7bf9edefe7a0ea409519020eb2ec3b0bb7bd9e5efe79,0x0,0x1efe827bfa05efe807bf9cdefe6d7bf9fc3a6707bf9f9efe7d,0x7bfa11efe830e7511e56400e88519ccce,0x1ef6867bfa19efe85,0x1efe86,0xe35683915a0e55683995a764a1deee877a7a1defe87] a80_177 (by decide +kernel)
theorem a80_197 : Prefix d70 d80 t3 197 := pushBatch [0x65ca2d9728a7bfa2defe8a7bfa25efe88,0x1efe8e7bfa35efe8c,0x1efe8f,0x7bfa45efe90,0x0,0x7bfa4defe92,0x1ef6957bfa55efe94,0x0,0x65ca59efe96,0x0,0x7a7a5defe97,0x1efe97] a80_185 (by decide +kernel)
theorem a80_205 : Prefix d70 d80 t3 205 := pushBatch [0x0,0x7bda61efe98,0x0,0x7bfa89efea17bfa81efe9f7bfa79efe9d7bfa71efe9b7bfa69efe99,0x1efea3,0x1efea97baaa1eeaa77bfaa1efea77baa99eeaa57bfa99efea57bfa903898f,0x1efeb50e0a89efeb47bfacdefeb27bfac438576725a85eeaa07bfac1efeaf7bfab9efe9e7bfab5efeac7bfaadefeaa,0x1eeaa3] a80_197 (by decide +kernel)
theorem a80_215 : Prefix d70 d80 t3 215 := pushBatch [0x7bfaf1efebb7bfae9efea87bfae5efeb80de62defeb70df649efeb6,0x1efebd,0x1efebe,0x1efebf,0x1efec17bfb0037596,0x0,0x7bfb1defec6765b15d96c37bfb15efec47bfb0c37198765b09efec2,0x1d96c57b6b21e96c57bfb25efec8,0x7a7b29efeca,0x1efeca] a80_205 (by decide +kernel)
theorem a80_227 : Prefix d70 d80 t3 227 := pushBatch [0x726b2def6cb753b2defecb,0x721b2defecb,0x0,0xda53c36d4f,0x0,0x36697,0x1efecc,0x1efecd,0x0,0x0,0x7a7b39efece,0x1efece] a80_215 (by decide +kernel)
theorem a80_238 : Prefix d70 d80 t3 238 := pushBatch [0x726b3def6cf753b3defecf,0x721b3defecf,0x1efed0,0x545b49efed20d1b4434ad10d3b44352d10d5b45512d10d6b45edad10d7b44362d1545b45efed1,0x0,0x0,0x0,0x0,0x0,0x0,0xcd5383394e0cf5383414e] a80_227 (by decide +kernel)
theorem a80_245 : Prefix d70 d80 t3 245 := pushBatch [0x7bfb59efed57bfb51efed3,0x7bfb6950ed97bfb65efed8543b5defed7,0x7bfb71efedb,0x1efee07bfb7c332d97bfb79efedd,0x1edae87b6b95edae47bfba1efee77b6b99efee67bfb95efee47b6b8defee30caad9edae17b6b8832eb67bfb89efee1,0x0,0x0] a80_238 (by decide +kernel)
theorem a80_252 : Prefix d70 d80 t3 252 := pushBatch [0x778badde2ea7bfbadefeea0c2ba430ee90c4ba4316e90c6ba431ee90c8ba5ecae90c9ba5be6e9778ba5efee9,0x7bfbb9efeed0bebb02feec0c0bb1ecaec0c1bb1efeec,0xbcb502f6d4,0x7a7bc1efef07a7bbdefeef,0x1efef37bfbc9efef1,0x0,0x1ecaf77bfbe950abb7bfbe42e2e47bfbe1efef70b9b91efef67b2bd42eaa57bfbd42eea57b2bd1efef4] a80_245 (by decide +kernel)
theorem a80_263 : Prefix d70 d80 t3 263 := pushBatch [0x7a7bedefefb,0x542aedefefe7b2bf5efefd7b2bf1efefc,0x1efefb,0x0,0xb6b582dd4e,0x7bfc002d6f37bfbfdecade,0x0,0x0,0xb4b55e32d5,0x1eff020b3c05eff01,0x1ef7047bfc11eff03] a80_252 (by decide +kernel)
theorem a80_271 : Prefix d70 d80 t3 271 := pushBatch [0x1eff04,0x0,0xb2b4de32d3,0x0,0x0,0x1eff127bfc45e2f107bfc41eff0f7bfc39eff0d78bc302a91c78bc2c2af080ac459e2f0978bc202b51678bc1c2b91c7bfc31eff0b0afc202c1167bfc29e2f067bfc25eff080b1459eff077bfc19eff05,0x1eff140a8c4dbdf130a9c4de2f137a7c4deff13,0x7bfc59bdf1578bc55eff15] a80_263 (by decide +kernel)
theorem a80_277 : Prefix d70 d80 t3 277 := pushBatch [0x29f17724c59c931478bc5deff17,0x1eff18,0x7bfc84287100a2c41e7f200a3475e7f1f0a44dde7f1b7bfc802951d0a64ddeff1f7bfc79eff1d79fc71eff1c79fc69eff1b7bfc69eff19,0x7bfc99ef7257bfc955032479fc902794009f5015032379fc8c28140541501ef7247bfc91ef7237bfc8deff22,0x1eff2d09a441eff2c7bfcadeff2a53f925eff2909b934272497bfca1eff2709d475eff1c,0x1b7b2e79fcb9eff2e] a80_271 (by decide +kernel)
theorem a80_285 : Prefix d70 d80 t3 285 := pushBatch [0x99c79e7f2f751c9de7f3153fcc1eff317bfcc1eff2f7b2c9deff1e,0x1ecb320944a1eff320954a025b26751c9425e80098a01eff2e7b2c91eff24,0x249287bfcd1eff33093a0150540,0x0,0x1eff35090b5c246d7,0x0,0x7bfce5eff387bfcddeff36,0x1eff3a778bc423b3508fa21e7738] a80_277 (by decide +kernel)
theorem a80_292 : Prefix d70 d80 t3 292 := pushBatch [0x1eff4408b5b5d0740741d09eff437bfd09d073c08ccf5d073e7bfd04235727bfd01eff3f7bfcf9eff3d57c5b5eff3c741cedeff3b,0x2273608aa21eff36,0x1ecaff79dce9e7739,0x7bfd15eff37,0x1eff4b7bfd28222b97bfd25eff487bfd1deff46,0x7bfd45eff50084a795ee9e0855c02197078cd3de334e741d01e334d7bfd3c21f407bfd39eff4d78cd31eff4c,0x1eff52] a80_285 (by decide +kernel)
theorem a80_300 : Prefix d70 d80 t3 300 := pushBatch [0x1eff5c7bfd6c206a6082639e774b7bfd69eff597bfd61eff577bfd29eff567bfd55eff54083b95eff53,0x1e775c07fae9eff5c080ae9e775e7bfd79eff5d,0x0,0x0,0x1fabf,0x0,0x7b2d814f6c453ed841ed9b7bfd841f2c47bfd801f59b544d7decb5f53ed7deff5f,0x7b2d91ecb6553db11eff6553cb25eff647b2d8decb627bfd8deff62] a80_292 (by decide +kernel)
theorem a80_309 : Prefix d70 d80 t3 309 := pushBatch [0x0,0x7a5499b5527bdd99eff66,0x0,0x78d401e74f578d3d96f6a65bda196f697bfda9eff697bfda1eff67,0x1ecb45077ce1eff66,0x75a241db38,0x70d101c740072d095e6b47b2d095d36b073d01eff6c7bfdac1d2b4,0x1be89,0x57acdd9b552] a80_300 (by decide +kernel)
theorem a80_317 : Prefix d70 d80 t3 317 := pushBatch [0x68d2c1a74a06ad21eff6f06bd241b2a706db89eff6e06e641eff6d,0x65d7019b4a7bfdcdeff72067d79efefd7bfdc5eff70,0x1875c062d2c18efc064b8deff777bfdd9eff757bfdd1efee6,0x0,0x18195,0x7b6de5edb7a7b6de1eff7a7bfde5eff78,0x0,0x5dde1edb7b05eb25eff7b05fde14f2c9] a80_309 (by decide +kernel)
theorem a80_330 : Prefix d70 d80 t3 330 := pushBatch [0x5bdf1edb7d7b6df1eff7d05cdf1eff7c,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x14ef7e78edf9eff7e,0x1eff7f,0x1eff80,0x1eff81,0x1eff7e] a80_317 (by decide +kernel)
theorem a80_339 : Prefix d70 d80 t3 339 := pushBatch [0x7bfe054ef7e,0x0,0x0,0x1eff85050645e5384051dc414b577bfe11eff83053b9815371055d5c15ae6057dcc16358794e095dae2059dcc16b58577b89eff82,0x0,0x0,0x53a53813d4e,0x7bfe1deff86,0x4bd69eff8c7bfe2c133777bfe29e76fd04dd59eff8904e635eff88] a80_330 (by decide +kernel)
theorem a80_348 : Prefix d70 d80 t3 348 := pushBatch [0x1eff8d,0x0,0x0,0x1138e045d801199c7bfe3811d9c048d881275f575d8812b5f,0x0,0x7bfe45eef907bfe41eff8f,0x539e4810112539e4dc972f041c9deff94042cadeff93043449eff92,0x3cd900f76403ed8c0ff63,0x1eff95038b780e6de03ad980ef66] a80_339 (by decide +kernel)
theorem a80_359 : Prefix d70 d80 t3 359 := pushBatch [0x36d994e339037cdd4e2dd,0x34b79eff9653a5480d739,0x30ba1eff9a7bfe640c6f5032bddeff98033d51eff97,0x0,0x0,0x2ee000bf7f,0x0,0x2ce000b780,0x0,0xaf80,0x1bd781] a80_348 (by decide +kernel)
theorem a80_370 : Prefix d70 d80 t3 370 := pushBatch [0x1eff9b53765596995,0x0,0x0,0x7bfe714dabf,0x1eff9d,0x1eff9d,0x0,0x0,0x536afd96995,0x14d6bf,0x15cf9d] a80_359 (by decide +kernel)
theorem a80_377 : Prefix d70 d80 t3 377 := pushBatch [0x7bfe91c7ba271ee8deffa37bfe89c7ba07bfe85effa071ee79c7b9f7bfe7deff9e,0x19b3a77bfe9deffa6027d854d2c87bfe940a37a029d8c0a999,0x92c8025de809ba9533dedeffa97bfea14d2c8,0x0,0x799901fea94cac27bfea4083617bfea8087a9022b0808d99,0x14cac201aeb14cf7b7a7e9806f5f01cd95effac01db0deffab,0x14d6bf7bfe700679b] a80_370 (by decide +kernel)
theorem a80_390 : Prefix d70 d80 t3 390 := pushBatch [0x0,0x0,0x1effad017ea8063aa,0x0,0x0,0x0,0x0,0x5365015e9405b62,0x12d9404ec3,0x116554c595,0x0,0x0,0x14c595] a80_377 (by decide +kernel)
theorem a80_402 : Prefix d70 d80 t3 402 := pushBatch [0x0,0x7bfebdeffae,0x19afaf,0x1e9fae,0x1effaf,0x15cb7e,0x0,0x0,0xf6580419653765996996,0x3996783ec1effb0,0x14c381,0x530e055c37e] a80_390 (by decide +kernel)
theorem a80_414 : Prefix d70 d80 t3 414 := pushBatch [0x0,0x0,0x0,0x0,0x0,0x0,0x1ef7b47bfed1ef7b37bfecdeffb27bdec5effb1,0x7bfed403578,0x1ef7b77bfeddeffb6,0x1effb7,0x1effb900cee1effb8,0x764ee9eefba7a7ee9effba] a80_402 (by decide +kernel)
theorem a80_426 : Prefix d70 d80 t3 426 := pushBatch [0x779ee9effba,0x5b4001ad0007b40022d0009b4002ad000bb41a62d0,0x7bfeec00ed0004b41a62d0,0x0,0x1effbc,0xbae,0x0,0x7bfef5d17bc,0x0,0x0,0x7af,0x0] a80_414 (by decide +kernel)
theorem a80 : Expands d70 d80 t3 := pushBatch [0x3af,0x0,0x0,0x0] a80_426 (by decide +kernel)
theorem k80 : Cert 8 0 d80 := advance (by decide) rfl rfl rfl (by decide) k70 c3 a80
theorem p50 : Covers 5 0 d50 := verified [(0,[0x970c1621c2ff2fd9740c850ded0f3757dcb889dfe33359d12c4c7cfd5216c],[]),(1992,[],[]),(1480,[],[]),(968,[],[]),(456,[],[]),(0,[0x27573743b56a9bfbb83d8b2f415d300c4852b523e1e4a3c1a018259f1456c],[]),(1480,[],[]),(968,[],[]),(1992,[],[]),(1480,[],[]),(968,[],[]),(456,[],[]),(840,[],[]),(840,[],[]),(1352,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(328,[],[]),(328,[],[]),(328,[],[]),(1224,[],[]),(1224,[],[]),(712,[],[]),(200,[],[]),(200,[],[]),(584,[],[]),(1480,[],[]),(456,[],[]),(328,[],[]),(328,[],[]),(200,[],[]),(200,[],[]),(584,[],[]),(1064,[],[]),(1064,[],[]),(552,[],[]),(552,[],[]),(552,[],[]),(1064,[],[]),(40,[],[]),(648,[],[])] c3 rfl (by decide) (before _ _ _) (by decide +kernel)
theorem p51 : Covers 5 1 d51 := verified [(0,[0x18adf58d99c4cda5654f28d1997faf32c7f40bb703c25f5b0178558856c],[]),(1992,[],[]),(1480,[],[]),(456,[],[]),(456,[],[]),(0,[0x57f8b008101cd64c14ff093e307e66a6c22d3807eddc6b7e3943d2f96c],[]),(1480,[],[]),(968,[],[]),(0,[0xdc29b5531ff4a569988995204bcb242cf4c011c9e194b9e4758bae156c],[]),(1480,[],[]),(1992,[],[]),(1480,[],[]),(456,[],[]),(456,[],[]),(456,[],[]),(840,[],[]),(840,[],[]),(1352,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(328,[],[]),(328,[],[]),(328,[],[]),(328,[],[]),(328,[],[]),(328,[],[]),(1224,[],[]),(1224,[],[]),(584,[],[]),(1608,[],[]),(1096,[],[]),(1608,[],[]),(72,[],[]),(1096,[],[]),(1096,[],[]),(1096,[],[]),(584,[],[]),(1480,[],[]),(0,[0x2018a804e5344e8bb243e451d5fc72ce6c5141c5a03291d343c2f61796c],[]),(1992,[],[]),(1480,[],[]),(456,[],[]),(456,[],[]),(456,[],[]),(1480,[],[]),(456,[],[]),(840,[],[]),(840,[],[]),(328,[],[]),(328,[],[]),(328,[],[]),(1224,[],[]),(584,[],[]),(1608,[],[]),(1608,[],[]),(72,[],[]),(1096,[],[]),(584,[],[]),(1096,[],[]),(1096,[],[]),(584,[],[]),(1064,[],[]),(1064,[],[]),(552,[],[]),(1064,[],[]),(1064,[],[]),(1064,[],[]),(40,[],[]),(1064,[],[]),(1064,[],[])] c3 rfl (by decide) (before _ _ _) (by decide +kernel)
theorem p52 : Covers 5 2 d52 := verified [(0,[0x46856177f7746ecf2a816591b0501307c26efbc0c600fc68fc200d6c],[]),(1992,[],[]),(968,[],[]),(0,[0x4238b556cba618d1f426a4c188108b26259baeaade61205f15280d6c],[]),(1480,[],[]),(968,[],[]),(0,[0x3e8fce58a4161d4b312416031ca3e9c9ddb02cf407f1bb44bfafc96c],[]),(1992,[],[]),(968,[],[]),(840,[],[]),(840,[],[]),(200,[],[]),(200,[],[]),(0,[0x484fd3ef6e0a030fbb92aeedb6fe9d9222616584b8bdd98f0020ed6c],[]),(968,[],[]),(0,[0x5c85cb30a93405a5fe3fda191407fea8843db533089fd4d59e3d56c],[]),(1992,[],[]),(1992,[],[]),(968,[],[]),(456,[],[]),(456,[],[]),(1224,[],[]),(200,[],[]),(200,[],[]),(0,[0x4a026189a817aeb4459ba0e393a95790266ba2ed75b18ce82948456c],[]),(968,[],[]),(840,[],[]),(200,[],[]),(1824,[],[]),(1824,[],[]),(1312,[],[]),(1312,[],[]),(1824,[],[])] c3 rfl (by decide) (before _ _ _) (by decide +kernel)
theorem p60_1 : Through 6 0 d60 1 := verified [(0,[0xc4cb149234054131986057d92038a27658ccb4fd12d71d9f8267de2056c],[])] c3 rfl (by decide) (before _ _ _) (by decide +kernel)
theorem p60_2 : Through 6 0 d60 2 := verified [(0,[0x117749a75434c6355c4b3e5bfe6e47fabca6ba22666569203c99a177c56c,0x3b5a44c386f0a5915f4543082ea06a3cda12aa3c16258a17c06aa21656c,0x12c77cb49fa441ac09db51513fadd98dc4681b2eb8c8df01b59bdd83556c,0x1749e6c1e676b6bc26fe44b0452aa46fea51f4e47cdc63addc790576756c,0xe1034cb8b53e6d37c878bce08e0d6acd429382ec8e661cae98a8783156c,0x33ef172e21bd26f5460211924ab7c6c8b333f32158c9ba38283cc91756c,0x68eeb30f7b7d8ca274158384b69637abd251319353a0653e400e850f56c,0xe90be52aa5ee73e0ddba15cb9a5330be355dd80645daedf774726f3a56c,0x16b323e4defbeebfbb45893ad14cf24683e7e50c2718fa1b26c40d1d156c,0x135a8feb30528f66bd5fbac8164f15cc359c97b7681a584b0a50e218f56c,0x3e8e86f09379fa6adb41a4748c173c3187db1c33a0b83c28ce0d22756c,0x3919e727e52f76cf23dd81e79008d914677f7d0aef517105d386a69b56c,0x2a43946356b1e7f0a9d33991593afb60f1a4e74543767c776e789b9756c,0xc349a7f75dd9f5928ed6ee57001303ac47d79adc31f390c74629ada956c,0x168c79939ba91fe4ac6f3a45056f1c376f853201904f5dab290e263ea56c,0x14078786ca9a61ceda73f4ad1475b8be3d58cad85152b106bbc755a8a56c,0x111f0df3fe72b01c54091643155684c81ca7919b452b186e205b69d7e56c,0x9213a15799e489332b264b1346a8b819f8363ebc719da3024af78a5656c,0x16b1e963cef67361cd1b3e5e79aa287e53961e0ef1793e76ee157fa7056c,0x39920135a229ac32a7697012e9f3bc93ef8a596cf4307cd57040818a56c,0xe21cb990579eb50aab5ed92f99ce4e79a3bbc6ad12bfd51ed71662c256c,0x3a659b20dbc32acaf6130474a9a5ca5bdc55e2a678978f2cf386553456c,0xc3a06c1885a23febdaa6ca654df5ad3083e3c628b85bf1c5d2bce03256c,0x94b48b056d3acc927556b4f0655decc8155ba8a68b3c35aa800e42af56c,0xe4e215c5e88b312c8812090b9b63870429cc6e74911d05f553348b1b56c,0x6948c26eb4f312e85afc33a4df3d1e5a78e6c0c783fc9483fea1931656c,0x12421908001934e3d94f2a4758acb86eb8f889474214a9c443f99278a56c,0x7b2fb7b3df3e43bee7fba6410255414e4a2f466a0a987dc23da5fdfc56c,0x657a16e23d61a71d9e48f2f6fee6019ccec5724e6eae4bc76130c23056c,0x6940be6b3b78b53460801dd1ee96c9fc4b2cefc5e0b0403ad5f834756c],[])] c3 rfl (by decide) p60_1 (by decide +kernel)
def z2 : Rec := (0,[0x78bf07eedece862868ec390589f05de237b44fff47575bf43c494c3b56c,0x31435296f738ba770c3cae9cd8770b316f768a6ad2be250776bb4b2356c,0x10dc6da29a94d8b7e7b759e78d1868bce520e0ac0baf79409aeb268b456c,0xa56f1f5cb1ab6b8cac91786650d4fc15d0406b9b67ced0d95e4721756c,0x7a5f46c20338d845444321a6c7540789706e9499b67099cb7053bea956c,0x12347bb2dcc7386632500b0ad8fa4661f63096b9638fc6c765156908c56c,0x95a89b298b9cc4273ae6e0099f2710a7bebc73c0f56e0a7afc57bc4756c,0x11216e5ea239cd1d220ca9fcad1db209aed6156aa8eaf1d12c95bf37756c,0x7362b59da39bccb49e0efdbf673050c3ca706111b19dfacb0bd55da756c,0x7b9938de560dc854e490cf185353ade1b2b743ce3aeea768f7191bff56c,0x3f180a73431636a6e67a25dc1aac71706c9ce691e2c28fc913799f7056c,0x9c3497faa28061bf75d7ebc7807ef47a6496926682a9cffcb29fdc05d6c,0x4169f2943205fe102ed79ab2b8dcdea9ff95016e3c2876094ca5624f56c,0x64d3632ac00907c05def26faf74199416955f6aef04915014903c20f56c,0x12402003546d628a7ff2ef5ca582d27102ab43c20a4b6748e999bf9756c,0x16e21bac09644785c654e68e2f7fd7731b56e54889fca75a265a2f8ec56c,0x71e6558fabda68f2334eeb938d24971c8060e6e865eb8e28ad69bca356c,0x77da0a0562a32f31d8c20f3bff53bd6faf4851d5cac3e7f167fc074956c,0x56ca17183ed873baf3eda692a5a12ea7001ae44d7ffae870a0300f9056c,0x5315010579ddcf2b1e149d0a20b7dcb7e6ceb85c6dcfeaec78a79cb756c,0x35766f1348f1c5d747e914ba412c5a04a240c73f9800a63d60ae7d4b56c,0x60456b750ea78eddb22ea4c39f7a6e84a7ad5e3a0356771c08af4f24d6c,0x7f162783a82ebbf43cf6f16f4ecd277e15a11bd627505cbfe9b228a256c,0x161b3be906895303cf565fc21f7aa719008f7f22953b1f1c6289248356c,0x22ef361138b010f7b60e3ecfc6a95fb91b3b3ebf30db71ebf24d33d756c,0x8a12937320cff184062505e92f1457088043a0d0f9236bec8ece54a5d6c,0x5a48c370ba15cddfdf3ee07dd74ad52025b54b8c748616bfb572a76756c,0x13c9082da8feec0f7c142740843581d19e24719279fcf429483ab11ab96c,0x1145317416eb825448506927041c62a9ed16bac3e6e2c878a0f96c04256c,0x957177f1e238e932228964c241f7c75bfa168c4666553754789fa01c56c,0x8a808f4b6b79c13520d05cd78376a60195ba24f154a494430772027756c,0x14c79e09cb70747b35f07b47b98eeae768bd5836fd93ced1350c22ea056c,0x17cb06a48c58dd43242690e578bf3dd14972fb30218ab16ab6368dd8b56c,0x1348d797eed694e3c8362c40cf184b98236bdf7c1af27ac8987d4098f56c,0x7118aad9950847d5dd55fbe648aba4c80908530e9de33396586b59f516c,0x2157fccb67ed025a337be19fbd8f9a293fdb9b8c37da98b0ff850b3756c,0xfbf1cddcd43fe941abe609c70035b923ddfd9460f066962398aa7f1556c,0x6460367ef619dd18e4a72dfe6ab2e7c57ca7f8b6464a8e1aa98b118c56c,0x622f4e7ecd1fd1b2e99a73ae55a99ef5cfe180404b5b1d0a093cf1ac56c,0x18dd8214e5ebb426f3fb7fe298069d77f0b6c8196e847d919d7fa4d156c,0x83b9ae8d936822a19f0936c7223d0ab5243f43d92181370fdb8ccb2556c,0x43688312b2e45b1ac3aa77b3b799d597feeac1de3713537484cd3ce056c,0x1ff6c6503106eb381e178cb8d17563ea7d692ad2a01d966c5bcd9e8c56c,0x10805a2c66976d7c1d27de7a0d3af88833a3ca87f35f23d1221ff76c56c,0x5f286df649f14185cf53bd36f118696829ce38327df34bf7792f120956c,0x308182675d93321aea4f1d5cd5c0a5fc81a9cf7fef6ff5a28bef73b856c,0x139b403e8c23c8f75529fdcefc2b5cba79a046a03a534bb91347a9bf56c,0x4960edda7bc7c117efbead084df20643b17bc55d1623d2b45276c57556c,0x117c4793d8bf17ac875e869a9d9d2e39dc420b4cd58ea1b0478afd2e756c,0x4b5ace0dbd8293f3fff1b6ac3dafc6c0a5dac02945632c34b24218c756c,0x622f9b9f3c156471a724458c27be82ea8dcf87f5ad07bebf6db0be4956c,0x4a7e9f7e928c55af19da5732cc7a0a86056229cd01161020b81126fe56c,0x105d01bb1ab73d181ebed76c6192a7f27db79be73a5998e87ddd1ac1456c,0x1b5f599758ebc447096b3ab74fcb9bb663c3f16c6f7d9ccf92e0606a56c,0x11fd5dc7547931497cf925753c4d20999a2c734dc2d4ff84724a1c27b56c,0x90f05e2d3141a49a3a29ec7667c49bb2519bab9e5d538496faf3464a56c,0x2764f1639c56b1c082aa9b120968ea2801a01de206b4e3e1ee32912356c,0x41c2db4f4a3aa5ce26e2c34c71e0dd6985a589e9946deca93c09838296c,0x751ca45d3ebcf37853ecf5342a289b205eafd4fe1bcec15be8bfb1cb56c,0x6216ba21053d471d14416d548c8b9106a3bcfce5057c489689e3b1c456c,0x174c57e5ebbc14454405910fe2e45fb08e7624ac412f75eb47841c7056c,0x74ef824b6ed846cb61b19f75b2d476191d2affee88317e4d0f0c12b356c,0x149c9baf0e66674dc3981f35c6620b51399058f772ae0ac47d0b1c05756c,0x1497c8d2686c48a1a9c657f6a4db7e4019d2668bbde62da911c76778956c,0x14035bcb94b92a9b86577e897d80cc32b2f69a9f75409203400a285c756c,0x10bf3d6fa2fd1c6555cac8dac528730a360df5741fd435b8063a3bcf756c,0x293afff38e546419b6f92ed30b64b09e20c64abc3722be03d747ebe756c],[])
def z2_0 : List ℕ := [0x633ad0000c5c00c6f000031a000000000006ac005f7a003190000000000c801b0000000018ce000c681801,0x340002c0d6413062c00000006b3b05800be000a82f90036000340ce6790001b0000005c00d58000000032,0xc80000030006760c000006ac0c000005c0000300d000005b40d6e7406400066e0000000640052,0xd5800de40000000066e00641a0001a00000d0300000000600005720002e0002e006c0000018d80000000092,0x2fb00000002d9c800000299003600001a00356de81abd018d8016d8000be00000000b5000000000034112,0xd8316d4ee0b800000000000000581800000b03790034090000064170000006b20b64000001b0600005f2212,0x18002c00000000000d5c00cd8000001ac00180000000000c00130001300300b8015068000035a96c0412,0x6c0000000b00160581b0000000340982f20664000016c801a00279000000000005ae000300002e0ccc1012,0x6800002f60632000280c8019d00160001b00000b82db0681500018d8000b801900016003000000006f60a2,0xb02d6c801a06000d82c000000c02c0bc4000440000000d801bd033805800003540469a00000046c00022122,0xb001700320b0000b581bc0016bc400000000000000000c02c00681a00000c0000b001500338b8351bd80222,0x641ac4c18d00190601706018d801906237002e005800c8320003190000000000c8320c03400001b0000422,0xc000005800000160000005f600000000000c80160000000000c5400002c0d8000b82c0b80190000005ed022,0x1800019000000001600000063200000006356b82c00501ac5c000541705b00b8015050000001900300c2,0xbe74005800b800000000002e0d0017cdc19d5817b6c16d80000640000000dd81b063208801800000002c142,0x5c1806b79b000000016002e006b40b837b00000ce67600016de36005ec0003400000000336b800242,0x60190035705af30001905b00000199c720000000000000273b0000000000000006c1bb833904631c800442,0x16002e00640006400d0017000000022000000d800000000003600001900000002d800000003580023042,0xcec17b8300de400c800005f7700340d800000000066f8000000001905ae000000c82e08801600360002c282,0x2e0d580000000d831700000c001bc036006c00de40000017d0376000000001b06b6000000b00000022482,0xde4000001700019000000000000000047200641b003200000000000c0000068000000000320044009001082,0x4ac005c000000005f0000000000000000005e4000300002e000360b837600000b6c00b82c006c17902e302,0xd800006000b037805800be0170473a05800b800005c1700375b02c000340b001ad02fa00300000000000502,0x6c000000000000b5c1b0001700000062e0d0000000000601800300c801500000c00110001102,0x5ef800000000000000006c00d6800000000600006c1bb8015b8260c034006ee00032006c00000190001202,0x34000300b83400001304ee000000d800004400a8300d02c0b8000d0000000000440006417be400d4c1402,0xb82f800360002d800300b801600300982d9d801805b00053000000000340b001906ae0c82fab630005b602c,0xb8000d4c160000005c0005c16cef3605f1600320ceb6000015068190037a00360000170036000000d03604c,0xb480000000c8000d58000033b002c0002fbb0000d033acdaf80000000000d001a00000b6c0006f37060008c]
theorem wz2_0 : verifiedTags (rows d60 2) z2.2.1 z2_0 := tile (by decide +kernel)
def z2_29 : List ℕ := [0xd0019002e0de8000000006800068140000000000c0018d0000c600006b00c0000c00190001705b40000010c,0x33a06400002e0002fa0000005800b000005af6de00006c00cdf53000000031bb800000300d6400003020c,0x681ab0000c6700b8019d837ad5800000000624000000d035605af7b801b05a60003000001800000000040c,0xd80000541304818b028006018c0018b835700019b0000b0000dd8000001805c0005000d801a064100c,0x5800b00000640000353002e00000006720ce018002d8058140001a00013000000000000000d62d9b800034,0x30000000002d6ccf60c8000c801800000ceac0b0000000000580006016000000000000018bd40054,0x2c0dec00c82e0b00000001a000000000000000d02a0b000005800002c0b000094,0xd0300c001700000060000000000017de80005f76002c0002c0c8000dec000036005418052c0054000000114,0xd801bb8000000160000000000066e0000170000006400c0340000000031b0681a00013d001a002e00000214,0xc5c180000000000000180581ad82a006c00064009640090000d800004c000026000000a8000000179000414,0x6400b800005c180032000000d02e000000c8320c6f1b0000000260b02e0000000000006b20c800004c0814,0x2b500000dd800b8000000000000000000000000600004c00c8000b0018c02e000300d80000033014,0xc8320a8000050150001800000b80000001800300c5c00b5f4005800de2c000000b6000a8300b0220c8000a4,0x5c00002c00000088017c000005c180001500000000170001a0000005800c02e0002c005f400001b0022124,0x60000001500016d5b600600000000aec00002e00000000000003400641300015c035b00000b00000000224,0x56bbc0000000000034006c00d0360c0000b800000000064000000005b600680088000a80000540424,0xc82e006000000008e8000000000019003600000005c0000013000000000006b5a00017cd000000000000824,0x2d70001a003200000005f7b00000000000001600019d8000002f300000000000541a00000000170001024,0x18002b5002c000340000150441600000de0160571ab836000300002a000000044000537505c0000000c4,0x6c19b00000001bb028000300d0000054000036006c0000354002c0d000006ac0002c000000b800006c0144,0x2e005c15000000000000000ad800c036000000002f5d80000032005400ae01b000000000244,0x3200000000000cd400002bb003580000000000b800005400000000540000320066a00540000000d000444,0xddc0005c190001705800b8000002d900016002c00000005800000130001ab5c00002e0c031bd00170000844,0x640006418000000640000000000000001700018d8000b5800000000001a0000000000058000663044,0xb00000000006018002e0bdf600000000012046a0000000000005c0005800b6760002f706c0005b20b62e284,0x68000000000000002a0d800000015002a00640006c1a00000d830000000dd8000541600000d000005e2484,0x240b800006800d0000b801806c0000000d000000000c8018c001706414d00000001600011002e884,0xd82d7b00000032000000064000600005800b80000000000014000000001b068000000000000000009541084,0xceea0de2a000000063000000006a380000006300b000005800000000000000000d8340c00009540304]
theorem wz2_29 : verifiedTags (rows d60 2) z2.2.1 z2_29 := tile (by decide +kernel)
def z2_58 : List ℕ := [0xd8300066d5003000580000000b0000000000001b000000640005400b801905817002f700317003600000504,0x5c00ce4000035b05f6006f74d02c00601a000000001b060180033b0000000299000000023b0000904,0xa80000480000280000000001a00000b000005800b0000000000000000000a801ad0000d801104,0x6c0006c1bc6400b4400000190000006c00b8260c02e0c8000d836006000046e006a2a04,0x2d800320c82c000340b0019d02da002c0de00006c00002600000005c00b80000000000000002200001204,0x1600000c02c0000000035a000000600006c00002f890000b833bddb0000000c0000c00000580004c0c04,0x5400d00000000000000c001a003200030000260c800000000b80000001a000000001a0033404,0xb80000000006000002d9b0300000000636006c15b6c1b8640005800d02da0581706400b8000a8,0x601800000054160000006f5a06000c033ad801b002c005c000001a00016b5800d8300deac0c5b38d600128,0xdec1a0032006817003000037a066e006c00b8016d827ab8260b02d700278000150001000016002e228,0xd02db04c00000188001abd800003400001ab5b57d0000c8277b80190001ad0320ce00006c00c036004c0428,0xde800bdef6000000001400000000000680000016c0000b832005c0000000b8340002c0002d028,0x1705c00c800000340b028006b790580000340a800005000c601800000002c0002d500016b8000bdc00c8,0x340b001000000002fade4000030006ee0c5ef8d02c006000b0358054000001bb5c1b060180601a002c148,0xb834005800000008033ad800000000b8019be400c800000000d0320be40000019c6817d83000000248,0xb0300dead9d8013b000006c00000000000000000066fac02e000000b001bb801600000b800005c000032448,0xd00000000000300002800001700000b0000b6f600000006c13003000000000000de800c8000b00000601048,0x5c19064000033a06b7700017c8000063590000005c00058000001900000d8000cdc00002e0b001ace6c288,0xc82c00037b0681705c0000000d8300000000030000019b8300002e0863390001b0001a00200063180000488,0x1bb6800062e000000002c000000c80160001ac80000036000340b0000000140029606800002c09001088,0xb032006800c00170001680000b00000001200000c801900300056c00001a0000006418b8370000009000308,0x60000000000000002db0033700017b0316b8000b036006c15000000035705ef806000c800000000de74508,0x680000378060008000000000c8000060000000000017c000005c0000000d0300c8015002e00030006c1108,0x2e0002560000000340de800c68000680000018002c0000150601b0035300000003400035b00000b001208,0x4b400601000000ce0000000000376003790000000000064000670006e60c00000001900000003200031408,0x600000000c6c0000000c8000066a005aa0b82e0ad818003600000006c0000000003600000006c1b00320b0,0x1705c0000320d80000001ab5418000000000000000d0000cec00002c000000b00000680000000dd80130,0x15b034000000002f5054150001a05ad80000000000066780001a00320000000000230,0xd001ba8000000000000000016002c000017b0000002e0d600004c0000279d001905ac0b0010d82e00000430]
theorem wz2_58 : verifiedTags (rows d60 2) z2.2.1 z2_58 := tile (by decide +kernel)
def z2_87 : List ℕ := [0xb83000000000000b001704c00c8000d80160676000000d8000de0008000006400063790000000000b036830,0x5800050000000000000000199800000000be8000001a0001300000058000001300019a80000001030,0xceac000000d02d600000803000000005c000001705c000000000000c0000adc14d5816000000001900000d0,0x2e0cdb400580000000002e000000b82e000018057400000000000002f60000000280c6400c62e0b000150,0x2c0d0019002a0054000001aa82a000000064000000000013b4f00c001b000000000006b40ddc0004c0250,0x170540000000000160001806360000000001a00017002600036006c00d02d300339c64000000450,0xb801bc001a00000b02800680000014003790000005c00d8018d0013000130000000000b0000b80000036850,0xd5819000000001700000000000641900000b5800b800005400068000000000000c001b06000000000001050,0x1ac0310b80158000006f00c8016d8000000000680000016b8018cdc000600000000000190000005c0290,0x601a05a5606340d800000000060000001b0037a0000006400bdc000000000017002a00576006000d000490,0x6320c000006017d82e00001800017000180000006ac0002e00601ad8018d8320000000001b0680890,0x31b0001700000002c000015000000000000000c83409000000000002b7058000000006b2000000c801090,0x5800002e000300000000001905c000540000000c800000000b001806800b80150034000000b00160000310,0x180001bae01bccaa0c82a0000150000006c16060000001b00000c8360b801800000c00100035706c0510,0x4ae0003180032006c0006000b800000000b033b00320000000000000000003600600000019de8000032910,0xb000000000d6c000001b00000c82a0000170000000000002e0002c000000b58000000000000000000001110,0xd001605817d6800dded3c83400000000000002c0d0000062730000006800d000000000cee00003200600a10,0xb000000000002c000360000000000000012000180001600000de80000000000000033bb000000019002f210,0x2d600018d00000000006ae00001ace8000026000000800000001905c0000017000199000c10,0x3000000000013bcee000340d80000024000000002d80000006ee006000b000000000003600001410,0x2c0dd4000000000000066d905400ce800a801900360003380000000017b8000000008dc00ad81100002a0,0xb80000001a0000080300002b50000000015c801500339d800000000002a0b834000000b00160640000324a0,0x64000032006c180001606400b0000064000001bbef40cdc1a00000c00000000000340c800000308a0,0x2c000000b02e0c03400000000320054000000000000002e000000d82a000000000100000005c10a0,0x5c0000000c00000031b06c00c02f900000cc6a0b64190000000000c00000000000000d001b047200600320,0x1805400000190000000000c0220054000640006000000000640000000000000020005400d036520,0x16000000031b000008029a002f70440000000b8000002e0d032000360c801ad80000021b000000000920,0xad400000000000000016000000540005c15058000032005400b801800019000000000000017b801120,0x2d00000000000d000000000983200001ad80000000000017b5c0005800066c000000002c0b000a20]
theorem wz2_87 : verifiedTags (rows d60 2) z2.2.1 z2_87 := tile (by decide +kernel)
def z2_116 : List ℕ := [0xb8000b8000deababdc000000005ac00000000000002c000016000008000000000be00000000000000037220,0x67170000005c16c832006800000000000000000d02c00641a06f5706818003600000005c0005afab800c20,0xc000000000000000680000000bd40000000000160000005c00c800000000c0017b000005400000000581420,0x6c19000000000000000b0000d8000002b9be7000032005400002f706000002b6b8000002e00000006402c0,0xb82e0d0000d033700000002c000000002da0037600000deb000681700000000000000006000002d1c8004c0,0x60008000000016000000000005800000000001806000d6800c80000001bb000006c0000008c0,0x640005ae0b541700000a800000000c00000001800000000150037b0000006760c0000b000000010c0,0x1a00330a8017000160000005819a80000001b000160031bb800005ee0000000000006c1500000b034340,0xb033ab000000340880000001bac720000000000000000002e0be41580000adc0000000000000001a0676540,0x640000320ce2e0000000000000000002c000000be000d034005700b801bb02f605c0000010002370680940,0x2e0003000000006016000000022000000000000000000000000000001a00018002e005f40b801140,0x5c000600005c0000018000190033a00000c44170032005800000000033300019002d900000068180000a40,0xb82e000000c800000000000000000005ec0002a0d82c0000000000005400a80000000000000b02200637240,0x6c00000000032088016be40000000c440006800002c0d000000000b026000000c001a002e000360b82ec40,0x5c1b00018002a080000000150001906c00054000000000000d4c19002c00680000215b80000001440,0x680006c0000000003200000005b200580006800a8016c0360000000000005b600441bd0340002c00000a80,0x2560000000000d8000002e0a80000000000000b8000d80000000000335d6400b5800044160001280,0xc02f70001a05400062e00640005800c8000c82400001800000d64000032006c00000000601bc00000000c80,0x300b02c0b801506819058180001600000c0000a80000001800018000000032004400c000006c000031480,0xc0000bcac0b001b000000037ac80000000006016068000001a05b20b8000064000000096c0b00,0x180000000000880150000000000b8000a8000002c0c58000001700000066e00600000000054000001300,0xb82e00001a0000000000d8340b0016002c005edb06c0000300000000032006818c8000ce4000032d00,0x480005c00d00000000080000003600600000320902e000017000170001600000b02a0de6c0000000001500]
theorem wz2_116 : verifiedTags (rows d60 2) z2.2.1 z2_116 := tile (by decide +kernel)
theorem p60_3 : Through 6 0 d60 3 := byTiles (v := z2) c3 rfl p60_2 (tileJoin (tileJoin (tileJoin (tileJoin wz2_0 wz2_29) wz2_58) wz2_87) wz2_116) (by decide +kernel) (by decide +kernel)
def z3 : Rec := (0,[0x521ec0003d252ff02eba5ba37231adde5d20fda7a790c00056299e1c56c,0x6885fe10b0677b4cc5768951b3d820129dcfa7aea53c6b2df2bfd14956c,0x3143c35cf1320a284a524b2fc976deaccdfe549aa82961b4b2d8624a56c,0x2b0ad8689b87c3465e5ed3831ed57f4d96103718409aeefe54c5d68756c,0x286c975d637c56a457de3a72872ca79f139b0af85fda096208638b0456c,0x74b41576ec8e938a345ea1cbc4e688208b06592635b05d57bc83326756c,0x1cf5d9b840f5154a74a7a730e5c729b764f63e526846e51cde2ed2a056c,0xe648d97e9a04c8c2896587682e8b93eb362c1deb64caf2ca74f7dfc556c,0x2a096cf4767930466a38fee61b175a0f3dbd8fab5e631844cc36f8af56c,0xe6af9d3b38051e35c32e214e0acd68ca9cfabc87fedb13e24627faca56c,0xff5121f4bf730503de375298638b6046a5fcbe56461143d68361bd6e56c,0xf224cecd0070465e9719aeaecb366ad17f9a5b93f5ac6cb812ef1f116c,0x5a10828981c4fd24a6ddf7f044de8601fc4cc23fe650f92bba10a54c56c,0x12a60c67912f1fda55cf72bc85a7ac4b97fab3cc6d39393c04e5eb65c56c,0x58f26c5584444b9963115d8994b3841ca645d664f22dfb64214a5f0856c,0x109cb612323b2081ea5f01140a1abebdb3ad91cf6a794bd13108a00b156c,0x54ce1c64a3c0803aec95e41b6c07646fd004557d9546264800e0d72456c,0x7fc9de1a5fb9d67b1e4de6eed6098372e4fa6cff7835f2471d41e4c156c,0x451cbd9bd3d9ff642e111d543c1d660b04865a9fcf8d807187d1ec3fd6c,0x120b4b5433f0c2a1908e6ebd6b4a3814b76bba4f79cd358ee86537f5c56c,0x17b7b572bc112107c8e47120e558cba0322ff38a4a0ffd198246d892f56c,0x68eb768875b7fd14705cbc382aaa1a78f94f2589f5852433080c69c356c,0x3d3a637a8cace58ffeef99d3a0adc5026a09ecf2e2095ddfe6cc20ac56c,0x10c313e3b988612f7e1d45f3c68e8835410e4adf0a7dc3e53861eb3ae56c,0xc75fa8fe2aa619894b28407c27454002028b6e30045946f0a82a8dd116c,0x126d6649843eb7443bcf29d0496fa0d55b311189dd8e55afaff1eb31c56c,0x4137b333f025baf98d032b489166c576464f45270f0647bf773399e156c,0xf5e364a5121935d02bd1315f44c08c7e819bc7c9e9751d2033ad104e56c,0xaa5faa89e2e3b91610ff2d0f84c57d9b49b6645bc2caf034f8414f556c,0x60a3f22e8be0ed08a6e916fe3241fd00e05cb3b6f652196806326c3056c,0x70814024a6cd714c8c3fe87cedf3845c82ccad92012a8bb6dbb9c9756c,0x66176671fecc1a0ea10fea55e0b03b7bf63f72fb0fd2156c27cc2e3056c,0x18f5040ed68d7087e1e4b01325fc397a1d01bd7b8ae5c9eaa5d7afec56c,0x2167c96843dac97341a78cda59f931f5bea993f22c10c81e9273fdaa16c,0x12cca74c053a40a2e900715563bb7facf02a39352bdd36b2dafc4630f96c,0x27897801a042f16cf49f344e00e17212ee798b0a633bbf6564d2f1d556c,0x168fa93b9525997d2f3d42c6d9ec03d91d1822752c92edf2cb0146e1c56c,0x634410abcbc600e49c6b81216e5a15c8a2277353be9cd20a9b5e74e856c,0x32c493ca2a126c7777699da48ca6901e0e61b8c6cb88ba313a13bd4056c,0x5fa08e13f2c5382e08a0ae8c7da05ccda3150b3b7c7e97d1edad22ef56c,0x2890b4b34200b741da73bd5c5dde2c7ca9ad7ecaba0f077e04e90cd356c,0x6445f0b44d5ae43b004bfcd8244e1f82505ba2239e49f784d260933f56c,0x4ee26404403c27a1e32f08c2686ad8e2c4a728927f944778b9bdc7f56c,0x51b392c7a7fb6aa3460590c3bd469b3f5670f863d69dd71935c049b196c,0x12540f4ecffa2baf6fb30be1c674ba840e10d56c921a682e6b253fc9f56c,0x575b1d5a281a0a2fb3100c32ef5fd3104c98c1e3dbef2344e0828f1b56c,0x35c4409bcc1be074df78e2bb53c53479aa7eccf21e3b87a2ea95dd3556c,0x6766de5eb608d7aa004e098c0303841c3efd80bd23d280ddbe38744756c,0xd648a2dd723ffc34057ed2a087976ae9a03b9cc19c7a147cbdcca63156c,0x14c378e514b9a0dd7a908e13fd677c345fcbf268772970c801046dfd056c,0x129125e2f3349d3a65073c39d678fd4266d5cac55b09ad603f998cbdc56c,0x26c34a537b212d882eeb4131140e5615e446f3c418e73cdc6c63370356c,0x14c2be9d76c902ad7d28dbf717ed184cf29855f87721ee72e82ec242b56c,0x21e976a100bc9a3a606355a4d048e830463b384259c17d420a3b71aa56c,0x14d6879c75c55ef029579079dd2626ea13c5084442619ea50f246ade556c,0xe3f44d870fa77eef3caa6efdd14fb2a64d36eb79ff59752ba1d9dd1b56c,0x3bb8d6c6939a9c455ef0165889fb4aaa0b1ef9e9c46148f91d16457856c,0x1666f5b02f002ac4324d71483a958e621e2a9617d8a57ad5cc0852a6596c,0x14878339c81e61058a45813feaea6e6dd2c1c123e8a0da12e31670ade56c,0x61c4a2947589f510983a4f1ccbcf28dbc98280a8ba6f017ad70db7f56c,0x36b1863478075313dd17d76ae2a18b1df5a9b19a5d95ad9e1aecfb0456c,0xe4578b9294233447d04511d410f96fb754a0915cfec2f848a1bfb65156c],[])
def z3_0 : List ℕ := [0xd6e800001a064000640005f160000006400a6c00980180641a00018d6c15d033800017003402a,0x300a029a06800c801bc82e00670000000002e000016002f7c832000300c000006000c8300067604a,0x6400000000000005ec006b00000000000000000ce400000000029b0001900240b8000d6c1805c008a,0x6800c028006000b80000001b06416aec0006ae0dc8000001a00016000000580006360900010a,0x5800002f6b8019d800000340d800000000de000c5c1bc801ab000006f4005b40c801300000c00020a,0xd837206ad9d033600000dec1ad6257b80180000006c1906c00058000000006000c5b40d03040a,0x1900017003600681600015d64000034000360d8000d6819d8297b83790641705816003600000032,0x1b003780029906400b80000001ad801a060000000006aa0d00000681a00016c0000003000580052,0x336a0019c02e0000000024006c0005c1900000003720001b06778003000025b06400c5c170000092,0x5f60002c000000c68000641bc0377c580006c0006000002e005b5b003200000000300000009680112,0x1ab801206c00c82fbc83160000006b1ace800d00120600000300d034000000d03390001b0640212,0xd80180001ad00000000000000a8240c62fa9835bde000003200630000000980000032412,0xd036000280d8000000160001a8d800d6818c6f7bc8000b030006c000634006c0000019cd800a2,0x6417060000001b0001a000000681700000000180000000340d000005f000001bb035b0000122,0xc0320b600005ec0c0018b80000033a05b17d0357c02e0000000033800300000000000222,0x68000580006418b8000c830006000000190000000000be2e005c00adc008800000000982c0c6c0422,0x6e20b02c0000000622000340000000032000331b83000000000016b02e00680000340b6400d0000c2,0x1805f40d001b0035600016cec16000000000000017d8340d6320b6ec0b6ed5c6c000033a002c142,0x2d6c64199800004c18064000023805800c0000000000001900016002e0ce0000000000317062c242,0x640000000b800000000d0000c6000d62e0c580000000000000001bd5800c80170030006017b800442,0x68000601600016b8000002c0d8000adc1606ae0066d600000068008db35b581706340b030282,0x601a0000006ec005c1adef7ac836000000002c0b800004817c800005b7a06c1b000190001b0000482,0x6e2005c0005c1a002d904400000000000000311002c00000000018ae000c5800bdc1706c00d5b6302,0x6b36b8019000000640006b5700320c0018ddb000670000300b0019d831600000002c006f20066e502,0x1a000009801805c0000000c801bbe00000000a8000000000001600017b80150541a0030005c002c,0x5400a0000d82c000018a8000000000000006c00b8000b66e00001800316d6ad8c801900000060004c,0x2a006f3b0580000000000180000000000d4a4000016a837500295000000037706800c8000000008c,0x16002e005c15a8000bd400056e00000000019002d900240d6c000034000000d82c00000006f410c,0xd000000360003200035a0000005400b836004c0000000a8320d8000000000001805800b00020c,0x15000120600000316002e005f40de81606800b80000037ac6800000000000005800beb55d00040c,0x1bb000004c1800000000000034000000b02d70000000000d580000240000000001b900080c,0x5f000000000016d00190001b0000000000dec000000006760062c00000000000b03300c]
theorem wz3_0 : verifiedTags (rows d60 3) z3.2.1 z3_0 := tile (by decide +kernel)
def z3_32 : List ℕ := [0x5ef50028005800002d600360060000001ba6400000000540000280d8015c001b00015003000030034,0x28006817a837ab8000062f5d82d706c180035900000054170000000000064009e8000000054,0xa000000015c0300d000000000b0360c8000d6c000000000000067000580000000054000540094,0x34000000d02e00000000018000190000000000a037a002e0c00000034005ab20001a002bac000114,0x6012c8300b5419d8000002b60680006400054000001506800c80000000000000d001b06c0214,0x5b60064000680004c00d801b0541600000048000001bd032005eb90001706000c0000000000000414,0x6c170032000017000000000000000c0360d8340000000641700016000000024000360003599000814,0x35b0001a980000000006b4000000b00000035b04f000480005f59bec0000015d8000000000001014,0x580006340b83200000005ed40541b00000d8000000000000006360056e006000000000001800320a4,0xc8320a80000001506c000680006818b000005b600641506c000601800320002a00035b0000124,0x58000001500000000150001906ed900016b03350000000000982e0d80000680006b000000224,0x2d900000002a0ade370036000018000000001a04f39002e000000066200001bc601600000a800424,0x220b80000000000000b0340be800d83400001600000beb1800360000000001900000d801905c0824,0xa001900000bcf00bc418002e000000b6011d8000b0000d835a0030000360002e0d6018d001024,0x5000002c00001ad0340a800005c0000011b000000000b8000a8000b00000001700000d02a0c4,0x15000000000006ab6000170000000000002a000000c600000300000170001500017c6c000032144,0x2e00001600000003000632005400880000580000000002b6c0000002c0be378d801a06f200000244,0x6000b6018dd815d00000441b0001800000002e0000180001506400000160001606b2006c00002e444,0x1800000000000000000018003600681a003600000006800c680005aa0d0000002e0066c00000844,0x58000032000000d03600581700300002e0a8000c6ae0d800000280c0000000000000000357bec1044,0x15d000005400a82f6b800000000d801b0001500000000000001600000003150000000340ce40284,0x2f900015000160000005c0000000066c000000ce2a0b5c0000000b0000ad400d82fb0037b0000484,0x30000300c000004640002e000000c800000000002e000000dd8000001a05f000000006f6884,0x120000006740c0000c03200680005f770001206c19c02c000017b001a0001a068000001084,0xc00170001900000002a0d800000000c481100340b000006f2006400c8000002e0a8000d680304,0x3190000000340d00000033bc037a00018c801b00016b0300c8360c580000000d800504,0x5800a6012002e000000c801900000002c0054000000005b0006e80000000600006800000160000904,0x2e0c56e000000003400030005800d8000000000580000000cd81a06b20880000000005ee0002d104,0x320058000000005b2000320d6c000001a003000000000000c02fb05b1906c00b5c13000000032a04,0x641b00000cd80000000000000001a000190000000012982e0000000001a0000000000b001706ad204,0x9800006000be40000000c58000031100000000000000000000002f505800d00000580c04,0xd82c0000160001b00000b0000000000001b0000006720d80000032000340c0340000170001404]
theorem wz3_32 : verifiedTags (rows d60 3) z3.2.1 z3_32 := tile (by decide +kernel)
def z3_64 : List ℕ := [0x5000ad400066c0000160401805f60a001a000000681ab8016b001600000d5c0005ac000000a8,0x3000001a062c0b8000000000000000019002a0a6016b8000d8000b5400002b90000006000aeec128,0x1b000000640006ae0802a0000160001a003790030006f1606c160000006c00c5c0000017002c228,0x6c00002c000320a80000541500016c00000000006375ddc00a82b59834005c00002a0c80170030428,0x6819002f900000c000005c00863600037600000058000000006f4000017058000001a000000000828,0xb8000d801900000002c0b00000000006c170000098000003200000000000002e09dc190001028,0x5c180000000016c8000000000001800015bded5003000680006c000580000336b800000000b8360c8,0x2c0000180000005c00ce01600357a8000a8000aeae000000a8015000000000000000002b5002a148,0x17d82b700000002db002e0000000032006400002e0cd8000000000340064000674248,0x2f5000000001b00000ae40000340000180032000000c5c00d5ec005800a8000c000005c0448,0x33ad5f00002e004c00d00190600000000c8019d8000b02b700000a801bb6400002e0000000000848,0x6316000000000000000000000580006c1800000cdf0000340000000581805b200001048,0x36000320be000a80000540080340002a000000002a00001b0000005819a80000580006c150000288,0x1a0001a002a000000c0258000000000006c19a800000240003200000000000002e006c00956e488,0x19058000581900340b0000c5c00ce0000034000012000000601bb83400000000017002d6b800888,0x64180034000000000170000000000d034000340000000000000000d02f000018ceb00000000001088,0x6f4000000040000681506c0005f20063400001606c00002c0000000032000252c02e0c8000c000308,0x2c0000000000000000a8000002e000259b000000300c0019d800000000d5418c80180031a0000508,0x680000000d000006357002f7b80000000000256000000601a00360002a0002e0dd817d80000680908,0x1a0034000280003200000006800b4319bd800000180480000000c58100000000000d80000001108,0x17c5c1ad02d7b00190000000000d0000c6c0004c12d000006c00000160000000200b00000020a08,0x340000000000005c008000005b200000006240c00000000000000002e0c8300c0340002e095e1208,0x30000000000000000005f760001b00000c540006c1600000c0019000000001a0000006800d800c08,0x6000d54000000000016d82408001a00320b030000000000190000006800c825a00000003200581408,0x1906416b8000c00000030000019002c0cdaa0a80000000005818a8017002b700360a8320b0,0x540080017002b500017c801b05415003390000000000d8000c5417a80000000130,0xb8000003600000006800d8000042a000320cdc00b82c0000000581905c000000000000b6c0230,0xa82b5a82e000000002c0de4000030000000000000000005400dd7400001900200054000000430,0x3600680005b200037a00000c801806c1b0001a000000580000000000000000005800060000660830,0x6800c54000401606c1605c1700320b800006c00d000000019d6c000036000320c6400002c0b021030,0x40180640006014d02a0c400005b2000000dd41806418000150000005c00c033700000d0,0xaeea0c8000a80000032080000d66e0b02e000000d0300c001a06c000680000200000000032150]
theorem wz3_64 : verifiedTags (rows d60 3) z3.2.1 z3_64 := tile (by decide +kernel)
def z3_96 : List ℕ := [0x31900000002a0a8000000000031b0001a0000000300b8000002c0b5c1300019b82a250,0x18ddc0000019c4c0000000002e006400a8300d6ae0000000034000000b540000015be400dd80450,0xb0017b0000d832006800040180000000000b83780032000000000000001bb8340068160000850,0x2c0068009828000018000000001a06000b6000000000001a00000aeada0000000013000000001050,0x6aa000000c83400000006c0000000c00000000000320d56e00000006400d0015d0017002c290,0x16000000000005400000000001500015c6c000540000000be017000000000000000003379036490,0x33b00000b80000000006c0000000003170001b000170000000016b6750d02e0c0000003000000890,0x2fb002c0000000001bb001b000190000005800d03600000000000c03200020000000c801090,0x3400000005b5ac83000680000000002a00000005418c0000002f5c025b00000054000000310,0x1b002c005ea0d036006818d4000a8000000000000005c0000000bdc0000000ae400003190640510,0x1b000000672000379058000001a0001800000c033bb0010000000001a0000005c0910,0x6400c800000018d000080360000000025800320002c0c0000000000600006800c000006c180001110,0x5c000032000018000000001ad6800c800006c0000320064160001600000c80180000098000b832a10,0x2e0c0000d000004000c001700016003760000006c170000006eda0000006c009001210,0x3000400005c00b0019b80000400000320b8320c8340d000006eb7c034000000000000000c10,0x5ed80001705c0000000058000000000000c8000c000098378002c000016b66400001b06c00002f410,0x5aa000016d00000580000000c60008801500300d800006c000035ac8230c8000003000600000302a0,0x34000000c8000b800005f150001bc80000001900016c8340ad400b8000dd804a0,0xceb3880320002200580000000002c00037bd800000000dd800c00160000006c08a0,0x3400028005e8000017058000001a0034006760c000000300000190000005c0000000d000000370a0,0x2390032000340002c00001a00000a83400000000000c6418058000001000300b0016b02a00000320,0x6000be4190001ba835bc830000317000000037bb8000060000000000000880000001b00019c680520,0x17d828000000000170000080000c8000cdb40000000000000000003200581a0000006c00b800920,0x160001a0641800000000150601806400003400001600320d0320000000001ac0340000000031120,0x3600031b0001806000d8019003190000005400000170035706c00002a0002e0000009e8000640a20,0x180000004019d000004400cec0004000c00000030006800c82c0c0000b000006800000000001220,0x6c000000006ae000000d800000000003200000004c000037b0001a06720003200000006f360000c20,0x23600000c801906ac00001805ae006719c00000000000018000000001806ac000013002e00681420,0x5400000180400000019c00000623bb0360a82e005ef8a836006f600581b0000000000b5c0005402c0,0x2a0002dbb80000022000000c0000c033ad00000000000000002a00033005817003190001806004c0,0x6ed7d0000003000600000000040000600005400c80000000006c0000000002c0060000036000208c0,0x1905680068170000006c1b05800d40000000006f000001bc00000000000000d0000002e006a10c0]
theorem wz3_96 : verifiedTags (rows d60 3) z3.2.1 z3_96 := tile (by decide +kernel)
def z3_128 : List ℕ := [0x6816b000006800b02e0d800006c16056b80000000000d001900018a800006c00b820000000b000340,0x5400000000031705c15ddc0006b160000000000002c006aa0058000601005aa000000a80000000540,0x34005a9705c000000000300003200000000018060170035a00000000178800000019000170000940,0xc8000d801606c00060180001a00017a000000000066c005800000160580000000b601140,0x360000000641bb8300d5b6000000c8000d8000c6760b800006b00d801ad80000000a40,0x5b60003200000000000d001a00000b000000018b80000681900019003790000000000c5c000001240,0x1b9d800c000006018de8190001906b56062db058000031b000000001b0001b0000005c0c40,0x6400002e00000006c008032000000000000034005800cdc1b00018d800000000be800000180001440,0x5c1bd8000002d90640004400000000001b002c0d80000580000000000000640005b60003180000a80,0x5c00000000037600017dc01605c000640000320d0320be000b68000001700200003600001280,0x2c006740b0019d001b00000002fbb00000001b06c00b0017ddc00ddee000320d6320d5c000000c80,0x5c00c001a06800c800000000de63600360000000032004800c8360c037a0000005c17d80000001480,0x580006c00b000000000b0000000178e640b640000000b000000000ce4000000000000002d70000b00,0x160036006c0005a40b02c00001a00000cdc000000005c00b580000000002c00001a0001300,0x32000340d80170023800000064000001b00000d800000000d001ab8000d000000360000170020d00,0x6c17d034006b60003608000000000060000031b0000000000000000000006337b80000021500]
theorem wz3_128 : verifiedTags (rows d60 3) z3.2.1 z3_128 := tile (by decide +kernel)
theorem p60_4 : Through 6 0 d60 4 := byTiles (v := z3) c3 rfl p60_3 (tileJoin (tileJoin (tileJoin (tileJoin wz3_0 wz3_32) wz3_64) wz3_96) wz3_128) (by decide +kernel) (by decide +kernel)
theorem p60_27 : Through 6 0 d60 27 := verified [(6088,[],[]),(6088,[],[]),(4040,[],[]),(4040,[],[]),(8136,[],[]),(6088,[],[]),(6088,[],[]),(4040,[],[]),(1992,[],[]),(7624,[],[]),(3528,[],[]),(7624,[],[]),(5576,[],[]),(3528,[],[]),(3528,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(5064,[],[]),(5064,[],[]),(968,[],[]),(968,[],[])] c3 rfl (by decide) p60_4 (by decide +kernel)
theorem p60_28 : Through 6 0 d60 28 := verified [(0,[0x372e687c52b885a399086ba3354caf7490c1f843f1939e8ced52e7f456c,0x6df433f50c8c239a0253d86bae8708b0d9be7224e2087438ae8d87a856c,0xb4b6e1f64fdd20234694ec3e47a2078bee4f4beaafa23a2bb8d0f86056c,0x4ef94bca58cf7db254114596a97d9d207829a5e1df5e247f61a284fc56c,0x44f75bc15cb6bd7f8025d2d5b20db2caf68f8c2984cfb1f8f6ef106b96c,0x1764c487ac7a5ef44563aa2854ecc0e19821d4b61b50da3d34416e30456c,0xd84095381795659b5aad2e68372576c34accce1ea67f6dc385587cf056c,0x11dd10abd881f29b2ce4f45d3c3314b57345c9c06f99f48bfdba9852356c,0x101ac13bd0cc9cd3c88d94972ba912f32b8261d3573927f2a47d7405656c,0x18282272b6ded45c0f198d6741f966897588e234b62ef23ae0404f12156c,0x1825b56d745027149b4a4f330c7eb4647b6ad6642b601d1bb77374a7856c,0x64e425ca7a82df950a1b1e600af15ef1376f0a73a3e069602021458d56c,0x155d70bcf691ff82843c64bd46f51a61a2e0aee12ee1f775784727d0f56c,0x689fbca61f4b924681f1273ac9532779bdcd752064d2b664c9d8439056c,0xd83b8c7cbb3fc595ad88f52c07a2f0959ff426df8795d8fe49873aa056c,0xcb5c8801c6b1b5ebcb27b5d9f058180963c4a0920439c60629f702ef56c,0x432a624d39dfa5057d6c2bca66fba2ece70a201c937b3bf32362559d56c,0x62ebfac3ac1955c8292a5ddda744086ccb783b3f2e97f139025f193056c,0x146beb57d210a3554dba25847ff80cecf6ac23916111e5585dd2cd5c656c,0x50de38e02be5532d0ab6f60deb5fec1852d5abc2588597499a9fe6a5d6c,0x155f671384170dedc7eb91c87efd2397d0cf0b4b6816808896a13586dd6c,0x167d35250de04ec6bfae093c7fd454f414e60409f671c796a55ea332a56c,0x1377c7d14190858ec58f629c0698da80cd0d26f672a5af1fb1b9ea2a156c,0x92d4d159778aca17272fd604e242bc1777f22ae2aa55804ffb60cf93d6c],[])] c3 rfl (by decide) p60_27 (by decide +kernel)
theorem p60_29 : Through 6 0 d60 29 := verified [(0,[0x17068a886940f77f010d4f3fa081e6bdeab4d78def9fe510faee9a40656c],[])] c3 rfl (by decide) p60_28 (by decide +kernel)
theorem p60_30 : Through 6 0 d60 30 := verified [(0,[0x8fd8042fd2acac3f73b1dce29d8333bf543b83b6136f4f672aca6d6d96c,0x1434907cde8da3fc5d55e5d6921c2e4f8a80b8a57a4f76578172b3ff056c,0x62c5a71602dec21e8f5129789630fbddc18f38973b711201aed14c9156c,0xe14a76abc16682e2c2457b473095453e42dbd2cdb46750dde37b111056c,0xc5d07a8f695d3f87638ee566ddb4a125fd94e1fe7a7a011cd2d9ec8316c,0xb2d1268ad9a94487c910c5505c10152f0b437efda2cb546bb7471c8916c,0x32cad8980bf03505ca41ffb5b756203650cf124e5fdde6362fcfea8356c,0x515a53a49b28479cbcefc93d0d904cdf2cd407568a55426d53effc6456c,0xa3f83f75d1ac84fdc94a6b8bf7d0d24ff83a8a80ba6c4ce93458455156c,0x8384468a2fa0d0dee488c35acdd99088987582efb58c70c49c53313d56c,0xa74151a1342c8a0d0e5e9d7ec22da6f121077d2c619c93a90047ef4456c,0x1b64573631b5fac52d10dfb3abdc11e0e16a3dd63a4d57967bfba95196c,0x44a019aede0914faf79da6f9739ac03707d099098181b89e1d2d5c2e16c,0x2764b51d12a9cb1ed8a2361eb56faa2b018671e77c4d6b617990c89116c,0x70cd2dc0008570d3f7cbabd7208deca0c9094ad68510293cc2007f3656c,0x74de2f932cc84c0ca3cedc4b6bf8e860576b1e0fb7a5312aa15a650f56c,0x44da756c410a2a1dc83a24b42ad8982627af7b6ee1c9cdf02fba413396c,0xe2ae99a3189c37aa02d5e5fd940c3ba7f33e925c12aa58e196fb59c156c,0x107fcdfd1c0a8c53f9e5998fdd92f4fc18f553a74395ddc2acc3bd28456c,0x1455ffd6bd99772eb755fc1503296c8b9c5ada71caef7b144bbb2bac916c,0x21228cd211c61e9e96ab75222c6d83ac6c6700262ccb8a2ef36365d056c,0xcd193b22a86e7892608bb3c2514a450b399ce80e2084f893dc7b8d3856c,0x1354fe6dd314bdb8710a0a0a3acc6f92e17ac208c7bb91160dc5dd54f56c,0x630d5adf8d90e4d37916f328fffa5ad84306198de4f9903943d16db96c,0x4eb795774a3d112a8b2933150f1f38ce31dd80ef804d58bfb5b0c1db16c,0xd0d1eeaccffcf4ca4f3caebfd5eddc32bcee147ea436cde4b4ac63b756c],[])] c3 rfl (by decide) p60_29 (by decide +kernel)
def z30 : Rec := (0,[0x93dc090cfbc3ac54656bcaf6e9ede0a14b3d0e5fe51ef1cf6feb8e1f56c,0x1105c58ad0a2182f2c2098261f3cb6bbbde75f9416926787c4940a6ed56c,0x71e8fd5e223cf1e45d48f94651676d5feba93ea1c7af0f3718af543356c,0x45706acf2bc1ef2b64cd17e2d6db9a7fc6581241f3ee8cfa7900820d56c,0xe15fa14d1cf6d47de6e3d14b5a99e6083c60d80da3297016087db7c416c,0x460ac4968c81f6e6dddf883547e9f5cb10f98c33fa2c5e13d6197e7856c,0xad91b7172bfbb787b9db40745760b1832fa6280025598deabddefc9b96c,0xefd69f4d0ad77959f7477ca9623c3c2935710c273c8eca7cf04ec3a356c,0x836420cc0250fefd446fb64b0c105cc6d44124ff90d7e3d66733ac0456c,0x75f40c7a0a67f29179b66c6c2b2d7259d9ea98f92d9295c4f87cecdc56c,0x72facd21030efdc8957e2a2bdaec7ec4edde03903230e6abf663e4cf56c,0x966d70333fa0111cd09099d602d3a27d0a9bdb06502c3be7f4d098cd96c,0xc7d8902c192ab57fb03e9b8cf89236c11c1b7cb182fc9ff352442e4d56c,0x120b6451a43e4428674cf6f9ba09805c0e364dd4e1126ee4fd3048f9356c,0x102c3c7af65df7c7a9aeaad727c481d29ea1f57198bef1429145f7bfb56c,0x105b33584497a1682923803085e40f14af1a3399a9a0edb340838c10856c,0x4ae3b4e3b97215766f42a28c4a703216d4ee357a9fd88073bec77c1056c,0x62f374524b38f922dbcf36f07605f3189ad82acd855d45b24a3ecd15d6c,0x1690a2b55f0284e0f8a26788eb566f005be3c092de2ad86c7b291451456c,0xd6738d75ae521a38414afdc17584bf85152fd9a8d1f170b88e907bc656c,0xd92d5ecb28aec8f72870af8dc24d79d25ec81f7a18f842181e175f4b56c,0x10b087d41d52b552c51f24fa697c789443ab28cb557e32359d572e1056c,0x171932166c3acf707ca24c70f0c2b29e172b1e32462a500abcdc3b58716c,0xc7026d14ba5ec98e104e4d5923669aae9adc6205426d4a5222cea0f756c,0xab3de24ec4b25064c74b4c1dc0f0509b9edddc56cf7a0f4693ee2bb616c,0xd137b5f4f802ce8ec42a5f37d634b9b94a7cedda256d4bf35ef6d547d6c,0x1726cab2625bba2e07d7cf2dfcd4ae363fa3a29f68e02d2fbeaa2b35056c,0x2a24824508081061d4388039216d65212b41e4632b9db677d7f75c7656c,0x2c22e0c0665a1f2757b42a267ffcc03a8ac62c10a8316e04bb4a214696c,0x6cee1503e755c5e6be7a9e53bca550c259496a4da03da523fd3cc25056c,0xf08cc507327a9c3331c4c950168fc236e13b4242274e1a99b126168d56c,0x14e2cc2c90798c134ea189ba54abe7c0665f253d0d1544938879bd9f56c,0xe65af33fa4a21f19b1793f43e2359ea9329db48b1a62ca3760fbdea756c,0xc6397db846cc73233ca0af840c7b11c669ec5d70b73a21480373098d56c,0x11924af194fd59f33527b51d5029fed2ea65457c293f757ff9e2b474c56c,0x73ce43d88448d65bdc0d67d68b6d4b00cf1290c4b5692dc227a94f4356c,0x65966a6b46b8307743c460dfc2ba36a2d0209a5ac9cbd838c117813656c,0x138e9d62b5942bd9ba4615fbd4f0e0b283e8c6f36ae6dcea62df8dc1056c,0xb50af7addcaa37bf71220593aee2d313657fcec6d4f807d292e1e7ff56c,0x157eb963ea7513e624fa49ba5815adf26f6bf64954da01016cf3be23656c,0xd14d8dca90d4cb6d6971c9aef616a3043845541d2995fba663f4c5aed6c,0x447624f185647d89a4ea53f03bee3682ddaa20e58a1ac1e82fc66d4a56c,0xd80a933d843f7fb6032991fab7316ed85788321909b911636adc5e4a56c,0xb5fc39cdbbd632ba3e3cf2134a5863828fdbe9532fca9c4ed1ee96bb56c,0xcb83b86e0c46c9da056470d8783f01a07ee541e1aee4fa913cec8e4c56c,0xc3d9b21e4a698f18f50a8cb54cb5950f27eed0364a0a2b585072421556c,0xcbcce36791406a62f7afe840a7f8bc923f1dce1d17e83ae1e8350e4496c,0x138902c70b47d5d96eb47044fe18b732c079688e7bfb47ec8d26c349a56c,0x34f00078297c27490cd6a93b484326ad298bb020fda3a6e52122c68c56c,0x105a41e500a086d037771788ada891160fd8cf05c1268e20dd276f59156c,0x12b2bcddfba4338254c88d000f7d9f3e4d0b1e9ef08aee253fe15306c16c,0xa6f87a836b69dcdba5908197665ee397a0a194a051f960812be1c84156c,0x171cb8724c1ee08f209582ec0b99a0526f9853fb96d007fcef244b3a056c,0xc4a57690b0d889d3ac533547827d9c2db14d5467580a08f469a9b4f856c,0x84dca8b7bff62f4f45722b9ec28e12c3332c50db579645569547359156c,0x5568385c2c2a77a5c83bc62a04605074b3e991ddbfa863024b92e6a216c,0x9228a7b765c6a69df0e865697594cd205c8d0efb659aa3bea69b10e696c,0xa4781e8ae7d28e1e39b861093ac8ae8c514165ed969c375bbefa1379d6c,0x84cadcf8f0d97db61f01a3fbb66ebc2fb7ee3166e29f715764bda3b056c,0xfd5c4d78c281e4bbdfe5376be77d043d3e7a2fe154d0cb14482614ab16c],[])
def z30_0 : List ℕ := [0xde66000360d80000029906ec00676005b000001300016ddf3606ec00000006414000000030281,0xb6c15c58000032005ae000320003409e8190581b05819002e005736d001b00000002e0c036481,0x18c82a0b826000000d0000d6017c800000000062e0c0000d5813a000000360c8000b0019be40881,0x5b000000006400d8000003400001705f5400017b0000b8000002e0002e005000b8013cd81081,0x17000000000004ec0d601a003600001a05c00c8000bdb77d02e00500000280064000580301,0x1500000be000c8000a8298002c0deee0c5ee09e300b8000064160001406000a0320000190640501,0x273000000032000000a00000000004f40b5813000170034000000c000006c1b00013a032901,0xc5b3906400000000000000000c8340067790032000000b02e0a5c130035b00000b5a600001101,0x5400b8000a0000a03000541704f40b001704f0000000a4c00b82f400017b0353a000601,0xb001500000b0016a801805816002f50001400280b5419002e0bd41600000b000005a60c02ca01,0x1500000b8000002d8d5c0004c1700000b000005800002f700000a833400000a580000000b801201,0x60000001705ec004c0004c0000019c8018000160000000000002f700336ad800068000580c01,0x19002b700280000170000000016b5c000000000293054000581700000d8000b0014a0000002d401,0x5b75ce00005ad5002da06400c5800b800005816d801604c00be01400297000000001801,0x640000360d674096c00002c006400058000480000016d5c16880000001ad8000047380000282,0x11b02c090000deb20ddb0000000b8352000198dae08db40002f8003360036000000002c0c000482,0xc82a0be80088300d4800d6c17c80000440000240c001a05b20048009000004620b02e0be64882,0xb82e000017000160001b05c180031705f00c8017b8320b8000002da002e090300000000581082,0x883570001b00000002dbd001a06c12000000000088000bd80004af9c640090019c0000b580302,0xb800000019a8018002c000000c5c0000000060000641606a400601504400003200670502,0x340d03000600000000d8000003560580000357000198df6000019d6400044000032902,0x1100000c00000000000000ce400c8340000198801904779002fa000009034000000b5800d025102,0x600005f0005417d0340002b7000009000000000002e000017b03400024602,0xb580000016b0000a801805816b80000000088000056c0002f800016ad800b5c0005816c02ca02,0x2c0b8018002d8d02e000017000000001605ac00001700000a83200001505a3600017b801202,0x160001605c00002c090000c800000000c8000cc8000001500000002e00032005816068170580c02,0x19002b70000000017000170001605c160441700000054000580088000d8017b5c0004400b02d402,0x5412003750601905ac0002daae400c5ae000000dd816d8016002400600000017a82c00001802,0x2c0b8000d66e0b5800bdec0002e006340c5800b6c19adb36056fbbe016ddc16b580005ac04c,0xc000000000000170480000000c5c1600019a6000000000680000240d000006ac000300000020c,0x17a48000000005000002c004b600031a058000681806816b8000000000528005000c0000003440c,0x6800d833b0001800360de7190635700000002b7b832000000c8014cec15a00140001b003080c,0xc801505c19c580090299a02e000320d801b000000000005c0004800058000000006af8a00100c]
theorem wz30_0 : verifiedTags (rows d60 30) z30.2.1 z30_0 := tile (by decide +kernel)
def z30_33 : List ℕ := [0x1505800b82c0002dbae6f80636005ac0b800006000b8019deae005816b5ed500000ddc17b030034,0x320ddc000033a00000002e0003400001900000dd81500013c681a9034000000060000000214,0x4a7a00016b00000001adc817c6800b581b0000000000b835ab8000000199640000300bcc0414,0x9801b00000beee005c000000005c16d8360c02d7060009dc00b6740002f8002e0003400000814,0x6415960000000004b19000000001204c009cb7b002c00000000300d6c1600340002f80641014,0xc00000628000280b0300ce400b0000c801b0000000015000000671a06816002c0000000000224,0x1ba0000000000500000000002e0c8000dd814b801800000bdc00d8000002800023800000b800424,0x5c00d0000a0017b801700000c031a06360a02d7880000037a000190534005000000000000824,0x6b75d80000034000000a5a2004400003200000006f000035b000000000004760c0300002f024,0x11ceb380000006000000000000005b1a046f90001bb8000002dab000006c00002c0b80000640244,0x5800c827a0000005f200001800000b0000b80180000000373000130035900300d8276b800444,0x88017d6000000000031a06ae0b0000d001b00000062609e800068000000000340c6f000000844,0xd001500016b8340a800000220c4400980180000005f0000000be77905800b800000000dcf1044,0xbd800000000000000000d0000002a0000000000000280b82e00001700340a000604,0x5a200001600000a800000376000000023400000002d9a0000b800000000b00000001604c0a04,0x1500000b8260a000005c00000170000004800c00000000000000000140001500236dcc170001204,0x36005c000001400000c8000058000480004a60000000000000000000160001600017002ec04,0x8801700280002f70001700016b5c1600220a001300260a00000000000000b000004400b001404,0x17000000000006000b02c00000000000002e000000dd816d800000000b800000017000000001804,0x1504000d6f20c0018000000000006378c6c0006800d6ac0d6400c836000000b6e0006b77b0000c8,0x84017a801000000b02b60037705810b8017c5b19002c005c00002f605817beef8bdee148,0x16002a0c800000017803200001805c16802f80600005eb8c800000017d000000000d00000640248,0x17c58000001b00340d56d9d00000032000000003400001600360ae000a800000000000000680448,0xd0337c570004000c00160640000340b02c0002a000000b8015000008401506b00c80000034848,0x19058000001006319042b900000054000600000200b8019c8019a80000001b0001048,0xa0300800000430094a99bcad8c5c0005818a03400001a000000000000000c8014040180000288,0x15c0000a00000000000000b800000019040000580000000002c00401a05280d0010c000488,0x4aa000000d8280d02e006320040008680000000b8018cd800048000000000000b0000ce64888,0x2c0000000000006c000001700340c8017b0000b8000c600006760000180000005b7088,0x190481706c0000314000000600000016064000000000000bdb7704819000000000004300b5b4308,0x1500340000000000000298002c004000c000004000000000032000240052c0a0000c00100640508,0x3000000006000a0000003200035a0581900217b60000029b0028006f00000000030908,0xc0000000000528006810002fbdec000001900240060000000000000c001b00000b580006e5108]
theorem wz30_33 : verifiedTags (rows d60 30) z30.2.1 z30_33 := tile (by decide +kernel)
def z30_66 : List ℕ := [0x3200000006000a03000001700350000170000004000002800001400000b00000024608,0x581500000050000001800016b80000000000280b000000000b8000ad800b020005800c000a08,0x150000000000a0018d5c000000000000048000581806817000000000004280a0016000000001208,0x1600000802d70001490000000000001904800c800000000000000000000000002d606a400580c08,0x2b700000042e000000b801600000000000028000000058170000000000b021400000b001408,0xa028000000000000000004ac0a8000c5af000000ddaa00400000240002d400000000000001808,0x1705b3700000b5800062c006c16002fbb02f006f78bd4000001bd801806419063770001600000b0,0x1b05ac00001904356000190581b06400d0000c8019000160020000000bc018b5e16002a00030130,0x1a0401b05c0006c0005415c8000b434000000a800005a0000015068000001b06c18002f50000230,0xd02b6d6760c834000017a80000032006400b640000000c000005700d801a000180632430,0xc0000b4000b80000021705c180031605c19000000030000000a832006ae0000000601a0000830,0xb0000802e0003308000000000d6815000000000000000003200574080000c02e000000066f030,0x66600401700000d8019bcac0000199d800000130001606413000008000000018000180030290,0xb031505819067208000000000c001200019058000033a9e8000541604000002e004ec004c0490,0x48000000000000d03400600004000000009c0000000005a0006400900000001ab0000b800890,0x13062c0def000480000000003000000000017b0000b8320002fa0000090000840100581090,0x4800003000000004ec0c62e000012000000024000200bd800002e0000009000080000b580310,0x9801b000000000006800002c0040008000000000b80000035600000802c006400003000000510,0x1900279000000032080210000000001604c16040130000000000000130001906c0000000d000910,0x320060000030000000c8000003600037900000c8000060000000090016d001bb40100001110,0xb00000580000000000000000004c0000017000000020004c0000000c6017b00000000610,0x12b001590000b00160000000016000150000006c00b540000000054160000000200000000000a10,0x9800000000002c0d00000000000000b001605ac00000098000a8000040000000004c00b801210,0x2c0002c004c00c8260002c000000000000025500000002e005c00000008000005aec10,0x40009000000017b8016b0000b8000000130566005b0000000000000020000000b001410,0x581500000002c004ac0a800005ae000000000160001604c00002c000017002c00601810,0x1ba000086360d034000000b82c00640005b2000000003200001606400d8000d8000046e0c8302a0,0x2d5058000030000000002200474000300058008d80006ae0c03200001b00000bc2c000004a0,0x100000000017c000000000a001b0440005800a00000001a04400b0010be408a0,0x1600000000000001bc800005f200000005c00cc2f70021abe400002fa002e00000085c0005810a0,0x17c600000360000100023a0000000000000008e000b5800002e000016d000080000b580320,0x239002e00030000018002c0002fb05c0000000b80000033605f60c00000440004000d640520,0x400000000d641706000a0000000000001605800064000001a0000005280d8000044100032920]
theorem wz30_66 : verifiedTags (rows d60 30) z30.2.1 z30_66 := tile (by decide +kernel)
def z30_99 : List ℕ := [0xc0000d031b8d0000000000000c8340803600400000000002e0a00170033b06400b031a0001120,0xb801006200a5c0000000d0010000170030000000a0000b82f400000b00000000620,0x23500016050000641805800046e0000000028000000a02e00000000000b5c00000160000a20,0x5ec00000000000002e000017000000001605ad80000000000003200028000016002a0b801220,0x85c00000000000000000d0000c8000c8000000150000005af7b0000002d6800000580c20,0x4017000000000000000b800000016000000028000011a58000000006800b5c0004400b001420,0x17a000005b750000000015002da0640005810b80000580000016d8000b801400000002c00001820,0x160001304000d034000000000000000000000042f3b8016000168801380360000000441000002c0,0x1105ad500279000168581000220bc7400001988000044009801305400d6400c800000000c8004c0,0x600000010d8000d0017000000470006000c000000200002c0000000001804000b8008c0,0xd8018002c0000000033805c00c001900000002600001b00000066e0002fa003000001304c10c0,0xc02c0d0220d800086ee09c0000000000357002e0000000000000010d000340,0x9d8000001b88000d000000000002e00001a0601900200b6016d0000862d500000c80000000540,0x8c340c6000d400086800002e006c009e400000130000000000880000001900000c431306c0940,0x1100320d00000000000200c6400003580001988000d0000000000001700000000000026006b1140,0x4c0005400058100001605c000000000000002a0003000420004c00002e00001706c130000640,0x1500000000000000000000bc6e00022088000002c000000054000580005c0000260002ca40,0x982c00000000000000000001700000b02c000018000009ec00a8000000150581600017bdc1240,0x2c0a8000000000000000000000180026000000a8000002f700000adad600017002ec40,0x400004000002f700000002a005c1604620000130000000017880000000005c0004760002d440,0x1700000000000000005ac0b0000a800000000b800000016042d604c00062c000017000000001840]
theorem wz30_99 : verifiedTags (rows d60 30) z30.2.1 z30_99 := tile (by decide +kernel)
theorem p60_31 : Through 6 0 d60 31 := byTiles (v := z30) c3 rfl p60_30 (tileJoin (tileJoin (tileJoin wz30_0 wz30_33) wz30_66) wz30_99) (by decide +kernel) (by decide +kernel)
theorem p60_32 : Through 6 0 d60 32 := verified [(0,[0x77391f736d7de2e744a85a3ddc9d689db14844f8f1f413989148e97856c,0x128fefb00ddf86e39f17ebdbc45dd4231451b75973f8e9688ba5c3c4456c],[])] c3 rfl (by decide) p60_31 (by decide +kernel)
def z32 : Rec := (0,[0x276c294a2a6f6d4d4aebebbff5ee6882eebfb929aee37ab460132da556c,0x269c20bc0e1ab3082b557fddce0f942926d1f9f7d30c6bfdef3bb34c56c,0xa53c6fd0fd1c5172de258c180daecefe1d2d11720416018973e38d1156c,0x176b7318c85f23bea1306f43e66d5e5891d6695227b56824c8ce7351c56c,0x9daff776c324ea7151619d2a1a9546787d09f21ae00bacd76236327356c,0x8c56ec5fee3aebae9d50d63b3a9decc1a7f5b1cdf07f027768e43f356c,0x115113045cb622af346e5cc3c10d0edb4515a750a3a4908ab02df29d56c,0xcdfff318abf7ff7ca936793f89386811a8f4251209763454fbd179ed56c,0x29e084f781efc2dc116ae6a14c440bc4de5d86f7061a5140643da1d716c,0xd6e70e265ecb9b81122dcbf454f74322d7c2ee4bdaa339e8ff6adb8056c,0xc8bfb3a527b79214f197783ef7776995c1bd1941b20be2198fca9fde56c,0x1a1d46d2f5ac7c1621af020e19ad3eb5b11e35faf351ce1979b680aa56c,0xcb1f091d93620623f54cdda966d2518dd942bcaa4de72fc46a9a9e2f56c,0xcfaf5f1a907cda33071f8b3d3d68a8d82f4d8a6af02beb76bc14557856c,0x6287fe688aa320314122f941cdee7e8c0b508ceead1417b49227d2c896c,0x681817b65b778e6a6811c3c70bcd141764ac2adb39044300036b7c9216c,0x75dbe16e5940d940eafcdccb949c71715cf9a2a83a2bf056c508c7b656c,0xeda66234eb8f81ed48e3dfb74838d8bd1fdd7126b8dfaa2de0db07e356c,0x74431f5ddcd3e5bce44134fa2ffc534ed514e746cacf5b344a97ed6556c,0xb47c7f2a8063069e98e0599194fd5a39b9d7e1d295d22b9db1fb096f56c,0x895d6ff86b0ac84096e046102accbcdf0a9e49052f7a61454b3eb1dc56c,0x115dec17b212f813edefbeb012fd83318a4a64c61898d456db7bffed956c,0xf446394ca2be556cd5b66161cfe8b9ff9d7f0baed4f136573674fb2116c,0xcd5178aa0d94b3eae2b0eb92b3ba0f4f89e41c2f8c71e60da625b21556c,0x1699ee234e78a0e75d4a793636062ac9ed0b8662ba86f0bc26285e18896c,0x11e1ceb5e29fc2eec099f8a27aaae763c10c6a04d058869380160e70956c,0xb2e8fcdd8c1786d4cddd83effbcedbf6bbe00aee1e2d4f24609a542556c,0x5769ef953b50d07cb2845f95e8519486a7a5218ba6e8384417c3ef6916c,0x146ba4251d1f5ba0c7ce90dba181fd4d7d07732d9608a0d0ba50bb28e56c,0x448dc59c6e2308531b4c67f01192eff9422856819bf3849712e7988516c,0x628a7c018f0f4c9fd54ba8d9710bf229b275d028114f85083139ed1d56c,0x111b7a370e0b337a196bf8bf92fe7c4b40e33666475fb09d720eb8ff156c,0x3c50f44d5de08600ebef71093ca93ea6e2c446a60453694ddccce3f156c,0xcf8360060b4878758616564c9b4e5a102356b257a8881e7cbcd0c6a156c,0xdecbe0c9799101b67d08f40a7af75e4479283756e7437e7db9f8b0f16c,0x65f5a4edf99357310a635307f5089f287fdf6b758ef22906ddfb713056c,0x72207f477a865d2f5d5886b93261de6ea548a9d6a701e14ad2265cb356c,0xdd12c8924a5068de1303e1fef1e451e08e72b30d561b1b0be7eefaf656c,0x12e06e0a233a068e8f82186bf0cbb799b0d3143c678725560c8fac38c96c,0xc8b25ddabd980ce7f80058638c15eb91bfbe2642b090808e5c0785da96c,0x133ac6c11425522883eac235bf781c554e9e5ad81f936db78608c48b656c,0x9fd1091239657cacea403c569c271ddaa30c351cccfe0c02719e644696c,0x953e1bd66ab9844f0069e779f9eaa438f6b152261b8a0023991fcd4056c,0x86604c6d44462b2b3c968208042b49a6e0905ca5360e56cac43cb24956c,0xb60d94a7951118f9cea08f568f92bd808c6e5abbe22832a0bbb03ded56c,0x114570b8c9a7ddcb8ff84d8c23ad979cfca72e68b1ed670faa9c93e2b56c,0x7260446b5c8190fdfe9ff7f8fc82e7dbb65d374598fd4521e935fd9e16c,0xc87b14f1ee41cba8b40fb6021c8936c8726aae57ceb3808c6ed67bbd56c,0x3279e6aa8562d04f1c0aaf1a0e59be8cb0b3ceff08cc6a4a487018cd56c,0xfc029e3ca011573a7643b4bfa78c3e47ea1e871373996a720088f19056c,0x1566dd4d45c7c97164d8dc823aab31f3a7c370a1441b73041e909e68356c,0x2f7b123ac56e37cb64447922c875ade48169fa81f8ca1b3deedc686656c,0x33ce406e27cc5ae9d4ce9bc084351337af5630858a6604dfbb496db56c,0x1384de138a2990262229a25a0cecd8087f8fe49ad3d79d467f0c2d2e156c],[])
def z32_0 : List ℕ := [0x6f1b05f3800000d001a0680005c1300017002f3bdb40002c005f20000000001b05c0281,0x280000160000004c0000000bcc0006000058000000098000980000581a00000be40481,0x6800c00130566000000002e0b5014d800006c190641bc82e00680005c00b000881,0x2f80600004e77c5c0000297d00190001a05ec0c801bd00000031bd8000bda600035081,0x1700340d0000dd660b5c1ad02e004c14b0000000000001b0031ac000000014b830301,0xc000004c1305c170027906400d54190000006efb0641606b20a0000d02c00000501,0x5e80d830000000d0019000000001900000b801bc82c000000a8016002e0b0278d600901,0x60000001905c1a000000000000360000000500000000002c00029b000000533905ad101,0x6400c800005f36000140580000016000000036000000d0000ad81606c1505b39a800601,0x600000000a826000000a6000066c0056c00000000000002e00000005e60bcc000580a01,0x28000000c02d300000002e004c00b6000bd817002d706400b0000a0000002c00001201,0x16a800000017002e0b5c000000004ee005ec005f17002d506017002a000014002cc01,0x66c0b0000002a000000a801500000000130581604ee00000005e60b4c000001401,0x640005c160000000000cda600000000000a8376b80009dc0005800058000001ba801801,0x1bd001800359d00000001100000cc4000000005b40b82c0d0320b0019d801b0000282,0x16062c00480000360b02d7963710580000332000180001b0580000300b82e482,0x2c000000c5c00c80120001806af20000000000c6e400670000000003588dc16b000882,0x4af2060000000005c1500000048000000095ec0c8000d601790300d83200440005c1082,0x24000340ceb00c0012b02c0bcaf2c80000000000012000009031a0001904b00b834302,0x4812c0300d000005c000000006018d57779032006f40064160033b06737000000680502,0x36000340d5817003400000090000b8018c800006817b0000002e0b00000624902,0x240002e0d4816c836000011deb1bddee0c82c0b8000000188df39d5ad102,0x66c0cd81700016b0300ad816900000001200378a8000d00000580006c008db39aec0602,0x12002a00640004ad50600006400bd6d19000004400c000006c0090000003600580a02,0x5400c00000001100018c0017062a0bd8009001706400000000001700000002f202,0x240a80009024000011b000000000002e005ec090317062c0003770000004800002cc02,0x5c000000005800b82b2002d100355044180000005a56000000000090000b00160025402,0x640000016062a000000cd800000000001200376000000000005800b58160001ba801802,0x5800bdef6c6000c5ee000300beec0ddb40002a0d66e006ec0d83190001805ae0002e04c,0x481800000b58000000004800a800095360d5c1a0031405f57ceac005afad0016000020c,0x6320c8360de4160000000360b001406000b8018c800000280060000501a003040c,0x64170001a0000000000c4b56d029706b00000000036000000b801b00300dc8080c,0x376c5b0000339b480006800068120001b002f4c6f600031606016002a0d8000b60100c,0x19056ba05c170573bb6c1700339c0000b0000002dbde6e0ae778b5c00be2c0a800034,0x9681b05e40002c0b0016aee4004c1300300d0320def750000006416064190024094,0xd8000b8000060000000004c00bdc18b02d9b0000c00009800005c00c4c000000114,0x360b0300b5800980000026000000d836000000000009dc17c8000002e000260b4e6214]
theorem wz32_0 : verifiedTags (rows d60 32) z32.2.1 z32_0 := tile (by decide +kernel)
def z32_37 : List ℕ := [0x3200032000260d001606800d8000b4b400600000000000009030006360d80170580414,0x1ace01704c00002a0c036000376000000001306418000120027a0024000000dc80814,0x54160000000000b6400ae0000031300000c82e000012003000001506c00002f80031014,0x5f7100300d8000c801900016b000000000c8377ae0000000000360a03760000000300a4,0x220c8000d6400a6417d5ae0000180001b05ac0b001700360b0000003540037ab6c0124,0x5400b600000360002a000000003750034005f000001400015054000581a000000440224,0x170001bc0000dd8160000000000b6c000000000360c6c0000015c0000a8017c000424,0x170000000000ae400c03400028000000d034000000c030000000dc6e00000824,0x339d00000001a0680000016c0014000180000006af606400064180033024,0x5c11c8000ae80000000a82760037b0001306800a8000b00000001b06a79d800000000c4,0x23a06316b82db002f1cd81100000b8000002c0d82f70000006c1bd8359003600000144,0xb000004c179cc1b00000cd8150001505c1600378000179801505800000160466244,0x1706c18c80000026000000002e0b02db0631ab80000000000000b600000017b000444,0x57600000000000064000037aa801304400c8000000000032006a6006400003000000844,0x5b4006f6000000000150000006b200000000000c0375062f6d0375c801a0001044,0x6a00064000001700000c836006b5b00000002c00681bd831600000d02a0000000000248,0x35800000064190540000000c5819beb20b8016c02c080339c82e0b02e0b80000030448,0x17b6c1806adbd8000002fa0020000015b02f7ada16b0000000000671aceb20bec0848,0x31700000002d9b0320062e0d02d70034000000c0015a8000c001bd0377d837048,0x5817b8320b0000adb16000160580000018064000000005816b800005b2006c0608,0x12900000640004ad5000000000005400052a0002e0c02e00028090014b80000000a08,0x5a80802e00000000200802e0c0240b0000b80170001706400b034000000002c0802f208,0x256002f000017002e0b001700000002e005c0000317de01506017002a004814802cc08,0x5c0006400b5ae00000000000003400001800000b5a56002e00000090014b00160481408,0x20005c1606000a001605800800000000006000b800005c0005ac0b58000001b0001808,0x6400d6417b66c0b5b6005800adf40bec0006400002f78000005c1a000000036005800b0,0x1605f2000320002c0de000c681a0001705f600000005c00c800005aa00001886ae130,0x5c0004016062a0060190640000000000160001905c0004000c02e00035806c00d800230,0x80000a800000000002e08000000300a82f7c82000031a06c00c8000c00000032430,0xbd81900000b800000315062b8c580000000d000005400c62c000340c000830,0x337000000000000340c0360d80160000000000a83400580006b20002faa800006c1030,0x3200000000000dee608001a00300d801300000042d006400b0000000000480290,0x580000356ae0000021a06b6004c00060000000004012983400026006819de2000000490,0x2c000000000009cc120000000000b001a0001a0000000300c801b000180000005e6890,0x277c800000000002d30000096ec0c8019d00179000006000b82600035090,0x5c000430000000056f2002c00621804c000001b00012c80109001ad8000000000000310,0x2fb000000681a00000c0000002400000090000d801a00000b680000019002000026510]
theorem wz32_37 : verifiedTags (rows d60 32) z32.2.1 z32_37 := tile (by decide +kernel)
def z32_74 : List ℕ := [0x190000000000c03400481bd8000c800000000c82c004c1700016002e0d02600000910,0x90000d02589801706c16b8000000000000000000002c006660c8018000000581110,0x66c000017b8000b00000001600016000000000000000d58000001606e4000000a800610,0x9000000278002c00600000000b800090000002e0000000000000000bcc170580a10,0x5800056e000000000000000004e40b601300000042c0000000000000000c02c00001210,0x16002e000257000000000005c0004c13002d905c00002c00036000000000000000c10,0xb6400b580000012002c0000000001806413b000000012000000000004c000481410,0x6400000160600000016000008000000000ae000000009dc0000000b001600000a801810,0x5c00000190000000000000000000000000c0359002c00033bb680000200d8002a0,0x5a000680000000a000000000003200529105ae00400000000c00000581a0000005ee4a0,0x2d88035a000000021a0680006800b036006c140033406400002f8003598801900008a0,0x1600000b800000019ce40005eda002000035000000002e00000000010a0,0x17000160001ad8000b028000000002800031405e00003200001bc0000002000000320,0xc03200000000200000000501b0034006400003200000004400d474520,0x2e000000003000001900011be33900360000000001a80017a8016d8019050000000920,0x1bd800005c00000000001600000cdc110000000014042d0000000000088000c001120,0x2d10001705f20000000581600000c0000c0360a800000000a8016000008800006c0620,0x220002a0ae400000000000000000000110000000000002fa06c0005c00003770032a20,0x5800802e00000000000002e0c0000b02a005817040178640000018002c000000802f220,0x42e00001700000b001705c000000005ec000017d82c00000000000000008000c20,0x5e20b00000000006c00066c0a835500000b0000b0000002e00000005c00003400001420,0x1105c00002a0a033605800000000000000360060000000000000b5816000000441820,0x20000018003400000006c00000000441a00000b8000d82d99e760000000440000002c0,0x6c18000000001bc800080360b8000c80000001ac0000000100026005ae000300b8004c0,0x680000000000139826000000002f3b0000002e00000004000002e00035805c1600268c0,0x1700000c0015b0000b00000036005ec00461b0601705c000600000200dcc10c0,0x1700350c800005a6000000002e000000000000020004c0000000c02a000300beb0340,0xd80000031300000d026006400c8000003000001b064100000000000000180466540,0xb800006f4000000800000020005f200001806ac080017a801600000000000034940,0x34006c00000009cc0006c16ce00000377d80000001a002c00666000018d5e000001140,0x1105800b80000000005816000000000000018ae40000000a80160001500000a800640,0x22000000000000001500000066c0b82c00000000000000000000000260003770000a40,0x2d3040118000000000b001300200002d7864000000000000068000001240,0x10000000401100000000000001305ec000017062c006000000000000004c0c40,0x5e20b000000000002a0000000001504400b000000000b00008001900260000160001440,0x11000000000000000cda60058000000006016b800000000000000580000000ac41840]
theorem wz32_74 : verifiedTags (rows d60 32) z32.2.1 z32_74 := tile (by decide +kernel)
theorem p60_33 : Through 6 0 d60 33 := byTiles (v := z32) c3 rfl p60_32 (tileJoin (tileJoin wz32_0 wz32_37) wz32_74) (by decide +kernel) (by decide +kernel)
def z33 : Rec := (7168,[0x75df5d60628e31e148bd37478648bdef3e28b27765e9307db0d4b8bc56c,0x327b1c2df04e7b0aab3863c93bc7dcf65921eb73976b5f21d2b0f23556c,0x1158feadd55f813fd6112dde948c2964928485ba0c3a4c2fbfbb327356c,0x182040241fe3cc059e68828527dc587821b9dff7de956504161fb937d56c,0xa317529da0deb8282ea6b3e5b3884f52757978d6a503a040e3b38f5996c,0xceb065331602c3bc88027c06ea0004a8606cd23f1318510c3f01a30056c,0x31932b4c7f4ec0881fed78b15f69159024c1ac3c0e19b19a983dcf0e56c,0x4f3c9ae3387116eaaa2e9812cbd65fdd3d86e3535f2cd62868f65465d6c,0xcf82efec8e0fb2328299fed163ddfce759e13d48cc2cc79b472bf9c456c,0xc1e099bdc28547145b8027f0f9397256b1148b89ce79f2aed2fda8c856c,0xc8753fde22f822a6a2e21f4e1681813dce13ac126037ae8a2d86e93556c,0x14b85531a4b5d99961a81b41630a70d7486196a86fa5f7de243f3d52856c,0x72407c654e7e0cf7353803c5410be2874dd14de17f050bff223c990f56c,0xc4a908f8f9763d893c43d0a641e3ffb3e9126c7552f3df3c369681e056c,0xccc43c03d40092316be9685dc61050fe5299bd9ba85b58050e5693e456c,0xd629a64eda0d39a87f7c5de64aeab9e2e2a46d7f8d46431c67011c5b56c,0x4a9da5fd12202bc406b1d8228a51fa1b5001becfeba1ee3191af645d56c,0xd148e5ea3d89759401d1ecaebb2d82b0ebc37038f92352fe4326f66356c,0xcad65c55d105ef4a5e7a0301a0ac4e14eaa00bbce2718093836a81f956c,0x138ee92f0416b490c5ab374923c0d0a8fc9cedd2c62db181655f3efc156c,0x10ea9f14f7640d6b1ff93cdbd3eaf1f3254a24e7b772fc3587da7d1d56c,0xd6be2f36c0c7ddf91cea3e736c78d7f4f5da12970e0a94eff2e2bd8456c,0xbf13c7f846f9a84e479771b9722f874b12c1bbbe664a2efe1932ae8856c,0xb4fc768b4aced0f883c1a74672ec5f51f16925430ee6f7c818e18b9f96c,0xb5adfa9fa37eb2e6eb687b06ebaa9d9f6b1d4b9fdd9dac7b43b095056c,0x34dcb4d0100f27a6441c9b0427c55867e4984a71653ff2c02f7344ca56c,0x1667e9a26e314cd6820b4923603d618bd410ff1ac6fd47433d3d161f056c,0x6e83ddae13f776d92a0fbc66ace9f2e6c2102890d81071d1c13f8ad756c,0xea7f1c6432cfd9ff56a580dbd65e384b243903e071fcd0162e45669a56c,0xf3df3d0df184b8918c374b714d0f45b3d42d449a9991fcdf36dafbf856c,0x85f716b894984267d99554be6fe3a7233d66b7140ecb25b403c8122f96c,0xcc7e059b429c11d98be9765b1f7d574dca706eec044b9d6d8cb7539bd6c,0x115ee2cec2f6ce3d7bfc793bbc390614b5502a693879b85dcb421ed1856c,0xd683e2cfd1c7cda26fb0cf8592388c092bec528376522d64f2ab4c3856c,0xc8bbcd139e45cb7cd006fd6cbd2edb0e39d05ec876fa1ab8d85e215d56c,0x11886908c7304d21e196dc55b3da90025cda7d5bf87a95d8de54be99156c,0xcddf5cb8ebbf18f14a563461bca08ebc93f1824b95a14a4f81f4b8dd56c,0xed3b4551ca57cd94e335c9b4aa184fd171b374d36648a29b1cf3cc1c56c,0xfa97c3c8b3cdcf4b82aa2d921953689555a6e0cd2f58ffcd0fa3444556c,0xc3fb7bbf9296af9db04d41e9cf5bee0cf465e1cdae6316cefb47d78756c,0xa54fc860df911925dbbab44d8781e1240f1e9dbdf829f754d373336856c,0xb46e4fff7302c02e5fb29bdcd91da89bd8dbd6758aa86f02281c95e156c,0x170b790c5e475aca17c1a485a67e950f620d6e0e40be08e10b1d7186dd6c,0xcc614c44ddda1b38bf6425d932c3215c8b84ea8d73b2b046141fc3e996c,0xd70adea3d79230949dd625c20a32448b93e665e904f167fd444e69bc56c,0x2a07bfaa62294b844d6ca21b3da55ddd5ebc0b7f69776a1261309a3656c,0x92ffe9fcfd71687f92a52b5a5b8bfd2958ceeedaf41299f77e4b4a3056c,0x10c430adb5ce62346592b015408a1e302637b37301f68e714a0d61ea56c,0xe295a4565294d5514fb457f7206e6286a811da2ebf3af63a10ef9f8156c,0x556ab9951219f47c15bf1c7d30ed3180a36520a89528f9326ecb249f56c,0xd6328b975bb95a56e56013fae0e83376c2b015d0bacddbab7318839856c,0xda51fe107ecdca0e8344aaf165136d80fe972ee25cb25316849afd5f56c,0xf4852d0a35a56dd1474f8bac45bb1404214231fc466d83c423ca529756c,0x166f50619a833fab71463b559b921b56661a25e2d51eb744a16d38af956c,0xcf0d7decf24a41a255873cd1c745371d0a884a063a10f2aabfbddf7a96c,0x92c0e51d06df308874f74b09d349be63daba3d7b39a1a6ad8fa0c06d56c,0xc3911741102c75e27e935f45de5feeed8bf7e0bf901265e2b8566f7d56c,0xe4ecf3863c24523860e4144e98cf3caf054e4ad1e5de771f79c9b84056c,0x928689d4646e034172f1537ef6eb6c33b5c19d3083f76e406b4b6ed656c,0x940e9da895ccc75595ee46d9233f9d9e17c01c7d00363100c8587ec156c,0x7dd787d6b1fdb1eb42a5fe25b9f7e2ae2b4eb0cbc6959d897fa71b62d6c,0x92e52da12e526753d0f10a5e1c22da9a228d1c2d4df11bb2507ac68956c,0xfaa5bd19ffb5fb0351815a4b647f02857baa4013051f9dcb1e401d8656c,0xd7d443ada32c76c7855eb1dc048a3a505418a214b80e81e54831fdb556c,0x92cab6ab522bd5ae5da4717a5c602246d434d1f95eb10a54f6dce4b756c,0x1747c88195cdc0a3f3347ce3f6142e8f2f8d498926c824eed9c2d343296c,0xcc48cb7b7e2792dc6d0b48b777ff5d803e8e62b4be3a03edd5678a0856c,0x925793ef81861ce31910f9c2a2eb1a47212cfbadcef0a9476ed7d58556c,0x534627710cddc31cc9a4253638a5bec8d745b1471130d504c9e2911e56c,0xc9a95c78ee0639855227458e5a6c3f48e2fec2e6ff5c04c305c0240f56c,0x8fdb18c5fdda281b09de42890481cd9d2a4c00325d5e5812aab4d83256c,0xda7bafc5e75ba0d91f0e8d5c4bcf77ab6a0d711e550a25c57afb874556c,0x4f8a9502450c42f2b60ec9c1a89b6c33284877e3933be19c3838a7d596c,0xdabf4e23e076946e122b64fdcf138599f3ec315e9439342130e41f4056c,0x8604444f0ad8b63763b5c26c49b02e876c12c96208e7c7066caf6e3c56c,0x73640935961c2cb48c4f5159c293eda190b545646b5d94e987ed039856c,0x8fea934c48de442b604d7710042fa2aa589042d4657152bafdc9204f56c,0x1462dae0d36afaab27c9f9f794facb49a450f3a050cf61c7ee1431bb56c,0x4fa113829e3ceb1b06a029fd2f3499684a5bd2c3608ead8f842fd44f96c,0xb46dacb41af05e020a17cfaa6dad457295564a958cfc1aa7f30cd19c56c,0x96754d4d0fabf7fff17c94272be03a8099dd97ccb3db95360fc10a6556c,0x6de34623e557f697c22bcdc2271277078c18f7d3a325e729f3dde1c456c,0x1bccafb010a33f66c9fc63816a2d8bb11521ad7d6280fc4870a96d2856c,0x1186913278c0b2598fe910e1d694c71d5620ca1a775ff0d07e023c5e556c,0xda4cc5571fc8e642e5d6ae6260ff576ce413dfb086084a69962d85cc56c,0xc656812b807649ad2fd3c49e806b785ba55f2e69a7c3ffa4929d540456c,0x52ddd48d50a37af18400d4f26e5af39a23bf6874f0a089178aca35f356c,0xdd3187b2cc745a28a6395d7d943fe2c8a57c0ed5553aa5e28b41717856c,0xc58ef2f54cc8af878b483c426e5b8de52045b235dfe9d72c7888679456c],[0x19dde687d706ebcf985776115034bc95c1a5e1fcee1831baf73a14708c,0x66fd1a0210276da1fe2379b331b41b8bfceca8899bfc53a173afdf56c,0x258871415d8acfdd19529983a1c8815763e4e8483f00448eb5e35de56c,0xaa16c2bcb05c08e6c3515bde6591acae5385dadf056b15f43105b408c])
def z33_0 : List ℕ := [0xc8300c831b9d81b0033900000d0000000000001300019002b9ce0009e320b60180500005b400034000000d801805f600028481,0x13b036005000c5c0000000000000680005a96060000641ac640000000058009800005c1805b40c00000641b06019002c000000053570000881,0xa526005b600034000013b6e8000000b5c00de73700017d000006340000000031b0000006400a6b40a6800d4f1b0640006416002e00001081,0xc501bc80000000005ac000280ce400052800000005ef9d001400000c02a0d8019b8000b8000002c0000190030000017b0016b82e00000501,0x340002f600019003000034005c00c5c00003570030000360be80000000000179dc0005817000180037700000a00180026005c00ce6e901,0x340003600000006b00beefac8319bd8000001900000d8000c8000c8000d00199800006297b030005000c00000000005ee000000c00160031101,0x4c000001b00000064000000000000003370640000280bec0006f1705c000640006800c0340c00130033bc0000002c000017c800601,0xa0260d035b00354b82c00001a0033bd8360b8318a680006014c801300019062e000280c60009800000000002e00680006c00b000005a8a01,0x6000be6c0c82c00001b98000002e00001b00000002600033300300000000001998017a835700019a0360002d90001806660be2d8c5ed201,0xb8016002c0000000000005700a8000b02a00580005a7705800000000001405816002f5a82c0a001900000d4ec005c00058139801605c0c01,0x19b0300d52f6adc0000000000000001700016b0016a000000360b4c130580000000000000001405c16d02c005417002c006c00b5000b02f401,0x2c00581804c0000000a580005800b6e800526005c00b0000b0000002d6dd40005ec0b58160000000015ad819b0000b0000b54000001b0001801,0x3200000006000c8300c83000001b00339d80000001a0000090000002db00359d600000000b6000b0000c8340d8000048000000005f400032482,0xb000000000062a00000000011d00000001694811000000640000332bd800c80000000000000c00000000000019002d2002200001706b4882,0x3600035800340b6c0088000b5f1706417d6017d00178e81905c000031bcca400000005800068120031b00016d0016d82e00001082,0x1bc8000002520023205c0000000000000600000340d0000000000601b00000c000000000002c00001904b0000340b0236b82f10600502,0x5c00002f6000000031906b408dc0005c0000357c030000000be81ba80000000000240000179672006f7200017000180000005e20c82e902,0x34000000dec0005b00b801a0031b00018002399024000011002f2c8000000190000088000b000000300b830000000b82e000019002560031102,0x5800bdc000000005e2006e518800000000900170000000000b82d2000008dc000664000336c4400003200001bd80000034000237c800602,0x340b82c00000000320c8000000000680096c00c800000019060000036006000002f70000006b0006b40cef00000000600a02,0x1b06016002c0b8012c44000000000000002db8c811058190032000300a800006c0000000a801790319b036004ad90481600000be00005c1202,0x17002e0002c000220064008d70000018b000088240a8017058120580000000000168caf5a82c000019b0000002c0b8000058000025605c0c02]
theorem wz33_0 : verifiedTags (rows d60 33) z33.2.1 z33_0 := tile (by decide +kernel)
def z33_22 : List ℕ := [0xb0300002f6a8000002a0a8000056c000016b0000002c0b8016002e005a2000017002c08d80000000d5c0005400002d206c1500000002f402,0x902d800015900000000000240b6c16b8000002c006c00002c004416056b6bdec00001605ee0044150001900000b5800b54000001b0001802,0x16ad76006ab50581705400bdafb002b8c02f7c032005816b837a06815adad5b835605c1b0034005740ad817bd700b82d5b681700000c80004c,0x1ab800005ae0b6016a02c0002c005c0006c1405c1600000b0320a02c0052a006c1705c000681b05819b03000580006800b640000240a68008c,0x32000000c800000360a00000001bc000005800a001695c1800000002a005c0005f56d5e40a001806417002e00000006c12de000a5f410c,0x19b00000501600017cec18a0000066d90500000240c8317b82d8c02c0d8000b02800480006c00a02800001200018d83390640005000d80020c,0x6c00a800005400b80000000000000000000000000000a00000031400000002e0d0000dd2f7900170000000000a001600360c8000000040c,0x630000000000120680005e80b80000001800000002c00000006c1a0641b0000006b20c8000b6ad4000000480004b0000016c0000000080c,0x2e00001900019c024005f00c0000c6000002a0b801800000064000500000000000000000000015000000001a0000000000cdc0005e97002900c,0x36005f35b0015c80160581500000ad8000001a05ad7b0018ddea0002db056b9c0000d8000062a000019b0000d0000c5f1800016b6ae0de00034,0x160000006ee0002a00000000000068000000000240b02600001206000a801806ef700000ad80006c00d6c000580005e6000300b00190000094,0x601704ec005800c837705a400001ab030004b00b580000013b58120580000000002c0d581bd037bb80009000006e7905f59000000000114,0x359b000000000b800000000be40000000002f606c00000170001a0681600340b4c000680000019b681605a5a00240b4f320600005b6005ac214,0xa800000013000000001705c1600000c8019d800006320d8300b0015003600580006417000000000000019003760036000000c000414,0x30006400a800005f20b5c00002d9003200000000000a800006e600001b064190001b0000000000000000000000000d0320c8000a800814,0xc80190000000000b02c0c02e00000000000000000034000000b80009e80000000000000033506000002e000000068000581305c170001014,0x1a0600006ae0000000001600016c82c005800de2c0a58000000000019a50000033700015a8000c800005f1a00000000000000000016b4400a4,0x16c800005f600000005c17b82f105b200031b88011d0000b001a00360a036000320b001bddc0006b00d801b000170001b00000cd00005f4124,0xb4400b828005800058000000005c000028000000000000581b00000dd81600280880000000005e800000006c16a5b20de2c00001b002e224,0x2e0a000000000002c000000d83370000005ee00000006b60a000006817000000000006a800001700000000000001906000cdc00067200000424,0x500000000000000000000000b80178e00000000002c000320b0014002358e400067200000005000003400576000017d001b000110000824,0x32000000c0019c0220c8000000000001900000bc4180440000014bd32000000002e00001800335b600000018c0000000190022000220b801024]
theorem wz33_22 : verifiedTags (rows d60 33) z33.2.1 z33_22 := tile (by decide +kernel)
def z33_44 : List ℕ := [0x1a000179800000000000000034000000000178d8000000005c000001300000dd8168e8000681a00015000190580000019c826000220b0300c4,0x1705800d5c0000016d82379801906c1900000d000006e60c832005ac006000b82c0b02c0d02e0044190000004c16068000000006c1a05c0144,0x1600356000000023a00000cd418b0000003400001705b4000000002b6b0016c03600001b0023500000b000004c0005c16c83760026244,0x627a00000d82c00001600017b0016064190001100000b60000000000000980000000006400068170000000019ce0000030000000dc40444,0x30006400a8000c8000000160000088018b00000001b00019002600662004c000000000016002c00035a00000002f70000000000a800844,0x19000000000000000c4c0005c0000000046f8003400000000320000000680000018d800006000000000000000300c581305c170001044,0x318c832000000c8013c800005800b001900220000000001b000000000000000000000000000000b0220a5800000000031600000064000000484,0x31b003200000006800b82e0000170000000011000110001a000000580000000c800005000002c000013902600000000320050000000884,0x640000000000000001204c0000000b5c000000004400c0000be80000000c800000240000009e80000240c035aa000000016000000001084,0x18000000029a00000002c006800c8000000140000000000000000030000000d801900000000000000000000c80000600000016000000026504,0xc000000000a80000001300000bdf0005ef8b000005c00000000681aa80000000000257000160000000000000000000000000c02310000904,0x24000000002200000006aa00025800000000000000000014000008800000000002200000005c00000000580000016d801104,0x5c0000000b02e0c800000000d83600600000000b00000000005a40c000000000a680006800003760000000220c000604,0x2e000300d680000320002c0000000000000000b001ba00000000088000000008e6e0000170000000000003400000006800c8300000000000a04,0x130600000019cec000000000238000000000088011002600032000018a8000000190001b0500000019b0018000000000000000980000001204,0x5a20000000000000000b00008da4005a6000000000000000000000880000000000019b0240000000000000000000160000c04,0x17d0000000160000000016002c00000000000a000005c00b00000580004c0000000000000000000000956600000000000050000001404,0x16000000029500000000160580000000000140000000000b0000002c0002a00000000000002e00000005800000160000000000000000467804,0x1905b1700016a82a0b82c005c0006016d5aa0b030006ed906000b581ad8000cdec00001605817be2c0b0360002c0c5ee0c6c00b42a0002e0c8,0x200b6c00d66c005ac00000000017b000004018b801800000002f606ec0002e006c00b8018adada06416b8000000160001bde00080200b000148,0x217d031a802e0bc00005b000031005ac0b5c160021bd5b40d00000641805abb00317b5b00064190000005c19d00170000005ac005a1605ac248,0xc000006c1600360bec0000000002e0b030006419c800005416002f8aec00c8000000000001b000000581a00300c60000000448]
theorem wz33_44 : verifiedTags (rows d60 33) z33.2.1 z33_44 := tile (by decide +kernel)
def z33_66 : List ℕ := [0xd80000001905400d801aa8016c66000001900000800000680000300000000001ad56d080015b5c0000300800000001600000b8000d430848,0x2e000000ad700b000005c15003400036006c00d6000c832005800c001b0000006000c0000002b6c000000340002f506017b800000360ae35048,0x3200001900320900000030000000002800020000000b0000900000501b0001900340c8320002e00001505a00c600004800d832005c000028488,0x318b0360cd000c5e40000000000000000040000000006400a669a00019a0000000000000000354002800001b9001ad02c000000000170034888,0x28000000b000000337d00170580000000002f80032004a55000000000000252003000000000360d80190433088,0x1a0000000280000120000005e80064000680006000b001906800000000641b000000000000000b82c00000004a40a00000000006c000036508,0x1805c00002f600000003000000000360d0000c001700300c83600001ba5000002800024000017900000001205c00c03200000005c00c800908,0xc03600001a00014bec0006b0000018000000000000000a0300000000001900320000000001600000c000080000be0000035a002560001108,0x95c0000000002e00036000000060000436000337064000000006c000000005c00002400680000315c000080000c00000000000017cc00608,0xd000000000b8000c00180001b00200b8318003609030005000000170000000000d00000001706800003000000006f0000000c028a08,0x5c0000332000000000000000c800000000000000000000300ad36006c0000360c035790000003400480004b600680006000d5c1208,0x571000018b02b70000000017000000000000000b00160480000000000000024000000b8000000000025605c0c08,0x19b0317d52f605c0000000a8016000000000000000002c000376000000000000297000000024005e8005c0090000002c006c00000000001408,0x28000000a001600000000000000005c000000000000a02c0d82a0bdc000001605c0000000ad800058160580000012000000001808,0x180001605b3600000aef76a82d6b64000001bb800006800c037bbeed6adeb600360b5ad9002e00581b062e08037ab0360058000001605c00b0,0x218c031780000c434000000ddb2000217b02a0b6e0005ef7b5ac00000005aa00001705c17a801600015d034005800000160032000337c400130,0x21abd80000360adb20d0018b5c18b02f6c0337b5b76b82c000000d82c0000170640000010b0000d800005a170681606c17b02e005c00b000230,0x2e000360c64180000000320d6000002a00540000018d6c16a8000d0360d800006c1b0001805f40d036000300b000000000c8000dc300a834430,0x33906819adea006ac0b560006c000540000000d0320d83400000000000b0360d8019000000640006f56d8018c541b0600006760d000006c0830,0x15000000000006417002c00000004320dc000ce8190641506000058170035ab580000320d0000c80000001600000d83400001b864000001030,0x6b3980000003000680004c00d80000001ad800000000040130026000359000009e01006000980000000000000d000000012d5f600000490,0xb640000018000000001200000000000400094800be4000000000012003200032000000000000000005c00c001904c1206417803170032890]
theorem wz33_66 : verifiedTags (rows d60 33) z33.2.1 z33_66 := tile (by decide +kernel)
def z33_88 : List ℕ := [0x1b00000d000000000b00170000005f0000337000170000000000000000581b00240064000034000000d030000000d6360067400681090,0x581305c19c8300000180641800356c80000001a0001bd80000000000000000000630005f0004c00b8000000000626510,0x5c00002e00000000000000000000005c00000170000000018bcc00000000032098240000170600006c0000000c63200000005e00002e910,0x340003409ec00003000000000000003580000090000d800004312002600001900000be010002c00640006400800000001b00000000160037110,0x5c000035906c0000360002400000004000903370640000000bec120000000000d8240003200034000000802f8c000000017800170000610,0x2e00000005c000640000000c600000000d800000000000000031800000003790000000000d624000000000180030000000ce41a002000600a10,0x640000017000000000000000000000481b0026000013003000000006e0098000aec1700000b000000019d8000d8000000000001210,0xb80000000005800a80170000005818000170000000277000120580000000b020000000a800000000b0016d00000000005813000160000c10,0x19b0300002e0a8016000000001605400c0000000000001800000000000000000017002d30000000016d001705400000120000000000002f410,0x800150001305816002400001600000002c006c00b02c00001605400000000580000000d80000020005a56b000000000000000027810,0x320067200000004000000000580006b2088000d440000011040000501b000180000006320b00000523a05b400000000000000000001906804a0,0xb0360c0000c0000000000001100000002200020000000a0016d5f200580000000000188d34000280a001b06759d80000023700000b8348a0,0xa5000c836000340d000006c1000200b030000000d0000002800000000000880160000000000a02c0000000031b00000d6000d82e0a4010a0,0x1a050180000000014a46c0a00000641a00294003000000006c14a000000000b8019003400000006400be4000030000357b0220002e00000520,0x2fa0000000000d02390000000000064000440000360b801bad00000280b8000000170600006c00c800000338b801900000002e920,0x36006c000680006e200000000318880180000000000a40000001a06000000008e280b0000052380000000000bdc000000004000a001120,0xb0000b8000a0000a6c110020000000068000000000018b80000001a003000641906f2000000000000001b0000000017058000400620,0xa00000000006f40002c0002200572000000bc418de819b801405000b000000000002800000000000a0000003000034000000b40180000a20,0x2c00022006400000000001b0000000000de00000000ad0000021600000ad35700000b00000001800018000000001105c1220,0x3770001600000a0017a801700000a8018b0000000000000005800000000000005a0088000a8000a0000b000000000bdc00002e00000005c0c20,0xb4417002e0000160600000000000170000000216002c0003600000005a20c029700000000000028000000000000000000000b0000b02f420,0x15040000000005800000000001400000b00160000000000d801600000b000005c000001505800b000000000b00000001b0001820]
theorem wz33_88 : verifiedTags (rows d60 33) z33.2.1 z33_88 := tile (by decide +kernel)
def z33_110 : List ℕ := [0x198000004000000009801b0000088200d46c0044000000000260c8019063200001000000b000005b400001a002600640005f6000004c0,0x5c0000340a82c00000000000d8016003200001a0632000018980000001800000c00000640000279dcc16000178001700008c0,0x318b82600032006000ae800000178820005c000601700017d0000000000000000000002e0067600034000013d4c0000000063200000000010c0,0x1ad83400000000000002c000220b8000000000000000340d0000000000640000320c001700000002d8000190000004e77b0000b80000440540,0xd441a00016000000440004f408801a05c0000357000000000000300a82c004c0006c0000000063000030000000000000026005c00002e940,0x180000000000000000001a0001b00000880190000005c0006f18ce6600001998000000100000000000c0000c8000002e0b8000040000031140,0x1300000000000032005f600023888200000000001700000000008c400003600001a0001706816c4740c0000000000580006417800170000640,0x2e000260b831900000002d8c6400002fb00200044180000000300c8013c8019062e000000d000005f170000000018c835600000040000600a40,0x6400002c00000098360000000676000000003600001800015a801706400000000000000000b0360b82d90000000260b800005c1240,0x17000009801700237000170540005800000000000000017058000581500000b0000000000000000000b0000d4ec000000058130000005c0c40,0x30000016adc008800000000002c0c0340b000000000b8000b0013002200000005ec00000000016000170027700000000000001ab02f440,0x580080000040000000000000b6c160000005c00b6c16000000000005416002d8b0300000000440005819058000001ab0000002a00001840,0xb80000580000000a80000001000000000170000000260058000000005c0005816002f50000005800000000000005c000000000000a000c80,0x30000016002a000000a82c0000170580000016000000001600000a00000000005c008d8140000005c00000000000000000b00000001480,0x900130000000000b028000000002c0b000000000002c0002a00000000000002e000015002000000000260b0012000000001880,0x982c005800000000000005800002a00000000000002e000000000140000000000a82c0a00000000000000000000580000000a000d00,0x2000440000000a8000000000000000000c0000b0000000000000004c00a000004c1705c00058000000000017000170000000000002000001500,0x1804c0000000a0000a0000000000000000000b02f600000a0000002a0b800000000000000000000000002400026000000000000441900,0x160000000017000000000000018000000580005800000000000000000000168800000019a00000000000000000000000098000002ce00,0x20000300000000000000018000000540000016b020000000b8000000000580000000000000024005c0000000000000000000000002000581600,0x958000000000000a5800a0000b0000050000000000000002c0046c0000000000005800000000001500000b000005800002c0058000001a00]
theorem wz33_110 : verifiedTags (rows d60 33) z33.2.1 z33_110 := tile (by decide +kernel)
theorem p60_34 : Through 6 0 d60 34 := byTiles (v := z33) c3 rfl p60_33 (tileJoin (tileJoin (tileJoin (tileJoin (tileJoin wz33_0 wz33_22) wz33_44) wz33_66) wz33_88) wz33_110) (by decide +kernel) (by decide +kernel)
theorem p60 : Covers 6 0 d60 := verified [(5576,[],[]),(7624,[],[]),(7624,[],[]),(3528,[],[]),(3528,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(5064,[],[]),(5064,[],[]),(968,[],[]),(968,[],[]),(968,[],[]),(968,[],[]),(968,[],[]),(4040,[],[]),(3528,[],[]),(1480,[],[]),(1480,[],[]),(5064,[],[]),(968,[],[]),(968,[],[]),(2504,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(4936,[],[]),(4936,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(4936,[],[]),(6984,[],[]),(2888,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(6984,[],[]),(6984,[],[]),(2888,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(4936,[],[]),(840,[],[]),(840,[],[]),(2376,[],[]),(2376,[],[]),(4424,[],[]),(4424,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(5320,[],[]),(2248,[],[]),(4296,[],[]),(4296,[],[]),(4680,[],[]),(3528,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(2504,[],[]),(4424,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(4296,[],[]),(4680,[],[]),(5160,[],[]),(5160,[],[]),(5160,[],[]),(3112,[],[]),(3112,[],[]),(7208,[],[]),(5160,[],[]),(7208,[],[]),(5160,[],[]),(1064,[],[]),(3112,[],[]),(7208,[],[]),(5160,[],[]),(1064,[],[]),(552,[],[]),(552,[],[]),(552,[],[]),(5160,[],[]),(5160,[],[]),(3112,[],[]),(2088,[],[])] c3 rfl (by decide) p60_34 (by decide +kernel)
theorem p61_3 : Through 6 1 d61 3 := verified [(0,[0xbdf451c44ab875ddaf5918752bd3ddb4f982b63f767da559734ca56c,0x35764b4ec987a1a7774effcef755b7c02b999f08a35d04807c830e56c,0x39082c58713575327d1de27e3d76f4bee2724c4c2a2fbac847573e56c,0xc160dd4589bee790e75095d3a68b4399b26cbfe7a971ed51108da56c,0xd0a02e8a042e95a448c0fb8bf3a5eff93ba46d920eb98492e242356c],[]),(0,[0x221582c13736a106b463287ca4191be40a3328179e585e47935a5c16c,0x2a9a539624629e927e9e9c98fce3504839f24c87d0925e2f55a33f56c,0x113c79ab2b3d5c717e88d2b4047d9f9d41eae6605280f1c2b683b456c,0x12265038ffc142169db881a40e8ddea1a7a465591cb93e75a57d0356c,0xc7763c647bf2636ca81608399236872adeec58d29b4cf372faad1d6c],[]),(0,[0x2098031f15bc1db36029570e8b52b506a92d6e19bae37e97cf59b856c,0x1dc16e702bdf6694bcbe3f3505704893c683c9c3c822217d1c614a56c,0x183dc07fa413f1a16ff9504ab12901be60cee47306b74462c1828d56c,0x29ab86c971d6fb3dafb04d1312743ac20c0e3a8e913a47249749f896c,0x2e7292f248ccba31718aea5c80e3429e075d5979c6c64f04b662ec56c],[])] c3 rfl (by decide) (before _ _ _) (by decide +kernel)
theorem p61_27 : Through 6 1 d61 27 := verified [(0,[0x2e0537d845f9a0675e0f566bd60fb40213b5121025093c32979ace96c,0x3131118f0d152e7ec495978d7aa850a727ee4376028e0d01ff712696c,0x130f16bf4f7bca9a5e7448a137c88504fd9cb5bfd1bd76831530c796c,0x280f2de9d01231f2c63b2871f1861f8ff00c346cb40e201a972ccc56c,0x1fc0656fae22e07009b219bbf0aa6baf5782540bccbe2c96a15c3056c],[]),(6088,[],[]),(6088,[],[]),(4040,[],[]),(6088,[],[]),(6088,[],[]),(8136,[],[]),(6088,[],[]),(1992,[],[]),(1992,[],[]),(1992,[],[]),(1992,[],[]),(7624,[],[]),(7624,[],[]),(7624,[],[]),(1480,[],[]),(4552,[],[]),(0,[0x9b10275cfe921a13498096ab5fcaef5d1949045e241b406cfa5fc56c,0x1b193ca449e0b3fcaccf04e5eecb53c132d662fd9958856d885f1396c,0x24626c37b962ba2cb4ace8d2e2e24e25d6db825247d41edbf6f3f156c,0x763b55da43b99d219428dd7d943da4b9d0dab90acde3b5816c45e56c,0x205d64f650fb7bccb7df445ec95947aee69efde69560a644ad987b56c,0x2e00e5e9ac7e2038a5c4c1521ba722b51effe11f6500173a4e5b9556c],[0x558a9d3f648e6b8bfdbb0d5082c0ddca8b0fafb1df5ef3d749a756c]),(6600,[],[]),(456,[],[]),(6600,[],[]),(4552,[],[]),(6600,[],[]),(4552,[],[])] c3 rfl (by decide) p61_3 (by decide +kernel)
theorem p61_28 : Through 6 1 d61 28 := verified [(0,[0x20587d4a3a57aba6500ad45f4803a57884cd980c5669dc9222809d56c,0x7770a8b081779a9ad166fa48b647ceae7f4918c0363e54400c25d56c,0x1fc7b3e16f9c58dd48fa1cfe3741a40f3b49e805c808b41d2cefef56c,0x2a7153325697419f17488258a1caf9cc4bd5f5e295a64309886e056c,0x1d4097e7d69f1c8b9979716064adf5f9d4d2af7b702ed65773165c56c,0x1e8513a6c7a40fd476da79d648a3340a61aa1800d63e60cb4eb25156c],[0x105ea127842428cb0943c75387b9fedba9789bc1782fd3908a7b56c])] c3 rfl (by decide) p61_27 (by decide +kernel)
theorem p61_29 : Through 6 1 d61 29 := verified [(0,[0x339e5f0ecec527845f0c1f388fcc6ce069f7cf8157e1f2d4d61a2556c,0x255d72511082254d84df86d572adcd89465284b8b67aa0ed09211856c,0x1f056ccc349e5c9654a70a90e6eb6d3470a3b925dd511cbaab274356c,0x36b282ad28b15f711ba1ae8f50d76f2d5132ce24a0c36464aebfb56c,0x172306554145850c7a0e1aa3e04b30dd3fa14ac3c9f62ce12a07ef56c,0x127a9f4bc2b2d454b40f5908b1a8789b9234438df96ea8731769356c],[0x102e88d53093a69cc0bbadda0b3bfbfcab57de22d5feb3810c5f56c,0x5df3d855b3480628b839d3faf5e88f68efce11858730f21d5efb56c,0xa040d598d79ae9b4e9c99d537cca2eb31e96c74a148d33f823f56c,0x582e1735662107c4b6b9a4e330e7bd3b3360d7b445fb86be07d756c,0x16ad96591b844c9a69f85a18b2fd2652985d0ca3d62112bf36e356c,0x1d6826f56a2466a6f0320fd9c0b17d91319536df3f5c2d8a690f56c,0x216225b442a4cbb485ff74a1d5cd13cabcf27ff5fdff29353dab56c,0x571a08d13b39bb5f47d69ce5c4d4e167c871741b8ba4ae1d3aff56c,0x2be245e0a7966a4c5e619ec1a7f7124cffc4dd64d93f5883d98356c,0x2199460865e7ad55576ac3ce09c668a01abf6e16fc071f9d90c756c])] c3 rfl (by decide) p61_28 (by decide +kernel)
theorem p61_30 : Through 6 1 d61 30 := verified [(0,[0x2d99ba8c26fdd62a7b786a0f3e6f3a73ff5d071ba09f9b75304ad456c,0x21fc358b216048fc01a9c9ea6c5203e4f4ddfd47240cebde019d1056c,0x17168d87e14e1d3031f6b3f8e72516344b32f33d19533b7a24a24396c,0x1fb5c8a6aa1bf102914f726f705d4718c921de1bdbcd3a5776740556c,0x1d3e426099787a084a3e09b0f6c2576c797c7aae48e844f0f99e656c,0xebd18cda3333cae663b7c5bdf45c66d3ce51b360e241ee0220db956c,0x2cf6504299797d767b29d9907bb68396582e6e40f3358b11536a8d56c,0x208927bd97ccf006db07052cd06f856621d0e4c656d1d2edbe43e456c],[0x633c72c82afb445c85d1c00a7738e911282cfad586944c7b9b2b56c,0x3f190975e82cafb65bf1dfd0046e47568ff4e4e30ca8ee7646d756c,0x23e5c6ad8f1b242a7cd328bfd83dd3bf48cc367bb9f5c5ecbf7756c,0x5f205220ffb08db2434b1938a13fa2f5ce0897e90e777dc21abf56c])] c3 rfl (by decide) p61_29 (by decide +kernel)
theorem p61_32 : Through 6 1 d61 32 := verified [(0,[0x23ec9f1750686b50fff588f947b04cadfb9ee2c10fb487a2bb1b3056c,0x162ee170b18d8dab1e1e1d4155f4547420a5aab96e2f8a71f0ea796c,0x1377a542ee6b0c5e09a6e4db74186b43bd77c73a2a75f06d7e9a4556c,0xa49c56f6e22308279e33da0b863b079565bc009706bfc95c701156c,0xa0594c9f06623839a546c6246d97b0d6083b0ca7af851de0f58a56c],[0x28cf2223e975bc18f04db44401c308a3288c2396761f794c483f56c]),(0,[0x1850ce1db1baf1d6fc500cffbd3694994c9856dab254ea4dc62a6996c,0x1fb3ce37dd47199e548b011bf9178b7416c0906137ede53ff1561f56c,0x1ed2004b09cb0b33803c7180e2096defae3901f4ef5bb1a7d0802556c,0x1fdfedb7c32e3ec7cea3b60b1285365e952bae8ac5a6af3bec6c3856c,0x19af1b8818281cdc1eef57ef0f7a17b0352c122731026ff87725fe96c,0x2917541e46b32dde3563d4f787adcd91c1e0de04228d28cea8581856c],[0x2988115816e9a8dd3581bcae463f89fc0f06c3c974f138c2951356c,0x1ce227f93b47752a275d89fbd08846a761ebd6b34276f95b85fb56c,0x32dd877494f3cf4885ad327825c52385f060db24a28973f33caf56c,0x5ba867d5b2d9c9971c0c94bcff61f89b872c78f83b43a0a48e7b56c])] c3 rfl (by decide) p61_30 (by decide +kernel)
theorem p61_43 : Through 6 1 d61 43 := verified [(0,[0x303d8226f6314250502a1d0d4d33ef3e9e2b35040dec81e39f6ec56c,0x1d15e4e332c869d62892d5ee2d30e004a947b7c72a4b5944ee01ca96c,0x2442b7140319a022a9a12d96ccc52f8fc763e42a43ef03b3091d2d56c,0x11173c5bafd370cf352febfd1704d9c08c763447569323945557e856c,0x20570b11a3798cdc656c9efc615ad48fb97315ea6428d6c206494456c,0xcab2e5db83d6fb75fc569f498929f9a820b7f01508771e9ed902856c],[0x646bc1f236a48c73bc16a370b88d34a03900ead85ce4a80c905b56c]),(0,[0x182f266ef13367045c2470f6bf01ddc06d8c9c033c47427f518c1856c,0x1baae7b4fe0ec985a623f28b126210a734e1c6dd3de5f0e73730456c,0x15ffc21822cea9b59a83ee16893ab316d9011a0a6404b0b51a89bc56c,0x1ed08fed5d9d6c74cf1c7bc86c668f33ae1fc823dbba9d020d14056c],[]),(5576,[],[]),(7624,[],[]),(7624,[],[]),(3528,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(968,[],[])] c3 rfl (by decide) p61_32 (by decide +kernel)
theorem p61_44 : Through 6 1 d61 44 := verified [(0,[0x50610bdec747617cd3736b1290de014e2b30101fd740aa360457456c,0x1130ab4d99480fdd66757ec9efa72c2c617f43fb446c5aeaf59e1856c,0x1443ff9abe013a39c141e6119234bef1790fcf6f54f8d7e39a332556c,0x2154654fdc9d358f3de2b25ab72ecc38e960dccc7e82b41b53eddf56c,0x2426df47ab797345834a0656883a10a4dd92aa3ce19a25805c4d2c56c,0x2988ae5030a3d070ced55f4ecc1abd94fe7ca7e9702bd200fd68fd56c],[0x4e5f42e6ff49c1245b06f9deea00773e5dfe21c4c85e0f0690a756c])] c3 rfl (by decide) p61_43 (by decide +kernel)
theorem p61_45 : Through 6 1 d61 45 := verified [(0,[0x15e896c35b88d0e72f5eef175be12dfd3f96e4cc7e0e81280cd20656c,0x23841cc17afed173835b5b03a9c763583806f9d2451d971fb7ebb756c,0x83633606dfc7dc8d361031e3288ecd0b4eca30383e59eec4f47c56c,0x32e3264b376279a9cf47c908090fcd188da3862e85122cca0a64bf56c,0x16ad6c1c13482591b917fde148c7ca8de64ce0eb9b7a9e111d510156c,0x2146560cfc88f869295795bcf3b8504db742309681c808c60f7ad756c,0x10ff547f9715d7f49faa6631800a2402567d9aa8479e09bb6fb4d56c],[0x29564782049e6b43a90871282dfb5394304ec8026dbbc268c9db56c,0x40bf58195c7187b21d237f6188b2e19d08e5d2fd089d1c316b5b56c,0x47459070a0bd8f22782604699d634d2faddaa3774de19a40e67b56c,0x2d4e9479183b393dfe1e04dc5f59804f9dedf7726f0f1f65ed3756c])] c3 rfl (by decide) p61_44 (by decide +kernel)
theorem p61_46 : Through 6 1 d61 46 := verified [(0,[0x244e48bffafef213560b4b61c5912da26e31494d2103628e0e155b56c,0x297a03c8c981f33e4d090ec297da0435da661bcd90bee506acf6bc56c,0x30ca82db90862d9de34a4081ecc57117f3b7b096c9765966de58a956c,0x312d1dca9a1994b60f7c2bc691f36a65c5271676a1d7fb980bde8f56c,0xcb5621859bf0bc5073b3d35f6a3e12f95b596b77ced502ba379ef56c,0x2037ea7c022e774555a9eeef1363d0f8808c7f322a2453fb27abe056c,0x29311af06dc55e876da82cc4c4e30f1a1684e0ab3b5d0d1b83ecea56c,0x22b3a470266f0b2c252725b34c4b84fdf2b3db181cbcfe49a8bb5c56c],[0xa4e90c7fc57a58cc826c0b2d15530dbbcc76cc05bc0e202e50b56c,0x264844b1b218ff1c961a8bf38643b65821afaf010a71b6af46b756c,0x2321ed31f328155a46df8207fb7c494c317c9460eb142e591ddf56c,0x58cc47e8a67539132f166cdfecf60262fc298f6b7e2d7d0e0b1b56c])] c3 rfl (by decide) p61_45 (by decide +kernel)
theorem p61_47 : Through 6 1 d61 47 := verified [(0,[0xb9b84f79c6c2caf94a8afce9352aa68b3ced37e5d4b7960ea9e056c,0x1d8dae86c0a3b18a514e3fa569f80d5f09181bbbe6ff760baeaa4c56c,0x281c9edfcf4f9f457376e40c9fe629f949a0b7fd159932709edd656c,0x1ffb2f8a27405491f6d7635d0beae9784ea95d27d99ba2d2a3f5a456c,0x29316a00d6022424db3f643f68972941d5320f0866380fd7bda7ff56c,0x6a585e12a66da614315105d806f9768a43537b1ff8f502bde262f56c,0x920832f77f902f55d85ae2d4a0a8a19ee96e984bfaffc222f025156c],[0x4afb349aafca28482b92f844877aa90ee89aaa1736d53dd71cdb56c])] c3 rfl (by decide) p61_46 (by decide +kernel)
theorem p61_48 : Through 6 1 d61 48 := verified [(0,[0x201cb06325d180c57d11b663d6d431e1472853ac62259c7a50473656c,0x184d8e7f55e8d60a2fcd2af3a4cbce241e434ca08628d5f838a30956c,0xcb57ceebbd2e60914229d5999841036d7d311616dcd7b2169cf7956c,0x2287a194caecc66f9a4bafad9dec97ef88dee46c9e64e6ab13724f56c,0xcdb50ea44c0f69c67e72628d5ec2f60beabc476b3ec5a03a867ce56c,0x244601133df9b5bb9eed7838c50b9a9845a8c8748314062895d8cf56c,0x2896f3e56f2c374930ae281196837cdae6764c64a1bf38291e1f956c,0x210d6f1cca8241e489582464b45469b722a3b3b183deb40caf464356c],[0x567b6624cff859e45b4050c9998c52377344817d926b4acab3ab56c,0x12239b72b0f8ddb4eb515eeca60d50e08e947de4afd2899452cb56c,0xd4d3f6152c562ed17160abc1f80ca4b7e2b2e6bc9d6c8c69f6b56c,0x2de3aa439678c81948eba38d4a0d0b74eed0751411112e53c5eb56c])] c3 rfl (by decide) p61_47 (by decide +kernel)
theorem p61_49 : Through 6 1 d61 49 := verified [(0,[0x339359cb5c7bfc80680fb5a98ada73724fb700e8c42d326989dfaa56c,0x1ec93024553f52ce5b8db97139d4c0c1bc6687394552e7110f801196c,0x21dbe083a73c6e1669d7a84d3dd011703cdd61deb1e0add9b932f156c,0x19eb1fbe04a5e54da377e30c17863baad7124393c061ec1a87308c56c,0x116cef84a1ef296f66a4595f152a8933745237a9ba9c7f1fb1eadb56c],[0x1e79a4dfa9c67ae9d53e9b27c37be8c088a046f98147b832994b56c,0x121ea066cf9f04b3864ed489fd15b1176547ad06c9a90f316f1f56c,0x34b00e41a6d9b84ad3223b2831fa18b97f359168c8979e9d59b356c,0x145a396e4588a79ecdd693e7ecdc5c98f6aac48d68961646868b56c,0x219cc1ee8d49543e56d46de90dc69fa297025251c6b27455cc3756c,0x3db984efa26dd5e83ab7324ba63e3a8236a1559fbd3ae60771bb56c,0x100637e3660489f44aa9ed1af096eb5fb901f3d7b7dcfa662e2b56c,0x2731e5e9a5b20993325f42eac4fe2a6fb12dcc7b969081b35d0b56c,0x189a7454343acb876a13082687c54e786ba26dabc1460885157756c,0x61a8ef2307926d9a8af700d2c392bcc65bf7d5b07584433d251b56c])] c3 rfl (by decide) p61_48 (by decide +kernel)
theorem p61_50 : Through 6 1 d61 50 := verified [(0,[0xb3cb57266f3c7f3c444931f4fe3db3a64362aa53a8b214241ab5c56c,0x21ef0d77aab76a6bbe38241a0bc1df5c33d2ea4c660de136eef0a356c,0x1fdcda85c6992fd660109edcab22f6f2d61b2bb06c57645cd381bc56c,0x2b23b7fe81616898220d1f56ee0d9f60c1ec135532417e462827056c,0x4e695cedce8938fd6fa546d5b74e1bcf01f0db3c260f6ee742ccd56c,0x1d9b2000238f3d4d1f31e22113ef7bbc4b1d68fcbfda4d68a3352556c,0x1b84092be3479975ef0a6c52ce15b376bc0cbc1e9be56ac1995b8556c],[0x637268f61634954e2195cd67ea42eebdfb603d47d39d8f2cc8df56c,0x619122037a967689423e1915826c623f8ce010f84abddd4559f756c,0x594d15827d19b9dc2133b4ba5e2550e25e9bb78a852ca4237f9756c,0x4a0a8389258f5a605e4b12aba644643a82b01a2e2a61da7f278f56c])] c3 rfl (by decide) p61_49 (by decide +kernel)
theorem p61_51 : Through 6 1 d61 51 := verified [(0,[0x1b1c373d6cacee1cec372a104cfe3754393080052c3f398e18ff6d56c,0x2059050ef22de23b86ea70c8a42cd0ce6228f8cadc50d30501779056c,0x26189b314f910a0f49844099ea595f14d403d3f521ca074da25c5b56c,0x304c6c36ebfa48ffcaea0c070fe26c0cf9a89a764d4087906a8fb956c,0x5bcc16e772966225e1f27384bb3df8299138fc63499accc60e48456c,0x1d061f6c25dcd0b042203eeb2356f258dbaef25bd67edd54dab12d56c,0x20f570f140a77af8697e45840adfb8fee82ea350435363918db06b56c,0x15ad7ee0b80fe2253de88b0df518e2831ff7580cfa85c2e55d69b856c,0x139167e14f4336588b6d6da44f3f3b9c446a8a737ea0b1dfc7b9da56c,0x2251a20c89ad4180a6e9fa77d0b359e268a52576e046f2b4276ea156c],[0x581ea23a16f3f18c91046ac1169fbaba3333a3b4fd43aefa533b56c,0x2182d3af32e7908107d3056d150674dc3393baf267e4bbbfe4db56c,0x59055c6d9d857356fdff9d45c08fb5dfb2cd3d02f3991cdda4e756c,0x5b8077c5ac5f6a4622855653bc2b78f247eb73eeed4b5832a65356c])] c3 rfl (by decide) p61_50 (by decide +kernel)
theorem p61_53 : Through 6 1 d61 53 := verified [(0,[0x1de02744c93254ee4768528013998b4a39464fcd3f971580f5276356c,0x3045ed9dbd73e1b9506709010e768d8ba2a32b79fea022bdac2d856c,0x1e87d09435b7e04e6b278dd04d9b706dc84d8c8fec2bca5ba8bdc356c,0x1104350b9e38bbe816703ef67493dc308b2614ff04b9946726a6fd56c,0x1fd3c1f07c2fd67fdf1e5cc2130374835e1fa23aff025f1fa3b61456c,0x1f2a2cf948fd96339e5d470a98635e708bf696d5bf3475ae3d192456c,0x9092047e2649b865f115a2823344429145948239f77038b2f7c2156c],[0x45d18e8d860088c6dbfaa0285e7a4dd0d2e2036e809aa00f168f56c]),(0,[0x252006556295498a75b0d7dc0a8971f1890fb915799451ff055e5c56c,0x154cb4755f78410cc6e3294d32d51befd9d66367bc85563fabcec596c,0x1e49eb71ab1890ee40e4fdbc6b91c9855a5ebfd40d723c09fcbca596c,0x251ecf6f2aa70aafc394aae2ace98b49087363aeb4cc08de86991c56c,0x205e208a81e5684de5179c59c51ee175e6c5ea4faeb19755a9ad9456c,0x1dcc650755d39d95177a9c7d43c6670690014f1aee30589c88e0fd56c,0x164df79638992c93f20d2c5638811e4ea5623324c12a46c463808b56c,0x13781074d37f07bd8d3f32728ed039ca012e59ee506019fed4023b56c],[0xc10760ee093cab4df4c5b7d2b2f4f3e5162c9cd0415bca81cdb56c])] c3 rfl (by decide) p61_51 (by decide +kernel)
theorem p61_54 : Through 6 1 d61 54 := verified [(0,[0x1a95ff9d33b781964e34b41e12e266b0a294d305b2635291de77e556c,0x32d009bb8bd5fae9748f45d003e6d4f1e14aecdea704ea130b68dc56c,0x197e3cea9c557bb6e60d327cc129515119b2027f0ab50b6c5304a856c,0x1bb5dd6700fda868c0762372527cd7a3ecf5b2a21d2c01501161af56c,0x208650f1f3590afefcc1e34f90622cbfde7f9842f016e4a2f7aa6256c,0x133d9eea55c114d02c1357cf18dc0bf92f45dc898a2f0569543a956c,0xb7ad5cb5dc9dd6e5a47de322fa46bc117d6ab28a9d527ad8f501a56c],[0x3ef41c56d73b925b54f7b9c65c1ffff1c5aec3710da7ec25f2fb56c,0x2a43d00d740a5c8044ba1f1fb46eb19196d2981c508860920e6756c,0x327be2bbaf493b834e5c7798c1f251bc4e0243ce6b6c1f67e7df56c,0x469f1c089c479a4ad280e4e99b46c2f0e0b08d033556bb8b382b56c])] c3 rfl (by decide) p61_53 (by decide +kernel)
theorem p61_56 : Through 6 1 d61 56 := verified [(0,[0x1579f7dd27e593d6e4e4ccfa4f83009e4af568090adffc2fece5a196c,0x1eeee82dfc7f9e559f10278060ee04f5eb0d5debc1245f55127a9356c,0xf7332914f925f651ef10bfdb9842a3ade3ecb1067ff6ac192b01c56c,0x3801b86654c756485b6a612972c137e6598a4138add7d42805af2f56c,0x2a68cf59381276f86f97829483b30b3a04773b27bfbe800fbebe956c,0x1df5d5f495cc7b1e5180cd51cf50ffc80d3d7d98285182f3701b0556c],[0x31b7a5ccf236692c5f8b5266d64a9243c8d61bb8dd63d213f64b56c]),(0,[0x23a323f073fd504ee1ebbb6cfac0da470d22d7fde4df2f938462796c,0x3073ff8d673f70b69f2864491718ed9a6996dd77267e9a53ec65456c,0x231ff56e1fecc1e37b66d9696fdf4455962d88976f90318c573e9f56c,0x2429ae8d4b7f6115e29b046e61be0482ff23576951d4c21401faf156c,0x130fc568145049df2df1e9b0bdb93ce41755e0f9bbbb284ff1f99056c,0x318fea11d8517e754265806233f296ad0b2f4684fb90f38d87f88856c,0x1fb66b05260ff9068b1bc7bae111bfc213db1f9e78868f3472faaf56c],[0x21472b0772b1f7caed9115a0787387fbab11a105a111e51a959b56c])] c3 rfl (by decide) p61_54 (by decide +kernel)
theorem p61_82 : Through 6 1 d61 82 := verified [(0,[0x17c746c486eb32be9419395ea4aaebc8604bd2729d92270367058856c,0x1c1c9e4ef3a2b7f80c7c1d9903f396781bab70eaf2218bce00b5f416c,0x18cd3e16809c8e97da245d96bb39aa9d6e185704dce071e047a1ec96c,0x1e18f73483a118e29f1a5a16b3c120b6d059cfc1cc9069c7a5b8e056c,0xca77568c8ed310483a656f7eb4d9d106a593ee250401e085ebeb656c],[]),(3528,[],[]),(3528,[],[]),(3528,[],[]),(7624,[],[]),(7624,[],[]),(3528,[],[]),(3528,[],[]),(3528,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(1992,[],[]),(7624,[],[]),(1480,[],[]),(2504,[],[]),(4552,[],[]),(2504,[],[]),(4552,[],[]),(0,[0x782a3e54fd034ba5e3570c62eaa9b80c1ffda1f970887a08812b256c,0x19228f75fac9a739ae9d1b026a9f4bfead69381d400bd3d6bc147556c,0x23550473ac1f2500d17d5ab635a0ee3b8195c4c31248f16d293d2696c,0x3aebc729f2f7342e0c172a96b51c7c640ac2068e21d05df12eee456c,0x2ebc0756537780340889d7d3c4c5ce1fb1924eff5f4cdc2813aaa056c],[0x3f5b156786b0ab055ba2b3d7df3f91d30ea3e51df3f236626cfb56c,0x360f752c5d8a16d3bee87898b66ee95169b47639fd96e764fc8f56c,0x19593a1eff17215d0aa4b47269259b157b709e0b133894b3a65b56c,0x13af231f8b0240c3a52744193cef644e8c38e80bf8fe99412c8b56c]),(456,[],[]),(6600,[],[]),(2504,[],[])] c3 rfl (by decide) p61_56 (by decide +kernel)
theorem p61_151 : Through 6 1 d61 151 := verified [(4552,[],[]),(6600,[],[]),(2504,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(4936,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(6984,[],[]),(6472,[],[]),(6472,[],[]),(2376,[],[]),(6472,[],[]),(6472,[],[]),(4424,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(6472,[],[]),(6472,[],[]),(6472,[],[]),(6472,[],[]),(328,[],[]),(6472,[],[]),(6472,[],[]),(2376,[],[]),(2376,[],[]),(6472,[],[]),(6472,[],[]),(6472,[],[]),(2376,[],[]),(6472,[],[]),(2376,[],[]),(6472,[],[]),(2376,[],[]),(4424,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(6472,[],[]),(6472,[],[]),(6472,[],[]),(6472,[],[]),(2376,[],[]),(4680,[],[]),(4680,[],[]),(4680,[],[]),(584,[],[]),(4680,[],[]),(3656,[],[]),(3656,[],[]),(4680,[],[]),(4680,[],[]),(1480,[],[]),(0,[0x1e19bcf29d91bfc9d1e7028763ce4791f9c456e7ae60cc41996e7556c,0x1ffb2ad9e5fd003258558d846561991da7d1434964e54aede26edb56c,0x77a1036045bb052b642c38121acdc5e2c1eb00d6da432afe62f0556c,0x24243d0353dae45b5f16d1eefe1faef9d1b18ababd34a23732a38a56c,0x22b6a8cedd7b8a3fc5338dbe46dfc92fc2447769d78fb496cacf6356c,0x247b1ceffd00e3905b78b444a4cd45f94ea092766b7a0e8efd473556c,0x25221336d83a51e1dca99908efe1a2f066bce1e3f368940b348ec456c],[0x2e2516496a7a8f846fe1bbb6d8819b1953890fa21e930432cb2b56c])] c3 rfl (by decide) p61_82 (by decide +kernel)
theorem p61_153 : Through 6 1 d61 153 := verified [(0,[0x16ad903d98dc7297563891aefdf8e7490bee365a644bced175d7f756c,0x192b82bed3147d7cd144629ab4191dfbaeffd9b9bbf84a0689428ad6c,0xdc4839a114147a972c6f4ae8001a4959969d1ff61fb142b3d92056c,0x1da80fca4ac18d406f41a02257a5ffa24c835225a88429150c7efa56c,0x208c475580eb6d0e7576520dbed36d0aee40eda3f942bc44c3522456c,0x5dad8ff8f3f6c29a9d840b99c71baadcaa3937e0aedf33637cc0556c,0x1e75055b92460c68a6ca0342e42c681f0588aa97bfc6c3032db86156c],[]),(0,[0x672f9002ddd76f47544005f275430e2cfb9ed6ab0590c489a994156c,0x2d32d7830e7a327656f81336eb3a361e7f9aed1e43234405d0b22156c,0x1822b228a6dfba58b0c52ab9afb8b4ba1d40d92c145b452f8893a456c,0x1b0ca8451d3ba9aded8dd17e6977cbfff777d670996ee9288f5b7696c,0x1d328b755fcdae81d347b5e373ff11b90e2f46b1d870b5b4f9f6b656c,0x20a322374e44dca9615740922df606896c2aaff139d8673d1857ab56c,0x1e6db2f3ef5a12ef9b7616c104959ff335520a58d641fc9a43179556c],[])] c3 rfl (by decide) p61_151 (by decide +kernel)
theorem p61_154 : Through 6 1 d61 154 := verified [(0,[0xa26aec46064dea90baee5dfc4352009caf5a926880e083cf0328756c,0x2ea3311ef3d9c5ad35573185ec97464af8d5efce930011c63b086d56c,0x2374f3182e7b103d7ac9da5f2c2a9fbff2a4c377bc90af61c180756c,0x333e5ec506b0b00fc473df9cb50a0cdac51b84595b0b07965de7af56c,0x23a1928a2c251ae77c27ceabfd62303d7b0ec1d7c2068b447bb3f156c,0x16460f097b5cf3b194c318f1a62dabf61561e2ccbb0fc1a582969756c,0xca44f081789c9d4c8b4281c121dc97b4c566e1e7fd91f4c7619356c,0x3573fab80dd64d853e4dc52ab2455e028719c7627dbe6a3c65825456c],[0x324e811e046379e4be9a32d3755a0a1122e1e5def01f76ef09c756c,0x2f52033684e324594c415f218a9b6393329d67d4b7eeda1f2ee756c,0x1aecc1265f017eb3a7611b7fcf4d97ace02f52816e0a4fd4700b56c,0x617420f03db388dfa47cd2d5a237bf46af8fb8840f8f7231283f56c])] c3 rfl (by decide) p61_153 (by decide +kernel)
theorem p61_156 : Through 6 1 d61 156 := verified [(0,[0xae6662dd3a93211ea39447d83ad14571bd4d1ebf5a887ace2ec86d6c,0x183057a69596d81888e52ace8b50891df4fbd8eeec8789374ab8c0d6c,0x15b18c3d1c9c069f16c53055642b8dc6bf3470b0adcdc116ac7b6956c,0x1e579284a8df95dd105b7fc6d76042943c8fd6ccf5f0cc69fa96a556c,0x247488fb23163e9b5728de56fa945c215afb0933dc3b9d06646eab56c,0x1d52576acf2314686f2a2100b6cbefc61b6389d40dccf8b1862f8b56c,0x2cc049095ecd41f00f45bf916c90be0bcf08ad16823050ba5aba7c56c],[0x20bf6947b5ecb2f72caf47144fc0e59dad6720f86d99f1d9e59b56c]),(0,[0x9ee0e3518c1f01fef5819ecec14ba33165edca2f94719d9656a1056c,0x20c674c8459aa3c055b4b1d725c2a61bbfd13c3236356140b0808956c,0x316768e50c51195dba49c0fa398be3bf3ff0a2bdda3165ddf0bc5d56c,0xb301c8a3b981936398296f408ebe3e298ce2a3ffddf52a1b3017b56c,0x2092c8ed69585b724bebb436184596ffc3b76942a6bc601ce57e3e56c,0x1e15ef7bb8d159c71ff8cac845b93b379c3a2d511e1cc05c4ce88a56c],[])] c3 rfl (by decide) p61_154 (by decide +kernel)
theorem p61_196 : Through 6 1 d61 196 := verified [(0,[0x2642ab6807d1d29514e0cbe796bbf8814f99917ce396df8a0d41d296c,0x220ea82f36da82290d8deb00497f6032793a9093b9fc5932986a096c,0x25d2e7a534a71855195d9c110ab87142881318c1d8e6332f3b757056c,0xc7f949909c9b6a26c88ac72f84e4ad957201c3938f7f48216e37556c,0x320f54a42459cc44720c58aa7848c435d207b90ae1563a7d7435756c],[]),(4040,[],[]),(1992,[],[]),(1992,[],[]),(1480,[],[]),(4552,[],[]),(4552,[],[]),(0,[0x3700a0a68204ed84c75309adb4ea8ebe98729152d258865f33887196c,0x18c60a35e257db49bf3bd0f79e921ea900275be96cf2be27ce34e096c,0xcdce4766f0ea67138f27e76774a9d1ac33f0a2b608a6b72784b7a56c,0xb83b1a54479d50a81648a5c9cf642a92f4bc7d641e9cff749f2ac56c,0x2630abe49bdbfc12f14ce3e281c2471b3e65de18fd7faaa30b879156c,0x27ff524a988249da8672875cc92b7b84899470dd92682e470ec0556c],[]),(456,[],[]),(6600,[],[]),(4552,[],[]),(4552,[],[]),(1480,[],[]),(6600,[],[]),(4552,[],[]),(840,[],[]),(6472,[],[]),(6472,[],[]),(2376,[],[]),(2376,[],[]),(6472,[],[]),(6472,[],[]),(328,[],[]),(6472,[],[]),(2376,[],[]),(6472,[],[]),(2376,[],[]),(6472,[],[]),(4680,[],[]),(4680,[],[]),(584,[],[]),(4680,[],[]),(4680,[],[]),(3656,[],[]),(3656,[],[]),(4680,[],[]),(4680,[],[]),(4680,[],[]),(552,[],[]),(3112,[],[])] c3 rfl (by decide) p61_156 (by decide +kernel)
theorem p61_198 : Through 6 1 d61 198 := verified [(0,[0x18dab8011155a0d7bcef5d04235e5b06da90edb58ada307f1ca9ed96c,0x303b83a2915b083e410d049ae05d32199734104999f09fe77bdd0b56c,0xc94287ce0059bfe256bad4134cfd664a98275690afdeb7d2445416c,0x1825a4eddfe924161d36f4a1e3400e1f81bbc21a6987c1023c4dcdd6c,0xb2b6aee3f76d7b3eca7e1da479950ca5bea5ae38248443cceebfa56c],[]),(0,[0x1bb57df6a2d8ff01d1fa9e9adc4087ec035e9bb1a2b39a4149c25996c,0x2dea1f19d1ae505c6ebf053ccf4e43cbd398b9e7ed2734eb08c8b216c,0x5cf62699151131d230b9bfbcbe2c9b2ea340e2d6c6da743b47880d6c,0x1eac9291d77b238aaf3c77363d21b094b1995ba210fae91ecf18ef56c,0x2b24f1a47b9b9ebede6409c1f2f7dc7cd9c75d5e5b5571c416a05356c],[0x1bb6a7098e8036ce555a6e2957b8368a622de28e180de9bd343b56c])] c3 rfl (by decide) p61_196 (by decide +kernel)
theorem p61 : Covers 6 1 d61 := verified [(0,[0x325eb9f7170e716a6cc41aa89796a6b37b7ebb4b70d93027aa9b3756c,0x1ddd5020919fe9266c8af4262489af52a18e70e486f095cbb5bd0c56c,0x298a8c8b8e9e8f561a37bf2283b3a7f88a26709b865b81dc6492796c,0x15efb976860703c39a767822991303fbd24a378aabe974a1a58eeb56c,0x1ebd6cfaa66b462e437ca2dceed8979bf73a232fabf130eb1ad0f456c],[0x16c297e66b196e1108a9826b95a798dd458e6c6bac2dfb92939b56c]),(0,[0x19fcddc9f4cb0945ab18dd24747afa9d87ed4197fc4ff6f337177ad6c,0x107994da3cb23ee741769f4febba29090fa5cf9e0624cc1e6e0f6a16c,0x1ad0c692e129031e8e5431c56f320e69350a0e7a7537cf0e82bc296c,0x1acc6edc7d8088f02687aba9de0c9eb6a097773c9c89c0b993ae3ad6c,0x105b3e229b661fc59c28fda36a727d2324a9e6774a3a71c7df063156c],[])] c3 rfl (by decide) p61_198 (by decide +kernel)
theorem p62_21 : Through 6 2 d62 21 := verified [(0,[0x7e655f3e481f066e5755b71f8b95bedad55e729bb991074fab956c],[]),(0,[0x1e6dad3e4292409c551ef06e87e64c91e4f64838fc61c89e15356c],[]),(0,[0x43129f3122e1946c13a6a4eb61471e867692a4f7586c587493a56c],[]),(6088,[],[]),(4040,[],[]),(4040,[],[]),(968,[],[]),(0,[0x6920fdae76b3b5ba7cbdef97669b5312079b0ea068725bdf51056c],[]),(0,[0x75e5fb1364b6e6463e1f413f0c151ec69f424f99a594bbddddf56c],[]),(0,[0x5e07cc5a0b2dea49f77c781281b4bb2e588b2c9ba317a97a78a56c],[]),(0,[0x468064d9a418c2a95629034a7fc216845c1a1d287e344baa8aa56c],[]),(0,[0x42817394cac2aee18003ad2f39f5185706cc965eebac96ce94c56c],[]),(0,[0x84dde39702454eeb4e74d1ccbb90f0ca04c6218178a1363021856c],[]),(0,[0x10001a3abb38829981b0aa0ca544d41e0c1f95aa856e2b1c93556c],[]),(0,[0x865f72eb2dffe05a8a871ef23ff2c859d3568aa1428b72d3a5056c],[]),(0,[0x1fbd3c53caecf7f31fb238e2031540cd1bd80860a7d1613f91f56c],[]),(0,[0x6aac453c469a7993f104e1f71a2e4cdce5c79934774f242edac56c],[]),(0,[0x67f74d72ccd725f14f6dea8d256fd65b4c48c4661d7f69563d456c],[]),(0,[0x847cc5129cc85332e63412411c9de257ff0a01adac44c004f6c56c],[]),(0,[0x7dd63f9570d5a22fe82e8fda20569fbcb0601d974c5b059094156c],[]),(0,[0x68bd10b8f7b9b76afd91b45a6da5481ecc207bc0f832613d98456c],[])] c3 rfl (by decide) (before _ _ _) (by decide +kernel)
theorem p62_50 : Through 6 2 d62 50 := verified [(0,[0x66a2f005d1b5bd456f5c54534bec005588583cb4ef99f4adda156c],[]),(3528,[],[]),(7624,[],[]),(3528,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(7112,[],[]),(968,[],[]),(968,[],[]),(0,[0x74278b0fc6f45efc01b646c17857967b45c9d2dd2917488fc9d56c],[]),(0,[0x7608ab280dfa67a1ddd8ce06deff4208b9700e86032525c072d56c],[]),(0,[0x7419cbe4b24659c9159753bbd7ca5ba453e1290dd73ff93d23b56c],[]),(0,[0x590153b7a1ee10f6deea0a5392060e5d5b947655bc56b4057df56c],[]),(0,[0x6757f75549eb010ad98c11cd99b5c14fa3f5b5a46b6e42292df56c],[]),(0,[0x55dd2750cbe17579b7092f22c7610d9d42188f4e73d2035b33656c],[]),(0,[0x5943b9b3ec50d15e084f8b991e5af4aa6856d9259ca766e536d56c],[]),(0,[0x9a550c5a39fc3c6d93149d2d4fe03b9e044cc48e4eec3c019b56c],[]),(0,[0x2e855b695226855c7ce6a96a5dee19b08c7ef90e5f3a582c67b56c],[]),(0,[0x75c641b251be121dc8dadda069080ae71dd1465cc183d40c94b56c],[]),(0,[0x5f6e65228cc486f1107a13436f58f4b66301790e15f7edd64a156c],[]),(0,[0x2e764e4c2b2a0e0e9857cc4af5ba1ea99278780e53ce93e9efd56c],[]),(0,[0x73a6de9c047f70fc1dded98d42c6b068aef179b16915238b83c56c],[]),(0,[0x17cdb732a9346bce3a335b3a4244cdb5a8107e8b33852d8cd0456c],[]),(968,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[])] c3 rfl (by decide) p62_21 (by decide +kernel)
theorem p62_69 : Through 6 2 d62 69 := verified [(0,[0x6e95862cfb7ceb41a8a010491772f96502e724eae515f95883d56c],[]),(0,[0x5299aca45d3ec18d3adaf623271db4a9593be6f1578899d6e5356c],[]),(0,[0x5689bd5a5ce23e2c86ccad3bd560735fdd965f43befbd80130b56c],[]),(0,[0x1fbb80047e105476f7392b298d9aeaa806a4fc93d4861c28be156c],[]),(0,[0x658de45caa5c2ec341b297a73ceceed06db5ebd2b4a484a517556c],[]),(0,[0x35155d721b8e913a4cada41b870863f4b8fc9797b7e235334d456c],[]),(0,[0x83f28aee9a6b2daa402f80a579d1c04b2712270e8bd5927f61c56c],[]),(0,[0xeffc4af08c61247aff258384d0ded7af72850cd9923201890c56c],[]),(0,[0x68bb5e9b2ab976ec4a72912b7979b781926c859c88a214a2f0256c],[]),(0,[0x8187e7dda533cb2c2e0e37b0045360522cc70d9854a6f93698656c],[]),(0,[0x68e39c04f23c8a6ab7828ff3d1b00dc82b17a37e1f3ab6e6d6e56c],[]),(0,[0x2cb518208628277124a80374f59b1b17826819125ac14ceb29456c],[]),(0,[0x2f8875871eb1a27f065190d02e31411cd869e68ac97aa8bc21056c],[]),(0,[0x178b38fdd12bb9d1672a422417673cfa3c6d4e2124f8384355c56c],[]),(0,[0x2449f716cec4b6d1653d9af67bfbd5c86579caed4fd94e6776256c],[]),(7112,[],[]),(968,[],[]),(0,[0x687db73a04094a0303763b8f5cb02be8454d869790ad4718c1856c],[]),(0,[0x67191ca8d6098584a2a64354a53d99aa7a9211fd99bc9f404eb56c],[])] c3 rfl (by decide) p62_50 (by decide +kernel)
theorem p62_86 : Through 6 2 d62 86 := verified [(0,[0x1f28961075db1d8fa04db36a1e03ed6caeeb203cd30c311a86056c],[]),(0,[0x1fb3635e89a0dc66873510a9522be999de61b9a04cd0be2bffa56c],[]),(0,[0x4beb6f5b3546353cdd92b7e8f53a85a9b1e13887ef2924168b056c],[]),(0,[0x77151732b0b589bf9127fcda4bf4018dd2fd9f8860656ec19cc56c],[]),(0,[0x2e939c0d3b9ac79f3f2a2c1c7b5bd4a65bb7304dca19eb2b80f56c],[]),(0,[0x17aba19c5f27ba5bcc99b74e6e060b0744020e591e2b58e2e5756c],[]),(0,[0x735d410ccac9fe321ae7fe056b1974f311c88e63a374b5aa8ec56c],[]),(0,[0x66afed9ab19a486205221e306a673b8cdf505878552d35865956c],[]),(0,[0x39b7d2fd82830b9be5c7561a6a16bf1235ce2e8713b217b430456c],[]),(0,[0x2cbb11a2e84ffaa8818274f4648652caf48a4ec00efb029f3756c],[]),(0,[0xc390e5dc59da990a937ac9c12a91c891bd2c39a5dc4bd2b06c56c],[]),(0,[0x72d1eb3d15564336032b9b5c84cdb2d24ec2950203fe68091f956c],[]),(0,[0x848d8ff52d3657038fe086ce4c65a237527a80236c8f452e46d56c],[]),(0,[0x2635c4c62af07b64bd585fbec18d36a2ad752a1412e41dd32da56c],[]),(0,[0xea961d72833846409194cae855f951d602d7762f3069a28a9456c],[]),(0,[0xb3a897cb59ae8643e899ee2bd6d43b2b0db06726651153504056c],[]),(0,[0x22a36a46c4d56f6c11f271063f4fa02a9ca52e0cea64ed345b856c],[])] c3 rfl (by decide) p62_69 (by decide +kernel)
theorem p62_120 : Through 6 2 d62 120 := verified [(0,[0x9bad9510ca297518b85bce319a813d389a8d852ab644f9b93a56c],[]),(6088,[],[]),(6088,[],[]),(4040,[],[]),(6088,[],[]),(4040,[],[]),(1992,[],[]),(968,[],[]),(1224,[],[]),(1224,[],[]),(1224,[],[]),(0,[0x7a1e0d96632aab7c03e2be0487c7a500f3890545838cd591ed856c],[]),(0,[0x7e86fffbc2cf145a1545b9bc227bd6f96a98cf471e26b8d488056c],[]),(0,[0x2de386e043b6c2478bf521a193b86c9011183e6156046df0ca556c],[]),(0,[0x21565fe84f1aedbe4201070cc86d806a846988a84983e81351b56c],[]),(968,[],[]),(0,[0x4740817c8f14475437479136dd129e69e153132d2fd6b4a027656c],[]),(7968,[],[]),(0,[0x1ca02ec71fcf03d75779883f364ab3742d22deafc997806511156c],[]),(3872,[],[]),(5920,[],[]),(3872,[],[]),(3360,[],[]),(3360,[],[]),(3360,[],[]),(3360,[],[]),(0,[0x54ecb64f43e95bf0783accb0553225f35c668f684c68ac9d39756c],[]),(0,[0x749a2df9b0248c945d29854cd45fc1e11aca2d3f6f648bd274a56c],[]),(0,[0x7dec71d6dc32cecd889e37d4d55671ae5a1c7a0aacd916e8b7356c],[]),(0,[0x58d9e7868f1b4c08d3830eab0f817fcdacb17ecc02a60fb880b56c],[]),(0,[0x290249168484bc8d76e02680090fbb9a6dca199617e9487be0e56c],[]),(0,[0x459018516e4b6a43ae082f47655f3e5a5de8277b510a11eec156c],[]),(0,[0x810d6661a3bf0afc4c213fec43b47ad8e2af89a71d52be629a956c],[]),(0,[0x2b73f58231a602068a8fb893bc3944ff6cab854b1e48a797b356c],[])] c3 rfl (by decide) p62_86 (by decide +kernel)
theorem p62 : Covers 6 2 d62 := verified [(0,[0x3dbe116de51a02d50817731f6923f532651ff7da294611b07af56c],[]),(0,[0x601a01a9aaef61ffbf2e6d2c120df2a1f0ef607a375a3f054cc56c],[]),(0,[0x67fe29367d01ff74991915d254d92bffee0ef32d6987761375d56c],[]),(0,[0x679e9f57084c7ffb623e95a8fb4c98c3ffd68f59a1eccd2e5df56c],[]),(0,[0x27a5b29377b80faed4c42b697ff898d1be052733c22b07b41ad56c],[]),(0,[0x2f284a19996c5593626d6d8592c090911a62292a82c4908ae2156c],[]),(0,[0x1241b403493c475696887c8797159494cf3d69df92a3f9ffc8356c],[]),(0,[0x7ebc1a534b101469760b60bac78f56236e6285504d8a7a5180b56c],[]),(0,[0x2aa6daf59a50e2ae6a8c713850c93628592d19ad1f2f814dc8c56c],[]),(0,[0x67db08c1090013b10df9978256cc3f9d57a0fc74efdc3f6992956c],[]),(0,[0xf620fad3e8d1880c19d5287bd0b429144de5dc6caace07ef2f56c],[]),(0,[0x3f1c50539ba57a61a84d5c1b4c6c86a26759e150eb96d42bedb56c],[]),(0,[0x293a1c6dd75c584fdb6787c1a4263b689f702f5cd0d0798c29756c],[]),(0,[0x761c2babc90ec37168e12049483d3d847267b9353230423741456c],[]),(0,[0x86ba56b306bd49e0da97f288be746e84fe8190b04cf8c68d58056c],[]),(0,[0xe29e3b20cfb36b60b50d8a6be092cdab215699064bab88ca2856c],[]),(0,[0x4c07e5669e41c70ed37c97cdab611080df48a01c600004df6ef56c],[])] c3 rfl (by decide) p62_120 (by decide +kernel)
theorem p70_77 : Through 7 0 d70 77 := verified [(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(159,[],[]),(14280,[],[]),(14280,[],[]),(14280,[],[]),(175,[],[]),(22472,[],[]),(22472,[],[]),(14280,[],[]),(14280,[],[]),(14280,[],[]),(14280,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(14280,[],[]),(22472,[],[]),(0,[0x5e358621f53bd5db3e918ecf422b69b70a2b249bb62c35e7a6e66d56c,0x1a7befe9dc8ceede5e94e21d694b05e59607ad22dde505e4a882e0756c,0xd117270badaf37d676edca8503840e452cc1bcdbc11812b02be61356c,0x1d5e9d3f8f6b7b8a22db2b350230c1f0ea45ab39d1edeacc8a4884b56c,0x1f48cb762b9f7beef276a7ce020bc40d23c901d74175f070c260e0f56c,0x5effd4ca6cd2747b8a75ac4caf7bd1d6425a21e59e575fd694582356c,0x229ea6e48b8b3753bdd8d9c72da98728848eb102afcde01e28d1cef56c,0x1acf532c5bc3ea2e2a2509c33360c3b8a68f22a796b8fd9281d0fd356c],[0x8b58526d038e3762cd198a27a4a795034e0f960657746a1623cf56c]),(30664,[],[]),(14280,[],[]),(14280,[],[]),(14280,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(20424,[],[]),(20424,[],[]),(20424,[],[]),(20424,[],[]),(20424,[],[]),(28616,[],[]),(20424,[],[]),(20424,[],[]),(20424,[],[]),(20424,[],[]),(20424,[],[]),(4040,[],[]),(4040,[],[]),(4040,[],[]),(4040,[],[]),(4040,[],[]),(4040,[],[]),(4040,[],[]),(4040,[],[]),(4040,[],[]),(4040,[],[]),(4040,[],[]),(20424,[],[]),(20424,[],[]),(4040,[],[]),(4040,[],[]),(6088,[],[]),(20424,[],[]),(4040,[],[]),(4040,[],[])] c3 rfl (by decide) (before _ _ _) (by decide +kernel)
theorem p70_217 : Through 7 0 d70 217 := verified [(10184,[],[]),(10184,[],[]),(32200,[],[]),(7624,[],[]),(7624,[],[]),(19912,[],[]),(28104,[],[]),(3528,[],[]),(7624,[],[]),(7624,[],[]),(3528,[],[]),(26056,[],[]),(9672,[],[]),(9672,[],[]),(26056,[],[]),(26056,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(29640,[],[]),(5064,[],[]),(17352,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(5576,[],[]),(32200,[],[]),(15816,[],[]),(24008,[],[]),(15816,[],[]),(15816,[],[]),(15816,[],[]),(7624,[],[]),(7624,[],[]),(15816,[],[]),(15816,[],[]),(7624,[],[]),(7624,[],[]),(7624,[],[]),(7624,[],[]),(7624,[],[]),(7624,[],[]),(28104,[],[]),(19912,[],[]),(28104,[],[]),(3528,[],[]),(3528,[],[]),(28104,[],[]),(3528,[],[]),(3528,[],[]),(3528,[],[]),(26056,[],[]),(159,[],[]),(17864,[],[]),(9672,[],[]),(9672,[],[]),(26056,[],[]),(9672,[],[]),(17864,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(7624,[],[]),(1480,[],[]),(17864,[],[]),(26056,[],[]),(1480,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(26056,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(17864,[],[]),(26056,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(29640,[],[]),(5064,[],[]),(5064,[],[]),(25544,[],[]),(17352,[],[]),(17352,[],[]),(17352,[],[]),(17352,[],[]),(17352,[],[]),(17352,[],[]),(968,[],[]),(17352,[],[]),(17352,[],[]),(17352,[],[]),(9160,[],[]),(25544,[],[]),(9160,[],[]),(25544,[],[]),(25544,[],[]),(17352,[],[]),(17352,[],[]),(17352,[],[]),(17352,[],[])] c3 rfl (by decide) p70_77 (by decide +kernel)
theorem p70_357 : Through 7 0 d70 357 := verified [(20424,[],[]),(20424,[],[]),(4040,[],[]),(3528,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(5064,[],[]),(17352,[],[]),(17352,[],[]),(17352,[],[]),(17352,[],[]),(18888,[],[]),(16200,[],[]),(31560,[],[]),(31560,[],[]),(31560,[],[]),(31560,[],[]),(23368,[],[]),(23368,[],[]),(31560,[],[]),(15176,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(23368,[],[]),(16200,[],[]),(16200,[],[]),(15176,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(16200,[],[]),(15176,[],[]),(6984,[],[]),(6984,[],[]),(16200,[],[]),(15176,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(13128,[],[]),(13128,[],[]),(13128,[],[]),(13128,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[]),(25416,[],[]),(9032,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[]),(25416,[],[]),(25416,[],[]),(9032,[],[]),(25416,[],[]),(9032,[],[]),(17224,[],[]),(25416,[],[]),(840,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[]),(17224,[],[]),(25416,[],[]),(25416,[],[]),(9032,[],[]),(9032,[],[]),(17224,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[]),(25416,[],[]),(9032,[],[]),(31560,[],[]),(23368,[],[]),(15176,[],[]),(19272,[],[]),(17224,[],[]),(9032,[],[]),(9032,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(31560,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(15176,[],[]),(31560,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(9032,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(9032,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[])] c3 rfl (by decide) p70_217 (by decide +kernel)
theorem p70 : Covers 7 0 d70 := verified [(25416,[],[]),(25416,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(18760,[],[]),(10568,[],[]),(26952,[],[]),(10568,[],[]),(18760,[],[]),(2376,[],[]),(2376,[],[]),(26952,[],[]),(26952,[],[]),(2376,[],[]),(26952,[],[]),(18760,[],[]),(26952,[],[]),(26952,[],[]),(29000,[],[]),(12616,[],[]),(12616,[],[]),(26952,[],[]),(26952,[],[]),(18760,[],[]),(2376,[],[]),(26952,[],[]),(18760,[],[]),(26952,[],[]),(26952,[],[]),(18760,[],[]),(18760,[],[]),(26952,[],[]),(2376,[],[]),(2376,[],[]),(26952,[],[]),(26952,[],[]),(18760,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(18760,[],[]),(18760,[],[]),(26952,[],[]),(18760,[],[]),(18760,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(26056,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(18888,[],[]),(18888,[],[]),(26952,[],[]),(31784,[],[]),(23592,[],[]),(23592,[],[]),(31784,[],[]),(23592,[],[]),(31784,[],[]),(23592,[],[]),(31784,[],[]),(23592,[],[]),(9256,[],[]),(17448,[],[]),(17448,[],[])] c3 rfl (by decide) p70_357 (by decide +kernel)
theorem p71_119 : Through 7 1 d71 119 := verified [(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(159,[],[]),(14280,[],[]),(14280,[],[]),(175,[],[]),(22472,[],[]),(14280,[],[]),(14280,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(0,[0x110cfc2e3dcce662aa3b9db3be42fd7c07ce9e21945afd7a376356c],[]),(20424,[],[]),(20424,[],[]),(20424,[],[]),(20424,[],[]),(4040,[],[]),(4040,[],[]),(159,[],[]),(175,[],[]),(14280,[],[]),(231,[],[]),(175,[],[]),(14280,[],[]),(14280,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(159,[],[]),(10184,[],[]),(10184,[],[]),(18376,[],[]),(175,[],[]),(26568,[],[]),(18376,[],[]),(18376,[],[]),(221,[],[]),(1992,[],[]),(221,[],[]),(10184,[],[]),(0,[0x1ad2825d4621aadc6727ede90fcc424493b3aa68a699ff872c7356c],[]),(18376,[],[]),(10184,[],[]),(18376,[],[]),(18376,[],[]),(10184,[],[]),(10184,[],[]),(6088,[],[]),(18376,[],[]),(6088,[],[]),(6088,[],[]),(10184,[],[]),(10184,[],[]),(9672,[],[]),(26056,[],[]),(9672,[],[]),(26056,[],[]),(26056,[],[]),(9672,[],[]),(29128,[],[]),(29128,[],[]),(29128,[],[]),(29128,[],[]),(12744,[],[]),(125,[],[]),(29128,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(24008,[],[]),(15816,[],[]),(15816,[],[]),(183,[],[]),(231,[],[]),(15816,[],[]),(15816,[],[]),(7624,[],[]),(7624,[],[]),(7624,[],[]),(19912,[],[]),(28104,[],[]),(3528,[],[]),(17864,[],[]),(1480,[],[]),(26056,[],[]),(0,[0x92761dd85693d477b260743d2356faefb45c77073784277b40b56c],[]),(159,[],[]),(17864,[],[]),(26056,[],[]),(221,[],[]),(26056,[],[]),(17864,[],[]),(26056,[],[]),(9672,[],[]),(7624,[],[]),(7624,[],[]),(9672,[],[]),(17352,[],[]),(17352,[],[]),(63,[],[])] c3 rfl (by decide) (before _ _ _) (by decide +kernel)
theorem p71_245 : Through 7 1 d71 245 := verified [(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(0,[0x31a49598d15882ca99c35a5bfe03e7cecde6bfd9abb5878fceab56c],[]),(159,[],[]),(183,[],[]),(183,[],[]),(3528,[],[]),(3528,[],[]),(15816,[],[]),(28104,[],[]),(15816,[],[]),(28104,[],[]),(3528,[],[]),(3528,[],[]),(159,[],[]),(243,[],[]),(3528,[],[]),(3528,[],[]),(15816,[],[]),(15816,[],[]),(183,[],[]),(9672,[],[]),(9672,[],[]),(159,[],[]),(26056,[],[]),(9672,[],[]),(9672,[],[]),(245,[],[]),(1480,[],[]),(221,[],[]),(26056,[],[]),(9672,[],[]),(0,[0x201785f4db307adc27431c259d93214489fd41516f750ad7ab1756c],[]),(9672,[],[]),(183,[],[]),(26056,[],[]),(9672,[],[]),(9672,[],[]),(26056,[],[]),(7624,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(26056,[],[]),(9672,[],[]),(3528,[],[]),(3528,[],[]),(221,[],[]),(1992,[],[]),(9672,[],[]),(9672,[],[]),(26056,[],[]),(9672,[],[]),(3528,[],[]),(26056,[],[]),(18888,[],[]),(2504,[],[]),(27080,[],[]),(12744,[],[]),(4552,[],[]),(29128,[],[]),(12744,[],[]),(14792,[],[]),(27080,[],[]),(18888,[],[]),(27080,[],[]),(14792,[],[]),(125,[],[]),(22984,[],[]),(18888,[],[]),(18888,[],[]),(16200,[],[]),(16200,[],[]),(16200,[],[]),(16200,[],[]),(16200,[],[]),(16200,[],[]),(13128,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[]),(840,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[]),(25416,[],[]),(16200,[],[]),(16200,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[])] c3 rfl (by decide) p71_119 (by decide +kernel)
theorem p71 : Covers 7 1 d71 := verified [(25416,[],[]),(25416,[],[]),(840,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(8008,[],[]),(8008,[],[]),(4424,[],[]),(26952,[],[]),(26952,[],[]),(2376,[],[]),(26952,[],[]),(2376,[],[]),(26952,[],[]),(26952,[],[]),(14664,[],[]),(14664,[],[]),(31048,[],[]),(22856,[],[]),(14664,[],[]),(26952,[],[]),(26952,[],[]),(18760,[],[]),(8008,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(20040,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(4040,[],[]),(6088,[],[]),(10184,[],[]),(26056,[],[]),(12744,[],[]),(4552,[],[]),(29128,[],[]),(12744,[],[]),(125,[],[]),(29128,[],[]),(9672,[],[]),(25416,[],[]),(25416,[],[]),(840,[],[]),(2376,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(4680,[],[]),(20040,[],[])] c3 rfl (by decide) p71_245 (by decide +kernel)
theorem p80_12 : Through 8 0 d80 12 := verified [(0,[0x4a823b906d34e37472bd84a7993a8dcb7e64a4c85116184641a2f56c,0x4c676d8ce91d8c37957e8eb8937e19f7e847f3b74d909b9e2fc8f56c],[]),(63,[],[]),(0,[0x1776cb72f81bdbfb02233b938ced09d08e8d2ee3f36ce98054e5156c,0x34a0cdb21fcdf2ddad54dc0a243ab70c0cd89557375282bfed0f56c],[]),(63,[],[]),(0,[0x7c7c84af7331386337336bd61d9d2a73114f0ffffeacf4285c9f56c,0x26fd1b79fbb7bf0568b1734b4ec25d7f5db2647d890f09f83871f56c],[]),(0,[0x5b69d4053957d3fcc2fd7ab7caaece5744347be9e9635ea83f1d96c],[]),(0,[0x21a4e955be9897f95f6b83c1aebd61e34db2cd7f2bd0f7b12b57f56c],[]),(0,[0x6ef238ea3b294914f02b4d54a0a6243d088804663f0845eca75f56c,0x178fbc1dcab7ec7cd2b3d5672e0564fb1de4cc64d631231a6958f56c],[]),(63,[],[]),(63,[],[]),(63,[],[]),(0,[0x3480e4310b93a8be3dc8f757bb74aac57ecba512effceb7c83a1f56c],[])] c3 rfl (by decide) (before _ _ _) (by decide +kernel)
theorem p80_25 : Through 8 0 d80 25 := verified [(0,[0x31db59f164e77e03f7d80b15a04e6886d203415c69aaf27ffcc1d96c,0x198b2faa446a520d1997c2964391bdda51dbf3ec071d1f57f5a9f56c],[]),(0,[0x2dea2dedb62011acb33fc4174544737b497142ad95e13d208529356c,0xc1abf6147ab8c6b94d431d47d3d0fbfbdc3e932f2802cd03efef56c],[]),(0,[0x14bd996a84ac15200c72346a96d52ac370a4731b1b7642047f9af56c],[]),(63,[],[]),(0,[0x2b3d4c2f477eb259a0608dd92bd87ffae959bc4867a36b934552d96c],[]),(0,[0x27509614da26f61cd9e0e47bf8d0cfaf26b741624b432dcc0fcbf56c],[]),(63,[],[]),(0,[0x1104a5fc7deb8424d6de8f4f099c2cc631777f0a812c88146d0ef56c],[]),(0,[0x337ead7313d9ae1d0cd63c2b3873a1935a2b0ccc9d59cc12d492f56c],[]),(0,[0xa6e30a2e9ca92eaedcec5c4e0deeffa2f6fba48e1076d003b44b56c],[]),(63,[],[]),(0,[0x36142290a527209a43e773e0fbd484388a02233e1f3bc933eb95f56c],[]),(0,[0x20c88c102174f9fe03efba7a50f2d81a4a22916d30ce120bcf6af56c],[])] c3 rfl (by decide) p80_12 (by decide +kernel)
theorem p80_44 : Through 8 0 d80 44 := verified [(0,[0x383a65829142f8b5df4b50e55f1b5791396b90c7b5339bef3a65f56c],[]),(0,[0x387d5d0906580fab9e54e3aa42ecb25e9026118094c578b30eccf56c],[]),(0,[0x1174c902479901167105a5e502ed469900b0f3610923596559a1f56c],[]),(0,[0x3b63019bf6c048649447cf054ecda97ce3077135285f61a5301bf56c],[]),(0,[0x34758980d3255b225b90d66824c2957bae42c2a2f5a55db52991f56c],[]),(63,[],[]),(0,[0x20303f4fdec5709066e7afbceeabe16a52f18c5933a159c66df9f56c],[]),(63,[],[]),(63,[],[]),(0,[0xd6344c4528881fe0806c62229adc002d4c2582374df2eba1ccbf56c,0x5a321b95696a168732a01da8e8cb91c01142301948753061f4bf56c],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(0,[0x3b6f2281653780bcc2631b5fd050bd2dec15577cc021015b4f17f56c],[])] c3 rfl (by decide) p80_25 (by decide +kernel)
theorem p80_62 : Through 8 0 d80 62 := verified [(63,[],[]),(63,[],[]),(0,[0x2b89e494c686744bb46bc2b8ddc5eb1ba095608ebfb6fde8bdcb756c],[]),(159,[],[]),(159,[],[]),(159,[],[]),(159,[],[]),(0,[0x1a6324b10f26044aa025a1f1337a2257719813dff022dbf850d1f56c],[]),(0,[0x12069c32d0b6c22baf42461d47ca2dc54cb789bb0bd2a85110ee416c],[]),(159,[],[]),(0,[0x38ab48ec94151e8f89d5bd6d40b9be2c45dd19410c35fce995e5f56c],[]),(0,[0x285aa053480e42595baf3121cf9b4ed3c213866549747b719ef3f56c],[]),(79816,[],[]),(0,[0xcb22ab2aa02028a719a028018decfb48a2960ff40e785bac91ef56c,0x36c06114883ff7e32d3af4df82b2e9ee51750a0e2c2e8d5af05bf56c],[]),(0,[0x4300df32767a59238e6a26c1061a6d1d81e043ac950130e04240f56c],[]),(14280,[],[]),(0,[0x2252251ec0675c0c51a7375b6cd7f07f67f238e3ab4adeecd6ccf56c],[]),(79816,[],[])] c3 rfl (by decide) p80_44 (by decide +kernel)
theorem p80_76 : Through 8 0 d80 76 := verified [(0,[0x1a572909ffdb72786b383cd926c309e71d10ad0374efbe13582cf56c],[]),(112584,[],[]),(0,[0x49541f67ca870aae30fd2dcd50223c9b1d7191448764cc1fba61f56c],[]),(0,[0x213e71d8311a01931d428c9c02b203401723122fa88ff8d3b458f56c],[]),(0,[0x7f74de22991deec66199c280c64dd39dc4ff61f8e3310bfebb0f56c,0xa504debe7085f33354fca2e376ded6877b34f984910539cb62a886c],[]),(0,[0x173c43adddb9a3636ca7862233705a19bc6edad527763bcfa436f56c],[]),(14280,[],[]),(14280,[],[]),(0,[0xebfa9c1e62e89e64b5ca2dd039b0832d863268ef362f328134f56c,0x1b066855cfc1ea162685bf807747af7ff08b7799274b6d3c4770f56c],[]),(0,[0x3c055baf04b5454a25093cd565384675bb1171abecbbed7acc8bf56c],[]),(0,[0x25d80415efe01fea9122a7c14a71a269bf70ffcda446304b2b2bf56c,0x46d6e068bf526db42dcd5f782786d9612eddbd1545aa5e3c5dd7f56c],[]),(0,[0x13800f2511bf95e8be05ae41b9eeb2b38537febe7900ab12435ff56c],[]),(483,[],[]),(79816,[],[])] c3 rfl (by decide) p80_62 (by decide +kernel)
theorem p80_90 : Through 8 0 d80 90 := verified [(0,[0x5747ccf74f44277d0356f5e9ed852a5f9d714d86d62fc1013cef56c],[]),(0,[0xb7d7b00fbfb378e4aacfd429e397c810659eafc43435b801e82f56c],[]),(0,[0xb57baee67bef6696ce9e54454075fd7284a4fb924fd87ae51cf56c],[]),(0,[0x160de415eaab79ef877b5bb58653bffe5692e764e2e5fd760541f56c],[]),(175,[],[]),(0,[0x126a4d286e0c49461342ed4a9ac9cf861aec8e39d7a908b0f31df56c,0x27ff1c4a6106a2c928f013788397b53393061e5bd22711174756f56c],[]),(0,[0x24378b9dcba35c62715692fbd90416dfcc61d96b86e5b5f81ef3886c],[]),(0,[0x10196488aef1514969573d941180b8cbb3ff3e1cf07766c93f0cf56c],[]),(0,[0x2afe7bda0a45700f481c0d8b77540cf2d7b02694e4bd2d895bf8f56c,0x10be2203200ca8f4eb14e2bc54a230e396450e155dee1e7252acf56c],[]),(0,[0x21be8070fd0bf3baac0a6027021f77b1d3da867cf95f1b147a8a886c],[]),(0,[0x3955c6d60df4daca37591de37dc03ff697e80448e47cc8639660f56c],[]),(120776,[],[]),(120776,[],[]),(120776,[],[])] c3 rfl (by decide) p80_76 (by decide +kernel)
theorem p80_102 : Through 8 0 d80 102 := verified [(0,[0x2a4d3c970b2fc8829d99fe1a3a7247f282a8c128396432dc1ff4b56c],[]),(47048,[],[]),(0,[0x8e317f24e73ad4ae81982be897764b8366c85052daff3c557d4f56c,0x2d5198a6034a340d6e6e9549ffc481d09195d43835a5eb8311e2f56c,0x314259ca510fb580f6c1ce48b4da9738ec05bb007b2dce6626e8f56c],[]),(79816,[],[]),(79816,[],[]),(0,[0x35f404ed03e11c9e88675f2fc04e4dade0834fa1862d787b0bff56c],[]),(0,[0x21771ef249db17a08baad7007a72a78c728142384584f41af121f56c,0xd15c4c214084ed36376de987b9e02053b890ccf0c1aaf90f5df56c],[]),(0,[0x1a904999fd9c3979ea14098217f704aa1d26459a85fdaf98c66af56c],[]),(0,[0x3f5ae55da1bca11ef04e04e14d5eca6029fa478206578ff783fb56c,0x3422189d9a2ed68e42387f726d5e825affd1e26931457b101f75f56c],[]),(0,[0x342360b1534c29dce459fa23d2351ba9692eaa0939aa1abb972cf56c,0x1d784833de45d42e814de8fa1eb747b0fd5bacad4131fad8cd95f56c],[]),(0,[0x36fa1d721c8241a3074da7c6ab79d5ae8d1e65e1eb292dd634dcf56c],[]),(287,[],[])] c3 rfl (by decide) p80_90 (by decide +kernel)
theorem p80_117 : Through 8 0 d80 117 := verified [(79816,[],[]),(112584,[],[]),(112584,[],[]),(0,[0x19550833afa0ede5294045e00a95a71b5ce6d6525adcdd14d9bf56c],[]),(0,[0x1cf109ae9f793f278db31311c6199725f6de493ee5978cac5e5f56c],[]),(0,[0x3608c1c3fb45cb0c29d9e734b5bbb81839c9b9aa0ed7b6ee0f0f56c],[]),(0,[0x350a72c02155ae74898715c698a9b0afb4df88c17585e9a15775f56c],[]),(0,[0x4348f49dc82ebeb76a8264bf192fd4cf9cc6d2ad98167780eea5a56c],[]),(0,[0x368dbbc7bda379b4c19a8502fab57659cd25f2b99df8401df97df56c],[]),(0,[0x273021fc70c14e42b8cdf8a693a44d3deaaccaef29130cb5a400f56c],[]),(79816,[],[]),(0,[0x3150264b39b85e7ad923a54596a569ab9c988d62ebe93161876df56c],[]),(0,[0x2db7bf19b6fc6aa91dad0e2100318e8607be2655bba39cf5e44df56c],[]),(0,[0x1356857ddb881756a73d55ccb8820cd9febfe3008cd86d1e556cf56c],[]),(0,[0x26a5985ceb53a628e31afb4d1b33698c964fdfbcca88d1015491f56c],[])] c3 rfl (by decide) p80_102 (by decide +kernel)
theorem p80_133 : Through 8 0 d80 133 := verified [(14280,[],[]),(14280,[],[]),(0,[0x32f991ccf7806aff2dd78f9e867cc617c43abfd2e7542ca0bc9af56c],[]),(0,[0x247a50f3f7facd93dd044bbd7ec1435418af24135d7216f950d1f56c],[]),(0,[0xc1adc5d62df15f34043aeb0a9cdf355d17f6674782af0226b1cf56c],[]),(38856,[],[]),(0,[0x1b5ef61f86e4b3e717b2d71731d0010bbc8047dbcf15405dec94f56c],[]),(0,[0x1b692e613e841462ac291a0a253236c18c148866891409cf1fd2f56c],[]),(0,[0x34586e21bc06fc0c7647829657440612eadb51ad44f1fe3ea300f56c],[]),(0,[0x1a5ec90c068bdcb9b9fcef34c68d130b6e587f724f1c919ce83bf56c],[]),(0,[0x2464539fbe5a65648d15ba0e674d5752020f2cb129cd9c267a52f56c,0x358e16343f3c48f5bba83c20f38865ebf3119decbaa359c2f97cf56c],[]),(71624,[],[]),(104392,[],[]),(343,[],[]),(104392,[],[]),(0,[0x30610cad59c28c12626df6b98da2c66cd917f5aecda691ec8320f56c],[])] c3 rfl (by decide) p80_117 (by decide +kernel)
theorem p80_147 : Through 8 0 d80 147 := verified [(0,[0x1187b383ca98201a88ab2d261f2e4f2c0e403b0baad24c9833f4f56c],[]),(0,[0x8d313b1830390a40f86e32097936883564f5f3eef4fe075b6b8f56c],[]),(0,[0x2c3bbfef76b8564f272ea20c1f17ff0907cef07c3d5af30d1274f56c],[]),(71624,[],[]),(0,[0x23fe0f148622dac870418198943e12c322a5850d452e69cd2f27f56c,0x41a5c750824f549e4922ccbf0d3db5d4f215e2970c50d09c26f4f56c],[]),(6088,[],[]),(104392,[],[]),(0,[0x3b9de6b3f8129a6fc44734659d84203bcb8b39ddd02394875623f56c,0x129c6fb5d9ca8d0e7eea8d0a6fdcca4d8e5d2205b090c5a8d7c5f56c],[]),(0,[0x14b0244ae77e2511724769f4d948ebc36358aa080a2179e264c5f56c],[]),(0,[0x11bb7ef47e14f0719acc9e693377bbb940c1a55f5458be1fbdd1f56c],[]),(0,[0xaef75b06082678ed67da69a91d7992a70cd7175bcf08c9c2e0db56c],[]),(0,[0x9996cf43da1a7db3f9927f7ce67c73698131a37cc285605c3c3f56c],[]),(0,[0x30b00c03f732cfc8742172775eb565df0637e6247c502694474f56c],[]),(104392,[],[])] c3 rfl (by decide) p80_133 (by decide +kernel)
theorem p80_161 : Through 8 0 d80 161 := verified [(0,[0x220fbdb45cd2275ff76f4465ae6b7d560f4160911bbf28d0979a656c,0x4c1cc3fd90ab2332b3a554ce6d029fd630f9f56295b7793f3780f56c],[]),(0,[0x46272260cd61a2bd9b5d79deade9daadcd7e41afd7c9268ccc5df56c],[]),(0,[0x308d9ecd4e3c73db6afdd784907050b54c440019dd3db323a86d756c],[]),(38856,[],[]),(0,[0x25dcc22581e839c3cc0acda16792696dfd845c4212fbb63445f0f56c],[]),(0,[0x3f8117a6734fc2c9803fbe9f8c72c6c496870e2de55394e5ae23f56c],[]),(71624,[],[]),(71624,[],[]),(0,[0x34db04f7f719435de63f188ec441b6e748ace64fbd696ecb09dbf56c],[]),(6088,[],[]),(0,[0x1a72f3fec827359837d4cc3b53f3eaa6c5b41a4f9278079a31c6f56c],[]),(0,[0x17c7b69b5912272abeb7c923d08b9844ff52ba9f05f21f520efaf56c,0x1a28e2c43e2cf0b8401e925191c5536a03832b91778896efb265f56c],[]),(71624,[],[]),(0,[0x39a9160b84addf8a4eb440fe32539c526e2cc32c66544a9a1e82f56c],[])] c3 rfl (by decide) p80_147 (by decide +kernel)
theorem p80_177 : Through 8 0 d80 177 := verified [(0,[0x4c352f2632ea0bb632a6b4bf3fd3260d0cb9f7e5abccc5f5ee60f56c],[]),(38856,[],[]),(0,[0x946dcf54776e370c89d83a4abf7b0ac2f3d5544dffda41f2279f56c],[]),(104392,[],[]),(0,[0x36bc354c0ea011c4bf849d5b2015d1196f3dcaa80fa981782b1cf56c],[]),(38856,[],[]),(0,[0x24ebf19cb061c8887e4ccaa521c7b033f2d2fb9d99eb5a6636b4f56c],[]),(0,[0x237355723102cb60bfec145bb16154b2cb8b0cce965ef7bd1890f56c],[]),(104392,[],[]),(0,[0x6585e5b09ab0a024b6b02d867b2575084faf3940a38dc9f7ca9f56c],[]),(0,[0x8f6c01ca6b54894ffcc8799a47da6e3467dca8808b44fad32abf56c],[]),(0,[0x6b81c693170d22af94058e41c8d47e1a7fee2a4031f7639e833f56c],[]),(0,[0x4bae58b6bb555da8e300d8cdbc08c30324ce62a71013eea2cea4f56c],[]),(0,[0x106d597fdaaf969fc9c0c2f72021fadb9fbc7a8ea1bd517f59a0f56c],[]),(38856,[],[]),(38856,[],[])] c3 rfl (by decide) p80_161 (by decide +kernel)
theorem p80_194 : Through 8 0 d80 194 := verified [(0,[0x39d5aa3576e4b4039cc18b2bcc3699e4be67f216e01b7fca5c7bf56c],[]),(0,[0x3a6ca14151e2e68d637bf88c9088b9289c3bed653a65c5ffa953f56c],[]),(287,[],[]),(0,[0x2f4f9b4247ce221125bde17bcc88f398c3d09b92705a333d5e07f56c],[]),(0,[0x2cce1e8414d2b29a9ec2b544ec14a20b9d1f212c87213188928f56c],[]),(0,[0xd6b753f33b554b6139d21e211abe54fa28ce2ea4b1ae56e8158f56c],[]),(14280,[],[]),(14280,[],[]),(0,[0x21d296beb9d5d0cf1a69af6d102144e3a20f2ad1de2ad512248ef56c],[]),(79816,[],[]),(112584,[],[]),(0,[0x391f696dae882300d255da79b57b79e65faa1b7aab4c806580ddf56c],[]),(0,[0x65809e6fe99490976faac81decccb465e9043c98a48b2279afff56c],[]),(14280,[],[]),(14280,[],[]),(0,[0x10657578aac4596158a7826f934cc82e2780564ab5b0fde837bf56c],[]),(0,[0x11cb3b86981fe9130beafbd3fc5c82946e3a54b9a925acb67df8f56c],[])] c3 rfl (by decide) p80_177 (by decide +kernel)
theorem p80_210 : Through 8 0 d80 210 := verified [(104392,[],[]),(0,[0x4532edc4bc8c9af6bb40d1cd76242cbb2945a4cdb5186b561f8af56c],[]),(0,[0x484eb9d6ebf0bc82d413b3467c766629b22c97298c6a515e382ff56c],[]),(0,[0x3b145fb1b0ed9d1d64894a12fd369c1fac70c49e0b426daed0b2f56c],[]),(0,[0x69f4bd72ec3af4f4b87e74870673d00e4a8cbf6c193455a246bf56c],[]),(0,[0x257cdf652798d77d357e76b610be2856b0fa3773ecfc5aa2c813f56c],[]),(0,[0x2663c6d3cbfa47b9bd8e95aa983ac90409503a0819ba2f6a438f56c],[]),(38856,[],[]),(14280,[],[]),(71624,[],[]),(0,[0xd8dce461b3e1f342054253b961af967393c2e9a885079925b72f56c],[]),(0,[0x14844ce2b3daee15b0b361a680b94b54691c8d12b2bfce2d8bf8f56c],[]),(0,[0x2135061b01629206116c1ff507cb280a9fea4b4b2fac30739442f56c],[]),(38856,[],[]),(0,[0xd1fc93e420582cdf3d0aa457a2b89eefd1726487932a20a4682f56c],[]),(38856,[],[])] c3 rfl (by decide) p80_194 (by decide +kernel)
theorem p80_225 : Through 8 0 d80 225 := verified [(0,[0x2c948a708c48cd1ade6ab60944c321de59b8d583ec28f3960f00f56c],[]),(0,[0xd5e8aee1f2c2259032000ca9ce0b24dc1ed56bbb92706cee853f56c],[]),(38856,[],[]),(0,[0x39e3fdcffc55bb28337a08a9bcc181ad9f29b7f3424c93fa86eaf56c],[]),(303,[],[]),(85960,[],[]),(118728,[],[]),(0,[0x28926d51b6d6274afb2e9807785751b622d88cb172549c27f4f4f56c],[]),(118728,[],[]),(0,[0x17bb29c5d235c42182dffd8d55c0173fb3debbcdb35457a1bfef56c],[]),(0,[0x5bbed80ffd96d7439fb5bdcc2ad6615213e7c6a214e1cecd42cf56c],[]),(0,[0xe7e13eb2b311cb06607382c7226e3c9d59816c72dfd02babd3cf56c],[]),(0,[0x2d94235c28d6a2db3ef1efc576565bc162252b909220c59f3ac6756c],[]),(0,[0x1b3e5a571bae9241d7cb8db147781fde5468a2aed959788ba4bef56c],[]),(0,[0x5f4288f20e13906022d21c58ec3e0e1c715ccbaffa8f3826d70f56c],[])] c3 rfl (by decide) p80_210 (by decide +kernel)
theorem p80_240 : Through 8 0 d80 240 := verified [(0,[0xf8367a59c4d3f0853206891d04c23d1060e0f8eaa706f245402f56c],[]),(0,[0x45fdf5786ed81e95cbb441d1a164d4571624f8c09a0421458bdf56c],[]),(0,[0xbb94112be58d3971ab7fb307329af1e88d1e720b53d16778cb2f56c],[]),(85960,[],[]),(0,[0x5c4eba9ebec430c283bb346d6c22853472cf1a1e6298323a5f7f56c],[]),(0,[0x4efa02fdc1002974124e8ed1e15c69934dc1015fd36f388bd1ef56c],[]),(0,[0x4b0eb004b546b18f1aed3fd2d74067883e0ff96f4c575a1728eaf56c],[]),(0,[0x93002f45b07bca5e626b59667f0f6146822794d8f37e85021ebf56c],[]),(118728,[],[]),(0,[0x12c10faf6e0328c1c94fd4111eb349705a0d4ff967071644c4b9f56c],[]),(53192,[],[]),(0,[0x43388d7bda3aa0f7d3aaf54524ba7eca22ab58a3a8e644ad0d19f56c],[]),(53192,[],[]),(0,[0x21a57c584f4110acb889ba508c022fa3949ad05a8c0b5ded88dff56c],[]),(0,[0x8b20d1db37a6cf58170f53f8a7cd477b34bb032d13dfc6b73a4f56c],[])] c3 rfl (by decide) p80_225 (by decide +kernel)
theorem p80_255 : Through 8 0 d80 255 := verified [(20424,[],[]),(0,[0x28c402d68557fe147967f8f82bd170df3956e08cb7588d666413816c],[]),(0,[0x3085c5d3b68c8d9c2b3d593c56b10f05d7c9a580c6b8213e2dbff56c],[]),(0,[0x38d22fbabd56a20054cece8a7609cbca3be8f3fefb391992da5416c],[]),(0,[0x3bf0b0041065fd250301c702892a6f091ae40fdfa6f06f4a3c24f56c],[]),(287,[],[]),(0,[0xc4964ba3d1c89dd00c4460df63755fdb91c865326ed4bc3c93bf56c],[]),(53192,[],[]),(53192,[],[]),(0,[0xa6e0ad281e3788849e3294da3e38cd24322623aa6f50c2fae7af56c],[]),(0,[0x4c699087607ddce740da6132b7dab35366733ceee96a8c9c1a1ef56c],[]),(0,[0x18545250d5f9fa692c4eed11a58b7522e2474b11e6008718bba0f56c],[]),(0,[0xc7c9f30209c68f7e854c780bd2a3685a655e9dd4ff8aa0bb4d0f56c],[]),(0,[0x1a0ff12c7aba3ee398bd191c68a862770266fff1edd727254d98f56c],[]),(0,[0xdbc29297e2f1f3edfccd33c19de81bcd971fd5b904c11610701f56c],[])] c3 rfl (by decide) p80_240 (by decide +kernel)
theorem p80_278 : Through 8 0 d80 278 := verified [(94152,[],[]),(53192,[],[]),(53192,[],[]),(94152,[],[]),(118728,[],[]),(79816,[],[]),(0,[0x2ddbda86f43021b6189361a274661899be4775278071d6b8bbf5f56c],[]),(20424,[],[]),(20424,[],[]),(118728,[],[]),(0,[0xd693ce5b2031bef62d27285bc7a810c7f8c6c085c16ed093638f56c],[]),(69576,[],[]),(0,[0x183250cb09942036d5b859a8b5ddc9e5e94430a8ed564753d931f56c],[]),(69576,[],[]),(303,[],[]),(102344,[],[]),(0,[0xf02ae1b247784f17517d124600932dc791f66b4eb5537c5d8b4f56c],[]),(69576,[],[]),(36808,[],[]),(0,[0x2ffd67bd92d18e17f6b77ae62215fe28a6a901636d55a8ca468f56c],[]),(36808,[],[]),(69576,[],[]),(0,[0xb681014c2b8b3b3bcfb05d05bdcc055f6bdb43fb81ec1adfb4f56c],[])] c3 rfl (by decide) p80_255 (by decide +kernel)
theorem p80_293 : Through 8 0 d80 293 := verified [(0,[0x35c7c7f85b1454bc8f3da92d1f2a1a9ef4d0e5a302c7050fad6ff56c],[]),(69576,[],[]),(4040,[],[]),(0,[0x2c8ea2e93a59f2efdc5c65df68baf4d4188838ab3f22ab9577c0f56c],[]),(0,[0x46d5c84738ae659ef8fc09be925779065e89451da2d28f11ca2bf56c],[]),(0,[0xf813405b57ed5581a49bd7388e78a80802820e0accc9e8c2339856c],[]),(4040,[],[]),(0,[0x3e4829f78fa41aa56e17ca4f670349c6071488aa21ed757b67cbf56c],[]),(0,[0x31a0eac9dff73fb9e8018358fd28f895712c361aa7aebb29b42b886c],[]),(0,[0x43c656436134591106484a4ce57ecb8d0614c1546ccfcca73d42f56c],[]),(0,[0x3c782ebda721db970fe00ab8eb234a5e9e109511d86612ddac85f56c],[]),(0,[0x1149f3bad75965f7d3b57e250123004a3b688478ae38763d7928f56c],[]),(69576,[],[]),(69576,[],[]),(0,[0x3c70eb64e09a92cbcbe12ce89fdbe44ca0d83b80c44b6d476ae6f56c],[])] c3 rfl (by decide) p80_278 (by decide +kernel)
theorem p80_310 : Through 8 0 d80 310 := verified [(0,[0x11a65283d277a5573fdbda54e7678b048525b981e3ce08ba0bc0f56c],[]),(69576,[],[]),(69576,[],[]),(69576,[],[]),(36808,[],[]),(0,[0x497da758eec644098b80f40e47613e8db020d5d064cf6a19e0e8f56c],[]),(0,[0x1878a198cc6b3398fa2884e129b672f07b5a0e3e8d5855556991f56c],[]),(36808,[],[]),(0,[0x41aa36a9c84362e2e8774a74cec4de6c4dc349552a73c55c7cf9f56c],[]),(0,[0x1682e5a680ede45db7a1d543385b31ef46e0cccc3e5b053c9361186c],[]),(0,[0x1c7bdb25e8dc310fbe2a5787e62ab6cac9ff4a7b04f1e163ea7cf56c],[]),(0,[0x85e712764340d9299165814465efb070dc429e96f98facf1b93f56c],[]),(0,[0x224c1de070e303eb0ec2b22ed02c6470583a480b749c1f9e10b4f56c],[]),(287,[],[]),(0,[0x34854b1667ce9ea6bfd8eeecee3632cff6ec1e37172d68a14b6bf56c],[]),(0,[0xad012c0d70a3e98001584809fe7348a2af13c13d0d547b3362af56c],[]),(69576,[],[])] c3 rfl (by decide) p80_293 (by decide +kernel)
theorem p80_327 : Through 8 0 d80 327 := verified [(0,[0x48ffb2f791ce400dd00d6c65afbc3ea2adbfe45531fa4f18c354156c],[]),(69576,[],[]),(0,[0x4a4bdbca2e0b34ad2a773f5ef9f00897b0a1f3894b1e466cb20ef56c,0x3abb690db2987fffff45a1846d109f544cf5979f20e4329cc4ef56c],[]),(69576,[],[]),(0,[0x2e10401c8ff1c0488d993fd1521977f0ac1d2d61c379b56c9d5cf56c],[]),(0,[0x1830a74c5b0e54842409f5c7b63f45676a705bc2f4ac7d917500f56c],[]),(69576,[],[]),(28616,[],[]),(102344,[],[]),(69576,[],[]),(69576,[],[]),(0,[0x2827e11b97805e5806c1542c896ef3cfc4748e6b7bd7dbbc6632f56c],[]),(0,[0x3dad195483133d22ebba78255b5714f5a4213b2ab27273fc946bf56c],[]),(0,[0x11a991aa796ae3153fe1b082d493fe7bac8c7c93f9d294c81c9ff56c],[]),(0,[0x4808431b8fa91eaeb790dbdeb6022ca38dd5911053c22af7f7e8f56c],[]),(36808,[],[]),(0,[0x440d3a9e82566af08a43a792987d6ac4077f16aa489b3ebe8757f56c],[])] c3 rfl (by decide) p80_310 (by decide +kernel)
theorem p80_348 : Through 8 0 d80 348 := verified [(69576,[],[]),(69576,[],[]),(102344,[],[]),(36808,[],[]),(0,[0x15a7b1b555c45e574fe537632f03a7b1747b8366ce66e4cc4d94f56c],[]),(69576,[],[]),(20424,[],[]),(118728,[],[]),(0,[0xb47c45cf5aa3a00591283fde34b2e7b5458b658b3648dbd9a6f56c],[]),(20424,[],[]),(20424,[],[]),(69576,[],[]),(0,[0x3b05b34f97abe08104b1056eb672d763726d4e706ca3d3052583f56c],[]),(0,[0x243d69f0b541adab66c9e5dc0851ecd68ad9890ae59c1199a118f56c],[]),(0,[0x54ae9644292a702f1690e38b2da1500dab79e3768f15ee65285f56c],[]),(0,[0x17c11efb839f6fdd7a5affd89a85f80210dfa0f4e0838458e810f56c],[]),(0,[0x15d87e13cf624deb1d46d749481cd1b1bc6eec7736068a94760ff56c],[]),(38856,[],[]),(0,[0x24f4c9ea941d7bd048279d27432f3ae031e9bdbc2863656cb9f0f56c],[]),(20424,[],[]),(69576,[],[])] c3 rfl (by decide) p80_327 (by decide +kernel)
theorem p80_369 : Through 8 0 d80 369 := verified [(75720,[],[]),(40392,[],[]),(40392,[],[]),(0,[0x22a3c120e736b986022f2d0ab61b9c459d5488061277be29efedf56c],[]),(40392,[],[]),(0,[0x288a0c1257e6aea4f51e49a80360922ff7e208693675a5d1e31af56c],[]),(0,[0x4b96f51420bbc9ad5c9008904bd4f8068c50080684bd52aa32def56c],[]),(58824,[],[]),(0,[0x4bce35bb31eef224ce9055706663a9b841a4e66c287b5328791af56c],[]),(0,[0x20398ecfd9899884cb0ff95acc53535e552806f7e587bdcc2c82f56c],[]),(0,[0x145074412d1ba2cacd1d3916bfd6f21cc617b5ac319bb50a2b1af56c],[]),(107976,[],[]),(58824,[],[]),(107976,[],[]),(0,[0x8114f0189052a1629e62736c12510b2e0206721b234e8c4b1c3f56c],[]),(0,[0x1a9d7c4c5e81c0caac231a2c2fa73a984284a0730217ed6cd25bf56c],[]),(75208,[],[]),(107976,[],[]),(42440,[],[]),(75208,[],[]),(42440,[],[])] c3 rfl (by decide) p80_348 (by decide +kernel)
theorem p80_384 : Through 8 0 d80 384 := verified [(0,[0x3982e4d11af6635141ff430cf02e9a021a0eaae2fb83016f4b46f56c],[]),(0,[0x3414d504362d58afede3f38681fbe6f46f705559debac32dd653f56c],[]),(0,[0x167330c4572392359ca50e1d700d1f94d46064a8304d5a8c1915f56c],[]),(9672,[],[]),(0,[0x48302d6e6cfe9bfeca7933a7bcbf80e612ad04fef4e2796926af56c],[]),(0,[0x359728b4d20d0f79e7fec0d87afc0bd56fb7d51df095a08a3f1af56c],[]),(107976,[],[]),(107976,[],[]),(75208,[],[]),(0,[0x3e8531d10d48902c6786230f514e24fef3f6aa68caf065bd2a2ff56c],[]),(0,[0xc007049b4a3ec4f43c1671de4d7dc9a2970a07ef911ad147c11f56c],[]),(58824,[],[]),(0,[0x321deb259fe089e7b6e12df845fa4963096a139b0ddbc304b47bf56c],[]),(0,[0x1e6018de5a6dd8587d168eb0e7f83c1612bc72d779046c3d9e26f56c,0x347018a8e4d916d4a4787315df7b967224f6af1bdc1a6b70c12bf56c],[]),(0,[0x2f7c9c3b9f138c79bdfc1041b3ea5ee518b88658b5c7abccb8e9f56c],[])] c3 rfl (by decide) p80_369 (by decide +kernel)
theorem p80_405 : Through 8 0 d80 405 := verified [(0,[0x1cf0d5b8c19ef74cc917e321389bac23d4dde75172ca4e95a260f56c],[]),(0,[0x383057390fc938bcb844fab41bea8759cc83902bd636e86b3c96f56c],[]),(0,[0x1b9496d1ec4183b40079ce4d2251fdd93fe7c039b102ab78b70f56c],[]),(107976,[],[]),(0,[0x24eb40b94bdba24540ad85877ebaef597d8c335fc49cd805f862f56c],[]),(75208,[],[]),(75208,[],[]),(0,[0x4561f87d430c64867fe43fdda7cc3ceb9b4e4abe93d17bbcdbaff56c],[]),(0,[0x3705b8bffb300de8762f9cb9443f91687ba3ca58ace41669cc3ff56c],[]),(107976,[],[]),(107976,[],[]),(107976,[],[]),(0,[0x2750aa4e1075fc3c199af382847a6628b723d58e3beb1442b9dff56c],[]),(107976,[],[]),(107976,[],[]),(58824,[],[]),(9672,[],[]),(107976,[],[]),(0,[0x6417dfa38b4ef2207463e5ebedb0ae4424c7a2cd6c38572753df56c],[]),(107976,[],[]),(107976,[],[])] c3 rfl (by decide) p80_384 (by decide +kernel)
theorem p80_422 : Through 8 0 d80 422 := verified [(107976,[],[]),(0,[0x4490901a2f21b662fcf0edeb64aaf8a2172f5b51081048781306f56c],[]),(107976,[],[]),(107976,[],[]),(107976,[],[]),(107976,[],[]),(40392,[],[]),(40392,[],[]),(107976,[],[]),(0,[0xb9014625bfdde1c351473d38a2169b130358a05accb5190b1d5f56c],[]),(63,[],[]),(0,[0x3492f34bfa5a156beab75ff694e3df531d652473e4672e1abea3f56c],[]),(0,[0x1a62af7ef7c882344a968652c2df920865c323f20f1f3892831af56c],[]),(0,[0x2e0e4662fd84f55c042c382d53fa45c5004d6c10378b7d8aa1a3f56c,0xde8b121a5522f762bb40fa5b463c018593023fd5abf0ef80ce8f56c],[]),(0,[0x3187b8b46b64add6903a63b4b6c59c609545f2b2aac6ed14fdda356c],[]),(0,[0x282534f6a67c14df4b88399f0b21a2bee8ce3f6ae80e613dddd7f56c],[]),(0,[0x48e3c497cf363db36f51a3ff88fc67e3ab743dbec119684a4be7f56c],[])] c3 rfl (by decide) p80_405 (by decide +kernel)
theorem p80_436 : Through 8 0 d80 436 := verified [(0,[0xba22d8e0288cbb95ecf00ea1df41c9b108e6e8bd5fe45883ff9f56c],[]),(0,[0x5c3aa043dc33575ca1d9f345a070aa5bff949d0863ea23b61d5f56c],[]),(0,[0x11a8d29c2734018f917c1557b0a0ec287cf8e0e868c9bb304286f56c],[]),(0,[0x208e62b7e4ecaf7d79033e814331746a6161062777f095f3ab28f56c],[]),(0,[0x6aeedb22c307d0ffd22310aae9c25f7e497048a69fc3437a7a4f56c],[]),(0,[0x42c1a63da465a008025f899669ed6b1d57e2d81cccec4f7ed488f56c],[]),(0,[0x1146db4377bb0951cb2520837a2034e9c5a2528fe357cb294487f56c],[]),(63,[],[]),(0,[0x34ec0ffff3b74f8966d700482554c8a427f9f9826a740b21544bf56c],[]),(63,[],[]),(0,[0x363f6927f91b895bc0dca277be752b16b46fe1579d75fb9ca873f56c],[]),(0,[0x3860113975afbbeda18353c6d6ad4952d4dbff316809d97eff35f56c],[]),(0,[0x2d93d54a1bfb93e4173708f3b29fb1456b92460a34864e13c6c0b56c],[]),(0,[0x1d0c31c178f9a5c5370cf7c40449309d13873ae74fe48b56f037f56c],[])] c3 rfl (by decide) p80_422 (by decide +kernel)
theorem p80_444 : Through 8 0 d80 444 := verified [(0,[0x406636de0cc023abb70e28f615894b5c7d16526706529a36fb6ff56c],[]),(0,[0x1e76ebc350cb2233c844b65eb4d1e3af6924e2c83b19fd4041d4f56c],[]),(0,[0x13624ccbdd3c12148b4699b543606c30088ab5cf74205c2688cbf56c],[]),(0,[0x39eb0e2d5a64ce7a2a12cb9002ca9dafd9a0dd68b7177e5a8c00f56c],[]),(0,[0x29064120fcfa3f6102fe030a25b789f85af191a7ed2e7d19171bf56c,0x33982fe0e62544b2c00ac28bfe66093c61b9ef1f7ca3dcf8ce54f56c,0x293e991b43a11a9c839548f6562f25fda7b383cedbe8c5012328f56c],[]),(0,[0x3cdafb10c56f3ff44bf54f66ac06ee0624aa5cdaf01eb123c6c4f56c,0x1159683d5a889534bdcb74f95ec74179b15f675957e79c619308f56c],[]),(0,[0xcab61aac0ec529712546e7120c4c109670a968f34969aacde0f56c,0x3e416a73c03177a8284c11b992e745e92cad7bb1cc093dbd8eb1f56c],[]),(0,[0xbf81bb0982e965c798cddf5c1266b33046a19fd5bb42618e6ef56c,0x4874d6785c9fbd4a2c736b05d58def892d1a58cfb61284482dd1f56c],[])] c3 rfl (by decide) p80_436 (by decide +kernel)
theorem p80_448 : Through 8 0 d80 448 := verified [(0,[0x8dbf88c969c9dbd715122cdb9dfe56402b5704535bf0eb73824f56c,0x11db2b9cad86352ae3bdfd5e558984b758a05ce1240ac39d1ad6f56c,0x21633b824c9d2089de3764243c03aff0cc5c9caff005ae773fe7f56c,0x338ff052cb811695b72939c8cb8664d66c2221044353ecbc4654f56c,0x49ad03cb4ca925649a7c5ddffa261386705d05691328637edda5f56c,0x219f2e09746b31d8e080758010567736426122c8afc69b2e9e70f56c,0x3406b1575d7344738219ebf0122bbb20b16c8af22f680498101bf56c],[]),(0,[0x383f56a8073f70002afd2baa22955ec574ed34587b47c643d526f56c,0x27f7f7937a273b87cce89535d992d6a477e4ac5036f13340abd3f56c,0x38463511917728673c8dff23f16a96a4d9e0a05923255ff800d5f56c],[]),(0,[0x203466d0b402f17483c5159988c979d637ac9774131b3ab4ed41f56c,0x163cb7a3ca4545eed6f11898693fcd656eb48c0cde24212524cff56c,0x367159a17ab2d003e8127ac69667bd5f31223b5eb81ab3da8db4f56c],[]),(0,[0x43454e84b364888a2d8cc5335efb1a1da478ddc8e2dde85a78e0f56c,0x44bc1148113cc9903d41f9e18c308411e6a1403e0b6d8331833df56c,0x9bc654c8ec0c4820130c032cc42a28eb44500c6c2965f22183bf56c],[])] c3 rfl (by decide) p80_444 (by decide +kernel)
theorem p80_455 : Through 8 0 d80 455 := verified [(0,[0x386066788026e746cf2fc81455564eb1c32703c173bcfdd61a88f56c,0x164d4723bd2fb1e7e8e39d18255645f1455de9f7687056eab787f56c,0x1a3c98e4acdd78c0946bb76f1a8aa37f6c955194589f2e75cf9cf56c],[]),(0,[0x384ea2af38d09db30f71023a35973abac07f3a9fa7e4b9467ee7f56c,0x369403b8ebf76491a255dcdf2b7750267d52f288b18d80d4be13f56c,0x2062579fe24cc8d418bdb8c93e6a8c12eafab189c71d25cb0654f56c],[]),(0,[0x456b6d361a9c72fe536f6232f5c888a2142440625872a5a79803f56c,0x8aba4e00bfc6501b3fa6304ab70daeba4974a7f9bf33004a9d1f56c],[]),(0,[0x1ee07038481c95f58b3e8dc310d8d154e451526a321da75f95b7f56c,0x3831811e542b1685f7d826702695e8de12c011bde7d1eac46b51f56c],[]),(0,[0x3954229d4986050f2dceb21f43f35be27b2b871d3e9434a5a330f56c,0x135676d9bdb63ccb9a94cdbac506476a86592645e38202cb2710f56c],[]),(0,[0xa2e0ccf44be305dac14ec130406113db37b2a92762a032fd492b56c,0x8eb28bbe66fffe91d7e17bda8401c474ea54aaf2c8e111bfed0f56c],[]),(0,[0x1e89b5cc6df96e5fdedf1d1bc14b5de08ab25022e14bb3894f68f56c,0x29242cce36c25ed8255b53b439e3159faf86f822f56c8db88551f56c],[])] c3 rfl (by decide) p80_448 (by decide +kernel)
theorem p80_467 : Through 8 0 d80 467 := verified [(0,[0x219051357ab1d99a38da6627eff5790f328ed994dadf0a753565f56c,0x46e4a7543f2817e6e29f09c0ba397a58f754671b060097e9461f56c],[]),(63,[],[]),(0,[0x35839f7d60d8cc810b1cea7c3fd08d69a6548f6fd53b7035b6e8f56c],[]),(0,[0x1d76ca49e4e9ac976a82cc81a39341f8600bb1ebc2fe69dbb8c1356c],[]),(0,[0x38e2113bdb52a4158014a751e32e67e0e1b6497b8dde73ae0dd3f56c],[]),(0,[0x3869edfb27cbff6e778d1910507eecc869c7974ab181b12ff68ef56c,0x1a9bac30513235742b4fc9dacb105dd466f0487abbd2b5427f78f56c],[]),(0,[0x303134bee83f7669fb11e5cd82e8f7cffe38502b8aaf6097fe60f56c],[]),(63,[],[]),(0,[0xfbc8611c98d3d845463270f5becdcc3e1f544d4c97c59e8f8c2f56c],[]),(0,[0x2fa7fc302fdbcf63b36bfe4115e1f4fdd1a651ee8abbd7139727f56c],[]),(0,[0x22635c8d06db311d5596c8bd49882e0185a7e91f3b1aee18aed0f56c],[]),(0,[0x1b6d4465be529273fbfb4396de7bfb39fb283ca5e810db1473ff56c],[])] c3 rfl (by decide) p80_455 (by decide +kernel)
theorem p80_480 : Through 8 0 d80 480 := verified [(0,[0x44c48c7f3ba9a003788f3bc4d881e963bfbab079f3670345c062f56c],[]),(0,[0x302ffc76db629e3005f5693f1a3f3744dbad361b94a6757d4563f56c],[]),(0,[0x3e2bee8af73817d239cf68b359aad4dfa671704626b552de6c2ff56c],[]),(0,[0x104286212b2f44376d6083ae6d960c8623d98ad332f99bb50beff56c],[]),(0,[0x34504e489da4f42e4bb97dac0850c8cdffd3fda2c6f5ae80a337f56c],[]),(63,[],[]),(0,[0x2e5ae8adf783cac39fb1099cc2730c6b3395128e78977a1f30bf56c],[]),(0,[0xe72fb490b12f8e099d4ee0b7d10d7f31186566c930358808d5bf56c],[]),(0,[0x1124c0bcfede402b657b522e2128b3783e1a0e271a63f0a5faa6f56c],[]),(0,[0x2e68ea1660563035c2f3213cc868255376f35f1e36df7631ed40756c],[]),(0,[0x34a6a5c377ab835ed9b6637d557654fd5bed2679583807abbd86f56c],[]),(0,[0x8e924bc63906cb210661022eeb9d5e673e0e57697ac3e9226aaa56c],[]),(0,[0x3a6ded898de1eb4a3ecd9d7b841d292d0864db3609946c0d70caf56c],[])] c3 rfl (by decide) p80_467 (by decide +kernel)
theorem p80_491 : Through 8 0 d80 491 := verified [(0,[0x14ddba0320b6318599f37a2eaccbe41f92ff4dd9e3922cdb5c22f56c],[]),(63,[],[]),(0,[0x3c62a6eb8b50516105f2ca23e40646b0acfa36e2cc19c007e393f56c,0x48e4730e1d0b390f1248f7e170ca8f9a6722740c92840ad3476bf56c],[]),(0,[0x1ef335ffe87b15a4ca26798274782da63ea2f4f28c200a403b02f56c],[]),(0,[0x3adc60a05deeba25df96ef4b760cbefabf363b94259726aecde5f56c],[]),(0,[0x3e4958b22ebeb3d0e6551c48293bfb73c9a00942eaedcbffbd10f56c],[]),(0,[0x21416dcfcf740540bd4f1f1db5d3bb9dc5da194ecc7ddcdf9cf0f56c,0x417d1de04c1974588547aab3cfc3c9f051417e5bb410f9fd8154f56c],[]),(0,[0x1edd31a0fd9afc16360cdcaf41df19e6a8fbbd6aa97c2918a863f56c,0x907d7e0b60368cc647bd5a1746f946181ca039229df12770a78f56c],[]),(0,[0x34246a1d73947bd0fb7ab5428afe4a0bd40b944da825b5fbd0dcf56c,0x3d7cb328da3d2880efd6d1f201bd84525f4e3af08273c72961a4f56c],[]),(0,[0x356030ddae291cd0a5b8457dd0e582a9c63f4a844551387a8329f56c],[]),(63,[],[])] c3 rfl (by decide) p80_480 (by decide +kernel)
theorem p80_501 : Through 8 0 d80 501 := verified [(0,[0x31538b42690a9d9559896768e802dfada06a73bfdd0671d6b454f56c,0xeebf458787b90ffb36aca2bf2382c3f7f17c5fb83cb808c5febf56c],[]),(0,[0x35e9e46f25c571bc2402eba5d6177517e40cf9320746d4f4d3b8f56c],[]),(0,[0xa4b7d05e697fa4ba69cd64496d226588ac622f66c06f08cad9df56c],[]),(0,[0xf7e368b99e44f18ed47847f1446fc5d95ae322b4fbf461c0ff7f56c,0x6b3fe2633e08276e8d79587568a9ba7548328a25a62b1d0c7c3f56c],[]),(63,[],[]),(63,[],[]),(0,[0x104da46c0481a2d4adffb3dc7fb0dba851ed59306ac79ac714dda96c,0x3a25df185e99f24fbf8981f4f44717a2aa68c48c2e395c5fc0ecf56c],[]),(0,[0x3527309dd0c665a0f7d3d229107fc3650ade09fff76d821d8b8df56c],[]),(0,[0x3b3350436d27f8478831a68cf318e00f16a117b029a177409975f56c,0xefecef409421c5db8b754ead4b24c7b5c8b7d7822b0c3fcc238f56c],[]),(0,[0x2db1a5101b8d4a868fd18300de0efc4c1262b92331042fd8fa90f56c,0x40dd75febeb25b771e94127ff72bdecc046058ce5b69b8a6f631f56c],[])] c3 rfl (by decide) p80_491 (by decide +kernel)
theorem p80_509 : Through 8 0 d80 509 := verified [(0,[0x1c806f70639cc41e874d523cc49b158033d50c1dbeb28523fbb7f56c],[]),(0,[0xadbc4d72e8d45a55b43ba1211a9d2f4fd2197b4f5193e9ae64f56c,0x26957cf17e2bcbf59d6e3870117ae5148724d2aeb7e698e9f673f56c],[]),(0,[0x325f3e067a1c1121666df40d321ba0eacc5b65be3dea9ee0816bf56c,0x1d949b753cbf29190dac959017d1cb19843e8978236efff19e2cf56c],[]),(0,[0x1bc5764fdbd8177eebc85373bbb0f8ffb8d87b6478298905a0e3f56c],[]),(0,[0x26bcbe08797aa8199904940b70fc0f89bc8360c16e5555164c77f56c,0xadc29ddb500c66e7eca769aba1ba6449a157db80f3b50cca53bf56c],[]),(0,[0x86c279fcc3d0c5edc8a5665dfa1a1e0f06dbad1f180713e2267f56c,0x342d3834a1952d88eafee1ac14a3ae5292b8a2d56a767eb16a48f56c],[]),(0,[0x3e84f829af5ae79c5377bc30c327011eb09311e2a0e54df7b326f56c,0x1867859da9878af7a3f2d530d06c6b20b78fc7d19685a1d7b777f56c],[]),(0,[0x36273f762a2017ab8d2b9d920a524a95840f0b3da6f0778629a8f56c],[])] c3 rfl (by decide) p80_501 (by decide +kernel)
theorem p80_521 : Through 8 0 d80 521 := verified [(0,[0x28c17782d315ec2284c0852b0b0c84707197be4a42e931e8c214f56c,0x1ae36f439606838883dee349d1b05918da7c2aa55ebedd01db82f56c],[]),(0,[0x1a5eb6f3f4fdab0172b4c2b10166dcd530b200362010b705d978f56c],[]),(0,[0x1c84528a177936643fbcc8f01f7db5b7fc48ffc12c2fa68992d6f56c],[]),(0,[0x15f9cafb5cb59c353889e595bcc6d592843705809cf5b5937e31f56c],[]),(0,[0x1e333004fe1f8d5d9088c0c9f0d5241be0907e5b91da679a7668f56c],[]),(63,[],[]),(0,[0x229c39d09ea80aa02adf7c462317054d81cf55da4a5d8580ae24f56c],[]),(0,[0x18d3166025c1320239253d413865eb043c034e511a7fd3e64a6bf56c],[]),(0,[0x2150e08afae0e6e67e880d6a3a14884fa3f64831e42fe3fbb584f56c],[]),(0,[0x118fa14161d1af0e8c3258ff9e7d3df96ee2f24d316b5a5b390bf56c],[]),(0,[0x7fc086a154c06651ba488b8bbf6dc088148b80040e3b873b476f56c],[]),(0,[0x144e068eb84d9ae0e6a62b666f49ba14ccc865f530dd2b58799af56c],[])] c3 rfl (by decide) p80_509 (by decide +kernel)
theorem p80_535 : Through 8 0 d80 535 := verified [(0,[0x35a5cc13e5f9db7001d29a1c84758633c78a94855ef98d6d9856f56c],[]),(63,[],[]),(0,[0x119d0cbc421b4d2e3092f3145148f7091eae90c9ca8fcc51988bf56c],[]),(0,[0x4b005955349af35bfaee20f75a69149511046000f07f0f959d6ff56c],[]),(0,[0x39b91a68184935ea2bb0874b70df95637b65894c2d3ceafa8433f56c],[]),(0,[0x219b237f019a469e0c9c9ecae0afe39e84c3c40cdedfe230a43f56c],[]),(0,[0x16b1a60763b7c0707f064d7aec212c5a18bad1f744d1dc680650f56c],[]),(0,[0x13a2409e60b3e6991718dc16ca08d3cb307c3c10bfbe8c150bebf56c],[]),(0,[0x3b6fbf8f623885acad8252734b72917c63839489844ffc86f277f56c],[]),(0,[0x44ae0f3c6ff0bd37cbc4e8651cf1f382e2a8f30998ab6af2efc8f56c],[]),(0,[0xeebfa00267c9cd6279034263ef23eab2f36e811ad1dda514aaf56c],[]),(38344,[],[]),(0,[0x1665ef948e3895478be58201fcd8d3d0afed95042b863f4db7d2f56c],[]),(0,[0x4054d3dee35bc09a3df5f80e8aa13b62beb4cde0514b73b7382f56c],[])] c3 rfl (by decide) p80_521 (by decide +kernel)
theorem p80_548 : Through 8 0 d80 548 := verified [(0,[0x2e00a313b54bf9de5eb7693c3cf58e42b55b94ae699d3deb1061f56c],[]),(0,[0x19f136ef567bacb938ad282a33e194a53916ee10d13471f66fb3f56c],[]),(24008,[],[]),(15816,[],[]),(0,[0x21304cda44926bea90b4a707fd1018d2dd6e5a8e2d1e6d02bc77b56c,0x2af0aae29f61668f08f65ab0b8d88edc6b6218a21ccc1efba265f56c],[]),(0,[0x36aeb8850c86796518a20f28d7e23fda62239cbd4d1e91f9237bf56c,0x394c5fc35671e0880d896b7697fc8eb5de06dcbaad552808fc74f56c],[]),(114120,[],[]),(0,[0x1405bcf6fd627017179aed14f2933d7d84fbe0977460aa4030b3f56c],[]),(15816,[],[]),(0,[0x34f63a3fc0a78671dbdfe365b65dd361689de6d37702b4173d4f56c,0x856c8685a6e3f02e614d0f84f4d300c77a9cf42079c346d68f7f56c],[]),(0,[0x36cd311a0e5e51b34625d7f2dd8091354bdbd386c4d82479948af56c],[]),(0,[0x36ab1b477dddde23464b50489089e5bd776fe0fc5063c2b30382f56c],[]),(0,[0x2cc5cdbc2db99615e86b1c0d0e3b2d2f640b81e4b384a1df4e0cf56c],[])] c3 rfl (by decide) p80_535 (by decide +kernel)
theorem p80_563 : Through 8 0 d80 563 := verified [(0,[0xfc8f675bf2c96bfc051041b66b4c34448e77752886521156ea2f56c],[]),(15816,[],[]),(0,[0x26a3962d60c62340c9fcb60e7549e654a20d46612a4a217ea30f56c],[]),(0,[0x4a671d30b4fb7e798fa225058fea1b2b195168e7f10bca461ff6f56c],[]),(0,[0x28570a681cefcef31489e528db728442b6838bed78b809dacd4ff56c],[]),(0,[0x15b6325b3f8ebf884604455d62848be89fe4f4312b0dae72ec46f56c],[]),(0,[0x3616f9c1beeae5e8f9327475448d24a5afc49a6117ba17a5007bf56c],[]),(0,[0x21719c2c3a642a939e4473a28251de2209e5e9b4ac284d427dd2f56c],[]),(0,[0x13021af92ef8b39dafcace48b39d7db1b46ccc605785db20a481f56c],[]),(40392,[],[]),(0,[0x63068b88b4d07058331acda9d8968ee17a06e378b514c888b63f56c],[]),(0,[0x188ef2f58ae14b53a690f0f7046f9c5420e2fc41f78ae70b3c7f56c],[]),(15816,[],[]),(0,[0x2d9f36e71631973878eda5051871aa466e05334bbeff1bbc282f56c],[]),(15816,[],[])] c3 rfl (by decide) p80_548 (by decide +kernel)
theorem p80_578 : Through 8 0 d80 578 := verified [(0,[0x425bdcdc7af05f70aed03a006235e6f7e4e44d79ea283cdf157bf56c],[]),(0,[0x4397cc8d8746294289f62631c6eee608379aa5a7cdf9cca24897756c],[]),(0,[0x8aa2a2fc04a16aebacd3a130e29a7e599db64fc74baeaabd00bf56c],[]),(15816,[],[]),(15816,[],[]),(0,[0x35059e9a7d7117cbc265637ff9228abf0937973ba793b55515c0f56c],[]),(40392,[],[]),(0,[0x47b28bad9fffa4b6612fe37c059480786a51e2638dd592a69023f56c],[]),(0,[0x1f44004073942af5e62c6286b916c9b07c18b15177ff84e02861f56c],[]),(0,[0x25115a970a1f3b1783d8018e5603677c5b4197ba0e4b474e7c97f56c],[]),(40392,[],[]),(0,[0x327fbab2bcac58626ea42b03ef5b488a0d949ba1bbe0da334f4f56c],[]),(73160,[],[]),(0,[0x103104c854018592fcb49bb53df1b288c16f9ea54492643d963f56c],[]),(0,[0x3b192ad64ae5ae58c962a0e0f1df2aa40e2ddaffdaa8d36c5d5ef56c],[])] c3 rfl (by decide) p80_563 (by decide +kernel)
theorem p80_600 : Through 8 0 d80 600 := verified [(0,[0xf8d1cc7751f9462b1ed6b574d6157a76b19ec51b67677baa826f56c],[]),(118216,[],[]),(60872,[],[]),(0,[0x29430db22d713d77e82b95dad7fae96dc6434328e6f56dcaa017f56c],[]),(28104,[],[]),(101832,[],[]),(36296,[],[]),(0,[0x1cb16c10ac59f90bd489302df77192b9591902a8b0a91287f73af56c],[]),(0,[0x26df593f0d15c40f4ee3a3b290f09d80b0f6b5660082338b43a7f56c],[]),(40392,[],[]),(3528,[],[]),(3528,[],[]),(0,[0x394dffcf55e884b88ea193e7bcb900ccdecf7f63843b9ebcfcabf56c],[]),(0,[0x69645ff9d9b2b781b37ba86363b24ba1b92b0c255069a9c89e1f56c],[]),(101832,[],[]),(0,[0x1f99dc3f68067206c92423a5e6e1a9ea2db59dd10e1dabeb9fbef56c],[]),(28104,[],[]),(101832,[],[]),(101832,[],[]),(101832,[],[]),(101832,[],[]),(399,[],[])] c3 rfl (by decide) p80_578 (by decide +kernel)
theorem p80_615 : Through 8 0 d80 615 := verified [(58824,[],[]),(0,[0x15c08bceb21fad050fcdb4c195d0d72afade01e0edffd23b69e7f56c],[]),(0,[0x38e7c4ea24b278b1a32314128aba9a06e8d4d0c594d0cf95c233f56c],[]),(0,[0x34010e6ed0483b39617406f3eebcfa76b91cd9a51f0183081efdf56c],[]),(0,[0x28c2b8d64eb7b83d91d6723c60134a1073e0b915c6f5c2708a93376c,0x4b8bbaaf2a609f5935365cac17c08674a01bf3045b46dedc7043f56c],[]),(0,[0x17379c9a9b58752fc427626474efc3ea471c2fcca044aa003f85f56c],[]),(0,[0x336b2b8c97ebe3b3b03b3d92e2b65768b9ee7df90974f0599287f56c],[]),(159,[],[]),(75208,[],[]),(0,[0x8907809d910e1ee73612a44ec2a1e410d0036fe0a1c50e334eff56c],[]),(107976,[],[]),(0,[0xfca0be6737644451dd6ed67eb10ccbc36ece45c1ea9dfe2fc46f56c],[]),(0,[0x11425d7462644760f8c01c68d5c884c4bfedc3f3fddeb6ea1077f56c],[]),(107976,[],[]),(107976,[],[])] c3 rfl (by decide) p80_600 (by decide +kernel)
theorem p80_634 : Through 8 0 d80 634 := verified [(0,[0x2cd87ad27e40e248cc94fb010288a7e6addc2b6dbc8c393e1e0ff56c],[]),(0,[0x897e7fe6ecc976949b5b02afcee21cb7c03897b2e1c4bd6852af56c],[]),(0,[0x1bb0213bda0eb2b85312e0a472feb5adf913500c59449c66f465f56c],[]),(75208,[],[]),(0,[0x32426630709f4c1a75e4b13002e67fecdc2a4437050d90fe6c9ff56c],[]),(9672,[],[]),(0,[0x1498716285640354fd956990c75223c3ed304bbbab13cdfb1fc8f56c],[]),(107976,[],[]),(107976,[],[]),(75208,[],[]),(0,[0x13e3be1d953f20c573d24611146f977b5d7f1b0688b58dc15a6bf56c],[]),(9672,[],[]),(0,[0xc473214c6881827987511facabf60d9bfab97d37034acbda817f56c],[]),(105928,[],[]),(105928,[],[]),(0,[0x3e1e981203781b439405469ed2cac438daa399abcc59341e7d9ef56c],[]),(0,[0x54db467a2f9865c108e70b1f673eeafdaac6d7ddef46099b382f56c],[]),(40392,[],[]),(91592,[],[])] c3 rfl (by decide) p80_615 (by decide +kernel)
theorem p80_653 : Through 8 0 d80 653 := verified [(485,[],[]),(0,[0x1f926e12a78c1d8abdf9f6a0f2c6bc81e61f279e4d50d5574b78f56c],[]),(58824,[],[]),(107976,[],[]),(0,[0x474982c8b1e121056fb3a13f409afb5c5e9d946b62e78da9231bf56c],[]),(0,[0x3a80359850f52110efd93dcc466b5bea30de24546329ae7e931ef56c],[]),(75208,[],[]),(107976,[],[]),(0,[0x3428c155f04a2398bdb366ffbf45db5d82555bc6a9aff34d89ef56c],[]),(0,[0x1a73d962642c8d572b3ec04ebcf1c040c8c1e1a9de30e09af0a1f56c],[]),(0,[0x470a2aa19a92f106eedb048460edf64266e6dbe3e3bd373567a9f56c],[]),(107976,[],[]),(107976,[],[]),(58824,[],[]),(75208,[],[]),(75208,[],[]),(0,[0x405240a12b330c9f55669c5efb429d495c70dbb1d550a0ada1c3f56c],[]),(0,[0x294af4db0d7cfe769dc2e4b338392db01730f700cc8cead167ebf56c],[]),(107976,[],[])] c3 rfl (by decide) p80_634 (by decide +kernel)
theorem p80_672 : Through 8 0 d80 672 := verified [(0,[0x3a80a03586dfb74259844b16f99bf159bcfd01b5406d6f8524dbf56c],[]),(0,[0x27c2f59fd97d0e02251ed6dc3c598f04074eefa675f33c6255eff56c],[]),(107976,[],[]),(107976,[],[]),(0,[0x13a8f0bb1b74f5bbab5a54d3d417c3806fbd6e7725ece05b3c19f56c],[]),(0,[0x293411f9d31b3cc49bbf35e8e5dc584113a4c37bce095d982cfff56c],[]),(58824,[],[]),(107976,[],[]),(0,[0x38516a4b721265485255356cebe9ba540590474c6eeb12771503f56c],[]),(107976,[],[]),(103368,[],[]),(0,[0x10024813ed0837edf76d31e3b212493416751789bc8f3853fe46f56c],[]),(91080,[],[]),(50120,[],[]),(50120,[],[]),(0,[0x1e3ad580be762c0f290758fd4f560a366e6613e69a99f7cf6236f56c],[]),(0,[0x483d709c78164c0d5c480051634d89627dcaf2ad7f00a53914cbf56c],[]),(82888,[],[]),(17352,[],[])] c3 rfl (by decide) p80_653 (by decide +kernel)
theorem p80_699 : Through 8 0 d80 699 := verified [(0,[0x2f1d7231934a1b79b6496c0fa2842f56655f3859447aeba0e783f56c],[]),(17352,[],[]),(0,[0x420f33349e7f83fc98aed57d1cdcdc8d19d10a49120905790d09f56c],[]),(17352,[],[]),(0,[0x2bb2e60479fa34239ee6f9ab08faefc0e4ffb5dc7617761f8417f56c],[]),(91080,[],[]),(115656,[],[]),(17352,[],[]),(115656,[],[]),(115656,[],[]),(115656,[],[]),(115656,[],[]),(0,[0x2deafb770c0eaeca1d0941ffb85218443b6e4da1cfd42acd3b12f56c],[]),(72648,[],[]),(115656,[],[]),(40392,[],[]),(50120,[],[]),(17352,[],[]),(7112,[],[]),(115656,[],[]),(17352,[],[]),(115656,[],[]),(115656,[],[]),(91080,[],[]),(50120,[],[]),(50120,[],[]),(17352,[],[])] c3 rfl (by decide) p80_672 (by decide +kernel)
theorem p80_727 : Through 8 0 d80 727 := verified [(0,[0x2be46033758291fdb1a9ad42dc767ea0c776909b453d26bd748af56c],[]),(115656,[],[]),(115656,[],[]),(115656,[],[]),(74696,[],[]),(0,[0x48d445550c3bc9199616162b3afb9763782ca9000cf4f7320b8af56c],[]),(0,[0x4b51af6d103d54b7560f316df69094c47ca11ab2cca583c71f0bf56c],[]),(91080,[],[]),(91080,[],[]),(0,[0x4619b1f7b4304e185c33094e807e6afa355cbbea65ae11f20d25f56c],[]),(91080,[],[]),(91080,[],[]),(91080,[],[]),(91080,[],[]),(103368,[],[]),(115656,[],[]),(115656,[],[]),(107976,[],[]),(107976,[],[]),(115656,[],[]),(115656,[],[]),(117192,[],[]),(114504,[],[]),(16200,[],[]),(80712,[],[]),(113480,[],[]),(113480,[],[]),(80712,[],[])] c3 rfl (by decide) p80_699 (by decide +kernel)
theorem p80_748 : Through 8 0 d80 748 := verified [(0,[0x145702976f0959f9a812a97d66a05c480935f19b90bcbf13a982f56c],[]),(0,[0x47462197c48f45b3c420df987f4b98910fc771e02237a8b76e72f56c],[]),(0,[0x36aae0b616663b5e52ff695c33fb633946443fbbf753f32f5044f56c],[]),(105288,[],[]),(105288,[],[]),(105288,[],[]),(72520,[],[]),(0,[0x10fe3da7210099e099ecfaf248be0e4db2e9f31bc10c54552f39f56c],[]),(0,[0x4b91dc49a5c8cc825d070f9aa049ed8557b47bb1289917378440f56c],[]),(105288,[],[]),(105288,[],[]),(72520,[],[]),(39752,[],[]),(0,[0x262d8922e1688a46c61b260a953eb0be1e4a522270058ba88f0ff56c],[]),(0,[0x4672e46b64989beaef0c1110ec5d6bcbb507f551a70f04dd22fef56c],[]),(105288,[],[]),(16200,[],[]),(0,[0x12818b45230ba6781e71d576324f65033a59f162b595e752f4cf56c],[]),(114504,[],[]),(16200,[],[]),(16200,[],[])] c3 rfl (by decide) p80_727 (by decide +kernel)
theorem p80_769 : Through 8 0 d80 769 := verified [(114504,[],[]),(16200,[],[]),(16200,[],[]),(105288,[],[]),(105288,[],[]),(0,[0x27490e07fd61c9ee9c8a6ff2201cfb403857ef281133e35daf1bf56c],[]),(105288,[],[]),(0,[0x171b4e02b34655e5cbe47b76ec2e3063132474143947493888b9f56c],[]),(105288,[],[]),(39752,[],[]),(0,[0x34d9ec2b644160370ae977db6427e6b33850240dc00c794d606af56c],[]),(0,[0x483c300192230e6252bb78cfe3e1ed9cb7dd818bdd3d6f8279c4f56c],[]),(0,[0xbbc2e1fa8f3db7a4699f8950b51c9e8bb87dba389482f488c94f56c],[]),(105288,[],[]),(105288,[],[]),(105288,[],[]),(39752,[],[]),(105288,[],[]),(0,[0x2040a90daa64004dde3c18cef8afca6e94d4ca8d3bcea291b6ecf56c],[]),(0,[0x15a7eddd74b75689987e0c9cb9a57e329659eebeb6c0021a9ffcd96c],[]),(105288,[],[])] c3 rfl (by decide) p80_748 (by decide +kernel)
theorem p80_786 : Through 8 0 d80 786 := verified [(0,[0x47574ca0f173b2aa560d6fdb80e555bcb0f2449455cdec4689e6f56c],[]),(0,[0x23a41753ad93c484296727b97c5a4e77ae88cbeeec45d225013df56c],[]),(105288,[],[]),(105288,[],[]),(399,[],[]),(123720,[],[]),(123720,[],[]),(0,[0x3e833be5a8769a60fefb3b379c045d36bfd7a33e6f5569be6a16f56c],[]),(0,[0x3dcd50141cc904c77e9274db8dc2f6814f68a181e82d048ae92a756c],[]),(0,[0x36168c92557addb75d632b439ca4c0fecc08b84f95f148515c66f56c],[]),(58184,[],[]),(0,[0x173beecf0afe196578c1c185333556fdbb8bcf4655b4d034dbfff56c],[]),(0,[0x3a3e99c50b255634a6b297167f9669b8706dc33162c274a765aff56c,0x13a0fa4575f9bd7d7269e42fd8eb71f606f94dd53b086b00ac54f56c],[]),(0,[0x3852fa3112f42dae9bd1966b19aafbd644267a61f51e1f6a854ff56c],[]),(123720,[],[]),(25416,[],[]),(123720,[],[])] c3 rfl (by decide) p80_769 (by decide +kernel)
theorem p80_805 : Through 8 0 d80 805 := verified [(0,[0x20a9bc633382573bfae0e21b7f685ee0b2209f3f0f1c1b78a275f56c],[]),(0,[0x38d5c07a5e34c22d28777f4c37f83102ab7cc111f212bb9c9104f56c],[]),(123720,[],[]),(0,[0x45151362b01422a3e0b921ee61335df3a467435789b3471c2f81f56c],[]),(123720,[],[]),(0,[0x315b2bcf063d9868b32a1a62e2d74bc7549921f412b3f284ea08f56c],[]),(49992,[],[]),(399,[],[]),(123720,[],[]),(0,[0x1669ac4a3d1c4a0419e52fb17d0f73668e3b34eb4b463799879bf56c],[]),(123720,[],[]),(407,[],[]),(90952,[],[]),(0,[0x2e148792e0d3393902af95574c014ea72877637d10a56be8e0e7f56c],[]),(90952,[],[]),(0,[0x35614c0bc58cd1b3356f7040ea84f44fcfd72134e8594f54fa57f56c],[]),(399,[],[]),(0,[0xeb30a0bc421237a044549bd7bf3446d7a4bcab12ff6c2ad9e6cf56c],[]),(59208,[],[])] c3 rfl (by decide) p80_786 (by decide +kernel)
theorem p80_827 : Through 8 0 d80 827 := verified [(0,[0x2d15eacc24121e9baec551d47bd4dbe54034cee16d02892e8b73a56c],[]),(123720,[],[]),(58184,[],[]),(58184,[],[]),(0,[0x35762f873c9b3a2f5f4678960379fdb4521dde9d87794c2785e4f56c],[]),(0,[0x216cc9c3fc9d650da77d1dee03915da6698104a1df4b5e018e8f56c],[]),(0,[0xc149ab913262496ba3b278bff87dedc1ca4bd38dda55acd328a56c],[]),(90952,[],[]),(0,[0xa6d4ca8cd9701cd3e49d70819d52510f3d2a09c369b94a0dea5f56c],[]),(0,[0x86dd21634b350d267c7b19d635b32f3fb8d414ea3eac8ef7f66f56c],[]),(115528,[],[]),(49992,[],[]),(49992,[],[]),(0,[0xf1de71fe1b7758f5aaed1d541881ba85c88cae138343bdecd44f56c],[]),(74568,[],[]),(9032,[],[]),(123720,[],[]),(49992,[],[]),(49992,[],[]),(115528,[],[]),(115528,[],[]),(123720,[],[])] c3 rfl (by decide) p80_805 (by decide +kernel)
theorem p80_855 : Through 8 0 d80 855 := verified [(123720,[],[]),(0,[0x18a8ec658746ab5e283157ffe8c508c254c7672be01f988d6974f56c],[]),(108360,[],[]),(90952,[],[]),(0,[0x3862bff3275590255a6e7684425c9f1a0a99f87b325226a4315ff56c],[]),(58184,[],[]),(123720,[],[]),(25416,[],[]),(123720,[],[]),(16200,[],[]),(9032,[],[]),(115528,[],[]),(115528,[],[]),(49992,[],[]),(17224,[],[]),(115528,[],[]),(115528,[],[]),(123720,[],[]),(0,[0x430ba83428451c1296bcaa7417d05c2cb83b860ce6387098cd35f56c],[]),(0,[0x184dd5398f8a82c7c0417d9e0b27194925319c79639769b0dd67f56c],[]),(90952,[],[]),(90952,[],[]),(58184,[],[]),(33608,[],[]),(105288,[],[]),(90952,[],[]),(105288,[],[]),(58184,[],[])] c3 rfl (by decide) p80_827 (by decide +kernel)
theorem p80_886 : Through 8 0 d80 886 := verified [(0,[0x24799e0ae623c01fbac857fe41081ba93268b3b07e23beb5fe2f56c],[]),(25416,[],[]),(108360,[],[]),(0,[0x1d909220ef980f58cce9540bd68dde023553a98e6cf37b682c24f56c],[]),(40776,[],[]),(40776,[],[]),(105288,[],[]),(90952,[],[]),(90952,[],[]),(108360,[],[]),(90952,[],[]),(90952,[],[]),(58184,[],[]),(108360,[],[]),(90952,[],[]),(90952,[],[]),(115528,[],[]),(115528,[],[]),(49992,[],[]),(49992,[],[]),(90952,[],[]),(427,[],[]),(115528,[],[]),(115528,[],[]),(49992,[],[]),(105288,[],[]),(105288,[],[]),(105288,[],[]),(58184,[],[]),(105288,[],[]),(105288,[],[])] c3 rfl (by decide) p80_855 (by decide +kernel)
theorem p80_912 : Through 8 0 d80 912 := verified [(90952,[],[]),(105288,[],[]),(108360,[],[]),(108360,[],[]),(90952,[],[]),(90952,[],[]),(107336,[],[]),(107336,[],[]),(59208,[],[]),(59208,[],[]),(59208,[],[]),(59208,[],[]),(105288,[],[]),(0,[0x1665fa5009701c67cf38e46005fcd58cbcee76f6cbcf3741e72bf56c],[]),(0,[0xa9735440c6d7b1b06f12948f72dfc5b5caf93bdbaa3b57cc64f56c],[]),(105288,[],[]),(105288,[],[]),(0,[0x3b7b272ed35df93eaaaec17a503700778f9aea4601c14183ddf3f56c],[]),(105288,[],[]),(105288,[],[]),(0,[0x44fee82d200179f10d1d169fc45949d004fe4141367a3919af46f56c],[]),(105288,[],[]),(105288,[],[]),(105288,[],[]),(108360,[],[]),(399,[],[])] c3 rfl (by decide) p80_886 (by decide +kernel)
theorem p80_935 : Through 8 0 d80 935 := verified [(0,[0x393d5207a8811d83af560d7c4c621b2735548091923c9f4e3723f56c,0x3f8600a57a945c80b07a2c126ef5ed5ea9ecfda4c9629314d942f56c],[]),(123720,[],[]),(0,[0xd9a394f4ec41ba1074c5c2b175b39458c10ba229dafa1e45a9ff56c],[]),(123720,[],[]),(0,[0x4472219bc7751f0e0a32ef323def51bff567018008bf29403ae7f56c],[]),(123720,[],[]),(123720,[],[]),(105288,[],[]),(58184,[],[]),(91080,[],[]),(59208,[],[]),(125256,[],[]),(125256,[],[]),(51528,[],[]),(125256,[],[]),(0,[0x1b6afd6fa9ab05aa0cb9128f1067f7f53e13490817788dcb6cfbf56c],[]),(59720,[],[]),(125256,[],[]),(125256,[],[]),(26952,[],[]),(0,[0x2368f53913c9ddc3948b422476195d332ca1f6b1db972a96c9b2f56c],[]),(26952,[],[]),(63816,[],[])] c3 rfl (by decide) p80_912 (by decide +kernel)
theorem p80_957 : Through 8 0 d80 957 := verified [(0,[0x213b591707d3ef0cfd0fd240abd6a2cb0f4c342bccfa9aa497e9f56c],[]),(100680,[],[]),(67912,[],[]),(18760,[],[]),(0,[0x4929006ce6655dd514e59ed3d0a372c68e5f1b35a2fa91330c45f56c],[]),(92488,[],[]),(110920,[],[]),(100680,[],[]),(100680,[],[]),(125256,[],[]),(0,[0x2bd0f9badd1b9078352b8f1644e7b1d950d925b61e6e5eb83731f56c],[]),(58824,[],[]),(0,[0x3a7953068150e0ff86e8dd0ad5613e749f565210bfb90fded612f56c],[]),(0,[0x1df2d7430af0a8dfca2f1b53c3001431a0f977820f69be36a3a7f56c],[]),(75208,[],[]),(107976,[],[]),(107976,[],[]),(0,[0x18b54330a5807e19cd007f5671a50bf528435f4dfe20d6b12177f56c],[]),(0,[0xe79f7ca2132e6918597c4fee0b5dec9078d8ba7bdaf03d79a65f56c],[]),(107976,[],[]),(117192,[],[]),(97320,[],[])] c3 rfl (by decide) p80_935 (by decide +kernel)
theorem p80 : Covers 8 0 d80 := verified [(97320,[],[])] c3 rfl (by decide) p80_957 (by decide +kernel)
theorem doneSimple : Plain := by
  intro m q lo ne sum cap
  have span : m = 5 ∧ q = 0 ∨ m = 5 ∧ q = 1 ∨ m = 5 ∧ q = 2 ∨
      m = 7 ∧ q = 0 ∨ m = 7 ∧ q = 1 ∨ m = 8 ∧ q = 0 := by omega
  rcases span with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact settle k50 p50
  · exact settle k51 p51
  · exact settle k52 p52
  · exact settle k70 p70
  · exact settle k71 p71
  · exact settle k80 p80

theorem donePlus : Augment := by
  intro q d cap size
  rcases size with rfl|rfl
  · change q + 0 ≤ 2 at cap
    rcases show q = 0 ∨ q = 1 ∨ q = 2 by omega with rfl|rfl|rfl
    · exact sixth rfl (by decide) k50 a60 c3 p60
    · exact sixth rfl (by decide) k51 a61 c3 p61
    · exact sixth rfl (by decide) k52 a62 c3 p62
  · change q + 1 ≤ 2 at cap
    rcases show q = 0 ∨ q = 1 by omega with rfl|rfl
    · exact sixth rfl (by decide) k50 a61e c4 p61
    · exact sixth rfl (by decide) k51 a62e c4 p62

theorem done : Reduced := reduce_done doneSimple donePlus
end
end Ind13
open Ind13
set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R2.H2 := by
  intro L size line _ _ tot low _ hi hard full
  let G := L.filter fun a => 3 ≤ a.card
  have sizes (a : Edge) (ha : a ∈ G) : 3 ≤ a.card ∧ a.card ≤ 5 :=
    ⟨(Finset.mem_filter.mp ha).2,hi _ (Finset.mem_filter.mp ha).1⟩
  have lin : Lin G := fun a ha b hb =>
    line a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
  exact fromLarge done L size line tot hi hard
    (pair_of_thirteen G low sizes lin (budget L line tot size) full)
