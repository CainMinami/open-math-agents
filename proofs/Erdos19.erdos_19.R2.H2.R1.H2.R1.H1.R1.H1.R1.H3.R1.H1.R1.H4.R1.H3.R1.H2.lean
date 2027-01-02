import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1

/-
# High chromatic number on twelve points without a six-clique

The non-pair edges contain a disjoint pair. Remove a suitable disjoint
subfamily and reserve one colour for its return. The residual family
cannot be four-coloured, by the hypothesis on the original family.
Its completion includes every pair not contained in a remaining edge,
on all thirteen vertices.

An inductive enumeration by relabelling now suffices. The budget and
a choice of deletion order restrict which triples must be added last.
Of 2,212 terminal records, 1,460 supply four-colourings, and 167 give
five-cliques excluding those records by the choice of subfamily.
For the 585 remaining records, verify colourings of the completion,
allowing for the indicated extensions. All permutation and colouring
certificates are checked in the kernel.

For the computational result on this range see Kirchweger, Peitl and
Szeider, SAT 2023, Proposition 9 and Theorem 14, doi:10.4230/LIPIcs.SAT.2023.13.
This develops the methods of #325575, #325640 and #326129. Codex and
its subagents constructed the certificates and implemented the proof,
with earlier combinatorial input from ChatGPT 6.3 Astra Pro.
-/

namespace Ind20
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
  let r12 := bif a.testBit 12 then 4096 ||| 0 else 0
  let r11 := bif a.testBit 11 then 2^(n/743008370688%12) ||| r12 else r12
  let r10 := bif a.testBit 10 then 2^(n/61917364224%12) ||| r11 else r11
  let r9 := bif a.testBit 9 then 2^(n/5159780352%12) ||| r10 else r10
  let r8 := bif a.testBit 8 then 2^(n/429981696%12) ||| r9 else r9
  let r7 := bif a.testBit 7 then 2^(n/35831808%12) ||| r8 else r8
  let r6 := bif a.testBit 6 then 2^(n/2985984%12) ||| r7 else r7
  let r5 := bif a.testBit 5 then 2^(n/248832%12) ||| r6 else r6
  let r4 := bif a.testBit 4 then 2^(n/20736%12) ||| r5 else r5
  let r3 := bif a.testBit 3 then 2^(n/1728%12) ||| r4 else r4
  let r2 := bif a.testBit 2 then 2^(n/144%12) ||| r3 else r3
  let r1 := bif a.testBit 1 then 2^(n/12%12) ||| r2 else r2
  let r0 := bif a.testBit 0 then 2^(n/1%12) ||| r1 else r1
  r0

theorem mask_eq (n a : ℕ) : applyMask n a = pushBits (perm n) a (List.finRange 13) := by
  simp only [applyMask,Bool.cond_eq_ite]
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

end Ind20

namespace Ind20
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

end Ind20
namespace Ind20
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
end Ind20
namespace Ind20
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

end Ind20

namespace Ind20
open Finset

def Sparse (D : Family) := ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ¬(a ∩ b).Nonempty
def Narrow (F : Family) := ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F,
  (a ∩ b).Nonempty ∨ (a ∩ c).Nonempty ∨ (b ∩ c).Nonempty
def Shape (F : Family) : Prop :=
  (∀ a ∈ F, a.card = 3 ∨ a.card = 4) ∧
  ((n4 F = 0 ∧ (F.card ≤ 8 ∨ F.card = 9 ∧ Narrow F)) ∨
    (n4 F = 1 ∧ F.card ≤ 7) ∨ (n4 F = 2 ∧ F.card ≤ 6))
def Reduced := ∀ R : Family, (∀ a ∈ R, a ⊆ I12) → Lin R → Shape R → ¬ Few 4 R → Ready R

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

private theorem normalize (done : Reduced) (R : Family)
    (bound : (R.biUnion id).card ≤ 12) (line : Lin R) (shape : Shape R)
    (bad : ¬ Few 4 R) : Ready R := by
  obtain ⟨A,sub,_,eq⟩ := exists_subsuperset_card_eq (subset_univ (R.biUnion id))
    bound (show 12 ≤ (univ : Edge).card by decide)
  obtain ⟨e,he,_⟩ := place A ∅ I12 O0 (eq.trans (by decide))
    (by decide) (by simp) (by decide) (by decide)
  apply recover e R
  refine done (relabel e R) ?_ (lin_map _ _ line) ?_ (fun h => bad (few_back e h))
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    rw [←he]
    exact map_subset_map.mpr (fun v hv => sub (mem_biUnion.mpr ⟨b,hb,hv⟩))
  · unfold Shape
    rw [card_relabel,n4_map]
    constructor
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      rw [card_map]
      exact shape.1 b hb
    · rcases shape.2 with h|h
      · left
        refine ⟨h.1,h.2.imp id ?_⟩
        exact fun ⟨eq,thin⟩ => ⟨eq,narrow_map e thin⟩
      · exact Or.inr h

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
    (support : ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 12)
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
  have count := (card_le_card (biUnion_subset_biUnion_of_subset_left id sub)).trans support
  have got := normalize done R count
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
end Ind20

namespace Ind20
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
end Ind20

namespace Ind20
open Finset

structure Deck where
  width : ℕ
  four : ℕ
  count : ℕ
  data : ℕ

def readRow : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m+1, bits =>
    let rest := readRow m (bits >>> 12)
    match bits % 4096 with
    | 0 => 0::rest
    | a+1 => (a+1)::rest

theorem readRow_length (m bits : ℕ) : (readRow m bits).length = m := by
  induction m generalizing bits with
  | zero => rfl
  | succ m ih => cases e : bits % 4096 <;> simp [readRow,e,ih]

def rows (K : Deck) (i : ℕ) : List ℕ :=
  readRow K.width (K.data >>> (12*i*K.width))

def Moves (F : Family) (L : Deck) : Prop :=
  ∃ e : Fin 13 ≃ Fin 13, I12.map e.toEmbedding = I12 ∧ O0.map e.toEmbedding = O0 ∧
    ∃ i < L.count, relabel e F = fam (rows L i)

def Use (K L : Deck) (xs : List ℕ) (a : ℕ) : Prop :=
  ((K.width = 5 → K.four = L.four) ∧ Preferred (insert (edge a) (fam xs)) (edge a) ∧
    Focus L.four (insert (edge a) (fam xs))) ∨ (xs.length = 5 ∧ Clique (fam xs))

def route (K L : Deck) (xs : List ℕ) (a : ℕ) : Bool :=
  (xs.length == 5 && meetsAll xs) ||
    ((!(K.width == 5) || K.four == L.four) && leastTest xs a && rawFocus L.four (a::xs))

theorem route_ok {K L : Deck} {xs : List ℕ} {a : ℕ}
    (sz : (insert (edge a) (fam xs)).card = xs.length + 1) (h : Use K L xs a) :
    route K L xs a = true := by
  rw [route,Bool.or_eq_true]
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

theorem fam_subset {xs ys : List ℕ} (h : xs.all ys.contains = true) :
    fam xs ⊆ fam ys := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := in_fam.mp ha
  exact in_fam.mpr ⟨x,List.contains_iff_mem.mp (List.all_eq_true.mp h x hx),rfl⟩

-- Packed base-12 permutations. Every appearance is checked independently.
def moves12 : ℕ := 0x80ac8ecf56c76c34bcf56c7fd91e8f56c6c06988f56c809af01f56c80ac8ecef3c751c6b4f56c7ef40f9f56c6138469f56c80ab16eb56c6be35b2f56c7fb5e12f56c69690a6f56c80ac88aecec80ac8ec472480ab10cacec80ac8c3316c80ac4548f6c7fd7a6ab56c76b1ad1f56c80a91c7e32c80ac6f7c56c7ebc43c756c809aa698f6c80a8f9ec86180ac8ecf4e880ac858048080ac6f7c4e8613556d756c7ef11fd756c8098005756c5db2b9c756c61007ac756c80ab16b3a6c80ac8c331618083333956c8087d98b56c80ac8ece88856687ccb56c80a91c82d6c7e0d88cb56c6c0520ab56c7fd91e8ef3c80ac8e97a6c80a5919e6dc80ac6f44a617fd91e8472480ab144f1617fd915404807fd9186ecec809aed783247fd5ac3e32c80ac82836246c06988ef3c809ad094a6180ac454893c7fd7a08acec80ac4d8d05980ac8e979e880ac860deac809af0147247ef3c618f6c6137fd18f6c7fd8ff3c56c6c068f4048080ac8c283246c06988472480ac6f449e85663d67956c76c1d3eb56c76c34bcef3c6c03263e32c7e08e27956c80ac4548ee8809af01ef3c809aed8316c6c06926ecec80ac8e97a6151fc2a7956c809aefe7a6c76c345aecec809aa69893c7dc267b956c561d5bb956c80ac8e96d8876c30248f6c76c1cdcacec806db92bc6180ac6f7172480ac889905c80ab16e072474e78f3f56c6c06793c56c76c34bc472476bfb6ec86180a7e5dfdc956683e2556c80833301a6c7fd91bf316c809aefe79e880ab16b343c7fd8ff04a616c051a8acec7e0d4a2556c80ac6f44a6c80ac88aec6880ab16eaf3c80ab144eb317fd7a673a6c809ad0949e880a606d7ee18081942d96180ac895f26c80879ae556c80a91c77f2480ab16eb4e88087d35505c6c0695f316c76c3493316c80ac6f7bf3c7fd7a40f1616c051e0f1617ef3f014a6161382714a617fd589ac86180a97fb456c80aad84556c80ac8c2e72c808333394e87ef40f67a6c80ab10b505c7ef40f94724613846947247ef40f9ef3c6138469ef3c6c052073a6c80ab0a9f6247fb5e1247247fd91bf316180ac6a43cd2809ad0cc4e876bfd982d6c6c067904a617fd8ff3c4e87d00574ba6180598e1cf6c80ac8ecab2c80ac8ecaaa861384667a6c7fb1798356c6bdef38356c6964a2c356c691e280356c8087d41b26c809aefe7a6180ab144f16c809aefe6d8876c32c7c56c80ac8c32b3c80ab0a947dc6be35b24724751af36b56c76bfd977f247ef3c61893c6137fd1893c6c0695f316180ac8c238606c0303ac86180ac25be46c6c06793c4e880ac4d8d16c7d267f72d6c7cc88672d6c80ac895e5887ef40f679e87fd91e8f4e8809ad0cc56c8087d6ef16156687a2f16180832b64961809aed8316180ac857fe5069690a647247cbe234c46c80ab0e29eac76b16398f6c7fd8d508ee86c064f08ee880abd5b543b76bcc3d7ee180ac4548f618074a3a456c7d26e2a456c4b9893a456c80744072d6c4b983072d6c80ac6f43d8880ab16ea8888098001fa6c7ef11f9fa6c80ab16b39e880ac895f1e8809ae6d04807e0d829505c5668769505c7ebc43bc7248097f40b624613846679e86c06988f4e87fd91e8e8887fd8d508f6c6c064f08f6c7e0d862f1617ef40cf83247ef3f04c4e86138274c4e876c342804807fd7a6a07247ebc3da6cec76c32c7172476c349331617fd915cdeac6c068fcdeac76bfd97e32c76bc4e9e6dc80a8f1fd6157fd91be8324806e60e2d6c7d209fe2d6c4b9250e2d6c4b3a3772d6c464595f2d6c8082a02c96c80ac8c330e88087d98b4e87e0d88cb4e856687ccb4e880aad8454e880879ae54e87e0d4a254e856683e254e880ac6f7b88880a97fb38886135569fa6c7ef40f67a6161384667a618087d36acec7e0d82aacec566876aacec80ac86128ec80ab10cac688098004c7247ef11fcc724613556cc72461007abc7245db2b9bc7247ebc377b624809ae9fece16c06988e8887fd91e57a6c7fb597a8f6c6be311a8f6c566836509617e08daa49615663cea49617e0d88caf3c56687ccaf3c7ef40d0316c6138440316c7fd9185905c613843f83247fd91e57a616c069857a617fd8ab86eb18070e22996c80833300d887e0d42508d27fd9124362476c1d3b3a6c76b1aa783247dba8b249617acdd84446c80ab0e29e28808652b435880ac88aece180ac6a43d6c80a97a7bd6c80749e6bd6c7d26dd6bd6c4b988e6bd6c80ac8c2e6a880ab117b26c809af01f4e87ebc43c74e87ef4065048061383d504807e0d800e8ec80ab16e6aa87e0d88c6aa8809ae3d36247ef4035362461383a536247ef1138b62461354a8b62461006e7b6245db2ad7b62480ac8e874f57ef40f66d886c069857a6c808793109617e0d42509618087d98af3c7ef40d03161613844031617fd91e579e86c0698579e880a7a49ed6c7fd9186ec686c06926ec6876c34bcf4e86c06925905c80ac82787dc8071948956c807194519e880598e1cee8808793108d2566836508d27e0d22fd84e809aaedd0597ef3f0149e8613827149e87de8d38756c6c0520a07247fd79a5f624809aed738607518d66c8617684762bc617b544c807b17fb5c1dc4e86be33bdc4e86968eb1c4e880819966059805e2f3676180a97a7b07280a91c81ee676c30a8d059751c62004808097fd4bb6c806cb428dd56c0695e832480a75ae0c6180a5a174eac80a222c6ad48086554bd9c80a5a415cec80ac8ecf56180ac8ecf4597bcea4bcf6c405712bcf6c80a979d4c6180749dc4c6180a91bdbc6180743fcbc617d267ecbc614b982fcbc6180a91c82ce880ac8ebfce48097a25e56c7ef0c1de56c6134f8de56c7ebbe5ce56c61001cce56c5db25bce56c7eb6063e56c60fa3d3e56c5dac7c3e56c5d5462ce56c7e08e2794e85663d6794e851fc2a794e88083333888851fc2a788888087d953a6c7e0d8893a6c56687c93a6c80ab117b1e87ef40f9f4e86138469f4e8809af01e8885668740e8ec80ac860de2856687cc6aa880ac85f821c80a97f6c4f58087d9807247fd8dd4d16c6c06574d16c80ac25f5f6c809a8745f6c7ef3a6c5f6c6137ddc5f6c809aa698ee861384666d887ef3f04c56c6138274c56c809ad094a6c7ef3f014a6c61382714a6c6968c0e8f6c7dc25fe4961561d53e496151fc22a496180ac8c32b317fd8d508f616c064f08f617fb5c1dc56c6be33bdc56c6968eb1c56c7fd9191f26c80ab0d9c4807ef4064fe5061383d4fe50809aed82b3c80ac82e40806c06988aaa880a5a3fb61c80719451a6c8071017c96c76704b1cf6c808333019e876c30248ee88070e2298e876c34bce88880719450d888070e228c8880aad0708d280aab656059808778f60597e0d283605956681c3605980aab11d84e808773bd84e566816fd84e7fd8dd4d0598082ad39c597fd7a67343c809ad093d888098001fa617ef11f9fa616135569fa617ebc438fa6161007a8fa615db2b98fa61809ae75deac7ebbe596a6161001c96a617fb5c1a4a616be33ba4a616968eae4a617ef40cf3860613843f38607fd29697ee135f377807b180ac8ebfc607ef3a68e46c6137dd8e46c80ac25bde3c80aacd9ca61809a870e3e88081942d331809aa66078880aad844e3480aad070213751c68b316180a7e3439be80a7a49d8b680ac85488fc769e911b26c8087d41ac3c76c32c7c4e8751c4bfc4e880a21f51edc7fd79de9eac6c0517e9eac80ac7fe27e47fd8657543b6c05df7543b8074406e32c7d267f6e32c4b98306e32c7fd79a547dc80a71bc080380a870f5443804855864437ee22768ee876b18d94a617cac84649617fd79de9e286c0517e9e2880247b6d55b80ac895f15980a7e5e116c80616b2116c7c4039e116c40c8a7e116c80a7dd9cf6c806162dcf6c7c40319cf6c40c89f9cf6c3a8f00fcf6c80ac4d1db6180ac8ece1c980a9116ac6c8074355ac6c7d26745ac6c4b98255ac6c80ac699cc617d26dcc4c614b988dc4c61806e603bc617d209f3bc614b92503bc617cc885cbc614b3a36cbc614645954bc617cc7debbc614b398fbbc6180a979d4b5980749dc4b597e08daa496c5663cea496c8082ae1896c7e085d5896c5663515896c7dc1e29896c561cd69896c51fba55896c51fb976c96c517f84aa96c80ac4d8d0e880a97f7c9e87d26e26c9e84b98936c9e87dc267b94e8561d5bb94e880a97f7bd888074a36bd887d26e26bd884b98936bd888087d98a8887e0d88ca88856687cca8887e08e2788885663d6788887dc267b8888561d5bb88887e08e241a6c5663d641a6c7ebc438fa6c7ef40a2f26c7ebc3e5726c7e0d88939e856687c939e88087d41b1e880ab16b2d8880ab117a5887ef40f9e8886138469e8887ebc43c688880ac854898080ac8010180809af01f5617ef40f9f5616138469f56180ac88aa2ac80ab0e2e8ec8087d0ce8ec80ac88aa2288087d986aa880ac861286880ac85fcc5c80ac889461c7e0d88c072456687cc072480ab144a72c7fb5de9316c6be3589316c7ef3c618ee86137fd18ee880ac25f5ee87ef3a6c5ee86137ddc5ee880ac4548288809aa69828880ac25f528869690a37a6c80aad0709617fb5e12ef3c6be35b2ef3c69690a6ef3c751c4bfc56c76c03cb456c75195c3456c6c06931f26c809ae6cfe5080abf9b5ee07fd91e8ab2c80a42c31cec80a5a4112287fd91e8aaa8751c6b4472476c33f8362480ab15bb3417fb5db0ece16be3550ece16969044ece1809ad0c172480ac1bc6eb17fb56e26eb16be2e826eb17fb5355f42f6be2af5f42f80a7a493f2476c34b97a6c808280d996c807194894e88071017c8e8807194888888071017bc8880598e1c2888047ef6c2887699f03956c7699f001a6c76995d2c96c7fd8ff3bf3c76b18dcc56c7fb5de931616be35893161696907d31616c06574d059809aed13a597ebc438f9e8808772dec597e0d221ec595668161ec597e085c79c5956635079c597fd8ff049e86c0679049e87fd7a6aaf3c6c05207343c80ac8bc3ae87fd7a6739e86c0520739e880ab0d648fc7fd79d248fc6c0517248fc6c068c436246c05145f62476c3492832476c1d14f16c80749d6da217d26dc6da214b988d6da2180743f3cf006c001097ee176b1aa8316c809ae9fec687ef4097ec686138407ec687fb5db0ec686be3550ec687ef4034eb608048ee007b17fd91be38606c0695e38607fb5de838606be35883860696907c386076b1a6fece180926e1899d804bdde6bb1809a870e46c7fb5c1a4a6c6be33ba4a6c7fd8b57e46c6c062f7e46c7e0748a605956623ca605980ac25be3e87ef3a68e3e8809aa6613e87fd60f738887fd8fa03cd27fd60a3b07280ac4af0c4e7fd5ac41ee6751c2a0d05980a7c68cd457fd4759fdc97fd473039be7fd4345d8b676bea2dfdc97517c25fdc97fd91bee72c6c0695ee72c7fd915088fc6c068f088fc7ebc3d9105c7de8cd5105c76b8dc51edc80a59193894809a370543b7ef3568543b61378d8543b80abd2a4ffb7fb5281543b6be2a21543b6968515543b76c32c44a61751c4bc4a6180a9704cd616c0514547dc80a8b571440807f125862580741dc22157fd3ab808036c0125808037fd500b54436c027ab54437cc443e9d3476c1cdcac68765f12864437ac5269feb48041de182437d90dc5ec2c7b165ce43717b1581882c57d905eeca308083330143c7fd3eaa0c616c0164a0c6161265e68ee87fb57855ee880a91c7346076bfd9734607b02b41c96180a21ca625480ab143f8607fd7a3ff8606c051dff860769d124bd9c80ac2b6626c804d8aa5cec7b58e925cec7ad4c2fdcec80ac895f26180ac2b6626180ac8e9795980ac2b6615980ac8e8e4d980ac8bc3b6c80ac4d1db6c80a7e571b6c80616ab1b6c7c403971b6c40c8a771b6c80a76050f6c8060e590f6c7c3fb450f6c40c82250f6c7c385cdcf6c40c0cadcf6c80ac8bc3b6180a7e571b6180616ab1b617c403971b6140c8a771b617bcea4bcf61405712bcf613a8f00fcf6180a7e5e105980616b210597c4039e105940c8a7e105980ac8bc3a5980598e1ce597c385cdce5940c0cadce597bcea4bce59405712bce593a8f00fce5980616b1fdc97c4039dfdc940c8a7dfdc980598e1bbc97c385cdbbc940c0cadbbc97bcea4bbbc9405712bbbc93a8f00fbbc980ac699cc6c80a979d4c6c80749dc4c6c7d26dcc4c6c4b988dc4c6c80a91bdbc6c80743fcbc6c7d267ecbc6c4b982fcbc6c806e603bc6c7d209f3bc6c4b92503bc6c7cc885cbc6c4b3a36cbc6c4645954bc6c806e55cac6c7d2094cac6c4b9245cac6c7cc87b5ac6c4b3a2c5ac6c46458adac6c806db92bc6c7d1ff82bc6c4b91a92bc6c7cc7debbc6c4b398fbbc6c4644ee3bc6c7cbf0f63c6c4b30c063c6c463c1ee3c6c45c0c813c6c80a97a7bd6180749e6bd614644ee3bc6180a97a7bc5980749e6bc5980a91c82c5980744072c597d267f72c594b983072c597d26dcc4b594b988dc4b5980a97a7a9c980749e6a9c980a91c819c9807440719c97d267f719c94b9830719c980ac699b8c980a979d38c980749dc38c980aad07096c8087931096c7e0d425096c5668365096c80832b6496c7dc25fe496c561d53e496c51fc22a496c7dba8b2496c56157f2496c51f44de496c518a95c496c80aacf91d6c7e08d9c5d6c5663cdc5d6c80a97fb44e88074a3a44e87d26e2a44e84b9893a44e87cc88672ce87cc88667f247d26e26ca6c4b98936ca6c8074a36c9e880aad84488880879ae48887e0d4a2488856683e2488851fc2a41a6c809aeaaf26c6138412f26c8087d9539e87e0d835b1e85668775b1e8809800574e87ef11fd74e8613556d74e861007ac74e85db2b9c74e88097f6d0980809aeaaf1597ef40a2f1596138412f15980ab16e6b2c8087d986b2c7e0d88c6b2c56687cc6b2c8087d36ac687e0d82aac68566876aac688087d0ce8687e0d800e8685668740e86880ac7fe722480a97f7ca618074a36ca617d26e26ca614b98936ca6180ac6f344f58074a35c4f57d26e25c4f54b98935c4f580ac698261580a979ba61580749daa6157d26dcaa6154b988daa61580a91bc161580743fb16157d267eb16154b982fb1615806e60216157d209f216154b9250216157cc885b16154b3a36b16154645953161580aad7936038087d6ea72c7e0d862a72c56687a2a72c7ef4097ece16138407ece1696907d316c809a8745ee87ef3c6182886137fd18288809a87452887ef3a6c52886137ddc52887fb5e12e8886be35b2e8887fb5e0f7a6c6be35af7a6c8087d6eeb317e0d862eb3156687a2eb317ebc43c6f3c8097fdbb1617ef11d3b1616135543b1617ebc412b1616100782b1615db2b72b1617fd7a6ab4e87fd9191e5886c06931e5887fd7a6aa8887fd79d5c4807fd9150898080ab0d649807fd79d249807fd90fd018080ab082c1807fd797ec1807fb5d7e04806be351e0480696901204807fd88975ee080abf9b5e5c7fd88975e5c6c060375e5c7fd91bf30e880abf9b51fc7fd889751fc6c0603751fc80ac8c324887fd91bf248880ac4d8c48880a5a4112ac80a42c2d2ac80a91041c6c80a7985dc6c80a59b5906c80a4237506c7fd915d28ec7fd233d5cec7fd0bbf1cec80a7a49ece880a42c2d22880a91041be880a7985dbe880a59b58fe880a42374fe880a5a415c6880a42c31c6880a9102119480a7983d19480a59b3859480a4235459480a5a40005c80a42c1c05c80a9101c75480a7983875480a59b33b5480a4234fb5480a42c1761c7fd2215e6dc80a419ba6dc751c5f0362480a58f022dc80a4171e2dc8087cd3f6247e0d7c7f6245668707f6248087cd347dc7e0d7c747dc566870747dc751c652ecec80ab16b3a6180833209341809aed7e6a87ef40cfe6a8613843fe6a88097fdb66a87ef11d366a8613554366a87ebc41266a8610078266a85db2b7266a87fb5e0f7a616be35af7a6169690a37a6180ac2a9f99d7fb57cff99d6be2f6ff99d6968a63f99d7fd8ff317246c0679317246c062586eb169689766eb169685e9f42f7518f8f7f2476be6193f248047ef6cf6c76c34b979e88082a02c8e8808280d98e876704b1cee88047ef6cee88082a02bc8876c30248288808280d8c8876704b1c288808313e656c8071753656c808313aea6c807174fea6c76c32c44a6c751c21c8f6c7ef3ce5d0596138055d059809acb93cd27ef40c93a5961384393a598097fd4ba597ef11ccba59613553cba5980aab03ec596c0520aaf3c80749b9717276c30248f61751c21c8f617de8d34fa6c7de8ce1726c7ebc3e571e87ebc438ed887ebc3e565887fd9153fe507fd912a408080ac8548248809ae6982487ef4061824861383d1824876b1ace7a6c7bf51632d6c7cbe234c3e876be619ed6c8087d0c9eac7e0d8009eac56687409eac8097fdb672c7ef11d3672c6135543672c8097fa36cec7ef119b6cec613550b6cec7ef406ddeac61383dddeac5db25b96a6180ac6945a217d267e3cf004b982f3cf00805c1a7bc617672d77bc616969044ec6880ac827eb60809ae3ceb6061383a4eb607fd7a08ac686c051a8ac687b544c9f10535f3779f105809797ed56c7ef0b76d56c6134ee6d56c7fd91e7fc606c06987fc607fd91bee6a86c0695ee6a87fb5de8e6a86be3588e6a8696907ce6a876b18dc17247fabc807bd96bd94207bd97fab60526c96bd8da526c976a92b1899d76629ae6bb18041ecbd6294812e77956c4812546c96c479641aa96c4812e7794e851fb976c8e84812546c8e8517f84aa8e8479641aa8e84812e77888851fb976bc884812546bc88517f84a9c88479641a9c886916534356c8059449696c7670019696c80ac6f4443c7fd8ff04a6c6c067904a6c6968eae4a6c7fb5781e46c6be2f21e46c6968a15e46c7fd7a40eb316c051e0eb318087903ca617e0d3f7ca615668337ca616137dd8e3e880ac6f44334809a870dd347ef3a68dd346137dd8dd347698512d9617674ec367617ef3c5e13e87c013ca66616c0389738886c067403cd26c03843b07280aab6559a580aab11d18f7fd8dab0c4e6c032641ee66c01ef9fdc980a7c15452f6c01ed039be6c01ae5d8b67e08e240d885663d640d8876b1aa8316176b16bdd0597fb0fc3756c6bde763756c7bcce65e2d27c0643c544e7da822968597df5cbe556c7d24da877d24b968b877d27d24da86b724b968b86b7274e1afaf56c751c6b4ef3c751af333a6c80865bff76c8097fd4b53c76c1d3b343c769e911ac3c76aeba4bb6c7fb5e0f79e86be35af79e87ef40a2f1e880abf9b58b080a95511859807479018597d26b8018594b98690185980a955105c9807479005c97d26b8005c94b9869005c97fd8d50893c6c064f0893c7fd8b57de3c6c062f7de3c74e76fec4e876c03cb388875195c3388876c32743cd2751c46c3cd276c0377b072751956fb07276bfd981ee67518f901ee680a5a15f21c7518f8fe32c80a91c7e2a876bfd97e2a876bc4e93894809aefd74f57ef40f574f5613846574f58098000f4f57ef11f8f4f56135568f4f57ebc437f4f561007a7f4f55db2b97f4f580ac7d04775809ade547757ef3fdd4775613834d47758097ee8c7757ef10e0c7756135450c7757ebc31fc775610068fc7755db2a7fc775809a33f4ffb7ef35374ffb61378a74ffb80ac675636d7eb4f8969df60f92f969df80749d887217d26dc887214b988d8872180aa4f498a580a2f1309f57d2090e03544b9241e0354807281c2c757d24c0c2c754b9671c2c757515e357ee176837128dd5804a363de918042d5991d1766033c2ffd7fd581bd6156c02fbbd61576bfaefd6157518ce7d61580a716787ff7eb249140e160f680140e18022de4d1278093e5d98038025db83c67798a5983c672056fe83c67808f7757fc37ee896d7fc3612ccdd7fc34b6af668c037cc46958c0380ac7fd79184b35f4e9d347f5d0100ee57fd7a6a6aa86c0520a6aa83564519feb44f8729dddc57ac520edfd431cb60dddc57c809097d647fd86cdb0d97c8032839b07932a3b6419793207061452ebfe90111080446e3e82c765b2b3e82c801aa6af564763163af56480442f72630765aec72630801a87411b0763144411b07d90d9c282c7699f0394e880ac25bd7887fae4809b616bdbc209b6176c1d14f1618081942d84e7dc1b5598e8561ca9598e88082ad389c9808136349617de0fc2b16156157f2496161265e682887dba6bd19617fb578552887ee20815f6c805f4e598347c3e1d1983440c68b198347c121029788808661a756c7f9f5d4f334805c14d29ab80879aad3347cbe1d2bbec7acdd223bec80a4237062c80a795c186c7fd23134eac6bffab34eac4595f4aaaf476c34bcaaa8809ae7959a176c3430deac7fd90fa27e46c0689a27e480ab07fe7e47fd797be7e46c0511be7e4763b386d55b7cbd22d78b678d90f8433c7cc6f98612080ac8894598769d0fb43581cf1b983ebc78dd403d4ec4644ee216157ea38ec509960e7c5c509980ab94284d77fd823e84d76c059de84d780741607c6153c976c756c7ef11715e287cbc1eb7c13793d98afd0f78c242004987baa76bfac72ed6edf93e878d4920264680a64bd626c804e326626c7b5990e626c35f8bbe626c80ac8e8e5ec80ac8955dec80ac2b5cdec80a64bccdec804e325cdec7b5990dcdec35f8bbdcdec80ac2ab5cec80a64b25cec804e31b5cec7b599035cec35f8bb35cec80ac2044cec80a640b4cec804e2744cec7b5985c4cec35f8b0c4cec35f81425cec8044bb4dcec7b5019cdcec35ef44cdcec3573edfdcec2ed86bfdcec80a64bd6261804e32662617b5990e626135f8bbe626180ac8e8e5e180ac8955de180ac2b5cde180a64bccde1804e325cde17b5990dcde135f8bbdcde180ac2ab5ce180a64b25ce1804e31b5ce17b599035ce135f8bb35ce180ac2044ce180a640b4ce1804e2744ce17b5985c4ce135f8b0c4ce180a5a415ce1804d8aa5ce17b58e925ce135f81425ce18044bb4dce17b5019cdce135ef44cdce17ad4c2fdce13573edfdce12ed86bfdce180a64bd6159804e32661597b5990e615935f8bbe615980ac8955cd980ac2b5ccd980a64bcccd9804e325ccd97b5990dccd935f8bbdccd980ac88aebd980ac2ab5bd980a64b25bd9804e31b5bd97b599035bd935f8bb35bd980ac2044bd980a640b4bd9804e2744bd97b5985c4bd935f8b0c4bd980a5a415bd9804d8aa5bd97b58e925bd935f81425bd98044bb4dbd97b5019cdbd935ef44cdbd97ad4c2fdbd93573edfdbd92ed86bfdbd980ac8bb5cac80ac4d0fcac80a7e563cac80616aa3cac7c403963cac40c8a763cac80ac453b0ac80a7dd8f0ac806162cf0ac7c40318f0ac40c89f8f0ac80a760430ac8060e5830ac7c3fb4430ac40c822430ac80598e0f0ac7c385ccf0ac40c0cacf0ac7bcea4af0ac405712af0ac3a8f00ef0ac80ac445c4ac80a7dcb04ac806161f04ac7c4030b04ac40c89eb04ac80a75f644ac8060e4a44ac7c3fb3644ac40c821644ac80598d304ac7c385bf04ac40c0c9f04ac7bcea3d04ac405711d04ac3a8f00104ac80a752570ac8060d7970ac7c3fa6570ac40c814570ac805980230ac7c384ee30ac40c0bce30ac7bce96c30ac405704c30ac3a8ef3030ac8058c4310ac7c3792f10ac40c000f10ac7bcddad10ac405648d10ac3a8e37110ac7bc393950ac404c01950ac3a83efd50ac39f6fa550ac80ac4d8d16180a7e5e116180616b211617c4039e116140c8a7e116180a7dd9cf61806162dcf617c40319cf6140c89f9cf6180a76050f618060e590f617c3fb450f6140c82250f6180598e1cf617c385cdcf6140c0cadcf6180ac8c3305980ac4d1da5980a7e571a5980616ab1a597c403971a5940c8a771a5980ac4548e5980a7dd9ce59806162dce597c40319ce5940c89f9ce5980a76050e598060e590e597c3fb450e5940c82250e5980ac8c31dc980ac4d8bdc980ac8bc27c980ac4d1c7c980a7e5707c980616ab07c97c4039707c940c8a7707c980ac4547bc980a7dd9bbc9806162dbbc97c40319bbc940c89f9bbc980a7604fbc98060e58fbc97c3fb44fbc940c8224fbc980ac6f7c56180a97fb45618074a3a45617d26e2a45614b9893a456180ac6a43d617d26dd6bd614b988e6bd6180a91c82d6180744072d617d267f72d614b983072d61806e60e2d617d209fe2d614b9250e2d617cc88672d614b3a3772d61464595f2d6180a9116ac618074355ac617d26745ac614b98255ac61806e55cac617d2094cac614b9245cac617cc87b5ac614b3a2c5ac6146458adac617d1ff82bc614b91a92bc617cbf0f63c614b30c063c61463c1ee3c6145c0c813c6180ac6f7c45980a97fb44598074a3a44597d26e2a44594b9893a445980ac6a43c597d26dd6bc594b988e6bc59806e60e2c597d209fe2c594b9250e2c597cc88672c594b3a3772c59464595f2c5980ac699cb5980a91bdbb5980743fcbb597d267ecbb594b982fcbb59806e603bb597d209f3bb594b92503bb597cc885cbb594b3a36cbb594645954bb5980a9116ab598074355ab597d26745ab594b98255ab59806e55cab597d2094cab594b9245cab597cc87b5ab594b3a2c5ab5946458adab59806db92bb597d1ff82bb594b91a92bb597cc7debbb594b398fbbb594644ee3bb597cbf0f63b594b30c063b59463c1ee3b5945c0c813b5980ac6f7b1c980a97fb31c98074a3a31c97d26e2a31c94b9893a31c980ac6a429c97d26dd6a9c94b988e6a9c9806e60e19c97d209fe19c94b9250e19c97cc886719c94b3a37719c9464595f19c97d26dcc38c94b988dc38c980a91bda8c980743fca8c97d267eca8c94b982fca8c9806e603a8c97d209f3a8c94b92503a8c97cc885ca8c94b3a36ca8c94645954a8c980a911698c9807435598c97d2674598c94b9825598c9806e55c98c97d2094c98c94b9245c98c97cc87b598c94b3a2c598c946458ad98c9806db92a8c97d1ff82a8c94b91a92a8c97cc7deba8c94b398fba8c94644ee3a8c97cbf0f628c94b30c0628c9463c1ee28c945c0c8128c980879231d6c7e0d4171d6c56683571d6c80832a85d6c7dc25f05d6c561d5305d6c51fc21c5d6c8082ad39d6c7e085c79d6c56635079d6c7dc1e1b9d6c561cd5b9d6c51fba479d6c7dba8a45d6c56157e45d6c51f44d05d6c518a94e5d6c7e084f6c96c5663436c96c7dc1d4ac96c561cc8ac96c7dba7d3896c5615713896c51f43ff896c518a87d896c7db9c14696c5614b54696c51f3840696c5189cbe696c80ac4d8872c80a7e5dc72c80616b1c72c7c4039dc72c40c8a7dc72c80a7e5e10e880616b210e87c4039e10e840c8a7e10e880ac4d886a880a7e5dc6a880616b1c6a87c4039dc6a840c8a7dc6a880ac6a43ce880a97a7bce880749e6bce87d26dd6bce84b988e6bce880744072ce87d267f72ce84b983072ce8806e60e2ce87d209fe2ce84b9250e2ce84b3a3772ce8464595f2ce880a97fa97248074a3997247d26e2997244b98939972480ac6a38f2480a97a70f2480749e60f247d26dd60f244b988e60f2480744067f247d267f67f244b983067f24806e60d7f247d209fd7f244b9250d7f244b3a3767f24464595e7f2480ac6f6cce480a97fa4ce48074a394ce47d26e294ce44b989394ce480ac6a344e480a97a6c4e480749e5c4e47d26dd5c4e44b988e5c4e480a91c734e4807440634e47d267f634e44b9830634e4806e60d34e47d209fd34e44b9250d34e47cc886634e44b3a37634e4464595e34e480a97f7ca6c8074a36ca6c8074a3a38887d26e2a38884b9893a388880aad80da6c80879aada6c7e0d49eda6c56683deda6c7dc26781a6c561d5b81a6c61007a8fa6c5db2b98fa6c8097fae726c7ef11a6726c6135516726c6100755726c5db2b45726c7e0d835b26c5668775b26c8087d952d887e0d8892d8856687c92d888087d41a5887e0d835a5885668775a588809800568887ef11fd6888613556d688861007ac68885db2b9c68888097f7084807ef1168848061354d884807ebc3a78480610071784805db2b078480809ae6989807ef4061898061383d189807ef1165098061354d509807ebc3a40980610071409805db2b040980809ae1601807ef400e0180613837e01808097f1981807ef11118180613548181807ebc350818061006c081805db2ab08180809a8cb626c7ef3ac3626c6137e33626c809aeaaf2617ef40a2f2616138412f261809a8cb62617ef3ac362616137e336261809af01f4597ef40f9f4596138469f459809aefe79597ef40f6795961384667959809a8cb61597ef3ac361596137e336159809af01e1c97ef40f9e1c96138469e1c980ac8e966c9809aefe66c97ef40f666c9613846666c980ac895dec9809aeaadec97ef40a2dec96138412dec980ac2b64ec9809a8cb4ec97ef3ac34ec96137e334ec980ab0e2e86880ab0e18c5c8087d0b8c5c7e0d7ff8c5c566873f8c5c80ab10b061c8087d35061c7e0d829061c5668769061c80ab0e1421c8087d0b421c7e0d7ff421c566873f421c809af00fce47ef40f8fce46138468fce480980047ce47ef11fc7ce4613556c7ce47ebc43b7ce461007ab7ce45db2b9b7ce4809ae1372247ef400b7224613837b72248097f16f2247ef110ef224613547ef2247ebc34df22461006bdf2245db2aadf22480aad83a72480879ada7247e0d4a1a72456683e1a7248083332e7247e08e26e7245663d66e7247dc267ae724561d5bae72451fc2a6e72480ac8e1d60380ab16396038087d8d96037e0d881960356687c1960380879a336037e0d497360356683d73603808332876037e08e1c76035663d5c76037dc26707603561d5b0760351fc29c76038087d6ef16c7e0d862f16c56687a2f16c809af01ab2c7ef40f9ab2c6138469ab2c80980052b2c7ef11fd2b2c613556d2b2c7ebc43c2b2c61007ac2b2c5db2b9c2b2c8097fa36ce17ef119b6ce1613550b6ce17ebc3da6ce1610074a6ce15db2b3a6ce180ac86128e1809ae7628e17ef406e28e161383de28e18097f79a8e17ef1171a8e161354e1a8e17ebc3b0a8e16100720a8e15db2b10a8e17fb59fed16c6be319ed16c6968c92d16c7fb5e12f4e86be35b2f4e869690a6f4e869690a6e8887fd8b5b5f6c6c062fb5f6c7fb57855f6c6be2f255f6c6968a195f6c80980056f3c7ef11fd6f3c613556d6f3c61007ac6f3c5db2b9c6f3c7fb597a8f616be311a8f616968c0e8f6180ac25f5f617fd8b5b5f616c062fb5f617fb57855f616be2f255f616968a195f617fd9191f1e86c06931f1e86c0520ab4e87fd91e56d886c069856d886c0520aa8886c05175c4806c068f089806c0517249806c0689d01806c0511ec1807ef40d02b3c61384402b3c809ae4340807ef403b408061383ab40807fd7a13b26c6c051b3b26c6c060375ee06c0695f30e87fd8dd4d0e86c06574d0e86c0695f24887fd8dd4c4886c06574c4886c06988ab2c6c068fd28ec6bffadd5cec6bfe35f1cec7fd915d28686c068fd28687fd233d5c686bffadd5c687fd0bbf1c686bfe35f1c68751c6b4f4e87fd915bcc5c6c068fbcc5c7fd233c005c6bffadc005c7fd0bbdc05c6bfe35dc05c7fd9185461c6c06925461c7fd915b821c6c068fb821c7fd233bb61c6bffadbb61c7fd0bbd761c6bfe35d761c76c34bbfce4751c6b3fce46bff9b5e6dc7fd0a97a6dc6bfe237a6dc7fd21ec22dc6bff98c22dc7fd0a6de2dc6bfe20de2dc76c33ce7224751c5c6722480a22b9de2476b8e89de247512081de2480a0b3b9e2476b770b9e2475109039e2476c34bcab2c751c6b4ab2c76c343128ec751c62928ec80abe5e462480a3168c6248027bfbc624798c3dbc6242058e2bc62480ac8399d0380abe6fad0380a317a2d038027c0d2d03798c3ed2d032058e3d2d038087d953a617e0d8893a6156687c93a6180aad80da6180879aada617e0d49eda6156683deda6180833301a617e08e241a615663d641a617dc26781a61561d5b81a6151fc2a41a6180ac83a6ccf80abe707ccf80a317afccf8027c0dfccf798c3edfccf2058e3dfccf80ab16aa4d98087d94a4d97e0d888a4d956687c8a4d980aad8044d980879aa44d97e0d49e44d956683de44d9808332f84d97e08e2384d95663d6384d97dc267784d9561d5b784d951fc2a384d980ab16a34f58087d9434f57e0d88834f556687c834f580aad7fd4f580879a9d4f57e0d49dd4f556683ddd4f5808332f14f57e08e2314f55663d6314f57dc267714f5561d5b714f551fc2a314f580ac8e7df6d80ab1699f6d8087d939f6d7e0d8879f6d56687c79f6d80aad7f3f6d80879a93f6d7e0d49d3f6d56683dd3f6d808332e7f6d7e08e227f6d5663d627f6d7dc26767f6d561d5b67f6d51fc2a27f6d80ac8d9f3418087d85b3417e0d879b34156687b9b34180aad715341808799b53417e0d48f534156683cf53417e08e1493415663d5493417dc26689341561d5a8934151fc294934180ac66ede5980a97725e5980749b15e597d26da15e594b988b15e5980a91158259807435482597d2674482594b982548259806e55b82597d2094b82594b9245b82597cc87b482594b3a2c4825946458ac825980ac66dcb8580a97714b8580749b04b857d26da04b854b988b04b8580a91146f8580743536f857d267436f854b982536f85806e55a6f857d2094a6f854b9245a6f857cc87b36f854b3a2c36f8546458ab6f85806da8593597d1fe7593594b9198593597cc7cde93594b397ee93594644dd693597fd9186ece16c06926ece17fd8ba5f99d6c06345f99d7ef3f04172461382741724809a8bef99d7ef3ab6f99d6137e26f99d7fb5c1d17246be33bd17246968eb11724809a7d16eb17ef39c96eb16137d396eb180ac605c7037fd8f01c7036c066a1c7037fb5b2bc7036be32cbc7036968dbfc70380abe2ff42f7fd872bf42f6c05ecbf42f7fd7a40f16c6c051e0f16c751c68b316c75178113f248043b69233d8043973f33d801a5afc33d8008bc4c33d76c2e2f5f6c765eac6cf6c76c2e2f5ee8765eac6cee876c34b96d8876c2e2f5288765eac6c2887688518956c76885151a6c7687be7c96c76993dd996c76879f2996c6c06793bf3c76b1ad1ef3c7fb59fed0596be319ed0596968c92d0597ef3eb13cd261382213cd27ebc40bba59610077bba595db2b6bba5980ac8e9733480ab16b33348087d9533347e0d889333456687c9333480ac895eb1380ab117ab138087d41ab137e0d835ab135668775ab138098001f9e87ef11f9f9e86135569f9e861007a8f9e85db2b98f9e880ac895f1d2809aeaaf1d27ef40a2f1d26138412f1d28097fae71d27ef11a671d2613551671d27ebc3e571d2610075571d25db2b4571d27dc1e1b9c59561cd5b9c5951fba479c597fb5c1a49e86be33ba49e86968eae49e87db9c1468595614b54685951f3840685980a977a7dd280749b97dd27d26da97dd24b988b97dd280a977a71727d26da971724b988b9717280ac45489317fd8d5089316c064f089317de8d3874e87de8d34f9e87de8ce171e87de8d3868887de8d34ed887de8ce165886c068f3fe506c068ca408076c1ca9c48080ab0b0008076c3465f26c809aed13ae87ef40c93ae861384393ae876b1ace79e876b1ace6d887fd91b83b616c069583b617fd8dcddb616c0656ddb6180abf97e3467fd8893e3466c06033e34680abf97d6e67fd8893d6e66c06033d6e67ad4c2f92ac7a0152b92ac7cc87a31c6c7bf509f1c6c7ad4ba4106c7a014a0106c7beab30c46c7acc606046c79f8f02046c7a0152bdcec7bf51632ce87ad4c2f92287a0152b92287cc87a31be87bf509f1be87ad4ba40fe87a014a00fe87beab30c3e87acc60603e879f8f0203e87ad4c2fdc687a0152bdc687cc87a111947bf509d11947ad4ba205947a0149e05947cbe232b9947beab2eb9947acc603f99479f8efff9947ad4c2e805c7a0152a805c7cc87a0c7547bf509cc7547ad4ba1bb547a0149dbb547cbe2326f547beab2e6f547acc603af5479f8effaf547ad4c2e361c7a0152a361c7cbe0aa97947bea9a697947acc47bd79479f8d77d7947ad4b0866dc7a0140466dc7cbe080d3947bea97cd3947acc452139479f8d4e13947ad4adea2dc7a013daa2dc7ac6e7546dc79f377146dc7ac56f706dc79f1ff306dc7fd912387dc6c068c387dc809aed7e72c7ef40cfe72c613843fe72c7ebc412672c6100782672c5db2b72672c809ae9fecec7ef4097ecec6138407ecec610074a6cec5db2b3a6cec8097f795eac7ef11715eac61354e15eac7ebc3b05eac61007205eac5db2b105eac8097a226a617ef0c1a6a616134f8a6a6180a9797da2180a91b4cf007eb55e17e6160f99517e615dabd417e618097fdab8607ef11d2b8606135542b8607ebc411b8606100781b8605db2b71b86080ac7fe2760809ae1327607ef400b2760613837b27608097f16a7607ef110ea760613547ea7607ebc34da76061006bda7605db2aada760751aed4acec7fb17362c686bdeed62c6869649ca2c687fb16d375a06bdee7375a0696496775a08048ee1f1057cbe234c4617cbcab684617acdd84446179fa6804461463b32cc46145bfdbfc3597ebbdb5d56c6100125d56c5db2515d56c7fb5e12aaa86be35b2aaa869690a6aaa87fb5e11fc606be35b1fc6069690a5fc6080a59fd9456804d86694567b58e4e945635f80fe945680a59013c42804d76a3c427b58d523c4235f80023c4280a59fc959e804d865959e7b58e4d959e35f80fd959e80a59008746804d76987467b58d51874635f8001874645b2cd5abb7751c4bf1724695ef147bd97fd5ac42ce86c032642ce87fb52f7b0d96be2a97b0d9696858bb0d980a91041bd27fd5a001bd26c031a01bd2695e89926c945b3fd8935976c345aece17658a9bd6294812e741a6c51fb781996c4812351996c516de5fa96c4784a2fa96c51fc2a419e84812e7419e851fb78198e8481235198e8516de5fa8e84784a2fa8e851fc2a40d884812e740d8851fb7818c8848123518c88516de5f9c884784a2f9c885f7fc76f56c51fc0b2656c4812c82656c5f2d104356c51c1303356c47d7ed3356c5f7fc737a6c51fc0aeea6c4812c7eea6c6916530ba6c5f2d100ba6c51c12ffba6c47d7ecfba6c691576b036c5f2c33b036c51c053a036c47d710a036c6915575d36c5f2c145d36c51c0344d36c47d6f14d36c76c3024893c80ac451146c80598de546c8059254396c80ac45113e880598de53e8805925438e880ac451078880598de478880592542c88809ad09443c7ef3f01443c6138271443c809a870de3c7ef3a68de3c6137dd8de3c7fb176e71616bdef0e71616964a02716169164636161809ad0943347ef3f0143346138271433480ac25bdd3476b1639893c76b16398ee86137fce13e87ef3c5e07886137fce07887c020b15d61408a7915d614089aaa66616c0654b0c4e6964257756c8082ad395a57e085c795a5566350795a58081284752f7e06d78752f5661cb8752f808306a15d27e08b5e15d25663a9e15d28082887694e7e0837b694e56632bb694e7bccee32ee840555c32ee84055545e2d27c06536ec59408ec16ec59408eb1c544e56031696859805fb426745805fa71932f80596e923e87c383d523e840c0ab523e8805966bd7d27c38357d7d240c0a37d7d2806db61f3e67d1ff51f3e64b91a61f3e65650bfe556c7dc0efd556c561be3d556c72f1260156c721db5c156c7dbf589e56c7cebe85e56c7f8ca4b49e86bba1eb49e87dc2486656c561d3c6656c7c401476d6140c88276d617e084f6c9615663436c9617dc1b559961561ca959961807484199e87d017dd47d24b732ed47d280748418d887d017dd3b724b732ed3b725534861616151e6c5161617f8bd3713d27d1182b13d27f8bd3707727d1182b077280732bc04e87d256ac04e84b971bc04e88072ece29e87d252be29e84b96dce29e880729b877d280727bc51d27d24bac51d24b966bc51d280732bbf8887d256abf8884b971bbf8888072ece1d887d252be1d884b96dce1d8880729b86b7280727bc45727d24bac45724b966bc45727dbea0ce661561994ce6618070e2298d28070e228c7280ac084b79480a4b0d77947e6f62f37947a4e31b37942b28cef779480aa4217f9480a2eaa3f947d75773bf94795445fbf942b28c1ea3947e69afc3b947a487e83b942b24d4edf947d6a32cbb947949018bb942b1d7d79f9426f7e48df9422d6b34df9480aa48ed7d480a2f1797d47d757e117d479544cd17d42b28cbd001480a882b9fd480a12b45fd47c7b9259fd4785a6119fd42b28bec2c147d6e11bb7d4794ce07b7d42b2318a04147c6e94c37d4784d63837d42b1bc12c41425fe02bc41421dcd17c4147e69a2915947a4871515942b24cacbdd47d6a25995947948f4595942b1d7357dd426f7da6bdd422d6a92bdd47d6dfdb3994794ccc739942b2304985d47c6e80bb994784d4f7b9942b1bad245d425fdeeb45d421dcbd745d426eeb4ef9d422cd83af9d425ef37f79d421ce06b79d480ac084b50080a4b0d75007e6f62f35007a4e31b35002b28cef750080aa4217d0080a2eaa3d007d75773bd00795445fbd002b28c1ea1007e69afc39007a487e839002b24d4edd007d6a32cb9007949018b9002b1d7d79d0026f7e48dd0022d6b34dd0080aa48ed54080a2f1795407d757e1154079544cd15402b28cbcfd8080a882b9d4080a12b45d407c7b9259d40785a6119d402b28bec29807d6e11bb540794ce07b5402b2318a01807c6e94c3540784d63835402b1bc12c18025fe02bc18021dcd17c1807e69a2913007a4871513002b24cacbb407d6a25993007948f4593002b1d7357b4026f7da6bb4022d6a92bb407d6dfdb3700794ccc737002b2304983407c6e80bb700784d4f7b7002b1bad2434025fdeeb434021dcbd7434026eeb4ef74022cd83af74025ef37f774021ce06b77407e69a2747107a4871347102b24cab46747d6a257c7107948f43c7102b1d734067426f7da5467422d6a9146747d6dfd96b10794ccc56b102b230480e747c6e809eb10784d4f5eb102b1bad0ce7425fdee9ce7421dcbd5ce7426eeb4d827422cd839827425ef37e027421ce06a02747e69a25d3d07a48711d3d02b24ca9d3347d6a25653d07948f4253d02b1d732933426f7da3d33422d6a8fd3347d6dfd7f7d0794ccc3f7d02b230469b347c6e80877d0784d4f477d02b1bacf5b3425fdee85b3421dcbd45b3426eeb4c0f3422cd8380f3425ef37c8f3421ce0688f3426eea1853f422cd70453f425ef248d3f421cdf34d3f426ee9477ff422cd6337ff425ef177fff421cde63fff4802eda392807a66c8792802b1cb07928079d9d2f92802a8fbaf92802320c8b928079cc9bf52802a8283f5280231391b528022635ed5280802eda017547a66c8417542b1cb04175479d9d2c17542a8fbac17542320c88175479cc9bbd7542a8283bd7542313917d75422635e9d75480abf822e7880a4a0aee78803ae88ee787a72d6cee782b28becee7880a3e7d29dc803a2fb29dc7a721df29dc2b2805f29dc802fe8769dc7a67d6b69dc2b1dbeb69dc79dae1369dc2a90c9369dc2321d6f69dc80ac0208af880a4aa94af8803af274af87a72e0b4af82b28c8b4af880a3e51f29c803a2cff29c7a721b3f29c2b28033f29c802fe5c329c7a67d40329c2b1dbc0329c79dade8329c2a90c68329c2321d44329c80a3ddb081c803a259081c7a7213d081c2b27fbd081c802fde5481c7a67cc9481c2b1db49481c79dad71481c2a90bf1481c2321ccd481c80a3d09e9dc803a187e9dc7a7206be9dc2b27eebe9dc802fd1429dc7a67bf829dc2b1da7829dc79daca029dc2a90b2029dc2321bfc29dc80a3d3a71d8803a1b871d87a7209c71d82b27f1c71d8802fd44b1d87a67c28b1d82b1daa8b1d879dacd0b1d82a90b50b1d82321c2cb1d880a3dd8ce58803a256ce587a7213ace582b27fbace58802fde30e587a67cc70e582b1db470e5879dad6f0e582a90bef0e582321ccb0e587fb5de8e72c6be3588e72c696907ce72c7fb176e272c6bdef0e272c6964a02272c691e256272c7fb5db0ecec6be3550ecec6969044ecec7fb17362cec6bdeed62cec69649ca2cec691e21e2cec7fb5d86deac6be3526deac696901adeac7fb170c1eac6bdeeac1eac69649a01eac691e1f41eac751c6b179e876c342488fc751c61c88fc80ac85803fc80ac857f79c80865bff13c769d18ff76c76b1a3d04808097f6d035080ab117ac3c7e0d835ac3c5668775ac3c80ab11430348087d3e30347e0d83230345668772303469690a379e880ab144e4888087d6ee4887e0d862e48856687a2e48880ab13dee048087d67ee047e0d85bee04566879bee047fb5dbbe5886be355be588696904fe5887fb5d7a88fc6be351a88fc696900e88fc80ac800f49c7fd90fcf49c6c0689cf49c7fb5d26f49c6be34c6f49c6968fbaf49c80ab0d63c9c7fb5de23b6c7ee26b4776c7fb5de23ae87ee26b476e87fb5de22e887ef40a2e5887ee26b46a8876c2b6b5ee076c2b6b58b07fd889758b0809aeaaf1e86138412f1e8809aea776d27ef409f76d2613840f76d2809aed830597ef40d0305961384403059809aed13a4e7ef40c93a4e61384393a4e679bd83bd6149e00f3bd6180946eb7d61805f92a7d615be50a47d613e294147d61675aa06cd61499ed76cd615b84022cd613dc8392cd61679bd794c6149e00e94c6180946e10c61805f9200c615be509a0c613e2940a0c61675a9fc5c61499ed6c5c615b840185c613dc83885c61675a07b8361499e3eb83615b8369783613dc7a0783616759a9bf361499de0bf3615b830b7f3613dc7427f361679bd83bc5949e00f3bc5980946eb7c59805f92a7c595be50a47c593e294147c59675aa06cc59499ed76cc595b84022cc593dc8392cc59679bd794b5949e00e94b5980946e10b59805f9200b595be509a0b593e2940a0b59675a9fc5b59499ed6c5b595b840185b593dc83885b59675a07b8259499e3eb82595b8369782593dc7a0782596759a9bf259499de0bf2595b830b7f2593dc7427f259679bd83a9c949e00f3a9c980946eb69c9805f92a69c95be50a469c93e2941469c9675aa06b9c9499ed76b9c95b84022b9c93dc8392b9c9679bd7938c949e00e938c980946e0f8c9805f91ff8c95be5099f8c93e29409f8c9675a9fc48c9499ed6c48c95b8401848c93dc838848c9675a07b6fc9499e3eb6fc95b836976fc93dc7a076fc96759a9bdfc9499de0bdfc95b830b7dfc93dc7427dfc972209db496c4a7b91b496c723d3f9296c4a98339296c665502a296c3eaff6a296c72209cd5d6c4a7b90d5d6c723d3eb3d6c4a9832b3d6c665501c3d6c3eaff5c3d6c74e78ca31617fd8ff0443c6c06790443c7fb5c1a443c6be33ba443c6968eae443c7fb597a893c6be311a893c6968c0e893c7fb5781de3c6be2f21de3c6968a15de3c74e78f3ef3c808305c2a6c7e08b502a6c5663a902a6c7dc23a42a6c561d2e42a6c51fbfd02a6c751c4bc4a6c74e76fb4a6c74e745b8f6c76c2e2be46c751c023e46c74e7262e46c80a8f71896180741b089617d265a089614b980b08961802ed4c8f547a66c308f542b1cab08f5479d9cd88f542a8fb588f542320c348f54802f90bacc07a677efacc02b1d66facc079da897acc02a90717acc023217f3acc0802fe8628a07a67d6a28a02b1dbea28a079dae1228a02a90c9228a02321d6e28a080a8f71754580741b075457d265a075454b980b07545806e55ca63c7d2094ca63c4b9245ca63c806db92b5347d1ff82b5344b91a92b534806e603b6317d209f3b6314b92503b631806db68f1137d1ff58f1134b91a68f113806e40e84a57d207fe84a54b9230e84a5806e33db08f7d2072db08f4b9223db08f76c307f0c4e751c2770c4e807325df8c97d2564df8c94b9715df8c98072a8938457d24e7938454b96989384580729b8642f7d24da8642f4b968b8642f76bea0439be7517bfc39be76be619d8b67517811d8b622635eb22e07fd76804e346c04e204e347fd760302136c04da302137de8cd66cec7de8d37c7247de8c73b6247bf51627f247ebc412b16c7de8d0eb16c7eb55f2e56c7de1eeee56c7eb3e74a56c7de0770a56c7fd233d12286bffadd122880a5a3fb5987fd233bb5986bffadbb5987518f8fe2a880a21f4709476b8dc470947fd7a40a72c6c051e0a72c80ac85fcbd880ab0e18bd88087d0b8bd87e0d7ff8bd8566873f8bd8809ae1327e47ef400b27e4613837b27e48097f16a7e47ef110ea7e4613547ea7e47ebc34da7e461006bda7e45db2aada7e47fd86264ffb6c05dc64ffb7fb52504ffb6be29f04ffb69684e44ffb7fd7a673a616c052073a61809ac8a636d7ef3e82636d61381f2636d5dab6e969df806e4e5bed47d208d5bed44b923e5bed480a63f4c3e5806d73864877d1fb2864874b916386487807242a41df7d2481a41df4b9632a41df80ac272a64180731c634f57d255b634f54b970c634f57fd6df098a56c0459098a57fcf80f09f56bfcfaf09f58069667bc677d1ba57bc674b8d567bc6776bf7271440751891f14408069084b13b7d1b474b13b4b8cf84b13b76c02d4cd6175194cccd617fd6000cd616c037a0cd617fd545314406c02bf31440806e51e0354809719dcd037ef0395cd036134705cd0380a73853f725d4a00457d98097fa2105c7ef119a105c613550a105c769e905505c7695cf58625768adac2215804ded47abd7664aa47abd7660f33de91804976c2ffd808655507dc801f98333f9765992991d1807c1f43ca5802405c37397fd3a6387ff6c0120387ff80696394b1f7e7d5d303dd60c194303dd80a6f6c0f347eed055980361313c598037ea0d0b656c60e507b656c7e8f320656c60d3690656c76c345aec687ea0be54b6860e4f554b687e8f1fa4b6860d356a4b687ea0d0ab72460e507ab7247e8f31fb72460d368fb7247ea0b8294a060e4ef294a07e8f19794a060d350794a080a73e255928094083e5927eed27be59261315ebe5928097fdab8e47ef11d2b8e46135542b8e48093c3e59347eece36593461311a659345d4a00616617ea047a689260e47ea68927e8ea8f689260d2dff68927cf94568c034b361a58c03809ae1279187ef400a7918613837a7918809ae74821c7ef406c821c61383dc821c80ab9f634437fd82f234436c05a9234437fb4f1c34436be26bc344369681b034438097fa322287ef119b2228613550b222880a8f217c6180a8f0ea1198093a08a9bb7eecc00a9bb6130f70a9bb80a6f40ab9c8025b64840f798a344840f2056d94840f8092016e9417eeb20ee941612f57ee94176bf2df544375184d754437cf91ff9d344b6ad0f9d347cf921a00684b6ad2a00687cc445900684b35f6900687df8edf7d185653e1f7d187cba859b5bb4b2c369b5bb806db68f8616b8a7b00ee57f339fb9c656b6119b9c6580ab16dbc607fd7a69bc606c05209bc60806db6752157d1ff5752154b91a6752157f61ac8b5436b8f268b5437f3b3b0c1bb6b68b50c1bb8087d0b41988009dfa9a307ac6d9d8b15356604d8b158021e4070bb7df8fa4eaa85653ee4eaa87b063a9aad935a5659aad97acdbc8bb1279fa4c4bb127acdbc7c30e79fa4c3c30e4eb3b99ddc57b3bcfc0ee535dafac0ee57ad21504ae535714004ae57b0dcca690535acf7a69057b3bcfabfbd35dafaabfbd7ad214efbbd35713fefbbd7b0dcc87fb135acf787fb18041de12b1f76589b18243801e9b7fa437635587fa437b0630e00c535a55be00c57b0630bc04d35a55bbc04d35644bedfd431d6a494be52e88e394be579f1b65feb431d6a47ac4d2e88e37ac4d7ac526906b079f1b6506b02e7d9fdddc579f1b0adfd42d4864adcd4804e04e62e17b5963662e135f88e662e180a5a10a2e17fd7a57b3416c051f7b341804e04d83197b59635831935f88e5831980a5a0fc31980ab15b1db97fd7a571db96c051f71db9804e04c5ebd7b596345ebd35f88e45ebd80a5a0e9ebd80ab15b5c1d7fd7a575c1d6c051f75c1d804e04bc8b17b59633c8b135f88e3c8b180a5a0e08b180ab15ac6957fd7a56c6956c051f6c69580961de63457eef3d663456133746634576c1d2bb341751af23b3417cfa5367d6c4b6c0467d6c7cc57757d6c4b372857d6c7b166e3465635b599346567acff374656356f1e746567b166e1a6be35b5991a6be7acff35a6be356f1e5a6be7d8fbb9164655eaaf916467d7e1ce164655d910e16467ac6dcb0745356607b07457ab52ba80b9355456a80b972c0dd158685505141586872af3e6586854f3756586872c11ba121c550552a121c72af7cf121c54f3b3f121c24d6a6011102e8b0cf111024a1c9f11102ebf4c6add424d6096add42e8a705add424a12d5add47f967c6c9bd6bc3f66c9bd7f96f9c66f16bc473c66f17d90a44d4687d7f059d4687d90e2d8e1c7d7f4428e1c452f9406b9044e91946b90452f3610a7c44e8bb50a7c315d0e06b907cbecb72a594b307c72a597cbeeab47854b309bb47857cac663c8724b1e173c8727cac084675e4b1db94675e7acf78bbf81356ea3bbf817b0585bc87235a4b0bc8727f329c3e1736b60163e1737f66286d51d6b93a26d51d7f661ec3db16b9398c3db1808313e64e880596ec9ee87699f0019e880833338f3c76c1d14eb3180a79986b5980611ec6b597c3fed86b5940c85b86b597df86d26261565361262617dc1d4ac8e8561cc8ac8e880aab5e6a597df43212059564f26120597dad2445459560818454597698512d84e805e2f3664e7674ec3664e806c82f954e7df3f36c059564ee76c059805deae75c97c3cb9a75c940c527a75c97dfba0cca61565694cca617df8f7b71615653ebb7161807167f15d2807167f0972805ff2cdb617c3ec18db6140c72f8db617c0643c5459408eb1c545968f14a07f6180495f447d280495f43b72806cc6d7dd27e085c789c9566350789c980816bef5597df39f05459564e93054597fb597713e86be311713e880812810d5980ac25bd7047324683e1613a7d624cf6c3ed13155f617dba8b243317c2a13c2b617df3605f459808199661617e0729531617ef3a68d7887c3d2a56b6140c59856b617ee2276828855689f3e161563bf02b1617e0748a61617bcea4853e8405712853e88049014b7d27c01b9baa59408a27baa597c3c80aa76140c4eeaa7616be2f255ee856155fd196161263f15f6c809a870d7887c120b29761409a79297617c11ad30659409a1b306598047d019204807175364e8805f49210137c3e17e101340c685e101380598b7fe727c385a3fe7240c0c83fe7280594cd9ce67c381b99ce640c08999ce6805e50b51be7c3d1f751be40c58d751be805db4160b67c3c82d60b640c4f0d60b65499f73f56c54995aa04e86842e30356c7d10bcbda6c7d107e179e87df58d3f4e8409a7e297887c2baaf953140b418f95317c2b4d003a540b3bb003a57c3e17e176140c685e1761805969917617c3e173a55940c6853a559805968ea5597fd7680556c6c04e20556c80a9606156c7fd767cd9e86c04e1cd9e880a960299e87fd91bf2b316c0695f2b3180ac28599e67fd8b8199e66c0632199e680ac25bcfab7fd8b57cfab6c062f7cfab6bccd74f334805927a73e67c37f6673e640c064673e680818e151be7e073d551be566231551be7c3ae3929ab40c351929ab806162dc93c80832b64331804de8a72db807286a49e6768943a49e67df87ccf334805feaf8f6c7c3eb9b8f6c40c727b8f6c805f4e223e87c3e1ce23e840c68ae23e87e0d49ed33456683ded3347dfbea1b56c5656de1b56c7c2e708e44e40b6de8e44e7d24c5a49e64b9676a49e67df52692c5956501a92c597dc0e800961561bdc00961807323b31725451c5f556c5451be2096180813555c597bf4d411c598081284884e7bf4c70484e7ebc412ab317c07eaa5c59409058a5c597c07dd9884e40904b9884e7cc4adb09e64b365eb09e67df5c4109615650b8109617acdd8443e87fceaf11edc7eb1e6a6e1c7dde7666e1c7fd0b33062c6bfe2d3062c7fd4258186c6c019f8186c80a919e1f2c76bfd6e1f2c80747b61821768b386182180a22b993e47d022d184f54b73de184f580a228fcfe47cf432d42354b65e3d423580a795a0d948092e15636d808ec54f8ad5d546296a61536b1f96a615d52eab2a615369a7b2a617cac81545217b02b10c521460baece9743c226bce974460ba8ea6343c2265ea6343bacb1aaaf44b72084ba617d0048eba214b71f9eba214b1e356496180a5a174e287fceb8bcf606bfc32bcf6079674ae8d032033efe8d037967340cfc32033d90cfc376b8dfc6ad4795cb792db720295c92db7795cb2dc4b7202957dc4b7486508f9eb575156e1e6dc7511fbd1edc7fd599d1b6476c34bbfc607fd22db53e876b1ace7a6180ac8c238e4809aeaa5de1809aecd762176c3492e72c8097fae71597ef11a67159613551671597ebc3e57159610075571595db2b45715980ac8945875809aea958757ef40a15875613841158758097facd8757ef11a4d8756135514d8757ebc3e3d8756100753d8755db2b43d87580ac82463f5809ae3963f57ef403163f561383a163f58097f3ce3f57ef1134e3f561354a4e3f57ebc373e3f561006e3e3f55db2ad3e3f580ac86459a17ef407159a161383e159a180ac8639089809ae7890897ef4070908961383e0908980ac7daf492809adeff4927ef3fe7f4926138357f49280a5a17986880a5a10a25280ab0e619a17fd79e219a16c0518219a18025e320ef3798a6120ef320570620ef38022ebea473798769ea47320540eea47376c1cb29eac751aeaa9eac74e112c84f576b1a45deac80a310bbb3b8027b9ebb3b798c37ebb3b2058dcebb3b80abd2dcada7fd8629cada6c05dc9cada76c292b543b751bb23543b7fd60f2c4f56c03892c4f57fd767536036c04e15360380a95fa9edf7fd5ef69edf6c036969edf80975d4a5258085be9a525806e60d7ea07d209fd7ea04b9250d7ea080a9799872180a9779e8d980749b8e8d97d26da8e8d94b988b8e8d980a310bbab78027b9ebab7798c37ebab72058dcebab77fd915cde286c068fcde287fb5d86de286be3526de28696901ade2880ac6419f59809ac569f597ef3e4e9f5961381be9f5976c1cb29e28751aeaa9e2880974af75397ef06a775396134a1775397cc6ffacda84b38b0acda87cf4d5535e84b6686535e87fb073b5d036bddedb5d037ebabf9762460fef6976247eb9c615d0360fdfd15d03807c20fd5397e01d03d539565cc43d539806e5e41ea87d209d41ea84b924e41ea8804c4da27d97b57ac227d935f6d7227d9808fab7155b7ee8caf155b612d01f155b801f8867231798406672312050ab6723180a794c725c7ebacbd87247de75b9872480ac8e17edf809aef67edf7ef40ee7edf613845e7edf8097fc8a37b7ef11c0a37b6135530a37b7ea90d984f560ed44984f57ea8ce82edf60ed0582edf76c1c7947dc691d2235d036849b1f5d037cc6f9816e04b38aa816e07ebbe51c60361001c1c6037e7c41ac59d60c078ac59d7d000a536c64b71bb536c67cbeba0e8b64b306b0e8b67ebac5ad05c60fefcad05c7cfd86c64f54b6f37c64f57cfcdbe56c64b6e8ce56c64b2ed3d78b67cc482d68927bf112968927be9b2978b680732b784f57cbad5637d74b2c86637d745b2ca1232f3bc9871232f45a12b6232f3bb7e86232f7ad4c05ce283573eb5ce287e5487b35f56098beb35f580336f1e6607ac56f38ba535649a38ba57b2f82c279d35ceadc279d32a0706a29132eb9748e457cbe23148d24b2fd4148d27cac7f22bce4b1e3022bce44df37b07b75c5a1e5656c48859aaa8614f96910d4ec5c542c64bec487cbe98ce14f921d203ec31d8ec886e131d3038b4e17cc70e8a2a87bf39e4a2a87cc877957e87bf507557e85c5a1e4b7245c54263952478dd8d2cb6078dc06700a07de75582c687eb53c289d27dded8d40527cb54d487597b0cf197dd97cb1da8c94e7b097edbfce80865f0b0e8769d1c0b0e88080eea35d27697aba35d280498133b5976603e33b598047a5aed4e765e62aed4e703d1d52dd97cb3d5d3d597cb193da24e4a9706b2f154a930b5b4ff1fa5b48433c7cc488429924b3639429927cac846484e4b1e356484e805f7bcc08f804de2e8f1976649fe8f1976b1aa73860806cbe8125976837b812597d14e0b7f247cf55345c1f7b474a6005c7c8b9b0a1b780957facc03806114d6120804d87f3c5c80611757ed47f65417f66c6b92bb7f66c7f653eb86b46b92b8b86b47bf389461207cc6fc07ed47bf38bc7ed4804a34d13c17b5593513c135f4be513c180a44dad012809659b552d7eef793552d6133b03552d808fb2da59f7ee8d25a59f612d095a59f809fb7f15247fcc47b15246bf9c1b15247d6f10060cf55ca04060cf7d6c03befb955c6f7befb97e9f84516b560e3bb516b57e9bef6e99f60e0266e99f4b38aa86120794ddec60cf201a83c60cf7cf89e8c59d4b6a4f8c59d43798a30d337ea39046f3560e7c746f358097f406be47e9f18a25dd60e34fa25dd1bd47e30d337ef11386be4801235b2526807ef02cc567b28b6b87b135c7e1b87b17b2e1f5959d35cd4a5959d802048f523b45ff393f6035a5e3ce3d2e7bb7b9396667937e12b5cc2004862b5cc792632d67881ff2d7d67887a0ac7998b65870b595d7c7bf0d3a9d348093cf2c2cf7eeceeac2cf613125ac2cf801869837cd797ce7837cd20498c837cd7fa2c7ef8606bd041ef8607dfbe76f8605656db6f8607d6eedd5d4f55c9e1d5d4f8025e32e0cf798a612e0cf2057062e0cf80471d0084e7b527b8084e35f1a68084e7fd90f979186c06899791880a8e25bd717fd5721bd716c02ec1bd7180470cd488a7b526b5488a35f1965488a803f19443247b4a77c432435e9a2c4324794dbc95d4f201a6195d4f7eb35dfca0360f794fca037d264ef54b14b97fff54b1806cb424ff58074064bd717b15e73c2ea35b5123c2ea7b15693d51135b4943d5117b152b4c4b035b4564c4b080740ff54b17d8fb9fd51155eaadfd5117909854aae51fd62a4aae57b053a8a94335a4658a9437b155ea06be35b489a06be7d8f7c0c4b055ea700c4b07ab065caae5354f90caae5486aaf330291fa9e53d4ec792a33cc50f1ff6d8cc50f78d8cb229ac1fa570229ac791e4461acd1feae961acd792a304364f1ff6d54364f791ccbc8b0d1fe970c8b0d1c8a5c6a56579fb7656a561c8a5e1070d79fb77c07421d5e13f315b7acf945f2bd1d5dfdcc24f7acf7ba09f15c7606099457eb53a6b26160f9716b2617eb380d0d9260f7b7d0d927b157efe8cd35b4a9fe8cd80497b2163d7957f3df18d202498df18d48f09b4a2f37bf0eeba2f32e1cc47f8952d4946d0bc91d5d6806dd978db0308cd88092d4a39e17eebf4239e161302b239e180a893d783480a606b7abd804c4d7c6e57b57abfc6e535f6d6fc6e57b156156a5635b48c56a567b1562c074235b48dc074279451cd86d62011c1d86d67945123d77e2011b73d77e7e8ecb918617c147ad18617cc5141b7247bf1a3db724768ad307c61805bf48f84e7e94c179c3460d8f879c34806d526fb347cc751d0cbb4b3902d0cbb7de8c49a7e45643b89a7e47de8c49a7605643b89a7607b1ddb4f2ea35bd064f2ea7cba82d17174b2c33d171774e78f347247ee26e483247eddfcf2b6079cb40b8d4678d498650521fa13d6505261354e15e285d1ff1317e57de755685987d6697fc3344389721dd0f200a3dafd0f1f8ee700498805c17df8617672d4df861791f1bdccc41febc0dccc478d7c969fcd1fa46e69fcd2ec3dd6b61c7ede06978607e0c0496b601be4661dd0f7c7e0f8d96432e899c83257d265d3b8f57d14b63d61554f28676e2579f3698931179728d14db3203f3214db379728cf42db203f31f42db7e0c0e466a8566702466a8793d4a6048b2009ef6048b7d69202482055c4142482079625b7fd03202f007fd037947eee4820201493e482024edaaf93e85da1187b16c53b7d57b16c5d1e1f225651fa137026467e7d06f9fa160c13df9fa156153dd2ce47da8ab22ce47d90c622198
def decodeMove (w : ℕ) := (moves12 >>> (44*(w >>> 10))) % 17592186044416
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
      matchNext (a::xs) L (w % 8388608) && replay K xs L tail (w >>> 23)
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

end Ind20

namespace Ind20
open Finset

def Cert (m q : ℕ) (K : Deck) : Prop :=
  ∀ F : Family, F.card = m → n4 F = q → Lin F →
    (∀ a ∈ F, a ⊆ I12 ∧ (a.card = 3 ∨ a.card = 4)) → Focus q F → Moves F K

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
    (rem : (d = 3 ∧ r = q ∧ q ≤ m) ∨ (d = 4 ∧ r = q+1)) (width : K.width = m) (srcQ : K.four = q) (dstQ : L.four = r) (straight : m = 5 → q = r)
    (prev : Cert m q K) (complete : Complete d S)
    (step : Expands K L S) : Cert (m+1) r L := by
  intro F num four lin shape supp
  obtain ⟨a, ha, size, rest, best⟩ := lowChoice (takeForAdvance num four shape rem)
  have count : (F.erase a).card = m := by
    have h := card_erase_add_one ha
    omega
  obtain ⟨e, hI, hO, i, hi, eq⟩ := prev (F.erase a) count rest
    (fun b hb c hc => lin b (mem_of_mem_erase hb) c (mem_of_mem_erase hc))
    (fun b hb => shape b (mem_of_mem_erase hb)) (focus_erase supp ha (by omega))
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
    simp [num,rows,readRow_length,width]
  obtain ⟨f, gI, gO, j, hj, res⟩ := step i hi t ht ok sz
    (Or.inl ⟨by omega, pref, by rw [ins,dstQ]; exact focus_map e supp⟩)
  rw [ins] at res
  refine ⟨e.trans f, ?_, ?_, j, hj, ?_⟩
  · change I12.map (e.toEmbedding.trans f.toEmbedding) = I12
    rw [← map_map, hI, gI]
  · change O0.map (e.toEmbedding.trans f.toEmbedding) = O0
    rw [← map_map, hO, gO]
  · rw [relay]
    exact res

end Ind20

namespace Ind20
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

end Ind20

namespace Ind20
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

end Ind20

namespace Ind20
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
theorem maskFinish {u v : List ℕ} (h : MaskCover u v 4096) :
    Complete 3 u ∧ Complete 4 v := by
  have pair (a : ℕ) (ha : a ∈ List.range 4096) :=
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
end Ind20

namespace Ind20
open Finset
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
  t.all fun x => t.all fun y => !((m &&& paired x y) == 0)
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

theorem pairedOK_paint {b codes xs : List ℕ}
    (validH : (codes.all fun n => valid (sheet b n)) = true)
    (safeH : (xs.all fun x => safe x x) = true)
    (h : checkPair b codes xs = true)
    (x : ℕ) (hx : x ∈ xs) (y : ℕ) (hy : y ∈ xs) : Paintable (fam (x::y::b)) := by
  rw [checkPair,indexed_eq,matrix_eq] at h
  have p := List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_map_of_mem hx))
    _ (List.mem_map_of_mem hy)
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
end Ind20

namespace Ind20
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
    (∀ a ∈ R \ F, a ⊆ I12 ∧ a.card = 3 ∧ Extra m q F a) ∧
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

theorem target_map (e : Fin 13 ≃ Fin 13) (inside : I12.map e.toEmbedding = I12)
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
end Ind20

namespace Ind20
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

def pool (m q : ℕ) (b ts : List ℕ) : List ℕ :=
  if room m q == 0 then []
  else if m == 8 then
    if thinTest b then ts.filter fun a =>
      compatible b a && leastTest b a && thinTest (a::b)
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
    have h := thinTest_ok (x::b) (by simpa [fam] using thin)
    simp [pool,room,top,n,hx,fit,p,h]
  by_cases pair : m = 6 ∧ q = 0
  · have e := contender_ok (sz.trans len.symm) (extra.2 pair.1 pair.2)
    simp [pool,room,pair.1,pair.2,hx,fit,e]
  · have h : (m == 6 && q == 0) = false := by simp; omega
    simp only [pool,beq_eq_false_iff_ne.mpr free,beq_eq_false_iff_ne.mpr top,h,if_false,
      Bool.false_eq_true,List.mem_filter]
    exact ⟨hx,fit⟩
end Ind20

namespace Ind20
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

abbrev Rec := ℕ × List ℕ × List ℕ
def verify (m q : ℕ) (b ts : List ℕ) (v : Rec) : Bool :=
  let xs := pool m q b ts
  let codes := v.2.1
  if codes.isEmpty then deny m b v.1 && (!(m == 8) || xs.isEmpty)
  else (codes.all fun n => valid (sheet b n)) &&
    if m == 6 && q == 0 then (xs.all fun x => safe x x) && checkPair b codes xs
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
  · rw [if_pos pair,Bool.and_eq_true] at more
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
    obtain ⟨c,hc,ec⟩ := elig _ hy
    have e : R = fam (a::c::b) := by
      calc
        R = R \ fam b ∪ fam b := (sdiff_union_of_subset sub).symm
        _ = _ := by rw [eq]; simp [fam,ea,ec]
    rw [e]
    exact pairedOK_paint validH more.1 more.2 _ ha _ hc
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
end Ind20

namespace Ind20
open Finset

def FitsBoard (F : Family) := ∀ a ∈ F, a ⊆ I12 ∧ (a.card = 3 ∨ a.card = 4)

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
  obtain ⟨e,hI,hO,i,hi,eq⟩ := cert F five four lin (fun b hb => fit b (inc hb)) focus
  have hw : w ∈ insert w F := mem_insert_self _ _
  have inside : w.map e.toEmbedding ⊆ I12 := by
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
  obtain ⟨f,gI,gO,j,hj,res⟩ := moves i hi t ht ok full (Or.inr ⟨len,hcl⟩)
  rw [ins] at res
  refine carries cover ?_ goal
  refine ⟨e.trans f,?_,?_,j,hj,?_⟩
  · change I12.map (e.toEmbedding.trans f.toEmbedding) = I12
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
end Ind20

namespace Ind20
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
end Ind20

namespace Ind20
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
end Ind20
namespace Ind20
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
section
def t3 : List ℕ := [7,11,19,35,67,131,259,515,1027,2051,13,21,37,69,133,261,517,1029,2053,25,41,73,137,265,521,1033,2057,49,81,145,273,529,1041,2065,97,161,289,545,1057,2081,193,321,577,1089,2113,385,641,1153,2177,769,1281,2305,1537,2561,3073,14,22,38,70,134,262,518,1030,2054,26,42,74,138,266,522,1034,2058,50,82,146,274,530,1042,2066,98,162,290,546,1058,2082,194,322,578,1090,2114,386,642,1154,2178,770,1282,2306,1538,2562,3074,28,44,76,140,268,524,1036,2060,52,84,148,276,532,1044,2068,100,164,292,548,1060,2084,196,324,580,1092,2116,388,644,1156,2180,772,1284,2308,1540,2564,3076,56,88,152,280,536,1048,2072,104,168,296,552,1064,2088,200,328,584,1096,2120,392,648,1160,2184,776,1288,2312,1544,2568,3080,112,176,304,560,1072,2096,208,336,592,1104,2128,400,656,1168,2192,784,1296,2320,1552,2576,3088,224,352,608,1120,2144,416,672,1184,2208,800,1312,2336,1568,2592,3104,448,704,1216,2240,832,1344,2368,1600,2624,3136,896,1408,2432,1664,2688,3200,1792,2816,3328,3584]
def t4 : List ℕ := [15,23,39,71,135,263,519,1031,2055,27,43,75,139,267,523,1035,2059,51,83,147,275,531,1043,2067,99,163,291,547,1059,2083,195,323,579,1091,2115,387,643,1155,2179,771,1283,2307,1539,2563,3075,29,45,77,141,269,525,1037,2061,53,85,149,277,533,1045,2069,101,165,293,549,1061,2085,197,325,581,1093,2117,389,645,1157,2181,773,1285,2309,1541,2565,3077,57,89,153,281,537,1049,2073,105,169,297,553,1065,2089,201,329,585,1097,2121,393,649,1161,2185,777,1289,2313,1545,2569,3081,113,177,305,561,1073,2097,209,337,593,1105,2129,401,657,1169,2193,785,1297,2321,1553,2577,3089,225,353,609,1121,2145,417,673,1185,2209,801,1313,2337,1569,2593,3105,449,705,1217,2241,833,1345,2369,1601,2625,3137,897,1409,2433,1665,2689,3201,1793,2817,3329,3585,30,46,78,142,270,526,1038,2062,54,86,150,278,534,1046,2070,102,166,294,550,1062,2086,198,326,582,1094,2118,390,646,1158,2182,774,1286,2310,1542,2566,3078,58,90,154,282,538,1050,2074,106,170,298,554,1066,2090,202,330,586,1098,2122,394,650,1162,2186,778,1290,2314,1546,2570,3082,114,178,306,562,1074,2098,210,338,594,1106,2130,402,658,1170,2194,786,1298,2322,1554,2578,3090,226,354,610,1122,2146,418,674,1186,2210,802,1314,2338,1570,2594,3106,450,706,1218,2242,834,1346,2370,1602,2626,3138,898,1410,2434,1666,2690,3202,1794,2818,3330,3586,60,92,156,284,540,1052,2076,108,172,300,556,1068,2092,204,332,588,1100,2124,396,652,1164,2188,780,1292,2316,1548,2572,3084,116,180,308,564,1076,2100,212,340,596,1108,2132,404,660,1172,2196,788,1300,2324,1556,2580,3092,228,356,612,1124,2148,420,676,1188,2212,804,1316,2340,1572,2596,3108,452,708,1220,2244,836,1348,2372,1604,2628,3140,900,1412,2436,1668,2692,3204,1796,2820,3332,3588,120,184,312,568,1080,2104,216,344,600,1112,2136,408,664,1176,2200,792,1304,2328,1560,2584,3096,232,360,616,1128,2152,424,680,1192,2216,808,1320,2344,1576,2600,3112,456,712,1224,2248,840,1352,2376,1608,2632,3144,904,1416,2440,1672,2696,3208,1800,2824,3336,3592,240,368,624,1136,2160,432,688,1200,2224,816,1328,2352,1584,2608,3120,464,720,1232,2256,848,1360,2384,1616,2640,3152,912,1424,2448,1680,2704,3216,1808,2832,3344,3600,480,736,1248,2272,864,1376,2400,1632,2656,3168,928,1440,2464,1696,2720,3232,1824,2848,3360,3616,960,1472,2496,1728,2752,3264,1856,2880,3392,3648,1920,2944,3456,3712,3840]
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
theorem c3 : Complete 3 t3 := (maskFinish u4096).1
theorem c4 : Complete 4 t4 := (maskFinish u4096).2
def d10 : Deck := ⟨1,0,1,0x7⟩
def d11 : Deck := ⟨1,1,1,0xf⟩
def d20 : Deck := ⟨2,0,2,0x38007019007⟩
def d21 : Deck := ⟨2,1,2,0x7000f03100f⟩
def d22 : Deck := ⟨2,2,2,0xf000f07100f⟩
def d30 : Deck := ⟨3,0,5,0x1c00380070e001900706201900702a019007061019007⟩
def d31 : Deck := ⟨3,1,7,0x38007000f19007000f1c003100f0d003100f0c203100f05203100f0c103100f⟩
def d32 : Deck := ⟨3,2,4,0x1110f000f18207100f09207100f18107100f⟩
def d40 : Deck := ⟨4,0,16,0xe001c00380077000e00190073200e00190073800620190071880620190070a80620190071840620190071c002a0190070c402a01900705402a01900703402a01900738006101900718206101900708a06101900702a061019007181061019007⟩
def d41 : Deck := ⟨4,1,21,0x6401c003100f3400d003100f3200d003100f1600d003100f3100d003100f3100c203100f1500c203100f3040c203100f1a005203100f0e005203100f19005203100f18405203100f0a405203100f06405203100f09405203100f3100c103100f1500c103100f3020c103100f1120c103100f0520c103100f3010c103100f⟩
def d42 : Deck := ⟨4,2,13,0x2221110f000f1221110f000f2211110f000f29018207100f18409207100f12409207100f0a409207100f30209207100f12209207100f28218107100f21218107100f09218107100f60118107100f⟩
def d50 : Deck := ⟨5,0,43,0xc023200e00190076201880620190072a01880620190076041880620190073040a80620190071840a80620190071140a80620190073010a80620190076401c002a0190073400c402a0190073100c402a0190071a005402a0190070e005402a0190071c003402a0190070c103402a019007c8038006101900768018206101900760818206101900760418206101900728418206101900760218206101900738008a06101900732008a0610190071a008a06101900730408a06101900718408a06101900712408a0610190070a408a06101900711408a06101900730208a06101900712208a06101900738002a06101900718402a06101900709402a06101900705402a06101900718202a06101900709202a06101900705202a061019007e0018106101900760218106101900720a18106101900702a181061019007601181061019007⟩
def d51 : Deck := ⟨5,1,71,0x5403100c203100f3201500c203100f2a01500c203100f1a01500c203100f6101500c203100f2901500c203100f3041500c203100f2241500c203100f6011500c203100f2c01a005203100f6201a005203100f3200e005203100f1840e005203100f2a019005203100f26019005203100f0e019005203100f61019005203100f28419005203100f28818405203100f1c00a405203100f3100a405203100f1900a405203100f1480a405203100f0c80a405203100f19006405203100f18106405203100f16009405203100f0e009405203100f31009405203100f12809405203100f06809405203100f11809405203100f30109405203100f5403100c103100f5203100c103100fc103100c103100f3201500c103100f2a01500c103100f1a01500c103100f6101500c103100f2901500c103100f3021500c103100f5043020c103100fc023020c103100f3401120c103100f3201120c103100f2601120c103100f1601120c103100f6101120c103100f2501120c103100f3041120c103100f2441120c103100f1441120c103100f2241120c103100f6021120c103100f2421120c103100f1a00520c103100f3100520c103100f1900520c103100f1240520c103100f0a40520c103100f1140520c103100f0940520c103100f3020520c103100f1220520c103100f0a20520c103100f4503010c103100f1503010c103100f4123010c103100f0523010c103100fc013010c103100f⟩
def d52 : Deck := ⟨5,2,32,0x1441221110f000f1422211110f000f4122211110f000f2122211110f000f4412211110f000f2a018409207100f18812409207100f1880a409207100f0c80a409207100f1a030209207100f51030209207100f12430209207100f1c012209207100f31012209207100f18412209207100f0c412209207100f21412209207100f11412209207100f60212209207100f24212209207100f31028218107100f49028218107100f28421218107100f48221218107100f28409218107100f12409218107100f0a409218107100f30209218107100f22209218107100f12209218107100f28260118107100f09260118107100f⟩
def d60 : Deck := ⟨6,0,143,0xa806201880620190075042a01880620190074142a0188062019007c012a01880620190075103040a80620190072501840a80620190071501840a80620190073401140a80620190072c01140a80620190071c01140a80620190076041140a80620190075403010a80620190074c03010a80620190071c03010a8062019007c203010a80620190075203010a80620190075043010a80620190074843010a80620190074443010a80620190074143010a8062019007c023010a8062019007a806401c002a0190075803400c402a0190072c01a005402a0190076201a005402a0190073200e005402a0190073020e005402a0190073010e005402a0190076401c003402a0190073400c103402a0190073200c103402a0190071600c103402a0190073020c103402a019007b00680182061019007a0468018206101900780c602182061019007c8038008a06101900758032008a06101900754032008a061019007c2032008a0610190076801a008a0610190073401a008a0610190072c01a008a0610190076201a008a0610190073041a008a0610190072841a008a0610190072441a008a0610190071441a008a0610190072141a008a0610190071141a008a0610190076021a008a0610190073021a008a06101900768018408a06101900732018408a06101900760418408a06101900738012408a06101900729012408a06101900725012408a0610190073800a408a0610190071900a408a0610190071500a408a0610190070d00a408a0610190073080a408a0610190073020a408a0610190071120a408a0610190073010a408a06101900752030208a06101900749030208a06101900743030208a061019007c0830208a06101900742430208a06101900712430208a06101900741430208a06101900731012208a06101900729012208a06101900725012208a0610190070d012208a06101900760812208a06101900724812208a06101900714812208a06101900722812208a06101900721412208a06101900711412208a06101900709412208a06101900705412208a06101900720c12208a06101900760112208a061019007c8038002a06101900768018402a06101900729018402a06101900760418402a06101900738009402a0610190071c009402a06101900730409402a06101900718205402a06101900768018202a06101900729018202a06101900725018202a0610190070d018202a06101900760818202a06101900728418202a06101900721418202a06101900734009202a0610190071c009202a06101900731009202a06101900715009202a06101900713009202a06101900730809202a06101900714409202a0610190070c409202a06101900711409202a06101900705409202a06101900710c09202a06101900738005202a06101900718805202a0610190070c805202a06101900718405202a06101900708c05202a06101900704c05202a06101900718105202a061019007a08602181061019007a04602181061019007e0020a18106101900762020a1810610190074a020a1810610190072a020a18106101900760420a18106101900742420a18106101900741420a18106101900721420a181061019007c0220a18106101900741220a18106101900768002a18106101900728402a18106101900721402a18106101900709402a18106101900705402a18106101900760202a18106101900728202a18106101900721202a18106101900709202a18106101900780a60118106101900702a601181061019007⟩
def d61 : Deck := ⟨6,1,197,0x78005202a06101900738805202a06101900738405202a0610190073042901500c203100f2a03041500c203100f3042c01a005203100f4842c01a005203100f3201840e005203100f2840e019005203100f28461019005203100f32028419005203100f4a028419005203100f26028419005203100f30828419005203100f48828419005203100f3101c00a405203100f2481c00a405203100f5203100a405203100f2c01900a405203100f3201900a405203100f2601900a405203100f1601900a405203100f6101900a405203100f2881900a405203100f1481900a405203100f2281900a405203100f2411900a405203100f1900c80a405203100f2a019006405203100f61019006405203100f2c018106405203100f2a016009405203100f1280e009405203100f16031009405203100f0e031009405203100fc1031009405203100f12831009405203100f50131009405203100f1c012809405203100f1a006809405203100f31006809405203100f18806809405203100fe0011809405203100f62011809405203100f26011809405203100f0e011809405203100f61011809405203100f60111809405203100f24111809405203100f1c030109405203100f6025403100c103100f9025403100c103100f3021a01500c103100f3022901500c103100f5203021500c103100f2a03021500c103100f6103021500c103100f5043021500c103100f2243021500c103100f5803401120c103100f5203401120c103100f2a03401120c103100f4603401120c103100f6103401120c103100f5043401120c103100f2843401120c103100f4443401120c103100f2243401120c103100f6023401120c103100f5202601120c103100f3801601120c103100f2a01601120c103100f3041601120c103100f2141601120c103100f6011601120c103100f2606101120c103100f3802501120c103100f5402501120c103100f3202501120c103100f2a02501120c103100f1a02501120c103100f4602501120c103100f1602501120c103100fc102501120c103100f4902501120c103100f3042501120c103100f2842501120c103100f4442501120c103100f2242501120c103100f1242501120c103100f0a42501120c103100f6022501120c103100f4222501120c103100fc012501120c103100f3082441120c103100f3201441120c103100f1a01441120c103100f2901441120c103100f2501441120c103100f3081441120c103100f0a81441120c103100f2181441120c103100f2221441120c103100f6011441120c103100f2446021120c103100f1a02421120c103100f4902421120c103100f2902421120c103100f4502421120c103100f2242421120c103100f1242421120c103100f0a42421120c103100f4142421120c103100fc012421120c103100f5403100520c103100f1a03100520c103100fc103100520c103100f3401900520c103100f2a01900520c103100f2601900520c103100f1601900520c103100f6101900520c103100f2841900520c103100f1241900520c103100f3021900520c103100f3401240520c103100f2281240520c103100f1900a40520c103100f3401140520c103100f1a01140520c103100f2601140520c103100f1601140520c103100f6101140520c103100f2901140520c103100f1881140520c103100f2481140520c103100f1481140520c103100f1281140520c103100f0a81140520c103100f2841140520c103100f2441140520c103100f3021140520c103100f7000940520c103100f3400940520c103100f3200940520c103100f1600940520c103100f3100940520c103100f3080940520c103100f1480940520c103100f1280940520c103100f0680940520c103100f1180940520c103100f3020940520c103100f1820940520c103100f1220940520c103100f3010940520c103100f1a03020520c103100f2a01220520c103100f2601220520c103100f2901220520c103100f1901220520c103100f1841220520c103100f2241220520c103100f0a41220520c103100f2141220520c103100f7000a20520c103100f3100a20520c103100f1900a20520c103100f3040a20520c103100f1140a20520c103100f0940a20520c103100f3010a20520c103100f5204503010c103100f4a04503010c103100f9104503010c103100f8904503010c103100f2a01503010c103100f4901503010c103100f2901503010c103100f4121503010c103100f5404123010c103100f4244123010c103100f8144123010c103100f8224123010c103100f1a00523010c103100f5100523010c103100f4900523010c103100f1900523010c103100f1240523010c103100f0a40523010c103100f4140523010c103100f1140523010c103100f5020523010c103100f4220523010c103100f1220523010c103100f150c013010c103100f052c013010c103100f⟩
def d62 : Deck := ⟨6,2,130,0xe2011809405203100f66011809405203100f2e011809405203100fe0111809405203100f64111809405203100ff000940520c103100f7400940520c103100f7200940520c103100f3600940520c103100f7100940520c103100f7080940520c103100f3480940520c103100f3280940520c103100f7020940520c103100f3220940520c103100f7010940520c103100ff000a20520c103100f7100a20520c103100f7040a20520c103100f3140a20520c103100f7010a20520c103100f1881441221110f000f2441422211110f000f2821422211110f000f2424122211110f000f8224122211110f000f2442122211110f000f1422122211110f000f4222122211110f000f1222122211110f000f2124412211110f000f8814412211110f000f2c01880a409207100f7000c80a409207100f3800c80a409207100f3020c80a409207100f3010c80a409207100f1c012430209207100f2a012430209207100f51012430209207100f31018412209207100f2a00c412209207100f1880c412209207100f1480c412209207100f18421412209207100f14421412209207100f42421412209207100fe0011412209207100f70011412209207100f68011412209207100f38011412209207100f60811412209207100f30811412209207100f28811412209207100f18811412209207100f24811412209207100f14811412209207100f0c811412209207100f60411412209207100f28411412209207100f24411412209207100f0c411412209207100f22411412209207100f0a411412209207100f60211412209207100f60111412209207100f28111412209207100f31060212209207100f21460212209207100fc8024212209207100f58024212209207100f38024212209207100fc1024212209207100f51024212209207100f31024212209207100fc0424212209207100f48424212209207100f18424212209207100f41424212209207100f11424212209207100fc0224212209207100fc0124212209207100f48124212209207100f32028421218107100f2a048221218107100f51048221218107100f89048221218107100f4a028409218107100fe000a409218107100f7000a409218107100f6800a409218107100f6080a409218107100f3080a409218107100f2880a409218107100f2480a409218107100f1480a409218107100f0c80a409218107100f6020a409218107100f3020a409218107100f2420a409218107100f2220a409218107100f6010a409218107100f2a030209218107100f51030209218107100f12430209218107100f2c022209218107100f4a022209218107100f31022209218107100f28422209218107100f12422209218107100f50222209218107100fe0012209218107100f68012209218107100f64012209218107100f2c012209218107100f61012209218107100f31012209218107100f60412209218107100f28412209218107100f24412209218107100f0c412209218107100f21412209218107100f11412209218107100f60212209218107100f24212209218107100f60112209218107100f49028260118107100f28409260118107100f30209260118107100f22209260118107100f⟩
def d70 : Deck := ⟨7,0,407,0x4905403010a8062019007c085403010a80620190074845403010a80620190074241c03010a80620190072141c03010a80620190074121c03010a8062019007c011c03010a80620190074145203010a80620190072145203010a80620190070545203010a80620190078125203010a8062019007c203200e005402a019007a806401c003402a0190075803400c103402a019007c403400c103402a0190075403200c103402a0190073801600c103402a0190076401600c103402a0190072821600c103402a0190076011600c103402a01900764058032008a06101900794058032008a061019007c2058032008a06101900760458032008a06101900790458032008a0610190072146801a008a0610190072143401a008a0610190074122c01a008a061019007c012c01a008a0610190073406201a008a0610190072146201a008a0610190075403041a008a0610190076203041a008a0610190072503041a008a0610190076083041a008a0610190076023041a008a0610190075042841a008a0610190074142841a008a0610190074122841a008a061019007c012841a008a0610190073101441a008a0610190072901441a008a0610190072501441a008a0610190072141441a008a0610190072121441a008a0610190076011441a008a0610190072c01141a008a0610190072421141a008a0610190076011141a008a0610190076803021a008a0610190076203021a008a0610190075103021a008a0610190074903021a008a0610190072503021a008a0610190074303021a008a0610190072303021a008a0610190076083021a008a0610190074483021a008a0610190075043021a008a0610190074843021a008a0610190072443021a008a0610190074243021a008a0610190072143021a008a0610190070543021a008a06101900740c3021a008a061019007c023021a008a061019007c013021a008a06101900754032018408a06101900725032018408a06101900760432018408a06101900749038012408a06101900725038012408a06101900760838012408a06101900760238012408a061019007c803800a408a0610190072501900a408a0610190072441900a408a0610190072421900a408a0610190076011900a408a0610190073801500a408a0610190071120d00a408a0610190073010d00a408a0610190075803080a408a0610190075203080a408a0610190071503080a408a061019007c083080a408a0610190076201120a408a0610190073201120a408a0610190073081120a408a0610190072441120a408a0610190076021120a408a061019007c803010a408a0610190075803010a408a0610190071503010a408a0610190074123010a408a06101900764052030208a061019007a2052030208a06101900749052030208a06101900745052030208a06101900783052030208a061019007c0852030208a06101900744452030208a06101900782452030208a06101900741452030208a06101900790442430208a06101900744412430208a06101900741412430208a061019007c0112430208a0610190072c031012208a06101900734029012208a06101900741429012208a06101900738025012208a06101900749025012208a06101900741425012208a0610190073800d012208a0610190073400d012208a0610190073100d012208a0610190072840d012208a0610190072440d012208a0610190071440d012208a0610190072240d012208a0610190072140d012208a0610190071140d012208a06101900720c0d012208a0610190076020d012208a0610190076010d012208a06101900734060812208a061019007a2060812208a06101900729060812208a06101900725060812208a06101900721460812208a06101900738024812208a06101900762024812208a0610190074a024812208a0610190072a024812208a06101900730424812208a06101900728424812208a06101900718424812208a06101900744424812208a06101900714424812208a06101900742424812208a06101900711424812208a06101900709424812208a061019007c0224812208a061019007c0124812208a06101900724414812208a06101900722414812208a06101900711414812208a06101900709414812208a06101900703414812208a06101900760114812208a06101900728114812208a06101900711422812208a06101900709422812208a06101900705422812208a061019007c0122812208a06101900748122812208a06101900748421412208a06101900744421412208a06101900724411412208a0610190070c411412208a06101900734009412208a06101900762009412208a06101900725009412208a06101900724409412208a06101900714409412208a06101900738005412208a06101900729005412208a06101900728405412208a06101900718405412208a06101900754020c12208a06101900734020c12208a061019007c2020c12208a06101900762020c12208a06101900729020c12208a06101900725020c12208a061019007c0820c12208a06101900744420c12208a06101900714420c12208a06101900742420c12208a06101900741420c12208a06101900798060112208a06101900738060112208a06101900729060112208a06101900725060112208a061019007a0860112208a06101900728460112208a06101900718460112208a06101900721460112208a06101900711460112208a06101900709460112208a06101900705460112208a06101900780c60112208a061019007a0260112208a061019007b0068018402a06101900770029018402a061019007c8029018402a061019007a8060418402a061019007c8038009402a0610190076801c009402a0610190073201c009402a06101900758030409402a06101900729018205402a06101900728418205402a06101900760218205402a061019007b0068018202a06101900770029018202a061019007c8029018202a06101900734029018202a0610190074c029018202a06101900762029018202a06101900745029018202a06101900724429018202a06101900768025018202a0610190076800d018202a0610190073100d018202a0610190073080d018202a0610190072880d018202a0610190072840d018202a0610190072140d018202a0610190071140d018202a06101900720c0d018202a0610190076020d018202a0610190076010d018202a06101900770028418202a061019007c8028418202a06101900750428418202a06101900758034009202a061019007c4034009202a0610190076401c009202a0610190073101c009202a0610190073081c009202a0610190072441c009202a06101900758031009202a06101900754031009202a06101900752031009202a061019007c1031009202a06101900738015009202a06101900764015009202a0610190072c015009202a06101900732015009202a0610190072a015009202a06101900761015009202a06101900730815009202a06101900728815009202a06101900724815009202a06101900718415009202a06101900724415009202a06101900722415009202a06101900720c15009202a06101900760215009202a06101900760115009202a06101900724413009202a0610190070c413009202a06101900720c13009202a06101900704c13009202a06101900760113009202a06101900738014409202a06101900764014409202a06101900731014409202a06101900728414409202a0610190073400c409202a0610190071480c409202a0610190071140c409202a06101900710c0c409202a0610190073010c409202a06101900738011409202a06101900734011409202a0610190071c011409202a06101900762011409202a06101900732011409202a06101900728811409202a06101900728411409202a06101900724411409202a06101900732005409202a0610190071a005409202a06101900718405409202a06101900712405409202a0610190070a405409202a06101900710c05409202a06101900730205409202a06101900730105409202a0610190071c010c09202a061019007c8038005202a06101900768018805202a0610190072c018805202a06101900729018805202a06101900760818805202a06101900728418805202a0610190071300c805202a0610190073040c805202a0610190071840c805202a0610190071140c805202a0610190070940c805202a0610190073010c805202a0610190071810c805202a06101900768018405202a06101900760418405202a06101900738008c05202a06101900734008c05202a0610190071c008c05202a06101900719008c05202a06101900730808c05202a06101900730408c05202a06101900714408c05202a06101900738004c05202a06101900718404c05202a06101900709404c05202a06101900703404c05202a06101900718104c05202a06101900768018105202a06101900728818105202a06101900728418105202a06101900720c18105202a06101900760218105202a06101900728218105202a061019007a8062020a1810610190074c062020a1810610190078a062020a18106101900748462020a181061019007e004a020a181061019007e002a020a1810610190076042a020a1810610190072442a020a1810610190072142a020a1810610190070542a020a1810610190074422a020a1810610190074222a020a1810610190074122a020a181061019007e0021420a1810610190074a021420a181061019007604c0220a181061019007414c0220a181061019007e0041220a1810610190078a041220a18106101900780c41220a181061019007b0068002a18106101900770028402a181061019007c8028402a18106101900750428402a18106101900762009402a181061019007a8060202a18106101900729060202a18106101900728460202a18106101900770028202a181061019007c8028202a18106101900731028202a18106101900749028202a18106101900725028202a18106101900715028202a1810610190070d028202a18106101900760828202a18106101900750828202a18106101900744828202a18106101900724828202a18106101900730428202a18106101900748428202a18106101900721428202a18106101900711428202a18106101900709428202a18106101900705428202a18106101900740c28202a18106101900720c28202a181061019007c0228202a18106101900750228202a18106101900741228202a18106101900768021202a1810610190074c021202a1810610190072c021202a18106101900749021202a18106101900760821202a18106101900728421202a1810610190070c421202a18106101900742421202a18106101900741421202a18106101900709421202a18106101900740c21202a181061019007c0221202a18106101900734009202a18106101900762009202a18106101900732009202a1810610190072a009202a18106101900730809202a18106101900728809202a18106101900724809202a18106101900714409202a18106101900722409202a18106101900712409202a1810610190070a409202a18106101900720c09202a18106101900710c09202a18106101900704c09202a18106101900760209202a18106101900724209202a18106101900714209202a18106101900760109202a1810610190078a080a60118106101900782480a60118106101900781480a601181061019007a8002a60118106101900728402a60118106101900709402a60118106101900705402a60118106101900788202a60118106101900728202a60118106101900781202a60118106101900705202a601181061019007⟩
def d71 : Deck := ⟨7,1,311,0x48828461019005203100f26030828419005203100f3202481c00a405203100f6102881900a405203100f3201481900a405203100f2601481900a405203100f2601900c80a405203100f1601900c80a405203100f2411900c80a405203100f5402c018106405203100f4282a016009405203100f501c1031009405203100f1c012831009405203100f26012831009405203100f0e012831009405203100f1c050131009405203100f2601c012809405203100f2c01a006809405203100f3101a006809405203100f31018806809405203100f24161011809405203100f1c024111809405203100f30424111809405203100f5043021a01500c103100f4605043401120c103100f5204443401120c103100f6104443401120c103100f4606023401120c103100f2143801601120c103100f5803041601120c103100f2a03041601120c103100f2a02141601120c103100f2243802501120c103100f1243802501120c103100f1245402501120c103100f3041602501120c103100f2241602501120c103100f4141602501120c103100f4444902501120c103100f6024902501120c103100f5403042501120c103100f2a03042501120c103100f1a03042501120c103100f3202842501120c103100f1a02842501120c103100f3082842501120c103100fc104442501120c103100f1a02242501120c103100f2a01242501120c103100f4601242501120c103100f2a06022501120c103100f4606022501120c103100f4446022501120c103100f5803201441120c103100f2483201441120c103100f2901a01441120c103100f3081a01441120c103100f2421a01441120c103100f2221a01441120c103100f5802901441120c103100f3202901441120c103100f2602901441120c103100f3082901441120c103100f2482901441120c103100f3202501441120c103100f1a02501441120c103100f4902501441120c103100f3082501441120c103100f1282501441120c103100f4182501441120c103100f2222501441120c103100f0a22501441120c103100f6012501441120c103100f2482221441120c103100f3086011441120c103100f2841a02421120c103100f2241a02421120c103100f3804902421120c103100f5404902421120c103100f2a04902421120c103100f4604902421120c103100fa104902421120c103100f2844902421120c103100f4444902421120c103100f1a02902421120c103100f1602902421120c103100f2242902421120c103100f0a42902421120c103100f0642902421120c103100f4142902421120c103100f5012902421120c103100f8904502421120c103100f2904502421120c103100f8144502421120c103100fc014502421120c103100f9014502421120c103100f1842242421120c103100f2841242421120c103100f3040a42421120c103100f4484142421120c103100f2844142421120c103100f8444142421120c103100f6025403100520c103100f9025403100520c103100f2241a03100520c103100f3021601900520c103100f3402841900520c103100f4a02841900520c103100f6102841900520c103100f4882841900520c103100f2482841900520c103100f3401241900520c103100f2a01241900520c103100f2601241900520c103100f5403021900520c103100f2a03021900520c103100f2603021900520c103100f6103021900520c103100f2a03401240520c103100f5103401240520c103100f1883401240520c103100f2283401240520c103100f2843401240520c103100f5023401240520c103100f2601900a40520c103100f1601900a40520c103100f4603401140520c103100f6103401140520c103100f4483401140520c103100f1283401140520c103100f5023401140520c103100f2823401140520c103100f3401a01140520c103100f2601a01140520c103100f2241a01140520c103100f3021a01140520c103100f1881601140520c103100f0a81601140520c103100f2181601140520c103100f3021601140520c103100f2606101140520c103100f3402901140520c103100f1a02901140520c103100f2602901140520c103100f1602901140520c103100fc102901140520c103100f1882901140520c103100f2482901140520c103100f0a82901140520c103100f0682901140520c103100f4842901140520c103100f3022901140520c103100f1222901140520c103100f3021881140520c103100f2821881140520c103100f1a01481140520c103100f2901481140520c103100f3021481140520c103100f0a21481140520c103100f2602841140520c103100f6102841140520c103100f1882841140520c103100f2482841140520c103100f0a82841140520c103100f4822841140520c103100f4902441140520c103100f2902441140520c103100f4182441140520c103100f1222441140520c103100f0a22441140520c103100f2483021140520c103100f2a01600940520c103100f1603100940520c103100fc103100940520c103100f1a01480940520c103100f3101480940520c103100f1a00680940520c103100f1240680940520c103100f1601180940520c103100f6101180940520c103100f2481180940520c103100f1221180940520c103100f3011180940520c103100f1601820940520c103100f3101820940520c103100f0681820940520c103100f2181820940520c103100f1181820940520c103100f2441820940520c103100f1241820940520c103100f3011820940520c103100f2a01220940520c103100f1881220940520c103100f5103010940520c103100f5101a03020520c103100f2241a03020520c103100f3402a01220520c103100f3102a01220520c103100f4902a01220520c103100f2442a01220520c103100f4242a01220520c103100f2142a01220520c103100f4a02601220520c103100f2902601220520c103100f4242601220520c103100f2142601220520c103100f0942601220520c103100f5102901220520c103100f2a01901220520c103100f2601901220520c103100f2141901220520c103100f2901841220520c103100f2241841220520c103100f2141841220520c103100f2600a41220520c103100f2900a41220520c103100f1900a41220520c103100f1880a41220520c103100f1480a41220520c103100f2280a41220520c103100f1180a41220520c103100f2440a41220520c103100f1440a41220520c103100f2140a41220520c103100f2601900a20520c103100f1601900a20520c103100f1241900a20520c103100f2141900a20520c103100f3011900a20520c103100f1881140a20520c103100f2181140a20520c103100f2841140a20520c103100f1600940a20520c103100f0680940a20520c103100f1180940a20520c103100f1240940a20520c103100f0640940a20520c103100f5023010a20520c103100f4122901503010c103100f6404121503010c103100f4604121503010c103100f8904121503010c103100f8144121503010c103100f0a24121503010c103100f6805404123010c103100f4a05404123010c103100f8505404123010c103100f4845404123010c103100f4245404123010c103100f8425404123010c103100f6405100523010c103100f9405100523010c103100f1a05100523010c103100f4605100523010c103100fa105100523010c103100f8905100523010c103100f1845100523010c103100f4445100523010c103100f1245100523010c103100f8145100523010c103100f4825100523010c103100f4225100523010c103100f1a04900523010c103100f5401900523010c103100f2a01900523010c103100f2601900523010c103100f1601900523010c103100f6101900523010c103100f1241900523010c103100f0a41900523010c103100f0641900523010c103100f4141900523010c103100f5021900523010c103100f4821900523010c103100fc011900523010c103100f5401140523010c103100f2601140523010c103100f1601140523010c103100f4901140523010c103100f2901140523010c103100f2481140523010c103100f1481140523010c103100f0681140523010c103100f4181140523010c103100f5021140523010c103100f0a21140523010c103100fc011140523010c103100f1a05020523010c103100f4905020523010c103100f1245020523010c103100f4145020523010c103100fa025020523010c103100f8225020523010c103100f1244220523010c103100f5401220523010c103100f5101220523010c103100f2901220523010c103100f1901220523010c103100f2441220523010c103100f1441220523010c103100f2141220523010c103100f0941220523010c103100f4821220523010c103100f2821220523010c103100fc011220523010c103100f490150c013010c103100f290150c013010c103100f510052c013010c103100f094052c013010c103100f502052c013010c103100f0a2052c013010c103100f⟩
def d80 : Deck := ⟨8,0,878,0x4c02145203010a8062019007d00a806401c003402a019007580c403400c103402a0190076805403200c103402a019007a405403200c103402a0190073806401600c103402a0190073102821600c103402a0190073806011600c103402a019007a406011600c103402a019007a206011600c103402a019007a204122c01a008a0610190075406083041a008a061019007a206083041a008a0610190075402c01141a008a0610190072146203021a008a061019007c016203021a008a0610190074485103021a008a0610190075102503021a008a0610190074902503021a008a0610190075404303021a008a061019007a204303021a008a0610190076084303021a008a0610190076802303021a008a0610190076082303021a008a0610190075082303021a008a0610190071442303021a008a0610190070c42303021a008a06101900704c2303021a008a0610190074422303021a008a0610190074242143021a008a0610190076800543021a008a0610190073202501900a408a0610190073082501900a408a0610190073022501900a408a0610190076012501900a408a0610190075082441900a408a0610190072441120d00a408a06101900720c1120d00a408a0610190073011120d00a408a061019007c803010d00a408a0610190075803010d00a408a061019007c013010d00a408a0610190071505203080a408a0610190072c03201120a408a061019007c203201120a408a0610190075083201120a408a0610190072443201120a408a0610190076013201120a408a0610190076203081120a408a0610190074443081120a408a0610190078905803010a408a0610190071505803010a408a0610190074125803010a408a06101900764049052030208a06101900768045052030208a06101900798083052030208a061019007a20c0852030208a0610190074902c031012208a0610190076082c031012208a06101900751034029012208a06101900751038025012208a06101900749038025012208a06101900760838025012208a0610190072243800d012208a0610190072143800d012208a06101900720c3800d012208a0610190076023800d012208a0610190074443400d012208a0610190072243400d012208a0610190076023400d012208a0610190076013400d012208a0610190072843100d012208a06101900720c3100d012208a0610190076013100d012208a0610190072241440d012208a0610190072141440d012208a0610190072841140d012208a0610190072441140d012208a0610190072241140d012208a06101900720c1140d012208a0610190072146020d012208a06101900751034060812208a06101900745034060812208a06101900744434060812208a06101900721434060812208a061019007310a2060812208a061019007250a2060812208a061019007214a2060812208a06101900711438024812208a06101900709438024812208a06101900738062024812208a06101900754062024812208a06101900729062024812208a06101900745062024812208a06101900783062024812208a061019007c0862024812208a06101900744462024812208a06101900782462024812208a06101900721462024812208a061019007c0162024812208a0610190078c04a024812208a0610190074c02a024812208a0610190073102a024812208a0610190072142a024812208a0610190070542a024812208a06101900740c2a024812208a0610190075012a024812208a06101900754030424812208a06101900762030424812208a06101900719030424812208a06101900744430424812208a06101900742430424812208a06101900709430424812208a06101900719028424812208a06101900738014424812208a06101900729014424812208a06101900719014424812208a061019007c0814424812208a06101900728414424812208a06101900742414424812208a06101900721414424812208a06101900709414424812208a06101900741214424812208a06101900748114424812208a06101900729042424812208a06101900729011424812208a06101900745011424812208a06101900728411424812208a06101900744411424812208a06101900723024414812208a06101900750424414812208a06101900725022414812208a06101900724411414812208a0610190070c411414812208a06101900722411414812208a06101900722409414812208a06101900738003414812208a06101900731003414812208a06101900719003414812208a06101900725003414812208a06101900760803414812208a06101900724403414812208a0610190070c403414812208a06101900798060114812208a06101900738060114812208a06101900722460114812208a061019007a0260114812208a06101900758028114812208a06101900730428114812208a06101900722428114812208a06101900711428114812208a06101900709428114812208a06101900703428114812208a06101900760228114812208a06101900741228114812208a061019007c0128114812208a0610190070c411422812208a06101900714409422812208a06101900738005422812208a06101900718405422812208a061019007380c0122812208a06101900738048122812208a06101900734048122812208a0610190071c048122812208a061019007c2048122812208a0610190078a048122812208a06101900718448122812208a0610190070c448122812208a06101900709448122812208a061019007c0248122812208a061019007a0248122812208a06101900784248122812208a06101900781248122812208a06101900734062009412208a06101900738025009412208a06101900762025009412208a06101900758029005412208a06101900730829005412208a06101900729034020c12208a0610190070d034020c12208a06101900744434020c12208a061019007540c2020c12208a06101900754062020c12208a06101900729062020c12208a06101900725062020c12208a061019007c0862020c12208a06101900744462020c12208a061019007c0162020c12208a06101900738025020c12208a06101900754025020c12208a06101900743025020c12208a061019007540c0820c12208a06101900729014420c12208a061019007c0814420c12208a06101900748114420c12208a06101900729042420c12208a06101900788142420c12208a06101900749038060112208a06101900725038060112208a0610190070d038060112208a061019007a0838060112208a06101900790838060112208a06101900748438060112208a06101900711438060112208a06101900709438060112208a06101900798029060112208a06101900734029060112208a06101900718429060112208a06101900711429060112208a06101900718425060112208a061019007980a0860112208a061019007c20a0860112208a06101900750428460112208a06101900714428460112208a06101900782428460112208a06101900711428460112208a061019007450a0260112208a06101900704ca0260112208a061019007700c8029018402a0610190076803201c009402a061019007700c8029018202a06101900745034029018202a06101900760834029018202a0610190077004c029018202a0610190075104c029018202a0610190078504c029018202a0610190076084c029018202a0610190074144c029018202a06101900770045029018202a061019007c8045029018202a06101900748424429018202a061019007b0068025018202a0610190076803100d018202a0610190075403100d018202a0610190075083100d018202a0610190072443100d018202a0610190072243100d018202a06101900720c3100d018202a0610190076013100d018202a061019007c802880d018202a0610190073202880d018202a0610190073102880d018202a0610190074302880d018202a0610190075082880d018202a0610190072242880d018202a0610190071242880d018202a0610190072142880d018202a06101900740c2880d018202a0610190076022880d018202a0610190076012880d018202a0610190075012880d018202a061019007c802840d018202a0610190073102840d018202a0610190073082840d018202a0610190074142840d018202a06101900740c2840d018202a0610190076022840d018202a0610190073202140d018202a0610190073401140d018202a0610190073201140d018202a0610190072a01140d018202a0610190073081140d018202a0610190072881140d018202a0610190072481140d018202a0610190072841140d018202a0610190072441140d018202a0610190072241140d018202a06101900720c1140d018202a061019007a806020d018202a061019007700c8028418202a061019007c4058034009202a061019007a806401c009202a0610190076803101c009202a0610190076403101c009202a0610190076802441c009202a061019007c402441c009202a061019007a8058031009202a06101900768054031009202a06101900798054031009202a061019007a4054031009202a06101900764052031009202a06101900794052031009202a06101900760852031009202a06101900790852031009202a061019007540c1031009202a06101900738064015009202a0610190075802c015009202a061019007c402c015009202a06101900758032015009202a06101900764032015009202a06101900750832015009202a06101900742432015009202a06101900760232015009202a06101900760132015009202a06101900738061015009202a061019007a4061015009202a06101900720c61015009202a06101900718424815009202a06101900722424815009202a061019007c0224815009202a06101900760124815009202a06101900748124815009202a06101900732018415009202a06101900728818415009202a06101900722418415009202a06101900720c18415009202a06101900738024415009202a061019007c4024415009202a06101900732024415009202a0610190072a024415009202a06101900742424415009202a06101900740c24415009202a06101900760224415009202a06101900738022415009202a06101900764022415009202a061019007c1022415009202a06101900738060215009202a061019007a4060215009202a06101900738024413009202a06101900748424413009202a0610190073400c413009202a06101900720c0c413009202a06101900738004c13009202a06101900761004c13009202a06101900728404c13009202a06101900718404c13009202a06101900738060113009202a061019007a1060113009202a06101900728460113009202a06101900724460113009202a06101900764038014409202a06101900758031014409202a06101900764031014409202a06101900764028414409202a0610190075803400c409202a061019007c403400c409202a0610190073801480c409202a0610190076401480c409202a0610190072a01480c409202a0610190072301480c409202a0610190072241480c409202a0610190072141480c409202a0610190071141480c409202a0610190073021480c409202a0610190073011480c409202a0610190073801140c409202a0610190073401140c409202a0610190073021140c409202a06101900730110c0c409202a06101900758034011409202a06101900762034011409202a0610190072a01c011409202a0610190073081c011409202a06101900738062011409202a06101900758032011409202a06101900754032011409202a0610190071c032011409202a061019007c2032011409202a0610190074a032011409202a06101900728832011409202a06101900724832011409202a06101900728432011409202a06101900734028411409202a06101900762028411409202a06101900744828411409202a06101900738024411409202a06101900754024411409202a06101900762024411409202a06101900754032005409202a061019007c2032005409202a0610190073401a005409202a0610190072c01a005409202a0610190076201a005409202a0610190073101a005409202a0610190072881a005409202a0610190072841a005409202a0610190073021a005409202a06101900734018405409202a06101900732018405409202a06101900761012405409202a06101900731012405409202a06101900728812405409202a06101900718812405409202a06101900724812405409202a06101900730212405409202a06101900728112405409202a0610190073100a405409202a0610190071480a405409202a0610190070c80a405409202a0610190071a010c05409202a06101900754030205409202a06101900752030205409202a06101900718430205409202a061019007c0230205409202a0610190072441c010c09202a061019007b0068018805202a0610190077002c018805202a061019007c802c018805202a0610190073042c018805202a0610190074842c018805202a06101900770029018805202a061019007c8029018805202a06101900730429018805202a06101900748429018805202a061019007a8060818805202a06101900728460818805202a06101900770028418805202a061019007c8028418805202a06101900750428418805202a0610190075803040c805202a061019007c043040c805202a0610190076041840c805202a0610190073801140c805202a0610190072a01140c805202a0610190071a01140c805202a0610190072901140c805202a0610190076041140c805202a0610190072841140c805202a0610190073040940c805202a0610190071240940c805202a0610190075803010c805202a0610190071903010c805202a0610190075083010c805202a0610190075043010c805202a0610190071843010c805202a061019007c013010c805202a0610190076801810c805202a0610190072901810c805202a0610190072301810c805202a0610190071301810c805202a0610190073081810c805202a0610190073041810c805202a0610190072841810c805202a0610190071141810c805202a06101900720c1810c805202a0610190076021810c805202a0610190073021810c805202a0610190072821810c805202a0610190076011810c805202a061019007b0068018405202a061019007a8060418405202a061019007c8038008c05202a06101900758034008c05202a061019007c4034008c05202a06101900750434008c05202a0610190076801c008c05202a0610190076401c008c05202a0610190072901c008c05202a0610190073081c008c05202a0610190073041c008c05202a0610190073011c008c05202a06101900768019008c05202a06101900734019008c05202a0610190072a019008c05202a06101900730419008c05202a06101900758030808c05202a06101900754030808c05202a06101900750430808c05202a06101900758030408c05202a061019007c0430408c05202a06101900738014408c05202a06101900719014408c05202a06101900723014408c05202a06101900760814408c05202a06101900730814408c05202a06101900760414408c05202a06101900728114408c05202a061019007c8038004c05202a06101900768018404c05202a06101900729018404c05202a06101900760418404c05202a06101900738009404c05202a06101900732009404c05202a0610190071a009404c05202a06101900730409404c05202a06101900712409404c05202a06101900718109404c05202a06101900738003404c05202a06101900718103404c05202a06101900768018104c05202a06101900728418104c05202a06101900728218104c05202a06101900760118104c05202a061019007b0068018105202a06101900770028818105202a061019007c8028818105202a06101900734028818105202a0610190074c028818105202a06101900731028818105202a06101900749028818105202a06101900730428818105202a06101900748428818105202a06101900721428818105202a06101900760228818105202a06101900770028418105202a061019007c8028418105202a06101900750428418105202a061019007a8060218105202a06101900728460218105202a06101900770028218105202a061019007c8028218105202a06101900730828218105202a06101900748828218105202a06101900744828218105202a06101900730428218105202a06101900748428218105202a06101900710c28218105202a061019007c0128218105202a061019007920a8062020a181061019007824a8062020a181061019007c02a8062020a181061019007a408a062020a181061019007c0248462020a181061019007a406042a020a1810610190075206042a020a181061019007a106042a020a1810610190074486042a020a1810610190071446042a020a1810610190078246042a020a1810610190070546042a020a18106101900780c6042a020a1810610190074426042a020a1810610190074126042a020a181061019007e002442a020a1810610190076102442a020a1810610190073102442a020a1810610190074842442a020a1810610190071142442a020a18106101900740c2442a020a1810610190074422442a020a1810610190071122442a020a181061019007c012442a020a181061019007e002142a020a1810610190076402142a020a1810610190073402142a020a1810610190075202142a020a1810610190071422142a020a1810610190074122142a020a181061019007c012142a020a1810610190074904422a020a1810610190074244422a020a181061019007e004222a020a1810610190076104222a020a1810610190073104222a020a1810610190075084222a020a1810610190078884222a020a1810610190074884222a020a1810610190076044222a020a1810610190073044222a020a1810610190074844222a020a1810610190072444222a020a1810610190072144222a020a1810610190070944222a020a18106101900740c4222a020a18106101900710c4222a020a18106101900704c4222a020a1810610190079024222a020a1810610190078424222a020a1810610190078124222a020a181061019007e004122a020a1810610190079204122a020a1810610190075204122a020a181061019007e004a021420a1810610190075404a021420a181061019007e008a041220a1810610190079408a041220a181061019007700c8028402a181061019007c8050428402a181061019007a8062009402a181061019007d00a8060202a181061019007b0029060202a181061019007c8029060202a18106101900741429060202a181061019007b0028460202a181061019007c8028460202a18106101900750428460202a18106101900741428460202a181061019007700c8028202a18106101900743031028202a18106101900714431028202a18106101900705431028202a18106101900770049028202a1810610190078c049028202a18106101900752049028202a18106101900731049028202a18106101900715049028202a18106101900783049028202a18106101900744849028202a18106101900721449028202a18106101900711449028202a18106101900705449028202a18106101900744825028202a18106101900711425028202a18106101900770015028202a18106101900730415028202a181061019007c0215028202a1810610190074480d028202a1810610190072140d028202a18106101900720c0d028202a18106101900710c0d028202a181061019007c020d028202a1810610190075020d028202a181061019007c010d028202a181061019007b0060828202a181061019007c8060828202a18106101900734060828202a1810610190074c060828202a181061019007a2060828202a18106101900752060828202a18106101900743060828202a18106101900784860828202a18106101900742460828202a18106101900721460828202a18106101900780c60828202a181061019007c0260828202a18106101900770044828202a181061019007c8044828202a18106101900730444828202a18106101900788444828202a181061019007c0244828202a18106101900770024828202a1810610190074c024828202a18106101900762024828202a18106101900732024828202a1810610190074a024828202a18106101900731024828202a18106101900715024828202a1810610190070d024828202a18106101900713024828202a18106101900750824828202a18106101900748824828202a18106101900730424828202a18106101900748424828202a18106101900714424828202a1810610190070c424828202a18106101900712424828202a18106101900721424828202a18106101900709424828202a18106101900705424828202a18106101900703424828202a18106101900740c24828202a18106101900750224828202a18106101900741224828202a181061019007c0124828202a18106101900705430428202a18106101900770048428202a18106101900730448428202a18106101900711448428202a18106101900705448428202a18106101900748421428202a18106101900714421428202a18106101900742421428202a18106101900740c21428202a181061019007c8009428202a18106101900762009428202a18106101900715009428202a18106101900743009428202a18106101900744809428202a18106101900730409428202a18106101900714409428202a18106101900742409428202a18106101900740c09428202a181061019007c0109428202a18106101900770020c28202a18106101900734020c28202a1810610190074c020c28202a18106101900762020c28202a18106101900715020c28202a18106101900744820c28202a18106101900748420c28202a18106101900714420c28202a1810610190070c420c28202a18106101900742420c28202a18106101900711420c28202a18106101900705420c28202a181061019007c0120c28202a181061019007700c0228202a18106101900784850228202a18106101900720c50228202a18106101900704c50228202a18106101900734041228202a1810610190078c041228202a1810610190074c041228202a18106101900715041228202a18106101900783041228202a18106101900744841228202a1810610190070c441228202a18106101900721441228202a18106101900711441228202a18106101900705441228202a18106101900710c41228202a18106101900704c41228202a181061019007b0068021202a18106101900754068021202a1810610190078c068021202a1810610190079404c021202a1810610190077002c021202a1810610190075402c021202a1810610190076202c021202a1810610190074a02c021202a1810610190076082c021202a1810610190074882c021202a1810610190074482c021202a1810610190071442c021202a18106101900770049021202a181061019007a8049021202a18106101900754049021202a1810610190078c049021202a18106101900791049021202a18106101900760849021202a18106101900781449021202a181061019007a8060821202a1810610190074c060821202a18106101900770028421202a1810610190074c028421202a18106101900714428421202a18106101900742428421202a18106101900741428421202a18106101900740c28421202a1810610190076800c421202a1810610190075400c421202a1810610190076080c421202a18106101900762009421202a18106101900752009421202a18106101900740c09421202a181061019007c0109421202a1810610190074c0c0221202a181061019007a8062009202a18106101900734062009202a18106101900768032009202a18106101900754032009202a1810610190072c032009202a181061019007c2032009202a18106101900751032009202a18106101900725032009202a18106101900724832009202a18106101900728432009202a18106101900714432009202a18106101900742432009202a18106101900721432009202a18106101900760232009202a1810610190073402a009202a181061019007c202a009202a1810610190075202a009202a1810610190073082a009202a1810610190074882a009202a1810610190072482a009202a1810610190071482a009202a1810610190074242a009202a18106101900720c2a009202a18106101900710c2a009202a18106101900704c2a009202a1810610190076022a009202a1810610190074422a009202a1810610190072422a009202a181061019007c012a009202a1810610190076012a009202a18106101900725030809202a181061019007c8028809202a18106101900734028809202a1810610190074c028809202a18106101900762028809202a18106101900732028809202a18106101900731028809202a18106101900725028809202a18106101900743028809202a18106101900723028809202a18106101900750828809202a18106101900744828809202a18106101900714428809202a18106101900742428809202a18106101900722428809202a18106101900721428809202a18106101900711428809202a18106101900705428809202a18106101900740c28809202a18106101900704c28809202a18106101900760228809202a181061019007c0128809202a18106101900768024809202a18106101900754024809202a18106101900762024809202a18106101900731024809202a18106101900768022409202a18106101900734022409202a181061019007c2022409202a18106101900751022409202a18106101900731022409202a18106101900724822409202a18106101900748422409202a18106101900714422409202a18106101900740c22409202a18106101900734012409202a18106101900762012409202a18106101900731012409202a18106101900715012409202a18106101900728812409202a18106101900728412409202a1810610190070c412409202a18106101900721412409202a18106101900705412409202a18106101900720c12409202a18106101900760112409202a1810610190076200a409202a1810610190073200a409202a1810610190072880a409202a1810610190072480a409202a1810610190071480a409202a1810610190071440a409202a18106101900720c0a409202a18106101900710c0a409202a18106101900704c0a409202a1810610190072420a409202a1810610190076010a409202a18106101900741420c09202a18106101900721410c09202a18106101900705410c09202a18106101900768004c09202a18106101900734004c09202a1810610190072c004c09202a18106101900731004c09202a18106101900728404c09202a18106101900722404c09202a18106101900721404c09202a18106101900711404c09202a18106101900734060209202a181061019007a2060209202a18106101900722460209202a18106101900720c60209202a18106101900754024209202a1810610190074c024209202a18106101900751024209202a18106101900731024209202a18106101900743024209202a18106101900730824209202a18106101900744824209202a18106101900714824209202a18106101900714424209202a1810610190070c424209202a18106101900721424209202a18106101900711424209202a18106101900710c24209202a181061019007c0124209202a18106101900730814209202a18106101900724814209202a1810610190070c814209202a18106101900710c14209202a18106101900704c14209202a18106101900760114209202a18106101900734060109202a181061019007a2060109202a18106101900722460109202a18106101900720c60109202a18106101900710c60109202a18106101900704c60109202a181061019007a0260109202a181061019007a048a080a601181061019007d00a8002a60118106101900784828402a601181061019007b0088202a60118106101900729088202a601181061019007a0888202a60118106101900728488202a60118106101900750828202a60118106101900788828202a60118106101900784828202a60118106101900714828202a60118106101900710c28202a60118106101900708c28202a60118106101900704c28202a60118106101900781228202a60118106101900711228202a60118106101900705228202a601181061019007a8081202a60118106101900705481202a60118106101900780c81202a601181061019007a8005202a60118106101900728405202a601181061019007⟩
theorem k10 : Cert 1 0 d10 := startDeck (d:=3) (t:=edge 7) (by decide) (by decide +kernel)
theorem k11 : Cert 1 1 d11 := startDeck (d:=4) (t:=edge 15) (by decide) (by decide +kernel)
theorem a20 : Expands d10 d20 t3 := pushBatch [0x52d802a5c0054ba00a9780152f802a600054c200a98801531802a640054ca00a99801533802a680054d200a9a801535802a6c0054da00a9b801537802a700054e200a9c801539802a740054ea00a9d80153b802a780054f200a9e80153d802a7c0054fa00a9f80153f802a8000550200aa0801541802a8400550a00aa1801543802a8800551200aa2801545802a8c00551a00aa3801547802a9000552200aa4801727002ee5005dcc00b51c016a4002fba005a9200b528016a5802d4c005c9e00b94001728802e5200607400b534016a7002d4f005aa000b544016a9002e53005ca800b9540172b002fa100607600c12c01549800a9400152a002a580054b800a98001532002a680054d800a9c00153a002a780054f800aa0001542002a8800551800aa400154a002a9800553800aa8001552002aa800555800aac00155a00354c00557000aaf001560002ac4006aa000e57001aaa003b9c00559000ab3001568002ad40055b000ab7001570002ae40055d000abb001578002af40055f000abf001580002b0400561000ac3001588002b1400797800ac600158e002b2000564800aca001596002b3000566800ace00159e002b40006ab000d57001ffc003ba000568800ad2001ab0002b4c0056a000ad50015ac003564006ad000ee90015ae002b600056c800ada0015b6002b700056e800ade0015be002b800081f000ae10015c4002b8c00572000ae50015cc002b9c00574000ae90015d4002bac006ad800fdb00204000412c00] (beforeZero _ _ _) (by decide +kernel)
theorem k20 : Cert 2 0 d20 := advance (by decide) rfl rfl rfl (by decide) k10 c3 a20
theorem a21 : Expands d11 d21 t3 := pushBatch [0x686002d0d005a1c00b43c01688002d11005a2400b44c0168a002d15005a2c00b45c0168c002d19005a3400b46c01724002e49005c9400b92c0168e002d1d005a3c00b47c01690002d21005a4400b48c01692002d25005a4c00b49c01694002d29005a5400bd90017b2802f9f005ecc00bd9c017b4002f88005f4000be2401812002f2a005e5600bcb001796802f2e005f1400be2c017c6002fce00606c00c12c01695800d2c001a5a0034b800697800d300014560028b000516800a2e00145e0028c000518800a320014660028d00051a800a3600146e0028e00051c800d31001a640034cc007f6000a3a0014760039300069a000d35001a6c0034dc0069c000d390014780028f40051f000a3f00148000290400521000a4300148800291400523000a470014900029240069d000d3b001a780034f40069f001012001494003b9c0069f800d40001a8200292c00526000a4d00149c00293c00528000a510014a400294c0052a000a55001f1a003508006a1800d44001a8a003934006a3000a560014ae0029600052c800a5a002052003ba000727000ee5001dcc00351c006a4000fba001a92003528006a5800d4c001c9e00394000728800e52002074003534006a7000d4f001aa0003544006a9000e53001ca80039540072b000fa100207600412c00] (beforeZero _ _ _) (by decide +kernel)
theorem k21 : Cert 2 1 d21 := advance (by decide) rfl rfl rfl (by decide) k11 c3 a21
theorem a22 : Expands d11 d22 t4 := pushBatch [0x1c6200a644014c900299300532800a654014cb00299700533000b8c8014cc80299a00533600a670017b180299d00533c00a67c014d00029a100534400a68c014d20029a500534c00a69c014d40029a90059d200b3a8014d50029ab00535800a6b401675802cec0059da00b3b801677802e33005c6800b8d40171b002e37005c7000b3c001678802cf2005c7200b8e801679802cf40059ea00b3d80167b802ffd005ff000bfe40180380300300605000bfac017f2002fda005f9a00c0940181180302700608400c12c014d70009af0013600026c4004d90009b30013680026d4004db0009b70013700026e4004dd0009bb0013780026f4004df0009bf001380002704004e10009c3001388002714004e30009c7001390002724004e50009cb0013980027340067c000cf90019f4002738004e78009d00013a2002748004e9800cfb0019f80033f40067f0009d40013aa0033fc006800009d60013ae002760004ec8009da0013b6003930004ee0009dd0013bc00277c004f00009e10013c400278c004f20009e50013cc00279c004f40009e90013d40027ac004f60009ed0013dc0027bc004f80009f10013e40027cc004fa0009f50013ec0027dc004fc0009f9001a020034080071d800e3c0013f40027ec004fe0009fd0013fc0027fc00500000d03001a0800341400683000a0100140400341c00684000a0300140800281400503000a07001410003b9c00504800a0a00141600283000684800e3d001c7c00283400507000ff400141e00284000508800a120014260028500050a800a1600142e0028600071f800e40001c8200390800721800e44001dbe003b8000770800ee2001c8a00391800771800ee4001c8e0028640050d000a1b0014380028740050f000a1f00144000288400511000a2300144800342800685800a2500144c00289c00514000a29001454003ba000686000d0d001a1c00343c00688000d11001a2400344c0068a000d15001a2c00345c0068c000d19001a3400346c00724000e49001c9400392c0068e000d1d001a3c00347c00690000d21001a4400348c00692000d25001a4c00349c00694000d29001a54003d90007b2800f9f001ecc003d9c007b4000f88001f40003e2400812000f2a001e56003cb000796800f2e001f14003e2c007c6000fce00206c00412c00] (beforeZero _ _ _) (by decide +kernel)
theorem k22 : Cert 2 2 d22 := advance (by decide) rfl rfl rfl (by decide) k11 c4 a22
theorem a30 : Expands d20 d30 t3 := pushBatch [0x676006ced00d9dc01b3bc03719806e3400dc6a01b8d80371b806e3800d9e001b3c403679006e3900dc7401b3cc0367a006cf500d9ec01b3dc037fe806ff800dff201c01c0380180702800dfd601bf90037ed006fcd00e04a01c08c0381380704200e09601a544024a90049530092a8012554024ab0049570092b0012564024ad00495b0092b8012574024af00495f0092c0012584024b10049630092c8013b74024b28049660099c601259c024b40049690092d40125ac024b6004fd90092da0125b8024b78049700092e20125c8024b98049740092ea013fcc0281e8049760092ee013390024bc0049790092f40125ec024be00497d009dbc0125f8024bf80498000930201260802672804ce60099ce0133a00281800503200930600a610014c280298600530e00bca4017dc00298800531200a628014c5802e30005ec400c0c8017b2004f65009f3e013d98027b3804f68009f10013e80027c4805024009e54013cac02796004f2d009e5c013e28027c5804f8c009f9c0140d80282580498c00531a00a638014c7802990005f9800bee401729802e54005caa00b958017d080303b00609600bd90007b2800f9f001ecc003d9c007b4000f88001f40003e2400812000f2a001e56003cb000796800f2e001f14003e2c007c6000fce00206c00412c00,0x769808ed4011daa023b580476b808ed8011db2023b680476d808edc0120580240ac0481a80902f01205c0240b40482180904401208e02412c04] (beforeZero _ _ _) (by decide +kernel)
theorem k30 : Cert 3 0 d30 := advance (by decide) rfl rfl rfl (by decide) k20 c3 a30
theorem a31 : Expands d21 d31 t3 := pushBatch [0x1da6023b500476a808ed6011dae023b600476c808eda011db6023b700481600902b01206a0240bc0481700902d0120860241100482380904b0119b601a518034a3806e1e00dc3e01bfa8034a400694900d29401a52c03765806ecc00dd9a01c0a803810006ffd00dff001bfe40380380700300e05001bfac037f2006fda00df9a01c0940381180702700e08401c12c03767004e20009c4201388802711804ecf0099b80133740266f004cdf009c4801389402713004f8600a04c01389c01714002e29005c5400be1c017fb80294c00529a00a538017ac802f5a00604c00bb4002715804e2c009da2013b48027e5804f5b009eb8013d74027af004f5f009ec0013d84027ec005032009c5a00b8b801670002e2f00601000c04401672802ce60059ce00b3a001818003032005ffa013fe0027fc80500700a0060140a0027f5804fe4009fb4013f340281280502300a04e01410802825804ce10059c400a53c014a8002fe300604000be28017c5802f8c005f9c00c0d801825802ffd001ff0003fe400803801003002050003fac007f2000fda001f9a0040940081180102700208400412c00,0x7d980cfb4019f6a033ed80681f80d04101a0800341200682480d04b01927e02a5000570d80a94101528402a50c0566c80ae1c0159b402bf6c054a200a945015c3a02bd60057c200af85015f6e02bf28057fe00b02001605802c0ac0581a80b02f01605c02c0b40582180b04401608e02c12c05] (beforeZero _ _ _) (by decide +kernel)
theorem k31 : Cert 3 1 d31 := advance (by decide) rfl rfl rfl (by decide) k21 c3 a31
theorem a32 : Expands d22 d32 t3 := pushBatch [0x91b0092380124740248f00491f00924001248402491004923009c220124900249280492600924e0124a0026680049290092540124ac0270900492c00925a0124b802497804930009262013c9002792804f8100a0620124c802499804e130092680124d40249b004e14009c2a013b1c0281300493700527000a4e40170b002f9e00527400a4ec0149e002e17005fee00b89001712802e26005f0c00c09801668804cd2009e4c01334c0266a004cd5009d90013b24027938050320099ac00b35c0170c002eca005f0400b8640170d002cd8005f0600c044017af802f60005ec200bf600181900302c00a0560140d40281780502e00a05a01410c0282200504700a0960124f40149f002fb2005e5000bf6c01765802ecc005d9a00c0a80181000302500604600c09c0182100304b0060580040ac0081a80102f00205c0040b40082180104400208e00412c00,0x47d0068fb00d1f801a3f40347f0068ff00d20001a4040348100690300d20801a4140348300690700d21001b9300348480690a00d21601b55003666806cce00d99e01b95c0348600690d00d21c01b5540348780691000d22201bb9c0348900691300d22801b5580348a80691600d22e01b55c037ab006f5700df6201bff803707006e0f00dc2001bba00348c00691900d23401b56c0366c806e1c00d9b401bf6c037db806fca00dff801c0800382180704400e08e01c12c03] (beforeZero _ _ _) (by decide +kernel)
theorem k32 : Cert 3 2 d32 := advance (by decide) rfl rfl rfl (by decide) k22 c3 a32
theorem a40_1 : Prefix d30 d40 t3 1 := pushBatch [0x7d9808fb4011f6a023ed80481f8090410120800241200482480904b0111b601a3700346e8068de00d1be01a380034708068e200d1c601b3080378d006f1b00de9601bc700378e806f7d00de3c01bc7c0379000701700d1c801a394034730068e700d1d001a3a4034750068eb00d1d801bb74034768048ee0091de0123c0027618048f10091e40123cc0247a004e06009e9801bd34037bf006f4e00de9e01bd40037e3806fc800e01e01c0f40347a8048f60091ee0123e002703804f7f009f00013f5c027e4804ff20099a201b34803793006cd300d9a801b35403764006ec900de4e01c0c803661804cc400998a0123e402704004cc600998e013320027a8804fe2009d88013c8402704804f22009f70013b1401705002f5f009ec0013d84027ec005032009ec400c0c80181600702b00e06a01c0bc0381700702d00e08601c1100382380704b00dd8c013c8c02705804e0c009ea4013d4c027aa004f5500a0780140f802664804cca009996013330027dc805010005c1a00c0940281180502700a08401412c0281d80304b0060580040ac0081a80102f00205c0040b40082180104400208e00412c00] (beforeZero _ _ _) (by decide +kernel)
theorem a40_2 : Prefix d30 d40 t3 2 := pushBatch [0xed3021da8043b540876b010ed7021db0043b640876d010edb021db80440b00881581103502205e0440b80881681104302208804411c088258108c301d18803a3140746300e8c701d19003a3240746500e8cb01d95403a3300746680e8ce01d19e03a3400746880e8d201d1a603a3500746a80e8d601d1ae03a3600746c80e8da01dc0803b8140776080eff101e07a03b2e80665d80ccbc019d840332f40678c80ccab0099580132b402657004caf0099600132c402659004cb30099680132d40265b004cb70099700132e4027fe80eff801dff203c01c0780180f02801dfd603bf90077ed00efcd01e04a03c08c0781380f04201e09603b2f80665f80ccc0019982034078067ff00cf8a019f16033e30067e700d03601a09603412c0565d002cbb00597800bb080165e802f19005c7e01390002720804e42009c860139100276f804ee0009dc2013b8802722804e46009dc6013b9002723804cbe00597e00b3000166080301e005ffc00bd90027b2804f9f009ecc013d9c027b4004f88009f40013e2402812004f2a009e56013cb002796804f2e009f1400be2c017c6002fce00606c00c12c01] a40_1 (by decide +kernel)
theorem a40 : Expands d30 d40 t3 := pushBatch [0x7d9818fb4031f6a063ed80c81f8190410320800641200c82481904b03114e05a2a00b4548168aa02d15605a2b00b4568168ae02d15e05a2c00b4588168b202d16605a2d00b45a8168b602d94a05b2980b7a5016f2f02d16e05a2e00b45c8168ba02d17605a2f00b45e8168be02d17e05bee40b653814ca802995205380c0a7e6014cc902999405332c0a666014fb902a05805c0ac0b81a81702f02e05c05c0b40b82181704402e08e05c12c0b4600148c1029184053ec00a81d81502502a04605409c0a82101504b02a05804c0ac0981a81302f02605c04c0b40982181304402608e04c12c09,0x1fe00741140e82501d04b03914806a2940d45301aebf035d8006be840d65201ae01035c0406bf580d7f481b03b03607e06c1040d82001b04803609206c12c0d,0x412c0f] a40_2 (by decide +kernel)
theorem k40 : Cert 4 0 d40 := advance (by decide) rfl rfl rfl (by decide) k30 c3 a40
theorem a41_1 : Prefix d31 d41 t3 1 := pushBatch [0x44d80a89c01513a02a2780544f80aebe015d6602bd18057a380af78015ef202c0e8056fc00ac9a01593602bc5c057a400b020015d68023ad40475b008fe3011f6e023f28047fe00902001207e02c1040582000b04801609202c12c0575b808eb8011f360240d80482180904401208e02412c04450006c9c00d93a01bd24037bd00702600d93c01327c02650004df9009942013288026fd004dfb009d72013c60027d7804ff7009f0e00bfdc0170a004e15009d8e014098027ad00302600514201a28803451806f7b00df3801c0c8036fe004dfd0099460137f8026ff804e00009d74014008027be004f9d009fd001404402804003011005d90013b240279380503200a06000c0c80181f80704100e08001c1200382480704b00dd76013af00275e804ebe00a01a0140380281a00503a009f6e013f28027fe005020009fc600c0800182180504400a08e01412c0281b00304b00607e0041040082000104800209200412c00] (beforeZero _ _ _) (by decide +kernel)
theorem a41_2 : Prefix d31 d41 t3 2 := pushBatch [0x32400c648818c920319260632500c64a818f12031e26063e5c0c81481902c0320560640d40c81781902e03205a06410c0c8220190470320960640940b81181702702e08405c12c0b81601502b02a06a0540bc0a81701502d02a0860541100a82381504b02912c04a25c0964b01289802513204a268097e2812fc602600204c1180964b810c98021932043f8008757810f41021e84043c50087f081104602208c03bd04067a100cf14019fc20341180681601302b02606a04c0bc0981701302d02608604c1100982381304b025f32043ddc087cd01101c0220520440940881181102702208404412c0882580f02501a04603409c0682100d04b019d60013ac402759004f43009e88013e60027a2804f15009e2c0137dc027cc802f77005f3400c07001814802ffd009ff0013fe40280380500300a050013fac027f2004fda009f9a0140940181180302700608400c12c01] a41_1 (by decide +kernel)
theorem a41_5 : Prefix d31 d41 t3 5 := pushBatch [0x44681e88e03d11e07a2400f44881e89203d12607a2500f44a81eead03dd5c07be340f6fc01ec9a03d93607bc5c0f7a401f02003dd68073ad40e75b01cfe3039f6e073f280e7fe01d02003a07e07c1040f82001f04803e09207c12c0f75b81ceb8039f360740d80e82181d04403a08e07412c0e6fa01adf5035bec06c0580d81081b04603607e06c1040d82001b04803609206c12c0d,0x1d5409baac13756026fef04e01809c0d81381f82704104e08009c1201382482704b04e07e0941041282002504804a09209412c1275b822eb8045f3608c0d81182182304404608e08c12c1181f8210410420800841201082482104b041d9c07b8800f71081ee2203dc4607bb3c0f66e01ccdd0399bc07337c0e71201ce25039c4c073e180e76801ee2b03dc5807bb440f76901efcb03deb6073d700e7ae81cf5e039ebe073d800e7b081cfd8039ffa07bfe00f7fc81f00703e00607c0a00f7f581cfe4039fb4073f340e81281d02303a04e0741080e,0x37c4146f9028fce051be60a3eb81481b0290450520940a412c14] a41_2 (by decide +kernel)
theorem a41 : Expands d31 d41 t3 := pushBatch [0x695828d2c051a5a0a34d01469a828d36051a7e0a3500146a0828e4e051dca0a3b9814,0x0] a41_5 (by decide +kernel)
theorem k41 : Cert 4 1 d41 := advance (by decide) rfl rfl rfl (by decide) k31 c3 a41
theorem a42_2 : Prefix d32 d42 t3 2 := pushBatch [0x441006c8500d90c01a20c03643806e1100d10801b2200364480688500d91401b84803443006c8b00dd5001c02c0380d80703100d10e01b230037c3006f4900def401c09803646804c8e009f3c013858017cf002888009112013fdc0270b802ff7005e92013de802813004f8600604c00a22803647806fd800def601be700381900688b009118013e0802765002f82005e20013c4402808804f8300602200bdec027ce005032009fb000c0c80181100703900e08401c1200382480704b00dbe0013aa4027ed804f28005fb600bc5c027a400502000a05400c0800182400504900a0960141080182580304500209400412c00,0x10fa0421f80843f810ea4021e48043c94087c081103102190402b20c0564200b00b01603602c0c4057e2810fc60220020441180844000e88101dd4a03beb4077d680cfc501df8c03c0040782300f046019d4c023a9c046f7808f960120860441100882381104b021e7e03bd000780000f03b01e07603410c0782200f04701e09603c12c06792008f25011f020240c40481f80b04101608002c1200582480b04b015e7e023d000480000903b0120860241100482380904b0120580140ac0281a80502f00a05c0140b40282180304400608e00c12c01] (beforeZero _ _ _) (by decide +kernel)
theorem a42 : Expands d32 d42 t3 := pushBatch [0x10f604a1f009794012df0025d5204bf6c097e2012fdf02605404bc5c097a401302002604404c0e40982101304802609204c12c09,0x10e80621d40c63b818c7702d0ec0631e00c63c818c7902de92063de80c81301902602d8f40531ec0a63e0148770310f00638c00c7180168790318fa063d880c7b1016f7b031f380640c80c819016c7e0298fe0532000a75f818ec0031f42063e840b7eb018fe90320760640ec0b82401904903209606412c0b43d014c81029bdc053afc0a760014fa1029fac053fa40a81d81504802a09205412c0a] a42_2 (by decide +kernel)
theorem k42 : Cert 4 2 d42 := advance (by decide) rfl rfl rfl (by decide) k32 c3 a42
theorem a50_1 : Prefix d40 d50 t3 1 := pushBatch [0x82580884a00d09601a1300342680684e00d09e01a14003428806cc200d0a401214c0262b0048540090aa01315c0262c006de800e02e01a1580242b804c590090b00131680280f80485900d0b401bb740342d80485c0098b60121740242f004ea20090be01218002761804c5c0058ba00a18402431004e060098bc00b17c016f4806fee00e07a01a18c02432004c600090ca012198026308048670090d001381c02631002c63005e16013cf8027f9004c640058ca00a1a40378600703200d0d40121ac0263300486c0090da01319c0243700486f009c100131a001634802f0d009e1c013f8802635002c6b005d460137a8027dc004c6c005bd600bb1401705002f7b009f380140c802636802ede005ec400c0c80182280704a00e09601a1c002637004dec0090e20131bc027748048720098e0013d4802638802c72005ffe0140680281f004c730058e800a1cc026f6804fb90098ea00b1d801808002e0d00609001412402825804f0f00604800c0ec0182580304500209400412c00] (beforeZero _ _ _) (by decide +kernel)
theorem a50_2 : Prefix d40 d50 t3 2 := pushBatch [0x3ecc0b7da016fb502df6c05c0fc0b82081704002e09005c1240b825816f1a029e36053d2c0a78e014f1d029efa053c780a78f814f2002a02e053c680778d80ef4b01de3803bc74077be80ef1e01de3e03bc800780b80ef4c029e9a053df80a7a7014f4f029ea0053f1c0a7e401500f02a07a053dfc097c0012fd7025f9204bfc80962800cc510198a4033eb00678500cf4c01de9a03bdf8077a700ef4f01dea003bf1c077e400f00f01e07a03bdfc067c000cfd7019f92033fc80681601502b02a06a0540bc0a81701502d02a0860541100a82381504b029ea604bd50097aa81303c02607c04b14c0662a00cc55019f8603405c0681281302302604e04c1080982581304b02202e02b8100670280cec1019fe20340f40681e80b02c01e05603c0d40781780f02e01e05a03c10c0782200f04701e09603bd4c067aa00cf5501a0780340f80681280d02301a04e0341080682580d04b01605800c0ac0181a80302f00605c00c0b40182180304400608e00c12c01] a50_1 (by decide +kernel)
theorem a50_4 : Prefix d40 d50 t3 4 := pushBatch [0x207e0ac1041582002b0480560920ac12c15652028e01051c040a3f58147f482903b051e7e09bd001380002703b04e07e0a4104148200290480520920a412c1482182704404e08e09c12c137ca824fab049f840940241280e82503d049f8e08bf201180782303d045e7a083dd81080c82100a04201407bf1c107e402100f04207a0840f40f7ca81afab035f8406c0240d80e81b03d035e7a063dd80c80c81900a031f8e063f200c80781903d03207e0941041282002504804a09209412c1282182304404608e08c12c1179f820f400420000840ec1081d81f04304208808411c1082582104b03e0860741100e82381d04b03a07e06c1040d82001b04803609206c12c0d79f818f400320000640ec0c82181904403208e06412c0c,0x1f540d40181a82103504506a0940d412c1a423032847065ea40cb13c197fd83303e0650900ca124197dc8330450660940cc12c1982283104a0620960c40881781c82f04205e0900bc1241782582f04505a0940b412c16] a50_2 (by decide +kernel)
theorem a50_6 : Prefix d40 d50 t3 6 := pushBatch [0x102706e0840dc12c1b,0x76983aed4075daa0ebb581d76b83aed8075db20ebb681d76d83aedc0760580ec0ac1d81a83b02f07605c0ec0b41d82183b04407608e0ec12c1d3f80387f1070fe40e1fcc1c3fa038c4d070fea0e1fd81c3fb8387f8070ff20e1fe81c3fd838de7070ff80e1ff41c3ff0387ff0710000e20041c4010388030710080e20141c4030388070710100e20241c40503880b0710180e20341c40703880f0710200e20441c4090388130710280e20541c40b0388170710300e20641c78c83881a0710360e20701c40e83881e07103e0e20801c4108388220710460e20901c41283882607104e0e354c1c41400a82901505402a0ac0541600a82d01505c0e20bc1c4180388310710640e20cc1c41a03883507106c0e20dc1c41c0388390710740e31381c7ff03883b01507802a0f40541f00a83f01508002bff41c7fc038ff907200e0e400c1c814038feb071fc80e3f681c7e68390250720460e409c1c82103904b07108202a1080542180a84401508a02c05c05] a50_4 (by decide +kernel)
theorem a50_8 : Prefix d40 d50 t3 8 := pushBatch [0xc4407d88a0fb1181f62383ec4807d8920fb1281f62583ec4c07de520fc0b01f81583f03507e05e0fc0b81f81683f04307e0880fc11c1f82583f02507a0460f409c1e82103d04b078fa4089f4c113ea0227d5044fac089f5c113ec0227d9044fb4089f6c113ee01e7dd03cfbc079f7c0f3f001ecab04595808b2b411657022caf04596008b2c411659022cb304596808b2d40f65b01ecb703d97007b2e40f3f08227e2044fc6089f90113f28227e6044fce089fa0113f48227ea044fd6079fb00f3f681e7ee03cfde07b8fc11720022e41045c8408b90c11722022edf045dc008bb8411771022e4503dc8c07bb8c0f77201ee4703dec8073d940e7cf81cf66039ece073da00e7c401cfa0039f120740900e,0x1d5410baac21756042fef08601810c0d82181f84304108608010c1202182484304b08588210310820621840f3b081e78103ff82081f8410410820801041202082484104b080f980b9f34173e702e7cf05cfa00b9f4417] a50_6 (by decide +kernel)
theorem a50_12 : Prefix d40 d50 t3 12 := pushBatch [0x37c4226f9044fce089be6113eb82281b04504508a09411412c22,0x0,0x61c04cdde099bbe131ed0263da84c7b6098f6e131ee0263dc84c7ba098f76131ef0263de8487be090f7e1237882461c846de008dbc211b0e82379d046de208cf80131f04263e104cc3b099878133fcc263e18487c4090f8a123100243e304a7c7095bc612bfcc2561e846c3e08d87e119f20233e4846c4008e07e1341042682004d04809a09213412c2682184b04409608e12c12c25652848ca6091e94123cbc2482184904409208e12412c246f2046de508dbcc119f28233e5846f2f08e07e11c1042382004704808e09211c12c23,0xf6014b0d8296ee852c370a5f5214bf64293d8852fd50a6076149ec8283d9850fb00a1fac143fa42881d8510450a609414c12c298110510390a20841441202882485104b0a186e13bea4277ec84f04509e09413c12c27] a50_8 (by decide +kernel)
theorem a50 : Expands d40 d50 t3 := pushBatch [0x0,0x3d60547ad0a8f5c151ebc2a76e85503d0aa06415412c2a,0x0,0x0] a50_12 (by decide +kernel)
theorem k50 : Cert 5 0 d50 := advance (by decide) rfl rfl rfl (by decide) k40 c3 a50
theorem a51_1 : Prefix d41 d51 t3 1 := pushBatch [0x1e800479c8087a1011bb6021e8804750008dd2011ec6021e8c04750808dd3011fd402309c047f1808c2800d85201b77004810008ffc00e040019e9004784808dd4012050023eb80481b008c2a00d85601c1280482580904700e096019e94026ea804c2c009bac011e98026fc804e9900585a00b0b8026fd804dd700585e009e9c027fb804e9a005e7000be1c017fb802e9b00a04c01376001767802f5a00604c009ea002618004c31009e0e011ea4026ff004e9c00586400ba7402801004dd900586600b0d002808804f08005d3c00c02001808802f0c00a064013768017e5803030006064009ea80261a804e9f009f74011eac0275f004f39005bb600bfd80281d004ea0005ec600b77002810004ea1005fd400bf8c0181000304a00a096013c240181400303600609600c12c00] (beforeZero _ _ _) (by decide +kernel)
theorem a51_2 : Prefix d41 d51 t3 2 := pushBatch [0xeb3035e8c06bd1c0d7bc01af7903607406c10c0e82201d04703a0960740340c8070190340320740640fc0d82081b04003609006c1240d82581b04303208806411c0c825818fa702df5005bfe80b80a016fa7025f5004bfe80980a012fc502df8c05c0040b82301704602a028043f14097e301300102608c04c1180880681700e02e06805c0e80b80681300e02606804c0e80982181704402e08e05c12c0b82581503a02208604c1100982381304b0260960440fc0782080f04001e09003c1240782580f00d01a01c0340d00681d00d04301a08803411c0682580d04b01607e00c1040182000304800609200c12c01] a51_1 (by decide +kernel)
theorem a51_4 : Prefix d41 d51 t3 4 := pushBatch [0xfef06a0180d40d81a82403504906a0960d41201982483304b065fde0c40301881b03103605e0900c41241882583104b05e08a0b41281682582cfef0560180ac0d81582402b0490560960ac05814810829046050f3e09b744137ea026fd404a02c09c0841382302704604a02c08c084118230230480520920a412c147f782700c04e06c09c0d81282402704904e09609c12c1282402304904609608c1141082502104b041fde07c0300f81b01f04803e09207c12c0f,0x1e781c80083900507208c0e40e01c82383904a0720960e412c1b] a51_2 (by decide +kernel)
theorem a51_6 : Prefix d41 d51 t3 6 := pushBatch [0x3de0227bc84503a08984c0fbfd81f81d03f04808a09211412c2282404304908609610c12c207bc03cf7907a0740f41141f82503f04b07e0900f41241e82583cf49075ef40ec0981d64f030c9f0619400c37e41765082aca2055bf40abae41878c030faf061fee0bb8501570a82aec7055ef60ebe701d81903adfc061bfa0c328c186ff02edff055c000abae8157be030f9d061fd00c40441776402aec9055e4e0ac1201d82483b04b075d760c3af01875e830ebe05e01a0ac0381581a02afb7061f940c3ff01881002f0430560880ac11c15,0x3740257cd84afae09606c12c0e02582384b04a09609612c0e02482384904a09209612412c23] a51_4 (by decide +kernel)
theorem a51_7 : Prefix d41 d51 t3 7 := pushBatch [0x7990b0f3416308c2c7e0058f740b1eea163efc2c8180590430b208816411c2c82585904b0ae07e1541042a8200550480aa09215412c2a612052c250a5e0614c04829789052f130a5f2e14c0a4297e00510430a608814c11c298258530300a209614410c2782204f04709e096139e6c263ce04c79d099b98133a402680904ce91025e0804ba4809749812e94025d2a04ba580974b813012021b9a133738266e784cfa6099f821340a426782812f37025e0c04ba60097cc812f77025f3404c0700981481103f09a0821341002682404d04909a096133d6c097ae012f5d025ebc04c0940981181302702608404c12c08] a51_6 (by decide +kernel)
theorem a51_8 : Prefix d41 d51 t3 8 := pushBatch [0xefa171df82e3bf85c7800b8f02171e082e3c185c7840b8f0a171e182e3c385c7880b9b94171e242e3c505c78b0b9ef8173e742e7f405d0110ba0581740ac2e81a85d02f0ba05c1740b42e82185d0440ba08e17412c2e3c605078d0a0f1c141e3c283c80507910a0f24141e4c283ca0507950a1e82143d082878a050fe10a208c141e582d3cb85a7980b583c16b07c2d61005ac210b584416b72c2d69d05ad3b021a780434f40869f01101202192016b2442d64905ac930b592816b2542d78905af130b5f2e16c0a42d6a1010d43021a880435140872681102c0b605616c0d42d81785b02e0b605a16c10c2d82205b0470b609616b93c08728010e51021ca40440e808] a51_7 (by decide +kernel)
theorem a51_10 : Prefix d41 d51 t3 10 := pushBatch [0x10430ce08819c11c338258667770c8ef0191de4326e1864dc40ca010193c0431781062fde0c601018c0fc328208650400ca090194124328258650430c608818c11c31825862f010c1e04183f78308040610430c208818411c3082586104b0bcef40a1dec143be028dc5051b8c0a3a3c146e3824dc8049b9209307412758028eb1051d640a3d0c147a2028f98051e8a093c541278b024df7049ffa08bfe0117fc82300704600608c0a011,0x40883481c8690420d20901a412434825868774070eea0e1dd81c] a51_8 (by decide +kernel)
theorem a51_11 : Prefix d41 d51 t3 11 := pushBatch [0x1fa41cbf4c3980e072fa60e5f821cc0a4398110730390e60841cc1203982487304b0e60901c4124388258710420de0961bc1143682506d04b0d98381ab708357f086b0160d60421ac1183564b864c980c9932193f8031757862f410c9e84193c50327f08630460c60441ac0e43582106b0480d60921ac12c357cc864f770c9f34194070318148630250ca04619409c3282106304b0c5d600b3ac41675902cf43055e880abe60157a282af15055e2c0abff4167fc02cff905a00e0ac00c1581402afeb055fc80abf6815] a51_10 (by decide +kernel)
theorem a51_14 : Prefix d41 d51 t3 14 := pushBatch [0x1b9a1db7383b6e7876fa60edf821dc0a43b81f8770410ee0801dc1203b82487704b0ee0581c40ac3881a87102f0e205c1c40b43882186f0440de08e1bc12c377e2874fc60ea0021d41183a3b686276e0c5836189dbc31713862e280c5c5218b8a8318218750440ea08e1d412c3a3b80627710c4ee4189dcc31716862e2e0c59c018b8bc31758032eb1065d640cbd0c197a2032f98065e8a0bbc541778b02edf705dffa0cbfe0197fc8330070660060cc0a0197f582efe405dfb40bbf3417,0x40883d81c87b0420f60901ec1243d82587b0450f20941e412c3c,0x0] a51_11 (by decide +kernel)
theorem a51 : Expands d41 d51 t3 := pushBatch [0x1d5a22bab8457c688ac19109834213e344282408b04911609622c1204482488904b11209621bab441757082f8d10608a2141284282588504810609220c12c4180b08102110208c201da83f3b587e76c0fe02c1fc0843f82307f04810209220412c4075687eeae0fdf1a1fc1203f82487f04b0fd8321f30683e7c687d0450fa0941f412c3e,0x6e808cf9b119f5c2340d84681c08d04711a09423412c46,0xe270f1c501e38b43c717078ce10f19c41e3ff423,0xffd091ff0123fe424,0x0,0x71008ce21119c4423388c4671588ce2c119da2233b48467fc08cff911a00e23400c46,0x0] a51_14 (by decide +kernel)
theorem k51 : Cert 5 1 d51 := advance (by decide) rfl rfl rfl (by decide) k41 c3 a51
theorem a52_3 : Prefix d42 d52 t3 3 := pushBatch [0x642802c8600590e00b84401644002c8900591400b84801645802ea800603600c0c401646002f86005ef400c098013b2000c14001c2c003e78003b2800c15001c2e003fdc003b3000e13001f0c00409800647802fd8005f3800c0c8013b3800c16001d94003e08003b4000dca001f06004044003b4800f26001fb00040c80081c80304200609200c12c0160b800e1b001e50003f6c0060c000e1d0020540040800078000103500208400412c00,0x1d880760900eea401e01603c06c0781880f00b0120360240c40480b00f02101e08c03beb4067d680b04601a08c029d8c03609806f9600df2c0141200782480f04b01e0760340ec0582580d04b01601601c06c0381880703100a09002412404825808fd600dfd201c0ec0381d80504800e09201c12c0382580504500209400412c00,0x3b0012ea4025d5004c0c4093b0810ea8021ee60440c4087f081304602608404c12c0980301104202209404412c08] (beforeZero _ _ _) (by decide +kernel)
theorem a52_6 : Prefix d42 d52 t3 6 := pushBatch [0x3f6c0b3af814fdb02a04005b7700a81001504b02e09405412c0a7cf012ff702604c04be0809808813032025be0043aa40878b810f4802209004412408,0x209609bf10127ef82502a04a09009412412825825046045fce084118106e081ee8e03dfce07bf9c0e80b01f02103e08c07c1180e82582302a042096083f100f7ef81f02a03e0540741200f82481f04b03e0960741140d82501b04b0360900641240c825818f5800df0801be140382180704400e08e01c12c02,0x80002d03b05a08e0b412c1681c02b0470560940ac12c15752828fad0520020a41181480002903b05208e0a412c1481581103502205e0440b808] a52_3 (by decide +kernel)
theorem a52_10 : Prefix d42 d52 t3 10 := pushBatch [0x3c9018792830f810620620c410c188220310470620960c412c17607020c0f04182008304410753020ea7041bde083e58103ae02075d040ebc083700107af81cf60039ec2073f600e79f820f400420000840ec1076581cecc039d9a0740a80e82180b04401608e02c12c05,0x20620cb6ec146de028dbd0520160a406c1481882904b065b7c0a36fc147c18290480520920a412c14,0x7eb034fe906a0760d41201a82483504b06a0160b406c1681882cfad06608c0cb3581466b828e18051c320a38681466c02902f02605c04c0b409,0x0] a52_6 (by decide +kernel)
theorem a52 : Expands d42 d52 t3 := pushBatch [0x1d1a0f3d681e7d783d026078eb40ebebc1d7d7838e9b07604c0ec0981c7ef03d030079fd00f40c81e3ad83afe8075fd00e3c301d81903b032071d6c0f40d81e7fe03d04b07981a0ebff01d7fe03904a0760960ec12c1c7d703703606e0940dc12c1b,0x1fa80fc1181f3a803c751078ea40f31e81e63d83cc7c07a06c0fc12c1f3a983c754078eaa0f31f81e63f83cc80078eac0f1d5c1e72683c758078eb20f35181e707038e0f071c200e3afc1e76003cfa1079fac0f3fa41e81d83cfb7071f940e3ff01c,0x0] a52_10 (by decide +kernel)
theorem k52 : Cert 5 2 d52 := advance (by decide) rfl rfl rfl (by decide) k42 c3 a52
theorem a60_1 : Prefix d50 d60 t3 1 := pushBatch [0x38b002717004e30009c640138d00271b0058ac009c700038e800c57004e3c001c7c003900027210058b2009c880039180101f004e48001c94003930027270058b6009ca000394800ea2004e54001cac0076180272c000e5a0031700062e800e06004e5c001cbc0062f000c5f000e60009cc401630002732000e660031840139a000735001c0e009cd80039b800c620018c6003fc80139c0007390018c80031940039d00273b0058cc009cf00039e800c67004e7c00302c0070400273f000e800031a000634800fe2004e82001d0800635000c6b001f70009d0c003a2000c6c001bd6003b1400705001032004e8a00339000636800ede001ec40040c8003a3002d58005bd8009d1c003a4000ee9004e92003e50007a900274a000e960031c40063900103e004e98001d3400639800c74001f72009d38003a7800c750018ec0040400070680104b005818003e7c0078780102400207600412c00] (beforeZero _ _ _) (by decide +kernel)
theorem a60_2 : Prefix d50 d60 t3 2 := pushBatch [0x3ea80a80301504202a08a0541280a825814db9025dfc04bf0c096dd012f3602602e04b160056f400b017015b72023bf8047e1808dba011e6c02405c0477f812f72025fe204c0240980e81303d025e16043cf8087f9010fc901dfe4039c500338a806f0a00df58013c28026f480afee01607a02bbfc047b9008ff10120120240740481e808f0b00de7c01bfc8037e4804ff200a04404c0e40982101304802609204c12c097ff81101a02207c0440f00781f00edba00de6c01c05c037e180501700a0900441240882581104201e09603c12c0680480701d00e07a01bfc40281e80504501609402c12c058110090390120840241200482480904b011ffe01c0680381f00703c00a07c0141200382480704b00e08401412c02] a60_1 (by decide +kernel)
theorem a60_5 : Prefix d50 d60 t3 5 := pushBatch [0x20960a302813787826fbe04e04809bf541381d826db7049f60093ec0117ea82503b04a07608c1281382582700604a0840941081182502504b04a09608bfb81081e820c3603dbba07bea40f7ec81edb803e01407bfb80f81e81f03d03209408412c1060501ef0f03df7c07c0900f7ea81f03b03e09407c12c0f82501d04b03a09606bfb80b81e81704b03209405c12c0b,0x18dc0b37b01663782cee90598e00b3d481680d02d03e059bda0b3ee41682482d04b05a0920ac12c15,0x0] a60_2 (by decide +kernel)
theorem a60_6 : Prefix d50 d60 t3 6 := pushBatch [0x7d983afb4075f6a0ebed81d81f83b0410760800ec1201d82483b04b074e060e1c101c382838706070e0e0e1c201c5ff838c00071d0c0e40401c38483870a071ee20e30041c601038c03070e160e1c301c38683903e070e1c0e1c3c1c388038c0407180a0e30181c388838712070e260e3f301c7a9836f5406deaa0dc0f01b81f03702c0720560e40d41c81783902e07205a0e410c1c8220390470720960e40941b81183702706e0840dc12c1b81603502b06a06a0d40bc1a81703502d06a0860d41101a82383504b06980e0cb02019604832f930660200cbd4c197aa032f550660780cc0f819653832ca80659520cb80c197e603303e06204a0cc08c198138330420660960cc12c1874382ee8805dd120bba281774582ee8c05deac0bbd5c177d882effe05e0580bc0ac1781a82f02f05e05c0bc0b41782182f04405e08e0bc12c17] a60_5 (by decide +kernel)
theorem a60_7 : Prefix d50 d60 t3 7 := pushBatch [0x1d02143a0828741850fbd0a1fcc1440782881f8510410a20801441202882485104b0a208613c1102782384f04b09dd02133a082674184cfbd099fcc134078267e804afd109602a12c0782581f84d04109a0801341202682484d04b09a08612c1102582384b04b0960861241102482384904b09207e11c1042382004704808e09211c12c235fd840bfc081b66101bf8206da040db5081b6c101bfc205fe83efd0089fa21140542280f04504308a08811411c2282584504b085fa0103f442080a84101e08203c0fc10c2082204104708209610412c1f82183d04407a08e0f412c1e5ff006e8400dd0a019c000338080670200dfa0013f440280a80501e00a05801c0ac0381a80702f00e05c01c0b40382180504400a08e01412c02] a60_6 (by decide +kernel)
theorem a60_8 : Prefix d50 d60 t3 8 := pushBatch [0x7d505f0060be08417c1142f82505f04b0bdfca17404c2e81e05cfff0ba0341740f82e627856ffb0ae07c15c0882e81c85d0420ba0901741242e82585d0480b609216c12c2d82105904b0b208a15c1282b8258570220aa0721541082a8240550490aa096153ffc2980d05303e0a609014c124298258526fb02cdf8059bf40b] a60_7 (by decide +kernel)
theorem a60_9 : Prefix d50 d60 t3 9 := pushBatch [0x3758606ec0c0dda181bb8303778606f00c0de2181bc8303798606f40c1e34183c6c307a5860f1c0c1e3a183df43078f060f1f0c1e4018405c3037a8606f60c0dee181be03037c8606fa0c1cfe183a003077e860fa50c18a00fb1441f62903efac07de140fbd30307a6860f7e0c1e9c183d3c307a8060fc70c1f9018403c3081e860f7f07df000fbf5c1f7e483eff207d88818311430623060c470c189018312430625060c4b0c1898183ca43062983ec5407d8aa0fbf0c1f80b83ee0407dc0a0fbb041f7f883f03d07e0581840ac3081a86102f0c205c1840b4308218610440c208e18412c307a983ef5407deaa0fc0f01f81f03f02507e0460fc09c1f82103f04b07e0580340ac0681a80d02f01a05c0340b40682180d04401a08e03412c06] a60_8 (by decide +kernel)
theorem a60_12 : Prefix d50 d60 t3 12 := pushBatch [0x81f8670410ce08019c1203382486704b0ce0861941103282386504b0c9e3416bc6c2d7a585af1c0b5e3a16bdf42d78f058f1f0b1e4016405c2c7ca862fab0c5f8418c0243180e86303d0c5e9814bd34297bf052f4e0a5e9e14bd402981f8630410c608018c1203182486304b0c605814c0ac2981a85302f0a605c14c0b429,0x3ea83680306d0420da08a1b41283682586cfe50d60261ac0f0357ff86b01a0d607c1ac0883581c86b0420d60901ac1243582586b0450d20941a412c34,0x10270de0841bc12c37] a60_9 (by decide +kernel)
theorem a60_14 : Prefix d50 d60 t3 14 := pushBatch [0xfa410df9e21c0cc437f2889013112078223f944580988b03c115fba211ba8417fa88303c105b642039f8407ee88104811609222c12c458240890491120962240cc4282408704910e09621c0f042825884fe51020262040f04081e07f04510609420c12c417d2080fcf1020662041204082488104b1020961fc1203e82487d04b0f9b641eb9f83d7ee87afa40f5f9e1ec0cc3d819874fe50f60261ec0f03d81e07703c0f1fca1cc04c3981e0730480f60921ec12c3d82587904b0ee0961d41203982487304b0e5df81c3fb4388198710450e20941c412c38,0xbf91297f4253bec4a7fa094db1132000263f544c81d89903813208e2641284c82589904a12e09625bf544a81d89504a12a09625412c495fc890bfa121df6243fd04877d88cff4119faa2440ec4880008f03b11e09424412c4882388f04b11e09423412c46] a60_12 (by decide +kernel)
theorem a60_16 : Prefix d50 d60 t3 16 := pushBatch [0x0,0x40fc548208a90401520902a4124548258a8dae14db5e29b6c0537f10a6bf8141b582836b4507868a0f0e141fc428410c538220a704714e09629c10c528220a504714a09629412c515fa884dab1097ec212fdc4281f8a1041142080284120508248a104b141e7a213dd84280c88500a109efe1fbe003f7eb87efc90fd7f027b6b04f6d689ef0d13de1c27bf884f6d709cdaf139b60273f884e762078f210f1c121e3c883c81f89f04113e08027c1204f82489f04b13dd8c1e3c8c3c705878e0c0f20862741104e82389d04b13a07e26c1044d82009b04813609226c12c4d] a60_14 (by decide +kernel)
theorem a60_19 : Prefix d50 d60 t3 19 := pushBatch [0x20902bc124578258aebf31597e82b3d44563720946e5128dcc254120568248ad04b15a0902ac124558258aaf95129f56253f084a3738906e8120dd2242fcc475fa08ef5111e07e2441044882009104811e09223c12c47,0x208a2d41285a8258b4fd6165fd22cc0ec598240b30491660962cbcf4567bb0ad019159f8e2b3f20568078acf9512df5625bf084b8228b104a1620962c330c4766208ecc511d98c23b31c4766408ed09119c7a2338f846,0x0] a60_16 (by decide +kernel)
theorem a60_24 : Prefix d50 d60 t3 24 := pushBatch [0x208a334128668258cd04819609232c12c658240c9049192096324114638250c704b18e0123140746281e8c500918603a30c0f4618048c101d18207a3040f45f73e8b6efa16db542db7a45c7f70b903d1720122dc0745b81e8b704818a09231412c628240c304918609630c120608248c104b1820962fafc45b5f90b66e316e0902f41245e8258bd04b17608a2e41285c8258b904816e0922dc12c5b,0x40e0698238d304a1a609634c0e0688238d104a1a209634412c67,0x412c6a7008d2e021a5fac34bfa4698208d30401a609034c12469,0x36f8d66e01acdc2359b886b7a90d703e1adf7235c12c6b,0xdba359b786b] a60_19 (by decide +kernel)
theorem a60_30 : Prefix d50 d60 t3 30 := pushBatch [0x0,0x0,0x8248db04b1b609236412c6c,0x0,0x7550e2eab1c5d5838bfbc718060e30361c607e38c104718200e30481c609238c12c7181f8e10411c2080384120708248e104b1c1d6e37bae06f7cd8df0361be08637c1106f8238df04b1bcda8371b546e36b0dcbec1b97da3739f06e7ca8dcfab1b9f843740246e80e8dd03d1b8dae371b606e36c8dcea31b9bd4373ee06e81f8dd0411ba0803741206e8248dd04b1b8db4069b6c0d36e01abee0357de06afc00d,0x37c4726f90e4fce1c9be6393eb87281b0e50451ca09439412c72] a60_24 (by decide +kernel)
theorem a60_35 : Prefix d50 d60 t3 35 := pushBatch [0x17ce3aafa0755f48eabea1d57d63abca47581f8eb0411d60803ac120758248eb04b1d5b4a3a3698746d38e8da81d1b523a3e94743620be6c517cd8c2f9b1c5f7ca8e8fab1d1f843a40247480e8e903d1d0d902f9b245f3650be6cb17d7ce3a2fa0745f48e8bea1d17d63a3ca4743660be6cd17cd9c2f9b3c5f81f8e90411d20803a4120748248e904b1d0da02f9b445f3690be6d317e07e39c104738200e70481ce09239c12c737c40bafa0175f122ec0905d,0x40887781c8ef0421de0903bc124778258ef0451da0943b412c76,0x0,0x40e0788238f104a1e20963c1b0c6d,0x81c8f30421e60923cc12c79] a60_30 (by decide +kernel)
theorem a60_38 : Prefix d50 d60 t3 38 := pushBatch [0x2f98836f1906f7020dfe641c0e08382390704a20e09641c1288282590504720609640c12c8081c0ff0471fe0943fc12c7f5f30fcde31f9ee03f3fcc7e7b80f8ff31f1ee03ebfcc7d7f98f50381fa08e3f41287e8258fd04a1f60963ec1287c8258f904a1ee0963dc12c7a,0xc3b21d87843bfcc8782410f04921e09643c1208682490d04b21a09642b0e4826f0104de120987440bce8816f11026c2211ee0423fcc8461e8f8c3e1f187e3e41148482510904b211bc83e37947c6f30f903f1ee0823dc1007b,0x35c0fabe21f57c63e9ae48935d1126bb224d783e9af47d35f0fa6bf224d8044bb788982411304922609644c12c8861c0fadde1f5bbe3e9b047d5f20fabe51f5bc83eb7947d6f30fb03f1f60823ec1007d] a60_35 (by decide +kernel)
theorem a60 : Expands d50 d60 t3 := pushBatch [0x36908a7a51146b6229e5e4540e08a82391504a22a096451adc6c,0x0,0x1ad48c5ef918bdf22d7c04636888c5f011ada2235b4445af848d6d191abe1231b46463ea48d7ec91ada322db4846bd288d82511b04b235b48463d288c82511904b231e9445c12c8b,0x81c91d04223a09247412c8e,0x0] a60_38 (by decide +kernel)
theorem k60 : Cert 6 0 d60 := advance (by decide) rfl rfl rfl (by decide) k50 c3 a60
theorem a61_1 : Prefix d51 d61 t3 1 := pushBatch [0x347802690004d22009a4801349802694004d2a009a580134b802698004d32009a680134d80269c00585000b0a40134e802df8005ff800c0800134f00269f004d4000af44013508026a200585400b0ac0135180303f00608e00c12c013520006a50017a4002f4c003530006a7001d320030b4005ea000bd5001bae0030bc003540006a9001d34003ce0007c3800ff70017ac003b38006ec000ecf001eb4004098003550006ab0017ae002f60003560006ad001d380030c8005ec800bda001bb20030cc003570006af001e10003a78008040010110017b6003b40006ed000fcb0020600040c8003580006b10017b80038c4003590006b3001e7200376c005ee800e32001d40003d8c0035a000cdb001d42003fa8007f18010200017bc003ff40078480102800206c00412c00] (beforeZero _ _ _) (by decide +kernel)
theorem a61_3 : Prefix d51 d61 t3 3 := pushBatch [0x7c901703402dfec05c0e80b82381904b031fec0540e80a81a01303a02607005c11c0b82501704b02e09405412c0a82381304b025ff40440500834700d014019ff402c0500580081104602208c03c0140682300d00101608c02c0d00881d010ff601a0740340d00581d00b04702209604412c0782500d04b01a08e02c12c0581c00904701209402412c047fb00703a00e0680140e80282500704b00e08e01412c02,0x3e6c1081b0210470420960841180f82301d04b03e09607412c0d] a61_1 (by decide +kernel)
theorem a61_5 : Prefix d51 d61 t3 5 := pushBatch [0x2f3c135e8026dd204dec609ba7c137dd02704b051f74093fd81381d02703a049ba809c0a01382502704b04e0960930b0116eb022e99030d0a04b0b8116fd822dd7025d34061a18097c3818687025d3608c098116ec012f5a02586208bc1c1174e018688025d3a08c008116ec812f08030d1204c0200c345012f0c04606408b76809818012e9f045f7408bce40c345812ff604607408ba800975081868c025fc6061a340982502304b045e1204c0d809,0x40d01881d03103405a0740b411c1882583104b05e0740ac11c1682582d04b055baa08375810618020f0704186a083ee810] a61_3 (by decide +kernel)
theorem a61_6 : Prefix d51 d61 t3 6 := pushBatch [0x7f803f04507e0940fc12c1f5e403cbc90797940f36741e6cf03cfa3079d660f3d181e7a383cf78079ef20f40e81e5e583cd9f079b400f2f301e5e683cfe307a01a0ec0381d81a03b03a07607e0f41041e82003d04807a0920f412c1e82183b04407608e0ec12c1d6fa038df5071bec0e40581c810839046070cfe0d9a001b340836e7906df4e0dbea01b7fd03701406cd040d9a0c1b342036bce06e0280d3f141b7e303700106e08c0dc1181a81f8390410720800e41201c82483904b071cf40db9ec1b6d0836fa306e01a0dc0381b81a03703a06dd680dbad41b75b036fe306e0740d410c1b82203704706e0960dc12c1a6e6832dce065b9e0cbe98197e083302906607e0cc104198200330480660920cc12c19] a61_5 (by decide +kernel)
theorem a61_8 : Prefix d51 d61 t3 8 := pushBatch [0x7e904efd309e03813c1202782484f04b09e0901341242682584cfd2095fa612c0702582404b04909609612c12c24823046bc608978e113f80227f004301608a0421141182282304301608204210411820825846fd2089fa61140702280e04304808a09211412c2282584304808209210412c2033e00667d00ccfc01bf48027e980501c00a07e01c1040382000704800a09201412c02,0x10470a20961419ec0d] a61_6 (by decide +kernel)
theorem a61_9 : Prefix d51 d61 t3 9 := pushBatch [0x7f806d0450da0941b412c3677b86aef80d5df21abe88357de06b0300d607e1ac1043582006b0480d60921ac12c3581f8690410d20801a41203482486904b0d1ee819bdd4337df8670300ce08619c1103382386704b0ce07e194104328200650480ca09219412c3281f8630410c608018c1203182486304b0c5ee8183dd4307df8610300c20861841103082386104b0c208617c1102f82385f04b0be06017412c2e82185b0440b608e16c12c2d77b858ef80b1df2163e882c7de0590300b1ee815bdd42b7df8570300adee8153dd42a7df8550300aa0600d40fc2c8208590400b20901641242c8258590430ae08815c11c2b8258570430aa08815411c2a82585504b06a07e14c104298200530480a609214c12c29] a61_8 (by decide +kernel)
theorem a61_12 : Prefix d51 d61 t3 12 := pushBatch [0x104811209222412c4482588704810a09221412c4282588304510209420412c4082407f0490fe0961fc12c3e82407b0490f60961ec12c3c82587704b0ea0901cc124398258730480e20921c412c386cd86ed9c0dddec1bc0202182406f0490de0961baf0c225e2044bc5089cf010c10c2082204104708207e0341040682000d04801609202c12c05,0x201a22c0384581a08b03a11608622c1104582388b04b11577c1d2efc3a5e00746770e9f4e1d3ea03a7fd0750140e8cf01d19e43a33d074bc10e9f8a1d3f183a8008750460e978410b6642173b842d9a085e0210bc08217ef04300808601a10c0382181a04303a08608610c1102182384304b08607e03c1040782000f04801e09203c12c07,0x209023c1244782588f04811a09223412c46] a61_9 (by decide +kernel)
theorem a61_15 : Prefix d51 d61 t3 15 := pushBatch [0x41204f82489f04b13e0902741244e82589d04813609226c12c4d82589904512e09425c12c4b80b09502112a08c253e9c427d4084ffa10a02820c1184982308afc50fdf8c1fc0043f82409504912a0962540344280708503410a07420c12c4982588b0430fe0881fc11c3f8240910491220962440342680704d03409a08612c1102582384b04b09207e0541040a82001504802609204c12c09,0x103814a08e294128528258a504714609628c12c507fd08f01411e06823c0e847,0x3de0517bc8a303a14609028c124518258a30480a209214412c28] a61_12 (by decide +kernel)
theorem a61_19 : Prefix d51 d61 t3 19 := pushBatch [0x1dea2daef05a77a8b4fdc16e0682dc12c5b7c90b503416a0682caef45a7ee0b504a16a0962d412c598250b104b161cec2abfe8567fd0ae676151ff42a4118578230ad04615600a2a4118547ee0ab03415a0682bbe485481a0a904b15e0962b412c558250a904b151fb829c12c53,0x6e88b8fd41720422e41185c8060b90361720922e412c5c,0x0,0x3e40657c88cb00219609032c124658258cb04b191f2031be44638010c704818e09231c12c638240c504918a096314120618248c304b185f202fbe445f8010bf04b1820902fc1245f8258bef90179f222f40085e7be0aef9d15dfd02bbaec5775e0aeebd15e0902f41245e8258bd0451760942ec12c5d] a61_15 (by decide +kernel)
theorem a61_23 : Prefix d51 d61 t3 23 := pushBatch [0x412c6633a8b8eba1720942e412c5c,0x1fa8334118666fe0b8dfd171bfe2e38005c,0x8258f104a1de0963bc12c768258eb04b1d209439c12c738258e504b1c609438412c708230df0461b9fa831c0146d8230db04618a08c3641186b8230d504b1be0963740d8638250db04b1b609631412c6c8258d704b1aa09434c12c697f78b500c16a06c2cc120588248b104a1a209634412c67,0x8060f30361e60923cc12c79] a61_19 (by decide +kernel)
theorem a61_29 : Prefix d51 d61 t3 29 := pushBatch [0x10481fa0923f412c7e8240fb0491f60963ebfbc748060e90361d2090394124728258e50161f20423e41187c7ea0c86721b8ce63739d46e75c8d8f181b1f5e3640587b8108f70461ee0903e41247c8258f9036190ce8372eec6e6cc0dcf7c1b1f3a363fa06c8240f70491ee0963dbfbc5b8060b703616e01a2cc0385981a0b30451ea0943d412c7a,0x8250ff04b1fe0943cc12c79,0x7f78ff00c1fe0903fc1247f,0x104a22609644c1288882591104b21e09443412c8682510b04b21600a4241188482310700520a08c4141188182510904b21209641c1288282590504b20609440412c80,0x0,0x0] a61_23 (by decide +kernel)
theorem a61_37 : Prefix d51 d61 t3 37 := pushBatch [0x3fd88e81d11cff62320744641288e82591d04b23609446412c8c80291704622e0284541188a82511704b22e07445412c8a337900bba200ce04019c480,0x81311f03223e09647c0fc15,0x1e303fbebc7f7ce8fefe81fdf943fbff07f,0x7a4920f7a24204c483dec907ce1210322420904841249082592103f05e0820bc10017,0x0,0x1d723cbc60797be0f2f9d1e5f6e3cbf2879,0x0,0x0] a61_29 (by decide +kernel)
theorem a61_39 : Prefix d51 d61 t3 39 := pushBatch [0x204c4940989181912503224609649412c91,0x411c93825926e9a119e70232f440e] a61_37 (by decide +kernel)
theorem a61_40 : Prefix d51 d61 t3 40 := pushBatch [0x20964d3630996c6932fec265b244cbbc899809132bb3261b264c3bcc98739132f6f2660524caedc986ca930ef42617704c3658987e0130e7325e08a4cc12899825932bb9261b2e4c3d64987d1130fbc2620604c39d0978241310492620964c3f849782592f04525a0944b412c966c612ad8d255fd84aaebc946c7128e702517604a363c94738928bb10b57644a3640947f6128d910b5fd816b6489577912b0122557664a364c9477992866e2517684a3650945da85adcc251d204a4048945db05b0120b5ce44abdbc9581492abb7251b2a4a3bd0945dc128d96251f804a39cc2d7d3128fc12520524a3f802d81485b0452560944ac12c955dc928d97251eb24a3e88947de129030251ce816c1209482492904b251fc216c12c2d] a61_39 (by decide +kernel)
theorem a61_43 : Prefix d51 d61 t3 43 := pushBatch [0x1e244ebc4c9d7cb93b0292760864ec1109d82393b04b27607e4e41049c8201390482720924e412c9c82193704426e08e4dc12c9b748878f040f1d241e3a4c3c74a078e950f1d2c1e3a5c3c782876f370ede0c1dba603b7ad876f5c0edeba1dbd783b,0x82593cbad11975c233ce046,0x308ca37e0146fbf28e06051c11ca382594704b28a09650bc0ca0809140f97282052503f009c82394104b2820604e412c9c5d593ef0327dde44fc0489f748880f04101d241fba4c3f74a080e95101d2c1fba5c3f5d613ef9727dede4fc0a49f782880f37101e0c1fba603f7cc880f77101f341fc0703f81c13f04727e0944fc12c9f7ad880f5c101eba1fbd783f81288102310204e1fc1083f] a61_40 (by decide +kernel)
theorem a61_47 : Prefix d51 d61 t3 47 := pushBatch [0x207e514104a282014504828a09251412ca2612148c25291e06524048a4789148f13291f2e5240a4a482194904429208e52412ca4748882f04105d2420ba4c4174a082e95105d2c20ba5c41782882f37105e0c20ba60417cc882f77105f3420c070417ad882f5c105eba20bd784181288302310604e20c10841,0x1f4c52bf04a581494b04829609252c12ca580913cdcc24dd2049c04893,0x4088a681c94d04229a090534124a682594c66d03d75207aea80f,0x3f48a87e995101c2a1f4c543f04a88149510222a2072544108a88241510492a2096544114a782514f04b29d83c53307ca661014cc2129984453372ca6] a61_43 (by decide +kernel)
theorem a61_53 : Prefix d51 d61 t3 53 := pushBatch [0x780952f022a5fbc54c020a98219530442a608e54c12ca9,0xcce3319a0663348cc66a198cd63319b066,0x8241650492ca096594120b182496304b2c6090584124b082596104b2be08a574128ae82595d0482b609256c12cad82595904b2a609055c124ab825956dc51f1b8c3e3a3c7c6e38cadc8195b9232b074647a18def441bdf3037bd146278a8c4f1618a00e36400c6c8140d90482aa09255412caa,0x81c1670472ce09459c12cb3,0x370cb56e216b0082d60905ac124b582596adc32d1b885a4020b48241690492d20965a19848a331114663228cc84519948a33311500720600640c0a081,0x0] a61_47 (by decide +kernel)
theorem a61_60 : Prefix d51 d61 t3 60 := pushBatch [0x20525d3dbcb981497304b2ea0945cc12cb982597104b2de0945b412cb632c1686592d0cb445ae988b32d908ba7210cb84219748432f104ba8208cbe41198082,0x6e1176fe12ee0425dc118bb82314f0392ee0845dc124bb82597704b29df3228409450,0x202c5e4084bc8231790482f20925e412cbc,0x0,0x1e8259bd08b38129670232cdff03cbfe479,0x1f4c5ebf04bd81497b0482f60925ec12cbd81797102e2e205a5c193cb732816e6512dcca441994c8332a10665520ccac41995c83,0x3260fe64d1fcc9c3fae947f] a61_53 (by decide +kernel)
theorem a61_67 : Prefix d51 d61 t3 67 := pushBatch [0x0,0x208c5fc014be82317d04b2fe0945f412cbe,0x324124649248c9448992c91,0xf082fcc8c5f191cbe,0x412cc0,0x8231826382e4c725cae84b95d117263a2f5c545ec12cc131d97263c2e57465cae90b931e97ae2f2f4c7c4718fc8e32011c641238c8444990c8932211864523200e46400c8c,0xc645f18ccbe31a17c6352f8c6c4898dc91] a61_60 (by decide +kernel)
theorem a61 : Expands d51 d61 t3 := pushBatch [0x1a5c60b4bcc169818261e2e8c3e5d1880ba5d0974ba22e8c425d1888ba3119746242e8c4a5d1898ba313974d37305a7060b4e4c13141746292e8c545d2e8cba5d217462b2e8c585d18b4ba31717462f2e8c605d18c4ba,0x208c60412cc0,0x30d17e61b2fcc3849187492,0x0] a61_67 (by decide +kernel)
theorem k61 : Cert 6 1 d61 := advance (by decide) rfl rfl rfl (by decide) k51 c3 a61
theorem a61e_1 : Prefix d50 d61 t4 1 := pushBatch [0x2bd14257b284af85095f4a12bf14257f284b00509604a12c1142583284b08509614a12c3142587284b10509624962c512c58b284b184b1634962c714258f284b20509644962c912c593284b284b1654962cb142597284b30509664a12cd14259b284b38509674962cf12c59f284b404b1684962d11425a3284b48509694962d312c5a7284b504b16a4962d51425ab284b585096b4a12d71425af284b605096c4962d912c5b3284b684b16d4962db1425b7284b705096e4962dd12c5bb284b784b16f4962df1425bf284b80509704962e112c5c3284b884b1714962e31425c7258b904b1724962e512c5cb284b984b1734962e712c5cf258ba0509744a12e91425d3258ba84b1754a12eb12c5d7258bb0509764962ed12c5db258bb84b1774a12ef12c5df258bc04b1784962f11425e3284bc8509794a12f31425e7284bd05097a4962f512c5eb284bd84b17b4962f71425ef284be05097c4962f912c5f3284be84b17d4962fb1425f7284bf05097e4962fd12c5fb284bf84b17f4962ff1425ff258c004b18049630112c603284c084b18149630312c607258c10509824a130514260b258c184b1834a130712c60f258c205098449630912c613258c284b1854a130b12c617258c304b186496] (beforeZero _ _ _) (by decide +kernel)
theorem a61e_5 : Prefix d50 d61 t4 5 := pushBatch [0x0,0x0,0x0,0x0] a61e_1 (by decide +kernel)
theorem a61e_6 : Prefix d50 d61 t4 6 := pushBatch [0x2e80c47f818904531209462412cc428598650c30ca1a619438c328798651030ca2261bdb4c37b718701030ca2461944cc328a18651530ca2c61945cc328c186fff30e03461c0f8c328c98651a30ca36619470c328e98651e30ca3e61b628c36c5986fcc30ca400e94841d29103a523074a480e94941d29303a527074a500e94a41d7d9986fb430df6a61bed8c381f98704130e08061c120c382498704b30ca540e94ac1d29603a52d074a5c0e94bc1d29803a531074a640e94cc1d7d9984fb4309f6a613ed8c281f98504130a080614120c282498504b308a682614d44c29b098537130a702614e44c29d09853b130a782614f44c29f09853f130a802615044c2a1098543130a882615144c2a3098547130a902615244c2a509854b130a982615344c2a709854f130aa02615444c2a9034553068aa80d15541a2ab034557130ab02615644c2ad09855b130ab82615744c2af09855f130ac02615841a2b1034563068ac80d15941a2b3024567048ad00915a4122b502456b048ad80915b4122b702456f048ae00915c4122b9024573048ae80915d4122bb024577048af00915e412] a61e_5 (by decide +kernel)
theorem a61e_18 : Prefix d50 d61 t4 18 := pushBatch [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0] a61e_6 (by decide +kernel)
theorem a61e_30 : Prefix d50 d61 t4 30 := pushBatch [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0] a61e_18 (by decide +kernel)
theorem a61e_42 : Prefix d50 d61 t4 42 := pushBatch [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0] a61e_30 (by decide +kernel)
theorem a61e : Expands d50 d61 t4 := pushBatch [0x0] a61e_42 (by decide +kernel)
theorem a62_2 : Prefix d52 d62 t3 2 := pushBatch [0x609004ea400a0360140c40280d80303100604201411802609800f9600209201412c0280d80103100209200c12c017f480103b00209200412c00,0x70d806fdb00dc3a01c0800381a80704b00d828013e780260a804ff7009c260140980260b004f82009b940140440279300503200982e00bca00160c00302a005e0000c10801] (beforeZero _ _ _) (by decide +kernel)
theorem a62_4 : Prefix d52 d62 t3 4 := pushBatch [0x412c125cf022f3504605408c1141182502304b04608a08412810825820fc403dfbe07c0a80f82401f04903e09607ae780e79a81d02a039f8806bf7c0d81501b04503a09407412c0e82401b04903609606ae7c0c802819046031b8205ba380b7f381701602e04205c1180b80b01502102a08c053f9c09823012dc1021d1c043f9c087f380f0160220420441180882300f04503209406412c0c7e2016fdf02e05405c1200b82481704b02e0900541240a82581502a02609604bf10087ef81102a02205403c1200882481104b02209603c1140682500d04b01a09002c1240582580b04501209402412c04,0x82583104a05e0960bc12c1682302b0460520960ac12c1482502704b04e09400412c00] a62_2 (by decide +kernel)
theorem a62_6 : Prefix d52 d62 t3 6 := pushBatch [0x81d83704b06e0940d412c1a7d6833046065f2c0b40ec19825833031059fac09bfa41382402704904e09400c12c01,0x412c2982285104a0a20961441142782504f04b09dde2133dcc2681884d00b09603612c0c42580584901b09206212142020284840e6f081b100fb6241f73783eef1081ee61040c42080583f01b07e0620fc1142682504d04b09a09012c1242582584b04809209212412c2482404704908e09611c12c22825842d88079b120f39bc1e60881300b07a0360f40c41e7cb01250a0818681040442078803ef1107e0220fbc401e78883d011079b8004bc401d78883b011075fb003c1142082504104b0820900fc1241f82583f04807a0920f412c1e81d8130480760920ec12c1d81500f0450720940e412c1c] a62_4 (by decide +kernel)
theorem a62_12 : Prefix d52 d62 t3 12 := pushBatch [0x1b760cb6f0196de83300b0660360cc0c4196df032dbf065f060cb6f8146df828f830520900cc124198258330480520920a412c14,0x1faa1540ec2a82505504b0aa0620dbe5818765032f830660160bc06c1781d82b04b05609401412c02,0x81d85b04b0b609616412c2b,0x81d85d04b0b9ee616c0c42d,0x14182d28385aea90b5e9016c1202b,0x1f3c173fdc2e7c105d0110ba0901641242c] a62_6 (by decide +kernel)
theorem a62_14 : Prefix d52 d62 t3 14 := pushBatch [0xfb20f20541e2e643b77807704b0f1b621dc0003b82507704b0ee0961d3ec839282070b9d0e1cdc1c3ec8387d906f02a0e57321c3bc03879a87102a0e20541bc12c396d88710000e20941c412c3882586f0460d97341ab9b4355cd86afe70d57381a40143582306aea50d208c1a2e68337368665050c9cda192e6c337f3866b9c0c9fce19401433823066ea50ca08c19412c3673706afb20d5e6a1ac0a83577806904a0d60961ac00034825868e6e0cdf6419ae74327d9064f350ce05419bbc03281506504a0ce09619c0003282586504b0c60961839b82f7d905ef350be05417bbc00582505f04b0be00002c12c05,0x7ef87d02a0fa0921f412c3e74707afe70f60421ec1183d7ef87b02a0f60921ec12c3d7c2026f8504e08809c11c13] a62_12 (by decide +kernel)
theorem a62_17 : Prefix d52 d62 t3 17 := pushBatch [0x412c528228a304a14609628c114508250a104b14209027c1244f82589eef1139ee62740c44e80589b01b13606226c02c4c80d89903113206225bbc4477b988f03111e01623406c4681888cef1105ee620c0c44182289d04a13a0962741204d82489b04b1360902641244c82589904b12e0902541244a82589504b12609624402c4580d88b03111606222402c3280d8650310ca08a23c1284782588f04811a09223412c4682408b04911609622c12c4482408704910e09621c12c4282288304a10609620c1203282486504b0ca08a20412840825880f58075f080ebe141d82407f0490fe0961fc12c07,0xf81154a061ebe043d7c08a904b1560962a4128538258a704a0f60961ebe1414,0x8240b10491620962c412c578258acfc4151fbe2a40a854] a62_14 (by decide +kernel)
theorem a62_23 : Prefix d52 d62 t3 23 := pushBatch [0x7e20b2fdf1660542cc120598248b304b165fce2bc118577e20aafdf1560542ac120558248ab04b155eb00abe10157c282b0430560880ac11c15,0x1046165fce2c14085575307aea70f60962cc0a8586680aaf240f5e4a1ec1283e82587cf5805df080bc11c16,0x1eb00c3e10187c28310430620880c411c18,0x8258b904b16e0942d412c5a,0x1f5a2d41185a81d8b504b16a06a1640bc2b,0x1f5a2e40045b81d8b904716e05e16c0b82d] a62_17 (by decide +kernel)
theorem a62_26 : Prefix d52 d62 t3 26 := pushBatch [0x7f80c104518209430412c6081f8bf04117e0802fc1205f8248bf04b17c9cc2f139c5e2740bc4e91789d42f13ac5e2760bc4ed1789dc2f36205e6c48bce6f1799042f320c5e6420bd00b17a0362f40c45e2778bc4f01789e22f32345e6470bcf9e1789e42493cc4927a0924f51249ec2493dc4927c0924f91249f42f2e5c5e5cc0bcf10179e222f40445e27d8924fc1249fa2493f8497af892f60125ec224bf604981f8bd04117a0802f41205e8248bd04b1789fe24940049736892501125d9624bb304976689302a12607e2ec1045d8200bb0481760922ec12c5d82184304408608e10c12c21,0x104818609230c12c616070b0c0f1618202c3a98587538b0def161b802bc0ec57,0x1b762e36f05c6de8b900b1720362e40c45c] a62_23 (by decide +kernel)
theorem a62 : Expands d52 d62 t3 := pushBatch [0x13945c70c0b8e19169c342d40b42e,0x4de18c9be319380637d78c6c7818e04c319384635cb0c64e218dfd031b1f4638190c64e318dc38319390637fe0c6fe918e09631c12c62,0xfd419e08c33ae546626e0c6b9518e06c33c12c676f70cc4dd18dbdc31c0d8668258cd04a19609632c12c647d70c703618e09431c12c63,0x136c696408d30361a609634c12c68,0x41186b8258d704b1a981a34bff069,0x104b1b09a0339344672690ce4d319c9a83393546726b0ce4d719c9b033b838677078cee1019c9b233ae586726d0cefb719df9433bff067] a62_26 (by decide +kernel)
theorem k62 : Cert 6 2 d62 := advance (by decide) rfl rfl rfl (by decide) k52 c3 a62
theorem a62e_1 : Prefix d51 d62 t4 1 := pushBatch [0x2380c44711888e43111cc6223a0c44751899d23133a86223b0c44771888f03111e46223d0c447b189c723138e86223e06247d0c48fc1891fc312400624810c490418920c312420624850c490c18921c312440624890c491418922c3124606248d0c59f018b3e43124706248f0c4920189244312490624930c49281892543124b0624970c59fe18b4003124c0624990c493418926c3124e06249d0c493c18927c312500624a10c494418928c312520624a50c494c18929c312540624a90c5c7618b8f0312550624ab0c49581892b4312570624af0c49601892c4312590624b30c5a0e18b4203125a0624b50c496c1892dc3125c0624b90c49741892ec3125e0624bd0c497c1892fc312600624c10c498418930c312620624c50c5dc618bb90312630624c70c4990189324312650624cb0c4998189334312670624cf0c5a1418b42c31] (beforeZero _ _ _) (by decide +kernel)
theorem a62e_5 : Prefix d51 d62 t4 5 := pushBatch [0x0,0x0,0x0,0x0] a62e_1 (by decide +kernel)
theorem a62e_7 : Prefix d51 d62 t4 7 := pushBatch [0x412c7122b8e04581c08b2383e8c7022d0e0c261c1fec3840e87022d8e045c1c184e383f8c7022e8c845e1908be321180642308c8462191fe0384114708250e104b1c1c663238d06471a8c8e36191c6e3238e0642318deb9f1be00a37c1186f2320dc4651b88cc372e246e5c50dce791b88ce3711a06e2348dcb8b1b97183740506e2350dc46b1b88d83711b46e2370dcbce1b971a212e38425c7884b90109be83737d46e6fb0dd0161ba0423741186e67d884cfc1099fa2133f8427f80df0451be09437c12c6f5e40dcbc91b97943736746e6cf0dcfa31b9d66373d186e7a38dcf781b9ef23740e86e5e58dcd9f1b9b40372f306e5e68dcfe31b9722212e48425c9884b9410a07e3741046e8200dd0481ba09237412c6e681884d04109a0a213418422378dae721b5ede36c0a46d7f80db0451b609436c12c6d,0x0] a62e_5 (by decide +kernel)
theorem a62e_9 : Prefix d51 d62 t4 9 := pushBatch [0x0,0x412c7c5c40f6e6b1edcd83dc0c07b7f80f70451ee0943dc12c7b7f80f50451ea0943d412c7a77b8f2ef81e5df23cbe88797de0f30301e607e3cc104798200f30481e60923cc12c797f80f10451e20943c412c787f80ef0451de0943bc12c7777b8ecef81d9df23b3e88767de0ed0301da07e3b4104768200ed0481da0923b412c7681f8eb0411d60803ac120758248eb04b1d487a2590f84b21f89644012d71a25ae384b5c7896b9012c8821b91083722186e4440dc88a1b9118375c40e8e6b1d1cd83a40c07422381a4480348920691280d22581a44c035dee39bbe07377c8e6fa21cdf7839c0c0735c880eb9201d72603ae50077f80e90451d20943a412c7422681a44e03489e0691400d22881a45203607e39c104738200e70481ce09239c12c7322980e45401c8aa039158077f80e50451ca09439412c72] a62e_7 (by decide +kernel)
theorem a62e_21 : Prefix d51 d62 t4 21 := pushBatch [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0] a62e_9 (by decide +kernel)
theorem a62e_33 : Prefix d51 d62 t4 33 := pushBatch [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0] a62e_21 (by decide +kernel)
theorem a62e_39 : Prefix d51 d62 t4 39 := pushBatch [0x0,0x0,0x0,0x0,0x0,0x0] a62e_33 (by decide +kernel)
theorem a62e_40 : Prefix d51 d62 t4 40 := pushBatch [0x7f6103012205700402e0480779901029205704402e0c8077a100b8420170a403f008020b8fe4181fdce63fc12c815c3100b87201eb24039ac807361010302008323f90687f73a0ff04520209440412c8060e0fedc21fdfc23fc1207f8248ff04b1fd9d636106c627f60fc41c1f483a3eb9c07d20f0fa41f1f5ce23e908024210848422091b183eb6347d7f60fa423090848121094242130484270908501233e8218090fcb801f57023ebbcc7d2148fa42a1f5b283e90ac2421604842d091b243ebbc87d8090fa42e09085e1210c024680848d02091c761238f0218148fcb821f57063ebbd07d5c20fab851f5f803e90c424219048433091ce43ebdbc7d8148fa43409086a1210d82476f848ee0091dc2123b88218258fcb861f570e3ebd647d7358fae6c1f60603e90dc2421c04843909208a3ec1287d8258fa43a0908761210f024724048e49091c9412392c21] a62e_39 (by decide +kernel)
theorem a62e_52 : Prefix d51 d62 t4 52 := pushBatch [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0] a62e_40 (by decide +kernel)
theorem a62e_64 : Prefix d51 d62 t4 64 := pushBatch [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0] a62e_52 (by decide +kernel)
theorem a62e : Expands d51 d62 t4 := pushBatch [0x0,0x0,0x0,0x0,0x0,0x0,0x0] a62e_64 (by decide +kernel)
theorem a70_2 : Prefix d60 d70 t3 2 := pushBatch [0x207203c1080782480f04b01ddfc033f0c0679b00d01701882801bd2c037e1806efe009f8601405c0379b005017009ee4033fc40680e80d03d019b0c02b61c057e480aff2015e14009054037bf006ff100dee4013fc40281e80701d00a07a013fc80181c80d04201a09203412c0620b00af7101607802c0f80580b802f0001606a02c1080582580b04b01202e0040f40181e800f0000e06a01c1080381c80504200a09601c1240282580503e00609600c12c00,0x10340a20701440f0288200510440a209014fb002a076053c000a81a81504202a09605104c09671812ddd025fb204c0280981e812c0c025f3e04bc3c0981201303b02609604c12c08] (beforeZero _ _ _) (by decide +kernel)
theorem a70_3 : Prefix d60 d70 t3 3 := pushBatch [0x2df81b7b603703706e0900e41241c82583900406a0300d40dc1a82283704a06e0960dc1201a82483504b06a0900cc1241982583300405a0300b40dc1680203101806206e0c2dfc1380202f01805e06e0bba88128240310490620960c41201782482f04b05e0900b41241682582cfc904dfe40940101480c0290370520960ac0dc138240290490520960a412c1382582500404603008c0dc1181b81f03704209008c1241182582304b04209607c1140e82501d04b03a00806c0600d81b81b04803609206c12c0d82581904502e09405c12c0b] a70_2 (by decide +kernel)
theorem a70_5 : Prefix d60 d70 t3 5 := pushBatch [0x10060a20841441282882585100609e08413c1082682504f04b09e0961340182582104b04a09609612c12824825848f0b085e7c10c1082382584704208a0961141282182584304a0820961041081f82583f04a07a0960f412c1d,0x41283e82587d04b0f607c1e3fec3b81f076ffb0de07c1bbfec3681f06d04b0f20941dc12c3b82587504b0e60961c3fec3581f06b03e0d20941bc12c3782506d04b0da0941ac12c3582586904b0ce09419412c3281f06303e0c207c17bfec2d81f05b03e0b209618c12c3082585f04b0ba09416c12c2d82585904b0ae09415412c2a7fd85303e0a609414c12c29] a70_3 (by decide +kernel)
theorem a70_12 : Prefix d60 d70 t3 12 := pushBatch [0x81c88304210609220c12c4180988103c1020342040f84081c88104210209220412c4081c87f0420fe0921fc12c3f,0x0,0x203884b7c1096fa2141144282508504b10881011102422205044f0b089e7c113fc82220584440c089bd61140241f80e83f03d07dffe1140682281f04504807e0920fc12c1f,0x0,0x104a11609622c12c446f4081017101fdc2040f44082508704b10e0941fc12c3f,0x209223412c46,0x104b125f602440ec4882109104b121bda23c12c47] a70_5 (by decide +kernel)
theorem a70_18 : Prefix d60 d70 t3 18 := pushBatch [0x82509704b12e09425412c4a,0x412c4d6db898fb0131faa2640ec4c80309904213209426412c4c,0x0,0x0,0x1d4625412c4b,0x104b155b0a2a39a8547b58a901f15203e2936144e73509cf6b13a03e273fb85481e8a8fd914c80a2810185081e8a6d841456f6283610507d48a0fd9141f5227bf644f7f70a103d141fdc27c0f44f8250a904b15204829b614507350a104b14e03e28bdac5080f8a104b14a04828c12c517f709d03d139f7c284090507df09f02413e09428412c5082509f04b13e09427412c4e] a70_12 (by decide +kernel)
theorem a70_23 : Prefix d60 d70 t3 23 := pushBatch [0x412c56,0x20842d412c5a8210b304b1660842c412c587f88af03d15e0842bc12c57,0x0,0x0,0x0] a70_18 (by decide +kernel)
theorem a70_24 : Prefix d60 d70 t3 24 := pushBatch [0x7d50c1006182084304114608250c104b181cd02fb9a45f7c98bef6d17dedc2fc0405f7f28bf01317e0782fbffc5f80d0bf03e17c8062f90105f7018bed8a17db162fbf305f8110bf03917e0842fc1205f8248bf04b17e0442f40e45e8210bd04817a0922f412c5e7b68baf6e1760202ebffc5d80d0bb03e175b142eb62c5d7e60bb0481760922ec12c5d8228b904a1720962e40885b81c8b704216e0902dc1245b8258b704500209400412c00] a70_23 (by decide +kernel)
theorem a70_25 : Prefix d60 d70 t3 25 := pushBatch [0x7d98cafb4195f6a32bed86581f8cb04119608032c120658248cb04b1956d030ada4615b50c2b6b1856d830adb4615b70c2b6f1856e030adc4611fa8c83f61907ee320fe0641fc8c83fa1907f6320ff0641fe8c8e67191e98323d34647bf0c8f4e191e9e323d40647e38c8fc819201e3240f4641ff0c63ff18c800319004632010c6b721856e630add0615ba8c2b761856ee30ade0615bc8c2b7a185e3230c0b0648158c903519205e3240b8648168c904319208832411c648258c8c0718d81031b024637c98c701018e04a31c08c638138c704218e09631c12c627438c2e88185d1230ba28617458c2e8c185eac30bd5c617d88c2ffe18605830c0ac6181a8c302f18605c30c0b4618218c304418608e30c12c61] a70_24 (by decide +kernel)
theorem a70_27 : Prefix d60 d70 t3 27 := pushBatch [0x81f8d90411b20803641206c8248d904b1b207e35c1046b8200d70481ae09235c12c6b8218d50441aa08e35412c6a7ab0d2f571a5f6234bff8698218d30441a608e34c12c6981f8d10411a2080344120688248d104b1a207e33c104678200cf04819e09233c12c678218cd04419a08e33412c667438bae88175d122eba285d7458bae8c1760582ec0ac5d81a8bb02f17605c2ec0b45d,0x3ea86e8030dd0421ba08a3741286e8258dd0451b609436c12c6d] a70_25 (by decide +kernel)
theorem a70_28 : Prefix d60 d70 t3 28 := pushBatch [0x1afa3a35f8746bf8e8e651d1ccc3a3e3c741f80e03f11c07e4380fcc701fa0e0d801c16ca392d98725b38e4d801c9b02393608726c18e4f8f1ca0863ac110758238eb04b1d5afa3835f8706bf8e0e651c1ccc383e3c7081f8e90411d20803a4120748248e904b1d208639c110738238e704b1cd6ca37ad986f5b38ded801bd7fe393000727430e50101ca02038c10c728220e50471ca09639412c716c08ded821bdb0637be3c6f6208e0c421c1886383cec7079e0e0ffe1c1eac37bd5c6f7d88deffe1be07e384104708200e10481c209238412c708218df0441be08e37c12c6f] a70_27 (by decide +kernel)
theorem a70_31 : Prefix d60 d70 t3 31 := pushBatch [0x3ea87a8030f50421ea08a3d41287a8258f50221e60723cc108798240f30491e60963c8fb8781f78f0c4e1e1e763c3cf0787ff0f10221e20723c4108788240f10491e20963c4114778250ef04b1de0443b40e4768210ed0481da0923b412c76,0x10271ee0843dc12c7b,0x412c7c] a70_28 (by decide +kernel)
theorem a70_32 : Prefix d60 d70 t3 32 := pushBatch [0x6d2908da6211b4e4236a0846d4908fa5211cfe41ba008377e906fa520e07e4241048482010904821209242412c8482190704420e08e41c12c836d28fcda61f9b4e3f36a07e6d48fcfa51f87d6090fb0121f6824b64049cfe413a008277e904fa5209cfe40ba008177e902fa5205f4a40410c8282210504720a09641410c8182210304720609640c12c808218ff0441fe08e3fc12c7f81f8fd0411fa0803f41207e8248fd04b1f9fa0093f441280a82501e04a07e3ec1047d8200fb0481f60923ec12c7d731020e63041cc80840dc10] a70_31 (by decide +kernel)
theorem a70_34 : Prefix d60 d70 t3 34 := pushBatch [0x41208c82491904b23209045c1248b82591704b22a08a44c1288982591304822209244412c881f5048b620916c61241208782490f04b21db684336d4866db10d04821a09243412c8682410b04921609642aff821742042e850860581040ac2081a84102f07e05c0fc0b41f,0x740922e82245d0648bef4917f312301e24607e48c1049182012304824609248c12c917e8120fd124202a4840789082192104424208e48412c907e811efd123e02a47c0788f82191f04423e08e47c12c8f82191d04423a08e47412c8e74091ae82235d0646bef48d7f311b01e23607e46c1048d82011b04823609246c12c8d] a70_32 (by decide +kernel)
theorem a70_37 : Prefix d60 d70 t3 37 := pushBatch [0x82412b0492560964ac1149482512904b25209049c1249382592704824a09249412c92,0x0,0x7944d0f2c9a6bc1343cc26879a4d35e89a5ae9323ce25879e4b35e8961e802e3d105c7a40b8f4c961ea12cd782587aa0b8f58171eb82e3d82607b24c2d74981ed1303db2616bc4c35e0976bc930e61261f584c35e8975fe8fefbd269fcc4d40789a5af13304826a0924d412c9a7d613304b2647b80b8f74171ef02e3df0487c00b8f84171f102eb6404a0904c412498825930ec21fe03c4bc12c976bd92cd7c25a03c4b0f8c171f202e3e505d6be0bad80175b082e3e604a08a4b41289682592c3e705c7d00b8fa41773102ee6305dcc80bba8812] a70_34 (by decide +kernel)
theorem a70_40 : Prefix d60 d70 t3 40 := pushBatch [0x10482a609254c12ca982295104a2a2096544120a782494f04b29e090534124a682594d04829609252c12ca582294904a292096524120a382494704b28e090514124a28259443c523e09050c124a182594304b2820904fc1249f82593f04827a0924f412c9e7e1920b580b16b2162d682c82413b0492760964ebfc48e82293904a2720964e0f18341e38683c80d208a4dc1289b825936b5b0bd6b8178f242f,0x10382b608e56c128ad82595b0382b208e564128ac8259590382ae08e55c128ab82595704b2aa08e49c12c93,0x35ecb16be16301e2c608a58c128b1825962fbd2c1fcc584078b08241610492c2096584120af82495f04b2bdf7a573f98ae80f15d0482ba09257412cae] a70_37 (by decide +kernel)
theorem a70_46 : Prefix d60 d70 t3 46 := pushBatch [0x40e0b382396704a2ce09659c12cb2,0x0,0x4128b682596d04b2d60945a412cb4,0x0,0x82298104a302096603ffcbf80d17f03e2fdffe5f4068be81f17cfff2f60345ec0f8bd82417f0492fe0965fc120be82497d04b2fa0905ec124bd82597b0482f20925e412cbc7ff97701a2ee07c5dc0f8ba7ff97301a2e607c5cc120bb82497704b2ee0965d4120b982497304b2e608a5c4128b88259710452de0945bc12cb7,0x80318304230609460c12cc1] a70_40 (by decide +kernel)
theorem a70_53 : Prefix d60 d70 t3 53 := pushBatch [0x104a32209664412cc782598d04a31609662c128c482598904a30e09661c12cc2,0x209264c12cc9,0x3f94cc80999903c331ffe664068cc81f199022332072664108cc824199049332096664088cb81c99704232e09065c124cb82599704532a09465412cca,0x40e0cd82399b04a336096668f104b,0x82299f04a33e09667c120ce82499d04b338782610f08c21e1984c0130980461300cc2,0x412cd0,0x81c9a304234609268c12cd1] a70_46 (by decide +kernel)
theorem a70_58 : Prefix d60 d70 t3 58 := pushBatch [0x104a34e09669c12cd2,0x20926a412cd4,0x0,0x104b38609270412ce08099bf03c37e0266ec0f0dd8249bf04b37e0926f412cde8249bb04b3760266e40f0dc8249b904b3720966dc04cda81e1b503c3620786cc0f0d68249b504b36a0966cc12cd88259af04b35a0926ac12cd5,0x103339e09476412cec8259d704b3aa09474c12ce98259d104b39e096733fb4e58199cafed38a066714128e58259cb04b39209471c12ce38251c504b389df86b4114d6] a70_53 (by decide +kernel)
theorem a70_62 : Prefix d60 d70 t3 62 := pushBatch [0x2090784124f08259e0fe53be02677c0f0ef8241df0493be09677bf94ee8099dd03c3ba090774124ee8259dd04b3b5df86dbfb4db8199b704535e0946bc12cd7,0x7d21e6fcf3ce06679c120f58249eb04b3d608a7a4128f48259e90483ce09279c12cf37d21e4fcf3ca066794120f28249e504b3ca09678bf94e48099c903c391df86c3fb4d88199b10453620946c412cd8,0x36c8f773f1eefdd3de0907bc124f78259ef04b3d96ae6cbe38d97ee9b30453660946cc12cd9,0x8251f304b3e60947c412cf8] a70_58 (by decide +kernel)
theorem a70_63 : Prefix d60 d70 t3 63 := pushBatch [0x6bb9faeef3f076a7f0ed8fe7779f63b73e96a87d0ee0fe6bb1f8d773f9fae7e8ee4fe7eb9fcb533e87747d35d8fb1dd9f4b553e87787d0ef4fa5aa1fcb553fa0667e3df4fe81e1fb03c3f96ac7d3bbcfa8079fd04b3fa0967ec12cfc1df1f4d763ea0667d8efcfa6bb9f4f8e3e9fba7d3fb4fa8199f504b3ec7807d3f5cfa7fa9f503c3ea0947d412cfa] a70_62 (by decide +kernel)
theorem a70_65 : Prefix d60 d70 t3 65 := pushBatch [0xd74411aea823981041d9a0a3b441569c82b5d1056baa0ae604156a282ad49057b520ab4e405ddc823da504805208f6a405ddc82bda50580520af6a40d69e802d41007b5200fa4415f9e82c0cd0573020304841609282c12d05819a0704841209282412d04819a0304b40e09681402901825a02b513fd6a47fbda8ff77e200fed402066803e90ff7e79ff0333fe08a80412900825a010483fe0927fc12cff,0x104b44de688940651279a22301944603288412912825a2504a44609688c12d1080ca1f019436032873cd10a80ca14b4b2f5e688640650c80ca1701941c760278ec44f825a1f04b43a09686c1290c825a1904b42e09485412d0a1d917b01942609684c12d08825a0eb4c13d69a27c12d06] a70_63 (by decide +kernel)
theorem a70_69 : Prefix d60 d70 t3 69 := pushBatch [0x1f9e8ac0cd15824a3104b4620928bc12d17824a2d04b45a0928ac12d157e7a290334520928a412d14,0x209092412524825a4904848e09291c12d235a2220b4544168c88412122824a4504b48968e5ead20bd5a497a3ad43875c872d290e824243049486096908ebcba82424104948209690412d1f82423d04947a0968f41211d824a3b04b4760968e41211b824a3704b46e08a8d41291a825a350454660948cc12d19,0x412d277faa4d03c499fea8ac0f11582524d04b49a0948ac12d157faa4b03c49609492c12d25,0x3e91267e7a4d04b4a5fea8c40f11882424d04949a0948b412d167f6a510334a209494412d28] a70_65 (by decide +kernel)
theorem a70_77 : Prefix d60 d70 t3 77 := pushBatch [0x412d2a,0x0,0x1df696bfd12d77da58ff44b209496c12d2d82525904b4b1fe895c12d2b,0x208e97412d2e,0x0,0x0,0x0,0xff44d1fe899c12d377fa26d04b4da0969ac12d34825a6704b4c9fe898bfd1307fa25f04b4c609698412d2f] a70_69 (by decide +kernel)
theorem a70_81 : Prefix d60 d70 t3 81 := pushBatch [0x104b4ee0709d411d3a82527504b4e87386f8e74df1cf1be39f37e08e9cc12d391d01be3a137c7446f8e8cdf1d21b83a537074c6e0e9cdc1d4270fe24e1d886cbc84d91d49b83aa3707566e0eb0dc7631b2f233660949c412d38,0x1c91de3933bc72877c1154082528104b5020909fc1253f825a7e39539c72c738e5ce782427d0494fa0969f0e60ee1cc9dc39a3ba0909ec1253d825a7a39b3b608a9e41293c825a7903f4e20829c410138,0xe34f91c71f238f3e47207c8e444a,0x103851208ea2412944825a8903850e08ea1c12943825a8704750a096a1412d411c5a28b424516868a0e3114] a70_77 (by decide +kernel)
theorem a70_83 : Prefix d60 d70 t3 83 := pushBatch [0x1bfa8a380514702a28e09451c1a8a38451470aa30e19461c3a8cec3518710a30e25461c528cb41519efe81be01037eba06fc940db5ca336bd466d828cfe2519d8881bc8503704a06f2240de7aa33dd94680ca8d00a519d8c81bc8d03705a06e0c40d7eaa336ad465fb28cbf751a086a3411146823a8d04b51a07ea2c1054582028b048516092a2c12d45,0x412147824a8f04b51de1aa13c39427f128504850a092a1412d42] a70_81 (by decide +kernel)
theorem a70_88 : Prefix d60 d70 t3 88 := pushBatch [0x6dca40dbd4872fa9037014c6e2298dc8536b9296d7352dcbea5c1214b824a9704b52c6e6880dd1101baa20d72529ae6a5397d4a79ea42f76486032908dd8ba1bba423784846f290c1214a824a9504b5286f45d35c9496b9a92e5f526090a4c12549825a9237b47208aa4412948825a9037c14c6fa298df853,0x104b531b58a236b544786a88f0e51208ea3c12d47820a89040512090a24125441b42503694a06d4940dad285a0250d714a06d8940db528,0x0,0x0,0x35c1507a8aa0d70539ea2a7412950825aa104b53e094a7412d4e6b829af51536094a6c12d4d] a70_83 (by decide +kernel)
theorem a70_94 : Prefix d60 d70 t3 94 := pushBatch [0x0,0xd91501b2aa104a54e096a9c12d521b32683674d1f569abf09358252a304b545c7a97b8f92f,0x0,0x2094b2c12d651b02c03615806c4acacfd598252c904b592094b1c12d638252c504b58a096b08d8d5f8252c104b582096afc1295e825abd04a576096aec1295c825ab904a56e096adc12d5a8252b304b566096ac412d578252ad04b55a096aac12d54,0x0,0x2cf56859f2d0f225a2090b4412568825ad035d59c6bcb38d7d67804acf01d59e07ab3acf56759f2cef2259e090b3c12567825acf04559a094b3412d66] a70_88 (by decide +kernel)
theorem a70_99 : Prefix d60 d70 t3 99 := pushBatch [0x0,0x8242dd0495ba096b741216d824adb04b5b6090b641256c825ad8e7d569df4ad36a95a1ad2be35b57c6b8afc1216b824ad704b5ae090b541256a825ad50455a6094b4c12d69,0x0,0xe5e5bc6a2b68d49641a9ac83545b86aab740f56d73eac8efa591b54afb5bd7172f2e300958a03ab135bd7272f2e504a5ca096b90d59621abac504a5c6096b8b5bd7072f2e104856e092ad8d615b1acab704a5c2096b8412d6f,0xb3c5ddadcbbc12977825aef04a5da096bb412d758252e904b5d069ab98d39731a7a5e3504be094b9c12d73] a70_94 (by decide +kernel)
theorem a70_104 : Prefix d60 d70 t3 104 := pushBatch [0x6909b2ced36824af304b5e603abb40f5761a4aa234a546092bb412d761a5aa234c546092bc412d78,0x1adabd0ce17b19caf633a5edadabd8ced6819e2b233d565cfaacbbe95919f2b233f564680ac8d05596b6ad0342564686acafc5595f92b30005a2096b43fb97b81eaf634456468aac8d19591a3ab304a5ee096bdc12d7a,0xccd5359d2a704a5e6096bcc0257780eaee33453466aa6c12177824aee33653466ea6c12d7c,0x654a9ace953195a6cb394d8658bb8cb57719726032f4c0660bbb5b977824afb04b5f4662980cc930,0x0] a70_99 (by decide +kernel)
theorem a70_111 : Prefix d60 d70 t3 111 := pushBatch [0x0,0x194b0304b60a096c0c12d8081eaff03d5fa096bfc12d7e,0x0,0x0,0x0,0x0,0x0] a70_104 (by decide +kernel)
theorem a70_116 : Prefix d60 d70 t3 116 := pushBatch [0x2090c3412586825b0d045616094c2c12d85184b0630a60dbcec18c2c521860a430d14861cc20c3d84188308bec6117dac239f184188a3e31242c626858c510b18ab0831661062ec240258480eb0903d6106308f8c650b18d21631b42c638c20c758418f308ea3611bd4c23ee18418fa3e32042c642858c890b191b08324611bcec2412184824b0904b61064a8f8c990b193a1632842e08ac1c12983825b06bee1497de292fc052,0x6e830ef9b61df5cc3c0d98781c30f04761e094c3c12d87,0x40e189823b1304a626096c4c12d88,0x81cb1504262a092c5412d8a,0x0] a70_111 (by decide +kernel)
theorem a70_127 : Prefix d60 d70 t3 127 := pushBatch [0x0,0xbe53717d26e2fb4dc5f89bc12d8b17ea622fe4c45fe988c0131180a623024c4606988c1131182afa3065f460ebe8c217d,0x0,0x17ab042f66085eec10be182,0x0,0x0,0x0,0x0,0x0,0x0,0x0] a70_116 (by decide +kernel)
theorem a70_130 : Prefix d60 d70 t3 130 := pushBatch [0x59a31ab3463166ac6acd58c79d31cf3a63d66cc6acd98c6b531ad69635ad6c7b5a58f59bb1ad6a631ad2c62cdd8c59c31ab38631ad4c7b5b18f6b5b1ad6c635e74c6c12d8f825b1cff3636096c6bfcd8c6b5b18d6c631e74c6412d8c,0x1732fc2e75f85d0bf0ba57e1752fc2eb5f85d8bf2ccd7e176afc2ee5f85debf0bc17e178afc2f25f85e6bf0bd17e,0x595b26b2c64d65ec9acc1936f031ede163d656c8acb191596b26b2e64c5c4c78b8d8f7b8326ff364d65ac8acb991597b22b306445c8c78b958f598b26b3264e094c9c12d93825b24f70645fe6c8acc59159932304a646096c8c12d90] a70_127 (by decide +kernel)
theorem a70_140 : Prefix d60 d70 t3 140 := pushBatch [0x16d2fc2db5f85b8bf0b757e16f2fe2df5fc5c0bf8b857f,0xb2a659654ca8b657e599afd04b65a096cac12d94,0x0,0x0,0x168afe2d25fc5a6bf8b517f16aafe2d65fc5aebf8b617f,0x165b2c2cc65859abf8b397f167afe2d05fdbbccb377d96,0x0,0x5f1328be365058eca0b2194164b282ca6517c8ca2f9594,0x0,0x0] a70_130 (by decide +kernel)
theorem a70 : Expands d60 d70 t3 := pushBatch [0x0,0x0,0x0] a70_140 (by decide +kernel)
theorem k70 : Cert 7 0 d70 := advance (by decide) rfl rfl rfl (by decide) k60 c3 a70
theorem a71_4 : Prefix d61 d71 t3 4 := pushBatch [0x3e480381a006ff600e07401c0e00382380704a00e09601c0500282300503a00a0960140e00182380304a00609600c12c00,0x2f3c055e800add2015ec602ba7c057dd00afba011fec02c0e80581d008dd401605002c1280582580b04b0117a401af4c035ea006bd500d7ac01bb38035eb806bd800d7b201af68035ed806ed000d7b801b8c4035ee806e3200d7bc01bff403,0x209408412c107f501cdd303dfd407bfa80d82501f04b03e09607412c0d6b401904603208c05b5a0096b401504602a08c04bfa80c82581904b02dfd404bfa80a82581504b025ba6043fa80882501104b02209603c12c06,0x80082304604608e08c12c11] (beforeZero _ _ _) (by decide +kernel)
theorem a71_9 : Prefix d61 d71 t3 9 := pushBatch [0x20960bc0e81682582d0140560280a41181582302903a0560740a412c1582582904b04e07409412c12,0x209411c12c237e584504b08a09610aca4207e584104a08209610412c1f7e583d04b07a0960ebf2c1c82583904a06e0960d8b140c594834fcb069e0e05bf2c1916301504a06a0960d40d00c81d01704702a0960cc12c18,0x1e1008ba7811,0x0,0x162022e9e04609408c12c11] a71_4 (by decide +kernel)
theorem a71_16 : Prefix d61 d71 t3 16 := pushBatch [0x41282f82585f04b0ba09616c12c2c82505704b0add32153fe82280a0430460aa08c14c1182880284f04609e0020fba702a81a04503a08609615412c2982585104a09e09613c11c1f82504d04b09a09412c12c2579c81b04703a09606c12c24,0x208e18412c30,0x82587904b0ee0961d412c3982587104b0de08c1b4118358230690460ce0961b412c3582586904b0ce09619412c31,0x7fb06103a0c209418412c30,0x0,0x0,0x0] a71_9 (by decide +kernel)
theorem a71_26 : Prefix d61 d71 t3 26 := pushBatch [0x412c4281408304b10605020412c4016187f0460fe08c1f40a03f82587f04b0fa0501ec12c3d,0x102811e09623c0a04682588d02811609622c11844825888f3905e05021c12c43,0xe9b12204c243c304881909104a12209624412c04,0xb280c1b34183e8c30,0x0,0x0,0x0,0x0,0x0,0x40e04982389304a12609624c12c00] a71_16 (by decide +kernel)
theorem a71_33 : Prefix d61 d71 t3 33 := pushBatch [0x20862741104e82389d04b139cf42639ec4c6d0898fa313209626c10c4c8220990471320962639e84b73d896da112df4625c10c4b82209704712e09625c12c4a,0x104b146090284124508258a104813e09227c12c4f,0x0,0x20902b4124568258ad04b15571229ae285373c8a6e7915208c2a4058538108a704614db3a29b678537d18a6fa31520962a4120538248a704b14df4c293f04528148a504814a09229412c52,0x0,0x0,0x0] a71_26 (by decide +kernel)
theorem a71_38 : Prefix d61 d71 t3 38 := pushBatch [0x2090304124608258c104817e0922fc12c5f8258bd04b1760962e41205b8248b704b16e0962d4120598248b304b1660962c4120578248af04b15dfa405bf4c0b80e016e1e029c3e053fa80a,0x208208c10011,0xfd218dfa631c070638240c704918e09631bf48627e98c501c18a090314124628258c504818609230c12c61,0x3f48667e98cd01c19a090334124668258cd04819609232c12c657f00bd04617a02c324084648230c901c17a0962f4120648248c904b191fa406bf4c0d80e01b04803609206c12c0d,0x209433c12c67] a71_33 (by decide +kernel)
theorem a71_43 : Prefix d61 d71 t3 43 := pushBatch [0xb251b20383641286c8258d901c1ae09635c12c651610d4fe01a9fc03040146a8230d504618208c34bf80688230d0b251aa038354070608250d504b1aa09630412c6980e0d104b1a164c12ac9c255e181ebc403d78a06bd18257a384ae1e03dc3e07bfa80d,0x8258e504b1c609438412c708230df0051ba08c3741186d8258df04a1ba09637412c6d593064b270c9b3e21b68043,0x7fb0e903a1d20943a412c7480a0e70461ce07439c12c73,0x40e0758238eb04a1d60963ac12c02,0x8240ef0491de0963bc12c76] a71_38 (by decide +kernel)
theorem a71_47 : Prefix d61 d71 t3 47 := pushBatch [0xd661f9ace3f3bb47e8258ff0481fa0923f412c7e6b30f8d671f1dda3e3bb47d7768f704b1f60903e41247c8258f904b1ee0903d41247a8258f504b1e5acc3c359c787768f10481e20923c412c78,0x0,0x206042412c8482290704a20e09641be88827de10503020a09041412482825904d911edfd83dbdd07c7ba8f8fbf1f20603dc0c0818218f90441f208e3e412c7b82590304820209240412c80,0x82190d04421a08e43412c867d390afa8215ff442c050856988f6d321eda663dbfb07b15f0f62bf1ec5803d8b047b82190b04421608e42c12c858218fb0441f608e3ec12c7d7d38fafa81f5ff43ec0507d] a71_43 (by decide +kernel)
theorem a71_56 : Prefix d61 d71 t3 56 := pushBatch [0x0,0x412c8882410f04921e09643c0c076,0x0,0x3efc8a81811504722a09645412c897df90f03021e08e43c12c878208eb0401d60903ac12475,0x209045c1248b82591704822a09245412c8a818110f741ddeea3bbefc77,0x0,0x0,0x0,0x104b230578088af411] a71_47 (by decide +kernel)
theorem a71_62 : Prefix d61 d71 t3 62 := pushBatch [0x564488acc917c9123034246068480ad09159212304a24609648c12c907c911f03423e09447c12c8f15a8342b606856e0d0ae01a15c816b242360684739e0577cd0af04b23a096468ae81a15d834ed1069da40d3c1c0b,0x20964bc1289682592d04b2560964a412c931578282b0050562314128928259250471856440aac8c15,0xd9b231b38463bd88c,0x0,0x825936b8b2697184d40509a82413504926a0964d2ca05d8040bb0482660924cc12c998259310480760920ec12c1d,0x412c8c] a71_56 (by decide +kernel)
theorem a71_67 : Prefix d61 d71 t3 67 := pushBatch [0x15613a2ad27455c4ec1209582492b04b2560904ec1249d82593b0482720924e412c9c,0x82595304b2a209653c12ca682594b04b29209651c12c9a82594504b28609450412ca0824123049246096483bd89f8040c104b27c554350aac6a73c0c10471920964f41042782004f04808209210412c1f,0x209255412caa,0x82414d04929a09653412cae7d3946fa828dff451c12cad8241590492b209656403490807121034241b3655b670ab77b15700817a09055c124ab825956e7817a08634c110698238d304808609210c12c21,0x209455412caa] a71_62 (by decide +kernel)
theorem a71_72 : Prefix d61 d71 t3 72 := pushBatch [0x2090594124b28259650482c609258c12cb18241610492c2096584120af82495f04b2be01a37c0386f81a0df0431b608836c11c6d,0x104b2ca0945c412cb882516f04b2de0945b412cb682596aef62be0945a412cb4825966f9a1b5e8c1abd1c35,0x4120ba82497504b2ea0965caef8a25df944bc028a02856af04ad7e2944fc628a002512f085f6cc8bee7717db342f3c04607810c0fde18201a3040386081a0c104317e0882fc11c5f8258bd0480a609214c12c29,0x0,0x82598104a2fe0965fc12cbe82597b04b2f20945dc12cbb] a71_67 (by decide +kernel)
theorem a71_80 : Prefix d61 d71 t3 80 := pushBatch [0x82518904b31209661c12cc282518304b30454c580a9cb01540622a90c60820b410016,0x104831e09263c12cc782418d04931a096634120c582498b04b31601a4bc0389781a12e2a32cc548598a94b3,0x2096664128cb82599703431609465412cca82519304b326096640a84b415116904718d6441a2c8c34,0x208833c11c67,0x104833609266c12ccd,0x0,0x208218410030,0x7d3954fa82aa01a554038aa] a71_72 (by decide +kernel)
theorem a71_89 : Prefix d61 d71 t3 89 := pushBatch [0x0,0x208c67412cce,0x209668412ccf,0x0,0x104b34e09669412cd1,0x412cd4,0x104b355f246940d0d2,0x412cd6,0x77a9b703436e0686d3f70db8259b704b369ff46cc118d981a1b304b365fb86c3bd4d77ee1af04b3620686bc12cd7] a71_80 (by decide +kernel)
theorem a71_97 : Prefix d61 d71 t3 97 := pushBatch [0x3f70e28259c504b3860946d412cda73b1bee76381cec6f4118e08231bf04637a00a6ec118dd7ee1befdc381fb86f412ce08259bf04b37a0946ec12cdd5de9b8fdc3720946e412cdc,0x209674c12ce88259cf04b39a09672c118e48231c704b392096718a803d,0x177874bbd4e97c91cf03439c53c5e4118eb8231d429f2f209675c12cea,0x0,0x209276412cec,0x2096768a74d4,0xc9c34d93a69c008ed,0x29b3b453876ac84ed] a71_89 (by decide +kernel)
theorem a71_102 : Prefix d61 d71 t3 102 := pushBatch [0xb213b609476412cec,0x20047b412cf68259eae9d3d20047a4128f48259e904b3ce004793a74f18011e304b3ca09478c12cf18011e029a38200477ac80e08259e104b3be09477412cee,0x4128fb8259f704b3ea0967cc12cf88259ee2982ec5325dbfa0ea,0x1f207fbe44ff8011ff0483fe0927fc12cff8241eb0493d60967ac120fe8249fd04b3f9f207e3e44fc8011f8f7c381f3a703fa0e07c81faf913f60047ebaece075e1c0ebd3820907ec124fd8259fb0483f20927e412cfc,0x104a40609680be40fb7c89f704b3ea096800a50be14a8e6b203a852c1f8a5c3f] a71_97 (by decide +kernel)
theorem a71_111 : Prefix d61 d71 t3 111 := pushBatch [0x0,0x0,0x163e680a4ccf,0x1e6681bccd04825a0904b40c52081411902799a0504b4085221e8a483d,0x3f78ce,0x104b41a09482c12d05,0x412d07,0x72ea1104b421cba810a38bb5dd9c904b40a018720a3cbb,0x412d0b825a1504b425fa87bb9dceb58f204f33409fde71c030e3] a71_102 (by decide +kernel)
theorem a71_119 : Prefix d61 d71 t3 119 := pushBatch [0x41290e825a1d04b436096864119097ea1f0d65409cba813f7873,0x1ba288411910145996e7532e01888412d106cc996d9832e096878a30c1146982eaa11608222c01c38,0x0,0x208c89ac7510144221046449f0e6340151182322304b44daca88397510825a2500831a09488c12d1114498828a31208223410046,0x1046416096828a1ccf,0x208c83c12d07,0x82320d04b41850c682c7cd0,0x1d1a673f78ce] a71_111 (by decide +kernel)
theorem a71_127 : Prefix d61 d71 t3 127 := pushBatch [0x82321cfd43ed63a84411914825a1d0363edaca84412d14799a0900c3a450a3a40fc40,0x208c8b4119157c398104b45a0968ac020c058f206f3340dfde744030e8,0x0,0x0,0x412d17,0x20948cc12d19825a31036431cea848a0102140a042822f05061f8a103f,0x208c8bc12d17,0x202c8cc0851973aa16faf45a08c8d412119824a32d9842dfd08b412d1a13f1d227f3a5d5620bab041] a71_119 (by decide +kernel)
theorem a71_139 : Prefix d61 d71 t3 139 := pushBatch [0x0,0x16388dc12d1b,0x0,0x20968ec12d1c,0x4fa8eb5911d,0x412d1e,0x58da3b046471ac88ec12d1c,0x104647a0968f412d1b,0x4f88dac711b,0x208c8ec12d1d,0x0,0x172e8f2e611e] a71_127 (by decide +kernel)
theorem a71_148 : Prefix d61 d71 t3 148 := pushBatch [0x0,0xb1b479ac88f2c691b,0x0,0x2ee91b,0x746a30ff7461fbc8c40451813da06b1a40e01a81c03903,0x200a8fc1191f13d21adfa435d1a86bb1d0d82523f04b47dcee86bae90d7ef21af27435cf48239ed04806a0900e411d68823ad504821a09044411dca213b9842,0x0,0x0,0x9d11a784a34275401baa803ce0bd13b1c627738c4f07189e4e3] a71_139 (by decide +kernel)
theorem a71_155 : Prefix d61 d71 t3 155 := pushBatch [0x825a42fe148209690409c50,0x0,0x6c7244e70489b1e9139c5225d8906d90489fd8913644837f6106d93489de6912ed1226ca244bb520dd20914049225db10701220db2a913bd1226cb244fc0489ce641bf0522814a44fe020e05241b65d227aca44fbc48a0609139d083824a4504b489fc241c12c83,0x2ebd216c7242e7048576090b63d21738a42bb2485b2090bfb121,0x0,0x0,0x0] a71_148 (by decide +kernel)
theorem a71_161 : Prefix d61 d71 t3 161 := pushBatch [0x412123824a4704b48c4e24a09c894139928b172516304a2c6494,0x0,0x82424b04949609692c12124824a4904b491e0a5abcdcb578316ab17321630642c64c8,0x3e89267de24d03049a09093412526825a4c2653e04cc7c099cf81341f02693e04d47c09acf71361ee26d3dc4dc7b89bcf71381eebad2f575c5ebce0bd,0x104b49c4be88ae951158b192f042584c0373cdc961308dc2621104c619899033,0x104b4aa06094c12d29825a50fc048c4b45b096cb612e16c25d2d84bc64ac58c9] a71_155 (by decide +kernel)
theorem a71_169 : Prefix d61 d71 t3 169 := pushBatch [0xbab4ade0695bbc92b80925701222575895be5d2b7b7a570294ae05244c0e12b823a5704a4ae09695c12c89,0x0,0x7cc954f772aa04a55408caa,0x10484a209294412d28,0x104a4b20969640a117,0x82525b04b4b449c8a893d141282282514544a48a094d1412a1d62553904ac72095ceb12c1c82593917521f2ea83e,0x0,0x1028419fd682bf9105] a71_161 (by decide +kernel)
theorem a71_175 : Prefix d61 d71 t3 175 := pushBatch [0x8242610494c209698412d2f12325c2474b84909709252e12525c24b4b84989709352e757a5d0484ba09297412d2e,0x2c54ce,0x48a962c512c,0x2f19325e3a64fe04ca09099412532825a650484c609298c12d3111ea1223e4256268488fd0012020024140048484890d09122212dc7401b9080372500,0x8e13311ca66fde4c609499c12d33589a1223a2f84768488f0be,0x46e962c512c] a71_169 (by decide +kernel)
theorem a71_185 : Prefix d61 d71 t3 185 := pushBatch [0x8bd29118252b124a5e8294bd092978a252dc544db8c89ba3d137a1a26f4444df3089c01d12801a250284484626608c8cc11999823433046a6608d8cc,0x40a107,0x2c54ce,0x2294cc45499bf813258924ce8f4604567d88b0fb7cc21b02845845a5f88b8bf,0x0,0x412d34,0x10084d044e8f08a11e,0x0,0x412d35,0x412d35] a71_175 (by decide +kernel)
theorem a71_195 : Prefix d61 d71 t3 195 := pushBatch [0x174e8f2ea11d,0x2244d044a8e08991c,0x81aa6d04b4d843a99babd3364b2670464cd74c8f88791910fa322204644428cb72d2d111210f45420446843fad08,0x42e9b08613660da64e294c84328708690e10da1c21c439f3085c0a10b,0x42a8e88591d,0x0,0x0,0x0,0x0,0x0] a71_185 (by decide +kernel)
theorem a71 : Expands d61 d71 t3 := pushBatch [0x0,0x0] a71_195 (by decide +kernel)
theorem k71 : Cert 7 1 d71 := advance (by decide) rfl rfl rfl (by decide) k61 c3 a71
theorem a80_4 : Prefix d70 d80 t3 4 := pushBatch [0x81c80304200609200c12c0181c80104200209200412c00,0x20720241080482480904b01209601c12c02,0x1e64063e500c588016b1102dee206c0f80e81f01af3202df2805bcc80e7ca01d03e031ee205c0f80b81a81b04b03a09606c12c0c81a81704b02de64043e5008588014b11029ee2053dc40981f01503e025e64053e500a81f01103502a06a04c12c0a82581304b021e6403be50077ca00b03e01dee20340f80682580f03501a09603412c05,0x82482504b04a03408c0f81180d02103e04209208c12c1182482104b04209207c12c0f] (beforeZero _ _ _) (by decide +kernel)
theorem a80_12 : Prefix d70 d80 t3 12 := pushBatch [0x0,0x0,0x10a026c0b04e07c09c12c13,0x412c14,0x0,0x0,0x10982ae6a0558b40ac07c1580e82b03d0560920ac12c15,0x80c03703706e0920e412c1c82483704b06c4220d08481a6c3034d8706a0300d40dc1a82483504b06a0300cc0dc1981b82f0370620920cc12c1982583104b05e0920b412c16] a80_4 (by decide +kernel)
theorem a80_14 : Prefix d70 d80 t3 14 := pushBatch [0x10684220e08561c10883c21108042b0f085618112c342277604500408603010c0dc2180204501808a06e113f942180984303c0860781041202282484504b08961810ac342177604304808609210c12c21825840b0e07961e0f3bb01f81b83d03707e0780f412c1f77603d04b079af60eb5f01d80f03b0450760940ec12c1d,0x72e0610150c209418412c3082505f04b0bdcb81740542e80a85b04a0ba09617412c2d82505904b0b209615b9702a80a8550150a609415412c2a8258530150a209614412c2780a84b01509a09613412c2580a84904b09202a1188240610500d04b08c41603083006] a80_12 (by decide +kernel)
theorem a80_18 : Prefix d70 d80 t3 18 := pushBatch [0x203019c0dc3382486904b0d209219c12c3380c0650370ca09219412c3280c0630370c609218c12c31,0x41143c82507904b0f20901dc1243b8258770480ea0921d412c3a8240730490e60961cc1203882487104b0e20901bc1243782586f0480da0921b412c3682586b04505e0940bc12c17,0x10480fa0921f412c3e82587b0450620940c412c18,0x20941fc12c3f] a80_14 (by decide +kernel)
theorem a80_20 : Prefix d70 d80 t3 20 := pushBatch [0x2df84a7b609503712a00824c0604981b89304512a09425412c4a82409304912609624c0104780c08f03711e06e2340104880c09103712202e1041204882489104b12209023c1244782588f04b11841010412c4580208901811206e2240dc4281b88704811209222412c4482588704b10a00820c0604181b88304810609220c12c4177603f04510209420412c40,0x8240ab0491560962ac114548250a904b15209029c124538258a704b149b7214bbf8297e185304814609228c12c518240a104914209628412c4f82409d04913a09627412c4d8240990491320962640102780c04f03709dfa0133f442680a84d04512e09425c12c4b] a80_18 (by decide +kernel)
theorem a80_23 : Prefix d70 d80 t3 23 := pushBatch [0x104a17a0962f412c5d8258b904a16e0962dc12c5a8258b304a1620962c412c578250ad04b15a09419412c32,0x20082bc0605781b8af04815e0922bc12c57,0x4128628258c504a18609630c128608258c104b17e0082dc0605b81b8b504b16440c18881c31] a80_20 (by decide +kernel)
theorem a80_25 : Prefix d70 d80 t3 25 := pushBatch [0x20963bc12c768250eb04b1d60943a412c748258e704b1ca09638adfc4c8250e104b1c209637c1286e8258dd04a1b6096368808271018c8204192096360814298250d704b1ae09635412c518258d304b1a209633c128668258cd04b19609432412c648020590180b1fa0153f442a80a85304b18dfdc04c0f409,0x412c78] a80_23 (by decide +kernel)
theorem a80_29 : Prefix d70 d80 t3 29 := pushBatch [0x81b90f04b221ed84340dc8682590f04a21a0964340dc8381b90b037209ed84240dc8482590b04a21209642412c83825904f6c20606e4088007b82510304b2044023dc0dc8081b8fd0371fe09640412c7f8258fd04a1f60963ebdb07c81b8f90371ee0943e412c7c8258f704b1ea0943cc12c79,0x41289482592904a24e09649c12c9282592304a24209648412c8f82591d04b2360964641288b82591704b22a09444c12c89,0x82492d04b25a0924ac12c95,0x7b612b0372560944ac12c95] a80_25 (by decide +kernel)
theorem a80_37 : Prefix d70 d80 t3 37 := pushBatch [0xfe12e1fd25c3fc4b87fc9780312f04225e0944bc12c97,0x0,0xd6226dac64db5889a6b193504a26e0964dc1289a82593504a2660964cc12c98,0x0,0x0,0x20944f412c9e82513b04b2760944e412c9c,0x104a292096524128a382594704b28a09450c12ca182514104b2820944fc12c9f,0x208453412ca682114b04b2960844e412c9c] a80_29 (by decide +kernel)
theorem a80_42 : Prefix d70 d80 t3 42 := pushBatch [0x412cad82595904b2ae09655412ca9825950f3e28609653c0749f,0x104a2d60965ac128b482596904a2ce09659c128b282596504a2c609658c128b082596104a2be09657c12cae,0x412cb6,0x104b2e60965c412cb7,0x3eecc57dd98904b31609662412cc37dd98504b30a09660c12cc07dd97f04b2fdf765e3eecbd7dd97d04b2fa0965ec12cbc7dd974fbb2ee0965dc12cba] a80_37 (by decide +kernel)
theorem a80_47 : Prefix d70 d80 t3 47 := pushBatch [0x6b0990e5b32207c64412cc86b098ce5b3183f46387ecc780998f03e31dac263b96cc781f18d03931e09663c12cc6,0x82519304b3243ea54ac2ca90fb14e1f729c3f05387e4a7,0x4128d68259ad04b3560946a412cd48251a704b34e096694128d18259a304a34209668412ccf82599d04a33609666c12ccc82599704a31e0966387c8bd0f997a1f42edf765dc12cca,0x0,0x0] a80_42 (by decide +kernel)
theorem a80_52 : Prefix d70 d80 t3 52 := pushBatch [0x104b3803dc6107bcc28251bf04b37e0966f4128dd8259bb04a3720966e412cdb0f819f04b36a0946cc12cd981f19d04a3620966c07c4c772d98effb2fe07c5fc12cd7,0x0,0x104a39209672412ce38251c504b38a09470c12ce1,0x8259d104b39e07c7240f8e68259c904b39a09672ac2ca9,0x104a39e09673c12ce9] a80_47 (by decide +kernel)
theorem a80_56 : Prefix d70 d80 t3 56 := pushBatch [0x209480c12d0182520104b4020947fc12cff8259fd04a3f60967ec12cfc8259f704b3ea0967cc128f88259f104a3de0967bc12cf68251eb04b3d60967a412cf38259e504b3c609678412cef8259dd04a3b609676c128ec8259d904a3ae09675c12cea,0x412d06825a0b04b41209681c12d02,0x0,0x825a2504b44609688412d0f825a1d04b43609686412d0b825a1504b42609684412d07] a80_52 (by decide +kernel)
theorem a80_61 : Prefix d70 d80 t3 61 := pushBatch [0x3bad156b022ed604603ca7b8798f7775a2effb46607c8cc0f8fa775a301e73dc3d07bc12919825a3304b3e83d28a3bad1481f230d6045a07c8bc0f916825a30eeb45a0968bc12d16825a2b04a4520968a07a8f70f59ee1ec3dc3da7bc12d13,0x82523904b4720968dc12d1a,0x1ff68f40f91e82523d04b47a07c8ec12d1d,0x412d28825a4f03e43e09693412d25825a4904b48e0969107910779b16104b48609690412d1f,0x1ff68840f9106bca4ce6149a09492c12d2582525704b4ae09695412d29] a80_56 (by decide +kernel)
theorem a80_73 : Prefix d70 d80 t3 73 := pushBatch [0x209496412d2c,0x412d2c,0x412d30825a5f04b4ba07c96c12d2d,0x104b4ce09699412d31,0x412d34,0x20929ac12d35,0x20729b412d36,0x20949bc12d37,0x412d37,0x0,0x0,0x20969cc12d38] a80_61 (by decide +kernel)
theorem a80_80 : Prefix d70 d80 t3 80 := pushBatch [0x7d827303b4e60849cc12d39,0x0,0x0,0x825a7704b4e83c49c078d38,0x6dba76fb04edfaa9dc0ed3b8032770424ee0949dc12d3b,0x412d3e81227b0244f20969ec12d3c,0x104b54203ea7c07d4a80fa8d01f51203e9fc12d4f825a9c1e153603ea4c07d4380fa8304b536096a6412d4b80fa9101f516096a5412d49825a9104b51e03ea1407d40825a8d04b516096a2412d43825a8504b506096a0412d3f] a80_73 (by decide +kernel)
theorem a80_84 : Prefix d70 d80 t3 84 := pushBatch [0x2096a9412d51,0x0,0x104b565f7cac4091588252b104b562096abbef9568122ad04a55a096ab3589466b1a8ce7c5543c0a339f1467d4a8cfd951a07aaabfb94681ea8cb7c5196faa33ee15558528cfb8519614aa3ee1547df28d02451a096aac12946825a8d04a552096aa412d53,0x104b589ed6b0c07d617b5abb01f576094b0c12d61825ac101f57a03eadbea54e7eca9cf6b57e03eafaded496c229304a57e096afbdad5c80fab904b57a094aec12d5d7df293024526094ae412d5c82528f04b51e096adc12d5a] a80_80 (by decide +kernel)
theorem a80_91 : Prefix d70 d80 t3 91 := pushBatch [0x8122d904b5b2048b5c12d6b825ad50245a6096b4c09167825ad104b59e048b3412d66825acb024592096b2412d63,0x0,0x0,0x3beb6c12d6d,0x412d6e,0x3f556e,0x7df2e304b5c5f52b840f57081eadefbe5c2096b8412d6f] a80_84 (by decide +kernel)
theorem a80_96 : Prefix d70 d80 t3 96 := pushBatch [0x8252f504b5ea096bcc041785842ef0105de07cbc3fed7781f2eefcc5e03b4bbbf31777fdaed03e5da096bc412977825aef04a5da096bb412d758252e904b5d1612b9c041737338ca1db5ce07cb9c05c650ee2e6fcc5cc3ba32bec573825ae703d195f62b90778057d880b04b5ca09402c12c05,0x81caf90425f2092be412d7c81caf70425ee092bdc12d7b,0x0,0x41297f825aff04b5fa094bec12d7d,0x104a626096c4c12d88825b0f04a61a096c3412d8582530904b612096c1c12982825b0504b606094c0412d80] a80_91 (by decide +kernel)
theorem a80_98 : Prefix d70 d80 t3 98 := pushBatch [0x2092c5412d8a,0x3ea98e80331d04263a08ac741298e825b1cb03631608c62c158c583318b07631ccec62c0d8d58231ab0563560cc6ac1d8d733b1aeff635ee4c6bfc58d804b1b01d63607ac6bbfd8c7b9318ff1632012c640758c81eb19022636072c6c1098d82431b049636096c6c0898c81cb19042632090c641258c825b1904562e094c5c12d8b] a80_96 (by decide +kernel)
theorem a80_99 : Prefix d70 d80 t3 99 := pushBatch [0x7d9b20fb4641f6ac83ed99081fb21041642080c8412190824b2104b6416d0c7ada58f5b531eb6b63d6d8c7adb58f5b731eb6f63d6e0c7adc58f0e031e1c163c384c7870d8f0e231e1c563c38cc7871d8f0e431e1c963c394c7872d8f0e631e1cd63c39cc7873d8f0e831e1d163c3a4c7874d8f5b931eb7363d6e8c7add58f5bb31eb7763d6f0c7ade58f5bd31ef1963c3a8c787558f0eb31e1d763c3b0c787658f666b1ecce63d99ec7b95d8f743b1ee8863dd12c7ba298f745b1ee8c63deacc7bd5d8f7d8b1effe63e058c7c0ad8f81ab1f02f63e05cc7c0b58f821b1f04463e08ec7c12d8f] a80_98 (by decide +kernel)
theorem a80_102 : Prefix d70 d80 t3 102 := pushBatch [0x81fb2d04165a080cb412196824b2d04b65836ac886d9910dbb221b864607ecac1059582032b048656092cac12d95821b2904465208eca412d947cab26fab64df84c9c0259380eb2703d64df8ec93f2192807b2503d648372c886e9910ddb221bc64607ec9c1059382032704864e092c9c12d93821b2504464a08ec9412d920deb221be645612c886fd91821b2304464608ec8c12d91,0x3ea99980333304266608accc12999825b32e68661cd2cc3e4d987b6b30f6e662020cc40899881cb31042662090cc412598825b3104565e094cbc12d97,0x102766a084cd412d9a] a80_99 (by decide +kernel)
theorem a80_105 : Prefix d70 d80 t3 105 := pushBatch [0x1048686092d0c12da10d433c1a9679f26cf39a19d734b3af93675f26d0412da082433f04967e096cfc1159e82533d04b67a090cec1259d825b3b045672094ce412d9c0d50de1ab1bc3583786b46f0d70de1af1bc360cd86c59b0d9336f3b66de78cdbff99b0d989ee6866dcd2cdbe4d9b82433704966e096cd86d04f,0x40e1a3823b4704a68e096d1c12da2,0x40e1a6823b4d04a69a096d340e1a5823b4b04a696096d2869c0281c349047692094d2412da4] a80_102 (by decide +kernel)
theorem a80_111 : Prefix d70 d80 t3 111 := pushBatch [0x10456aa094d5412daa8243530496a6096d4c121a8824b5104b6a2090d3c125a7825b4ec0460580ac0b01981,0x822b6104a6c2096d84115af82535f04b6bde76d73cf1ae7ff35d0486ba092d7412dae82435b0496b6096d6c121ac824b5904b6b1e76d5bcf1ab7ff3570486ae092d5c12dab,0x40e1b3823b6704a6ce096d9c12db281c3630476c6094d8c12db1,0x412db4,0x81cb6b0426d6092dac12db5,0x2092db412db6] a80_105 (by decide +kernel)
theorem a80_113 : Prefix d70 d80 t3 113 := pushBatch [0x4115c382538704b70dedadfbdb9bf80837ef6d709edce14041c282438504970a096e14121c1824b8304b706096e04121bf824b7f04b6fe090df4125be825b7d0486f6092dec12dbd7b6b76f6e6ee020ddc041bc825b790486ee092ddc12dbb822b7504a6ea096dd4121b9824b7304b6e6090dc4125b8825b710456de094dbc12db7,0x103872608ee4c129c9825b921a671dd0ce3ac21c780838ee86722020e4411dc8825b9103871e08ee3c129c7825b8f03871a08ee34129c6825b8d047716096e2c12dc4] a80_111 (by decide +kernel)
theorem a80_119 : Prefix d70 d80 t3 119 := pushBatch [0x6beb96d7e72dafee5b995cb733396f8f72db02e53609ca6c1b94f8f728344e0068dc00d23801a570207ee5c105cb82039704872e092e5c12dcb821b9504472a08ee5412dca,0x2090e8c125d1825ba219f720340e40685c88243a1049742096e8412dcf82439d04973a096e73995c8733390f8f72208ae6c129cd825b9b048732092e6412dcc,0x33ae90679d27c7ba504574a094e9412dd2,0x40e1d4823ba904a752096ea412dd3,0x0,0x4129d7825baf04b75a094eac12dd5] a80_113 (by decide +kernel)
theorem a80_126 : Prefix d70 d80 t3 126 := pushBatch [0x81cbb3042766092ecc12dd981cbb1042762092ec412dd8,0x2094eec12ddd825bb904b76e094ed412dda,0x2094f0c12de1825bc104b77e094ef412dde,0x2092f1412de2,0x0,0x32cf1865de30cc3c619978c334f1b2a9e30cdbc619c78dd84f1bbfde37b93c6ff178df7af1bf99e380f3c704878e092f1c12de3,0x2e8003] a80_119 (by decide +kernel)
theorem a80_129 : Prefix d70 d80 t3 129 := pushBatch [0x40e1e7823bcf04a79e096f3c0e1e6823bcd04a79a096f30650590ca8b3047796096f2c12de4,0x3e95e8825bd01910f83241f064c3e73107ce630f9cc81f412c3d,0x5fdea0c03d41817a8304f5060deb0c23d61857ac30cf5861deb762bd703f7ae082f5c101eb8243d70497ae096f58620200c484018a080316103f41ea7e8bd50157aa03cf5410dea8223d50477aa096f5412de90c608618d10c31c21863c435af886b6010d6c221864043731086e6310dcc821c0dc43] a80_126 (by decide +kernel)
theorem a80_133 : Prefix d70 d80 t3 133 := pushBatch [0x72cbe0e5a7c1e62f83cc5ef0bebe417e7c9e62f93965f172d3e2f317c608af94129f2825be50487c6092f8c12df18243e10497c2096f8412def8243dd0497ba096f73965ed72d3daf317b6090f6c125ed825bdae597b1cb4f63cc5ec8243d90497b2096f6412c4d,0x8243e90497d2096fa4121f3824be704b7cc2f42c85ec590be0b3048796092f2c12de5,0x4121fb824bf704b7ee090fd4125fa825bf50457e6094fcc12df98243f10497e2096fc4121f7824bef04b7de090fb4125f6825bed0487d6092fac12df5,0x40e1fd823bfb04a7f6096fec12dfc] a80_129 (by decide +kernel)
theorem a80_139 : Prefix d70 d80 t3 139 := pushBatch [0x104b802094ffc12dff8253fd04b7f82ec5405dca8742142e852842f07305e4e6,0x1748042eb00c12e0382540504b80a09500c12e01,0x0,0x412a0b825c1704a82a09705412e09825c1104a81e09703ad88b15b196304b81a09702c12e040b815e1712bc2e48f05cd1e,0x209306412e0c,0x209104c12609825c1304883a09307412e0e82441b04983609706afee065fe40cdb3819b690236d6046db40816d8142dd0285be05] a80_133 (by decide +kernel)
theorem a80_145 : Prefix d70 d80 t3 145 := pushBatch [0x82542104b84209507c12e0f,0x209506412e0c,0x0,0x1f7b08bf9a1180f42304884609308c12e11,0x10488520930a412e1482442704984e09709859cce0b419c16933a09109412612825c2416a3302d66605b0cc,0x82443b0498760970ec1161c82543904b8720910dc1261b825c3616085c2c27f0588fe0b19fd04886a0930d412e1a0b21f41653e82cc7d412219824c3304b8660910c412618825c3104b85e0910b412616825c2d0488560930ac12e15] a80_139 (by decide +kernel)
theorem a80_152 : Prefix d70 d80 t3 152 := pushBatch [0x40e21f823c3f04a87e0970fc12e1e,0x72e44101588209510412e20,0x82544504b88a09510c12e21,0x0,0x209511c12e23,0x209313c12e27730c4afac89609313412e266c30acd8715a09312c12e25824c4904b8902bc2b057c56,0x41222b824c5704b8adaf314b986297d6452fac8a208b15412a2a825c541570d82b01b0564360ad06c15b0d82b81b0574358244530498a609714c12e28] a80_145 (by decide +kernel)
theorem a80_160 : Prefix d70 d80 t3 160 := pushBatch [0xa987e1540fc2aa1f85583f,0x3ef62d7f345b01e8b609116c1262d825c5b0488b209316412e2c,0x412e2f0a945cfac8ba09517412e2e,0x0,0x209318c12e31824c6104b8c02a081054502,0x0,0x825c6904a8ce09719c12e32,0x412e3b825c7504b8e60971c36ce0d82546f04b8de0951b412e3682546b04b8d429c90053d20] a80_152 (by decide +kernel)
theorem a80_166 : Prefix d70 d80 t3 166 := pushBatch [0x10488fe0931fc12e3f7e8470fd18e202b1c41223e824c7d04b8fa0911ec1263d825c7b0488f20931e412e3c,0x1cb1223962420a31a0147341605203962400a41b0149362097220528d30a59a704b90d6b0682d64d05ad19cb02905cb120c12e420a61a614d34e09520c12e415ad9b0b5c36209520412e40,0x0,0x9f9c8b01390280708504e10a113e14327c288710514e2,0x209323c12e47824c8d04b918278722c04e409e94013e28209322c12e45,0x0] a80_160 (by decide +kernel)
theorem a80_174 : Prefix d70 d80 t3 174 := pushBatch [0x104a93609726c12a4c825c9904a92e09725c12e3f825c7304a92a0972504ee3c82549304b92609524412e48,0x412a4f825c9f04b9382729284e92580ac1cec178dd0859ba14b3,0x209328412e50,0x209528412e50,0x9aa6c1364d826e9b04e13681c4a304794609528c12e51,0x1fcd2abf9a54825cab04b95209729c12e52,0x104b9620972bc12e56,0x412e59] a80_166 (by decide +kernel)
theorem a80_186 : Prefix d70 d80 t3 186 := pushBatch [0x104a96e0972dc12e5a,0x0,0x8254bb04b9760952e412e5c,0x20932f412e5e,0x0,0x1fcd2fc12e5f,0x0,0x209530412e60,0x412e60,0x0,0x209330c12e61,0x0] a80_174 (by decide +kernel)
theorem a80_190 : Prefix d70 d80 t3 190 := pushBatch [0x209135c1266b825cd70489aa09335412e6a8244d30499a609734c12268824cd104b9a209133c12667825ccf04899a09333412e668244cb04999609732c12264824cc904b99209131c12663825cc704898a09331412e62,0x412e6c,0x412e7281f4e303e9c209738c12e707fdcdf03e9bdff73740fa6e8254df04b9be09537412e6e8254db04b9b4266b404d168,0x825cfc1309ae0973ec12e7c8254f704b9ee0953d412e7a098a9e13253dfaf3540fa69825cf304b9e20973bc12e678254ed04b9da0953ac12e758254e904b9d209539c12e73] a80_186 (by decide +kernel)
theorem a80_199 : Prefix d70 d80 t3 199 := pushBatch [0x40fa6c,0x82550b04ba1609542412e8482550704ba0e09738c12e82825d0212c59025ab2412e800972d612f5ae0953fc12e7f,0x0,0x412e86,0x209543c12e87,0x104ba260974404ad6e,0x0,0x412e8e80d51b01aa2e09746c12e8c825d1612a5be03545412e8a,0x1fff46c06a8d7fad1f03ca3e04546c0e68d82552104ba4209547c12e8f] a80_190 (by decide +kernel)
theorem a80_212 : Prefix d70 d80 t3 212 := pushBatch [0x209548c12e91,0x412e91,0x0,0x0,0x9325c1274b82509704a52e,0x0,0x49660,0x209549412e92,0x0,0x0,0x0,0x209549c12e93,0x412e93] a80_199 (by decide +kernel)
theorem a80_223 : Prefix d70 d80 t3 223 := pushBatch [0x0,0x1fdb4ac12e9508ed2811ea5023f4a048294090d28f8ea502454a40f294091d28124a51fdb4a412e94,0x0,0x0,0x0,0x0,0x0,0x8ca5a11a4b42369684712d,0x825d3304ba620974bc12e96,0x104ba6c2314d412e9a,0x412e9c] a80_212 (by decide +kernel)
theorem a80_230 : Prefix d70 d80 t3 230 := pushBatch [0x412ea0825d3e117a6a0974f412e9d,0x40f2a881e54b03ca9209754412ea781e54d04ba9a09752c12ea481e54704ba8c22b3fc0f2a181e5441169fe09751412ea1,0x0,0x0,0x202755412eaa08755210faa4221548446a9089552113aa5cfd54c0cea908a552f26aa602754c12ea9,0x209756c12eac083556107aac211558426ab08555610baadfdb55c0ceab08655610daae09555c12eab,0x20b4bad5e97] a80_223 (by decide +kernel)
theorem a80_239 : Prefix d70 d80 t3 239 := pushBatch [0x209557412eae,0x412eb182556104bac209557c12eaf,0x0,0x20675ac12eb7580508101a920975b412eb508154904bad206759840e6e825d661049ba06759412eb2,0x20955c412eb8,0x4028458050904baee0675d412eba7f6d73033ae60955cc12eb9,0x412eb8,0x0,0x7e5320fda641fc9683fd2d] a80_230 (by decide +kernel)
theorem a80_250 : Prefix d70 d80 t3 250 := pushBatch [0x20955ec12ebd07dd6304baf1fdb4f40ce9e,0x0,0x0,0x7cd300faa61f1d4c3f7698,0x412ebf07c57cefdafa0955f412ebe,0x209360412ec0,0x209560412ec0,0x0,0x7b52c0f7a59f1d4b3f7696,0x0,0x0] a80_239 (by decide +kernel)
theorem a80_255 : Prefix d70 d80 t3 255 := pushBatch [0x104bb3209765c03eca825d9504bb2609764403ec76ac9fb00fb196a76183c8f7807d8900fb0df407bc03ec20799fb04bb1e097632d5ac307a1ef04bb1601f60c12ec4825d860f53de09761412ec1,0x412ecd,0x825d9ef7db3a01f67412ece,0x3c6d0777d9eeefb3601f68412ed0,0x412ed1] a80_250 (by decide +kernel)
theorem a80_258 : Prefix d70 d80 t3 258 := pushBatch [0x104ab6a0976d03aaca075d940ecb281db65402ad96ad1fd00ab601dc8c36e2d48055a904bb641de7f03c118825db104bb5e0976b402ad5825daadb8b4e01569c12ad4825da904ab4e09769c12ed2,0x104bb7a0936ec12edd7b4db900ab701ce9083a1217b4db700ab6c1d290abfd21824db904bb720936dc12edb,0x1048b9609372c12ee506e9e20de3c41be78c122e4824dc904bb9209771c122e2824dc504bb895fd0bc116e18255c304bb841c10d83861b0714360e385e091704126e0825dc104bb7c1c87f0394fe0731fd048b560936ac12ed5] a80_255 (by decide +kernel)
theorem a80_264 : Prefix d70 d80 t3 264 := pushBatch [0x35d2e66badcce60b99ddd733da6e68055cd048b9a09373412ee6,0x1b56b836ed706e5aeeeeb9ded373c02ae77b55beeeeba5ed374c02ae957f5d1048ba609374c12ee9825dd1048b9e09373c12ee7819dbf048b5e0936bc12ed7,0x206775034909069a1304bba81a8848355095a7dbcb50b75ed56e835a4b06bc960d892c1b325c12ee67f6db9033b720956e412edc,0x3350906721304bbb209575c12eeb067c960d092c1a290abfd21,0x0,0x0] a80_258 (by decide +kernel)
theorem a80_271 : Prefix d70 d80 t3 271 := pushBatch [0x0,0x209778412aef825ddf04bbba09576c12eed,0x825de3013abc199294066ef,0x104bbec18ea30321467985eef30be60977d412ef957ede6f30bcc1937a3cc2f5825df00ca52c196a5c12ef78255ed04bbda0977ac12ef45a628cb4d51a09579c12ef357ede4f30bca09579412ef2,0xc5bb418d29412eed,0x819d78f34bc603378c066f0,0x20977e412eee] a80_264 (by decide +kernel)
theorem a80_277 : Prefix d70 d80 t3 277 := pushBatch [0x104ac0a09781412b01825e020c4a0a09780412aff825dff04abfa0977f412efd,0x104ac2209784412f0705f4ceb4b99c17ea4830149060a920c2525fbb833f77057985eef8ec11fbb82412f06061def04bc1609582412f047c7606fddc0e09581c12f03,0x412f09,0x104bc4e0978902ee6f05e2cf019c0a09788c12f10825e1f04bc3a09780c12f0d825e1904bc2c17b52c12f0a,0xf34c4e0338982de8305c50704ac4e0978982e68305d507019c560978ac12f14,0x0] a80_271 (by decide +kernel)
theorem a80_284 : Prefix d70 d80 t3 284 := pushBatch [0x2da87,0x0,0x20678babf28c7fae3104bc6016b46412f177c762d033c59feb8b412f16,0x20678dc0cf1c57e51904bc715f748412f1b819e35033c660978d412f19,0x0,0x5a262d714c60938ec12f1d,0x0] a80_277 (by decide +kernel)
theorem a80_288 : Prefix d70 d80 t3 288 := pushBatch [0x15d8382bf0705860e0b1c181658302cf065a260cb45c1968d833577216af642d5fc85abb8fb57b1f6afe3ed5dc81abd90357f20824643049c8609790c12320824e4104bc820918fc1271f825e3f048c7a0938f412f1e,0x40cefc0565de0adbbe0958ec12f1d,0x544a60a994c1557782aeef,0x12f7d8262fb04cdf609abdc1377b8272f704edf209ebe413f7cad1e7d5a44fab499f5f497cbf3ef9819df20a0c88143912d07220515ee0a3bdc1497bc12323824e4704bc8e09191412722825e440a59f414d3e829e7d] a80_284 (by decide +kernel)
theorem a80_295 : Prefix d70 d80 t3 295 := pushBatch [0x12b29825a53,0xb4abb968098b5c531,0x44e0408ac0811780823301046dfe08ebfe09793023f000484e0091a8812551412f25049ad20945a609592412f24,0x21313042e26086c0410f80c12b2a825e5504bca41118ac12eba82565104bca209593c12f27,0x7cc4c0fb8981fb0203fe04080ae41035c820aa3041d4704bcba09796c12f2c82565704bcae09553412ea6,0x0,0x1ed6d] a80_288 (by decide +kernel)
theorem a80_304 : Prefix d70 d80 t3 304 := pushBatch [0x7fae6103ccc1feb98c0f3317fae5f03ccbe09598c12f3182566104bcc209597c12f2f,0x0,0x3a65e075cbdfeb9940f33203b520077a4209599412f3203c65e079cbc0f5482bee90,0x38666071ccdfeb9a40f3347fae6703ccce0959a412f34039666073cce09599c12f33,0x0,0x0,0x0,0x0,0x0] a80_295 (by decide +kernel)
theorem a80_315 : Prefix d70 d80 t3 315 := pushBatch [0x0,0x0,0xafacd5fe99ac12f35,0x412f36,0x412f37,0x412f38,0x412f35,0x20979c2beb35,0x0,0x0,0xceb53f8b3b034650069c3a0979dc12f3a6d5d4c06aca00d7873ddaa603665406dc3dfc59cbc86a203765406fc3de4751412f39] a80_304 (by decide +kernel)
theorem a80_325 : Prefix d70 d80 t3 325 := pushBatch [0x0,0x0,0x57c25aaf94b40ca9681992d,0x82567b04bcf60959e412f3c,0x5ec440bf88c12f42825e82060cba095a0412f4080cd74061c340c586c12f3f031acc06459a0959f412f3e,0x0,0x0,0x0,0x1634302ce2e05a5c6097a1816d7102e63205dc596858cad0f16,0x0] a80_315 (by decide +kernel)
theorem a80_331 : Prefix d70 d80 t3 331 := pushBatch [0x2097a340e345823e8b04ad16097a2c12f44,0x15eba3abdb4757be8e0503cc0a2798148f357ae90af6d215efa43dfee77c05cefd7b9c0a76fc12349824e9304bd240a971c12348824e9104bd200aa798158f302b9e7048d1e093a3c12f47,0x24636049c6c0958d812f1b02663404dc6809d8d013f1a,0x2253c045a7808d8e811f1d,0x818e81071d57a5e0042bb80874eabd29d,0x3da7807d4f412b4a825e94af84c55f29880fef0] a80_325 (by decide +kernel)
theorem a80_343 : Prefix d70 d80 t3 343 := pushBatch [0xd6a801b55104bd3a097a680deb301c566039ad40755ac12f4c01de1603cc2e095a5c12f4b,0x0,0x0,0x679b80d336,0x0,0x639b80cb37,0x0,0x5f9b80c337,0x3f0b38,0x15e6b6c0b16d,0x0,0x0] a80_331 (by decide +kernel)
theorem a80_352 : Prefix d70 d80 t3 352 := pushBatch [0x82569f04bd3c05d43abca87,0x2095a8412f50,0x412f50,0x0,0x0,0x15e543c0b16d,0x2bc687,0x2cff50,0x104ad5e097abb573557756aad5cd59dd5ab412b56825ead04ad56097aabbab53825ea904bd4dab9a8bbab517756a504bd4a095a8c12f51] a80_343 (by decide +kernel)
theorem a80_360 : Prefix d70 d80 t3 360 := pushBatch [0x3beb5a825eb504bd640558c2bc28f825eb002bcc40598d00b570,0x4547808e8f012662025cc404dae009f5c014664aefcca095ae412f5c8256b704bd6c05347abc28f,0x0,0x717000eebaaeea2a097ae007b18825eba01fd7004145008570,0x2bba8a00c6beaefcca095ac80671600d63904bd7c03745c12f5e,0x15e343c12f4f,0x0,0x0] a80_352 (by decide +kernel)
theorem a80_372 : Prefix d70 d80 t3 372 := pushBatch [0x2095b0412f6000a6ba015d7402dae805f5d,0x0,0x0,0x0,0x0,0x1d8e003f1c0086b0011d600258c804f19,0x563800bc700194580368b,0x12b6abb56d,0x0,0x0,0x2bb56d,0x0] a80_360 (by decide +kernel)
theorem a80_384 : Prefix d70 d80 t3 384 := pushBatch [0x2097b1412f61,0x1679b135bb62,0x412b61,0x412f62,0x2cef35,0x0,0x3adc0085b95e6b740b16e,0x65ba001b1c12f63,0xb9c2bb338,0x15d99c2ce735,0x0,0x0] a80_372 (by decide +kernel)
theorem a80_395 : Prefix d70 d80 t3 395 := pushBatch [0x0,0x0,0x0,0x2093b3412f66824ecb04bd96093b2412f64,0x104bd9c006a8801151,0x2093b4412f68,0x2095b4412f68,0x104bda989bb4c12f69,0x81c6d7047dae095b5c12f6b,0x2019b5c12f6b,0x412f6c] a80_384 (by decide +kernel)
theorem a80 : Expands d70 d80 t3 := pushBatch [0x0,0xb61,0x0,0x412f6d,0x0,0x0,0x762,0x0,0x362,0x0,0x0,0x0] a80_395 (by decide +kernel)
theorem k80 : Cert 8 0 d80 := advance (by decide) rfl rfl rfl (by decide) k70 c3 a80
theorem p50 : Covers 5 0 d50 := verified [(0,[0x14741eb10fb1c5a0a7d674219925081ce0ba73cba84112ac6b2],[]),(1992,[],[]),(1480,[],[]),(968,[],[]),(456,[],[]),(0,[0x90c5760951e28f644a7ecf0f8e5685acb2c487a2b5fa385319],[]),(1480,[],[]),(968,[],[]),(1992,[],[]),(1480,[],[]),(968,[],[]),(456,[],[]),(840,[],[]),(840,[],[]),(1352,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(328,[],[]),(328,[],[]),(328,[],[]),(1224,[],[]),(1224,[],[]),(712,[],[]),(200,[],[]),(200,[],[]),(584,[],[]),(1480,[],[]),(456,[],[]),(328,[],[]),(328,[],[]),(200,[],[]),(200,[],[]),(584,[],[]),(1064,[],[]),(1064,[],[]),(552,[],[]),(552,[],[]),(552,[],[]),(1064,[],[]),(40,[],[]),(648,[],[])] c3 rfl (by decide) (before _ _ _) (by decide +kernel)
theorem p51 : Covers 5 1 d51 := verified [(0,[0x214ac0543116b73f6b66b06528285834cede9dd5f75e7698],[]),(1992,[],[]),(1480,[],[]),(456,[],[]),(456,[],[]),(0,[0x2b5b57443c3f05efff652c331f59995b32c78db4b68803d8],[]),(1480,[],[]),(968,[],[]),(0,[0xe67d0d0e1fa9fbb3c7e354e86f65cd69cd60f7d4fb25a05],[]),(1480,[],[]),(1992,[],[]),(1480,[],[]),(456,[],[]),(456,[],[]),(456,[],[]),(840,[],[]),(840,[],[]),(1352,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(328,[],[]),(328,[],[]),(328,[],[]),(328,[],[]),(328,[],[]),(328,[],[]),(1224,[],[]),(1224,[],[]),(584,[],[]),(1608,[],[]),(1096,[],[]),(1608,[],[]),(72,[],[]),(1096,[],[]),(1096,[],[]),(1096,[],[]),(584,[],[]),(1480,[],[]),(0,[0x10f07e94a7c2d66691e8b5aec2e926d26e9484880c6e618c],[]),(1992,[],[]),(1480,[],[]),(456,[],[]),(456,[],[]),(456,[],[]),(1480,[],[]),(456,[],[]),(840,[],[]),(840,[],[]),(328,[],[]),(328,[],[]),(328,[],[]),(1224,[],[]),(584,[],[]),(1608,[],[]),(1608,[],[]),(72,[],[]),(1096,[],[]),(584,[],[]),(1096,[],[]),(1096,[],[]),(584,[],[]),(1064,[],[]),(1064,[],[]),(552,[],[]),(1064,[],[]),(1064,[],[]),(1064,[],[]),(40,[],[]),(1064,[],[]),(1064,[],[])] c3 rfl (by decide) (before _ _ _) (by decide +kernel)
theorem p52 : Covers 5 2 d52 := verified [(1992,[],[]),(968,[],[]),(0,[0x76cf97374ba174a60768fb417e40f28a7edab005127db],[]),(1480,[],[]),(968,[],[]),(0,[0x4dcaf427c90301f93c2e3e5ee03009ec7495d4e6978dd],[]),(1992,[],[]),(968,[],[]),(840,[],[]),(840,[],[]),(200,[],[]),(200,[],[]),(0,[0x76fd967c0ffe479c760e7db476b5df3862062866e525f],[]),(968,[],[]),(0,[0x7c9377a5df8066dbe7c43e8cad9d1d6c64903ec57dfc9],[]),(1992,[],[]),(1992,[],[]),(968,[],[]),(456,[],[]),(456,[],[]),(1224,[],[]),(200,[],[]),(200,[],[]),(0,[0x78aaa29173548d1e1961ced617de3e5a93daabd0d873d],[]),(968,[],[]),(840,[],[]),(200,[],[]),(1824,[],[]),(1824,[],[]),(1312,[],[]),(1312,[],[]),(1824,[],[])] c3 rfl (by decide) (before _ _ _) (by decide +kernel)
theorem p60_1 : Through 6 0 d60 1 := verified [(0,[0x25d740ac0b335c1fbfdd024ea30b850fe5e70b1ab5c50cf1e,0x20856d5a2af3f13ff02a0c6b601294cdfc59c4dd28410fe73,0x127f43ddf944b9d20a7e2ef122bbdc7a563997c0784decbe,0xd642ee04b970df8ca3ab3bb09c152a7dda92f271715e6a92,0x1d14fcaac498cd77d934f8ec563d2ac6ceadea97f25f244cb,0x67b611f7c784f0df81bc16783112306cb198578466fd55b,0x1692cff02eb79bbee462c3026c5fd5a0108a58d0366b2e8f2,0xc2346e111eae5d76ffc18b6ccef8ce18c537fbd5bc62fd2b,0x79ff219d00e47aaea1cc1d67cb5bdba2eed1f843dcd14d77,0x927e84c4f08033430181af018d1a52e2f37c398f51c29fd6,0x82aff5d4502c8d14ecb5020c44c568411ac0e02b3a81ed3,0x22968244eda02b7a629e2243c6aa08af5732e2ecc7cc8134,0x1624b92095e92d5bd90d380d066f1d99d602c0be2f34d943a,0x4264dcb8606d1b15c3ceaf1d5da529e09e3c65e90fec290e,0x12ec15287e2f9abecd0456f43c23e36ce421f6720715b3d47,0x19a74d3605a7e3ac538a620b97655627d8dcf47e0578329ed,0x5de5be846a81e1a478da4ff3d3f7c10a71107aa97bb8226a,0x144b1cbab3919e4ed9e06b20e6e94736b855fee3e5191b326,0x223432378a96fd716cc00a7c91537988400f13fe0877b55f8,0x22360907f8a409841dd5d91f18fda09b8cf4bda8d4e722e04,0x156839b6dcdad00e1c0e2cad50a75113fd84be0f25d651c9d,0x26395c6f46deb9eca7bc4ebf1cd067155cbbd3254ba3ecdae,0xe1194dbee50ca7019b810ce78f54f6c84e21cbc2474f384b,0x1ad6ca55f161c29c7107c9c2afe77ceb6c34ad5cc6a9cd8c0,0x8a4fc962cc0749e19cbfadcc5efd2ab1c3a072835e36e690,0x12783528503054fe9cf08e8a5cc77ff682242e6bdc27afc7d,0x82f242a63524976cbc903fbabf04d4b9a9deb062f585a7bf,0x1452c24dc0d03f2ccf425ac9fbbfb8ce0ce0f30514d48ae76,0xf6c1b64ea11063f17455cd35a110c13d3a1902b7fcf8d3a2,0x131ddba3d9d097d645cfa8a3125ee1b440f3625d6bcc499b,0x218ea637deb85789f390c815d62d3235ba4d2940ed10558e,0x12ac641398dfb00627b796c43dde6ed21ea10d9bc35c15c5,0x26ce1f5073c26b7b9a7be1b7d6a052987aa5d6159d6b0002e,0x26cfc287afa8b8aa7b38283e3bd24dbcfab76982dc89b0f86],[])] c3 rfl (by decide) (before _ _ _) (by decide +kernel)
theorem p60_2 : Through 6 0 d60 2 := verified [(0,[0x2524bdeb7b8bdca188bd25b7ceaef92584694be9a93f0d8bc,0x1085d6efe7be28cfb63d258f780ffdd158d8161651d2b3aaa,0xf6bd8e8dfbc87d0a55d34c647024b472ec2f269bfc5d0051,0x278a84bbb434dbf67dc96a14ee422798246f01e12052d3afc,0xa74f1a46baed98bf9617aecbf27725fdf2670dc0135ea07f,0x136b49011056809710bd0fc1701cfcafdedee3ab546a0a83f,0x270a7424cf864844461d656fe8c61885dec0f3035db32c9ab,0x156b9331bb9970607a3228048f52915db188ec1f3fd49ef2d,0xce6d8e09b45092a436c808f3ec2393b26f86eefbdef0694d,0x95dd4842d8a09f417f0448f53b65c087f733aa0e2de7e00c,0x25dfa554ed992a8a77e9e5ea6e7642f779590035c7f8d6a45,0x1ee60b8af9530cc0847c4c73304b20374e7809c7cf4cd1867,0x216be1dfb178b30c783b08723acce4bae2418087a8971b722,0x20dff6cc7f3b9c645845ef38125c24ee0162a0fb534b9a1a1,0x8927b0d79b2124d730131f5e88a529d098d3cab9b908c412,0xa9b2a8a445a0b1be9762a149cbf06ef77c19fd1cdd750632,0x11f4dc0ef40ad73bc85cc1e5fcc3daad5a8ddf945bc711722,0x2708ffc0d9c56963dd0b3da64f394d95bb51d36c5dbb458b8,0x14bf7cd5504c41b3117158899b79750850bd4405ef17d9ff9,0x1552bc759a2845d8763b56e163ba95518cece881b4045d5e7,0x21aae374f8c6b70f5be3308a3191a598c6c900c159527a1d1,0x2639c42a21f5e244a1945777717ead57ba1d188d1a1d2a315,0x88c4a0537969e0ec9c1c7bc04aaa791deaa13f6b8ec01636,0x21c77cdc7c885595de8c1ea87b40aa49f74b4d0408cc0cba0,0xaf25c4abc490936ca56cb38d5f9ebc571dbe9a8296458f31,0x2036004b489bdc2df830a4cc464b7a92ccdbc122e68e73ab0,0xacd7a00c92c9b074d12522518dce68bc0734db8936871743,0x161abc7ccf12715c1c7700b39c226431836fe0fb4d66a95e,0xd5f929aae581dd92e48b3163030990d246993f1b3bb0525c,0xf62f2f9b3c92b3b9e99e5ad3c259975546e8e6e7cc0520f1,0x178d88836122997f684ede2684ff48cc0c3033c84dc5262de,0x1aa3e105807ed6c7273534a97255c08d795f47934357e7de7,0x14e8d43849d5eedf045181b232e5429ef1d7d3aaa11d8afe3,0xa65c60d24f59e59e532a4781e0d8aec7056ae837a649c4a3,0x20c759062d1820bcd5022a7287a6199eda955375840d21fff,0x1c22a6ac350cedf45282ae8fd84be55aeefd39e36fed65fa3,0x16fe2e64cb0d0ad43a8dcb0a7ee9470ad25aa4e10126f0dbe,0x20776ee581fe13b875e846d425512a81c65072c43df767213,0x2293354ee413e0bef4d81d6658c95b72b3b912c78632a7d11,0x2193817a3801ff5fb13d479b8c6d9329068079cb7127ebd09,0x24e446f0b27eef604526781a9ee5986b03e141a9a0939e7f7,0x20ef2f1fbff6a0bdf34cd3f0ee8e223b71a2b60e5492e9ac6,0x18a34dbecad830791e05a0897075fa1197ee6b1f756a2920d,0x6180376b69465d84db0b676cce4d7edb79f0271071647e91,0x4e28c37713b4b17645c59fb4ddec08895142a80b00934f83,0x62862baca7c06c7a3ab2600ef82b79a40ef53910ce7318f3,0x164bf91b3bd41e149f907ee40efcefceabd1aea0025d15e82,0x24e27f296c57de2436d3928e2216eab463310db592b2cf6a3,0x667326d00729854c10ea142257dac92872a5646a45b2436c,0x14219be6263c496e15bf4624474ae02513dadaa091ce08fed,0x106224e00725c8caf555d8cca8c9912c377b9dab545a2ba2e],[])] c3 rfl (by decide) p60_1 (by decide +kernel)
theorem p60_23 : Through 6 0 d60 23 := verified [(6088,[],[]),(6088,[],[]),(4040,[],[]),(4040,[],[]),(8136,[],[]),(6088,[],[]),(6088,[],[]),(4040,[],[]),(1992,[],[]),(7624,[],[]),(3528,[],[]),(7624,[],[]),(5576,[],[]),(3528,[],[]),(3528,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(5064,[],[]),(968,[],[])] c3 rfl (by decide) p60_2 (by decide +kernel)
theorem p60_24 : Through 6 0 d60 24 := verified [(0,[0x125d7bd6820c87c0426f4cd7b1cb9ebe70019f55118ab8f3f,0x213ffb81fab9650e53a0f87da23b27b57225240f69ca6f45a,0x137943dff0b91862497baebda8ad00c8f26ed6181e4440d1b,0x1949d36c62e12d57e2523278eb5332d81d6c9e43938b879e1,0x166952b9f94b7931443288914ef77af36044ef4f6786a355d,0x653254d3c4d09e6dc3a92b6c9877a58e9dfb3b23bbda934d,0xc3dd2fe63c878a70ea896bda1351638878a0235979cbd7f,0x18b2c4f2b80b79f27f2f60bd0db29f28facf1e177947c6fa9,0x592df797924bad7568e16cfe6a978a6f431708fcb4aa560d,0x22862339c0df630183e189f0c4fa16097895d3b3352308afa,0xb88e1f48c90c4d5cef1850cde734c2957e7533ec20c180ef,0x1ba13aa9cbe8147d605b3ec004c3a88bcc84e1ec091a872ef,0x202238f0760aed2df3951e551ae80b879cb58785634f7cfa7,0x2166704f689dd37d7002ae22d4daf695242f997facf3ef3bb,0x16e3357a03fa90593f0eb16645c44edf98fe02b104ba59172,0xa8212ac195937409b067adc99e2d876d3a844c464a7ddb15,0x1570d407806407fa2eb85cf5fec28e9e79a7b102f2b1f1380,0x9326730e84fcb88d4709d836058c31a0b859e78ff29c6b16,0x25d7caefe76b7816113baab8f2d8a549aefe34d81ff6df17e,0x18ec9ce461803f251c9bb43392d4f859df8f39193df821af1],[])] c3 rfl (by decide) p60_23 (by decide +kernel)
theorem p60_25 : Through 6 0 d60 25 := verified [(0,[0x9e04955ff129900776fa1c85ab4a7034165e0d2a4ce23d79],[])] c3 rfl (by decide) p60_24 (by decide +kernel)
theorem p60_26 : Through 6 0 d60 26 := verified [(0,[0x160bfea5a7b5d01d2bc7fa5fbec08cddbb863ca48a3d227f9,0x26e04fd6c11aef19d2dcd49162d8f671c100dcf755a1767ae,0x82d7ae7972ff00455246678c6f42b8f1616331c1fdc94813,0x1a0c5623c0c768fe515d32f205a76bf64e3f02949b3449a2d,0x11c18042d5aa8fdef371a85a8f28d082a25d3ff9417b7ab29,0x415f7a4eacaea4f86ade06331a88662b2033b5482c8a4fa1,0x36e810415b34e631154950113fef29627b22a7fa6b7f2413,0xb6641e23bd01157a6479a92c650efd3aaea815097f37e354,0x1132cff53b43c2e432c38c52a296f56c538a09732d08c97be,0x1949484a39374913a221ebab2059bda94a7d041a41c61919,0x20c714c0628ae7743dba2fd09b2e9505f8e1df0448878b1fc,0x1252749514469052c3a6828084a966f67cca9f321eeb56eb,0x147f91d8735b9cd87dd313a68e4b03106e522867314951ed7,0x23774f93f4d98f6707f939c7aa1be734339c7ee10f39734b5,0x1772fdc0a21547515f4cc304e50d5d208c005ea9f2599ebce,0x1c19d9bc517a86b936d40ab3321dad30e86634c3c013505b0,0x147298e8299a8cd17d263a320ac0b0654cc2f06863d7b68e2],[])] c3 rfl (by decide) p60_25 (by decide +kernel)
theorem p60_27 : Through 6 0 d60 27 := verified [(0,[0xb7c22a18c77832f1768cf63b85d667e16834af6a94a3f9d5,0x11c806d4b4ed7df8aabe4a851d011b9ac380b9adc67fd6de1,0x4ad77d5205a24e17532d1e0b06cdf07c315e9765c19ff00c,0x95665df0f987a13805a086dbfbdc2b23e5bb9898d9bc0707,0x18d1a451f8c6139ff5f1426889aa16eff4bc33f2db9f5f294,0x191be1dae8abce771c1b9ebe263a719c54a0fa2e692f1df0a,0xa2c04871e607e5ace1c1172e4c8b617fd3d1b561c9f08dc1,0x14d6ee7216a5286e62094beedb4e39a9e40e4ad53db0ddec0,0x16697e9127bb798755f3802913d887f54c433279ae477d8fd,0xa080bc07b0b5b84267b9fd7a3a51b3f0a7bf96248a3ca92d,0x701048540168744d789c426b505b5ea05f61b49be60b2a0d,0x209c495f0d694213fa0466ffdf7cd3f148662315edb379af7,0x2147c67f2beff86b8ff6e618d34f71c0333e7765364360217,0x82af57da1cc66ff2b6f2cc3e757ef43b767c71f05f5294a7,0x2248881a7e9df53ea148b6ea32b0ad3cae02629c4c4d1a331,0x2091c540a44e0ecae04051c58d4eb75631155cf6d9af6075,0x1dfa0a6fd1236728a1b04ffaad70d4eb19cdb841c4743043d,0x22989cc7958a99238606f208c10c36938793556ea1b12410b,0x219466844e661783d61963a18b6a5df7df74ed3d4ad4d34e,0x1935b5b40ad4d09aae1818f7c1b0bfdce1cd15c0c3fa9a8dc,0x15970730557543604d795103c0d68ada9de463b4909301110,0x20b6d1c6b5ca55f84b5786a75c3f0a4932986005c39ca13b8,0xcd98b12098cc8b1b2fe70f789880851f5cee27ac5492221f,0x1c260451701d279132e505f1e498e8c865d4e9f2c8c975897,0x19c83b3f654817d0865f6e454683ad677b3c2a3a645154712,0xa37b031dc609076254d5abf6bb565b5b2bdb6f839c3e8c8a,0xeb647e080044a88ebf020f572438e5559edfb4068cc4c6d4,0xb92e1d055c3d1b7a31e91f0dc0e7f3e9b2c340f0d41c15d4,0x9cae3c749392407724c3fd79229dc4a9894032d52c88ba2a,0xdef297c1d7ae969056dde49d8cae5ad0d4e0c35a2eb9112b,0x2282746abbe6007ff70b6ffa88c29bcaeb7e25010dbdeba32,0xc671794352a74a65762c303ab46d59553921f1de5995cd5,0x1c22a5bd11c7b0d60cb27d62c5cb994d381e00f01c79aa450,0x2496a5c0ae61d0276ebd8fd506cc70b8ef316bb39ad15ba69,0x25a1676d983e0860ece649d05a97a9c00ffdc4ceac01d80de,0x1d1068a36cad1a3d3f140a98f1b762ec08eaa956b21757d5c,0x429e494fa939cbfc0a1642de511244239e09ff2d33193477,0x1df742f5d94901ddecb159ce889ecac4f883076a579aecd19,0x228e82fe6dc36f4cb8ae4c3a3ca60d8052390442773721eb2,0x55c7f64f35cbe43c497692979e9dfa7a07254ea07b5da2ff],[])] c3 rfl (by decide) p60_26 (by decide +kernel)
theorem p60_28 : Through 6 0 d60 28 := verified [(0,[0xe3e1776d2c6458672c9895bd3d21c656f0db9fe6630e73a0],[])] c3 rfl (by decide) p60_27 (by decide +kernel)
theorem p60_29 : Through 6 0 d60 29 := verified [(0,[0x2284d496fda05e4836d2a0a9efc73c3c13e5b7df51d777457,0x1088f2cc79adbea78e619d3ee3c72156fe76de48b95e15450,0x8246e02f098132645b9edf03c8d714e4128809f6c4f6917c,0xce068bdba48acb7b7fa36391051267812b7cd1168f523d3f,0x1795f2b0610d45291bdd8217c1acc4aafa9cf2d14235ac0a4,0x1cdcb3b64b9dc66fe7125edd285692180c73b40873493b8ad,0x16e5b907414b34fcc1ee091bada348adb56125e4786f8dd1d,0x4eb9eec760b68a4ab5f1509e59271cb354b36f007a505fe8,0x21f7a18a818c7d87fbb7ce400615c15b8dd0f7ba35516593,0x9e0ca7bd3f056ab9027c168ace62913ca80617e993d36197,0x792d43b33069d1e7fc775e3d783b871489ef6943e8e19428,0xf9422116f68cfd9bd8d46fe34816a3ec9ee5779f54cd8ba3,0x9bb6d76801b496613d531a7033e33622af900630694ad9f9,0x43c96db79318b7347a383fc539569bad4fcf974107cda7d9,0x165a85dda01270aadd261325819e55414961b7943d3f4c914,0x127781f7c3b84a5a479c84e9e54203d55404ab0510a1af2bc,0x21ccaf1f31616b2adaed31c0f9fe7043585065a4f1cb05b89,0x56880319be307050d5bcc2f5b928617c49aa7b5bf3ae3dad,0xa96dba9c533ddf179650c04a9f21a275a34f65eae11c9530,0x1fc3393f28f7e1e30360aec36b8816abc768974bbc645423,0xadb7eddd9438efdffdf67f7264c4244841c36b810b417d88,0xc0f06c9912ba933d6c532c29b304ac2af8e5c7d7f88417f3,0x6f7ea1de745292ba99b95debb64d0d9bea3bcaaeefda923,0x1d0fd2f7e46e8180632799f2352b4f55543bb2bbdd4d7da40,0x1262416b01dc407aa056d91696ba47c1d79b4791e67af6923,0x11bb63edae13d35f882465e79948d79aba1856259a37d7ef0,0x13640813342a4d29f22977ebba6cdb07211b815d19c585f60,0x135170c9c0ab2a28111ca1f5e0a39bc66080f2b8fb76dc1d,0x5058622bd2fb9dca9f5d54e26660e86e486aad081fbde01c,0xa43f67ed9143e55318f0278cce27013461c906fb5b91b809,0x211c8145dc6f7f42d01f2e01d2536b94888f633567d7fa8da,0x793c7d4b984561e653d27aa0104e950cd072a0f7403689fd,0x10946b5fe7786f72b092fab08383a6bfe11f2b82f71ef734c,0x1577fce2327f903e91b5c2b7f231ddc0ab030c1221d4d03eb,0x257f7d7ca033c1f1f8675d650eefb85d3d74592e381944512,0x2bd321d2a2eb22b027eb0d2f4636845a1b1a066b95769ad0,0x1aec756b0be6f6db458fc97a0dabdafe1bbd84d2f671edcee,0x1045e4b72955035cfdd42f8a7fc154a761f95aeeac8f794a3],[])] c3 rfl (by decide) p60_28 (by decide +kernel)
theorem p60_30 : Through 6 0 d60 30 := verified [(0,[0x25f288ec12922f7e3b98628a96a8a9d33955e8becdf600f5,0xed7b3893ad9bc9f2d83a8d3ac48cf51bfd92f37eb869fed4,0x211268ec920b2f7410da88868d10ac654367e6b8181a94cee,0x248e542a7551f75f96b36a9fabe6deceb26c455b61fe4d98d,0x63cc7bb2989763afaa355f862a3818d340763a4f7b1e9f53,0x26d8e6c8685407d0d3bae3af239cd3adfb265cb7d6258c687,0x9e633912b1cb1a11598020fc3df8976fe867459ff382f233,0x19b38a52f2ed5bb69f644e8e17ef69dcd4117737ba84ce5e8,0x12c4ff4e205c7dc634aeb631baf8df6d70b4723ca1ee75757,0x39279784ab9c3073ea54a8ddf8b854bf1758ba18613de002,0x414bcd9eaec60a067b0432f39876647abbd789e076b400df,0x228c44bc82edf41081e1e3da3e0379cc433c34d4eb22f7553,0x237e563e90f39fd0dad785e963122e8c18b86ec227ab9ebc7,0x5849908c99ab984722216c9e5bd015c7eec00f1d299a06d9,0x1f7052903fb94f2a5c6702fdb476408ceb0c9ddc36b52da74,0x266b58477fdbf2810b34576d1fb17849bcd2e1329b43e4eaa,0x2064f6ab8d5e6c7756c66b9e3ff5907a5ea9faeb971ddc35a,0x2e3726d210972a5d24e2f33de39fe0d59b2b6a82ad7238b1,0x1aecd15228cc527cdddfb3a474a3f1c08ab81ea8a3ccf8ea0,0x1d49ee88c7151846c7870e582021447abc8364ba297d416a7,0x10de87f30d3e273d23d7c1a628a083e0ae181a357326f5398,0x1dcb428282f87f05d6f070b790ba5a60c3fabfa4384cea011,0x2c375bb3968572ffb71b82b5f07da8ac7d0fb971e5f080a0,0x12986ff3e9ee721c570e90b3ffa18bb4684358515281033ef,0xe3a90294d348b7b5e5fa34cff6e96e9ff4759dfe3bbe1bd0,0x11b5dc1a694ab87a1ed3bc22eb297e0b9e1054184ce32fd9c,0x221dad90345b6d4a974485cbbdbf4ce5122711009db7ad013,0x16cb29344a269c75c8da8646c13ee67f706ff74baf2147691,0x1244b83fe68872ded234e567494e4731ef796689ee787b97e,0x1a826804a1b2ffa6f0b0994db15c5ad4dc5f937d4e70dbae,0xb8fb0b540b5dc85b92198e76e9aa6755d34ceae76656dcfc,0x2a8fc1758e87be3420dec2d233eeba55b685115a74b6c1de,0xac78a8c926257515fd8c87c653f01b38f4c660ed5a1c6186,0x5afc10f12648b0cf7525f9956f69debb25a33de8f020f647,0xeb59f5a69baa12ecd552b27cde764b22d1142eea3f4140ac,0xc2f74da0eecbb3e7c8c2ee9e33eda7a8017fd87316b00506,0x1b6d46a76a0fb446c7b4677c8bdfb7e1ddf1a11b71bfacab,0x138bf8c5ef680187c31f823a8c96516c249b057cd666f8b0e,0x19471a4234dbfd6737b196ee78982927757e3c700787bb32f,0x5ffe38164e7f69ea3a5aeb4858504bb7ed0e47df653f1d19,0x10f27ba85511673e3af1c7487dfc1ce91f29636e94b0fa69b,0x14e5d4fa7951911ee9d702b6b9f3a84a9a8c32a553f846e9e,0x10ce9c9394ed6757980ffbe689a23e369f77ddb742a575149,0x22763aeef796c1eaaa0f31852fab3394967658e1b20b495e8,0x1476d95941bef899ccb130393612ef490ad22fe2f5c85c643,0x257bc107f9afbf8ac981f878109e9ed04af7909b1707aacdb,0x1098721368d39e7175a09f606e6259711b080a7e0fc7714e0,0x1653a4da3b295b87713afe9e7e05363f2c607a92006c8ea1,0xa0211dce737fc4ffc18115c3ad3cbd265dea78bbd2cb4a8d,0x7884e65f2fbbd157672e6b66ccf0b3e25e1f33615c41b25d,0xacd31712387afd6683e5a350dff8a3b39ace2c1887c4a06b],[])] c3 rfl (by decide) p60_29 (by decide +kernel)
theorem p60 : Covers 6 0 d60 := verified [(5576,[],[]),(7624,[],[]),(7624,[],[]),(3528,[],[]),(3528,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(5064,[],[]),(5064,[],[]),(968,[],[]),(968,[],[]),(968,[],[]),(968,[],[]),(968,[],[]),(4040,[],[]),(3528,[],[]),(1480,[],[]),(1480,[],[]),(5064,[],[]),(968,[],[]),(968,[],[]),(2504,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(4936,[],[]),(4936,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(4936,[],[]),(6984,[],[]),(2888,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(6984,[],[]),(6984,[],[]),(2888,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(4936,[],[]),(840,[],[]),(840,[],[]),(2376,[],[]),(2376,[],[]),(4424,[],[]),(4424,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(5320,[],[]),(2248,[],[]),(4296,[],[]),(3528,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(2504,[],[]),(4424,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(4296,[],[]),(4680,[],[]),(5160,[],[]),(5160,[],[]),(5160,[],[]),(3112,[],[]),(3112,[],[]),(7208,[],[]),(5160,[],[]),(7208,[],[]),(5160,[],[]),(1064,[],[]),(3112,[],[]),(7208,[],[]),(5160,[],[]),(1064,[],[]),(552,[],[]),(552,[],[]),(552,[],[]),(5160,[],[]),(5160,[],[]),(3112,[],[]),(2088,[],[])] c3 rfl (by decide) p60_30 (by decide +kernel)
theorem p61_25 : Through 6 1 d61 25 := verified [(0,[0x21b0a8672e29652d65b9f1bdae1bf6c376b6833c11e90f,0x26d56ec797909585fc3ad0b2bde98398ad0a18f099fac3,0x26fe06b6cf1c54327b5fe66e27a2193dc7aadddee684b0,0x16149feac47ea2c25eb45d9e03cc7b85afb0e42ccc205e],[]),(0,[0x1c66dadaab5e0f31f1cc366a2453c06f9406afca7fe867,0x4b53d6513c65fe9ace5e83d86fd9b3adf8fa21362ff44f,0x4fa0ae20c0d2eff5a41240e2cb5d9c14483af3df0d27d9,0x175d19c44125e629782c7f4bab8d13843d1a04bd99dd22],[]),(6088,[],[]),(6088,[],[]),(4040,[],[]),(6088,[],[]),(6088,[],[]),(8136,[],[]),(6088,[],[]),(1992,[],[]),(1992,[],[]),(1992,[],[]),(1992,[],[]),(7624,[],[]),(7624,[],[]),(7624,[],[]),(1480,[],[]),(4552,[],[]),(0,[0x4ab5c8b3d559e35a5b5ddcee9ab5957b55d88d0d158035,0x5b450a99a7e590738397e3e13e69e3452bd5edb54af7cd,0x50eab3684746527109478e9b5dc7b81e3c4d8f2c2c6ea,0x3f16707320c9a3e03db99bd7189ca1dd83548e3fbd689],[]),(6600,[],[]),(456,[],[]),(6600,[],[]),(4552,[],[]),(6600,[],[]),(4552,[],[])] c3 rfl (by decide) (before _ _ _) (by decide +kernel)
theorem p61_27 : Through 6 1 d61 27 := verified [(0,[0x4f251674b61312998bd1f0dd5dfc17624fe484b6f223be,0x3ee6d437288b136e37bcd73707961557097389f709bd5d,0xec162fe3c0b94e10ba9a84ebeaf97c86a1ee2c6006a44,0xfb0c682bc3ee62ae9d54b8a0c170c6a0f594a58c5320],[]),(0,[0x53b6323c5bb843164c3b50d1589aab93f2d05325a1c06,0x5d4664dab5c13e2e0b4003cbaf647a189af9fa58c09d0,0x5c30b4d89db92cefe6311e75b4bb6fbf1c65a5f4c7c5dc,0x5772881617eacb89b82ead9f25e1c472b3aa964e7d6772],[0x387b6113524f3847501cc809914781c148ab1df84906,0x2dce4c185b15f8581c81188df19ad127f6115b1f6110,0x2cdb002122dc3f93dcda17a4c5f065cc82d958f4d5ce,0x2489739e28e69bccaa83532299232a068bb236bb2df8])] c3 rfl (by decide) p61_25 (by decide +kernel)
theorem p61_29 : Through 6 1 d61 29 := verified [(0,[0xf116f9d7baba8b964c2652909163ebe84f011272a0da1,0x17c1f6134b7d3b064ff321b04a856f2e82fe789462722d,0x51f01243537d4ee7fad7c58816932a4e77216d6b4cbd4f,0x51d1bcc59834839ecf0eaf7ae81f40d272e35ba3f254e3,0x9bd26df318b8a81f894e2ca44ecd75d0d225ddf24ee8d],[0x34a225ebd277eb0e246b69928a7ed45e1f54f9f079e8]),(0,[0x50318551693d272f00fa0f60e3b20492e6795039003910,0x355d97d5f746170bc3c4461ea5b9ab14f1265ba700cef8,0x3c85efb241c8d4dfdd3b9482f2b61a9bfe05e2b046d954,0x34cda9bedaeafa40264eb132a2b65dc113e9f20ec0f0e6],[])] c3 rfl (by decide) p61_27 (by decide +kernel)
theorem p61_37 : Through 6 1 d61 37 := verified [(0,[0x36429289a26706f74da499ea1b5a08601061ee5af164e6,0x2a09298003bd403ae8617ecc2666a3e5d32bd69d6ef399,0x1fb5f6a5bd5e499323133dd91f5b21753704cbc8721fb0,0x2c4648ac592edd50ceff7a1a06515cce79eea44b0e8356,0xd2199c7f260a3c20460a3071c8e39a9241f3768dc2a2e],[0x7b1d2bc9e71cbadad2e160bafbfccd53d56a8d05d5ac]),(0,[0x583ac4147ab30e1dbbca278cadcc9f5901635170d06939,0x3b9089384ce4817dd4d5f15825e510c290331b01d425af,0x366bf30b3859ab637998ef25617353d57bb1072c77e13,0x176aa141f30daaefe0bff564ba86b5ae3a608d6458fb12],[]),(0,[0x170f7e1374f93001bf5ec81cab5498b67acbe23cc21133,0x8892f067132184240f65420d804a634d5e640c9e4fabf,0xccdf190a841ddef8cb37d54c433b4ad648f2749275080,0x4e1810b4c59d9e4c037bbc1594c6021e1eb50b7a0500aa],[]),(5576,[],[]),(7624,[],[]),(7624,[],[]),(3528,[],[]),(1480,[],[])] c3 rfl (by decide) p61_29 (by decide +kernel)
theorem p61_43 : Through 6 1 d61 43 := verified [(1480,[],[]),(1480,[],[]),(1480,[],[]),(968,[],[]),(0,[0x4ec45a8755f8044656890a7301fe0da8df34f45b8b6b6c,0xe955c83529247f8ae446cacf0407bbc5644da056ff2dc,0x4aa37bfe771dc3807af3b6e8fbc883665321f9195e115a,0x68153223cf809ffa2a4d0d9874ed0b1fc6a3f03486f90],[]),(0,[0x213a3f30890988c50028efc1b6ebbc010451ae89db95d2,0x491feb4668dc188310b5375a25a0ec9f07c441c1ac5e74,0x55bef2ca77c27a7eb3b9e235f5cb5b0c02b51a0b00c95d,0x3783db47b7e6485ef3a6897be3b77c631ee43aa9f41fea,0x1649863a4b523ecd124cf16ccf8dd42b274c93bb484320],[0x9c8aa77e1056ad6a541923c8fc8246bff4a045de6d2c])] c3 rfl (by decide) p61_37 (by decide +kernel)
theorem p61_45 : Through 6 1 d61 45 := verified [(0,[0x4789867f156b92947af47e3530c91dbffe49a45124981,0x262b3849617b498a5da62bcb376c997bf968800305f72c,0xd2c4f05c8c1c17e460b99eedc92248c2337d91d415d8b,0x36235708fa1031f62ad165b1c53f225c1adf017e3b85ee,0x142861e708c14f69a496ef9f2a5d4aec0a66810a348b24,0x4f6b06491b64ee429406705ea7badfa75a234d479ebd18],[0x5af232fcc82b15dbb2d408a1ee325a56a1d4e2a05f91]),(0,[0x2a61aca58fae1448529ec3ff94939625038214c70a8fd6,0xd69244294a12a574bbd679c9c1c882a9b97c72b8e993e,0x19d4f300cc531a50ec204b24072bb83ac1cccd5a408d31,0x278681bf9d6c26564307dfbb323d560706ee566d168380],[])] c3 rfl (by decide) p61_43 (by decide +kernel)
theorem p61_46 : Through 6 1 d61 46 := verified [(0,[0x51b23bce85ef134156f25efcf3bdb40b0ea1f2b9bfde1c,0x5924d102b8fe05e65717f9a06541f1f1ab27f4b68a7f98,0x2396d7c472b2dfe65d9fd2f68debb4f8c57454050eaef9,0x2c1abc0525ab3beaa13b87740649523a4fc564f8944a3c,0x38d9bc22eb1364f2e0b9b7ed5d9073ed800a7f6b0507e,0x39ea9bbf1bb14180142d7b37437810bbf03cd9758f548],[0x7850d2dc93e8c6a7fdd4bb6f398a743f0f05e18c8f3c])] c3 rfl (by decide) p61_45 (by decide +kernel)
theorem p61_48 : Through 6 1 d61 48 := verified [(0,[0x159040b183aa0081bf0d21164bcef0ca2f7c16a16eb70,0x401b386f65a6942402589f1bdbe280d222956d8aa1eaf4,0x490cbe37d18513560c3abe184157b67d22d69e1f5a903f,0x56a653305c69c3c0b79f6ccd38c382ae942392ada31bfd,0x148c9e8c55ba71815a2265f0d1b47c00b23aa46ccc934d],[0x90412834b905ce0d043d33473b4981f2eef2ba8661dd,0x5e8b8a6c7865536044aa9c86af6d1625956cbbbdd9f8,0x4b6e3ae141437e907be6284792f76c91bb7ce866ad76,0x9c36d42e6cbf114a92b87990cb77b6a364d4e97aae9c]),(0,[0xd2610f0bcd2f181b3d6ccb6df6fe62408d61740ddc8d1,0x2674dd546cb3d9bdbedb79a040b831eb624488b9449528,0x51c602868005e3b09c5af0b0763a6618429e19c573a980,0x3f97046a2ed7aab65801188d49c394927b68b0f3baf3f0],[0x6715a8abc80c484f4d6a3ff8d19445aaff6a4420bc4c])] c3 rfl (by decide) p61_46 (by decide +kernel)
theorem p61_51 : Through 6 1 d61 51 := verified [(0,[0x4e8202712b78ba691f7bdda4ec326f156fc133a00ab077,0x3ee17e276833753ce9dda47075d7e0c0053095558d243b,0x4d386f0dc324bef284cf5c9fffd8b5b466578aacfb56a8,0x46065f5f41eb0795389290554fc3db725fab7522e8bc7b,0x58bc9aed183ae32fa67c5684991e0f6462d23b2e3aa879],[0x7eeb7e1bbf0ca6ced0dcf99db11bdb8c8ced11a07f67]),(0,[0x3c89312000e10e7efff86cb4e7487d08641a11a593fcb9,0x1db806d9448b70d7dd8be2c74adae709dbfa05255992cb,0x32468c53d2d3ef1ee2c013838bfead980e2d1323deda7,0x22d84d39a4fe344463abce7853f2f4368024d440d27a13],[]),(0,[0x231fc01fee17764dde0958d4f3e67ef6209daa157849ec,0x2cb52e09a841be4e22aa09b9627cdd8fd408270f52f86e,0x27ad22a42acf2f43e85489ac3df24c8b03a43d7dc8a570,0x4838a30ab0074c5a708b7227a5e215ce69c9696caf772],[])] c3 rfl (by decide) p61_48 (by decide +kernel)
theorem p61_54 : Through 6 1 d61 54 := verified [(0,[0x46ae725914a100a8d92cc14d45ca76e4365e9c96ac75da,0x268212613e1d9a68846a2c8b0d7c3e755d417799d0aa2c,0x2707d65bf1589f2faacbeef00ccce9f3a8c242a55c7749,0x4e9c2b4934485490e582c1e31b96a32fd7fb2c22470d9],[0x389096db381f31546701eac25c2db400cc662cc929a4]),(0,[0x45e181f56237b50a8cd2449f7cd333a7af5345254155c2,0x42cefc5e59fd87e1039f7794f47124e58f143a6eb7d3d3,0x56a55e78b71d77f9dd3577285a449bf6d47f050bf541ee,0x1198423a920b76c1919989af39fa8a757cbe7f64d6d4d9],[]),(0,[0x5ba0c781d76c76f68004024ba407ac77e1dd25a179110,0x39d9be8b930ce8d0dbd4144c1a39ead0cb29cbe89c8095,0x5b79081cf0aadaf45720e2b966e1cc5ef61cf67d4b0701,0x28d9d862a74f7cf1e21187e92722140a716fafd1154b31],[])] c3 rfl (by decide) p61_51 (by decide +kernel)
theorem p61_116 : Through 6 1 d61 116 := verified [(0,[0x178ec2075171b00e8e5836f96dbc0c0f8b025c4ad1441d,0x4d19a53994ac3a7060ef4c66b48a41fc38e8a0db9495a2,0x2a1cf485b81c5345ff1a616950e0a2e97b6c766e91306f],[]),(3528,[],[]),(3528,[],[]),(3528,[],[]),(7624,[],[]),(7624,[],[]),(3528,[],[]),(3528,[],[]),(3528,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(1992,[],[]),(7624,[],[]),(1480,[],[]),(2504,[],[]),(4552,[],[]),(2504,[],[]),(4552,[],[]),(0,[0x310f762e1239f45c2d364fb26bfb89d69ebe8f6b40a20f,0x4398f37c9b7455e176ba2bab2754a73d5c4ba161a196bb,0x5761ea16e0366ee75c3901459433238977bc6e78f0d24b,0x2a277b2648ae2d939f8d0985c4cdf12e869890fdc2e754],[0x6bd537fade244af56ff4126ea3956346610272740e52]),(456,[],[]),(6600,[],[]),(2504,[],[]),(4552,[],[]),(6600,[],[]),(2504,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(4936,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(6984,[],[]),(6472,[],[]),(6472,[],[]),(2376,[],[]),(6472,[],[]),(6472,[],[]),(4424,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(6472,[],[]),(6472,[],[]),(6472,[],[]),(6472,[],[])] c3 rfl (by decide) p61_54 (by decide +kernel)
theorem p61_150 : Through 6 1 d61 150 := verified [(328,[],[]),(6472,[],[]),(6472,[],[]),(2376,[],[]),(2376,[],[]),(6472,[],[]),(6472,[],[]),(6472,[],[]),(2376,[],[]),(6472,[],[]),(2376,[],[]),(6472,[],[]),(2376,[],[]),(4424,[],[]),(2376,[],[]),(2376,[],[]),(2376,[],[]),(6472,[],[]),(6472,[],[]),(6472,[],[]),(6472,[],[]),(2376,[],[]),(4680,[],[]),(4680,[],[]),(4680,[],[]),(584,[],[]),(4680,[],[]),(3656,[],[]),(3656,[],[]),(4680,[],[]),(4680,[],[]),(1480,[],[]),(0,[0x3ee1e3a0a4109a4f0dd6938640e1022fc95c03721ee742,0x3c62476e33cd1d916cf2fec7b1fb31ec546b939c4a10eb,0x2a110f65316f04e9e049ca13a941562d5c60537b034536,0x2a6d4a2af0d88b89ede3e789d21e9c429d1e0860877ddc,0x5b822361a67aec4f7afaad58ef71ec2acdc6b3aa96799c],[]),(0,[0x12092ebf1f0cf0003425ef199285fc28eb37b1beedf2e8,0x135f1b6b986785fba8af091331f600672fd768393109a9,0x39563b7cb10981515235b900cf75abea2a737515cc00ce,0x9b3da4ad03a0faf1b1b86aa6d0ae0c1a6b85d81d62faa,0x4ed1bfff115844745fa512a6feda83ef82cef11516d93],[])] c3 rfl (by decide) p61_116 (by decide +kernel)
theorem p61_153 : Through 6 1 d61 153 := verified [(0,[0x69bd535f0668c6148b7d0c2ae2e5e9e75ce9edec3f52c,0x2a0b0c1d46824f44b6c5fb2215bfbbc05cb768f833beca,0x22eda9df2703fed9f9bffadd5e60b7c080d52c62a13200,0xe82e123c62e35b62688b58d36b096571bb65698af1b22,0x193d3fc4a920007a42f5f8090dcc02d566ef3bc37c1c12],[]),(0,[0x4dcf6db49016d957da604231613a551c0434f121f199ac,0x4ea8e3e689faf9f1d855e06927b0e74491bdfe43961230,0x3264e81b56193b5e4020517d08a13819e36c9c62e0b5f0,0x286942ed22eebbd9cc7d9330400215527f68c60e6cdef4],[0x46268a65282925aed4e6bac1c36f7666b1f8f0de97c5]),(0,[0x18bf0c81996c012a51c9268b1043020f8f596e205c8817,0x305752391e79da2816ab63a80b73385cd76ed40f2311fb,0x395afb1edbac913dd31bd66a2bb62cbd8e6f8c1d71f0fa,0x2ace52760ef82581f555bab92138b7511983236a48208f],[])] c3 rfl (by decide) p61_150 (by decide +kernel)
theorem p61_179 : Through 6 1 d61 179 := verified [(0,[0x11a4e5fd8027162b63661e921ed24e7029fb6cf1d0b41f,0x1178da94e6ffabb4c2063373abae05b928d53e290d0c24,0x28b880bf24aa7f3d3e12fe26b3cfb3f18bc03d23358c2,0x1762e34723a0a94cdeeb726a51358a3804598d8db24801],[]),(0,[0xec36b35d25721dc66cb4e90c020351a44f05200aaa0a6,0x28433b034b90b2d8e62dad0c2fc668b4b03d5212445fe1,0x90e712d931d81600f04539df88f63226ecaa646f4ec23,0x13cd11a4227328a18f8f8d3f5252adfa33d3070945e015],[]),(4040,[],[]),(1992,[],[]),(1992,[],[]),(1480,[],[]),(4552,[],[]),(4552,[],[]),(0,[0x2253499785810c985059998011c1905dc82e591559dd90,0x21b971bfb6ca3f71dd17109fa79316b04c100666fe9288,0x6267eefde2af94f63121006866e633e44a391eb182f3d0,0x127282b5b0e53904f1db3d4ac3110dfa874ab5fe736567],[]),(456,[],[]),(6600,[],[]),(4552,[],[]),(4552,[],[]),(1480,[],[]),(6600,[],[]),(4552,[],[]),(840,[],[]),(6472,[],[]),(6472,[],[]),(2376,[],[]),(2376,[],[]),(6472,[],[]),(6472,[],[]),(328,[],[]),(6472,[],[]),(2376,[],[])] c3 rfl (by decide) p61_153 (by decide +kernel)
theorem p61 : Covers 6 1 d61 := verified [(6472,[],[]),(2376,[],[]),(6472,[],[]),(4680,[],[]),(4680,[],[]),(584,[],[]),(4680,[],[]),(4680,[],[]),(3656,[],[]),(3656,[],[]),(4680,[],[]),(4680,[],[]),(4680,[],[]),(552,[],[]),(3112,[],[]),(0,[0x32aa012205b70847d7c47e1386a651e06aaf73e0695925,0x58eaf220f6d11d450bbc8b88a12860ff39df4ee16dde5f,0x1881dfe4d63b5dde26bd369428fb32a2ecbc645e64d8ff,0x4dafed3d13b510f5faa13ea77e2b0535248e4b96c807c3],[]),(0,[0x192f23fdf30d5723c67cb711a349a251d23eb7ffb1b5d,0x30b639c674b51b220274a999db9d31f5876f8964b255c3,0x506a6ce8907983218b0b50a99d424a7bf48c65e0abf6f8,0x4a982060a8ade6282781565a6327da91b1bf490c6918fd],[]),(0,[0x1e68eea7f6b2f81ddf71b1dae0093123338621e9e09bac,0x51cd21b48ffc32b7efc86726017823dd1758aa78ccdff7,0x1b85a45d4084658462951117a078af7cfd8ec39d0b3bd4],[])] c3 rfl (by decide) p61_179 (by decide +kernel)
theorem p62_20 : Through 6 2 d62 20 := verified [(6088,[],[]),(4040,[],[]),(4040,[],[]),(968,[],[]),(0,[0x50d517eafcc6050c5d179a6312ac149247e08563894],[]),(0,[0xa8518f1d85c8381694d0d9551a838bc5479cd3b4a13],[]),(0,[0x56b421ac81647fffb038ed1d905e7b6d3f422426acc],[]),(0,[0x83c4b4bfe8cbd3f9ef438b5d903e8cc25fc1f02e832],[]),(0,[0x7c36183703905b66c3f3d9361c00c92028a067fda88],[]),(0,[0xba76185c8b2f86579c526fe715e96e866cc06c6f110],[]),(0,[0x226908ae5a18127b77f58ebece02af30aaccedde6f7],[]),(0,[0xc94574c0be08bc32cf7d54742be02005791ee39d8a],[]),(0,[0xa4096584092ef4018776e23e71e180c45a727ce0b50],[]),(0,[0xd4a4c3769196da57bb28ff426ead1dd636b74020398],[]),(0,[0xcf97db2d1afb6cda2a80947c0008671f965e8415901],[]),(0,[0x7f08fdff782dced99bf8e06895694862fdabf315411],[]),(0,[0x1ed92a434e1777d4ae13738bcee78cdb3d79148a600],[]),(0,[0x777406b3304654067777b772dea888d2478fcca6ac7],[]),(0,[0x85f5ff4542be6595567d8d7f593398de5b70778f5ce],[]),(3528,[],[])] c3 rfl (by decide) (before _ _ _) (by decide +kernel)
theorem p62_47 : Through 6 2 d62 47 := verified [(7624,[],[]),(3528,[],[]),(1480,[],[]),(1480,[],[]),(1480,[],[]),(7112,[],[]),(968,[],[]),(968,[],[]),(0,[0x63f92b88f1ee42b4bc8e7fb7d5565378bb22d11fc44],[]),(0,[0x773338db049fe24bff1ec1b0c4a5297ed22a9771df1],[]),(0,[0x53379f5d244cbcb91eba9114585b4303269a4cd1ca9],[]),(0,[0x13989c840f9d3bebc5752a4e6a6240a63bd26518a91],[]),(0,[0xa6c49181cc886955c10590b46a59b471621ebf97907],[]),(0,[0x84a49a00dca75401d0f98a4078f453c221363a47aa4],[]),(0,[0x2fb664c986d4d254faea90ebf17b78587a543272146],[]),(0,[0x6175ea01c89116c8c40cc8870333289872483856d34],[]),(0,[0xa174a5a1c9fc1bf32da6990e3bb0567b977bf5026f],[]),(0,[0x76531a7902d1ac66bcd03050f2835f850c422ed7339],[]),(0,[0x50c8bcdbb4d577d3f1b08c60dd95a79a748f11ef1af],[]),(0,[0x4c1b78ffe47b85fe92036f27fff7fcee29044f8b60c],[]),(0,[0xdbf4369dad1f117f6deae436ae92422c1066d17a46],[]),(0,[0x676c177bf83ce8082f40aae6cff8d66c012300d6c0e],[]),(968,[],[]),(840,[],[]),(840,[],[]),(840,[],[]),(840,[],[])] c3 rfl (by decide) p62_20 (by decide +kernel)
theorem p62_64 : Through 6 2 d62 64 := verified [(0,[0x8b15a440e8b79ecf7c387cf91579ce52852f9634739],[]),(0,[0x3d092f7a24f944aa9ecf4566ea5f3c445d0f8ce5fd0],[]),(0,[0x377814eb555277a351e194f5389807b6b64dbc44bc1],[]),(0,[0x5e598fa3fd65a39f78d9816d7d87d04889661389d53],[]),(0,[0x43f82abbef852dbbc7e9448d59e5f010986b9375a4c],[]),(0,[0x7333afb7a36012cbfeae75a0fb618b5a950026d5ed1],[]),(0,[0x6718d83ae5d7e58e36ec147ac0d0b83a25569b33100],[]),(0,[0x4bc9c73c6b8a24c50232bdc91004701fdb2c137e70],[]),(0,[0x52a9d2e257643acc98ae3231cd4f7ef13c71592e43f],[]),(0,[0x8bb4cc107f6d73a1089aab65efef76c6efe0ff714e9],[]),(0,[0x68e95808b21f66b4f90f84bb802b8a8cad0e7289688],[]),(0,[0x37869fd77edbeffcaf2dca7a085e422c94caf225e2d],[]),(0,[0x5fce5eedd11e31e7d219c094f17925f12d0c9a45546],[]),(0,[0xb2ed83d5f610bdbffffbe921c941750a81e58ef06d7],[]),(7112,[],[]),(968,[],[]),(0,[0xfd3d2fb018410269f6a1ca22d1da018ea34e4601c2],[])] c3 rfl (by decide) p62_47 (by decide +kernel)
theorem p62_79 : Through 6 2 d62 79 := verified [(0,[0x3597ae0ff59167fb2b6609c6387d81abef01186c999],[]),(0,[0x1ce173d611368d98bedd41aa0b3fd4f92d84fe808d1],[]),(0,[0x764ad0b00e2223557113d1ca8944f4c8a808ee33c25],[]),(0,[0xcd975351390cf69376105b326bc4f6272dcb8211892],[]),(0,[0xc154e874467fa4bfbdbc9e31760d439d0a239057c7e],[]),(0,[0x38801d28785f6f7a83a99b89ba1462dd4af9a2a11b4],[]),(0,[0x29cb965d5e6c2f2d034863ad15a75559798096a3547],[]),(0,[0x795b4ed21deaddea639d34aad74a24723359777af6b],[]),(0,[0x29d7026d6adee5baa8a11bf8df1d6374994be644c4a],[]),(0,[0xb80c9d40705ef0dd8d728ef03efff972e4d7995d731],[]),(0,[0xefa4fb95994b1f77600f71ef4baa89513d07e481a0],[]),(0,[0xd1abe82482d0d63e3a26aef4fe3db34117feed4aa3c],[]),(0,[0x68143245460f3fdbad1645d86897dd0fdeeff17b0e1],[]),(0,[0xb7260b7700b1fea0738a8b9d70807ae810001b16c79],[]),(0,[0x89694e8f7e1a42e75149acce3013b2bbaaf0fb6bb47],[])] c3 rfl (by decide) p62_64 (by decide +kernel)
theorem p62_111 : Through 6 2 d62 111 := verified [(0,[0x80d0ac040a8b940432c1c2254993ba84c8c3adf2b45],[]),(0,[0x9e058f0f9c664e2a336d7319a5bfe8bd5a4bef22db6],[]),(0,[0x60b019747e2f87f8df912365866060f2d2c259485c4],[]),(0,[0xe9e87ec278f46df49d31926b7aea4bcea2a53f1cc0e],[]),(6088,[],[]),(6088,[],[]),(4040,[],[]),(6088,[],[]),(4040,[],[]),(1992,[],[]),(968,[],[]),(1224,[],[]),(1224,[],[]),(1224,[],[]),(0,[0x8988b238a1623bed10ceda737e2ec3ce5ec19250741],[]),(0,[0xccb500da3b0f9d5c7e0f3324bbf2e25d2fce34c88bc],[]),(0,[0x148ec463f996a344e550ef62e67954fc5592bf32af1],[]),(0,[0x34d10f829fb3796a6e60682a654815b2de10a1eba99],[]),(968,[],[]),(0,[0x52d09a0b3e8edc3208babee05935b36658bdc800b36],[]),(7968,[],[]),(0,[0x74f2e3475693a25766100c2fdc97b70cd585bf016b7],[]),(3872,[],[]),(5920,[],[]),(3872,[],[]),(3360,[],[]),(3360,[],[]),(3360,[],[]),(3360,[],[]),(0,[0x63e18aebf04d89fc48fa3d3f6433103012ebe92e2ca],[]),(0,[0x507fa9a0db4b90f43dcf9d16fcd110bcbfec3606907],[]),(0,[0x50c30aac19b799a226d5c18426e1c0abfa0029bfd9c],[])] c3 rfl (by decide) p62_79 (by decide +kernel)
theorem p62_126 : Through 6 2 d62 126 := verified [(0,[0x699a6090e11f6ac06f9a6ec09d210b396f042f636b1],[]),(0,[0x68dcc8d20c719628d53389234d7099eedabc2beced8],[]),(0,[0x7c825b2b3e02dec9e1c1991ce4b7cb4748123585b00],[]),(0,[0xf9b614f5d36ba49f464e835c336036fdb3e00489a1],[]),(0,[0xda28e4c9eee29f9e8e65699bdb1d6e38f7f04646d64],[]),(0,[0x5ee52bfaded4e809663dd4ee7aeddd2c5d236a0ace0],[]),(0,[0x671a23d4f42e3518dd61de0b8647ffaea5014deaec0],[]),(0,[0xa5c063fb6b325342285d3a0395058a2a004251a33dc],[]),(0,[0x70eedfa2209d7b40e42a35b96add43df4923d657d9],[]),(0,[0xa357eab0a54d15bf08676a31042bb8a0dbf9ea0133c],[]),(0,[0xbfe92bdc9f811071be87057cf0e2a9ae176e75d30d6],[]),(0,[0x9a0fad371db2a4e079928ca3a49ef127dd011f2bef],[]),(0,[0xd30681d55262ff9b05ede151d291c942d4f02089fad],[]),(0,[0xcde3977e70a9ea2c7c99b3e9f13acd79221ef05e0f1],[]),(0,[0x5bfe9227c543ac315b4463e159328926a27dda38b5c],[])] c3 rfl (by decide) p62_111 (by decide +kernel)
theorem p62 : Covers 6 2 d62 := verified [(0,[0xb2a41d519eedbfec567fe3218bfcba0ea746feb8dbf],[]),(0,[0xd25d9683daccea0410fc8b7143742df7021f5d724ed],[]),(0,[0x60071263010a8472632948d3942960dc15c24784381],[]),(0,[0x2b865fc60b503a03b8ff9f8fef81b92dff74de70171],[])] c3 rfl (by decide) p62_126 (by decide +kernel)
theorem p70_100 : Through 7 0 d70 100 := verified [(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(159,[],[]),(14280,[],[]),(14280,[],[]),(14280,[],[]),(175,[],[]),(22472,[],[]),(22472,[],[]),(14280,[],[]),(14280,[],[]),(14280,[],[]),(14280,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(14280,[],[]),(22472,[],[]),(0,[0x78ae5515b5cdd799c934a4dc769ede9c6a039186d4fdc7,0x441f47cb6e3af414bc083263161bda983ab39b833b1e891,0x17ca961f5bb9de280424f42762ca3654bfe321602727fca,0x39e501524b7cd813a289bc06b1d5d058a7b60d5a205886,0x330fe95468bf4399476bc2202f2773226a88d5404d565a0],[]),(30664,[],[]),(14280,[],[]),(14280,[],[]),(14280,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(20424,[],[]),(20424,[],[]),(20424,[],[]),(20424,[],[]),(20424,[],[]),(28616,[],[]),(20424,[],[]),(20424,[],[]),(20424,[],[]),(20424,[],[]),(20424,[],[]),(4040,[],[]),(4040,[],[]),(4040,[],[]),(4040,[],[]),(4040,[],[]),(4040,[],[]),(4040,[],[]),(4040,[],[]),(4040,[],[]),(4040,[],[]),(4040,[],[]),(20424,[],[]),(4040,[],[]),(4040,[],[]),(6088,[],[]),(20424,[],[]),(4040,[],[]),(4040,[],[]),(10184,[],[]),(32200,[],[]),(7624,[],[]),(7624,[],[]),(19912,[],[]),(28104,[],[]),(7624,[],[]),(7624,[],[]),(26056,[],[]),(9672,[],[]),(9672,[],[]),(26056,[],[]),(26056,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[])] c3 rfl (by decide) (before _ _ _) (by decide +kernel)
theorem p70_240 : Through 7 0 d70 240 := verified [(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(5576,[],[]),(32200,[],[]),(15816,[],[]),(24008,[],[]),(15816,[],[]),(15816,[],[]),(15816,[],[]),(7624,[],[]),(7624,[],[]),(15816,[],[]),(15816,[],[]),(7624,[],[]),(7624,[],[]),(7624,[],[]),(7624,[],[]),(7624,[],[]),(7624,[],[]),(28104,[],[]),(19912,[],[]),(28104,[],[]),(3528,[],[]),(3528,[],[]),(28104,[],[]),(3528,[],[]),(3528,[],[]),(3528,[],[]),(26056,[],[]),(159,[],[]),(17864,[],[]),(9672,[],[]),(9672,[],[]),(26056,[],[]),(9672,[],[]),(17864,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(7624,[],[]),(1480,[],[]),(17864,[],[]),(26056,[],[]),(1480,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(26056,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(17864,[],[]),(26056,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(29640,[],[]),(5064,[],[]),(5064,[],[]),(25544,[],[]),(17352,[],[]),(17352,[],[]),(17352,[],[]),(17352,[],[]),(17352,[],[]),(17352,[],[]),(968,[],[]),(17352,[],[]),(17352,[],[]),(17352,[],[]),(9160,[],[]),(25544,[],[]),(9160,[],[]),(25544,[],[]),(25544,[],[]),(17352,[],[]),(17352,[],[]),(17352,[],[]),(20424,[],[]),(20424,[],[]),(4040,[],[]),(3528,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(5064,[],[]),(17352,[],[]),(17352,[],[]),(17352,[],[]),(16200,[],[]),(31560,[],[]),(31560,[],[]),(31560,[],[]),(23368,[],[]),(23368,[],[]),(31560,[],[]),(15176,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(23368,[],[]),(16200,[],[]),(16200,[],[]),(15176,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(16200,[],[]),(15176,[],[]),(6984,[],[])] c3 rfl (by decide) p70_100 (by decide +kernel)
theorem p70_380 : Through 7 0 d70 380 := verified [(6984,[],[]),(16200,[],[]),(15176,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(13128,[],[]),(13128,[],[]),(13128,[],[]),(13128,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[]),(25416,[],[]),(9032,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[]),(25416,[],[]),(25416,[],[]),(9032,[],[]),(25416,[],[]),(9032,[],[]),(17224,[],[]),(25416,[],[]),(840,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[]),(17224,[],[]),(25416,[],[]),(25416,[],[]),(9032,[],[]),(9032,[],[]),(17224,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[]),(25416,[],[]),(9032,[],[]),(31560,[],[]),(23368,[],[]),(15176,[],[]),(19272,[],[]),(17224,[],[]),(9032,[],[]),(9032,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(31560,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(15176,[],[]),(31560,[],[]),(6984,[],[]),(6984,[],[]),(6984,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(9032,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(9032,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[]),(25416,[],[]),(25416,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(18760,[],[]),(10568,[],[]),(26952,[],[]),(10568,[],[]),(18760,[],[]),(2376,[],[]),(2376,[],[]),(26952,[],[]),(26952,[],[]),(2376,[],[]),(26952,[],[]),(18760,[],[]),(26952,[],[]),(26952,[],[]),(29000,[],[]),(12616,[],[]),(12616,[],[]),(26952,[],[]),(26952,[],[]),(18760,[],[]),(2376,[],[]),(26952,[],[]),(18760,[],[]),(26952,[],[]),(26952,[],[]),(18760,[],[]),(18760,[],[]),(26952,[],[]),(2376,[],[]),(2376,[],[]),(26952,[],[]),(26952,[],[]),(18760,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[])] c3 rfl (by decide) p70_240 (by decide +kernel)
theorem p70 : Covers 7 0 d70 := verified [(18760,[],[]),(18760,[],[]),(18760,[],[]),(18760,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(26056,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(18888,[],[]),(26952,[],[]),(23592,[],[]),(23592,[],[]),(31784,[],[]),(23592,[],[]),(31784,[],[]),(23592,[],[]),(31784,[],[]),(23592,[],[]),(9256,[],[]),(17448,[],[]),(17448,[],[])] c3 rfl (by decide) p70_380 (by decide +kernel)
theorem p71_116 : Through 7 1 d71 116 := verified [(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(159,[],[]),(14280,[],[]),(14280,[],[]),(175,[],[]),(22472,[],[]),(14280,[],[]),(14280,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(0,[0x33460310af6209d9da718f57188b6ddcd6f93f373e4d],[]),(20424,[],[]),(20424,[],[]),(20424,[],[]),(20424,[],[]),(4040,[],[]),(4040,[],[]),(159,[],[]),(175,[],[]),(14280,[],[]),(231,[],[]),(175,[],[]),(14280,[],[]),(14280,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(6088,[],[]),(159,[],[]),(10184,[],[]),(10184,[],[]),(18376,[],[]),(175,[],[]),(26568,[],[]),(18376,[],[]),(18376,[],[]),(221,[],[]),(1992,[],[]),(221,[],[]),(10184,[],[]),(0,[0x54a353650b994aaa9e179ccc886572098da28bb80ef6],[]),(18376,[],[]),(10184,[],[]),(18376,[],[]),(18376,[],[]),(10184,[],[]),(10184,[],[]),(6088,[],[]),(18376,[],[]),(6088,[],[]),(6088,[],[]),(10184,[],[]),(10184,[],[]),(9672,[],[]),(26056,[],[]),(9672,[],[]),(26056,[],[]),(26056,[],[]),(9672,[],[]),(29128,[],[]),(29128,[],[]),(29128,[],[]),(29128,[],[]),(12744,[],[]),(125,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(24008,[],[]),(15816,[],[]),(15816,[],[]),(183,[],[]),(231,[],[]),(15816,[],[]),(15816,[],[]),(7624,[],[]),(7624,[],[]),(7624,[],[]),(19912,[],[]),(28104,[],[]),(3528,[],[]),(17864,[],[]),(1480,[],[]),(26056,[],[]),(0,[0x6aeae0409f364addc9ebbd86c79c7ffc8ea6ba72880c],[]),(159,[],[]),(17864,[],[]),(26056,[],[]),(221,[],[]),(26056,[],[]),(17864,[],[]),(26056,[],[]),(9672,[],[]),(7624,[],[]),(7624,[],[]),(9672,[],[]),(17352,[],[])] c3 rfl (by decide) (before _ _ _) (by decide +kernel)
theorem p71_240 : Through 7 1 d71 240 := verified [(17352,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(0,[0x9e611ad5ddbd6820a4fdf7f2a590a4782fbb022d5211],[]),(159,[],[]),(183,[],[]),(183,[],[]),(3528,[],[]),(3528,[],[]),(15816,[],[]),(28104,[],[]),(15816,[],[]),(28104,[],[]),(3528,[],[]),(3528,[],[]),(159,[],[]),(243,[],[]),(3528,[],[]),(3528,[],[]),(15816,[],[]),(15816,[],[]),(183,[],[]),(9672,[],[]),(9672,[],[]),(159,[],[]),(26056,[],[]),(9672,[],[]),(9672,[],[]),(245,[],[]),(1480,[],[]),(221,[],[]),(26056,[],[]),(9672,[],[]),(0,[0x1917c5cb4ad84de1a464d390e19f7186237e03ebdfb5],[]),(9672,[],[]),(183,[],[]),(26056,[],[]),(9672,[],[]),(9672,[],[]),(26056,[],[]),(7624,[],[]),(9672,[],[]),(9672,[],[]),(9672,[],[]),(26056,[],[]),(9672,[],[]),(3528,[],[]),(3528,[],[]),(221,[],[]),(1992,[],[]),(9672,[],[]),(9672,[],[]),(26056,[],[]),(9672,[],[]),(3528,[],[]),(26056,[],[]),(18888,[],[]),(2504,[],[]),(27080,[],[]),(12744,[],[]),(4552,[],[]),(29128,[],[]),(12744,[],[]),(14792,[],[]),(27080,[],[]),(18888,[],[]),(27080,[],[]),(14792,[],[]),(125,[],[]),(22984,[],[]),(18888,[],[]),(18888,[],[]),(16200,[],[]),(16200,[],[]),(16200,[],[]),(16200,[],[]),(16200,[],[]),(13128,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[]),(840,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(17224,[],[]),(25416,[],[]),(16200,[],[]),(16200,[],[]),(25416,[],[]),(25416,[],[])] c3 rfl (by decide) p71_116 (by decide +kernel)
theorem p71 : Covers 7 1 d71 := verified [(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(840,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(25416,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(8008,[],[]),(8008,[],[]),(4424,[],[]),(26952,[],[]),(26952,[],[]),(2376,[],[]),(26952,[],[]),(2376,[],[]),(26952,[],[]),(26952,[],[]),(14664,[],[]),(14664,[],[]),(31048,[],[]),(22856,[],[]),(14664,[],[]),(26952,[],[]),(26952,[],[]),(18760,[],[]),(8008,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(20040,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(4040,[],[]),(6088,[],[]),(10184,[],[]),(26056,[],[]),(12744,[],[]),(4552,[],[]),(29128,[],[]),(12744,[],[]),(125,[],[]),(29128,[],[]),(9672,[],[]),(25416,[],[]),(25416,[],[]),(840,[],[]),(2376,[],[]),(26952,[],[]),(26952,[],[]),(26952,[],[]),(4680,[],[]),(20040,[],[])] c3 rfl (by decide) p71_240 (by decide +kernel)
theorem p80_13 : Through 8 0 d80 13 := verified [(0,[0x1631a52951849c73be451c093a186db90a151a1e0729],[]),(0,[0x3a12a4f1f4a92b1df3c1caec4a26eaf25962c99477931],[]),(0,[0x20d6e6cd6e7a19374d641e0ae1976a2ce3f2297e79ee7,0x5aaf2637cd1f9c06da447e9c6ece434743e6ee5de192c],[]),(63,[],[]),(0,[0x3cd5b4293abec32b1d4ba3ca65371e8d151e88396514a],[]),(0,[0x1abf9682d11787dd1146937a900f6d279602a173f0c97],[]),(0,[0x506c534f43d32f1fa213a9d13b1114a7bb22997f97a13],[]),(0,[0x40fad3cd84fcd321b6e14645bdb18acea2bffca8ad0e0],[]),(0,[0x1b01d2fb6cc3eb4bdba953e61e07c02e4b08b18466bd7],[]),(0,[0x3f728f53fb20470124a2e474a66c2ab66adc57a0592db],[]),(63,[],[]),(0,[0x696e93d63eeca330aa9d1af539e843b08824b5f9f9b00],[]),(0,[0x248a670c64bd2d162cc8f85ab6fc43fa01e46de2ed456],[])] c3 rfl (by decide) (before _ _ _) (by decide +kernel)
theorem p80_33 : Through 8 0 d80 33 := verified [(0,[0xf237de397b45e10da19dfbf0fde7390ed959f1ee4b55],[]),(63,[],[]),(0,[0x21b06a12a5977a0f2b1fdf93908f85fbf65854ae7b98c],[]),(0,[0x3f76d65ec0f49c8014319fe2d54d61e3431ae7bd453ad],[]),(0,[0x2be6fc645a2b7d160f8bcfe917c318747825c60f7573c],[]),(63,[],[]),(63,[],[]),(63,[],[]),(63,[],[]),(0,[0x79aa0918ada211ba3f2e2cf3e0f9f2b00e163556cd0ad],[]),(159,[],[]),(159,[],[]),(159,[],[]),(0,[0x6ac284028ce8da03be722f78bbb75565e7e068ade3541],[]),(0,[0x3187e68a0b1c7a3bb70f4d1909edef8a7a6f2ebc8305f],[]),(159,[],[]),(0,[0x5e9c6c9846a9e5682e9eb4f7e6896cc7aacff127ba8f],[]),(0,[0x5b8860297f3df8e71ead9176486c0a798caa7788e9b3b],[]),(79816,[],[]),(0,[0x3b08d1811df1cf738af9710a51d84a7e6291cb9994e4f],[])] c3 rfl (by decide) p80_13 (by decide +kernel)
theorem p80_48 : Through 8 0 d80 48 := verified [(0,[0xf1d1e38671cb779ef49944081ba12ade586ba019a911],[]),(14280,[],[]),(0,[0x22713025be132a7e5ef17e679adf88d2699267b2dd500],[]),(79816,[],[]),(0,[0x26c828f9ec3cac10f7dd49bede98fe90bdb8ede2378eb],[]),(112584,[],[]),(0,[0x5e35e9bd6f130da06b74d05ade5378a9417e9a201fb1f],[]),(0,[0x2bfe5ac7a2606b607013d983a92acb8a442e6ccfc6c6a],[]),(0,[0x383beb0d8312ad6ad01aa96fd1647e2771033ea3a7425,0x617af1b2ee8d248c032acc0fecf40e72155fa672b12a3],[]),(0,[0x28afdfca99ee48efb8e92adead45fbaa9db56bcce71d2],[]),(14280,[],[]),(14280,[],[]),(0,[0x1a1b5c5f1b83510846ce5c8b5e9a2a98123513c2a10f4],[]),(0,[0x267efc6dbadc2c9eb92129c40774593a7b2205e779536],[]),(0,[0x4a8431bce68cfa66ccc74b31cbface757b65342815c1f],[])] c3 rfl (by decide) p80_33 (by decide +kernel)
theorem p80_65 : Through 8 0 d80 65 := verified [(0,[0xf14cb929a070ea712ed450a8b1feaf0041147ff07317],[]),(79816,[],[]),(0,[0x42120330759d2509f7f7599314e9ce8150e9c7520649f],[]),(0,[0x6b9c615b5da879e09c8a1072024aa80d9f675c442a91d],[]),(0,[0x1ce9e4ef3a5c814b3a20375c8737d4ee6066ba83cdd70],[]),(0,[0x4851e1b3978009babb5ebbc5e0e34a1caff73617f3a43],[]),(175,[],[]),(0,[0x35e3eac4a02229e62823688e9f0c339f907c816cad210],[]),(0,[0x133793e27c67b3ef2a928cdb0f8989d299c61ce26b5e2],[]),(0,[0x7255137ec9c540517412690584ea4d9a0fc11678e9b7f],[]),(0,[0x26296fd6832150bb6209b00aba1bb0c20e963c5f6ba68],[]),(0,[0x5ef4534087e17fc5a498b61cd5f73638b4a07e742ee7c],[]),(175,[],[]),(120776,[],[]),(120776,[],[]),(120776,[],[]),(0,[0x3ba8bc3102338598e9acc0d8d312d25d3e08dde867afc],[])] c3 rfl (by decide) p80_48 (by decide +kernel)
theorem p80_81 : Through 8 0 d80 81 := verified [(47048,[],[]),(0,[0x1e0160361949221cbb58c87d18db459afa4a654d2963b,0xaebb9c9a1bbdeeb09e563cf368b0d5117981dae1ca0c],[]),(79816,[],[]),(79816,[],[]),(0,[0x10989f436614f45fc6bb021c9b2f5249acef7c5d8195b],[]),(0,[0x53add21ed38c6369854638a7a2bbd823cac1f56984aa7],[]),(0,[0x28c4800b649f73fe606f83d09ecf0940c7a1856356070],[]),(0,[0x57473094b757eb14ee6c181fc2a99e247848e5c5e520b,0x3b9cd20ae9fab4292fb0e97afccd91472913147c6d650],[]),(0,[0x5b885eca6d695ed8255ace0077dfb56bd97b3bff6eaa3],[]),(0,[0x5aa1ac28b833706ca0bcba2f34b8c61223745120f3b83],[]),(287,[],[]),(79816,[],[]),(112584,[],[]),(112584,[],[]),(0,[0x56dd23361236dce83a1fcb749f7408eb83f4dc0194513],[]),(0,[0x5bd55c5a8db4dae878568e2b182abb11204ebcaf3ce0b],[])] c3 rfl (by decide) p80_65 (by decide +kernel)
theorem p80_95 : Through 8 0 d80 95 := verified [(0,[0x4f5e5729e914dbf00d1a0689fdf523c670c12aeb69f4e],[]),(0,[0x547e9e8926ddd9490044116b7deaa3ccc5c785cd096ac],[]),(0,[0x4811a88978569e5ff80065201c91c927932c161b055d3],[]),(0,[0x2d2cb0ca440054500f3b44a7f97db2dfdda90baee3710],[]),(0,[0x20bbc67af1c55cf9a188cf9514d8cff477b92010ad461],[]),(79816,[],[]),(0,[0x19c21064c476c7fe4a05ec8809900182673abdf20d096],[]),(0,[0x6764ba3583795b0bda2904b93ca4d34958b09bb3f56d3],[]),(0,[0x41fbbe1e9979911a820cc6f1a043147984a206affaed5],[]),(0,[0x78fa15bb2c255db182f8f23d20dc42c55b4041be48e3f],[]),(14280,[],[]),(14280,[],[]),(0,[0x617c2d36944b94547ae9870ea21ead549d2363773f720],[]),(0,[0x618ba4e9b023e92a7ae693d2e13d50827896337c9b6d4],[])] c3 rfl (by decide) p80_81 (by decide +kernel)
theorem p80_112 : Through 8 0 d80 112 := verified [(0,[0x2cb1cb39ebc9ba6d353b943b96c0aaa71777ee3633d24],[]),(38856,[],[]),(0,[0x3bc180702fcd36201fd7f3e99be74a7176b3c9f840b87],[]),(0,[0x66f64cae86a669ded2117fd8d8a97ad4ebd087e921f53],[]),(0,[0x2e7b330dc5c5794059deed3965df6f28ce2bf776dae3],[]),(0,[0x745c0fb1be96886961544ab385e0e59b2016966c2553],[]),(0,[0x20272da7a32921d9c3d66726db68493c589b427e5e274],[]),(71624,[],[]),(104392,[],[]),(343,[],[]),(104392,[],[]),(0,[0x3e8bd9b7219fd20d8e9bb6004b7553b00726b1643433],[]),(0,[0x417c88cbdc33a3aef37170b04612a44e8d67caa99523c],[]),(0,[0x97382f5b3bf9d838ccedb5944ccb4951464511037b5b],[]),(0,[0x3dccffa22e1239d60cbdd23825dc859013c8e03928990],[]),(71624,[],[]),(0,[0x6c1773a91e21083c3a4658c9920d3d273bd7d095a0d6d],[])] c3 rfl (by decide) p80_95 (by decide +kernel)
theorem p80_129 : Through 8 0 d80 129 := verified [(6088,[],[]),(104392,[],[]),(0,[0x21e64c40c6537f97af87cb0c8dc7011d4ac5e6b9e34df],[]),(0,[0x63c9e0ff1e9d030b802be4da7c961e55191fdd872e63c],[]),(0,[0x4a8fc597424d309cf4383cb6ee2f9333ee60e975607f7],[]),(0,[0x280bf66aacb62defc1337c647b8c3b70e5af69b8f64a0],[]),(0,[0x1e21ed30284f78004c5ca2e2a17376faccc663a187d85],[]),(0,[0x5bbd146ff8773b7649e5311e89f1ce3067ede46367781],[]),(104392,[],[]),(0,[0x6a3c6c6626a038881e9601aa60186d086b9e74488e728,0x725ad1619c8ccf74a2df414c333692303f2b0cd76791],[]),(287,[],[]),(0,[0x213edb0fa778a005e52045b62648db9915b08a962d2a5],[]),(38856,[],[]),(0,[0x747d07311738a1a766a47a3368c736c78c164791fa362],[]),(0,[0x221f78e19b9eadcda4f32b478ab48ff231d92369c33d0],[]),(71624,[],[]),(71624,[],[])] c3 rfl (by decide) p80_112 (by decide +kernel)
theorem p80_146 : Through 8 0 d80 146 := verified [(0,[0x13f971be56080f1b733be52e03ec0f9ae86f8ca786abe],[]),(6088,[],[]),(0,[0x59ac04b2018f9486b262653d6c152e390b1fef102a140],[]),(0,[0x1ffc83daa1ce2cc5bbaaa4947fa07d5179f5eaf1da99d],[]),(71624,[],[]),(0,[0x3bb04209ecd43897af0b4323bda7e030e90a442ce20bf],[]),(38856,[],[]),(38856,[],[]),(0,[0x68e091175ac46dae6ebf544646216e079e5f200569963],[]),(104392,[],[]),(0,[0x47d05e57354334c05477066b50c2af9ce81dcd7d3d537],[]),(38856,[],[]),(0,[0x61aacb5f8a73d710f820f3dda3e599f43bca4a59d64e6],[]),(0,[0x4f37779aa35234d08169005d26e0665cf66fdfb7a0916],[]),(104392,[],[]),(0,[0x4e9ae1bfd99d5449b5e51509eb2074c656676ed55f3fc],[]),(0,[0x43fd2893595333041597ba351d72845ea792cb0986ffd],[])] c3 rfl (by decide) p80_129 (by decide +kernel)
theorem p80_163 : Through 8 0 d80 163 := verified [(0,[0x688dcd80639b2b6443fb17f6466b7184d4868d61ac4fd],[]),(0,[0x73a505fda41c28fc39581063565cbcc6f8b354e4ea16b],[]),(0,[0x572f4610580baa5b1f62e58ce399a0f73fff9c1030b32],[]),(38856,[],[]),(0,[0x3fb790800aa85e8571dac2652e7909ee64afc866d3aad],[]),(0,[0x817ed459788400a8af480b5a3ee4f1c4b5cba36451c31],[]),(287,[],[]),(0,[0x109b5d76a9843b8a6857928678796c44f32530138a830],[]),(0,[0x3e3301ea598b05d43abaade1c544d84103369a0f93cec],[]),(0,[0x4cd690d50ccadc46b39494cdbb740bff2fbcf9d10e921],[]),(14280,[],[]),(14280,[],[]),(0,[0x79a1db694b26b79b304af155c90f5652b7311cfb4e830],[]),(79816,[],[]),(112584,[],[]),(0,[0xad7130ead1df261aaf396214e2f1622e7e0c95972f8b],[]),(0,[0xf49971e6cf51fa89f08a9760a97a6da1f6328929562c],[])] c3 rfl (by decide) p80_146 (by decide +kernel)
theorem p80_180 : Through 8 0 d80 180 := verified [(14280,[],[]),(14280,[],[]),(0,[0x6774aac601cf1de84f88a3b9d300d206c097975e03e9],[]),(0,[0x211fdc738c300bcb3af7c8dafd567bdcbd82a12800ae3],[]),(104392,[],[]),(0,[0x2776d1dbec6dc1446194c17cba77e3fd594ab21dfe7f0],[]),(0,[0x5b86f4b493ae269d1401097230ed9245074432bbb4f58],[]),(0,[0x6af4bbe947ad330167a0a6ac6b4a57f95ae3a2c3e44f4],[]),(0,[0x74e938d030e185b64ebcf85ecfa4ea4fb251308aa9630],[]),(0,[0xd093a62941a75c639a643b27faeb4b931e66d5ad1220],[]),(0,[0x706428630f65ded9a3f739354c764176c2c2e8674ea25],[]),(38856,[],[]),(14280,[],[]),(71624,[],[]),(0,[0x79deb7cad60035ce98c40c50ef7b1618e781520d5f120],[]),(0,[0x573cdbfbbc272e8d76a99bd9c80c0c59130c39d2241aa],[]),(0,[0x21cf15388a1d87380f09db76e6f43922aeb5fb57b5e24],[])] c3 rfl (by decide) p80_163 (by decide +kernel)
theorem p80_197 : Through 8 0 d80 197 := verified [(38856,[],[]),(0,[0x8351858c4a9d9db40c446c37cbf528facefabfc3771a],[]),(38856,[],[]),(0,[0x3836fe3981f55c6f70c6622da41aff526fd8cce8ffe7f],[]),(0,[0x61875a0ef92801e4e75e110849e71f5249fcd06c12598],[]),(38856,[],[]),(303,[],[]),(85960,[],[]),(118728,[],[]),(0,[0x4f4c40b3fad6c3c9de052e8235e5914e475f1b9ce5144],[]),(118728,[],[]),(0,[0xad6ea94e296c65c88f30fcbf6e4d03ac9d25b22b053a],[]),(0,[0x66cce58540d80971dd247e2afcefe347b855172592fec],[]),(0,[0x2ae22aa2211819abed72d614ae617ae26661a19e2a86b],[]),(0,[0x5a2d00c76dc34cdc6a48f4a43a10fb0e94bc315abaa9f],[]),(0,[0x5de482f5822a995cef65d05c1abb2af3cead4889f868c],[]),(0,[0x2899427dfc227b5c5eef80e88f1a0ebfdae18b6ef6ad3],[])] c3 rfl (by decide) p80_180 (by decide +kernel)
theorem p80_213 : Through 8 0 d80 213 := verified [(0,[0x426c1a2c181c885e91df3b1c32b6d39f97fde7698837],[]),(0,[0x6d009a4b08d3296bc329d9c6982ccdd066f6935505831],[]),(85960,[],[]),(0,[0x4a1500065566c3ec4ae086899c9ce1d060a603fd5f075],[]),(0,[0x33a39e78450180102f9b03a524e57c9f25325518608b4],[]),(0,[0x3cb445eeb3ed5bb5ea007a1fb5e95e84880646cae54e],[]),(118728,[],[]),(0,[0x4e84811ed213125de97772a4530427a3c520b9daec886],[]),(53192,[],[]),(0,[0x3f9332324c497f09deef13903d2a631db1ddb68d059d3],[]),(53192,[],[]),(0,[0x1f4ebf234fb142f35e595bbf47c21472207e14667c369],[]),(0,[0x6818d5991c0f6935d058638d3ed3c2556ce6e9e9ba78b],[]),(20424,[],[]),(0,[0x63c7c01f946ba0b2fcdb5aec1a58ae8fbf19de6a053bf],[]),(0,[0x343fe0f381d97122aa36484681d3e45d6a36c175fb7ae],[])] c3 rfl (by decide) p80_197 (by decide +kernel)
theorem p80_233 : Through 8 0 d80 233 := verified [(0,[0x3ff88a49fce7a16ef45533707a2fe82e5f76a25719243],[]),(0,[0x5b95c88f8250acf91bb01a21c334de7317198b86a2d83],[]),(287,[],[]),(0,[0x548c13c33bb58f6e6571cb0fdc2099c1417d5c132f09c],[]),(53192,[],[]),(53192,[],[]),(0,[0x4869d7de2283ddf2151dabbc0695ce74a105f80b46e15],[]),(0,[0x3ddcbfe17109ecf398c5a489987179445c3b4a8cf6d87],[]),(0,[0xd224f3e2d8db3d42f50fa0811d063bfb5529816ebc5e],[]),(0,[0x698056a5fe7a522d9af7e22a6d76274a9f1f5fd27b84b],[]),(0,[0x2c2e1b0bb6812303b5a216c965df5e7559d364eee8491],[]),(0,[0x3996c4165d95690415ef5e469f2732eefcf81a71939dd],[]),(94152,[],[]),(53192,[],[]),(53192,[],[]),(94152,[],[]),(118728,[],[]),(79816,[],[]),(0,[0x5a1d94c08f08562a1b0eda5ff16c88260556bfd57b203],[]),(20424,[],[])] c3 rfl (by decide) p80_213 (by decide +kernel)
theorem p80_254 : Through 8 0 d80 254 := verified [(118728,[],[]),(0,[0x2f1cbc7537ba8042acc6b7eedeb4a96750850c47db8d3],[]),(69576,[],[]),(0,[0x41124ce6452c11acdfc2edf15f8f323912696b2d69bad],[]),(69576,[],[]),(303,[],[]),(102344,[],[]),(0,[0x68913122193928d42f432019c6eb4fea4cbb900db4f31],[]),(69576,[],[]),(36808,[],[]),(0,[0x1ca25f10d63dd26be98ce359eda224a0e98c3fa7de2c5],[]),(36808,[],[]),(69576,[],[]),(0,[0x1466b232f9f69bf7c1705232d28c8e986372cc25efd63],[]),(0,[0x5b5d99fbc38badc6dcd6c6af13610e83643600e1ca4a2],[]),(69576,[],[]),(4040,[],[]),(0,[0x26a7f24318b99c57bfd3c25f054bc604811c04001afbb],[]),(0,[0x2e68f9a2676eb2b432fb897739864df2b31982f8ffa2f],[]),(0,[0x1d16c83c2ef30aee09d96f5a24531de3427ce8122a21d],[]),(4040,[],[])] c3 rfl (by decide) p80_233 (by decide +kernel)
theorem p80_271 : Through 8 0 d80 271 := verified [(0,[0x3d525ff2a6ed563a1003ae36b5206bc02e71114d1f52d],[]),(0,[0x28891e7e520c863cf2adc3f0c09319a15a619cdbfbea3],[]),(0,[0x3d8c1b092d321224911ea4088c15b60cbb8f144a99519],[]),(0,[0x21dfd35a18043b77e44a3cf820ee88c2d98f3de2d4c83],[]),(0,[0xf6be1890372ae51e86264ed6247fcea559d7c9e1fe2b],[]),(69576,[],[]),(69576,[],[]),(0,[0x3b4c7325442b0df186a441a829397540bf095b65610e7],[]),(0,[0x1ae123ec9476cecd9c431edba3852f05c0dba91c6b0ef],[]),(69576,[],[]),(69576,[],[]),(69576,[],[]),(36808,[],[]),(0,[0x4e473285879a07955d4ace2c272cf5d66e2c219eafb3e],[]),(0,[0x3d463f233e24f8143616fa61486918c7a20dce69bb3a],[]),(36808,[],[]),(0,[0x3618555553537e973d6fba19407274ea87beddb7b4b56],[])] c3 rfl (by decide) p80_254 (by decide +kernel)
theorem p80_291 : Through 8 0 d80 291 := verified [(0,[0x1309ce96b6625dd939aea4671170042faa720bd3e1ff1],[]),(0,[0x1fb3cb86443784d2377eab36d95d322e187675af152e],[]),(0,[0x3ff475a37b7601a3f8be5e7a1533afa589023645a9b1f],[]),(0,[0x2a967bb707c979ea45bb95c2ea663aa7f5b8e20361c77],[]),(287,[],[]),(0,[0x4a090daf8c35c409a7bc3370b58a1376a660da347c4b3],[]),(69576,[],[]),(69576,[],[]),(0,[0x3891b0ffcd9137d172a37f0c0cdbae95c92b730ed8703],[]),(69576,[],[]),(0,[0x53d91da088112143fbd1889d218804e2ab661041bc36a],[]),(69576,[],[]),(0,[0x485e2c16962b289fc027dde99fb3c3a0f3a6bef12db2a],[]),(0,[0x6b40125fbdc168bbb4f0a431c645c89c2b943ceb40ce3],[]),(69576,[],[]),(28616,[],[]),(102344,[],[]),(69576,[],[]),(69576,[],[]),(0,[0x2493818501af63970a12ef3334f88d362e0492a83f3ce],[])] c3 rfl (by decide) p80_271 (by decide +kernel)
theorem p80_313 : Through 8 0 d80 313 := verified [(0,[0x6b28d90292952d45c077a7fbe4c409d629d430ab13bc],[]),(0,[0x40774678443fe8994c2d1f4f0336df5bac76a0939feaf],[]),(0,[0x1efffb5627b9f6bd1e4db92a9a9d9b4d1eddb60d8cc38],[]),(36808,[],[]),(0,[0x731eae35bd5f238970c53e45dafe81433f9b907019b03],[]),(69576,[],[]),(102344,[],[]),(36808,[],[]),(0,[0x4e75bfdf9f42af4c64b08574d035342779190a965c397],[]),(69576,[],[]),(118728,[],[]),(0,[0x2c59ff59b448bf797eaaba47d790f5d4bdc266cee433],[]),(20424,[],[]),(20424,[],[]),(69576,[],[]),(0,[0x511c802e73cc8c991445ab125a56b0980b7e4ec639b11],[]),(0,[0x2cb63d99d923d83b1bf1d23b7a3e70019361eb946d620],[]),(69576,[],[]),(38856,[],[]),(20424,[],[]),(69576,[],[]),(40392,[],[])] c3 rfl (by decide) p80_291 (by decide +kernel)
theorem p80_333 : Through 8 0 d80 333 := verified [(0,[0x307997f6955a58b85359aeff305ba54f80c0831cc006f],[]),(40392,[],[]),(0,[0x3d1d3c48acb5592255e44704ce82b3e1fd2d64da0cc23],[]),(0,[0x578b68994841b8d7aa001297e7a190a6812bd54c3f913],[]),(58824,[],[]),(0,[0x471b7417d41ffd5c484a7164b9cdde4329e3b8d554c08],[]),(0,[0xdb48d1d46440d3d7ca2449456f12592bb69c75811b33],[]),(107976,[],[]),(58824,[],[]),(107976,[],[]),(0,[0x2ae69b4b2fba71b79e957e13c4058f993184dafde51b1],[]),(0,[0x47006000ba3abe8adf363d27ae1ea4ee3cf2d1d8068a4],[]),(75208,[],[]),(107976,[],[]),(42440,[],[]),(75208,[],[]),(42440,[],[]),(0,[0x1ee1813da4ff93e309dfd340e7abe7f123d5d9c0ce3e5],[]),(0,[0x35fc5be4d6ee36846e18da03db8c30c8dcb169fdbb3d9],[]),(0,[0x41ba9ed3b59d8934e7764835ffd3686b5ec327ffadc77],[])] c3 rfl (by decide) p80_313 (by decide +kernel)
theorem p80_352 : Through 8 0 d80 352 := verified [(9672,[],[]),(0,[0x4859cdd50a89c5f496df442747d0a9a3071e13ef0dbd3],[]),(0,[0x32e76d8f4ed6c57b09be73331b004b8545f19f3dee968],[]),(107976,[],[]),(107976,[],[]),(75208,[],[]),(0,[0x200a373ecb763cf63b73b972b45fbc493ddcf15222291],[]),(0,[0x5184bea7cc51b64072b60cee72a49d0d78cbbb0053cb9],[]),(58824,[],[]),(0,[0x542cc1c80039225d970d6273b9d7b7d633721478cdc3],[]),(0,[0x5e3b535d1fa4e6554473367c8b4a328fea07a2701c33d],[]),(0,[0x6ac8a6bceb12b66a575dc793839fe6b36f748267abf74],[]),(0,[0x53c532625de25228f656c4bbacc36f5f95f6d6d2922a2],[]),(287,[],[]),(0,[0x3bbb3ed581dd37baa584a4ec6ce1e548bd4208b441bd],[]),(107976,[],[]),(0,[0x380c29f8c91cc70d762081c27a255b37f74cc75ad1f40],[]),(75208,[],[]),(75208,[],[])] c3 rfl (by decide) p80_333 (by decide +kernel)
theorem p80_375 : Through 8 0 d80 375 := verified [(0,[0x2177700da933d2a20e51aa7abe839239521681d501f1c],[]),(0,[0x7645754eb9e94bd3715b3a311fa8d85522594049fd930],[]),(107976,[],[]),(107976,[],[]),(107976,[],[]),(107976,[],[]),(107976,[],[]),(107976,[],[]),(58824,[],[]),(9672,[],[]),(107976,[],[]),(0,[0x2e01d22c6538465bc17634dd7815d0d891661333c5d22],[]),(107976,[],[]),(107976,[],[]),(0,[0x4488b4bde937eff62bbcce25b9ccf193aa7b98fb29e5b],[]),(107976,[],[]),(107976,[],[]),(40392,[],[]),(0,[0x472a3b5cfbf2c8d915291217ca38c3ec9697e7230bcdd],[]),(63,[],[]),(0,[0x3a91eb158502b7adeea5592b937df362d69173f92ff5e],[]),(0,[0x46ebc6faea7e7edbf3b78a8ad90a2d7efa94f86672b87],[]),(0,[0x70082815d43faafbe9a4df65980cfb5368553c3f41f9d],[])] c3 rfl (by decide) p80_352 (by decide +kernel)
theorem p80_389 : Through 8 0 d80 389 := verified [(0,[0x3d6029a9fa17082c6e8c90a29c203e80909cfc7d15d2b],[]),(0,[0x5f5a52472ea4ad9e67fbda5d0e91e1814884d0519634b],[]),(0,[0x80e8a8f456cc035604cdb70f4d052d8d08e08a4dc2aff],[]),(0,[0x2148b6b9fea9bb30155bfba3bff0b600257bbbe59303e],[]),(0,[0x19c9d2d4aee06f7ba895084046e62313d1a1df9cd4116],[]),(0,[0x183594a780548ee997db101eee5dbe8a023f6cc675b83],[]),(0,[0x3618238f93052b3454ff441405463ffe9228a3505cb8e],[]),(0,[0x1a24ebc5ceaa2f7790abff2cd3b387e3f43b0bf60de94],[]),(0,[0x778bfdf3f169001e49cea8c7a5d0f71bd48f948e8676e],[]),(0,[0x4fe0a3bb7af05f91825486750afdc549a53f43a24392b],[]),(63,[],[]),(0,[0x54a5c0bf65c2472c59d0342d90221aefe62711829947d],[]),(63,[],[]),(0,[0x3e370461f4855fcd36fa421d49364ce594a5bfcb01f7d],[])] c3 rfl (by decide) p80_375 (by decide +kernel)
theorem p80_399 : Through 8 0 d80 399 := verified [(0,[0x75708bb5cf357a01efe57dac67b2e5a2ea2e30a59f52],[]),(0,[0x38ad664abc87781b4e68f2bffbb4a52dc92d580f3387c],[]),(0,[0x72282eec039de6ba22401a3b181791b3eb114d83f212f],[]),(0,[0x6bfb82f666a888c6b2eeefc460649c79dbc3698b0dbbd],[]),(0,[0x63a5d50c6b4cc1dcf2bec6f463dec9e870a856d6c653f],[]),(63,[],[]),(0,[0x2eb6aaef872b45a59808c8d22b39c393f1ef20d2da793,0x1e1d200cdfe105a9fe2e01751d91df57da8529dae42cf],[]),(0,[0x4bada0fbb1b479d1ffa97ae0f363ec1a2f03a1d69d2d,0x2cf7dc447b7a2d685aa63fab96a51abe47e2e09139cce],[]),(0,[0x580b2985f6ef2d17e441ce0c2908d6b1d76c44e73ed1],[]),(0,[0x2d6f9be512f53eb08087d9bb1294668c753c05f9b4e9a],[])] c3 rfl (by decide) p80_389 (by decide +kernel)
theorem p80_405 : Through 8 0 d80 405 := verified [(0,[0x8e01087d9ef0340ddb4a6f30c4fa884c875f85c2e18d,0x28bd825e412626581c182630e55fadf6a9dd9e8c696ad,0x32c831d5f1485e324ee989d78e053ee0328fc9b0db9fb,0xcfa4e99fd246a2672df7faafde73d2faf24e7cae8017,0x1f266aec81cde9a3690b7da23d573fb61fca6b933d1da],[]),(0,[0x5f649d3652b57ef70576f551581f67077e78a360f872],[]),(0,[0x29b42e4100ba549655d6168e98857dc813d4cc316920,0x75e4215fc9c9a99f489ff2a0b94eeda5c3b8d90511204],[]),(0,[0xd3728547dcd71392c9e8e0ef0d3d81d078bafdddbd7d,0x635cf1d7a1906fbba3b86d6161e0bbef48b3ef3ed722b],[]),(0,[0x68976c4e6f2ae6269c1335fedfced2d7743eab6501fd4,0x689cb9d5cf1887e95c6fbd500030af4c07bf1d690a1f0],[]),(0,[0x23a15c5e6608a0c385193e385a3ecb06086acfba5f31,0x5f0a6cc5cb325072da0bc916bc7b53172270e7c292ebd],[])] c3 rfl (by decide) p80_399 (by decide +kernel)
theorem p80_419 : Through 8 0 d80 419 := verified [(0,[0x54d687ae20eb09ec406fb51c3ae330ad89c960273ff10,0x5c1a1c690e309fa7024aea10a6a45c3690c53645455f9],[]),(0,[0x28ce7187de4ab7aec65f1af047f90dbfd702645588e33],[]),(0,[0x4d61f2eb714550c15e0cde8c2b76c59d45b2f2ad98ad7],[]),(0,[0x481c969e92f4997ee17ea8e95d9483b64ef038ec138f],[]),(0,[0x2c99ac03d60fe88e38b225f1e407b6458d040a128147a],[]),(63,[],[]),(63,[],[]),(0,[0x3b2b9e0fab5f3782961744965ccca120d0601ebc9ea64],[]),(0,[0x4d118647a0f67fe6c34d77e54ae38405c9a5c7df12daf],[]),(0,[0x7caae930b5f8265aedadaee45db3211077379243f038f],[]),(0,[0x49f7aec2fb089345db68985abe355241d3b055bcd093c],[]),(0,[0x5ddf43aba8b0b3526241bb8cec787ec6b1fca78e0b34c],[]),(63,[],[]),(0,[0xf77c7895e366597acde6453830dc4dfe54617ed1216e],[])] c3 rfl (by decide) p80_405 (by decide +kernel)
theorem p80_433 : Through 8 0 d80 433 := verified [(0,[0x4aab5b6e779343b397d39b7726362d75d14a20f6a3bfb],[]),(0,[0x3a8ba6407cef6836d14188d5a8ab39356c341ef18e1a],[]),(0,[0x54a84fc06eb9e2431e82673a4075e206e96386010a530],[]),(0,[0x4e13566eebd42c5443d17c9aa9953d561955437cd8757],[]),(0,[0x268c81ce0f0a19bfe1203bb8fd2a5183cf2e9b319bf2a],[]),(0,[0x35e267c91556cb328bc0ca17814f594a1827d38431d97],[]),(0,[0x731e4da8365be372fdfe97f977a393ac5402f9a7fef69],[]),(63,[],[]),(63,[],[]),(0,[0x7c9e391de509b5e8c64fd300c7a1a2f1bd8502e8a50f4],[]),(0,[0x4f1dc34bc5717f25593e48c1c3e1a0e8cf3402bd1a1dd],[]),(0,[0x8b9a6ac85725379dcd5451e9d00dc77174289f73a5e0],[]),(0,[0x4bae4fa3502bfe6363a420859018c6ae870d54357cfc],[]),(63,[],[])] c3 rfl (by decide) p80_419 (by decide +kernel)
theorem p80_446 : Through 8 0 d80 446 := verified [(0,[0x46145f1937585f1a1e7c4aed59990a34759085ebde4de],[]),(0,[0x67a1833fdf3d7a2f50bfde427085627a5514d39c8e9ee],[]),(0,[0x77f180772f0312341b3d0a9b7ed03f242d7df28552e9d],[]),(63,[],[]),(0,[0x1c8ef978e2525a5fbd37e4476ef75ff4c17324db19460],[]),(63,[],[]),(0,[0x6895c5eb2d1c98ac74346d7a54c53755444817eb9bcb4],[]),(0,[0x2abc1e6601b272cb49c2f601dd7781341ef92fc9ab7a3,0x5e90c7b5963c2a96aa0c291286b5d4c8fb69251ea4a02],[]),(0,[0x34f31bca0a12ad74e1fa3281eef8dd1277476ef3eb126,0x7798160d42d2c6f27ee1eb4eb1333bb507a06eaa20296],[]),(0,[0x1030650175f99aa3eaca57848551577530bc56c0eaaf2],[]),(63,[],[]),(0,[0x58daf85604478de5021caadd1bfa666f299fe73c8909],[]),(0,[0x518ec3e5bd1313a419155941549099c07a4de8b959edf],[])] c3 rfl (by decide) p80_433 (by decide +kernel)
theorem p80_459 : Through 8 0 d80 459 := verified [(0,[0x69b34478e06fda8cd3c3b174e3583a599d0232972b2f2],[]),(0,[0xfc0690c8cdaafc101eaa7b45507600776b28229a85aa],[]),(63,[],[]),(63,[],[]),(0,[0x136ea16585b4f918a48abb288a0eddff73733aa8f52ee],[]),(0,[0x63822eb20f23888c8ffed47cc968a060c776d5422b6d7],[]),(0,[0x441dc77d2d9034a60d18c94809921377e086a2feef587,0x1b39dcfc8c1778ff15fb71bc7a12a8af8b3795a0312c0],[]),(0,[0x785dd41a4283b0fdd264a0a5bc49eb58fffd12169406f],[]),(0,[0x223f7683d541ab8afec3896efd799dc402f3d42859b1b],[]),(0,[0x6b4aa9a11535f64ff3476dd51c62a3a45c96a93cac0c8],[]),(0,[0x7592541bb99a66a39cdf0015c732607d9ba0d1e77cbcb],[]),(0,[0x5b25fdc7c93cbceca1f22f553353ee15cf02a4e111e0c],[]),(0,[0x6d499f170b36e1f21d70e1a973eaa7fec6f842cb2a8fd],[])] c3 rfl (by decide) p80_446 (by decide +kernel)
theorem p80_473 : Through 8 0 d80 473 := verified [(0,[0x517feb64285b2412855dcf763fc5fe403875afa482c0f],[]),(0,[0x4a9d3aaa99f053911d100e500f2e3d86f56f897367b42],[]),(63,[],[]),(0,[0x127f5147697f6ea02ee9dbff71bac55381ac558e0a92e],[]),(0,[0x19bf2f4e8abbb3995eb4e9e744be52a306fb137e0da43],[]),(0,[0x47b76187e8d193591b6407f8c944a3314787d29032840],[]),(0,[0x15b21befc1bedb66113423b2c0f7a4203762eda40916d],[]),(0,[0x1f42c3935777c91f480f3d51e8f4488aa053c65efbd6f],[]),(63,[],[]),(0,[0x2f1d03d4dd96da57102695f5889f0edad1e2182c8f172],[]),(0,[0x2d9b465faff87ca5ac73edc27fa8e4ef8a8fcbdac267c],[]),(0,[0x4615fd2e6ed1a2da47ae06306ab5090410b5fec49e5b6],[]),(0,[0x177ddcf712e11a608050179c4dbabf209f81ca436fcd0],[]),(0,[0x174b94c3b89dba89229bb2ca2475e2b170a89693450c3],[])] c3 rfl (by decide) p80_459 (by decide +kernel)
theorem p80_487 : Through 8 0 d80 487 := verified [(0,[0x4799d1e064fac34460f879637addc57014895063c741c],[]),(0,[0x776f4f5ac6df102a3a65b1489bc497d48e24ecb8645e1],[]),(63,[],[]),(0,[0x5b2ad54354683523897b0cfcee75738838afbaa054d5f],[]),(0,[0x1ce7e57551a4e3c676463f66811b6a65005825653a431],[]),(0,[0x1d157c538fdeaafeee08b1808bdc76fa3e0e429d3a7a4],[]),(0,[0x7b19485f47eaa58b40b6f053e78dff114d115bcec594b],[]),(0,[0xed1fac3900ddda9d350af8126119b1ae968829ff6c85],[]),(0,[0x2dd68fd03d21b67776180a639537fb41688c233a1b349],[]),(63,[],[]),(38344,[],[]),(0,[0x690e5a4ea4d3fa4b60d3bd5ed9b0a067f187ab7841d93],[]),(0,[0x364912ff61f5d246b3ce36fc7c2f57e3db5cb227e4f9],[]),(0,[0x5d71d904f0e1cb4c0a017e6c41c1fb7d23c263a438099],[])] c3 rfl (by decide) p80_473 (by decide +kernel)
theorem p80_503 : Through 8 0 d80 503 := verified [(0,[0x4ee1e4dd81ff785bfa9fdac3bff33c00c826cbb75c76f],[]),(24008,[],[]),(15816,[],[]),(0,[0x17ce1eb2816c66564b956a702254c2267acdaf5bc2837],[]),(0,[0x7356fb9b1ab2cfd8f312f003ce4a1ae157592c3f6e857],[]),(114120,[],[]),(0,[0x66b8e74d8efa4db6a0259d95bca17c706a3ecdc43b066],[]),(15816,[],[]),(0,[0x54e71b3c8e3240b7d8dd5470cd58c7e56316a7fd57f87],[]),(0,[0x4cc0d2886d398875fd5ef03d64c8e9d1f0854203d89d6],[]),(0,[0x6cd51a67d149cbb03d7c94bcb72b7b1b120de57ee6b8f],[]),(0,[0x506938384d46644892c899d2fcc0bb13ca52a76b9ad52],[]),(0,[0x5d18525a924ec8bd617a888991f26e2fd861ea865182c],[]),(15816,[],[]),(0,[0x74c0a5ca0e5a89545d8a4a8164e5800a3855ecf6c29d1],[]),(0,[0x105e2f22cb08890c6a56092f6f739558f01b175737bbf],[])] c3 rfl (by decide) p80_487 (by decide +kernel)
theorem p80_520 : Through 8 0 d80 520 := verified [(0,[0x2407688d0c88a9ec22f52f067376fdee7f7e164ef3d1c],[]),(0,[0x3b08cfeb2249b4444bac18acfe30c23cce09e934c6dc5],[]),(40392,[],[]),(0,[0x4e87044779be6ce0fc80cb1a5e0387ca634eb48985831],[]),(0,[0x142099cb17ef0d82ae7fea0e55e60207a97e0334e28b5],[]),(40392,[],[]),(0,[0x28105adbbbb6f5502d0b812c7248bea000025b26fa12b],[]),(0,[0x74bcd3961c3984cecdb0a103aab8fa1b76835cfa3436f],[]),(15816,[],[]),(0,[0x47bf0dafe1b5e601e7598167a0772d8fb198810e7fff0],[]),(15816,[],[]),(0,[0x2050c8a8b70a7467822ea2de05974fc79c5f82206dcca],[]),(0,[0x45cc5630d8ba27207367d5ec5d373f38c7053eb616fd0],[]),(0,[0x785283b6783dc1ca97bfb29258e5f5de9a63b003788d],[]),(15816,[],[]),(15816,[],[]),(0,[0x2000fe85eb59e5c7a37b7c2810ab059a22be8af254d0d],[])] c3 rfl (by decide) p80_503 (by decide +kernel)
theorem p80_540 : Through 8 0 d80 540 := verified [(40392,[],[]),(0,[0x65ee93e745563c5cfa7f7360733f82f9293d37579746f],[]),(0,[0x53d7e6b8ad309e7db8d2396040fcb25730506ea737b64],[]),(0,[0x1489e5e0f2309edd64a15106f0d44197da36291f6fa73],[]),(0,[0x36dd8185a58f8a4453c600531dd2687c16158ea48ca7],[]),(73160,[],[]),(0,[0x4c7c37e486ad09ba3c95f4cc167df437b232fb1b669e6],[]),(0,[0x54a20c30c0816bf498b1248fc9b6ee25594085d0138f4],[]),(0,[0x31217056b18f26be1d0d1e304b143168c90ae78899e50],[]),(118216,[],[]),(60872,[],[]),(0,[0x6c50d9e3ececc630a71c07ca00ba14d283b3df0d72d52],[]),(28104,[],[]),(101832,[],[]),(36296,[],[]),(0,[0x6192c795d0f22a6ec9b40738aa473b9291b8887a473f3],[]),(0,[0x5e2f25ec96c690d9806916c11ac2fe93c722777906d22],[]),(40392,[],[]),(3528,[],[]),(3528,[],[])] c3 rfl (by decide) p80_520 (by decide +kernel)
theorem p80_560 : Through 8 0 d80 560 := verified [(101832,[],[]),(0,[0x380f8d7ed0b0eb0fa7925d87f616017270c0714ac693e],[]),(101832,[],[]),(0,[0x48e93957889f3b544fa25dd93a7be678ad27f1e1a937],[]),(28104,[],[]),(101832,[],[]),(101832,[],[]),(101832,[],[]),(58824,[],[]),(0,[0x7776f4495b3bfe2d58aeabd5597c0fc0dd930b7628543],[]),(0,[0x7c00a8c2e68d22b34b123351fa4099d74bccb15e7af7],[]),(0,[0x2a47f137cb40cbfdd0df5125ed8a75b3f9a6db986bce0],[]),(0,[0x69d7c3c34c638e79d578632ce77e28d6e03e3fdfd2710],[]),(0,[0x2270c3fff39202e9bd4f5e46dcdea5539ae9743a25051],[]),(0,[0x1041d6e653a36bdd3aea4baecee2e7b24ad191cdc1635],[]),(159,[],[]),(75208,[],[]),(0,[0x5df76d3d062a143351366e0ca5bbbe570a37184f7d171],[]),(107976,[],[]),(0,[0x40144d5a35c7c8b38b878caa975cf141d8ce54e6a8173],[])] c3 rfl (by decide) p80_540 (by decide +kernel)
theorem p80_582 : Through 8 0 d80 582 := verified [(0,[0x1ef47edf7269157590a808bb055c5de79ee28c3c3da41],[]),(107976,[],[]),(107976,[],[]),(0,[0x415c0c43ba23fb79ee1b6c24a6fa9858ccda23c1c6e52],[]),(0,[0x1163719c2033493e31066a223f8de535a199ed866877d],[]),(0,[0x6ada711de7b14c3bb7041251d78318216c396fac57fc4],[]),(75208,[],[]),(0,[0x79dfb21268b8940ad3b72b6bbbb302e45e21239752ff],[]),(9672,[],[]),(0,[0x183d1551759d5dc41ae37a249f8858b38cae5bdb36086],[]),(107976,[],[]),(107976,[],[]),(75208,[],[]),(0,[0x75638d70a74663a959b3f07f85b93e49d8b1dcdfc7934],[]),(9672,[],[]),(0,[0x2cd00ba95996ea4b53043fbea450145d18873f7a8f2de],[]),(105928,[],[]),(105928,[],[]),(40392,[],[]),(0,[0x33396cff13e76f8ad4af4113790dacd98f1c18821554f],[]),(40392,[],[]),(91592,[],[])] c3 rfl (by decide) p80_560 (by decide +kernel)
theorem p80_602 : Through 8 0 d80 602 := verified [(0,[0x7d53cbef59c3924b8de2bd9e500ab1838e1088b5e1f7],[]),(58824,[],[]),(107976,[],[]),(0,[0x39e8ed24cbfb2302976891cb38c1a3d05a2a6eca5588b],[]),(0,[0x21bb380c21bde9d3be6ffdd326ae0c94252b2e45f6c59],[]),(75208,[],[]),(107976,[],[]),(0,[0x6346234cf4ef582825e2b958bc035c426ff9f5a802439],[]),(0,[0x203574041d8502a4c2184a2a11e5ed106bd90948fea0e],[]),(0,[0x111ba3e5137594b5fc67de53c1d442cf72e639aaa3af4],[]),(107976,[],[]),(58824,[],[]),(75208,[],[]),(75208,[],[]),(0,[0x74afc2b09979fd81fa7346742ee701cc0efb70170481f],[]),(0,[0x7cbfdee15a82a42d2884cb6d3b9b8ec418211ec46ed9d],[]),(107976,[],[]),(0,[0x5c5e3e2b00b0c42bb012b5b72e1e4d194f2b0ad43851f],[]),(0,[0x75a3a0455babaff407b2aa181d252a112c20e59f426d7],[]),(107976,[],[])] c3 rfl (by decide) p80_582 (by decide +kernel)
theorem p80_629 : Through 8 0 d80 629 := verified [(107976,[],[]),(0,[0x1b31a15ac1d79aa9687dbd1d1e21539809ce58a3f80ff],[]),(0,[0x5732ad931596caf47bc7bfe458537a9a53ea78550fa93],[]),(58824,[],[]),(107976,[],[]),(107976,[],[]),(103368,[],[]),(115656,[],[]),(91080,[],[]),(50120,[],[]),(50120,[],[]),(0,[0x222df28e46163f0ca8b04d34746241701bdb33a93e44a],[]),(0,[0x2700a698ecbe5651c9bcfc6e1650d35a86046fb0db551],[]),(82888,[],[]),(17352,[],[]),(0,[0x13a9772e7bb93dfa5e53789088e3e610552bbb88f97c7],[]),(17352,[],[]),(0,[0x676c8f29090e96435b3e499483e85df7f6f54a7c4ff0c],[]),(17352,[],[]),(0,[0x30ff40349231aa86bc520ff42380086b43b6634ba83e8],[]),(91080,[],[]),(115656,[],[]),(17352,[],[]),(115656,[],[]),(115656,[],[]),(115656,[],[]),(115656,[],[])] c3 rfl (by decide) p80_602 (by decide +kernel)
theorem p80_665 : Through 8 0 d80 665 := verified [(0,[0x7cef892b08e9556de138528ebdb8ebef1a4f1fe5d90b2],[]),(72648,[],[]),(115656,[],[]),(40392,[],[]),(50120,[],[]),(17352,[],[]),(7112,[],[]),(115656,[],[]),(17352,[],[]),(115656,[],[]),(115656,[],[]),(91080,[],[]),(50120,[],[]),(50120,[],[]),(17352,[],[]),(0,[0x557a6821813c0b8469ddfa6b9ba1fe261f1508f722ad6],[]),(115656,[],[]),(115656,[],[]),(74696,[],[]),(0,[0x664644e65c8017a0bc614989b2ee2eac7c8992bc07c2d],[]),(0,[0x266dab1d5e403ce1387ee0d988187ed1c348f003664f3],[]),(91080,[],[]),(91080,[],[]),(103368,[],[]),(91080,[],[]),(91080,[],[]),(91080,[],[]),(103368,[],[]),(115656,[],[]),(107976,[],[]),(115656,[],[]),(114504,[],[]),(16200,[],[]),(80712,[],[]),(113480,[],[]),(113480,[],[])] c3 rfl (by decide) p80_629 (by decide +kernel)
theorem p80_690 : Through 8 0 d80 690 := verified [(80712,[],[]),(0,[0x5397c22a70689465ebadef8c9f86e8bf152be6dcb25df],[]),(105288,[],[]),(105288,[],[]),(72520,[],[]),(0,[0x40b55a24614871109a3123e3cd92022fd19546ce4b860],[]),(0,[0x58c86bae66503f0a594e685e51ae5466de8eb3a5ebbcc],[]),(105288,[],[]),(105288,[],[]),(72520,[],[]),(39752,[],[]),(0,[0x37f67263d3869c1bb3a83cca5440150af2f5c2511f193],[]),(0,[0x17161c74bfbb3690317b64b4c958267afaffb1f11311],[]),(105288,[],[]),(16200,[],[]),(0,[0x69cfdedb1f8ec41dbf9fe489cc72c25dec370f594d051],[]),(114504,[],[]),(16200,[],[]),(114504,[],[]),(16200,[],[]),(16200,[],[]),(105288,[],[]),(0,[0x747cf3c1c2d8369aa35ed0c2552cc18c3c54eb99f5898],[]),(105288,[],[]),(0,[0x5fbf81bf17814a6cd7cd00aed8b2129769a728605b2ed],[])] c3 rfl (by decide) p80_665 (by decide +kernel)
theorem p80_710 : Through 8 0 d80 710 := verified [(105288,[],[]),(39752,[],[]),(0,[0x35376a2f96d0d744fe005994cd4184e7309abfcd7286c],[]),(0,[0x69a96d04d4f9cec126e113aa660bdecda23670ad31ab1],[]),(0,[0x4fa69a5e33416778cf87955f204de49cd0900d850eef2],[]),(105288,[],[]),(105288,[],[]),(39752,[],[]),(105288,[],[]),(0,[0x56af344082f3d0705c92812bf227e5a6ba6a7d9e866df],[]),(0,[0x15855fb0baaba380b96f1b8b4796d6792dca925a527fd],[]),(105288,[],[]),(0,[0x6bdf0bdef3b76d6f5de1f967e646c5ff16b031bc28dd5],[]),(0,[0x557b137d1447dff929a01d9cb421107566660fc47fa9b],[]),(105288,[],[]),(123720,[],[]),(123720,[],[]),(0,[0x74ca35d7adbfdb5bc46087bac3aaa578a91850b645f6d],[]),(0,[0x383c20c2f857e895bb72cac295f0f57424e80cf443aa9],[]),(0,[0x482c33ccf68fe9ea1c5aa6e9c3ab8423c87eaa27ad6ab],[])] c3 rfl (by decide) p80_690 (by decide +kernel)
theorem p80_731 : Through 8 0 d80 731 := verified [(58184,[],[]),(0,[0x48cecc8e9d8a1e6a9298752947438f931aa2d8207b5d0],[]),(0,[0x6cf51489acdafe75a0f9d3db233d3cde4496c0694ad7d],[]),(0,[0x355b27fd2e3085fdce11e7473d955cdf2ce648a966aa1],[]),(25416,[],[]),(123720,[],[]),(0,[0x2923cdfc40fb0452bcf01a0570f9fb52181405378d87b],[]),(123720,[],[]),(0,[0x5cf2ac2f5a47b6afcb72dcf8291d67de62a88d56bc88a],[]),(123720,[],[]),(0,[0x46f473b2c89e4895b93702bc36432f7367884c8615efd],[]),(49992,[],[]),(399,[],[]),(123720,[],[]),(0,[0x3f9e9f8bc487ed58dbd2a863d37c9eedd996f52692936],[]),(123720,[],[]),(407,[],[]),(90952,[],[]),(0,[0x6abff4f4cd1b14979bbf857deb517c1e3627d4d5bac2c],[]),(90952,[],[]),(0,[0xfdffa90311134851ee126cad0f356d85278a00810447],[])] c3 rfl (by decide) p80_710 (by decide +kernel)
theorem p80_755 : Through 8 0 d80 755 := verified [(0,[0x335e2f67272d9e89dcc1546ce4494cc93254e24b5dd41],[]),(59208,[],[]),(0,[0x17de6be5b620f2aa2b4d46063f8f35988f54b7af7bf6e],[]),(123720,[],[]),(58184,[],[]),(58184,[],[]),(0,[0x30bfa385ce9ba4f86384b97122fdc023f8d4e3150b3f6],[]),(0,[0x267df74de856900990ad7b9101d399db209c26d045f0b],[]),(0,[0x118f43d4dd62faed47d9885e98203871e534d49cacd9f],[]),(90952,[],[]),(0,[0x660534a142978471482c7b35bfd145486fa0d96bdf999],[]),(0,[0x2ada8ba8d62cd29b6ab607c5defae22b99081eb6e53c],[]),(115528,[],[]),(49992,[],[]),(49992,[],[]),(0,[0x2d68815bf13d7ef349ea8f4083bc2e839cf2d7ade9854],[]),(74568,[],[]),(9032,[],[]),(49992,[],[]),(49992,[],[]),(115528,[],[]),(115528,[],[]),(123720,[],[]),(123720,[],[])] c3 rfl (by decide) p80_731 (by decide +kernel)
theorem p80_785 : Through 8 0 d80 785 := verified [(0,[0x438b0bf93198cfafc416bddc7642e04f9c75b2a1cf4bb],[]),(108360,[],[]),(90952,[],[]),(0,[0x79107a827ead3730933e02755f377381a0882d35ee711],[]),(58184,[],[]),(123720,[],[]),(25416,[],[]),(123720,[],[]),(16200,[],[]),(9032,[],[]),(115528,[],[]),(115528,[],[]),(49992,[],[]),(17224,[],[]),(115528,[],[]),(115528,[],[]),(123720,[],[]),(0,[0x3fc3a9497796eacab638a78377b2d2e7dd838a572df2d],[]),(0,[0x115ff05cb0de493484b1ec358bd53470a95a04ca72110],[]),(90952,[],[]),(90952,[],[]),(58184,[],[]),(33608,[],[]),(105288,[],[]),(90952,[],[]),(105288,[],[]),(58184,[],[]),(0,[0x385302120fa36dc2814fef8f1cf2f2be85ca5dd27d21c],[]),(25416,[],[]),(108360,[],[])] c3 rfl (by decide) p80_755 (by decide +kernel)
theorem p80_826 : Through 8 0 d80 826 := verified [(0,[0x74ad004662e2e70ff481873e98c4d5ec4ff603e663552],[]),(40776,[],[]),(40776,[],[]),(105288,[],[]),(90952,[],[]),(90952,[],[]),(108360,[],[]),(90952,[],[]),(90952,[],[]),(58184,[],[]),(108360,[],[]),(90952,[],[]),(90952,[],[]),(115528,[],[]),(115528,[],[]),(49992,[],[]),(49992,[],[]),(90952,[],[]),(427,[],[]),(115528,[],[]),(115528,[],[]),(49992,[],[]),(105288,[],[]),(105288,[],[]),(105288,[],[]),(58184,[],[]),(105288,[],[]),(105288,[],[]),(90952,[],[]),(105288,[],[]),(108360,[],[]),(108360,[],[]),(90952,[],[]),(90952,[],[]),(107336,[],[]),(107336,[],[]),(59208,[],[]),(59208,[],[]),(59208,[],[]),(59208,[],[]),(105288,[],[])] c3 rfl (by decide) p80_785 (by decide +kernel)
theorem p80_851 : Through 8 0 d80 851 := verified [(0,[0x32d075c6a20db9ad25cc566bb1fe0ee04ce1e7fbad7aa],[]),(0,[0x2471f4e7d1532d8cab5db8f7c64bbb43d76c63cccbf5b],[]),(105288,[],[]),(0,[0x6abac5788c283f9afbef3c9bcebbbf26936ad3acabddf],[]),(105288,[],[]),(105288,[],[]),(0,[0x7879d285b07f61276b1562efcb3cbcec695b4b3dae952],[]),(105288,[],[]),(105288,[],[]),(108360,[],[]),(399,[],[]),(0,[0xd6bd447b59f4807085400c94879b0ab66f502df241f0],[]),(123720,[],[]),(0,[0x3972f58eb27538347d372ab418cb8e2287dcae2f18110],[]),(123720,[],[]),(0,[0x6c2033364029d8e2a67e09c51fad060bcde66a5c67d3f],[]),(123720,[],[]),(105288,[],[]),(58184,[],[]),(91080,[],[]),(59208,[],[]),(125256,[],[]),(51528,[],[]),(125256,[],[]),(0,[0x1d876bc3cc50384926e8eb31034a9768abfab760a0aae],[])] c3 rfl (by decide) p80_826 (by decide +kernel)
theorem p80 : Covers 8 0 d80 := verified [(59720,[],[]),(125256,[],[]),(125256,[],[]),(26952,[],[]),(0,[0x739fb158b25ce613f5465a2b631ff0e93919aa2deaf4b],[]),(26952,[],[]),(63816,[],[]),(0,[0x47001706e8c04305bffea3fd25764c30532ab5cccbfd],[]),(100680,[],[]),(67912,[],[]),(18760,[],[]),(112968,[],[]),(92488,[],[]),(110920,[],[]),(100680,[],[]),(100680,[],[]),(125256,[],[]),(0,[0x23258219c099f5feb48bd417b5803cc15697cba1ef012],[]),(0,[0x5a4893e50697690ef1a12ac4a5a5ce005b934d402e15],[]),(0,[0x28a0c8f88d06771e940446c5355f47c171d7ad5d778a6],[]),(75208,[],[]),(107976,[],[]),(0,[0x77626bac6bd3b01e988135121dcf3ec7785dcdcac4fe1],[]),(0,[0xad755868052de544f896e5e50a09ad868ff60bc79232],[]),(107976,[],[]),(117192,[],[]),(97320,[],[])] c3 rfl (by decide) p80_851 (by decide +kernel)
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
end Ind20
open Ind20
set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro L size line _ _ tot low _ hi hard supp no
  exact fromLarge done L size line tot hi hard supp.le (pair_of_no_six _ low no)
