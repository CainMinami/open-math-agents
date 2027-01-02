import OMAStatements.S_mo_459627_c2

/-!
一般上界用所有等分割上的双计数。反例取两棵三正则树的笛卡尔积，
用每对叶子确定的格点路径来控制任意割。该路径法受到 Benjamini、
Schramm 和 Timár 的 On the separation profile of infinite graphs
（定理 3.5）的启发。这里直接估计整个诱导球中任意大小的割。
固定两个坐标的词长后，各顶点对应的叶子对集合彼此不交。若割的一侧在
北轴至多占一半，东轴上属于这一侧的叶子必须与大量北轴叶子隔开。
用割边端点覆盖这些叶子对，再按总深度加权求和，得到每行的顶点数上界。
最后用两词长度相等附近的割给出同阶的另一方向。
-/

open OMA.S_mo_459627_c2
open Finset
namespace BallCuts

section Bounds
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] [DecidableRel G.Adj]

omit [DecidableEq V] [G.LocallyFinite] in
private theorem arc_mem {B : Finset V} {x y : V} :
    (x,y) ∈ arcs G B ↔ x ∈ B ∧ y ∈ B ∧ G.Adj x y := by
  simp [arcs, and_assoc]

private theorem growthStep (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (h : expander G d a)
    (o : V) (r : ℕ) :
    (1 + a / d) * (ball G o r).card ≤ ((ball G o (r+1)).card : ℝ) := by
  let B := ball G o r
  let C := ball G o (r+1)
  have sub : B ⊆ C := subset_union_left
  let out (S : Finset V) := S.biUnion fun x => (G.neighborFinset x).image (fun y => (x,y))
  have mem (S : Finset V) (x y : V) : (x,y) ∈ out S ↔ x ∈ S ∧ G.Adj x y := by
    simp [out, SimpleGraph.mem_neighborFinset]
  have cnt (S : Finset V) : (out S).card = S.card * d := by
    unfold out
    rw [card_biUnion]
    · have eq (x : V) : ((G.neighborFinset x).image (fun y => (x,y))).card = d := by
        rw [card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2), h.2.1]
      simp [eq]
    · intro x _ y _ hne
      apply disjoint_left.mpr
      rintro p hp hq
      obtain ⟨u, _, rfl⟩ := mem_image.mp hp
      obtain ⟨v, _, e⟩ := mem_image.mp hq
      exact hne (Prod.mk.inj e).1.symm
  have cover : out B ⊆ arcs G B ∪ (out (C \ B)).image Prod.swap := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx, ha⟩ := (mem _ _ _).mp hp
    by_cases hy : y ∈ B
    · exact mem_union_left _ ((arc_mem G).mpr ⟨hx, hy, ha⟩)
    · have hy' : y ∈ C := mem_union_right _ (mem_biUnion.mpr
        ⟨x, hx, (G.mem_neighborFinset x y).mpr ha⟩)
      exact mem_union_right _ (mem_image.mpr
        ⟨(y,x), (mem _ _ _).mpr ⟨mem_sdiff.mpr ⟨hy', hy⟩, ha.symm⟩, rfl⟩)
  have bnd := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  rw [cnt, cnt, card_sdiff_of_subset sub] at bnd
  have bnd' : (B.card : ℝ) * d ≤ (arcs G B).card + ((C.card : ℝ) - B.card) * d := by
    rw [← Nat.cast_sub (card_le_card sub)]
    exact_mod_cast bnd
  have pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  change (1 + a / d) * (B.card : ℝ) ≤ (C.card : ℝ)
  field_simp
  nlinarith [h.2.2.2 B]

private theorem split_count (B : Finset V) (k : ℕ) (hk : 0 < k)
    (x y : V) (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) :
    ((B.powersetCard k).filter fun S => x ∈ S ∧ y ∉ S).card =
      (B.card - 2).choose (k - 1) := by
  let C := (B.erase x).erase y
  have hy' : y ∈ B.erase x := mem_erase.mpr ⟨hne.symm, hy⟩
  have hc : C.card = B.card - 2 := by
    unfold C
    rw [card_erase_of_mem hy', card_erase_of_mem hx]
    omega
  have ex (T : Finset V) (ht : T ∈ C.powersetCard (k-1)) : x ∉ T ∧ y ∉ T := by
    have h := (mem_powersetCard.mp ht).1
    exact ⟨fun e => (mem_erase.mp (mem_erase.mp (h e)).2).1 rfl,
      fun e => (mem_erase.mp (h e)).1 rfl⟩
  rw [← hc, ← card_powersetCard]
  refine card_bij' (fun S _ => S.erase x) (fun T _ => insert x T) ?_ ?_ ?_ ?_
  · intro S hs
    obtain ⟨hs, hx', hy'⟩ := mem_filter.mp hs
    obtain ⟨sub, eq⟩ := mem_powersetCard.mp hs
    refine mem_powersetCard.mpr ⟨?_, by rw [card_erase_of_mem hx', eq]⟩
    intro z hz
    obtain ⟨hne', hz⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨fun e => hy' (e ▸ hz), mem_erase.mpr ⟨hne', sub hz⟩⟩
  · intro T ht
    obtain ⟨xt, yt⟩ := ex T ht
    obtain ⟨sub, eq⟩ := mem_powersetCard.mp ht
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, mem_insert_self _ _, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | h
      · exact hx
      · exact (mem_erase.mp (mem_erase.mp (sub h)).2).2
    · rw [card_insert_of_notMem xt, eq]; omega
    · simp [hne.symm, yt]
  · intro S hs
    exact insert_erase (mem_filter.mp hs).2.1
  · intro T ht
    exact erase_insert (ex T ht).1

private theorem total_count (B : Finset V) (k : ℕ) (hk : 0 < k)
    (E : Finset (V × V)) (hE : E ⊆ B.offDiag) :
    (∑ S ∈ B.powersetCard k, (E.filter fun p => p.1 ∈ S ∧ p.2 ∉ S).card) =
      E.card * (B.card - 2).choose (k - 1) := by
  simp only [card_filter]
  rw [sum_comm]
  suffices ∀ p ∈ E, (∑ S ∈ B.powersetCard k, if p.1 ∈ S ∧ p.2 ∉ S then 1 else 0) =
      (B.card - 2).choose (k - 1) by
    rw [sum_congr rfl this, sum_const, smul_eq_mul]
  intro p hp
  obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp (hE hp)
  rw [← card_filter]
  exact split_count B k hk p.1 p.2 hx hy hne

omit [G.LocallyFinite] in
private theorem average (B : Finset V) (k : ℕ) (hk : 0 < k) (hl : k ≤ B.card) :
    ∃ S ∈ B.powersetCard k, (cut G B S).card * (B.card * (B.card - 1)) ≤
      (arcs G B).card * (k * (B.card - k)) := by
  have sub : arcs G B ⊆ B.offDiag := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx, hy, ha⟩ := (arc_mem G).mp hp
    exact mem_offDiag.mpr ⟨hx, hy, ha.ne⟩
  have cnt := total_count B k hk B.offDiag (Subset.refl _)
  have co : B.offDiag.card = B.card * (B.card - 1) := by
    have hh : B.offDiag.card = B.card * B.card - B.card := by
      simp [Finset.offDiag_card]
    rw [hh, Nat.mul_sub, Nat.mul_one]
  have allS (S : Finset V) (hS : S ∈ B.powersetCard k) :
      (B.offDiag.filter fun p => p.1 ∈ S ∧ p.2 ∉ S).card = k * (B.card - k) := by
    obtain ⟨hs, eq⟩ := mem_powersetCard.mp hS
    have e : (B.offDiag.filter fun p => p.1 ∈ S ∧ p.2 ∉ S) = S ×ˢ (B \ S) := by
      ext ⟨x,y⟩
      simp only [mem_filter, mem_offDiag, mem_product, mem_sdiff]
      exact ⟨fun h => ⟨h.2.1, h.1.2.1, h.2.2⟩,
        fun h => ⟨⟨hs h.1, h.2.1, fun e => h.2.2 (e ▸ h.1)⟩, h.1, h.2.2⟩⟩
    rw [e, card_product, card_sdiff_of_subset hs, eq]
  rw [sum_congr rfl allS, co] at cnt
  have ne : (B.powersetCard k).Nonempty := by
    rw [← card_pos, card_powersetCard]
    exact Nat.choose_pos hl
  apply exists_le_of_sum_le ne
  unfold cut
  rw [← sum_mul, total_count B k hk _ sub, ← mul_sum, cnt]
  exact le_of_eq (by ring)

private theorem upper (d : ℕ) (a : ℝ) (h : expander G d a) (B : Finset V)
    (hb : 2 ≤ B.card) :
    ∃ S : Finset V, smallSide B S ∧ S.card = B.card / 2 ∧
      ((cut G B S).card : ℝ) / S.card ≤
        ((d : ℝ) - a) * (B.card - S.card : ℝ) / (B.card - 1 : ℝ) := by
  obtain ⟨S, hS, hc⟩ := average G B (B.card / 2) (by omega) (by omega)
  obtain ⟨hs, eq⟩ := mem_powersetCard.mp hS
  have hpos : 0 < S.card := by omega
  refine ⟨S, ⟨hs, card_pos.mp hpos, by omega⟩, eq, ?_⟩
  rw [← eq] at hc
  have bc : (0 : ℝ) < B.card - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < B.card by omega))
  have sc : (0 : ℝ) < S.card := by exact_mod_cast hpos
  have b : (0 : ℝ) < B.card := by linarith
  have hc' : ((cut G B S).card : ℝ) * (B.card * (B.card - 1 : ℝ)) ≤
      (arcs G B).card * (S.card * (B.card - S.card : ℝ)) := by
    rw [← Nat.cast_sub (card_le_card hs), ← Nat.cast_one (R := ℝ),
      ← Nat.cast_sub (show 1 ≤ B.card by omega)]
    exact_mod_cast hc
  have h1 : ((arcs G B).card : ℝ) ≤ ((d : ℝ) - a) * B.card := by
    linarith [h.2.2.2 B]
  have h2 : (0 : ℝ) ≤ B.card - S.card := sub_nonneg.mpr (by exact_mod_cast card_le_card hs)
  rw [div_le_div_iff₀ sc bc]
  apply le_of_mul_le_mul_right _ b
  exact le_trans (le_of_eq (by ring : ((cut G B S).card : ℝ) * (B.card - 1 : ℝ) * B.card =
      (cut G B S).card * (B.card * (B.card - 1 : ℝ))))
    (hc'.trans ((mul_le_mul_of_nonneg_right h1 (mul_nonneg sc.le h2)).trans (le_of_eq (by ring))))

end Bounds

/- 三正则树使用约化词模型。下段词运算和正则性证明取自原项目
   proofs/mo-459627.lean（PR #170315，Apache-2.0），保留通用度数参数。
   Copyright 2026 Guillaume Baud and the Left to Solve contributors. -/

private abbrev TreeWord (d : ℕ) : Type :=
  { l : List (Fin d) // l.IsChain (· ≠ ·) }

private def altWord (d : ℕ) (hd : 3 ≤ d) : ℕ → List (Fin d)
  | 0 => []
  | n + 1 => (if n % 2 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩) :: altWord d hd n

private theorem altWord_length (d : ℕ) (hd : 3 ≤ d) (n : ℕ) : (altWord d hd n).length = n := by
  induction n with
  | zero => simp [altWord]
  | succ n ih => simp [altWord, ih]

private theorem altWord_chain (d : ℕ) (hd : 3 ≤ d) (n : ℕ) :
    (altWord d hd n).IsChain (· ≠ ·) := by
  induction n with
  | zero => simp [altWord]
  | succ n ih =>
    cases n with
    | zero => simp [altWord]
    | succ n =>
      simp only [altWord]
      rw [List.isChain_cons_cons]
      refine ⟨?_, ih⟩
      have hmod : (n + 1) % 2 ≠ n % 2 := by omega
      split_ifs with h1 h2
      · omega
      · simp [Fin.ext_iff]
      · simp [Fin.ext_iff]
      · omega

private theorem infinite_treeWord (d : ℕ) (hd : 3 ≤ d) : Infinite (TreeWord d) := by
  refine Infinite.of_injective (fun n => ⟨altWord d hd n, altWord_chain d hd n⟩) ?_
  intro m n h
  have := congrArg (fun w : TreeWord d => w.1.length) h
  simpa [altWord_length] using this

private def treeGraph (d : ℕ) : SimpleGraph (TreeWord d) where
  Adj u v := (∃ a : Fin d, v.1 = a :: u.1) ∨ (∃ a : Fin d, u.1 = a :: v.1)
  symm := ⟨fun _ _ h => Or.elim h Or.inr Or.inl⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
    · have := congrArg List.length ha; simp at this
    · have := congrArg List.length ha; simp at this⟩

private instance (d : ℕ) : DecidableRel (treeGraph d).Adj :=
  fun u v => decidable_of_iff
    ((u.1.length + 1 = v.1.length ∧ v.1.tail = u.1) ∨
      (v.1.length + 1 = u.1.length ∧ u.1.tail = v.1))
    (by
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · cases hv : v.1 with
          | nil => simp [hv] at h1
          | cons a tl =>
            left; refine ⟨a, ?_⟩
            simp only [hv, List.tail_cons] at h2
            rw [hv, h2]
        · cases hu : u.1 with
          | nil => simp [hu] at h1
          | cons a tl =>
            right; refine ⟨a, ?_⟩
            simp only [hu, List.tail_cons] at h2
            rw [hu, h2]
      · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
        · left; simp [ha]
        · right; simp [ha])

private def treeNbList {d : ℕ} : (l : List (Fin d)) → l.IsChain (· ≠ ·) → Finset (TreeWord d)
  | [], _ => Finset.univ.map
      ⟨fun a : Fin d => ⟨[a], List.isChain_singleton a⟩,
       fun _ _ hab => by simpa using congrArg (fun w : TreeWord d => w.1.head?) hab⟩
  | b :: rest, hl =>
      insert (⟨rest, hl.tail⟩ : TreeWord d)
        ((Finset.univ.filter (fun x : Fin d => x ≠ b)).attach.map
          ⟨fun a : { x : Fin d // x ∈ Finset.univ.filter (fun x : Fin d => x ≠ b) } =>
            ⟨a.1 :: b :: rest, by
              have hmem := a.2
              rw [Finset.mem_filter] at hmem
              exact List.isChain_cons_cons.mpr ⟨hmem.2, hl⟩⟩,
           fun a₁ a₂ ha => by
             have := congrArg (fun w : TreeWord d => w.1.head?) ha
             simp only [List.head?_cons, Option.some.injEq] at this
             exact Subtype.ext this⟩)

private def treeNbFinset {d : ℕ} (u : TreeWord d) : Finset (TreeWord d) :=
  treeNbList u.1 u.2

private theorem mem_treeNbFinset_iff {d : ℕ} (u v : TreeWord d) :
    v ∈ treeNbFinset u ↔ (treeGraph d).Adj u v := by
  rcases u with ⟨_ | ⟨b, rest⟩, hl⟩
  · simp only [treeNbFinset, treeNbList, Finset.mem_map, Finset.mem_univ, true_and, treeGraph]
    constructor
    · rintro ⟨a, rfl⟩
      left; exact ⟨a, rfl⟩
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
      · exact ⟨a, Subtype.ext ha.symm⟩
      · simp at ha
  · simp only [treeNbFinset, treeNbList, Finset.mem_insert, Finset.mem_map, Finset.mem_attach,
      true_and, Subtype.exists, Finset.mem_filter, Finset.mem_univ, treeGraph]
    constructor
    · rintro (rfl | ⟨a, _, rfl⟩)
      · right; exact ⟨b, rfl⟩
      · left; exact ⟨a, rfl⟩
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
      · right
        have hchain := v.2
        rw [ha, List.isChain_cons_cons] at hchain
        exact ⟨a, hchain.1, Subtype.ext ha.symm⟩
      · left
        have hrest : rest = v.1 := by
          have := congrArg List.tail ha
          simpa using this
        exact Subtype.ext hrest.symm

private instance (d : ℕ) : (treeGraph d).LocallyFinite :=
  fun u => Fintype.ofFinset (treeNbFinset u) (mem_treeNbFinset_iff u)

private theorem treeGraph_neighborFinset_eq {d : ℕ} (u : TreeWord d) :
    (treeGraph d).neighborFinset u = treeNbFinset u := by
  ext v; simp [SimpleGraph.mem_neighborFinset, mem_treeNbFinset_iff]

private theorem treeGraph_regular {d : ℕ} (hd : 1 ≤ d) (u : TreeWord d) :
    ((treeGraph d).neighborFinset u).card = d := by
  rw [treeGraph_neighborFinset_eq]
  rcases u with ⟨_ | ⟨b, rest⟩, hl⟩
  · simp [treeNbFinset, treeNbList]
  · simp only [treeNbFinset, treeNbList]
    have hnot : (⟨rest, hl.tail⟩ : TreeWord d) ∉
        ((Finset.univ.filter (fun x : Fin d => x ≠ b)).attach.map
          ⟨fun a : { x : Fin d // x ∈ Finset.univ.filter (fun x : Fin d => x ≠ b) } =>
            (⟨a.1 :: b :: rest, by
              have hmem := a.2
              rw [Finset.mem_filter] at hmem
              exact List.isChain_cons_cons.mpr ⟨hmem.2, hl⟩⟩ : TreeWord d),
           fun a₁ a₂ ha => by
             have := congrArg (fun w : TreeWord d => w.1.head?) ha
             simp only [List.head?_cons, Option.some.injEq] at this
             exact Subtype.ext this⟩) := by
      simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, not_exists]
      intro a ha_mem h
      have hlen := congrArg (fun w : TreeWord d => w.1.length) h
      change (a :: b :: rest).length = rest.length at hlen
      simp only [List.length_cons] at hlen
      omega
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.card_attach]
    have hb : (Finset.univ.filter (fun x : Fin d => x ≠ b)).card = d - 1 := by
      have : Finset.univ.filter (fun x : Fin d => x ≠ b) = (Finset.univ : Finset (Fin d)) \ {b} := by
        ext x; simp
      rw [this, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_univ b))]
      simp
    rw [hb]
    omega

private def reduceWord {d : ℕ} : List (Fin d) → List (Fin d)
  | [] => []
  | a :: xs =>
    match reduceWord xs with
    | [] => [a]
    | b :: ys => if a = b then ys else a :: b :: ys

private theorem reduceWord_chain {d : ℕ} (l : List (Fin d)) :
    (reduceWord l).IsChain (· ≠ ·) := by
  induction l with
  | nil => simp [reduceWord]
  | cons a l ih =>
    simp only [reduceWord]
    cases hr : reduceWord l with
    | nil => simp
    | cons b ys =>
      dsimp only
      split_ifs with h
      · rw [hr] at ih
        exact ih.tail
      · rw [hr] at ih
        exact List.isChain_cons_cons.mpr ⟨h, ih⟩

private theorem reduceWord_eq_self {d : ℕ} {l : List (Fin d)} (hl : l.IsChain (· ≠ ·)) :
    reduceWord l = l := by
  induction l with
  | nil => simp [reduceWord]
  | cons a l ih =>
    cases l with
    | nil => simp [reduceWord]
    | cons b ys =>
      rw [List.isChain_cons_cons] at hl
      rw [reduceWord, ih hl.2]
      dsimp only
      simp [hl.1]

private theorem reduceWord_cons_cons {d : ℕ} (a : Fin d) (l : List (Fin d)) :
    reduceWord (a :: a :: l) = reduceWord l := by
  have hchain := reduceWord_chain l
  simp only [reduceWord]
  cases hr : reduceWord l with
  | nil => simp
  | cons b ys =>
    rw [hr] at hchain
    dsimp only
    split_ifs with h
    · subst h
      cases ys with
      | nil => simp
      | cons c zs =>
        rw [List.isChain_cons_cons] at hchain
        dsimp only
        simp [hchain.1]
    · dsimp only
      simp

private theorem reduceWord_cons_reduceWord {d : ℕ} (a : Fin d) (l : List (Fin d)) :
    reduceWord (a :: reduceWord l) = reduceWord (a :: l) := by
  simp only [reduceWord, reduceWord_eq_self (reduceWord_chain l)]

private theorem reduceWord_append_right {d : ℕ} (u v : List (Fin d)) :
    reduceWord (u ++ reduceWord v) = reduceWord (u ++ v) := by
  induction u with
  | nil => simp [reduceWord_eq_self (reduceWord_chain v)]
  | cons a u ih =>
    simp only [List.cons_append, reduceWord, ih]

private theorem reduceWord_append_left {d : ℕ} (u v : List (Fin d)) :
    reduceWord (reduceWord u ++ v) = reduceWord (u ++ v) := by
  induction u with
  | nil => simp [reduceWord]
  | cons a u ih =>
    simp only [List.cons_append, reduceWord]
    cases hr : reduceWord u with
    | nil =>
      have h1 : reduceWord (u ++ v) = reduceWord v := by
        rw [← ih, hr, List.nil_append]
      rw [List.singleton_append, reduceWord, ← h1]
    | cons b ys =>
      dsimp only
      split_ifs with hab
      · subst hab
        have h1 : reduceWord (a :: ys ++ v) = reduceWord (u ++ v) := by
          rw [← hr, ih]
        have h2 : reduceWord (a :: (u ++ v)) = reduceWord (a :: a :: ys ++ v) := by
          rw [← reduceWord_cons_reduceWord, ← h1, reduceWord_cons_reduceWord]; rfl
        change reduceWord (ys ++ v) = reduceWord (a :: (u ++ v))
        rw [h2, List.cons_append, List.cons_append, reduceWord_cons_cons]
      · change reduceWord (a :: b :: ys ++ v) = reduceWord (a :: (u ++ v))
        have h1 : reduceWord (b :: ys ++ v) = reduceWord (u ++ v) := by
          rw [← hr, ih]
        rw [List.cons_append, List.cons_append, ← reduceWord_cons_reduceWord,
          ← List.cons_append, h1, reduceWord_cons_reduceWord]

private theorem reduceWord_reverse_cancel {d : ℕ} (l : List (Fin d)) :
    reduceWord (l ++ l.reverse) = [] := by
  induction l with
  | nil => simp [reduceWord]
  | cons a l ih =>
    rw [List.cons_append, List.reverse_cons, ← List.append_assoc,
      ← reduceWord_cons_reduceWord, ← reduceWord_append_left (l ++ l.reverse) [a], ih]
    simp [reduceWord]

private def mulR {d : ℕ} (w u : TreeWord d) : TreeWord d :=
  ⟨reduceWord (u.1 ++ w.1), reduceWord_chain _⟩

private theorem mulR_mulR {d : ℕ} (w₁ w₂ u : TreeWord d) :
    mulR w₂ (mulR w₁ u) = mulR ⟨reduceWord (w₁.1 ++ w₂.1), reduceWord_chain _⟩ u := by
  apply Subtype.ext
  simp only [mulR]
  rw [reduceWord_append_left, reduceWord_append_right, List.append_assoc]

private theorem adj_iff_reduceWord_cons {d : ℕ} (u v : TreeWord d) :
    (treeGraph d).Adj u v ↔ ∃ a : Fin d, v.1 = reduceWord (a :: u.1) := by
  constructor
  · intro h
    dsimp only [treeGraph] at h
    rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
    · refine ⟨a, ?_⟩
      rw [ha, reduceWord_eq_self (ha ▸ v.2)]
    · refine ⟨a, ?_⟩
      rw [ha, reduceWord_cons_cons, reduceWord_eq_self v.2]
  · rintro ⟨a, ha⟩
    have hu : reduceWord u.1 = u.1 := reduceWord_eq_self u.2
    simp only [reduceWord, hu] at ha
    dsimp only [treeGraph]
    cases hu_eq : u.1 with
    | nil =>
      left; exact ⟨a, by simpa [hu_eq] using ha⟩
    | cons b ys =>
      rw [hu_eq] at ha
      dsimp only at ha
      split_ifs at ha with hab
      · subst hab; right; exact ⟨a, by simp [ha]⟩
      · left; exact ⟨a, by simp [ha]⟩

private theorem mulR_adj_mp {d : ℕ} (w u v : TreeWord d)
    (h : (treeGraph d).Adj u v) : (treeGraph d).Adj (mulR w u) (mulR w v) := by
  rw [adj_iff_reduceWord_cons] at h ⊢
  rcases h with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  simp only [mulR]
  rw [ha, reduceWord_append_left, List.cons_append]
  rw [← List.singleton_append, ← reduceWord_append_right [a] (u.1 ++ w.1), List.singleton_append]

private def revWord {d : ℕ} (w : TreeWord d) : TreeWord d :=
  ⟨reduceWord w.1.reverse, reduceWord_chain _⟩

private theorem mulR_revWord_cancel {d : ℕ} (w u : TreeWord d) :
    mulR (revWord w) (mulR w u) = u := by
  rw [mulR_mulR]
  apply Subtype.ext
  simp only [mulR, revWord]
  rw [reduceWord_append_right w.1, reduceWord_reverse_cancel]
  simp [reduceWord_eq_self u.2]

private theorem revWord_mulR_cancel {d : ℕ} (w u : TreeWord d) :
    mulR w (mulR (revWord w) u) = u := by
  rw [mulR_mulR]
  apply Subtype.ext
  simp only [mulR, revWord]
  rw [reduceWord_append_left]
  have hrev : w.1.reverse ++ w.1 = w.1.reverse ++ w.1.reverse.reverse := by simp
  rw [hrev, reduceWord_reverse_cancel, List.append_nil]
  exact reduceWord_eq_self u.2

private def mulRIso {d : ℕ} (w : TreeWord d) : (treeGraph d) ≃g (treeGraph d) where
  toFun := mulR w
  invFun := mulR (revWord w)
  left_inv := mulR_revWord_cancel w
  right_inv := revWord_mulR_cancel w
  map_rel_iff' := by
    intro u v
    constructor
    · intro h
      have h1 := mulR_adj_mp (revWord w) (mulR w u) (mulR w v) h
      rwa [mulR_revWord_cancel, mulR_revWord_cancel] at h1
    · exact mulR_adj_mp w u v

private abbrev W := TreeWord 3
private abbrev P := W × W
private abbrev T := treeGraph 3
private abbrev H := T.boxProd T

private instance : DecidableRel H.Adj := fun _ _ =>
  decidable_of_iff _ SimpleGraph.boxProd_adj.symm

private def root : W := ⟨[], by simp⟩
private abbrev len (x : W) := x.1.length
private abbrev dep (p : P) := len p.1 + len p.2
private def up (x : W) : W := ⟨x.1.tail, x.2.tail⟩

private theorem top_zero (x : W) (h : len x = 0) : x = root :=
  Subtype.ext (List.length_eq_zero_iff.mp h)

private theorem up_len (x : W) : len (up x) = len x - 1 := List.length_tail

private theorem up_adj (x : W) (h : 0 < len x) : T.Adj (up x) x := by
  left
  change ∃ a, x.val = a :: x.val.tail
  cases e : x.val with
  | nil => simp [len, e] at h
  | cons a l => exact ⟨a, rfl⟩

private theorem edge_cases {x y : W} (h : T.Adj x y) :
    (len y = len x + 1 ∧ up y = x) ∨ (len x = len y + 1 ∧ up x = y) := by
  rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
  · left
    exact ⟨by simp [len, ha], Subtype.ext (by simp [up, ha])⟩
  · right
    exact ⟨by simp [len, ha], Subtype.ext (by simp [up, ha])⟩

private theorem reach (x : W) : T.Reachable root x := by
  induction hn : len x generalizing x with
  | zero => rw [top_zero x hn]
  | succ n ih =>
    exact (ih (up x) (by rw [up_len, hn]; omega)).trans (up_adj x (by omega)).reachable

private instance : Group W where
  mul := mulR
  one := root
  inv := revWord
  mul_assoc x y z := (mulR_mulR y x z).symm
  one_mul x := show mulR root x = x from Subtype.ext (by simp [mulR, root, reduceWord_eq_self x.2])
  mul_one x := show mulR x root = x from Subtype.ext (by simp [mulR, root, reduceWord_eq_self x.2])
  inv_mul_cancel x := by
    apply Subtype.ext
    change reduceWord (x.1 ++ reduceWord x.1.reverse) = []
    rw [reduceWord_append_right, reduceWord_reverse_cancel]

private theorem cayley (g x y : P) : H.Adj (g * x) (g * y) ↔ H.Adj x y := by
  have eq (a b c : W) : T.Adj (a * b) (a * c) ↔ T.Adj b c := (mulRIso a).map_adj_iff
  simp only [SimpleGraph.boxProd_adj, Prod.fst_mul, Prod.snd_mul, eq, mul_right_inj]

private theorem regular (v : P) : (H.neighborFinset v).card = 6 := by
  have deg (x : W) : T.degree x = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact treeGraph_regular (by decide) x
  rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.degree_boxProd, deg, deg]

private theorem product_expands : expander H 6 2 := by
  have tc : T.Connected :=
    @SimpleGraph.Connected.mk _ T (fun u v => (reach u).symm.trans (reach v)) ⟨root⟩
  refine ⟨tc.boxProd tc, regular, ?_, ?_⟩
  · intro u v
    let g := v * u⁻¹
    let f : H ≃g H := { Equiv.mulLeft g with map_rel_iff' := cayley g _ _ }
    exact ⟨f, show v * u⁻¹ * u = v by simp⟩
  · intro S
    let h₁ : P → P := fun p => (up p.1, p.2)
    let h₂ : P → P := fun p => (p.1, up p.2)
    let edges (f : P → P) := S.image fun p => (p, f p)
    let E := edges h₁ ∪ edges h₂
    have le : E.card ≤ S.card + S.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have cover : arcs H S ⊆ E ∪ E.image Prod.swap := by
      rintro ⟨⟨x,y⟩,⟨z,w⟩⟩ hp
      obtain ⟨hx, hz, ha⟩ := (arc_mem H).mp hp
      rw [SimpleGraph.boxProd_adj] at ha
      change (T.Adj x z ∧ y = w) ∨ (T.Adj y w ∧ x = z) at ha
      rcases ha with ⟨ha, rfl⟩ | ⟨ha, rfl⟩
      · rcases edge_cases ha with ⟨_, e⟩ | ⟨_, e⟩
        · exact mem_union_right _ (mem_image.mpr ⟨((z,y), h₁ (z,y)),
            mem_union_left _ (mem_image_of_mem _ hz), by simp [h₁, e]⟩)
        · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(x,y), hx, by simp [h₁, e]⟩))
      · rcases edge_cases ha with ⟨_, e⟩ | ⟨_, e⟩
        · exact mem_union_right _ (mem_image.mpr ⟨((x,w), h₂ (x,w)),
            mem_union_right _ (mem_image_of_mem _ hz), by simp [h₂, e]⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(x,y), hx, by simp [h₂, e]⟩))
    have hh : (arcs H S).card ≤ 4 * S.card :=
      (card_le_card cover).trans ((card_union_le _ _).trans
        ((Nat.add_le_add le (card_image_le.trans le)).trans (by omega)))
    have hh' : ((arcs H S).card : ℝ) ≤ 4 * S.card := by exact_mod_cast hh
    push_cast
    linarith

private abbrev B (r : ℕ) := ball H (root, root) r

private theorem in_ball {p : P} {r : ℕ} : p ∈ B r ↔ dep p ≤ r := by
  induction r generalizing p with
  | zero =>
    change p ∈ ({(root,root)} : Finset P) ↔ dep p ≤ 0
    rw [mem_singleton]
    constructor
    · rintro rfl; exact le_rfl
    · unfold dep
      intro h
      exact Prod.ext (top_zero _ (by omega)) (top_zero _ (by omega))
  | succ r ih =>
    change p ∈ B r ∪ (B r).biUnion (fun v => H.neighborFinset v) ↔ _
    simp only [mem_union, mem_biUnion, SimpleGraph.mem_neighborFinset, ih,
      SimpleGraph.boxProd_adj, dep]
    constructor
    · rintro (h | ⟨q, hq, (⟨hx, hy⟩ | ⟨hy, hx⟩)⟩)
      · omega
      · rw [← hy]; rcases edge_cases hx with h | h <;> omega
      · rw [← hx]; rcases edge_cases hy with h | h <;> omega
    · intro h
      by_cases hx : 0 < len p.1
      · exact Or.inr ⟨(up p.1, p.2), by simp only [up_len]; omega, Or.inl ⟨up_adj _ hx, rfl⟩⟩
      by_cases hy : 0 < len p.2
      · exact Or.inr ⟨(p.1, up p.2), by simp only [up_len]; omega, Or.inr ⟨up_adj _ hy, rfl⟩⟩
      exact Or.inl (by omega)


/- 树中一个前缀的所有延伸。词从左端增长，所以前缀在列表中表示成后缀。 -/
private def kids (x : W) : Finset W :=
  (T.neighborFinset x).filter fun z => len z = len x + 1

private theorem kid {x z : W} : z ∈ kids x ↔ len z = len x + 1 ∧ up z = x := by
  rw [kids, mem_filter, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨h, e⟩
    rcases edge_cases h with h' | h'
    · exact h'
    · omega
  · rintro ⟨h, rfl⟩
    exact ⟨up_adj z (by omega), h⟩

private theorem kids_card (x : W) : (kids x).card = if len x = 0 then 3 else 2 := by
  have reg : (T.neighborFinset x).card = 3 := treeGraph_regular (by decide) _
  split_ifs with h
  · unfold kids
    rw [filter_true_of_mem, reg]
    intro z hz
    rcases edge_cases ((T.mem_neighborFinset _ _).mp hz) with q | q <;> omega
  · have eq : kids x = (T.neighborFinset x).erase (up x) := by
      ext z
      simp only [kids, mem_filter, mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨ha, he⟩
        exact ⟨fun e => by rw [e, up_len] at he; omega, ha⟩
      · rintro ⟨hne, ha⟩
        rcases edge_cases ha with hh | hh
        · exact ⟨ha, hh.1⟩
        · exact (hne hh.2.symm).elim
    rw [eq, card_erase_of_mem ((T.mem_neighborFinset _ _).mpr
      (up_adj x (Nat.pos_of_ne_zero h)).symm), reg]

private def extn (x : W) : ℕ → Finset W
  | 0 => {x}
  | n + 1 => (extn x n).biUnion kids

private theorem extn_mem {z x : W} {n : ℕ} :
    z ∈ extn x n ↔ len z = len x + n ∧ x.1 <:+ z.1 := by
  induction n generalizing z with
  | zero =>
    rw [extn, mem_singleton, Nat.add_zero]
    exact ⟨by rintro rfl; exact ⟨rfl, List.suffix_rfl⟩,
      fun h => (Subtype.ext (h.2.eq_of_length h.1.symm)).symm⟩
  | succ n ih =>
    rw [extn, mem_biUnion]
    constructor
    · rintro ⟨u, hu, hz⟩
      obtain ⟨hl, rfl⟩ := kid.mp hz
      obtain ⟨hn, hs⟩ := ih.mp hu
      exact ⟨by omega, hs.trans (List.tail_suffix _)⟩
    · rintro ⟨hl, hs⟩
      refine ⟨up z, ih.mpr ⟨by rw [up_len]; omega, ?_⟩, kid.mpr ⟨by rw [up_len]; omega, rfl⟩⟩
      change x.1 <:+ z.1.tail
      unfold len at hl
      cases e : z.1 with
      | nil => simp [e] at hl
      | cons a l =>
        rw [e, List.suffix_cons_iff] at hs
        rcases hs with he | he
        · rw [e, he] at hl; omega
        · exact he

private theorem extn_bound (x : W) (n : ℕ) :
    2 ^ n ≤ (extn x n).card ∧ (extn x n).card ≤ 2 * 2 ^ n := by
  induction n with
  | zero => simp [extn]
  | succ n ih =>
    rw [extn, card_biUnion, pow_succ]
    · cases n with
      | zero =>
        simp only [extn, sum_singleton, kids_card]
        split <;> decide
      | succ n =>
        have two : ∀ y ∈ extn x (n+1), (kids y).card = 2 := by
          intro y hy
          have := (extn_mem.mp hy).1
          rw [kids_card, if_neg (by omega)]
        rw [sum_congr rfl two, sum_const, smul_eq_mul]
        omega
    · intro u _ v _ hne
      exact disjoint_left.mpr fun _ hu hv => hne ((kid.mp hu).2.symm.trans (kid.mp hv).2)

private abbrev leaves (r : ℕ) := extn root r
private theorem leaf {x : W} {r : ℕ} : x ∈ leaves r ↔ len x = r := by
  simp [leaves, extn_mem, root, len]


private theorem next_letter {x a : W} (hs : x.1 <:+ a.1) (lt : len x < len a) :
    ∃ z : W, T.Adj x z ∧ len z = len x + 1 ∧ z.1 <:+ a.1 := by
  obtain ⟨l, hl⟩ := hs
  have hn : l ≠ [] := by
    rintro rfl
    unfold len at lt
    rw [← hl, List.nil_append] at lt
    omega
  have ex : ∃ t c, l = t ++ [c] := by
    cases he : l.reverse with
    | nil => exact (hn (by simpa using congrArg List.reverse he)).elim
    | cons c t => exact ⟨t.reverse, c, by simpa using congrArg List.reverse he⟩
  obtain ⟨t, c, rfl⟩ := ex
  have suf : c :: x.1 <:+ a.1 := ⟨t, by simpa using hl⟩
  exact ⟨⟨_, a.2.suffix suf⟩, Or.inl ⟨c, rfl⟩, rfl, suf⟩

/-- 经过 p 的叶子对。 -/
private def cone (r : ℕ) (p : P) :=
  extn p.1 (r - len p.1) ×ˢ extn p.2 (r - len p.2)

private theorem cone_mem {r : ℕ} {p q : P} (hp : dep p ≤ r) :
    q ∈ cone r p ↔ len q.1 = r ∧ len q.2 = r ∧ p.1.1 <:+ q.1.1 ∧ p.2.1 <:+ q.2.1 := by
  unfold dep at hp
  simp only [cone, mem_product, extn_mem,
    Nat.add_sub_of_le (show len p.1 ≤ r by omega),
    Nat.add_sub_of_le (show len p.2 ≤ r by omega)]
  tauto

private theorem cone_bound {r : ℕ} {p : P} (hp : dep p ≤ r) :
    2 ^ (2*r - dep p) ≤ (cone r p).card ∧ (cone r p).card ≤ 4 * 2 ^ (2*r - dep p) := by
  have eq : 2*r - dep p = (r - len p.1) + (r - len p.2) := by unfold dep at *; omega
  have h1 := extn_bound p.1 (r - len p.1)
  have h2 := extn_bound p.2 (r - len p.2)
  rw [cone, card_product, eq, pow_add]
  exact ⟨Nat.mul_le_mul h1.1 h2.1, (Nat.mul_le_mul h1.2 h2.2).trans (le_of_eq (by ring))⟩

private def border (r : ℕ) (S : Finset P) := (cut H (B r) S).image Prod.fst

private theorem border_in {r : ℕ} {S : Finset P} {p : P} (hp : p ∈ border r S) :
    dep p ≤ r := by
  obtain ⟨⟨x,y⟩, h, rfl⟩ := mem_image.mp hp
  exact in_ball.mp ((arc_mem H).mp (mem_filter.mp h).1).1

private def blocked (r k : ℕ) (S : Finset P) :=
  ((border r S).filter fun z => k ≤ dep z + 1).biUnion (cone r)

private theorem safe_edge {r k : ℕ} {S : Finset P} {q : P} (good : q ∉ blocked r k S)
    {p z : P} (hp : dep p ≤ r) (hz : dep z ≤ r) (lp : k ≤ dep p + 1)
    (lz : k ≤ dep z + 1) (cp : q ∈ cone r p) (cz : q ∈ cone r z) (adj : H.Adj p z) :
    p ∈ S ↔ z ∈ S := by
  have aux {u v : P} (hu : dep u ≤ r) (hv : dep v ≤ r) (lu : k ≤ dep u + 1)
      (cu : q ∈ cone r u) (ha : H.Adj u v) (hin : u ∈ S) : v ∈ S := by
    by_contra hout
    have e : (u,v) ∈ cut H (B r) S := mem_filter.mpr ⟨(arc_mem H).mpr
      ⟨in_ball.mpr hu, in_ball.mpr hv, ha⟩, hin, hout⟩
    exact good (mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_image_of_mem Prod.fst e, lu⟩, cu⟩)
  exact ⟨aux hp hz lp cp adj, aux hz hp lz cz adj.symm⟩

/-- 沿第一个坐标向叶子 a 前进，走到外层时先在第二个坐标后退一步。
    路径始终留在球中，且深度至少为 k-1。 -/
private theorem slide {r k : ℕ} {S : Finset P} {a b : W}
    (ha : len a = r) (hb : len b = r) (good : (a,b) ∉ blocked r k S)
    (x y : W) (sx : x.1 <:+ a.1) (sy : y.1 <:+ b.1)
    (lo : k ≤ len x + len y) (hi : len x + len y ≤ r) :
    (x,y) ∈ S ↔ (a,root) ∈ S := by
  induction he : r - len x generalizing x y with
  | zero =>
    have ex : x = a := Subtype.ext (sx.eq_of_length (by change len x = len a; omega))
    rw [ex, top_zero y (by omega)]
  | succ n ih =>
    obtain ⟨z, adj, ez, sz⟩ := next_letter sx (by omega)
    have cp : (a,b) ∈ cone r (x,y) :=
      (cone_mem (p := (x,y)) hi).mpr ⟨ha, hb, sx, sy⟩
    have mid : ∃ w : W, w.1 <:+ b.1 ∧ k ≤ len z + len w ∧ len z + len w ≤ r ∧
        ((x,y) ∈ S ↔ (x,w) ∈ S) := by
      by_cases h : len x + len y < r
      · exact ⟨y, sy, by omega, by omega, Iff.rfl⟩
      have hu := up_len y
      have su := (List.tail_suffix _).trans sy
      have iu : len x + len (up y) ≤ r := by omega
      refine ⟨up y, su, by omega, by omega, ?_⟩
      exact safe_edge good hi iu (show k ≤ len x + len y + 1 by omega)
        (show k ≤ len x + len (up y) + 1 by omega) cp
        ((cone_mem (p := (x,up y)) iu).mpr ⟨ha, hb, sx, su⟩)
        (SimpleGraph.boxProd_adj.mpr (Or.inr ⟨(up_adj y (by omega)).symm, rfl⟩))
    obtain ⟨w, sw, lw, hw, eq⟩ := mid
    have iw : len x + len w ≤ r := by omega
    refine eq.trans (Iff.trans ?_ (ih z w sz sw lw hw (by omega)))
    exact safe_edge good iw hw (show k ≤ len x + len w + 1 by omega)
      (show k ≤ len z + len w + 1 by omega)
      ((cone_mem (p := (x,w)) iw).mpr ⟨ha, hb, sx, sw⟩)
      ((cone_mem (p := (z,w)) hw).mpr ⟨ha, hb, sz, sw⟩)
      (SimpleGraph.boxProd_adj.mpr (Or.inl ⟨adj, rfl⟩))


private def east (r : ℕ) (S : Finset P) :=
  (leaves r).filter fun a => (a,root) ∈ S

private def northOut (r : ℕ) (S : Finset P) :=
  (leaves r).filter fun b => (root,b) ∉ S

/-- 如果北轴至少有一半叶子在 S 之外，则东轴在 S 中的叶子数由割边数控制。 -/
private theorem axis_bound {r : ℕ} {S : Finset P}
    (maj : (leaves r).card ≤ 2 * (northOut r S).card) :
    (east r S).card ≤ 16 * (border r S).card := by
  have sub : east r S ×ˢ northOut r S ⊆ blocked r r S := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha, hb⟩ := mem_product.mp h
    obtain ⟨ha, hia⟩ := mem_filter.mp ha
    obtain ⟨hb, hob⟩ := mem_filter.mp hb
    have eq := leaf.mp hb
    by_contra good
    exact hob ((slide (leaf.mp ha) eq good root b (by simp [root]) List.suffix_rfl
      (by simp [root, len]; exact eq.ge) (by simp [root, len]; exact eq.le)).mpr hia)
  have bd : (blocked r r S).card ≤ (border r S).card * (8 * 2 ^ r) := by
    unfold blocked
    refine (card_biUnion_le_card_mul _ _ (8 * 2 ^ r) ?_).trans
      (Nat.mul_le_mul_right _ (card_filter_le _ _))
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    refine (cone_bound (border_in h1)).2.trans ?_
    have h3 : 2 ^ (2*r - dep p) ≤ 2 ^ (r+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at h3
    omega
  have hprod := (card_le_card sub).trans bd
  rw [card_product] at hprod
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ r by positivity)
  calc
    _ ≤ (east r S).card * (2 * (northOut r S).card) :=
      Nat.mul_le_mul_left _ ((extn_bound root r).1.trans maj)
    _ = 2 * ((east r S).card * (northOut r S).card) := by ring
    _ ≤ 2 * ((border r S).card * (8 * 2 ^ r)) := Nat.mul_le_mul_left 2 hprod
    _ = _ := by ring

private def part (S : Finset P) (k i : ℕ) :=
  S.filter fun p => dep p = k ∧ len p.1 = i

private theorem same_suffix {u v a : W} (hu : u.1 <:+ a.1) (hv : v.1 <:+ a.1)
    (eq : len u = len v) : u = v := by
  apply Subtype.ext
  unfold len at eq
  rw [List.suffix_iff_eq_drop] at hu hv
  exact hu.trans (by rw [eq]; exact hv.symm)

private theorem part_bound {r k : ℕ} {S : Finset P}
    (maj : (leaves r).card ≤ 2 * (northOut r S).card) (hk : k ≤ r) (i : ℕ) :
    (part S k i).card * 2 ^ (2*r) ≤
      ((blocked r k S).card + 32 * (border r S).card * 2 ^ r) * 2 ^ k := by
  have dj : (↑(part S k i) : Set P).PairwiseDisjoint (cone r) := by
    intro p hp z hz hne
    obtain ⟨_, dp, lp⟩ := mem_filter.mp hp
    obtain ⟨_, dz, lz⟩ := mem_filter.mp hz
    apply disjoint_left.mpr
    intro q h1 h2
    obtain ⟨_, _, sp, tp⟩ := (cone_mem (dp.le.trans hk)).mp h1
    obtain ⟨_, _, sz, tz⟩ := (cone_mem (dz.le.trans hk)).mp h2
    unfold dep at dp dz
    exact hne (Prod.ext (same_suffix sp sz (by omega)) (same_suffix tp tz (by omega)))
  have sub : (part S k i).biUnion (cone r) ⊆ blocked r k S ∪ (east r S ×ˢ leaves r) := by
    rintro ⟨a,b⟩ h
    obtain ⟨⟨x,y⟩, hp, hc⟩ := mem_biUnion.mp h
    obtain ⟨hs, dp, _⟩ := mem_filter.mp hp
    obtain ⟨ha,hb,sx,sy⟩ := (cone_mem (dp.le.trans hk)).mp hc
    by_cases hbad : (a,b) ∈ blocked r k S
    · exact mem_union_left _ hbad
    have he := (slide ha hb hbad x y sx sy dp.ge (dp.le.trans hk)).mp hs
    exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨leaf.mpr ha, he⟩, leaf.mpr hb⟩)
  have low : (part S k i).card * 2 ^ (2*r - k) ≤ ((part S k i).biUnion (cone r)).card := by
    rw [card_biUnion dj, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    have dp := (mem_filter.mp hp).2.1
    exact (show 2 ^ (2*r - k) = 2 ^ (2*r - dep p) by rw [dp]).le.trans
      (cone_bound (dp.le.trans hk)).1
  have hi : (east r S ×ˢ leaves r).card ≤ 32 * (border r S).card * 2 ^ r := by
    rw [card_product]
    exact (Nat.mul_le_mul (axis_bound maj) (extn_bound root r).2).trans (le_of_eq (by ring))
  have est := low.trans ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left hi _)))
  have eq : 2 ^ (2*r) = 2 ^ (2*r - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [eq, ← mul_assoc]
  exact Nat.mul_le_mul_right _ est

private theorem geom_bound (n : ℕ) : (∑ k ∈ range n, 2 ^ k) ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

private theorem blocked_sum (r : ℕ) (S : Finset P) :
    (∑ k ∈ range (r+1), (blocked r k S).card * 2 ^ k) ≤
      (border r S).card * (16 * 2 ^ (2*r)) := by
  let f := fun (z : P) (k : ℕ) =>
    if k ≤ dep z + 1 then (cone r z).card * 2 ^ k else 0
  have each (z : P) (hz : z ∈ border r S) :
      (∑ k ∈ range (r+1), f z k) ≤ 16 * 2 ^ (2*r) := by
    have hin := border_in hz
    have hel : ((range (r+1)).filter fun k => k ≤ dep z + 1) ⊆ range (dep z + 2) := by
      intro k hk
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hk).2)
    unfold f
    rw [← sum_filter, ← mul_sum]
    have hgeo := (sum_le_sum_of_subset hel (f := fun k => (2 : ℕ) ^ k)).trans
      (geom_bound (dep z + 2))
    refine (Nat.mul_le_mul (cone_bound hin).2 hgeo).trans ?_
    rw [mul_assoc, ← pow_add, show 2*r - dep z + (dep z + 2) = 2*r + 2 by omega,
      pow_add]
    exact le_of_eq (by ring)
  calc
    _ ≤ ∑ k ∈ range (r+1), ∑ z ∈ border r S, f z k := by
      apply sum_le_sum
      intro k _
      unfold f blocked
      rw [← sum_filter, ← sum_mul]
      exact Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ z ∈ border r S, ∑ k ∈ range (r+1), f z k := sum_comm
    _ ≤ ∑ _z ∈ border r S, 16 * 2 ^ (2*r) := sum_le_sum each
    _ = _ := by rw [sum_const, smul_eq_mul]


private theorem minority {r : ℕ} {S : Finset P} (sub : S ⊆ B r)
    (maj : (leaves r).card ≤ 2 * (northOut r S).card) :
    S.card ≤ 80 * (r+1) * (cut H (B r) S).card := by
  let D := (border r S).card
  let row := fun i => (range (r+1)).biUnion (fun k => part S k i)
  have bd (i : ℕ) : (row i).card ≤ 80 * D := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ (2*r) by positivity)
    calc
      _ ≤ (∑ k ∈ range (r+1), (part S k i).card) * 2 ^ (2*r) :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ k ∈ range (r+1), ((blocked r k S).card + 32 * D * 2 ^ r) * 2 ^ k := by
        rw [sum_mul]
        exact sum_le_sum fun k hk => part_bound maj (Nat.le_of_lt_succ (mem_range.mp hk)) i
      _ ≤ D * (16 * 2 ^ (2*r)) + 32 * D * 2 ^ r * 2 ^ (r+1) := by
        simp only [add_mul, sum_add_distrib, ← mul_sum]
        exact Nat.add_le_add (blocked_sum r S) (Nat.mul_le_mul_left _ (geom_bound _))
      _ = 80 * D * 2 ^ (2*r) := by rw [two_mul r, pow_add, pow_succ]; ring
  have cover : S ⊆ (range (r+1)).biUnion row := by
    intro p hp
    have hd := in_ball.mp (sub hp)
    exact mem_biUnion.mpr ⟨len p.1, mem_range.mpr (by unfold dep at hd; omega),
      mem_biUnion.mpr ⟨dep p, mem_range.mpr (by omega), mem_filter.mpr ⟨hp, rfl, rfl⟩⟩⟩
  have h := (card_le_card cover).trans
    (card_biUnion_le_card_mul _ row (80 * D) (fun i _ => bd i))
  rw [card_range, ← mul_assoc, mul_comm (r+1) 80] at h
  exact h.trans (Nat.mul_le_mul_left _ card_image_le)

private theorem lower {r : ℕ} {S : Finset P} (hS : smallSide (B r) S) :
    S.card ≤ 80 * (r+1) * (cut H (B r) S).card := by
  by_cases h : (leaves r).card ≤ 2 * (northOut r S).card
  · exact minority hS.1 h
  let Q := B r \ S
  have hc : S.card ≤ Q.card := by
    unfold Q
    rw [card_sdiff_of_subset hS.1]
    have := hS.2.2
    omega
  have hm : (leaves r).card ≤ 2 * (northOut r Q).card := by
    have hcnt := card_filter_add_card_filter_not (s := leaves r) (fun b => (root,b) ∉ S)
    have sub : ((leaves r).filter fun b => ¬ (root,b) ∉ S) ⊆ northOut r Q := by
      intro b hb
      obtain ⟨bl, bs⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨bl, fun e => bs (mem_sdiff.mp e).2⟩
    have := card_le_card sub
    unfold northOut at *
    omega
  have cut_sub : cut H (B r) Q ⊆ (cut H (B r) S).image Prod.swap := by
    rintro ⟨x,y⟩ he
    obtain ⟨he,hx,hy⟩ := mem_filter.mp he
    obtain ⟨bx,by',adj⟩ := (arc_mem H).mp he
    have ys : y ∈ S := by
      by_contra e
      exact hy (mem_sdiff.mpr ⟨by', e⟩)
    exact mem_image.mpr ⟨(y,x), mem_filter.mpr ⟨(arc_mem H).mpr ⟨by', bx, adj.symm⟩,
      ys, (mem_sdiff.mp hx).2⟩, rfl⟩
  exact hc.trans ((minority sdiff_subset hm).trans
    (Nat.mul_le_mul_left _ ((card_le_card cut_sub).trans card_image_le)))



/- 匹配的上界。取第二个词长严格大于第一个词长的一侧。 -/
private def wedge (r : ℕ) := (B r).filter fun p => len p.1 < len p.2
private def rim (r : ℕ) := (B r).filter fun p => len p.2 = len p.1 + 1

private theorem wedge_size (r : ℕ) :
    ((r+1)/2) * 2 ^ r ≤ (wedge r).card := by
  let L := fun i => leaves i ×ˢ leaves (r-i)
  let I := range ((r+1)/2)
  have sub : I.biUnion L ⊆ wedge r := by
    rintro ⟨x,y⟩ h
    obtain ⟨i, hi, h⟩ := mem_biUnion.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    have ex : len x = i := leaf.mp hx
    have ey : len y = r-i := leaf.mp hy
    have := mem_range.mp hi
    exact mem_filter.mpr ⟨in_ball.mpr (show len x + len y ≤ r by omega),
      show len x < len y by omega⟩
  have dj : (↑I : Set ℕ).PairwiseDisjoint L := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun p hp hq =>
      ne ((leaf.mp (mem_product.mp hp).1).symm.trans (leaf.mp (mem_product.mp hq).1))
  refine le_trans ?_ (card_le_card sub)
  rw [card_biUnion dj]
  have eq : ((r+1)/2) * 2 ^ r = ∑ _i ∈ I, 2 ^ r := by simp [I]
  rw [eq]
  apply sum_le_sum
  intro i hi
  have := mem_range.mp hi
  rw [show L i = leaves i ×ˢ leaves (r-i) from rfl, card_product]
  have he : 2 ^ r = 2 ^ i * 2 ^ (r-i) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  exact he.le.trans (Nat.mul_le_mul (extn_bound root _).1 (extn_bound root _).1)

private theorem rim_size (r : ℕ) : (rim r).card ≤ 8 * 2 ^ r := by
  let L := fun k => leaves (k/2) ×ˢ leaves (k-k/2)
  have sub : rim r ⊆ (range (r+1)).biUnion L := by
    intro p hp
    obtain ⟨hb, he⟩ := mem_filter.mp hp
    have hd := in_ball.mp hb
    refine mem_biUnion.mpr ⟨dep p, mem_range.mpr (by omega), mem_product.mpr
      ⟨leaf.mpr ?_, leaf.mpr ?_⟩⟩ <;> unfold dep <;> omega
  have h (k : ℕ) : (L k).card ≤ 4 * 2 ^ k := by
    unfold L
    rw [card_product]
    refine (Nat.mul_le_mul (extn_bound root _).2 (extn_bound root _).2).trans ?_
    have eq : 2 ^ (k/2) * 2 ^ (k-k/2) = 2 ^ k := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    calc
      _ = 4 * (2 ^ (k/2) * 2 ^ (k-k/2)) := by ring
      _ ≤ _ := (congrArg (fun n : ℕ => 4 * n) eq).le
  refine (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum (s := range (r+1)) (fun k _ => h k)).trans ?_))
  rw [← mul_sum]
  exact (Nat.mul_le_mul_left 4 (geom_bound (r+1))).trans
    (le_of_eq (by rw [pow_succ]; ring))


private theorem wedge_cut (r : ℕ) : (cut H (B r) (wedge r)).card ≤ 48 * 2 ^ r := by
  let edges := fun p => (H.neighborFinset p).image (fun q => (p,q))
  have sub : cut H (B r) (wedge r) ⊆ (rim r).biUnion edges := by
    rintro ⟨p,q⟩ h
    obtain ⟨he,hp,hq⟩ := mem_filter.mp h
    obtain ⟨bp,bq,adj⟩ := (arc_mem H).mp he
    have lt : len p.1 < len p.2 := (mem_filter.mp hp).2
    have ge : len q.2 ≤ len q.1 := le_of_not_gt (fun h => hq (mem_filter.mpr ⟨bq, h⟩))
    have eq : len p.2 = len p.1 + 1 := by
      rcases SimpleGraph.boxProd_adj.mp adj with ⟨h, e⟩ | ⟨h, e⟩
      · rw [← e] at ge
        rcases edge_cases h with h | h <;> omega
      · rw [← e] at ge
        rcases edge_cases h with h | h <;> omega
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨bp, eq⟩,
      mem_image.mpr ⟨q, (H.mem_neighborFinset p q).mpr adj, rfl⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ edges 6
    (fun p _ => card_image_le.trans (regular p).le)).trans ?_)
  exact (Nat.mul_le_mul_right 6 (rim_size r)).trans (le_of_eq (by ring))

private theorem wedge_upper (r : ℕ) (hr : 1 ≤ r) :
    ∃ S : Finset P, smallSide (B r) S ∧ r * (cut H (B r) S).card ≤ 96 * S.card := by
  have sub : wedge r ⊆ B r := filter_subset _ _
  have rev : (wedge r).image Prod.swap ⊆ B r \ wedge r := by
    intro q h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hb,lt⟩ := mem_filter.mp hp
    have hd := in_ball.mp hb
    refine mem_sdiff.mpr ⟨in_ball.mpr ?_, fun h => (not_lt_of_ge lt.le) (mem_filter.mp h).2⟩
    simpa only [dep, Prod.fst_swap, Prod.snd_swap, add_comm] using hd
  have size := wedge_size r
  refine ⟨wedge r, ⟨sub, card_pos.mp (lt_of_lt_of_le ?_ size), ?_⟩, ?_⟩
  · exact Nat.mul_pos (by omega) (by positivity)
  · have hh := card_le_card rev
    rw [card_image_of_injective _ Prod.swap_injective, card_sdiff_of_subset sub] at hh
    have := card_le_card sub
    omega
  calc
    _ ≤ (2 * ((r+1)/2)) * (48 * 2 ^ r) := Nat.mul_le_mul (by omega) (wedge_cut r)
    _ = 96 * (((r+1)/2) * 2 ^ r) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ size


/-- 自同构保球，也保持球内割的大小。 -/
private theorem transport (o o' : P) (r : ℕ) (S : Finset P)
    (hs : smallSide (ball H o r) S) :
    ∃ S' : Finset P, smallSide (ball H o' r) S' ∧ S.card = S'.card ∧
      (cut H (ball H o r) S).card = (cut H (ball H o' r) S').card := by
  obtain ⟨φ, rfl⟩ := product_expands.2.2.1 o o'
  have bm (k : ℕ) (x : P) : φ x ∈ ball H (φ o) k ↔ x ∈ ball H o k := by
    induction k generalizing x with
    | zero =>
      rw [ball, ball, mem_singleton, mem_singleton]
      exact φ.injective.eq_iff
    | succ k ih =>
      simp only [ball, mem_union, mem_biUnion, SimpleGraph.mem_neighborFinset, ih]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨y, hy, ha⟩
        obtain ⟨z, rfl⟩ := φ.surjective y
        exact ⟨z, (ih z).mp hy, φ.map_adj_iff.mp ha⟩
      · rintro ⟨y, hy, ha⟩
        exact ⟨φ y, (ih y).mpr hy, φ.map_adj_iff.mpr ha⟩
  have bc : (ball H o r).card = (ball H (φ o) r).card :=
    card_equiv φ.toEquiv (fun x => (bm r x).symm)
  have sc : (S.image φ).card = S.card := card_image_of_injective S φ.injective
  refine ⟨S.image φ, ⟨?_, hs.2.1.image _, ?_⟩, sc.symm, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact (bm r y).mpr (hs.1 hy)
  · rw [sc, ← bc]; exact hs.2.2
  · apply card_equiv (Equiv.prodCongr φ.toEquiv φ.toEquiv)
    rintro ⟨x,y⟩
    change (x,y) ∈ cut H (ball H o r) S ↔ (φ x, φ y) ∈ cut H (ball H (φ o) r) (S.image φ)
    have mi (z : P) : φ z ∈ S.image φ ↔ z ∈ S := by
      constructor
      · intro h
        obtain ⟨u, hu, e⟩ := mem_image.mp h
        exact φ.injective e ▸ hu
      · exact fun h => mem_image_of_mem φ h
    simp only [cut, mem_filter, arc_mem, bm, φ.map_adj_iff, mi]

private theorem lower_at (o : P) (r : ℕ) (S : Finset P) (hs : smallSide (ball H o r) S) :
    S.card ≤ 80 * (r+1) * (cut H (ball H o r) S).card := by
  obtain ⟨Q, hQ, eq, eq'⟩ := transport o (root,root) r S hs
  rw [eq, eq']
  exact lower hQ

private theorem slow (o : P) (C q : ℝ) (hc : 0 < C) (hq : 0 < q) (hq' : q < 1) :
    ∃ N : ℕ, ∀ r ≥ N, ∀ S : Finset P, smallSide (ball H o r) S →
      C * q ^ r < ((cut H (ball H o r) S).card : ℝ) / S.card := by
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hq.le hq').add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq')
  have ev := lim.eventually_lt_const (show (0 : ℝ) + 0 < 1 / (80*C) by rw [zero_add]; positivity)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ev
  refine ⟨N, ?_⟩
  intro r hr S hS
  have small : ((r : ℝ) * q ^ r + q ^ r) * (80*C) < 1 := by
    rw [← lt_div_iff₀ (by positivity : (0 : ℝ) < 80*C)]
    simpa using hN r hr
  have hs : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS.2.1
  have bd : (S.card : ℝ) ≤ 80 * ((r : ℝ) + 1) * (cut H (ball H o r) S).card := by
    exact_mod_cast lower_at o r S hS
  rw [lt_div_iff₀ hs]
  apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℝ) ≤ 80 * ((r : ℝ)+1))
  calc
    _ = ((r * q ^ r + q ^ r) * (80*C)) * S.card := by ring
    _ < 1 * (S.card : ℝ) := mul_lt_mul_of_pos_right small hs
    _ ≤ _ := by rw [one_mul]; exact bd

end BallCuts

open BallCuts in
theorem OMA.solution : type_of% @OMA.S_mo_459627_c2.main := by
  constructor
  · intro V _ _ G _ _ d a hd ha h o r hr
    have dp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have base : (1 : ℝ) < 1 + a / d := by
      exact lt_add_of_pos_right _ (div_pos ha dp)
    have growth (n : ℕ) : (1 + a / d) ^ n ≤ ((ball G o n).card : ℝ) := by
      induction n with
      | zero => simp [ball]
      | succ n ih =>
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (growthStep G d hd a h o n)
    refine ⟨growth r, upper G d a h _ ?_⟩
    have hh : (1 : ℝ) < (ball G o r).card :=
      (one_lt_pow₀ base (by omega : r ≠ 0)).trans_le (growth r)
    exact_mod_cast hh
  · let _ : Infinite W := infinite_treeWord 3 (by decide)
    refine ⟨P, inferInstance, inferInstance, inferInstance, H, inferInstance, inferInstance,
      product_expands, cayley, ?_⟩
    intro o
    refine ⟨?_, slow o⟩
    intro r hr
    obtain ⟨S, hS, h⟩ := wedge_upper r hr
    obtain ⟨Q, hQ, eq, ceq⟩ := transport (root,root) o r S hS
    refine ⟨lower_at o r, Q, hQ, ?_⟩
    rw [← eq, ← ceq]
    exact h

