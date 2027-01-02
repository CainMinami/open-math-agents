import OMAReductions.R_wpc_graph_isomorphism_in_p_R1_H2_R2
import Mathlib

-- Credit: @fullstackzach

/-!
Proof of wpc-graph-isomorphism-in-p.R1.H2.R2.H1: uniform polynomial-time conversion of finite
graphs into the robust half-regular class with square-root isomorphism motion witness.

Strategy:
1. Pad any graph `g` on `n` vertices with `n * n` isolated vertices to `pad g` on `n + n * n`
   vertices, then apply the 5-block antipodal double gadget `gadget` from
   `proofs/wpc-graph-isomorphism-in-p.R1.H1.lean` to obtain `f g = gadget (pad g)` on
   `64 * (n + n * n) + 126` vertices.
2. All four structural properties (half-regularity, diameter at most 3, clique of size at least
   `3 * N / 8`, and `N / 32`-connectivity) hold immediately from `gadget`.
3. On equal-order inputs `g.n = h.n`, isolated-vertex cancellation yields
   `isIsomorphic (f g, f h) = isIsomorphic (g, h)`, and lifting an isomorphism `g ≃g h` via the
   identity on the `n * n` padding vertices moves at most `2 * n ≤ Nat.sqrt (f g).n` vertices.
4. Polynomial-time TM2 computability of `(g, h) ↦ (f g, f p.2)` and of
   `p ↦ decide (p.1.n = p.2.n) && a (f p.1, f p.2)` follows by composing a raw-bitstring
   framing bridge (`encRaw` / `decRaw`) with the `PolyTimeLib` combinators, `CompTM2.tm2_poly_comp`,
   and a 2-branch `CompTM2.tm2_poly_and` combiner.

Includes the gadget and `CompTM2` composition from `proofs/wpc-graph-isomorphism-in-p.R1.H1.lean`,
and the `BitstringEncoding` / `PolyTimeLib` / `PolyTimeRatLib` library from Formal Conjectures
(pinned revision 9097e2f90e66), Robert Thomas Collins (MIT), and `proofs/mo-423115.R1.H1.lean`
(@istamenkovic).
-/

-- Step wpc-graph-isomorphism-in-p.R1.H2.R2.H1: hypothesis H1 of reduction wpc-graph-isomorphism-in-p.R1.H2.R2
-- Credit: @fullstackzach

namespace OMA_wpc_gi_R1_H1

open OMA.S_wpc_graph_isomorphism_in_p

/-!  Section 1: Graph gadget `f` and its structural properties -/

abbrev halfSize (n : ℕ) : ℕ := 32 * n + 63
abbrev fullSize (n : ℕ) : ℕ := 64 * n + 126

inductive Block
  | A | Ka | Kb | Za | Zb
  deriving DecidableEq

instance : Fintype Block :=
  ⟨{.A, .Ka, .Kb, .Za, .Zb}, by intro b; cases b <;> simp⟩

def blkOf (n : ℕ) (u : Fin (halfSize n)) : Block :=
  if u.val < n then .A
  else if u.val < 13 * n + 24 then .Ka
  else if u.val < 25 * n + 48 then .Kb
  else if u.val < 29 * n + 56 then .Za
  else .Zb

def blkAdj : Block → Block → Bool
  | .A,  .Ka => true | .A,  .Kb => true | .A,  .Za => true
  | .Ka, .A  => true | .Ka, .Ka => true | .Ka, .Kb => true | .Ka, .Za => true | .Ka, .Zb => true
  | .Kb, .A  => true | .Kb, .Ka => true | .Kb, .Kb => true
  | .Za, .A  => true | .Za, .Ka => true | .Za, .Za => true
  | .Zb, .Ka => true | .Zb, .Zb => true
  | _,   _   => false

lemma blkAdj_symm (a b : Block) : blkAdj a b = blkAdj b a := by
  cases a <;> cases b <;> rfl

def halfAdj (g : FiniteGraph) (u v : Fin (halfSize g.n)) : Prop :=
  if hu : u.val < g.n then
    if hv : v.val < g.n then
      g.graph.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
    else
      blkAdj .A (blkOf g.n v) = true
  else if v.val < g.n then
    blkAdj (blkOf g.n u) .A = true
  else
    u ≠ v ∧ blkAdj (blkOf g.n u) (blkOf g.n v) = true

def halfGraph (g : FiniteGraph) : SimpleGraph (Fin (halfSize g.n)) where
  Adj := halfAdj g
  symm := ⟨by
    intro u v h
    unfold halfAdj at h ⊢
    by_cases hu : u.val < g.n <;> by_cases hv : v.val < g.n <;> simp only [hu, hv, ↓reduceDIte, ↓reduceIte] at h ⊢
    · exact g.graph.symm.symm _ _ h
    · rwa [blkAdj_symm]
    · rwa [blkAdj_symm]
    · exact ⟨h.1.symm, by rw [blkAdj_symm]; exact h.2⟩⟩
  loopless := ⟨by
    intro u h
    unfold halfAdj at h
    by_cases hu : u.val < g.n <;> simp only [hu, ↓reduceDIte, ↓reduceIte] at h
    · exact g.graph.loopless.irrefl _ h
    · exact h.1 rfl⟩

def side (n : ℕ) (x : Fin (fullSize n)) : Bool :=
  decide (halfSize n ≤ x.val)

def proj (n : ℕ) (x : Fin (fullSize n)) : Fin (halfSize n) :=
  ⟨if x.val < halfSize n then x.val else x.val - halfSize n, by
    have hx := x.isLt; unfold halfSize fullSize at *; split_ifs <;> omega⟩

def liftV (n : ℕ) (s : Bool) (u : Fin (halfSize n)) : Fin (fullSize n) :=
  ⟨if s then u.val + halfSize n else u.val, by
    have hu := u.isLt; unfold halfSize fullSize at *; split_ifs <;> omega⟩

@[simp] lemma side_liftV (n : ℕ) (s : Bool) (u : Fin (halfSize n)) :
    side n (liftV n s u) = s := by
  unfold side liftV
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_le]; exact u.isLt
  · simp only [↓reduceIte, decide_eq_true_eq]; omega

@[simp] lemma proj_liftV (n : ℕ) (s : Bool) (u : Fin (halfSize n)) :
    proj n (liftV n s u) = u := by
  ext; unfold proj liftV
  cases s
  · simp [u.isLt]
  · have hu := u.isLt; simp only [↓reduceIte]; split_ifs <;> omega

@[simp] lemma liftV_side_proj (n : ℕ) (x : Fin (fullSize n)) :
    liftV n (side n x) (proj n x) = x := by
  ext; unfold liftV side proj
  by_cases h : x.val < halfSize n
  · have h1 : ¬ (halfSize n ≤ x.val) := by omega
    simp [h, h1]
  · have h1 : halfSize n ≤ x.val := by omega
    simp [h, h1]

def fullAdj (g : FiniteGraph) (x y : Fin (fullSize g.n)) : Prop :=
  if side g.n x = side g.n y then
    (halfGraph g).Adj (proj g.n x) (proj g.n y)
  else
    proj g.n x ≠ proj g.n y ∧ ¬ (halfGraph g).Adj (proj g.n x) (proj g.n y)

def fullGraph (g : FiniteGraph) : SimpleGraph (Fin (fullSize g.n)) where
  Adj := fullAdj g
  symm := ⟨by
    intro x y h
    unfold fullAdj at h ⊢
    by_cases hs : side g.n x = side g.n y
    · rw [if_pos hs] at h; rw [if_pos hs.symm]
      exact (halfGraph g).symm.symm _ _ h
    · have hs' : side g.n y ≠ side g.n x := Ne.symm hs
      rw [if_neg hs] at h; rw [if_neg hs']
      exact ⟨h.1.symm, fun hadj => h.2 ((halfGraph g).symm.symm _ _ hadj)⟩⟩
  loopless := ⟨by
    intro x h
    unfold fullAdj at h
    rw [if_pos rfl] at h
    exact (halfGraph g).loopless.irrefl _ h⟩

def gadget (g : FiniteGraph) : FiniteGraph :=
  ⟨fullSize g.n, fullGraph g⟩

lemma gadget_regular (g : FiniteGraph) (x : Fin (fullSize g.n)) :
    2 * (Nat.card ((fullGraph g).neighborSet x) + 1) = fullSize g.n := by
  classical
  let e : ((fullGraph g).neighborSet x) ≃ {v : Fin (halfSize g.n) // v ≠ proj g.n x} :=
    { toFun := fun y => ⟨proj g.n y.1, by
        intro heq
        have hy : fullAdj g x y.1 := y.2
        unfold fullAdj at hy
        split_ifs at hy
        · rw [heq] at hy; exact (halfGraph g).loopless.irrefl _ hy
        · exact hy.1 heq.symm⟩
      invFun := fun v =>
        ⟨liftV g.n (if (halfGraph g).Adj (proj g.n x) v.1 then side g.n x else !(side g.n x)) v.1, by
          show fullAdj g x _
          unfold fullAdj
          simp only [side_liftV, proj_liftV]
          by_cases h : (halfGraph g).Adj (proj g.n x) v.1
          · simp [h]
          · have hne : side g.n x ≠ !(side g.n x) := by cases side g.n x <;> decide
            simp [h, hne, v.2.symm]⟩
      left_inv := by
        rintro ⟨y, hy⟩
        ext1
        have hy' : fullAdj g x y := hy
        unfold fullAdj at hy'
        by_cases hs : side g.n x = side g.n y
        · simp only [hs, ↓reduceIte] at hy'
          simp [hy', hs]
        · simp only [hs, ↓reduceIte] at hy'
          have hnot : (!side g.n x) = side g.n y := by
            cases h1 : side g.n x <;> cases h2 : side g.n y <;> simp_all
          simp [hy'.2, hnot]
      right_inv := by
        rintro ⟨v, hv⟩
        ext1
        simp }
  have hcard : Nat.card ((fullGraph g).neighborSet x) = Nat.card {v : Fin (halfSize g.n) // v ≠ proj g.n x} :=
    Nat.card_congr e
  have hcard2 : Nat.card {v : Fin (halfSize g.n) // v ≠ proj g.n x} = halfSize g.n - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hcard, hcard2]
  unfold halfSize fullSize
  omega

lemma gadget_clique (g : FiniteGraph) :
    Nonempty ((⊤ : SimpleGraph (Fin (3 * fullSize g.n / 8))) ↪g fullGraph g) := by
  have hlt (i : Fin (3 * fullSize g.n / 8)) : g.n + i.val < halfSize g.n := by
    have hi := i.isLt; unfold fullSize halfSize at *; omega
  have hlt2 (i : Fin (3 * fullSize g.n / 8)) : g.n + i.val < 25 * g.n + 48 := by
    have hi := i.isLt; unfold fullSize at *; omega
  let emb : Fin (3 * fullSize g.n / 8) ↪ Fin (fullSize g.n) :=
    ⟨fun i => liftV g.n false ⟨g.n + i.val, hlt i⟩, by
      intro i j hij
      have := congrArg (fun x => (proj g.n x).val) hij
      simp only [proj_liftV] at this
      ext; omega⟩
  refine ⟨⟨emb, ?_⟩⟩
  intro i j
  rw [SimpleGraph.top_adj]
  change fullAdj g (liftV g.n false ⟨g.n + i.val, hlt i⟩) (liftV g.n false ⟨g.n + j.val, hlt j⟩) ↔ i ≠ j
  unfold fullAdj
  simp only [side_liftV, proj_liftV, ↓reduceIte]
  show halfAdj g _ _ ↔ i ≠ j
  unfold halfAdj
  have hi : ¬ (g.n + i.val < g.n) := by omega
  have hj : ¬ (g.n + j.val < g.n) := by omega
  simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
  have hbi : blkOf g.n ⟨g.n + i.val, hlt i⟩ = .Ka ∨ blkOf g.n ⟨g.n + i.val, hlt i⟩ = .Kb := by
    have := hlt2 i
    unfold blkOf; dsimp only; split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
  have hbj : blkOf g.n ⟨g.n + j.val, hlt j⟩ = .Ka ∨ blkOf g.n ⟨g.n + j.val, hlt j⟩ = .Kb := by
    have := hlt2 j
    unfold blkOf; dsimp only; split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
  have hadj : blkAdj (blkOf g.n ⟨g.n + i.val, hlt i⟩) (blkOf g.n ⟨g.n + j.val, hlt j⟩) = true := by
    rcases hbi with h1 | h1 <;> rcases hbj with h2 | h2 <;> simp [h1, h2, blkAdj]
  simp only [hadj, and_true, ne_eq, Fin.mk.injEq, add_right_inj, Fin.ext_iff]

lemma blkOf_eq_A_iff (n : ℕ) (u : Fin (halfSize n)) : blkOf n u = .A ↔ u.val < n := by
  unfold blkOf; split_ifs with h1 <;> simp [h1]

lemma halfAdj_of_not_both_A (g : FiniteGraph) {u v : Fin (halfSize g.n)}
    (h : blkOf g.n u ≠ .A ∨ blkOf g.n v ≠ .A) :
    (halfGraph g).Adj u v ↔ u ≠ v ∧ blkAdj (blkOf g.n u) (blkOf g.n v) = true := by
  show halfAdj g u v ↔ _
  unfold halfAdj
  by_cases hu : u.val < g.n <;> by_cases hv : v.val < g.n
  · exfalso
    rcases h with h | h
    · exact h ((blkOf_eq_A_iff g.n u).2 hu)
    · exact h ((blkOf_eq_A_iff g.n v).2 hv)
  · have hbu : blkOf g.n u = .A := (blkOf_eq_A_iff g.n u).2 hu
    have hne : u ≠ v := fun heq => hv (heq ▸ hu)
    simp [hu, hv, hbu, hne]
  · have hbv : blkOf g.n v = .A := (blkOf_eq_A_iff g.n v).2 hv
    have hne : u ≠ v := fun heq => hu (heq.symm ▸ hv)
    simp [hu, hv, hbv, hne]
  · simp [hu, hv]

lemma fullAdj_of_not_both_A (g : FiniteGraph) {x y : Fin (fullSize g.n)}
    (h : blkOf g.n (proj g.n x) ≠ .A ∨ blkOf g.n (proj g.n y) ≠ .A) :
    (fullGraph g).Adj x y ↔
      proj g.n x ≠ proj g.n y ∧
        (if side g.n x = side g.n y then
          blkAdj (blkOf g.n (proj g.n x)) (blkOf g.n (proj g.n y)) = true
        else
          blkAdj (blkOf g.n (proj g.n x)) (blkOf g.n (proj g.n y)) = false) := by
  show fullAdj g x y ↔ _
  unfold fullAdj
  by_cases hs : side g.n x = side g.n y
  · simp only [hs, ↓reduceIte, halfAdj_of_not_both_A g h]
  · simp only [hs, ↓reduceIte, halfAdj_of_not_both_A g h]
    constructor
    · rintro ⟨hne, hnot⟩
      refine ⟨hne, ?_⟩
      cases hb : blkAdj (blkOf g.n (proj g.n x)) (blkOf g.n (proj g.n y))
      · rfl
      · exfalso; exact hnot ⟨hne, hb⟩
    · rintro ⟨hne, hfalse⟩
      exact ⟨hne, fun ⟨_, ht⟩ => by rw [hfalse] at ht; cases ht⟩

def repPt (n : ℕ) (s : Bool) : Block → Fin (fullSize n)
  | .A  => liftV n s ⟨0, by unfold halfSize; omega⟩
  | .Ka => liftV n s ⟨n, by unfold halfSize; omega⟩
  | .Kb => liftV n s ⟨13 * n + 24, by unfold halfSize; omega⟩
  | .Za => liftV n s ⟨25 * n + 48, by unfold halfSize; omega⟩
  | .Zb => liftV n s ⟨29 * n + 56, by unfold halfSize; omega⟩

lemma side_repPt (n : ℕ) (s : Bool) (b : Block) : side n (repPt n s b) = s := by
  cases b <;> simp [repPt]

lemma blkOf_proj_repPt (n : ℕ) (s : Bool) (b : Block) (hb : b ≠ .A) :
    blkOf n (proj n (repPt n s b)) = b := by
  cases b
  · contradiction
  · simp only [repPt, proj_liftV, blkOf]; split_ifs <;> first | rfl | omega
  · simp only [repPt, proj_liftV, blkOf]; split_ifs <;> first | rfl | omega
  · simp only [repPt, proj_liftV, blkOf]; split_ifs <;> first | rfl | omega
  · simp only [repPt, proj_liftV, blkOf]; split_ifs <;> first | rfl | omega

lemma fullAdj_pure (g : FiniteGraph) {x y : Fin (fullSize g.n)}
    (hx : blkOf g.n (proj g.n x) ≠ .A ∨ blkOf g.n (proj g.n y) ≠ .A)
    (hblk : blkOf g.n (proj g.n x) ≠ blkOf g.n (proj g.n y))
    (hadj : (if side g.n x = side g.n y then
      blkAdj (blkOf g.n (proj g.n x)) (blkOf g.n (proj g.n y))
      else !(blkAdj (blkOf g.n (proj g.n x)) (blkOf g.n (proj g.n y)))) = true) :
    (fullGraph g).Adj x y := by
  rw [fullAdj_of_not_both_A g hx]
  refine ⟨fun hp => hblk (congrArg (blkOf g.n) hp), ?_⟩
  by_cases hs : side g.n x = side g.n y
  · simp only [hs, ↓reduceIte] at hadj ⊢; exact hadj
  · simp only [hs, ↓reduceIte, Bool.not_eq_true'] at hadj ⊢; exact hadj

lemma fullAdj_same_pure (g : FiniteGraph) {x y : Fin (fullSize g.n)}
    (hxy : x ≠ y) (hs : side g.n x = side g.n y)
    (hbx : blkOf g.n (proj g.n x) ≠ .A)
    (hb : blkOf g.n (proj g.n x) = blkOf g.n (proj g.n y)) :
    (fullGraph g).Adj x y := by
  rw [fullAdj_of_not_both_A g (Or.inl hbx)]
  refine ⟨fun hp => hxy (by rw [← liftV_side_proj g.n x, ← liftV_side_proj g.n y, hs, hp]), ?_⟩
  simp only [hs, ↓reduceIte, ← hb]
  cases h : blkOf g.n (proj g.n x)
  · exact absurd h hbx
  · rfl
  · rfl
  · rfl
  · rfl

def pairAdj (p q : Bool × Block) : Bool :=
  if p.1 = q.1 then blkAdj p.2 q.2 else !(blkAdj p.2 q.2)

def stepOK (p q : Bool × Block) : Bool :=
  decide (p.2 ≠ q.2) && pairAdj p q

def pureBlks : List (Bool × Block) :=
  [(false, .Ka), (false, .Kb), (false, .Za), (false, .Zb),
   (true, .Ka), (true, .Kb), (true, .Za), (true, .Zb)]

def findMid (p q : Bool × Block) : List (Bool × Block) :=
  if stepOK p q then []
  else match pureBlks.find? (fun m => stepOK p m && stepOK m q) with
    | some m => [m]
    | none =>
      match pureBlks.findSome? (fun m1 =>
        if stepOK p m1 then
          (pureBlks.find? (fun m2 => stepOK m1 m2 && stepOK m2 q)).map (fun m2 => [m1, m2])
        else none) with
      | some ms => ms
      | none => []

def checkMid (p q : Bool × Block) : Bool :=
  match findMid p q with
  | [] => stepOK p q
  | [m] => decide (m.2 ≠ .A) && stepOK p m && stepOK m q
  | [m1, m2] => decide (m1.2 ≠ .A) && decide (m2.2 ≠ .A) && stepOK p m1 && stepOK m1 m2 && stepOK m2 q
  | _ => false

lemma checkMid_true (s1 s2 : Bool) (b1 b2 : Block) :
    checkMid (s1, b1) (s2, b2) = true := by
  cases s1 <;> cases s2 <;> cases b1 <;> cases b2 <;> rfl

lemma findMid_spec (p q : Bool × Block) :
    (∀ m ∈ findMid p q, m.2 ≠ .A) ∧
    match findMid p q with
    | [] => stepOK p q = true
    | [m] => stepOK p m = true ∧ stepOK m q = true
    | [m1, m2] => stepOK p m1 = true ∧ stepOK m1 m2 = true ∧ stepOK m2 q = true
    | _ => False := by
  have hc := checkMid_true p.1 q.1 p.2 q.2
  unfold checkMid at hc
  cases hm : findMid p q with
  | nil => rw [hm] at hc; exact ⟨by simp, hc⟩
  | cons m1 rest =>
    cases rest with
    | nil =>
      rw [hm] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨by intro m hm'; simp at hm'; subst hm'; exact hc.1.1, hc.1.2, hc.2⟩
    | cons m2 rest2 =>
      cases rest2 with
      | nil =>
        rw [hm] at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨?_, hc.1.1.2, hc.1.2, hc.2⟩
        intro m hm'; simp at hm'
        rcases hm' with rfl | rfl
        · exact hc.1.1.1.1
        · exact hc.1.1.1.2
      | cons _ _ => rw [hm] at hc; cases hc

lemma adj_of_stepOK (g : FiniteGraph) {x y : Fin (fullSize g.n)}
    (hx : blkOf g.n (proj g.n x) ≠ .A ∨ blkOf g.n (proj g.n y) ≠ .A)
    (h : stepOK (side g.n x, blkOf g.n (proj g.n x)) (side g.n y, blkOf g.n (proj g.n y)) = true) :
    (fullGraph g).Adj x y := by
  simp only [stepOK, pairAdj, Bool.and_eq_true, decide_eq_true_eq] at h
  exact fullAdj_pure g hx h.1 h.2

lemma gadget_diam (g : FiniteGraph) (x y : Fin (fullSize g.n)) :
    ∃ p : (fullGraph g).Walk x y, p.length ≤ 3 := by
  by_cases hxy : x = y
  · subst hxy; exact ⟨SimpleGraph.Walk.nil, by simp⟩
  set px := (side g.n x, blkOf g.n (proj g.n x))
  set py := (side g.n y, blkOf g.n (proj g.n y))
  have hspec := findMid_spec px py
  rcases hspec with ⟨hpure, hmatch⟩
  cases hm : findMid px py with
  | nil =>
    rw [hm] at hmatch
    have hne : px.2 ≠ py.2 := by
      simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at hmatch; exact hmatch.1
    have hnotA : px.2 ≠ .A ∨ py.2 ≠ .A := by
      by_cases h : px.2 = .A
      · exact Or.inr (fun h2 => hne (h.trans h2.symm))
      · exact Or.inl h
    exact ⟨SimpleGraph.Walk.cons (adj_of_stepOK g hnotA hmatch) SimpleGraph.Walk.nil, by simp⟩
  | cons m1 rest =>
    cases rest with
    | nil =>
      rw [hm] at hmatch hpure
      have hm1A : m1.2 ≠ .A := hpure m1 (by simp)
      let r1 := repPt g.n m1.1 m1.2
      have hr1 : (side g.n r1, blkOf g.n (proj g.n r1)) = m1 :=
        Prod.ext (side_repPt g.n m1.1 m1.2) (blkOf_proj_repPt g.n m1.1 m1.2 hm1A)
      have h1 : (fullGraph g).Adj x r1 :=
        adj_of_stepOK g (Or.inr (by rw [blkOf_proj_repPt g.n m1.1 m1.2 hm1A]; exact hm1A)) (by rw [hr1]; exact hmatch.1)
      have h2 : (fullGraph g).Adj r1 y :=
        adj_of_stepOK g (Or.inl (by rw [blkOf_proj_repPt g.n m1.1 m1.2 hm1A]; exact hm1A)) (by rw [hr1]; exact hmatch.2)
      exact ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil), by simp⟩
    | cons m2 rest2 =>
      cases rest2 with
      | nil =>
        rw [hm] at hmatch hpure
        have hm1A : m1.2 ≠ .A := hpure m1 (by simp)
        have hm2A : m2.2 ≠ .A := hpure m2 (by simp)
        let r1 := repPt g.n m1.1 m1.2
        let r2 := repPt g.n m2.1 m2.2
        have hr1 : (side g.n r1, blkOf g.n (proj g.n r1)) = m1 :=
          Prod.ext (side_repPt g.n m1.1 m1.2) (blkOf_proj_repPt g.n m1.1 m1.2 hm1A)
        have hr2 : (side g.n r2, blkOf g.n (proj g.n r2)) = m2 :=
          Prod.ext (side_repPt g.n m2.1 m2.2) (blkOf_proj_repPt g.n m2.1 m2.2 hm2A)
        have h1 : (fullGraph g).Adj x r1 :=
          adj_of_stepOK g (Or.inr (by rw [blkOf_proj_repPt g.n m1.1 m1.2 hm1A]; exact hm1A)) (by rw [hr1]; exact hmatch.1)
        have h2 : (fullGraph g).Adj r1 r2 :=
          adj_of_stepOK g (Or.inl (by rw [blkOf_proj_repPt g.n m1.1 m1.2 hm1A]; exact hm1A)) (by rw [hr1, hr2]; exact hmatch.2.1)
        have h3 : (fullGraph g).Adj r2 y :=
          adj_of_stepOK g (Or.inl (by rw [blkOf_proj_repPt g.n m2.1 m2.2 hm2A]; exact hm2A)) (by rw [hr2]; exact hmatch.2.2)
        exact ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil)), by simp⟩
      | cons _ _ =>
        rw [hm] at hmatch; exact False.elim hmatch

def pureSet (n : ℕ) (s : Bool) (b : Block) : Finset (Fin (fullSize n)) :=
  Finset.univ.filter fun x => side n x = s ∧ blkOf n (proj n x) = b

lemma card_pureSet_ge (n : ℕ) (s : Bool) (b : Block) (hb : b ≠ .A) :
    3 * n + 7 ≤ (pureSet n s b).card := by
  let start : ℕ := match b with
    | .A => 0 | .Ka => n | .Kb => 13 * n + 24 | .Za => 25 * n + 48 | .Zb => 29 * n + 56
  let f : Fin (3 * n + 7) → Fin (fullSize n) := fun i =>
    liftV n s ⟨start + i.val, by cases b <;> dsimp only [start] <;> unfold halfSize <;> omega⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have := congrArg (fun x => (proj n x).val) hij
    simp only [f, proj_liftV] at this
    ext; omega
  have hsub : Finset.univ.image f ⊆ pureSet n s b := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
    simp only [pureSet, Finset.mem_filter, Finset.mem_univ, true_and, f, side_liftV, proj_liftV]
    cases b
    · exact absurd rfl hb
    · unfold blkOf; dsimp only [start]; split_ifs <;> first | rfl | omega
    · unfold blkOf; dsimp only [start]; split_ifs <;> first | rfl | omega
    · unfold blkOf; dsimp only [start]; split_ifs <;> first | rfl | omega
    · unfold blkOf; dsimp only [start]; split_ifs <;> first | rfl | omega
  calc 3 * n + 7 = (Finset.univ : Finset (Fin (3 * n + 7))).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (pureSet n s b).card := Finset.card_le_card hsub

lemma exists_pure_not_mem (n : ℕ) (D : Finset (Fin (fullSize n))) (hD : D.card < 3 * n + 7)
    (s : Bool) (b : Block) (hb : b ≠ .A) :
    ∃ x : Fin (fullSize n), x ∉ D ∧ side n x = s ∧ blkOf n (proj n x) = b := by
  have hlt : D.card < (pureSet n s b).card := lt_of_lt_of_le hD (card_pureSet_ge n s b hb)
  obtain ⟨x, hx1, hx2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [pureSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
  exact ⟨x, hx2, hx1.1, hx1.2⟩

lemma gadget_conn (g : FiniteGraph) (D : Finset (Fin (fullSize g.n)))
    (hD : D.card < fullSize g.n / 32) :
    ((fullGraph g).induce {v | v ∉ D}).Connected := by
  have hD' : D.card < 3 * g.n + 7 := by
    have : fullSize g.n / 32 ≤ 2 * g.n + 3 := by unfold fullSize; omega
    omega
  have hne : Nonempty {v : Fin (fullSize g.n) | v ∉ D} := by
    obtain ⟨x, hx, _, _⟩ := exists_pure_not_mem g.n D hD' false .Ka (by decide)
    exact ⟨⟨x, hx⟩⟩
  refine @SimpleGraph.Connected.mk _ _ (fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_) hne
  by_cases hxy : x = y
  · subst hxy; exact SimpleGraph.Reachable.refl _
  set px := (side g.n x, blkOf g.n (proj g.n x))
  set py := (side g.n y, blkOf g.n (proj g.n y))
  have hspec := findMid_spec px py
  rcases hspec with ⟨hpure, hmatch⟩
  cases hm : findMid px py with
  | nil =>
    rw [hm] at hmatch
    have hne' : px.2 ≠ py.2 := by
      simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at hmatch; exact hmatch.1
    have hnotA : px.2 ≠ .A ∨ py.2 ≠ .A := by
      by_cases h : px.2 = .A
      · exact Or.inr (fun h2 => hne' (h.trans h2.symm))
      · exact Or.inl h
    exact SimpleGraph.Adj.reachable (adj_of_stepOK g hnotA hmatch)
  | cons m1 rest =>
    cases rest with
    | nil =>
      rw [hm] at hmatch hpure
      have hm1A : m1.2 ≠ .A := hpure m1 (by simp)
      obtain ⟨r1, hr1D, hr1s, hr1b⟩ := exists_pure_not_mem g.n D hD' m1.1 m1.2 hm1A
      have hr1 : (side g.n r1, blkOf g.n (proj g.n r1)) = m1 := Prod.ext hr1s hr1b
      have h1 : (fullGraph g).Adj x r1 :=
        adj_of_stepOK g (Or.inr (by rw [hr1b]; exact hm1A)) (by rw [hr1]; exact hmatch.1)
      have h2 : (fullGraph g).Adj r1 y :=
        adj_of_stepOK g (Or.inl (by rw [hr1b]; exact hm1A)) (by rw [hr1]; exact hmatch.2)
      exact (SimpleGraph.Adj.reachable (G := (fullGraph g).induce {v | v ∉ D})
        (u := ⟨x, hx⟩) (v := ⟨r1, hr1D⟩) h1).trans
        (SimpleGraph.Adj.reachable (G := (fullGraph g).induce {v | v ∉ D})
        (u := ⟨r1, hr1D⟩) (v := ⟨y, hy⟩) h2)
    | cons m2 rest2 =>
      cases rest2 with
      | nil =>
        rw [hm] at hmatch hpure
        have hm1A : m1.2 ≠ .A := hpure m1 (by simp)
        have hm2A : m2.2 ≠ .A := hpure m2 (by simp)
        obtain ⟨r1, hr1D, hr1s, hr1b⟩ := exists_pure_not_mem g.n D hD' m1.1 m1.2 hm1A
        obtain ⟨r2, hr2D, hr2s, hr2b⟩ := exists_pure_not_mem g.n D hD' m2.1 m2.2 hm2A
        have hr1 : (side g.n r1, blkOf g.n (proj g.n r1)) = m1 := Prod.ext hr1s hr1b
        have hr2 : (side g.n r2, blkOf g.n (proj g.n r2)) = m2 := Prod.ext hr2s hr2b
        have h1 : (fullGraph g).Adj x r1 :=
          adj_of_stepOK g (Or.inr (by rw [hr1b]; exact hm1A)) (by rw [hr1]; exact hmatch.1)
        have h2 : (fullGraph g).Adj r1 r2 :=
          adj_of_stepOK g (Or.inl (by rw [hr1b]; exact hm1A)) (by rw [hr1, hr2]; exact hmatch.2.1)
        have h3 : (fullGraph g).Adj r2 y :=
          adj_of_stepOK g (Or.inl (by rw [hr2b]; exact hm2A)) (by rw [hr2]; exact hmatch.2.2)
        exact ((SimpleGraph.Adj.reachable (G := (fullGraph g).induce {v | v ∉ D})
          (u := ⟨x, hx⟩) (v := ⟨r1, hr1D⟩) h1).trans
          (SimpleGraph.Adj.reachable (G := (fullGraph g).induce {v | v ∉ D})
          (u := ⟨r1, hr1D⟩) (v := ⟨r2, hr2D⟩) h2)).trans
          (SimpleGraph.Adj.reachable (G := (fullGraph g).induce {v | v ∉ D})
          (u := ⟨r2, hr2D⟩) (v := ⟨y, hy⟩) h3)
      | cons _ _ =>
        rw [hm] at hmatch; exact False.elim hmatch

/-!  Section 2: Isomorphism preservation -/

def liftIsoHalf {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    halfGraph ⟨n, G⟩ ≃g halfGraph ⟨n, H⟩ where
  toFun u :=
    if hu : u.val < n then ⟨(e ⟨u.val, hu⟩).val, by have := (e ⟨u.val, hu⟩).isLt; dsimp only; unfold halfSize; omega⟩
    else u
  invFun u :=
    if hu : u.val < n then ⟨(e.symm ⟨u.val, hu⟩).val, by have := (e.symm ⟨u.val, hu⟩).isLt; dsimp only; unfold halfSize; omega⟩
    else u
  left_inv u := by
    by_cases hu : u.val < n
    · have h1 : (e ⟨u.val, hu⟩).val < n := (e ⟨u.val, hu⟩).isLt
      simp only [hu, ↓reduceDIte, h1]
      ext; simp
    · simp [hu]
  right_inv u := by
    by_cases hu : u.val < n
    · have h1 : (e.symm ⟨u.val, hu⟩).val < n := (e.symm ⟨u.val, hu⟩).isLt
      simp only [hu, ↓reduceDIte, h1]
      ext; simp
    · simp [hu]
  map_rel_iff' := by
    intro u v
    show halfAdj ⟨n, H⟩ (if hu : u.val < n then ⟨(e ⟨u.val, hu⟩).val, _⟩ else u)
      (if hv : v.val < n then ⟨(e ⟨v.val, hv⟩).val, _⟩ else v) ↔ halfAdj ⟨n, G⟩ u v
    unfold halfAdj
    dsimp only
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · have h1 : (e ⟨u.val, hu⟩).val < n := (e ⟨u.val, hu⟩).isLt
      have h2 : (e ⟨v.val, hv⟩).val < n := (e ⟨v.val, hv⟩).isLt
      simp only [hu, hv, ↓reduceDIte, h1, h2, Fin.eta, RelIso.map_rel_iff]
    · have h1 : (e ⟨u.val, hu⟩).val < n := (e ⟨u.val, hu⟩).isLt
      simp only [hu, hv, ↓reduceDIte, h1]
    · have h2 : (e ⟨v.val, hv⟩).val < n := (e ⟨v.val, hv⟩).isLt
      simp only [hu, hv, ↓reduceDIte, h2, ↓reduceIte]
    · simp only [hu, hv, ↓reduceDIte, ↓reduceIte]

def liftIsoFull {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    fullGraph ⟨n, G⟩ ≃g fullGraph ⟨n, H⟩ where
  toFun x := liftV n (side n x) (liftIsoHalf e (proj n x))
  invFun x := liftV n (side n x) ((liftIsoHalf e).symm (proj n x))
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' := by
    intro x y
    show fullAdj ⟨n, H⟩ (liftV n (side n x) (liftIsoHalf e (proj n x)))
      (liftV n (side n y) (liftIsoHalf e (proj n y))) ↔ fullAdj ⟨n, G⟩ x y
    unfold fullAdj
    dsimp only
    simp only [side_liftV, proj_liftV, RelIso.map_rel_iff, ne_eq, EmbeddingLike.apply_eq_iff_eq]

def swapIso (g : FiniteGraph) : fullGraph g ≃g fullGraph g where
  toFun x := liftV g.n (!(side g.n x)) (proj g.n x)
  invFun x := liftV g.n (!(side g.n x)) (proj g.n x)
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' := by
    intro x y
    show fullAdj g (liftV g.n (!(side g.n x)) (proj g.n x))
      (liftV g.n (!(side g.n y)) (proj g.n y)) ↔ fullAdj g x y
    unfold fullAdj
    simp only [side_liftV, proj_liftV, Bool.not_inj_iff]

def TrueTwin {V : Type*} (G : SimpleGraph V) (x y : V) : Prop :=
  x = y ∨ (G.Adj x y ∧ ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z))

lemma trueTwin_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (x y : V) :
    TrueTwin H (e x) (e y) ↔ TrueTwin G x y := by
  unfold TrueTwin
  constructor
  · rintro (heq | ⟨hadj, hall⟩)
    · exact Or.inl (e.injective heq)
    · refine Or.inr ⟨e.map_rel_iff.1 hadj, fun z hzx hzy => ?_⟩
      have h1 := hall (e z) (fun h => hzx (e.injective h)) (fun h => hzy (e.injective h))
      simpa only [RelIso.map_rel_iff] using h1
  · rintro (rfl | ⟨hadj, hall⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨e.map_rel_iff.2 hadj, fun z hzx hzy => ?_⟩
      have h1 := hall (e.symm z) (fun h => hzx (by simpa using congrArg e h))
        (fun h => hzy (by simpa using congrArg e h))
      rw [← e.map_rel_iff, ← e.map_rel_iff, e.apply_symm_apply] at h1
      exact h1

lemma trueTwin_of_same_pure (g : FiniteGraph) {x y : Fin (fullSize g.n)}
    (hs : side g.n x = side g.n y) (hbx : blkOf g.n (proj g.n x) ≠ .A)
    (hb : blkOf g.n (proj g.n x) = blkOf g.n (proj g.n y)) :
    TrueTwin (fullGraph g) x y := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  · refine Or.inr ⟨fullAdj_same_pure g hxy hs hbx hb, fun z hzx hzy => ?_⟩
    rw [fullAdj_of_not_both_A g (Or.inl hbx),
      fullAdj_of_not_both_A g (Or.inl (hb ▸ hbx)), hs, hb]
    by_cases hsz : side g.n y = side g.n z
    · simp only [hsz, ↓reduceIte]
      have h1 : proj g.n x ≠ proj g.n z := fun hp =>
        hzx (by rw [← liftV_side_proj g.n x, ← liftV_side_proj g.n z, hs, hsz, hp])
      have h2 : proj g.n y ≠ proj g.n z := fun hp =>
        hzy (by rw [← liftV_side_proj g.n y, ← liftV_side_proj g.n z, hsz, hp])
      simp [h1, h2]
    · simp only [hsz, ↓reduceIte]
      by_cases hbz : blkOf g.n (proj g.n y) = blkOf g.n (proj g.n z)
      · have htrue : blkAdj (blkOf g.n (proj g.n y)) (blkOf g.n (proj g.n z)) = true := by
          rw [← hbz]; cases h : blkOf g.n (proj g.n y) <;> first | exact absurd h (hb ▸ hbx) | rfl
        simp [htrue]
      · have h1 : proj g.n x ≠ proj g.n z := fun hp => hbz (by rw [← hb, hp])
        have h2 : proj g.n y ≠ proj g.n z := fun hp => hbz (congrArg (blkOf g.n) hp)
        simp [h1, h2]

lemma card_trueTwin_pure_gt (g : FiniteGraph) {x : Fin (fullSize g.n)}
    (hbx : blkOf g.n (proj g.n x) ≠ .A) :
    g.n < Nat.card {y : Fin (fullSize g.n) // TrueTwin (fullGraph g) x y} := by
  classical
  have hsub : pureSet g.n (side g.n x) (blkOf g.n (proj g.n x)) ⊆
      Finset.univ.filter (fun y => TrueTwin (fullGraph g) x y) := by
    intro y hy
    simp only [pureSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact trueTwin_of_same_pure g hy.1.symm hbx hy.2.symm
  have h1 := card_pureSet_ge g.n (side g.n x) (blkOf g.n (proj g.n x)) hbx
  have h2 := Finset.card_le_card hsub
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

lemma not_trueTwin_A_outside (g : FiniteGraph) {x y : Fin (fullSize g.n)}
    (hbx : blkOf g.n (proj g.n x) = .A)
    (hout : side g.n y ≠ side g.n x ∨ blkOf g.n (proj g.n y) ≠ .A) :
    ¬ TrueTwin (fullGraph g) x y := by
  rintro (rfl | ⟨_, hall⟩)
  · rcases hout with h | h
    · exact h rfl
    · exact h hbx
  · have hsz_cases : ∀ (s1 s2 : Bool) (by_ : Block), (s2 ≠ s1 ∨ by_ ≠ .A) →
        ∃ (sz : Bool) (bz : Block), bz ≠ .A ∧ bz ≠ by_ ∧
          pairAdj (s1, .A) (sz, bz) ≠ pairAdj (s2, by_) (sz, bz) := by
      intro s1 s2 by_ h
      cases s1 <;> cases s2 <;> cases by_
      · exfalso; rcases h with h | h <;> exact h rfl
      · exact ⟨false, .Zb, by decide, by decide, by decide⟩
      · exact ⟨false, .Za, by decide, by decide, by decide⟩
      · exact ⟨false, .Kb, by decide, by decide, by decide⟩
      · exact ⟨false, .Kb, by decide, by decide, by decide⟩
      · exact ⟨false, .Ka, by decide, by decide, by decide⟩
      · exact ⟨false, .Kb, by decide, by decide, by decide⟩
      · exact ⟨false, .Ka, by decide, by decide, by decide⟩
      · exact ⟨false, .Ka, by decide, by decide, by decide⟩
      · exact ⟨false, .Ka, by decide, by decide, by decide⟩
      · exact ⟨true, .Ka, by decide, by decide, by decide⟩
      · exact ⟨true, .Kb, by decide, by decide, by decide⟩
      · exact ⟨true, .Ka, by decide, by decide, by decide⟩
      · exact ⟨true, .Ka, by decide, by decide, by decide⟩
      · exact ⟨true, .Ka, by decide, by decide, by decide⟩
      · exfalso; rcases h with h | h <;> exact h rfl
      · exact ⟨true, .Zb, by decide, by decide, by decide⟩
      · exact ⟨true, .Za, by decide, by decide, by decide⟩
      · exact ⟨true, .Kb, by decide, by decide, by decide⟩
      · exact ⟨true, .Kb, by decide, by decide, by decide⟩
    obtain ⟨sz, bz, hbzA, hbzy, hdiff⟩ := hsz_cases (side g.n x) (side g.n y) (blkOf g.n (proj g.n y)) hout
    let z := repPt g.n sz bz
    have hsz : side g.n z = sz := side_repPt g.n sz bz
    have hbz : blkOf g.n (proj g.n z) = bz := blkOf_proj_repPt g.n sz bz hbzA
    have hzx : z ≠ x := fun h => hbzA (by rw [← hbz, h, hbx])
    have hzy : z ≠ y := fun h => hbzy (by rw [← hbz, h])
    have hpxz : proj g.n x ≠ proj g.n z := fun h => hbzA (by rw [← hbz, ← h, hbx])
    have hpyz : proj g.n y ≠ proj g.n z := fun h => hbzy (by rw [← hbz, ← h])
    have hxz : (fullGraph g).Adj x z ↔ pairAdj (side g.n x, .A) (sz, bz) = true := by
      rw [fullAdj_of_not_both_A g (Or.inr (by rw [hbz]; exact hbzA)), hbx, hsz, hbz]
      simp only [hpxz, ne_eq, not_false_eq_true, true_and, pairAdj]
      by_cases hs : side g.n x = sz <;> simp [hs]
    have hyz : (fullGraph g).Adj y z ↔ pairAdj (side g.n y, blkOf g.n (proj g.n y)) (sz, bz) = true := by
      rw [fullAdj_of_not_both_A g (Or.inr (by rw [hbz]; exact hbzA)), hsz, hbz]
      simp only [hpyz, ne_eq, not_false_eq_true, true_and, pairAdj]
      by_cases hs : side g.n y = sz <;> simp [hs]
    have heq := (hxz.symm.trans (hall z hzx hzy)).trans hyz
    exact hdiff (Bool.eq_iff_iff.2 heq)

lemma card_trueTwin_A_le (g : FiniteGraph) {x : Fin (fullSize g.n)}
    (hbx : blkOf g.n (proj g.n x) = .A) :
    Nat.card {y : Fin (fullSize g.n) // TrueTwin (fullGraph g) x y} ≤ g.n := by
  classical
  let f : Fin g.n → Fin (fullSize g.n) := fun i =>
    liftV g.n (side g.n x) ⟨i.val, by have := i.isLt; unfold halfSize; omega⟩
  have hsub : Finset.univ.filter (fun y => TrueTwin (fullGraph g) x y) ⊆ Finset.univ.image f := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hnot : ¬ (side g.n y ≠ side g.n x ∨ blkOf g.n (proj g.n y) ≠ .A) :=
      fun h => not_trueTwin_A_outside g hbx h hy
    push_neg at hnot
    have hlt : (proj g.n y).val < g.n := (blkOf_eq_A_iff g.n (proj g.n y)).1 hnot.2
    refine Finset.mem_image.2 ⟨⟨(proj g.n y).val, hlt⟩, Finset.mem_univ _, ?_⟩
    simp only [f, ← hnot.1, Fin.eta, liftV_side_proj]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (Finset.univ.filter (fun y => TrueTwin (fullGraph g) x y)).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin g.n)).card := Finset.card_image_le
    _ = g.n := by simp

lemma card_common_same_side (g : FiniteGraph) {x y : Fin (fullSize g.n)}
    (hbx : blkOf g.n (proj g.n x) = .A) (hby : blkOf g.n (proj g.n y) = .A)
    (hs : side g.n x = side g.n y) :
    2 * g.n < Nat.card {z : Fin (fullSize g.n) // (fullGraph g).Adj x z ∧ (fullGraph g).Adj y z} := by
  classical
  have hsub : pureSet g.n (side g.n x) .Ka ⊆
      Finset.univ.filter (fun z => (fullGraph g).Adj x z ∧ (fullGraph g).Adj y z) := by
    intro z hz
    simp only [pureSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    constructor
    · exact fullAdj_pure g (Or.inr (by rw [hz.2]; decide)) (by rw [hbx, hz.2]; decide)
        (by simp [hz.1, hbx, hz.2, blkAdj])
    · exact fullAdj_pure g (Or.inr (by rw [hz.2]; decide)) (by rw [hby, hz.2]; decide)
        (by simp [← hs, hz.1, hby, hz.2, blkAdj])
  have h1 := card_pureSet_ge g.n (side g.n x) .Ka (by decide)
  have h2 := Finset.card_le_card hsub
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

lemma card_common_diff_side (g : FiniteGraph) {x y : Fin (fullSize g.n)}
    (hbx : blkOf g.n (proj g.n x) = .A) (hby : blkOf g.n (proj g.n y) = .A)
    (hs : side g.n x ≠ side g.n y) :
    Nat.card {z : Fin (fullSize g.n) // (fullGraph g).Adj x z ∧ (fullGraph g).Adj y z} ≤ 2 * g.n := by
  classical
  let f : Bool × Fin g.n → Fin (fullSize g.n) := fun p =>
    liftV g.n p.1 ⟨p.2.val, by have := p.2.isLt; unfold halfSize; omega⟩
  have hsub : Finset.univ.filter (fun z => (fullGraph g).Adj x z ∧ (fullGraph g).Adj y z) ⊆
      Finset.univ.image f := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hbz : blkOf g.n (proj g.n z) = .A := by
      by_contra hne
      have h1 := (fullAdj_of_not_both_A g (Or.inr hne)).1 hz.1
      have h2 := (fullAdj_of_not_both_A g (Or.inr hne)).1 hz.2
      rw [hbx] at h1; rw [hby] at h2
      by_cases hs1 : side g.n x = side g.n z
      · have hs2 : side g.n y ≠ side g.n z := fun h => hs (hs1.trans h.symm)
        simp only [hs1, hs2, ↓reduceIte] at h1 h2
        rw [h1.2] at h2; cases h2.2
      · have hs2 : side g.n y = side g.n z := by
          cases h1' : side g.n x <;> cases h2' : side g.n y <;> cases h3' : side g.n z <;> simp_all
        simp only [hs1, hs2, ↓reduceIte] at h1 h2
        rw [h1.2] at h2; cases h2.2
    have hlt : (proj g.n z).val < g.n := (blkOf_eq_A_iff g.n (proj g.n z)).1 hbz
    refine Finset.mem_image.2 ⟨(side g.n z, ⟨(proj g.n z).val, hlt⟩), Finset.mem_univ _, ?_⟩
    simp only [f, Fin.eta, liftV_side_proj]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (Finset.univ.filter (fun z => (fullGraph g).Adj x z ∧ (fullGraph g).Adj y z)).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Bool × Fin g.n)).card := Finset.card_image_le
    _ = 2 * g.n := by simp

def embedA (n : ℕ) (i : Fin n) : Fin (fullSize n) :=
  liftV n false ⟨i.val, by have := i.isLt; unfold halfSize; omega⟩

lemma gadget_iso_iff (g h : FiniteGraph) :
    Nonempty ((fullGraph g) ≃g (fullGraph h)) ↔ Nonempty (g.graph ≃g h.graph) := by
  constructor
  · rintro ⟨φ⟩
    rcases g with ⟨n, gG⟩
    rcases h with ⟨m, hG⟩
    have hcard : fullSize n = fullSize m := by
      have := Fintype.card_congr φ.toEquiv
      simpa only [Fintype.card_fin] using this
    have hnm : n = m := by unfold fullSize at hcard; omega
    subst hnm
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨⟨Equiv.refl _, fun {a} => Fin.elim0 a⟩⟩
    have hblk (x : Fin (fullSize n)) :
        blkOf n (proj n (φ x)) = .A ↔ blkOf n (proj n x) = .A := by
      have hcardEq : Nat.card {y : Fin (fullSize n) // TrueTwin (fullGraph ⟨n, gG⟩) x y} =
          Nat.card {y : Fin (fullSize n) // TrueTwin (fullGraph ⟨n, hG⟩) (φ x) y} :=
        Nat.card_congr
          { toFun := fun y => ⟨φ y.1, (trueTwin_iso φ x y.1).2 y.2⟩
            invFun := fun y => ⟨φ.symm y.1,
              (trueTwin_iso φ x (φ.symm y.1)).1 (by simpa only [RelIso.apply_symm_apply] using y.2)⟩
            left_inv := fun y => by ext1; simp
            right_inv := fun y => by ext1; simp }
      constructor
      · intro hφ
        by_contra hx
        have hgt := card_trueTwin_pure_gt ⟨n, gG⟩ hx
        have hle := card_trueTwin_A_le ⟨n, hG⟩ hφ
        dsimp only at hgt hle
        rw [hcardEq] at hgt
        omega
      · intro hx
        by_contra hφ
        have hgt := card_trueTwin_pure_gt ⟨n, hG⟩ hφ
        have hle := card_trueTwin_A_le ⟨n, gG⟩ hx
        dsimp only at hgt hle
        rw [← hcardEq] at hgt
        omega
    let u0 : Fin (fullSize n) := embedA n ⟨0, hn⟩
    let ψ : fullGraph ⟨n, gG⟩ ≃g fullGraph ⟨n, hG⟩ :=
      if side n (φ u0) then φ.trans (swapIso ⟨n, hG⟩) else φ
    have hψ_blk (x : Fin (fullSize n)) :
        blkOf n (proj n (ψ x)) = .A ↔ blkOf n (proj n x) = .A := by
      dsimp only [ψ]
      split_ifs
      · change blkOf n (proj n (liftV n (!(side n (φ x))) (proj n (φ x)))) = .A ↔ _
        rw [proj_liftV]; exact hblk x
      · exact hblk x
    have hψ_u0 : side n (ψ u0) = false := by
      dsimp only [ψ]
      split_ifs with hs
      · change side n (liftV n (!(side n (φ u0))) (proj n (φ u0))) = false
        rw [side_liftV, hs]; rfl
      · cases h1 : side n (φ u0)
        · rfl
        · exact absurd h1 hs
    have hψ_side (i : Fin n) :
        side n (ψ (embedA n i)) = false ∧ (proj n (ψ (embedA n i))).val < n := by
      set x := embedA n i
      have hxA : blkOf n (proj n x) = .A := (blkOf_eq_A_iff n _).2 (by simp [x, embedA, i.isLt])
      have hu0A : blkOf n (proj n u0) = .A := (blkOf_eq_A_iff n _).2 (by simp [u0, embedA, hn])
      have hψxA : blkOf n (proj n (ψ x)) = .A := (hψ_blk x).2 hxA
      have hψu0A : blkOf n (proj n (ψ u0)) = .A := (hψ_blk u0).2 hu0A
      have hlt : (proj n (ψ x)).val < n := (blkOf_eq_A_iff n _).1 hψxA
      refine ⟨?_, hlt⟩
      have hcmEq :
          Nat.card {z : Fin (fullSize n) // (fullGraph ⟨n, gG⟩).Adj u0 z ∧ (fullGraph ⟨n, gG⟩).Adj x z} =
          Nat.card {z : Fin (fullSize n) // (fullGraph ⟨n, hG⟩).Adj (ψ u0) z ∧ (fullGraph ⟨n, hG⟩).Adj (ψ x) z} :=
        Nat.card_congr
          { toFun := fun z => ⟨ψ z.1, ψ.map_rel_iff.2 z.2.1, ψ.map_rel_iff.2 z.2.2⟩
            invFun := fun z => ⟨ψ.symm z.1,
              by simpa using (ψ.map_rel_iff (a := u0) (b := ψ.symm z.1)).1 (by simpa using z.2.1),
              by simpa using (ψ.map_rel_iff (a := x) (b := ψ.symm z.1)).1 (by simpa using z.2.2)⟩
            left_inv := fun z => by ext1; simp
            right_inv := fun z => by ext1; simp }
      have hgt := card_common_same_side ⟨n, gG⟩ hu0A hxA (by simp [u0, x, embedA])
      by_contra hne
      have hne' : side n (ψ u0) ≠ side n (ψ x) := by rw [hψ_u0]; exact Ne.symm hne
      have hle := card_common_diff_side ⟨n, hG⟩ hψu0A hψxA hne'
      dsimp only at hgt hle
      rw [hcmEq] at hgt
      omega
    let fFun : Fin n → Fin n := fun i => ⟨(proj n (ψ (embedA n i))).val, (hψ_side i).2⟩
    have hfInj : Function.Injective fFun := by
      intro i j hij
      have hval : proj n (ψ (embedA n i)) = proj n (ψ (embedA n j)) :=
        Fin.ext (show (proj n (ψ (embedA n i))).val = (proj n (ψ (embedA n j))).val from
          congrArg (Fin.val : Fin n → ℕ) hij)
      have hfull : ψ (embedA n i) = ψ (embedA n j) := by
        rw [← liftV_side_proj n (ψ (embedA n i)), ← liftV_side_proj n (ψ (embedA n j)),
          (hψ_side i).1, (hψ_side j).1, hval]
      have harg := ψ.injective hfull
      have := congrArg (fun x => (proj n x).val) harg
      simp only [embedA, proj_liftV] at this
      exact Fin.ext this
    let e : Fin n ≃ Fin n := Equiv.ofBijective fFun ((Finite.injective_iff_bijective).1 hfInj)
    refine ⟨⟨e, ?_⟩⟩
    intro i j
    have h1 := ψ.map_rel_iff (a := embedA n i) (b := embedA n j)
    have hLHS : (fullGraph ⟨n, gG⟩).Adj (embedA n i) (embedA n j) ↔ gG.Adj i j := by
      show fullAdj ⟨n, gG⟩ (embedA n i) (embedA n j) ↔ gG.Adj i j
      unfold fullAdj; dsimp only; simp only [embedA, side_liftV, proj_liftV, ↓reduceIte]
      show halfAdj ⟨n, gG⟩ _ _ ↔ gG.Adj i j
      unfold halfAdj; dsimp only; simp only [i.isLt, j.isLt, ↓reduceDIte, Fin.eta]
    have hRHS : (fullGraph ⟨n, hG⟩).Adj (ψ (embedA n i)) (ψ (embedA n j)) ↔ hG.Adj (e i) (e j) := by
      show fullAdj ⟨n, hG⟩ _ _ ↔ hG.Adj (e i) (e j)
      unfold fullAdj; dsimp only
      rw [(hψ_side i).1, (hψ_side j).1, if_pos rfl]
      show halfAdj ⟨n, hG⟩ _ _ ↔ hG.Adj (e i) (e j)
      unfold halfAdj; dsimp only
      simp only [(hψ_side i).2, (hψ_side j).2, ↓reduceDIte]
      rfl
    exact hRHS.symm.trans (h1.trans hLHS)
  · rintro ⟨e⟩
    rcases g with ⟨n, gG⟩
    rcases h with ⟨m, hG⟩
    have hnm : n = m := by
      have := Fintype.card_congr e.toEquiv
      simpa only [Fintype.card_fin] using this
    subst hnm
    exact ⟨liftIsoFull e⟩

lemma gadget_iso (g h : FiniteGraph) :
    isIsomorphic (gadget g, gadget h) = isIsomorphic (g, h) := by
  classical
  unfold isIsomorphic
  exact decide_eq_decide.2 (gadget_iso_iff g h)

/-!  Section 3a: Row-major matrix layout matching the TM segment interpreter -/

inductive Seg
  | lin (a b : ℕ) (bit : Bool)
  | diag
  | matRaw
  | matNeg
  deriving DecidableEq

abbrev blkCount (b : Fin 10) : ℕ × ℕ :=
  match b.val with
  | 0 => (1, 0)
  | 1 => (12, 24)
  | 2 => (12, 24)
  | 3 => (4, 8)
  | 4 => (3, 7)
  | 5 => (1, 0)
  | 6 => (12, 24)
  | 7 => (12, 24)
  | 8 => (4, 8)
  | _ => (3, 7)

def blkSegs (b : Fin 10) : List Seg :=
  match b.val with
  | 0 => [.matRaw, .lin 28 56 true, .lin 3 7 false, .matNeg, .lin 28 56 false, .lin 3 7 true]
  | 1 => [.lin 1 0 true, .diag, .lin 19 39 true, .lin 32 63 false]
  | 2 => [.lin 13 24 true, .diag, .lin 32 63 false, .lin 7 15 true]
  | 3 => [.lin 13 24 true, .lin 12 24 false, .diag, .lin 16 31 false, .lin 12 24 true, .lin 4 8 false, .lin 3 7 true]
  | 4 => [.lin 1 0 false, .lin 12 24 true, .lin 16 32 false, .diag, .lin 1 0 true, .lin 12 24 false, .lin 16 32 true, .lin 3 7 false]
  | 5 => [.matNeg, .lin 28 56 false, .lin 3 7 true, .matRaw, .lin 28 56 true, .lin 3 7 false]
  | 6 => [.lin 32 63 false, .lin 1 0 true, .diag, .lin 19 39 true]
  | 7 => [.lin 25 48 false, .lin 7 15 true, .lin 13 24 true, .diag, .lin 7 15 false]
  | 8 => [.lin 13 24 false, .lin 12 24 true, .lin 4 8 false, .lin 3 7 true, .lin 13 24 true, .lin 12 24 false, .diag, .lin 3 7 false]
  | _ => [.lin 1 0 true, .lin 12 24 false, .lin 16 32 true, .lin 3 7 false, .lin 1 0 false, .lin 12 24 true, .lin 16 32 false, .diag]

def evalSeg (n : ℕ) (i aft : ℕ) (row : List Bool) : Seg → List Bool
  | .lin a b bit => List.replicate (a * n + b) bit
  | .diag => List.replicate i true ++ [false] ++ List.replicate aft true
  | .matRaw => row
  | .matNeg => (row.take i).map (!·) ++ [false] ++ (row.drop (i + 1)).map (!·)

def evalSegs (n i aft : ℕ) (row : List Bool) (segs : List Seg) : List Bool :=
  segs.flatMap (evalSeg n i aft row)

def rowBits (n : ℕ) (A : Fin n → Fin n → Bool) (i : ℕ) : List Bool :=
  if hi : i < n then (List.finRange n).map (A ⟨i, hi⟩) else []

def blkMat (n : ℕ) (A : Fin n → Fin n → Bool) (b : Fin 10) : List Bool :=
  let len := (blkCount b).1 * n + (blkCount b).2
  (List.finRange len).flatMap fun i =>
    let row := if b.val = 0 ∨ b.val = 5 then rowBits n A i.val else []
    evalSegs n i.val (len - 1 - i.val) row (blkSegs b)

def gadgetMat (n : ℕ) (A : Fin n → Fin n → Bool) : List Bool :=
  (List.finRange 10).flatMap (blkMat n A)

lemma flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

lemma finRange_split_map {α : Type*} (a b : ℕ) (f : Fin (a + b) → α) :
    (List.finRange (a + b)).map f =
      (List.finRange a).map (fun i => f ⟨i.val, by omega⟩) ++
      (List.finRange b).map (fun j => f ⟨a + j.val, by omega⟩) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_append, List.length_map,
      List.length_finRange]
    split_ifs with h
    · rfl
    · congr 1; ext; simp only [Fin.val_cast]; omega

lemma finRange_split_flatMap {α : Type*} (a b : ℕ) (f : Fin (a + b) → List α) :
    (List.finRange (a + b)).flatMap f =
      (List.finRange a).flatMap (fun i => f ⟨i.val, by omega⟩) ++
      (List.finRange b).flatMap (fun j => f ⟨a + j.val, by omega⟩) := by
  rw [flatMap_eq_flatten_map, finRange_split_map, List.flatten_append,
    ← flatMap_eq_flatten_map, ← flatMap_eq_flatten_map]

lemma finRange_map_ne (len : ℕ) (i : Fin len) :
    (List.finRange len).map (fun j => decide (i ≠ j)) =
      List.replicate i.val true ++ [false] ++ List.replicate (len - 1 - i.val) true := by
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 hj2
    have hj : j < len := by simpa using hj1
    simp only [List.getElem_map, List.getElem_finRange, List.append_assoc, List.getElem_append,
      List.length_replicate, List.length_cons, List.length_nil, Fin.cast_eq_self]
    by_cases h1 : j < i.val
    · simp only [h1, ↓reduceDIte, List.getElem_replicate]
      have : i ≠ ⟨j, hj⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [this]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j - i.val < 0 + 1
      · simp only [h2, ↓reduceDIte]
        have hji : j = i.val := by omega
        have : i = ⟨j, hj⟩ := Fin.ext hji.symm
        simp [this]
      · simp only [h2, ↓reduceDIte, List.getElem_replicate]
        have : i ≠ ⟨j, hj⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [this]

lemma finRange_map_negDiag (n : ℕ) (A : Fin n → Fin n → Bool) (i : Fin n) :
    (List.finRange n).map (fun j => decide (i ≠ j) && !(A i j)) =
      (((List.finRange n).map (A i)).take i.val).map (!·) ++ [false] ++
      (((List.finRange n).map (A i)).drop (i.val + 1)).map (!·) := by
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 hj2
    have hj : j < n := by simpa using hj1
    simp only [List.getElem_map, List.getElem_finRange, List.append_assoc, List.getElem_append,
      List.length_map, List.length_take, List.length_finRange, Nat.min_eq_left (Nat.le_of_lt i.isLt),
      List.length_cons, List.length_nil, Fin.cast_eq_self]
    by_cases h1 : j < i.val
    · simp only [h1, ↓reduceDIte, List.getElem_map, List.getElem_take, List.getElem_finRange, Fin.cast_eq_self]
      have : i ≠ ⟨j, hj⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [this]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j - i.val < 0 + 1
      · simp only [h2, ↓reduceDIte]
        have hji : j = i.val := by omega
        have : i = ⟨j, hj⟩ := Fin.ext hji.symm
        simp [this]
      · simp only [h2, ↓reduceDIte, List.getElem_map, List.getElem_drop, List.getElem_finRange, Fin.cast_eq_self]
        have hidx : i.val + 1 + (j - i.val - (0 + 1)) = j := by omega
        have : i ≠ ⟨j, hj⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [this, hidx]

lemma finRange_full_map {α : Type*} (n : ℕ) (f : Fin (fullSize n) → α) :
    (List.finRange (fullSize n)).map f =
      (List.finRange (halfSize n)).map (fun u => f (liftV n false u)) ++
      (List.finRange (halfSize n)).map (fun u => f (liftV n true u)) := by
  have hsz : fullSize n = halfSize n + halfSize n := by unfold fullSize halfSize; omega
  rw [show List.finRange (fullSize n) = (List.finRange (halfSize n + halfSize n)).map (Fin.cast hsz.symm) by
    apply List.ext_getElem <;> simp [hsz]]
  rw [List.map_map, finRange_split_map]
  congr 1
  · apply List.map_congr_left; intro u _; exact congrArg f (Fin.ext (by dsimp [liftV]; omega))

lemma finRange_half_map {α : Type*} (n : ℕ) (f : Fin (halfSize n) → α) :
    (List.finRange (halfSize n)).map f =
      (List.finRange n).map (fun i => f ⟨i.val, by unfold halfSize; omega⟩) ++
      (List.finRange (12 * n + 24)).map (fun i => f ⟨n + i.val, by unfold halfSize; omega⟩) ++
      (List.finRange (12 * n + 24)).map (fun i => f ⟨13 * n + 24 + i.val, by unfold halfSize; omega⟩) ++
      (List.finRange (4 * n + 8)).map (fun i => f ⟨25 * n + 48 + i.val, by unfold halfSize; omega⟩) ++
      (List.finRange (3 * n + 7)).map (fun i => f ⟨29 * n + 56 + i.val, by unfold halfSize; omega⟩) := by
  apply List.ext_getElem
  · simp [halfSize]; omega
  · intro i hi1 hi2
    have hi : i < halfSize n := by simpa using hi1
    simp only [List.getElem_map, List.getElem_finRange, List.append_assoc, List.getElem_append,
      List.length_map, List.length_finRange]
    by_cases h1 : i < n
    · simp only [h1, ↓reduceDIte]; exact congrArg f (Fin.ext (by simp))
    · by_cases h2 : i - n < 12 * n + 24
      · simp only [h1, h2, ↓reduceDIte]; exact congrArg f (Fin.ext (by simp; omega))
      · by_cases h3 : i - n - (12 * n + 24) < 12 * n + 24
        · simp only [h1, h2, h3, ↓reduceDIte]; exact congrArg f (Fin.ext (by simp; omega))
        · by_cases h4 : i - n - (12 * n + 24) - (12 * n + 24) < 4 * n + 8
          · simp only [h1, h2, h3, h4, ↓reduceDIte]; exact congrArg f (Fin.ext (by simp; omega))
          · simp only [h1, h2, h3, h4, ↓reduceDIte]; exact congrArg f (Fin.ext (by simp; omega))

lemma finRange_full_flatMap {α : Type*} (n : ℕ) (f : Fin (fullSize n) → List α) :
    (List.finRange (fullSize n)).flatMap f =
      (List.finRange (halfSize n)).flatMap (fun u => f (liftV n false u)) ++
      (List.finRange (halfSize n)).flatMap (fun u => f (liftV n true u)) := by
  rw [flatMap_eq_flatten_map, finRange_full_map, List.flatten_append,
    ← flatMap_eq_flatten_map, ← flatMap_eq_flatten_map]

lemma finRange_half_flatMap {α : Type*} (n : ℕ) (f : Fin (halfSize n) → List α) :
    (List.finRange (halfSize n)).flatMap f =
      (List.finRange n).flatMap (fun i => f ⟨i.val, by unfold halfSize; omega⟩) ++
      (List.finRange (12 * n + 24)).flatMap (fun i => f ⟨n + i.val, by unfold halfSize; omega⟩) ++
      (List.finRange (12 * n + 24)).flatMap (fun i => f ⟨13 * n + 24 + i.val, by unfold halfSize; omega⟩) ++
      (List.finRange (4 * n + 8)).flatMap (fun i => f ⟨25 * n + 48 + i.val, by unfold halfSize; omega⟩) ++
      (List.finRange (3 * n + 7)).flatMap (fun i => f ⟨29 * n + 56 + i.val, by unfold halfSize; omega⟩) := by
  simp only [flatMap_eq_flatten_map, finRange_half_map, List.flatten_append]

lemma decide_fullAdj_same (g : FiniteGraph) (s : Bool) (u v : Fin (halfSize g.n)) :
    @decide ((fullGraph g).Adj (liftV g.n s u) (liftV g.n s v)) (Classical.propDecidable _) =
    @decide ((halfGraph g).Adj u v) (Classical.propDecidable _) := by
  apply decide_eq_decide.2
  show fullAdj g (liftV g.n s u) (liftV g.n s v) ↔ (halfGraph g).Adj u v
  unfold fullAdj; simp

lemma decide_fullAdj_opp (g : FiniteGraph) (s : Bool) (u v : Fin (halfSize g.n)) :
    @decide ((fullGraph g).Adj (liftV g.n s u) (liftV g.n (!s) v)) (Classical.propDecidable _) =
    (decide (u ≠ v) && !(@decide ((halfGraph g).Adj u v) (Classical.propDecidable _))) := by
  have hne : s ≠ !s := by cases s <;> decide
  have hiff : (fullGraph g).Adj (liftV g.n s u) (liftV g.n (!s) v) ↔
      u ≠ v ∧ ¬ (halfGraph g).Adj u v := by
    show fullAdj g (liftV g.n s u) (liftV g.n (!s) v) ↔ _
    unfold fullAdj; simp [hne]
  by_cases h1 : u ≠ v <;> by_cases h2 : (halfGraph g).Adj u v <;> simp [hiff, h1, h2]

lemma map_halfAdj_A (g : FiniteGraph) (i : Fin g.n) :
    (List.finRange (halfSize g.n)).map (fun v =>
      @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)) =
    (List.finRange g.n).map (fun j => @decide (g.graph.Adj i j) (Classical.propDecidable _)) ++
    List.replicate (28 * g.n + 56) true ++ List.replicate (3 * g.n + 7) false := by
  classical
  rw [finRange_half_map]
  have h0 : (List.finRange g.n).map (fun j =>
      @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _)) =
      (List.finRange g.n).map (fun j => @decide (g.graph.Adj i j) (Classical.propDecidable _)) := by
    apply List.map_congr_left; intro j _
    apply decide_eq_decide.2
    show halfAdj g _ _ ↔ g.graph.Adj i j
    unfold halfAdj; simp [i.isLt, j.isLt]
  have hKa : ∀ j : Fin (12 * g.n + 24),
      @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨g.n + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _) = true := by
    intro j; rw [decide_eq_true_iff]; show halfAdj g _ _; unfold halfAdj
    have hlt : ¬ (g.n + j.val < g.n) := by omega
    simp only [i.isLt, hlt, ↓reduceDIte]
    have : blkOf g.n ⟨g.n + j.val, by unfold halfSize; omega⟩ = .Ka := by
      unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
    rw [this]; rfl
  have hKb : ∀ j : Fin (12 * g.n + 24),
      @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨13 * g.n + 24 + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _) = true := by
    intro j; rw [decide_eq_true_iff]; show halfAdj g _ _; unfold halfAdj
    have hlt : ¬ (13 * g.n + 24 + j.val < g.n) := by omega
    simp only [i.isLt, hlt, ↓reduceDIte]
    have : blkOf g.n ⟨13 * g.n + 24 + j.val, by unfold halfSize; omega⟩ = .Kb := by
      unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
    rw [this]; rfl
  have hZa : ∀ j : Fin (4 * g.n + 8),
      @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨25 * g.n + 48 + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _) = true := by
    intro j; rw [decide_eq_true_iff]; show halfAdj g _ _; unfold halfAdj
    have hlt : ¬ (25 * g.n + 48 + j.val < g.n) := by omega
    simp only [i.isLt, hlt, ↓reduceDIte]
    have : blkOf g.n ⟨25 * g.n + 48 + j.val, by unfold halfSize; omega⟩ = .Za := by
      unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
    rw [this]; rfl
  have hZb : ∀ j : Fin (3 * g.n + 7),
      @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨29 * g.n + 56 + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _) = false := by
    intro j; rw [decide_eq_false_iff_not]; show ¬ halfAdj g _ _; unfold halfAdj
    have hlt : ¬ (29 * g.n + 56 + j.val < g.n) := by omega
    simp only [i.isLt, hlt, ↓reduceDIte]
    have : blkOf g.n ⟨29 * g.n + 56 + j.val, by unfold halfSize; omega⟩ = .Zb := by
      unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
    rw [this]; decide
  rw [h0, List.map_congr_left (fun j _ => hKa j), List.map_congr_left (fun j _ => hKb j),
    List.map_congr_left (fun j _ => hZa j), List.map_congr_left (fun j _ => hZb j)]
  simp only [List.map_const', List.length_finRange, List.append_assoc, List.replicate_append_replicate]
  congr 2; congr 1; omega

lemma map_halfAdj_opp_A (g : FiniteGraph) (i : Fin g.n) :
    (List.finRange (halfSize g.n)).map (fun v =>
      decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
      !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) =
    (List.finRange g.n).map (fun j => decide (i ≠ j) && !(@decide (g.graph.Adj i j) (Classical.propDecidable _))) ++
    List.replicate (28 * g.n + 56) false ++ List.replicate (3 * g.n + 7) true := by
  classical
  have h1 : ∀ l : List (Fin (halfSize g.n)),
      l.map (fun v => decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) =
      l.map (fun v => decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) := fun _ => rfl
  rw [finRange_half_map]
  have h0 : (List.finRange g.n).map (fun j =>
      decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ ⟨j.val, by unfold halfSize; omega⟩) &&
      !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _))) =
      (List.finRange g.n).map (fun j => decide (i ≠ j) && !(@decide (g.graph.Adj i j) (Classical.propDecidable _))) := by
    apply List.map_congr_left; intro j _
    have hne : decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ ⟨j.val, by unfold halfSize; omega⟩) =
        decide (i ≠ j) := by apply decide_eq_decide.2; simp [Fin.ext_iff]
    have hadj : @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _) = @decide (g.graph.Adj i j) (Classical.propDecidable _) := by
      apply decide_eq_decide.2; show halfAdj g _ _ ↔ g.graph.Adj i j
      unfold halfAdj; simp [i.isLt, j.isLt]
    rw [hne, hadj]
  have hPure (v : Fin (halfSize g.n)) (hv : ¬ v.val < g.n) :
      decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
      !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)) =
      !(blkAdj .A (blkOf g.n v)) := by
    have hne : (⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hadj : @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _) =
        blkAdj .A (blkOf g.n v) := by
      apply Bool.eq_iff_iff.2; rw [decide_eq_true_iff]
      show halfAdj g _ _ ↔ _; unfold halfAdj; simp [i.isLt, hv]
    simp [hne, hadj]
  have hKa : ∀ j : Fin (12 * g.n + 24),
      (decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ ⟨g.n + j.val, by unfold halfSize; omega⟩) &&
      !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨g.n + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _))) = false := fun j => by
    have h1 : @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨g.n + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _) = true := by
      rw [decide_eq_true_iff]; show halfAdj g _ _; unfold halfAdj
      have hlt : ¬ (g.n + j.val < g.n) := by omega
      simp only [i.isLt, hlt, ↓reduceDIte]
      have : blkOf g.n ⟨g.n + j.val, by unfold halfSize; omega⟩ = .Ka := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [this]; rfl
    rw [h1]; simp only [Bool.not_true, Bool.and_false]
  have hKb : ∀ j : Fin (12 * g.n + 24),
      (decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ ⟨13 * g.n + 24 + j.val, by unfold halfSize; omega⟩) &&
      !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨13 * g.n + 24 + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _))) = false := fun j => by
    have h1 : @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨13 * g.n + 24 + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _) = true := by
      rw [decide_eq_true_iff]; show halfAdj g _ _; unfold halfAdj
      have hlt : ¬ (13 * g.n + 24 + j.val < g.n) := by omega
      simp only [i.isLt, hlt, ↓reduceDIte]
      have : blkOf g.n ⟨13 * g.n + 24 + j.val, by unfold halfSize; omega⟩ = .Kb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [this]; rfl
    rw [h1]; simp only [Bool.not_true, Bool.and_false]
  have hZa : ∀ j : Fin (4 * g.n + 8),
      (decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ ⟨25 * g.n + 48 + j.val, by unfold halfSize; omega⟩) &&
      !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨25 * g.n + 48 + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _))) = false := fun j => by
    have h1 : @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨25 * g.n + 48 + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _) = true := by
      rw [decide_eq_true_iff]; show halfAdj g _ _; unfold halfAdj
      have hlt : ¬ (25 * g.n + 48 + j.val < g.n) := by omega
      simp only [i.isLt, hlt, ↓reduceDIte]
      have : blkOf g.n ⟨25 * g.n + 48 + j.val, by unfold halfSize; omega⟩ = .Za := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [this]; rfl
    rw [h1]; simp only [Bool.not_true, Bool.and_false]
  have hZb : ∀ j : Fin (3 * g.n + 7),
      (decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ ⟨29 * g.n + 56 + j.val, by unfold halfSize; omega⟩) &&
      !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨29 * g.n + 56 + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _))) = true := fun j => by
    have hne : (⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ ⟨29 * g.n + 56 + j.val, by unfold halfSize; omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h1 : @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨29 * g.n + 56 + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _) = false := by
      rw [decide_eq_false_iff_not]; show ¬ halfAdj g _ _; unfold halfAdj
      have hlt : ¬ (29 * g.n + 56 + j.val < g.n) := by omega
      simp only [i.isLt, hlt, ↓reduceDIte]
      have : blkOf g.n ⟨29 * g.n + 56 + j.val, by unfold halfSize; omega⟩ = .Zb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [this]; decide
    simp [hne, h1]
  rw [h0, List.map_congr_left (fun j _ => hKa j), List.map_congr_left (fun j _ => hKb j),
    List.map_congr_left (fun j _ => hZa j), List.map_congr_left (fun j _ => hZb j)]
  simp only [List.map_const', List.length_finRange, List.append_assoc, List.replicate_append_replicate]
  congr 2; congr 1; omega

lemma decide_halfAdj_pure (g : FiniteGraph) {u v : Fin (halfSize g.n)}
    (hu : blkOf g.n u ≠ .A) :
    @decide ((halfGraph g).Adj u v) (Classical.propDecidable _) =
      (decide (u ≠ v) && blkAdj (blkOf g.n u) (blkOf g.n v)) := by
  classical
  apply Bool.eq_iff_iff.2
  rw [decide_eq_true_iff, Bool.and_eq_true, decide_eq_true_eq]
  exact halfAdj_of_not_both_A g (Or.inl hu)

lemma decide_opp_pure (g : FiniteGraph) {u v : Fin (halfSize g.n)}
    (hu : blkOf g.n u ≠ .A) :
    (decide (u ≠ v) && !(@decide ((halfGraph g).Adj u v) (Classical.propDecidable _))) =
      !(blkAdj (blkOf g.n u) (blkOf g.n v)) := by
  classical
  rw [decide_halfAdj_pure g hu]
  by_cases huv : u = v
  · subst huv
    have htrue : blkAdj (blkOf g.n u) (blkOf g.n u) = true := by
      cases h : blkOf g.n u <;> first | exact absurd h hu | rfl
    simp [htrue]
  · simp [huv]

lemma map_half_blkOf_const (n : ℕ) (f : Block → Bool) :
    (List.finRange (halfSize n)).map (fun v => f (blkOf n v)) =
      List.replicate n (f .A) ++
      List.replicate (12 * n + 24) (f .Ka) ++
      List.replicate (12 * n + 24) (f .Kb) ++
      List.replicate (4 * n + 8) (f .Za) ++
      List.replicate (3 * n + 7) (f .Zb) := by
  rw [finRange_half_map]
  have h0 : ∀ j : Fin n, blkOf n ⟨j.val, by unfold halfSize; omega⟩ = .A := fun j => by
    unfold blkOf; dsimp only; rw [if_pos j.isLt]
  have h1 : ∀ j : Fin (12 * n + 24), blkOf n ⟨n + j.val, by unfold halfSize; omega⟩ = .Ka := fun j => by
    unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
  have h2 : ∀ j : Fin (12 * n + 24), blkOf n ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩ = .Kb := fun j => by
    unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
  have h3 : ∀ j : Fin (4 * n + 8), blkOf n ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩ = .Za := fun j => by
    unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
  have h4 : ∀ j : Fin (3 * n + 7), blkOf n ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩ = .Zb := fun j => by
    unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
  simp_rw [h0, h1, h2, h3, h4]
  simp only [List.map_const', List.length_finRange]

lemma map_half_ne_blkOf (n : ℕ) (u : Fin (halfSize n)) (b : Block) (hb : blkOf n u = b)
    (off len : ℕ) (idx : Fin len) (hu : u.val = off + idx.val)
    (hoff : (b = .Ka ∧ off = n ∧ len = 12 * n + 24) ∨
            (b = .Kb ∧ off = 13 * n + 24 ∧ len = 12 * n + 24) ∨
            (b = .Za ∧ off = 25 * n + 48 ∧ len = 4 * n + 8) ∨
            (b = .Zb ∧ off = 29 * n + 56 ∧ len = 3 * n + 7)) :
    (List.finRange (halfSize n)).map (fun v => decide (u ≠ v) && blkAdj b (blkOf n v)) =
      (if b = .Ka then List.replicate n true ++ List.replicate idx.val true ++ [false] ++
          List.replicate (12 * n + 23 - idx.val) true ++ List.replicate (19 * n + 39) true
       else if b = .Kb then List.replicate (13 * n + 24) true ++ List.replicate idx.val true ++ [false] ++
          List.replicate (12 * n + 23 - idx.val) true ++ List.replicate (7 * n + 15) false
       else if b = .Za then List.replicate (13 * n + 24) true ++ List.replicate (12 * n + 24) false ++
          List.replicate idx.val true ++ [false] ++ List.replicate (4 * n + 7 - idx.val) true ++
          List.replicate (3 * n + 7) false
       else List.replicate n false ++ List.replicate (12 * n + 24) true ++
          List.replicate (16 * n + 32) false ++ List.replicate idx.val true ++ [false] ++
          List.replicate (3 * n + 6 - idx.val) true) := by
  rw [finRange_half_map]
  have hne_of_blk : ∀ v : Fin (halfSize n), blkOf n v ≠ b → decide (u ≠ v) = true := by
    intro v hv; rw [decide_eq_true_iff]; intro heq; exact hv (heq ▸ hb)
  rcases hoff with ⟨rfl, hoff, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · subst off
    have h0 : ∀ j : Fin n, (decide (u ≠ ⟨j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Ka (blkOf n ⟨j.val, by unfold halfSize; omega⟩)) = true := fun j => by
      have h1 : blkOf n ⟨j.val, by unfold halfSize; omega⟩ = .A := by unfold blkOf; dsimp only; rw [if_pos j.isLt]
      rw [hne_of_blk _ (by rw [h1]; decide), h1]; rfl
    have h1 : (List.finRange (12 * n + 24)).map (fun j =>
        decide (u ≠ ⟨n + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Ka (blkOf n ⟨n + j.val, by unfold halfSize; omega⟩)) =
        (List.finRange (12 * n + 24)).map (fun j => decide (idx ≠ j)) := by
      apply List.map_congr_left; intro j _
      have hb' : blkOf n ⟨n + j.val, by unfold halfSize; omega⟩ = .Ka := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; simp only [blkAdj, Bool.and_true]
      apply decide_eq_decide.2; simp only [ne_eq, Fin.ext_iff, hu]; omega
    have h2 : ∀ j : Fin (12 * n + 24), (decide (u ≠ ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Ka (blkOf n ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩)) = true := fun j => by
      have hb' : blkOf n ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩ = .Kb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hne_of_blk _ (by rw [hb']; decide), hb']; rfl
    have h3 : ∀ j : Fin (4 * n + 8), (decide (u ≠ ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Ka (blkOf n ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩)) = true := fun j => by
      have hb' : blkOf n ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩ = .Za := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hne_of_blk _ (by rw [hb']; decide), hb']; rfl
    have h4 : ∀ j : Fin (3 * n + 7), (decide (u ≠ ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Ka (blkOf n ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩)) = true := fun j => by
      have hb' : blkOf n ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩ = .Zb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hne_of_blk _ (by rw [hb']; decide), hb']; rfl
    rw [List.map_congr_left (fun j _ => h0 j), h1, finRange_map_ne,
      List.map_congr_left (fun j _ => h2 j), List.map_congr_left (fun j _ => h3 j),
      List.map_congr_left (fun j _ => h4 j)]
    simp only [↓reduceIte, List.map_const', List.length_finRange, ← List.append_assoc,
      List.replicate_append_replicate]
    have ha : 12 * n + 24 - 1 - idx.val + (12 * n + 24) + (4 * n + 8) + (3 * n + 7) =
        12 * n + 23 - idx.val + (19 * n + 39) := by omega
    simp only [List.append_assoc, List.replicate_append_replicate, ha]
  · have h0 : ∀ j : Fin n, (decide (u ≠ ⟨j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Kb (blkOf n ⟨j.val, by unfold halfSize; omega⟩)) = true := fun j => by
      have hb' : blkOf n ⟨j.val, by unfold halfSize; omega⟩ = .A := by unfold blkOf; dsimp only; rw [if_pos j.isLt]
      rw [hne_of_blk _ (by rw [hb']; decide), hb']; rfl
    have h1 : ∀ j : Fin (12 * n + 24), (decide (u ≠ ⟨n + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Kb (blkOf n ⟨n + j.val, by unfold halfSize; omega⟩)) = true := fun j => by
      have hb' : blkOf n ⟨n + j.val, by unfold halfSize; omega⟩ = .Ka := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hne_of_blk _ (by rw [hb']; decide), hb']; rfl
    have h2 : (List.finRange (12 * n + 24)).map (fun j =>
        decide (u ≠ ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Kb (blkOf n ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩)) =
        (List.finRange (12 * n + 24)).map (fun j => decide (idx ≠ j)) := by
      apply List.map_congr_left; intro j _
      have hb' : blkOf n ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩ = .Kb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; simp only [blkAdj, Bool.and_true]
      apply decide_eq_decide.2; simp only [ne_eq, Fin.ext_iff, hu]; omega
    have h3 : ∀ j : Fin (4 * n + 8), (decide (u ≠ ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Kb (blkOf n ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩)) = false := fun j => by
      have hb' : blkOf n ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩ = .Za := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; change (_ && false) = false; exact Bool.and_false _
    have h4 : ∀ j : Fin (3 * n + 7), (decide (u ≠ ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Kb (blkOf n ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩)) = false := fun j => by
      have hb' : blkOf n ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩ = .Zb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; change (_ && false) = false; exact Bool.and_false _
    rw [List.map_congr_left (fun j _ => h0 j), List.map_congr_left (fun j _ => h1 j),
      h2, finRange_map_ne, List.map_congr_left (fun j _ => h3 j),
      List.map_congr_left (fun j _ => h4 j)]
    simp only [reduceCtorEq, ↓reduceIte, List.map_const', List.length_finRange,
      List.append_assoc, List.replicate_append_replicate]
    have hadd1 : n + (12 * n + 24) = 13 * n + 24 := by omega
    have hadd2 : 12 * n + 24 - 1 - idx.val = 12 * n + 23 - idx.val := by omega
    have hadd3 : 4 * n + 8 + (3 * n + 7) = 7 * n + 15 := by omega
    simp only [← List.append_assoc, List.replicate_append_replicate, hadd1, hadd2, hadd3]
  · have h0 : ∀ j : Fin n, (decide (u ≠ ⟨j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Za (blkOf n ⟨j.val, by unfold halfSize; omega⟩)) = true := fun j => by
      have hb' : blkOf n ⟨j.val, by unfold halfSize; omega⟩ = .A := by unfold blkOf; dsimp only; rw [if_pos j.isLt]
      rw [hne_of_blk _ (by rw [hb']; decide), hb']; rfl
    have h1 : ∀ j : Fin (12 * n + 24), (decide (u ≠ ⟨n + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Za (blkOf n ⟨n + j.val, by unfold halfSize; omega⟩)) = true := fun j => by
      have hb' : blkOf n ⟨n + j.val, by unfold halfSize; omega⟩ = .Ka := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hne_of_blk _ (by rw [hb']; decide), hb']; rfl
    have h2 : ∀ j : Fin (12 * n + 24), (decide (u ≠ ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Za (blkOf n ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩)) = false := fun j => by
      have hb' : blkOf n ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩ = .Kb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; change (_ && false) = false; exact Bool.and_false _
    have h3 : (List.finRange (4 * n + 8)).map (fun j =>
        decide (u ≠ ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Za (blkOf n ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩)) =
        (List.finRange (4 * n + 8)).map (fun j => decide (idx ≠ j)) := by
      apply List.map_congr_left; intro j _
      have hb' : blkOf n ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩ = .Za := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; simp only [blkAdj, Bool.and_true]
      apply decide_eq_decide.2; simp only [ne_eq, Fin.ext_iff, hu]; omega
    have h4 : ∀ j : Fin (3 * n + 7), (decide (u ≠ ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Za (blkOf n ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩)) = false := fun j => by
      have hb' : blkOf n ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩ = .Zb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; change (_ && false) = false; exact Bool.and_false _
    rw [List.map_congr_left (fun j _ => h0 j), List.map_congr_left (fun j _ => h1 j),
      List.map_congr_left (fun j _ => h2 j), h3, finRange_map_ne,
      List.map_congr_left (fun j _ => h4 j)]
    simp only [reduceCtorEq, ↓reduceIte, List.map_const', List.length_finRange,
      List.append_assoc, List.replicate_append_replicate]
    have hadd1 : n + (12 * n + 24) = 13 * n + 24 := by omega
    have hadd2 : 4 * n + 8 - 1 - idx.val = 4 * n + 7 - idx.val := by omega
    simp only [← List.append_assoc, List.replicate_append_replicate, hadd1, hadd2]
  · have h0 : ∀ j : Fin n, (decide (u ≠ ⟨j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Zb (blkOf n ⟨j.val, by unfold halfSize; omega⟩)) = false := fun j => by
      have hb' : blkOf n ⟨j.val, by unfold halfSize; omega⟩ = .A := by unfold blkOf; dsimp only; rw [if_pos j.isLt]
      rw [hb']; change (_ && false) = false; exact Bool.and_false _
    have h1 : ∀ j : Fin (12 * n + 24), (decide (u ≠ ⟨n + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Zb (blkOf n ⟨n + j.val, by unfold halfSize; omega⟩)) = true := fun j => by
      have hb' : blkOf n ⟨n + j.val, by unfold halfSize; omega⟩ = .Ka := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hne_of_blk _ (by rw [hb']; decide), hb']; rfl
    have h2 : ∀ j : Fin (12 * n + 24), (decide (u ≠ ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Zb (blkOf n ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩)) = false := fun j => by
      have hb' : blkOf n ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩ = .Kb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; change (_ && false) = false; exact Bool.and_false _
    have h3 : ∀ j : Fin (4 * n + 8), (decide (u ≠ ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Zb (blkOf n ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩)) = false := fun j => by
      have hb' : blkOf n ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩ = .Za := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; change (_ && false) = false; exact Bool.and_false _
    have h4 : (List.finRange (3 * n + 7)).map (fun j =>
        decide (u ≠ ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Zb (blkOf n ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩)) =
        (List.finRange (3 * n + 7)).map (fun j => decide (idx ≠ j)) := by
      apply List.map_congr_left; intro j _
      have hb' : blkOf n ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩ = .Zb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; simp only [blkAdj, Bool.and_true]
      apply decide_eq_decide.2; simp only [ne_eq, Fin.ext_iff, hu]; omega
    rw [List.map_congr_left (fun j _ => h0 j), List.map_congr_left (fun j _ => h1 j),
      List.map_congr_left (fun j _ => h2 j), List.map_congr_left (fun j _ => h3 j),
      h4, finRange_map_ne]
    simp only [reduceCtorEq, ↓reduceIte, List.map_const', List.length_finRange,
      List.append_assoc, List.replicate_append_replicate]
    have hadd1 : 12 * n + 24 + (4 * n + 8) = 16 * n + 32 := by omega
    have hadd2 : 3 * n + 7 - 1 - idx.val = 3 * n + 6 - idx.val := by omega
    simp only [← List.append_assoc, List.replicate_append_replicate, hadd1, hadd2]

private lemma adjBits_pureRow (g : FiniteGraph) (b : Block) (off len : ℕ) (idx : Fin len)
    (hoff : (b = .Ka ∧ off = g.n ∧ len = 12 * g.n + 24) ∨
            (b = .Kb ∧ off = 13 * g.n + 24 ∧ len = 12 * g.n + 24) ∨
            (b = .Za ∧ off = 25 * g.n + 48 ∧ len = 4 * g.n + 8) ∨
            (b = .Zb ∧ off = 29 * g.n + 56 ∧ len = 3 * g.n + 7)) :
    let u : Fin (halfSize g.n) := ⟨off + idx.val, by rcases hoff with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> unfold halfSize <;> omega⟩
    (List.finRange (halfSize g.n)).map (fun v => @decide ((halfGraph g).Adj u v) (Classical.propDecidable _)) =
      (List.finRange (halfSize g.n)).map (fun v => decide (u ≠ v) && blkAdj b (blkOf g.n v)) ∧
    (List.finRange (halfSize g.n)).map (fun v => decide (u ≠ v) && !(@decide ((halfGraph g).Adj u v) (Classical.propDecidable _))) =
      (List.finRange (halfSize g.n)).map (fun v => !(blkAdj b (blkOf g.n v))) := by
  intro u
  have hbu : blkOf g.n u = b := by
    rcases hoff with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (unfold blkOf; dsimp only [u]; split_ifs <;> first | rfl | omega)
  have hbne : blkOf g.n u ≠ .A := by
    rw [hbu]; rcases hoff with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> decide
  constructor
  · apply List.map_congr_left; intro v _; rw [decide_halfAdj_pure g hbne, hbu]
  · apply List.map_congr_left; intro v _; rw [decide_opp_pure g hbne, hbu]

private lemma blkMat_eq (n : ℕ) (A : Fin n → Fin n → Bool) (b : Fin 10) :
    blkMat n A b =
      (List.finRange ((blkCount b).1 * n + (blkCount b).2)).flatMap fun i =>
        evalSegs n i.val ((blkCount b).1 * n + (blkCount b).2 - 1 - i.val)
          (if b.val = 0 ∨ b.val = 5 then rowBits n A i.val else []) (blkSegs b) := rfl

lemma adjBits_gadget_eq (g : FiniteGraph) :
    adjBits (gadget g) = gadgetMat g.n (fun i j => @decide (g.graph.Adj i j) (Classical.propDecidable _)) := by
  classical
  set A : Fin g.n → Fin g.n → Bool := fun i j => @decide (g.graph.Adj i j) (Classical.propDecidable _)
  have hdecEq : ∀ (P : Prop) (d1 d2 : Decidable P), @decide P d1 = @decide P d2 := by
    intro P d1 d2; by_cases h : P <;> simp [h]
  unfold adjBits gadget gadgetMat
  dsimp only
  have hconv : (List.finRange (fullSize g.n)).flatMap (fun u =>
      (List.finRange (fullSize g.n)).map (fun v => decide ((fullGraph g).Adj u v))) =
      (List.finRange (fullSize g.n)).flatMap (fun u =>
      (List.finRange (fullSize g.n)).map (fun v =>
        @decide ((fullGraph g).Adj u v) (Classical.propDecidable _))) := by
    apply List.flatMap_congr; intro u _; apply List.map_congr_left; intro v _; exact hdecEq _ _ _
  rw [hconv]
  have hfin10 : (List.finRange 10).flatMap (blkMat g.n A) =
      blkMat g.n A ⟨0, by omega⟩ ++ blkMat g.n A ⟨1, by omega⟩ ++ blkMat g.n A ⟨2, by omega⟩ ++
      blkMat g.n A ⟨3, by omega⟩ ++ blkMat g.n A ⟨4, by omega⟩ ++ blkMat g.n A ⟨5, by omega⟩ ++
      blkMat g.n A ⟨6, by omega⟩ ++ blkMat g.n A ⟨7, by omega⟩ ++ blkMat g.n A ⟨8, by omega⟩ ++
      blkMat g.n A ⟨9, by omega⟩ := by
    simp [List.finRange_succ, List.append_assoc]
  rw [hfin10, finRange_full_flatMap, finRange_half_flatMap, finRange_half_flatMap]
  simp only [List.append_assoc]
  have hrow_same (s : Bool) (u : Fin (halfSize g.n)) :
      (List.finRange (fullSize g.n)).map (fun v =>
        @decide ((fullGraph g).Adj (liftV g.n s u) v) (Classical.propDecidable _)) =
      if s then
        (List.finRange (halfSize g.n)).map (fun v =>
          decide (u ≠ v) && !(@decide ((halfGraph g).Adj u v) (Classical.propDecidable _))) ++
        (List.finRange (halfSize g.n)).map (fun v =>
          @decide ((halfGraph g).Adj u v) (Classical.propDecidable _))
      else
        (List.finRange (halfSize g.n)).map (fun v =>
          @decide ((halfGraph g).Adj u v) (Classical.propDecidable _)) ++
        (List.finRange (halfSize g.n)).map (fun v =>
          decide (u ≠ v) && !(@decide ((halfGraph g).Adj u v) (Classical.propDecidable _))) := by
    rw [finRange_full_map]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      · apply List.map_congr_left; intro v _; exact decide_fullAdj_same g false u v
      · apply List.map_congr_left; intro v _; exact decide_fullAdj_opp g false u v
    · simp only [↓reduceIte]
      congr 1
      · apply List.map_congr_left; intro v _; exact decide_fullAdj_opp g true u v
      · apply List.map_congr_left; intro v _; exact decide_fullAdj_same g true u v
  simp_rw [hrow_same]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hrep : ∀ (a b : ℕ) (x : Bool), a = b → List.replicate a x = List.replicate b x := by
    intro a b x h; rw [h]
  have hB0 : (List.finRange g.n).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v =>
        @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)) ++
      (List.finRange (halfSize g.n)).map (fun v =>
        decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)))) =
      blkMat g.n A ⟨0, by omega⟩ := by
    rw [blkMat_eq]
    have hfin : ∀ (f : ℕ → List Bool), (List.finRange (1 * g.n + 0)).flatMap (fun i => f i.val) =
        (List.finRange g.n).flatMap (fun i => f i.val) := by
      intro f; have h : 1 * g.n + 0 = g.n := by omega
      rw [show List.finRange (1 * g.n + 0) = (List.finRange g.n).map (Fin.cast h.symm) by
        apply List.ext_getElem <;> simp [h]]
      rw [List.flatMap_map]; rfl
    change _ = (List.finRange (1 * g.n + 0)).flatMap (fun i =>
      evalSegs g.n i.val (1 * g.n + 0 - 1 - i.val) (rowBits g.n A i.val) (blkSegs ⟨0, by omega⟩))
    rw [hfin (fun k => evalSegs g.n k (1 * g.n + 0 - 1 - k) (rowBits g.n A k) (blkSegs ⟨0, by omega⟩))]
    apply List.flatMap_congr; intro i _
    rw [map_halfAdj_A g i, map_halfAdj_opp_A g i, finRange_map_negDiag g.n A i]
    simp only [blkSegs, evalSegs, evalSeg, rowBits, i.isLt, ↓reduceDIte, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, A]
  have hB5 : (List.finRange g.n).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v =>
        decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) ++
      (List.finRange (halfSize g.n)).map (fun v =>
        @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) =
      blkMat g.n A ⟨5, by omega⟩ := by
    rw [blkMat_eq]
    have hfin : ∀ (f : ℕ → List Bool), (List.finRange (1 * g.n + 0)).flatMap (fun i => f i.val) =
        (List.finRange g.n).flatMap (fun i => f i.val) := by
      intro f; have h : 1 * g.n + 0 = g.n := by omega
      rw [show List.finRange (1 * g.n + 0) = (List.finRange g.n).map (Fin.cast h.symm) by
        apply List.ext_getElem <;> simp [h]]
      rw [List.flatMap_map]; rfl
    change _ = (List.finRange (1 * g.n + 0)).flatMap (fun i =>
      evalSegs g.n i.val (1 * g.n + 0 - 1 - i.val) (rowBits g.n A i.val) (blkSegs ⟨5, by omega⟩))
    rw [hfin (fun k => evalSegs g.n k (1 * g.n + 0 - 1 - k) (rowBits g.n A k) (blkSegs ⟨5, by omega⟩))]
    apply List.flatMap_congr; intro i _
    rw [map_halfAdj_A g i, map_halfAdj_opp_A g i, finRange_map_negDiag g.n A i]
    simp only [blkSegs, evalSegs, evalSeg, rowBits, i.isLt, ↓reduceDIte, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, A]
  have hB1 : (List.finRange (12 * g.n + 24)).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v => @decide ((halfGraph g).Adj ⟨g.n + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)) ++
      (List.finRange (halfSize g.n)).map (fun v => decide ((⟨g.n + i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨g.n + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)))) = blkMat g.n A ⟨1, by omega⟩ := by
    rw [blkMat_eq]; change _ = (List.finRange (12 * g.n + 24)).flatMap _
    apply List.flatMap_congr; intro i _
    obtain ⟨h1, h2⟩ := adjBits_pureRow g .Ka g.n (12 * g.n + 24) i (Or.inl ⟨rfl, rfl, rfl⟩)
    rw [h1, h2, map_half_ne_blkOf g.n _ .Ka (by unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega) g.n (12 * g.n + 24) i rfl (Or.inl ⟨rfl, rfl, rfl⟩),
      map_half_blkOf_const g.n (fun b => !(blkAdj .Ka b))]
    simp only [blkCount, blkSegs, evalSegs, evalSeg, blkAdj, Bool.not_true, ↓reduceIte, one_mul, add_zero,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc, List.replicate_append_replicate]
    simp only [List.append_assoc, List.replicate_append_replicate]
    rw [hrep (g.n + (12 * g.n + 24) + (12 * g.n + 24) + (4 * g.n + 8) + (3 * g.n + 7)) (32 * g.n + 63) false (by omega),
      hrep (12 * g.n + 24 - 1 - i.val + (19 * g.n + 39)) (12 * g.n + 23 - i.val + (19 * g.n + 39)) true (by omega)]
  have hB2 : (List.finRange (12 * g.n + 24)).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v => @decide ((halfGraph g).Adj ⟨13 * g.n + 24 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)) ++
      (List.finRange (halfSize g.n)).map (fun v => decide ((⟨13 * g.n + 24 + i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨13 * g.n + 24 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)))) = blkMat g.n A ⟨2, by omega⟩ := by
    rw [blkMat_eq]; change _ = (List.finRange (12 * g.n + 24)).flatMap _
    apply List.flatMap_congr; intro i _
    obtain ⟨h1, h2⟩ := adjBits_pureRow g .Kb (13 * g.n + 24) (12 * g.n + 24) i (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    rw [h1, h2, map_half_ne_blkOf g.n _ .Kb (by unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega) (13 * g.n + 24) (12 * g.n + 24) i rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
      map_half_blkOf_const g.n (fun b => !(blkAdj .Kb b))]
    simp only [blkCount, blkSegs, evalSegs, evalSeg, blkAdj, Bool.not_true, Bool.not_false, reduceCtorEq, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc, List.replicate_append_replicate]
    simp only [List.append_assoc, List.replicate_append_replicate]
    rw [hrep (7 * g.n + 15 + (g.n + (12 * g.n + 24) + (12 * g.n + 24))) (32 * g.n + 63) false (by omega),
      hrep (4 * g.n + 8 + (3 * g.n + 7)) (7 * g.n + 15) true (by omega),
      hrep (12 * g.n + 24 - 1 - i.val) (12 * g.n + 23 - i.val) true (by omega)]
  have hB3 : (List.finRange (4 * g.n + 8)).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v => @decide ((halfGraph g).Adj ⟨25 * g.n + 48 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)) ++
      (List.finRange (halfSize g.n)).map (fun v => decide ((⟨25 * g.n + 48 + i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨25 * g.n + 48 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)))) = blkMat g.n A ⟨3, by omega⟩ := by
    rw [blkMat_eq]; change _ = (List.finRange (4 * g.n + 8)).flatMap _
    apply List.flatMap_congr; intro i _
    obtain ⟨h1, h2⟩ := adjBits_pureRow g .Za (25 * g.n + 48) (4 * g.n + 8) i (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    rw [h1, h2, map_half_ne_blkOf g.n _ .Za (by unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega) (25 * g.n + 48) (4 * g.n + 8) i rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))),
      map_half_blkOf_const g.n (fun b => !(blkAdj .Za b))]
    simp only [blkCount, blkSegs, evalSegs, evalSeg, blkAdj, Bool.not_true, Bool.not_false, reduceCtorEq, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc, List.replicate_append_replicate]
    simp only [List.append_assoc, List.replicate_append_replicate]
    rw [hrep (3 * g.n + 7 + (g.n + (12 * g.n + 24))) (16 * g.n + 31) false (by omega),
      hrep (4 * g.n + 8 - 1 - i.val) (4 * g.n + 7 - i.val) true (by omega)]
  have hB4 : (List.finRange (3 * g.n + 7)).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v => @decide ((halfGraph g).Adj ⟨29 * g.n + 56 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)) ++
      (List.finRange (halfSize g.n)).map (fun v => decide ((⟨29 * g.n + 56 + i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨29 * g.n + 56 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)))) = blkMat g.n A ⟨4, by omega⟩ := by
    rw [blkMat_eq]; change _ = (List.finRange (3 * g.n + 7)).flatMap _
    apply List.flatMap_congr; intro i _
    obtain ⟨h1, h2⟩ := adjBits_pureRow g .Zb (29 * g.n + 56) (3 * g.n + 7) i (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
    rw [h1, h2, map_half_ne_blkOf g.n _ .Zb (by unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega) (29 * g.n + 56) (3 * g.n + 7) i rfl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))),
      map_half_blkOf_const g.n (fun b => !(blkAdj .Zb b))]
    simp only [blkCount, blkSegs, evalSegs, evalSeg, blkAdj, Bool.not_true, Bool.not_false, reduceCtorEq, ↓reduceIte,
      one_mul, add_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc, List.replicate_append_replicate]
    simp only [List.append_assoc, List.replicate_append_replicate]
    rw [hrep (12 * g.n + 24 + (4 * g.n + 8)) (16 * g.n + 32) true (by omega),
      hrep (3 * g.n + 7 - 1 - i.val + g.n) (3 * g.n + 6 - i.val + g.n) true (by omega)]
  have hB6 : (List.finRange (12 * g.n + 24)).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v => decide ((⟨g.n + i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨g.n + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) ++
      (List.finRange (halfSize g.n)).map (fun v => @decide ((halfGraph g).Adj ⟨g.n + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) = blkMat g.n A ⟨6, by omega⟩ := by
    rw [blkMat_eq]; change _ = (List.finRange (12 * g.n + 24)).flatMap _
    apply List.flatMap_congr; intro i _
    obtain ⟨h1, h2⟩ := adjBits_pureRow g .Ka g.n (12 * g.n + 24) i (Or.inl ⟨rfl, rfl, rfl⟩)
    rw [h1, h2, map_half_ne_blkOf g.n _ .Ka (by unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega) g.n (12 * g.n + 24) i rfl (Or.inl ⟨rfl, rfl, rfl⟩),
      map_half_blkOf_const g.n (fun b => !(blkAdj .Ka b))]
    simp only [blkCount, blkSegs, evalSegs, evalSeg, blkAdj, Bool.not_true, ↓reduceIte, one_mul, add_zero,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc, List.replicate_append_replicate]
    simp only [List.append_assoc, List.replicate_append_replicate]
    rw [hrep (g.n + (12 * g.n + 24) + (12 * g.n + 24) + (4 * g.n + 8) + (3 * g.n + 7)) (32 * g.n + 63) false (by omega),
      hrep (12 * g.n + 24 - 1 - i.val + (19 * g.n + 39)) (12 * g.n + 23 - i.val + (19 * g.n + 39)) true (by omega)]
  have hB7 : (List.finRange (12 * g.n + 24)).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v => decide ((⟨13 * g.n + 24 + i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨13 * g.n + 24 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) ++
      (List.finRange (halfSize g.n)).map (fun v => @decide ((halfGraph g).Adj ⟨13 * g.n + 24 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) = blkMat g.n A ⟨7, by omega⟩ := by
    rw [blkMat_eq]; change _ = (List.finRange (12 * g.n + 24)).flatMap _
    apply List.flatMap_congr; intro i _
    obtain ⟨h1, h2⟩ := adjBits_pureRow g .Kb (13 * g.n + 24) (12 * g.n + 24) i (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    rw [h1, h2, map_half_ne_blkOf g.n _ .Kb (by unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega) (13 * g.n + 24) (12 * g.n + 24) i rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
      map_half_blkOf_const g.n (fun b => !(blkAdj .Kb b))]
    simp only [blkCount, blkSegs, evalSegs, evalSeg, blkAdj, Bool.not_true, Bool.not_false, reduceCtorEq, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc, List.replicate_append_replicate]
    simp only [List.append_assoc, List.replicate_append_replicate]
    rw [hrep (g.n + (12 * g.n + 24) + (12 * g.n + 24)) (25 * g.n + 48) false (by omega),
      hrep (4 * g.n + 8 + (3 * g.n + 7) + (13 * g.n + 24 + i.val)) (7 * g.n + 15 + (13 * g.n + 24 + i.val)) true (by omega),
      hrep (12 * g.n + 24 - 1 - i.val) (12 * g.n + 23 - i.val) true (by omega)]
  have hB8 : (List.finRange (4 * g.n + 8)).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v => decide ((⟨25 * g.n + 48 + i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨25 * g.n + 48 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) ++
      (List.finRange (halfSize g.n)).map (fun v => @decide ((halfGraph g).Adj ⟨25 * g.n + 48 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) = blkMat g.n A ⟨8, by omega⟩ := by
    rw [blkMat_eq]; change _ = (List.finRange (4 * g.n + 8)).flatMap _
    apply List.flatMap_congr; intro i _
    obtain ⟨h1, h2⟩ := adjBits_pureRow g .Za (25 * g.n + 48) (4 * g.n + 8) i (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    rw [h1, h2, map_half_ne_blkOf g.n _ .Za (by unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega) (25 * g.n + 48) (4 * g.n + 8) i rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))),
      map_half_blkOf_const g.n (fun b => !(blkAdj .Za b))]
    simp only [blkCount, blkSegs, evalSegs, evalSeg, blkAdj, Bool.not_true, Bool.not_false, reduceCtorEq, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc, List.replicate_append_replicate]
    simp only [List.append_assoc, List.replicate_append_replicate]
    rw [hrep (g.n + (12 * g.n + 24)) (13 * g.n + 24) false (by omega),
      hrep (4 * g.n + 8 - 1 - i.val) (4 * g.n + 7 - i.val) true (by omega)]
  have hB9 : (List.finRange (3 * g.n + 7)).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v => decide ((⟨29 * g.n + 56 + i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨29 * g.n + 56 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) ++
      (List.finRange (halfSize g.n)).map (fun v => @decide ((halfGraph g).Adj ⟨29 * g.n + 56 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) = blkMat g.n A ⟨9, by omega⟩ := by
    rw [blkMat_eq]; change _ = (List.finRange (3 * g.n + 7)).flatMap _
    apply List.flatMap_congr; intro i _
    obtain ⟨h1, h2⟩ := adjBits_pureRow g .Zb (29 * g.n + 56) (3 * g.n + 7) i (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
    rw [h1, h2, map_half_ne_blkOf g.n _ .Zb (by unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega) (29 * g.n + 56) (3 * g.n + 7) i rfl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))),
      map_half_blkOf_const g.n (fun b => !(blkAdj .Zb b))]
    simp only [blkCount, blkSegs, evalSegs, evalSeg, blkAdj, Bool.not_true, Bool.not_false, reduceCtorEq, ↓reduceIte,
      one_mul, add_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc, List.replicate_append_replicate]
    simp only [List.append_assoc, List.replicate_append_replicate]
    rw [hrep (12 * g.n + 24 + (4 * g.n + 8)) (16 * g.n + 32) true (by omega),
      hrep (3 * g.n + 7 - 1 - i.val) (3 * g.n + 6 - i.val) true (by omega)]
  rw [hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9]

/-!  Section 3b: Multi-stack Turing machine for `(g₁, g₂) ↦ (gadget g₁, gadget g₂)` -/

open Computability Turing Turing.TM2 Turing.TM2.Stmt StateTransition

def evalsRefl {α : Type*} (f : α → Option α) (a : α) :
    EvalsToInTime f a (some a) 0 :=
  ⟨⟨0, rfl⟩, le_rfl⟩

def evalsMono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

def evalsStep {α : Type*} (f : α → Option α) {a b : α} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by simp [flip, h]⟩, le_rfl⟩

def evalsTrans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₁ + m₂) :=
  evalsMono (EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂) (by omega)

def evalsCast {α : Type*} {f : α → Option α} {a b c : α} {m : ℕ}
    (h : EvalsToInTime f a (some b) m) (heq : b = c) : EvalsToInTime f a (some c) m :=
  heq ▸ h

lemma encodeNat_zero : Computability.encodeNat 0 = [] := rfl

lemma encodeNat_pos {k : ℕ} (hk : 0 < k) :
    Computability.encodeNat k =
      decide (k % 2 = 1) :: Computability.encodeNat (k / 2) := by
  unfold Computability.encodeNat
  cases h : (k : Num) with
  | zero =>
    have : k = 0 := by simpa using congrArg (fun x : Num => (x : ℕ)) h
    omega
  | pos p =>
    have hp : k = (p : ℕ) := by simpa using congrArg (fun x : Num => (x : ℕ)) h
    subst hp
    cases p with
    | one => rfl
    | bit0 q =>
      simp only [Computability.encodeNum, Computability.encodePosNum, PosNum.cast_bit0]
      have hmod : ((q : ℕ) + (q : ℕ)) % 2 = 0 := by omega
      have hdiv : ((q : ℕ) + (q : ℕ)) / 2 = (q : ℕ) := by omega
      simp [hmod, hdiv]
    | bit1 q =>
      simp only [Computability.encodeNum, Computability.encodePosNum, PosNum.cast_bit1]
      have hmod : ((q : ℕ) + (q : ℕ) + 1) % 2 = 1 := by omega
      have hdiv : ((q : ℕ) + (q : ℕ) + 1) / 2 = (q : ℕ) := by omega
      simp [hmod, hdiv]

def fromBitsRev (acc : ℕ) : List Bool → ℕ
  | [] => acc
  | b :: t => fromBitsRev (2 * acc + if b then 1 else 0) t

lemma fromBitsRev_append (acc : ℕ) (l₁ l₂ : List Bool) :
    fromBitsRev acc (l₁ ++ l₂) = fromBitsRev (fromBitsRev acc l₁) l₂ := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons b t ih => exact ih (2 * acc + if b then 1 else 0)

lemma fromBitsRev_encodeNat_reverse (n : ℕ) :
    fromBitsRev 0 (Computability.encodeNat n).reverse = n := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rfl
    · rw [encodeNat_pos hk, List.reverse_cons, fromBitsRev_append,
        ih (k / 2) (Nat.div_lt_self hk (by omega))]
      simp only [fromBitsRev]
      by_cases hmod : k % 2 = 1 <;> simp [hmod] <;> omega

lemma length_encodeNat_le (n : ℕ) : (Computability.encodeNat n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [encodeNat_zero]
    · rw [encodeNat_pos hk, List.length_cons]
      have := ih (k / 2) (Nat.div_lt_self hk (by omega))
      omega

lemma length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b t ih => simp only [delimit, List.length_cons, ih]; omega

def emitBits (delim : Bool) (l : List Bool) : List Bool :=
  if delim then l.flatMap (fun b => [true, b]) else l

lemma emitBits_nil (delim : Bool) : emitBits delim [] = [] := by
  cases delim <;> rfl

lemma emitBits_append (delim : Bool) (l₁ l₂ : List Bool) :
    emitBits delim (l₁ ++ l₂) = emitBits delim l₁ ++ emitBits delim l₂ := by
  cases delim <;> simp [emitBits]

lemma emitBits_cons (delim : Bool) (b : Bool) (l : List Bool) :
    emitBits delim (b :: l) = (if delim then [true, b] else [b]) ++ emitBits delim l := by
  cases delim <;> simp [emitBits]

lemma emitBits_true_delimit (l : List Bool) :
    emitBits true l ++ [false] = delimit l := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [emitBits, delimit, ← ih]

lemma length_emitBits_le (delim : Bool) (l : List Bool) :
    (emitBits delim l).length ≤ 2 * l.length := by
  cases delim
  · simp [emitBits]; omega
  · induction l with
    | nil => simp [emitBits]
    | cons b t ih =>
      simp only [emitBits, ↓reduceIte, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
      omega

inductive Tape
  | src | pA | uN | iBef | iAft | rowTmp | rowFwd | matSave | tmp | tmp2 | outRev | out
  deriving DecidableEq

instance : Fintype Tape :=
  ⟨{.src, .pA, .uN, .iBef, .iAft, .rowTmp, .rowFwd, .matSave, .tmp, .tmp2, .outRev, .out},
    by intro k; cases k <;> simp⟩

structure Mem where
  src : List Bool := []
  pA : List Bool := []
  uN : List Bool := []
  iBef : List Bool := []
  iAft : List Bool := []
  rowTmp : List Bool := []
  rowFwd : List Bool := []
  matSave : List Bool := []
  tmp : List Bool := []
  tmp2 : List Bool := []
  outRev : List Bool := []
  out : List Bool := []

@[simp] def Mem.toStk (m : Mem) : Tape → List Bool
  | .src => m.src
  | .pA => m.pA
  | .uN => m.uN
  | .iBef => m.iBef
  | .iAft => m.iAft
  | .rowTmp => m.rowTmp
  | .rowFwd => m.rowFwd
  | .matSave => m.matSave
  | .tmp => m.tmp
  | .tmp2 => m.tmp2
  | .outRev => m.outRev
  | .out => m.out

@[simp] lemma update_src (m : Mem) (l : List Bool) : Function.update m.toStk .src l = { m with src := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_pA (m : Mem) (l : List Bool) : Function.update m.toStk .pA l = { m with pA := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_uN (m : Mem) (l : List Bool) : Function.update m.toStk .uN l = { m with uN := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_iBef (m : Mem) (l : List Bool) : Function.update m.toStk .iBef l = { m with iBef := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_iAft (m : Mem) (l : List Bool) : Function.update m.toStk .iAft l = { m with iAft := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_rowTmp (m : Mem) (l : List Bool) : Function.update m.toStk .rowTmp l = { m with rowTmp := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_rowFwd (m : Mem) (l : List Bool) : Function.update m.toStk .rowFwd l = { m with rowFwd := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_matSave (m : Mem) (l : List Bool) : Function.update m.toStk .matSave l = { m with matSave := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_tmp (m : Mem) (l : List Bool) : Function.update m.toStk .tmp l = { m with tmp := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_tmp2 (m : Mem) (l : List Bool) : Function.update m.toStk .tmp2 l = { m with tmp2 := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_outRev (m : Mem) (l : List Bool) : Function.update m.toStk .outRev l = { m with outRev := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_out (m : Mem) (l : List Bool) : Function.update m.toStk .out l = { m with out := l }.toStk := by funext k; cases k <;> rfl

def matTape (gIdx : Bool) : Tape := if gIdx then .src else .pA

inductive Phase
  | unwrapG1 | revG1 | revOut
  | parseDim (gIdx : Bool) | bin2uPop (gIdx : Bool) | bin2uDbl1 (gIdx addOne : Bool) | bin2uDbl2 (gIdx : Bool)
  | mkN (gIdx : Bool) | mkNRest (gIdx : Bool)
  | encNCheck (gIdx : Bool) | encNDiv (gIdx : Bool) | encNRest (gIdx : Bool)
  | restoreMat (gIdx : Bool) | graphDone1 (gIdx : Bool) | graphDone2 (gIdx : Bool)
  | blkInit (gIdx : Bool) (b : Fin 10) | blkInitRest (gIdx : Bool) (b : Fin 10)
  | rowStart (gIdx : Bool) (b : Fin 10) | loadRow (gIdx : Bool) (b : Fin 10)
  | loadRowRest (gIdx : Bool) (b : Fin 10) | revRow (gIdx : Bool) (b : Fin 10)
  | rowEnd (gIdx : Bool) (b : Fin 10) | blkClearIBef (gIdx : Bool) (b : Fin 10)
  | segStep (gIdx : Bool) (b : Fin 10) (k : Fin 8) (st : Fin 5)
  deriving DecidableEq

abbrev PhaseCode :=
  Fin 3 ⊕ (Fin 11 × Bool) ⊕ (Bool × Bool) ⊕ (Fin 8 × Bool × Fin 10) ⊕ (Bool × Fin 10 × Fin 8 × Fin 5)

def phaseEquiv : Phase ≃ PhaseCode where
  toFun
    | .unwrapG1 => .inl 0 | .revG1 => .inl 1 | .revOut => .inl 2
    | .parseDim g => .inr (.inl (0, g)) | .bin2uPop g => .inr (.inl (1, g))
    | .bin2uDbl2 g => .inr (.inl (2, g)) | .mkN g => .inr (.inl (3, g))
    | .mkNRest g => .inr (.inl (4, g)) | .encNCheck g => .inr (.inl (5, g))
    | .encNDiv g => .inr (.inl (6, g)) | .encNRest g => .inr (.inl (7, g))
    | .restoreMat g => .inr (.inl (8, g)) | .graphDone1 g => .inr (.inl (9, g))
    | .graphDone2 g => .inr (.inl (10, g))
    | .bin2uDbl1 g a => .inr (.inr (.inl (g, a)))
    | .blkInit g b => .inr (.inr (.inr (.inl (0, g, b))))
    | .blkInitRest g b => .inr (.inr (.inr (.inl (1, g, b))))
    | .rowStart g b => .inr (.inr (.inr (.inl (2, g, b))))
    | .loadRow g b => .inr (.inr (.inr (.inl (3, g, b))))
    | .loadRowRest g b => .inr (.inr (.inr (.inl (4, g, b))))
    | .revRow g b => .inr (.inr (.inr (.inl (5, g, b))))
    | .rowEnd g b => .inr (.inr (.inr (.inl (6, g, b))))
    | .blkClearIBef g b => .inr (.inr (.inr (.inl (7, g, b))))
    | .segStep g b k st => .inr (.inr (.inr (.inr (g, b, k, st))))
  invFun
    | .inl i => match i.val with | 0 => .unwrapG1 | 1 => .revG1 | _ => .revOut
    | .inr (.inl (i, g)) => match i.val with
      | 0 => .parseDim g | 1 => .bin2uPop g | 2 => .bin2uDbl2 g | 3 => .mkN g
      | 4 => .mkNRest g | 5 => .encNCheck g | 6 => .encNDiv g | 7 => .encNRest g
      | 8 => .restoreMat g | 9 => .graphDone1 g | _ => .graphDone2 g
    | .inr (.inr (.inl (g, a))) => .bin2uDbl1 g a
    | .inr (.inr (.inr (.inl (i, g, b)))) => match i.val with
      | 0 => .blkInit g b | 1 => .blkInitRest g b | 2 => .rowStart g b | 3 => .loadRow g b
      | 4 => .loadRowRest g b | 5 => .revRow g b | 6 => .rowEnd g b | _ => .blkClearIBef g b
    | .inr (.inr (.inr (.inr (g, b, k, st)))) => .segStep g b k st
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | ⟨i, g⟩ | ⟨g, a⟩ | ⟨i, g, b⟩ | ⟨g, b, k, st⟩
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · rfl
    · fin_cases i <;> rfl
    · rfl

instance : Fintype Phase := Fintype.ofEquiv _ phaseEquiv.symm

abbrev Code := Stmt (fun _ : Tape => Bool) Phase Bool
abbrev Config := Cfg (fun _ : Tape => Bool) Phase Bool

def jump (l : Phase) : Code := .load (fun _ => false) (.goto fun _ => l)

def more (k : Tape) (yes no : Code) : Code :=
  .peek k (fun _ b => b.isSome) (.branch id yes no)

def moveLoop (self next : Phase) (kSrc kDst : Tape) : Code :=
  more kSrc (.pop kSrc (fun _ b => b.getD false) (.push kDst id (jump self))) (jump next)

def clearLoop (self next : Phase) (kSrc : Tape) : Code :=
  more kSrc (.pop kSrc (fun _ _ => false) (jump self)) (jump next)

def unwrapLoop (self next : Phase) (kSrc kDst : Tape) : Code :=
  .pop kSrc (fun _ b => b.getD false)
    (.branch id (.pop kSrc (fun _ b => b.getD false) (.push kDst id (jump self))) (jump next))

def pushOut (delim : Bool) (f : Bool → Bool) (k : Code) : Code :=
  if delim then .push .outRev (fun _ => true) (.push .outRev f k) else .push .outRev f k

def pushRep (delim : Bool) (bit : Bool) : ℕ → Code → Code
  | 0, k => k
  | m + 1, k => pushOut delim (fun _ => bit) (pushRep delim bit m k)

def pushTrues (t : Tape) : ℕ → Code → Code
  | 0, k => k
  | m + 1, k => .push t (fun _ => true) (pushTrues t m k)

def nextSeg (gIdx : Bool) (b : Fin 10) (k : Fin 8) : Phase :=
  if h : k.val + 1 < 8 then .segStep gIdx b ⟨k.val + 1, h⟩ ⟨0, by omega⟩
  else .rowEnd gIdx b

def segProgram (gIdx : Bool) (b : Fin 10) (k : Fin 8) (st : Fin 5) : Code :=
  let delim := !gIdx
  let self (j : Fin 5) := Phase.segStep gIdx b k j
  let nxt := nextSeg gIdx b k
  match (blkSegs b)[k.val]? with
  | none => jump (.rowEnd gIdx b)
  | some (.lin a c bit) =>
    match st.val with
    | 0 => more .uN
        (.pop .uN (fun _ _ => false) (.push .tmp (fun _ => true) (pushRep delim bit a (jump (self ⟨0, by omega⟩)))))
        (pushRep delim bit c (jump (self ⟨1, by omega⟩)))
    | _ => moveLoop (self ⟨1, by omega⟩) nxt .tmp .uN
  | some .diag =>
    match st.val with
    | 0 => more .iBef
        (.pop .iBef (fun _ _ => false) (.push .tmp (fun _ => true) (pushOut delim (fun _ => true) (jump (self ⟨0, by omega⟩)))))
        (pushOut delim (fun _ => false) (jump (self ⟨1, by omega⟩)))
    | 1 => moveLoop (self ⟨1, by omega⟩) (self ⟨2, by omega⟩) .tmp .iBef
    | 2 => more .iAft
        (.pop .iAft (fun _ _ => false) (.push .tmp (fun _ => true) (pushOut delim (fun _ => true) (jump (self ⟨2, by omega⟩)))))
        (jump (self ⟨3, by omega⟩))
    | _ => moveLoop (self ⟨3, by omega⟩) nxt .tmp .iAft
  | some .matRaw =>
    match st.val with
    | 0 => more .rowFwd
        (.pop .rowFwd (fun _ v => v.getD false) (.push .rowTmp id (pushOut delim id (jump (self ⟨0, by omega⟩)))))
        (jump (self ⟨1, by omega⟩))
    | _ => moveLoop (self ⟨1, by omega⟩) nxt .rowTmp .rowFwd
  | some .matNeg =>
    match st.val with
    | 0 => more .iBef
        (.pop .iBef (fun _ _ => false) (.push .tmp (fun _ => true)
          (.pop .rowFwd (fun _ v => v.getD false) (.push .rowTmp id (pushOut delim (fun v => !v) (jump (self ⟨0, by omega⟩)))))))
        (jump (self ⟨1, by omega⟩))
    | 1 => more .tmp
        (.pop .tmp (fun _ v => v.getD false) (.push .iBef id (jump (self ⟨1, by omega⟩))))
        (.pop .rowFwd (fun _ v => v.getD false) (.push .rowTmp id (pushOut delim (fun _ => false) (jump (self ⟨2, by omega⟩)))))
    | 2 => more .iAft
        (.pop .iAft (fun _ _ => false) (.push .tmp (fun _ => true)
          (.pop .rowFwd (fun _ v => v.getD false) (.push .rowTmp id (pushOut delim (fun v => !v) (jump (self ⟨2, by omega⟩)))))))
        (jump (self ⟨3, by omega⟩))
    | 3 => moveLoop (self ⟨3, by omega⟩) (self ⟨4, by omega⟩) .tmp .iAft
    | _ => moveLoop (self ⟨4, by omega⟩) nxt .rowTmp .rowFwd

def program : Phase → Code
  | .unwrapG1 => unwrapLoop .unwrapG1 .revG1 .src .tmp
  | .revG1 => moveLoop .revG1 (.parseDim false) .tmp .pA
  | .parseDim gIdx => unwrapLoop (.parseDim gIdx) (.bin2uPop gIdx) (matTape gIdx) .tmp
  | .bin2uPop gIdx =>
    more .tmp
      (.pop .tmp (fun _ b => b.getD false) (.branch id (jump (.bin2uDbl1 gIdx true)) (jump (.bin2uDbl1 gIdx false))))
      (jump (.mkN gIdx))
  | .bin2uDbl1 gIdx addOne =>
    more .uN
      (.pop .uN (fun _ _ => false) (.push .tmp2 (fun _ => true) (.push .tmp2 (fun _ => true) (jump (.bin2uDbl1 gIdx addOne)))))
      (if addOne then .push .tmp2 (fun _ => true) (jump (.bin2uDbl2 gIdx)) else jump (.bin2uDbl2 gIdx))
  | .bin2uDbl2 gIdx => moveLoop (.bin2uDbl2 gIdx) (.bin2uPop gIdx) .tmp2 .uN
  | .mkN gIdx =>
    more .uN
      (.pop .uN (fun _ _ => false) (.push .tmp2 (fun _ => true) (pushTrues .tmp 64 (jump (.mkN gIdx)))))
      (pushTrues .tmp 126 (jump (.mkNRest gIdx)))
  | .mkNRest gIdx => moveLoop (.mkNRest gIdx) (.encNCheck gIdx) .tmp2 .uN
  | .encNCheck gIdx =>
    more .tmp (jump (.encNDiv gIdx))
      (pushOut (!gIdx) (fun _ => false) (jump (.blkInit gIdx ⟨0, by omega⟩)))
  | .encNDiv gIdx =>
    more .tmp
      (.pop .tmp (fun _ _ => false)
        (more .tmp
          (.pop .tmp (fun _ _ => false) (.push .tmp2 (fun _ => true) (jump (.encNDiv gIdx))))
          (pushOut (!gIdx) (fun _ => true) (pushOut (!gIdx) (fun _ => true) (jump (.encNRest gIdx))))))
      (pushOut (!gIdx) (fun _ => true) (pushOut (!gIdx) (fun _ => false) (jump (.encNRest gIdx))))
  | .encNRest gIdx => moveLoop (.encNRest gIdx) (.encNCheck gIdx) .tmp2 .tmp
  | .blkInit gIdx b =>
    more .uN
      (.pop .uN (fun _ _ => false) (.push .tmp (fun _ => true) (pushTrues .iAft (blkCount b).1 (jump (.blkInit gIdx b)))))
      (pushTrues .iAft (blkCount b).2 (jump (.blkInitRest gIdx b)))
  | .blkInitRest gIdx b => moveLoop (.blkInitRest gIdx b) (.rowStart gIdx b) .tmp .uN
  | .rowStart gIdx b =>
    more .iAft
      (.pop .iAft (fun _ _ => false)
        (if b.val = 0 ∨ b.val = 5 then jump (.loadRow gIdx b) else jump (.segStep gIdx b ⟨0, by omega⟩ ⟨0, by omega⟩)))
      (jump (.blkClearIBef gIdx b))
  | .loadRow gIdx b =>
    more .uN
      (.pop .uN (fun _ _ => false) (.push .tmp (fun _ => true)
        (.pop (matTape gIdx) (fun _ v => v.getD false)
          (.push .rowTmp id (.push .matSave id (jump (.loadRow gIdx b)))))))
      (jump (.loadRowRest gIdx b))
  | .loadRowRest gIdx b => moveLoop (.loadRowRest gIdx b) (.revRow gIdx b) .tmp .uN
  | .revRow gIdx b => moveLoop (.revRow gIdx b) (.segStep gIdx b ⟨0, by omega⟩ ⟨0, by omega⟩) .rowTmp .rowFwd
  | .segStep gIdx b k st => segProgram gIdx b k st
  | .rowEnd gIdx b =>
    more .rowFwd
      (.pop .rowFwd (fun _ _ => false) (jump (.rowEnd gIdx b)))
      (.push .iBef (fun _ => true) (jump (.rowStart gIdx b)))
  | .blkClearIBef gIdx b =>
    more .iBef
      (.pop .iBef (fun _ _ => false) (jump (.blkClearIBef gIdx b)))
      (if b.val = 0 then jump (.restoreMat gIdx)
       else if h : b.val + 1 < 10 then jump (.blkInit gIdx ⟨b.val + 1, h⟩)
       else jump (.graphDone1 gIdx))
  | .restoreMat gIdx => moveLoop (.restoreMat gIdx) (.blkInit gIdx ⟨1, by omega⟩) .matSave (matTape gIdx)
  | .graphDone1 gIdx => clearLoop (.graphDone1 gIdx) (.graphDone2 gIdx) .uN
  | .graphDone2 gIdx =>
    more .matSave
      (.pop .matSave (fun _ _ => false) (jump (.graphDone2 gIdx)))
      (if gIdx then jump .revOut else .push .outRev (fun _ => false) (jump (.parseDim true)))
  | .revOut =>
    more .outRev
      (.pop .outRev (fun _ v => v.getD false) (.push .out id (jump .revOut)))
      .halt

def machine : FinTM2 where
  K := Tape
  k₀ := .src
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Phase
  main := .unwrapG1
  σ := Bool
  initialState := false
  m := program

/-!  Section 3c: Evaluation proofs for `machine` -/

abbrev cfg (l : Phase) (S : Tape → List Bool) : Config := ⟨some l, false, S⟩

lemma step_cfg (l : Phase) (S : Tape → List Bool) :
    machine.step (cfg l S) = some (TM2.stepAux (program l) false S) := rfl

lemma stepAux_pushOut (delim : Bool) (f : Bool → Bool) (k : Code) (v : Bool) (S : Tape → List Bool) :
    TM2.stepAux (pushOut delim f k) v S =
      TM2.stepAux k v (Function.update S .outRev ((emitBits delim [f v]).reverse ++ S .outRev)) := by
  cases delim <;> simp [pushOut, emitBits, TM2.stepAux]

lemma stepAux_pushRep (delim : Bool) (bit : Bool) (m : ℕ) (k : Code) (v : Bool) (S : Tape → List Bool) :
    TM2.stepAux (pushRep delim bit m k) v S =
      TM2.stepAux k v (Function.update S .outRev ((emitBits delim (List.replicate m bit)).reverse ++ S .outRev)) := by
  induction m generalizing S with
  | zero => simp [pushRep, emitBits_nil]
  | succ m ih =>
    simp only [pushRep, stepAux_pushOut, ih, Function.update_idem, Function.update_self]
    congr 1; funext tp; by_cases ht : tp = .outRev
    · subst ht; simp only [Function.update_self]
      have h1 : emitBits delim (bit :: List.replicate m bit) =
          emitBits delim [bit] ++ emitBits delim (List.replicate m bit) := by
        cases delim <;> simp [emitBits]
      rw [List.replicate_succ, h1, List.reverse_append, List.append_assoc]
    · simp [ht]

lemma stepAux_pushTrues (t : Tape) (m : ℕ) (k : Code) (v : Bool) (S : Tape → List Bool) :
    TM2.stepAux (pushTrues t m k) v S =
      TM2.stepAux k v (Function.update S t (List.replicate m true ++ S t)) := by
  induction m generalizing S with
  | zero => simp [pushTrues]
  | succ m ih =>
    simp only [pushTrues, TM2.stepAux, ih, Function.update_idem, Function.update_self]
    congr 1; funext tp; by_cases ht : tp = t
    · subst ht; simp only [Function.update_self, List.replicate_succ', List.append_assoc]; rfl
    · simp [ht]

lemma evals_moveLoop {self next : Phase} {kSrc kDst : Tape} (hne : kSrc ≠ kDst)
    (hprog : program self = moveLoop self next kSrc kDst) :
    ∀ (xs : List Bool) (S : Tape → List Bool), S kSrc = xs →
      Nonempty (EvalsToInTime machine.step (cfg self S)
        (some (cfg next (Function.update (Function.update S kSrc []) kDst (xs.reverse ++ S kDst))))
        (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro S hS
    have hstep : machine.step (cfg self S) = some (cfg next S) := by
      rw [step_cfg, hprog]; simp [moveLoop, more, jump, TM2.stepAux, hS]; rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext t
    by_cases h1 : t = kDst
    · subst h1; simp [hne.symm]
    · by_cases h2 : t = kSrc
      · subst h2; simp [h1, hS]
      · simp [h1, h2]
  | cons x t ih =>
    intro S hS
    have hstep : machine.step (cfg self S) =
        some (cfg self (Function.update (Function.update S kSrc t) kDst (x :: S kDst))) := by
      rw [step_cfg, hprog]; simp [moveLoop, more, jump, TM2.stepAux, hS, Function.update_of_ne hne.symm]; rfl
    obtain ⟨hrest⟩ := ih (Function.update (Function.update S kSrc t) kDst (x :: S kDst))
      (by simp [hne])
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext k
    by_cases h1 : k = kDst
    · subst h1; simp [hne.symm, List.reverse_cons, List.append_assoc]
    · by_cases h2 : k = kSrc
      · subst h2; simp [h1]
      · simp [h1, h2]

lemma evals_clearLoop {self next : Phase} {kSrc : Tape}
    (hprog : program self = clearLoop self next kSrc) :
    ∀ (xs : List Bool) (S : Tape → List Bool), S kSrc = xs →
      Nonempty (EvalsToInTime machine.step (cfg self S)
        (some (cfg next (Function.update S kSrc []))) (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro S hS
    have hstep : machine.step (cfg self S) = some (cfg next S) := by
      rw [step_cfg, hprog]; simp [clearLoop, more, jump, TM2.stepAux, hS]; rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext t; by_cases h : t = kSrc <;> simp [h, hS]
  | cons x t ih =>
    intro S hS
    have hstep : machine.step (cfg self S) = some (cfg self (Function.update S kSrc t)) := by
      rw [step_cfg, hprog]; simp [clearLoop, more, jump, TM2.stepAux, hS]; rfl
    obtain ⟨hrest⟩ := ih (Function.update S kSrc t) (by simp)
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext k; by_cases h : k = kSrc <;> simp [h]

lemma evals_unwrapLoop {self next : Phase} {kSrc kDst : Tape} (hne : kSrc ≠ kDst)
    (hprog : program self = unwrapLoop self next kSrc kDst) :
    ∀ (xs rest : List Bool) (S : Tape → List Bool), S kSrc = delimit xs ++ rest →
      Nonempty (EvalsToInTime machine.step (cfg self S)
        (some (cfg next (Function.update (Function.update S kSrc rest) kDst (xs.reverse ++ S kDst))))
        (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro rest S hS
    have hstep : machine.step (cfg self S) = some (cfg next (Function.update S kSrc rest)) := by
      rw [step_cfg, hprog]; simp [unwrapLoop, jump, TM2.stepAux, delimit, hS]; rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext k
    by_cases h1 : k = kDst
    · subst h1; simp [hne.symm]
    · by_cases h2 : k = kSrc
      · subst h2; simp [h1]
      · simp [h1, h2]
  | cons x t ih =>
    intro rest S hS
    have hstep : machine.step (cfg self S) =
        some (cfg self (Function.update (Function.update S kSrc (delimit t ++ rest)) kDst (x :: S kDst))) := by
      rw [step_cfg, hprog]; simp [unwrapLoop, jump, TM2.stepAux, delimit, hS, Function.update_of_ne hne.symm]; rfl
    obtain ⟨hrest⟩ := ih rest (Function.update (Function.update S kSrc (delimit t ++ rest)) kDst (x :: S kDst))
      (by simp [hne])
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext k
    by_cases h1 : k = kDst
    · subst h1; simp [hne.symm, List.reverse_cons, List.append_assoc]
    · by_cases h2 : k = kSrc
      · subst h2; simp [h1]
      · simp [h1, h2]

lemma evals_bin2uDbl1 (gIdx addOne : Bool) :
    ∀ (k : ℕ) (m : Mem), m.uN = List.replicate k true →
      Nonempty (EvalsToInTime machine.step (cfg (.bin2uDbl1 gIdx addOne) m.toStk)
        (some (cfg (.bin2uDbl2 gIdx)
          { m with uN := [], tmp2 := List.replicate (2 * k + if addOne then 1 else 0) true ++ m.tmp2 }.toStk))
        (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hstep : machine.step (cfg (.bin2uDbl1 gIdx addOne) m.toStk) =
        some (cfg (.bin2uDbl2 gIdx)
          { m with uN := [], tmp2 := List.replicate (2 * 0 + if addOne then 1 else 0) true ++ m.tmp2 }.toStk) := by
      rw [step_cfg]
      cases addOne
      · simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_zero,
          List.head?_nil, Option.isSome_none, id_eq, cond_false, Bool.false_eq_true, ↓reduceIte,
          Nat.mul_zero, Nat.zero_add, List.nil_append]
        congr 1; congr 1; funext t; cases t <;> simp [hm]
      · simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_zero,
          List.head?_nil, Option.isSome_none, id_eq, cond_false, ↓reduceIte,
          update_tmp2, Nat.mul_zero, Nat.zero_add, List.replicate_one, List.singleton_append]
        rfl
    exact ⟨evalsStep machine.step hstep⟩
  | succ k ih =>
    intro m hm
    let m' : Mem := { m with uN := List.replicate k true, tmp2 := true :: true :: m.tmp2 }
    have hstep : machine.step (cfg (.bin2uDbl1 gIdx addOne) m.toStk) =
        some (cfg (.bin2uDbl1 gIdx addOne) m'.toStk) := by
      rw [step_cfg]
      simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_succ,
        List.head?_cons, Option.isSome_some, cond_true, List.tail_cons, update_uN, update_tmp2]
      rfl
    obtain ⟨hrest⟩ := ih m' rfl
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by omega)) ?_⟩
    congr 1; funext t; cases t <;> try rfl
    simp only [Mem.toStk, m']
    have h1 : 2 * (k + 1) + (if addOne then 1 else 0) = (2 * k + if addOne then 1 else 0) + 2 := by
      cases addOne <;> omega
    rw [h1, List.replicate_add (2 * k + if addOne then 1 else 0) 2, List.append_assoc]; rfl

lemma evals_bin2u (gIdx : Bool) :
    ∀ (bits : List Bool) (acc : ℕ) (m : Mem),
      m.tmp = bits → m.uN = List.replicate acc true → m.tmp2 = [] →
      Nonempty (EvalsToInTime machine.step (cfg (.bin2uPop gIdx) m.toStk)
        (some (cfg (.mkN gIdx) { m with tmp := [], uN := List.replicate (fromBitsRev acc bits) true }.toStk))
        ((bits.length + 1) * (3 * fromBitsRev acc bits + 4))) := by
  intro bits
  induction bits with
  | nil =>
    intro acc m htmp huN htmp2
    have hstep : machine.step (cfg (.bin2uPop gIdx) m.toStk) = some (cfg (.mkN gIdx) m.toStk) := by
      rw [step_cfg]; simp [program, more, jump, TM2.stepAux, htmp]; rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by simp [fromBitsRev])) ?_⟩
    congr 1; funext t; cases t <;> simp [fromBitsRev, htmp, huN]
  | cons b t ih =>
    intro acc m htmp huN htmp2
    have hstep : machine.step (cfg (.bin2uPop gIdx) m.toStk) =
        some (cfg (.bin2uDbl1 gIdx b) { m with tmp := t }.toStk) := by
      rw [step_cfg]; cases b <;> (simp [program, more, jump, TM2.stepAux, htmp]; rfl)
    obtain ⟨hd1⟩ := evals_bin2uDbl1 gIdx b acc { m with tmp := t } huN
    set acc' := 2 * acc + if b then 1 else 0
    have hd1' : EvalsToInTime machine.step (cfg (.bin2uDbl1 gIdx b) { m with tmp := t }.toStk)
        (some (cfg (.bin2uDbl2 gIdx) { m with tmp := t, uN := [], tmp2 := List.replicate acc' true }.toStk))
        (acc + 1) := by
      refine evalsCast hd1 ?_; congr 1; funext k; cases k <;> simp [acc', htmp2]
    obtain ⟨hd2⟩ := evals_moveLoop (self := .bin2uDbl2 gIdx) (next := .bin2uPop gIdx)
      (kSrc := .tmp2) (kDst := .uN) (by decide) rfl (List.replicate acc' true)
      { m with tmp := t, uN := [], tmp2 := List.replicate acc' true }.toStk rfl
    have hd2' : EvalsToInTime machine.step
        (cfg (.bin2uDbl2 gIdx) { m with tmp := t, uN := [], tmp2 := List.replicate acc' true }.toStk)
        (some (cfg (.bin2uPop gIdx) { m with tmp := t, uN := List.replicate acc' true, tmp2 := [] }.toStk))
        (acc' + 1) := by
      refine evalsCast (evalsMono hd2 (by simp)) ?_
      congr 1; funext k; cases k <;> simp
    obtain ⟨hrest⟩ := ih acc' { m with tmp := t, uN := List.replicate acc' true, tmp2 := [] } rfl rfl rfl
    have hacc_le : ∀ (cs : List Bool) (a : ℕ), a ≤ fromBitsRev a cs := by
      intro cs
      induction cs with
      | nil => intro a; exact le_rfl
      | cons c cs ihc =>
        intro a
        have h1 : a ≤ 2 * a + if c then 1 else 0 := by omega
        exact le_trans h1 (ihc _)
    have htot := evalsTrans (evalsStep machine.step hstep) (evalsTrans hd1' (evalsTrans hd2' hrest))
    refine ⟨evalsCast (evalsMono htot ?_) ?_⟩
    · simp only [fromBitsRev, List.length_cons]
      have hmul : (t.length + 1 + 1) * (3 * fromBitsRev acc' t + 4) =
          (t.length + 1) * (3 * fromBitsRev acc' t + 4) + (3 * fromBitsRev acc' t + 4) := by ring
      have hacc1 : acc ≤ acc' := by dsimp [acc']; omega
      have hacc2 : acc' ≤ fromBitsRev acc' t := hacc_le t acc'
      change 1 + (acc + 1 + (acc' + 1 + (t.length + 1) * (3 * fromBitsRev acc' t + 4))) ≤
        (t.length + 1 + 1) * (3 * fromBitsRev acc' t + 4)
      omega
    · congr 1; funext k; cases k <;> simp [fromBitsRev, acc', htmp2]

lemma evals_mkN_loop (gIdx : Bool) :
    ∀ (k : ℕ) (m : Mem), m.uN = List.replicate k true →
      Nonempty (EvalsToInTime machine.step (cfg (.mkN gIdx) m.toStk)
        (some (cfg (.mkNRest gIdx)
          { m with uN := [], tmp2 := List.replicate k true ++ m.tmp2,
                   tmp := List.replicate (64 * k + 126) true ++ m.tmp }.toStk))
        (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hstep : machine.step (cfg (.mkN gIdx) m.toStk) =
        some (cfg (.mkNRest gIdx) { m with uN := [], tmp := List.replicate 126 true ++ m.tmp }.toStk) := by
      rw [step_cfg]
      simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_zero,
        List.head?_nil, Option.isSome_none, id_eq, cond_false, stepAux_pushTrues, update_tmp]
      rfl
    exact ⟨evalsStep machine.step hstep⟩
  | succ k ih =>
    intro m hm
    let m' : Mem := { m with uN := List.replicate k true, tmp2 := true :: m.tmp2,
                             tmp := List.replicate 64 true ++ m.tmp }
    have hstep : machine.step (cfg (.mkN gIdx) m.toStk) = some (cfg (.mkN gIdx) m'.toStk) := by
      rw [step_cfg]
      simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_succ,
        List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons, update_uN, update_tmp2,
        stepAux_pushTrues, update_tmp]
      rfl
    obtain ⟨hrest⟩ := ih m' rfl
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext t; cases t <;> try rfl
    · simp only [Mem.toStk, m', ← List.append_assoc, List.replicate_append_replicate]
      have h64 : 64 * k + 126 + 64 = 64 * (k + 1) + 126 := by omega
      rw [h64]
    · simp only [Mem.toStk, m', List.replicate_succ', List.append_assoc]; rfl

lemma evals_mkN (gIdx : Bool) (n : ℕ) (m : Mem) (huN : m.uN = List.replicate n true)
    (htmp : m.tmp = []) (htmp2 : m.tmp2 = []) :
    Nonempty (EvalsToInTime machine.step (cfg (.mkN gIdx) m.toStk)
      (some (cfg (.encNCheck gIdx)
        { m with uN := List.replicate n true, tmp := List.replicate (fullSize n) true, tmp2 := [] }.toStk))
      (2 * n + 2)) := by
  obtain ⟨h1⟩ := evals_mkN_loop gIdx n m huN
  obtain ⟨h2⟩ := evals_moveLoop (self := .mkNRest gIdx) (next := .encNCheck gIdx)
    (kSrc := .tmp2) (kDst := .uN) (by decide) rfl (List.replicate n true)
    { m with uN := [], tmp2 := List.replicate n true ++ m.tmp2,
             tmp := List.replicate (64 * n + 126) true ++ m.tmp }.toStk (by simp [htmp2])
  refine ⟨evalsCast (evalsMono (evalsTrans h1 h2) (by simp; omega)) ?_⟩
  congr 1; funext t; cases t <;> simp [htmp, htmp2, fullSize]

lemma evals_encNDiv (gIdx : Bool) :
    ∀ (k : ℕ) (m : Mem), m.tmp = List.replicate k true →
      Nonempty (EvalsToInTime machine.step (cfg (.encNDiv gIdx) m.toStk)
        (some (cfg (.encNRest gIdx)
          { m with tmp := [], tmp2 := List.replicate (k / 2) true ++ m.tmp2,
                   outRev := (emitBits (!gIdx) [true, decide (k % 2 = 1)]).reverse ++ m.outRev }.toStk))
        (k / 2 + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · intro m hm
      have hstep : machine.step (cfg (.encNDiv gIdx) m.toStk) =
          some (cfg (.encNRest gIdx)
            { m with tmp := [],
                     outRev := (emitBits (!gIdx) [false]).reverse ++ ((emitBits (!gIdx) [true]).reverse ++ m.outRev) }.toStk) := by
        rw [step_cfg]
        simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_zero,
          List.head?_nil, Option.isSome_none, cond_false,
          stepAux_pushOut, update_outRev]
        rfl
      refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
      congr 1; funext t; cases t <;> try simp [hm]
      simp only [Mem.toStk, ← List.append_assoc, ← List.reverse_append, ← emitBits_append]; rfl
    · intro m hm
      have hstep : machine.step (cfg (.encNDiv gIdx) m.toStk) =
          some (cfg (.encNRest gIdx)
            { m with tmp := [],
                     outRev := (emitBits (!gIdx) [true]).reverse ++ ((emitBits (!gIdx) [true]).reverse ++ m.outRev) }.toStk) := by
        rw [step_cfg]
        simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_one,
          List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons, update_tmp,
          List.head?_nil, Option.isSome_none, Bool.false_eq_true,
          stepAux_pushOut, update_outRev]
        rfl
      refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
      congr 1; funext t; cases t <;> try simp [hm]
      simp only [Mem.toStk, ← List.append_assoc, ← List.reverse_append, ← emitBits_append]; rfl
    · intro m hm
      let m' : Mem := { m with tmp := List.replicate k true, tmp2 := true :: m.tmp2 }
      have hstep : machine.step (cfg (.encNDiv gIdx) m.toStk) =
          some (cfg (.encNDiv gIdx) m'.toStk) := by
        rw [step_cfg]
        simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_succ,
          List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons, update_tmp, update_tmp2]
        rfl
      obtain ⟨hrest⟩ := ih k (by omega) m' rfl
      refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
      congr 1; funext t; cases t <;> try rfl
      · simp only [Mem.toStk]
        have h1 : (k + 2) / 2 = k / 2 + 1 := by omega
        rw [h1, List.replicate_succ', List.append_assoc]; rfl
      · simp only [Mem.toStk]
        have h2 : (k + 2) % 2 = k % 2 := by omega
        rw [h2]

lemma evals_encN (gIdx : Bool) :
    ∀ (k : ℕ) (m : Mem), m.tmp = List.replicate k true → m.tmp2 = [] →
      Nonempty (EvalsToInTime machine.step (cfg (.encNCheck gIdx) m.toStk)
        (some (cfg (.blkInit gIdx ⟨0, by omega⟩)
          { m with tmp := [], tmp2 := [],
                   outRev := (emitBits (!gIdx) (delimit (Computability.encodeNat k))).reverse ++ m.outRev }.toStk))
        (6 * k + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro m htmp htmp2
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hstep : machine.step (cfg (.encNCheck gIdx) m.toStk) =
          some (cfg (.blkInit gIdx ⟨0, by omega⟩)
            { m with outRev := (emitBits (!gIdx) [false]).reverse ++ m.outRev }.toStk) := by
        rw [step_cfg]
        simp only [program, more, jump, TM2.stepAux, Mem.toStk, htmp, List.replicate_zero,
          List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, stepAux_pushOut, update_outRev]
        rfl
      refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
      congr 1; funext t; cases t <;> simp [htmp, htmp2, encodeNat_zero, delimit]
    · have h1 : machine.step (cfg (.encNCheck gIdx) m.toStk) = some (cfg (.encNDiv gIdx) m.toStk) := by
        rw [step_cfg]
        have hne : (List.replicate k true).head?.isSome = true := by
          cases k with | zero => omega | succ k => simp
        simp [program, more, jump, TM2.stepAux, htmp, hne]; rfl
      obtain ⟨h2⟩ := evals_encNDiv gIdx k m htmp
      let m2 : Mem := { m with tmp := [], tmp2 := List.replicate (k / 2) true ++ m.tmp2,
                               outRev := (emitBits (!gIdx) [true, decide (k % 2 = 1)]).reverse ++ m.outRev }
      obtain ⟨h3⟩ := evals_moveLoop (self := .encNRest gIdx) (next := .encNCheck gIdx)
        (kSrc := .tmp2) (kDst := .tmp) (by decide) rfl (List.replicate (k / 2) true) m2.toStk
        (by simp [m2, htmp2])
      let m3 : Mem := { m with tmp := List.replicate (k / 2) true, tmp2 := [],
                               outRev := (emitBits (!gIdx) [true, decide (k % 2 = 1)]).reverse ++ m.outRev }
      have h3' : EvalsToInTime machine.step (cfg (.encNRest gIdx) m2.toStk)
          (some (cfg (.encNCheck gIdx) m3.toStk)) (k / 2 + 1) := by
        refine evalsCast (evalsMono h3 (by simp)) ?_
        congr 1; funext t; cases t <;> simp [m2, m3, htmp2]
      obtain ⟨h4⟩ := ih (k / 2) (Nat.div_lt_self hk (by omega)) m3 rfl rfl
      refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step h1) (evalsTrans h2 (evalsTrans h3' h4))) (by omega)) ?_⟩
      congr 1; funext t; cases t <;> try rfl
      simp only [Mem.toStk, m3, ← List.append_assoc, ← List.reverse_append, ← emitBits_append]
      rw [encodeNat_pos hk, delimit]; rfl

lemma evals_seg_lin_loop (gIdx : Bool) (b : Fin 10) (k : Fin 8) (a c : ℕ) (bit : Bool)
    (hseg : (blkSegs b)[k.val]? = some (.lin a c bit)) :
    ∀ (t : ℕ) (m : Mem), m.uN = List.replicate t true →
      Nonempty (EvalsToInTime machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk)
        (some (cfg (.segStep gIdx b k ⟨1, by omega⟩)
          { m with uN := [], tmp := List.replicate t true ++ m.tmp,
                   outRev := (emitBits (!gIdx) (List.replicate (a * t + c) bit)).reverse ++ m.outRev }.toStk))
        (t + 1)) := by
  intro t
  induction t with
  | zero =>
    intro m hm
    have hstep : machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk) =
        some (cfg (.segStep gIdx b k ⟨1, by omega⟩)
          { m with outRev := (emitBits (!gIdx) (List.replicate c bit)).reverse ++ m.outRev }.toStk) := by
      rw [step_cfg]
      simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hm,
        List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, stepAux_pushRep, update_outRev]
      rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext tp; cases tp <;> simp [hm]
  | succ t ih =>
    intro m hm
    let m' : Mem := { m with uN := List.replicate t true, tmp := true :: m.tmp,
                             outRev := (emitBits (!gIdx) (List.replicate a bit)).reverse ++ m.outRev }
    have hstep : machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk) =
        some (cfg (.segStep gIdx b k ⟨0, by omega⟩) m'.toStk) := by
      rw [step_cfg]
      simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hm,
        List.replicate_succ, List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons,
        update_uN, update_tmp, stepAux_pushRep, update_outRev]
      rfl
    obtain ⟨hrest⟩ := ih m' rfl
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext tp; cases tp <;> try rfl
    · simp only [Mem.toStk, m', List.replicate_succ', List.append_assoc]; rfl
    · simp only [Mem.toStk, m', ← List.append_assoc, ← List.reverse_append, ← emitBits_append,
        List.replicate_append_replicate]
      have hmul : a + (a * t + c) = a * (t + 1) + c := by ring
      rw [hmul]

lemma evals_seg_diag_loop (gIdx : Bool) (b : Fin 10) (k : Fin 8) (isAft : Bool)
    (hseg : (blkSegs b)[k.val]? = some .diag) :
    ∀ (t : ℕ) (m : Mem), (if isAft then m.iAft else m.iBef) = List.replicate t true →
      Nonempty (EvalsToInTime machine.step
        (cfg (.segStep gIdx b k (if isAft then ⟨2, by omega⟩ else ⟨0, by omega⟩)) m.toStk)
        (some (cfg (.segStep gIdx b k (if isAft then ⟨3, by omega⟩ else ⟨1, by omega⟩))
          (if isAft then
            { m with iAft := [], tmp := List.replicate t true ++ m.tmp,
                     outRev := (emitBits (!gIdx) (List.replicate t true)).reverse ++ m.outRev }
           else
            { m with iBef := [], tmp := List.replicate t true ++ m.tmp,
                     outRev := (emitBits (!gIdx) (List.replicate t true ++ [false])).reverse ++ m.outRev }).toStk))
        (t + 1)) := by
  intro t
  induction t with
  | zero =>
    intro m hm
    cases isAft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
      have hstep : machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk) =
          some (cfg (.segStep gIdx b k ⟨1, by omega⟩)
            { m with outRev := (emitBits (!gIdx) [false]).reverse ++ m.outRev }.toStk) := by
        rw [step_cfg]
        simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hm,
          List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte, stepAux_pushOut, update_outRev]
        rfl
      refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
      congr 1; funext tp; cases tp <;> simp [hm]
    · simp only [↓reduceIte] at hm ⊢
      have hstep : machine.step (cfg (.segStep gIdx b k ⟨2, by omega⟩) m.toStk) =
          some (cfg (.segStep gIdx b k ⟨3, by omega⟩) m.toStk) := by
        rw [step_cfg]
        simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hm,
          List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rfl
      refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
      congr 1; funext tp; cases tp <;> simp [hm, emitBits_nil]
  | succ t ih =>
    intro m hm
    cases isAft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
      let m' : Mem := { m with iBef := List.replicate t true, tmp := true :: m.tmp,
                               outRev := (emitBits (!gIdx) [true]).reverse ++ m.outRev }
      have hstep : machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk) =
          some (cfg (.segStep gIdx b k ⟨0, by omega⟩) m'.toStk) := by
        rw [step_cfg]
        simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hm,
          List.replicate_succ, List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons,
          update_iBef, update_tmp, stepAux_pushOut, update_outRev]
        rfl
      obtain ⟨hrest⟩ := ih m' rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at hrest
      refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
      congr 1; funext tp; cases tp <;> try rfl
      · simp only [Mem.toStk, m', List.replicate_succ', List.append_assoc]; rfl
      · simp only [Mem.toStk, m', ← List.append_assoc, ← List.reverse_append, ← emitBits_append,
          List.replicate_succ, List.cons_append, List.nil_append]
    · simp only [↓reduceIte] at hm ⊢
      let m' : Mem := { m with iAft := List.replicate t true, tmp := true :: m.tmp,
                               outRev := (emitBits (!gIdx) [true]).reverse ++ m.outRev }
      have hstep : machine.step (cfg (.segStep gIdx b k ⟨2, by omega⟩) m.toStk) =
          some (cfg (.segStep gIdx b k ⟨2, by omega⟩) m'.toStk) := by
        rw [step_cfg]
        simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hm,
          List.replicate_succ, List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons,
          update_iAft, update_tmp, stepAux_pushOut, update_outRev]
        rfl
      obtain ⟨hrest⟩ := ih m' rfl
      simp only [↓reduceIte] at hrest
      refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
      congr 1; funext tp; cases tp <;> try rfl
      · simp only [Mem.toStk, m', List.replicate_succ', List.append_assoc]; rfl
      · simp only [Mem.toStk, m', ← List.append_assoc, ← List.reverse_append, ← emitBits_append,
          List.replicate_succ, List.cons_append, List.nil_append]

lemma evals_seg_matRaw_loop (gIdx : Bool) (b : Fin 10) (k : Fin 8)
    (hseg : (blkSegs b)[k.val]? = some .matRaw) :
    ∀ (xs : List Bool) (m : Mem), m.rowFwd = xs →
      Nonempty (EvalsToInTime machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk)
        (some (cfg (.segStep gIdx b k ⟨1, by omega⟩)
          { m with rowFwd := [], rowTmp := xs.reverse ++ m.rowTmp,
                   outRev := (emitBits (!gIdx) xs).reverse ++ m.outRev }.toStk))
        (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro m hm
    have hstep : machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk) =
        some (cfg (.segStep gIdx b k ⟨1, by omega⟩) m.toStk) := by
      rw [step_cfg]
      simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hm,
        List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext tp; cases tp <;> simp [hm, emitBits_nil]
  | cons x t ih =>
    intro m hm
    let m' : Mem := { m with rowFwd := t, rowTmp := x :: m.rowTmp,
                             outRev := (emitBits (!gIdx) [x]).reverse ++ m.outRev }
    have hstep : machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk) =
        some (cfg (.segStep gIdx b k ⟨0, by omega⟩) m'.toStk) := by
      rw [step_cfg]
      simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hm,
        List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons, Option.getD_some,
        id_eq, update_rowFwd, update_rowTmp, stepAux_pushOut, update_outRev]
      rfl
    obtain ⟨hrest⟩ := ih m' rfl
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext tp; cases tp <;> try rfl
    · simp only [Mem.toStk, m', List.reverse_cons, List.append_assoc]; rfl
    · simp only [Mem.toStk, m', ← List.append_assoc, ← List.reverse_append, ← emitBits_append,
        List.cons_append, List.nil_append]

lemma evals_seg_matNeg_loop (gIdx : Bool) (b : Fin 10) (k : Fin 8) (isAft : Bool)
    (hseg : (blkSegs b)[k.val]? = some .matNeg) :
    ∀ (xs rest : List Bool) (m : Mem),
      (if isAft then m.iAft else m.iBef) = List.replicate xs.length true →
      m.rowFwd = xs ++ rest →
      Nonempty (EvalsToInTime machine.step
        (cfg (.segStep gIdx b k (if isAft then ⟨2, by omega⟩ else ⟨0, by omega⟩)) m.toStk)
        (some (cfg (.segStep gIdx b k (if isAft then ⟨3, by omega⟩ else ⟨1, by omega⟩))
          (if isAft then
            { m with iAft := [], tmp := List.replicate xs.length true ++ m.tmp,
                     rowFwd := rest, rowTmp := xs.reverse ++ m.rowTmp,
                     outRev := (emitBits (!gIdx) (xs.map (!·))).reverse ++ m.outRev }
           else
            { m with iBef := [], tmp := List.replicate xs.length true ++ m.tmp,
                     rowFwd := rest, rowTmp := xs.reverse ++ m.rowTmp,
                     outRev := (emitBits (!gIdx) (xs.map (!·))).reverse ++ m.outRev }).toStk))
        (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro rest m hcnt hrow
    cases isAft
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, List.replicate_zero,
        List.nil_append, List.reverse_nil, List.map_nil, emitBits_nil] at hcnt hrow ⊢
      have hstep : machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk) =
          some (cfg (.segStep gIdx b k ⟨1, by omega⟩) m.toStk) := by
        rw [step_cfg]
        simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hcnt,
          List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rfl
      refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
      congr 1; funext tp; cases tp <;> simp [hcnt, hrow]
    · simp only [↓reduceIte, List.length_nil, List.replicate_zero,
        List.nil_append, List.reverse_nil, List.map_nil, emitBits_nil] at hcnt hrow ⊢
      have hstep : machine.step (cfg (.segStep gIdx b k ⟨2, by omega⟩) m.toStk) =
          some (cfg (.segStep gIdx b k ⟨3, by omega⟩) m.toStk) := by
        rw [step_cfg]
        simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hcnt,
          List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rfl
      refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
      congr 1; funext tp; cases tp <;> simp [hcnt, hrow]
  | cons x t ih =>
    intro rest m hcnt hrow
    cases isAft
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.replicate_succ,
        List.cons_append] at hcnt hrow ⊢
      let m' : Mem := { m with iBef := List.replicate t.length true, tmp := true :: m.tmp,
                               rowFwd := t ++ rest, rowTmp := x :: m.rowTmp,
                               outRev := (emitBits (!gIdx) [!x]).reverse ++ m.outRev }
      have hstep : machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk) =
          some (cfg (.segStep gIdx b k ⟨0, by omega⟩) m'.toStk) := by
        rw [step_cfg]
        simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hcnt, hrow,
          List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons, Option.getD_some,
          id_eq, update_iBef, update_tmp, update_rowFwd, update_rowTmp, stepAux_pushOut, update_outRev]
        rfl
      obtain ⟨hrest⟩ := ih rest m' rfl rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at hrest
      refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
      congr 1; funext tp; cases tp <;> try rfl
      · simp only [Mem.toStk, m', List.reverse_cons, List.append_assoc]; rfl
      · simp only [Mem.toStk, m']
        rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ', List.replicate_succ, List.cons_append]
      · simp only [Mem.toStk, m', ← List.append_assoc, ← List.reverse_append, ← emitBits_append,
          List.map_cons, List.cons_append, List.nil_append]
    · simp only [↓reduceIte, List.length_cons, List.replicate_succ, List.cons_append] at hcnt hrow ⊢
      let m' : Mem := { m with iAft := List.replicate t.length true, tmp := true :: m.tmp,
                               rowFwd := t ++ rest, rowTmp := x :: m.rowTmp,
                               outRev := (emitBits (!gIdx) [!x]).reverse ++ m.outRev }
      have hstep : machine.step (cfg (.segStep gIdx b k ⟨2, by omega⟩) m.toStk) =
          some (cfg (.segStep gIdx b k ⟨2, by omega⟩) m'.toStk) := by
        rw [step_cfg]
        simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hcnt, hrow,
          List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons, Option.getD_some,
          id_eq, update_iAft, update_tmp, update_rowFwd, update_rowTmp, stepAux_pushOut, update_outRev]
        rfl
      obtain ⟨hrest⟩ := ih rest m' rfl rfl
      simp only [↓reduceIte] at hrest
      refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
      congr 1; funext tp; cases tp <;> try rfl
      · simp only [Mem.toStk, m', List.reverse_cons, List.append_assoc]; rfl
      · simp only [Mem.toStk, m']
        rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ', List.replicate_succ, List.cons_append]
      · simp only [Mem.toStk, m', ← List.append_assoc, ← List.reverse_append, ← emitBits_append,
          List.map_cons, List.cons_append, List.nil_append]

lemma evals_seg_matNeg_mid (gIdx : Bool) (b : Fin 10) (k : Fin 8)
    (hseg : (blkSegs b)[k.val]? = some .matNeg) :
    ∀ (t : ℕ) (mid : Bool) (rest : List Bool) (m : Mem),
      m.tmp = List.replicate t true → m.rowFwd = mid :: rest →
      Nonempty (EvalsToInTime machine.step (cfg (.segStep gIdx b k ⟨1, by omega⟩) m.toStk)
        (some (cfg (.segStep gIdx b k ⟨2, by omega⟩)
          { m with tmp := [], iBef := List.replicate t true ++ m.iBef,
                   rowFwd := rest, rowTmp := mid :: m.rowTmp,
                   outRev := (emitBits (!gIdx) [false]).reverse ++ m.outRev }.toStk))
        (t + 1)) := by
  intro t
  induction t with
  | zero =>
    intro mid rest m htmp hrow
    have hstep : machine.step (cfg (.segStep gIdx b k ⟨1, by omega⟩) m.toStk) =
        some (cfg (.segStep gIdx b k ⟨2, by omega⟩)
          { m with rowFwd := rest, rowTmp := mid :: m.rowTmp,
                   outRev := (emitBits (!gIdx) [false]).reverse ++ m.outRev }.toStk) := by
      rw [step_cfg]
      simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, htmp, hrow,
        List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, id_eq, update_rowFwd, update_rowTmp,
        stepAux_pushOut, update_outRev]
      rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext tp; cases tp <;> simp [htmp]
  | succ t ih =>
    intro mid rest m htmp hrow
    have hstep : machine.step (cfg (.segStep gIdx b k ⟨1, by omega⟩) m.toStk) =
        some (cfg (.segStep gIdx b k ⟨1, by omega⟩)
          { m with tmp := List.replicate t true, iBef := true :: m.iBef }.toStk) := by
      rw [step_cfg]
      simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, htmp,
        List.replicate_succ, List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons,
        Option.getD_some, id_eq, update_tmp, update_iBef]
      rfl
    obtain ⟨hrest⟩ := ih mid rest { m with tmp := List.replicate t true, iBef := true :: m.iBef } rfl hrow
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext tp; cases tp <;> try rfl
    simp only [Mem.toStk, List.replicate_succ', List.append_assoc]; rfl

lemma evals_seg (gIdx : Bool) (b : Fin 10) (k : Fin 8) (n i aft : ℕ) (row : List Bool) (m : Mem)
    (huN : m.uN = List.replicate n true)
    (hiBef : m.iBef = List.replicate i true)
    (hiAft : m.iAft = List.replicate aft true)
    (hrowFwd : m.rowFwd = row)
    (hrowTmp : m.rowTmp = [])
    (htmp : m.tmp = [])
    (hrowLen : (blkSegs b)[k.val]? = some .matNeg → row.length = i + 1 + aft) :
    Nonempty (EvalsToInTime machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk)
      (some (cfg (match (blkSegs b)[k.val]? with | none => .rowEnd gIdx b | some _ => nextSeg gIdx b k)
        { m with outRev := (match (blkSegs b)[k.val]? with
          | none => m.outRev
          | some s => (emitBits (!gIdx) (evalSeg n i aft row s)).reverse ++ m.outRev) }.toStk))
      (2 * n + 2 * i + 2 * aft + 2 * row.length + 10)) := by
  cases hseg : (blkSegs b)[k.val]? with
  | none =>
    have hstep : machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk) =
        some (cfg (.rowEnd gIdx b) m.toStk) := by
      rw [step_cfg]; simp [program, segProgram, hseg, jump, TM2.stepAux]; rfl
    exact ⟨evalsMono (evalsStep machine.step hstep) (by omega)⟩
  | some s =>
    cases s with
    | lin a c bit =>
      obtain ⟨h1⟩ := evals_seg_lin_loop gIdx b k a c bit hseg n m huN
      obtain ⟨h2⟩ := evals_moveLoop (self := .segStep gIdx b k ⟨1, by omega⟩) (next := nextSeg gIdx b k)
        (kSrc := .tmp) (kDst := .uN) (by decide) (by simp [program, segProgram, hseg])
        (List.replicate n true)
        { m with uN := [], tmp := List.replicate n true ++ m.tmp,
                 outRev := (emitBits (!gIdx) (List.replicate (a * n + c) bit)).reverse ++ m.outRev }.toStk
        (by simp [htmp])
      refine ⟨evalsCast (evalsMono (evalsTrans h1 h2) (by simp; omega)) ?_⟩
      congr 1; funext tp; cases tp <;> simp [evalSeg, huN, htmp]
    | diag =>
      obtain ⟨h1⟩ := evals_seg_diag_loop gIdx b k false hseg i m hiBef
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨h2⟩ := evals_moveLoop (self := .segStep gIdx b k ⟨1, by omega⟩)
        (next := .segStep gIdx b k ⟨2, by omega⟩) (kSrc := .tmp) (kDst := .iBef)
        (by decide) (by simp [program, segProgram, hseg]) (List.replicate i true)
        { m with iBef := [], tmp := List.replicate i true ++ m.tmp,
                 outRev := (emitBits (!gIdx) (List.replicate i true ++ [false])).reverse ++ m.outRev }.toStk
        (by simp [htmp])
      have h2' : EvalsToInTime machine.step
          (cfg (.segStep gIdx b k ⟨1, by omega⟩)
            { m with iBef := [], tmp := List.replicate i true ++ m.tmp,
                     outRev := (emitBits (!gIdx) (List.replicate i true ++ [false])).reverse ++ m.outRev }.toStk)
          (some (cfg (.segStep gIdx b k ⟨2, by omega⟩)
            { m with iBef := List.replicate i true, tmp := [],
                     outRev := (emitBits (!gIdx) (List.replicate i true ++ [false])).reverse ++ m.outRev }.toStk))
          (i + 1) := by
        refine evalsCast (evalsMono h2 (by simp)) ?_
        congr 1; funext tp; cases tp <;> simp [htmp]
      obtain ⟨h3⟩ := evals_seg_diag_loop gIdx b k true hseg aft
        { m with iBef := List.replicate i true, tmp := [],
                 outRev := (emitBits (!gIdx) (List.replicate i true ++ [false])).reverse ++ m.outRev } hiAft
      simp only [↓reduceIte] at h3
      obtain ⟨h4⟩ := evals_moveLoop (self := .segStep gIdx b k ⟨3, by omega⟩) (next := nextSeg gIdx b k)
        (kSrc := .tmp) (kDst := .iAft) (by decide) (by simp [program, segProgram, hseg])
        (List.replicate aft true)
        { m with iBef := List.replicate i true, iAft := [], tmp := List.replicate aft true ++ [],
                 outRev := (emitBits (!gIdx) (List.replicate aft true)).reverse ++
                   ((emitBits (!gIdx) (List.replicate i true ++ [false])).reverse ++ m.outRev) }.toStk
        (by simp)
      refine ⟨evalsCast (evalsMono (evalsTrans h1 (evalsTrans h2' (evalsTrans h3 h4))) (by simp; omega)) ?_⟩
      congr 1; funext tp; cases tp <;> try simp [hiBef, hiAft, htmp]
      simp only [Mem.toStk, evalSeg, ← List.append_assoc, ← List.reverse_append, ← emitBits_append]
    | matRaw =>
      obtain ⟨h1⟩ := evals_seg_matRaw_loop gIdx b k hseg row m hrowFwd
      obtain ⟨h2⟩ := evals_moveLoop (self := .segStep gIdx b k ⟨1, by omega⟩) (next := nextSeg gIdx b k)
        (kSrc := .rowTmp) (kDst := .rowFwd) (by decide) (by simp [program, segProgram, hseg])
        row.reverse
        { m with rowFwd := [], rowTmp := row.reverse ++ m.rowTmp,
                 outRev := (emitBits (!gIdx) row).reverse ++ m.outRev }.toStk
        (by simp [hrowTmp])
      refine ⟨evalsCast (evalsMono (evalsTrans h1 h2) (by simp; omega)) ?_⟩
      congr 1; funext tp; cases tp <;> simp [evalSeg, hrowFwd, hrowTmp]
    | matNeg =>
      have hlen := hrowLen hseg
      have hiLt : i < row.length := by omega
      let mid : Bool := row[i]'hiLt
      have hsplit : row = row.take i ++ (mid :: row.drop (i + 1)) := by
        have h1 := List.take_append_drop i row
        have h2 : row.drop i = mid :: row.drop (i + 1) := List.drop_eq_getElem_cons hiLt
        rw [h2] at h1; exact h1.symm
      have htakeLen : (row.take i).length = i := by simp; omega
      have hdropLen : (row.drop (i + 1)).length = aft := by simp; omega
      obtain ⟨h1⟩ := evals_seg_matNeg_loop gIdx b k false hseg (row.take i) (mid :: row.drop (i + 1)) m
        (by simp [hiBef, htakeLen]) (by rw [hrowFwd, ← hsplit])
      simp only [Bool.false_eq_true, ↓reduceIte, htakeLen] at h1
      obtain ⟨h2⟩ := evals_seg_matNeg_mid gIdx b k hseg i mid (row.drop (i + 1))
        { m with iBef := [], tmp := List.replicate i true ++ m.tmp,
                 rowFwd := mid :: row.drop (i + 1), rowTmp := (row.take i).reverse ++ m.rowTmp,
                 outRev := (emitBits (!gIdx) ((row.take i).map (!·))).reverse ++ m.outRev }
        (by simp [htmp]) rfl
      obtain ⟨h3⟩ := evals_seg_matNeg_loop gIdx b k true hseg (row.drop (i + 1)) []
        { m with iBef := List.replicate i true ++ [], tmp := [],
                 rowFwd := row.drop (i + 1), rowTmp := mid :: ((row.take i).reverse ++ m.rowTmp),
                 outRev := (emitBits (!gIdx) [false]).reverse ++
                   ((emitBits (!gIdx) ((row.take i).map (!·))).reverse ++ m.outRev) }
        (by simp [hiAft, hdropLen]) (by simp)
      simp only [↓reduceIte, hdropLen] at h3
      obtain ⟨h4⟩ := evals_moveLoop (self := .segStep gIdx b k ⟨3, by omega⟩)
        (next := .segStep gIdx b k ⟨4, by omega⟩) (kSrc := .tmp) (kDst := .iAft)
        (by decide) (by simp [program, segProgram, hseg]) (List.replicate aft true)
        { m with iBef := List.replicate i true ++ [], iAft := [], tmp := List.replicate aft true ++ [],
                 rowFwd := [], rowTmp := (row.drop (i + 1)).reverse ++ (mid :: ((row.take i).reverse ++ m.rowTmp)),
                 outRev := (emitBits (!gIdx) ((row.drop (i + 1)).map (!·))).reverse ++
                   ((emitBits (!gIdx) [false]).reverse ++
                     ((emitBits (!gIdx) ((row.take i).map (!·))).reverse ++ m.outRev)) }.toStk
        (by simp)
      have hrowRev : (row.drop (i + 1)).reverse ++ (mid :: ((row.take i).reverse ++ m.rowTmp)) = row.reverse := by
        rw [hrowTmp, List.append_nil]
        conv_rhs => rw [hsplit]
        simp [List.reverse_append, List.append_assoc]
      have h4' : EvalsToInTime machine.step
          (cfg (.segStep gIdx b k ⟨3, by omega⟩)
            { m with iBef := List.replicate i true ++ [], iAft := [], tmp := List.replicate aft true ++ [],
                     rowFwd := [], rowTmp := (row.drop (i + 1)).reverse ++ (mid :: ((row.take i).reverse ++ m.rowTmp)),
                     outRev := (emitBits (!gIdx) ((row.drop (i + 1)).map (!·))).reverse ++
                       ((emitBits (!gIdx) [false]).reverse ++
                         ((emitBits (!gIdx) ((row.take i).map (!·))).reverse ++ m.outRev)) }.toStk)
          (some (cfg (.segStep gIdx b k ⟨4, by omega⟩)
            { m with iBef := List.replicate i true, iAft := List.replicate aft true, tmp := [],
                     rowFwd := [], rowTmp := row.reverse,
                     outRev := (emitBits (!gIdx) (evalSeg n i aft row .matNeg)).reverse ++ m.outRev }.toStk))
          (aft + 1) := by
        refine evalsCast (evalsMono h4 (by simp)) ?_
        congr 1; funext tp; cases tp <;> try (simp [hrowRev]; done)
        simp only [Mem.toStk, Function.update_apply, reduceCtorEq, ↓reduceIte, evalSeg]
        simp only [← List.append_assoc, ← List.reverse_append, ← emitBits_append]
      obtain ⟨h5⟩ := evals_moveLoop (self := .segStep gIdx b k ⟨4, by omega⟩) (next := nextSeg gIdx b k)
        (kSrc := .rowTmp) (kDst := .rowFwd) (by decide) (by simp [program, segProgram, hseg])
        row.reverse
        { m with iBef := List.replicate i true, iAft := List.replicate aft true, tmp := [],
                 rowFwd := [], rowTmp := row.reverse,
                 outRev := (emitBits (!gIdx) (evalSeg n i aft row .matNeg)).reverse ++ m.outRev }.toStk rfl
      refine ⟨evalsCast (evalsMono (evalsTrans h1 (evalsTrans h2 (evalsTrans h3 (evalsTrans h4' h5))))
        (by simp [htakeLen, hdropLen]; omega)) ?_⟩
      congr 1; funext tp; cases tp <;> simp [hiBef, hiAft, hrowFwd, hrowTmp, htmp]

lemma evals_segs (gIdx : Bool) (b : Fin 10) (n i aft : ℕ) (row : List Bool) :
    ∀ (k : ℕ) (hk : k < 8) (m : Mem),
      m.uN = List.replicate n true →
      m.iBef = List.replicate i true →
      m.iAft = List.replicate aft true →
      m.rowFwd = row →
      m.rowTmp = [] →
      m.tmp = [] →
      (b.val = 0 ∨ b.val = 5 → row.length = i + 1 + aft) →
      Nonempty (EvalsToInTime machine.step (cfg (.segStep gIdx b ⟨k, hk⟩ ⟨0, by omega⟩) m.toStk)
        (some (cfg (.rowEnd gIdx b)
          { m with outRev := (emitBits (!gIdx) (evalSegs n i aft row ((blkSegs b).drop k))).reverse ++ m.outRev }.toStk))
        ((8 - k) * (2 * n + 2 * i + 2 * aft + 2 * row.length + 10))) := by
  intro k hk
  induction hrem : 8 - k generalizing k with
  | zero => omega
  | succ r ih =>
    intro m huN hiBef hiAft hrowFwd hrowTmp htmp hrowLen
    have hmatNeg : (blkSegs b)[k]? = some .matNeg → row.length = i + 1 + aft := by
      intro hseg
      have hb : b.val = 0 ∨ b.val = 5 := by
        fin_cases b <;> simp [blkSegs] at hseg ⊢
        all_goals (exfalso; rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp at hseg)
      exact hrowLen hb
    obtain ⟨h1⟩ := evals_seg gIdx b ⟨k, hk⟩ n i aft row m huN hiBef hiAft hrowFwd hrowTmp htmp hmatNeg
    cases hseg : (blkSegs b)[k]? with
    | none =>
      rw [hseg] at h1
      have hge : (blkSegs b).length ≤ k := by
        by_contra hlt; push_neg at hlt; simp [List.getElem?_eq_getElem hlt] at hseg
      have hdrop : (blkSegs b).drop k = [] := List.drop_eq_nil_of_le hge
      refine ⟨evalsCast (evalsMono h1 (by rw [Nat.succ_mul r]; omega)) ?_⟩
      congr 1; funext tp; cases tp <;> simp [hdrop, evalSegs, emitBits_nil]
    | some s =>
      rw [hseg] at h1
      have hlt : k < (blkSegs b).length := by
        by_contra hge; push_neg at hge; simp [List.getElem?_eq_none hge] at hseg
      have hdrop : (blkSegs b).drop k = s :: (blkSegs b).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons hlt]
        have hget : (blkSegs b)[k]'hlt = s := by simpa [List.getElem?_eq_getElem hlt] using hseg
        rw [hget]
      by_cases hk1 : k + 1 < 8
      · have hnxt : nextSeg gIdx b ⟨k, hk⟩ = .segStep gIdx b ⟨k + 1, hk1⟩ ⟨0, by omega⟩ := by
          simp [nextSeg, hk1]
        rw [hnxt] at h1
        obtain ⟨h2⟩ := ih (k + 1) hk1 (by omega)
          { m with outRev := (emitBits (!gIdx) (evalSeg n i aft row s)).reverse ++ m.outRev }
          huN hiBef hiAft hrowFwd hrowTmp htmp hrowLen
        refine ⟨evalsCast (evalsMono (evalsTrans h1 h2) (by rw [Nat.succ_mul r]; omega)) ?_⟩
        congr 1; funext tp; cases tp <;> try rfl
        simp only [Mem.toStk, hdrop, evalSegs, List.flatMap_cons, emitBits_append,
          List.reverse_append, List.append_assoc]
      · have hnxt : nextSeg gIdx b ⟨k, hk⟩ = .rowEnd gIdx b := by simp [nextSeg, hk1]
        rw [hnxt] at h1
        have hlen8 : (blkSegs b).length ≤ 8 := by fin_cases b <;> decide
        have hdrop2 : (blkSegs b).drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
        refine ⟨evalsCast (evalsMono h1 (by rw [Nat.succ_mul r]; omega)) ?_⟩
        congr 1; funext tp; cases tp <;> try rfl
        simp only [Mem.toStk, hdrop, hdrop2, evalSegs, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]

lemma evals_loadRow_loop (gIdx : Bool) (b : Fin 10) :
    ∀ (xs rest : List Bool) (m : Mem),
      m.uN = List.replicate xs.length true →
      m.toStk (matTape gIdx) = xs ++ rest →
      Nonempty (EvalsToInTime machine.step (cfg (.loadRow gIdx b) m.toStk)
        (some (cfg (.loadRowRest gIdx b)
          (Function.update
            { m with uN := [], tmp := List.replicate xs.length true ++ m.tmp,
                     rowTmp := xs.reverse ++ m.rowTmp, matSave := xs.reverse ++ m.matSave }.toStk
            (matTape gIdx) rest)))
        (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro rest m huN hmat
    have hstep : machine.step (cfg (.loadRow gIdx b) m.toStk) = some (cfg (.loadRowRest gIdx b) m.toStk) := by
      rw [step_cfg]
      simp only [program, more, jump, TM2.stepAux, Mem.toStk, huN, List.length_nil,
        List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext tp
    by_cases ht : tp = matTape gIdx
    · subst ht; simpa [Function.update_self] using hmat
    · cases tp <;> simp [ht, huN]
  | cons x t ih =>
    intro rest m huN hmat
    have hstep : machine.step (cfg (.loadRow gIdx b) m.toStk) =
        some (cfg (.loadRow gIdx b)
          (Function.update
            { m with uN := List.replicate t.length true, tmp := true :: m.tmp,
                     rowTmp := x :: m.rowTmp, matSave := x :: m.matSave }.toStk
            (matTape gIdx) (t ++ rest))) := by
      rw [step_cfg]
      cases gIdx
      · simp only [program, more, jump, TM2.stepAux, Mem.toStk, matTape, huN, List.length_cons,
          List.replicate_succ, List.head?_cons, Option.isSome_some, id_eq, cond_true, List.tail_cons,
          update_uN, update_tmp, update_rowTmp, update_matSave]
        have hmt : m.pA = x :: (t ++ rest) := by simpa [matTape] using hmat
        simp only [hmt, List.head?_cons, List.tail_cons, Option.getD_some, id_eq]
        congr 1; congr 1; funext tp; cases tp <;> simp [Function.update_apply, matTape]
      · simp only [program, more, jump, TM2.stepAux, Mem.toStk, matTape, huN, List.length_cons,
          List.replicate_succ, List.head?_cons, Option.isSome_some, id_eq, cond_true, List.tail_cons,
          update_uN, update_tmp, update_rowTmp, update_matSave]
        have hmt : m.src = x :: (t ++ rest) := by simpa [matTape] using hmat
        simp only [hmt, List.head?_cons, List.tail_cons, Option.getD_some, id_eq]
        congr 1; congr 1; funext tp; cases tp <;> simp [Function.update_apply, matTape]
    let m1 : Mem := if gIdx then
      { m with src := t ++ rest, uN := List.replicate t.length true, tmp := true :: m.tmp,
               rowTmp := x :: m.rowTmp, matSave := x :: m.matSave }
      else
      { m with pA := t ++ rest, uN := List.replicate t.length true, tmp := true :: m.tmp,
               rowTmp := x :: m.rowTmp, matSave := x :: m.matSave }
    have hm1_eq : m1.toStk = Function.update
        { m with uN := List.replicate t.length true, tmp := true :: m.tmp,
                 rowTmp := x :: m.rowTmp, matSave := x :: m.matSave }.toStk
        (matTape gIdx) (t ++ rest) := by
      funext tp; cases gIdx <;> cases tp <;> rfl
    rw [← hm1_eq] at hstep
    obtain ⟨hrest⟩ := ih rest m1 (by cases gIdx <;> rfl) (by cases gIdx <;> rfl)
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext tp
    cases gIdx <;> cases tp <;> simp [m1, matTape, List.replicate_succ', List.reverse_cons, List.append_assoc]

lemma evals_rowEnd (gIdx : Bool) (b : Fin 10) :
    ∀ (xs : List Bool) (m : Mem), m.rowFwd = xs →
      Nonempty (EvalsToInTime machine.step (cfg (.rowEnd gIdx b) m.toStk)
        (some (cfg (.rowStart gIdx b) { m with rowFwd := [], iBef := true :: m.iBef }.toStk))
        (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro m hm
    have hstep : machine.step (cfg (.rowEnd gIdx b) m.toStk) =
        some (cfg (.rowStart gIdx b) { m with iBef := true :: m.iBef }.toStk) := by
      rw [step_cfg]; simp [program, more, jump, TM2.stepAux, hm]; rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext tp; cases tp <;> simp [hm]
  | cons x t ih =>
    intro m hm
    have hstep : machine.step (cfg (.rowEnd gIdx b) m.toStk) =
        some (cfg (.rowEnd gIdx b) { m with rowFwd := t }.toStk) := by
      rw [step_cfg]; simp [program, more, jump, TM2.stepAux, hm]; rfl
    obtain ⟨hrest⟩ := ih { m with rowFwd := t } rfl
    exact ⟨evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by simp; omega)⟩

def nextBlkPhase (gIdx : Bool) (b : Fin 10) : Phase :=
  if b.val = 0 then .restoreMat gIdx
  else if h : b.val + 1 < 10 then .blkInit gIdx ⟨b.val + 1, h⟩
  else .graphDone1 gIdx

lemma evals_blkClearIBef (gIdx : Bool) (b : Fin 10) :
    ∀ (t : ℕ) (m : Mem), m.iBef = List.replicate t true →
      Nonempty (EvalsToInTime machine.step (cfg (.blkClearIBef gIdx b) m.toStk)
        (some (cfg (nextBlkPhase gIdx b) { m with iBef := [] }.toStk)) (t + 1)) := by
  intro t
  induction t with
  | zero =>
    intro m hm
    have hstep : machine.step (cfg (.blkClearIBef gIdx b) m.toStk) = some (cfg (nextBlkPhase gIdx b) m.toStk) := by
      rw [step_cfg]
      simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_zero,
        List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      unfold nextBlkPhase; split_ifs <;> rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext tp; cases tp <;> simp [hm]
  | succ t ih =>
    intro m hm
    have hstep : machine.step (cfg (.blkClearIBef gIdx b) m.toStk) =
        some (cfg (.blkClearIBef gIdx b) { m with iBef := List.replicate t true }.toStk) := by
      rw [step_cfg]; simp [program, more, jump, TM2.stepAux, hm, List.replicate_succ]; rfl
    obtain ⟨hrest⟩ := ih { m with iBef := List.replicate t true } rfl
    exact ⟨evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by omega)⟩

lemma evals_blkInit_loop (gIdx : Bool) (b : Fin 10) :
    ∀ (k : ℕ) (m : Mem), m.uN = List.replicate k true →
      Nonempty (EvalsToInTime machine.step (cfg (.blkInit gIdx b) m.toStk)
        (some (cfg (.blkInitRest gIdx b)
          { m with uN := [], tmp := List.replicate k true ++ m.tmp,
                   iAft := List.replicate ((blkCount b).1 * k + (blkCount b).2) true ++ m.iAft }.toStk))
        (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hstep : machine.step (cfg (.blkInit gIdx b) m.toStk) =
        some (cfg (.blkInitRest gIdx b) { m with iAft := List.replicate (blkCount b).2 true ++ m.iAft }.toStk) := by
      rw [step_cfg]
      simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_zero,
        List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, stepAux_pushTrues, update_iAft]
      rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext tp; cases tp <;> simp [hm]
  | succ k ih =>
    intro m hm
    let m' : Mem := { m with uN := List.replicate k true, tmp := true :: m.tmp,
                             iAft := List.replicate (blkCount b).1 true ++ m.iAft }
    have hstep : machine.step (cfg (.blkInit gIdx b) m.toStk) = some (cfg (.blkInit gIdx b) m'.toStk) := by
      rw [step_cfg]
      simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_succ,
        List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons, update_uN, update_tmp,
        stepAux_pushTrues, update_iAft]
      rfl
    obtain ⟨hrest⟩ := ih m' rfl
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext tp; cases tp <;> try rfl
    · simp only [Mem.toStk, m', ← List.append_assoc, List.replicate_append_replicate]
      have hmul : (blkCount b).1 * k + (blkCount b).2 + (blkCount b).1 = (blkCount b).1 * (k + 1) + (blkCount b).2 := by ring
      rw [hmul]
    · simp only [Mem.toStk, m', List.replicate_succ', List.append_assoc]; rfl

def matBits (n : ℕ) (A : Fin n → Fin n → Bool) : List Bool :=
  (List.finRange n).flatMap (fun i => (List.finRange n).map (A i))

lemma matBits_drop_cons (n : ℕ) (A : Fin n → Fin n → Bool) (i : ℕ) (hi : i < n) :
    ((List.finRange n).drop i).flatMap (fun r => (List.finRange n).map (A r)) =
      rowBits n A i ++ ((List.finRange n).drop (i + 1)).flatMap (fun r => (List.finRange n).map (A r)) := by
  rw [List.drop_eq_getElem_cons (by simp [hi]), List.flatMap_cons]
  simp [rowBits, hi]

def rowStepCost (n len : ℕ) : ℕ := 40 * n + 20 * len + 120

lemma evals_rowLoop (gIdx : Bool) (b : Fin 10) (n : ℕ) (A : Fin n → Fin n → Bool) :
    let len := (blkCount b).1 * n + (blkCount b).2
    ∀ (rem : ℕ) (hrem : rem ≤ len) (m : Mem),
      m.uN = List.replicate n true →
      m.iBef = List.replicate (len - rem) true →
      m.iAft = List.replicate rem true →
      m.rowTmp = [] →
      m.rowFwd = [] →
      m.tmp = [] →
      (b.val = 0 ∨ b.val = 5 →
        m.toStk (matTape gIdx) = ((List.finRange n).drop (len - rem)).flatMap (fun r => (List.finRange n).map (A r)) ∧
        m.matSave = (((List.finRange n).take (len - rem)).flatMap (fun r => (List.finRange n).map (A r))).reverse) →
      Nonempty (EvalsToInTime machine.step (cfg (.rowStart gIdx b) m.toStk)
        (some (cfg (.blkClearIBef gIdx b)
          (if b.val = 0 ∨ b.val = 5 then
            Function.update
              { m with iBef := List.replicate len true, iAft := [], matSave := (matBits n A).reverse,
                       outRev := (emitBits (!gIdx) (((List.finRange len).drop (len - rem)).flatMap fun (i : Fin len) =>
                         evalSegs n i.val (len - 1 - i.val) (rowBits n A i.val) (blkSegs b))).reverse ++ m.outRev }.toStk
              (matTape gIdx) []
           else
            { m with iBef := List.replicate len true, iAft := [],
                     outRev := (emitBits (!gIdx) (((List.finRange len).drop (len - rem)).flatMap fun (i : Fin len) =>
                       evalSegs n i.val (len - 1 - i.val) [] (blkSegs b))).reverse ++ m.outRev }.toStk)))
        (rem * rowStepCost n len + 1)) := by
  intro len rem
  induction rem with
  | zero =>
    intro hrem m huN hiBef hiAft hrowTmp hrowFwd htmp hmat
    have hdrop : (List.finRange len).drop (len - 0) = [] := by simp
    have hstep : machine.step (cfg (.rowStart gIdx b) m.toStk) = some (cfg (.blkClearIBef gIdx b) m.toStk) := by
      rw [step_cfg]
      simp only [program, more, jump, TM2.stepAux, Mem.toStk, hiAft, List.replicate_zero,
        List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext tp
    by_cases hA : b.val = 0 ∨ b.val = 5
    · have hlen : len = n := by dsimp [len]; rcases hA with h0 | h0 <;> simp [blkCount, h0]
      obtain ⟨hmt, hms⟩ := hmat hA
      rw [hlen] at hmt hms; simp only [Nat.sub_zero, List.drop_eq_nil_of_le (by simp : (List.finRange n).length ≤ n),
        List.take_of_length_le (by simp : (List.finRange n).length ≤ n)] at hmt hms
      simp only [hA, ↓reduceIte, hdrop, List.flatMap_nil, emitBits_nil, List.reverse_nil, List.nil_append]
      by_cases ht : tp = matTape gIdx
      · subst ht; rw [Function.update_self]; simpa using hmt
      · cases tp <;> simp [ht, hiBef, hiAft, hms, matBits]
    · simp only [hA, ↓reduceIte, hdrop, List.flatMap_nil, emitBits_nil, List.reverse_nil, List.nil_append]
      cases tp <;> simp [hiBef, hiAft]
  | succ rem ih =>
    intro hrem m huN hiBef hiAft hrowTmp hrowFwd htmp hmat
    set idx := len - (rem + 1)
    have hidxLt : idx < len := by omega
    have hidxSucc : len - rem = idx + 1 := by omega
    have haftEq : len - 1 - idx = rem := by omega
    have hdropCons : (List.finRange len).drop idx = ⟨idx, hidxLt⟩ :: (List.finRange len).drop (idx + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hidxLt])]; simp
    by_cases hA : b.val = 0 ∨ b.val = 5
    · have hlen : len = n := by dsimp [len]; rcases hA with h0 | h0 <;> simp [blkCount, h0]
      have hidxN : idx < n := by omega
      obtain ⟨hmt, hms⟩ := hmat hA
      have hstep1 : machine.step (cfg (.rowStart gIdx b) m.toStk) =
          some (cfg (.loadRow gIdx b) { m with iAft := List.replicate rem true }.toStk) := by
        rw [step_cfg]
        simp only [program, more, jump, TM2.stepAux, Mem.toStk, hiAft, List.replicate_succ,
          List.head?_cons, Option.isSome_some, cond_true, List.tail_cons, update_iAft, hA, ↓reduceIte]
        rfl
      let row := rowBits n A idx
      have hrowLen : row.length = n := by simp [row, rowBits, hidxN]
      have hmtSplit : ({ m with iAft := List.replicate rem true } : Mem).toStk (matTape gIdx) =
          row ++ ((List.finRange n).drop (idx + 1)).flatMap (fun r => (List.finRange n).map (A r)) := by
        have : ({ m with iAft := List.replicate rem true } : Mem).toStk (matTape gIdx) = m.toStk (matTape gIdx) := by
          cases gIdx <;> rfl
        rw [this, hmt, matBits_drop_cons n A idx hidxN]
      obtain ⟨h2⟩ := evals_loadRow_loop gIdx b row
        (((List.finRange n).drop (idx + 1)).flatMap (fun r => (List.finRange n).map (A r)))
        { m with iAft := List.replicate rem true } (by simp [huN, hrowLen]) hmtSplit
      let m2 : Mem := if gIdx then
        { m with src := ((List.finRange n).drop (idx + 1)).flatMap (fun r => (List.finRange n).map (A r)),
                 uN := [], iAft := List.replicate rem true, tmp := List.replicate n true,
                 rowTmp := row.reverse, matSave := row.reverse ++ m.matSave }
        else
        { m with pA := ((List.finRange n).drop (idx + 1)).flatMap (fun r => (List.finRange n).map (A r)),
                 uN := [], iAft := List.replicate rem true, tmp := List.replicate n true,
                 rowTmp := row.reverse, matSave := row.reverse ++ m.matSave }
      have h2' : EvalsToInTime machine.step (cfg (.loadRow gIdx b) { m with iAft := List.replicate rem true }.toStk)
          (some (cfg (.loadRowRest gIdx b) m2.toStk)) (n + 1) := by
        refine evalsCast (evalsMono h2 (by omega)) ?_
        congr 1; funext tp; cases gIdx <;> cases tp <;> simp [m2, matTape, htmp, hrowTmp, hrowLen]
      obtain ⟨h3⟩ := evals_moveLoop (self := .loadRowRest gIdx b) (next := .revRow gIdx b)
        (kSrc := .tmp) (kDst := .uN) (by decide) rfl (List.replicate n true) m2.toStk (by cases gIdx <;> rfl)
      let m3 : Mem := { m2 with uN := List.replicate n true, tmp := [] }
      have h3' : EvalsToInTime machine.step (cfg (.loadRowRest gIdx b) m2.toStk)
          (some (cfg (.revRow gIdx b) m3.toStk)) (n + 1) := by
        refine evalsCast (evalsMono h3 (by simp)) ?_
        congr 1; funext tp; cases gIdx <;> cases tp <;> simp [m2, m3]
      obtain ⟨h4⟩ := evals_moveLoop (self := .revRow gIdx b) (next := .segStep gIdx b ⟨0, by omega⟩ ⟨0, by omega⟩)
        (kSrc := .rowTmp) (kDst := .rowFwd) (by decide) rfl row.reverse m3.toStk (by cases gIdx <;> rfl)
      let m4 : Mem := { m3 with rowTmp := [], rowFwd := row }
      have h4' : EvalsToInTime machine.step (cfg (.revRow gIdx b) m3.toStk)
          (some (cfg (.segStep gIdx b ⟨0, by omega⟩ ⟨0, by omega⟩) m4.toStk)) (n + 1) := by
        refine evalsCast (evalsMono h4 (by simp [hrowLen])) ?_
        congr 1; funext tp; cases gIdx <;> cases tp <;> simp [m2, m3, m4, hrowFwd]
      obtain ⟨h5⟩ := evals_segs gIdx b n idx rem row 0 (by omega) m4
        rfl (by cases gIdx <;> exact hiBef) (by cases gIdx <;> rfl) rfl rfl rfl (fun _ => by omega)
      simp only [Nat.sub_zero, List.drop_zero] at h5
      let m5 : Mem := { m4 with outRev := (emitBits (!gIdx) (evalSegs n idx rem row (blkSegs b))).reverse ++ m4.outRev }
      obtain ⟨h6⟩ := evals_rowEnd gIdx b row m5 rfl
      let m6 : Mem := { m5 with rowFwd := [], iBef := List.replicate (idx + 1) true }
      have h6' : EvalsToInTime machine.step (cfg (.rowEnd gIdx b) m5.toStk)
          (some (cfg (.rowStart gIdx b) m6.toStk)) (n + 1) := by
        refine evalsCast (evalsMono h6 (by omega)) ?_
        congr 1; funext tp; cases gIdx <;> cases tp <;> simp [m2, m3, m4, m5, m6, hiBef, List.replicate_succ]
      have hmat6 : b.val = 0 ∨ b.val = 5 →
          m6.toStk (matTape gIdx) = ((List.finRange n).drop (len - rem)).flatMap (fun r => (List.finRange n).map (A r)) ∧
          m6.matSave = (((List.finRange n).take (len - rem)).flatMap (fun r => (List.finRange n).map (A r))).reverse := by
        intro _
        constructor
        · rw [hidxSucc]; cases gIdx <;> rfl
        · rw [hidxSucc]
          have htake : (List.finRange n).take (idx + 1) = (List.finRange n).take idx ++ [⟨idx, hidxN⟩] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hidxN])]; simp
          rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.reverse_append]
          cases gIdx <;> simp [m2, m3, m4, m5, m6, hms, row, rowBits, hidxN]
      obtain ⟨hrest⟩ := ih (by omega) m6 rfl (by rw [hidxSucc]) (by cases gIdx <;> rfl) rfl rfl rfl hmat6
      have htot := evalsTrans (evalsStep machine.step hstep1)
        (evalsTrans h2' (evalsTrans h3' (evalsTrans h4' (evalsTrans h5 (evalsTrans h6' hrest)))))
      refine ⟨evalsCast (evalsMono htot ?_) ?_⟩
      · simp only [rowStepCost, Nat.succ_mul]; omega
      · congr 1; funext tp
        have houtEq : (emitBits (!gIdx) (((List.finRange len).drop (len - rem)).flatMap fun i =>
              evalSegs n i.val (len - 1 - i.val) (rowBits n A i.val) (blkSegs b))).reverse ++
            ((emitBits (!gIdx) (evalSegs n idx rem row (blkSegs b))).reverse ++ m.outRev) =
            (emitBits (!gIdx) (((List.finRange len).drop idx).flatMap fun i =>
              evalSegs n i.val (len - 1 - i.val) (rowBits n A i.val) (blkSegs b))).reverse ++ m.outRev := by
          rw [hdropCons, List.flatMap_cons, emitBits_append, List.reverse_append, List.append_assoc, hidxSucc]
          dsimp only; rw [haftEq]
        simp only [hA, ↓reduceIte]
        by_cases ht : tp = matTape gIdx
        · subst ht; cases gIdx <;> simp [matTape]
        · cases gIdx <;> cases tp <;> try (simp [ht, matTape, m2, m3, m4, m5, m6, row, huN, hrowTmp, hrowFwd, htmp]; done)
          all_goals (dsimp only [Mem.toStk, m2, m3, m4, m5, m6]; rw [Function.update_of_ne ht]; exact houtEq)
    · have hstep1 : machine.step (cfg (.rowStart gIdx b) m.toStk) =
          some (cfg (.segStep gIdx b ⟨0, by omega⟩ ⟨0, by omega⟩) { m with iAft := List.replicate rem true }.toStk) := by
        rw [step_cfg]
        simp only [program, more, jump, TM2.stepAux, Mem.toStk, hiAft, List.replicate_succ,
          List.head?_cons, Option.isSome_some, cond_true, List.tail_cons, update_iAft, hA, ↓reduceIte]
        rfl
      obtain ⟨h5⟩ := evals_segs gIdx b n idx rem [] 0 (by omega) { m with iAft := List.replicate rem true }
        huN hiBef rfl hrowFwd hrowTmp htmp (fun h => absurd h hA)
      simp only [Nat.sub_zero, List.drop_zero, List.length_nil] at h5
      let m5 : Mem := { m with iAft := List.replicate rem true,
                               outRev := (emitBits (!gIdx) (evalSegs n idx rem [] (blkSegs b))).reverse ++ m.outRev }
      obtain ⟨h6⟩ := evals_rowEnd gIdx b [] m5 hrowFwd
      let m6 : Mem := { m5 with rowFwd := [], iBef := List.replicate (idx + 1) true }
      have h6' : EvalsToInTime machine.step (cfg (.rowEnd gIdx b) m5.toStk)
          (some (cfg (.rowStart gIdx b) m6.toStk)) 1 := by
        refine evalsCast h6 ?_
        congr 1; funext tp; cases tp <;> simp [m5, m6, hiBef, List.replicate_succ]
      obtain ⟨hrest⟩ := ih (by omega) m6 huN (by rw [hidxSucc]) rfl hrowTmp rfl htmp (fun h => absurd h hA)
      have htot := evalsTrans (evalsStep machine.step hstep1) (evalsTrans h5 (evalsTrans h6' hrest))
      refine ⟨evalsCast (evalsMono htot ?_) ?_⟩
      · simp only [rowStepCost, Nat.succ_mul]; omega
      · congr 1; funext tp
        have houtEq : (emitBits (!gIdx) (((List.finRange len).drop (len - rem)).flatMap fun i =>
              evalSegs n i.val (len - 1 - i.val) [] (blkSegs b))).reverse ++
            ((emitBits (!gIdx) (evalSegs n idx rem [] (blkSegs b))).reverse ++ m.outRev) =
            (emitBits (!gIdx) (((List.finRange len).drop idx).flatMap fun i =>
              evalSegs n i.val (len - 1 - i.val) [] (blkSegs b))).reverse ++ m.outRev := by
          rw [hdropCons, List.flatMap_cons, emitBits_append, List.reverse_append, List.append_assoc, hidxSucc]
          dsimp only; rw [haftEq]
        simp only [hA, ↓reduceIte]
        cases tp <;> try (simp [m5, m6, hrowFwd]; done)
        exact houtEq

lemma length_matBits (n : ℕ) (A : Fin n → Fin n → Bool) : (matBits n A).length = n * n := by
  unfold matBits
  rw [List.length_flatMap]
  have h : (List.finRange n).map (fun i => ((List.finRange n).map (A i)).length) = List.replicate n n := by
    apply List.ext_getElem <;> simp
  rw [h, List.sum_replicate, smul_eq_mul]

def blkStepCost (n : ℕ) : ℕ := 5000 * n * n + 20000 * n + 30000

lemma evals_blk (gIdx : Bool) (b : Fin 10) (n : ℕ) (A : Fin n → Fin n → Bool) (m : Mem)
    (huN : m.uN = List.replicate n true)
    (hiBef : m.iBef = []) (hiAft : m.iAft = [])
    (hrowTmp : m.rowTmp = []) (hrowFwd : m.rowFwd = []) (htmp : m.tmp = [])
    (hmat : b.val = 0 ∨ b.val = 5 → m.toStk (matTape gIdx) = matBits n A ∧ m.matSave = []) :
    Nonempty (EvalsToInTime machine.step (cfg (.blkInit gIdx b) m.toStk)
      (some (cfg (if h : b.val + 1 < 10 then .blkInit gIdx ⟨b.val + 1, h⟩ else .graphDone1 gIdx)
        (if b.val = 5 then
          Function.update
            { m with matSave := (matBits n A).reverse,
                     outRev := (emitBits (!gIdx) (blkMat n A b)).reverse ++ m.outRev }.toStk
            (matTape gIdx) []
         else
          { m with outRev := (emitBits (!gIdx) (blkMat n A b)).reverse ++ m.outRev }.toStk)))
      (blkStepCost n)) := by
  set len := (blkCount b).1 * n + (blkCount b).2
  have hlen_le : len ≤ 12 * n + 24 := by
    fin_cases b <;> simp only [len, blkCount] <;> omega
  obtain ⟨h1⟩ := evals_blkInit_loop gIdx b n m huN
  let m1 : Mem := { m with uN := [], tmp := List.replicate n true ++ m.tmp,
                           iAft := List.replicate len true ++ m.iAft }
  obtain ⟨h2⟩ := evals_moveLoop (self := .blkInitRest gIdx b) (next := .rowStart gIdx b)
    (kSrc := .tmp) (kDst := .uN) (by decide) rfl (List.replicate n true) m1.toStk (by simp [m1, htmp])
  let m2 : Mem := { m with uN := List.replicate n true, iAft := List.replicate len true, tmp := [] }
  have h2' : EvalsToInTime machine.step (cfg (.blkInitRest gIdx b) m1.toStk)
      (some (cfg (.rowStart gIdx b) m2.toStk)) (n + 1) := by
    refine evalsCast (evalsMono h2 (by simp)) ?_
    congr 1; funext tp; cases tp <;> simp [m1, m2, htmp, hiAft]
  obtain ⟨h3⟩ := evals_rowLoop gIdx b n A len le_rfl m2 rfl (by simp [m2, hiBef, len]) rfl hrowTmp hrowFwd rfl
    (by
      intro hA; obtain ⟨hmt, hms⟩ := hmat hA
      have hmt2 : m2.toStk (matTape gIdx) = m.toStk (matTape gIdx) := by cases gIdx <;> rfl
      rw [hmt2, hmt, hms]
      simp [matBits, len, Nat.sub_self])
  have hsub0 : (blkCount b).1 * n + (blkCount b).2 - len = 0 := Nat.sub_self _
  rw [hsub0, List.drop_zero] at h3
  have hblkEq : (if b.val = 0 ∨ b.val = 5 then
      ((List.finRange len).flatMap fun i => evalSegs n i.val (len - 1 - i.val) (rowBits n A i.val) (blkSegs b))
    else
      ((List.finRange len).flatMap fun i => evalSegs n i.val (len - 1 - i.val) [] (blkSegs b))) =
      blkMat n A b := by
    unfold blkMat; split_ifs with hA <;> simp [hA, len]
  by_cases h0 : b.val = 0
  · have hA : b.val = 0 ∨ b.val = 5 := Or.inl h0
    let m3 : Mem := if gIdx then
      { m with src := [], iBef := List.replicate len true, iAft := [], matSave := (matBits n A).reverse,
               outRev := (emitBits (!gIdx) (blkMat n A b)).reverse ++ m.outRev }
      else
      { m with pA := [], iBef := List.replicate len true, iAft := [], matSave := (matBits n A).reverse,
               outRev := (emitBits (!gIdx) (blkMat n A b)).reverse ++ m.outRev }
    have h3' : EvalsToInTime machine.step (cfg (.rowStart gIdx b) m2.toStk)
        (some (cfg (.blkClearIBef gIdx b) m3.toStk)) (len * rowStepCost n len + 1) := by
      refine evalsCast h3 ?_
      congr 1; funext tp
      simp only [hA, ↓reduceIte] at hblkEq ⊢
      dsimp only [len] at hblkEq ⊢
      rw [hblkEq]
      cases gIdx <;> cases tp <;> simp [m2, m3, matTape, huN, htmp, len]
    obtain ⟨h4⟩ := evals_blkClearIBef gIdx b len m3 (by cases gIdx <;> rfl)
    have hnxt0 : nextBlkPhase gIdx b = .restoreMat gIdx := by simp [nextBlkPhase, h0]
    rw [hnxt0] at h4
    obtain ⟨h5⟩ := evals_moveLoop (self := .restoreMat gIdx) (next := .blkInit gIdx ⟨1, by omega⟩)
      (kSrc := .matSave) (kDst := matTape gIdx) (by cases gIdx <;> decide) rfl
      (matBits n A).reverse ({ m3 with iBef := [] } : Mem).toStk (by cases gIdx <;> rfl)
    have hlt10 : b.val + 1 < 10 := by omega
    have hb1 : (⟨b.val + 1, hlt10⟩ : Fin 10) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hne5 : b.val ≠ 5 := by omega
    have hbound : (n + 1) + ((n + 1) + ((len * rowStepCost n len + 1) + ((len + 1) + ((matBits n A).reverse.length + 1)))) ≤ blkStepCost n := by
      rw [List.length_reverse, length_matBits]
      have hmul : len * rowStepCost n len ≤ (12 * n + 24) * (40 * n + 20 * (12 * n + 24) + 120) := by
        unfold rowStepCost; exact Nat.mul_le_mul hlen_le (by omega)
      have hexp : (12 * n + 24) * (40 * n + 20 * (12 * n + 24) + 120) = 3360 * (n * n) + 13920 * n + 14400 := by ring
      have hblk : blkStepCost n = 5000 * (n * n) + 20000 * n + 30000 := by unfold blkStepCost; ring
      omega
    obtain ⟨hmt, hms⟩ := hmat hA
    refine ⟨evalsCast (evalsMono (evalsTrans h1 (evalsTrans h2' (evalsTrans h3' (evalsTrans h4 h5)))) hbound) ?_⟩
    simp only [hlt10, ↓reduceDIte, hb1, hne5, ↓reduceIte]
    congr 1; funext tp
    cases gIdx <;> (dsimp only [matTape, Mem.toStk] at hmt; cases tp <;> (simp [m3, matTape, hmt, hms, hiBef, hiAft, Function.update]; try exact hmt.symm))
  · by_cases h5 : b.val = 5
    · have hA : b.val = 0 ∨ b.val = 5 := Or.inr h5
      let m3 : Mem := if gIdx then
        { m with src := [], iBef := List.replicate len true, iAft := [], matSave := (matBits n A).reverse,
                 outRev := (emitBits (!gIdx) (blkMat n A b)).reverse ++ m.outRev }
        else
        { m with pA := [], iBef := List.replicate len true, iAft := [], matSave := (matBits n A).reverse,
                 outRev := (emitBits (!gIdx) (blkMat n A b)).reverse ++ m.outRev }
      have h3' : EvalsToInTime machine.step (cfg (.rowStart gIdx b) m2.toStk)
          (some (cfg (.blkClearIBef gIdx b) m3.toStk)) (len * rowStepCost n len + 1) := by
        refine evalsCast h3 ?_
        congr 1; funext tp
        simp only [hA, ↓reduceIte] at hblkEq ⊢
        dsimp only [len] at hblkEq ⊢
        rw [hblkEq]
        cases gIdx <;> cases tp <;> simp [m2, m3, matTape, huN, htmp, len]
      obtain ⟨h4⟩ := evals_blkClearIBef gIdx b len m3 (by cases gIdx <;> rfl)
      have hlt10 : b.val + 1 < 10 := by omega
      have hnxt5 : nextBlkPhase gIdx b = .blkInit gIdx ⟨b.val + 1, hlt10⟩ := by simp [nextBlkPhase, h0, hlt10]
      rw [hnxt5] at h4
      have hbound : (n + 1) + ((n + 1) + ((len * rowStepCost n len + 1) + (len + 1))) ≤ blkStepCost n := by
        have hmul : len * rowStepCost n len ≤ (12 * n + 24) * (40 * n + 20 * (12 * n + 24) + 120) := by
          unfold rowStepCost; exact Nat.mul_le_mul hlen_le (by omega)
        have hexp : (12 * n + 24) * (40 * n + 20 * (12 * n + 24) + 120) = 3360 * (n * n) + 13920 * n + 14400 := by ring
        have hblk : blkStepCost n = 5000 * (n * n) + 20000 * n + 30000 := by unfold blkStepCost; ring
        omega
      refine ⟨evalsCast (evalsMono (evalsTrans h1 (evalsTrans h2' (evalsTrans h3' h4))) hbound) ?_⟩
      simp only [hlt10, ↓reduceDIte, h5, ↓reduceIte]
      congr 1; funext tp; cases gIdx <;> cases tp <;> simp [m3, matTape, hiBef, hiAft]
    · have hA : ¬ (b.val = 0 ∨ b.val = 5) := by omega
      let m3 : Mem := { m with iBef := List.replicate len true, iAft := [],
                               outRev := (emitBits (!gIdx) (blkMat n A b)).reverse ++ m.outRev }
      have h3' : EvalsToInTime machine.step (cfg (.rowStart gIdx b) m2.toStk)
          (some (cfg (.blkClearIBef gIdx b) m3.toStk)) (len * rowStepCost n len + 1) := by
        refine evalsCast h3 ?_
        congr 1; funext tp
        simp only [hA, ↓reduceIte] at hblkEq ⊢
        dsimp only [len] at hblkEq ⊢
        rw [hblkEq]
        cases tp <;> simp [m2, m3, huN, htmp, len]
      obtain ⟨h4⟩ := evals_blkClearIBef gIdx b len m3 rfl
      have hnxt : nextBlkPhase gIdx b = if h : b.val + 1 < 10 then .blkInit gIdx ⟨b.val + 1, h⟩ else .graphDone1 gIdx := by
        simp [nextBlkPhase, h0]
      rw [hnxt] at h4
      have hbound : (n + 1) + ((n + 1) + ((len * rowStepCost n len + 1) + (len + 1))) ≤ blkStepCost n := by
        have hmul : len * rowStepCost n len ≤ (12 * n + 24) * (40 * n + 20 * (12 * n + 24) + 120) := by
          unfold rowStepCost; exact Nat.mul_le_mul hlen_le (by omega)
        have hexp : (12 * n + 24) * (40 * n + 20 * (12 * n + 24) + 120) = 3360 * (n * n) + 13920 * n + 14400 := by ring
        have hblk : blkStepCost n = 5000 * (n * n) + 20000 * n + 30000 := by unfold blkStepCost; ring
        omega
      refine ⟨evalsCast (evalsMono (evalsTrans h1 (evalsTrans h2' (evalsTrans h3' h4))) hbound) ?_⟩
      simp only [h5, ↓reduceIte]
      congr 1; funext tp; cases tp <;> simp [m3, hiBef, hiAft]

lemma evals_graphDone2 (gIdx : Bool) :
    ∀ (xs : List Bool) (m : Mem), m.matSave = xs →
      Nonempty (EvalsToInTime machine.step (cfg (.graphDone2 gIdx) m.toStk)
        (some (cfg (if gIdx then .revOut else .parseDim true)
          { m with matSave := [],
                   outRev := if gIdx then m.outRev else false :: m.outRev }.toStk))
        (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro m hm
    have hstep : machine.step (cfg (.graphDone2 gIdx) m.toStk) =
        some (cfg (if gIdx then .revOut else .parseDim true)
          { m with outRev := if gIdx then m.outRev else false :: m.outRev }.toStk) := by
      rw [step_cfg]
      cases gIdx
      · simp [program, more, jump, TM2.stepAux, hm]; rfl
      · simp [program, more, jump, TM2.stepAux, hm]; congr 1; congr 1; funext tp; cases tp <;> simp [hm]
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    cases gIdx <;> (congr 1; funext tp; cases tp <;> simp [hm])
  | cons x t ih =>
    intro m hm
    have hstep : machine.step (cfg (.graphDone2 gIdx) m.toStk) =
        some (cfg (.graphDone2 gIdx) { m with matSave := t }.toStk) := by
      rw [step_cfg]; simp [program, more, jump, TM2.stepAux, hm]; rfl
    obtain ⟨hrest⟩ := ih { m with matSave := t } rfl
    exact ⟨evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by simp; omega)⟩

lemma evals_revOut :
    ∀ (xs : List Bool) (S : Tape → List Bool), S .outRev = xs →
      Nonempty (EvalsToInTime machine.step (cfg .revOut S)
        (some ⟨none, false, Function.update (Function.update S .outRev []) .out (xs.reverse ++ S .out)⟩)
        (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro S hS
    have hstep : machine.step (cfg .revOut S) = some ⟨none, false, S⟩ := by
      rw [step_cfg]; simp [program, more, TM2.stepAux, hS]; rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext tp; cases tp <;> (simp [Function.update, hS]; try (split_ifs <;> rfl))
  | cons x t ih =>
    intro S hS
    have hstep : machine.step (cfg .revOut S) =
        some (cfg .revOut (Function.update (Function.update S .outRev t) .out (x :: S .out))) := by
      rw [step_cfg]; simp [program, more, jump, TM2.stepAux, hS]; rfl
    obtain ⟨hrest⟩ := ih (Function.update (Function.update S .outRev t) .out (x :: S .out)) (by simp [Function.update])
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext tp; cases tp <;> (simp only [Function.update_apply, reduceCtorEq, ↓reduceIte, List.reverse_cons, List.append_assoc]; rfl)

def graphStepCost (n : ℕ) : ℕ := 60000 * n * n + 250000 * n + 400000

lemma evals_graph (gIdx : Bool) (g : FiniteGraph) (otherSrc : List Bool) (outAcc : List Bool) :
    let m0 : Mem := if gIdx then { src := encodeGraph g, outRev := outAcc }
                    else { src := otherSrc, pA := encodeGraph g, outRev := outAcc }
    let m1 : Mem := if gIdx then { outRev := (encodeGraph (gadget g)).reverse ++ outAcc }
                    else { src := otherSrc, outRev := (delimit (encodeGraph (gadget g))).reverse ++ outAcc }
    Nonempty (EvalsToInTime machine.step (cfg (.parseDim gIdx) m0.toStk)
      (some (cfg (if gIdx then .revOut else .parseDim true) m1.toStk))
      (graphStepCost g.n)) := by
  classical
  intro m0 m1
  set n := g.n
  set A : Fin n → Fin n → Bool := fun i j => @decide (g.graph.Adj i j) (Classical.propDecidable _)
  have hadjEq : adjBits g = matBits n A := by
    unfold adjBits matBits; apply List.flatMap_congr; intro i _; apply List.map_congr_left; intro j _
    by_cases h : g.graph.Adj i j <;> simp [A, h]
  have hencG : encodeGraph g = delimit (Computability.encodeNat n) ++ matBits n A := by
    unfold encodeGraph; rw [hadjEq]
  -- 1. parseDim
  obtain ⟨h1⟩ := evals_unwrapLoop (self := .parseDim gIdx) (next := .bin2uPop gIdx)
    (kSrc := matTape gIdx) (kDst := .tmp) (by cases gIdx <;> decide) rfl
    (Computability.encodeNat n) (matBits n A) m0.toStk (by cases gIdx <;> simp [m0, matTape, hencG])
  let ma : Mem := if gIdx then { src := matBits n A, tmp := (Computability.encodeNat n).reverse, outRev := outAcc }
                  else { src := otherSrc, pA := matBits n A, tmp := (Computability.encodeNat n).reverse, outRev := outAcc }
  have h1' : EvalsToInTime machine.step (cfg (.parseDim gIdx) m0.toStk) (some (cfg (.bin2uPop gIdx) ma.toStk))
      ((Computability.encodeNat n).length + 1) := by
    refine evalsCast h1 ?_; congr 1; funext tp; cases gIdx <;> cases tp <;> simp [m0, ma, matTape]
  -- 2. bin2u
  obtain ⟨h2⟩ := evals_bin2u gIdx (Computability.encodeNat n).reverse 0 ma
    (by cases gIdx <;> rfl) (by cases gIdx <;> rfl) (by cases gIdx <;> rfl)
  rw [fromBitsRev_encodeNat_reverse, List.length_reverse] at h2
  -- 3. mkN
  obtain ⟨h3⟩ := evals_mkN gIdx n { ma with tmp := [], uN := List.replicate n true } rfl rfl (by cases gIdx <;> rfl)
  -- 4. encN
  obtain ⟨h4⟩ := evals_encN gIdx (fullSize n)
    { ma with uN := List.replicate n true, tmp := List.replicate (fullSize n) true, tmp2 := [] } rfl rfl
  -- 5. All 10 blocks!
  let mB (k : ℕ) : Mem :=
    let pref := ((List.finRange 10).take k).flatMap (blkMat n A)
    let outR := (emitBits (!gIdx) pref).reverse ++
      ((emitBits (!gIdx) (delimit (Computability.encodeNat (fullSize n)))).reverse ++ outAcc)
    if k ≤ 5 then
      if gIdx then { src := matBits n A, uN := List.replicate n true, outRev := outR }
      else { src := otherSrc, pA := matBits n A, uN := List.replicate n true, outRev := outR }
    else
      if gIdx then { uN := List.replicate n true, matSave := (matBits n A).reverse, outRev := outR }
      else { src := otherSrc, uN := List.replicate n true, matSave := (matBits n A).reverse, outRev := outR }
  have hBstep (k : ℕ) (hk : k < 10) :
      Nonempty (EvalsToInTime machine.step (cfg (.blkInit gIdx ⟨k, hk⟩) (mB k).toStk)
        (some (cfg (if h : k + 1 < 10 then .blkInit gIdx ⟨k + 1, h⟩ else .graphDone1 gIdx) (mB (k + 1)).toStk))
        (blkStepCost n)) := by
    obtain ⟨hb⟩ := evals_blk gIdx ⟨k, hk⟩ n A (mB k)
      (by dsimp [mB]; split_ifs <;> rfl) (by dsimp [mB]; split_ifs <;> rfl)
      (by dsimp [mB]; split_ifs <;> rfl) (by dsimp [mB]; split_ifs <;> rfl)
      (by dsimp [mB]; split_ifs <;> rfl) (by dsimp [mB]; split_ifs <;> rfl)
      (by
        intro hA; dsimp only at hA; dsimp [mB]
        rcases hA with rfl | rfl <;> (cases gIdx <;> simp [matTape]))
    refine ⟨evalsCast hb ?_⟩
    congr 1; funext tp
    have htake : (List.finRange 10).take (k + 1) = (List.finRange 10).take k ++ [⟨k, hk⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk])]; simp
    have hout : (emitBits (!gIdx) (blkMat n A ⟨k, hk⟩)).reverse ++
        ((emitBits (!gIdx) (((List.finRange 10).take k).flatMap (blkMat n A))).reverse ++
          ((emitBits (!gIdx) (delimit (Computability.encodeNat (fullSize n)))).reverse ++ outAcc)) =
        (emitBits (!gIdx) (((List.finRange 10).take (k + 1)).flatMap (blkMat n A))).reverse ++
          ((emitBits (!gIdx) (delimit (Computability.encodeNat (fullSize n)))).reverse ++ outAcc) := by
      rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        emitBits_append, List.reverse_append, List.append_assoc]
    by_cases hk5 : k = 5
    · subst hk5; cases gIdx <;> cases tp <;> (dsimp only [mB]; try (simp [matTape, Function.update]; done))
      all_goals (simp only [Mem.toStk, Function.update_of_ne (by decide : Tape.outRev ≠ Tape.pA),
        Function.update_of_ne (by decide : Tape.outRev ≠ Tape.src), matTape, ↓reduceIte, le_refl,
        Nat.not_le.2 (by omega : 5 < 6)]; exact hout)
    · by_cases hkle : k ≤ 5
      · have hkle1 : k + 1 ≤ 5 := by omega
        cases gIdx <;> cases tp <;> (dsimp only [mB]; try (simp [hk5, hkle, hkle1]; done))
        all_goals (simp only [Mem.toStk, hk5, hkle, hkle1, ↓reduceIte]; exact hout)
      · have hkle1 : ¬ (k + 1 ≤ 5) := by omega
        cases gIdx <;> cases tp <;> (dsimp only [mB]; try (simp [hk5, hkle, hkle1]; done))
        all_goals (simp only [Mem.toStk, hk5, hkle, hkle1, ↓reduceIte]; exact hout)
  obtain ⟨hb0⟩ := hBstep 0 (by omega)
  obtain ⟨hb1⟩ := hBstep 1 (by omega)
  obtain ⟨hb2⟩ := hBstep 2 (by omega)
  obtain ⟨hb3⟩ := hBstep 3 (by omega)
  obtain ⟨hb4⟩ := hBstep 4 (by omega)
  obtain ⟨hb5⟩ := hBstep 5 (by omega)
  obtain ⟨hb6⟩ := hBstep 6 (by omega)
  obtain ⟨hb7⟩ := hBstep 7 (by omega)
  obtain ⟨hb8⟩ := hBstep 8 (by omega)
  obtain ⟨hb9⟩ := hBstep 9 (by omega)
  rw [dif_pos (by omega : 0 + 1 < 10)] at hb0
  rw [dif_pos (by omega : 1 + 1 < 10)] at hb1
  rw [dif_pos (by omega : 2 + 1 < 10)] at hb2
  rw [dif_pos (by omega : 3 + 1 < 10)] at hb3
  rw [dif_pos (by omega : 4 + 1 < 10)] at hb4
  rw [dif_pos (by omega : 5 + 1 < 10)] at hb5
  rw [dif_pos (by omega : 6 + 1 < 10)] at hb6
  rw [dif_pos (by omega : 7 + 1 < 10)] at hb7
  rw [dif_pos (by omega : 8 + 1 < 10)] at hb8
  rw [dif_neg (by omega : ¬ (9 + 1 < 10))] at hb9
  let ma4 : Mem :=
    { ma with uN := List.replicate n true, tmp := [], tmp2 := [],
              outRev := (emitBits (!gIdx) (delimit (Computability.encodeNat (fullSize n)))).reverse ++ ma.outRev }
  have h4_eq : ma4.toStk = (mB 0).toStk := by
    funext tp; cases gIdx <;> cases tp <;> simp [ma, ma4, mB, emitBits_nil]
  have h4' := evalsCast h4 (congrArg (cfg (.blkInit gIdx ⟨0, by omega⟩)) h4_eq)
  -- 6. graphDone1 + graphDone2
  obtain ⟨hd1⟩ := evals_clearLoop (self := .graphDone1 gIdx) (next := .graphDone2 gIdx)
    (kSrc := .uN) rfl (List.replicate n true) (mB 10).toStk (by cases gIdx <;> rfl)
  let mB10 : Mem := mB 10
  let md1 : Mem := { mB10 with uN := [] }
  have hd1' : EvalsToInTime machine.step (cfg (.graphDone1 gIdx) (mB 10).toStk)
      (some (cfg (.graphDone2 gIdx) md1.toStk)) (n + 1) := by
    refine evalsCast (evalsMono hd1 (by simp)) ?_
    congr 1; funext tp; cases gIdx <;> cases tp <;> rfl
  obtain ⟨hd2⟩ := evals_graphDone2 gIdx (matBits n A).reverse md1 (by cases gIdx <;> rfl)
  have hblks := evalsTrans hb0 (evalsTrans hb1 (evalsTrans hb2 (evalsTrans hb3
    (evalsTrans hb4 (evalsTrans hb5 (evalsTrans hb6 (evalsTrans hb7 (evalsTrans hb8 hb9))))))))
  have hall := evalsTrans h1' (evalsTrans h2 (evalsTrans h3 (evalsTrans h4'
    (evalsTrans hblks (evalsTrans hd1' hd2)))))
  refine ⟨evalsCast (evalsMono hall ?_) ?_⟩
  · have hlenN : (Computability.encodeNat n).length ≤ n := length_encodeNat_le n
    have hmul : ((Computability.encodeNat n).length + 1) * (3 * n + 4) ≤ (n + 1) * (3 * n + 4) :=
      Nat.mul_le_mul (by omega) le_rfl
    have hexp1 : (n + 1) * (3 * n + 4) = 3 * (n * n) + 7 * n + 4 := by ring
    have hmatL : (matBits n A).reverse.length = n * n := by rw [List.length_reverse, length_matBits]
    have hblk10 : blkStepCost n = 5000 * (n * n) + 20000 * n + 30000 := by unfold blkStepCost; ring
    have hgcost : graphStepCost n = 60000 * (n * n) + 250000 * n + 400000 := by unfold graphStepCost; ring
    have hfs : fullSize n = 64 * n + 126 := rfl
    omega
  · congr 1; funext tp
    have hencOut : encodeGraph (gadget g) =
        delimit (Computability.encodeNat (fullSize n)) ++ gadgetMat n A := by
      unfold encodeGraph; congr 1; exact adjBits_gadget_eq g
    have htake10 : ((List.finRange 10).take 10).flatMap (blkMat n A) = gadgetMat n A := by
      rw [List.take_of_length_le (by simp)]; rfl
    cases gIdx <;> cases tp <;> try rfl
    · simp only [Mem.toStk, md1, mB10, mB, m1, htake10, Nat.not_le.2 (by omega : 5 < 10), ↓reduceIte,
        Bool.not_false, Bool.false_eq_true]
      rw [hencOut, ← emitBits_true_delimit (delimit (Computability.encodeNat (fullSize n)) ++ gadgetMat n A),
        emitBits_append, List.reverse_append, List.reverse_append]
      simp only [List.reverse_singleton, List.cons_append, List.nil_append, List.append_assoc]
    · simp only [Mem.toStk, md1, mB10, mB, m1, htake10, Nat.not_le.2 (by omega : 5 < 10), ↓reduceIte,
        Bool.not_true]
      rw [hencOut, List.reverse_append, List.append_assoc]; simp [emitBits]

lemma length_adjBits (g : FiniteGraph) : (adjBits g).length = g.n * g.n := by
  classical
  unfold adjBits
  rw [List.length_flatMap]
  have h : (List.finRange g.n).map (fun u => ((List.finRange g.n).map (fun v => decide (g.graph.Adj u v))).length) =
      List.replicate g.n g.n := by
    apply List.ext_getElem <;> simp
  rw [h, List.sum_replicate, smul_eq_mul]

lemma length_encodeGraph_ge (g : FiniteGraph) : g.n * g.n + 1 ≤ (encodeGraph g).length := by
  unfold encodeGraph
  rw [List.length_append, length_delimit, length_adjBits]
  omega

lemma length_encodeGraph_le (g : FiniteGraph) : (encodeGraph g).length ≤ g.n * g.n + 2 * g.n + 1 := by
  unfold encodeGraph
  rw [List.length_append, length_delimit, length_adjBits]
  have := length_encodeNat_le g.n
  omega

noncomputable def pairMachine_poly :
    TM2ComputableInPolyTime encodeGraphPair encodeGraphPair (fun p => (gadget p.1, gadget p.2)) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 150000 * Polynomial.X ^ 2 + Polynomial.C 600000 * Polynomial.X + Polynomial.C 1000000
  outputsFun := fun ⟨g1, g2⟩ => by
    let p1 := encodeGraph g1
    let p2 := encodeGraph g2
    let inp := encodeGraphPair (g1, g2)
    let out := encodeGraphPair (gadget g1, gadget g2)
    have hinp : inp = delimit p1 ++ p2 := rfl
    have hout : out = delimit (encodeGraph (gadget g1)) ++ encodeGraph (gadget g2) := rfl
    -- 1. unwrapG1
    let h1 := Classical.choice (evals_unwrapLoop (self := .unwrapG1) (next := .revG1)
      (kSrc := .src) (kDst := .tmp) (by decide) rfl p1 p2 ({ src := inp } : Mem).toStk hinp)
    -- 2. revG1
    let h2 := Classical.choice (evals_moveLoop (self := .revG1) (next := .parseDim false)
      (kSrc := .tmp) (kDst := .pA) (by decide) rfl p1.reverse
      ({ src := p2, tmp := p1.reverse } : Mem).toStk rfl)
    have h1' : EvalsToInTime machine.step (cfg .unwrapG1 ({ src := inp } : Mem).toStk)
        (some (cfg .revG1 ({ src := p2, tmp := p1.reverse } : Mem).toStk)) (p1.length + 1) := by
      refine evalsCast h1 ?_; congr 1; funext tp; cases tp <;> simp
    have h2' : EvalsToInTime machine.step (cfg .revG1 ({ src := p2, tmp := p1.reverse } : Mem).toStk)
        (some (cfg (.parseDim false) ({ src := p2, pA := p1 } : Mem).toStk)) (p1.length + 1) := by
      refine evalsCast (evalsMono h2 (by simp)) ?_; congr 1; funext tp; cases tp <;> simp
    -- 3. graph 1 (delimited)
    let h3 := Classical.choice (evals_graph false g1 p2 [])
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at h3
    -- 4. graph 2 (raw)
    let h4 := Classical.choice (evals_graph true g2 [] (delimit (encodeGraph (gadget g1))).reverse)
    simp only [↓reduceIte] at h4
    -- 5. revOut
    have houtRev : (encodeGraph (gadget g2)).reverse ++ (delimit (encodeGraph (gadget g1))).reverse = out.reverse := by
      rw [hout, List.reverse_append]
    let h5 := Classical.choice (evals_revOut out.reverse ({ outRev := out.reverse } : Mem).toStk rfl)
    have h4' : EvalsToInTime machine.step
        (cfg (.parseDim true) ({ src := p2, outRev := (delimit (encodeGraph (gadget g1))).reverse } : Mem).toStk)
        (some (cfg .revOut ({ outRev := out.reverse } : Mem).toStk)) (graphStepCost g2.n) := by
      refine evalsCast h4 ?_; congr 1; funext tp; cases tp <;> first | exact houtRev | rfl
    have hhalt : (⟨none, false, Function.update (Function.update ({ outRev := out.reverse } : Mem).toStk .outRev [])
        .out (out.reverse.reverse ++ ({ outRev := out.reverse } : Mem).toStk .out)⟩ : Config) =
        haltList machine out := by
      unfold haltList machine; dsimp only; congr 1; funext tp; cases tp <;> simp
    have h5' := evalsCast h5 hhalt
    have hinit : initList machine (inp.map (Equiv.refl Bool).invFun) = cfg .unwrapG1 ({ src := inp } : Mem).toStk := by
      unfold initList machine cfg; dsimp only; congr 1; funext tp; cases tp <;> simp
    have hout_map : out.map (Equiv.refl Bool).invFun = out := by simp
    have hhalt2 : haltList machine (out.map (Equiv.refl Bool).invFun) = haltList machine out :=
      congrArg (haltList machine) (List.map_id out)
    change EvalsToInTime machine.step (initList machine (inp.map (Equiv.refl Bool).invFun))
      (some (haltList machine (out.map (Equiv.refl Bool).invFun))) _
    rw [hinit, hhalt2]
    have hall := evalsTrans h1' (evalsTrans h2' (evalsTrans h3 (evalsTrans h4' h5')))
    refine evalsMono hall ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, sq, List.length_reverse]
    change (p1.length + 1) + ((p1.length + 1) + (graphStepCost g1.n + (graphStepCost g2.n + (out.length + 1)))) ≤
      150000 * (inp.length * inp.length) + 600000 * inp.length + 1000000
    have hL1 : g1.n * g1.n + 1 ≤ p1.length := length_encodeGraph_ge g1
    have hL2 : g2.n * g2.n + 1 ≤ p2.length := length_encodeGraph_ge g2
    have hLinp : inp.length = 2 * p1.length + 1 + p2.length := by
      rw [hinp, List.length_append, length_delimit]
    have hn1_le : g1.n ≤ inp.length := by
      have : g1.n ≤ g1.n * g1.n := Nat.le_mul_self g1.n
      omega
    have hn2_le : g2.n ≤ inp.length := by
      have : g2.n ≤ g2.n * g2.n := Nat.le_mul_self g2.n
      omega
    have hn1_sq : g1.n * g1.n ≤ inp.length := by omega
    have hn2_sq : g2.n * g2.n ≤ inp.length := by omega
    have houtLen : out.length ≤ 2 * ((64 * g1.n + 126) * (64 * g1.n + 126) + 2 * (64 * g1.n + 126) + 1) + 1 +
        ((64 * g2.n + 126) * (64 * g2.n + 126) + 2 * (64 * g2.n + 126) + 1) := by
      rw [hout, List.length_append, length_delimit]
      have ho1 := length_encodeGraph_le (gadget g1)
      have ho2 := length_encodeGraph_le (gadget g2)
      have hn1g : (gadget g1).n = 64 * g1.n + 126 := rfl
      have hn2g : (gadget g2).n = 64 * g2.n + 126 := rfl
      rw [hn1g] at ho1; rw [hn2g] at ho2
      omega
    have hsq1 : (64 * g1.n + 126) * (64 * g1.n + 126) = 4096 * (g1.n * g1.n) + 16128 * g1.n + 15876 := by ring
    have hsq2 : (64 * g2.n + 126) * (64 * g2.n + 126) = 4096 * (g2.n * g2.n) + 16128 * g2.n + 15876 := by ring
    have hg1c : graphStepCost g1.n = 60000 * (g1.n * g1.n) + 250000 * g1.n + 400000 := by unfold graphStepCost; ring
    have hg2c : graphStepCost g2.n = 60000 * (g2.n * g2.n) + 250000 * g2.n + 400000 := by unfold graphStepCost; ring
    have hLinp_le : inp.length ≤ inp.length * inp.length := Nat.le_mul_self inp.length
    omega

end OMA_wpc_gi_R1_H1

namespace CompTM2

open Turing

inductive CompΛ (Λ₁ Λ₂ : Type) : Type
  | run1 (l : Λ₁)
  | copy1
  | copy2
  | run2 (l : Λ₂)
  deriving DecidableEq

instance {Λ₁ Λ₂ : Type} [Fintype Λ₁] [Fintype Λ₂] : Fintype (CompΛ Λ₁ Λ₂) :=
  Fintype.ofEquiv (Λ₁ ⊕ Unit ⊕ Unit ⊕ Λ₂)
    { toFun := fun
        | Sum.inl l => CompΛ.run1 l
        | Sum.inr (Sum.inl ()) => CompΛ.copy1
        | Sum.inr (Sum.inr (Sum.inl ())) => CompΛ.copy2
        | Sum.inr (Sum.inr (Sum.inr l)) => CompΛ.run2 l
      invFun := fun
        | CompΛ.run1 l => Sum.inl l
        | CompΛ.copy1 => Sum.inr (Sum.inl ())
        | CompΛ.copy2 => Sum.inr (Sum.inr (Sum.inl ()))
        | CompΛ.run2 l => Sum.inr (Sum.inr (Sum.inr l))
      left_inv := by rintro (l | ⟨⟩ | ⟨⟩ | l) <;> rfl
      right_inv := by rintro (l | _ | _ | l) <;> rfl }

section CompDef

variable {α β γ : Type} {a : α → List Bool} {b : β → List Bool} {c : γ → List Bool}
  {f : α → β} {g : β → γ}
  (M₁ : TM2ComputableInPolyTime a b f) (M₂ : TM2ComputableInPolyTime b c g)

abbrev CompK := M₁.tm.K ⊕ M₂.tm.K ⊕ Unit
abbrev Compσ := M₁.tm.σ × M₂.tm.σ × Option Bool

abbrev CompΓ : CompK M₁ M₂ → Type
  | Sum.inl k => M₁.tm.Γ k
  | Sum.inr (Sum.inl k) => M₂.tm.Γ k
  | Sum.inr (Sum.inr ()) => Bool

def liftStmt1 :
    TM2.Stmt M₁.tm.Γ M₁.tm.Λ M₁.tm.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompΛ M₁.tm.Λ M₂.tm.Λ) (Compσ M₁ M₂)
  | .halt => .goto fun _ => CompΛ.copy1
  | .goto l => .goto fun v => CompΛ.run1 (l v.1)
  | .load fn q => .load (fun v => (fn v.1, v.2)) (liftStmt1 q)
  | .peek i fn q => .peek (Sum.inl i) (fun v o => (fn v.1 o, v.2)) (liftStmt1 q)
  | .push i fn q => .push (Sum.inl i) (fun v => fn v.1) (liftStmt1 q)
  | .pop i fn q => .pop (Sum.inl i) (fun v o => (fn v.1 o, v.2)) (liftStmt1 q)
  | .branch p q₁ q₂ => .branch (fun v => p v.1) (liftStmt1 q₁) (liftStmt1 q₂)

def liftStmt2 :
    TM2.Stmt M₂.tm.Γ M₂.tm.Λ M₂.tm.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompΛ M₁.tm.Λ M₂.tm.Λ) (Compσ M₁ M₂)
  | .halt => .halt
  | .goto l => .goto fun v => CompΛ.run2 (l v.2.1)
  | .load fn q => .load (fun v => (v.1, fn v.2.1, v.2.2)) (liftStmt2 q)
  | .peek i fn q =>
      .peek (Sum.inr (Sum.inl i)) (fun v o => (v.1, fn v.2.1 o, v.2.2)) (liftStmt2 q)
  | .push i fn q => .push (Sum.inr (Sum.inl i)) (fun v => fn v.2.1) (liftStmt2 q)
  | .pop i fn q =>
      .pop (Sum.inr (Sum.inl i)) (fun v o => (v.1, fn v.2.1 o, v.2.2)) (liftStmt2 q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (liftStmt2 q₁) (liftStmt2 q₂)

def compKDecEq : DecidableEq (CompK M₁ M₂) := by
  letI := M₁.tm.kDecidableEq
  letI := M₂.tm.kDecidableEq
  infer_instance

abbrev compTM : FinTM2 where
  K := CompK M₁ M₂
  kDecidableEq := compKDecEq M₁ M₂
  kFin := by
    letI := M₁.tm.kFin
    letI := M₂.tm.kFin
    infer_instance
  k₀ := Sum.inl M₁.tm.k₀
  k₁ := Sum.inr (Sum.inl M₂.tm.k₁)
  Γ := CompΓ M₁ M₂
  Λ := CompΛ M₁.tm.Λ M₂.tm.Λ
  main := CompΛ.run1 M₁.tm.main
  ΛFin := by
    letI := M₁.tm.ΛFin
    letI := M₂.tm.ΛFin
    infer_instance
  σ := Compσ M₁ M₂
  initialState := (M₁.tm.initialState, M₂.tm.initialState, none)
  σFin := by
    letI := M₁.tm.σFin
    letI := M₂.tm.σFin
    infer_instance
  Γk₀Fin := M₁.tm.Γk₀Fin
  m
    | CompΛ.run1 l => liftStmt1 M₁ M₂ (M₁.tm.m l)
    | CompΛ.copy1 =>
        .pop (Sum.inl M₁.tm.k₁) (fun v o => (v.1, v.2.1, o.map M₁.outputAlphabet)) <|
          .branch (fun v => v.2.2.isSome)
            (.push (Sum.inr (Sum.inr ())) (fun v => v.2.2.getD false) (.goto fun _ => CompΛ.copy1))
            (.goto fun _ => CompΛ.copy2)
    | CompΛ.copy2 =>
        .pop (Sum.inr (Sum.inr ())) (fun v o => (v.1, v.2.1, o)) <|
          .branch (fun v => v.2.2.isSome)
            (.push (Sum.inr (Sum.inl M₂.tm.k₀))
              (fun v => M₂.inputAlphabet.symm (v.2.2.getD false)) (.goto fun _ => CompΛ.copy2))
            (.goto fun _ => CompΛ.run2 M₂.tm.main)
    | CompΛ.run2 l => liftStmt2 M₁ M₂ (M₂.tm.m l)

end CompDef

section Sim

variable {α β γ : Type} {a : α → List Bool} {b : β → List Bool} {c : γ → List Bool}
  {f : α → β} {g : β → γ}
  (M₁ : TM2ComputableInPolyTime a b f) (M₂ : TM2ComputableInPolyTime b c g)

def embedStk1 (S : ∀ k, List (M₁.tm.Γ k)) : ∀ k, List (CompΓ M₁ M₂ k)
  | Sum.inl k => S k
  | Sum.inr (Sum.inl _) => []
  | Sum.inr (Sum.inr ()) => []

def embed1 (cfg : M₁.tm.Cfg) : (compTM M₁ M₂).Cfg where
  l := match cfg.l with
    | some l => some (CompΛ.run1 l)
    | none => some CompΛ.copy1
  var := (cfg.var, M₂.tm.initialState, none)
  stk := embedStk1 M₁ M₂ cfg.stk

lemma update_embedStk1 (S : ∀ k, List (M₁.tm.Γ k)) (i : M₁.tm.K) (v : List (M₁.tm.Γ i)) :
    @Function.update (CompK M₁ M₂) (fun k => List (CompΓ M₁ M₂ k))
      (compKDecEq M₁ M₂) (embedStk1 M₁ M₂ S) (Sum.inl i) v =
      embedStk1 M₁ M₂ (@Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k))
        M₁.tm.kDecidableEq S i v) := by
  let : DecidableEq (CompK M₁ M₂) := compKDecEq M₁ M₂
  let : DecidableEq M₁.tm.K := M₁.tm.kDecidableEq
  funext k
  cases k with
  | inl j =>
    by_cases h : j = i
    · subst h
      rw [Function.update_self, embedStk1, Function.update_self]
    · rw [Function.update_of_ne (by simp [h]), embedStk1, embedStk1, Function.update_of_ne h]
  | inr j =>
    rw [Function.update_of_ne (by simp)]
    cases j <;> rfl

lemma stepAux_liftStmt1 (q : TM2.Stmt M₁.tm.Γ M₁.tm.Λ M₁.tm.σ)
    (v : M₁.tm.σ) (S : ∀ k, List (M₁.tm.Γ k)) :
    @TM2.stepAux (CompK M₁ M₂) (CompΓ M₁ M₂) (CompΛ M₁.tm.Λ M₂.tm.Λ) (Compσ M₁ M₂)
      (compKDecEq M₁ M₂) (liftStmt1 M₁ M₂ q)
      (v, M₂.tm.initialState, none) (embedStk1 M₁ M₂ S) =
      embed1 M₁ M₂ (@TM2.stepAux M₁.tm.K M₁.tm.Γ M₁.tm.Λ M₁.tm.σ
        M₁.tm.kDecidableEq q v S) := by
  induction q generalizing v S with
  | halt => rfl
  | goto l => rfl
  | load fn q ih => exact ih (fn v) S
  | peek i fn q ih => exact ih (fn v (S i).head?) S
  | push i fn q ih =>
    simp only [liftStmt1, TM2.stepAux]
    rw [update_embedStk1]
    exact ih v _
  | pop i fn q ih =>
    simp only [liftStmt1, TM2.stepAux]
    rw [update_embedStk1]
    exact ih (fn v (S i).head?) _
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt1, TM2.stepAux]
    cases p v
    · exact ih₂ v S
    · exact ih₁ v S

lemma run_sim1 (s : ℕ) (cfg d : M₁.tm.Cfg)
    (h : (flip bind M₁.tm.step)^[s] (some cfg) = some d) :
    (flip bind (compTM M₁ M₂).step)^[s] (some (embed1 M₁ M₂ cfg)) = some (embed1 M₁ M₂ d) := by
  induction s generalizing cfg with
  | zero =>
    change some cfg = some d at h
    cases Option.some.inj h
    rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases cfg with ⟨_ | l, v, S⟩
    · have hz : (flip bind M₁.tm.step)^[s] none = none :=
        Function.iterate_fixed (f := flip bind M₁.tm.step) (x := none) rfl s
      change (flip bind M₁.tm.step)^[s] none = some d at h
      rw [hz] at h
      contradiction
    · change (flip bind M₁.tm.step)^[s] (some (TM2.stepAux (M₁.tm.m l) v S)) = some d at h
      have hs : (compTM M₁ M₂).step (embed1 M₁ M₂ ⟨some l, v, S⟩) =
          some (embed1 M₁ M₂ (TM2.stepAux (M₁.tm.m l) v S)) := by
        show some (TM2.stepAux (liftStmt1 M₁ M₂ (M₁.tm.m l)) (v, M₂.tm.initialState, none) (embedStk1 M₁ M₂ S)) = _
        exact congrArg some (stepAux_liftStmt1 M₁ M₂ (M₁.tm.m l) v S)
      have hbind : flip bind (compTM M₁ M₂).step (some (embed1 M₁ M₂ ⟨some l, v, S⟩)) =
          (compTM M₁ M₂).step (embed1 M₁ M₂ ⟨some l, v, S⟩) := rfl
      rw [hbind, hs]
      exact ih _ h

def embedStk2 (S : ∀ k, List (M₂.tm.Γ k)) : ∀ k, List (CompΓ M₁ M₂ k)
  | Sum.inl _ => []
  | Sum.inr (Sum.inl k) => S k
  | Sum.inr (Sum.inr ()) => []

def embed2 (cfg : M₂.tm.Cfg) : (compTM M₁ M₂).Cfg where
  l := cfg.l.map CompΛ.run2
  var := (M₁.tm.initialState, cfg.var, none)
  stk := embedStk2 M₁ M₂ cfg.stk

lemma update_embedStk2 (S : ∀ k, List (M₂.tm.Γ k)) (i : M₂.tm.K) (v : List (M₂.tm.Γ i)) :
    @Function.update (CompK M₁ M₂) (fun k => List (CompΓ M₁ M₂ k))
      (compKDecEq M₁ M₂) (embedStk2 M₁ M₂ S) (Sum.inr (Sum.inl i)) v =
      embedStk2 M₁ M₂ (@Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k))
        M₂.tm.kDecidableEq S i v) := by
  let : DecidableEq (CompK M₁ M₂) := compKDecEq M₁ M₂
  let : DecidableEq M₂.tm.K := M₂.tm.kDecidableEq
  funext k
  cases k with
  | inl j =>
    rw [Function.update_of_ne (by simp)]
    rfl
  | inr j =>
    cases j with
    | inl j =>
      by_cases h : j = i
      · subst h
        rw [Function.update_self, embedStk2, Function.update_self]
      · rw [Function.update_of_ne (by simp [h]), embedStk2, embedStk2, Function.update_of_ne h]
    | inr j =>
      cases j
      rw [Function.update_of_ne (by simp)]
      rfl

lemma stepAux_liftStmt2 (q : TM2.Stmt M₂.tm.Γ M₂.tm.Λ M₂.tm.σ)
    (v : M₂.tm.σ) (S : ∀ k, List (M₂.tm.Γ k)) :
    @TM2.stepAux (CompK M₁ M₂) (CompΓ M₁ M₂) (CompΛ M₁.tm.Λ M₂.tm.Λ) (Compσ M₁ M₂)
      (compKDecEq M₁ M₂) (liftStmt2 M₁ M₂ q)
      (M₁.tm.initialState, v, none) (embedStk2 M₁ M₂ S) =
      embed2 M₁ M₂ (@TM2.stepAux M₂.tm.K M₂.tm.Γ M₂.tm.Λ M₂.tm.σ
        M₂.tm.kDecidableEq q v S) := by
  induction q generalizing v S with
  | halt => rfl
  | goto l => rfl
  | load fn q ih => exact ih (fn v) S
  | peek i fn q ih => exact ih (fn v (S i).head?) S
  | push i fn q ih =>
    simp only [liftStmt2, TM2.stepAux]
    rw [update_embedStk2]
    exact ih v _
  | pop i fn q ih =>
    simp only [liftStmt2, TM2.stepAux]
    rw [update_embedStk2]
    exact ih (fn v (S i).head?) _
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt2, TM2.stepAux]
    cases p v
    · exact ih₂ v S
    · exact ih₁ v S

lemma run_sim2 (s : ℕ) (cfg d : M₂.tm.Cfg)
    (h : (flip bind M₂.tm.step)^[s] (some cfg) = some d) :
    (flip bind (compTM M₁ M₂).step)^[s] (some (embed2 M₁ M₂ cfg)) = some (embed2 M₁ M₂ d) := by
  induction s generalizing cfg with
  | zero =>
    change some cfg = some d at h
    cases Option.some.inj h
    rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases cfg with ⟨_ | l, v, S⟩
    · have hz : (flip bind M₂.tm.step)^[s] none = none :=
        Function.iterate_fixed (f := flip bind M₂.tm.step) (x := none) rfl s
      change (flip bind M₂.tm.step)^[s] none = some d at h
      rw [hz] at h
      contradiction
    · change (flip bind M₂.tm.step)^[s] (some (TM2.stepAux (M₂.tm.m l) v S)) = some d at h
      have hs : (compTM M₁ M₂).step (embed2 M₁ M₂ ⟨some l, v, S⟩) =
          some (embed2 M₁ M₂ (TM2.stepAux (M₂.tm.m l) v S)) := by
        show some (TM2.stepAux (liftStmt2 M₁ M₂ (M₂.tm.m l)) (M₁.tm.initialState, v, none) (embedStk2 M₁ M₂ S)) = _
        exact congrArg some (stepAux_liftStmt2 M₁ M₂ (M₂.tm.m l) v S)
      have hbind : flip bind (compTM M₁ M₂).step (some (embed2 M₁ M₂ ⟨some l, v, S⟩)) =
          (compTM M₁ M₂).step (embed2 M₁ M₂ ⟨some l, v, S⟩) := rfl
      rw [hbind, hs]
      exact ih _ h

end Sim

section CopyAndMain

variable {α β γ : Type} {a : α → List Bool} {b : β → List Bool} {c : γ → List Bool}
  {f : α → β} {g : β → γ}
  (M₁ : TM2ComputableInPolyTime a b f) (M₂ : TM2ComputableInPolyTime b c g)

def stkCopy1 (xs acc : List Bool) : ∀ k, List (CompΓ M₁ M₂ k)
  | Sum.inl k =>
      @dite _ (k = M₁.tm.k₁) (M₁.tm.kDecidableEq k M₁.tm.k₁)
        (fun h => h ▸ xs.map M₁.outputAlphabet.invFun) (fun _ => [])
  | Sum.inr (Sum.inl _) => []
  | Sum.inr (Sum.inr ()) => acc

def stkCopy2 (tmp dst : List Bool) : ∀ k, List (CompΓ M₁ M₂ k)
  | Sum.inl _ => []
  | Sum.inr (Sum.inl k) =>
      @dite _ (k = M₂.tm.k₀) (M₂.tm.kDecidableEq k M₂.tm.k₀)
        (fun h => h ▸ dst.map M₂.inputAlphabet.invFun) (fun _ => [])
  | Sum.inr (Sum.inr ()) => tmp

lemma run_copy1 (xs acc : List Bool) (o : Option Bool) :
    (flip bind (compTM M₁ M₂).step)^[xs.length + 1]
      (some ⟨some CompΛ.copy1, (M₁.tm.initialState, M₂.tm.initialState, o),
        stkCopy1 M₁ M₂ xs acc⟩) =
      some ⟨some CompΛ.copy2, (M₁.tm.initialState, M₂.tm.initialState, none),
        stkCopy2 M₁ M₂ (xs.reverse ++ acc) []⟩ := by
  induction xs generalizing acc o with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip, Option.bind_some,
      List.reverse_nil, List.nil_append]
    change some (@TM2.stepAux (CompK M₁ M₂) (CompΓ M₁ M₂) _ _ (compKDecEq M₁ M₂) _ _ _) = _
    simp only [TM2.stepAux, stkCopy1, dite_true, List.map_nil, List.head?_nil, Option.map_none,
      Option.isSome_none, cond_false]
    let : DecidableEq (CompK M₁ M₂) := compKDecEq M₁ M₂
    congr 1; congr 1
    funext k
    cases k with
    | inl j =>
      by_cases h : j = M₁.tm.k₁
      · subst h; rw [Function.update_self]; simp [stkCopy2]
      · rw [Function.update_of_ne (by simp [h])]; simp [stkCopy1, stkCopy2, h]
    | inr j =>
      rw [Function.update_of_ne (by simp)]
      cases j with
      | inl j =>
        by_cases h : j = M₂.tm.k₀
        · subst h; simp [stkCopy1, stkCopy2]
        · simp [stkCopy1, stkCopy2, h]
      | inr j => cases j; rfl
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hstep : (compTM M₁ M₂).step
        ⟨some CompΛ.copy1, (M₁.tm.initialState, M₂.tm.initialState, o),
          stkCopy1 M₁ M₂ (x :: xs) acc⟩ =
        some ⟨some CompΛ.copy1, (M₁.tm.initialState, M₂.tm.initialState, some x),
          stkCopy1 M₁ M₂ xs (x :: acc)⟩ := by
      change some (@TM2.stepAux (CompK M₁ M₂) (CompΓ M₁ M₂) _ _ (compKDecEq M₁ M₂) _ _ _) = _
      simp only [TM2.stepAux, stkCopy1, dite_true, List.map_cons, List.head?_cons, Option.map_some,
        Equiv.invFun_as_coe, Equiv.apply_symm_apply, Option.isSome_some, cond_true,
        Option.getD_some, List.tail_cons]
      let : DecidableEq (CompK M₁ M₂) := compKDecEq M₁ M₂
      congr 1; congr 1
      funext k
      cases k with
      | inl j =>
        rw [Function.update_of_ne (by simp)]
        by_cases h : j = M₁.tm.k₁
        · subst h; rw [Function.update_self]; simp [stkCopy1]
        · rw [Function.update_of_ne (by simp [h])]; simp [stkCopy1, h]
      | inr j =>
        cases j with
        | inl j =>
          rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]; rfl
        | inr j =>
          cases j; rw [Function.update_self, Function.update_of_ne (by simp)]; rfl
    have hbind : flip bind (compTM M₁ M₂).step
        (some ⟨some CompΛ.copy1, (M₁.tm.initialState, M₂.tm.initialState, o),
          stkCopy1 M₁ M₂ (x :: xs) acc⟩) =
        (compTM M₁ M₂).step ⟨some CompΛ.copy1, (M₁.tm.initialState, M₂.tm.initialState, o),
          stkCopy1 M₁ M₂ (x :: xs) acc⟩ := rfl
    rw [hbind, hstep, ih (x :: acc) (some x)]
    simp [List.reverse_cons, List.append_assoc]

lemma run_copy2 (tmp dst : List Bool) (o : Option Bool) :
    (flip bind (compTM M₁ M₂).step)^[tmp.length + 1]
      (some ⟨some CompΛ.copy2, (M₁.tm.initialState, M₂.tm.initialState, o),
        stkCopy2 M₁ M₂ tmp dst⟩) =
      some (embed2 M₁ M₂ (initList M₂.tm ((tmp.reverse ++ dst).map M₂.inputAlphabet.invFun))) := by
  induction tmp generalizing dst o with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip, Option.bind_some,
      List.reverse_nil, List.nil_append]
    change some (@TM2.stepAux (CompK M₁ M₂) (CompΓ M₁ M₂) _ _ (compKDecEq M₁ M₂) _ _ _) = _
    simp only [TM2.stepAux, stkCopy2, List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
    let : DecidableEq (CompK M₁ M₂) := compKDecEq M₁ M₂
    congr 1; simp only [embed2, initList, Option.map_some]
    congr 1
    funext k
    cases k with
    | inl j => rw [Function.update_of_ne (by simp)]; rfl
    | inr j =>
      cases j with
      | inl j =>
        rw [Function.update_of_ne (by simp)]
        by_cases h : j = M₂.tm.k₀
        · subst h; simp [stkCopy2, embedStk2]
        · simp [stkCopy2, embedStk2, h]
      | inr j => cases j; rw [Function.update_self]; rfl
  | cons x tmp ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hstep : (compTM M₁ M₂).step
        ⟨some CompΛ.copy2, (M₁.tm.initialState, M₂.tm.initialState, o),
          stkCopy2 M₁ M₂ (x :: tmp) dst⟩ =
        some ⟨some CompΛ.copy2, (M₁.tm.initialState, M₂.tm.initialState, some x),
          stkCopy2 M₁ M₂ tmp (x :: dst)⟩ := by
      change some (@TM2.stepAux (CompK M₁ M₂) (CompΓ M₁ M₂) _ _ (compKDecEq M₁ M₂) _ _ _) = _
      simp only [TM2.stepAux, stkCopy2, List.head?_cons, Option.isSome_some, cond_true,
        Option.getD_some, List.tail_cons]
      let : DecidableEq (CompK M₁ M₂) := compKDecEq M₁ M₂
      congr 1; congr 1
      funext k
      cases k with
      | inl j => rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]; rfl
      | inr j =>
        cases j with
        | inl j =>
          by_cases h : j = M₂.tm.k₀
          · subst h
            rw [Function.update_self, Function.update_of_ne (by simp)]
            simp [stkCopy2, Equiv.invFun_as_coe]
          · rw [Function.update_of_ne (by simp [h]), Function.update_of_ne (by simp)]
            simp [stkCopy2, h]
        | inr j =>
          cases j; rw [Function.update_of_ne (by simp), Function.update_self]; rfl
    have hbind : flip bind (compTM M₁ M₂).step
        (some ⟨some CompΛ.copy2, (M₁.tm.initialState, M₂.tm.initialState, o),
          stkCopy2 M₁ M₂ (x :: tmp) dst⟩) =
        (compTM M₁ M₂).step ⟨some CompΛ.copy2, (M₁.tm.initialState, M₂.tm.initialState, o),
          stkCopy2 M₁ M₂ (x :: tmp) dst⟩ := rfl
    rw [hbind, hstep, ih (x :: dst) (some x)]
    simp [List.reverse_cons, List.append_assoc]

end CopyAndMain

private lemma local_growth {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (q : TM2.Stmt Γ Λ σ) (k : K) :
    ∃ B : ℕ, ∀ v S, ((TM2.stepAux q v S).stk k).length ≤ (S k).length + B := by
  induction q with
  | halt => exact ⟨0, fun _ _ => le_rfl⟩
  | goto _ => exact ⟨0, fun _ _ => le_rfl⟩
  | load fn _ ih => obtain ⟨B, h⟩ := ih; exact ⟨B, fun v S => h (fn v) S⟩
  | peek i fn _ ih => obtain ⟨B, h⟩ := ih; exact ⟨B, fun v S => h (fn v (S i).head?) S⟩
  | branch p _ _ hl hr =>
    obtain ⟨a, ha⟩ := hl
    obtain ⟨b, hb⟩ := hr
    refine ⟨max a b, fun v S => ?_⟩
    simp only [TM2.stepAux]
    cases p v
    · exact (hb v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ha v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | push i fn _ ih =>
    obtain ⟨B, h⟩ := ih
    refine ⟨B + 1, fun v S => (h v (Function.update S i (fn v :: S i))).trans ?_⟩
    by_cases e : k = i
    · subst k; simp only [Function.update_self, List.length_cons]; omega
    · rw [Function.update_of_ne e]; omega
  | pop i fn _ ih =>
    obtain ⟨B, h⟩ := ih
    refine ⟨B, fun v S => (h (fn v (S i).head?) (Function.update S i (S i).tail)).trans ?_⟩
    by_cases e : k = i
    · subst k; simp
    · rw [Function.update_of_ne e]

private lemma output_len_bound {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (M : TM2ComputableInPolyTime ea eb f) :
    ∃ Q : Polynomial ℕ, ∀ x : α, (eb (f x)).length ≤ Q.eval (ea x).length := by
  let m := M.tm
  letI : DecidableEq m.K := m.kDecidableEq
  letI : Fintype m.Λ := m.ΛFin
  choose cost hcost using fun l : m.Λ => local_growth (m.m l) m.k₁
  let B := Finset.univ.sup cost
  have run_bound (s : ℕ) (cfg d : m.Cfg)
      (he : (flip bind m.step)^[s] (some cfg) = some d) :
      (d.stk m.k₁).length ≤ (cfg.stk m.k₁).length + s * B := by
    induction s generalizing cfg with
    | zero =>
      change some cfg = some d at he
      simp [Option.some.inj he]
    | succ s ih =>
      rw [Function.iterate_succ_apply] at he
      rcases cfg with ⟨_ | l, v, S⟩
      · have hz : (flip bind m.step)^[s] none = none :=
          Function.iterate_fixed (f := flip bind m.step) (x := none) rfl s
        change (flip bind m.step)^[s] none = some d at he
        rw [hz] at he
        contradiction
      · have hr := ih (TM2.stepAux (m.m l) v S) he
        have hc := hcost l v S
        have hl : cost l ≤ B := Finset.le_sup (f := cost) (Finset.mem_univ l)
        dsimp only
        rw [Nat.succ_mul]
        omega
  refine ⟨Polynomial.X + M.time * Polynomial.C B, fun x => ?_⟩
  let r := M.outputsFun x
  have hh := run_bound r.steps (initList m ((ea x).map M.inputAlphabet.invFun))
    (haltList m ((eb (f x)).map M.outputAlphabet.invFun)) r.evals_in_steps
  have ho : (haltList m ((eb (f x)).map M.outputAlphabet.invFun)).stk m.k₁ =
      (eb (f x)).map M.outputAlphabet.invFun := by simp [haltList]
  have hi (k : m.K) (xs : List (m.Γ m.k₀)) : ((initList m xs).stk k).length ≤ xs.length := by
    by_cases e : k = m.k₀
    · subst k; simp [initList]
    · simp [initList, e]
  have h0 := hi m.k₁ ((ea x).map M.inputAlphabet.invFun)
  rw [List.length_map] at h0
  rw [ho, List.length_map] at hh
  have ht : r.steps * B ≤ M.time.eval (ea x).length * B := Nat.mul_le_mul_right _ r.steps_le_m
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  omega

private lemma poly_mono (P : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) : P.eval m ≤ P.eval n := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

theorem tm2_poly_comp {α β γ : Type} {a : α → List Bool} {b : β → List Bool} {c : γ → List Bool}
    {f : α → β} {g : β → γ}
    (M₁ : TM2ComputableInPolyTime a b f) (M₂ : TM2ComputableInPolyTime b c g) :
    Nonempty (TM2ComputableInPolyTime a c (fun x => g (f x))) := by
  obtain ⟨Q, hQ⟩ := output_len_bound M₁
  let T : Polynomial ℕ :=
    M₁.time + Polynomial.C 2 * Q + Polynomial.C 2 + M₂.time.comp Q
  refine ⟨{
    tm := compTM M₁ M₂
    inputAlphabet := M₁.inputAlphabet
    outputAlphabet := M₂.outputAlphabet
    time := T
    outputsFun := fun x => by
      let r₁ := M₁.outputsFun x
      let r₂ := M₂.outputsFun (f x)
      let y := b (f x)
      have hinit : initList (compTM M₁ M₂) ((a x).map M₁.inputAlphabet.invFun) =
          embed1 M₁ M₂ (initList M₁.tm ((a x).map M₁.inputAlphabet.invFun)) := by
        simp only [initList, embed1, compTM]
        congr 1
        funext (k : CompK M₁ M₂)
        cases k with
        | inl j =>
          by_cases h : j = M₁.tm.k₀
          · subst h; simp [embedStk1]
          · simp [embedStk1, h]
        | inr j =>
          cases j <;> simp [embedStk1]
      have hmid : embed1 M₁ M₂ (haltList M₁.tm (y.map M₁.outputAlphabet.invFun)) =
          ⟨some CompΛ.copy1, (M₁.tm.initialState, M₂.tm.initialState, none),
            stkCopy1 M₁ M₂ y []⟩ := by
        simp only [embed1, haltList]
        congr 1
        funext (k : CompK M₁ M₂)
        cases k with
        | inl j =>
          by_cases h : j = M₁.tm.k₁
          · subst h; simp [embedStk1, stkCopy1]
          · simp [embedStk1, stkCopy1, h]
        | inr j => cases j <;> rfl
      have hhalt : embed2 M₁ M₂ (haltList M₂.tm ((c (g (f x))).map M₂.outputAlphabet.invFun)) =
          haltList (compTM M₁ M₂) ((c (g (f x))).map M₂.outputAlphabet.invFun) := by
        simp only [embed2, haltList, Option.map_none, compTM]
        congr 1
        funext (k : CompK M₁ M₂)
        cases k with
        | inl j => simp [embedStk2]
        | inr j =>
          cases j with
          | inl j =>
            by_cases h : j = M₂.tm.k₁
            · subst h; simp [embedStk2]
            · simp [embedStk2, h]
          | inr j => cases j; simp [embedStk2]
      have h1 := run_sim1 M₁ M₂ r₁.steps _ _ r₁.evals_in_steps
      have h2 := run_copy1 M₁ M₂ y [] none
      have h3 := run_copy2 M₁ M₂ y.reverse [] none
      have h4 := run_sim2 M₁ M₂ r₂.steps _ _ r₂.evals_in_steps
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3
      let s1 := y.length + 1
      refine ⟨⟨r₂.steps + (s1 + (s1 + r₁.steps)), ?_⟩, ?_⟩
      · show (flip bind (compTM M₁ M₂).step)^[r₂.steps + (s1 + (s1 + r₁.steps))]
          (some (initList (compTM M₁ M₂) ((a x).map M₁.inputAlphabet.invFun))) =
          some (haltList (compTM M₁ M₂) ((c (g (f x))).map M₂.outputAlphabet.invFun))
        rw [hinit, Function.iterate_add_apply _ r₂.steps,
          Function.iterate_add_apply _ s1,
          Function.iterate_add_apply _ s1, h1, hmid, h2, h3, h4, hhalt]
      · have hle1 : r₁.steps ≤ M₁.time.eval (a x).length := r₁.steps_le_m
        have hley : y.length ≤ Q.eval (a x).length := hQ x
        have hle2 : r₂.steps ≤ (M₂.time.comp Q).eval (a x).length := by
          rw [Polynomial.eval_comp]
          exact r₂.steps_le_m.trans (poly_mono M₂.time hley)
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
  }⟩

end CompTM2

open Computability

section BitstringEncodings

/-- A canonical encoding of a type as bitstrings (`List Bool`).

This is a class version of Mathlib's `Computability.Encoding`, specialized to the
alphabet `Bool`. -/
class BitstringEncoding α extends Computability.Encoding α Bool

namespace BitstringEncoding

variable {α β : Type*}

/-- The encoding function of the canonical `BitstringEncoding` of `α`. -/
def bitEncode [BitstringEncoding α] (a : α) : List Bool := toEncoding.encode a

/-- The decoding function of the canonical `BitstringEncoding` of `α`. -/
def bitDecode [BitstringEncoding α] (l : List Bool) : Option α := toEncoding.decode l

/-- Decoding is a left inverse of encoding. -/
@[simp]
theorem bitDecode_bitEncode [BitstringEncoding α] (a : α) : bitDecode (bitEncode a) = some a :=
  toEncoding.decode_encode a

theorem bitEncode_injective [BitstringEncoding α] :
    Function.Injective (bitEncode : α → List Bool) :=
  (toEncoding (α := α)).encode_injective

/-- Transport a `BitstringEncoding` along an injection `f` with left inverse `g`. -/
abbrev ofLeftInverse [BitstringEncoding β] (f : α → β) (g : β → Option α)
    (h : ∀ x, g (f x) = some x) : BitstringEncoding α where
  encode a := bitEncode (f a)
  decode l := (bitDecode l).bind g
  decode_encode a := by simp [h]

/-  Ground instances -/

/-- `ℕ` is encoded by its (little-endian) binary representation, as in
`Computability.encodeNat`. -/
instance : BitstringEncoding ℕ where
  encode := Computability.encodeNat
  decode l := some (Computability.decodeNat l)
  decode_encode n := congrArg some (Computability.decode_encodeNat n)

/-- `Bool` is encoded as a singleton bitstring. -/
instance : BitstringEncoding Bool where
  encode b := [b]
  decode l := match l with
    | [b] => some b
    | _ => none
  decode_encode _ := rfl

/-  Self-delimiting blocks

To concatenate encodings of multipartite data structures,
we need each piece to announce its own end.
`delimit` writes each payload bit `b` as `true :: b :: ·` and terminates with `false`;
`undelimit` parses one such block off the front of the input. -/

/-- Make a bitstring self-delimiting: each payload bit `b` becomes the two bits
`[true, b]`, and the block is terminated by `false`. -/
def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

/-- Parse one self-delimiting block from the front of the input, returning the payload
and the remaining input. -/
def undelimit : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: input => (undelimit input).map fun p => (b :: p.1, p.2)
  | _ => none

@[simp]
theorem undelimit_delimit (l rest : List Bool) :
    undelimit (delimit l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, undelimit, ih]

@[simp]
theorem length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]; omega

/-- Parse a sequence of self-delimiting blocks, using `fuel` to bound the number of blocks.

This is the auxiliary, fuel-carrying implementation of `undelimitBlocks`; since every block
is nonempty, `input.length` is always enough fuel. -/
def undelimitBlocksAux : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, input =>
    -- `p.1` is the parsed block and `p.2` the remaining input; using projections rather than a
    -- pattern-matching lambda keeps the body free of matchers.
    (undelimit input).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·)

/-- Parse a sequence of self-delimiting blocks off the front of the input.

Since every block is nonempty, `input.length` bounds the number of blocks, so it always
suffices as fuel for `undelimitBlocksAux`. -/
def undelimitBlocks (input : List Bool) : Option (List (List Bool)) :=
  undelimitBlocksAux input.length input

theorem length_le_length_flatten_delimit (l : List (List Bool)) :
    l.length ≤ ((l.map delimit).flatten).length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_delimit]
    omega

private theorem undelimitBlocksAux_flatten_delimit (l : List (List Bool)) (fuel : ℕ)
    (hfuel : l.length ≤ fuel) : undelimitBlocksAux fuel ((l.map delimit).flatten) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons b t ih =>
    rw [List.length_cons] at hfuel
    cases fuel <;> cases b <;> grind [delimit, undelimitBlocksAux, undelimit_delimit]

theorem undelimitBlocks_flatten_delimit (l : List (List Bool)) :
    undelimitBlocks ((l.map delimit).flatten) = some l :=
  undelimitBlocksAux_flatten_delimit l _ (length_le_length_flatten_delimit l)

@[simp]
theorem mapM_bitDecode_map_bitEncode [BitstringEncoding α] (l : List α) :
    (l.map bitEncode).mapM bitDecode = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/-  Derived instances -/

/-- A pair is encoded as a self-delimiting block for the first component followed by the
encoding of the second. -/
instance [BitstringEncoding α] [BitstringEncoding β] : BitstringEncoding (α × β) where
  encode p := delimit (bitEncode p.1) ++ bitEncode p.2
  decode input :=
    match undelimit input with
    | none => none
    | some (block, rest) =>
      match bitDecode block, bitDecode rest with
      | some a, some b => some (a, b)
      | _, _ => none
  decode_encode p := by simp

/-- A list is encoded as the concatenation of self-delimiting blocks for its elements. -/
instance [BitstringEncoding α] : BitstringEncoding (List α) where
  encode l := ((l.map bitEncode).map delimit).flatten
  decode input := (undelimitBlocks input).bind (·.mapM bitDecode)
  decode_encode l := by
    rw [undelimitBlocks_flatten_delimit (l.map bitEncode)]
    exact mapM_bitDecode_map_bitEncode l

/-- A subtype inherits the encoding of the ambient type; decoding additionally checks the
defining predicate. -/
abbrev ofSubtype {p : α → Prop} [BitstringEncoding α] [DecidablePred p] :
    BitstringEncoding (Subtype p) where
  encode x := bitEncode x.val
  decode input := (bitDecode input).bind fun a => if h : p a then some ⟨a, h⟩ else none
  decode_encode x := by simp [x.property]

/-- `ℕ+` is encoded as the subtype `{n : ℕ // 0 < n}` it is defined to be. -/
instance : BitstringEncoding ℕ+ :=
  ofSubtype (p := fun n : ℕ => 0 < n)

/-- `ℤ` is encoded via the pair `(n.toNat, (-n).toNat)` (one component is always `0`). -/
instance : BitstringEncoding ℤ :=
  ofLeftInverse (fun n : ℤ => (n.toNat, (-n).toNat))
    (fun p => some ((p.1 : ℤ) - (p.2 : ℤ))) (fun n => congrArg some (by dsimp only; omega))

/-- `ℚ` is encoded as its (reduced) numerator-denominator pair. -/
instance : BitstringEncoding ℚ :=
  ofLeftInverse (fun q : ℚ => (q.num, q.den))
    (fun p => some ((p.1 : ℚ) / (p.2 : ℚ))) (fun q => by simp [Rat.num_div_den])

end BitstringEncoding

end BitstringEncodings

open Computability Turing
namespace ComplexityTheory
def IsPolyTimeWithEncoding {α β Γα Γβ : Type} (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (f : α → β) :=
  Nonempty (TM2ComputableInPolyTime ea.encode eb.encode f)

/--
A function is polynomial-time computable when it is `IsPolyTimeWithEncoding`
for the canonical `Bool`-alphabet encodings of its domain and codomain
as given by the `BitstringEncoding` typeclass.
-/
def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α)) (BitstringEncoding.toEncoding (α := β)) f

/-- The identity function is polynomial-time computable. -/
theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (id : α → α) :=
  ⟨Turing.idComputableInPolyTime BitstringEncoding.bitEncode⟩
end ComplexityTheory


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/429658331daccea06b9dd313aeff7900bbfc092d/proofs/Arxiv.2610.08796.exists_isPolyTime_bayesNash.R2.H2.R1.H1.R1.H3.lean
/-
MIT License

Copyright (c) 2026 Robert Thomas Collins and contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the 'Software'), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/

section
namespace PolyTimeLib
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
local instance instKFin (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin
private lemma iterate_bind_none {σ : Type*} (step : σ → Option σ) (t : ℕ) :
    (flip bind step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih
private lemma flip_bind_some {σ : Type*} (step : σ → Option σ) (x : σ) :
    flip bind step (some x) = step x := rfl
private def stmtPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0
private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1
      exact h1
  | load a q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases p v
    · simp only [Bool.cond_false]
      have h2 := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have h1 := ih₁ v S
      omega
  | goto _ =>
    simp [stmtPushes]
  | halt =>
    simp [stmtPushes]
private def maxPushes (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => stmtPushes (tm.m l)
private lemma evals_stk_length_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * maxPushes tm := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval
    rcases c with ⟨l_opt, v, S⟩
    rcases l_opt with _ | l
    · change (flip bind tm.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval
      cases heval
    · change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l) v S)) = some c' at heval
      have hrec := ih (TM2.stepAux (tm.m l) v S) heval
      have hstep := stepAux_stk_length_le (tm.m l) v S k
      have hle : stmtPushes (tm.m l) ≤ maxPushes tm :=
        Finset.le_sup (f := fun l : tm.Λ => stmtPushes (tm.m l)) (Finset.mem_univ l)
      dsimp only
      rw [Nat.succ_mul]
      omega
private lemma initList_stk_length_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  by_cases hk : k = tm.k₀
  · subst hk
    simp [initList]
  · simp [initList, hk]
private lemma haltList_stk_k1 (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (haltList tm L).stk tm.k₁ = L := by
  simp [haltList]
private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)
private def delimitRevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimitRevAux rest (true :: b :: acc)
private lemma delimitRevAux_append (xs ys acc : List Bool) :
    delimitRevAux (xs ++ ys) acc = delimitRevAux ys (delimitRevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: b :: acc)
private lemma delimitRevAux_reverse (L acc : List Bool) :
    delimitRevAux L.reverse (false :: acc) = delimit L ++ acc := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimitRevAux_append, ih, delimitRevAux, delimit,
      List.cons_append]
/-- Deterministic tape transfers often agree on control and registers by reduction.
Only the finitely many stack contents require inspection. -/
private theorem stackAgreement {K Λ σ : Type*} {Γ : K → Type*} {x y : TM2.Cfg Γ Λ σ}
    (hl : x.l = y.l) (hv : x.var = y.var) (hs : ∀ i, x.stk i = y.stk i) :
    some x = some y := by
  cases x
  cases y
  simp_all
  exact funext hs

/-- Lifting a successful single step suffices to lift any successful finite run. -/
private theorem simulateSteps {X Y : Type*} {src : X → Option X} {dst : Y → Option Y}
    (embed : X → Y) (one : ∀ x y, src x = some y → dst (embed x) = some (embed y))
    {n : ℕ} {x y : X} (run : (flip bind src)^[n] (some x) = some y) :
    (flip bind dst)^[n] (some (embed x)) = some (embed y) := by
  induction n generalizing x with
  | zero => cases run; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,flip_bind_some] at run ⊢
    cases h : src x with
    | none => rw [h,iterate_bind_none] at run; cases run
    | some z => rw [one x z h]; exact ih (h ▸ run)

section
variable {K K' L L' V V' : Type} {Γ : K' → Type}
variable (slot : K → K') (label : L → L') (get : V' → V) (put : V' → V → V')
  (finish : TM2.Stmt Γ L' V')

/-- Embed a machine instruction into the larger register and stack space. -/
private def liftInstruction :
    TM2.Stmt (fun k => Γ (slot k)) L V → TM2.Stmt Γ L' V'
  | .push k f s => .push (slot k) (fun v => f (get v)) (liftInstruction s)
  | .peek k f s => .peek (slot k) (fun v o => put v (f (get v) o)) (liftInstruction s)
  | .pop k f s => .pop (slot k) (fun v o => put v (f (get v) o)) (liftInstruction s)
  | .load f s => .load (fun v => put v (f (get v))) (liftInstruction s)
  | .branch p s t => .branch (fun v => p (get v)) (liftInstruction s) (liftInstruction t)
  | .goto f => .goto (fun v => label (f (get v)))
  | .halt => finish

private theorem liftInstruction_correct [DecidableEq K] [DecidableEq K']
    (pack : V → V') (target : Option L → Option L')
    (mem : (∀ k, List (Γ (slot k))) → ∀ i, List (Γ i))
    (readVar : ∀ v, get (pack v) = v) (writeVar : ∀ v w, put (pack v) w = pack w)
    (readMem : ∀ s k, mem s (slot k) = s k)
    (writeMem : ∀ s k w, Function.update (mem s) (slot k) w = mem (Function.update s k w))
    (jump : ∀ l, target (some l) = some (label l))
    (stop : ∀ v s, TM2.stepAux finish (pack v) (mem s) = ⟨target none,pack v,mem s⟩)
    (q : TM2.Stmt (fun k => Γ (slot k)) L V) (v : V) (s : ∀ k, List (Γ (slot k))) :
    TM2.stepAux (liftInstruction slot label get put finish q) (pack v) (mem s) =
      (fun c : TM2.Cfg (fun k => Γ (slot k)) L V => ⟨target c.l,pack c.var,mem c.stk⟩)
        (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,readMem,writeMem] using ih v (Function.update s k (f v :: s k))
  | peek k f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,readMem,writeVar] using ih (f v (s k).head?) s
  | pop k f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,readMem,writeMem,writeVar] using ih (f v (s k).head?) (Function.update s k (s k).tail)
  | load f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,writeVar] using ih (f v) s
  | branch p q t ih jt =>
    simp only [liftInstruction,TM2.stepAux,readVar]
    cases p v <;> first | exact jt v s | exact ih v s
  | goto f => simp only [liftInstruction,TM2.stepAux,readVar,jump]
  | halt => exact stop v s
end

private abbrev fstTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 1)))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 2))))
          .halt)
private abbrev mkFstCfg (l : Option (Fin 3)) (v : Option Bool) (s0 s1 : List Bool) :
    fstTM.Cfg :=
  ⟨l, v, fun i => if i = 0 then s0 else s1⟩
/-- Read one symbol and push it to the accumulator on each transition. -/
private theorem reverseScan {X : Type} (step : X → Option X)
    (scan : List Bool → List Bool → X) (exit : List Bool → X)
    (empty : ∀ acc, step (scan [] acc) = some (exit acc))
    (next : ∀ b xs acc, step (scan (b::xs) acc) = some (scan xs (b::acc)))
    (xs acc : List Bool) :
    (flip bind step)^[xs.length+1] (some (scan xs acc)) = some (exit (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil,zero_add,Function.iterate_one,flip_bind_some]
    exact empty acc
  | cons b xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply,flip_bind_some,next,ih]
    simp [List.reverse_cons,List.append_assoc]
private lemma fst_phase0 (xs rest acc : List Bool) :
    (flip bind fstTM.step)^[xs.length + 1] (some (mkFstCfg (some 0) none (delimit xs ++ rest) acc)) =
      some (mkFstCfg (some 1) none rest (xs.reverse ++ acc)) := by
  apply reverseScan fstTM.step (fun xs acc => mkFstCfg (some 0) none (delimit xs ++ rest) acc) (fun acc => mkFstCfg (some 1) none rest acc)
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma fst_phase1 (rest s1 : List Bool) :
    (flip bind fstTM.step)^[rest.length + 1] (some (mkFstCfg (some 1) none rest s1)) =
      some (mkFstCfg (some 2) none [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b rest ih =>
    have hstep : fstTM.step (mkFstCfg (some 1) none (b :: rest) s1) =
        some (mkFstCfg (some 1) none rest s1) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
private lemma fst_phase2 (zs acc : List Bool) :
    (flip bind fstTM.step)^[zs.length + 1] (some (mkFstCfg (some 2) none acc zs)) =
      some (mkFstCfg none none (zs.reverse ++ acc) []) := by
  apply reverseScan fstTM.step (fun zs acc => mkFstCfg (some 2) none acc zs) (fun acc => mkFstCfg none none acc [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  refine ⟨{
    tm := fstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime fstTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun X))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList fstTM (delimit X ++ U) = mkFstCfg (some 0) none (delimit X ++ U) [] := rfl
  have hhalt : mkFstCfg none none X [] = haltList fstTM X := rfl
  have hp0 := fst_phase0 X U []
  rw [List.append_nil] at hp0
  have hp1 := fst_phase1 U X.reverse
  have hp2 := fst_phase2 X.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp2
  let e0 : EvalsTo fstTM.step (initList fstTM (delimit X ++ U))
      (some (mkFstCfg (some 1) none U X.reverse)) := ⟨X.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo fstTM.step (mkFstCfg (some 1) none U X.reverse)
      (some (mkFstCfg (some 2) none [] X.reverse)) := ⟨U.length + 1, hp1⟩
  let e2 : EvalsTo fstTM.step (mkFstCfg (some 2) none [] X.reverse)
      (some (haltList fstTM X)) := ⟨X.reverse.length + 1, hp2⟩
  let eAll := EvalsTo.trans fstTM.step _ _ _ e0 (EvalsTo.trans fstTM.step _ _ _ e1 e2)
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
  rw [List.length_reverse, List.length_append, length_delimit]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
private abbrev dropFirstTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ _ => none)
      (.pop () (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop () (fun _ _ => none)
            (.pop () (fun _ _ => none)
              (.goto (fun _ => ()))))
          (.load (fun _ => none) .halt)))
private abbrev mkDropCfg (l : Option Unit) (s : List Bool) : dropFirstTM.Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma dropFirst_eval (xs u v : List Bool) :
    (flip bind dropFirstTM.step)^[xs.length + 1]
      (some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v))) =
      some (mkDropCfg none (delimit u ++ v)) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : dropFirstTM.step
        (mkDropCfg (some ()) (delimit (delimit (b :: xs) ++ u) ++ v)) =
        some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_dropFirst {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ] :
    IsPolyTime (fun p : (α × β) × γ => (p.1.2, p.2)) := by
  refine ⟨{
    tm := dropFirstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1.1
  let U : List Bool := bitEncode p.1.2
  let V : List Bool := bitEncode p.2
  change TM2OutputsInTime dropFirstTM
    (List.map (Equiv.refl Bool).invFun (delimit (delimit X ++ U) ++ V))
    (some (List.map (Equiv.refl Bool).invFun (delimit U ++ V)))
    ((Polynomial.X + Polynomial.C 1).eval (delimit (delimit X ++ U) ++ V).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList dropFirstTM (delimit (delimit X ++ U) ++ V) =
      mkDropCfg (some ()) (delimit (delimit X ++ U) ++ V) := rfl
  have hhalt : mkDropCfg none (delimit U ++ V) = haltList dropFirstTM (delimit U ++ V) := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact dropFirst_eval X U V⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega
lemma bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
lemma bitEncode_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl
lemma bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl
lemma bitEncode_singleton {α : Type} [BitstringEncoding α] (a : α) :
    bitEncode [a] = delimit (bitEncode a) := by
  simp [bitEncode_cons, bitEncode_nil]
lemma bitEncode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, bitEncode_cons, ih, List.append_assoc]
lemma list_length_le_bitEncode_length {α : Type} [BitstringEncoding α] (xs : List α) :
    xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons]
    omega
lemma elem_bitEncode_le_list_bitEncode {α : Type} [BitstringEncoding α]
    {a : α} {xs : List α} (ha : a ∈ xs) :
    (bitEncode a).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp ha with rfl | hmem
    · omega
    · have h1 := ih hmem; omega
private def evalsInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩
private abbrev sndTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ o => o)
      (.branch (fun v => v.getD false)
        (.pop () (fun _ _ => none) (.goto (fun _ => ())))
        (.load (fun _ => none) .halt))
private abbrev mkSndCfg (l : Option Unit) (s : List Bool) : sndTM.Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma snd_eval (xs u : List Bool) :
    (flip bind sndTM.step)^[xs.length + 1] (some (mkSndCfg (some ()) (delimit xs ++ u))) =
      some (mkSndCfg none u) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : sndTM.step (mkSndCfg (some ()) (delimit (b :: xs) ++ u)) =
        some (mkSndCfg (some ()) (delimit xs ++ u)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine ⟨{
    tm := sndTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime sndTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun U))
    ((Polynomial.X + Polynomial.C 1).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList sndTM (delimit X ++ U) = mkSndCfg (some ()) (delimit X ++ U) := rfl
  have hhalt : mkSndCfg none U = haltList sndTM U := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact snd_eval X U⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega
private def pushFoldrStmt (zs : List Bool) :
    TM2.Stmt (fun _ : Unit => Bool) (Fin 2) (Option Bool) :=
  zs.foldr (fun b q => .push () (fun _ => b) q) .halt
private lemma stepAux_pushFoldr (zs : List Bool) (S : Unit → List Bool) :
    TM2.stepAux (pushFoldrStmt zs) none S = ⟨none, none, fun _ => zs.reverse ++ S ()⟩ := by
  induction zs generalizing S with
  | nil =>
    simp only [pushFoldrStmt, List.foldr_nil, TM2.stepAux, List.reverse_nil, List.nil_append]
  | cons b zs ih =>
    rw [pushFoldrStmt, List.foldr_cons]
    change TM2.stepAux (.push () (fun _ => b) (pushFoldrStmt zs)) none S = _
    rw [TM2.stepAux, ih]
    simp only [Function.update_self, List.reverse_cons, List.append_assoc, List.singleton_append]
private abbrev constTM (w : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop () (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 0)))
          (.goto (fun _ => 1)))
    | 1 => pushFoldrStmt w.reverse
private abbrev mkConstCfg (w : List Bool) (l : Option (Fin 2)) (s : List Bool) : (constTM w).Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma constTM_drain (w xs : List Bool) :
    (flip bind (constTM w).step)^[xs.length + 1] (some (mkConstCfg w (some 0) xs)) =
      some (mkConstCfg w (some 1) []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro u; cases u; rfl
  | cons b xs ih =>
    have hstep : (constTM w).step (mkConstCfg w (some 0) (b :: xs)) =
        some (mkConstCfg w (some 0) xs) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro u; cases u; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  let W : List Bool := bitEncode c
  refine ⟨{
    tm := constTM W
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let L : List Bool := bitEncode x
  change TM2OutputsInTime (constTM W) (List.map (Equiv.refl Bool).invFun L)
    (some (List.map (Equiv.refl Bool).invFun W))
    ((Polynomial.X + Polynomial.C 2).eval L.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (constTM W) L = mkConstCfg W (some 0) L := rfl
  have hhalt : mkConstCfg W none W = haltList (constTM W) W := rfl
  have hp0 := constTM_drain W L
  rw [← hinit] at hp0
  have hp1 : (flip bind (constTM W).step)^[1] (some (mkConstCfg W (some 1) [])) =
      some (haltList (constTM W) W) := by
    rw [Function.iterate_one, flip_bind_some]
    change some (TM2.stepAux (pushFoldrStmt W.reverse) none (fun _ => [])) = _
    rw [stepAux_pushFoldr, List.reverse_reverse, List.append_nil]
    exact congrArg some hhalt
  let eAll := EvalsTo.trans (constTM W).step _ _ _ ⟨L.length + 1, hp0⟩ ⟨1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
private abbrev singletonTM (tag : Bool) : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 0))))
          (if tag then .push 0 (fun _ => false) (.push 0 (fun _ => false) (.push 0 (fun _ => true) (.push 0 (fun _ => false) (.goto (fun _ => 1))))) else .push 0 (fun _ => false) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.push 0 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          .halt)
private abbrev mkSingCfg (tag : Bool) (l : Option (Fin 2)) (s0 s1 : List Bool) : (singletonTM tag).Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma sing_p0 (tag : Bool) (xs acc : List Bool) :
    (flip bind (singletonTM tag).step)^[xs.length + 1] (some (mkSingCfg tag (some 0) xs acc)) =
      some (mkSingCfg tag (some 1) (false :: (if tag then [true,false,false] else [])) (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step (singletonTM tag).m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    cases tag <;> simp only [Bool.false_eq_true, singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil,
      Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and] <;> funext i <;> fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : (singletonTM tag).step (mkSingCfg tag (some 0) (b :: xs) acc) =
        some (mkSingCfg tag (some 0) xs (b :: acc)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma sing_p1 (tag : Bool) (rs acc : List Bool) :
    (flip bind (singletonTM tag).step)^[rs.length + 1] (some (mkSingCfg tag (some 1) acc rs)) =
      some (mkSingCfg tag none (delimitRevAux rs acc) []) := by
  induction rs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b rs ih =>
    have hstep : (singletonTM tag).step (mkSingCfg tag (some 1) acc (b :: rs)) =
        some (mkSingCfg tag (some 1) (true :: b :: acc) rs) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih, delimitRevAux]
private theorem delimitedOutput {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (tag : Bool) (f : α → β) (h : ∀ x, bitEncode (f x) = delimit (bitEncode x) ++ (if tag then [true,false,false] else [])) :
    IsPolyTime f := by
  refine ⟨{
    tm := singletonTM tag
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let X : List Bool := bitEncode x
  change TM2OutputsInTime (singletonTM tag) (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (f x))))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval X.length)
  rw [h x]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (singletonTM tag) X = mkSingCfg tag (some 0) X [] := rfl
  have hhalt : mkSingCfg tag none (delimit X ++ (if tag then [true,false,false] else [])) [] = haltList (singletonTM tag) (delimit X ++ (if tag then [true,false,false] else [])) := rfl
  have hp0 := sing_p0 tag X []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := sing_p1 tag X.reverse (false :: (if tag then [true,false,false] else []))
  rw [delimitRevAux_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans (singletonTM tag).step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega
theorem isPolyTime_singleton {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => [x]) :=
  delimitedOutput false _ (fun x => by simp [bitEncode_singleton])
private structure FoldData where
  tmI : FinTM2
  tmS : FinTM2
  inI : tmI.Γ tmI.k₀ ≃ Bool
  outI : tmI.Γ tmI.k₁ ≃ Bool
  inS : tmS.Γ tmS.k₀ ≃ Bool
  outS : tmS.Γ tmS.k₁ ≃ Bool
private abbrev FoldData.FK (C : FoldData) : Type := Fin 5 ⊕ C.tmI.K ⊕ C.tmS.K
private abbrev FoldData.FΛ (C : FoldData) : Type := Fin 12 ⊕ C.tmI.Λ ⊕ C.tmS.Λ
private abbrev FoldData.Fσ (C : FoldData) : Type := Option Bool × C.tmI.σ × C.tmS.σ
private abbrev FoldData.fΓ (C : FoldData) : C.FK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl ki) => C.tmI.Γ ki
  | Sum.inr (Sum.inr ks) => C.tmS.Γ ks
private def FoldData.liftI (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ :=
  liftInstruction (Γ:=C.fΓ) (fun k => Sum.inr (Sum.inl k)) (fun k => Sum.inr (Sum.inl k)) (fun v => v.2.1) (fun v w => (v.1,w,v.2.2)) (.goto (fun _ => next))
private def FoldData.liftS (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ :=
  liftInstruction (Γ:=C.fΓ) (fun k => Sum.inr (Sum.inr k)) (fun k => Sum.inr (Sum.inr k)) (fun v => v.2.2) (fun v w => (v.1,v.2.1,w)) (.goto (fun _ => next))
private def FoldData.fStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 1) (fun v => v.1.getD false)
            (.push (Sum.inl 4) (fun v => v.1.getD false)
              (.load (fun v => (none, v.2.1, v.2.2))
                (.goto (fun _ => Sum.inl 0))))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 1))))
  | Sum.inl 1 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inl C.tmI.k₀)) (fun v => C.inI.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inl C.tmI.main))))
  | Sum.inl 2 =>
    .pop (Sum.inr (Sum.inl C.tmI.k₁)) (fun v o => (o.map C.outI.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .peek (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 4)))
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 10))))
  | Sum.inl 4 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 3) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 4)))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 5))))
  | Sum.inl 5 =>
    .pop (Sum.inl 3) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 5))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.goto (fun _ => Sum.inl 6))))
  | Sum.inl 6 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 6)))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.goto (fun _ => Sum.inl 7)))))
  | Sum.inl 7 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 4) (fun v => v.1.getD false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
            (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
              (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                  (.load (fun v => (none, v.2.1, v.2.2))
                    (.goto (fun _ => Sum.inl 7))))))))
        (.goto (fun _ => Sum.inl 8)))
  | Sum.inl 8 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 8))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmS.main))))
  | Sum.inl 9 =>
    .pop (Sum.inr (Sum.inr C.tmS.k₁)) (fun v o => (o.map C.outS.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 9))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 10 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 10)))
        (.goto (fun _ => Sum.inl 11)))
  | Sum.inl 11 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 0) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 11))))
        .halt)
  | Sum.inr (Sum.inl li) => C.liftI (Sum.inl 2) (C.tmI.m li)
  | Sum.inr (Sum.inr ls) => C.liftS (Sum.inl 9) (C.tmS.m ls)
private abbrev FoldData.fTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 0
  Γ := C.fΓ
  Λ := C.FΛ
  main := Sum.inl 0
  σ := C.Fσ
  initialState := (none, C.tmI.initialState, C.tmS.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := C.fStmt
private abbrev FoldData.mkCfg (C : FoldData) (l : Option C.FΛ) (v : C.Fσ)
    (S : ∀ k : C.FK, List (C.fΓ k)) : C.fTM.Cfg :=
  ⟨l, v, S⟩
private abbrev FoldData.initVar (C : FoldData) : C.Fσ :=
  (none, C.tmI.initialState, C.tmS.initialState)
@[simp]
private def FoldData.mergeI (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Si : ∀ ki, List (C.tmI.Γ ki)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inl ki) => Si ki
  | other => baseStk other
private def FoldData.embedI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmI.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some li => some (Sum.inr (Sum.inl li))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeI baseStk c.stk)
private lemma fold_stepAux_liftI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ) (vi : C.tmI.σ) (Si : ∀ ki, List (C.tmI.Γ ki)) :
    TM2.stepAux (C.liftI next q) (v1, vi, v3) (C.mergeI baseStk Si) =
      C.embedI next v1 v3 baseStk (TM2.stepAux q vi Si) := by
  have run := liftInstruction_correct (Γ:=C.fΓ) (K:=C.tmI.K) (L:=C.tmI.Λ) (L':=C.FΛ) (V:=C.tmI.σ) (V':=C.Fσ) (fun k => Sum.inr (Sum.inl k)) (fun k => Sum.inr (Sum.inl k)) (fun v => v.2.1) (fun v w => (v.1,w,v.2.2)) (.goto (fun _ => next))
    (fun v => (v1,v,v3)) (fun l => match l with | none => some next | some i => some (Sum.inr (Sum.inl i))) (C.mergeI baseStk) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (by
      intro s k w
      funext i
      rcases i with (_ | j | _) <;> simp) (fun _ => rfl) (fun _ _ => rfl) q vi Si
  refine run.trans ?_
  generalize TM2.stepAux q vi Si = cfg
  rcases cfg with ⟨_ | l,v,s⟩ <;> rfl
private lemma fold_sim_tmI (C : FoldData) (prog : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ)
    (body : ∀ l, prog (.inr (.inl l)) = C.liftI (.inl 2) (C.tmI.m l)) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmI.Cfg)
    (heval : (flip bind C.tmI.step)^[s] (some c) = some c') :
    (flip bind (TM2.step prog))^[s] (some (C.embedI (Sum.inl 2) v1 v3 baseStk c)) =
      some (C.embedI (Sum.inl 2) v1 v3 baseStk c') := by

  refine simulateSteps (C.embedI (Sum.inl 2) v1 v3 baseStk) ?_ heval
  rintro ⟨_ | li,vi,Si⟩ y h
  · cases h
  · cases h
    change some (TM2.stepAux (prog _) _ _) = _
    rw [body]
    exact congrArg some (fold_stepAux_liftI C (Sum.inl 2) v1 v3 baseStk (C.tmI.m li) vi Si)
@[simp]
private def FoldData.mergeS (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Ss : ∀ ks, List (C.tmS.Γ ks)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inr ks) => Ss ks
  | other => baseStk other
private def FoldData.embedS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmS.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some ls => some (Sum.inr (Sum.inr ls))
      | none => some next)
    (v1, v2, c.var)
    (C.mergeS baseStk c.stk)
private lemma fold_stepAux_liftS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ) (vs : C.tmS.σ) (Ss : ∀ ks, List (C.tmS.Γ ks)) :
    TM2.stepAux (C.liftS next q) (v1, v2, vs) (C.mergeS baseStk Ss) =
      C.embedS next v1 v2 baseStk (TM2.stepAux q vs Ss) := by
  have run := liftInstruction_correct (Γ:=C.fΓ) (K:=C.tmS.K) (L:=C.tmS.Λ) (L':=C.FΛ) (V:=C.tmS.σ) (V':=C.Fσ) (fun k => Sum.inr (Sum.inr k)) (fun k => Sum.inr (Sum.inr k)) (fun v => v.2.2) (fun v w => (v.1,v.2.1,w)) (.goto (fun _ => next))
    (fun v => (v1,v2,v)) (fun l => match l with | none => some next | some i => some (Sum.inr (Sum.inr i))) (C.mergeS baseStk) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (by
      intro s k w
      funext i
      rcases i with (_ | _ | j) <;> simp) (fun _ => rfl) (fun _ _ => rfl) q vs Ss
  refine run.trans ?_
  generalize TM2.stepAux q vs Ss = cfg
  rcases cfg with ⟨_ | l,v,s⟩ <;> rfl
private lemma fold_sim_tmS (C : FoldData) (prog : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ)
    (body : ∀ l, prog (.inr (.inr l)) = C.liftS (.inl 9) (C.tmS.m l)) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmS.Cfg)
    (heval : (flip bind C.tmS.step)^[s] (some c) = some c') :
    (flip bind (TM2.step prog))^[s] (some (C.embedS (Sum.inl 9) v1 v2 baseStk c)) =
      some (C.embedS (Sum.inl 9) v1 v2 baseStk c') := by

  refine simulateSteps (C.embedS (Sum.inl 9) v1 v2 baseStk) ?_ heval
  rintro ⟨_ | ls,vs,Ss⟩ y h
  · cases h
  · cases h
    change some (TM2.stepAux (prog _) _ _) = _
    rw [body]
    exact congrArg some (fold_stepAux_liftS C (Sum.inl 9) v1 v2 baseStk (C.tmS.m ls) vs Ss)
private abbrev Word := List Bool
private inductive PortBlock where
  | idle
  | input (bits : Word)
  | output (bits : Word)

private def PortBlock.stacks (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (output : M.Γ M.k₁ ≃ Bool) :
    PortBlock → ∀ k, List (M.Γ k)
  | .idle => fun _ => []
  | .input w => (initList M (w.map input.invFun)).stk
  | .output w => (haltList M (w.map output.invFun)).stk

private def FoldData.frame (C : FoldData) (pc : Option C.FΛ) (a b c d e : Word)
    (i s : PortBlock := .idle) : C.fTM.Cfg :=
  C.mkCfg pc C.initVar fun
    | .inl j => match j with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e
    | .inr (.inl k) => i.stacks C.tmI C.inI C.outI k
    | .inr (.inr k) => s.stacks C.tmS C.inS C.outS k

/-- The saved words describe the caller's stacks while a block is transferred. -/
private inductive BlockPhase where
  | saveContext (tail : Word)
  | loadInit (tail context : Word)
  | readInit (tail context : Word)
  | takeItem (tail context acc : Word)
  | loadItem (tail context acc : Word)
  | loadAcc (tail context args : Word)
  | loadContext (tail args : Word)
  | restoreContext (tail args : Word)
  | readStep (tail context : Word)
  | clearContext (acc : Word)
  | giveResult

private def FoldData.scanning (C : FoldData) (p : BlockPhase) (unread seen : Word) : C.fTM.Cfg :=
  match p with
  | .saveContext t => C.frame (some (.inl 0)) (delimit unread ++ t) seen [] [] seen
  | .loadInit t a => C.frame (some (.inl 1)) t a [] [] unread (.input seen) .idle
  | .readInit t a => C.frame (some (.inl 2)) t a seen [] [] (.output unread) .idle
  | .takeItem t a b => C.frame (some (.inl 4)) (delimit unread ++ t) a b seen []
  | .loadItem t a b => C.frame (some (.inl 5)) t a b unread [] .idle (.input seen)
  | .loadAcc t a args => C.frame (some (.inl 6)) t a unread [] [] .idle
      (.input (seen.flatMap (fun b => [true,b]) ++ args))
  | .loadContext t args => C.frame (some (.inl 7)) t unread [] [] seen .idle
      (.input (seen.flatMap (fun b => [true,true,true,b]) ++ args))
  | .restoreContext t args => C.frame (some (.inl 8)) t seen [] [] unread .idle (.input args)
  | .readStep t a => C.frame (some (.inl 9)) t a seen [] [] .idle (.output unread)
  | .clearContext acc => C.frame (some (.inl 10)) [] unread acc [] []
  | .giveResult => C.frame (some (.inl 11)) seen [] unread [] []

private def FoldData.afterBlock (C : FoldData) (p : BlockPhase) (seen : Word) : C.fTM.Cfg :=
  match p with
  | .saveContext t => C.frame (some (.inl 1)) t seen [] [] seen
  | .loadInit t a => C.frame (some (.inr (.inl C.tmI.main))) t a [] [] [] (.input seen) .idle
  | .readInit t a => C.frame (some (.inl 3)) t a seen [] []
  | .takeItem t a b => C.frame (some (.inl 5)) t a b seen []
  | .loadItem t a b => C.frame (some (.inl 6)) t a b [] [] .idle (.input (false::seen))
  | .loadAcc t a args => C.frame (some (.inl 7)) t a [] [] [] .idle
      (.input (true::false::(seen.flatMap (fun b => [true,b]) ++ args)))
  | .loadContext t args => C.frame (some (.inl 8)) t [] [] [] seen .idle
      (.input (seen.flatMap (fun b => [true,true,true,b]) ++ args))
  | .restoreContext t args => C.frame (some (.inr (.inr C.tmS.main))) t seen [] [] [] .idle (.input args)
  | .readStep t a => C.frame (some (.inl 3)) t a seen [] []
  | .clearContext acc => C.frame (some (.inl 11)) [] [] acc [] []
  | .giveResult => C.frame none seen [] [] [] []

private theorem FoldData.finishBlock (C : FoldData) (p : BlockPhase) (seen : Word) :
    C.fTM.step (C.scanning p [] seen) = some (C.afterBlock p seen) := by
  cases p <;>
    simp [FoldData.scanning,FoldData.afterBlock,FoldData.frame, PortBlock.stacks,
      initList,haltList,FoldData.fTM,FoldData.fStmt,TM2.step,TM2.stepAux,delimit,
      FoldData.mkCfg,FoldData.initVar] <;>
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j)
  all_goals solve
    | (fin_cases j <;> rfl)
    | (by_cases h : j = C.tmI.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmI.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
private theorem FoldData.moreBlock (C : FoldData) (p : BlockPhase) (b : Bool) (xs seen : Word) :
    C.fTM.step (C.scanning p (b::xs) seen) = some (C.scanning p xs (b::seen)) := by
  cases p <;>
    simp [FoldData.scanning,FoldData.frame, PortBlock.stacks,
      initList,haltList,FoldData.fTM,FoldData.fStmt,TM2.step,TM2.stepAux,delimit,
      FoldData.mkCfg,FoldData.initVar] <;>
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j)
  all_goals solve
    | (fin_cases j <;> rfl)
    | (by_cases h : j = C.tmI.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmI.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
private theorem FoldData.moveBlock (C : FoldData) (p : BlockPhase) (xs : Word) :
    (flip bind C.fTM.step)^[xs.length+1] (some (C.scanning p xs [])) =
      some (C.afterBlock p xs.reverse) := by
  simpa only [List.append_nil] using reverseScan C.fTM.step (C.scanning p) (C.afterBlock p)
    (C.finishBlock p) (fun b ys acc => C.moreBlock p b ys acc) xs []
private theorem callBlock {M : FinTM2} {X : Type} {host : X → Option X}
    (embed : M.Cfg → X) (simulate : ∀ n a b,
      (flip bind M.step)^[n] (some a) = some b →
      (flip bind host)^[n] (some (embed a)) = some (embed b))
    {u v clock} (run : TM2OutputsInTime M u (some v) clock) {entry ret : X}
    (enter : entry = embed (initList M u)) (leave : embed (haltList M v) = ret) :
    (flip bind host)^[run.steps] (some entry) = some ret := by
  rw [enter,← leave]
  exact simulate _ _ _ run.evals_in_steps

private theorem joinBlock {X : Type} {f : X → Option X} {x y z : X} {n m : ℕ}
    (a : (flip bind f)^[n] (some x) = some y) (b : (flip bind f)^[m] (some y) = some z) :
    (flip bind f)^[m+n] (some x) = some z := by rw [Function.iterate_add_apply,a,b]

private theorem FoldData.callInit (C : FoldData) (t a u v : Word) {clock}
    (run : TM2OutputsInTime C.tmI (u.map C.inI.invFun) (some (v.map C.outI.invFun)) clock) :
    (flip bind C.fTM.step)^[run.steps] (some (C.afterBlock (.loadInit t a) u)) =
      some (C.scanning (.readInit t a) v []) := by
  let base := (C.afterBlock (.loadInit t a) u).stk
  refine callBlock (C.embedI (.inl 2) none C.tmS.initialState base)
    (fold_sim_tmI C C.fStmt (fun _ => rfl) none C.tmS.initialState base) run ?_ ?_
  all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j) <;> rfl

private theorem FoldData.callStep (C : FoldData) (t a u v : Word) {clock}
    (run : TM2OutputsInTime C.tmS (u.map C.inS.invFun) (some (v.map C.outS.invFun)) clock) :
    (flip bind C.fTM.step)^[run.steps] (some (C.afterBlock (.restoreContext t u) a)) =
      some (C.scanning (.readStep t a) v []) := by
  let base := (C.afterBlock (.restoreContext t u) a).stk
  refine callBlock (C.embedS (.inl 9) none C.tmI.initialState base)
    (fold_sim_tmS C C.fStmt (fun _ => rfl) none C.tmI.initialState base) run ?_ ?_
  all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j) <;> rfl

private def FoldData.loopCfg (C : FoldData) (a t b : Word) :=
  C.frame (some (.inl 3)) t a.reverse b.reverse [] []

private theorem FoldData.beginFold (C : FoldData) (a gs b : Word) {clock}
    (run : TM2OutputsInTime C.tmI (a.map C.inI.invFun) (some (b.map C.outI.invFun)) clock) :
    (flip bind C.fTM.step)^[b.length+1 + (run.steps + (a.reverse.length+1 + (a.length+1)))]
      (some (initList C.fTM (delimit a ++ gs))) = some (C.loopCfg a gs b) := by
  have h0 := C.moveBlock (.saveContext gs) a
  have h1 := C.moveBlock (.loadInit gs a.reverse) a.reverse
  have h2 := C.moveBlock (.readInit gs a.reverse) b
  have hi := C.callInit gs a.reverse a b run
  simp only [List.reverse_reverse] at h1
  have start : initList C.fTM (delimit a ++ gs) = C.scanning (.saveContext gs) a [] := by
    apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro k; rcases k with (i|i|i)
    · fin_cases i <;> rfl
    all_goals simp [initList,FoldData.fTM,FoldData.scanning,FoldData.frame,PortBlock.stacks]
  rw [start]
  apply joinBlock (b:=h2)
  apply joinBlock (b:=hi)
  apply joinBlock h0
  convert h1 using 3
  apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  intro k; rcases k with (j|j|j) <;> try rfl
  by_cases h : j = C.tmI.k₀
  · subst j; simp [FoldData.scanning,FoldData.afterBlock,FoldData.frame,PortBlock.stacks,initList]
  · simp [FoldData.afterBlock,FoldData.scanning,FoldData.frame,
    PortBlock.stacks,initList,h]

private theorem word_delimit (s tail : Word) :
    s.flatMap (fun b => [true,b]) ++ false :: tail = delimit s ++ tail := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [delimit,ih]

private theorem word_pair_delimit (s acc tail : Word) :
    s.flatMap (fun b => [true,true,true,b]) ++ true::false::(delimit acc ++ tail) =
      delimit (delimit s ++ acc) ++ tail := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [delimit,ih]
private theorem FoldData.idleStep (C : FoldData) (l : Option C.FΛ) (a b c d e : Word) :
    C.frame l a b c d e .idle (.input []) = C.frame l a b c d e := by
  apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  intro k; rcases k with (j|j|j) <;> try rfl
  by_cases h : j = C.tmS.k₀
  · subst j; simp [FoldData.frame,PortBlock.stacks,initList]
  · simp [FoldData.frame,PortBlock.stacks,initList,h]

private lemma fold_one_iter (C : FoldData) (ps : Polynomial ℕ) (N M : ℕ)
    (A G rem B B' : Word)
    (hA : A.length ≤ N) (hG : G.length ≤ N) (hB : B.length ≤ M) (hB' : B'.length ≤ M)
    (run : TM2OutputsInTime C.tmS ((delimit (delimit A ++ B) ++ G).map C.inS.invFun)
      (some (B'.map C.outS.invFun)) (ps.eval (delimit (delimit A ++ B) ++ G).length)) :
    Nonempty (EvalsToInTime C.fTM.step (C.loopCfg A (delimit G ++ rem) B)
      (some (C.loopCfg A rem B')) (4*N+2*M+8+ps.eval (5*N+2*M+3))) := by
  have openBlock : (flip bind C.fTM.step)^[1] (some (C.loopCfg A (delimit G ++ rem) B)) =
      some (C.scanning (.takeItem rem A.reverse B.reverse) G []) := by
    rw [Function.iterate_one,flip_bind_some]
    cases G <;> rfl
  let inp := delimit (delimit A ++ B) ++ G
  have take := C.moveBlock (.takeItem rem A.reverse B.reverse) G
  have item := C.moveBlock (.loadItem rem A.reverse B.reverse) G.reverse
  have acc := C.moveBlock (.loadAcc rem A.reverse (false::G)) B.reverse
  have ctx := C.moveBlock (.loadContext rem (true::false::(delimit B ++ G))) A.reverse
  have restore := C.moveBlock (.restoreContext rem inp) A
  have call := C.callStep rem A.reverse inp B' run
  have read := C.moveBlock (.readStep rem A.reverse) B'
  simp only [FoldData.scanning,FoldData.afterBlock,List.reverse_reverse,List.flatMap_nil,
    List.nil_append,word_delimit,word_pair_delimit,FoldData.idleStep] at take item acc ctx restore call read
  have chain := joinBlock (joinBlock (joinBlock (joinBlock (joinBlock (joinBlock
    (joinBlock openBlock take) item) acc) ctx) restore) call) read
  refine ⟨⟨⟨_,chain⟩,?_⟩⟩
  have size : inp.length ≤ 5*N+2*M+3 := by simp only [inp,List.length_append,length_delimit]; omega
  have bound := run.steps_le_m.trans (poly_eval_mono ps size)
  simp only [List.length_reverse]; omega

private theorem FoldData.endFold (C : FoldData) (a b : Word) :
    (flip bind C.fTM.step)^[b.reverse.length+1 + (a.reverse.length+1+1)]
      (some (C.loopCfg a [] b)) = some (haltList C.fTM b) := by
  have firstStep : (flip bind C.fTM.step)^[1] (some (C.loopCfg a [] b)) =
      some (C.scanning (.clearContext b.reverse) a.reverse []) := by rfl
  have clear := C.moveBlock (.clearContext b.reverse) a.reverse
  have copyOut := C.moveBlock .giveResult b.reverse
  simp only [FoldData.scanning,FoldData.afterBlock,List.reverse_reverse] at clear copyOut
  have chain := joinBlock (joinBlock firstStep clear) copyOut
  refine chain.trans (congrArg some ?_)
  apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  intro k; rcases k with (i|i|i)
  · fin_cases i <;> rfl
  all_goals simp [FoldData.frame,PortBlock.stacks,haltList,FoldData.fTM]
theorem isPolyTime_foldlCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {init : α → β} {step : (α × β) × γ → β}
    (hinit : IsPolyTime init) (hstep : IsPolyTime step)
    (B : Polynomial ℕ)
    (hB : ∀ (a : α) (done rem : List γ),
      (bitEncode (done.foldl (fun b g => step ((a, b), g)) (init a))).length ≤
        B.eval (bitEncode (a, done ++ rem)).length) :
    IsPolyTime (fun p : α × List γ => p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)) := by
  rcases hinit with ⟨Mi⟩
  rcases hstep with ⟨Ms⟩
  let C : FoldData := {
    tmI := Mi.tm
    tmS := Ms.tm
    inI := Mi.inputAlphabet
    outI := Mi.outputAlphabet
    inS := Ms.inputAlphabet
    outS := Ms.outputAlphabet
  }
  let polySIn : Polynomial ℕ := Polynomial.C 5 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 3
  let polyIter : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 8 + Ms.time.comp polySIn
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 6 +
      Mi.time + Polynomial.X * polyIter
  have hout : ∀ p : α × List γ, Nonempty (TM2OutputsInTime C.fTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α × List γ)).encode p))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := β)).encode
          (p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α × List γ)).encode p).length)) :=
    fun ⟨a, gs⟩ => by
      let A : List Bool := bitEncode a
      let GS : List Bool := bitEncode gs
      let N : ℕ := (delimit A ++ GS).length
      let M : ℕ := B.eval N
      let fStep := fun (b : β) (g : γ) => step ((a, b), g)
      let res : β := gs.foldl fStep (init a)
      change Nonempty (TM2OutputsInTime C.fTM (List.map (Equiv.refl Bool).invFun (delimit A ++ GS))
        (some (List.map (Equiv.refl Bool).invFun (bitEncode res))) (totalTime.eval N))
      simp only [Equiv.refl, List.map_id]
      have hA_le : A.length ≤ N := by simp only [N, List.length_append, length_delimit]; omega
      have hGS_le : GS.length ≤ N := by simp only [N, List.length_append]; omega
      have hgs_len : gs.length ≤ N := le_trans (list_length_le_bitEncode_length gs) hGS_le
      let B₀ := bitEncode (init a)
      have runI : TM2OutputsInTime C.tmI (A.map C.inI.invFun) (some (B₀.map C.outI.invFun))
          (Mi.time.eval A.length) := Mi.outputsFun a
      have initCost := runI.steps_le_m.trans (poly_eval_mono Mi.time hA_le)
      have hB0_le : B₀.length ≤ M := by
        have h1 := hB a [] gs
        rw [List.nil_append, List.foldl_nil] at h1
        exact h1
      let stepBound := 4 * N + 2 * M + 8 + Ms.time.eval (5 * N + 2 * M + 3)
      have hLoop : ∀ (rem done : List γ), done ++ rem = gs →
          Nonempty (EvalsToInTime C.fTM.step
            (C.loopCfg A (bitEncode rem) (bitEncode (done.foldl fStep (init a))))
            (some (C.loopCfg A [] (bitEncode res)))
            (rem.length * stepBound)) := by
        intro rem
        induction rem with
        | nil =>
          intro done hdone
          rw [List.append_nil] at hdone
          subst hdone
          simp only [bitEncode_nil, List.length_nil, zero_mul]
          exact ⟨EvalsToInTime.refl _ _⟩
        | cons g rem' ih =>
          intro done hdone
          let acc := done.foldl fStep (init a)
          let acc' := (done ++ [g]).foldl fStep (init a)
          have hacc' : acc' = step ((a, acc), g) := by
            simp [acc', acc, fStep]
          have hG_mem : g ∈ gs := by
            rw [← hdone]; exact List.mem_append_right _ List.mem_cons_self
          have hG_le : (bitEncode g).length ≤ N :=
            le_trans (elem_bitEncode_le_list_bitEncode hG_mem) hGS_le
          have hB_cur : (bitEncode acc).length ≤ M := by
            have h1 := hB a done (g :: rem')
            rw [hdone] at h1; exact h1
          have hdone' : (done ++ [g]) ++ rem' = gs := by
            rw [List.append_assoc, List.singleton_append]; exact hdone
          have hB_nxt : (bitEncode acc').length ≤ M := by
            have h1 := hB a (done ++ [g]) rem'
            rw [hdone'] at h1; exact h1
          have hMs_g : TM2OutputsInTime C.tmS
              ((delimit (delimit A ++ bitEncode acc) ++ bitEncode g).map C.inS.invFun)
              (some ((bitEncode acc').map C.outS.invFun))
              (Ms.time.eval (delimit (delimit A ++ bitEncode acc) ++ bitEncode g).length) := by
            rw [hacc']
            exact Ms.outputsFun ((a, acc), g)
          obtain ⟨hone⟩ := fold_one_iter C Ms.time N M A (bitEncode g) (bitEncode rem')
            (bitEncode acc) (bitEncode acc') hA_le hG_le hB_cur hB_nxt hMs_g
          rw [bitEncode_cons]
          obtain ⟨hrest⟩ := ih (done ++ [g]) hdone'
          have hcomb := EvalsToInTime.trans C.fTM.step _ _ _ _ _ hone hrest
          refine ⟨evalsInTime_mono hcomb ?_⟩
          have hmul : (g :: rem').length * stepBound = rem'.length * stepBound + stepBound := by
            rw [List.length_cons]; ring
          rw [hmul]
      obtain ⟨hLoop0⟩ := hLoop gs [] (List.nil_append gs)
      let B_fin := bitEncode res
      have hBfin_le : B_fin.length ≤ M := by
        have h1 := hB a gs []
        rw [List.append_nil] at h1; exact h1
      let eInit : EvalsToInTime C.fTM.step (initList C.fTM (delimit A ++ GS))
          (some (C.loopCfg A GS B₀)) (2*N+M+3+Mi.time.eval N) :=
        ⟨⟨_, C.beginFold A GS B₀ runI⟩, by simp only [List.length_reverse]; omega⟩
      let eEnd : EvalsToInTime C.fTM.step (C.loopCfg A [] B_fin) (some (haltList C.fTM B_fin))
          (N+M+3) := ⟨⟨_,C.endFold A B_fin⟩, by simp only [List.length_reverse]; omega⟩
      let eAll := EvalsToInTime.trans C.fTM.step _ _ _ _ _
        (EvalsToInTime.trans C.fTM.step _ _ _ _ _ eInit hLoop0) eEnd
      refine ⟨evalsInTime_mono eAll ?_⟩
      have hLoopBound : gs.length * stepBound ≤ N * polyIter.eval N := by
        refine Nat.mul_le_mul hgs_len ?_
        simp only [stepBound, polyIter, polySIn, M, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
        omega
      simp only [totalTime, M, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
  exact ⟨{
    tm := C.fTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun p => Classical.choice (hout p)
  }⟩
/-- Composition uses the fold controller's two component banks. After reading the
initializer's output it sends that word directly to the second component. -/
private def FoldData.pipeStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .inl 3 =>
    .pop (.inl 2) (fun v o => (o,v.2))
      (.branch (fun v => v.1.isSome)
        (.push (.inr (.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none,v.2)) (.goto (fun _ => .inl 3))))
        (.goto (fun _ => .inr (.inr C.tmS.main))))
  | .inl 9 => .halt
  | l => C.fStmt l

private abbrev FoldData.pipeTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := .inr (.inl C.tmI.k₀)
  k₁ := .inr (.inr C.tmS.k₁)
  Γ := C.fΓ
  Λ := C.FΛ
  main := .inr (.inl C.tmI.main)
  σ := C.Fσ
  initialState := C.initVar
  Γk₀Fin := C.tmI.Γk₀Fin
  m := C.pipeStmt

private def FoldData.loading (C : FoldData) (xs seen : Word) :=
  C.frame (some (.inl 3)) [] [] xs [] [] .idle (.input seen)

private theorem FoldData.pipeCopy (C : FoldData) (w : Word) :
    (flip bind C.pipeTM.step)^[w.reverse.length+1 + (w.length+1)]
      (some (C.scanning (.readInit [] []) w [])) = some (C.afterBlock (.restoreContext [] w) []) := by
  have read := reverseScan C.pipeTM.step (C.scanning (.readInit [] [])) (C.afterBlock (.readInit [] []))
    (C.finishBlock (.readInit [] [])) (C.moreBlock (.readInit [] [])) w []
  have send := reverseScan C.pipeTM.step C.loading (fun bits => C.afterBlock (.restoreContext [] bits) [])
    (by
      intro seen
      change TM2.step C.pipeStmt _ = _
      simp [FoldData.loading,FoldData.afterBlock,FoldData.frame, PortBlock.stacks,
        initList,FoldData.pipeStmt,TM2.step,TM2.stepAux,FoldData.mkCfg,FoldData.initVar]
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro k; rcases k with (j|j|j) <;> rfl)
    (by
      intro b xs seen
      change TM2.step C.pipeStmt _ = _
      simp [FoldData.loading,FoldData.frame,PortBlock.stacks,initList,FoldData.pipeStmt,
        TM2.step,TM2.stepAux,FoldData.mkCfg,FoldData.initVar]
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro k; rcases k with (j|j|j)
      · fin_cases j <;> rfl
      · rfl
      · by_cases h : j = C.tmS.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]))
    w.reverse []
  simp only [FoldData.afterBlock,FoldData.scanning,FoldData.loading,List.reverse_reverse,List.append_nil,
    FoldData.idleStep] at read send ⊢
  exact joinBlock read send

theorem isPolyTime_comp {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => g (f x)) := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  let C : FoldData := ⟨F.tm,G.tm,F.inputAlphabet,F.outputAlphabet,G.inputAlphabet,G.outputAlphabet⟩
  let P := Polynomial.X + F.time * Polynomial.C (maxPushes F.tm)
  refine ⟨{
    tm := C.pipeTM
    inputAlphabet := F.inputAlphabet
    outputAlphabet := G.outputAlphabet
    time := F.time + Polynomial.C 2 * P + Polynomial.C 3 + G.time.comp P
    outputsFun := fun x => ?_
  }⟩
  let u := bitEncode x
  let w := bitEncode (f x)
  let v := bitEncode (g (f x))
  let rf := F.outputsFun x
  let rg := G.outputsFun (f x)
  have outSize := evals_stk_length_le F.tm rf.steps _ _ rf.evals_in_steps F.tm.k₁
  rw [haltList_stk_k1,List.length_map] at outSize
  have inputSize := initList_stk_length_le F.tm (u.map F.inputAlphabet.invFun) F.tm.k₁
  rw [List.length_map] at inputSize
  have limF := rf.steps_le_m
  have size : w.length ≤ P.eval u.length := by
    have h := Nat.mul_le_mul_right (maxPushes F.tm) limF
    simp only [P,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C]
    change w.length ≤ _ at outSize
    change rf.steps * maxPushes F.tm ≤ F.time.eval u.length * maxPushes F.tm at h
    exact outSize.trans (Nat.add_le_add inputSize h)
  have limG := rg.steps_le_m.trans (poly_eval_mono G.time size)
  let blank : ∀ k : C.FK, List (C.fΓ k) := fun _ => []
  have firstRun : (flip bind C.pipeTM.step)^[rf.steps] (some (initList C.pipeTM (u.map C.inI.invFun))) =
      some (C.scanning (.readInit [] []) w []) := by
    refine callBlock (C.embedI (.inl 2) none C.tmS.initialState blank)
      (fold_sim_tmI C C.pipeStmt (fun _ => rfl) none C.tmS.initialState blank) rf ?_ ?_
    all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
    all_goals intro k; rcases k with (j|j|j)
    all_goals solve
      | rfl
      | (fin_cases j <;> rfl)
      | (by_cases h : j = C.tmI.k₀ <;> (first | subst j; simp [FoldData.pipeTM,initList,FoldData.embedI,blank,C,u] | simp [FoldData.pipeTM,initList,FoldData.embedI,blank,h]))
      | (simp [FoldData.pipeTM,initList,FoldData.embedI,blank]; split <;> rfl)
  have secondRun :
      (flip bind C.pipeTM.step)^[rg.steps] (some (C.afterBlock (.restoreContext [] w) [])) =
        some (C.frame (some (.inl 9)) [] [] [] [] [] .idle (.output v)) := by
    refine callBlock (C.embedS (.inl 9) none C.tmI.initialState blank)
      (fold_sim_tmS C C.pipeStmt (fun _ => rfl) none C.tmI.initialState blank) rg ?_ ?_
    all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
    all_goals intro k; rcases k with (j|j|j) <;> first | rfl | (fin_cases j <;> rfl)
  have halt : (flip bind C.pipeTM.step)^[1] (some (C.frame (some (.inl 9)) [] [] [] [] [] .idle (.output v))) =
      some (haltList C.pipeTM (v.map C.outS.invFun)) := by
    rw [Function.iterate_one]
    change TM2.step C.pipeStmt (C.frame (some (.inl 9)) [] [] [] [] [] .idle (.output v)) = _
    change some (C.frame none [] [] [] [] [] .idle (.output v)) = _
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro k; rcases k with (j|j|j) <;> solve
      | rfl
      | (fin_cases j <;> rfl)
      | (by_cases h : j = C.tmS.k₁ <;> simp [FoldData.frame,FoldData.pipeTM,haltList,PortBlock.stacks,h])
  have total := joinBlock (joinBlock (joinBlock firstRun (C.pipeCopy w)) secondRun) halt
  refine ⟨⟨_,total⟩,?_⟩
  change rf.steps ≤ F.time.eval u.length at limF
  change rg.steps ≤ G.time.eval (P.eval u.length) at limG
  change _ ≤ (F.time + Polynomial.C 2 * P + Polynomial.C 3 + G.time.comp P).eval u.length
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,List.length_reverse]
  omega
end PolyTimeLib
namespace PolyTimeRatLib
open ComplexityTheory BitstringEncoding Turing Computability
theorem isPolyTime_of_bitEncode_eq_cod {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : α → γ} (hg : IsPolyTime g)
    (h : ∀ a, bitEncode (f a) = bitEncode (g a)) : IsPolyTime f := by
  rcases hg with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
  have hout := M.outputsFun a
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [h a]
  exact hout
end PolyTimeRatLib
namespace PolyTimeLib
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
/-- The raw accumulator of the one-element contextual fold has the identity encoding. -/
private structure RawWord where
  bits : List Bool

local instance : BitstringEncoding RawWord where
  encode := RawWord.bits
  decode := fun bs => some ⟨bs⟩
  decode_encode := fun _ => rfl

private lemma outputSize {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) :
    ∃ P : Polynomial ℕ, ∀ x, (bitEncode (f x)).length ≤ P.eval (bitEncode x).length := by
  obtain ⟨M⟩ := hf
  refine ⟨Polynomial.X + M.time * Polynomial.C (maxPushes M.tm), fun x => ?_⟩
  let run := M.outputsFun x
  have h := evals_stk_length_le M.tm run.steps _ _ run.evals_in_steps M.tm.k₁
  rw [haltList_stk_k1, List.length_map] at h
  have h₀ := initList_stk_length_le M.tm ((bitEncode x).map M.inputAlphabet.invFun) M.tm.k₁
  rw [List.length_map] at h₀
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  exact h.trans (Nat.add_le_add h₀ (Nat.mul_le_mul_right _ run.steps_le_m))

/-- Use one iteration to concatenate the self-delimited context and the encoded result.
For arbitrary loop inputs each additional iteration prepends exactly one context block. -/
theorem isPolyTime_pairId {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) : IsPolyTime (fun x => (x, f x)) := by
  let init (x : α) : RawWord := ⟨bitEncode (f x)⟩
  let step (s : (α × RawWord) × Bool) : RawWord := ⟨bitEncode s.1⟩
  have hi : IsPolyTime init := PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod hf (fun _ => rfl)
  have hs : IsPolyTime step := PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod
    (isPolyTime_fst (α:=α × RawWord) (β:=Bool)) (fun _ => rfl)
  obtain ⟨P,hP⟩ := outputSize hf
  have cost := isPolyTime_foldlCtx hi hs (P + Polynomial.X * Polynomial.X) (by
    intro x done rem
    have size (xs : List Bool) (v : RawWord) :
        (xs.foldl (fun b g => step ((x,b),g)) v).bits.length =
          v.bits.length + xs.length * (delimit (bitEncode x)).length := by
      induction xs generalizing v with
      | nil => simp
      | cons a xs ih =>
        rw [List.foldl_cons, ih]
        simp only [step,bitEncode_pair,List.length_append,List.length_cons,Nat.succ_mul]
        change _ + v.bits.length + _ = _
        omega
    let N := (bitEncode (x,done ++ rem)).length
    have hd : (delimit (bitEncode x)).length ≤ N := by simp [N,bitEncode_pair]
    have hx : (bitEncode x).length ≤ N := by rw [length_delimit] at hd; omega
    have hn := list_length_le_bitEncode_length (done ++ rem)
    have hn' : done.length ≤ N := by
      simp only [N,bitEncode_pair,List.length_append] at *
      omega
    change (done.foldl _ (init x)).bits.length ≤ _
    rw [size,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X]
    exact Nat.add_le_add ((hP x).trans (poly_eval_mono P hx)) (Nat.mul_le_mul hn' hd))
  have tagged : IsPolyTime (fun x : α => (x,[false])) :=
    delimitedOutput true (fun x => (x,[false])) (fun _ => rfl)
  exact PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod (isPolyTime_comp tagged cost) (fun _ => rfl)
theorem isPolyTime_pair {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {a : α → β} {b : α → γ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (a x, b x)) := by
  have hp1 : IsPolyTime (fun x => (x, a x)) := isPolyTime_pairId ha
  have hbfst : IsPolyTime (fun p : α × β => b p.1) := isPolyTime_comp isPolyTime_fst hb
  have hp2 : IsPolyTime (fun p : α × β => (p, b p.1)) := isPolyTime_pairId hbfst
  have hp12 : IsPolyTime (fun x => ((x, a x), b x)) := isPolyTime_comp hp1 hp2
  exact isPolyTime_comp hp12 isPolyTime_dropFirst
/-- Apply a binary machine to two independently computed values. -/
theorem combineP {A B C D : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] [BitstringEncoding D] {f : A → B} {g : A → C} {op : B × C → D}
    (hf : IsPolyTime f) (hg : IsPolyTime g) (hop : IsPolyTime op) :
    IsPolyTime (fun a => op (f a,g a)) := isPolyTime_comp (isPolyTime_pair hf hg) hop

/-- A true input bit emits a one-element list. A false bit emits the empty list. -/
private abbrev flagTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ := .pop () (fun _ b => b.getD false) (.branch id
    (.load (fun _ => false) (.push () (fun _ => false) (.push () (fun _ => false)
      (.push () (fun _ => true) .halt)))) .halt)

private theorem flagP : IsPolyTime (fun b : Bool => if b then [false] else []) := by
  refine ⟨{ tm := flagTM, inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl _,
            time := 1, outputsFun := fun b => ⟨⟨1,?_⟩,by simp⟩ }⟩
  cases b <;> rfl

/-- With zero flags the accumulator is the second input. Every flag replaces it
with the first input. Thus one bounded contextual fold selects between them. -/
theorem isPolyTime_select {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  let step (p : ((β × β) × β) × Bool) := p.1.1.1
  have hs : IsPolyTime step := isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
  have fold := isPolyTime_foldlCtx (init:=@Prod.snd β β) isPolyTime_snd hs Polynomial.X (by
    intro x done rem
    obtain ⟨u,v⟩ := x
    have mem (xs : List Bool) (v : β) :
        xs.foldl (fun b g => step (((u,v),b),g)) v = v ∨
        xs.foldl (fun b g => step (((u,v),b),g)) v = u := by
      cases xs with
      | nil => exact Or.inl rfl
      | cons a t =>
        right
        change t.foldl (fun _ _ => u) u = u
        induction t with
        | nil => rfl
        | cons a t ih => exact ih
    rcases mem done v with h | h <;> rw [h] <;>
      simp only [Polynomial.eval_X,bitEncode_pair,List.length_append,length_delimit] <;> omega)
  have run := combineP (isPolyTime_snd (α:=Bool) (β:=β × β))
    (isPolyTime_comp isPolyTime_fst flagP) fold
  convert run using 1
  funext ⟨b,u,v⟩
  cases b <;> rfl
theorem isPolyTime_ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {t e : α → β}
    (hc : IsPolyTime c) (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun x => if c x then t x else e x) :=
  combineP hc (isPolyTime_pair ht he) isPolyTime_select
private theorem consP {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : α × List α => p.1 :: p.2) :=
  PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod isPolyTime_id (fun _ => rfl)

private theorem reverseOntoP {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.2.reverse ++ p.1) := by
  let step (p : (List α × List α) × α) := p.2 :: p.1.2
  have hs : IsPolyTime step := combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst isPolyTime_snd) consP
  have act (xs acc : List α) : xs.foldl (fun v a => a :: v) acc = xs.reverse ++ acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons a l ih => simp [ih, List.append_assoc]
  have rev (xs : List α) : (bitEncode xs.reverse).length = (bitEncode xs).length := by
    induction xs with
    | nil => rfl
    | cons a l ih =>
      simp only [List.reverse_cons,bitEncode_append,bitEncode_cons,bitEncode_nil,List.length_nil,List.length_append,ih]
      omega
  have fold := isPolyTime_foldlCtx (init:=id (α:=List α)) isPolyTime_id hs Polynomial.X (by
    intro x done rem
    change (bitEncode (done.foldl (fun v a => a :: v) x)).length ≤ _
    rw [act]
    simp only [bitEncode_append,List.length_append,rev,Polynomial.eval_X,bitEncode_pair,length_delimit]
    omega)
  simpa only [step,act,id_eq] using fold

theorem isPolyTime_append {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := by
  have rev := combineP (isPolyTime_const ([] : List α))
    (isPolyTime_fst (α:=List α) (β:=List α)) reverseOntoP
  simpa only [List.append_nil,List.reverse_reverse] using
    combineP isPolyTime_snd rev reverseOntoP
private lemma foldl_append_flatMap {γ δ : Type} (h : γ → List δ) (xs : List γ) (acc : List δ) :
    xs.foldl (fun b g => b ++ h g) acc = acc ++ xs.flatMap h := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]
/-- Concatenate a polynomial-size output for each item, retaining a shared context. -/
private theorem collectWithContext {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α × β → List γ} (hf : IsPolyTime f) :
    IsPolyTime (fun z : α × List β => z.2.flatMap (fun b => f (z.1,b))) := by
  obtain ⟨P,hP⟩ := outputSize hf
  have step : IsPolyTime (fun z : (α × List γ) × β => z.1.2 ++ f (z.1.1,z.2)) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd hf) isPolyTime_append
  have fold := isPolyTime_foldlCtx (isPolyTime_const ([] : List γ)) step (Polynomial.X * P) (by
    intro a used rest
    change (bitEncode (used.foldl (fun acc b => acc ++ f (a,b)) [])).length ≤ _
    rw [foldl_append_flatMap (fun b => f (a,b)),List.nil_append]
    let N := (bitEncode (a,used++rest)).length
    have sub (b) (hb : b ∈ used) : (bitEncode (a,b)).length ≤ N := by
      have h := elem_bitEncode_le_list_bitEncode (List.mem_append_left rest hb)
      simp only [N,bitEncode_pair,List.length_append]
      omega
    have bound (xs : List β) (inside : ∀ b ∈ xs, b ∈ used) :
        (bitEncode (xs.flatMap (fun b => f (a,b)))).length ≤ xs.length * P.eval N := by
      induction xs with
      | nil => simp [bitEncode_nil]
      | cons b xs ih =>
        have one := (hP (a,b)).trans (poly_eval_mono P (sub b (inside b List.mem_cons_self)))
        have tail := ih (fun c hc => inside c (List.mem_cons_of_mem _ hc))
        simpa only [List.flatMap_cons,bitEncode_append,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add one tail
    have len := list_length_le_bitEncode_length (used++rest)
    have small : used.length ≤ N := by
      simp only [N,bitEncode_pair,List.length_append]
      rw [List.length_append] at len
      omega
    simpa only [Polynomial.eval_mul,Polynomial.eval_X] using
      (bound used (fun _ h => h)).trans (Nat.mul_le_mul_right _ small))
  change IsPolyTime (fun z : α × List β => z.2.foldl (fun acc b => acc ++ f (z.1,b)) []) at fold
  simpa only [foldl_append_flatMap,List.nil_append] using fold

private theorem mapWithContext {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α × β → γ} (hf : IsPolyTime f) :
    IsPolyTime (fun z : α × List β => z.2.map (fun b => f (z.1,b))) := by
  have singleton (a : α) (l : List β) : l.flatMap (fun b => [f (a,b)]) = l.map (fun b => f (a,b)) := by
    induction l with
    | nil => rfl
    | cons b bs ih => simp [ih]
  simpa only [singleton] using collectWithContext (isPolyTime_comp hf isPolyTime_singleton)

theorem isPolyTime_map {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {g : α → β} (hg : IsPolyTime g) : IsPolyTime (fun xs : List α => xs.map g) :=
  isPolyTime_comp (f:=fun xs : List α => (false,xs)) (g:=fun z : Bool × List α => z.2.map g)
    (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) (mapWithContext (isPolyTime_comp (isPolyTime_snd (α:=Bool)) hg))

def ofBitsLE : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBitsLE bs
private lemma getLast?_cons_nonempty {α : Type*} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl
lemma getLast?_ne_nil {α : Type*} {l : List α} {x : α} (h : l.getLast? = some x) :
    l ≠ [] := by
  intro h0; subst h0; cases h
lemma bitEncode_nat_eq (n : ℕ) : bitEncode n = encodeNat n := rfl
private lemma ofBitsLE_encodePosNum (p : PosNum) : ofBitsLE (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    change 0 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ)
    omega
  | bit1 q ih =>
    change 1 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ) + 1
    omega
lemma ofBitsLE_encodeNat (n : ℕ) : ofBitsLE (encodeNat n) = n := by
  unfold encodeNat
  have hm : ((n : Num) : ℕ) = n := Num.to_of_nat n
  cases h : (n : Num) with
  | zero =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE] using hm
  | pos p =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE_encodePosNum] using hm
private lemma encodePosNum_getLast (p : PosNum) : (encodePosNum p).getLast? = some true := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
  | bit1 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
lemma encodeNat_canonical (n : ℕ) :
    encodeNat n = [] ∨ (encodeNat n).getLast? = some true := by
  unfold encodeNat
  cases (n : Num) with
  | zero => exact Or.inl rfl
  | pos p => exact Or.inr (encodePosNum_getLast p)
private lemma ofBitsLE_pos_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    0 < ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      rw [ofBitsLE]
      omega
private lemma tail_canonical {b : Bool} {bs : List Bool}
    (h : (b :: bs).getLast? = some true) : bs = [] ∨ bs.getLast? = some true := by
  cases bs with
  | nil => exact Or.inl rfl
  | cons c cs => exact Or.inr h
private lemma ofBitsLE_inj_canonical {xs ys : List Bool}
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true)
    (heq : ofBitsLE xs = ofBitsLE ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    rcases hy with rfl | hyl
    · rfl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hyl
      change 0 = ofBitsLE ys at heq
      omega
  | cons a xs ih =>
    have hxl : (a :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    rcases hy with rfl | hyl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hxl
      change ofBitsLE (a :: xs) = 0 at heq
      omega
    · cases ys with
      | nil => cases hyl
      | cons b ys =>
        rw [ofBitsLE, ofBitsLE] at heq
        have hab : a = b := by cases a <;> cases b <;> simp at heq ⊢ <;> omega
        have hrest : ofBitsLE xs = ofBitsLE ys := by cases a <;> cases b <;> simp at heq <;> omega
        rw [hab, ih (tail_canonical hxl) (tail_canonical hyl) hrest]
private lemma encodeNat_eq_of_ofBitsLE {n : ℕ} {bs : List Bool}
    (hbs : bs = [] ∨ bs.getLast? = some true) (hval : ofBitsLE bs = n) :
    encodeNat n = bs :=
  ofBitsLE_inj_canonical (encodeNat_canonical n) hbs (by rw [ofBitsLE_encodeNat, hval])
lemma encodeNat_zero : encodeNat 0 = [] := rfl
private lemma encodeNat_ne_nil_of_pos {n : ℕ} (hn : n ≠ 0) : encodeNat n ≠ [] := by
  intro h
  have h0 := ofBitsLE_encodeNat n
  rw [h, ofBitsLE] at h0
  exact hn h0.symm
lemma ofBitsLE_lt_two_pow (bs : List Bool) : ofBitsLE bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [ofBitsLE]
  | cons b bs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [ofBitsLE, List.length_cons, Nat.pow_succ]
    omega
lemma two_pow_pred_le_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    2 ^ (bs.length - 1) ≤ ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      simp only [List.length_cons, Nat.add_sub_cancel, ofBitsLE] at h1 ⊢
      rw [Nat.pow_succ]
      omega
lemma encodeNat_length_le_of_lt_two_pow (n m : ℕ) (h : n < 2 ^ m) :
    (encodeNat n).length ≤ m := by
  rcases encodeNat_canonical n with h0 | hlast
  · rw [h0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hlast
    rw [ofBitsLE_encodeNat] at h1
    have hne : (encodeNat n).length ≠ 0 :=
      List.length_pos_iff.mpr (getLast?_ne_nil hlast) |> Nat.ne_of_gt
    have hlt : (encodeNat n).length - 1 < m :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h)
    omega
private lemma ofBitsLE_replicate_false_append (k : ℕ) (bs : List Bool) :
    ofBitsLE (List.replicate k false ++ bs) = 2 ^ k * ofBitsLE bs := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, ofBitsLE, Bool.toNat_false, zero_add, ih,
      Nat.pow_succ]
    ring
private lemma getLast?_append_of_ne_nil {α : Type*} (xs : List α) {ys : List α} (hys : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append, getLast?_cons_nonempty _ (List.append_ne_nil_of_right_ne_nil xs hys), ih]
private def addBits : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, x :: xs, [] => xor x c :: addBits (x && c) xs []
  | c, [], y :: ys => xor y c :: addBits (y && c) [] ys
  | c, x :: xs, y :: ys =>
    xor (xor x y) c :: addBits ((x && y) || (x && c) || (y && c)) xs ys
private lemma ofBitsLE_addBits (c : Bool) (xs ys : List Bool) :
    ofBitsLE (addBits c xs ys) = c.toNat + ofBitsLE xs + ofBitsLE ys := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits, ofBitsLE]
    | cons y ys ihy =>
      simp only [addBits, ofBitsLE, ihy]
      cases c <;> cases y <;> (simp; try omega)
  | cons x xs ihx =>
    cases ys with
    | nil =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> (simp; try omega)
    | cons y ys =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> cases y <;> (simp; try omega)
private lemma addBits_getLast_true (c : Bool) (xs ys : List Bool)
    (hne : c = true ∨ xs ≠ [] ∨ ys ≠ [])
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true) :
    (addBits c xs ys).getLast? = some true := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil =>
      rcases hne with rfl | h | h
      · simp [addBits]
      · contradiction
      · contradiction
    | cons y ys ihy =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases ys with
      | nil =>
        have hy_true : y = true := by cases y; cases hyl; rfl
        subst hy_true
        cases c <;> simp [addBits]
      | cons y2 ys2 =>
        have hrec := ihy (y && c) (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inr hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
  | cons x xs ihx =>
    have hxl : (x :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    cases ys with
    | nil =>
      cases xs with
      | nil =>
        have hx_true : x = true := by cases x; cases hxl; rfl
        subst hx_true
        cases c <;> simp [addBits]
      | cons x2 xs2 =>
        have hrec := ihx (x && c) [] (Or.inr (Or.inl (List.cons_ne_nil _ _)))
          (Or.inr hxl) (Or.inl rfl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
    | cons y ys =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          have hx_true : x = true := by cases x; cases hxl; rfl
          have hy_true : y = true := by cases y; cases hyl; rfl
          subst hx_true; subst hy_true
          cases c <;> simp [addBits]
        | cons y2 ys2 =>
          have hrec := ihx ((x && y) || (x && c) || (y && c)) (y2 :: ys2)
            (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inl rfl) (Or.inr hyl)
          rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
          exact hrec
      | cons x2 xs2 =>
        have hrec := ihx ((x && y) || (x && c) || (y && c)) ys
          (Or.inr (Or.inl (List.cons_ne_nil _ _))) (Or.inr hxl) (tail_canonical hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
private lemma encodeNat_add (a b : ℕ) :
    encodeNat (a + b) = addBits false (encodeNat a) (encodeNat b) := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp [encodeNat_zero, addBits]
  · have hne : false = true ∨ encodeNat a ≠ [] ∨ encodeNat b ≠ [] := by
      rcases eq_or_ne a 0 with rfl | ha
      · have hb : b ≠ 0 := fun hb => hab ⟨rfl, hb⟩
        exact Or.inr (Or.inr (encodeNat_ne_nil_of_pos hb))
      · exact Or.inr (Or.inl (encodeNat_ne_nil_of_pos ha))
    apply encodeNat_eq_of_ofBitsLE
    · exact Or.inr (addBits_getLast_true false _ _ hne
        (encodeNat_canonical a) (encodeNat_canonical b))
    · rw [ofBitsLE_addBits, Bool.toNat_false, zero_add, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
private abbrev addNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.push 1 (fun v => xor (xor (v.1.getD false) (v.2.1.getD false)) v.2.2)
              (.load (fun v =>
                let x := v.1.getD false
                let y := v.2.1.getD false
                let c := v.2.2
                (none, none, (x && y) || (x && c) || (y && c)))
                (.goto (fun _ => 2))))
            (.branch (fun v => v.2.2)
              (.push 1 (fun _ => true)
                (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))))
    | 3 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 0 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
          .halt)
private abbrev mkAddCfg (l : Option (Fin 4)) (c : Bool) (s0 s1 s2 : List Bool) : addNatTM.Cfg :=
  ⟨l, (none, none, c), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩
private lemma add_p0 (xs rest acc : List Bool) :
    (flip bind addNatTM.step)^[xs.length + 1]
      (some (mkAddCfg (some 0) false (delimit xs ++ rest) acc [])) =
      some (mkAddCfg (some 1) false rest (xs.reverse ++ acc) []) := by
  apply reverseScan addNatTM.step (fun xs acc => mkAddCfg (some 0) false (delimit xs ++ rest) acc []) (fun acc => mkAddCfg (some 1) false rest acc [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma add_p1 (zs s0 acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 1) false s0 zs acc)) =
      some (mkAddCfg (some 2) false s0 [] (zs.reverse ++ acc)) := by
  apply reverseScan addNatTM.step (fun zs acc => mkAddCfg (some 1) false s0 zs acc) (fun acc => mkAddCfg (some 2) false s0 [] acc)
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma add_p2 (c : Bool) (xs ys acc : List Bool) :
    (flip bind addNatTM.step)^[max xs.length ys.length + 1]
      (some (mkAddCfg (some 2) c ys acc xs)) =
      some (mkAddCfg (some 3) false [] ((addBits c xs ys).reverse ++ acc) []) := by
  induction xs generalizing c ys acc with
  | nil =>
    induction ys generalizing c acc with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      cases c <;>
        (change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 3, _, _⟩
         simp [addNatTM, addBits, TM2.step, TM2.stepAux]
         funext i; fin_cases i <;> simp)
    | cons y ys ihy =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc []) =
          some (mkAddCfg (some 2) (y && c) ys (xor y c :: acc) []) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (y && c) (xor y c :: acc)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c [] acc (x :: xs)) =
          some (mkAddCfg (some 2) (x && c) [] (xor x c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (x && c) [] (xor x c :: acc)
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
    | cons y ys =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc (x :: xs)) =
          some (mkAddCfg (some 2) ((x && y) || (x && c) || (y && c)) ys
            (xor (xor x y) c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, addBits, List.reverse_cons, List.append_assoc,
        List.singleton_append]
private lemma add_p3 (zs acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 3) false acc zs [])) =
      some (mkAddCfg none false (zs.reverse ++ acc) [] []) := by
  apply reverseScan addNatTM.step (fun zs acc => mkAddCfg (some 3) false acc zs []) (fun acc => mkAddCfg none false acc [] [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma addBits_length_le (c : Bool) (xs ys : List Bool) :
    (addBits c xs ys).length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits]
    | cons y ys ihy =>
      have h1 := ihy (y && c)
      simp only [addBits, List.length_nil, List.length_cons, Nat.zero_max] at h1 ⊢
      omega
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have h1 := ihx (x && c) []
      simp only [addBits, List.length_cons, List.length_nil, Nat.max_zero] at h1 ⊢
      omega
    | cons y ys =>
      have h1 := ihx ((x && y) || (x && c) || (y && c)) ys
      simp only [addBits, List.length_cons, Nat.succ_max_succ]
      omega
theorem isPolyTime_addNat : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  refine ⟨{
    tm := addNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun ⟨a, b⟩ => ?_
  }⟩
  let A := encodeNat a
  let B := encodeNat b
  let S := addBits false A B
  change TM2OutputsInTime addNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun (encodeNat (a + b))))
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 5).eval (delimit A ++ B).length)
  rw [encodeNat_add]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList addNatTM (delimit A ++ B) = mkAddCfg (some 0) false (delimit A ++ B) [] [] := by
    dsimp [initList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkAddCfg none false S [] [] = haltList addNatTM S := by
    dsimp [haltList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := add_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := add_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := add_p2 false A B []
  rw [List.append_nil] at hp2
  have hp3 := add_p3 S.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
  let e01 := EvalsTo.trans addNatTM.step _ _ _
    ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let e23 := EvalsTo.trans addNatTM.step _ _ _
    ⟨max A.length B.length + 1, hp2⟩ ⟨S.reverse.length + 1, hp3⟩
  let eAll := EvalsTo.trans addNatTM.step _ _ _ e01 e23
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, e23, EvalsTo.trans]
  have hSlen : S.length ≤ max A.length B.length + 1 := addBits_length_le false A B
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private abbrev bitsMSBTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 1 (fun _ => false)
          (.push 1 (fun v => v.getD false)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => ()))))))
        .halt)
private abbrev mkMSB (l : Option Unit) (s0 s1 : List Bool) : bitsMSBTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma msb_eval (xs : List Bool) (acc : List Bool) :
    (flip bind bitsMSBTM.step)^[xs.length + 1] (some (mkMSB (some ()) xs acc)) =
      some (mkMSB none [] (bitEncode xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b xs ih =>
    have hstep : bitsMSBTM.step (mkMSB (some ()) (b :: xs) acc) =
        some (mkMSB (some ()) xs ([true, b, false] ++ acc)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, bitEncode_append, List.append_assoc, bitEncode_singleton]
    rfl
private theorem readBitsP {α : Type} [BitstringEncoding α] : IsPolyTime (fun x : α => (bitEncode x).reverse) := by
  refine ⟨{
    tm := bitsMSBTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun n => ?_
  }⟩
  let X := bitEncode n
  change TM2OutputsInTime bitsMSBTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode X.reverse)))
    ((Polynomial.X + Polynomial.C 1).eval X.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList bitsMSBTM X = mkMSB (some ()) X [] := rfl
  have hhalt : mkMSB none [] (bitEncode X.reverse) = haltList bitsMSBTM (bitEncode X.reverse) := by
    dsimp [haltList, mkMSB, bitsMSBTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp := msb_eval X []
  rw [List.append_nil, hhalt] at hp
  refine ⟨⟨X.length + 1, by rw [hinit]; exact hp⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
theorem isPolyTime_bitsMSB : IsPolyTime (fun n : ℕ => (encodeNat n).reverse) := readBitsP
private def ofBitsMSB (bs : List Bool) : ℕ :=
  bs.foldl (fun q bit => 2 * q + bit.toNat) 0
private lemma foldl_horner_mul (a : ℕ) (bs : List Bool) (q : ℕ) :
    bs.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) (a * q) =
      a * bs.foldl (fun r bit => 2 * r + bit.toNat) q := by
  induction bs generalizing q with
  | nil => rfl
  | cons bit bs ih =>
    simp only [List.foldl_cons]
    have hstep : (a * q + a * q) + (if bit then a else 0) = a * (2 * q + bit.toNat) := by
      cases bit <;> simp <;> ring
    rw [hstep, ih]
private lemma ofBitsMSB_reverse (bs : List Bool) : ofBitsMSB bs.reverse = ofBitsLE bs := by
  unfold ofBitsMSB
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, ofBitsLE]
    omega
private lemma ofBitsMSB_lt_two_pow (bs : List Bool) : ofBitsMSB bs < 2 ^ bs.length := by
  unfold ofBitsMSB
  have hgen : ∀ (xs : List Bool) (q : ℕ), q < 2 ^ 0 →
      xs.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ xs.length := by
    intro xs
    have haux : ∀ (ys : List Bool) (k q : ℕ), q < 2 ^ k →
        ys.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ (k + ys.length) := by
      intro ys
      induction ys with
      | nil => intro k q hq; simpa using hq
      | cons b ys ih =>
        intro k q hq
        simp only [List.foldl_cons, List.length_cons]
        have hb : b.toNat ≤ 1 := by cases b <;> decide
        have hq' : 2 * q + b.toNat < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have hrec := ih (k + 1) (2 * q + b.toNat) hq'
        have heq : k + 1 + ys.length = k + (ys.length + 1) := by omega
        rwa [heq] at hrec
    intro q hq
    simpa using haux xs 0 q hq
  exact hgen bs 0 (by decide)
theorem isPolyTime_mulNat : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := by
  have hAcc2 : IsPolyTime (fun q : (ℕ × ℕ) × Bool => q.1.2 + q.1.2) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      isPolyTime_addNat
  have hAddA : IsPolyTime (fun q : (ℕ × ℕ) × Bool => if q.2 then q.1.1 else 0) :=
    isPolyTime_ite isPolyTime_snd
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      (isPolyTime_const 0)
  have hStep : IsPolyTime
      (fun q : (ℕ × ℕ) × Bool => (q.1.2 + q.1.2) + (if q.2 then q.1.1 else 0)) :=
    combineP hAcc2 hAddA isPolyTime_addNat
  have hFold : IsPolyTime (fun p : ℕ × List Bool =>
      p.2.foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep Polynomial.X ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hval : done.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) 0 =
        a * ofBitsMSB done := by
      simpa [ofBitsMSB] using foldl_horner_mul a done 0
    rw [hval, bitEncode_nat_eq]
    apply encodeNat_length_le_of_lt_two_pow
    simp only [Polynomial.eval_X]
    have ha : a < 2 ^ (encodeNat a).length := by
      have h1 := ofBitsLE_lt_two_pow (encodeNat a)
      rwa [ofBitsLE_encodeNat] at h1
    have hd : ofBitsMSB done < 2 ^ done.length := ofBitsMSB_lt_two_pow done
    have hmul : a * ofBitsMSB done < 2 ^ ((encodeNat a).length + done.length) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul'' ha hd
    have hlen : (encodeNat a).length + done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      simp only [N, bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]
      omega
    exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide : 0 < 2) hlen)
  have hMSB2 := isPolyTime_comp (isPolyTime_snd (α := ℕ) (β := ℕ)) isPolyTime_bitsMSB
  have hPrep : IsPolyTime (fun p : ℕ × ℕ => (p.1, (encodeNat p.2).reverse)) :=
    isPolyTime_pair isPolyTime_fst hMSB2
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun p : ℕ × ℕ =>
      ((encodeNat p.2).reverse).foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) =
      (fun p : ℕ × ℕ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have h1 := foldl_horner_mul a (encodeNat b).reverse 0
    rw [Nat.mul_zero] at h1
    rw [h1, show (encodeNat b).reverse.foldl (fun r bit => 2 * r + bit.toNat) 0 =
      ofBitsMSB (encodeNat b).reverse from rfl, ofBitsMSB_reverse, ofBitsLE_encodeNat]
  exact heq ▸ hComp
private def leBits : Bool → List Bool → List Bool → Bool
  | res, [], [] => res
  | res, x :: xs, [] => leBits (if x == false then res else false) xs []
  | res, [], y :: ys => leBits (if false == y then res else y) [] ys
  | res, x :: xs, y :: ys => leBits (if x == y then res else y) xs ys
private lemma leBits_spec (xs ys : List Bool) :
    leBits true xs ys = decide (ofBitsLE xs ≤ ofBitsLE ys) ∧
      leBits false xs ys = decide (ofBitsLE xs < ofBitsLE ys) := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [leBits,ofBitsLE]
    | cons y ys ih =>
      cases y <;> simp only [leBits,Bool.false_beq,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,↓reduceIte,ih.1,ih.2,ofBitsLE,Bool.toNat_false,Bool.toNat_true] <;>
        constructor <;> apply decide_eq_decide.mpr <;> omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      cases x <;> simp [leBits, (ih []).1, (ih []).2, ofBitsLE]
    | cons y ys =>
      cases x <;> cases y <;> simp [leBits, (ih ys).1, (ih ys).2, ofBitsLE] <;> omega
private abbrev leNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, true)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, true)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.load (fun v =>
              let x := v.1.getD false
              let y := v.2.1.getD false
              (none, none, if x == y then v.2.2 else y))
              (.goto (fun _ => 2)))
            (.push 0 (fun v => v.2.2)
              (.load (fun _ => (none, none, true)) .halt))))
private abbrev mkLeCfg (l : Option (Fin 3)) (res : Bool) (s0 s1 s2 : List Bool) : leNatTM.Cfg :=
  ⟨l, (none, none, res), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩
private lemma le_p0 (xs rest acc : List Bool) :
    (flip bind leNatTM.step)^[xs.length + 1]
      (some (mkLeCfg (some 0) true (delimit xs ++ rest) acc [])) =
      some (mkLeCfg (some 1) true rest (xs.reverse ++ acc) []) := by
  apply reverseScan leNatTM.step (fun xs acc => mkLeCfg (some 0) true (delimit xs ++ rest) acc []) (fun acc => mkLeCfg (some 1) true rest acc [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma le_p1 (zs s0 acc : List Bool) :
    (flip bind leNatTM.step)^[zs.length + 1] (some (mkLeCfg (some 1) true s0 zs acc)) =
      some (mkLeCfg (some 2) true s0 [] (zs.reverse ++ acc)) := by
  apply reverseScan leNatTM.step (fun zs acc => mkLeCfg (some 1) true s0 zs acc) (fun acc => mkLeCfg (some 2) true s0 [] acc)
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma le_p2 (res : Bool) (xs ys : List Bool) :
    (flip bind leNatTM.step)^[max xs.length ys.length + 1]
      (some (mkLeCfg (some 2) res ys [] xs)) =
      some (mkLeCfg none true [leBits res xs ys] [] []) := by
  induction xs generalizing res ys with
  | nil =>
    induction ys generalizing res with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨none, _, _⟩
      simp [leNatTM, leBits, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    | cons y ys ihy =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] []) =
          some (mkLeCfg (some 2) (if false == y then res else y) ys [] []) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (if false == y then res else y)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, leBits]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res [] [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == false then res else false) [] [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (if x == false then res else false) []
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, leBits]
    | cons y ys =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == y then res else y) ys [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, leBits]
theorem isPolyTime_leNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  refine ⟨{
    tm := leNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun ⟨a, b⟩ => ?_
  }⟩
  let A := encodeNat a
  let B := encodeNat b
  change TM2OutputsInTime leNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun [decide (a ≤ b)]))
    ((Polynomial.C 3 * Polynomial.X + Polynomial.C 3).eval (delimit A ++ B).length)
  simp only [Equiv.refl, List.map_id]
  have hspec : leBits true A B = decide (a ≤ b) := by
    rw [(leBits_spec A B).1, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
  rw [← hspec]
  have hinit : initList leNatTM (delimit A ++ B) = mkLeCfg (some 0) true (delimit A ++ B) [] [] := by
    dsimp [initList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkLeCfg none true [leBits true A B] [] [] = haltList leNatTM [leBits true A B] := by
    dsimp [haltList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := le_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := le_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := le_p2 true A B
  rw [hhalt] at hp2
  let e01 := EvalsTo.trans leNatTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let eAll := EvalsTo.trans leNatTM.step _ _ _ e01 ⟨max A.length B.length + 1, hp2⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private lemma sumWordBound (xs : List ℕ) : xs.sum < 2^(bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    have digit := ofBitsLE_lt_two_pow (encodeNat a)
    rw [ofBitsLE_encodeNat] at digit
    let n := (bitEncode a).length
    let m := (bitEncode xs).length
    have hn : 2^n ≤ 2^(2*n+m) := Nat.pow_le_pow_right (by decide) (by omega)
    have hm : 2^m ≤ 2^(2*n+m) := Nat.pow_le_pow_right (by decide) (by omega)
    change a < 2^n at digit
    change xs.sum < 2^m at ih
    rw [List.sum_cons,bitEncode_cons,List.length_append,length_delimit]
    change a + xs.sum < 2 ^ (2*n+1+m)
    rw [show 2*n+1+m = (2*n+m)+1 by omega, pow_succ]
    omega

theorem isPolyTime_listSum : IsPolyTime (fun xs : List ℕ => xs.sum) := by
  have step := combineP (isPolyTime_comp (isPolyTime_fst (α:=Bool × ℕ) (β:=ℕ)) isPolyTime_snd) isPolyTime_snd
    isPolyTime_addNat
  have fold := isPolyTime_foldlCtx (isPolyTime_const (α:=Bool) (0:ℕ)) step Polynomial.X (by
    intro a used rest
    change (encodeNat (used.foldl (·+·) 0)).length ≤ _
    rw [← List.sum_eq_foldl]
    apply (encodeNat_length_le_of_lt_two_pow _ _ (sumWordBound used)).trans
    simp [bitEncode_pair,bitEncode_append]
    omega)
  simpa only [← List.sum_eq_foldl,id_eq] using
    combineP (isPolyTime_const false) (isPolyTime_id (α:=List ℕ)) fold
theorem isPolyTime_listLength {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.length) := by
  have h1 : IsPolyTime (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) :=
    isPolyTime_comp (isPolyTime_map (isPolyTime_const (1 : ℕ))) isPolyTime_listSum
  have heq : (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) = List.length := by
    funext xs
    induction xs with
    | nil => rfl
    | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  exact heq ▸ h1
theorem isPolyTime_unaryBitLenSucc {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => List.replicate ((bitEncode x).length + 1) true) := by
  have bits := isPolyTime_comp (readBitsP (α:=α)) (isPolyTime_map (isPolyTime_const (α:=Bool) true))
  simpa only [List.map_const',List.length_reverse,List.replicate_succ] using
    combineP (isPolyTime_const true) bits consP
private lemma encodeNat_two_pow (m : ℕ) :
    encodeNat (2 ^ m) = List.replicate m false ++ [true] := by
  apply encodeNat_eq_of_ofBitsLE
  · right
    rw [getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  · rw [ofBitsLE_replicate_false_append, ofBitsLE, ofBitsLE, Bool.toNat_true, mul_zero, add_zero,
      mul_one]
theorem isPolyTime_pow2Len : IsPolyTime (fun us : List Bool => 2 ^ us.length) := by
  let upd (p : (Bool × ℕ) × Bool) := p.1.2 + p.1.2
  have acc := isPolyTime_comp (isPolyTime_fst (α:=Bool × ℕ) (β:=Bool)) isPolyTime_snd
  have hu : IsPolyTime upd := combineP acc acc isPolyTime_addNat
  have val (xs : List Bool) (n : ℕ) : xs.foldl (fun v _ => v+v) n = n * 2^xs.length := by
    induction xs generalizing n with
    | nil => simp
    | cons a t ih => simp [ih,pow_succ]; ring
  have fold := isPolyTime_foldlCtx (init:=fun _ : Bool => 1) (isPolyTime_const 1) hu
    (Polynomial.X + 1) (by
      intro x done rem
      change (bitEncode (done.foldl (fun v _ => v+v) 1)).length ≤ _
      rw [val,one_mul,bitEncode_nat_eq,encodeNat_two_pow]
      have h := list_length_le_bitEncode_length (done ++ rem)
      simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,bitEncode_pair] at *
      omega)
  simpa only [upd,val,one_mul,id_eq] using
    combineP (isPolyTime_const false) isPolyTime_id fold
def revPows : ℕ → List ℕ
  | 0 => []
  | k + 1 => 2 ^ k :: revPows k
private lemma foldl_build_revPows (bs : List Bool) :
    bs.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ)) =
      (2 ^ bs.length, revPows bs.length) := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.length_append,
      List.length_singleton, revPows, List.singleton_append, Nat.pow_succ]
    congr 1
    omega
private lemma bitEncode_revPows_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (revPows k)).length ≤ k * (2 * N + 3) := by
  induction k with
  | zero => simp [revPows, bitEncode_nil]
  | succ k ih =>
    rw [revPows, bitEncode_cons, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton,
      Nat.succ_mul]
    have h1 := ih (by omega)
    nlinarith
theorem isPolyTime_powersDesc : IsPolyTime (fun n : ℕ => revPows (encodeNat n).length) := by
  let B : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3)
  have hDouble : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => q.1.2.1 + q.1.2.1) :=
    combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
      isPolyTime_addNat
  have hCons : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => [q.1.2.1] ++ q.1.2.2) :=
    combineP (isPolyTime_comp
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
          isPolyTime_singleton)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_append
  have hStep := isPolyTime_pair hDouble hCons
  have hFold : IsPolyTime (fun p : Bool × List Bool =>
      p.2.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((1 : ℕ), ([] : List ℕ))) hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    rw [foldl_build_revPows, bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton]
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hrev := bitEncode_revPows_len done.length N hdone_len
    have hmul : done.length * (2 * N + 3) ≤ N * (2 * N + 3) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hPrep : IsPolyTime (fun n : ℕ => (false, (encodeNat n).reverse)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_bitsMSB
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun n : ℕ =>
      (((encodeNat n).reverse).foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2))
        ((1 : ℕ), ([] : List ℕ))).2) =
      (fun n : ℕ => revPows (encodeNat n).length) := by
    funext n
    rw [foldl_build_revPows, List.length_reverse]
  exact heq ▸ hComp
end PolyTimeLib
namespace PolyTimeRatLib
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
open PolyTimeLib
theorem isPolyTime_of_bitEncode_eq_dom {α δ β : Type}
    [BitstringEncoding α] [BitstringEncoding δ] [BitstringEncoding β]
    {f : α → β} {g : δ → β} {enc : α → δ} (hg : IsPolyTime g)
    (he : ∀ a, bitEncode (enc a) = bitEncode a) (hf : ∀ a, f a = g (enc a)) :
    IsPolyTime f := by
  rcases hg with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
  have hout := M.outputsFun (enc a)
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [← he a, hf a]
  exact hout
theorem isPolyTime_mapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {g : α × β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x).map fun b => g (x, b)) :=
  isPolyTime_comp (f:=fun x => (x,f x)) (isPolyTime_pair isPolyTime_id hf) (PolyTimeLib.mapWithContext hg)

theorem isPolyTime_flatMapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {h : α × β → List γ}
    (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => (f x).flatMap fun b => h (x, b)) :=
  isPolyTime_comp (f:=fun x => (x,f x)) (isPolyTime_pair isPolyTime_id hf) (PolyTimeLib.collectWithContext hh)

theorem isPolyTime_not : IsPolyTime (fun b : Bool => !b) := by
  have h1 : IsPolyTime (fun b : Bool => if b then false else true) :=
    isPolyTime_ite isPolyTime_id (isPolyTime_const false) (isPolyTime_const true)
  have heq : (fun b : Bool => if b then false else true) = (fun b : Bool => !b) := by
    funext b; cases b <;> rfl
  exact heq ▸ h1
theorem isPolyTime_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then p.2 else false) :=
    isPolyTime_ite isPolyTime_fst isPolyTime_snd (isPolyTime_const false)
  have heq : (fun p : Bool × Bool => if p.1 then p.2 else false) = (fun p : Bool × Bool => p.1 && p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1
theorem isPolyTime_or : IsPolyTime (fun p : Bool × Bool => p.1 || p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then true else p.2) :=
    isPolyTime_ite isPolyTime_fst (isPolyTime_const true) isPolyTime_snd
  have heq : (fun p : Bool × Bool => if p.1 then true else p.2) = (fun p : Bool × Bool => p.1 || p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1
theorem isPolyTime_eqNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) :=
    combineP isPolyTime_leNat
        (combineP isPolyTime_snd isPolyTime_fst isPolyTime_leNat)
      isPolyTime_and
  have heq : (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) =
      (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, decide_false]
      by_cases hle : a ≤ b
      · have hgt : ¬ (b ≤ a) := fun hba => hab (Nat.le_antisymm hle hba)
        simp [hle, hgt]
      · simp [hle]
  exact heq ▸ h1
lemma encodeNat_length_mono {m n : ℕ} (h : m ≤ n) :
    (encodeNat m).length ≤ (encodeNat n).length := by
  rcases encodeNat_canonical m with hm0 | hmlast
  · rw [hm0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hmlast
    rw [ofBitsLE_encodeNat] at h1
    have h2 := ofBitsLE_lt_two_pow (encodeNat n)
    rw [ofBitsLE_encodeNat] at h2
    have hne : (encodeNat m).length ≠ 0 :=
      Nat.ne_of_gt (List.length_pos_iff.mpr (getLast?_ne_nil hmlast))
    have hlt : (encodeNat m).length - 1 < (encodeNat n).length :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt (le_trans h1 h) h2)
    omega
/-- Read a bounded natural answer one binary digit at a time. Only queries at
positive candidates have to agree with the cutoff; this includes truncation at zero. -/
private theorem cutoffNatP (value : ℕ × ℕ → ℕ) (small : ∀ a, value a ≤ a.1)
    (test : (ℕ × ℕ) × ℕ → Bool) (ht : IsPolyTime test)
    (cut : ∀ a q, 0 < q → (test (a,q) = true ↔ q ≤ value a)) : IsPolyTime value := by
  let advance (a : ℕ × ℕ) (r p : ℕ) := if test (a,r+p) then r+p else r
  have bounded (a) (xs : List ℕ) (r) (hr : r ≤ value a) : xs.foldl (advance a) r ≤ value a := by
    induction xs generalizing r with
    | nil => exact hr
    | cons p xs ih =>
      apply ih
      dsimp only [advance]
      split
      · rename_i ok
        by_cases pos : 0 < r+p
        · exact (cut a _ pos).mp ok
        · omega
      · exact hr
  have digits (a) (k r) (lo : r ≤ value a) (hi : value a < r+2^k) :
      (revPows k).foldl (advance a) r = value a := by
    induction k generalizing r with
    | zero => simp only [pow_zero] at hi; change r = value a; omega
    | succ k ih =>
      rw [revPows,List.foldl_cons]
      have pos : 0 < r+2^k := by positivity
      have testEq := cut a _ pos
      rw [Nat.pow_succ] at hi
      dsimp only [advance]
      split
      · rename_i h
        have lower := testEq.mp h
        apply ih <;> omega
      · rename_i h
        have upper := mt testEq.mpr h
        apply ih <;> omega
  have cand : IsPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.1.2+z.2) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_addNat
  have step : IsPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ => advance z.1.1 z.1.2 z.2) :=
    isPolyTime_ite (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) cand ht)
      cand (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  have fold := isPolyTime_foldlCtx (init:=fun _ : ℕ × ℕ => 0) (isPolyTime_const 0) step Polynomial.X (by
    intro a used rest
    have bound := bounded a used 0 (Nat.zero_le _)
    have len := encodeNat_length_mono (bound.trans (small a))
    change (encodeNat (used.foldl (advance a) 0)).length ≤ _
    obtain ⟨x,y⟩ := a
    change _ ≤ (encodeNat x).length at len
    simp only [Polynomial.eval_X,bitEncode_pair,List.length_append,length_delimit,bitEncode_nat_eq]
    omega)
  have pows := isPolyTime_comp (isPolyTime_fst (α:=ℕ) (β:=ℕ)) isPolyTime_powersDesc
  have computed := combineP isPolyTime_id pows fold
  convert computed using 1
  funext a
  have hi := ofBitsLE_lt_two_pow (encodeNat a.1)
  rw [ofBitsLE_encodeNat] at hi
  exact (digits a _ 0 (Nat.zero_le _) (by simpa using (small a).trans_lt hi)).symm

theorem isPolyTime_subNat : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) := by
  apply cutoffNatP _ (fun a => Nat.sub_le ..) (fun z => decide (z.1.2+z.2 ≤ z.1.1))
  · exact combineP (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_addNat)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_leNat
  · intro a q pos
    simp only [decide_eq_true_eq]
    omega

theorem isPolyTime_divNat : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2) := by
  apply cutoffNatP _ (fun a => Nat.div_le_self ..)
    (fun z => decide (0 < z.1.2) && decide (z.2*z.1.2 ≤ z.1.1))
  · have divisor : IsPolyTime (fun z : (ℕ × ℕ) × ℕ => z.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have nonzero := combineP (isPolyTime_const 1) divisor isPolyTime_leNat
    exact combineP nonzero (combineP (combineP isPolyTime_snd divisor isPolyTime_mulNat)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_leNat) isPolyTime_and
  · intro a q pos
    by_cases h : 0 < a.2
    · simp [h,Nat.le_div_iff_mul_le h]
    · have hz : a.2 = 0 := by omega
      simp [hz,pos.ne']

theorem isPolyTime_modNat : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2) := by
  simpa only [Nat.mod_eq_sub_mul_div] using
    (combineP (isPolyTime_fst (α:=ℕ) (β:=ℕ))
      (combineP isPolyTime_snd isPolyTime_divNat isPolyTime_mulNat) isPolyTime_subNat)

private def euclidStep (xy : ℕ × ℕ) (_ : Bool) : ℕ × ℕ :=
  if decide (xy.2 = 0) then xy else (xy.2, xy.1 % xy.2)
private lemma euclidStep_zero (x : ℕ) (c : Bool) : euclidStep (x, 0) c = (x, 0) := rfl
private lemma euclidStep_pos {x y : ℕ} (hy : y ≠ 0) (c : Bool) :
    euclidStep (x, y) c = (y, x % y) := by
  simp [euclidStep, hy]
private lemma foldl_euclidStep_inv (a b : ℕ) (xs : List Bool) (x y : ℕ)
    (hgcd : Nat.gcd x y = Nat.gcd a b) (hmax : x ≤ max a b ∧ y ≤ max a b) :
    let res := xs.foldl euclidStep (x, y)
    Nat.gcd res.1 res.2 = Nat.gcd a b ∧ res.1 ≤ max a b ∧ res.2 ≤ max a b := by
  induction xs generalizing x y with
  | nil => exact ⟨hgcd, hmax⟩
  | cons c xs ih =>
    simp only [List.foldl_cons]
    by_cases hy : y = 0
    · subst hy
      rw [euclidStep_zero]
      exact ih x 0 hgcd hmax
    · rw [euclidStep_pos hy]
      apply ih
      · rw [Nat.gcd_comm y (x % y), ← Nat.gcd_rec, Nat.gcd_comm]
        exact hgcd
      · exact ⟨hmax.2, le_trans (Nat.mod_le x y) hmax.1⟩
/-- After two Euclidean steps, the second coordinate is at most half its previous value. -/
private lemma euclid_halves (x y : ℕ) (c d : Bool) :
    2 * (euclidStep (euclidStep (x,y) c) d).2 ≤ y := by
  rcases Nat.eq_zero_or_pos y with rfl | pos
  · simp only [euclidStep_zero, Nat.mul_zero, le_refl]
  rw [euclidStep_pos pos.ne']
  by_cases h : x % y = 0
  · simp [h,euclidStep_zero]
  rw [euclidStep_pos h]
  have rlt := Nat.mod_lt x pos
  have small := Nat.mod_lt y (Nat.pos_of_ne_zero h)
  have q := Nat.div_add_mod y (x%y)
  have one : 1 ≤ y / (x%y) := Nat.div_pos rlt.le (Nat.pos_of_ne_zero h)
  have room := Nat.mul_le_mul_left (x%y) one
  change 2 * (y % (x % y)) ≤ y
  omega

private lemma euclid_terminal (xs : List Bool) (x y k : ℕ) (val : y < 2^k)
    (fuel : 2*k ≤ xs.length) : (xs.foldl euclidStep (x,y)).2 = 0 := by
  induction k generalizing xs x y with
  | zero =>
    have : y = 0 := by simpa using val
    subst y
    induction xs with
    | nil => rfl
    | cons c l ih => simpa only [List.foldl_cons,euclidStep_zero] using ih (by omega)
  | succ k ih =>
    rcases xs with _ | ⟨c,_ | ⟨d,xs⟩⟩
    · simp at fuel
    · simp only [List.length_cons,List.length_nil] at fuel; omega
    have half := euclid_halves x y c d
    rw [Nat.pow_succ] at val
    rw [List.foldl_cons,List.foldl_cons]
    let z := euclidStep (euclidStep (x,y) c) d
    have shrunk : z.2 < 2^k := by change (euclidStep (euclidStep (x,y) c) d).2 < 2^k; omega
    exact ih xs z.1 z.2 shrunk (by simp only [List.length_cons] at fuel; omega)

theorem isPolyTime_gcdNat : IsPolyTime (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) := by
  have hCond : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => decide (q.1.2.2 = 0)) :=
    combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        (isPolyTime_const 0)
      isPolyTime_eqNat
  have hXY : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hNext : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool =>
      (q.1.2.2, q.1.2.1 % q.1.2.2)) :=
    isPolyTime_pair
      (isPolyTime_comp hXY isPolyTime_snd)
      (isPolyTime_comp hXY isPolyTime_modNat)
  have hStep : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => euclidStep q.1.2 q.2) :=
    isPolyTime_ite hCond hXY hNext
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2.foldl euclidStep p.1) := by
    refine isPolyTime_foldlCtx isPolyTime_id hStep B ?_
    intro ab done rem
    let N := (bitEncode (ab, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => euclidStep b g) (id ab) = done.foldl euclidStep ab := rfl
    rw [hfold_eq]
    have hinv := foldl_euclidStep_inv ab.1 ab.2 done ab.1 ab.2 rfl ⟨le_max_left _ _, le_max_right _ _⟩
    have hlen_max : (encodeNat (max ab.1 ab.2)).length ≤ (bitEncode ab).length := by
      rw [bitEncode_pair, bitEncode_nat_eq, bitEncode_nat_eq, List.length_append, length_delimit]
      rcases max_choice ab.1 ab.2 with hmax | hmax <;> rw [hmax] <;> omega
    have hlen_ab : (bitEncode ab).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    have h1 : (encodeNat (done.foldl euclidStep ab).1).length ≤ N :=
      le_trans (encodeNat_length_mono hinv.2.1) (le_trans hlen_max hlen_ab)
    have h2 : (encodeNat (done.foldl euclidStep ab).2).length ≤ N :=
      le_trans (encodeNat_length_mono hinv.2.2) (le_trans hlen_max hlen_ab)
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, bitEncode_nat_eq]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  let uFn : (ℕ × ℕ) → List Bool := fun ab => List.replicate ((bitEncode ab).length + 1) true
  have huFn : IsPolyTime uFn := isPolyTime_unaryBitLenSucc
  have hLenList : IsPolyTime (fun ab : ℕ × ℕ => uFn ab ++ uFn ab) :=
    isPolyTime_comp (f := fun ab : ℕ × ℕ => (uFn ab, uFn ab)) (g := fun p : List Bool × List Bool => p.1 ++ p.2)
      (isPolyTime_pair huFn huFn) isPolyTime_append
  have hPrep : IsPolyTime (fun ab : ℕ × ℕ => (ab, uFn ab ++ uFn ab)) :=
    isPolyTime_pair isPolyTime_id hLenList
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_fst
  have heq : (fun ab : ℕ × ℕ => ((uFn ab ++ uFn ab).foldl euclidStep ab).1) =
      (fun ab : ℕ × ℕ => Nat.gcd ab.1 ab.2) := by
    funext ⟨a, b⟩
    set xs := uFn (a, b) ++ uFn (a, b)
    have hinv := foldl_euclidStep_inv a b xs a b rfl ⟨le_max_left _ _, le_max_right _ _⟩
    have hzero : (xs.foldl euclidStep (a, b)).2 = 0 := by
      apply euclid_terminal xs a b (encodeNat b).length
      · simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (encodeNat b)
      · simp only [xs,uFn,List.length_append,List.length_replicate,bitEncode_pair,
          length_delimit,bitEncode_nat_eq]
        omega
    rw [← hinv.1, hzero, Nat.gcd_zero_right]
  exact heq ▸ hComp
theorem isPolyTime_intToNat : IsPolyTime Int.toNat :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_fst (enc := fun z : ℤ => (z.toNat, (-z).toNat))
    (fun _ => rfl) (fun _ => rfl)
theorem isPolyTime_intNegToNat : IsPolyTime (fun z : ℤ => (-z).toNat) :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_snd (enc := fun z : ℤ => (z.toNat, (-z).toNat))
    (fun _ => rfl) (fun _ => rfl)
theorem isPolyTime_intFromPair : IsPolyTime (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => (p.1 - p.2, p.2 - p.1)) :=
    isPolyTime_pair isPolyTime_subNat
      (combineP isPolyTime_snd isPolyTime_fst isPolyTime_subNat)
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro ⟨a, b⟩
  change bitEncode ((((a : ℤ) - (b : ℤ)).toNat, (-((a : ℤ) - (b : ℤ))).toNat)) =
    bitEncode (a - b, b - a)
  congr 1; ext <;> dsimp only <;> omega
theorem isPolyTime_natToInt : IsPolyTime (fun n : ℕ => (n : ℤ)) := by
  have h1 : IsPolyTime (fun n : ℕ => (n, (0 : ℕ))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const (0 : ℕ))
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro n
  change bitEncode (((n : ℤ).toNat, (-(n : ℤ)).toNat)) = bitEncode (n, (0 : ℕ))
  congr 1; ext <;> dsimp only <;> omega
theorem isPolyTime_negInt : IsPolyTime (fun z : ℤ => -z) := by
  have h1 : IsPolyTime (fun z : ℤ => ((-z).toNat, z.toNat)) :=
    isPolyTime_pair isPolyTime_intNegToNat isPolyTime_intToNat
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro z
  change bitEncode (((-z).toNat, (-(-z)).toNat)) = bitEncode ((-z).toNat, z.toNat)
  rw [neg_neg]
theorem isPolyTime_addInt : IsPolyTime (fun p : ℤ × ℤ => p.1 + p.2) := by
  have hPos : IsPolyTime (fun p : ℤ × ℤ => p.1.toNat + p.2.toNat) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat)
        (isPolyTime_comp isPolyTime_snd isPolyTime_intToNat)
      isPolyTime_addNat
  have hNeg : IsPolyTime (fun p : ℤ × ℤ => (-p.1).toNat + (-p.2).toNat) :=
    combineP (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
        (isPolyTime_comp (f := Prod.snd) (g := fun z : ℤ => (-z).toNat) isPolyTime_snd isPolyTime_intNegToNat)
      isPolyTime_addNat
  have h1 : IsPolyTime (fun p : ℤ × ℤ =>
      ((p.1.toNat + p.2.toNat : ℕ) : ℤ) - ((((-p.1).toNat + (-p.2).toNat : ℕ) : ℤ))) :=
    combineP hPos hNeg isPolyTime_intFromPair
  have heq : (fun p : ℤ × ℤ =>
      ((p.1.toNat + p.2.toNat : ℕ) : ℤ) - ((((-p.1).toNat + (-p.2).toNat : ℕ) : ℤ))) =
      (fun p : ℤ × ℤ => p.1 + p.2) := by
    funext ⟨a, b⟩; omega
  exact heq ▸ h1
theorem isPolyTime_subInt : IsPolyTime (fun p : ℤ × ℤ => p.1 - p.2) := by
  have h1 : IsPolyTime (fun p : ℤ × ℤ => p.1 + (-p.2)) :=
    combineP isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_negInt)
      isPolyTime_addInt
  have heq : (fun p : ℤ × ℤ => p.1 + (-p.2)) = (fun p : ℤ × ℤ => p.1 - p.2) := by
    funext ⟨a, b⟩; ring
  exact heq ▸ h1
theorem isPolyTime_mulInt : IsPolyTime (fun p : ℤ × ℤ => p.1 * p.2) := by
  let aPos : ℤ × ℤ → ℕ := fun p => p.1.toNat
  let aNeg : ℤ × ℤ → ℕ := fun p => (-p.1).toNat
  let bPos : ℤ × ℤ → ℕ := fun p => p.2.toNat
  let bNeg : ℤ × ℤ → ℕ := fun p => (-p.2).toNat
  have haPos : IsPolyTime aPos := isPolyTime_comp isPolyTime_fst isPolyTime_intToNat
  have haNeg : IsPolyTime aNeg :=
    isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat
  have hbPos : IsPolyTime bPos := isPolyTime_comp isPolyTime_snd isPolyTime_intToNat
  have hbNeg : IsPolyTime bNeg :=
    isPolyTime_comp (f := Prod.snd) (g := fun z : ℤ => (-z).toNat) isPolyTime_snd isPolyTime_intNegToNat
  have hPP : IsPolyTime (fun p => aPos p * bPos p) := combineP haPos hbPos isPolyTime_mulNat
  have hNN : IsPolyTime (fun p => aNeg p * bNeg p) := combineP haNeg hbNeg isPolyTime_mulNat
  have hPN : IsPolyTime (fun p => aPos p * bNeg p) := combineP haPos hbNeg isPolyTime_mulNat
  have hNP : IsPolyTime (fun p => aNeg p * bPos p) := combineP haNeg hbPos isPolyTime_mulNat
  have hPos : IsPolyTime (fun p => aPos p * bPos p + aNeg p * bNeg p) :=
    combineP hPP hNN isPolyTime_addNat
  have hNeg : IsPolyTime (fun p => aPos p * bNeg p + aNeg p * bPos p) :=
    combineP hPN hNP isPolyTime_addNat
  have h1 : IsPolyTime (fun p : ℤ × ℤ =>
      ((aPos p * bPos p + aNeg p * bNeg p : ℕ) : ℤ) -
        ((aPos p * bNeg p + aNeg p * bPos p : ℕ) : ℤ)) :=
    combineP hPos hNeg isPolyTime_intFromPair
  have heq : (fun p : ℤ × ℤ =>
      ((aPos p * bPos p + aNeg p * bNeg p : ℕ) : ℤ) -
        ((aPos p * bNeg p + aNeg p * bPos p : ℕ) : ℤ)) =
      (fun p : ℤ × ℤ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have ha : a = (a.toNat : ℤ) - ((-a).toNat : ℤ) := by omega
    have hb : b = (b.toNat : ℤ) - ((-b).toNat : ℤ) := by omega
    conv_rhs => rw [ha, hb]
    push_cast [aPos, aNeg, bPos, bNeg]
    ring
  exact heq ▸ h1
theorem isPolyTime_intNatAbs : IsPolyTime Int.natAbs := by
  have h1 : IsPolyTime (fun z : ℤ => z.toNat + (-z).toNat) :=
    combineP isPolyTime_intToNat isPolyTime_intNegToNat isPolyTime_addNat
  have heq : (fun z : ℤ => z.toNat + (-z).toNat) = Int.natAbs := by
    funext z; omega
  exact heq ▸ h1
theorem isPolyTime_ratNum : IsPolyTime Rat.num :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_fst (enc := fun q : ℚ => (q.num, q.den))
    (fun _ => rfl) (fun _ => rfl)
theorem isPolyTime_ratDen : IsPolyTime Rat.den :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_snd (enc := fun q : ℚ => (q.num, q.den))
    (fun _ => rfl) (fun _ => rfl)
theorem isPolyTime_intCastRat : IsPolyTime (fun z : ℤ => (z : ℚ)) := by
  have h1 : IsPolyTime (fun z : ℤ => (z, (1 : ℕ))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const (1 : ℕ))
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro z
  change bitEncode (((z : ℚ).num, (z : ℚ).den)) = bitEncode (z, (1 : ℕ))
  simp
theorem isPolyTime_natToRat : IsPolyTime (fun n : ℕ => (n : ℚ)) :=
  isPolyTime_comp (f := fun n : ℕ => (n : ℤ)) (g := fun z : ℤ => (z : ℚ))
    isPolyTime_natToInt isPolyTime_intCastRat
theorem isPolyTime_negRat : IsPolyTime (fun q : ℚ => -q) := by
  have h1 : IsPolyTime (fun q : ℚ => (-q.num, q.den)) :=
    isPolyTime_pair (isPolyTime_comp isPolyTime_ratNum isPolyTime_negInt) isPolyTime_ratDen
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro q
  change bitEncode (((-q).num, (-q).den)) = bitEncode (-q.num, q.den)
  simp
private lemma rat_div_nat_num_den (z : ℤ) (d : ℕ) (hd : d ≠ 0) :
    let g := Nat.gcd z.natAbs d
    let qNum : ℤ := if (-z).toNat = 0 then ((z.toNat / g : ℕ) : ℤ) else -(((-z).toNat / g : ℕ) : ℤ)
    let qDen : ℕ := d / g
    ((z : ℚ) / (d : ℚ)).num = qNum ∧ ((z : ℚ) / (d : ℚ)).den = qDen := by
  rw [← Rat.mkRat_eq_div, Rat.num_mkRat, Rat.den_mkRat, Nat.gcd_comm d, if_neg hd, if_neg hd]
  refine ⟨?_,rfl⟩
  by_cases h : 0 ≤ z
  · have hz : z = (z.toNat : ℤ) := by omega
    simp [show (-z).toNat = 0 by omega]
    conv_lhs => lhs; rw [hz]
    simp
  · have hz : z = -(((-z).toNat : ℕ) : ℤ) := by omega
    have abs : (-z).toNat = z.natAbs := by omega
    have dvd : ((z.natAbs.gcd d : ℕ) : ℤ) ∣ (((-z).toNat : ℕ) : ℤ) := by
      exact_mod_cast (abs ▸ Nat.gcd_dvd_left z.natAbs d : z.natAbs.gcd d ∣ (-z).toNat)
    simp [show (-z).toNat ≠ 0 by omega]
    conv_lhs => lhs; rw [hz]
    rw [Int.neg_ediv_of_dvd dvd]
    simp

theorem isPolyTime_divIntRat : IsPolyTime (fun p : ℤ × ℕ => (p.1 : ℚ) / (p.2 : ℚ)) := by
  let gFn : ℤ × ℕ → ℕ := fun p => Nat.gcd p.1.natAbs p.2
  have hgFn : IsPolyTime gFn :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_intNatAbs) isPolyTime_snd
      isPolyTime_gcdNat
  have hCondD0 : IsPolyTime (fun p : ℤ × ℕ => decide (p.2 = 0)) :=
    combineP isPolyTime_snd (isPolyTime_const 0) isPolyTime_eqNat
  have hCondNeg : IsPolyTime (fun p : ℤ × ℕ => decide ((-p.1).toNat = 0)) :=
    combineP (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
        (isPolyTime_const 0)
      isPolyTime_eqNat
  have hPosNum : IsPolyTime (fun p : ℤ × ℕ => ((p.1.toNat / gFn p : ℕ) : ℤ)) :=
    isPolyTime_comp (f := fun p : ℤ × ℕ => p.1.toNat / gFn p) (g := fun n : ℕ => (n : ℤ))
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat) hgFn
        isPolyTime_divNat)
      isPolyTime_natToInt
  have hNegNum : IsPolyTime (fun p : ℤ × ℕ => -((((-p.1).toNat / gFn p : ℕ) : ℤ))) :=
    isPolyTime_comp
      (isPolyTime_comp (f := fun p : ℤ × ℕ => (-p.1).toNat / gFn p) (g := fun n : ℕ => (n : ℤ))
        (combineP (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
            hgFn
          isPolyTime_divNat)
        isPolyTime_natToInt)
      isPolyTime_negInt
  have hNum : IsPolyTime (fun p : ℤ × ℕ =>
      if decide (p.2 = 0) then (0 : ℤ)
      else if decide ((-p.1).toNat = 0) then ((p.1.toNat / gFn p : ℕ) : ℤ)
      else -((((-p.1).toNat / gFn p : ℕ) : ℤ))) :=
    isPolyTime_ite hCondD0 (isPolyTime_const (0 : ℤ)) (isPolyTime_ite hCondNeg hPosNum hNegNum)
  have hDen : IsPolyTime (fun p : ℤ × ℕ => if decide (p.2 = 0) then (1 : ℕ) else p.2 / gFn p) :=
    isPolyTime_ite hCondD0 (isPolyTime_const (1 : ℕ))
      (combineP isPolyTime_snd hgFn isPolyTime_divNat)
  refine isPolyTime_of_bitEncode_eq_cod (isPolyTime_pair hNum hDen) ?_
  intro ⟨z, d⟩
  change bitEncode (((z : ℚ) / (d : ℚ)).num, ((z : ℚ) / (d : ℚ)).den) = bitEncode _
  by_cases hd : d = 0
  · subst hd; simp
  · obtain ⟨hn, hd'⟩ := rat_div_nat_num_den z d hd
    simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte, hn, hd', gFn, decide_eq_true_eq]
theorem isPolyTime_subRat : IsPolyTime (fun p : ℚ × ℚ => p.1 - p.2) := by
  have hAnum : IsPolyTime (fun p : ℚ × ℚ => p.1.num * (p.2.den : ℤ)) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.2.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen) isPolyTime_natToInt)
      isPolyTime_mulInt
  have hBnum : IsPolyTime (fun p : ℚ × ℚ => p.2.num * (p.1.den : ℤ)) :=
    combineP (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.1.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen) isPolyTime_natToInt)
      isPolyTime_mulInt
  have hNum : IsPolyTime (fun p : ℚ × ℚ => p.1.num * (p.2.den : ℤ) - p.2.num * (p.1.den : ℤ)) :=
    combineP hAnum hBnum isPolyTime_subInt
  have hDen : IsPolyTime (fun p : ℚ × ℚ => p.1.den * p.2.den) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen)
      isPolyTime_mulNat
  have h1 := combineP hNum hDen isPolyTime_divIntRat
  have heq : (fun p : ℚ × ℚ =>
      ((p.1.num * (p.2.den : ℤ) - p.2.num * (p.1.den : ℤ) : ℤ) : ℚ) /
        ((p.1.den * p.2.den : ℕ) : ℚ)) =
      (fun p : ℚ × ℚ => p.1 - p.2) := by
    funext ⟨a, b⟩
    have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
    have hb : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
    have had : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hbd : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    conv_rhs => rw [ha, hb]
    push_cast
    field_simp
  exact heq ▸ h1
theorem isPolyTime_mulRat : IsPolyTime (fun p : ℚ × ℚ => p.1 * p.2) := by
  have hNum : IsPolyTime (fun p : ℚ × ℚ => p.1.num * p.2.num) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_ratNum)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
      isPolyTime_mulInt
  have hDen : IsPolyTime (fun p : ℚ × ℚ => p.1.den * p.2.den) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen)
      isPolyTime_mulNat
  have h1 := combineP hNum hDen isPolyTime_divIntRat
  have heq : (fun p : ℚ × ℚ =>
      ((p.1.num * p.2.num : ℤ) : ℚ) / ((p.1.den * p.2.den : ℕ) : ℚ)) =
      (fun p : ℚ × ℚ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
    have hb : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
    conv_rhs => rw [ha, hb]
    push_cast
    ring
  exact heq ▸ h1
private lemma bitEncode_range_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (List.range k)).length ≤ k * (2 * N + 1) := by
  induction k with
  | zero => simp [bitEncode_nil]
  | succ k ih =>
    rw [List.range_succ, bitEncode_append, List.length_append, bitEncode_singleton, length_delimit,
      Nat.succ_mul]
    have h1 := ih (by omega)
    have hlt : k < 2 ^ N := lt_trans hk (Nat.lt_two_pow_self (n := N))
    have hlen : (bitEncode k).length ≤ N := by
      rw [bitEncode_nat_eq]; exact encodeNat_length_le_of_lt_two_pow k N hlt
    nlinarith
theorem isPolyTime_listIndices {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => List.range xs.length) := by
  let addIndex (acc : List ℕ) (_ : α) := acc ++ [acc.length]
  have indices (xs : List α) (k : ℕ) :
      xs.foldl addIndex (List.range k) = List.range (k + xs.length) := by
    induction xs generalizing k with
    | nil => simp
    | cons a xs ih =>
      simp only [List.foldl_cons, addIndex, List.length_range, ← List.range_succ,
        ih, List.length_cons]
      congr 1
      omega
  have acc := isPolyTime_comp (isPolyTime_fst (α:=Bool × List ℕ) (β:=α)) isPolyTime_snd
  have step := combineP acc
    (isPolyTime_comp (isPolyTime_comp acc isPolyTime_listLength) isPolyTime_singleton) isPolyTime_append
  have fold := isPolyTime_foldlCtx (isPolyTime_const (α:=Bool) ([] : List ℕ)) step
    (Polynomial.X * (2 * Polynomial.X + 1)) (by
      intro a done rem
      change (bitEncode (done.foldl addIndex (List.range 0))).length ≤ _
      rw [indices,zero_add]
      let N := (bitEncode (a,done ++ rem)).length
      have len := list_length_le_bitEncode_length (done ++ rem)
      have bound : done.length ≤ N := by
        simp only [N,bitEncode_pair,List.length_append] at *
        omega
      exact (bitEncode_range_len _ _ bound).trans (by
        simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one] using Nat.mul_le_mul_right (2*N+1) bound))
  have run := combineP (isPolyTime_const false) (isPolyTime_id (α:=List α)) fold
  change IsPolyTime (fun xs : List α => xs.foldl addIndex (List.range 0)) at run
  simpa only [indices,zero_add] using run
private lemma foldl_getD_spec {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    (xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)).2 =
      if k ≤ i ∧ i < k + xs.length then xs[i - k]?.getD cur else cur := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    by_cases hki : k = i
    · subst hki
      simp only [decide_true, ↓reduceIte]
      have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + xs.length) := by omega
      have hyes : k ≤ k ∧ k < k + (xs.length + 1) := by omega
      rw [if_neg hnot, if_pos hyes]
      simp
    · simp only [hki, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : k + 1 ≤ i ∧ i < k + 1 + xs.length
      · have hle' : k ≤ i ∧ i < k + (xs.length + 1) := by omega
        rw [if_pos hle, if_pos hle']
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        rw [hsub]
        rfl
      · have hnot' : ¬ (k ≤ i ∧ i < k + (xs.length + 1)) := by omega
        rw [if_neg hle, if_neg hnot']
private lemma foldl_getD_inv {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    let res := xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)
    res.1 = k + xs.length ∧ (res.2 = cur ∨ res.2 ∈ xs) := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (k + 1) (if decide (k = i) then x else cur)
    refine ⟨by omega, ?_⟩
    rcases h1.2 with heq | hmem
    · rw [heq]
      by_cases h : k = i
      · simp [h]
      · simp [h]
    · exact Or.inr (List.mem_cons_of_mem _ hmem)
theorem isPolyTime_listGetD {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
  have hCond : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => decide (q.1.2.1 = q.1.1)) :=
    combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      isPolyTime_eqNat
  have hK : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => q.1.2.1 + 1) :=
    isPolyTime_comp
      (f := fun q : (ℕ × (ℕ × α)) × α => (q.1.2.1, (1 : ℕ)))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_const (1 : ℕ)))
      isPolyTime_addNat
  have hCur : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α =>
      if decide (q.1.2.1 = q.1.1) then q.2 else q.1.2.2) :=
    isPolyTime_ite hCond isPolyTime_snd
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
  have hStep := isPolyTime_pair hK hCur
  let D : ℕ := (bitEncode d).length
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C (D + 1)
  have hFold : IsPolyTime (fun p : ℕ × List α =>
      p.2.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.1) then x else st.2)) ((0 : ℕ), d)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), d)) hStep B ?_
    intro i done rem
    let N := (bitEncode (i, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => (b.1 + 1, if decide (b.1 = i) then g else b.2)) ((0 : ℕ), d) =
        done.foldl (fun (st : ℕ × α) (x : α) =>
          (st.1 + 1, if decide (st.1 = i) then x else st.2)) ((0 : ℕ), d) := rfl
    rw [hfold_eq]
    obtain ⟨hk, hmem⟩ := foldl_getD_inv i done 0 d
    rw [zero_add] at hk
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hk_len : (encodeNat done.length).length ≤ N :=
      encodeNat_length_le_of_lt_two_pow done.length N (lt_of_le_of_lt hdone_len Nat.lt_two_pow_self)
    have hcur_len : (bitEncode (done.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = i) then x else st.2)) (0, d)).2).length ≤ D + N := by
      rcases hmem with heq | hmem
      · rw [heq]; omega
      · have h1 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hmem)
        have h2 : (bitEncode (done ++ rem)).length ≤ N := by
          simp only [N, bitEncode_pair, List.length_append]; omega
        omega
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, hk]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPrep : IsPolyTime (fun p : List α × ℕ => (p.2, p.1)) :=
    isPolyTime_pair isPolyTime_snd isPolyTime_fst
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun p : List α × ℕ =>
      (p.1.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.2) then x else st.2)) ((0 : ℕ), d)).2) =
      (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
    funext ⟨xs, i⟩
    rw [foldl_getD_spec]
    by_cases hi : i < xs.length
    · simp [hi]
    · simp [hi]
  exact heq ▸ hComp
end PolyTimeRatLib

namespace SqrtMotion

open OMA.S_wpc_graph_isomorphism_in_p
open OMA_wpc_gi_R1_H1
open Computability Turing BitstringEncoding ComplexityTheory
open PolyTimeLib PolyTimeRatLib

/-! Section A: Padding graph construction, structural invariants, and sqrt-motion witness. -/

def padSize (n : ℕ) : ℕ := n + n * n

lemma lt_padSize {n x : ℕ} (h : x < n) : x < padSize n :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right n (n * n))

def padAdj (g : FiniteGraph) (u v : Fin (padSize g.n)) : Prop :=
  ∃ (hu : u.val < g.n) (hv : v.val < g.n), g.graph.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩

def padGraph (g : FiniteGraph) : SimpleGraph (Fin (padSize g.n)) where
  Adj := padAdj g
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, g.graph.symm.symm _ _ h⟩⟩
  loopless := ⟨fun _ ⟨_hu, _, h⟩ => g.graph.loopless.irrefl _ h⟩

def pad (g : FiniteGraph) : FiniteGraph := ⟨padSize g.n, padGraph g⟩

def f (g : FiniteGraph) : FiniteGraph := gadget (pad g)

def liftPadIso {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    padGraph ⟨n, G⟩ ≃g padGraph ⟨n, H⟩ where
  toFun u :=
    if hu : u.val < n then ⟨(e ⟨u.val, hu⟩).val, lt_padSize (e ⟨u.val, hu⟩).isLt⟩
    else u
  invFun u :=
    if hu : u.val < n then ⟨(e.symm ⟨u.val, hu⟩).val, lt_padSize (e.symm ⟨u.val, hu⟩).isLt⟩
    else u
  left_inv u := by
    by_cases hu : u.val < n
    · have h1 : (e ⟨u.val, hu⟩).val < n := (e ⟨u.val, hu⟩).isLt
      simp only [hu, ↓reduceDIte, h1]
      ext; simp
    · simp [hu]
  right_inv u := by
    by_cases hu : u.val < n
    · have h1 : (e.symm ⟨u.val, hu⟩).val < n := (e.symm ⟨u.val, hu⟩).isLt
      simp only [hu, ↓reduceDIte, h1]
      ext; simp
    · simp [hu]
  map_rel_iff' := by
    intro u v
    show padAdj ⟨n, H⟩ (if hu : u.val < n then ⟨(e ⟨u.val, hu⟩).val, lt_padSize (e ⟨u.val, hu⟩).isLt⟩ else u)
      (if hv : v.val < n then ⟨(e ⟨v.val, hv⟩).val, lt_padSize (e ⟨v.val, hv⟩).isLt⟩ else v) ↔
      padAdj ⟨n, G⟩ u v
    unfold padAdj
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · have h1 : (e ⟨u.val, hu⟩).val < n := (e ⟨u.val, hu⟩).isLt
      have h2 : (e ⟨v.val, hv⟩).val < n := (e ⟨v.val, hv⟩).isLt
      simp only [hu, hv, ↓reduceDIte, h1, h2, exists_true_left, Fin.eta]
      exact e.map_rel_iff
    · simp only [hu, hv, ↓reduceDIte]
      constructor
      · rintro ⟨_, hv', _⟩; exact False.elim hv'
      · rintro ⟨_, hv', _⟩; exact False.elim hv'
    · simp only [hu, hv, ↓reduceDIte]
      constructor
      · rintro ⟨hu', _, _⟩; exact False.elim hu'
      · rintro ⟨hu', _, _⟩; exact False.elim hu'
    · simp only [hu, hv, ↓reduceDIte]
      constructor
      · rintro ⟨hu', _, _⟩; exact False.elim hu'
      · rintro ⟨hu', _, _⟩; exact False.elim hu'

lemma pad_iso_iff {n : ℕ} (G H : SimpleGraph (Fin n)) :
    Nonempty (padGraph ⟨n, G⟩ ≃g padGraph ⟨n, H⟩) ↔ Nonempty (G ≃g H) := by
  classical
  constructor
  · rintro ⟨φ⟩
    let Sg : Finset (Fin n) := Finset.univ.filter fun u => ∃ v, G.Adj u v
    let Sh : Finset (Fin n) := Finset.univ.filter fun u => ∃ v, H.Adj u v
    have hact_map : ∀ u : Fin n, u ∈ Sg →
        (φ ⟨u.val, lt_padSize u.isLt⟩).val < n := by
      intro u hu
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hu).2
      have hadj : (padGraph ⟨n, G⟩).Adj ⟨u.val, lt_padSize u.isLt⟩ ⟨v.val, lt_padSize v.isLt⟩ :=
        ⟨u.isLt, v.isLt, hv⟩
      exact (φ.map_rel_iff.mpr hadj).1
    have hact_mem : ∀ u : Fin n, (hu : u ∈ Sg) →
        (⟨(φ ⟨u.val, lt_padSize u.isLt⟩).val, hact_map u hu⟩ : Fin n) ∈ Sh := by
      intro u hu
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hu).2
      have hadj : (padGraph ⟨n, G⟩).Adj ⟨u.val, lt_padSize u.isLt⟩ ⟨v.val, lt_padSize v.isLt⟩ :=
        ⟨u.isLt, v.isLt, hv⟩
      obtain ⟨_, h2, hrel⟩ := φ.map_rel_iff.mpr hadj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨_, h2⟩, hrel⟩⟩
    have hact_inv_map : ∀ u : Fin n, u ∈ Sh →
        (φ.symm ⟨u.val, lt_padSize u.isLt⟩).val < n := by
      intro u hu
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hu).2
      have hadj : (padGraph ⟨n, H⟩).Adj ⟨u.val, lt_padSize u.isLt⟩ ⟨v.val, lt_padSize v.isLt⟩ :=
        ⟨u.isLt, v.isLt, hv⟩
      exact (φ.symm.map_rel_iff.mpr hadj).1
    have hact_inv_mem : ∀ u : Fin n, (hu : u ∈ Sh) →
        (⟨(φ.symm ⟨u.val, lt_padSize u.isLt⟩).val, hact_inv_map u hu⟩ : Fin n) ∈ Sg := by
      intro u hu
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hu).2
      have hadj : (padGraph ⟨n, H⟩).Adj ⟨u.val, lt_padSize u.isLt⟩ ⟨v.val, lt_padSize v.isLt⟩ :=
        ⟨u.isLt, v.isLt, hv⟩
      obtain ⟨_, h2, hrel⟩ := φ.symm.map_rel_iff.mpr hadj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨_, h2⟩, hrel⟩⟩
    let eAct : {u : Fin n // u ∈ Sg} ≃ {u : Fin n // u ∈ Sh} :=
      { toFun := fun ⟨u, hu⟩ => ⟨⟨(φ ⟨u.val, lt_padSize u.isLt⟩).val, hact_map u hu⟩, hact_mem u hu⟩
        invFun := fun ⟨u, hu⟩ => ⟨⟨(φ.symm ⟨u.val, lt_padSize u.isLt⟩).val, hact_inv_map u hu⟩, hact_inv_mem u hu⟩
        left_inv := fun ⟨u, hu⟩ => by
          ext; dsimp only
          have h1 : (⟨(φ ⟨u.val, lt_padSize u.isLt⟩).val, lt_padSize (hact_map u hu)⟩ : Fin (padSize n)) =
              φ ⟨u.val, lt_padSize u.isLt⟩ := by ext; rfl
          rw [h1, φ.symm_apply_apply]
        right_inv := fun ⟨u, hu⟩ => by
          ext; dsimp only
          have h1 : (⟨(φ.symm ⟨u.val, lt_padSize u.isLt⟩).val, lt_padSize (hact_inv_map u hu)⟩ : Fin (padSize n)) =
              φ.symm ⟨u.val, lt_padSize u.isLt⟩ := by ext; rfl
          rw [h1, φ.apply_symm_apply] }
    have hcard_act : Sg.card = Sh.card := by
      have h1 := Fintype.card_congr eAct
      simpa only [Fintype.card_coe] using h1
    have hcard_iso : Fintype.card {u : Fin n // u ∉ Sg} = Fintype.card {u : Fin n // u ∉ Sh} := by
      have hc1 : Fintype.card {u : Fin n // u ∉ Sg} = (Finset.univ.filter fun u => u ∉ Sg).card := by
        rw [Fintype.card_subtype]
      have hc2 : Fintype.card {u : Fin n // u ∉ Sh} = (Finset.univ.filter fun u => u ∉ Sh).card := by
        rw [Fintype.card_subtype]
      have hs1 : Sg.card + (Finset.univ.filter fun u => u ∉ Sg).card = n := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun u => u ∈ Sg)
        simpa [Finset.filter_mem_eq_inter] using this
      have hs2 : Sh.card + (Finset.univ.filter fun u => u ∉ Sh).card = n := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun u => u ∈ Sh)
        simpa [Finset.filter_mem_eq_inter] using this
      omega
    let eIso : {u : Fin n // u ∉ Sg} ≃ {u : Fin n // u ∉ Sh} := Fintype.equivOfCardEq hcard_iso
    refine ⟨{
      toFun := fun u => if hu : u ∈ Sg then (eAct ⟨u, hu⟩).1 else (eIso ⟨u, hu⟩).1
      invFun := fun v => if hv : v ∈ Sh then (eAct.symm ⟨v, hv⟩).1 else (eIso.symm ⟨v, hv⟩).1
      left_inv := fun u => by
        by_cases hu : u ∈ Sg
        · have hmem : (eAct ⟨u, hu⟩).1 ∈ Sh := (eAct ⟨u, hu⟩).2
          simp only [hu, ↓reduceDIte, hmem]
          exact congrArg Subtype.val (eAct.symm_apply_apply ⟨u, hu⟩)
        · have hmem : (eIso ⟨u, hu⟩).1 ∉ Sh := (eIso ⟨u, hu⟩).2
          simp only [hu, ↓reduceDIte, hmem]
          exact congrArg Subtype.val (eIso.symm_apply_apply ⟨u, hu⟩)
      right_inv := fun v => by
        by_cases hv : v ∈ Sh
        · have hmem : (eAct.symm ⟨v, hv⟩).1 ∈ Sg := (eAct.symm ⟨v, hv⟩).2
          simp only [hv, ↓reduceDIte, hmem]
          exact congrArg Subtype.val (eAct.apply_symm_apply ⟨v, hv⟩)
        · have hmem : (eIso.symm ⟨v, hv⟩).1 ∉ Sg := (eIso.symm ⟨v, hv⟩).2
          simp only [hv, ↓reduceDIte, hmem]
          exact congrArg Subtype.val (eIso.apply_symm_apply ⟨v, hv⟩)
      map_rel_iff' := fun {u v} => by
        show H.Adj (if hu : u ∈ Sg then (eAct ⟨u, hu⟩).1 else (eIso ⟨u, hu⟩).1)
          (if hv : v ∈ Sg then (eAct ⟨v, hv⟩).1 else (eIso ⟨v, hv⟩).1) ↔ G.Adj u v
        by_cases hu : u ∈ Sg
        · by_cases hv : v ∈ Sg
          · simp only [hu, hv, ↓reduceDIte]
            have hrel := φ.map_rel_iff (a := (⟨u.val, lt_padSize u.isLt⟩ : Fin (padSize n)))
              (b := (⟨v.val, lt_padSize v.isLt⟩ : Fin (padSize n)))
            constructor
            · intro hH
              have hpadH : (padGraph ⟨n, H⟩).Adj
                  (φ ⟨u.val, lt_padSize u.isLt⟩) (φ ⟨v.val, lt_padSize v.isLt⟩) :=
                ⟨hact_map u hu, hact_map v hv, hH⟩
              obtain ⟨_, _, hG⟩ := hrel.mp hpadH
              exact hG
            · intro hG
              have hpadG : (padGraph ⟨n, G⟩).Adj ⟨u.val, lt_padSize u.isLt⟩ ⟨v.val, lt_padSize v.isLt⟩ :=
                ⟨u.isLt, v.isLt, hG⟩
              obtain ⟨_, _, hH⟩ := hrel.mpr hpadG
              exact hH
          · simp only [hu, hv, ↓reduceDIte]
            have hnoG : ¬ G.Adj u v := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, G.symm.symm _ _ h⟩⟩)
            have hnoH : ¬ H.Adj (eAct ⟨u, hu⟩).1 (eIso ⟨v, hv⟩).1 := fun h =>
              (eIso ⟨v, hv⟩).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, H.symm.symm _ _ h⟩⟩)
            exact iff_of_false hnoH hnoG
        · simp only [hu, ↓reduceDIte]
          have hnoG : ¬ G.Adj u v := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, h⟩⟩)
          have hnoH : ¬ H.Adj (eIso ⟨u, hu⟩).1 (if hv : v ∈ Sg then (eAct ⟨v, hv⟩).1 else (eIso ⟨v, hv⟩).1) := fun h =>
            (eIso ⟨u, hu⟩).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, h⟩⟩)
          exact iff_of_false hnoH hnoG
    }⟩
  · rintro ⟨e⟩
    exact ⟨liftPadIso e⟩

lemma f_equal_order (g h : FiniteGraph) (hlen : g.n = h.n) :
    (f g).n = (f h).n ∧
    isIsomorphic (f g, f h) = isIsomorphic (g, h) ∧
    (isIsomorphic (g, h) = true →
      ∃ e : (f g).graph ≃g (f h).graph,
        Nat.card {u : Fin (f g).n // (e u).val ≠ u.val} ≤ Nat.sqrt (f g).n) := by
  rcases g with ⟨n, G⟩
  rcases h with ⟨m, H⟩
  dsimp only at hlen
  subst hlen
  refine ⟨rfl, ?_, ?_⟩
  · rw [f, f, gadget_iso (pad ⟨n, G⟩) (pad ⟨n, H⟩)]
    classical
    simp only [isIsomorphic]
    by_cases hG : Nonempty (G ≃g H)
    · have hP : Nonempty (padGraph ⟨n, G⟩ ≃g padGraph ⟨n, H⟩) := (pad_iso_iff G H).mpr hG
      simp [pad, hG, hP]
    · have hP : ¬ Nonempty (padGraph ⟨n, G⟩ ≃g padGraph ⟨n, H⟩) := fun hp => hG ((pad_iso_iff G H).mp hp)
      simp [pad, hG, hP]
  · intro hiso
    have hne : Nonempty (G ≃g H) := by
      simpa [isIsomorphic] using hiso
    rcases hne with ⟨e⟩
    let ePad : padGraph ⟨n, G⟩ ≃g padGraph ⟨n, H⟩ := liftPadIso e
    let eFull : fullGraph ⟨padSize n, padGraph ⟨n, G⟩⟩ ≃g fullGraph ⟨padSize n, padGraph ⟨n, H⟩⟩ :=
      liftIsoFull ePad
    refine ⟨eFull, ?_⟩
    have hmoved_lt : ∀ x : Fin (fullSize (padSize n)), (eFull x).val ≠ x.val →
        (OMA_wpc_gi_R1_H1.proj (padSize n) x).val < n := by
      intro x hx
      by_contra hge
      push Not at hge
      apply hx
      have hhalf : liftIsoHalf ePad (OMA_wpc_gi_R1_H1.proj (padSize n) x) =
          OMA_wpc_gi_R1_H1.proj (padSize n) x := by
        ext
        simp only [liftIsoHalf, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
        by_cases hp : (OMA_wpc_gi_R1_H1.proj (padSize n) x).val < padSize n
        · simp only [hp, ↓reduceDIte, ePad, liftPadIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
          have hnot : ¬ (OMA_wpc_gi_R1_H1.proj (padSize n) x).val < n := by omega
          simp [hnot]
        · simp [hp]
      have hfull : eFull x = x := by
        simp only [eFull, liftIsoFull, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
        rw [hhalf, liftV_side_proj]
      rw [hfull]
    let toPair : {x : Fin (fullSize (padSize n)) // (eFull x).val ≠ x.val} → Bool × Fin n :=
      fun ⟨x, hx⟩ => (side (padSize n) x, ⟨(OMA_wpc_gi_R1_H1.proj (padSize n) x).val, hmoved_lt x hx⟩)
    have hinj : Function.Injective toPair := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hs : side (padSize n) x = side (padSize n) y := congrArg Prod.fst hxy
      have hp : OMA_wpc_gi_R1_H1.proj (padSize n) x = OMA_wpc_gi_R1_H1.proj (padSize n) y :=
        Fin.ext (congrArg (fun p => p.2.val) hxy)
      apply Subtype.ext
      change x = y
      rw [← liftV_side_proj (padSize n) x, ← liftV_side_proj (padSize n) y, hs, hp]
    have hcard_le : Nat.card {x : Fin (fullSize (padSize n)) // (eFull x).val ≠ x.val} ≤ 2 * n := by
      have h1 : Fintype.card {x : Fin (fullSize (padSize n)) // (eFull x).val ≠ x.val} ≤
          Fintype.card (Bool × Fin n) := Fintype.card_le_of_injective toPair hinj
      rw [Nat.card_eq_fintype_card]
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h1
      exact h1
    have hsqrt : 2 * n ≤ Nat.sqrt (f ⟨n, G⟩).n := by
      rw [Nat.le_sqrt]
      show (2 * n) * (2 * n) ≤ fullSize (padSize n)
      unfold fullSize padSize
      nlinarith
    exact le_trans hcard_le hsqrt

/-! Section B: Raw bitstring framing TM2 bridges (encRaw and decRaw). -/

lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl

lemma bitEncode_listBool_cons (b : Bool) (xs : List Bool) :
    bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl

lemma bitEncode_listBool_len (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [bitEncode_listBool_cons, List.length_cons, List.length_cons, List.length_cons,
      List.length_cons, ih]
    omega

def encRawTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m
    | false =>
      .pop 0 (fun _ o => o)
        (.branch (fun o => o.isSome)
          (.push 1 (fun o => o.getD false) (.goto (fun _ => false)))
          (.goto (fun _ => true)))
    | true =>
      .pop 1 (fun _ o => o)
        (.branch (fun o => o.isSome)
          (.push 2 (fun _ => false)
            (.push 2 (fun o => o.getD false)
              (.push 2 (fun _ => true) (.goto (fun _ => true)))))
          (.load (fun _ => none) .halt))

def mkStk3 (s0 s1 s2 : List Bool) : Fin 3 → List Bool
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2

lemma encRaw_rev (xs acc : List Bool) (v : Option Bool) :
    (flip bind encRawTM.step)^[xs.length + 1]
      (some ⟨some false, v, mkStk3 xs acc []⟩) =
    some ⟨some true, none, mkStk3 [] (xs.reverse ++ acc) []⟩ := by
  induction xs generalizing acc v with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one, List.reverse_nil, List.nil_append]
    change encRawTM.step ⟨some false, v, mkStk3 [] acc []⟩ = _
    simp only [FinTM2.step, TM2.step, encRawTM, TM2.stepAux, mkStk3, List.head?_nil,
      Option.isSome_none, cond_false, List.tail_nil]
    congr 1; congr 1; funext k; fin_cases k <;> rfl
  | cons b xs ih =>
    rw [List.length_cons, show xs.length + 1 + 1 = (xs.length + 1) + 1 by omega,
      Function.iterate_succ_apply]
    have hstep : flip bind encRawTM.step (some ⟨some false, v, mkStk3 (b :: xs) acc []⟩) =
        some ⟨some false, some b, mkStk3 xs (b :: acc) []⟩ := by
      change encRawTM.step ⟨some false, v, mkStk3 (b :: xs) acc []⟩ = _
      simp only [FinTM2.step, TM2.step, encRawTM, TM2.stepAux, mkStk3, List.head?_cons,
        Option.isSome_some, Option.getD_some, List.tail_cons, cond_true]
      congr 1; congr 1; funext k; fin_cases k <;> rfl
    rw [hstep, ih (b :: acc) (some b), List.reverse_cons, List.append_assoc, List.singleton_append]

lemma encRaw_emit (ys acc : List Bool) (v : Option Bool) :
    (flip bind encRawTM.step)^[ys.length + 1]
      (some ⟨some true, v, mkStk3 [] ys acc⟩) =
    some ⟨none, none, mkStk3 [] [] (bitEncode ys.reverse ++ acc)⟩ := by
  induction ys generalizing acc v with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one,
      List.reverse_nil, bitEncode_listBool_nil, List.nil_append]
    change encRawTM.step ⟨some true, v, mkStk3 [] [] acc⟩ = _
    simp only [FinTM2.step, TM2.step, encRawTM, TM2.stepAux, mkStk3, List.head?_nil,
      Option.isSome_none, cond_false, List.tail_nil]
    congr 1; congr 1; funext k; fin_cases k <;> rfl
  | cons b ys ih =>
    rw [List.length_cons, show ys.length + 1 + 1 = (ys.length + 1) + 1 by omega,
      Function.iterate_succ_apply]
    have hstep : flip bind encRawTM.step (some ⟨some true, v, mkStk3 [] (b :: ys) acc⟩) =
        some ⟨some true, some b, mkStk3 [] ys (true :: b :: false :: acc)⟩ := by
      change encRawTM.step ⟨some true, v, mkStk3 [] (b :: ys) acc⟩ = _
      simp only [FinTM2.step, TM2.step, encRawTM, TM2.stepAux, mkStk3, List.head?_cons,
        Option.isSome_some, Option.getD_some, List.tail_cons, cond_true]
      congr 1; congr 1; funext k; fin_cases k <;> rfl
    rw [hstep, ih (true :: b :: false :: acc) (some b)]
    have happ : bitEncode (b :: ys).reverse ++ acc = bitEncode ys.reverse ++ (true :: b :: false :: acc) := by
      rw [List.reverse_cons, bitEncode_append, List.append_assoc]
      rfl
    rw [happ]

noncomputable def encRaw_poly : TM2ComputableInPolyTime (id : List Bool → List Bool) (bitEncode : List Bool → List Bool) id where
  tm := encRawTM
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  outputsFun xs := by
    refine ⟨⟨(xs.length + 1) + (xs.length + 1), ?_⟩, ?_⟩
    · change (flip bind encRawTM.step)^[(xs.length + 1) + (xs.length + 1)]
        (some (initList encRawTM (xs.map id))) =
        some (haltList encRawTM ((bitEncode xs).map id))
      have hinit : initList encRawTM (xs.map id) = ⟨some false, none, mkStk3 xs [] []⟩ := by
        simp only [initList, encRawTM, List.map_id]
        congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList encRawTM ((bitEncode xs).map id) = ⟨none, none, mkStk3 [] [] (bitEncode xs)⟩ := by
        simp only [haltList, encRawTM, List.map_id]
        congr 1; funext k; fin_cases k <;> rfl
      rw [hinit, hhalt, Function.iterate_add_apply, encRaw_rev, List.append_nil]
      have h2 := encRaw_emit xs.reverse [] none
      rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h2
      exact h2
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
      omega

def decRawTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m
    | false =>
      .pop 0 (fun _ o => o)
        (.branch (fun o => o.isSome)
          (.pop 0 (fun _ o => o)
            (.pop 0 (fun s _ => s)
              (.push 1 (fun o => o.getD false) (.goto (fun _ => false)))))
          (.goto (fun _ => true)))
    | true =>
      .pop 1 (fun _ o => o)
        (.branch (fun o => o.isSome)
          (.push 2 (fun o => o.getD false) (.goto (fun _ => true)))
          (.load (fun _ => none) .halt))

lemma decRaw_read (xs acc : List Bool) (v : Option Bool) :
    (flip bind decRawTM.step)^[xs.length + 1]
      (some ⟨some false, v, mkStk3 (bitEncode xs) acc []⟩) =
    some ⟨some true, none, mkStk3 [] (xs.reverse ++ acc) []⟩ := by
  induction xs generalizing acc v with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one,
      List.reverse_nil, List.nil_append, bitEncode_listBool_nil]
    change decRawTM.step ⟨some false, v, mkStk3 [] acc []⟩ = _
    simp only [FinTM2.step, TM2.step, decRawTM, TM2.stepAux, mkStk3, List.head?_nil,
      Option.isSome_none, cond_false, List.tail_nil]
    congr 1; congr 1; funext k; fin_cases k <;> rfl
  | cons b xs ih =>
    rw [List.length_cons, show xs.length + 1 + 1 = (xs.length + 1) + 1 by omega,
      Function.iterate_succ_apply, bitEncode_listBool_cons]
    have hstep : flip bind decRawTM.step
        (some ⟨some false, v, mkStk3 (true :: b :: false :: bitEncode xs) acc []⟩) =
        some ⟨some false, some b, mkStk3 (bitEncode xs) (b :: acc) []⟩ := by
      change decRawTM.step ⟨some false, v, mkStk3 (true :: b :: false :: bitEncode xs) acc []⟩ = _
      simp only [FinTM2.step, TM2.step, decRawTM, TM2.stepAux, mkStk3, List.head?_cons,
        Option.isSome_some, List.tail_cons, cond_true]
      congr 1; congr 1; funext k; fin_cases k <;> rfl
    rw [hstep, ih (b :: acc) (some b), List.reverse_cons, List.append_assoc, List.singleton_append]

lemma decRaw_emit (ys acc : List Bool) (v : Option Bool) :
    (flip bind decRawTM.step)^[ys.length + 1]
      (some ⟨some true, v, mkStk3 [] ys acc⟩) =
    some ⟨none, none, mkStk3 [] [] (ys.reverse ++ acc)⟩ := by
  induction ys generalizing acc v with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one,
      List.reverse_nil, List.nil_append]
    change decRawTM.step ⟨some true, v, mkStk3 [] [] acc⟩ = _
    simp only [FinTM2.step, TM2.step, decRawTM, TM2.stepAux, mkStk3, List.head?_nil,
      Option.isSome_none, cond_false, List.tail_nil]
    congr 1; congr 1; funext k; fin_cases k <;> rfl
  | cons b ys ih =>
    rw [List.length_cons, show ys.length + 1 + 1 = (ys.length + 1) + 1 by omega,
      Function.iterate_succ_apply]
    have hstep : flip bind decRawTM.step (some ⟨some true, v, mkStk3 [] (b :: ys) acc⟩) =
        some ⟨some true, some b, mkStk3 [] ys (b :: acc)⟩ := by
      change decRawTM.step ⟨some true, v, mkStk3 [] (b :: ys) acc⟩ = _
      simp only [FinTM2.step, TM2.step, decRawTM, TM2.stepAux, mkStk3, List.head?_cons,
        Option.isSome_some, Option.getD_some, List.tail_cons, cond_true]
      congr 1; congr 1; funext k; fin_cases k <;> rfl
    rw [hstep, ih (b :: acc) (some b), List.reverse_cons, List.append_assoc, List.singleton_append]

noncomputable def decRaw_poly : TM2ComputableInPolyTime (bitEncode : List Bool → List Bool) (id : List Bool → List Bool) id where
  tm := decRawTM
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  outputsFun xs := by
    refine ⟨⟨(xs.length + 1) + (xs.length + 1), ?_⟩, ?_⟩
    · change (flip bind decRawTM.step)^[(xs.length + 1) + (xs.length + 1)]
        (some (initList decRawTM ((bitEncode xs).map id))) =
        some (haltList decRawTM (xs.map id))
      have hinit : initList decRawTM ((bitEncode xs).map id) = ⟨some false, none, mkStk3 (bitEncode xs) [] []⟩ := by
        simp only [initList, decRawTM, List.map_id]
        congr 1; funext k; fin_cases k <;> rfl
      have hhalt : haltList decRawTM (xs.map id) = ⟨none, none, mkStk3 [] [] xs⟩ := by
        simp only [haltList, decRawTM, List.map_id]
        congr 1; funext k; fin_cases k <;> rfl
      rw [hinit, hhalt, Function.iterate_add_apply, decRaw_read, List.append_nil]
      have h2 := decRaw_emit xs.reverse [] none
      rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h2
      exact h2
    · have hlen := bitEncode_listBool_len xs
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega

lemma tm2_of_isPolyTime_bits {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {fn : α → β} {bits : List Bool → List Bool}
    (hpoly : IsPolyTime bits) (hspec : ∀ x, bits (ea x) = eb (fn x)) :
    Nonempty (TM2ComputableInPolyTime ea eb fn) := by
  rcases hpoly with ⟨Mb⟩
  obtain ⟨M1⟩ := CompTM2.tm2_poly_comp encRaw_poly Mb
  obtain ⟨M2⟩ := CompTM2.tm2_poly_comp M1 decRaw_poly
  refine ⟨{
    tm := M2.tm
    inputAlphabet := M2.inputAlphabet
    outputAlphabet := M2.outputAlphabet
    time := M2.time
    outputsFun := fun x => by
      have h := M2.outputsFun (ea x)
      simpa only [id_eq, hspec x] using h
  }⟩

lemma tm2_of_isPolyTime_bitsBool {α : Type} {ea : α → List Bool}
    {fn : α → Bool} {bits : List Bool → Bool}
    (hpoly : IsPolyTime bits) (hspec : ∀ x, bits (ea x) = fn x) :
    Nonempty (TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool fn) := by
  rcases hpoly with ⟨Mb⟩
  obtain ⟨M1⟩ := CompTM2.tm2_poly_comp encRaw_poly Mb
  refine ⟨{
    tm := M1.tm
    inputAlphabet := M1.inputAlphabet
    outputAlphabet := M1.outputAlphabet
    time := M1.time
    outputsFun := fun x => by
      have h := M1.outputsFun (ea x)
      change TM2OutputsInTime M1.tm ((ea x).map M1.inputAlphabet.invFun)
        (some ((bitEncode (bits (ea x))).map M1.outputAlphabet.invFun))
        (M1.time.eval (ea x).length) at h
      have heq : bitEncode (bits (ea x)) = OMA.S_wpc_graph_isomorphism_in_p.encodeBool (fn x) := by
        rw [hspec x]; rfl
      rw [heq] at h
      exact h
  }⟩

/-! Section C: Two-branch TM2 conjunction combiner (tm2_poly_and). -/

namespace AndTM

abbrev AndK {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂) :=
  Fin 4 ⊕ (M₁.tm.K ⊕ M₂.tm.K)

abbrev AndΛ {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂) :=
  Fin 4 ⊕ (M₁.tm.Λ ⊕ M₂.tm.Λ)

abbrev Andσ {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂) :=
  M₁.tm.σ × M₂.tm.σ × Option Bool × Option Bool

abbrev AndΓ {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂) :
    AndK M₁ M₂ → Type
  | .inl _ => Bool
  | .inr (.inl k) => M₁.tm.Γ k
  | .inr (.inr k) => M₂.tm.Γ k

def andKDecEq {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂) :
    DecidableEq (AndK M₁ M₂) := by
  let := M₁.tm.kDecidableEq
  let := M₂.tm.kDecidableEq
  infer_instance

def liftAnd1 {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂) :
    TM2.Stmt M₁.tm.Γ M₁.tm.Λ M₁.tm.σ →
    TM2.Stmt (AndΓ M₁ M₂) (AndΛ M₁ M₂) (Andσ M₁ M₂)
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.1) (liftAnd1 M₁ M₂ q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => (f s.1 o, s.2)) (liftAnd1 M₁ M₂ q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => (f s.1 o, s.2)) (liftAnd1 M₁ M₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftAnd1 M₁ M₂ q₁) (liftAnd1 M₁ M₂ q₂)
  | .goto f => .goto (fun s => .inr (.inl (f s.1)))
  | .load f q => .load (fun s => (f s.1, s.2)) (liftAnd1 M₁ M₂ q)
  | .halt => .goto (fun _ => .inr (.inr M₂.tm.main))

def liftAnd2 {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂) :
    TM2.Stmt M₂.tm.Γ M₂.tm.Λ M₂.tm.σ →
    TM2.Stmt (AndΓ M₁ M₂) (AndΛ M₁ M₂) (Andσ M₁ M₂)
  | .push k f q => .push (.inr (.inr k)) (fun s => f s.2.1) (liftAnd2 M₁ M₂ q)
  | .peek k f q => .peek (.inr (.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftAnd2 M₁ M₂ q)
  | .pop k f q => .pop (.inr (.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftAnd2 M₁ M₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (liftAnd2 M₁ M₂ q₁) (liftAnd2 M₁ M₂ q₂)
  | .goto f => .goto (fun s => .inr (.inr (f s.2.1)))
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (liftAnd2 M₁ M₂ q)
  | .halt => .goto (fun _ => .inl 3)

abbrev andTM {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂) : FinTM2 where
  K := AndK M₁ M₂
  kDecidableEq := andKDecEq M₁ M₂
  kFin := @instFintypeSum _ _ _ (@instFintypeSum _ _ M₁.tm.kFin M₂.tm.kFin)
  k₀ := .inl 0
  k₁ := .inl 3
  Γ := AndΓ M₁ M₂
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  Λ := AndΛ M₁ M₂
  ΛFin := @instFintypeSum _ _ _ (@instFintypeSum _ _ M₁.tm.ΛFin M₂.tm.ΛFin)
  main := .inl 0
  σ := Andσ M₁ M₂
  σFin := @instFintypeProd _ _ M₁.tm.σFin (@instFintypeProd _ _ M₂.tm.σFin _)
  initialState := (M₁.tm.initialState, M₂.tm.initialState, none, none)
  m := fun
    | .inl ⟨0, _⟩ =>
      .pop (.inl 0) (fun s o => (s.1, s.2.1, o, s.2.2.2))
        (.branch (fun s => s.2.2.1.isSome)
          (.push (.inl 1) (fun s => s.2.2.1.getD false)
            (.push (.inl 2) (fun s => s.2.2.1.getD false) (.goto (fun _ => .inl 0))))
          (.goto (fun _ => .inl 1)))
    | .inl ⟨1, _⟩ =>
      .pop (.inl 1) (fun s o => (s.1, s.2.1, o, s.2.2.2))
        (.branch (fun s => s.2.2.1.isSome)
          (.push (.inr (.inl M₁.tm.k₀)) (fun s => M₁.inputAlphabet.invFun (s.2.2.1.getD false))
            (.goto (fun _ => .inl 1)))
          (.goto (fun _ => .inl 2)))
    | .inl ⟨2, _⟩ =>
      .pop (.inl 2) (fun s o => (s.1, s.2.1, o, s.2.2.2))
        (.branch (fun s => s.2.2.1.isSome)
          (.push (.inr (.inr M₂.tm.k₀)) (fun s => M₂.inputAlphabet.invFun (s.2.2.1.getD false))
            (.goto (fun _ => .inl 2)))
          (.goto (fun _ => .inr (.inl M₁.tm.main))))
    | .inl ⟨3, _⟩ =>
      .pop (.inr (.inl M₁.tm.k₁)) (fun s o => (s.1, s.2.1, o.map M₁.outputAlphabet, s.2.2.2))
        (.pop (.inr (.inr M₂.tm.k₁)) (fun s o => (s.1, s.2.1, s.2.2.1, o.map M₂.outputAlphabet))
          (.push (.inl 3) (fun s => s.2.2.1.getD false && s.2.2.2.getD false)
            (.load (fun _ => (M₁.tm.initialState, M₂.tm.initialState, none, none)) .halt)))
    | .inr (.inl l) => liftAnd1 M₁ M₂ (M₁.tm.m l)
    | .inr (.inr l) => liftAnd2 M₁ M₂ (M₂.tm.m l)

def andStk {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂)
    (s0 s1 s2 s3 : List Bool)
    (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k)) :
    ∀ k, List (AndΓ M₁ M₂ k)
  | .inl ⟨0, _⟩ => s0
  | .inl ⟨1, _⟩ => s1
  | .inl ⟨2, _⟩ => s2
  | .inl ⟨3, _⟩ => s3
  | .inr (.inl k) => S₁ k
  | .inr (.inr k) => S₂ k

lemma update_andStk_l {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂)
    (s0 s1 s2 s3 : List Bool)
    (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (i : M₁.tm.K) (v : List (M₁.tm.Γ i)) :
    @Function.update (AndK M₁ M₂) (fun k => List (AndΓ M₁ M₂ k)) (andKDecEq M₁ M₂)
      (andStk M₁ M₂ s0 s1 s2 s3 S₁ S₂) (.inr (.inl i)) v =
      andStk M₁ M₂ s0 s1 s2 s3 (@Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k)) M₁.tm.kDecidableEq S₁ i v) S₂ := by
  let : DecidableEq (AndK M₁ M₂) := andKDecEq M₁ M₂
  let : DecidableEq M₁.tm.K := M₁.tm.kDecidableEq
  funext k
  cases k with
  | inl j =>
    rw [Function.update_of_ne (by simp)]
    fin_cases j <;> rfl
  | inr j =>
    cases j with
    | inl j =>
      by_cases h : j = i
      · subst h
        rw [Function.update_self, andStk, Function.update_self]
      · rw [Function.update_of_ne (by simp [h]), andStk, andStk, Function.update_of_ne h]
    | inr j =>
      rw [Function.update_of_ne (by simp)]
      rfl

lemma update_andStk_r {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂)
    (s0 s1 s2 s3 : List Bool)
    (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (i : M₂.tm.K) (v : List (M₂.tm.Γ i)) :
    @Function.update (AndK M₁ M₂) (fun k => List (AndΓ M₁ M₂ k)) (andKDecEq M₁ M₂)
      (andStk M₁ M₂ s0 s1 s2 s3 S₁ S₂) (.inr (.inr i)) v =
      andStk M₁ M₂ s0 s1 s2 s3 S₁ (@Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k)) M₂.tm.kDecidableEq S₂ i v) := by
  let : DecidableEq (AndK M₁ M₂) := andKDecEq M₁ M₂
  let : DecidableEq M₂.tm.K := M₂.tm.kDecidableEq
  funext k
  cases k with
  | inl j =>
    rw [Function.update_of_ne (by simp)]
    fin_cases j <;> rfl
  | inr j =>
    cases j with
    | inl j =>
      rw [Function.update_of_ne (by simp)]
      rfl
    | inr j =>
      by_cases h : j = i
      · subst h
        rw [Function.update_self, andStk, Function.update_self]
      · rw [Function.update_of_ne (by simp [h]), andStk, andStk, Function.update_of_ne h]

def embedAnd1 {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂)
    (S₂ : ∀ k, List (M₂.tm.Γ k)) (cfg : M₁.tm.Cfg) : (andTM M₁ M₂).Cfg where
  l := match cfg.l with | some l => some (.inr (.inl l)) | none => some (.inr (.inr M₂.tm.main))
  var := (cfg.var, M₂.tm.initialState, none, none)
  stk := andStk M₁ M₂ [] [] [] [] cfg.stk S₂

lemma stepAux_liftAnd1 {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂)
    (S₂ : ∀ k, List (M₂.tm.Γ k))
    (q : TM2.Stmt M₁.tm.Γ M₁.tm.Λ M₁.tm.σ) (v : M₁.tm.σ) (S₁ : ∀ k, List (M₁.tm.Γ k)) :
    @TM2.stepAux (AndK M₁ M₂) (AndΓ M₁ M₂) (AndΛ M₁ M₂) (Andσ M₁ M₂) (andKDecEq M₁ M₂)
      (liftAnd1 M₁ M₂ q) (v, M₂.tm.initialState, none, none)
      (andStk M₁ M₂ [] [] [] [] S₁ S₂) =
    embedAnd1 M₁ M₂ S₂ (@TM2.stepAux M₁.tm.K M₁.tm.Γ M₁.tm.Λ M₁.tm.σ M₁.tm.kDecidableEq q v S₁) := by
  induction q generalizing v S₁ with
  | halt => rfl
  | goto f => rfl
  | load f q ih => exact ih (f v) S₁
  | peek k f q ih => exact ih (f v (S₁ k).head?) S₁
  | push k f q ih =>
    simp only [liftAnd1, TM2.stepAux]
    rw [update_andStk_l]
    exact ih v _
  | pop k f q ih =>
    simp only [liftAnd1, TM2.stepAux]
    rw [update_andStk_l]
    exact ih (f v (S₁ k).head?) _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftAnd1, TM2.stepAux]
    cases f v
    · exact ih₂ v S₁
    · exact ih₁ v S₁

lemma run_andSim1 {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂)
    (S₂ : ∀ k, List (M₂.tm.Γ k)) (s : ℕ) (cfg d : M₁.tm.Cfg)
    (h : (flip bind M₁.tm.step)^[s] (some cfg) = some d) :
    (flip bind (andTM M₁ M₂).step)^[s] (some (embedAnd1 M₁ M₂ S₂ cfg)) =
      some (embedAnd1 M₁ M₂ S₂ d) := by
  induction s generalizing cfg with
  | zero =>
    change some cfg = some d at h
    cases Option.some.inj h
    rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases cfg with ⟨_ | l, v, S⟩
    · have hz : (flip bind M₁.tm.step)^[s] none = none :=
        Function.iterate_fixed (f := flip bind M₁.tm.step) (x := none) rfl s
      change (flip bind M₁.tm.step)^[s] none = some d at h
      rw [hz] at h
      contradiction
    · change (flip bind M₁.tm.step)^[s]
        (some (@TM2.stepAux M₁.tm.K M₁.tm.Γ M₁.tm.Λ M₁.tm.σ M₁.tm.kDecidableEq (M₁.tm.m l) v S)) =
        some d at h
      have hs : (andTM M₁ M₂).step (embedAnd1 M₁ M₂ S₂ ⟨some l, v, S⟩) =
          some (embedAnd1 M₁ M₂ S₂
            (@TM2.stepAux M₁.tm.K M₁.tm.Γ M₁.tm.Λ M₁.tm.σ M₁.tm.kDecidableEq (M₁.tm.m l) v S)) := by
        show some (@TM2.stepAux (AndK M₁ M₂) (AndΓ M₁ M₂) (AndΛ M₁ M₂) (Andσ M₁ M₂) (andKDecEq M₁ M₂)
          (liftAnd1 M₁ M₂ (M₁.tm.m l)) (v, M₂.tm.initialState, none, none)
          (andStk M₁ M₂ [] [] [] [] S S₂)) = _
        exact congrArg some (stepAux_liftAnd1 M₁ M₂ S₂ (M₁.tm.m l) v S)
      have hbind : flip bind (andTM M₁ M₂).step (some (embedAnd1 M₁ M₂ S₂ ⟨some l, v, S⟩)) =
          (andTM M₁ M₂).step (embedAnd1 M₁ M₂ S₂ ⟨some l, v, S⟩) := rfl
      rw [hbind, hs]
      exact ih _ h

def embedAnd2 {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂)
    (S₁ : ∀ k, List (M₁.tm.Γ k)) (cfg : M₂.tm.Cfg) : (andTM M₁ M₂).Cfg where
  l := match cfg.l with | some l => some (.inr (.inr l)) | none => some (.inl 3)
  var := (M₁.tm.initialState, cfg.var, none, none)
  stk := andStk M₁ M₂ [] [] [] [] S₁ cfg.stk

lemma stepAux_liftAnd2 {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂)
    (S₁ : ∀ k, List (M₁.tm.Γ k))
    (q : TM2.Stmt M₂.tm.Γ M₂.tm.Λ M₂.tm.σ) (v : M₂.tm.σ) (S₂ : ∀ k, List (M₂.tm.Γ k)) :
    @TM2.stepAux (AndK M₁ M₂) (AndΓ M₁ M₂) (AndΛ M₁ M₂) (Andσ M₁ M₂) (andKDecEq M₁ M₂)
      (liftAnd2 M₁ M₂ q) (M₁.tm.initialState, v, none, none)
      (andStk M₁ M₂ [] [] [] [] S₁ S₂) =
    embedAnd2 M₁ M₂ S₁ (@TM2.stepAux M₂.tm.K M₂.tm.Γ M₂.tm.Λ M₂.tm.σ M₂.tm.kDecidableEq q v S₂) := by
  induction q generalizing v S₂ with
  | halt => rfl
  | goto f => rfl
  | load f q ih => exact ih (f v) S₂
  | peek k f q ih => exact ih (f v (S₂ k).head?) S₂
  | push k f q ih =>
    simp only [liftAnd2, TM2.stepAux]
    rw [update_andStk_r]
    exact ih v _
  | pop k f q ih =>
    simp only [liftAnd2, TM2.stepAux]
    rw [update_andStk_r]
    exact ih (f v (S₂ k).head?) _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftAnd2, TM2.stepAux]
    cases f v
    · exact ih₂ v S₂
    · exact ih₁ v S₂

lemma run_andSim2 {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂)
    (S₁ : ∀ k, List (M₁.tm.Γ k)) (s : ℕ) (cfg d : M₂.tm.Cfg)
    (h : (flip bind M₂.tm.step)^[s] (some cfg) = some d) :
    (flip bind (andTM M₁ M₂).step)^[s] (some (embedAnd2 M₁ M₂ S₁ cfg)) =
      some (embedAnd2 M₁ M₂ S₁ d) := by
  induction s generalizing cfg with
  | zero =>
    change some cfg = some d at h
    cases Option.some.inj h
    rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases cfg with ⟨_ | l, v, S⟩
    · have hz : (flip bind M₂.tm.step)^[s] none = none :=
        Function.iterate_fixed (f := flip bind M₂.tm.step) (x := none) rfl s
      change (flip bind M₂.tm.step)^[s] none = some d at h
      rw [hz] at h
      contradiction
    · change (flip bind M₂.tm.step)^[s]
        (some (@TM2.stepAux M₂.tm.K M₂.tm.Γ M₂.tm.Λ M₂.tm.σ M₂.tm.kDecidableEq (M₂.tm.m l) v S)) =
        some d at h
      have hs : (andTM M₁ M₂).step (embedAnd2 M₁ M₂ S₁ ⟨some l, v, S⟩) =
          some (embedAnd2 M₁ M₂ S₁
            (@TM2.stepAux M₂.tm.K M₂.tm.Γ M₂.tm.Λ M₂.tm.σ M₂.tm.kDecidableEq (M₂.tm.m l) v S)) := by
        show some (@TM2.stepAux (AndK M₁ M₂) (AndΓ M₁ M₂) (AndΛ M₁ M₂) (Andσ M₁ M₂) (andKDecEq M₁ M₂)
          (liftAnd2 M₁ M₂ (M₂.tm.m l)) (M₁.tm.initialState, v, none, none)
          (andStk M₁ M₂ [] [] [] [] S₁ S)) = _
        exact congrArg some (stepAux_liftAnd2 M₁ M₂ S₁ (M₂.tm.m l) v S)
      have hbind : flip bind (andTM M₁ M₂).step (some (embedAnd2 M₁ M₂ S₁ ⟨some l, v, S⟩)) =
          (andTM M₁ M₂).step (embedAnd2 M₁ M₂ S₁ ⟨some l, v, S⟩) := rfl
      rw [hbind, hs]
      exact ih _ h

lemma run_andDup {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂)
    (xs acc1 acc2 : List Bool) (o : Option Bool) :
    (flip bind (andTM M₁ M₂).step)^[xs.length + 1]
      (some ⟨some (.inl 0), (M₁.tm.initialState, M₂.tm.initialState, o, none),
        andStk M₁ M₂ xs acc1 acc2 [] (fun _ => []) (fun _ => [])⟩) =
    some ⟨some (.inl 1), (M₁.tm.initialState, M₂.tm.initialState, none, none),
      andStk M₁ M₂ [] (xs.reverse ++ acc1) (xs.reverse ++ acc2) [] (fun _ => []) (fun _ => [])⟩ := by
  let : DecidableEq (AndK M₁ M₂) := andKDecEq M₁ M₂
  induction xs generalizing acc1 acc2 o with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one, List.reverse_nil, List.nil_append]
    change (andTM M₁ M₂).step ⟨some (.inl 0), (M₁.tm.initialState, M₂.tm.initialState, o, none),
      andStk M₁ M₂ [] acc1 acc2 [] (fun _ => []) (fun _ => [])⟩ = _
    simp only [FinTM2.step, TM2.step, andTM, TM2.stepAux, andStk, List.head?_nil,
      Option.isSome_none, cond_false, List.tail_nil]
    congr 1; congr 1; funext k
    cases k with
    | inl j => fin_cases j <;> simp [andStk]
    | inr j => cases j <;> simp [andStk]
  | cons b xs ih =>
    rw [List.length_cons, show xs.length + 1 + 1 = (xs.length + 1) + 1 by omega,
      Function.iterate_succ_apply]
    have hstep : flip bind (andTM M₁ M₂).step
        (some ⟨some (.inl 0), (M₁.tm.initialState, M₂.tm.initialState, o, none),
          andStk M₁ M₂ (b :: xs) acc1 acc2 [] (fun _ => []) (fun _ => [])⟩) =
        some ⟨some (.inl 0), (M₁.tm.initialState, M₂.tm.initialState, some b, none),
          andStk M₁ M₂ xs (b :: acc1) (b :: acc2) [] (fun _ => []) (fun _ => [])⟩ := by
      change (andTM M₁ M₂).step ⟨some (.inl 0), (M₁.tm.initialState, M₂.tm.initialState, o, none),
        andStk M₁ M₂ (b :: xs) acc1 acc2 [] (fun _ => []) (fun _ => [])⟩ = _
      simp only [FinTM2.step, TM2.step, andTM, TM2.stepAux, andStk, List.head?_cons,
        Option.isSome_some, Option.getD_some, List.tail_cons, cond_true]
      congr 1; congr 1; funext k
      cases k with
      | inl j => fin_cases j <;> simp [andStk]
      | inr j => cases j <;> simp [andStk]
    rw [hstep, ih (b :: acc1) (b :: acc2) (some b), List.reverse_cons, List.append_assoc,
      List.append_assoc, List.singleton_append, List.singleton_append]

lemma run_andLoad1 {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂)
    (ys s2 : List Bool) (acc : List Bool) (o : Option Bool) :
    (flip bind (andTM M₁ M₂).step)^[ys.length + 1]
      (some ⟨some (.inl 1), (M₁.tm.initialState, M₂.tm.initialState, o, none),
        andStk M₁ M₂ [] ys s2 []
          (@Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k)) M₁.tm.kDecidableEq
            (fun _ => []) M₁.tm.k₀ (acc.map M₁.inputAlphabet.invFun))
          (fun _ => [])⟩) =
    some ⟨some (.inl 2), (M₁.tm.initialState, M₂.tm.initialState, none, none),
      andStk M₁ M₂ [] [] s2 []
        (@Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k)) M₁.tm.kDecidableEq
          (fun _ => []) M₁.tm.k₀ ((ys.reverse ++ acc).map M₁.inputAlphabet.invFun))
        (fun _ => [])⟩ := by
  let : DecidableEq (AndK M₁ M₂) := andKDecEq M₁ M₂
  let : DecidableEq M₁.tm.K := M₁.tm.kDecidableEq
  induction ys generalizing acc o with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one, List.reverse_nil, List.nil_append]
    change (andTM M₁ M₂).step ⟨some (.inl 1), (M₁.tm.initialState, M₂.tm.initialState, o, none),
      andStk M₁ M₂ [] [] s2 []
        (@Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k)) M₁.tm.kDecidableEq
          (fun _ => []) M₁.tm.k₀ (acc.map M₁.inputAlphabet.invFun))
        (fun _ => [])⟩ = _
    simp only [FinTM2.step, TM2.step, andTM, TM2.stepAux, andStk, List.head?_nil,
      Option.isSome_none, cond_false, List.tail_nil]
    congr 1; congr 1; funext k
    cases k with
    | inl j => fin_cases j <;> simp [andStk]
    | inr j => cases j <;> simp [andStk]
  | cons b ys ih =>
    rw [List.length_cons, show ys.length + 1 + 1 = (ys.length + 1) + 1 by omega,
      Function.iterate_succ_apply]
    have hstep : flip bind (andTM M₁ M₂).step
        (some ⟨some (.inl 1), (M₁.tm.initialState, M₂.tm.initialState, o, none),
          andStk M₁ M₂ [] (b :: ys) s2 []
            (@Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k)) M₁.tm.kDecidableEq
              (fun _ => []) M₁.tm.k₀ (acc.map M₁.inputAlphabet.invFun))
            (fun _ => [])⟩) =
        some ⟨some (.inl 1), (M₁.tm.initialState, M₂.tm.initialState, some b, none),
          andStk M₁ M₂ [] ys s2 []
            (@Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k)) M₁.tm.kDecidableEq
              (fun _ => []) M₁.tm.k₀ ((b :: acc).map M₁.inputAlphabet.invFun))
            (fun _ => [])⟩ := by
      change (andTM M₁ M₂).step ⟨some (.inl 1), (M₁.tm.initialState, M₂.tm.initialState, o, none),
        andStk M₁ M₂ [] (b :: ys) s2 []
          (@Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k)) M₁.tm.kDecidableEq
            (fun _ => []) M₁.tm.k₀ (acc.map M₁.inputAlphabet.invFun))
          (fun _ => [])⟩ = _
      simp only [FinTM2.step, TM2.step, andTM, TM2.stepAux, andStk, List.head?_cons,
        Option.isSome_some, Option.getD_some, List.tail_cons, cond_true, List.map_cons]
      congr 1; congr 1; funext k
      cases k with
      | inl j => fin_cases j <;> simp [andStk]
      | inr j =>
        cases j with
        | inl j =>
          by_cases h : j = M₁.tm.k₀
          · subst h; simp [andStk]
          · simp [andStk, h]
        | inr j => simp [andStk]
    rw [hstep, ih (b :: acc) (some b), List.reverse_cons, List.append_assoc, List.singleton_append]

lemma run_andLoad2 {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂)
    (ys : List Bool) (S₁ : ∀ k, List (M₁.tm.Γ k)) (acc : List Bool) (o : Option Bool) :
    (flip bind (andTM M₁ M₂).step)^[ys.length + 1]
      (some ⟨some (.inl 2), (M₁.tm.initialState, M₂.tm.initialState, o, none),
        andStk M₁ M₂ [] [] ys [] S₁
          (@Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k)) M₂.tm.kDecidableEq
            (fun _ => []) M₂.tm.k₀ (acc.map M₂.inputAlphabet.invFun))⟩) =
    some ⟨some (.inr (.inl M₁.tm.main)), (M₁.tm.initialState, M₂.tm.initialState, none, none),
      andStk M₁ M₂ [] [] [] [] S₁
        (@Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k)) M₂.tm.kDecidableEq
          (fun _ => []) M₂.tm.k₀ ((ys.reverse ++ acc).map M₂.inputAlphabet.invFun))⟩ := by
  let : DecidableEq (AndK M₁ M₂) := andKDecEq M₁ M₂
  let : DecidableEq M₂.tm.K := M₂.tm.kDecidableEq
  induction ys generalizing acc o with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one, List.reverse_nil, List.nil_append]
    change (andTM M₁ M₂).step ⟨some (.inl 2), (M₁.tm.initialState, M₂.tm.initialState, o, none),
      andStk M₁ M₂ [] [] [] [] S₁
        (@Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k)) M₂.tm.kDecidableEq
          (fun _ => []) M₂.tm.k₀ (acc.map M₂.inputAlphabet.invFun))⟩ = _
    simp only [FinTM2.step, TM2.step, andTM, TM2.stepAux, andStk, List.head?_nil,
      Option.isSome_none, cond_false, List.tail_nil]
    congr 1; congr 1; funext k
    cases k with
    | inl j => fin_cases j <;> simp [andStk]
    | inr j => cases j <;> simp [andStk]
  | cons b ys ih =>
    rw [List.length_cons, show ys.length + 1 + 1 = (ys.length + 1) + 1 by omega,
      Function.iterate_succ_apply]
    have hstep : flip bind (andTM M₁ M₂).step
        (some ⟨some (.inl 2), (M₁.tm.initialState, M₂.tm.initialState, o, none),
          andStk M₁ M₂ [] [] (b :: ys) [] S₁
            (@Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k)) M₂.tm.kDecidableEq
              (fun _ => []) M₂.tm.k₀ (acc.map M₂.inputAlphabet.invFun))⟩) =
        some ⟨some (.inl 2), (M₁.tm.initialState, M₂.tm.initialState, some b, none),
          andStk M₁ M₂ [] [] ys [] S₁
            (@Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k)) M₂.tm.kDecidableEq
              (fun _ => []) M₂.tm.k₀ ((b :: acc).map M₂.inputAlphabet.invFun))⟩ := by
      change (andTM M₁ M₂).step ⟨some (.inl 2), (M₁.tm.initialState, M₂.tm.initialState, o, none),
        andStk M₁ M₂ [] [] (b :: ys) [] S₁
          (@Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k)) M₂.tm.kDecidableEq
            (fun _ => []) M₂.tm.k₀ (acc.map M₂.inputAlphabet.invFun))⟩ = _
      simp only [FinTM2.step, TM2.step, andTM, TM2.stepAux, andStk, List.head?_cons,
        Option.isSome_some, Option.getD_some, List.tail_cons, cond_true, List.map_cons]
      congr 1; congr 1; funext k
      cases k with
      | inl j => fin_cases j <;> simp [andStk]
      | inr j =>
        cases j with
        | inl j => simp [andStk]
        | inr j =>
          by_cases h : j = M₂.tm.k₀
          · subst h; simp [andStk]
          · simp [andStk, h]
    rw [hstep, ih (b :: acc) (some b), List.reverse_cons, List.append_assoc, List.singleton_append]

theorem tm2_poly_and {α : Type} {ea : α → List Bool} {f₁ f₂ : α → Bool}
    (M₁ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₁)
    (M₂ : TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool f₂) :
    Nonempty (TM2ComputableInPolyTime ea OMA.S_wpc_graph_isomorphism_in_p.encodeBool
      (fun x => f₁ x && f₂ x)) := by
  let : DecidableEq (AndK M₁ M₂) := andKDecEq M₁ M₂
  let : DecidableEq M₁.tm.K := M₁.tm.kDecidableEq
  let : DecidableEq M₂.tm.K := M₂.tm.kDecidableEq
  let T : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 4 + M₁.time + M₂.time
  refine ⟨{
    tm := andTM M₁ M₂
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun x => by
      let r₁ := M₁.outputsFun x
      let r₂ := M₂.outputsFun x
      let xs := ea x
      let S₁0 : ∀ k, List (M₁.tm.Γ k) :=
        @Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k)) M₁.tm.kDecidableEq
          (fun _ => []) M₁.tm.k₀ (xs.map M₁.inputAlphabet.invFun)
      let S₂0 : ∀ k, List (M₂.tm.Γ k) :=
        @Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k)) M₂.tm.kDecidableEq
          (fun _ => []) M₂.tm.k₀ (xs.map M₂.inputAlphabet.invFun)
      let S₁1 : ∀ k, List (M₁.tm.Γ k) :=
        @Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k)) M₁.tm.kDecidableEq
          (fun _ => []) M₁.tm.k₁ ((OMA.S_wpc_graph_isomorphism_in_p.encodeBool (f₁ x)).map M₁.outputAlphabet.invFun)
      let S₂1 : ∀ k, List (M₂.tm.Γ k) :=
        @Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k)) M₂.tm.kDecidableEq
          (fun _ => []) M₂.tm.k₁ ((OMA.S_wpc_graph_isomorphism_in_p.encodeBool (f₂ x)).map M₂.outputAlphabet.invFun)
      have hinit : initList (andTM M₁ M₂) (xs.map id) =
          ⟨some (.inl 0), (M₁.tm.initialState, M₂.tm.initialState, none, none),
            andStk M₁ M₂ xs [] [] [] (fun _ => []) (fun _ => [])⟩ := by
        simp only [initList, andTM, List.map_id]
        congr 1; funext k
        cases k with
        | inl j => fin_cases j <;> simp [andStk]
        | inr j => cases j <;> simp [andStk]
      have h0 := run_andDup M₁ M₂ xs [] [] none
      have h1 := run_andLoad1 M₁ M₂ xs.reverse xs.reverse [] none
      have h2 := run_andLoad2 M₁ M₂ xs.reverse S₁0 [] none
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h0 h1 h2
      have hzero1 : @Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k)) M₁.tm.kDecidableEq
          (fun _ => []) M₁.tm.k₀ (([] : List Bool).map M₁.inputAlphabet.invFun) = (fun _ => []) := by
        funext k; by_cases h : k = M₁.tm.k₀ <;> simp [h]
      have hzero2 : @Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k)) M₂.tm.kDecidableEq
          (fun _ => []) M₂.tm.k₀ (([] : List Bool).map M₂.inputAlphabet.invFun) = (fun _ => []) := by
        funext k; by_cases h : k = M₂.tm.k₀ <;> simp [h]
      rw [hzero1] at h1
      rw [hzero2] at h2
      have hemb1_init : embedAnd1 M₁ M₂ S₂0 (initList M₁.tm (xs.map M₁.inputAlphabet.invFun)) =
          ⟨some (.inr (.inl M₁.tm.main)), (M₁.tm.initialState, M₂.tm.initialState, none, none),
            andStk M₁ M₂ [] [] [] [] S₁0 S₂0⟩ := by
        simp only [embedAnd1, initList]
        congr 1; funext k
        cases k with
        | inl j => fin_cases j <;> rfl
        | inr j =>
          cases j with
          | inl j =>
            by_cases h : j = M₁.tm.k₀
            · subst h; simp [andStk, S₁0]
            · simp [andStk, S₁0, h]
          | inr j => rfl
      have h3 := run_andSim1 M₁ M₂ S₂0 r₁.steps _ _ r₁.evals_in_steps
      have hmid : embedAnd1 M₁ M₂ S₂0
            (haltList M₁.tm ((OMA.S_wpc_graph_isomorphism_in_p.encodeBool (f₁ x)).map M₁.outputAlphabet.invFun)) =
          embedAnd2 M₁ M₂ S₁1 (initList M₂.tm (xs.map M₂.inputAlphabet.invFun)) := by
        simp only [embedAnd1, embedAnd2, haltList, initList]
        congr 1; funext k
        cases k with
        | inl j => fin_cases j <;> rfl
        | inr j =>
          cases j with
          | inl j =>
            by_cases h : j = M₁.tm.k₁
            · subst h; simp [andStk, S₁1]
            · simp [andStk, S₁1, h]
          | inr j =>
            by_cases h : j = M₂.tm.k₀
            · subst h; simp [andStk, S₂0]
            · simp [andStk, S₂0, h]
      have h4 := run_andSim2 M₁ M₂ S₁1 r₂.steps _ _ r₂.evals_in_steps
      have h5 : (flip bind (andTM M₁ M₂).step)^[1]
          (some (embedAnd2 M₁ M₂ S₁1
            (haltList M₂.tm ((OMA.S_wpc_graph_isomorphism_in_p.encodeBool (f₂ x)).map M₂.outputAlphabet.invFun)))) =
          some (haltList (andTM M₁ M₂)
            ((OMA.S_wpc_graph_isomorphism_in_p.encodeBool (f₁ x && f₂ x)).map id)) := by
        simp only [Function.iterate_one]
        change (andTM M₁ M₂).step (embedAnd2 M₁ M₂ S₁1
          (haltList M₂.tm ((OMA.S_wpc_graph_isomorphism_in_p.encodeBool (f₂ x)).map M₂.outputAlphabet.invFun))) = _
        simp only [FinTM2.step, TM2.step, embedAnd2, haltList, andTM, TM2.stepAux, andStk,
          S₁1, OMA.S_wpc_graph_isomorphism_in_p.encodeBool, Function.update_self,
          List.map_cons, List.map_nil, List.head?_cons,
          Option.map_some, Option.getD_some, List.tail_cons]
        congr 1; congr 1; funext k
        cases k with
        | inl j => fin_cases j <;> simp [andStk]
        | inr j =>
          cases j with
          | inl j =>
            by_cases h : j = M₁.tm.k₁
            · subst h; simp [andStk]
            · simp [andStk, h]
          | inr j =>
            by_cases h : j = M₂.tm.k₁
            · subst h; simp [andStk]
            · simp [andStk, h]
      let s := xs.length + 1
      refine ⟨⟨1 + (r₂.steps + (r₁.steps + (s + (s + s)))), ?_⟩, ?_⟩
      · change (flip bind (andTM M₁ M₂).step)^[1 + (r₂.steps + (r₁.steps + (s + (s + s))))]
          (some (initList (andTM M₁ M₂) (xs.map id))) =
          some (haltList (andTM M₁ M₂)
            ((OMA.S_wpc_graph_isomorphism_in_p.encodeBool (f₁ x && f₂ x)).map id))
        rw [hinit, Function.iterate_add_apply _ 1,
          Function.iterate_add_apply _ r₂.steps,
          Function.iterate_add_apply _ r₁.steps,
          Function.iterate_add_apply _ s,
          Function.iterate_add_apply _ s,
          h0, h1, h2, ← hemb1_init, h3, hmid, h4, h5]
      · have hle1 := r₁.steps_le_m
        have hle2 := r₂.steps_le_m
        simp only [T, s, xs, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
  }⟩

end AndTM

/-! Section D: Functional bitstring operations for sameOrder and padPair in PolyTimeLib. -/

lemma bitEncode_pair_len {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  simp [bitEncode_pair, List.length_append, BitstringEncoding.length_delimit]

lemma bitEncode_fst_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode a).length ≤ (bitEncode (a, b)).length := by
  rw [bitEncode_pair_len]; omega

lemma bitEncode_snd_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode b).length ≤ (bitEncode (a, b)).length := by
  rw [bitEncode_pair_len]; omega

theorem isPolyTime_ltNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => !decide (p.2 ≤ p.1)) :=
    isPolyTime_comp (combineP isPolyTime_snd isPolyTime_fst isPolyTime_leNat) isPolyTime_not
  have heq : (fun p : ℕ × ℕ => !decide (p.2 ≤ p.1)) = (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
    funext ⟨a, b⟩
    by_cases h : a < b
    · have h' : ¬ b ≤ a := by omega
      simp [h, h']
    · have h' : b ≤ a := by omega
      simp [h, h']
  exact heq ▸ h1

def revBool (xs : List Bool) : List Bool :=
  xs.foldl (fun acc b => [b] ++ acc) []

lemma revBool_eq_reverse (xs : List Bool) : revBool xs = xs.reverse := by
  have h : ∀ l acc : List Bool, l.foldl (fun acc b => [b] ++ acc) acc = l.reverse ++ acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b l ih =>
      intro acc
      rw [List.foldl_cons, ih]
      simp [List.reverse_cons, List.append_assoc]
  unfold revBool
  rw [h xs [], List.append_nil]

lemma isPolyTime_revBool : IsPolyTime revBool := by
  have hStep : IsPolyTime (fun z : (Bool × List Bool) × Bool => [z.2] ++ z.1.2) :=
    combineP (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
      (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_append
  have hFold := isPolyTime_foldlCtx (init := fun _ : Bool => ([] : List Bool))
    (isPolyTime_const ([] : List Bool)) hStep Polynomial.X (by
      intro a done rem
      change (bitEncode (done.foldl (fun acc b => [b] ++ acc) [])).length ≤ _
      have heq : done.foldl (fun acc b => [b] ++ acc) [] = done.reverse := revBool_eq_reverse done
      rw [heq, bitEncode_listBool_len, List.length_reverse]
      have h1 : (bitEncode (done ++ rem)).length = 3 * (done.length + rem.length) := by
        rw [bitEncode_listBool_len, List.length_append]
      have h2 := bitEncode_snd_le a (done ++ rem)
      simp only [Polynomial.eval_X]
      omega)
  have hRun := isPolyTime_comp (f := fun xs : List Bool => (false, xs))
    (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold
  exact hRun

def splitDelimStep (st : ℕ × (List Bool × List Bool)) (b : Bool) : ℕ × (List Bool × List Bool) :=
  if decide (st.1 = 0) then
    if b then (1, st.2) else (2, st.2)
  else if decide (st.1 = 1) then
    (0, (st.2.1 ++ [b], st.2.2))
  else
    (2, (st.2.1, st.2.2 ++ [b]))

def splitDelim (xs : List Bool) : List Bool × List Bool :=
  (xs.foldl splitDelimStep (0, ([], []))).2

lemma splitDelim_inv (l : List Bool) (st : ℕ × (List Bool × List Bool)) (hst : st.1 ≤ 2) :
    let res := l.foldl splitDelimStep st
    res.1 ≤ 2 ∧ res.2.1.length + res.2.2.length ≤ st.2.1.length + st.2.2.length + l.length := by
  induction l generalizing st with
  | nil => simp [hst]
  | cons b l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hstep : (splitDelimStep st b).1 ≤ 2 ∧
        (splitDelimStep st b).2.1.length + (splitDelimStep st b).2.2.length ≤
          st.2.1.length + st.2.2.length + 1 := by
      unfold splitDelimStep
      split_ifs <;> simp <;> omega
    have h2 := ih (splitDelimStep st b) hstep.1
    omega

lemma isPolyTime_splitDelim : IsPolyTime splitDelim := by
  let S := ℕ × (List Bool × List Bool)
  have hStep : IsPolyTime (fun z : (Bool × S) × Bool => splitDelimStep z.1.2 z.2) := by
    have hSt : IsPolyTime (fun z : (Bool × S) × Bool => z.1.2) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hM : IsPolyTime (fun z : (Bool × S) × Bool => z.1.2.1) := isPolyTime_comp hSt isPolyTime_fst
    have hP : IsPolyTime (fun z : (Bool × S) × Bool => z.1.2.2) := isPolyTime_comp hSt isPolyTime_snd
    have hP1 := isPolyTime_comp hP isPolyTime_fst
    have hP2 := isPolyTime_comp hP isPolyTime_snd
    have hB : IsPolyTime (fun z : (Bool × S) × Bool => z.2) := isPolyTime_snd
    have hC0 := combineP hM (isPolyTime_const 0) isPolyTime_eqNat
    have hC1 := combineP hM (isPolyTime_const 1) isPolyTime_eqNat
    have hB0 := isPolyTime_ite hB
      (isPolyTime_pair (isPolyTime_const 1) hP)
      (isPolyTime_pair (isPolyTime_const 2) hP)
    have hB1 := isPolyTime_pair (isPolyTime_const 0)
      (isPolyTime_pair (combineP hP1 (isPolyTime_comp hB isPolyTime_singleton) isPolyTime_append) hP2)
    have hB2 := isPolyTime_pair (isPolyTime_const 2)
      (isPolyTime_pair hP1 (combineP hP2 (isPolyTime_comp hB isPolyTime_singleton) isPolyTime_append))
    exact isPolyTime_ite hC0 hB0 (isPolyTime_ite hC1 hB1 hB2)
  have hFold := isPolyTime_foldlCtx (init := fun _ : Bool => ((0 : ℕ), (([] : List Bool), ([] : List Bool))))
    (isPolyTime_const ((0 : ℕ), (([] : List Bool), ([] : List Bool)))) hStep
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 12) (by
      intro a done rem
      have hinv := splitDelim_inv done (0, ([], [])) (by omega)
      dsimp only at hinv
      simp only [List.length_nil, zero_add] at hinv
      rcases hres : done.foldl splitDelimStep (0, ([], [])) with ⟨m, a1, a2⟩
      rw [hres] at hinv
      change (bitEncode (m, (a1, a2))).length ≤ _
      have hinv1 : m ≤ 2 := hinv.1
      have hinv2 : a1.length + a2.length ≤ done.length := hinv.2
      rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_len, bitEncode_listBool_len]
      have hm_len : (bitEncode m).length ≤ 2 := by
        rw [bitEncode_nat_eq]
        exact encodeNat_length_le_of_lt_two_pow m 2 (by omega)
      have hL1 : (bitEncode (done ++ rem)).length = 3 * (done.length + rem.length) := by
        rw [bitEncode_listBool_len, List.length_append]
      have hL2 := bitEncode_snd_le a (done ++ rem)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hRun1 := isPolyTime_comp (f := fun xs : List Bool => (false, xs))
    (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold
  exact isPolyTime_comp (g := Prod.snd) hRun1 isPolyTime_snd

lemma splitDelim_mode2 (l a1 a2 : List Bool) :
    l.foldl splitDelimStep (2, (a1, a2)) = (2, (a1, a2 ++ l)) := by
  induction l generalizing a2 with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, splitDelimStep, show decide (2 = 0) = false from rfl,
      show decide (2 = 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, ih,
      List.append_assoc, List.singleton_append]

lemma splitDelim_delimit (A B acc : List Bool) :
    (OMA.S_wpc_graph_isomorphism_in_p.delimit A ++ B).foldl splitDelimStep (0, (acc, [])) =
      (2, (acc ++ A, B)) := by
  induction A generalizing acc with
  | nil =>
    simp only [OMA.S_wpc_graph_isomorphism_in_p.delimit, List.singleton_append, List.foldl_cons,
      splitDelimStep, decide_true, ↓reduceIte, Bool.false_eq_true, splitDelim_mode2,
      List.append_nil, List.nil_append]
  | cons b A ih =>
    simp only [OMA.S_wpc_graph_isomorphism_in_p.delimit, List.cons_append, List.foldl_cons]
    have hs1 : splitDelimStep (0, (acc, [])) true = (1, (acc, [])) := rfl
    have hs2 : splitDelimStep (1, (acc, [])) b = (0, (acc ++ [b], [])) := rfl
    rw [hs1, hs2, ih (acc ++ [b]), List.append_assoc, List.singleton_append]

lemma splitDelim_spec (A B : List Bool) :
    splitDelim (OMA.S_wpc_graph_isomorphism_in_p.delimit A ++ B) = (A, B) := by
  unfold splitDelim
  rw [splitDelim_delimit A B [], List.nil_append]

def bitsToNat (bs : List Bool) : ℕ :=
  (revBool bs).foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

lemma bitsToNat_step_bound (l : List Bool) (acc : ℕ) :
    l.foldl (fun acc b => 2 * acc + if b then 1 else 0) acc < (acc + 1) * 2 ^ l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, List.length_cons, pow_succ]
    have h1 := ih (2 * acc + if b then 1 else 0)
    have h2 : (2 * acc + (if b then 1 else 0) + 1) ≤ (acc + 1) * 2 := by cases b <;> simp <;> omega
    have h3 : (2 * acc + (if b then 1 else 0) + 1) * 2 ^ l.length ≤ ((acc + 1) * 2) * 2 ^ l.length :=
      Nat.mul_le_mul_right _ h2
    have h4 : ((acc + 1) * 2) * 2 ^ l.length = (acc + 1) * (2 ^ l.length * 2) := by ring
    omega

lemma bitsToNat_eq_ofBitsLE (bs : List Bool) : bitsToNat bs = ofBitsLE bs := by
  unfold bitsToNat
  rw [revBool_eq_reverse]
  have h : ∀ l : List Bool, ∀ acc : ℕ,
      l.reverse.foldl (fun acc b => 2 * acc + if b then 1 else 0) acc =
        ofBitsLE l + acc * 2 ^ l.length := by
    intro l
    induction l with
    | nil => intro acc; simp [ofBitsLE]
    | cons b l ih =>
      intro acc
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      simp only [ofBitsLE, List.length_cons, pow_succ]
      cases b <;> simp <;> ring
  simpa using h bs 0

lemma bitsToNat_encodeNat (n : ℕ) : bitsToNat (Computability.encodeNat n) = n := by
  rw [bitsToNat_eq_ofBitsLE, ofBitsLE_encodeNat]

lemma isPolyTime_bitsToNat : IsPolyTime bitsToNat := by
  have hStep : IsPolyTime (fun z : (Bool × ℕ) × Bool => 2 * z.1.2 + if z.2 then 1 else 0) :=
    combineP
      (combineP (isPolyTime_const 2) (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_mulNat)
      (isPolyTime_ite isPolyTime_snd (isPolyTime_const 1) (isPolyTime_const 0))
      isPolyTime_addNat
  have hFold := isPolyTime_foldlCtx (init := fun _ : Bool => (0 : ℕ)) (isPolyTime_const 0) hStep Polynomial.X (by
    intro a done rem
    change (bitEncode (done.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0)).length ≤ _
    have hlt := bitsToNat_step_bound done 0
    simp only [zero_add, one_mul] at hlt
    have hlen : (bitEncode (done.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0)).length ≤ done.length := by
      rw [bitEncode_nat_eq]
      exact encodeNat_length_le_of_lt_two_pow _ done.length hlt
    have h1 := list_length_le_bitEncode_length (done ++ rem)
    have h2 := bitEncode_snd_le a (done ++ rem)
    simp only [Polynomial.eval_X, List.length_append] at *
    omega)
  exact isPolyTime_comp (f := fun bs : List Bool => (false, revBool bs))
    (isPolyTime_pair (isPolyTime_const false) isPolyTime_revBool) hFold

def natToBits (n : ℕ) : List Bool := revBool (Computability.encodeNat n).reverse

lemma natToBits_eq (n : ℕ) : natToBits n = Computability.encodeNat n := by
  unfold natToBits
  rw [revBool_eq_reverse, List.reverse_reverse]

lemma isPolyTime_natToBits : IsPolyTime natToBits :=
  isPolyTime_comp (f := fun n : ℕ => (Computability.encodeNat n).reverse) (g := revBool)
    isPolyTime_bitsMSB isPolyTime_revBool

def delimitBits (bs : List Bool) : List Bool :=
  bs.flatMap (fun b => [true, b]) ++ [false]

lemma delimitBits_eq (bs : List Bool) :
    delimitBits bs = OMA.S_wpc_graph_isomorphism_in_p.delimit bs := by
  unfold delimitBits
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      OMA.S_wpc_graph_isomorphism_in_p.delimit, ih]

lemma isPolyTime_delimitBits : IsPolyTime delimitBits := by
  have hPair : IsPolyTime (fun z : List Bool × Bool => [true, z.2]) := by
    have h1 : IsPolyTime (fun _ : List Bool × Bool => [true]) := isPolyTime_const [true]
    have h2 : IsPolyTime (fun z : List Bool × Bool => [z.2]) :=
      isPolyTime_comp isPolyTime_snd isPolyTime_singleton
    simpa only [List.singleton_append] using combineP h1 h2 isPolyTime_append
  have hFlat : IsPolyTime (fun bs : List Bool => bs.flatMap fun b => [true, b]) :=
    isPolyTime_flatMapCtx isPolyTime_id hPair
  exact combineP hFlat (isPolyTime_const [false]) isPolyTime_append

def sameOrderBits (xs : List Bool) : Bool :=
  let p := splitDelim xs
  let g1 := splitDelim p.1
  let g2 := splitDelim p.2
  decide (bitsToNat g1.1 = bitsToNat g2.1)

lemma sameOrderBits_spec (p : FiniteGraph × FiniteGraph) :
    sameOrderBits (encodeGraphPair p) = decide (p.1.n = p.2.n) := by
  unfold sameOrderBits encodeGraphPair encodeGraph
  rw [splitDelim_spec]
  dsimp only
  rw [splitDelim_spec, splitDelim_spec]
  dsimp only
  rw [bitsToNat_encodeNat, bitsToNat_encodeNat]

lemma isPolyTime_sameOrderBits : IsPolyTime sameOrderBits := by
  have h1 := isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_splitDelim isPolyTime_fst)
    isPolyTime_splitDelim) (isPolyTime_comp isPolyTime_fst isPolyTime_bitsToNat)
  have h2 := isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_splitDelim isPolyTime_snd)
    isPolyTime_splitDelim) (isPolyTime_comp isPolyTime_fst isPolyTime_bitsToNat)
  exact combineP h1 h2 isPolyTime_eqNat

def padGraphBits (gBits : List Bool) : List Bool :=
  let p := splitDelim gBits
  let n := bitsToNat p.1
  let m := n + n * n
  let rng := (List.range (gBits ++ gBits).length).flatMap fun i =>
    if decide (i < m) then [i] else []
  let mat := rng.flatMap fun i =>
    rng.map fun j =>
      decide (i < n) && decide (j < n) && (p.2[i * n + j]?.getD false)
  delimitBits (natToBits m) ++ mat

lemma flatMap_range_lt (N m : ℕ) (hm : m ≤ N) :
    ((List.range N).flatMap fun i => if decide (i < m) then [i] else []) = List.range m := by
  induction N generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases h : m ≤ N
    · have hnot : ¬ (N < m) := by omega
      rw [if_neg (by simp [hnot]), List.append_nil, ih m h]
    · have heq : m = N + 1 := by omega
      subst heq
      have h1 : (List.range N).flatMap (fun i => if decide (i < N + 1) then [i] else []) =
          (List.range N).flatMap (fun i => if decide (i < N) then [i] else []) := by
        apply List.flatMap_congr
        intro i hi
        have hilt : i < N := List.mem_range.mp hi
        simp [hilt, Nat.lt_succ_of_lt hilt]
      rw [h1, ih N le_rfl, if_pos (by simp), List.range_succ]

lemma adjBits_getElem_eq (g : FiniteGraph) (i j : Fin g.n) :
    (adjBits g)[i.val * g.n + j.val]?.getD false =
      @decide (g.graph.Adj i j) (Classical.propDecidable _) := by
  classical
  have hrow : ∀ u : Fin g.n, ((List.finRange g.n).map fun v => decide (g.graph.Adj u v)).length = g.n := by
    intro u; simp
  have hflat : ∀ (us : List (Fin g.n)) (k : ℕ) (hk : k < us.length) (j : Fin g.n),
      (us.flatMap fun u => (List.finRange g.n).map fun v => decide (g.graph.Adj u v))[k * g.n + j.val]? =
        some (decide (g.graph.Adj (us[k]'hk) j)) := by
    intro us
    induction us with
    | nil => intro k hk; cases hk
    | cons u us ih =>
      intro k hk j
      simp only [List.flatMap_cons]
      cases k with
      | zero =>
        simp only [zero_mul, zero_add]
        rw [List.getElem?_append_left (by simp [j.isLt])]
        simp [j.isLt]
      | succ k =>
        have hlen : ((List.finRange g.n).map fun v => decide (g.graph.Adj u v)).length = g.n := hrow u
        have hge : g.n ≤ (k + 1) * g.n + j.val := by rw [Nat.add_mul, one_mul]; omega
        rw [List.getElem?_append_right (by rw [hlen]; exact hge)]
        rw [hlen, show (k + 1) * g.n + j.val - g.n = k * g.n + j.val by
          rw [Nat.add_mul, one_mul]; omega]
        exact ih k (by simpa using hk) j
  have h := hflat (List.finRange g.n) i.val (by simp [i.isLt]) j
  simp only [List.getElem_finRange] at h
  change ((List.finRange g.n).flatMap fun u =>
    (List.finRange g.n).map fun v => decide (g.graph.Adj u v))[i.val * g.n + j.val]?.getD false = _
  rw [h]; rfl

lemma padGraphBits_spec (g : FiniteGraph) :
    padGraphBits (encodeGraph g) = encodeGraph (pad g) := by
  classical
  unfold padGraphBits encodeGraph
  rw [splitDelim_spec]
  dsimp only
  rw [bitsToNat_encodeNat, natToBits_eq, delimitBits_eq]
  have hm_le : padSize g.n ≤ (OMA.S_wpc_graph_isomorphism_in_p.delimit (Computability.encodeNat g.n) ++ adjBits g ++
      (OMA.S_wpc_graph_isomorphism_in_p.delimit (Computability.encodeNat g.n) ++ adjBits g)).length := by
    have h1 := length_encodeGraph_ge g
    unfold encodeGraph at h1
    rw [List.length_append]
    unfold padSize
    by_cases h0 : g.n = 0
    · rw [h0]; omega
    · have hsq : g.n ≤ g.n * g.n := Nat.le_mul_self g.n
      omega
  have hrng : ((List.range ((OMA.S_wpc_graph_isomorphism_in_p.delimit (Computability.encodeNat g.n) ++ adjBits g) ++
      (OMA.S_wpc_graph_isomorphism_in_p.delimit (Computability.encodeNat g.n) ++ adjBits g)).length).flatMap
      fun i => if decide (i < g.n + g.n * g.n) then [i] else []) = List.range (padSize g.n) :=
    flatMap_range_lt _ (padSize g.n) hm_le
  rw [hrng]
  congr 1
  unfold adjBits pad padGraph padAdj
  have hmap_finRange : ∀ m : ℕ, (List.finRange m).map Fin.val = List.range m := by
    intro m
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  have hfin_range : ∀ (m : ℕ) (F : Fin m → List Bool) (G : ℕ → List Bool),
      (∀ i : Fin m, G i.val = F i) →
      (List.range m).flatMap G = (List.finRange m).flatMap F := by
    intro m F G hFG
    rw [← hmap_finRange m, List.flatMap_map]
    exact List.flatMap_congr (fun i _ => hFG i)
  apply hfin_range
  intro u
  rw [← hmap_finRange (padSize g.n), List.map_map]
  apply List.map_congr_left
  intro v _
  dsimp only [Function.comp_apply]
  by_cases hu : u.val < g.n
  · by_cases hv : v.val < g.n
    · simp only [hu, hv, decide_true, Bool.true_and]
      have hget := adjBits_getElem_eq g ⟨u.val, hu⟩ ⟨v.val, hv⟩
      unfold adjBits at hget
      dsimp only at hget
      rw [hget]
      by_cases hadj : g.graph.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      · simp [hadj]
      · simp [hadj]
    · simp [hv]
  · simp [hu]

lemma isPolyTime_padGraphBits : IsPolyTime padGraphBits := by
  have hP := isPolyTime_splitDelim
  have hN := isPolyTime_comp (isPolyTime_comp hP isPolyTime_fst) isPolyTime_bitsToNat
  have hM := combineP hN (combineP hN hN isPolyTime_mulNat) isPolyTime_addNat
  have h2L : IsPolyTime (fun gBits : List Bool => List.range (gBits ++ gBits).length) :=
    isPolyTime_comp (f := fun gBits : List Bool => gBits ++ gBits)
      (g := fun xs : List Bool => List.range xs.length)
      (combineP isPolyTime_id isPolyTime_id isPolyTime_append)
      (isPolyTime_listIndices (α := Bool))
  have hRng : IsPolyTime (fun gBits : List Bool =>
      (List.range (gBits ++ gBits).length).flatMap fun i =>
        if decide (i < bitsToNat (splitDelim gBits).1 + bitsToNat (splitDelim gBits).1 * bitsToNat (splitDelim gBits).1)
        then [i] else []) := by
    have hBody : IsPolyTime (fun z : List Bool × ℕ =>
        if decide (z.2 < bitsToNat (splitDelim z.1).1 + bitsToNat (splitDelim z.1).1 * bitsToNat (splitDelim z.1).1)
        then [z.2] else ([] : List ℕ)) :=
      isPolyTime_ite
        (combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst hM) isPolyTime_ltNat)
        (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
        (isPolyTime_const ([] : List ℕ))
    exact isPolyTime_flatMapCtx h2L hBody
  have hRow : IsPolyTime (fun z : List Bool × ℕ =>
      ((List.range (z.1 ++ z.1).length).flatMap fun i =>
        if decide (i < bitsToNat (splitDelim z.1).1 + bitsToNat (splitDelim z.1).1 * bitsToNat (splitDelim z.1).1)
        then [i] else []).map fun j =>
          decide (z.2 < bitsToNat (splitDelim z.1).1) &&
          decide (j < bitsToNat (splitDelim z.1).1) &&
          ((splitDelim z.1).2[z.2 * bitsToNat (splitDelim z.1).1 + j]?.getD false)) := by
    let C := List Bool × ℕ
    have hCell : IsPolyTime (fun w : C × ℕ =>
        decide (w.1.2 < bitsToNat (splitDelim w.1.1).1) &&
        decide (w.2 < bitsToNat (splitDelim w.1.1).1) &&
        ((splitDelim w.1.1).2[w.1.2 * bitsToNat (splitDelim w.1.1).1 + w.2]?.getD false)) := by
      have hG := isPolyTime_comp (α := C × ℕ) isPolyTime_fst isPolyTime_fst
      have hI := isPolyTime_comp (α := C × ℕ) isPolyTime_fst isPolyTime_snd
      have hJ : IsPolyTime (fun w : C × ℕ => w.2) := isPolyTime_snd
      have hN' := isPolyTime_comp hG hN
      have hAdj := isPolyTime_comp (isPolyTime_comp hG hP) isPolyTime_snd
      have hIdx := combineP (combineP hI hN' isPolyTime_mulNat) hJ isPolyTime_addNat
      have hBit := combineP hAdj hIdx (isPolyTime_listGetD false)
      exact combineP (combineP (combineP hI hN' isPolyTime_ltNat) (combineP hJ hN' isPolyTime_ltNat) isPolyTime_and)
        hBit isPolyTime_and
    exact isPolyTime_mapCtx (isPolyTime_comp isPolyTime_fst hRng) hCell
  have hMat := isPolyTime_flatMapCtx hRng hRow
  have hHdr := isPolyTime_comp (isPolyTime_comp hM isPolyTime_natToBits) isPolyTime_delimitBits
  exact combineP hHdr hMat isPolyTime_append

def padPairBits (xs : List Bool) : List Bool :=
  delimitBits (padGraphBits (splitDelim xs).1) ++ padGraphBits (splitDelim xs).2

lemma padPairBits_spec (p : FiniteGraph × FiniteGraph) :
    padPairBits (encodeGraphPair p) = encodeGraphPair (pad p.1, pad p.2) := by
  unfold padPairBits encodeGraphPair
  rw [splitDelim_spec]
  dsimp only
  rw [padGraphBits_spec, padGraphBits_spec, delimitBits_eq]

lemma isPolyTime_padPair_aux {S : List Bool → List Bool × List Bool}
    {D G : List Bool → List Bool} (hS : IsPolyTime S) (hD : IsPolyTime D) (hG : IsPolyTime G) :
    IsPolyTime (fun xs : List Bool => D (G (S xs).1) ++ G (S xs).2) := by
  have h1 : IsPolyTime (fun xs : List Bool => D (G (S xs).1)) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hS isPolyTime_fst) hG) hD
  have h2 : IsPolyTime (fun xs : List Bool => G (S xs).2) :=
    isPolyTime_comp (isPolyTime_comp hS isPolyTime_snd) hG
  exact combineP h1 h2 isPolyTime_append

lemma isPolyTime_padPairBits : IsPolyTime padPairBits :=
  isPolyTime_padPair_aux isPolyTime_splitDelim isPolyTime_delimitBits isPolyTime_padGraphBits

lemma padPair_poly :
    Nonempty (TM2ComputableInPolyTime encodeGraphPair encodeGraphPair (fun p => (pad p.1, pad p.2))) :=
  tm2_of_isPolyTime_bits isPolyTime_padPairBits padPairBits_spec

lemma fPair_poly :
    Nonempty (TM2ComputableInPolyTime encodeGraphPair encodeGraphPair (fun p => (f p.1, f p.2))) := by
  obtain ⟨Mpad⟩ := padPair_poly
  exact CompTM2.tm2_poly_comp Mpad pairMachine_poly

lemma sameOrder_poly :
    Nonempty (TM2ComputableInPolyTime encodeGraphPair OMA.S_wpc_graph_isomorphism_in_p.encodeBool
      (fun p => decide (p.1.n = p.2.n))) :=
  tm2_of_isPolyTime_bitsBool isPolyTime_sameOrderBits sameOrderBits_spec

end SqrtMotion

theorem OMA.solution : OMA.R_wpc_graph_isomorphism_in_p_R1_H2_R2.H1 := by
  refine ⟨SqrtMotion.f, ?_, SqrtMotion.f_equal_order, SqrtMotion.fPair_poly, ?_⟩
  · intro g
    exact ⟨OMA_wpc_gi_R1_H1.gadget_regular (SqrtMotion.pad g),
      OMA_wpc_gi_R1_H1.gadget_diam (SqrtMotion.pad g),
      OMA_wpc_gi_R1_H1.gadget_clique (SqrtMotion.pad g),
      OMA_wpc_gi_R1_H1.gadget_conn (SqrtMotion.pad g)⟩
  · intro a ⟨Ma⟩
    obtain ⟨Mf⟩ := SqrtMotion.fPair_poly
    obtain ⟨Maf⟩ := CompTM2.tm2_poly_comp Mf Ma
    obtain ⟨Msame⟩ := SqrtMotion.sameOrder_poly
    exact SqrtMotion.AndTM.tm2_poly_and Msame Maf
