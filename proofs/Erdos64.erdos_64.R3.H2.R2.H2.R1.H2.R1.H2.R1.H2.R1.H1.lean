-- PROVENANCE by Odysseus, source erdos64/proofs/Erdos64.erdos_64.R3.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean, 2026-12-31
import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-! Leaf 2 branch-and-bound soundness core. -/

open SimpleGraph Finset

namespace Leaf2Cert

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => match Nat.beq x y with | true => true | false => memNat x ys

def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => match memNat x xs with | true => false | false => nodupNat xs

def anyNat (p : Nat → Bool) : List Nat → Bool
  | [] => false
  | x :: xs => match p x with | true => true | false => anyNat p xs

def getRow : List (List Nat) → Nat → List Nat
  | [], _ => []
  | r :: rs, n => match n with | 0 => r | k + 1 => getRow rs k

def isAdj (adj : List (List Nat)) (u v : Nat) : Bool :=
  memNat v (getRow adj u)

def addDir (v : Nat) : List (List Nat) → Nat → List (List Nat)
  | [], _ => []
  | r :: rs, u => match u with
    | 0 => (v :: r) :: rs
    | k + 1 => r :: addDir v rs k

def addEdge (adj : List (List Nat)) (u v : Nat) : List (List Nat) :=
  addDir v (addDir u adj v) u

def appendEmpty : List (List Nat) → List (List Nat)
  | [] => [[]]
  | r :: rs => r :: appendEmpty rs

def minDeg : Nat → Nat
  | 0 => 4
  | 5 => 2
  | _ => 3

def hasDeg4 (adj : List (List Nat)) (w : Nat) : Bool :=
  Nat.ble 4 (getRow adj w).length

def canAccept (adj : List (List Nat)) (v : Nat) : Bool :=
  match Nat.beq v 5 with
  | true => Nat.blt (getRow adj v).length 2
  | false =>
    match Nat.blt (getRow adj v).length 3 with
    | true => true
    | false =>
      match isAdj adj v 5 with
      | true => false
      | false => !(anyNat (hasDeg4 adj) (getRow adj v))

def edgeAllowed (adj : List (List Nat)) (u v : Nat) : Bool :=
  canAccept adj u && canAccept adj v &&
  !(Nat.ble 4 ((getRow adj u).length + 1) && Nat.ble 4 ((getRow adj v).length + 1)) &&
  !(Nat.beq u 5 && Nat.ble 4 ((getRow adj v).length + 1)) &&
  !(Nat.beq v 5 && Nat.ble 4 ((getRow adj u).length + 1))

def candsAux (m u : Nat) (adj forb : List (List Nat)) : Nat → List Nat → List Nat
  | 0, acc => acc
  | k + 1, acc =>
    let v := k
    let ok :=
      match Nat.beq v u with
      | true => false
      | false =>
        match isAdj adj u v with
        | true => false
        | false =>
          match isAdj forb u v with
          | true => false
          | false => edgeAllowed adj u v
    let acc' := match ok with | true => v :: acc | false => acc
    candsAux m u adj forb k acc'

def candsOf (m u : Nat) (adj forb : List (List Nat)) : List Nat :=
  candsAux m u adj forb m []

def checkC4 (m : Nat) (adj : List (List Nat)) (u v a b : Nat) : Bool :=
  Nat.blt a m && Nat.blt b m &&
  nodupNat [u, a, b, v] &&
  isAdj adj u a && isAdj adj a b && isAdj adj b v

def checkC8 (m : Nat) (adj : List (List Nat)) (u v a1 a2 a3 a4 a5 a6 : Nat) : Bool :=
  Nat.blt a1 m && Nat.blt a2 m && Nat.blt a3 m &&
  Nat.blt a4 m && Nat.blt a5 m && Nat.blt a6 m &&
  nodupNat [u, a1, a2, a3, a4, a5, a6, v] &&
  isAdj adj u a1 && isAdj adj a1 a2 && isAdj adj a2 a3 &&
  isAdj adj a3 a4 && isAdj adj a4 a5 && isAdj adj a5 a6 && isAdj adj a6 v

mutual
def checkStream (N : Nat) : Nat → Nat → List (List Nat) → List (List Nat) → List Nat → Option (List Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, m, adj, forb, s =>
    match s with
    | [] => none
    | u :: rest =>
      match Nat.blt u m && Nat.blt (getRow adj u).length (minDeg u) with
      | false => none
      | true => checkCands N fuel m u adj forb (candsOf m u adj forb) rest

def checkCands (N : Nat) : Nat → Nat → Nat → List (List Nat) → List (List Nat) → List Nat → List Nat → Option (List Nat)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, m, u, adj, forb, cs, s =>
    match cs with
    | [] =>
      match Nat.blt m N with
      | false => some s
      | true =>
        let adj' := addEdge (appendEmpty adj) u m
        let forb' := appendEmpty forb
        checkStream N fuel (m + 1) adj' forb' s
    | v :: vs =>
      match s with
      | 0 :: a :: b :: r' =>
        match checkC4 m adj u v a b with
        | false => none
        | true => checkCands N fuel m u adj (addEdge forb u v) vs r'
      | 1 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r' =>
        match checkC8 m adj u v a1 a2 a3 a4 a5 a6 with
        | false => none
        | true => checkCands N fuel m u adj (addEdge forb u v) vs r'
      | 2 :: r' =>
        match checkStream N fuel m (addEdge adj u v) forb r' with
        | none => none
        | some r'' => checkCands N fuel m u adj (addEdge forb u v) vs r''
      | _ => none
end

lemma memNat_iff {x : Nat} {l : List Nat} : memNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons y ys ih =>
    unfold memNat
    cases h : Nat.beq x y
    · simp only [List.mem_cons, ih]
      have hne : x ≠ y := by intro heq; subst heq; simp at h
      exact ⟨Or.inr, fun h' => h'.resolve_left hne⟩
    · simp only [List.mem_cons, true_iff]
      left; exact Nat.eq_of_beq_eq_true h

lemma anyNat_iff {p : Nat → Bool} {l : List Nat} :
    anyNat p l = true ↔ ∃ x ∈ l, p x = true := by
  induction l with
  | nil => simp [anyNat]
  | cons y ys ih =>
    unfold anyNat
    cases hp : p y
    · simp [ih, hp]
    · simp [hp]

lemma nodupNat_sound {l : List Nat} (h : nodupNat l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    unfold nodupNat at h
    cases hm : memNat x xs
    · rw [hm] at h
      rw [List.nodup_cons]
      refine ⟨fun hx => ?_, ih h⟩
      rw [← memNat_iff] at hx
      rw [hm] at hx; exact Bool.noConfusion hx
    · rw [hm] at h; exact Bool.noConfusion h

lemma getRow_addDir_same {v u : Nat} {l : List (List Nat)} (hu : u < l.length) :
    getRow (addDir v l u) u = v :: getRow l u := by
  induction l generalizing u with
  | nil => simp at hu
  | cons r rs ih =>
    cases u with
    | zero => rfl
    | succ k => exact ih (by simpa using hu)

lemma getRow_addDir_ne {v u w : Nat} {l : List (List Nat)} (hne : w ≠ u) :
    getRow (addDir v l u) w = getRow l w := by
  induction l generalizing u w with
  | nil => rfl
  | cons r rs ih =>
    cases u with
    | zero =>
      cases w with
      | zero => exact (hne rfl).elim
      | succ k => rfl
    | succ j =>
      cases w with
      | zero => rfl
      | succ k => exact ih (fun h => hne (congrArg Nat.succ h))

lemma length_addDir {v u : Nat} {l : List (List Nat)} :
    (addDir v l u).length = l.length := by
  induction l generalizing u with
  | nil => rfl
  | cons r rs ih =>
    cases u with
    | zero => rfl
    | succ k => simp [addDir, ih]

lemma length_appendEmpty {l : List (List Nat)} :
    (appendEmpty l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons r rs ih => simp [appendEmpty, ih]

lemma getRow_appendEmpty_lt {l : List (List Nat)} {u : Nat} (hu : u < l.length) :
    getRow (appendEmpty l) u = getRow l u := by
  induction l generalizing u with
  | nil => simp at hu
  | cons r rs ih =>
    cases u with
    | zero => rfl
    | succ k => exact ih (by simpa using hu)

lemma getRow_appendEmpty_eq {l : List (List Nat)} :
    getRow (appendEmpty l) l.length = [] := by
  induction l with
  | nil => rfl
  | cons r rs ih => exact ih

lemma mem_candsAux_acc {m u n : Nat} {adj forb : List (List Nat)} {a : List Nat} {v : Nat}
    (hv : v ∈ a) : v ∈ candsAux m u adj forb n a := by
  induction n generalizing a with
  | zero => exact hv
  | succ t ih =>
    unfold candsAux
    dsimp only
    split <;> apply ih
    · exact List.mem_cons_of_mem _ hv
    · exact hv

lemma mem_candsAux {m u k : Nat} {adj forb : List (List Nat)} {acc : List Nat} {v : Nat}
    (hv : v < k) (hne : v ≠ u) (hna : isAdj adj u v = false) (hnf : isAdj forb u v = false)
    (he : edgeAllowed adj u v = true) :
    v ∈ candsAux m u adj forb k acc := by
  induction k generalizing acc with
  | zero => omega
  | succ j ih =>
    unfold candsAux
    by_cases hvj : v = j
    · subst hvj
      have hbeq : Nat.beq v u = false := by
        cases hb : Nat.beq v u; rfl; exact (hne (Nat.eq_of_beq_eq_true hb)).elim
      simp only [hbeq, hna, hnf, he]
      exact mem_candsAux_acc List.mem_cons_self
    · exact ih (by omega)

lemma mem_candsOf {m u v : Nat} {adj forb : List (List Nat)}
    (hv : v < m) (hne : v ≠ u) (hna : isAdj adj u v = false) (hnf : isAdj forb u v = false)
    (he : edgeAllowed adj u v = true) :
    v ∈ candsOf m u adj forb :=
  mem_candsAux hv hne hna hnf he

lemma candsAux_bound {m u k : Nat} {adj forb : List (List Nat)} {acc : List Nat}
    (hacc : ∀ x ∈ acc, x < m ∧ x ≠ u ∧ isAdj adj u x = false) (hk : k ≤ m) :
    ∀ x ∈ candsAux m u adj forb k acc, x < m ∧ x ≠ u ∧ isAdj adj u x = false := by
  induction k generalizing acc with
  | zero => exact hacc
  | succ j ih =>
    unfold candsAux
    dsimp only
    apply ih _ (by omega)
    intro x hx
    cases hbeq : Nat.beq j u
    · cases hadj : isAdj adj u j
      · cases hforb : isAdj forb u j
        · cases he : edgeAllowed adj u j
          · simp [hbeq, hadj, hforb, he] at hx; exact hacc x hx
          · simp [hbeq, hadj, hforb, he] at hx
            rcases hx with rfl | hx'
            · exact ⟨by omega, fun h => by subst h; simp at hbeq, hadj⟩
            · exact hacc x hx'
        · simp [hbeq, hadj, hforb] at hx; exact hacc x hx
      · simp [hbeq, hadj] at hx; exact hacc x hx
    · simp [hbeq] at hx; exact hacc x hx

lemma candsOf_props {m u : Nat} {adj forb : List (List Nat)} :
    ∀ x ∈ candsOf m u adj forb, x < m ∧ x ≠ u ∧ isAdj adj u x = false :=
  candsAux_bound (by simp) le_rfl

lemma no_c4_of_no_pow2 {V : Type} {G : SimpleGraph V}
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hnodup : ([a, b, c, d] : List V).Nodup) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnodup
  rcases hnodup with ⟨⟨hab', hac, had⟩, ⟨hbc', hbd⟩, hcd'⟩
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hw : w.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, by simp [w], ?_⟩
    · rw [Walk.isTrail_def]
      simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, Sym2.eq_iff, List.nodup_nil, and_true]
      refine ⟨?_, ?_, ?_⟩ <;> tauto
    · simp only [w, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      tauto
  exact hno ⟨2, a, w, le_rfl, hw, rfl⟩

lemma no_c8_of_no_pow2 {V : Type} {G : SimpleGraph V}
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {a b c d e f g h : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hef : G.Adj e f) (hfg : G.Adj f g) (hgh : G.Adj g h) (hha : G.Adj h a)
    (hnodup : ([a, b, c, d, e, f, g, h] : List V).Nodup) : False := by
  let w : G.Walk a a :=
    .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfg (.cons hgh (.cons hha .nil)))))))
  have hw : w.IsCycle := by
    rw [Walk.isCycle_def]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnodup
    rcases hnodup with ⟨⟨h12, h13, h14, h15, h16, h17, h18⟩, ⟨h23, h24, h25, h26, h27, h28⟩,
      ⟨h34, h35, h36, h37, h38⟩, ⟨h45, h46, h47, h48⟩, ⟨h56, h57, h58⟩, ⟨h67, h68⟩, h78⟩
    refine ⟨?_, by simp [w], ?_⟩
    · rw [Walk.isTrail_def]
      simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, Sym2.eq_iff, List.nodup_nil, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> tauto
    · simp only [w, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      tauto
  exact hno ⟨3, a, w, by omega, hw, rfl⟩

structure ValidState {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (r : V) (N : Nat) (f : Nat → V) (m : Nat) (adj forb : List (List Nat)) : Prop where
  hm : m ≤ N
  hm5 : 5 < m
  hr : f 5 = r
  hdeg0 : 4 ≤ G.degree (f 0)
  hinj : ∀ i j, i < m → j < m → f i = f j → i = j
  hlen_adj : adj.length = m
  hlen_forb : forb.length = m
  hbound : ∀ u v, u < m → v ∈ getRow adj u → v < m
  hforb_bound : ∀ u v, u < m → v ∈ getRow forb u → v < m
  hnodup : ∀ u, u < m → (getRow adj u).Nodup
  hsym : ∀ u v, u < m → v < m → (v ∈ getRow adj u ↔ u ∈ getRow adj v)
  hadj : ∀ u v, u < m → v < m → v ∈ getRow adj u → G.Adj (f u) (f v)
  hforb : ∀ u v, u < m → v < m → v ∈ getRow forb u → ¬ G.Adj (f u) (f v)

lemma validState_addForb {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {r : V} {N : Nat} {f : Nat → V} {m u v : Nat} {adj forb : List (List Nat)}
    (hs : ValidState G r N f m adj forb)
    (hu : u < m) (hv : v < m) (hnadj : ¬ G.Adj (f u) (f v)) :
    ValidState G r N f m adj (addEdge forb u v) := by
  refine ⟨hs.hm, hs.hm5, hs.hr, hs.hdeg0, hs.hinj, hs.hlen_adj, ?_, hs.hbound, ?_, hs.hnodup, hs.hsym, hs.hadj, ?_⟩
  · simp [addEdge, length_addDir, hs.hlen_forb]
  · intro x y hx hmem
    unfold addEdge at hmem
    by_cases hxu : x = u
    · subst hxu
      rw [getRow_addDir_same (by rw [length_addDir, hs.hlen_forb]; exact hx)] at hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hv
      · by_cases huv : x = v
        · subst huv
          rw [getRow_addDir_same (by rw [hs.hlen_forb]; exact hx)] at hmem'
          rcases List.mem_cons.mp hmem' with rfl | hmem''
          · exact hx
          · exact hs.hforb_bound x y hx hmem''
        · rw [getRow_addDir_ne huv] at hmem'
          exact hs.hforb_bound x y hx hmem'
    · rw [getRow_addDir_ne hxu] at hmem
      by_cases hxv : x = v
      · subst hxv
        rw [getRow_addDir_same (by rw [hs.hlen_forb]; exact hx)] at hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hu
        · exact hs.hforb_bound x y hx hmem'
      · rw [getRow_addDir_ne hxv] at hmem
        exact hs.hforb_bound x y hx hmem
  · intro x y hx hy hmem
    unfold addEdge at hmem
    by_cases hxu : x = u
    · subst hxu
      rw [getRow_addDir_same (by rw [length_addDir, hs.hlen_forb]; exact hx)] at hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hnadj
      · by_cases huv : x = v
        · subst huv
          rw [getRow_addDir_same (by rw [hs.hlen_forb]; exact hx)] at hmem'
          rcases List.mem_cons.mp hmem' with rfl | hmem''
          · exact hnadj
          · exact hs.hforb x y hx hy hmem''
        · rw [getRow_addDir_ne huv] at hmem'
          exact hs.hforb x y hx hy hmem'
    · rw [getRow_addDir_ne hxu] at hmem
      by_cases hxv : x = v
      · subst hxv
        rw [getRow_addDir_same (by rw [hs.hlen_forb]; exact hx)] at hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact fun h => hnadj h.symm
        · exact hs.hforb x y hx hy hmem'
      · rw [getRow_addDir_ne hxv] at hmem
        exact hs.hforb x y hx hy hmem

lemma validState_addEdge {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {r : V} {N : Nat} {f : Nat → V} {m u v : Nat} {adj forb : List (List Nat)}
    (hs : ValidState G r N f m adj forb)
    (hu : u < m) (hv : v < m) (hne : u ≠ v)
    (hnmem : v ∉ getRow adj u) (hG : G.Adj (f u) (f v)) :
    ValidState G r N f m (addEdge adj u v) forb := by
  have hnmem' : u ∉ getRow adj v := fun h => hnmem ((hs.hsym u v hu hv).mpr h)
  have hrow_u : getRow (addEdge adj u v) u = v :: getRow adj u := by
    unfold addEdge
    rw [getRow_addDir_same (by rw [length_addDir, hs.hlen_adj]; exact hu), getRow_addDir_ne hne]
  have hrow_v : getRow (addEdge adj u v) v = u :: getRow adj v := by
    unfold addEdge
    rw [getRow_addDir_ne hne.symm, getRow_addDir_same (by rw [hs.hlen_adj]; exact hv)]
  have hrow_other : ∀ x, x ≠ u → x ≠ v → getRow (addEdge adj u v) x = getRow adj x := fun x hxu hxv => by
    unfold addEdge
    rw [getRow_addDir_ne hxu, getRow_addDir_ne hxv]
  refine ⟨hs.hm, hs.hm5, hs.hr, hs.hdeg0, hs.hinj, ?_, hs.hlen_forb, ?_, hs.hforb_bound, ?_, ?_, ?_, hs.hforb⟩
  · simp [addEdge, length_addDir, hs.hlen_adj]
  · intro x y hx hy
    by_cases hxu : x = u
    · subst hxu; rw [hrow_u] at hy
      rcases List.mem_cons.mp hy with rfl | hy'; exact hv; exact hs.hbound x y hx hy'
    · by_cases hxv : x = v
      · subst hxv; rw [hrow_v] at hy
        rcases List.mem_cons.mp hy with rfl | hy'; exact hu; exact hs.hbound x y hx hy'
      · rw [hrow_other x hxu hxv] at hy; exact hs.hbound x y hx hy
  · intro x hx
    by_cases hxu : x = u
    · subst hxu; rw [hrow_u]; exact List.nodup_cons.mpr ⟨hnmem, hs.hnodup x hx⟩
    · by_cases hxv : x = v
      · subst hxv; rw [hrow_v]; exact List.nodup_cons.mpr ⟨hnmem', hs.hnodup x hx⟩
      · rw [hrow_other x hxu hxv]; exact hs.hnodup x hx
  · intro x y hx hy
    by_cases hxu : x = u
    · subst hxu
      by_cases hyv : y = v
      · subst hyv; simp [hrow_u, hrow_v]
      · by_cases hyu : y = x
        · subst hyu; simp [hrow_u]
        · rw [hrow_u, hrow_other y hyu hyv]
          simp [hyv, hs.hsym x y hx hy]
    · by_cases hxv : x = v
      · subst hxv
        by_cases hyu : y = u
        · subst hyu; simp [hrow_u, hrow_v]
        · by_cases hyv : y = x
          · subst hyv; simp [hrow_v]
          · rw [hrow_v, hrow_other y hyu hyv]
            simp [hyu, hs.hsym x y hx hy]
      · by_cases hyu : y = u
        · subst hyu; rw [hrow_other x hxu hxv, hrow_u]
          simp [hxv, hs.hsym x y hx hy]
        · by_cases hyv : y = v
          · subst hyv; rw [hrow_other x hxu hxv, hrow_v]
            simp [hxu, hs.hsym x y hx hy]
          · rw [hrow_other x hxu hxv, hrow_other y hyu hyv]
            exact hs.hsym x y hx hy
  · intro x y hx hy hmem
    by_cases hxu : x = u
    · subst hxu; rw [hrow_u] at hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'; exact hG; exact hs.hadj x y hx hy hmem'
    · by_cases hxv : x = v
      · subst hxv; rw [hrow_v] at hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'; exact hG.symm; exact hs.hadj x y hx hy hmem'
      · rw [hrow_other x hxu hxv] at hmem; exact hs.hadj x y hx hy hmem

lemma validState_addFresh {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {r : V} {N : Nat} {f : Nat → V} {m u : Nat} {adj forb : List (List Nat)} {w : V}
    (hs : ValidState G r N f m adj forb)
    (hmN : m < N) (hu : u < m) (hfresh : ∀ i, i < m → f i ≠ w) (hG : G.Adj (f u) w) :
    ValidState G r N (fun i => if i = m then w else f i) (m + 1)
      (addEdge (appendEmpty adj) u m) (appendEmpty forb) := by
  let f' : Nat → V := fun i => if i = m then w else f i
  have hf'_lt : ∀ i, i < m → f' i = f i := fun i hi => if_neg (by omega)
  have hf'_m : f' m = w := if_pos rfl
  have hs0 : ValidState G r N f' (m + 1) (appendEmpty adj) (appendEmpty forb) := by
    have hm5 := hs.hm5
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf'_lt 5 hs.hm5, hs.hr]
    · rw [hf'_lt 0 (by omega)]; exact hs.hdeg0
    · intro i j hi hj hij
      by_cases him : i = m <;> by_cases hjm : j = m
      · omega
      · subst him; rw [hf'_m, hf'_lt j (by omega)] at hij; exact (hfresh j (by omega) hij.symm).elim
      · subst hjm; rw [hf'_m, hf'_lt i (by omega)] at hij; exact (hfresh i (by omega) hij).elim
      · rw [hf'_lt i (by omega), hf'_lt j (by omega)] at hij
        exact hs.hinj i j (by omega) (by omega) hij
    · rw [length_appendEmpty, hs.hlen_adj]
    · rw [length_appendEmpty, hs.hlen_forb]
    · intro x y hx hy
      by_cases hxm : x = m
      · subst hxm; rw [← hs.hlen_adj, getRow_appendEmpty_eq] at hy; simp at hy
      · rw [getRow_appendEmpty_lt (by rw [hs.hlen_adj]; omega)] at hy
        have := hs.hbound x y (by omega) hy; omega
    · intro x y hx hy
      by_cases hxm : x = m
      · subst hxm; rw [← hs.hlen_forb, getRow_appendEmpty_eq] at hy; simp at hy
      · rw [getRow_appendEmpty_lt (by rw [hs.hlen_forb]; omega)] at hy
        have := hs.hforb_bound x y (by omega) hy; omega
    · intro x hx
      by_cases hxm : x = m
      · subst hxm; rw [← hs.hlen_adj, getRow_appendEmpty_eq]; exact List.nodup_nil
      · rw [getRow_appendEmpty_lt (by rw [hs.hlen_adj]; omega)]
        exact hs.hnodup x (by omega)
    · intro x y hx hy
      by_cases hxm : x = m <;> by_cases hym : y = m
      · subst hxm; subst hym; simp [← hs.hlen_adj, getRow_appendEmpty_eq]
      · subst hxm; rw [← hs.hlen_adj, getRow_appendEmpty_eq, getRow_appendEmpty_lt (by rw [hs.hlen_adj]; omega)]
        simp only [List.not_mem_nil, false_iff]
        intro h; rw [hs.hlen_adj] at h; have := hs.hbound y x (by omega) h; omega
      · subst hym; rw [← hs.hlen_adj, getRow_appendEmpty_eq, getRow_appendEmpty_lt (by rw [hs.hlen_adj]; omega)]
        simp only [List.not_mem_nil, iff_false]
        intro h; rw [hs.hlen_adj] at h; have := hs.hbound x y (by omega) h; omega
      · rw [getRow_appendEmpty_lt (by rw [hs.hlen_adj]; omega),
            getRow_appendEmpty_lt (by rw [hs.hlen_adj]; omega)]
        exact hs.hsym x y (by omega) (by omega)
    · intro x y hx hy hmem
      by_cases hxm : x = m
      · subst hxm; rw [← hs.hlen_adj, getRow_appendEmpty_eq] at hmem; simp at hmem
      · rw [getRow_appendEmpty_lt (by rw [hs.hlen_adj]; omega)] at hmem
        have hym := hs.hbound x y (by omega) hmem
        rw [hf'_lt x (by omega), hf'_lt y hym]
        exact hs.hadj x y (by omega) hym hmem
    · intro x y hx hy hmem
      by_cases hxm : x = m
      · subst hxm; rw [← hs.hlen_forb, getRow_appendEmpty_eq] at hmem; simp at hmem
      · rw [getRow_appendEmpty_lt (by rw [hs.hlen_forb]; omega)] at hmem
        have hym := hs.hforb_bound x y (by omega) hmem
        rw [hf'_lt x (by omega), hf'_lt y hym]
        exact hs.hforb x y (by omega) hym hmem
  apply validState_addEdge hs0 (by omega) (by omega) (by omega)
  · rw [getRow_appendEmpty_lt (by rw [hs.hlen_adj]; exact hu)]
    intro h; have := hs.hbound u m hu h; omega
  · rw [hf'_lt u hu, hf'_m]; exact hG

lemma minDeg_le_deg {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V}
    (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    {N m u : Nat} {f : Nat → V} {adj forb : List (List Nat)}
    (hs : ValidState G r N f m adj forb) (hu : u < m) :
    minDeg u ≤ G.degree (f u) := by
  by_cases h0 : u = 0
  · subst h0; exact hs.hdeg0
  · by_cases h5 : u = 5
    · subst h5; dsimp only [minDeg]; rw [hs.hr, hdegr]; exact le_rfl
    · have hmd : minDeg u = 3 := by
        cases u with
        | zero => exact (h0 rfl).elim
        | succ k =>
          match k with
          | 4 => exact (h5 rfl).elim
          | 0 | 1 | 2 | 3 | _ + 5 => rfl
      rw [hmd]
      apply hdeg3
      intro h
      have := hs.hinj u 5 hu hs.hm5 (h.trans hs.hr.symm)
      exact h5 this

lemma row_len_le_deg {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {r : V} {N m w : Nat} {f : Nat → V} {adj forb : List (List Nat)}
    (hs : ValidState G r N f m adj forb) (hw : w < m) :
    (getRow adj w).length ≤ G.degree (f w) := by
  let S : Finset V := ((getRow adj w).map f).toFinset
  have hnodup_map : ((getRow adj w).map f).Nodup := by
    rw [List.nodup_map_iff_inj_on (hs.hnodup w hw)]
    intro x hx y hy hxy
    exact hs.hinj x y (hs.hbound w x hw hx) (hs.hbound w y hw hy) hxy
  have hcard : S.card = (getRow adj w).length := by
    rw [List.toFinset_card_of_nodup hnodup_map, List.length_map]
  have hsub : S ⊆ G.neighborFinset (f w) := by
    intro z hz
    rw [List.mem_toFinset, List.mem_map] at hz
    rcases hz with ⟨x, hx, rfl⟩
    rw [mem_neighborFinset]
    exact hs.hadj w x hw (hs.hbound w x hw hx) hx
  calc (getRow adj w).length = S.card := hcard.symm
    _ ≤ (G.neighborFinset (f w)).card := Finset.card_le_card hsub
    _ = G.degree (f w) := card_neighborFinset_eq_degree G (f w)

lemma row_len_succ_le_deg {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {r : V} {N m w : Nat} {f : Nat → V} {adj forb : List (List Nat)}
    (hs : ValidState G r N f m adj forb) (hw : w < m)
    {z : V} (hGz : G.Adj (f w) z) (hz_new : ∀ x ∈ getRow adj w, f x ≠ z) :
    (getRow adj w).length + 1 ≤ G.degree (f w) := by
  let S : Finset V := ((getRow adj w).map f).toFinset
  have hnodup_map : ((getRow adj w).map f).Nodup := by
    rw [List.nodup_map_iff_inj_on (hs.hnodup w hw)]
    intro x hx y hy hxy
    exact hs.hinj x y (hs.hbound w x hw hx) (hs.hbound w y hw hy) hxy
  have hcard : S.card = (getRow adj w).length := by
    rw [List.toFinset_card_of_nodup hnodup_map, List.length_map]
  have hzS : z ∉ S := by
    intro h; rw [List.mem_toFinset, List.mem_map] at h
    rcases h with ⟨x, hx, hfx⟩; exact hz_new x hx hfx
  have hsub : insert z S ⊆ G.neighborFinset (f w) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyS
    · rw [mem_neighborFinset]; exact hGz
    · rw [List.mem_toFinset, List.mem_map] at hyS
      rcases hyS with ⟨x, hx, rfl⟩
      rw [mem_neighborFinset]; exact hs.hadj w x hw (hs.hbound w x hw hx) hx
  calc (getRow adj w).length + 1 = (insert z S).card := by rw [Finset.card_insert_of_notMem hzS, hcard]
    _ ≤ (G.neighborFinset (f w)).card := Finset.card_le_card hsub
    _ = G.degree (f w) := card_neighborFinset_eq_degree G (f w)

lemma canAccept_of_lt_deg {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {r : V} (hdegr : G.degree r = 2)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3)
    (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    {N m w : Nat} {f : Nat → V} {adj forb : List (List Nat)}
    (hs : ValidState G r N f m adj forb) (hw : w < m)
    (hlt : (getRow adj w).length + 1 ≤ G.degree (f w)) :
    canAccept adj w = true := by
  unfold canAccept
  cases h5 : Nat.beq w 5
  · dsimp only
    cases h3 : Nat.blt (getRow adj w).length 3
    · dsimp only
      have hge4 : 4 ≤ G.degree (f w) := by
        have : ¬ (getRow adj w).length < 3 := fun h => by
          have hb : Nat.blt (getRow adj w).length 3 = true := by simp [Nat.blt_eq, h]
          rw [hb] at h3; exact Bool.noConfusion h3
        omega
      cases ha5 : isAdj adj w 5
      · dsimp only
        rw [Bool.not_eq_true']
        cases hany : anyNat (hasDeg4 adj) (getRow adj w)
        · rfl
        · rw [anyNat_iff] at hany
          rcases hany with ⟨z, hz, hz4⟩
          unfold hasDeg4 at hz4
          have hz_lt : z < m := hs.hbound w z hw hz
          have hz_len : 4 ≤ (getRow adj z).length := by simpa [Nat.ble_eq] using hz4
          have hz_deg : 4 ≤ G.degree (f z) := le_trans hz_len (row_len_le_deg hs hz_lt)
          have hGwz : G.Adj (f w) (f z) := hs.hadj w z hw hz_lt hz
          rcases hno44 (f w) (f z) hGwz with h1 | h2 <;> omega
      · rw [isAdj, memNat_iff] at ha5
        have hGr : G.Adj r (f w) := by rw [← hs.hr]; exact (hs.hadj w 5 hw hs.hm5 ha5).symm
        have := hr3 (f w) hGr
        omega
    · rfl
  · have hw5 : w = 5 := Nat.eq_of_beq_eq_true h5
    subst hw5
    rw [hs.hr, hdegr] at hlt
    simp [Nat.blt_eq]; omega

lemma edgeAllowed_of_adj {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {r : V} (hdegr : G.degree r = 2)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3)
    (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    {N m u v : Nat} {f : Nat → V} {adj forb : List (List Nat)}
    (hs : ValidState G r N f m adj forb) (hu : u < m) (hv : v < m)
    (hnmem : v ∉ getRow adj u) (hG : G.Adj (f u) (f v)) :
    edgeAllowed adj u v = true := by
  have hnmem' : u ∉ getRow adj v := fun h => hnmem ((hs.hsym u v hu hv).mpr h)
  have hdu : (getRow adj u).length + 1 ≤ G.degree (f u) :=
    row_len_succ_le_deg hs hu hG (fun x hx hfx => hnmem (hs.hinj x v (hs.hbound u x hu hx) hv hfx ▸ hx))
  have hdv : (getRow adj v).length + 1 ≤ G.degree (f v) :=
    row_len_succ_le_deg hs hv hG.symm (fun x hx hfx => hnmem' (hs.hinj x u (hs.hbound v x hv hx) hu hfx ▸ hx))
  unfold edgeAllowed
  have hcu := canAccept_of_lt_deg hdegr hno44 hr3 hs hu hdu
  have hcv := canAccept_of_lt_deg hdegr hno44 hr3 hs hv hdv
  simp only [hcu, hcv, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_cases h1 : 4 ≤ (getRow adj u).length + 1
    · right
      cases h2 : Nat.ble 4 ((getRow adj v).length + 1)
      · rfl
      · have h2' : 4 ≤ (getRow adj v).length + 1 := by simpa [Nat.ble_eq] using h2
        rcases hno44 (f u) (f v) hG with ha | hb <;> omega
    · left; cases hb : Nat.ble 4 ((getRow adj u).length + 1); rfl; have := Nat.le_of_ble_eq_true hb; omega
  · by_cases hu5 : u = 5
    · subst hu5; right
      have hGr : G.Adj r (f v) := by rw [← hs.hr]; exact hG
      have := hr3 (f v) hGr
      cases hb : Nat.ble 4 ((getRow adj v).length + 1); rfl; have := Nat.le_of_ble_eq_true hb; omega
    · left; cases hb : Nat.beq u 5; rfl; exact (hu5 (Nat.eq_of_beq_eq_true hb)).elim
  · by_cases hv5 : v = 5
    · subst hv5; right
      have hGr : G.Adj r (f u) := by rw [← hs.hr]; exact hG.symm
      have := hr3 (f u) hGr
      cases hb : Nat.ble 4 ((getRow adj u).length + 1); rfl; have := Nat.le_of_ble_eq_true hb; omega
    · left; cases hb : Nat.beq v 5; rfl; exact (hv5 (Nat.eq_of_beq_eq_true hb)).elim

lemma exists_new_neighbor {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {r : V} {N m u : Nat} {f : Nat → V} {adj forb : List (List Nat)}
    (hs : ValidState G r N f m adj forb) (hu : u < m)
    (hlt : (getRow adj u).length < G.degree (f u)) :
    ∃ w : V, G.Adj (f u) w ∧ ∀ x ∈ getRow adj u, f x ≠ w := by
  let S : Finset V := ((getRow adj u).map f).toFinset
  have hsub : S ⊆ G.neighborFinset (f u) := by
    intro w hw
    rw [List.mem_toFinset, List.mem_map] at hw
    rcases hw with ⟨x, hx, rfl⟩
    rw [mem_neighborFinset]
    exact hs.hadj u x hu (hs.hbound u x hu hx) hx
  have hcard : S.card ≤ (getRow adj u).length := by
    calc S.card ≤ ((getRow adj u).map f).length := List.toFinset_card_le _
      _ = (getRow adj u).length := List.length_map _
  have hlt' : S.card < (G.neighborFinset (f u)).card := by
    rw [card_neighborFinset_eq_degree]; omega
  obtain ⟨w, hwN, hwS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
  refine ⟨w, (mem_neighborFinset G (f u) w).mp hwN, fun x hx hfx => hwS ?_⟩
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨x, hx, hfx⟩

lemma exists_fresh_lt_N {V : Type} [DecidableEq V] [Fintype V] {N m : Nat} {f : Nat → V}
    (hcard : Fintype.card V = N) (hm : m ≤ N)
    (hinj : ∀ i j, i < m → j < m → f i = f j → i = j)
    {w : V} (hfresh : ∀ i, i < m → f i ≠ w) : m < N := by
  by_contra hge
  have hmeq : m = N := by omega
  subst hmeq
  let g : Fin m → V := fun i => f i.1
  have hginj : Function.Injective g := fun i j hij => Fin.ext (hinj i.1 j.1 i.2 j.2 hij)
  have hgsurj : Function.Surjective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by simp [hcard]⟩ |>.2
  obtain ⟨i, hi⟩ := hgsurj w
  exact hfresh i.1 i.2 hi

lemma checkC4_sound {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {r : V} {N m u v a b : Nat} {f : Nat → V} {adj forb : List (List Nat)}
    (hs : ValidState G r N f m adj forb)
    (hno : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hu : u < m) (hv : v < m) (huv : G.Adj (f u) (f v))
    (hc : checkC4 m adj u v a b = true) : False := by
  unfold checkC4 at hc
  simp only [Bool.and_eq_true, Nat.blt_eq, isAdj, memNat_iff] at hc
  rcases hc with ⟨⟨⟨⟨⟨ha, hb⟩, hnd⟩, hua⟩, hab⟩, hbv⟩
  have hndL : ([u, a, b, v] : List Nat).Nodup := nodupNat_sound hnd
  have hndV : ([f u, f a, f b, f v] : List V).Nodup := by
    have hmap : ([f u, f a, f b, f v] : List V) = ([u, a, b, v] : List Nat).map f := rfl
    rw [hmap, List.nodup_map_iff_inj_on hndL]
    intro x hx y hy hxy
    have hxm : x < m := by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hym : y < m := by simp at hy; rcases hy with rfl | rfl | rfl | rfl <;> assumption
    exact hs.hinj x y hxm hym hxy
  exact no_c4_of_no_pow2 hno
    (hs.hadj u a hu ha hua) (hs.hadj a b ha hb hab) (hs.hadj b v hb hv hbv) huv.symm hndV

lemma checkC8_sound {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {r : V} {N m u v a1 a2 a3 a4 a5 a6 : Nat} {f : Nat → V} {adj forb : List (List Nat)}
    (hs : ValidState G r N f m adj forb)
    (hno : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hu : u < m) (hv : v < m) (huv : G.Adj (f u) (f v))
    (hc : checkC8 m adj u v a1 a2 a3 a4 a5 a6 = true) : False := by
  unfold checkC8 at hc
  simp only [Bool.and_eq_true, Nat.blt_eq, isAdj, memNat_iff] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hnd⟩, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩
  have hndL : ([u, a1, a2, a3, a4, a5, a6, v] : List Nat).Nodup := nodupNat_sound hnd
  have hndV : ([f u, f a1, f a2, f a3, f a4, f a5, f a6, f v] : List V).Nodup := by
    have hmap : ([f u, f a1, f a2, f a3, f a4, f a5, f a6, f v] : List V) =
        ([u, a1, a2, a3, a4, a5, a6, v] : List Nat).map f := rfl
    rw [hmap, List.nodup_map_iff_inj_on hndL]
    intro x hx y hy hxy
    have hxm : x < m := by simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hym : y < m := by simp at hy; rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    exact hs.hinj x y hxm hym hxy
  exact no_c8_of_no_pow2 hno
    (hs.hadj u a1 hu h1 e1) (hs.hadj a1 a2 h1 h2 e2) (hs.hadj a2 a3 h2 h3 e3)
    (hs.hadj a3 a4 h3 h4 e4) (hs.hadj a4 a5 h4 h5 e5) (hs.hadj a5 a6 h5 h6 e6)
    (hs.hadj a6 v h6 hv e7) huv.symm hndV

lemma sound_mutual {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {r : V} {N : Nat}
    (hcard : Fintype.card V = N) (hdegr : G.degree r = 2)
    (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3)
    (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ∀ fuel : Nat,
      (∀ m adj forb s rest f,
        ValidState G r N f m adj forb →
        checkStream N fuel m adj forb s = some rest → False) ∧
      (∀ m u adj forb cs s rest f w,
        ValidState G r N f m adj forb →
        u < m →
        G.Adj (f u) w →
        (∀ x ∈ cs, x < m ∧ x ≠ u ∧ isAdj adj u x = false) →
        ((∃ v ∈ cs, f v = w) ∨ (∀ i, i < m → f i ≠ w)) →
        checkCands N fuel m u adj forb cs s = some rest → False) := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    · intro m adj forb s rest f _ h; unfold checkStream at h; cases h
    · intro m u adj forb cs s rest f w _ _ _ _ _ h; unfold checkCands at h; cases h
  | succ fuel' ih =>
    rcases ih with ⟨ihStream, ihCands⟩
    constructor
    · intro m adj forb s rest f hs hchk
      cases s with
      | nil => unfold checkStream at hchk; cases hchk
      | cons u tail =>
        unfold checkStream at hchk; dsimp only at hchk
        cases hcond : (Nat.blt u m && Nat.blt (getRow adj u).length (minDeg u))
        · rw [hcond] at hchk; simp at hchk
        · rw [hcond] at hchk
          simp only [Bool.and_eq_true, Nat.blt_eq] at hcond
          rcases hcond with ⟨hu, hlt⟩
          have hdeg_u := minDeg_le_deg hdegr hdeg3 hs hu
          obtain ⟨w, hGw, hw_new⟩ := exists_new_neighbor hs hu (by omega)
          apply ihCands m u adj forb (candsOf m u adj forb) tail rest f w hs hu hGw candsOf_props _ hchk
          by_cases hex : ∃ v, v < m ∧ f v = w
          · left
            rcases hex with ⟨v, hv, rfl⟩
            have hnmem : v ∉ getRow adj u := fun h => hw_new v h rfl
            refine ⟨v, mem_candsOf hv ?_ ?_ ?_ ?_, rfl⟩
            · intro hvu; subst hvu; exact G.loopless.irrefl (f v) hGw
            · cases ha : isAdj adj u v
              · rfl
              · rw [isAdj, memNat_iff] at ha; exact (hnmem ha).elim
            · cases hf : isAdj forb u v
              · rfl
              · rw [isAdj, memNat_iff] at hf; exact (hs.hforb u v hu hv hf hGw).elim
            · exact edgeAllowed_of_adj hdegr hno44 hr3 hs hu hv hnmem hGw
          · right; intro i hi hfi; exact hex ⟨i, hi, hfi⟩
    · intro m u adj forb cs s rest f w hs hu hGw hprops hcase hchk
      cases cs with
      | nil =>
        unfold checkCands at hchk; dsimp only at hchk
        have hfresh : ∀ i, i < m → f i ≠ w := by
          rcases hcase with ⟨v, hv, _⟩ | hf; simp at hv; exact hf
        have hmN : m < N := exists_fresh_lt_N hcard hs.hm hs.hinj hfresh
        have hblt : Nat.blt m N = true := by simp [Nat.blt_eq, hmN]
        rw [hblt] at hchk
        exact ihStream (m + 1) (addEdge (appendEmpty adj) u m) (appendEmpty forb) s rest
          (fun i => if i = m then w else f i)
          (validState_addFresh hs hmN hu hfresh hGw) hchk
      | cons v vs =>
        have hv_prop := hprops v List.mem_cons_self
        have hvs_prop : ∀ x ∈ vs, x < m ∧ x ≠ u ∧ isAdj adj u x = false :=
          fun x hx => hprops x (List.mem_cons_of_mem _ hx)
        rcases hv_prop with ⟨hv, hvu, hna⟩
        have hnmem : v ∉ getRow adj u := by
          intro h; rw [← memNat_iff] at h; rw [isAdj] at hna; rw [h] at hna; exact Bool.noConfusion hna
        unfold checkCands at hchk; dsimp only at hchk
        cases s with
        | nil => cases hchk
        | cons op r0 =>
          cases op with
          | zero =>
            cases r0 with
            | nil => simp at hchk
            | cons a r1 =>
              cases r1 with
              | nil => simp at hchk
              | cons b r' =>
                change (match checkC4 m adj u v a b with | false => none | true => checkCands N fuel' m u adj (addEdge forb u v) vs r') = some rest at hchk
                cases hc4 : checkC4 m adj u v a b
                · rw [hc4] at hchk; simp at hchk
                · rw [hc4] at hchk
                  by_cases huv : G.Adj (f u) (f v)
                  · exact checkC4_sound hs hno hu hv huv hc4
                  · have hcase' : (∃ x ∈ vs, f x = w) ∨ (∀ i, i < m → f i ≠ w) := by
                      rcases hcase with ⟨x, hx, hfx⟩ | hf
                      · rcases List.mem_cons.mp hx with rfl | hx'
                        · subst hfx; exact (huv hGw).elim
                        · exact Or.inl ⟨x, hx', hfx⟩
                      · exact Or.inr hf
                    exact ihCands m u adj (addEdge forb u v) vs r' rest f w
                      (validState_addForb hs hu hv huv) hu hGw hvs_prop hcase' hchk
          | succ op1 =>
            cases op1 with
            | zero =>
              cases r0 with
              | nil => simp at hchk
              | cons a1 r1 =>
                cases r1 with
                | nil => simp at hchk
                | cons a2 r2 =>
                  cases r2 with
                  | nil => simp at hchk
                  | cons a3 r3 =>
                    cases r3 with
                    | nil => simp at hchk
                    | cons a4 r4 =>
                      cases r4 with
                      | nil => simp at hchk
                      | cons a5 r5 =>
                        cases r5 with
                        | nil => simp at hchk
                        | cons a6 r' =>
                          change (match checkC8 m adj u v a1 a2 a3 a4 a5 a6 with | false => none | true => checkCands N fuel' m u adj (addEdge forb u v) vs r') = some rest at hchk
                          cases hc8 : checkC8 m adj u v a1 a2 a3 a4 a5 a6
                          · rw [hc8] at hchk; simp at hchk
                          · rw [hc8] at hchk
                            by_cases huv : G.Adj (f u) (f v)
                            · exact checkC8_sound hs hno hu hv huv hc8
                            · have hcase' : (∃ x ∈ vs, f x = w) ∨ (∀ i, i < m → f i ≠ w) := by
                                rcases hcase with ⟨x, hx, hfx⟩ | hf
                                · rcases List.mem_cons.mp hx with rfl | hx'
                                  · subst hfx; exact (huv hGw).elim
                                  · exact Or.inl ⟨x, hx', hfx⟩
                                · exact Or.inr hf
                              exact ihCands m u adj (addEdge forb u v) vs r' rest f w
                                (validState_addForb hs hu hv huv) hu hGw hvs_prop hcase' hchk
            | succ op2 =>
              cases op2 with
              | zero =>
                change (match checkStream N fuel' m (addEdge adj u v) forb r0 with | none => none | some r'' => checkCands N fuel' m u adj (addEdge forb u v) vs r'') = some rest at hchk
                cases hsub : checkStream N fuel' m (addEdge adj u v) forb r0 with
                | none => rw [hsub] at hchk; simp at hchk
                | some r'' =>
                  rw [hsub] at hchk
                  by_cases huv : G.Adj (f u) (f v)
                  · exact ihStream m (addEdge adj u v) forb r0 r'' f
                      (validState_addEdge hs hu hv hvu.symm hnmem huv) hsub
                  · have hcase' : (∃ x ∈ vs, f x = w) ∨ (∀ i, i < m → f i ≠ w) := by
                      rcases hcase with ⟨x, hx, hfx⟩ | hf
                      · rcases List.mem_cons.mp hx with rfl | hx'
                        · subst hfx; exact (huv hGw).elim
                        · exact Or.inl ⟨x, hx', hfx⟩
                      · exact Or.inr hf
                    exact ihCands m u adj (addEdge forb u v) vs r'' rest f w
                      (validState_addForb hs hu hv huv) hu hGw hvs_prop hcase' hchk
              | succ _ => cases hchk

inductive StepProof {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (r : V) (N : Nat) (f : Nat → V) (m u : Nat) (adj : List (List Nat)) :
    List (List Nat) → List Nat → Prop where
  | nil {forb} (hfresh : ∀ (w : V) (_hmN : m < N),
      ValidState G r N (fun i => if i = m then w else f i) (m + 1)
        (addEdge (appendEmpty adj) u m) (appendEmpty forb) → False) :
      StepProof G r N f m u adj forb []
  | c4 {forb v vs} (a b : Nat) (hc : checkC4 m adj u v a b = true)
      (hrest : StepProof G r N f m u adj (addEdge forb u v) vs) :
      StepProof G r N f m u adj forb (v :: vs)
  | c8 {forb v vs} (a1 a2 a3 a4 a5 a6 : Nat) (hc : checkC8 m adj u v a1 a2 a3 a4 a5 a6 = true)
      (hrest : StepProof G r N f m u adj (addEdge forb u v) vs) :
      StepProof G r N f m u adj forb (v :: vs)
  | sub {forb v vs}
      (hsub : ValidState G r N f m (addEdge adj u v) forb → False)
      (hrest : StepProof G r N f m u adj (addEdge forb u v) vs) :
      StepProof G r N f m u adj forb (v :: vs)

lemma sound_stepProof {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {r : V} {N m u : Nat} {adj : List (List Nat)} {f : Nat → V} {w : V}
    (hcard : Fintype.card V = N)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {forb : List (List Nat)} {cs : List Nat}
    (hp : StepProof G r N f m u adj forb cs)
    (hs : ValidState G r N f m adj forb)
    (hu : u < m) (hGw : G.Adj (f u) w)
    (hprops : ∀ x ∈ cs, x < m ∧ x ≠ u ∧ isAdj adj u x = false)
    (hcase : (∃ v ∈ cs, f v = w) ∨ (∀ i, i < m → f i ≠ w)) : False := by
  induction hp with
  | nil hfresh =>
    have hf : ∀ i, i < m → f i ≠ w := by
      rcases hcase with ⟨v, hv, _⟩ | h; simp at hv; exact h
    have hmN : m < N := exists_fresh_lt_N hcard hs.hm hs.hinj hf
    exact hfresh w hmN (validState_addFresh hs hmN hu hf hGw)
  | @c4 forb v vs a b hc hrest ih =>
    rcases hprops v List.mem_cons_self with ⟨hv, hvu, hna⟩
    by_cases huv : G.Adj (f u) (f v)
    · exact checkC4_sound hs hno hu hv huv hc
    · have hcase' : (∃ x ∈ vs, f x = w) ∨ (∀ i, i < m → f i ≠ w) := by
        rcases hcase with ⟨x, hx, hfx⟩ | hf
        · rcases List.mem_cons.mp hx with rfl | hx'
          · subst hfx; exact (huv hGw).elim
          · exact Or.inl ⟨x, hx', hfx⟩
        · exact Or.inr hf
      exact ih (validState_addForb hs hu hv huv)
        (fun x hx => hprops x (List.mem_cons_of_mem _ hx)) hcase'
  | @c8 forb v vs a1 a2 a3 a4 a5 a6 hc hrest ih =>
    rcases hprops v List.mem_cons_self with ⟨hv, hvu, hna⟩
    by_cases huv : G.Adj (f u) (f v)
    · exact checkC8_sound hs hno hu hv huv hc
    · have hcase' : (∃ x ∈ vs, f x = w) ∨ (∀ i, i < m → f i ≠ w) := by
        rcases hcase with ⟨x, hx, hfx⟩ | hf
        · rcases List.mem_cons.mp hx with rfl | hx'
          · subst hfx; exact (huv hGw).elim
          · exact Or.inl ⟨x, hx', hfx⟩
        · exact Or.inr hf
      exact ih (validState_addForb hs hu hv huv)
        (fun x hx => hprops x (List.mem_cons_of_mem _ hx)) hcase'
  | @sub forb v vs hsub hrest ih =>
    rcases hprops v List.mem_cons_self with ⟨hv, hvu, hna⟩
    have hnmem : v ∉ getRow adj u := by
      intro h; rw [← memNat_iff] at h; rw [isAdj] at hna; rw [h] at hna; exact Bool.noConfusion hna
    by_cases huv : G.Adj (f u) (f v)
    · exact hsub (validState_addEdge hs hu hv hvu.symm hnmem huv)
    · have hcase' : (∃ x ∈ vs, f x = w) ∨ (∀ i, i < m → f i ≠ w) := by
        rcases hcase with ⟨x, hx, hfx⟩ | hf
        · rcases List.mem_cons.mp hx with rfl | hx'
          · subst hfx; exact (huv hGw).elim
          · exact Or.inl ⟨x, hx', hfx⟩
        · exact Or.inr hf
      exact ih (validState_addForb hs hu hv huv)
        (fun x hx => hprops x (List.mem_cons_of_mem _ hx)) hcase'

lemma sound_branch {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {r : V} {N m u : Nat} {adj forb : List (List Nat)} {f : Nat → V}
    (hcard : Fintype.card V = N) (hdegr : G.degree r = 2)
    (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3)
    (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r N f m adj forb)
    (hu : u < m) (hlt : (getRow adj u).length < minDeg u)
    {cs : List Nat} (hcs : cs = candsOf m u adj forb)
    (hp : StepProof G r N f m u adj forb cs) : False := by
  subst hcs
  have hdeg_u := minDeg_le_deg hdegr hdeg3 hs hu
  obtain ⟨w, hGw, hw_new⟩ := exists_new_neighbor hs hu (by omega)
  apply sound_stepProof hcard hno hp hs hu hGw candsOf_props
  by_cases hex : ∃ v, v < m ∧ f v = w
  · left
    rcases hex with ⟨v, hv, rfl⟩
    have hnmem : v ∉ getRow adj u := fun h => hw_new v h rfl
    refine ⟨v, mem_candsOf hv ?_ ?_ ?_ ?_, rfl⟩
    · intro hvu; subst hvu; exact G.loopless.irrefl (f v) hGw
    · cases ha : isAdj adj u v
      · rfl
      · rw [isAdj, memNat_iff] at ha; exact (hnmem ha).elim
    · cases hf : isAdj forb u v
      · rfl
      · rw [isAdj, memNat_iff] at hf; exact (hs.hforb u v hu hv hf hGw).elim
    · exact edgeAllowed_of_adj hdegr hno44 hr3 hs hu hv hnmem hGw
  · right; intro i hi hfi; exact hex ⟨i, hi, hfi⟩

end Leaf2Cert


namespace Leaf2Cert

private lemma getD_inj_of_nodup {V : Type} {L : List V} (hnd : L.Nodup) (x0 : V) :
    ∀ i j, i < L.length → j < L.length → L.getD i x0 = L.getD j x0 → i = j := by
  intro i j hi hj hij
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hij
  exact (List.Nodup.getElem_inj_iff hnd).mp hij

private lemma init_cases {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {r : V} {N : Nat} (hN : 8 ≤ N)
    (hdegr : G.degree r = 2)
    (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hhas4 : ∃ x, x ≠ r ∧ 4 ≤ G.degree x)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    (∃ f : Nat → V, ValidState G r N f 7
      [[4,3,2,1],[5,0],[0],[0],[0],[6,1],[5]]
      [[5],[],[],[],[],[0],[]]) ∨
    (∃ f : Nat → V, ValidState G r N f 8
      [[4,3,2,1],[0],[0],[0],[0],[7,6],[5],[5]]
      [[5],[],[],[],[],[0],[],[]]) := by
  obtain ⟨x, hxr, hdegx⟩ := hhas4
  have hnxr : ¬ G.Adj x r := fun h => by have := hr3 x h.symm; omega
  have hcardx : 4 ≤ (G.neighborFinset x).card := by rw [card_neighborFinset_eq_degree]; exact hdegx
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcardx
  have hS1 : 0 < S.card := by omega
  obtain ⟨v1, hv1S⟩ := Finset.card_pos.mp hS1
  have hS2 : 0 < (S.erase v1).card := by rw [Finset.card_erase_of_mem hv1S]; omega
  obtain ⟨v2, hv2E⟩ := Finset.card_pos.mp hS2
  have hv21 : v2 ≠ v1 := (Finset.mem_erase.mp hv2E).1
  have hv2S : v2 ∈ S := (Finset.mem_erase.mp hv2E).2
  have hS3 : 0 < ((S.erase v1).erase v2).card := by rw [Finset.card_erase_of_mem hv2E, Finset.card_erase_of_mem hv1S]; omega
  obtain ⟨v3, hv3E⟩ := Finset.card_pos.mp hS3
  have hv32 : v3 ≠ v2 := (Finset.mem_erase.mp hv3E).1
  have hv31 : v3 ≠ v1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv3E).2).1
  have hv3S : v3 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hv3E).2).2
  have hS4 : 0 < (((S.erase v1).erase v2).erase v3).card := by
    rw [Finset.card_erase_of_mem hv3E, Finset.card_erase_of_mem hv2E, Finset.card_erase_of_mem hv1S]; omega
  obtain ⟨v4, hv4E⟩ := Finset.card_pos.mp hS4
  have hv43 : v4 ≠ v3 := (Finset.mem_erase.mp hv4E).1
  have hv42 : v4 ≠ v2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv4E).2).1
  have hv41 : v4 ≠ v1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv4E).2).2).1
  have hv4S : v4 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv4E).2).2).2
  have hx1 : G.Adj x v1 := (mem_neighborFinset G x v1).mp (hSsub hv1S)
  have hx2 : G.Adj x v2 := (mem_neighborFinset G x v2).mp (hSsub hv2S)
  have hx3 : G.Adj x v3 := (mem_neighborFinset G x v3).mp (hSsub hv3S)
  have hx4 : G.Adj x v4 := (mem_neighborFinset G x v4).mp (hSsub hv4S)
  have hcardr : (G.neighborFinset r).card = 2 := by rw [card_neighborFinset_eq_degree]; exact hdegr
  obtain ⟨r1, r2, hr12, hrset⟩ := Finset.card_eq_two.mp hcardr
  have hrr1 : G.Adj r r1 := (mem_neighborFinset G r r1).mp (by rw [hrset]; simp)
  have hrr2 : G.Adj r r2 := (mem_neighborFinset G r r2).mp (by rw [hrset]; simp)
  have hne_xr : ∀ v, G.Adj x v → v ≠ r := fun v hxv hvr => hnxr (hvr ▸ hxv)
  have hne_rx : ∀ u, G.Adj r u → u ≠ x := fun u hru hux => hnxr (hux ▸ hru.symm)
  have mkA : ∀ (a1 a2 a3 a4 u6 : V),
      G.Adj x a1 → G.Adj x a2 → G.Adj x a3 → G.Adj x a4 →
      G.Adj r a1 → G.Adj r u6 →
      a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
      u6 ≠ a1 → u6 ≠ a2 → u6 ≠ a3 → u6 ≠ a4 →
      ∃ f : Nat → V, ValidState G r N f 7
        [[4,3,2,1],[5,0],[0],[0],[0],[6,1],[5]]
        [[5],[],[],[],[],[0],[]] := by
    intro a1 a2 a3 a4 u6 ha1 ha2 ha3 ha4 hra1 hru6 h12 h13 h14 h23 h24 h34 hu1 hu2 hu3 hu4
    let L : List V := [x, a1, a2, a3, a4, r, u6]
    have hnd : L.Nodup := by
      simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨ha1.ne, ha2.ne, ha3.ne, ha4.ne, hxr, (hne_rx u6 hru6).symm⟩,
        ⟨h12, h13, h14, hne_xr a1 ha1, hu1.symm⟩,
        ⟨h23, h24, hne_xr a2 ha2, hu2.symm⟩,
        ⟨h34, hne_xr a3 ha3, hu3.symm⟩,
        ⟨hne_xr a4 ha4, hu4.symm⟩, hru6.ne⟩
    let f : Nat → V := fun i => L.getD i x
    refine ⟨f, by omega, by omega, rfl, hdegx, getD_inj_of_nodup hnd x, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v hu hv; interval_cases u <;> simp [getRow] at hv <;> rcases hv with rfl | rfl | rfl | rfl <;> omega
    · intro u v hu hv; interval_cases u <;> simp [getRow] at hv <;> subst hv <;> omega
    · intro u hu; interval_cases u <;> simp [getRow]
    · intro u v hu hv; interval_cases u <;> interval_cases v <;> simp [getRow]
    · intro u v hu hv hmem
      interval_cases u <;> interval_cases v <;> simp [getRow] at hmem
      all_goals first | exact ha1 | exact ha2 | exact ha3 | exact ha4 | exact ha1.symm | exact ha2.symm | exact ha3.symm | exact ha4.symm | exact hra1 | exact hra1.symm | exact hru6 | exact hru6.symm
    · intro u v hu hv hmem
      interval_cases u <;> interval_cases v <;> simp [getRow] at hmem
      · exact hnxr
      · exact fun h => hnxr h.symm
  have no_both : ∀ (a b : V), G.Adj x a → G.Adj x b → G.Adj r a → G.Adj r b → a ≠ b → False := by
    intro a b hxa hxb hra hrb hab
    refine no_c4_of_no_pow2 hno hxa hra.symm hrb hxb.symm ?_
    simp [List.nodup_cons, hxa.ne, hxr, hxb.ne, hra.ne.symm, hab, hrb.ne]
  let Q : Finset V := {v1, v2, v3, v4}
  have hQ_adj : ∀ v ∈ Q, G.Adj x v := by
    intro v hv; simp only [Q, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  by_cases hr1Q : r1 ∈ Q
  · left
    have hr2Q : r2 ∉ Q := fun h => no_both r1 r2 (hQ_adj r1 hr1Q) (hQ_adj r2 h) hrr1 hrr2 hr12
    simp only [Q, mem_insert, mem_singleton, not_or] at hr1Q hr2Q
    rcases hr2Q with ⟨hr21, hr22, hr23, hr24⟩
    rcases hr1Q with h | h | h | h
    · rw [h] at hrr1; exact mkA v1 v2 v3 v4 r2 hx1 hx2 hx3 hx4 hrr1 hrr2 hv21.symm hv31.symm hv41.symm hv32.symm hv42.symm hv43.symm hr21 hr22 hr23 hr24
    · rw [h] at hrr1; exact mkA v2 v1 v3 v4 r2 hx2 hx1 hx3 hx4 hrr1 hrr2 hv21 hv32.symm hv42.symm hv31.symm hv41.symm hv43.symm hr22 hr21 hr23 hr24
    · rw [h] at hrr1; exact mkA v3 v1 v2 v4 r2 hx3 hx1 hx2 hx4 hrr1 hrr2 hv31 hv32 hv43.symm hv21.symm hv41.symm hv42.symm hr23 hr21 hr22 hr24
    · rw [h] at hrr1; exact mkA v4 v1 v2 v3 r2 hx4 hx1 hx2 hx3 hrr1 hrr2 hv41 hv42 hv43 hv21.symm hv31.symm hv32.symm hr24 hr21 hr22 hr23
  · by_cases hr2Q : r2 ∈ Q
    · left
      simp only [Q, mem_insert, mem_singleton, not_or] at hr1Q hr2Q
      rcases hr1Q with ⟨hr11, hr12', hr13, hr14⟩
      rcases hr2Q with h | h | h | h
      · rw [h] at hrr2; exact mkA v1 v2 v3 v4 r1 hx1 hx2 hx3 hx4 hrr2 hrr1 hv21.symm hv31.symm hv41.symm hv32.symm hv42.symm hv43.symm hr11 hr12' hr13 hr14
      · rw [h] at hrr2; exact mkA v2 v1 v3 v4 r1 hx2 hx1 hx3 hx4 hrr2 hrr1 hv21 hv32.symm hv42.symm hv31.symm hv41.symm hv43.symm hr12' hr11 hr13 hr14
      · rw [h] at hrr2; exact mkA v3 v1 v2 v4 r1 hx3 hx1 hx2 hx4 hrr2 hrr1 hv31 hv32 hv43.symm hv21.symm hv41.symm hv42.symm hr13 hr11 hr12' hr14
      · rw [h] at hrr2; exact mkA v4 v1 v2 v3 r1 hx4 hx1 hx2 hx3 hrr2 hrr1 hv41 hv42 hv43 hv21.symm hv31.symm hv32.symm hr14 hr11 hr12' hr13
    · right
      simp only [Q, mem_insert, mem_singleton, not_or] at hr1Q hr2Q
      rcases hr1Q with ⟨hr11, hr12', hr13, hr14⟩
      rcases hr2Q with ⟨hr21, hr22, hr23, hr24⟩
      let L : List V := [x, v1, v2, v3, v4, r, r1, r2]
      have hndB : L.Nodup := by
        simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hx1.ne, hx2.ne, hx3.ne, hx4.ne, hxr, (hne_rx r1 hrr1).symm, (hne_rx r2 hrr2).symm⟩,
          ⟨hv21.symm, hv31.symm, hv41.symm, hne_xr v1 hx1, Ne.symm hr11, Ne.symm hr21⟩,
          ⟨hv32.symm, hv42.symm, hne_xr v2 hx2, Ne.symm hr12', Ne.symm hr22⟩,
          ⟨hv43.symm, hne_xr v3 hx3, Ne.symm hr13, Ne.symm hr23⟩,
          ⟨hne_xr v4 hx4, Ne.symm hr14, Ne.symm hr24⟩,
          ⟨hrr1.ne, hrr2.ne⟩, hr12⟩
      let f : Nat → V := fun i => L.getD i x
      refine ⟨f, hN, by omega, rfl, hdegx, getD_inj_of_nodup hndB x, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u v hu hv; interval_cases u <;> simp [getRow] at hv <;> rcases hv with rfl | rfl | rfl | rfl <;> omega
      · intro u v hu hv; interval_cases u <;> simp [getRow] at hv <;> subst hv <;> omega
      · intro u hu; interval_cases u <;> simp [getRow]
      · intro u v hu hv; interval_cases u <;> interval_cases v <;> simp [getRow]
      · intro u v hu hv hmem
        interval_cases u <;> interval_cases v <;> simp [getRow] at hmem
        all_goals first | exact hx1 | exact hx2 | exact hx3 | exact hx4 | exact hx1.symm | exact hx2.symm | exact hx3.symm | exact hx4.symm | exact hrr1 | exact hrr1.symm | exact hrr2 | exact hrr2.symm
      · intro u v hu hv hmem
        interval_cases u <;> interval_cases v <;> simp [getRow] at hmem
        · exact hnxr
        · exact fun h => hnxr h.symm

end Leaf2Cert


namespace Leaf2Cert

private def s_13A_0 : List Nat := [
  7,8,0,7,2,1,7,6,5,1,2,0,1,7,6,5,1,2,0,2,8,9,1,8,7,6,5,1,2,1,8,6,5,1,2,0,1,8,6,5,1,2,0,0,8,
  6,9,3,2,3,1,0,1,2,7,8,9,1,0,1,2,7,8,9,4,1,0,1,2,7,8,9,1,0,1,2,7,8,9,0,0,3,1,0,1,2,7,8,9,1,
  0,1,2,7,8,9,3,8,3,2,3,2,4,1,0,1,5,6,7,8,1,0,1,5,6,7,8,11,0,4,3,1,4,0,2,1,5,6,1,4,0,1,5,6,7,
  1,4,0,1,2,7,8,1,4,0,1,2,7,8,11,1,0,1,5,6,7,8,1,0,1,5,6,7,8,11,0,3,4,0,3,0,1,3,4,0,1,2,7,1,3,
  0,2,1,5,6,1,3,0,1,5,6,7,1,3,0,1,2,7,8,1,3,0,1,2,7,8,11,2,3,1,0,1,5,6,7,8,1,0,1,5,6,7,8,4,1,
  0,1,5,6,7,8,1,0,1,5,6,7,8,0,0,3,4,1,0,1,5,6,7,8,1,0,1,5,6,7,8,3,4,2,4,1,0,1,5,6,7,8,1,0,1,
  5,6,7,8,0,0,3,0,0,3,1,0,1,5,6,7,8,1,0,1,5,6,7,8,0,0,3,0,0,3]
private theorem hc_13A_0 : checkStream 13 300 8 [[4,3,2,1],[2,5,0],[7,1,0],[0],[0],[6,1],[7,5],[6,2]] [[7,5],[],[6,4,3],[7,2],[7,2],[0],[2],[4,3,0]] s_13A_0 = some [] := by rfl
private lemma n_13A_0 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[2,5,0],[7,1,0],[0],[0],[6,1],[7,5],[6,2]] [[7,5],[],[6,4,3],[7,2],[7,2],[0],[2],[4,3,0]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_0

private def s_13A_1 : List Nat := [
  3,2,4,0,0,3,1,3,6,5,1,2,7,1,3,6,5,1,2,7,6,0,3,4,1,3,4,0,1,2,7,1,3,4,0,1,2,7,0,3,4,10,0,4,3,
  1,4,3,6,5,1,2,1,4,3,0,1,2,7,1,4,3,0,1,2,7,1,4,0,2,1,5,6,10,2,6,0,5,1,1,5,1,2,7,8,3,1,5,1,2,
  0,4,3,1,5,1,0,3,8,7,6,8,0,3,4,0,3,0,1,3,4,0,1,2,7,1,3,0,2,1,5,6,1,3,0,2,1,5,6,12,0,8,3,0,8,
  3,1,8,3,4,0,1,2,0,8,7,1,8,3,0,1,5,6,1,8,3,0,1,5,6,2,6,0,5,1,1,5,1,2,7,9,3,1,5,1,0,3,9,7,1,
  5,1,2,0,4,3,6,9,0,3,4,0,3,0,1,3,4,0,1,2,7,1,3,0,2,1,5,6,1,3,0,2,1,5,6,12,0,9,3,0,9,3,1,9,3,
  4,0,1,2,0,9,7,1,9,3,0,1,5,6,1,9,3,0,1,5,6,10,0,3,4,0,3,0,1,3,4,0,2,1,5,2,6,0,5,1,1,5,1,2,7,
  10,3,1,5,1,0,3,10,7,1,5,1,0,3,10,7,6,10,1,3,4,0,1,2,7,1,3,4,0,1,2,7,1,3,0,2,1,5,6,1,3,0,2,1,5,
  6,1,3,4,0,1,2,7,1,3,4,0,1,2,7,10,11,0,10,3,0,10,3,1,10,3,0,2,1,5,1,10,3,4,0,1,2,1,10,3,0,1,2,7,1,
  10,3,0,1,2,7,2,11]
private theorem hc_13A_1 : checkStream 13 300 10 [[4,3,2,1],[2,5,0],[7,1,0],[4,0],[3,0],[6,1],[5],[9,8,2],[7],[7]] [[7,5],[],[6,4,3],[7,2],[7,2],[0],[7,2],[6,4,3,0],[],[]] s_13A_1 = some [] := by rfl
private lemma n_13A_1 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[2,5,0],[7,1,0],[4,0],[3,0],[6,1],[5],[9,8,2],[7],[7]] [[7,5],[],[6,4,3],[7,2],[7,2],[0],[7,2],[6,4,3,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_1

private def s_13A_2 : List Nat := [
  3,1,6,5,1,0,2,7,1,6,5,1,0,2,7,4,0,0,3,2,4,0,8,7,0,0,3,6,0,5,1,2,9,0,7,2,1,7,2,0,1,5,6,1,7,
  2,1,5,6,3,1,7,8,6,3,0,4,9,1,5,1,0,4,8,7,2,10,0,6,3,1,3,6,5,1,0,2,1,3,6,5,1,0,4,1,3,6,5,1,2,
  7,1,3,0,2,7,8,4,12,0,10,3,1,10,3,6,5,1,2,1,10,3,0,1,2,7,1,10,3,0,1,2,7,1,10,6,5,1,0,4,1,3,0,2,7,
  8,4,12,0,6,3,1,6,5,1,0,4,8,1,6,3,0,1,2,7,1,6,3,0,1,2,7,0,6,3,1,6,5,1,2,0,4,2,4,0,0,3,6,0,5,
  1,1,5,1,0,4,9,7,2,8,0,7,2,1,7,2,0,1,5,6,1,7,2,1,5,6,3,1,7,9,6,3,0,4,8,2,10,0,6,3,1,3,6,5,1,
  0,2,1,3,6,5,1,2,7,1,3,6,5,1,0,4,1,3,0,2,7,9,4,12,0,10,3,1,10,3,6,5,1,2,1,10,3,0,1,2,7,1,10,3,0,
  1,2,7,1,10,6,5,1,0,4,1,3,0,2,7,9,4,12,0,6,3,1,6,5,1,0,4,9,1,6,3,0,1,2,7,1,6,3,0,1,2,7,0,6,3,
  1,6,5,1,2,0,4,0,0,3,4,10,2,10,0,0,3,0,0,2,1,3,6,5,1,2,7,1,3,6,5,1,2,7,0,0,4,0,0,4,2,10,1,3,6,
  5,1,0,2,1,3,6,5,1,2,7,1,3,6,5,1,2,7,1,3,6,5,1,0,4,1,3,6,5,1,0,4,1,3,6,5,1,0,2,1,3,6,5,1,2,
  7,1,3,6,5,1,2,7,1,3,6,5,1,0,4,1,3,6,5,1,0,4]
private theorem hc_13A_2 : checkStream 13 300 10 [[4,3,2,1],[2,5,0],[7,1,0],[6,0],[0],[6,1],[3,5],[9,8,2],[7],[7]] [[7,5],[],[6,4,3],[4,7,2],[3,7,2],[0],[7,2],[6,4,3,0],[],[]] s_13A_2 = some [] := by rfl
private lemma n_13A_2 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[2,5,0],[7,1,0],[6,0],[0],[6,1],[3,5],[9,8,2],[7],[7]] [[7,5],[],[6,4,3],[4,7,2],[3,7,2],[0],[7,2],[6,4,3,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_2

private def s_13A_3 : List Nat := [
  3,0,8,7,4,2,4,0,0,3,1,6,5,1,0,2,7,0,0,3,6,0,5,1,2,9,0,7,2,1,7,2,0,1,5,6,1,7,8,6,4,0,3,1,7,
  2,1,5,6,4,9,1,5,1,0,3,8,7,1,4,0,2,7,8,3,2,11,0,6,4,1,4,6,5,1,0,2,1,4,6,5,1,0,3,1,4,6,5,1,2,
  7,1,4,0,2,7,8,3,12,0,11,4,1,11,4,6,5,1,2,1,11,4,0,1,2,7,1,11,4,0,1,2,7,1,11,6,5,1,0,3,12,0,6,4,1,
  6,5,1,0,3,8,1,6,4,0,1,2,7,1,6,4,0,1,2,7,1,6,5,1,2,0,3,0,6,4,0,0,3,2,4,0,0,3,6,0,5,1,1,5,1,
  0,4,9,7,1,5,1,0,3,8,7,1,5,1,2,7,8,3,1,5,1,2,7,9,4,6,0,0,3,4,6,0,5,1,2,6,0,8,7,0,8,3,1,8,7,
  2,1,0,4,1,8,7,2,1,0,4,1,5,1,0,3,8,7,1,5,1,2,7,8,3,2,6,0,11,4,2,6]
private theorem hc_13A_3 : checkStream 13 300 10 [[4,3,2,1],[2,5,0],[7,1,0],[8,0],[0],[6,1],[5],[9,8,2],[3,7],[7]] [[7,5],[],[6,4,3],[6,4,7,2],[3,7,2],[0],[3,7,2],[6,4,3,0],[],[]] s_13A_3 = some [] := by rfl
private lemma n_13A_3 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[2,5,0],[7,1,0],[8,0],[0],[6,1],[5],[9,8,2],[3,7],[7]] [[7,5],[],[6,4,3],[6,4,7,2],[3,7,2],[0],[3,7,2],[6,4,3,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_3

private def s_13A_4 : List Nat := [
  3,4,2,4,1,6,5,1,0,2,7,0,0,3,0,0,3,6,0,5,1,1,5,1,0,3,9,7,2,8,0,7,2,1,7,2,0,1,5,6,1,7,9,6,4,
  0,3,1,7,2,1,5,6,4,8,1,4,0,2,7,9,3,2,11,0,6,4,1,4,6,5,1,0,2,1,4,6,5,1,2,7,1,4,6,5,1,0,3,1,4,
  0,2,7,9,3,12,0,11,4,1,11,4,6,5,1,2,1,11,4,0,1,2,7,1,11,4,0,1,2,7,1,11,6,5,1,0,3,12,0,6,4,1,6,5,1,
  0,3,9,1,6,4,0,1,2,7,1,6,4,0,1,2,7,1,6,5,1,2,0,3,0,6,4,2,4,0,0,3,0,0,3,6,0,5,1,1,5,1,0,3,9,
  7,1,5,1,0,4,8,7,1,5,1,2,7,9,3,1,5,1,2,7,8,4,6,0,0,3,0,0,3,4,6,0,5,1,1,5,1,0,3,9,7,2,6,0,9,
  3,1,9,7,2,1,0,4,1,9,7,2,1,0,4,1,5,1,2,7,9,3,2,6,0,11,4,2,6]
private theorem hc_13A_4 : checkStream 13 300 10 [[4,3,2,1],[2,5,0],[7,1,0],[9,0],[0],[6,1],[5],[9,8,2],[7],[3,7]] [[7,5],[],[6,4,3],[8,6,4,7,2],[3,7,2],[0],[3,7,2],[6,4,3,0],[3],[]] s_13A_4 = some [] := by rfl
private lemma n_13A_4 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[2,5,0],[7,1,0],[9,0],[0],[6,1],[5],[9,8,2],[7],[3,7]] [[7,5],[],[6,4,3],[8,6,4,7,2],[3,7,2],[0],[3,7,2],[6,4,3,0],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_4

private def s_13A_5 : List Nat := [
  3,4,2,4,1,6,5,1,0,2,7,1,6,5,1,0,2,7,0,0,3,0,0,3,12,2,12,0,0,4,0,0,2,1,4,6,5,1,2,7,1,4,6,5,1,
  2,7,0,0,3,0,0,3,2,12,1,4,6,5,1,0,2,1,4,6,5,1,2,7,1,4,6,5,1,2,7,1,4,6,5,1,0,3,1,4,6,5,1,0,3,
  1,4,6,5,1,0,2,1,4,6,5,1,2,7,1,4,6,5,1,2,7,1,4,6,5,1,0,3,1,4,6,5,1,0,3,2,4,0,8,7,0,0,3,0,0,
  3,6,0,5,1,2,6,0,8,7,1,8,7,2,1,0,3,1,8,7,2,1,0,3,0,8,4,1,5,1,0,4,8,7,2,6,0,10,3,1,5,1,2,7,8,
  4,2,6,1,5,1,2,7,8,4,1,5,1,2,7,8,4,2,4,0,0,3,0,0,3,6,0,5,1,1,5,1,0,4,9,7,2,6,1,9,7,2,1,0,3,
  1,9,7,2,1,0,3,0,9,4,2,6,0,10,3,1,5,1,2,7,9,4,2,6,1,5,1,2,7,9,4,1,5,1,2,7,9,4,0,0,3,0,0,3,4]
private theorem hc_13A_5 : checkStream 13 300 11 [[4,3,2,1],[2,5,0],[7,1,0],[10,0],[0],[6,1],[5],[9,8,2],[7],[7],[3]] [[7,5],[],[6,4,3],[9,8,6,4,7,2],[3,7,2],[0],[3,7,2],[6,4,3,0],[3],[3],[]] s_13A_5 = some [] := by rfl
private lemma n_13A_5 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[4,3,2,1],[2,5,0],[7,1,0],[10,0],[0],[6,1],[5],[9,8,2],[7],[7],[3]] [[7,5],[],[6,4,3],[9,8,6,4,7,2],[3,7,2],[0],[3,7,2],[6,4,3,0],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_5

private lemma n_13A_6 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[2,5,0],[7,1,0],[0],[0],[6,1],[5],[9,8,2],[7],[7]] [[7,5],[],[6,4,3],[7,2],[7,2],[0],[7,2],[6,4,3,0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,8,9]) rfl (
    StepProof.sub (fun hs' => n_13A_1 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_2 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_3 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_4 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13A_5 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private lemma n_13A_7 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[2,5,0],[7,1,0],[0],[0],[6,1],[5],[8,2],[7]] [[7,5],[],[6,4,3],[7,2],[7,2],[0],[7,2],[6,4,3,0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_13A_6 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_13A_8 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[2,5,0],[7,1,0],[0],[0],[6,1],[5],[2]] [[5],[],[6,4,3],[2],[2],[0],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,3,4,6]) rfl (
    StepProof.c4 2 1 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.sub (fun hs' => n_13A_0 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13A_7 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private lemma n_13A_9 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 7 [[4,3,2,1],[2,5,0],[1,0],[0],[0],[6,1],[5]] [[5],[],[],[],[],[0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,6]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 5 rfl (
    StepProof.nil (fun _ _ hs' => n_13A_8 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    ))

private def s_13A_10 : List Nat := [
  7,8,0,7,3,1,7,6,5,1,3,0,1,7,6,5,1,3,0,2,8,9,1,8,7,6,5,1,3,1,8,6,5,1,3,0,1,8,6,5,1,3,0,0,8,
  6,9,2,2,2,1,0,1,3,7,8,9,1,0,1,3,7,8,9,4,1,0,1,3,7,8,9,1,0,1,3,7,8,9,0,0,2,1,0,1,3,7,8,9,1,
  0,1,3,7,8,9,2,8,2,2,2,2,4,1,0,1,5,6,7,8,1,0,1,5,6,7,8,11,0,4,2,1,4,0,3,1,5,6,1,4,0,1,5,6,7,
  1,4,0,1,3,7,8,1,4,0,1,3,7,8,11,1,0,1,5,6,7,8,1,0,1,5,6,7,8,11,0,2,4,0,2,0,1,2,4,0,1,3,7,1,2,
  0,3,1,5,6,1,2,0,1,5,6,7,1,2,0,1,3,7,8,1,2,0,1,3,7,8,11,2,2,1,0,1,5,6,7,8,1,0,1,5,6,7,8,4,1,
  0,1,5,6,7,8,1,0,1,5,6,7,8,0,0,2,4,1,0,1,5,6,7,8,1,0,1,5,6,7,8,2,4,2,4,1,0,1,5,6,7,8,1,0,1,
  5,6,7,8,0,0,2,0,0,2,1,0,1,5,6,7,8,1,0,1,5,6,7,8,0,0,2,0,0,2]
private theorem hc_13A_10 : checkStream 13 300 8 [[4,3,2,1],[3,5,0],[0],[7,1,0],[0],[6,1],[7,5],[6,3]] [[7,5],[2],[7,3,1],[6,4,2],[7,3],[0],[3],[4,2,0]] s_13A_10 = some [] := by rfl
private lemma n_13A_10 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[3,5,0],[0],[7,1,0],[0],[6,1],[7,5],[6,3]] [[7,5],[2],[7,3,1],[6,4,2],[7,3],[0],[3],[4,2,0]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_10

private def s_13A_11 : List Nat := [
  2,2,4,0,0,2,1,2,6,5,1,3,7,1,2,6,5,1,3,7,6,0,2,4,1,2,4,0,1,3,7,1,2,4,0,1,3,7,0,2,4,10,0,4,2,
  1,4,2,6,5,1,3,1,4,2,0,1,3,7,1,4,2,0,1,3,7,1,4,0,3,1,5,6,10,2,6,0,5,1,1,5,1,3,7,8,2,1,5,1,3,
  0,4,2,1,5,1,0,2,8,7,6,8,0,2,4,0,2,0,1,2,4,0,1,3,7,1,2,0,3,1,5,6,1,2,0,3,1,5,6,12,0,8,2,0,8,
  2,1,8,2,4,0,1,3,0,8,7,1,8,2,0,1,5,6,1,8,2,0,1,5,6,2,6,0,5,1,1,5,1,3,7,9,2,1,5,1,0,2,9,7,1,
  5,1,3,0,4,2,6,9,0,2,4,0,2,0,1,2,4,0,1,3,7,1,2,0,3,1,5,6,1,2,0,3,1,5,6,12,0,9,2,0,9,2,1,9,2,
  4,0,1,3,0,9,7,1,9,2,0,1,5,6,1,9,2,0,1,5,6,10,0,2,4,0,2,0,1,2,4,0,3,1,5,2,6,0,5,1,1,5,1,3,7,
  10,2,1,5,1,0,2,10,7,1,5,1,0,2,10,7,6,10,1,2,4,0,1,3,7,1,2,4,0,1,3,7,1,2,0,3,1,5,6,1,2,0,3,1,5,
  6,1,2,4,0,1,3,7,1,2,4,0,1,3,7,10,11,0,10,2,0,10,2,1,10,2,0,3,1,5,1,10,2,4,0,1,3,1,10,2,0,1,3,7,1,
  10,2,0,1,3,7,2,11]
private theorem hc_13A_11 : checkStream 13 300 10 [[4,3,2,1],[3,5,0],[4,0],[7,1,0],[2,0],[6,1],[5],[9,8,3],[7],[7]] [[7,5],[2],[7,3,1],[6,4,2],[7,3],[0],[7,3],[6,4,2,0],[],[]] s_13A_11 = some [] := by rfl
private lemma n_13A_11 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[3,5,0],[4,0],[7,1,0],[2,0],[6,1],[5],[9,8,3],[7],[7]] [[7,5],[2],[7,3,1],[6,4,2],[7,3],[0],[7,3],[6,4,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_11

private def s_13A_12 : List Nat := [
  2,1,6,5,1,0,3,7,1,6,5,1,0,3,7,4,0,0,2,2,4,0,8,7,0,0,2,6,0,5,1,2,9,0,7,3,1,7,3,0,1,5,6,1,7,
  3,1,5,6,2,1,7,8,6,2,0,4,9,1,5,1,0,4,8,7,2,10,0,6,2,1,2,6,5,1,0,3,1,2,6,5,1,0,4,1,2,6,5,1,3,
  7,1,2,0,3,7,8,4,12,0,10,2,1,10,2,6,5,1,3,1,10,2,0,1,3,7,1,10,2,0,1,3,7,1,10,6,5,1,0,4,1,2,0,3,7,
  8,4,12,0,6,2,1,6,5,1,0,4,8,1,6,2,0,1,3,7,1,6,2,0,1,3,7,0,6,2,1,6,5,1,3,0,4,2,4,0,0,2,6,0,5,
  1,1,5,1,0,4,9,7,2,8,0,7,3,1,7,3,0,1,5,6,1,7,3,1,5,6,2,1,7,9,6,2,0,4,8,2,10,0,6,2,1,2,6,5,1,
  0,3,1,2,6,5,1,3,7,1,2,6,5,1,0,4,1,2,0,3,7,9,4,12,0,10,2,1,10,2,6,5,1,3,1,10,2,0,1,3,7,1,10,2,0,
  1,3,7,1,10,6,5,1,0,4,1,2,0,3,7,9,4,12,0,6,2,1,6,5,1,0,4,9,1,6,2,0,1,3,7,1,6,2,0,1,3,7,0,6,2,
  1,6,5,1,3,0,4,0,0,2,4,10,2,10,0,0,2,0,0,3,1,2,6,5,1,3,7,1,2,6,5,1,3,7,0,0,4,0,0,4,2,10,1,2,6,
  5,1,0,3,1,2,6,5,1,3,7,1,2,6,5,1,3,7,1,2,6,5,1,0,4,1,2,6,5,1,0,4,1,2,6,5,1,0,3,1,2,6,5,1,3,
  7,1,2,6,5,1,3,7,1,2,6,5,1,0,4,1,2,6,5,1,0,4]
private theorem hc_13A_12 : checkStream 13 300 10 [[4,3,2,1],[3,5,0],[6,0],[7,1,0],[0],[6,1],[2,5],[9,8,3],[7],[7]] [[7,5],[2],[4,7,3,1],[6,4,2],[2,7,3],[0],[7,3],[6,4,2,0],[],[]] s_13A_12 = some [] := by rfl
private lemma n_13A_12 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[3,5,0],[6,0],[7,1,0],[0],[6,1],[2,5],[9,8,3],[7],[7]] [[7,5],[2],[4,7,3,1],[6,4,2],[2,7,3],[0],[7,3],[6,4,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_12

private def s_13A_13 : List Nat := [
  2,0,8,7,4,2,4,0,0,2,1,6,5,1,0,3,7,0,0,2,6,0,5,1,2,9,0,7,3,1,7,3,0,1,5,6,1,7,8,6,4,0,2,1,7,
  3,1,5,6,4,9,1,5,1,0,2,8,7,1,4,0,3,7,8,2,2,11,0,6,4,1,4,6,5,1,0,3,1,4,6,5,1,0,2,1,4,6,5,1,3,
  7,1,4,0,3,7,8,2,12,0,11,4,1,11,4,6,5,1,3,1,11,4,0,1,3,7,1,11,4,0,1,3,7,1,11,6,5,1,0,2,12,0,6,4,1,
  6,5,1,0,2,8,1,6,4,0,1,3,7,1,6,4,0,1,3,7,1,6,5,1,3,0,2,0,6,4,0,0,2,2,4,0,0,2,6,0,5,1,1,5,1,
  0,4,9,7,1,5,1,0,2,8,7,1,5,1,3,7,8,2,1,5,1,3,7,9,4,6,0,0,2,4,6,0,5,1,2,6,0,8,7,0,8,2,1,8,7,
  3,1,0,4,1,8,7,3,1,0,4,1,5,1,0,2,8,7,1,5,1,3,7,8,2,2,6,0,11,4,2,6]
private theorem hc_13A_13 : checkStream 13 300 10 [[4,3,2,1],[3,5,0],[8,0],[7,1,0],[0],[6,1],[5],[9,8,3],[2,7],[7]] [[7,5],[2],[6,4,7,3,1],[6,4,2],[2,7,3],[0],[2,7,3],[6,4,2,0],[],[]] s_13A_13 = some [] := by rfl
private lemma n_13A_13 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[3,5,0],[8,0],[7,1,0],[0],[6,1],[5],[9,8,3],[2,7],[7]] [[7,5],[2],[6,4,7,3,1],[6,4,2],[2,7,3],[0],[2,7,3],[6,4,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_13

private def s_13A_14 : List Nat := [
  2,4,2,4,1,6,5,1,0,3,7,0,0,2,0,0,2,6,0,5,1,1,5,1,0,2,9,7,2,8,0,7,3,1,7,3,0,1,5,6,1,7,9,6,4,
  0,2,1,7,3,1,5,6,4,8,1,4,0,3,7,9,2,2,11,0,6,4,1,4,6,5,1,0,3,1,4,6,5,1,3,7,1,4,6,5,1,0,2,1,4,
  0,3,7,9,2,12,0,11,4,1,11,4,6,5,1,3,1,11,4,0,1,3,7,1,11,4,0,1,3,7,1,11,6,5,1,0,2,12,0,6,4,1,6,5,1,
  0,2,9,1,6,4,0,1,3,7,1,6,4,0,1,3,7,1,6,5,1,3,0,2,0,6,4,2,4,0,0,2,0,0,2,6,0,5,1,1,5,1,0,2,9,
  7,1,5,1,0,4,8,7,1,5,1,3,7,9,2,1,5,1,3,7,8,4,6,0,0,2,0,0,2,4,6,0,5,1,1,5,1,0,2,9,7,2,6,0,9,
  2,1,9,7,3,1,0,4,1,9,7,3,1,0,4,1,5,1,3,7,9,2,2,6,0,11,4,2,6]
private theorem hc_13A_14 : checkStream 13 300 10 [[4,3,2,1],[3,5,0],[9,0],[7,1,0],[0],[6,1],[5],[9,8,3],[7],[2,7]] [[7,5],[2],[8,6,4,7,3,1],[6,4,2],[2,7,3],[0],[2,7,3],[6,4,2,0],[2],[]] s_13A_14 = some [] := by rfl
private lemma n_13A_14 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[3,5,0],[9,0],[7,1,0],[0],[6,1],[5],[9,8,3],[7],[2,7]] [[7,5],[2],[8,6,4,7,3,1],[6,4,2],[2,7,3],[0],[2,7,3],[6,4,2,0],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_14

private def s_13A_15 : List Nat := [
  2,4,2,4,1,6,5,1,0,3,7,1,6,5,1,0,3,7,0,0,2,0,0,2,12,2,12,0,0,4,0,0,3,1,4,6,5,1,3,7,1,4,6,5,1,
  3,7,0,0,2,0,0,2,2,12,1,4,6,5,1,0,3,1,4,6,5,1,3,7,1,4,6,5,1,3,7,1,4,6,5,1,0,2,1,4,6,5,1,0,2,
  1,4,6,5,1,0,3,1,4,6,5,1,3,7,1,4,6,5,1,3,7,1,4,6,5,1,0,2,1,4,6,5,1,0,2,2,4,0,8,7,0,0,2,0,0,
  2,6,0,5,1,2,6,0,8,7,1,8,7,3,1,0,2,1,8,7,3,1,0,2,0,8,4,1,5,1,0,4,8,7,2,6,0,10,2,1,5,1,3,7,8,
  4,2,6,1,5,1,3,7,8,4,1,5,1,3,7,8,4,2,4,0,0,2,0,0,2,6,0,5,1,1,5,1,0,4,9,7,2,6,1,9,7,3,1,0,2,
  1,9,7,3,1,0,2,0,9,4,2,6,0,10,2,1,5,1,3,7,9,4,2,6,1,5,1,3,7,9,4,1,5,1,3,7,9,4,0,0,2,0,0,2,4]
private theorem hc_13A_15 : checkStream 13 300 11 [[4,3,2,1],[3,5,0],[10,0],[7,1,0],[0],[6,1],[5],[9,8,3],[7],[7],[2]] [[7,5],[2],[9,8,6,4,7,3,1],[6,4,2],[2,7,3],[0],[2,7,3],[6,4,2,0],[2],[2],[]] s_13A_15 = some [] := by rfl
private lemma n_13A_15 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[4,3,2,1],[3,5,0],[10,0],[7,1,0],[0],[6,1],[5],[9,8,3],[7],[7],[2]] [[7,5],[2],[9,8,6,4,7,3,1],[6,4,2],[2,7,3],[0],[2,7,3],[6,4,2,0],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_15

private lemma n_13A_16 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[3,5,0],[0],[7,1,0],[0],[6,1],[5],[9,8,3],[7],[7]] [[7,5],[2],[7,3,1],[6,4,2],[7,3],[0],[7,3],[6,4,2,0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [4,6,8,9]) rfl (
    StepProof.sub (fun hs' => n_13A_11 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_12 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_13 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_14 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13A_15 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private lemma n_13A_17 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[3,5,0],[0],[7,1,0],[0],[6,1],[5],[8,3],[7]] [[7,5],[2],[7,3,1],[6,4,2],[7,3],[0],[7,3],[6,4,2,0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_13A_16 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_13A_18 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[3,5,0],[0],[7,1,0],[0],[6,1],[5],[3]] [[5],[2],[3,1],[6,4,2],[3],[0],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,2,4,6]) rfl (
    StepProof.c4 3 1 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.sub (fun hs' => n_13A_10 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13A_17 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private lemma n_13A_19 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 7 [[4,3,2,1],[3,5,0],[0],[1,0],[0],[6,1],[5]] [[5],[2],[1],[],[],[0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [2,4,6]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 5 rfl (
    StepProof.nil (fun _ _ hs' => n_13A_18 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    ))

private def s_13A_20 : List Nat := [
  7,8,0,7,4,1,7,6,5,1,4,0,1,7,6,5,1,4,0,2,8,9,1,8,7,6,5,1,4,1,8,6,5,1,4,0,1,8,6,5,1,4,0,0,8,
  6,9,2,2,2,1,0,1,4,7,8,9,1,0,1,4,7,8,9,3,1,0,1,4,7,8,9,1,0,1,4,7,8,9,0,0,2,1,0,1,4,7,8,9,1,
  0,1,4,7,8,9,2,8,2,2,2,2,3,1,0,1,5,6,7,8,1,0,1,5,6,7,8,11,0,3,2,1,3,0,4,1,5,6,1,3,0,1,5,6,7,
  1,3,0,1,4,7,8,1,3,0,1,4,7,8,11,1,0,1,5,6,7,8,1,0,1,5,6,7,8,11,0,2,3,0,2,0,1,2,3,0,1,4,7,1,2,
  0,4,1,5,6,1,2,0,1,5,6,7,1,2,0,1,4,7,8,1,2,0,1,4,7,8,11,2,2,1,0,1,5,6,7,8,1,0,1,5,6,7,8,3,1,
  0,1,5,6,7,8,1,0,1,5,6,7,8,0,0,2,3,1,0,1,5,6,7,8,1,0,1,5,6,7,8,2,3,2,3,1,0,1,5,6,7,8,1,0,1,
  5,6,7,8,0,0,2,0,0,2,1,0,1,5,6,7,8,1,0,1,5,6,7,8,0,0,2,0,0,2]
private theorem hc_13A_20 : checkStream 13 300 8 [[4,3,2,1],[4,5,0],[0],[0],[7,1,0],[6,1],[7,5],[6,4]] [[7,5],[3,2],[7,4,1],[7,4,1],[6,3,2],[0],[4],[3,2,0]] s_13A_20 = some [] := by rfl
private lemma n_13A_20 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[4,5,0],[0],[0],[7,1,0],[6,1],[7,5],[6,4]] [[7,5],[3,2],[7,4,1],[7,4,1],[6,3,2],[0],[4],[3,2,0]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_20

private def s_13A_21 : List Nat := [
  2,2,3,0,0,2,1,2,6,5,1,4,7,1,2,6,5,1,4,7,6,0,2,3,1,2,3,0,1,4,7,1,2,3,0,1,4,7,0,2,3,10,0,3,2,
  1,3,2,6,5,1,4,1,3,2,0,1,4,7,1,3,2,0,1,4,7,1,3,0,4,1,5,6,10,2,6,0,5,1,1,5,1,4,7,8,2,1,5,1,4,
  0,3,2,1,5,1,0,2,8,7,6,8,0,2,3,0,2,0,1,2,3,0,1,4,7,1,2,0,4,1,5,6,1,2,0,4,1,5,6,12,0,8,2,0,8,
  2,1,8,2,3,0,1,4,0,8,7,1,8,2,0,1,5,6,1,8,2,0,1,5,6,2,6,0,5,1,1,5,1,4,7,9,2,1,5,1,0,2,9,7,1,
  5,1,4,0,3,2,6,9,0,2,3,0,2,0,1,2,3,0,1,4,7,1,2,0,4,1,5,6,1,2,0,4,1,5,6,12,0,9,2,0,9,2,1,9,2,
  3,0,1,4,0,9,7,1,9,2,0,1,5,6,1,9,2,0,1,5,6,10,0,2,3,0,2,0,1,2,3,0,4,1,5,2,6,0,5,1,1,5,1,4,7,
  10,2,1,5,1,0,2,10,7,1,5,1,0,2,10,7,6,10,1,2,3,0,1,4,7,1,2,3,0,1,4,7,1,2,0,4,1,5,6,1,2,0,4,1,5,
  6,1,2,3,0,1,4,7,1,2,3,0,1,4,7,10,11,0,10,2,0,10,2,1,10,2,0,4,1,5,1,10,2,3,0,1,4,1,10,2,0,1,4,7,1,
  10,2,0,1,4,7,2,11]
private theorem hc_13A_21 : checkStream 13 300 10 [[4,3,2,1],[4,5,0],[3,0],[2,0],[7,1,0],[6,1],[5],[9,8,4],[7],[7]] [[7,5],[3,2],[7,4,1],[7,4,1],[6,3,2],[0],[7,4],[6,3,2,0],[],[]] s_13A_21 = some [] := by rfl
private lemma n_13A_21 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[4,5,0],[3,0],[2,0],[7,1,0],[6,1],[5],[9,8,4],[7],[7]] [[7,5],[3,2],[7,4,1],[7,4,1],[6,3,2],[0],[7,4],[6,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_21

private def s_13A_22 : List Nat := [
  2,1,6,5,1,0,4,7,1,6,5,1,0,4,7,3,0,0,2,2,3,0,8,7,0,0,2,6,0,5,1,2,9,0,7,4,1,7,4,0,1,5,6,1,7,
  4,1,5,6,2,1,7,8,6,2,0,3,9,1,5,1,0,3,8,7,2,10,0,6,2,1,2,6,5,1,0,4,1,2,6,5,1,0,3,1,2,6,5,1,4,
  7,1,2,0,4,7,8,3,12,0,10,2,1,10,2,6,5,1,4,1,10,2,0,1,4,7,1,10,2,0,1,4,7,1,10,6,5,1,0,3,1,2,0,4,7,
  8,3,12,0,6,2,1,6,5,1,0,3,8,1,6,2,0,1,4,7,1,6,2,0,1,4,7,0,6,2,1,6,5,1,4,0,3,2,3,0,0,2,6,0,5,
  1,1,5,1,0,3,9,7,2,8,0,7,4,1,7,4,0,1,5,6,1,7,4,1,5,6,2,1,7,9,6,2,0,3,8,2,10,0,6,2,1,2,6,5,1,
  0,4,1,2,6,5,1,4,7,1,2,6,5,1,0,3,1,2,0,4,7,9,3,12,0,10,2,1,10,2,6,5,1,4,1,10,2,0,1,4,7,1,10,2,0,
  1,4,7,1,10,6,5,1,0,3,1,2,0,4,7,9,3,12,0,6,2,1,6,5,1,0,3,9,1,6,2,0,1,4,7,1,6,2,0,1,4,7,0,6,2,
  1,6,5,1,4,0,3,0,0,2,3,10,2,10,0,0,2,0,0,4,1,2,6,5,1,4,7,1,2,6,5,1,4,7,0,0,3,0,0,3,2,10,1,2,6,
  5,1,0,4,1,2,6,5,1,4,7,1,2,6,5,1,4,7,1,2,6,5,1,0,3,1,2,6,5,1,0,3,1,2,6,5,1,0,4,1,2,6,5,1,4,
  7,1,2,6,5,1,4,7,1,2,6,5,1,0,3,1,2,6,5,1,0,3]
private theorem hc_13A_22 : checkStream 13 300 10 [[4,3,2,1],[4,5,0],[6,0],[0],[7,1,0],[6,1],[2,5],[9,8,4],[7],[7]] [[7,5],[3,2],[3,7,4,1],[2,7,4,1],[6,3,2],[0],[7,4],[6,3,2,0],[],[]] s_13A_22 = some [] := by rfl
private lemma n_13A_22 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[4,5,0],[6,0],[0],[7,1,0],[6,1],[2,5],[9,8,4],[7],[7]] [[7,5],[3,2],[3,7,4,1],[2,7,4,1],[6,3,2],[0],[7,4],[6,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_22

private def s_13A_23 : List Nat := [
  2,0,8,7,3,2,3,0,0,2,1,6,5,1,0,4,7,0,0,2,6,0,5,1,2,9,0,7,4,1,7,4,0,1,5,6,1,7,8,6,3,0,2,1,7,
  4,1,5,6,3,9,1,5,1,0,2,8,7,1,3,0,4,7,8,2,2,11,0,6,3,1,3,6,5,1,0,4,1,3,6,5,1,0,2,1,3,6,5,1,4,
  7,1,3,0,4,7,8,2,12,0,11,3,1,11,3,6,5,1,4,1,11,3,0,1,4,7,1,11,3,0,1,4,7,1,11,6,5,1,0,2,12,0,6,3,1,
  6,5,1,0,2,8,1,6,3,0,1,4,7,1,6,3,0,1,4,7,1,6,5,1,4,0,2,0,6,3,0,0,2,2,3,0,0,2,6,0,5,1,1,5,1,
  0,3,9,7,1,5,1,0,2,8,7,1,5,1,4,7,8,2,1,5,1,4,7,9,3,6,0,0,2,3,6,0,5,1,2,6,0,8,7,0,8,2,1,8,7,
  4,1,0,3,1,8,7,4,1,0,3,1,5,1,0,2,8,7,1,5,1,4,7,8,2,2,6,0,11,3,2,6]
private theorem hc_13A_23 : checkStream 13 300 10 [[4,3,2,1],[4,5,0],[8,0],[0],[7,1,0],[6,1],[5],[9,8,4],[2,7],[7]] [[7,5],[3,2],[6,3,7,4,1],[2,7,4,1],[6,3,2],[0],[2,7,4],[6,3,2,0],[],[]] s_13A_23 = some [] := by rfl
private lemma n_13A_23 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[4,5,0],[8,0],[0],[7,1,0],[6,1],[5],[9,8,4],[2,7],[7]] [[7,5],[3,2],[6,3,7,4,1],[2,7,4,1],[6,3,2],[0],[2,7,4],[6,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_23

private def s_13A_24 : List Nat := [
  2,3,2,3,1,6,5,1,0,4,7,0,0,2,0,0,2,6,0,5,1,1,5,1,0,2,9,7,2,8,0,7,4,1,7,4,0,1,5,6,1,7,9,6,3,
  0,2,1,7,4,1,5,6,3,8,1,3,0,4,7,9,2,2,11,0,6,3,1,3,6,5,1,0,4,1,3,6,5,1,4,7,1,3,6,5,1,0,2,1,3,
  0,4,7,9,2,12,0,11,3,1,11,3,6,5,1,4,1,11,3,0,1,4,7,1,11,3,0,1,4,7,1,11,6,5,1,0,2,12,0,6,3,1,6,5,1,
  0,2,9,1,6,3,0,1,4,7,1,6,3,0,1,4,7,1,6,5,1,4,0,2,0,6,3,2,3,0,0,2,0,0,2,6,0,5,1,1,5,1,0,2,9,
  7,1,5,1,0,3,8,7,1,5,1,4,7,9,2,1,5,1,4,7,8,3,6,0,0,2,0,0,2,3,6,0,5,1,1,5,1,0,2,9,7,2,6,0,9,
  2,1,9,7,4,1,0,3,1,9,7,4,1,0,3,1,5,1,4,7,9,2,2,6,0,11,3,2,6]
private theorem hc_13A_24 : checkStream 13 300 10 [[4,3,2,1],[4,5,0],[9,0],[0],[7,1,0],[6,1],[5],[9,8,4],[7],[2,7]] [[7,5],[3,2],[8,6,3,7,4,1],[2,7,4,1],[6,3,2],[0],[2,7,4],[6,3,2,0],[2],[]] s_13A_24 = some [] := by rfl
private lemma n_13A_24 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[4,5,0],[9,0],[0],[7,1,0],[6,1],[5],[9,8,4],[7],[2,7]] [[7,5],[3,2],[8,6,3,7,4,1],[2,7,4,1],[6,3,2],[0],[2,7,4],[6,3,2,0],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_24

private def s_13A_25 : List Nat := [
  2,3,2,3,1,6,5,1,0,4,7,1,6,5,1,0,4,7,0,0,2,0,0,2,12,2,12,0,0,3,0,0,4,1,3,6,5,1,4,7,1,3,6,5,1,
  4,7,0,0,2,0,0,2,2,12,1,3,6,5,1,0,4,1,3,6,5,1,4,7,1,3,6,5,1,4,7,1,3,6,5,1,0,2,1,3,6,5,1,0,2,
  1,3,6,5,1,0,4,1,3,6,5,1,4,7,1,3,6,5,1,4,7,1,3,6,5,1,0,2,1,3,6,5,1,0,2,2,3,0,8,7,0,0,2,0,0,
  2,6,0,5,1,2,6,0,8,7,1,8,7,4,1,0,2,1,8,7,4,1,0,2,0,8,3,1,5,1,0,3,8,7,2,6,0,10,2,1,5,1,4,7,8,
  3,2,6,1,5,1,4,7,8,3,1,5,1,4,7,8,3,2,3,0,0,2,0,0,2,6,0,5,1,1,5,1,0,3,9,7,2,6,1,9,7,4,1,0,2,
  1,9,7,4,1,0,2,0,9,3,2,6,0,10,2,1,5,1,4,7,9,3,2,6,1,5,1,4,7,9,3,1,5,1,4,7,9,3,0,0,2,0,0,2,3]
private theorem hc_13A_25 : checkStream 13 300 11 [[4,3,2,1],[4,5,0],[10,0],[0],[7,1,0],[6,1],[5],[9,8,4],[7],[7],[2]] [[7,5],[3,2],[9,8,6,3,7,4,1],[2,7,4,1],[6,3,2],[0],[2,7,4],[6,3,2,0],[2],[2],[]] s_13A_25 = some [] := by rfl
private lemma n_13A_25 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[4,3,2,1],[4,5,0],[10,0],[0],[7,1,0],[6,1],[5],[9,8,4],[7],[7],[2]] [[7,5],[3,2],[9,8,6,3,7,4,1],[2,7,4,1],[6,3,2],[0],[2,7,4],[6,3,2,0],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_25

private lemma n_13A_26 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[4,5,0],[0],[0],[7,1,0],[6,1],[5],[9,8,4],[7],[7]] [[7,5],[3,2],[7,4,1],[7,4,1],[6,3,2],[0],[7,4],[6,3,2,0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,6,8,9]) rfl (
    StepProof.sub (fun hs' => n_13A_21 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_22 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_23 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_24 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13A_25 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private lemma n_13A_27 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[4,5,0],[0],[0],[7,1,0],[6,1],[5],[8,4],[7]] [[7,5],[3,2],[7,4,1],[7,4,1],[6,3,2],[0],[7,4],[6,3,2,0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_13A_26 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_13A_28 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[4,5,0],[0],[0],[7,1,0],[6,1],[5],[4]] [[5],[3,2],[4,1],[4,1],[6,3,2],[0],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,2,3,6]) rfl (
    StepProof.c4 4 1 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.sub (fun hs' => n_13A_20 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13A_27 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private lemma n_13A_29 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 7 [[4,3,2,1],[4,5,0],[0],[0],[1,0],[6,1],[5]] [[5],[3,2],[1],[1],[],[0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [2,3,6]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 5 rfl (
    StepProof.nil (fun _ _ hs' => n_13A_28 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    ))

private def s_13A_30 : List Nat := [
  2,0,3,0,2,3,0,2,0,0,0,2,4,0,0,2,0,0,3,4,7,0,2,3,0,2,3,2,8,0,3,2,1,3,0,1,5,6,7,1,3,0,2,7,9,
  4,8,9,0,7,2,1,7,6,5,1,0,4,1,7,6,1,0,3,8,1,7,6,1,0,3,8,2,8,0,3,2,1,3,0,2,7,10,4,1,3,0,1,5,6,
  7,8,9,1,4,10,7,6,5,1,1,4,0,1,5,6,7,1,4,10,7,2,3,8,1,4,10,7,2,3,8,11,0,7,2,1,7,6,1,0,2,3,1,7,6,
  5,1,0,4,1,7,6,5,1,0,4,11,8,0,2,3,0,2,0,0,2,0,1,2,3,0,1,5,6,8,3,0,2,0,2,7,0,3,2,0,3,0,1,6,1,
  0,3,2,8,1,6,1,0,3,2,8,11,0,7,3,2,4,1,11,7,3,0,2,8,1,11,7,3,0,2,8,11,1,7,6,1,0,3,2,1,7,6,1,0,2,
  8,1,7,6,1,0,2,8,1,7,6,5,1,0,4,1,7,6,1,0,3,2,1,7,6,1,0,2,8,1,7,6,1,0,2,8,11,0,2,8,0,2,8,7,0,
  6,1,2,4,1,7,6,1,0,2,8,1,7,6,1,0,2,8,0,0,3,7,1,6,1,0,3,2,8,1,6,1,0,3,2,8,1,6,5,1,0,2,3,2,12,
  0,7,4,1,4,7,6,1,0,2,1,7,4,0,3,2,8,1,7,4,0,3,2,8,1,4,7,6,1,0,3,1,6,1,0,3,2,8,1,6,1,0,3,2,8,
  1,6,5,1,0,2,3,7]
private theorem hc_13A_30 : checkStream 13 300 8 [[4,3,2,1],[6,5,0],[3,0],[2,0],[0],[6,1],[7,1,5],[6]] [[6,5],[4,3,2],[6,1],[6,1],[6,1],[0],[4,3,2,0],[]] s_13A_30 = some [] := by rfl
private lemma n_13A_30 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[6,5,0],[3,0],[2,0],[0],[6,1],[7,1,5],[6]] [[6,5],[4,3,2],[6,1],[6,1],[6,1],[0],[4,3,2,0],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_30

private def s_13A_31 : List Nat := [
  2,2,3,0,0,2,0,0,2,3,4,0,0,2,0,0,3,0,0,3,7,0,2,4,2,8,0,7,2,1,7,6,5,1,0,3,1,7,6,1,0,2,4,9,1,
  3,8,7,6,5,1,0,3,8,1,3,8,7,2,0,4,0,3,8,9,2,8,1,3,9,7,6,5,1,1,3,0,1,5,6,7,1,3,9,7,2,0,4,8,9,
  0,7,2,1,7,6,1,0,2,4,0,3,8,0,3,8,0,2,4,11,0,7,2,1,7,6,5,1,0,3,1,7,6,5,1,0,3,1,7,6,1,0,2,4,11,
  8,0,2,4,0,2,0,0,2,0,1,2,4,0,1,5,6,8,4,0,2,0,2,7,0,4,2,0,4,0,1,6,1,0,4,2,8,1,6,1,0,4,2,8,11,
  0,7,4,2,3,1,11,7,4,0,2,8,1,11,7,4,0,2,8,11,1,7,6,1,0,4,2,1,7,6,1,0,2,8,1,7,6,1,0,2,8,1,7,6,5,
  1,0,3,1,7,6,1,0,4,2,1,7,6,1,0,2,8,1,7,6,1,0,2,8,11,0,2,8,0,2,8,7,0,6,1,2,3,1,7,6,1,0,2,8,1,
  7,6,1,0,2,8,0,0,4,7,1,6,1,0,4,2,8,1,6,1,0,4,2,8,1,6,5,1,0,2,4,2,12,0,7,3,1,3,7,6,1,0,2,1,7,
  3,0,4,2,8,1,7,3,0,4,2,8,1,3,7,6,1,0,4,1,6,1,0,4,2,8,1,6,1,0,4,2,8,1,6,5,1,0,2,4,7]
private theorem hc_13A_31 : checkStream 13 300 8 [[4,3,2,1],[6,5,0],[4,0],[0],[2,0],[6,1],[7,1,5],[6]] [[6,5],[4,3,2],[3,6,1],[2,6,1],[6,1],[0],[4,3,2,0],[]] s_13A_31 = some [] := by rfl
private lemma n_13A_31 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[6,5,0],[4,0],[0],[2,0],[6,1],[7,1,5],[6]] [[6,5],[4,3,2],[3,6,1],[2,6,1],[6,1],[0],[4,3,2,0],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_31

private def s_13A_32 : List Nat := [
  2,3,2,3,0,0,2,0,0,2,4,0,0,2,0,0,2,0,0,3,9,0,3,4,1,3,4,0,1,5,6,1,3,0,1,6,7,2,0,3,4,9,7,0,6,
  1,2,8,0,7,2,1,2,7,6,1,0,4,1,7,2,0,4,3,9,1,7,2,0,4,3,9,1,6,5,1,0,3,4,1,6,1,0,4,3,9,1,6,1,0,
  4,3,9,0,0,2,0,0,2,3,4,0,0,2,0,0,2,0,0,3,0,0,3,4,8,2,8,0,0,2,0,0,3,0,0,3,0,0,4,0,0,4,2,8,1,
  2,7,6,1,0,3,1,2,7,6,1,0,3,1,2,7,6,1,0,4,1,2,7,6,1,0,4,1,2,7,6,1,0,3,1,2,7,6,1,0,3,1,2,7,6,
  1,0,4,1,2,7,6,1,0,4]
private theorem hc_13A_32 : checkStream 13 300 8 [[4,3,2,1],[6,5,0],[7,0],[0],[0],[6,1],[7,1,5],[2,6]] [[6,5],[4,3,2],[4,3,6,1],[2,6,1],[2,6,1],[0],[4,3,2,0],[]] s_13A_32 = some [] := by rfl
private lemma n_13A_32 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[6,5,0],[7,0],[0],[0],[6,1],[7,1,5],[2,6]] [[6,5],[4,3,2],[4,3,6,1],[2,6,1],[2,6,1],[0],[4,3,2,0],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_32

private def s_13A_33 : List Nat := [
  2,3,2,3,2,4,0,0,3,0,0,2,0,0,2,7,0,3,4,2,8,0,7,3,1,7,6,5,1,0,2,1,7,6,1,0,3,4,9,1,2,8,7,6,5,
  1,0,2,8,1,2,8,7,3,0,4,0,2,8,9,2,8,1,2,9,7,6,5,1,1,2,0,1,5,6,7,1,2,9,7,3,0,4,8,9,0,7,3,1,7,
  6,1,0,3,4,0,2,8,0,2,8,0,3,4,11,0,7,3,1,7,6,5,1,0,2,1,7,6,5,1,0,2,1,7,6,1,0,3,4,11,0,0,2,0,0,
  2,4,2,7,0,4,3,2,8,0,7,4,1,7,6,5,1,0,2,1,7,6,1,0,4,3,9,1,2,8,7,6,5,1,0,2,8,1,2,8,7,4,0,3,0,
  2,8,9,2,8,1,2,9,7,6,5,1,1,2,0,1,5,6,7,1,2,9,7,4,0,3,8,9,0,7,4,1,7,6,1,0,4,3,0,2,8,0,2,8,0,
  4,3,11,0,7,4,1,7,6,5,1,0,2,1,7,6,5,1,0,2,1,7,6,1,0,4,3,11,0,0,2,0,0,2,0,0,3,7,0,6,1,2,7,0,8,
  2,1,6,5,1,0,4,3,1,6,5,1,0,3,4,8,2,12,0,7,8,1,7,6,1,0,8,2,1,7,6,1,0,4,3,1,7,6,1,0,3,4,1,7,6,
  5,1,0,2,1,7,6,1,0,4,3,1,7,6,1,0,3,4,1,2,0,1,5,6,7,2,7,1,6,5,1,0,4,3,1,6,5,1,0,3,4,9,2,12,0,
  7,9,1,7,6,1,0,9,2,1,7,6,1,0,4,3,1,7,6,1,0,3,4,1,7,6,5,1,0,2,1,7,6,1,0,4,3,1,7,6,1,0,3,4,1,
  2,0,1,5,6,7,1,6,5,1,0,4,3,1,6,5,1,0,3,4,7,2,3,0,0,2,0,0,2,4,0,0,3,0,0,2,0,0,2,0,0,3,4,10,2,
  10,0,0,3,0,0,2,0,0,2,0,0,4,0,0,4,2,10,1,3,7,6,1,0,2,1,3,7,6,1,0,2,1,3,7,6,1,0,4,1,3,7,6,1,0,
  4,1,3,7,6,1,0,2,1,3,7,6,1,0,2,1,3,7,6,1,0,4,1,3,7,6,1,0,4,0,0,2,0,0,2,3,4,2,4,0,0,2,0,0,2,
  0,0,3,0,0,3,12,2,12,0,0,4,0,0,2,0,0,2,0,0,3,0,0,3,2,12,1,4,7,6,1,0,2,1,4,7,6,1,0,2,1,4,7,6,1,
  0,3,1,4,7,6,1,0,3,1,4,7,6,1,0,2,1,4,7,6,1,0,2,1,4,7,6,1,0,3,1,4,7,6,1,0,3,0,0,2,0,0,2,0,0,
  3,0,0,3,4]
private theorem hc_13A_33 : checkStream 13 300 9 [[4,3,2,1],[6,5,0],[8,0],[0],[0],[6,1],[7,1,5],[6],[2]] [[6,5],[4,3,2],[7,4,3,6,1],[2,6,1],[2,6,1],[0],[4,3,2,0],[2],[]] s_13A_33 = some [] := by rfl
private lemma n_13A_33 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[6,5,0],[8,0],[0],[0],[6,1],[7,1,5],[6],[2]] [[6,5],[4,3,2],[7,4,3,6,1],[2,6,1],[2,6,1],[0],[4,3,2,0],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_33

private lemma n_13A_34 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[6,5,0],[0],[0],[0],[6,1],[7,1,5],[6]] [[6,5],[4,3,2],[6,1],[6,1],[6,1],[0],[4,3,2,0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,7]) rfl (
    StepProof.sub (fun hs' => n_13A_30 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_31 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_32 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13A_33 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    ))

private lemma n_13A_35 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 7 [[4,3,2,1],[6,5,0],[0],[0],[0],[6,1],[1,5]] [[5],[4,3,2],[1],[1],[1],[0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 6) (by omega) (by decide) (cs := [0,2,3,4]) rfl (
    StepProof.c4 5 1 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.nil (fun _ _ hs' => n_13A_34 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_13A_36 : List Nat := [
  8,9,0,8,7,1,8,6,5,1,7,0,1,8,6,5,1,7,0,1,8,6,5,1,7,0,2,9,10,1,9,8,6,5,1,7,1,9,6,5,1,7,0,1,9,
  6,5,1,7,0,1,9,6,5,1,7,0,0,9,6,10,2,2,2,0,3,0,1,0,1,5,6,9,10,1,0,1,5,6,9,10,2,2,1,0,1,5,6,9,10,
  1,0,1,5,6,9,10,1,0,1,5,6,9,10,1,0,1,5,6,9,10,9,10,1,9,8,6,5,1,7,1,9,8,6,5,1,0,1,9,8,6,5,1,0,1,
  9,8,6,5,1,0,0,9,8,2,10,0,8,9,11,1,9,8,6,5,1,7,1,9,8,6,5,1,0,1,9,8,6,5,1,0,1,9,8,6,5,1,0,0,9,
  8,0,9,10,0,9,10,2,10,11,1,9,8,6,5,1,7,1,9,8,6,5,1,0,1,9,8,6,5,1,0,1,9,8,6,5,1,0,0,9,8,0,10,9,0,
  9,10,10]
private theorem hc_13A_36 : checkStream 13 300 9 [[7,4,3,2,1],[7,5,0],[0],[0],[0],[6,1],[8,5],[8,0,1],[6,7]] [[8,5],[6,4,3,2],[8,7,1],[8,7,1],[8,7,1],[0],[7,1],[6,4,3,2],[4,3,2,0]] s_13A_36 = some [] := by rfl
private lemma n_13A_36 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[7,4,3,2,1],[7,5,0],[0],[0],[0],[6,1],[8,5],[8,0,1],[6,7]] [[8,5],[6,4,3,2],[8,7,1],[8,7,1],[8,7,1],[0],[7,1],[6,4,3,2],[4,3,2,0]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_36

private def s_13A_37 : List Nat := [
  2,0,3,0,2,3,0,2,0,0,0,2,1,2,6,5,1,7,8,1,2,6,5,1,7,8,6,0,2,3,0,2,0,1,2,3,0,1,7,8,1,2,3,0,1,
  7,8,0,2,3,11,0,3,2,0,3,0,1,3,2,6,5,1,7,1,3,2,0,1,7,8,1,3,2,0,1,7,8,1,3,0,7,1,5,6,2,9,0,2,3,
  0,2,0,0,2,0,1,2,3,0,7,1,5,1,2,3,0,1,7,8,3,0,2,0,1,2,9,8,7,1,5,2,10,0,3,2,0,3,0,1,3,2,0,7,1,
  5,0,8,9,11,0,9,2,1,9,8,10,3,2,0,1,9,2,0,7,1,5,1,9,2,3,0,1,7,1,9,2,0,7,8,10,0,2,9,6,0,5,1,2,4,
  1,6,5,1,0,7,8,1,6,5,1,0,2,9,0,0,3,1,5,1,0,2,9,8,1,5,1,0,3,2,9,1,5,1,7,0,2,3,2,10,0,2,3,0,2,
  0,0,2,0,1,2,3,0,7,1,5,1,2,3,0,1,7,8,3,0,2,0,1,2,10,8,7,1,5,2,9,0,3,2,0,3,0,1,3,2,0,7,1,5,0,
  8,10,11,0,10,2,1,10,8,9,3,2,0,1,10,2,0,7,1,5,1,10,2,3,0,1,7,1,10,2,0,7,8,9,0,2,10,6,0,5,1,2,4,1,6,
  5,1,0,7,8,1,6,5,1,0,2,10,0,0,3,1,5,1,0,2,10,8,1,5,1,0,3,2,10,1,5,1,7,0,2,3,11,0,2,3,0,2,0,0,2,
  0,1,2,3,0,7,1,5,2,11,1,2,3,0,1,7,8,1,2,3,0,1,7,8,6,0,5,1,1,5,1,7,8,11,2,2,4,0,0,2,1,6,5,1,0,
  7,8,1,6,5,1,0,7,8,1,6,5,1,0,2,11,1,5,1,0,2,11,8,1,5,1,0,2,11,8,1,5,1,0,3,2,11,1,2,3,0,1,7,8,1,
  2,3,0,1,7,8,11]
private theorem hc_13A_37 : checkStream 13 300 11 [[7,4,3,2,1],[7,5,0],[3,0],[2,0],[0],[6,1],[5],[8,0,1],[10,9,7],[8],[8]] [[8,5],[6,4,3,2],[8,7,1],[8,7,1],[8,7,1],[0],[8,7,1],[6,4,3,2],[6,4,3,2,0],[],[]] s_13A_37 = some [] := by rfl
private lemma n_13A_37 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[7,4,3,2,1],[7,5,0],[3,0],[2,0],[0],[6,1],[5],[8,0,1],[10,9,7],[8],[8]] [[8,5],[6,4,3,2],[8,7,1],[8,7,1],[8,7,1],[0],[8,7,1],[6,4,3,2],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_37

private def s_13A_38 : List Nat := [
  2,2,4,0,2,0,0,0,2,1,2,6,5,1,7,8,1,2,6,5,1,7,8,6,0,2,4,0,2,0,1,2,4,0,1,7,8,1,2,4,0,1,7,8,0,
  2,4,11,0,4,2,0,4,0,1,4,2,6,5,1,7,1,4,2,0,1,7,8,1,4,2,0,1,7,8,1,4,0,7,1,5,6,2,9,0,2,4,0,2,0,
  0,2,0,1,2,4,0,7,1,5,1,2,4,0,1,7,8,4,0,2,0,1,2,9,8,7,1,5,2,10,0,4,2,0,4,0,1,4,2,0,7,1,5,0,8,
  9,11,0,9,2,1,9,8,10,4,2,0,1,9,2,0,7,1,5,1,9,2,4,0,1,7,1,9,2,0,7,8,10,0,2,9,6,0,5,1,2,3,1,6,5,
  1,0,7,8,1,6,5,1,0,2,9,0,0,4,1,5,1,0,2,9,8,1,5,1,0,4,2,9,1,5,1,7,0,2,4,2,10,0,2,4,0,2,0,0,2,
  0,1,2,4,0,7,1,5,1,2,4,0,1,7,8,4,0,2,0,1,2,10,8,7,1,5,2,9,0,4,2,0,4,0,1,4,2,0,7,1,5,0,8,10,11,
  0,10,2,1,10,8,9,4,2,0,1,10,2,0,7,1,5,1,10,2,4,0,1,7,1,10,2,0,7,8,9,0,2,10,6,0,5,1,2,3,1,6,5,1,0,
  7,8,1,6,5,1,0,2,10,0,0,4,1,5,1,0,2,10,8,1,5,1,0,4,2,10,1,5,1,7,0,2,4,11,0,2,4,0,2,0,0,2,0,1,2,
  4,0,7,1,5,2,11,1,2,4,0,1,7,8,1,2,4,0,1,7,8,6,0,5,1,2,3,0,0,2,1,6,5,1,0,7,8,1,6,5,1,0,7,8,1,
  6,5,1,0,2,11,1,5,1,7,8,11,2,1,5,1,0,2,11,8,1,5,1,0,2,11,8,1,5,1,0,4,2,11,1,2,4,0,1,7,8,1,2,4,0,
  1,7,8,11]
private theorem hc_13A_38 : checkStream 13 300 11 [[7,4,3,2,1],[7,5,0],[4,0],[0],[2,0],[6,1],[5],[8,0,1],[10,9,7],[8],[8]] [[8,5],[6,4,3,2],[3,8,7,1],[2,8,7,1],[8,7,1],[0],[8,7,1],[6,4,3,2],[6,4,3,2,0],[],[]] s_13A_38 = some [] := by rfl
private lemma n_13A_38 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[7,4,3,2,1],[7,5,0],[4,0],[0],[2,0],[6,1],[5],[8,0,1],[10,9,7],[8],[8]] [[8,5],[6,4,3,2],[3,8,7,1],[2,8,7,1],[8,7,1],[0],[8,7,1],[6,4,3,2],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_38

private def s_13A_39 : List Nat := [
  2,1,6,5,1,0,7,8,1,6,5,1,0,7,8,11,2,6,0,2,11,0,2,0,0,2,0,1,2,11,0,1,7,8,1,2,11,0,1,7,8,0,2,0,11,
  0,2,0,0,2,0,0,0,7,1,2,6,5,1,7,8,1,2,6,5,1,7,8,0,2,6,0,2,0,0,2,0,2,11,1,2,6,5,1,0,7,1,2,6,5,
  1,7,8,1,2,6,5,1,7,8,12,0,11,2,1,11,2,6,5,1,0,1,11,2,6,5,1,0,1,11,2,6,5,1,7,1,11,2,0,1,7,8,1,11,2,
  0,1,7,8,1,2,6,5,1,0,7,1,2,6,5,1,7,8,1,2,6,5,1,7,8,11]
private theorem hc_13A_39 : checkStream 13 300 11 [[7,4,3,2,1],[7,5,0],[6,0],[0],[0],[6,1],[2,5],[8,0,1],[10,9,7],[8],[8]] [[8,5],[6,4,3,2],[4,3,8,7,1],[2,8,7,1],[2,8,7,1],[0],[8,7,1],[6,4,3,2],[6,4,3,2,0],[],[]] s_13A_39 = some [] := by rfl
private lemma n_13A_39 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[7,4,3,2,1],[7,5,0],[6,0],[0],[0],[6,1],[2,5],[8,0,1],[10,9,7],[8],[8]] [[8,5],[6,4,3,2],[4,3,8,7,1],[2,8,7,1],[2,8,7,1],[0],[8,7,1],[6,4,3,2],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_39

private def s_13A_40 : List Nat := [
  2,0,9,8,3,2,3,2,4,0,0,3,0,0,2,1,3,6,5,1,7,8,0,0,2,6,0,3,4,1,3,4,0,1,7,8,1,3,4,0,1,7,8,1,3,
  0,7,8,9,2,0,3,4,0,0,2,2,4,1,3,10,8,7,1,5,0,0,2,0,0,3,0,0,2,6,0,5,1,1,5,1,0,3,10,8,1,5,1,0,2,
  9,8,1,5,1,7,8,9,2,1,5,1,7,0,3,4,0,0,2,12,0,3,4,0,3,0,1,3,4,0,7,1,5,2,6,0,5,1,1,5,1,7,8,12,3,
  1,5,1,0,3,12,8,1,5,1,0,2,9,8,1,5,1,7,8,9,2,1,3,4,0,1,7,8,1,3,4,0,1,7,8,1,3,0,7,8,9,2,2,3,0,
  0,2,1,6,5,1,0,7,8,0,0,2,4,0,0,3,0,0,2,2,4,0,0,2,0,0,3,0,0,2,0,0,3,0,0,2,2,3,0,0,2,4,2,4,0,
  0,2,0,0,3,0,0,2,0,0,3,0,0,2,0,0,3,0,0,2,0,0,3,0,0,2,3]
private theorem hc_13A_40 : checkStream 13 300 11 [[7,4,3,2,1],[7,5,0],[9,0],[0],[0],[6,1],[5],[8,0,1],[10,9,7],[2,8],[8]] [[8,5],[6,4,3,2],[6,4,3,8,7,1],[2,8,7,1],[2,8,7,1],[0],[2,8,7,1],[6,4,3,2],[6,4,3,2,0],[],[]] s_13A_40 = some [] := by rfl
private lemma n_13A_40 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[7,4,3,2,1],[7,5,0],[9,0],[0],[0],[6,1],[5],[8,0,1],[10,9,7],[2,8],[8]] [[8,5],[6,4,3,2],[6,4,3,8,7,1],[2,8,7,1],[2,8,7,1],[0],[2,8,7,1],[6,4,3,2],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_40

private def s_13A_41 : List Nat := [
  2,3,2,3,2,4,0,0,3,1,3,6,5,1,7,8,0,0,2,0,0,2,6,0,3,4,1,3,4,0,1,7,8,1,3,4,0,1,7,8,1,3,0,7,8,
  10,2,0,3,4,2,4,1,3,9,8,7,1,5,0,0,3,0,0,2,0,0,2,6,0,5,1,1,5,1,0,2,10,8,1,5,1,0,3,9,8,1,5,1,7,
  8,10,2,1,5,1,7,0,3,4,0,0,2,0,0,2,12,0,3,4,0,3,0,1,3,4,0,7,1,5,2,6,0,5,1,1,5,1,7,8,12,3,1,5,1,
  0,2,10,8,1,5,1,0,3,12,8,1,5,1,7,8,10,2,1,3,4,0,1,7,8,1,3,4,0,1,7,8,1,3,0,7,8,10,2,2,3,1,6,5,1,
  0,7,8,0,0,2,0,0,2,4,0,0,3,2,4,0,0,2,0,0,2,0,0,3,0,0,2,0,0,2,0,0,3,2,3,0,0,2,0,0,2,4,2,4,0,
  0,3,0,0,2,0,0,2,0,0,3,0,0,3,0,0,2,0,0,2,0,0,3,0,0,2,0,0,2,3]
private theorem hc_13A_41 : checkStream 13 300 11 [[7,4,3,2,1],[7,5,0],[10,0],[0],[0],[6,1],[5],[8,0,1],[10,9,7],[8],[2,8]] [[8,5],[6,4,3,2],[9,6,4,3,8,7,1],[2,8,7,1],[2,8,7,1],[0],[2,8,7,1],[6,4,3,2],[6,4,3,2,0],[2],[]] s_13A_41 = some [] := by rfl
private lemma n_13A_41 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[7,4,3,2,1],[7,5,0],[10,0],[0],[0],[6,1],[5],[8,0,1],[10,9,7],[8],[2,8]] [[8,5],[6,4,3,2],[9,6,4,3,8,7,1],[2,8,7,1],[2,8,7,1],[0],[2,8,7,1],[6,4,3,2],[6,4,3,2,0],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_41

private def s_13A_42 : List Nat := [
  2,3,2,3,2,4,0,0,3,1,3,6,5,1,7,8,1,3,6,5,1,7,8,0,0,2,0,0,2,2,4,1,3,9,8,7,1,5,0,0,3,2,9,0,3,
  4,1,3,4,0,7,1,5,0,3,4,1,8,10,4,3,0,2,1,8,10,4,3,0,2,0,0,2,0,0,2,2,4,1,3,10,8,7,1,5,2,9,0,4,3,
  1,4,3,0,7,1,5,0,4,3,1,8,10,3,4,0,2,1,8,10,3,4,0,2,0,0,3,0,0,2,0,0,2,0,0,2,0,0,2,2,3,1,6,5,1,
  0,7,8,1,6,5,1,0,7,8,0,0,2,0,0,2,2,3,0,9,8,0,0,2,0,0,2,2,3,0,0,2,0,0,2,0,0,2,0,0,2]
private theorem hc_13A_42 : checkStream 13 300 12 [[7,4,3,2,1],[7,5,0],[11,0],[0],[0],[6,1],[5],[8,0,1],[10,9,7],[8],[8],[2]] [[8,5],[6,4,3,2],[10,9,6,4,3,8,7,1],[2,8,7,1],[2,8,7,1],[0],[2,8,7,1],[6,4,3,2],[6,4,3,2,0],[2],[2],[]] s_13A_42 = some [] := by rfl
private lemma n_13A_42 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 12 [[7,4,3,2,1],[7,5,0],[11,0],[0],[0],[6,1],[5],[8,0,1],[10,9,7],[8],[8],[2]] [[8,5],[6,4,3,2],[10,9,6,4,3,8,7,1],[2,8,7,1],[2,8,7,1],[0],[2,8,7,1],[6,4,3,2],[6,4,3,2,0],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_42

private lemma n_13A_43 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[7,4,3,2,1],[7,5,0],[0],[0],[0],[6,1],[5],[8,0,1],[10,9,7],[8],[8]] [[8,5],[6,4,3,2],[8,7,1],[8,7,1],[8,7,1],[0],[8,7,1],[6,4,3,2],[6,4,3,2,0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,6,9,10]) rfl (
    StepProof.sub (fun hs' => n_13A_37 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_38 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_39 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_40 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_41 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13A_42 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_13A_44 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[7,4,3,2,1],[7,5,0],[0],[0],[0],[6,1],[5],[8,0,1],[9,7],[8]] [[8,5],[6,4,3,2],[8,7,1],[8,7,1],[8,7,1],[0],[8,7,1],[6,4,3,2],[6,4,3,2,0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_13A_43 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_13A_45 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[7,4,3,2,1],[7,5,0],[0],[0],[0],[6,1],[5],[8,0,1],[7]] [[5],[6,4,3,2],[7,1],[7,1],[7,1],[0],[7,1],[6,4,3,2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,2,3,4,6]) rfl (
    StepProof.c4 7 1 rfl (
    StepProof.c4 7 0 rfl (
    StepProof.c4 7 0 rfl (
    StepProof.c4 7 0 rfl (
    StepProof.sub (fun hs' => n_13A_36 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13A_44 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_13A_46 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[7,4,3,2,1],[7,5,0],[0],[0],[0],[6,1],[5],[0,1]] [[5],[6,4,3,2],[1],[1],[1],[0],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [2,3,4,6]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 5 rfl (
    StepProof.nil (fun _ _ hs' => n_13A_45 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_13A_47 : List Nat := [
  3,0,2,0,0,0,2,1,0,2,6,5,1,7,1,0,2,6,5,1,7,4,0,0,2,1,0,2,6,5,1,7,1,0,2,6,5,1,7,0,0,3,4,10,0,
  3,2,0,3,2,1,3,0,2,6,5,1,1,3,2,6,5,1,7,1,3,2,6,5,1,7,2,10,0,11,4,2,10]
private theorem hc_13A_47 : checkStream 13 300 10 [[4,3,2,1],[7,5,0],[6,3,0],[2,0],[0],[6,1],[2,5],[9,8,1],[7],[7]] [[7,5],[6,4,3,2],[4,7,1],[7,1],[2,7,1],[0],[7,1],[6,4,3,2,0],[],[]] s_13A_47 = some [] := by rfl
private lemma n_13A_47 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[7,5,0],[6,3,0],[2,0],[0],[6,1],[2,5],[9,8,1],[7],[7]] [[7,5],[6,4,3,2],[4,7,1],[7,1],[2,7,1],[0],[7,1],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_47

private def s_13A_48 : List Nat := [
  3,0,2,0,1,0,2,8,7,1,5,0,0,2,2,4,1,0,2,8,7,1,5,0,0,2,0,0,3,4,8,0,2,3,1,2,3,9,7,1,5,0,2,3,1,
  7,9,3,2,0,4,1,7,9,3,2,0,4,9,0,3,2,1,3,2,8,7,1,5,1,7,8,2,3,0,4,1,7,8,2,3,0,4,0,7,8,4,1,0,2,
  8,7,1,5,0,0,2,2,4,0,0,3,6,0,5,1,1,5,1,0,4,9,7,1,5,1,0,2,8,7,1,5,1,7,8,2,3,2,6,8,0,2,3,1,7,
  1,5,6,11,4,0,2,3,1,2,0,1,7,9,4,1,2,3,0,1,5,6,6,0,0,3,4,9,0,7,1,1,7,8,2,0,1,5,2,9,1,8,7,1,0,
  2,3,1,7,8,2,3,0,4,1,7,8,2,3,0,4,2,9,1,7,8,2,3,0,4,1,7,8,2,3,0,4,1,7,8,2,3,0,4,1,7,8,2,3,0,
  4]
private theorem hc_13A_48 : checkStream 13 300 10 [[4,3,2,1],[7,5,0],[8,3,0],[2,0],[0],[6,1],[5],[9,8,1],[2,7],[7]] [[7,5],[6,4,3,2],[6,4,7,1],[7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[],[]] s_13A_48 = some [] := by rfl
private lemma n_13A_48 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[7,5,0],[8,3,0],[2,0],[0],[6,1],[5],[9,8,1],[2,7],[7]] [[7,5],[6,4,3,2],[6,4,7,1],[7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_48

private def s_13A_49 : List Nat := [
  3,0,2,0,1,0,2,9,7,1,5,2,4,1,0,2,9,7,1,5,0,0,3,0,0,2,4,8,0,3,2,1,3,2,9,7,1,5,0,3,2,1,7,9,2,
  3,0,4,1,7,9,2,3,0,4,9,0,2,3,1,2,3,8,7,1,5,1,7,8,3,2,0,4,1,7,8,3,2,0,4,0,7,8,0,0,2,4,1,0,2,
  9,7,1,5,2,4,0,0,2,0,0,3,6,0,5,1,1,5,1,0,2,9,7,1,5,1,0,4,8,7,1,5,1,7,9,2,3,2,6,9,0,2,3,1,7,
  1,5,6,11,4,0,2,3,1,2,0,1,7,8,4,1,2,3,0,1,5,6,6,0,0,2,0,0,3,4,8,0,7,1,1,7,9,2,0,1,5,2,8,1,9,
  7,1,0,2,3,1,7,9,2,3,0,4,1,7,9,2,3,0,4,2,8,1,7,9,2,3,0,4,1,7,9,2,3,0,4,1,7,9,2,3,0,4,1,7,9,
  2,3,0,4]
private theorem hc_13A_49 : checkStream 13 300 10 [[4,3,2,1],[7,5,0],[9,3,0],[2,0],[0],[6,1],[5],[9,8,1],[7],[2,7]] [[7,5],[6,4,3,2],[8,6,4,7,1],[7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[]] s_13A_49 = some [] := by rfl
private lemma n_13A_49 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[7,5,0],[9,3,0],[2,0],[0],[6,1],[5],[9,8,1],[7],[2,7]] [[7,5],[6,4,3,2],[8,6,4,7,1],[7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_49

private def s_13A_50 : List Nat := [
  3,0,2,0,2,4,0,0,3,1,0,3,6,5,1,7,1,0,3,6,5,1,7,0,0,2,4,10,0,2,3,0,2,3,1,2,0,3,6,5,1,1,2,3,6,
  5,1,7,1,2,3,6,5,1,7,2,10,0,11,4,2,10,2,4,1,0,3,8,7,1,5,0,0,3,2,4,0,0,2,6,0,5,1,1,5,1,0,4,9,7,
  1,5,1,0,3,8,7,1,5,1,7,8,3,2,2,6,8,0,3,2,1,7,1,5,6,11,4,0,3,2,1,3,0,1,7,9,4,1,3,2,0,1,5,6,6,
  0,0,2,4,9,0,7,1,1,7,8,3,0,1,5,2,9,1,8,7,1,0,3,2,1,7,8,3,2,0,4,1,7,8,3,2,0,4,2,9,1,7,8,3,2,
  0,4,1,7,8,3,2,0,4,1,7,8,3,2,0,4,1,7,8,3,2,0,4,2,4,1,0,3,9,7,1,5,2,4,0,0,3,0,0,2,6,0,5,1,1,
  5,1,0,3,9,7,1,5,1,0,4,8,7,1,5,1,7,9,3,2,2,6,9,0,3,2,1,7,1,5,6,11,4,0,3,2,1,3,0,1,7,8,4,1,3,
  2,0,1,5,6,6,0,0,3,0,0,2,4,8,0,7,1,1,7,9,3,0,1,5,2,8,1,9,7,1,0,3,2,1,7,9,3,2,0,4,1,7,9,3,2,
  0,4,2,8,1,7,9,3,2,0,4,1,7,9,3,2,0,4,1,7,9,3,2,0,4,1,7,9,3,2,0,4,0,0,2,4,2,4,2,10,0,2,3,1,2,
  0,1,7,8,4,1,2,0,4,6,5,1,1,2,0,1,5,6,4,1,2,3,0,4,8,7,0,2,3,10,2,10,0,2,3,1,2,0,1,7,9,4,1,2,0,
  4,6,5,1,1,2,3,0,4,9,7,1,2,0,1,5,6,4,0,2,3,10,0,0,2,0,0,3,10,0,2,3,2,10,1,2,0,4,6,5,1,2,8,0,7,
  1,1,10,2,3,0,1,7,1,10,6,4,0,2,3,1,10,6,5,1,0,4,2,8,0,7,1,1,7,1,0,3,2,10,1,7,9,10,2,0,3,1,7,9,10,
  2,0,4,0,2,3,0,6,4,1,2,0,4,6,5,1,2,9,0,7,1,1,7,8,10,2,0,4,1,7,1,0,3,2,10,0,7,8,1,7,8,10,2,0,3,
  1,7,8,10,2,0,4,2,8,0,7,1,1,7,9,10,2,0,4,1,7,1,0,3,2,10,1,7,9,10,2,0,3,1,7,9,10,2,0,4,0,2,3,1,2,
  0,1,5,6,4,2,4,0,8,7,0,0,2,0,0,3,9,0,7,1,1,7,8,4,0,1,5,2,9,1,7,8,4,0,3,2,1,7,8,4,0,2,3,0,8,
  4,1,7,8,4,0,3,2,1,7,8,4,0,2,3,2,8,0,7,1,1,4,12,9,7,1,5,1,7,9,12,4,0,2,1,7,9,12,4,0,3,0,7,9,2,
  4,0,0,2,0,0,3,8,0,7,1,1,7,9,4,0,1,5,2,8,1,7,9,4,0,3,2,1,7,9,4,0,2,3,0,9,4,1,7,9,4,0,3,2,1,
  7,9,4,0,2,3,2,8,0,0,2,0,0,3,4]
private theorem hc_13A_50 : checkStream 13 300 11 [[4,3,2,1],[7,5,0],[10,3,0],[2,0],[0],[6,1],[5],[9,8,1],[7],[7],[2]] [[7,5],[6,4,3,2],[9,8,6,4,7,1],[7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[2],[]] s_13A_50 = some [] := by rfl
private lemma n_13A_50 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[4,3,2,1],[7,5,0],[10,3,0],[2,0],[0],[6,1],[5],[9,8,1],[7],[7],[2]] [[7,5],[6,4,3,2],[9,8,6,4,7,1],[7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_50

private lemma n_13A_51 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[7,5,0],[3,0],[2,0],[0],[6,1],[5],[9,8,1],[7],[7]] [[7,5],[6,4,3,2],[7,1],[7,1],[7,1],[0],[7,1],[6,4,3,2,0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [4,6,8,9]) rfl (
    StepProof.c4 3 0 rfl (
    StepProof.sub (fun hs' => n_13A_47 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_48 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_49 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13A_50 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_13A_52 : List Nat := [
  3,0,0,2,0,0,2,1,0,2,6,5,1,7,1,0,2,6,5,1,7,3,4,0,0,2,1,0,2,6,5,1,7,1,0,2,6,5,1,7,0,0,3,0,0,
  3,12,0,4,2,0,4,2,1,4,0,2,6,5,1,1,4,2,6,5,1,7,1,4,2,6,5,1,7,2,12,0,10,3,2,12]
private theorem hc_13A_52 : checkStream 13 300 10 [[4,3,2,1],[7,5,0],[6,4,0],[0],[2,0],[6,1],[2,5],[9,8,1],[7],[7]] [[7,5],[6,4,3,2],[3,7,1],[2,7,1],[7,1],[0],[7,1],[6,4,3,2,0],[],[]] s_13A_52 = some [] := by rfl
private lemma n_13A_52 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[7,5,0],[6,4,0],[0],[2,0],[6,1],[2,5],[9,8,1],[7],[7]] [[7,5],[6,4,3,2],[3,7,1],[2,7,1],[7,1],[0],[7,1],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_52

private def s_13A_53 : List Nat := [
  3,0,0,2,1,0,2,8,7,1,5,0,0,2,2,3,4,1,0,2,8,7,1,5,0,0,2,0,0,3,0,0,3,6,0,5,1,1,5,1,0,3,9,7,1,
  5,1,0,2,8,7,2,6,1,5,1,7,8,2,4,8,0,2,4,1,7,1,5,6,10,3,1,2,0,1,7,9,3,0,2,4,1,2,4,0,1,5,6,1,5,
  1,7,8,2,4,6,3,4,1,0,2,8,7,1,5,0,0,2,2,8,0,2,4,1,2,4,9,7,1,5,0,2,4,1,7,9,4,2,0,3,1,7,9,4,2,
  0,3,9,0,4,2,1,4,2,8,7,1,5,1,7,8,2,4,0,3,1,7,8,2,4,0,3,0,7,8,0,0,3,0,0,3,9,0,7,1,1,7,8,2,0,
  1,5,2,9,1,7,8,2,4,0,3,1,7,8,2,4,0,3,1,8,7,1,0,2,4,1,7,8,2,4,0,3,1,7,8,2,4,0,3,2,9]
private theorem hc_13A_53 : checkStream 13 300 10 [[4,3,2,1],[7,5,0],[8,4,0],[0],[2,0],[6,1],[5],[9,8,1],[2,7],[7]] [[7,5],[6,4,3,2],[6,3,7,1],[2,7,1],[7,1],[0],[2,7,1],[6,4,3,2,0],[],[]] s_13A_53 = some [] := by rfl
private lemma n_13A_53 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[7,5,0],[8,4,0],[0],[2,0],[6,1],[5],[9,8,1],[2,7],[7]] [[7,5],[6,4,3,2],[6,3,7,1],[2,7,1],[7,1],[0],[2,7,1],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_53

private def s_13A_54 : List Nat := [
  3,0,0,2,1,0,2,9,7,1,5,2,3,0,0,2,4,1,0,2,9,7,1,5,0,0,3,0,0,2,0,0,3,6,0,5,1,1,5,1,0,2,9,7,1,
  5,1,0,3,8,7,2,6,1,5,1,7,9,2,4,9,0,2,4,1,7,1,5,6,10,3,1,2,0,1,7,8,3,0,2,4,1,2,4,0,1,5,6,1,5,
  1,7,9,2,4,6,0,0,2,3,4,1,0,2,9,7,1,5,2,8,0,4,2,1,4,2,9,7,1,5,0,4,2,1,7,9,2,4,0,3,1,7,9,2,4,
  0,3,9,0,2,4,1,2,4,8,7,1,5,1,7,8,4,2,0,3,1,7,8,4,2,0,3,0,7,8,0,0,2,0,0,3,0,0,3,8,0,7,1,1,7,
  9,2,0,1,5,2,8,1,7,9,2,4,0,3,1,7,9,2,4,0,3,1,9,7,1,0,2,4,1,7,9,2,4,0,3,1,7,9,2,4,0,3,2,8]
private theorem hc_13A_54 : checkStream 13 300 10 [[4,3,2,1],[7,5,0],[9,4,0],[0],[2,0],[6,1],[5],[9,8,1],[7],[2,7]] [[7,5],[6,4,3,2],[8,6,3,7,1],[2,7,1],[7,1],[0],[2,7,1],[6,4,3,2,0],[2],[]] s_13A_54 = some [] := by rfl
private lemma n_13A_54 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[7,5,0],[9,4,0],[0],[2,0],[6,1],[5],[9,8,1],[7],[2,7]] [[7,5],[6,4,3,2],[8,6,3,7,1],[2,7,1],[7,1],[0],[2,7,1],[6,4,3,2,0],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_54

private def s_13A_55 : List Nat := [
  3,0,0,2,2,4,0,0,3,1,0,3,6,5,1,7,1,0,3,6,5,1,7,0,0,2,3,2,10,0,2,4,1,2,0,1,7,8,3,1,2,0,3,6,5,
  1,1,2,0,1,5,6,3,1,2,4,0,3,8,7,0,2,4,10,2,10,0,2,4,1,2,0,1,7,9,3,1,2,0,3,6,5,1,1,2,4,0,3,9,7,
  1,2,0,1,5,6,3,0,2,4,10,0,0,2,0,0,4,10,0,2,4,2,10,1,2,0,3,6,5,1,2,8,0,7,1,1,10,2,4,0,1,7,1,10,6,
  3,0,2,4,1,10,6,5,1,0,3,2,8,0,7,1,1,7,1,0,3,6,10,1,7,9,10,2,0,4,1,7,9,10,2,0,3,0,2,4,0,6,3,1,2,
  0,3,6,5,1,2,9,0,7,1,1,7,8,10,2,0,3,1,7,1,0,4,2,10,0,7,8,1,7,8,10,2,0,4,1,7,8,10,2,0,3,2,8,0,7,
  1,1,7,9,10,2,0,3,1,7,1,0,4,2,10,1,7,9,10,2,0,4,1,7,9,10,2,0,3,0,2,4,1,2,0,1,5,6,3,2,3,0,8,7,0,
  0,2,4,1,0,3,8,7,1,5,0,0,3,2,6,0,5,1,1,5,1,0,4,9,7,1,5,1,0,3,8,7,1,5,1,7,9,4,2,2,6,9,0,4,2,
  1,7,1,5,6,11,3,0,4,2,1,4,0,1,7,8,3,1,4,2,0,1,5,6,6,0,0,2,0,0,3,9,0,7,1,1,7,8,3,0,1,5,2,9,1,
  7,8,3,0,4,2,0,8,3,1,7,8,3,0,2,4,1,7,8,3,0,4,2,2,8,0,7,1,1,3,11,9,7,1,5,1,7,9,11,3,0,2,0,7,9,
  1,7,9,11,3,0,4,1,7,8,3,0,2,4,2,3,0,0,2,4,1,0,3,9,7,1,5,2,6,0,5,1,1,5,1,0,3,9,7,1,5,1,0,4,8,
  7,1,5,1,7,8,4,2,2,6,8,0,4,2,1,7,1,5,6,11,3,0,4,2,1,4,0,1,7,9,3,1,4,2,0,1,5,6,6,0,0,3,0,0,2,
  0,0,3,8,0,7,1,1,7,9,3,0,1,5,2,8,1,7,9,3,0,4,2,0,9,3,1,7,9,3,0,2,4,1,7,9,3,0,4,2,2,8,1,7,9,
  3,0,2,4,1,7,9,3,0,2,4,0,0,2,3,4,2,10,0,2,4,0,2,4,1,2,0,4,6,5,1,1,2,4,6,5,1,7,1,2,4,6,5,1,7,
  2,10,0,11,3,2,10,2,9,0,7,1,1,7,8,4,0,1,5,2,9,1,8,7,1,0,4,2,1,7,8,4,2,0,3,1,7,8,4,2,0,3,2,9,1,
  7,8,4,2,0,3,1,7,8,4,2,0,3,1,7,8,4,2,0,3,1,7,8,4,2,0,3,2,8,0,7,1,1,7,9,4,0,1,5,2,8,1,9,7,1,
  0,4,2,1,7,9,4,2,0,3,1,7,9,4,2,0,3,2,8,1,7,9,4,2,0,3,1,7,9,4,2,0,3,1,7,9,4,2,0,3,1,7,9,4,2,
  0,3,0,0,2,0,0,3,0,0,3]
private theorem hc_13A_55 : checkStream 13 300 11 [[4,3,2,1],[7,5,0],[10,4,0],[0],[2,0],[6,1],[5],[9,8,1],[7],[7],[2]] [[7,5],[6,4,3,2],[9,8,6,3,7,1],[2,7,1],[7,1],[0],[2,7,1],[6,4,3,2,0],[2],[2],[]] s_13A_55 = some [] := by rfl
private lemma n_13A_55 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[4,3,2,1],[7,5,0],[10,4,0],[0],[2,0],[6,1],[5],[9,8,1],[7],[7],[2]] [[7,5],[6,4,3,2],[9,8,6,3,7,1],[2,7,1],[7,1],[0],[2,7,1],[6,4,3,2,0],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_55

private lemma n_13A_56 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[7,5,0],[4,0],[0],[2,0],[6,1],[5],[9,8,1],[7],[7]] [[7,5],[6,4,3,2],[3,7,1],[2,7,1],[7,1],[0],[7,1],[6,4,3,2,0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [6,8,9]) rfl (
    StepProof.sub (fun hs' => n_13A_52 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_53 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_54 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13A_55 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    ))

private def s_13A_57 : List Nat := [
  3,2,3,0,0,2,1,0,2,6,5,1,7,1,0,2,6,5,1,7,4,0,0,2,1,0,2,6,5,1,7,1,0,2,6,5,1,7,0,0,3,2,2,10,0,
  3,4,1,3,0,1,7,8,2,1,3,0,2,6,5,1,1,3,0,1,5,6,2,1,3,4,0,2,8,7,0,3,4,10,2,10,0,3,4,1,3,0,1,7,9,
  2,1,3,0,2,6,5,1,1,3,4,0,2,9,7,1,3,0,1,5,6,2,0,3,4,10,0,0,3,0,0,4,10,0,3,4,2,10,1,3,0,2,6,5,1,
  2,8,0,7,1,1,10,3,4,0,1,7,1,10,6,2,0,3,4,1,10,6,5,1,0,2,2,8,0,7,1,1,7,1,0,2,6,10,1,7,9,10,3,0,4,
  1,7,9,10,3,0,2,0,3,4,0,6,2,1,3,0,2,6,5,1,2,9,0,7,1,1,7,8,10,3,0,2,1,7,1,0,4,3,10,0,7,8,1,7,8,
  10,3,0,4,1,7,8,10,3,0,2,2,8,0,7,1,1,7,9,10,3,0,2,1,7,1,0,4,3,10,1,7,9,10,3,0,4,1,7,9,10,3,0,2,0,
  3,4,1,3,0,1,5,6,2,0,0,2,1,0,2,6,5,1,7,1,0,2,6,5,1,7,3,4,0,0,2,1,0,2,6,5,1,7,1,0,2,6,5,1,7,
  0,0,3,0,0,3,4]
private theorem hc_13A_57 : checkStream 13 300 10 [[4,3,2,1],[7,5,0],[6,0],[0],[0],[6,1],[2,5],[9,8,1],[7],[7]] [[7,5],[6,4,3,2],[4,3,7,1],[2,7,1],[2,7,1],[0],[7,1],[6,4,3,2,0],[],[]] s_13A_57 = some [] := by rfl
private lemma n_13A_57 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[7,5,0],[6,0],[0],[0],[6,1],[2,5],[9,8,1],[7],[7]] [[7,5],[6,4,3,2],[4,3,7,1],[2,7,1],[2,7,1],[0],[7,1],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_57

private def s_13A_58 : List Nat := [
  2,0,8,7,3,2,3,1,0,2,8,7,1,5,0,0,2,2,4,1,0,2,8,7,1,5,0,0,2,0,0,3,0,0,2,6,0,5,1,1,5,1,0,3,9,
  7,1,5,1,0,2,8,7,2,6,1,5,1,7,9,3,4,9,0,3,4,1,7,1,5,6,10,2,1,3,0,1,7,8,2,0,3,4,1,3,4,0,1,5,6,
  1,5,1,7,9,3,4,6,0,0,2,4,1,0,2,8,7,1,5,0,0,2,2,6,0,5,1,1,5,1,0,4,9,7,1,5,1,0,2,8,7,2,6,1,5,
  1,7,9,4,3,9,0,4,3,1,7,1,5,6,10,2,1,4,0,1,7,8,2,0,4,3,1,4,3,0,1,5,6,1,5,1,7,9,4,3,6,0,0,2,0,
  0,3,9,0,7,1,1,7,8,2,0,1,5,2,9,0,8,2,1,7,8,2,0,4,3,1,7,8,2,0,3,4,2,8,0,7,1,1,2,10,9,7,1,5,0,
  7,9,1,7,9,10,2,0,3,1,7,9,10,2,0,4,1,7,8,2,0,4,3,1,7,8,2,0,3,4,1,0,2,8,7,1,5,0,0,2,2,3,0,0,2,
  4,1,0,2,8,7,1,5,0,0,2,0,0,3,0,0,2,0,0,3,4,0,0,2,3,4,1,0,2,8,7,1,5,0,0,2,2,4,0,0,2,0,0,3,0,
  0,3,0,0,2,0,0,3,0,0,3]
private theorem hc_13A_58 : checkStream 13 300 10 [[4,3,2,1],[7,5,0],[8,0],[0],[0],[6,1],[5],[9,8,1],[2,7],[7]] [[7,5],[6,4,3,2],[6,4,3,7,1],[2,7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[],[]] s_13A_58 = some [] := by rfl
private lemma n_13A_58 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[7,5,0],[8,0],[0],[0],[6,1],[5],[9,8,1],[2,7],[7]] [[7,5],[6,4,3,2],[6,4,3,7,1],[2,7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_58

private def s_13A_59 : List Nat := [
  2,3,2,3,1,0,2,9,7,1,5,2,4,1,0,2,9,7,1,5,0,0,3,0,0,2,0,0,2,6,0,5,1,1,5,1,0,2,9,7,1,5,1,0,3,
  8,7,2,6,1,5,1,7,8,3,4,8,0,3,4,1,7,1,5,6,10,2,1,3,0,1,7,9,2,0,3,4,1,3,4,0,1,5,6,1,5,1,7,8,3,
  4,6,0,0,2,0,0,2,4,1,0,2,9,7,1,5,2,6,0,5,1,1,5,1,0,2,9,7,1,5,1,0,4,8,7,2,6,1,5,1,7,8,4,3,8,
  0,4,3,1,7,1,5,6,10,2,1,4,0,1,7,9,2,0,4,3,1,4,3,0,1,5,6,1,5,1,7,8,4,3,6,0,0,2,0,0,2,0,0,3,8,
  0,7,1,1,7,9,2,0,1,5,2,8,0,9,2,1,7,9,2,0,4,3,1,7,9,2,0,3,4,2,8,1,7,9,2,0,4,3,1,7,9,2,0,3,4,
  1,7,9,2,0,4,3,1,7,9,2,0,3,4,1,0,2,9,7,1,5,2,3,0,0,2,0,0,2,4,1,0,2,9,7,1,5,0,0,3,0,0,2,0,0,
  2,0,0,3,4,0,0,2,0,0,2,3,4,1,0,2,9,7,1,5,2,4,0,0,2,0,0,2,0,0,3,0,0,3,0,0,2,0,0,2,0,0,3,0,0,
  3]
private theorem hc_13A_59 : checkStream 13 300 10 [[4,3,2,1],[7,5,0],[9,0],[0],[0],[6,1],[5],[9,8,1],[7],[2,7]] [[7,5],[6,4,3,2],[8,6,4,3,7,1],[2,7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[]] s_13A_59 = some [] := by rfl
private lemma n_13A_59 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[7,5,0],[9,0],[0],[0],[6,1],[5],[9,8,1],[7],[2,7]] [[7,5],[6,4,3,2],[8,6,4,3,7,1],[2,7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_59

private def s_13A_60 : List Nat := [
  2,3,2,3,2,4,0,0,3,1,0,3,6,5,1,7,1,0,3,6,5,1,7,0,0,2,0,0,2,12,0,4,3,0,4,3,1,4,0,3,6,5,1,1,4,
  3,6,5,1,7,1,4,3,6,5,1,7,2,12,0,10,2,2,12,2,4,1,0,3,8,7,1,5,0,0,3,2,8,0,3,4,1,3,4,9,7,1,5,0,3,
  4,1,7,9,4,3,0,2,1,7,9,4,3,0,2,9,0,4,3,1,4,3,8,7,1,5,1,7,8,3,4,0,2,1,7,8,3,4,0,2,0,7,8,0,0,
  2,0,0,2,9,0,7,1,1,7,8,3,0,1,5,2,9,1,7,8,3,4,0,2,1,7,8,3,4,0,2,1,8,7,1,0,3,4,1,7,8,3,4,0,2,
  1,7,8,3,4,0,2,2,9,2,4,1,0,3,9,7,1,5,2,8,0,4,3,1,4,3,9,7,1,5,0,4,3,1,7,9,3,4,0,2,1,7,9,3,4,
  0,2,9,0,3,4,1,3,4,8,7,1,5,1,7,8,4,3,0,2,1,7,8,4,3,0,2,0,7,8,0,0,3,0,0,2,0,0,2,8,0,7,1,1,7,
  9,3,0,1,5,2,8,1,7,9,3,4,0,2,1,7,9,3,4,0,2,1,9,7,1,0,3,4,1,7,9,3,4,0,2,1,7,9,3,4,0,2,2,8,0,
  0,2,0,0,2,4,2,12,0,3,4,0,3,4,1,3,0,4,6,5,1,1,3,4,6,5,1,7,1,3,4,6,5,1,7,2,12,0,10,2,2,12,2,9,0,
  7,1,1,7,8,4,0,1,5,2,9,1,7,8,4,3,0,2,1,7,8,4,3,0,2,1,8,7,1,0,4,3,1,7,8,4,3,0,2,1,7,8,4,3,0,
  2,2,9,2,8,0,7,1,1,7,9,4,0,1,5,2,8,1,7,9,4,3,0,2,1,7,9,4,3,0,2,1,9,7,1,0,4,3,1,7,9,4,3,0,2,
  1,7,9,4,3,0,2,2,8,0,0,2,0,0,2,0,0,3,2,4,0,0,3,1,0,3,6,5,1,7,1,0,3,6,5,1,7,0,0,2,0,0,2,4,2,
  3,0,8,7,0,0,2,0,0,2,4,1,0,3,8,7,1,5,0,0,3,2,4,0,0,2,0,0,2,0,0,3,0,0,2,0,0,2,0,0,3,2,3,0,0,
  2,0,0,2,4,1,0,3,9,7,1,5,2,4,0,0,3,0,0,2,0,0,2,0,0,3,0,0,3,0,0,2,0,0,2,0,0,3,0,0,2,0,0,2,3]
private theorem hc_13A_60 : checkStream 13 300 11 [[4,3,2,1],[7,5,0],[10,0],[0],[0],[6,1],[5],[9,8,1],[7],[7],[2]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[2,7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[2],[]] s_13A_60 = some [] := by rfl
private lemma n_13A_60 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[4,3,2,1],[7,5,0],[10,0],[0],[0],[6,1],[5],[9,8,1],[7],[7],[2]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[2,7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13A_60

private lemma n_13A_61 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[7,5,0],[0],[0],[0],[6,1],[5],[9,8,1],[7],[7]] [[7,5],[6,4,3,2],[7,1],[7,1],[7,1],[0],[7,1],[6,4,3,2,0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,6,8,9]) rfl (
    StepProof.sub (fun hs' => n_13A_51 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_56 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_57 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_58 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_59 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13A_60 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_13A_62 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[7,5,0],[0],[0],[0],[6,1],[5],[8,1],[7]] [[7,5],[6,4,3,2],[7,1],[7,1],[7,1],[0],[7,1],[6,4,3,2,0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_13A_61 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_13A_63 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[7,5,0],[0],[0],[0],[6,1],[5],[1]] [[5],[6,4,3,2],[1],[1],[1],[0],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,2,3,4,6]) rfl (
    StepProof.sub (fun hs' => n_13A_46 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 5 rfl (
    StepProof.nil (fun _ _ hs' => n_13A_62 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_13A_64 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 7 [[4,3,2,1],[5,0],[0],[0],[0],[6,1],[5]] [[5],[],[],[],[],[0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 1) (by omega) (by decide) (cs := [2,3,4,6]) rfl (
    StepProof.sub (fun hs' => n_13A_9 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_19 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_29 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13A_35 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13A_63 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private lemma root_13A {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 7 [[4,3,2,1],[5,0],[0],[0],[0],[6,1],[5]] [[5],[],[],[],[],[0],[]]) : False :=
  n_13A_64 hcard hdegr hdeg3 hno44 hr3 hno hs

private def s_13B_0 : List Nat := [
  6,0,1,2,0,1,0,0,1,0,0,1,2,7,0,2,1,0,2,0,0,2,0,0,5,6,3,2,3,1,0,1,2,7,5,6,1,0,2,1,6,5,7,4,1,
  0,1,2,7,5,6,1,0,2,1,6,5,7,0,0,3,10,0,3,4,1,3,0,2,7,5,6,1,3,0,1,6,5,7,0,3,4,10,1,0,1,2,7,5,6,
  1,0,2,1,6,5,7,3,4,1,0,1,2,7,5,6,1,0,2,1,6,5,7,0,0,3,0,0,3,4]
private theorem hc_13B_0 : checkStream 13 300 8 [[4,3,2,1],[6,2,0],[7,1,0],[0],[0],[7,6],[1,5],[2,5]] [[5],[4,3],[6,4,3],[2,1],[2,1],[0],[2],[]] s_13B_0 = some [] := by rfl
private lemma n_13B_0 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[6,2,0],[7,1,0],[0],[0],[7,6],[1,5],[2,5]] [[5],[4,3],[6,4,3],[2,1],[2,1],[0],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_0

private def s_13B_1 : List Nat := [
  8,0,2,1,0,2,0,0,2,0,2,8,9,0,8,2,1,8,7,5,6,1,0,1,8,7,5,6,1,0,9,3,2,3,1,0,1,6,7,8,9,1,0,1,6,
  7,8,9,4,1,0,1,6,7,8,9,1,0,1,6,7,8,9,0,0,3,1,0,1,6,7,8,9,1,0,1,6,7,8,9,3,8,7,0,6,1,2,3,1,7,
  5,6,1,2,0,1,7,5,6,1,2,8,1,7,5,6,1,2,8,11,1,3,7,5,6,1,2,0,3,0,1,3,7,5,6,1,2,1,3,7,6,1,2,8,1,
  3,7,6,1,2,8,11,2,4,1,7,5,6,1,2,0,1,7,5,6,1,2,8,1,7,5,6,1,2,8,11,1,4,7,5,6,1,2,0,4,0,1,4,7,5,
  6,1,2,1,4,7,6,1,2,8,1,4,7,6,1,2,8,11,1,5,6,1,0,2,8,1,5,6,1,0,2,8,11,2,11,1,7,5,6,1,2,0,1,7,5,
  6,1,2,0,0,0,2,1,7,5,6,1,2,8,1,7,5,6,1,2,8,12,1,11,7,5,6,1,2,0,11,0,0,11,0,1,11,7,5,6,1,2,1,11,7,
  6,1,2,8,1,11,7,6,1,2,8,1,7,5,6,1,2,0,1,7,5,6,1,2,0,1,7,5,6,1,0,2,1,7,5,6,1,2,8,1,7,5,6,1,2,
  8,11]
private theorem hc_13B_1 : checkStream 13 300 9 [[4,3,2,1],[6,2,0],[8,1,0],[0],[0],[7,6],[7,1,5],[6,5],[2]] [[6,5],[4,3],[7,6,4,3],[6,2,1],[6,2,1],[0],[4,3,0,2],[2],[]] s_13B_1 = some [] := by rfl
private lemma n_13B_1 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[6,2,0],[8,1,0],[0],[0],[7,6],[7,1,5],[6,5],[2]] [[6,5],[4,3],[7,6,4,3],[6,2,1],[6,2,1],[0],[4,3,0,2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_1

private def s_13B_2 : List Nat := [
  8,0,2,1,0,2,0,0,2,0,2,8,2,7,0,8,2,1,5,6,9,8,2,0,1,5,6,9,8,2,0,0,5,6,9,0,6,1,1,6,5,7,8,2,0,
  1,6,5,7,8,2,0,0,8,7,10,1,7,5,6,9,8,2,1,7,5,6,1,2,0,1,7,5,6,1,2,0,1,7,5,6,1,0,2,1,7,8,2,1,6,
  9,10,9,0,6,1,1,6,5,7,8,2,0,1,6,5,7,8,2,0,0,6,5,2,7,0,8,2,1,8,10,9,6,1,0,1,8,10,9,6,1,0,1,5,6,
  1,0,2,8,9,1,6,1,0,2,8,7,10,0,8,2,1,8,7,5,6,1,0,1,8,7,5,6,1,0,0,8,7,1,8,2,0,1,6,9,9,10,0,8,2,
  1,8,7,5,6,1,0,1,8,7,5,6,1,0,1,8,2,0,1,6,5,1,8,2,0,1,6,9,1,8,2,0,1,6,9,2,7,1,5,6,9,8,2,1,1,
  5,6,9,8,2,0,1,5,6,9,8,2,0,0,5,6,7,8,1,2,0,1,6,5,7,1,2,0,1,6,5,7,10,1,7,5,6,9,8,2,1,7,5,6,1,
  2,0,1,7,5,6,1,2,0,1,7,5,6,1,2,8,2,10,1,7,5,6,1,2,8,1,7,5,6,1,2,8,8,7,2,7,2,3,0,7,0,2,9,0,3,
  7,0,3,0,1,3,7,0,1,2,8,1,3,7,0,1,2,8,12,0,9,3,1,9,6,5,7,3,0,1,9,3,7,0,1,2,1,9,3,0,1,2,8,1,9,
  3,0,1,2,8,1,7,5,6,1,2,8,1,7,5,6,1,2,8,12,0,3,7,0,3,0,1,3,7,5,6,1,2,1,3,7,0,2,1,6,1,3,7,0,1,
  2,8,1,3,7,0,1,2,8,2,4,0,7,0,2,9,0,4,7,0,4,0,1,4,7,0,1,2,8,1,4,7,0,1,2,8,12,0,9,4,1,9,6,5,7,
  4,0,1,9,4,7,0,1,2,1,9,4,0,1,2,8,1,9,4,0,1,2,8,1,7,5,6,1,2,8,1,7,5,6,1,2,8,12,0,4,7,0,4,0,1,
  4,7,5,6,1,2,1,4,7,0,2,1,6,1,4,7,0,1,2,8,1,4,7,0,1,2,8,0,5,6,1,5,6,1,0,2,8,1,5,6,1,0,2,8,12,
  2,12,0,7,0,0,7,0,0,0,2,2,9,0,6,1,0,12,0,0,12,0,1,6,5,7,0,2,8,1,6,5,7,0,2,8,1,7,5,6,1,2,8,1,7,
  5,6,1,2,8,0,7,0,0,7,0,1,7,5,6,1,0,2,2,9,0,6,1,1,12,7,5,6,1,0,1,12,7,5,6,1,0,1,6,5,7,0,2,8,1,
  6,5,7,0,2,8,1,7,5,6,1,2,8,1,7,5,6,1,2,8,2,7,0,3,0,0,5,6,1,5,6,1,0,2,8,1,5,6,1,0,2,8,12,0,7,
  3,1,7,5,6,1,2,0,1,7,5,6,1,2,0,1,7,5,6,1,0,2,1,7,3,0,2,1,6,1,7,3,0,1,2,8,1,7,3,0,1,2,8,2,7,
  0,5,6,1,5,6,1,0,2,8,1,5,6,1,0,2,8,12,0,7,4,1,7,5,6,1,2,0,1,7,5,6,1,2,0,1,7,5,6,1,0,2,1,7,4,
  0,2,1,6,1,7,4,0,1,2,8,1,7,4,0,1,2,8,0,5,6,1,5,6,1,0,2,8,1,5,6,1,0,2,8,7]
private theorem hc_13B_2 : checkStream 13 300 10 [[4,3,2,1],[6,2,0],[8,1,0],[0],[0],[7,6],[9,1,5],[5],[2],[6]] [[6,5],[4,3],[7,6,4,3],[6,2,1],[6,2,1],[0],[8,7,4,3,0,2],[6,2],[6],[]] s_13B_2 = some [] := by rfl
private lemma n_13B_2 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[6,2,0],[8,1,0],[0],[0],[7,6],[9,1,5],[5],[2],[6]] [[6,5],[4,3],[7,6,4,3],[6,2,1],[6,2,1],[0],[8,7,4,3,0,2],[6,2],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_2

private lemma n_13B_3 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[6,2,0],[8,1,0],[0],[0],[7,6],[1,5],[5],[2]] [[5],[4,3],[7,6,4,3],[2,1],[2,1],[0],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 6) (by omega) (by decide) (cs := [0,3,4,7,8]) rfl (
    StepProof.c4 1 2 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_13B_1 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 2 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_2 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_13B_4 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[6,2,0],[1,0],[0],[0],[7,6],[1,5],[5]] [[5],[4,3],[],[1],[1],[0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,6,7]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.sub (fun hs' => n_13B_0 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13B_3 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_13B_5 : List Nat := [
  6,0,2,1,0,2,0,0,2,0,0,2,1,7,0,1,2,0,1,0,0,1,0,0,5,6,3,2,3,1,0,2,1,7,5,6,1,0,1,2,6,5,7,4,1,
  0,2,1,7,5,6,1,0,1,2,6,5,7,0,0,3,10,0,3,4,1,3,0,1,7,5,6,1,3,0,2,6,5,7,0,3,4,10,1,0,2,1,7,5,6,
  1,0,1,2,6,5,7,3,4,1,0,2,1,7,5,6,1,0,1,2,6,5,7,0,0,3,0,0,3,4]
private theorem hc_13B_5 : checkStream 13 300 8 [[4,3,2,1],[7,2,0],[6,1,0],[0],[0],[7,6],[2,5],[1,5]] [[5],[6,4,3],[4,3],[2,1],[2,1],[0],[1],[]] s_13B_5 = some [] := by rfl
private lemma n_13B_5 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[7,2,0],[6,1,0],[0],[0],[7,6],[2,5],[1,5]] [[5],[6,4,3],[4,3],[2,1],[2,1],[0],[1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_5

private def s_13B_6 : List Nat := [
  8,0,2,1,0,2,0,0,2,0,2,8,9,0,8,2,1,8,6,5,7,1,0,1,8,6,5,7,1,0,9,3,2,3,1,0,1,7,6,8,9,1,0,1,7,
  6,8,9,4,1,0,1,7,6,8,9,1,0,1,7,6,8,9,0,0,3,1,0,1,7,6,8,9,1,0,1,7,6,8,9,3,8,6,0,7,1,2,3,1,6,
  5,7,1,2,0,1,6,5,7,1,2,8,1,6,5,7,1,2,8,11,1,3,6,5,7,1,2,0,3,0,1,3,6,5,7,1,2,1,3,6,7,1,2,8,1,
  3,6,7,1,2,8,11,2,4,1,6,5,7,1,2,0,1,6,5,7,1,2,8,1,6,5,7,1,2,8,11,1,4,6,5,7,1,2,0,4,0,1,4,6,5,
  7,1,2,1,4,6,7,1,2,8,1,4,6,7,1,2,8,11,1,5,7,1,0,2,8,1,5,7,1,0,2,8,11,2,11,1,6,5,7,1,2,0,1,6,5,
  7,1,2,0,0,0,2,1,6,5,7,1,2,8,1,6,5,7,1,2,8,12,1,11,6,5,7,1,2,0,11,0,0,11,0,1,11,6,5,7,1,2,1,11,6,
  7,1,2,8,1,11,6,7,1,2,8,1,6,5,7,1,2,0,1,6,5,7,1,2,0,1,6,5,7,1,0,2,1,6,5,7,1,2,8,1,6,5,7,1,2,
  8,11]
private theorem hc_13B_6 : checkStream 13 300 9 [[4,3,2,1],[7,2,0],[8,1,0],[0],[0],[7,6],[7,5],[6,1,5],[2]] [[7,5],[6,4,3],[7,6,4,3],[7,2,1],[7,2,1],[0],[2,1],[4,3,0,2],[]] s_13B_6 = some [] := by rfl
private lemma n_13B_6 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[7,2,0],[8,1,0],[0],[0],[7,6],[7,5],[6,1,5],[2]] [[7,5],[6,4,3],[7,6,4,3],[7,2,1],[7,2,1],[0],[2,1],[4,3,0,2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_6

private def s_13B_7 : List Nat := [
  8,0,2,1,0,2,0,0,2,0,2,8,2,6,0,8,2,1,5,7,9,8,2,0,1,5,7,9,8,2,0,0,5,7,9,0,7,1,1,7,5,6,8,2,0,
  1,7,5,6,8,2,0,0,8,6,10,1,6,5,7,9,8,2,1,6,5,7,1,2,0,1,6,5,7,1,2,0,1,6,5,7,1,0,2,1,6,8,2,1,7,
  9,10,9,0,7,1,1,7,5,6,8,2,0,1,7,5,6,8,2,0,0,7,5,2,6,0,8,2,1,8,10,9,7,1,0,1,8,10,9,7,1,0,1,5,7,
  1,0,2,8,9,1,7,1,0,2,8,6,10,0,8,2,1,8,6,5,7,1,0,1,8,6,5,7,1,0,0,8,6,1,8,2,0,1,7,9,9,10,0,8,2,
  1,8,6,5,7,1,0,1,8,6,5,7,1,0,1,8,2,0,1,7,5,1,8,2,0,1,7,9,1,8,2,0,1,7,9,2,6,1,5,7,9,8,2,1,1,
  5,7,9,8,2,0,1,5,7,9,8,2,0,0,5,7,6,8,1,2,0,1,7,5,6,1,2,0,1,7,5,6,10,1,6,5,7,9,8,2,1,6,5,7,1,
  2,0,1,6,5,7,1,2,0,1,6,5,7,1,2,8,2,10,1,6,5,7,1,2,8,1,6,5,7,1,2,8,8,6,2,6,2,3,0,6,0,2,9,0,3,
  6,0,3,0,1,3,6,0,1,2,8,1,3,6,0,1,2,8,12,0,9,3,1,9,7,5,6,3,0,1,9,3,6,0,1,2,1,9,3,0,1,2,8,1,9,
  3,0,1,2,8,1,6,5,7,1,2,8,1,6,5,7,1,2,8,12,0,3,6,0,3,0,1,3,6,5,7,1,2,1,3,6,0,2,1,7,1,3,6,0,1,
  2,8,1,3,6,0,1,2,8,2,4,0,6,0,2,9,0,4,6,0,4,0,1,4,6,0,1,2,8,1,4,6,0,1,2,8,12,0,9,4,1,9,7,5,6,
  4,0,1,9,4,6,0,1,2,1,9,4,0,1,2,8,1,9,4,0,1,2,8,1,6,5,7,1,2,8,1,6,5,7,1,2,8,12,0,4,6,0,4,0,1,
  4,6,5,7,1,2,1,4,6,0,2,1,7,1,4,6,0,1,2,8,1,4,6,0,1,2,8,0,5,7,1,5,7,1,0,2,8,1,5,7,1,0,2,8,12,
  2,12,0,6,0,0,6,0,0,0,2,2,9,0,7,1,0,12,0,0,12,0,1,7,5,6,0,2,8,1,7,5,6,0,2,8,1,6,5,7,1,2,8,1,6,
  5,7,1,2,8,0,6,0,0,6,0,1,6,5,7,1,0,2,2,9,0,7,1,1,12,6,5,7,1,0,1,12,6,5,7,1,0,1,7,5,6,0,2,8,1,
  7,5,6,0,2,8,1,6,5,7,1,2,8,1,6,5,7,1,2,8,2,6,0,3,0,0,5,7,1,5,7,1,0,2,8,1,5,7,1,0,2,8,12,0,6,
  3,1,6,5,7,1,2,0,1,6,5,7,1,2,0,1,6,5,7,1,0,2,1,6,3,0,2,1,7,1,6,3,0,1,2,8,1,6,3,0,1,2,8,2,6,
  0,5,7,1,5,7,1,0,2,8,1,5,7,1,0,2,8,12,0,6,4,1,6,5,7,1,2,0,1,6,5,7,1,2,0,1,6,5,7,1,0,2,1,6,4,
  0,2,1,7,1,6,4,0,1,2,8,1,6,4,0,1,2,8,0,5,7,1,5,7,1,0,2,8,1,5,7,1,0,2,8,6]
private theorem hc_13B_7 : checkStream 13 300 10 [[4,3,2,1],[7,2,0],[8,1,0],[0],[0],[7,6],[5],[9,1,5],[2],[7]] [[7,5],[6,4,3],[7,6,4,3],[7,2,1],[7,2,1],[0],[7,2,1],[8,6,4,3,0,2],[7],[]] s_13B_7 = some [] := by rfl
private lemma n_13B_7 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[7,2,0],[8,1,0],[0],[0],[7,6],[5],[9,1,5],[2],[7]] [[7,5],[6,4,3],[7,6,4,3],[7,2,1],[7,2,1],[0],[7,2,1],[8,6,4,3,0,2],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_7

private lemma n_13B_8 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[7,2,0],[8,1,0],[0],[0],[7,6],[5],[1,5],[2]] [[5],[6,4,3],[7,6,4,3],[2,1],[2,1],[0],[2,1],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,3,4,6,8]) rfl (
    StepProof.c4 1 2 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_13B_6 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 2 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_7 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_13B_9 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[7,2,0],[1,0],[0],[0],[7,6],[5],[1,5]] [[5],[6,4,3],[],[1],[1],[0],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,6,7]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_13B_5 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_8 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_13B_10 : List Nat := [
  8,0,1,2,0,1,0,0,1,0,2,8,9,0,8,1,1,8,7,5,6,2,0,1,8,7,5,6,2,0,9,3,2,3,1,0,2,6,7,8,9,1,0,2,6,
  7,8,9,4,1,0,2,6,7,8,9,1,0,2,6,7,8,9,0,0,3,1,0,2,6,7,8,9,1,0,2,6,7,8,9,3,8,7,0,6,2,2,3,1,7,
  5,6,2,1,0,1,7,5,6,2,1,8,1,7,5,6,2,1,8,11,1,3,7,5,6,2,1,0,3,0,1,3,7,5,6,2,1,1,3,7,6,2,1,8,1,
  3,7,6,2,1,8,11,2,4,1,7,5,6,2,1,0,1,7,5,6,2,1,8,1,7,5,6,2,1,8,11,1,4,7,5,6,2,1,0,4,0,1,4,7,5,
  6,2,1,1,4,7,6,2,1,8,1,4,7,6,2,1,8,11,1,5,6,2,0,1,8,1,5,6,2,0,1,8,11,2,11,1,7,5,6,2,1,0,1,7,5,
  6,2,1,0,0,0,1,1,7,5,6,2,1,8,1,7,5,6,2,1,8,12,1,11,7,5,6,2,1,0,11,0,0,11,0,1,11,7,5,6,2,1,1,11,7,
  6,2,1,8,1,11,7,6,2,1,8,1,7,5,6,2,1,0,1,7,5,6,2,1,0,1,7,5,6,2,0,1,1,7,5,6,2,1,8,1,7,5,6,2,1,
  8,11]
private theorem hc_13B_10 : checkStream 13 300 9 [[4,3,2,1],[8,2,0],[6,1,0],[0],[0],[7,6],[7,2,5],[6,5],[1]] [[6,5],[7,6,4,3],[4,3],[6,2,1],[6,2,1],[0],[4,3,0,1],[1],[]] s_13B_10 = some [] := by rfl
private lemma n_13B_10 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,2,0],[6,1,0],[0],[0],[7,6],[7,2,5],[6,5],[1]] [[6,5],[7,6,4,3],[4,3],[6,2,1],[6,2,1],[0],[4,3,0,1],[1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_10

private def s_13B_11 : List Nat := [
  8,0,1,2,0,1,0,0,1,0,2,8,2,7,0,8,1,1,5,6,9,8,1,0,1,5,6,9,8,1,0,0,5,6,9,0,6,2,1,6,5,7,8,1,0,
  1,6,5,7,8,1,0,0,8,7,10,1,7,5,6,9,8,1,1,7,5,6,2,1,0,1,7,5,6,2,1,0,1,7,5,6,2,0,1,1,7,8,1,2,6,
  9,10,9,0,6,2,1,6,5,7,8,1,0,1,6,5,7,8,1,0,0,6,5,2,7,0,8,1,1,8,10,9,6,2,0,1,8,10,9,6,2,0,1,5,6,
  2,0,1,8,9,1,6,2,0,1,8,7,10,0,8,1,1,8,7,5,6,2,0,1,8,7,5,6,2,0,0,8,7,1,8,1,0,2,6,9,9,10,0,8,1,
  1,8,7,5,6,2,0,1,8,7,5,6,2,0,1,8,1,0,2,6,5,1,8,1,0,2,6,9,1,8,1,0,2,6,9,2,7,1,5,6,9,8,1,2,1,
  5,6,9,8,1,0,1,5,6,9,8,1,0,0,5,6,7,8,1,1,0,2,6,5,7,1,1,0,2,6,5,7,10,1,7,5,6,9,8,1,1,7,5,6,2,
  1,0,1,7,5,6,2,1,0,1,7,5,6,2,1,8,2,10,1,7,5,6,2,1,8,1,7,5,6,2,1,8,8,7,2,7,2,3,0,7,0,2,9,0,3,
  7,0,3,0,1,3,7,0,2,1,8,1,3,7,0,2,1,8,12,0,9,3,1,9,6,5,7,3,0,1,9,3,7,0,2,1,1,9,3,0,2,1,8,1,9,
  3,0,2,1,8,1,7,5,6,2,1,8,1,7,5,6,2,1,8,12,0,3,7,0,3,0,1,3,7,5,6,2,1,1,3,7,0,1,2,6,1,3,7,0,2,
  1,8,1,3,7,0,2,1,8,2,4,0,7,0,2,9,0,4,7,0,4,0,1,4,7,0,2,1,8,1,4,7,0,2,1,8,12,0,9,4,1,9,6,5,7,
  4,0,1,9,4,7,0,2,1,1,9,4,0,2,1,8,1,9,4,0,2,1,8,1,7,5,6,2,1,8,1,7,5,6,2,1,8,12,0,4,7,0,4,0,1,
  4,7,5,6,2,1,1,4,7,0,1,2,6,1,4,7,0,2,1,8,1,4,7,0,2,1,8,0,5,6,1,5,6,2,0,1,8,1,5,6,2,0,1,8,12,
  2,12,0,7,0,0,7,0,0,0,1,2,9,0,6,2,0,12,0,0,12,0,1,6,5,7,0,1,8,1,6,5,7,0,1,8,1,7,5,6,2,1,8,1,7,
  5,6,2,1,8,0,7,0,0,7,0,1,7,5,6,2,0,1,2,9,0,6,2,1,12,7,5,6,2,0,1,12,7,5,6,2,0,1,6,5,7,0,1,8,1,
  6,5,7,0,1,8,1,7,5,6,2,1,8,1,7,5,6,2,1,8,2,7,0,3,0,0,5,6,1,5,6,2,0,1,8,1,5,6,2,0,1,8,12,0,7,
  3,1,7,5,6,2,1,0,1,7,5,6,2,1,0,1,7,5,6,2,0,1,1,7,3,0,1,2,6,1,7,3,0,2,1,8,1,7,3,0,2,1,8,2,7,
  0,5,6,1,5,6,2,0,1,8,1,5,6,2,0,1,8,12,0,7,4,1,7,5,6,2,1,0,1,7,5,6,2,1,0,1,7,5,6,2,0,1,1,7,4,
  0,1,2,6,1,7,4,0,2,1,8,1,7,4,0,2,1,8,0,5,6,1,5,6,2,0,1,8,1,5,6,2,0,1,8,7]
private theorem hc_13B_11 : checkStream 13 300 10 [[4,3,2,1],[8,2,0],[6,1,0],[0],[0],[7,6],[9,2,5],[5],[1],[6]] [[6,5],[7,6,4,3],[4,3],[6,2,1],[6,2,1],[0],[8,7,4,3,0,1],[6,1],[6],[]] s_13B_11 = some [] := by rfl
private lemma n_13B_11 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[8,2,0],[6,1,0],[0],[0],[7,6],[9,2,5],[5],[1],[6]] [[6,5],[7,6,4,3],[4,3],[6,2,1],[6,2,1],[0],[8,7,4,3,0,1],[6,1],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_11

private lemma n_13B_12 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,2,0],[6,1,0],[0],[0],[7,6],[2,5],[5],[1]] [[5],[7,6,4,3],[4,3],[2,1],[2,1],[0],[1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 6) (by omega) (by decide) (cs := [0,3,4,7,8]) rfl (
    StepProof.c4 2 1 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.sub (fun hs' => n_13B_10 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 2 1 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_11 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_13B_13 : List Nat := [
  8,0,1,2,0,1,0,0,1,0,2,8,9,0,8,1,1,8,6,5,7,2,0,1,8,6,5,7,2,0,9,3,2,3,1,0,2,7,6,8,9,1,0,2,7,
  6,8,9,4,1,0,2,7,6,8,9,1,0,2,7,6,8,9,0,0,3,1,0,2,7,6,8,9,1,0,2,7,6,8,9,3,8,6,0,7,2,2,3,1,6,
  5,7,2,1,0,1,6,5,7,2,1,8,1,6,5,7,2,1,8,11,1,3,6,5,7,2,1,0,3,0,1,3,6,5,7,2,1,1,3,6,7,2,1,8,1,
  3,6,7,2,1,8,11,2,4,1,6,5,7,2,1,0,1,6,5,7,2,1,8,1,6,5,7,2,1,8,11,1,4,6,5,7,2,1,0,4,0,1,4,6,5,
  7,2,1,1,4,6,7,2,1,8,1,4,6,7,2,1,8,11,1,5,7,2,0,1,8,1,5,7,2,0,1,8,11,2,11,1,6,5,7,2,1,0,1,6,5,
  7,2,1,0,0,0,1,1,6,5,7,2,1,8,1,6,5,7,2,1,8,12,1,11,6,5,7,2,1,0,11,0,0,11,0,1,11,6,5,7,2,1,1,11,6,
  7,2,1,8,1,11,6,7,2,1,8,1,6,5,7,2,1,0,1,6,5,7,2,1,0,1,6,5,7,2,0,1,1,6,5,7,2,1,8,1,6,5,7,2,1,
  8,11]
private theorem hc_13B_13 : checkStream 13 300 9 [[4,3,2,1],[8,2,0],[7,1,0],[0],[0],[7,6],[7,5],[6,2,5],[1]] [[7,5],[7,6,4,3],[6,4,3],[7,2,1],[7,2,1],[0],[2,1],[4,3,0,1],[]] s_13B_13 = some [] := by rfl
private lemma n_13B_13 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,2,0],[7,1,0],[0],[0],[7,6],[7,5],[6,2,5],[1]] [[7,5],[7,6,4,3],[6,4,3],[7,2,1],[7,2,1],[0],[2,1],[4,3,0,1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_13

private def s_13B_14 : List Nat := [
  8,0,1,2,0,1,0,0,1,0,2,8,2,6,0,8,1,1,5,7,9,8,1,0,1,5,7,9,8,1,0,0,5,7,9,0,7,2,1,7,5,6,8,1,0,
  1,7,5,6,8,1,0,0,8,6,10,1,6,5,7,9,8,1,1,6,5,7,2,1,0,1,6,5,7,2,1,0,1,6,5,7,2,0,1,1,6,8,1,2,7,
  9,10,9,0,7,2,1,7,5,6,8,1,0,1,7,5,6,8,1,0,0,7,5,2,6,0,8,1,1,8,10,9,7,2,0,1,8,10,9,7,2,0,1,5,7,
  2,0,1,8,9,1,7,2,0,1,8,6,10,0,8,1,1,8,6,5,7,2,0,1,8,6,5,7,2,0,0,8,6,1,8,1,0,2,7,9,9,10,0,8,1,
  1,8,6,5,7,2,0,1,8,6,5,7,2,0,1,8,1,0,2,7,5,1,8,1,0,2,7,9,1,8,1,0,2,7,9,2,6,1,5,7,9,8,1,2,1,
  5,7,9,8,1,0,1,5,7,9,8,1,0,0,5,7,6,8,1,1,0,2,7,5,6,1,1,0,2,7,5,6,10,1,6,5,7,9,8,1,1,6,5,7,2,
  1,0,1,6,5,7,2,1,0,1,6,5,7,2,1,8,2,10,1,6,5,7,2,1,8,1,6,5,7,2,1,8,8,6,2,6,2,3,0,6,0,2,9,0,3,
  6,0,3,0,1,3,6,0,2,1,8,1,3,6,0,2,1,8,12,0,9,3,1,9,7,5,6,3,0,1,9,3,6,0,2,1,1,9,3,0,2,1,8,1,9,
  3,0,2,1,8,1,6,5,7,2,1,8,1,6,5,7,2,1,8,12,0,3,6,0,3,0,1,3,6,5,7,2,1,1,3,6,0,1,2,7,1,3,6,0,2,
  1,8,1,3,6,0,2,1,8,2,4,0,6,0,2,9,0,4,6,0,4,0,1,4,6,0,2,1,8,1,4,6,0,2,1,8,12,0,9,4,1,9,7,5,6,
  4,0,1,9,4,6,0,2,1,1,9,4,0,2,1,8,1,9,4,0,2,1,8,1,6,5,7,2,1,8,1,6,5,7,2,1,8,12,0,4,6,0,4,0,1,
  4,6,5,7,2,1,1,4,6,0,1,2,7,1,4,6,0,2,1,8,1,4,6,0,2,1,8,0,5,7,1,5,7,2,0,1,8,1,5,7,2,0,1,8,12,
  2,12,0,6,0,0,6,0,0,0,1,2,9,0,7,2,0,12,0,0,12,0,1,7,5,6,0,1,8,1,7,5,6,0,1,8,1,6,5,7,2,1,8,1,6,
  5,7,2,1,8,0,6,0,0,6,0,1,6,5,7,2,0,1,2,9,0,7,2,1,12,6,5,7,2,0,1,12,6,5,7,2,0,1,7,5,6,0,1,8,1,
  7,5,6,0,1,8,1,6,5,7,2,1,8,1,6,5,7,2,1,8,2,6,0,3,0,0,5,7,1,5,7,2,0,1,8,1,5,7,2,0,1,8,12,0,6,
  3,1,6,5,7,2,1,0,1,6,5,7,2,1,0,1,6,5,7,2,0,1,1,6,3,0,1,2,7,1,6,3,0,2,1,8,1,6,3,0,2,1,8,2,6,
  0,5,7,1,5,7,2,0,1,8,1,5,7,2,0,1,8,12,0,6,4,1,6,5,7,2,1,0,1,6,5,7,2,1,0,1,6,5,7,2,0,1,1,6,4,
  0,1,2,7,1,6,4,0,2,1,8,1,6,4,0,2,1,8,0,5,7,1,5,7,2,0,1,8,1,5,7,2,0,1,8,6]
private theorem hc_13B_14 : checkStream 13 300 10 [[4,3,2,1],[8,2,0],[7,1,0],[0],[0],[7,6],[5],[9,2,5],[1],[7]] [[7,5],[7,6,4,3],[6,4,3],[7,2,1],[7,2,1],[0],[7,2,1],[8,6,4,3,0,1],[7],[]] s_13B_14 = some [] := by rfl
private lemma n_13B_14 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[8,2,0],[7,1,0],[0],[0],[7,6],[5],[9,2,5],[1],[7]] [[7,5],[7,6,4,3],[6,4,3],[7,2,1],[7,2,1],[0],[7,2,1],[8,6,4,3,0,1],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_14

private lemma n_13B_15 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,2,0],[7,1,0],[0],[0],[7,6],[5],[2,5],[1]] [[5],[7,6,4,3],[6,4,3],[2,1],[2,1],[0],[2,1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,3,4,6,8]) rfl (
    StepProof.c4 2 1 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.sub (fun hs' => n_13B_13 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 2 1 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_14 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_13B_16 : List Nat := [
  8,0,6,5,0,1,2,9,0,2,1,0,2,0,0,2,0,2,9,0,6,5,0,6,8,3,2,3,1,0,1,2,9,6,5,1,0,1,2,9,6,8,1,0,2,
  1,8,6,9,4,1,0,1,2,9,6,5,1,0,1,2,9,6,8,1,0,2,1,8,6,9,0,0,3,1,0,1,2,9,6,5,1,0,1,2,9,6,8,1,0,
  2,1,8,6,9,3,1,2,0,1,8,6,5,2,9,7,1,5,6,8,10,9,2,1,5,6,8,1,2,0,1,5,6,8,1,2,0,2,7,0,6,8,1,5,6,
  8,1,2,9,12,1,7,5,6,8,1,2,1,7,5,6,8,1,0,1,7,5,6,8,1,0,0,7,6,1,7,5,6,8,1,2,1,7,6,8,1,2,9,1,7,
  5,6,8,10,9,1,5,6,8,1,2,9,1,5,6,8,1,2,9,7,9,7,2,7,1,5,6,8,1,2,0,1,5,6,8,1,2,0,2,10,0,8,1,2,3,
  1,10,8,6,5,7,0,1,10,8,1,0,2,9,1,10,8,1,0,2,9,2,4,1,10,8,6,5,7,0,1,10,8,1,0,2,9,1,10,8,1,0,2,9,1,
  8,6,7,0,2,9,1,8,6,7,0,2,9,2,6,0,5,7,1,5,7,10,8,1,0,1,5,7,10,8,1,0,0,5,7,1,5,7,0,1,2,9,1,5,7,
  0,1,2,9,1,5,6,8,1,2,9,1,5,6,8,1,2,9,1,5,6,8,1,2,0,1,5,6,8,1,2,0,2,7,0,6,8,1,5,6,8,1,2,9,1,
  5,6,8,1,2,9,2,7,1,5,6,8,1,2,9,1,5,6,8,1,2,9,1,5,6,8,1,2,9,1,5,6,8,1,2,9]
private theorem hc_13B_16 : checkStream 13 300 10 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[8,5],[5],[6,1],[2]] [[8,5],[7,6,4,3],[8,7,6,4,3],[8,2,1],[8,2,1],[0],[2,1],[2,1],[4,3,0,2],[]] s_13B_16 = some [] := by rfl
private lemma n_13B_16 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[8,5],[5],[6,1],[2]] [[8,5],[7,6,4,3],[8,7,6,4,3],[8,2,1],[8,2,1],[0],[2,1],[2,1],[4,3,0,2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_16

private def s_13B_17 : List Nat := [
  8,0,1,2,9,0,2,1,0,2,0,0,2,0,1,2,0,1,8,7,5,2,9,0,7,8,3,2,3,1,0,1,2,9,7,5,1,0,1,2,9,7,8,1,0,
  2,1,8,7,9,4,1,0,1,2,9,7,5,1,0,1,2,9,7,8,1,0,2,1,8,7,9,0,0,3,1,0,1,2,9,7,5,1,0,1,2,9,7,8,1,
  0,2,1,8,7,9,3,2,9,6,1,5,7,8,10,9,2,1,5,7,8,1,2,0,1,5,7,8,1,2,0,2,6,0,7,8,1,5,7,8,1,2,9,12,1,
  6,5,7,8,1,2,1,6,5,7,8,1,0,1,6,5,7,8,1,0,0,6,7,1,6,5,7,8,1,2,1,6,7,8,1,2,9,1,6,5,7,8,10,9,1,
  5,7,8,1,2,9,1,5,7,8,1,2,9,6,9,6,2,6,1,5,7,8,1,2,0,1,5,7,8,1,2,0,2,10,0,8,1,2,3,1,10,8,7,5,6,
  0,1,10,8,1,0,2,9,1,10,8,1,0,2,9,2,4,1,10,8,7,5,6,0,1,10,8,1,0,2,9,1,10,8,1,0,2,9,1,8,7,6,0,2,9,
  1,8,7,6,0,2,9,2,7,0,5,6,1,5,6,10,8,1,0,1,5,6,10,8,1,0,0,5,6,1,5,6,0,1,2,9,1,5,6,0,1,2,9,1,5,
  7,8,1,2,9,1,5,7,8,1,2,9,1,5,7,8,1,2,0,1,5,7,8,1,2,0,2,6,0,7,8,1,5,7,8,1,2,9,1,5,7,8,1,2,9,
  2,6,1,5,7,8,1,2,9,1,5,7,8,1,2,9,1,5,7,8,1,2,9,1,5,7,8,1,2,9]
private theorem hc_13B_17 : checkStream 13 300 10 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[8,5],[7,1],[2]] [[8,5],[7,6,4,3],[8,7,6,4,3],[8,2,1],[8,2,1],[0],[8,2,1],[2,1],[6,4,3,0,2],[]] s_13B_17 = some [] := by rfl
private lemma n_13B_17 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[8,5],[7,1],[2]] [[8,5],[7,6,4,3],[8,7,6,4,3],[8,2,1],[8,2,1],[0],[8,2,1],[2,1],[6,4,3,0,2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_17

private def s_13B_18 : List Nat := [
  7,2,9,0,2,0,1,6,5,7,0,1,8,1,6,5,7,0,1,8,7,1,5,6,9,2,1,0,1,5,6,9,2,1,0,2,12,0,9,2,2,3,1,12,9,
  6,5,7,0,1,12,9,2,0,1,8,1,12,9,2,0,1,8,2,4,1,12,9,6,5,7,0,1,12,9,2,0,1,8,1,12,9,2,0,1,8,1,9,6,5,
  7,0,1,1,9,6,7,0,1,8,1,9,6,7,0,1,8,1,5,6,9,2,1,8,1,5,6,9,2,1,8,2,6,0,5,7,1,5,7,12,9,2,0,1,5,
  7,12,9,2,0,1,5,7,0,2,1,8,1,5,7,0,2,1,8,0,5,7,1,5,6,9,2,1,0,1,5,6,9,2,1,0,2,7,0,5,6,1,5,6,9,
  2,1,8,1,5,6,9,2,1,8,12,1,7,5,6,9,2,1,1,7,5,6,9,2,0,1,7,5,6,9,2,0,1,7,5,6,9,2,1,0,7,6,1,7,6,
  9,2,1,8,1,7,6,9,2,1,8,0,5,6,1,5,6,9,2,1,8,1,5,6,9,2,1,8,7]
private theorem hc_13B_18 : checkStream 13 300 12 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[9,5],[5],[11,10,1],[6,2],[8],[8]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[8,2,1],[8,2,1],[9,7,6,4,3,0,2],[4,3,0,8],[],[]] s_13B_18 = some [] := by rfl
private lemma n_13B_18 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 12 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[9,5],[5],[11,10,1],[6,2],[8],[8]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[8,2,1],[8,2,1],[9,7,6,4,3,0,2],[4,3,0,8],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_18

private def s_13B_19 : List Nat := [
  6,2,9,1,7,5,6,0,1,8,1,7,5,6,0,1,8,6,1,5,7,9,2,1,0,1,5,7,9,2,1,0,2,12,0,9,2,2,3,1,12,9,7,5,6,
  0,1,12,9,2,0,1,8,1,12,9,2,0,1,8,2,4,1,12,9,7,5,6,0,1,12,9,2,0,1,8,1,12,9,2,0,1,8,1,9,7,5,6,0,1,
  1,9,7,6,0,1,8,1,9,7,6,0,1,8,1,5,7,9,2,1,8,1,5,7,9,2,1,8,2,7,0,5,6,1,5,6,12,9,2,0,1,5,6,12,9,
  2,0,1,5,6,0,2,1,8,1,5,6,0,2,1,8,0,5,6,1,5,7,9,2,1,0,1,5,7,9,2,1,0,2,6,1,5,7,9,2,1,8,1,5,7,
  9,2,1,8,12,1,6,5,7,9,2,1,1,6,5,7,9,2,0,1,6,5,7,9,2,0,1,6,5,7,9,2,1,0,6,7,1,6,7,9,2,1,8,1,6,
  7,9,2,1,8,1,5,7,9,2,1,8,1,5,7,9,2,1,8,6]
private theorem hc_13B_19 : checkStream 13 300 12 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[9,5],[11,10,1],[7,2],[8],[8]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[8,2,1],[9,7,6,4,3,0,2],[6,4,3,0,8],[],[]] s_13B_19 = some [] := by rfl
private lemma n_13B_19 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 12 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[9,5],[11,10,1],[7,2],[8],[8]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[8,2,1],[9,7,6,4,3,0,2],[6,4,3,0,8],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_19

private def s_13B_20 : List Nat := [
  9,0,10,8,3,2,3,2,6,0,3,4,0,3,0,2,7,0,6,3,0,6,3,1,5,6,3,0,1,8,1,5,6,3,0,1,8,1,5,6,3,0,2,9,1,
  3,4,0,1,2,9,1,3,0,2,9,10,8,1,3,0,1,8,10,9,2,7,0,3,4,0,3,0,2,6,0,7,3,0,7,3,1,5,7,3,0,1,8,1,5,
  7,3,0,1,8,1,5,7,3,0,2,9,1,3,4,0,1,2,9,1,3,0,2,9,10,8,1,3,0,1,8,10,9,2,4,2,11,0,8,1,1,8,1,2,0,
  3,4,1,8,1,0,4,6,5,1,8,1,2,0,4,3,1,8,1,0,3,10,9,2,11,0,8,1,1,8,1,0,4,7,5,1,8,1,2,0,3,4,1,8,1,
  2,0,4,3,1,8,1,0,3,10,9,0,0,3,1,0,1,2,9,10,8,1,0,2,1,8,10,9,1,0,1,2,9,10,8,1,0,2,1,8,10,9,2,3,0,
  6,5,2,4,0,0,3,2,4,0,0,3,1,0,1,2,9,10,8,1,0,2,1,8,10,9,0,0,3,1,0,1,2,9,10,8,1,0,2,1,8,10,9,1,0,
  1,2,9,10,8,1,0,2,1,8,10,9,2,3,2,4,2,4,0,0,3,0,0,3,1,0,1,2,9,10,8,1,0,2,1,8,10,9,0,0,3,0,0,3,1,
  0,1,2,9,10,8,1,0,2,1,8,10,9,1,0,1,2,9,10,8,1,0,2,1,8,10,9,2,3,0,10,8,0,10,9,1,0,1,2,9,10,8,1,0,2,
  1,8,10,9]
private theorem hc_13B_20 : checkStream 13 300 12 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[5],[11,10,1],[10,2],[9,8],[8]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[7,6,4,3,0,8],[],[]] s_13B_20 = some [] := by rfl
private lemma n_13B_20 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 12 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[5],[11,10,1],[10,2],[9,8],[8]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[7,6,4,3,0,8],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_20

private def s_13B_21 : List Nat := [
  9,3,2,3,2,6,0,3,4,0,3,0,2,7,0,6,3,0,6,3,1,5,6,3,0,1,8,1,5,6,3,0,1,8,1,5,6,3,0,2,9,1,3,0,2,
  9,11,8,1,3,4,0,1,2,9,1,3,0,1,8,11,9,2,7,0,3,4,0,3,0,2,6,0,7,3,0,7,3,1,5,7,3,0,1,8,1,5,7,3,0,
  1,8,1,5,7,3,0,2,9,1,3,0,2,9,11,8,1,3,4,0,1,2,9,1,3,0,1,8,11,9,1,0,1,2,9,11,8,2,4,2,10,0,8,1,1,
  8,1,2,0,3,4,1,8,1,0,4,6,5,1,8,1,2,0,4,3,1,8,1,0,3,11,9,2,10,0,8,1,1,8,1,0,4,7,5,1,8,1,2,0,3,
  4,1,8,1,2,0,4,3,1,8,1,0,3,11,9,1,0,1,2,9,11,8,0,0,3,1,0,2,1,8,11,9,1,0,2,1,8,11,9,2,3,0,6,5,1,
  0,1,2,9,11,8,2,4,0,0,3,2,4,1,0,1,2,9,11,8,0,0,3,1,0,2,1,8,11,9,1,0,1,2,9,11,8,0,0,3,1,0,2,1,8,
  11,9,1,0,2,1,8,11,9,2,3,1,0,1,2,9,11,8,2,4,2,4,0,0,3,1,0,1,2,9,11,8,0,0,3,1,0,2,1,8,11,9,0,0,3,
  1,0,1,2,9,11,8,0,0,3,1,0,2,1,8,11,9,1,0,2,1,8,11,9,1,0,1,2,9,11,8,2,3,0,11,9,1,0,2,1,8,11,9]
private theorem hc_13B_21 : checkStream 13 300 12 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[5],[11,10,1],[11,2],[8],[9,8]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[10,7,6,4,3,0,8],[9],[]] s_13B_21 = some [] := by rfl
private lemma n_13B_21 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 12 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[5],[11,10,1],[11,2],[8],[9,8]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[10,7,6,4,3,0,8],[9],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_21

private def s_13B_22 : List Nat := [
  9]
private theorem hc_13B_22 : checkStream 13 300 13 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[5],[11,10,1],[12,2],[8],[8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[11,10,7,6,4,3,0,8],[9],[9],[]] s_13B_22 = some [] := by rfl
private lemma n_13B_22 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 13 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[5],[11,10,1],[12,2],[8],[8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[11,10,7,6,4,3,0,8],[9],[9],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_22

private lemma n_13B_23 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 12 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[5],[11,10,1],[2],[8],[8]] [[8,5],[7,6,4,3],[8,7,6,4,3],[8,2,1],[8,2,1],[0],[8,2,1],[8,2,1],[9,7,6,4,3,0,2],[8],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 9) (by omega) (by decide) (cs := [0,3,4,6,7,10,11]) rfl (
    StepProof.c4 2 1 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.sub (fun hs' => n_13B_18 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_19 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_20 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_21 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13B_22 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    )    ))

private lemma n_13B_24 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[5],[10,1],[2],[8]] [[8,5],[7,6,4,3],[8,7,6,4,3],[8,2,1],[8,2,1],[0],[8,2,1],[8,2,1],[9,7,6,4,3,0,2],[8],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_13B_23 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_13B_25 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[5],[1],[2]] [[5],[7,6,4,3],[8,7,6,4,3],[2,1],[2,1],[0],[2,1],[2,1],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,3,4,6,7,9]) rfl (
    StepProof.c4 1 2 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_13B_16 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_17 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 2 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_24 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_13B_26 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,2,0],[1,0],[0],[0],[7,6],[5],[5],[1]] [[5],[7,6,4,3],[],[1],[1],[0],[1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,6,7,8]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_13B_12 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_15 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_25 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_13B_27 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[2,0],[1,0],[0],[0],[7,6],[5],[5]] [[5],[],[],[],[],[0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 1) (by omega) (by decide) (cs := [3,4,6,7]) rfl (
    StepProof.c4 2 0 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.sub (fun hs' => n_13B_4 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_9 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13B_26 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_13B_28 : List Nat := [
  6,0,1,3,0,1,0,0,1,0,0,1,3,7,0,3,1,0,3,0,0,3,0,0,5,6,2,2,2,1,0,1,3,7,5,6,1,0,3,1,6,5,7,4,1,
  0,1,3,7,5,6,1,0,3,1,6,5,7,0,0,2,10,0,2,4,1,2,0,3,7,5,6,1,2,0,1,6,5,7,0,2,4,10,1,0,1,3,7,5,6,
  1,0,3,1,6,5,7,2,4,1,0,1,3,7,5,6,1,0,3,1,6,5,7,0,0,2,0,0,2,4]
private theorem hc_13B_28 : checkStream 13 300 8 [[4,3,2,1],[6,3,0],[0],[7,1,0],[0],[7,6],[1,5],[3,5]] [[5],[4,2],[3,1],[6,4,2],[3,1],[0],[3],[]] s_13B_28 = some [] := by rfl
private lemma n_13B_28 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[6,3,0],[0],[7,1,0],[0],[7,6],[1,5],[3,5]] [[5],[4,2],[3,1],[6,4,2],[3,1],[0],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_28

private def s_13B_29 : List Nat := [
  8,0,3,1,0,3,0,0,3,0,2,8,9,0,8,3,1,8,7,5,6,1,0,1,8,7,5,6,1,0,9,2,2,2,1,0,1,6,7,8,9,1,0,1,6,
  7,8,9,4,1,0,1,6,7,8,9,1,0,1,6,7,8,9,0,0,2,1,0,1,6,7,8,9,1,0,1,6,7,8,9,2,8,7,0,6,1,2,2,1,7,
  5,6,1,3,0,1,7,5,6,1,3,8,1,7,5,6,1,3,8,11,1,2,7,5,6,1,3,0,2,0,1,2,7,5,6,1,3,1,2,7,6,1,3,8,1,
  2,7,6,1,3,8,11,2,4,1,7,5,6,1,3,0,1,7,5,6,1,3,8,1,7,5,6,1,3,8,11,1,4,7,5,6,1,3,0,4,0,1,4,7,5,
  6,1,3,1,4,7,6,1,3,8,1,4,7,6,1,3,8,11,1,5,6,1,0,3,8,1,5,6,1,0,3,8,11,2,11,1,7,5,6,1,3,0,1,7,5,
  6,1,3,0,0,0,3,1,7,5,6,1,3,8,1,7,5,6,1,3,8,12,1,11,7,5,6,1,3,0,11,0,0,11,0,1,11,7,5,6,1,3,1,11,7,
  6,1,3,8,1,11,7,6,1,3,8,1,7,5,6,1,3,0,1,7,5,6,1,3,0,1,7,5,6,1,0,3,1,7,5,6,1,3,8,1,7,5,6,1,3,
  8,11]
private theorem hc_13B_29 : checkStream 13 300 9 [[4,3,2,1],[6,3,0],[0],[8,1,0],[0],[7,6],[7,1,5],[6,5],[3]] [[6,5],[4,2],[6,3,1],[7,6,4,2],[6,3,1],[0],[4,2,0,3],[3],[]] s_13B_29 = some [] := by rfl
private lemma n_13B_29 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[6,3,0],[0],[8,1,0],[0],[7,6],[7,1,5],[6,5],[3]] [[6,5],[4,2],[6,3,1],[7,6,4,2],[6,3,1],[0],[4,2,0,3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_29

private def s_13B_30 : List Nat := [
  8,0,3,1,0,3,0,0,3,0,2,8,2,7,0,8,3,1,5,6,9,8,3,0,1,5,6,9,8,3,0,0,5,6,9,0,6,1,1,6,5,7,8,3,0,
  1,6,5,7,8,3,0,0,8,7,10,1,7,5,6,9,8,3,1,7,5,6,1,3,0,1,7,5,6,1,3,0,1,7,5,6,1,0,3,1,7,8,3,1,6,
  9,10,9,0,6,1,1,6,5,7,8,3,0,1,6,5,7,8,3,0,0,6,5,2,7,0,8,3,1,8,10,9,6,1,0,1,8,10,9,6,1,0,1,5,6,
  1,0,3,8,9,1,6,1,0,3,8,7,10,0,8,3,1,8,7,5,6,1,0,1,8,7,5,6,1,0,0,8,7,1,8,3,0,1,6,9,9,10,0,8,3,
  1,8,7,5,6,1,0,1,8,7,5,6,1,0,1,8,3,0,1,6,5,1,8,3,0,1,6,9,1,8,3,0,1,6,9,2,7,1,5,6,9,8,3,1,1,
  5,6,9,8,3,0,1,5,6,9,8,3,0,0,5,6,7,8,1,3,0,1,6,5,7,1,3,0,1,6,5,7,10,1,7,5,6,9,8,3,1,7,5,6,1,
  3,0,1,7,5,6,1,3,0,1,7,5,6,1,3,8,2,10,1,7,5,6,1,3,8,1,7,5,6,1,3,8,8,7,2,7,2,2,0,7,0,2,9,0,2,
  7,0,2,0,1,2,7,0,1,3,8,1,2,7,0,1,3,8,12,0,9,2,1,9,6,5,7,2,0,1,9,2,7,0,1,3,1,9,2,0,1,3,8,1,9,
  2,0,1,3,8,1,7,5,6,1,3,8,1,7,5,6,1,3,8,12,0,2,7,0,2,0,1,2,7,5,6,1,3,1,2,7,0,3,1,6,1,2,7,0,1,
  3,8,1,2,7,0,1,3,8,2,4,0,7,0,2,9,0,4,7,0,4,0,1,4,7,0,1,3,8,1,4,7,0,1,3,8,12,0,9,4,1,9,6,5,7,
  4,0,1,9,4,7,0,1,3,1,9,4,0,1,3,8,1,9,4,0,1,3,8,1,7,5,6,1,3,8,1,7,5,6,1,3,8,12,0,4,7,0,4,0,1,
  4,7,5,6,1,3,1,4,7,0,3,1,6,1,4,7,0,1,3,8,1,4,7,0,1,3,8,0,5,6,1,5,6,1,0,3,8,1,5,6,1,0,3,8,12,
  2,12,0,7,0,0,7,0,0,0,3,2,9,0,6,1,0,12,0,0,12,0,1,6,5,7,0,3,8,1,6,5,7,0,3,8,1,7,5,6,1,3,8,1,7,
  5,6,1,3,8,0,7,0,0,7,0,1,7,5,6,1,0,3,2,9,0,6,1,1,12,7,5,6,1,0,1,12,7,5,6,1,0,1,6,5,7,0,3,8,1,
  6,5,7,0,3,8,1,7,5,6,1,3,8,1,7,5,6,1,3,8,2,7,0,2,0,0,5,6,1,5,6,1,0,3,8,1,5,6,1,0,3,8,12,0,7,
  2,1,7,5,6,1,3,0,1,7,5,6,1,3,0,1,7,5,6,1,0,3,1,7,2,0,3,1,6,1,7,2,0,1,3,8,1,7,2,0,1,3,8,2,7,
  0,5,6,1,5,6,1,0,3,8,1,5,6,1,0,3,8,12,0,7,4,1,7,5,6,1,3,0,1,7,5,6,1,3,0,1,7,5,6,1,0,3,1,7,4,
  0,3,1,6,1,7,4,0,1,3,8,1,7,4,0,1,3,8,0,5,6,1,5,6,1,0,3,8,1,5,6,1,0,3,8,7]
private theorem hc_13B_30 : checkStream 13 300 10 [[4,3,2,1],[6,3,0],[0],[8,1,0],[0],[7,6],[9,1,5],[5],[3],[6]] [[6,5],[4,2],[6,3,1],[7,6,4,2],[6,3,1],[0],[8,7,4,2,0,3],[6,3],[6],[]] s_13B_30 = some [] := by rfl
private lemma n_13B_30 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[6,3,0],[0],[8,1,0],[0],[7,6],[9,1,5],[5],[3],[6]] [[6,5],[4,2],[6,3,1],[7,6,4,2],[6,3,1],[0],[8,7,4,2,0,3],[6,3],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_30

private lemma n_13B_31 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[6,3,0],[0],[8,1,0],[0],[7,6],[1,5],[5],[3]] [[5],[4,2],[3,1],[7,6,4,2],[3,1],[0],[3],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 6) (by omega) (by decide) (cs := [0,2,4,7,8]) rfl (
    StepProof.c4 1 3 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_13B_29 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_30 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_13B_32 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[6,3,0],[0],[1,0],[0],[7,6],[1,5],[5]] [[5],[4,2],[1],[],[1],[0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [2,4,6,7]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.sub (fun hs' => n_13B_28 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13B_31 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_13B_33 : List Nat := [
  6,0,3,1,0,3,0,0,3,0,0,3,1,7,0,1,3,0,1,0,0,1,0,0,5,6,2,2,2,1,0,3,1,7,5,6,1,0,1,3,6,5,7,4,1,
  0,3,1,7,5,6,1,0,1,3,6,5,7,0,0,2,10,0,2,4,1,2,0,1,7,5,6,1,2,0,3,6,5,7,0,2,4,10,1,0,3,1,7,5,6,
  1,0,1,3,6,5,7,2,4,1,0,3,1,7,5,6,1,0,1,3,6,5,7,0,0,2,0,0,2,4]
private theorem hc_13B_33 : checkStream 13 300 8 [[4,3,2,1],[7,3,0],[0],[6,1,0],[0],[7,6],[3,5],[1,5]] [[5],[6,4,2],[3,1],[4,2],[3,1],[0],[1],[]] s_13B_33 = some [] := by rfl
private lemma n_13B_33 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[7,3,0],[0],[6,1,0],[0],[7,6],[3,5],[1,5]] [[5],[6,4,2],[3,1],[4,2],[3,1],[0],[1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_33

private def s_13B_34 : List Nat := [
  8,0,3,1,0,3,0,0,3,0,2,8,9,0,8,3,1,8,6,5,7,1,0,1,8,6,5,7,1,0,9,2,2,2,1,0,1,7,6,8,9,1,0,1,7,
  6,8,9,4,1,0,1,7,6,8,9,1,0,1,7,6,8,9,0,0,2,1,0,1,7,6,8,9,1,0,1,7,6,8,9,2,8,6,0,7,1,2,2,1,6,
  5,7,1,3,0,1,6,5,7,1,3,8,1,6,5,7,1,3,8,11,1,2,6,5,7,1,3,0,2,0,1,2,6,5,7,1,3,1,2,6,7,1,3,8,1,
  2,6,7,1,3,8,11,2,4,1,6,5,7,1,3,0,1,6,5,7,1,3,8,1,6,5,7,1,3,8,11,1,4,6,5,7,1,3,0,4,0,1,4,6,5,
  7,1,3,1,4,6,7,1,3,8,1,4,6,7,1,3,8,11,1,5,7,1,0,3,8,1,5,7,1,0,3,8,11,2,11,1,6,5,7,1,3,0,1,6,5,
  7,1,3,0,0,0,3,1,6,5,7,1,3,8,1,6,5,7,1,3,8,12,1,11,6,5,7,1,3,0,11,0,0,11,0,1,11,6,5,7,1,3,1,11,6,
  7,1,3,8,1,11,6,7,1,3,8,1,6,5,7,1,3,0,1,6,5,7,1,3,0,1,6,5,7,1,0,3,1,6,5,7,1,3,8,1,6,5,7,1,3,
  8,11]
private theorem hc_13B_34 : checkStream 13 300 9 [[4,3,2,1],[7,3,0],[0],[8,1,0],[0],[7,6],[7,5],[6,1,5],[3]] [[7,5],[6,4,2],[7,3,1],[7,6,4,2],[7,3,1],[0],[3,1],[4,2,0,3],[]] s_13B_34 = some [] := by rfl
private lemma n_13B_34 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[7,3,0],[0],[8,1,0],[0],[7,6],[7,5],[6,1,5],[3]] [[7,5],[6,4,2],[7,3,1],[7,6,4,2],[7,3,1],[0],[3,1],[4,2,0,3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_34

private def s_13B_35 : List Nat := [
  8,0,3,1,0,3,0,0,3,0,2,8,2,6,0,8,3,1,5,7,9,8,3,0,1,5,7,9,8,3,0,0,5,7,9,0,7,1,1,7,5,6,8,3,0,
  1,7,5,6,8,3,0,0,8,6,10,1,6,5,7,9,8,3,1,6,5,7,1,3,0,1,6,5,7,1,3,0,1,6,5,7,1,0,3,1,6,8,3,1,7,
  9,10,9,0,7,1,1,7,5,6,8,3,0,1,7,5,6,8,3,0,0,7,5,2,6,0,8,3,1,8,10,9,7,1,0,1,8,10,9,7,1,0,1,5,7,
  1,0,3,8,9,1,7,1,0,3,8,6,10,0,8,3,1,8,6,5,7,1,0,1,8,6,5,7,1,0,0,8,6,1,8,3,0,1,7,9,9,10,0,8,3,
  1,8,6,5,7,1,0,1,8,6,5,7,1,0,1,8,3,0,1,7,5,1,8,3,0,1,7,9,1,8,3,0,1,7,9,2,6,1,5,7,9,8,3,1,1,
  5,7,9,8,3,0,1,5,7,9,8,3,0,0,5,7,6,8,1,3,0,1,7,5,6,1,3,0,1,7,5,6,10,1,6,5,7,9,8,3,1,6,5,7,1,
  3,0,1,6,5,7,1,3,0,1,6,5,7,1,3,8,2,10,1,6,5,7,1,3,8,1,6,5,7,1,3,8,8,6,2,6,2,2,0,6,0,2,9,0,2,
  6,0,2,0,1,2,6,0,1,3,8,1,2,6,0,1,3,8,12,0,9,2,1,9,7,5,6,2,0,1,9,2,6,0,1,3,1,9,2,0,1,3,8,1,9,
  2,0,1,3,8,1,6,5,7,1,3,8,1,6,5,7,1,3,8,12,0,2,6,0,2,0,1,2,6,5,7,1,3,1,2,6,0,3,1,7,1,2,6,0,1,
  3,8,1,2,6,0,1,3,8,2,4,0,6,0,2,9,0,4,6,0,4,0,1,4,6,0,1,3,8,1,4,6,0,1,3,8,12,0,9,4,1,9,7,5,6,
  4,0,1,9,4,6,0,1,3,1,9,4,0,1,3,8,1,9,4,0,1,3,8,1,6,5,7,1,3,8,1,6,5,7,1,3,8,12,0,4,6,0,4,0,1,
  4,6,5,7,1,3,1,4,6,0,3,1,7,1,4,6,0,1,3,8,1,4,6,0,1,3,8,0,5,7,1,5,7,1,0,3,8,1,5,7,1,0,3,8,12,
  2,12,0,6,0,0,6,0,0,0,3,2,9,0,7,1,0,12,0,0,12,0,1,7,5,6,0,3,8,1,7,5,6,0,3,8,1,6,5,7,1,3,8,1,6,
  5,7,1,3,8,0,6,0,0,6,0,1,6,5,7,1,0,3,2,9,0,7,1,1,12,6,5,7,1,0,1,12,6,5,7,1,0,1,7,5,6,0,3,8,1,
  7,5,6,0,3,8,1,6,5,7,1,3,8,1,6,5,7,1,3,8,2,6,0,2,0,0,5,7,1,5,7,1,0,3,8,1,5,7,1,0,3,8,12,0,6,
  2,1,6,5,7,1,3,0,1,6,5,7,1,3,0,1,6,5,7,1,0,3,1,6,2,0,3,1,7,1,6,2,0,1,3,8,1,6,2,0,1,3,8,2,6,
  0,5,7,1,5,7,1,0,3,8,1,5,7,1,0,3,8,12,0,6,4,1,6,5,7,1,3,0,1,6,5,7,1,3,0,1,6,5,7,1,0,3,1,6,4,
  0,3,1,7,1,6,4,0,1,3,8,1,6,4,0,1,3,8,0,5,7,1,5,7,1,0,3,8,1,5,7,1,0,3,8,6]
private theorem hc_13B_35 : checkStream 13 300 10 [[4,3,2,1],[7,3,0],[0],[8,1,0],[0],[7,6],[5],[9,1,5],[3],[7]] [[7,5],[6,4,2],[7,3,1],[7,6,4,2],[7,3,1],[0],[7,3,1],[8,6,4,2,0,3],[7],[]] s_13B_35 = some [] := by rfl
private lemma n_13B_35 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[7,3,0],[0],[8,1,0],[0],[7,6],[5],[9,1,5],[3],[7]] [[7,5],[6,4,2],[7,3,1],[7,6,4,2],[7,3,1],[0],[7,3,1],[8,6,4,2,0,3],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_35

private lemma n_13B_36 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[7,3,0],[0],[8,1,0],[0],[7,6],[5],[1,5],[3]] [[5],[6,4,2],[3,1],[7,6,4,2],[3,1],[0],[3,1],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,2,4,6,8]) rfl (
    StepProof.c4 1 3 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_13B_34 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_35 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_13B_37 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[7,3,0],[0],[1,0],[0],[7,6],[5],[1,5]] [[5],[6,4,2],[1],[],[1],[0],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [2,4,6,7]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_13B_33 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_36 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_13B_38 : List Nat := [
  8,0,1,3,0,1,0,0,1,0,2,8,9,0,8,1,1,8,7,5,6,3,0,1,8,7,5,6,3,0,9,2,2,2,1,0,3,6,7,8,9,1,0,3,6,
  7,8,9,4,1,0,3,6,7,8,9,1,0,3,6,7,8,9,0,0,2,1,0,3,6,7,8,9,1,0,3,6,7,8,9,2,8,7,0,6,3,2,2,1,7,
  5,6,3,1,0,1,7,5,6,3,1,8,1,7,5,6,3,1,8,11,1,2,7,5,6,3,1,0,2,0,1,2,7,5,6,3,1,1,2,7,6,3,1,8,1,
  2,7,6,3,1,8,11,2,4,1,7,5,6,3,1,0,1,7,5,6,3,1,8,1,7,5,6,3,1,8,11,1,4,7,5,6,3,1,0,4,0,1,4,7,5,
  6,3,1,1,4,7,6,3,1,8,1,4,7,6,3,1,8,11,1,5,6,3,0,1,8,1,5,6,3,0,1,8,11,2,11,1,7,5,6,3,1,0,1,7,5,
  6,3,1,0,0,0,1,1,7,5,6,3,1,8,1,7,5,6,3,1,8,12,1,11,7,5,6,3,1,0,11,0,0,11,0,1,11,7,5,6,3,1,1,11,7,
  6,3,1,8,1,11,7,6,3,1,8,1,7,5,6,3,1,0,1,7,5,6,3,1,0,1,7,5,6,3,0,1,1,7,5,6,3,1,8,1,7,5,6,3,1,
  8,11]
private theorem hc_13B_38 : checkStream 13 300 9 [[4,3,2,1],[8,3,0],[0],[6,1,0],[0],[7,6],[7,3,5],[6,5],[1]] [[6,5],[7,6,4,2],[6,3,1],[4,2],[6,3,1],[0],[4,2,0,1],[1],[]] s_13B_38 = some [] := by rfl
private lemma n_13B_38 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,3,0],[0],[6,1,0],[0],[7,6],[7,3,5],[6,5],[1]] [[6,5],[7,6,4,2],[6,3,1],[4,2],[6,3,1],[0],[4,2,0,1],[1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_38

private def s_13B_39 : List Nat := [
  8,0,1,3,0,1,0,0,1,0,2,8,2,7,0,8,1,1,5,6,9,8,1,0,1,5,6,9,8,1,0,0,5,6,9,0,6,3,1,6,5,7,8,1,0,
  1,6,5,7,8,1,0,0,8,7,10,1,7,5,6,9,8,1,1,7,5,6,3,1,0,1,7,5,6,3,1,0,1,7,5,6,3,0,1,1,7,8,1,3,6,
  9,10,9,0,6,3,1,6,5,7,8,1,0,1,6,5,7,8,1,0,0,6,5,2,7,0,8,1,1,8,10,9,6,3,0,1,8,10,9,6,3,0,1,5,6,
  3,0,1,8,9,1,6,3,0,1,8,7,10,0,8,1,1,8,7,5,6,3,0,1,8,7,5,6,3,0,0,8,7,1,8,1,0,3,6,9,9,10,0,8,1,
  1,8,7,5,6,3,0,1,8,7,5,6,3,0,1,8,1,0,3,6,5,1,8,1,0,3,6,9,1,8,1,0,3,6,9,2,7,1,5,6,9,8,1,3,1,
  5,6,9,8,1,0,1,5,6,9,8,1,0,0,5,6,7,8,1,1,0,3,6,5,7,1,1,0,3,6,5,7,10,1,7,5,6,9,8,1,1,7,5,6,3,
  1,0,1,7,5,6,3,1,0,1,7,5,6,3,1,8,2,10,1,7,5,6,3,1,8,1,7,5,6,3,1,8,8,7,2,7,2,2,0,7,0,2,9,0,2,
  7,0,2,0,1,2,7,0,3,1,8,1,2,7,0,3,1,8,12,0,9,2,1,9,6,5,7,2,0,1,9,2,7,0,3,1,1,9,2,0,3,1,8,1,9,
  2,0,3,1,8,1,7,5,6,3,1,8,1,7,5,6,3,1,8,12,0,2,7,0,2,0,1,2,7,5,6,3,1,1,2,7,0,1,3,6,1,2,7,0,3,
  1,8,1,2,7,0,3,1,8,2,4,0,7,0,2,9,0,4,7,0,4,0,1,4,7,0,3,1,8,1,4,7,0,3,1,8,12,0,9,4,1,9,6,5,7,
  4,0,1,9,4,7,0,3,1,1,9,4,0,3,1,8,1,9,4,0,3,1,8,1,7,5,6,3,1,8,1,7,5,6,3,1,8,12,0,4,7,0,4,0,1,
  4,7,5,6,3,1,1,4,7,0,1,3,6,1,4,7,0,3,1,8,1,4,7,0,3,1,8,0,5,6,1,5,6,3,0,1,8,1,5,6,3,0,1,8,12,
  2,12,0,7,0,0,7,0,0,0,1,2,9,0,6,3,0,12,0,0,12,0,1,6,5,7,0,1,8,1,6,5,7,0,1,8,1,7,5,6,3,1,8,1,7,
  5,6,3,1,8,0,7,0,0,7,0,1,7,5,6,3,0,1,2,9,0,6,3,1,12,7,5,6,3,0,1,12,7,5,6,3,0,1,6,5,7,0,1,8,1,
  6,5,7,0,1,8,1,7,5,6,3,1,8,1,7,5,6,3,1,8,2,7,0,2,0,0,5,6,1,5,6,3,0,1,8,1,5,6,3,0,1,8,12,0,7,
  2,1,7,5,6,3,1,0,1,7,5,6,3,1,0,1,7,5,6,3,0,1,1,7,2,0,1,3,6,1,7,2,0,3,1,8,1,7,2,0,3,1,8,2,7,
  0,5,6,1,5,6,3,0,1,8,1,5,6,3,0,1,8,12,0,7,4,1,7,5,6,3,1,0,1,7,5,6,3,1,0,1,7,5,6,3,0,1,1,7,4,
  0,1,3,6,1,7,4,0,3,1,8,1,7,4,0,3,1,8,0,5,6,1,5,6,3,0,1,8,1,5,6,3,0,1,8,7]
private theorem hc_13B_39 : checkStream 13 300 10 [[4,3,2,1],[8,3,0],[0],[6,1,0],[0],[7,6],[9,3,5],[5],[1],[6]] [[6,5],[7,6,4,2],[6,3,1],[4,2],[6,3,1],[0],[8,7,4,2,0,1],[6,1],[6],[]] s_13B_39 = some [] := by rfl
private lemma n_13B_39 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[8,3,0],[0],[6,1,0],[0],[7,6],[9,3,5],[5],[1],[6]] [[6,5],[7,6,4,2],[6,3,1],[4,2],[6,3,1],[0],[8,7,4,2,0,1],[6,1],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_39

private lemma n_13B_40 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,3,0],[0],[6,1,0],[0],[7,6],[3,5],[5],[1]] [[5],[7,6,4,2],[3,1],[4,2],[3,1],[0],[1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 6) (by omega) (by decide) (cs := [0,2,4,7,8]) rfl (
    StepProof.c4 3 1 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.sub (fun hs' => n_13B_38 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 3 1 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_39 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_13B_41 : List Nat := [
  8,0,1,3,0,1,0,0,1,0,2,8,9,0,8,1,1,8,6,5,7,3,0,1,8,6,5,7,3,0,9,2,2,2,1,0,3,7,6,8,9,1,0,3,7,
  6,8,9,4,1,0,3,7,6,8,9,1,0,3,7,6,8,9,0,0,2,1,0,3,7,6,8,9,1,0,3,7,6,8,9,2,8,6,0,7,3,2,2,1,6,
  5,7,3,1,0,1,6,5,7,3,1,8,1,6,5,7,3,1,8,11,1,2,6,5,7,3,1,0,2,0,1,2,6,5,7,3,1,1,2,6,7,3,1,8,1,
  2,6,7,3,1,8,11,2,4,1,6,5,7,3,1,0,1,6,5,7,3,1,8,1,6,5,7,3,1,8,11,1,4,6,5,7,3,1,0,4,0,1,4,6,5,
  7,3,1,1,4,6,7,3,1,8,1,4,6,7,3,1,8,11,1,5,7,3,0,1,8,1,5,7,3,0,1,8,11,2,11,1,6,5,7,3,1,0,1,6,5,
  7,3,1,0,0,0,1,1,6,5,7,3,1,8,1,6,5,7,3,1,8,12,1,11,6,5,7,3,1,0,11,0,0,11,0,1,11,6,5,7,3,1,1,11,6,
  7,3,1,8,1,11,6,7,3,1,8,1,6,5,7,3,1,0,1,6,5,7,3,1,0,1,6,5,7,3,0,1,1,6,5,7,3,1,8,1,6,5,7,3,1,
  8,11]
private theorem hc_13B_41 : checkStream 13 300 9 [[4,3,2,1],[8,3,0],[0],[7,1,0],[0],[7,6],[7,5],[6,3,5],[1]] [[7,5],[7,6,4,2],[7,3,1],[6,4,2],[7,3,1],[0],[3,1],[4,2,0,1],[]] s_13B_41 = some [] := by rfl
private lemma n_13B_41 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,3,0],[0],[7,1,0],[0],[7,6],[7,5],[6,3,5],[1]] [[7,5],[7,6,4,2],[7,3,1],[6,4,2],[7,3,1],[0],[3,1],[4,2,0,1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_41

private def s_13B_42 : List Nat := [
  8,0,1,3,0,1,0,0,1,0,2,8,2,6,0,8,1,1,5,7,9,8,1,0,1,5,7,9,8,1,0,0,5,7,9,0,7,3,1,7,5,6,8,1,0,
  1,7,5,6,8,1,0,0,8,6,10,1,6,5,7,9,8,1,1,6,5,7,3,1,0,1,6,5,7,3,1,0,1,6,5,7,3,0,1,1,6,8,1,3,7,
  9,10,9,0,7,3,1,7,5,6,8,1,0,1,7,5,6,8,1,0,0,7,5,2,6,0,8,1,1,8,10,9,7,3,0,1,8,10,9,7,3,0,1,5,7,
  3,0,1,8,9,1,7,3,0,1,8,6,10,0,8,1,1,8,6,5,7,3,0,1,8,6,5,7,3,0,0,8,6,1,8,1,0,3,7,9,9,10,0,8,1,
  1,8,6,5,7,3,0,1,8,6,5,7,3,0,1,8,1,0,3,7,5,1,8,1,0,3,7,9,1,8,1,0,3,7,9,2,6,1,5,7,9,8,1,3,1,
  5,7,9,8,1,0,1,5,7,9,8,1,0,0,5,7,6,8,1,1,0,3,7,5,6,1,1,0,3,7,5,6,10,1,6,5,7,9,8,1,1,6,5,7,3,
  1,0,1,6,5,7,3,1,0,1,6,5,7,3,1,8,2,10,1,6,5,7,3,1,8,1,6,5,7,3,1,8,8,6,2,6,2,2,0,6,0,2,9,0,2,
  6,0,2,0,1,2,6,0,3,1,8,1,2,6,0,3,1,8,12,0,9,2,1,9,7,5,6,2,0,1,9,2,6,0,3,1,1,9,2,0,3,1,8,1,9,
  2,0,3,1,8,1,6,5,7,3,1,8,1,6,5,7,3,1,8,12,0,2,6,0,2,0,1,2,6,5,7,3,1,1,2,6,0,1,3,7,1,2,6,0,3,
  1,8,1,2,6,0,3,1,8,2,4,0,6,0,2,9,0,4,6,0,4,0,1,4,6,0,3,1,8,1,4,6,0,3,1,8,12,0,9,4,1,9,7,5,6,
  4,0,1,9,4,6,0,3,1,1,9,4,0,3,1,8,1,9,4,0,3,1,8,1,6,5,7,3,1,8,1,6,5,7,3,1,8,12,0,4,6,0,4,0,1,
  4,6,5,7,3,1,1,4,6,0,1,3,7,1,4,6,0,3,1,8,1,4,6,0,3,1,8,0,5,7,1,5,7,3,0,1,8,1,5,7,3,0,1,8,12,
  2,12,0,6,0,0,6,0,0,0,1,2,9,0,7,3,0,12,0,0,12,0,1,7,5,6,0,1,8,1,7,5,6,0,1,8,1,6,5,7,3,1,8,1,6,
  5,7,3,1,8,0,6,0,0,6,0,1,6,5,7,3,0,1,2,9,0,7,3,1,12,6,5,7,3,0,1,12,6,5,7,3,0,1,7,5,6,0,1,8,1,
  7,5,6,0,1,8,1,6,5,7,3,1,8,1,6,5,7,3,1,8,2,6,0,2,0,0,5,7,1,5,7,3,0,1,8,1,5,7,3,0,1,8,12,0,6,
  2,1,6,5,7,3,1,0,1,6,5,7,3,1,0,1,6,5,7,3,0,1,1,6,2,0,1,3,7,1,6,2,0,3,1,8,1,6,2,0,3,1,8,2,6,
  0,5,7,1,5,7,3,0,1,8,1,5,7,3,0,1,8,12,0,6,4,1,6,5,7,3,1,0,1,6,5,7,3,1,0,1,6,5,7,3,0,1,1,6,4,
  0,1,3,7,1,6,4,0,3,1,8,1,6,4,0,3,1,8,0,5,7,1,5,7,3,0,1,8,1,5,7,3,0,1,8,6]
private theorem hc_13B_42 : checkStream 13 300 10 [[4,3,2,1],[8,3,0],[0],[7,1,0],[0],[7,6],[5],[9,3,5],[1],[7]] [[7,5],[7,6,4,2],[7,3,1],[6,4,2],[7,3,1],[0],[7,3,1],[8,6,4,2,0,1],[7],[]] s_13B_42 = some [] := by rfl
private lemma n_13B_42 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[8,3,0],[0],[7,1,0],[0],[7,6],[5],[9,3,5],[1],[7]] [[7,5],[7,6,4,2],[7,3,1],[6,4,2],[7,3,1],[0],[7,3,1],[8,6,4,2,0,1],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_42

private lemma n_13B_43 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,3,0],[0],[7,1,0],[0],[7,6],[5],[3,5],[1]] [[5],[7,6,4,2],[3,1],[6,4,2],[3,1],[0],[3,1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,2,4,6,8]) rfl (
    StepProof.c4 3 1 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.sub (fun hs' => n_13B_41 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 3 1 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_42 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_13B_44 : List Nat := [
  8,0,6,5,0,1,3,9,0,3,1,0,3,0,0,3,0,2,9,0,6,5,0,6,8,2,2,2,1,0,1,3,9,6,5,1,0,1,3,9,6,8,1,0,3,
  1,8,6,9,4,1,0,1,3,9,6,5,1,0,1,3,9,6,8,1,0,3,1,8,6,9,0,0,2,1,0,1,3,9,6,5,1,0,1,3,9,6,8,1,0,
  3,1,8,6,9,2,1,3,0,1,8,6,5,2,9,7,1,5,6,8,10,9,3,1,5,6,8,1,3,0,1,5,6,8,1,3,0,2,7,0,6,8,1,5,6,
  8,1,3,9,12,1,7,5,6,8,1,3,1,7,5,6,8,1,0,1,7,5,6,8,1,0,0,7,6,1,7,5,6,8,1,3,1,7,6,8,1,3,9,1,7,
  5,6,8,10,9,1,5,6,8,1,3,9,1,5,6,8,1,3,9,7,9,7,2,7,1,5,6,8,1,3,0,1,5,6,8,1,3,0,2,10,0,8,1,2,2,
  1,10,8,6,5,7,0,1,10,8,1,0,3,9,1,10,8,1,0,3,9,2,4,1,10,8,6,5,7,0,1,10,8,1,0,3,9,1,10,8,1,0,3,9,1,
  8,6,7,0,3,9,1,8,6,7,0,3,9,2,6,0,5,7,1,5,7,10,8,1,0,1,5,7,10,8,1,0,0,5,7,1,5,7,0,1,3,9,1,5,7,
  0,1,3,9,1,5,6,8,1,3,9,1,5,6,8,1,3,9,1,5,6,8,1,3,0,1,5,6,8,1,3,0,2,7,0,6,8,1,5,6,8,1,3,9,1,
  5,6,8,1,3,9,2,7,1,5,6,8,1,3,9,1,5,6,8,1,3,9,1,5,6,8,1,3,9,1,5,6,8,1,3,9]
private theorem hc_13B_44 : checkStream 13 300 10 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[8,5],[5],[6,1],[3]] [[8,5],[7,6,4,2],[8,3,1],[8,7,6,4,2],[8,3,1],[0],[3,1],[3,1],[4,2,0,3],[]] s_13B_44 = some [] := by rfl
private lemma n_13B_44 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[8,5],[5],[6,1],[3]] [[8,5],[7,6,4,2],[8,3,1],[8,7,6,4,2],[8,3,1],[0],[3,1],[3,1],[4,2,0,3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_44

private def s_13B_45 : List Nat := [
  8,0,1,3,9,0,3,1,0,3,0,0,3,0,1,3,0,1,8,7,5,2,9,0,7,8,2,2,2,1,0,1,3,9,7,5,1,0,1,3,9,7,8,1,0,
  3,1,8,7,9,4,1,0,1,3,9,7,5,1,0,1,3,9,7,8,1,0,3,1,8,7,9,0,0,2,1,0,1,3,9,7,5,1,0,1,3,9,7,8,1,
  0,3,1,8,7,9,2,2,9,6,1,5,7,8,10,9,3,1,5,7,8,1,3,0,1,5,7,8,1,3,0,2,6,0,7,8,1,5,7,8,1,3,9,12,1,
  6,5,7,8,1,3,1,6,5,7,8,1,0,1,6,5,7,8,1,0,0,6,7,1,6,5,7,8,1,3,1,6,7,8,1,3,9,1,6,5,7,8,10,9,1,
  5,7,8,1,3,9,1,5,7,8,1,3,9,6,9,6,2,6,1,5,7,8,1,3,0,1,5,7,8,1,3,0,2,10,0,8,1,2,2,1,10,8,7,5,6,
  0,1,10,8,1,0,3,9,1,10,8,1,0,3,9,2,4,1,10,8,7,5,6,0,1,10,8,1,0,3,9,1,10,8,1,0,3,9,1,8,7,6,0,3,9,
  1,8,7,6,0,3,9,2,7,0,5,6,1,5,6,10,8,1,0,1,5,6,10,8,1,0,0,5,6,1,5,6,0,1,3,9,1,5,6,0,1,3,9,1,5,
  7,8,1,3,9,1,5,7,8,1,3,9,1,5,7,8,1,3,0,1,5,7,8,1,3,0,2,6,0,7,8,1,5,7,8,1,3,9,1,5,7,8,1,3,9,
  2,6,1,5,7,8,1,3,9,1,5,7,8,1,3,9,1,5,7,8,1,3,9,1,5,7,8,1,3,9]
private theorem hc_13B_45 : checkStream 13 300 10 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[8,5],[7,1],[3]] [[8,5],[7,6,4,2],[8,3,1],[8,7,6,4,2],[8,3,1],[0],[8,3,1],[3,1],[6,4,2,0,3],[]] s_13B_45 = some [] := by rfl
private lemma n_13B_45 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[8,5],[7,1],[3]] [[8,5],[7,6,4,2],[8,3,1],[8,7,6,4,2],[8,3,1],[0],[8,3,1],[3,1],[6,4,2,0,3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_45

private def s_13B_46 : List Nat := [
  7,2,9,0,3,0,1,6,5,7,0,1,8,1,6,5,7,0,1,8,7,1,5,6,9,3,1,0,1,5,6,9,3,1,0,2,12,0,9,3,2,2,1,12,9,
  6,5,7,0,1,12,9,3,0,1,8,1,12,9,3,0,1,8,2,4,1,12,9,6,5,7,0,1,12,9,3,0,1,8,1,12,9,3,0,1,8,1,9,6,5,
  7,0,1,1,9,6,7,0,1,8,1,9,6,7,0,1,8,1,5,6,9,3,1,8,1,5,6,9,3,1,8,2,6,0,5,7,1,5,7,12,9,3,0,1,5,
  7,12,9,3,0,1,5,7,0,3,1,8,1,5,7,0,3,1,8,0,5,7,1,5,6,9,3,1,0,1,5,6,9,3,1,0,2,7,0,5,6,1,5,6,9,
  3,1,8,1,5,6,9,3,1,8,12,1,7,5,6,9,3,1,1,7,5,6,9,3,0,1,7,5,6,9,3,0,1,7,5,6,9,3,1,0,7,6,1,7,6,
  9,3,1,8,1,7,6,9,3,1,8,0,5,6,1,5,6,9,3,1,8,1,5,6,9,3,1,8,7]
private theorem hc_13B_46 : checkStream 13 300 12 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[9,5],[5],[11,10,1],[6,3],[8],[8]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[8,3,1],[8,3,1],[9,7,6,4,2,0,3],[4,2,0,8],[],[]] s_13B_46 = some [] := by rfl
private lemma n_13B_46 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 12 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[9,5],[5],[11,10,1],[6,3],[8],[8]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[8,3,1],[8,3,1],[9,7,6,4,2,0,3],[4,2,0,8],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_46

private def s_13B_47 : List Nat := [
  6,2,9,1,7,5,6,0,1,8,1,7,5,6,0,1,8,6,1,5,7,9,3,1,0,1,5,7,9,3,1,0,2,12,0,9,3,2,2,1,12,9,7,5,6,
  0,1,12,9,3,0,1,8,1,12,9,3,0,1,8,2,4,1,12,9,7,5,6,0,1,12,9,3,0,1,8,1,12,9,3,0,1,8,1,9,7,5,6,0,1,
  1,9,7,6,0,1,8,1,9,7,6,0,1,8,1,5,7,9,3,1,8,1,5,7,9,3,1,8,2,7,0,5,6,1,5,6,12,9,3,0,1,5,6,12,9,
  3,0,1,5,6,0,3,1,8,1,5,6,0,3,1,8,0,5,6,1,5,7,9,3,1,0,1,5,7,9,3,1,0,2,6,1,5,7,9,3,1,8,1,5,7,
  9,3,1,8,12,1,6,5,7,9,3,1,1,6,5,7,9,3,0,1,6,5,7,9,3,0,1,6,5,7,9,3,1,0,6,7,1,6,7,9,3,1,8,1,6,
  7,9,3,1,8,1,5,7,9,3,1,8,1,5,7,9,3,1,8,6]
private theorem hc_13B_47 : checkStream 13 300 12 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[9,5],[11,10,1],[7,3],[8],[8]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[8,3,1],[9,7,6,4,2,0,3],[6,4,2,0,8],[],[]] s_13B_47 = some [] := by rfl
private lemma n_13B_47 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 12 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[9,5],[11,10,1],[7,3],[8],[8]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[8,3,1],[9,7,6,4,2,0,3],[6,4,2,0,8],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_47

private def s_13B_48 : List Nat := [
  9,0,10,8,2,2,2,2,6,0,2,4,0,2,0,2,7,0,6,2,0,6,2,1,5,6,2,0,1,8,1,5,6,2,0,1,8,1,5,6,2,0,3,9,1,
  2,4,0,1,3,9,1,2,0,3,9,10,8,1,2,0,1,8,10,9,2,7,0,2,4,0,2,0,2,6,0,7,2,0,7,2,1,5,7,2,0,1,8,1,5,
  7,2,0,1,8,1,5,7,2,0,3,9,1,2,4,0,1,3,9,1,2,0,3,9,10,8,1,2,0,1,8,10,9,2,4,2,11,0,8,1,1,8,1,3,0,
  2,4,1,8,1,0,4,6,5,1,8,1,3,0,4,2,1,8,1,0,2,10,9,2,11,0,8,1,1,8,1,0,4,7,5,1,8,1,3,0,2,4,1,8,1,
  3,0,4,2,1,8,1,0,2,10,9,0,0,2,1,0,1,3,9,10,8,1,0,3,1,8,10,9,1,0,1,3,9,10,8,1,0,3,1,8,10,9,2,2,0,
  6,5,2,4,0,0,2,2,4,0,0,2,1,0,1,3,9,10,8,1,0,3,1,8,10,9,0,0,2,1,0,1,3,9,10,8,1,0,3,1,8,10,9,1,0,
  1,3,9,10,8,1,0,3,1,8,10,9,2,2,2,4,2,4,0,0,2,0,0,2,1,0,1,3,9,10,8,1,0,3,1,8,10,9,0,0,2,0,0,2,1,
  0,1,3,9,10,8,1,0,3,1,8,10,9,1,0,1,3,9,10,8,1,0,3,1,8,10,9,2,2,0,10,8,0,10,9,1,0,1,3,9,10,8,1,0,3,
  1,8,10,9]
private theorem hc_13B_48 : checkStream 13 300 12 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[10,3],[9,8],[8]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[7,6,4,2,0,8],[],[]] s_13B_48 = some [] := by rfl
private lemma n_13B_48 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 12 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[10,3],[9,8],[8]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[7,6,4,2,0,8],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_48

private def s_13B_49 : List Nat := [
  9,2,2,2,2,6,0,2,4,0,2,0,2,7,0,6,2,0,6,2,1,5,6,2,0,1,8,1,5,6,2,0,1,8,1,5,6,2,0,3,9,1,2,0,3,
  9,11,8,1,2,4,0,1,3,9,1,2,0,1,8,11,9,2,7,0,2,4,0,2,0,2,6,0,7,2,0,7,2,1,5,7,2,0,1,8,1,5,7,2,0,
  1,8,1,5,7,2,0,3,9,1,2,0,3,9,11,8,1,2,4,0,1,3,9,1,2,0,1,8,11,9,1,0,1,3,9,11,8,2,4,2,10,0,8,1,1,
  8,1,3,0,2,4,1,8,1,0,4,6,5,1,8,1,3,0,4,2,1,8,1,0,2,11,9,2,10,0,8,1,1,8,1,0,4,7,5,1,8,1,3,0,2,
  4,1,8,1,3,0,4,2,1,8,1,0,2,11,9,1,0,1,3,9,11,8,0,0,2,1,0,3,1,8,11,9,1,0,3,1,8,11,9,2,2,0,6,5,1,
  0,1,3,9,11,8,2,4,0,0,2,2,4,1,0,1,3,9,11,8,0,0,2,1,0,3,1,8,11,9,1,0,1,3,9,11,8,0,0,2,1,0,3,1,8,
  11,9,1,0,3,1,8,11,9,2,2,1,0,1,3,9,11,8,2,4,2,4,0,0,2,1,0,1,3,9,11,8,0,0,2,1,0,3,1,8,11,9,0,0,2,
  1,0,1,3,9,11,8,0,0,2,1,0,3,1,8,11,9,1,0,3,1,8,11,9,1,0,1,3,9,11,8,2,2,0,11,9,1,0,3,1,8,11,9]
private theorem hc_13B_49 : checkStream 13 300 12 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[11,3],[8],[9,8]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[10,7,6,4,2,0,8],[9],[]] s_13B_49 = some [] := by rfl
private lemma n_13B_49 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 12 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[11,3],[8],[9,8]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[10,7,6,4,2,0,8],[9],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_49

private def s_13B_50 : List Nat := [
  9]
private theorem hc_13B_50 : checkStream 13 300 13 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[12,3],[8],[8],[9]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[11,10,7,6,4,2,0,8],[9],[9],[]] s_13B_50 = some [] := by rfl
private lemma n_13B_50 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 13 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[12,3],[8],[8],[9]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[11,10,7,6,4,2,0,8],[9],[9],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_50

private lemma n_13B_51 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 12 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[3],[8],[8]] [[8,5],[7,6,4,2],[8,3,1],[8,7,6,4,2],[8,3,1],[0],[8,3,1],[8,3,1],[9,7,6,4,2,0,3],[8],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 9) (by omega) (by decide) (cs := [0,2,4,6,7,10,11]) rfl (
    StepProof.c4 3 1 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.sub (fun hs' => n_13B_46 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_47 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_48 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_49 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13B_50 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    )    ))

private lemma n_13B_52 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[5],[10,1],[3],[8]] [[8,5],[7,6,4,2],[8,3,1],[8,7,6,4,2],[8,3,1],[0],[8,3,1],[8,3,1],[9,7,6,4,2,0,3],[8],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_13B_51 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_13B_53 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[5],[1],[3]] [[5],[7,6,4,2],[3,1],[8,7,6,4,2],[3,1],[0],[3,1],[3,1],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,2,4,6,7,9]) rfl (
    StepProof.c4 1 3 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_13B_44 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_45 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_52 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_13B_54 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,3,0],[0],[1,0],[0],[7,6],[5],[5],[1]] [[5],[7,6,4,2],[1],[],[1],[0],[1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [2,4,6,7,8]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_13B_40 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_43 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_53 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_13B_55 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[3,0],[0],[1,0],[0],[7,6],[5],[5]] [[5],[2],[1],[],[],[0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 1) (by omega) (by decide) (cs := [4,6,7]) rfl (
    StepProof.c4 3 0 rfl (
    StepProof.sub (fun hs' => n_13B_32 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_37 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13B_54 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    ))

private def s_13B_56 : List Nat := [
  6,0,1,4,0,1,0,0,1,0,0,1,4,7,0,4,1,0,4,0,0,4,0,0,5,6,2,2,2,1,0,1,4,7,5,6,1,0,4,1,6,5,7,3,1,
  0,1,4,7,5,6,1,0,4,1,6,5,7,0,0,2,10,0,2,3,1,2,0,4,7,5,6,1,2,0,1,6,5,7,0,2,3,10,1,0,1,4,7,5,6,
  1,0,4,1,6,5,7,2,3,1,0,1,4,7,5,6,1,0,4,1,6,5,7,0,0,2,0,0,2,3]
private theorem hc_13B_56 : checkStream 13 300 8 [[4,3,2,1],[6,4,0],[0],[0],[7,1,0],[7,6],[1,5],[4,5]] [[5],[3,2],[4,1],[4,1],[6,3,2],[0],[4],[]] s_13B_56 = some [] := by rfl
private lemma n_13B_56 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[6,4,0],[0],[0],[7,1,0],[7,6],[1,5],[4,5]] [[5],[3,2],[4,1],[4,1],[6,3,2],[0],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_56

private def s_13B_57 : List Nat := [
  8,0,4,1,0,4,0,0,4,0,2,8,9,0,8,4,1,8,7,5,6,1,0,1,8,7,5,6,1,0,9,2,2,2,1,0,1,6,7,8,9,1,0,1,6,
  7,8,9,3,1,0,1,6,7,8,9,1,0,1,6,7,8,9,0,0,2,1,0,1,6,7,8,9,1,0,1,6,7,8,9,2,8,7,0,6,1,2,2,1,7,
  5,6,1,4,0,1,7,5,6,1,4,8,1,7,5,6,1,4,8,11,1,2,7,5,6,1,4,0,2,0,1,2,7,5,6,1,4,1,2,7,6,1,4,8,1,
  2,7,6,1,4,8,11,2,3,1,7,5,6,1,4,0,1,7,5,6,1,4,8,1,7,5,6,1,4,8,11,1,3,7,5,6,1,4,0,3,0,1,3,7,5,
  6,1,4,1,3,7,6,1,4,8,1,3,7,6,1,4,8,11,1,5,6,1,0,4,8,1,5,6,1,0,4,8,11,2,11,1,7,5,6,1,4,0,1,7,5,
  6,1,4,0,0,0,4,1,7,5,6,1,4,8,1,7,5,6,1,4,8,12,1,11,7,5,6,1,4,0,11,0,0,11,0,1,11,7,5,6,1,4,1,11,7,
  6,1,4,8,1,11,7,6,1,4,8,1,7,5,6,1,4,0,1,7,5,6,1,4,0,1,7,5,6,1,0,4,1,7,5,6,1,4,8,1,7,5,6,1,4,
  8,11]
private theorem hc_13B_57 : checkStream 13 300 9 [[4,3,2,1],[6,4,0],[0],[0],[8,1,0],[7,6],[7,1,5],[6,5],[4]] [[6,5],[3,2],[6,4,1],[6,4,1],[7,6,3,2],[0],[3,2,0,4],[4],[]] s_13B_57 = some [] := by rfl
private lemma n_13B_57 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[6,4,0],[0],[0],[8,1,0],[7,6],[7,1,5],[6,5],[4]] [[6,5],[3,2],[6,4,1],[6,4,1],[7,6,3,2],[0],[3,2,0,4],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_57

private def s_13B_58 : List Nat := [
  8,0,4,1,0,4,0,0,4,0,2,8,2,7,0,8,4,1,5,6,9,8,4,0,1,5,6,9,8,4,0,0,5,6,9,0,6,1,1,6,5,7,8,4,0,
  1,6,5,7,8,4,0,0,8,7,10,1,7,5,6,9,8,4,1,7,5,6,1,4,0,1,7,5,6,1,4,0,1,7,5,6,1,0,4,1,7,8,4,1,6,
  9,10,9,0,6,1,1,6,5,7,8,4,0,1,6,5,7,8,4,0,0,6,5,2,7,0,8,4,1,8,10,9,6,1,0,1,8,10,9,6,1,0,1,5,6,
  1,0,4,8,9,1,6,1,0,4,8,7,10,0,8,4,1,8,7,5,6,1,0,1,8,7,5,6,1,0,0,8,7,1,8,4,0,1,6,9,9,10,0,8,4,
  1,8,7,5,6,1,0,1,8,7,5,6,1,0,1,8,4,0,1,6,5,1,8,4,0,1,6,9,1,8,4,0,1,6,9,2,7,1,5,6,9,8,4,1,1,
  5,6,9,8,4,0,1,5,6,9,8,4,0,0,5,6,7,8,1,4,0,1,6,5,7,1,4,0,1,6,5,7,10,1,7,5,6,9,8,4,1,7,5,6,1,
  4,0,1,7,5,6,1,4,0,1,7,5,6,1,4,8,2,10,1,7,5,6,1,4,8,1,7,5,6,1,4,8,8,7,2,7,2,2,0,7,0,2,9,0,2,
  7,0,2,0,1,2,7,0,1,4,8,1,2,7,0,1,4,8,12,0,9,2,1,9,6,5,7,2,0,1,9,2,7,0,1,4,1,9,2,0,1,4,8,1,9,
  2,0,1,4,8,1,7,5,6,1,4,8,1,7,5,6,1,4,8,12,0,2,7,0,2,0,1,2,7,5,6,1,4,1,2,7,0,4,1,6,1,2,7,0,1,
  4,8,1,2,7,0,1,4,8,2,3,0,7,0,2,9,0,3,7,0,3,0,1,3,7,0,1,4,8,1,3,7,0,1,4,8,12,0,9,3,1,9,6,5,7,
  3,0,1,9,3,7,0,1,4,1,9,3,0,1,4,8,1,9,3,0,1,4,8,1,7,5,6,1,4,8,1,7,5,6,1,4,8,12,0,3,7,0,3,0,1,
  3,7,5,6,1,4,1,3,7,0,4,1,6,1,3,7,0,1,4,8,1,3,7,0,1,4,8,0,5,6,1,5,6,1,0,4,8,1,5,6,1,0,4,8,12,
  2,12,0,7,0,0,7,0,0,0,4,2,9,0,6,1,0,12,0,0,12,0,1,6,5,7,0,4,8,1,6,5,7,0,4,8,1,7,5,6,1,4,8,1,7,
  5,6,1,4,8,0,7,0,0,7,0,1,7,5,6,1,0,4,2,9,0,6,1,1,12,7,5,6,1,0,1,12,7,5,6,1,0,1,6,5,7,0,4,8,1,
  6,5,7,0,4,8,1,7,5,6,1,4,8,1,7,5,6,1,4,8,2,7,0,2,0,0,5,6,1,5,6,1,0,4,8,1,5,6,1,0,4,8,12,0,7,
  2,1,7,5,6,1,4,0,1,7,5,6,1,4,0,1,7,5,6,1,0,4,1,7,2,0,4,1,6,1,7,2,0,1,4,8,1,7,2,0,1,4,8,2,7,
  0,5,6,1,5,6,1,0,4,8,1,5,6,1,0,4,8,12,0,7,3,1,7,5,6,1,4,0,1,7,5,6,1,4,0,1,7,5,6,1,0,4,1,7,3,
  0,4,1,6,1,7,3,0,1,4,8,1,7,3,0,1,4,8,0,5,6,1,5,6,1,0,4,8,1,5,6,1,0,4,8,7]
private theorem hc_13B_58 : checkStream 13 300 10 [[4,3,2,1],[6,4,0],[0],[0],[8,1,0],[7,6],[9,1,5],[5],[4],[6]] [[6,5],[3,2],[6,4,1],[6,4,1],[7,6,3,2],[0],[8,7,3,2,0,4],[6,4],[6],[]] s_13B_58 = some [] := by rfl
private lemma n_13B_58 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[6,4,0],[0],[0],[8,1,0],[7,6],[9,1,5],[5],[4],[6]] [[6,5],[3,2],[6,4,1],[6,4,1],[7,6,3,2],[0],[8,7,3,2,0,4],[6,4],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_58

private lemma n_13B_59 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[6,4,0],[0],[0],[8,1,0],[7,6],[1,5],[5],[4]] [[5],[3,2],[4,1],[4,1],[7,6,3,2],[0],[4],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 6) (by omega) (by decide) (cs := [0,2,3,7,8]) rfl (
    StepProof.c4 1 4 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_13B_57 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 4 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_58 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_13B_60 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[6,4,0],[0],[0],[1,0],[7,6],[1,5],[5]] [[5],[3,2],[1],[1],[],[0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [2,3,6,7]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.sub (fun hs' => n_13B_56 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13B_59 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_13B_61 : List Nat := [
  6,0,4,1,0,4,0,0,4,0,0,4,1,7,0,1,4,0,1,0,0,1,0,0,5,6,2,2,2,1,0,4,1,7,5,6,1,0,1,4,6,5,7,3,1,
  0,4,1,7,5,6,1,0,1,4,6,5,7,0,0,2,10,0,2,3,1,2,0,1,7,5,6,1,2,0,4,6,5,7,0,2,3,10,1,0,4,1,7,5,6,
  1,0,1,4,6,5,7,2,3,1,0,4,1,7,5,6,1,0,1,4,6,5,7,0,0,2,0,0,2,3]
private theorem hc_13B_61 : checkStream 13 300 8 [[4,3,2,1],[7,4,0],[0],[0],[6,1,0],[7,6],[4,5],[1,5]] [[5],[6,3,2],[4,1],[4,1],[3,2],[0],[1],[]] s_13B_61 = some [] := by rfl
private lemma n_13B_61 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[7,4,0],[0],[0],[6,1,0],[7,6],[4,5],[1,5]] [[5],[6,3,2],[4,1],[4,1],[3,2],[0],[1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_61

private def s_13B_62 : List Nat := [
  8,0,4,1,0,4,0,0,4,0,2,8,9,0,8,4,1,8,6,5,7,1,0,1,8,6,5,7,1,0,9,2,2,2,1,0,1,7,6,8,9,1,0,1,7,
  6,8,9,3,1,0,1,7,6,8,9,1,0,1,7,6,8,9,0,0,2,1,0,1,7,6,8,9,1,0,1,7,6,8,9,2,8,6,0,7,1,2,2,1,6,
  5,7,1,4,0,1,6,5,7,1,4,8,1,6,5,7,1,4,8,11,1,2,6,5,7,1,4,0,2,0,1,2,6,5,7,1,4,1,2,6,7,1,4,8,1,
  2,6,7,1,4,8,11,2,3,1,6,5,7,1,4,0,1,6,5,7,1,4,8,1,6,5,7,1,4,8,11,1,3,6,5,7,1,4,0,3,0,1,3,6,5,
  7,1,4,1,3,6,7,1,4,8,1,3,6,7,1,4,8,11,1,5,7,1,0,4,8,1,5,7,1,0,4,8,11,2,11,1,6,5,7,1,4,0,1,6,5,
  7,1,4,0,0,0,4,1,6,5,7,1,4,8,1,6,5,7,1,4,8,12,1,11,6,5,7,1,4,0,11,0,0,11,0,1,11,6,5,7,1,4,1,11,6,
  7,1,4,8,1,11,6,7,1,4,8,1,6,5,7,1,4,0,1,6,5,7,1,4,0,1,6,5,7,1,0,4,1,6,5,7,1,4,8,1,6,5,7,1,4,
  8,11]
private theorem hc_13B_62 : checkStream 13 300 9 [[4,3,2,1],[7,4,0],[0],[0],[8,1,0],[7,6],[7,5],[6,1,5],[4]] [[7,5],[6,3,2],[7,4,1],[7,4,1],[7,6,3,2],[0],[4,1],[3,2,0,4],[]] s_13B_62 = some [] := by rfl
private lemma n_13B_62 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[7,4,0],[0],[0],[8,1,0],[7,6],[7,5],[6,1,5],[4]] [[7,5],[6,3,2],[7,4,1],[7,4,1],[7,6,3,2],[0],[4,1],[3,2,0,4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_62

private def s_13B_63 : List Nat := [
  8,0,4,1,0,4,0,0,4,0,2,8,2,6,0,8,4,1,5,7,9,8,4,0,1,5,7,9,8,4,0,0,5,7,9,0,7,1,1,7,5,6,8,4,0,
  1,7,5,6,8,4,0,0,8,6,10,1,6,5,7,9,8,4,1,6,5,7,1,4,0,1,6,5,7,1,4,0,1,6,5,7,1,0,4,1,6,8,4,1,7,
  9,10,9,0,7,1,1,7,5,6,8,4,0,1,7,5,6,8,4,0,0,7,5,2,6,0,8,4,1,8,10,9,7,1,0,1,8,10,9,7,1,0,1,5,7,
  1,0,4,8,9,1,7,1,0,4,8,6,10,0,8,4,1,8,6,5,7,1,0,1,8,6,5,7,1,0,0,8,6,1,8,4,0,1,7,9,9,10,0,8,4,
  1,8,6,5,7,1,0,1,8,6,5,7,1,0,1,8,4,0,1,7,5,1,8,4,0,1,7,9,1,8,4,0,1,7,9,2,6,1,5,7,9,8,4,1,1,
  5,7,9,8,4,0,1,5,7,9,8,4,0,0,5,7,6,8,1,4,0,1,7,5,6,1,4,0,1,7,5,6,10,1,6,5,7,9,8,4,1,6,5,7,1,
  4,0,1,6,5,7,1,4,0,1,6,5,7,1,4,8,2,10,1,6,5,7,1,4,8,1,6,5,7,1,4,8,8,6,2,6,2,2,0,6,0,2,9,0,2,
  6,0,2,0,1,2,6,0,1,4,8,1,2,6,0,1,4,8,12,0,9,2,1,9,7,5,6,2,0,1,9,2,6,0,1,4,1,9,2,0,1,4,8,1,9,
  2,0,1,4,8,1,6,5,7,1,4,8,1,6,5,7,1,4,8,12,0,2,6,0,2,0,1,2,6,5,7,1,4,1,2,6,0,4,1,7,1,2,6,0,1,
  4,8,1,2,6,0,1,4,8,2,3,0,6,0,2,9,0,3,6,0,3,0,1,3,6,0,1,4,8,1,3,6,0,1,4,8,12,0,9,3,1,9,7,5,6,
  3,0,1,9,3,6,0,1,4,1,9,3,0,1,4,8,1,9,3,0,1,4,8,1,6,5,7,1,4,8,1,6,5,7,1,4,8,12,0,3,6,0,3,0,1,
  3,6,5,7,1,4,1,3,6,0,4,1,7,1,3,6,0,1,4,8,1,3,6,0,1,4,8,0,5,7,1,5,7,1,0,4,8,1,5,7,1,0,4,8,12,
  2,12,0,6,0,0,6,0,0,0,4,2,9,0,7,1,0,12,0,0,12,0,1,7,5,6,0,4,8,1,7,5,6,0,4,8,1,6,5,7,1,4,8,1,6,
  5,7,1,4,8,0,6,0,0,6,0,1,6,5,7,1,0,4,2,9,0,7,1,1,12,6,5,7,1,0,1,12,6,5,7,1,0,1,7,5,6,0,4,8,1,
  7,5,6,0,4,8,1,6,5,7,1,4,8,1,6,5,7,1,4,8,2,6,0,2,0,0,5,7,1,5,7,1,0,4,8,1,5,7,1,0,4,8,12,0,6,
  2,1,6,5,7,1,4,0,1,6,5,7,1,4,0,1,6,5,7,1,0,4,1,6,2,0,4,1,7,1,6,2,0,1,4,8,1,6,2,0,1,4,8,2,6,
  0,5,7,1,5,7,1,0,4,8,1,5,7,1,0,4,8,12,0,6,3,1,6,5,7,1,4,0,1,6,5,7,1,4,0,1,6,5,7,1,0,4,1,6,3,
  0,4,1,7,1,6,3,0,1,4,8,1,6,3,0,1,4,8,0,5,7,1,5,7,1,0,4,8,1,5,7,1,0,4,8,6]
private theorem hc_13B_63 : checkStream 13 300 10 [[4,3,2,1],[7,4,0],[0],[0],[8,1,0],[7,6],[5],[9,1,5],[4],[7]] [[7,5],[6,3,2],[7,4,1],[7,4,1],[7,6,3,2],[0],[7,4,1],[8,6,3,2,0,4],[7],[]] s_13B_63 = some [] := by rfl
private lemma n_13B_63 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[7,4,0],[0],[0],[8,1,0],[7,6],[5],[9,1,5],[4],[7]] [[7,5],[6,3,2],[7,4,1],[7,4,1],[7,6,3,2],[0],[7,4,1],[8,6,3,2,0,4],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_63

private lemma n_13B_64 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[7,4,0],[0],[0],[8,1,0],[7,6],[5],[1,5],[4]] [[5],[6,3,2],[4,1],[4,1],[7,6,3,2],[0],[4,1],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,2,3,6,8]) rfl (
    StepProof.c4 1 4 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_13B_62 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 4 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_63 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_13B_65 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[7,4,0],[0],[0],[1,0],[7,6],[5],[1,5]] [[5],[6,3,2],[1],[1],[],[0],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [2,3,6,7]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_13B_61 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_64 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_13B_66 : List Nat := [
  8,0,1,4,0,1,0,0,1,0,2,8,9,0,8,1,1,8,7,5,6,4,0,1,8,7,5,6,4,0,9,2,2,2,1,0,4,6,7,8,9,1,0,4,6,
  7,8,9,3,1,0,4,6,7,8,9,1,0,4,6,7,8,9,0,0,2,1,0,4,6,7,8,9,1,0,4,6,7,8,9,2,8,7,0,6,4,2,2,1,7,
  5,6,4,1,0,1,7,5,6,4,1,8,1,7,5,6,4,1,8,11,1,2,7,5,6,4,1,0,2,0,1,2,7,5,6,4,1,1,2,7,6,4,1,8,1,
  2,7,6,4,1,8,11,2,3,1,7,5,6,4,1,0,1,7,5,6,4,1,8,1,7,5,6,4,1,8,11,1,3,7,5,6,4,1,0,3,0,1,3,7,5,
  6,4,1,1,3,7,6,4,1,8,1,3,7,6,4,1,8,11,1,5,6,4,0,1,8,1,5,6,4,0,1,8,11,2,11,1,7,5,6,4,1,0,1,7,5,
  6,4,1,0,0,0,1,1,7,5,6,4,1,8,1,7,5,6,4,1,8,12,1,11,7,5,6,4,1,0,11,0,0,11,0,1,11,7,5,6,4,1,1,11,7,
  6,4,1,8,1,11,7,6,4,1,8,1,7,5,6,4,1,0,1,7,5,6,4,1,0,1,7,5,6,4,0,1,1,7,5,6,4,1,8,1,7,5,6,4,1,
  8,11]
private theorem hc_13B_66 : checkStream 13 300 9 [[4,3,2,1],[8,4,0],[0],[0],[6,1,0],[7,6],[7,4,5],[6,5],[1]] [[6,5],[7,6,3,2],[6,4,1],[6,4,1],[3,2],[0],[3,2,0,1],[1],[]] s_13B_66 = some [] := by rfl
private lemma n_13B_66 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,4,0],[0],[0],[6,1,0],[7,6],[7,4,5],[6,5],[1]] [[6,5],[7,6,3,2],[6,4,1],[6,4,1],[3,2],[0],[3,2,0,1],[1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_66

private def s_13B_67 : List Nat := [
  8,0,1,4,0,1,0,0,1,0,2,8,2,7,0,8,1,1,5,6,9,8,1,0,1,5,6,9,8,1,0,0,5,6,9,0,6,4,1,6,5,7,8,1,0,
  1,6,5,7,8,1,0,0,8,7,10,1,7,5,6,9,8,1,1,7,5,6,4,1,0,1,7,5,6,4,1,0,1,7,5,6,4,0,1,1,7,8,1,4,6,
  9,10,9,0,6,4,1,6,5,7,8,1,0,1,6,5,7,8,1,0,0,6,5,2,7,0,8,1,1,8,10,9,6,4,0,1,8,10,9,6,4,0,1,5,6,
  4,0,1,8,9,1,6,4,0,1,8,7,10,0,8,1,1,8,7,5,6,4,0,1,8,7,5,6,4,0,0,8,7,1,8,1,0,4,6,9,9,10,0,8,1,
  1,8,7,5,6,4,0,1,8,7,5,6,4,0,1,8,1,0,4,6,5,1,8,1,0,4,6,9,1,8,1,0,4,6,9,2,7,1,5,6,9,8,1,4,1,
  5,6,9,8,1,0,1,5,6,9,8,1,0,0,5,6,7,8,1,1,0,4,6,5,7,1,1,0,4,6,5,7,10,1,7,5,6,9,8,1,1,7,5,6,4,
  1,0,1,7,5,6,4,1,0,1,7,5,6,4,1,8,2,10,1,7,5,6,4,1,8,1,7,5,6,4,1,8,8,7,2,7,2,2,0,7,0,2,9,0,2,
  7,0,2,0,1,2,7,0,4,1,8,1,2,7,0,4,1,8,12,0,9,2,1,9,6,5,7,2,0,1,9,2,7,0,4,1,1,9,2,0,4,1,8,1,9,
  2,0,4,1,8,1,7,5,6,4,1,8,1,7,5,6,4,1,8,12,0,2,7,0,2,0,1,2,7,5,6,4,1,1,2,7,0,1,4,6,1,2,7,0,4,
  1,8,1,2,7,0,4,1,8,2,3,0,7,0,2,9,0,3,7,0,3,0,1,3,7,0,4,1,8,1,3,7,0,4,1,8,12,0,9,3,1,9,6,5,7,
  3,0,1,9,3,7,0,4,1,1,9,3,0,4,1,8,1,9,3,0,4,1,8,1,7,5,6,4,1,8,1,7,5,6,4,1,8,12,0,3,7,0,3,0,1,
  3,7,5,6,4,1,1,3,7,0,1,4,6,1,3,7,0,4,1,8,1,3,7,0,4,1,8,0,5,6,1,5,6,4,0,1,8,1,5,6,4,0,1,8,12,
  2,12,0,7,0,0,7,0,0,0,1,2,9,0,6,4,0,12,0,0,12,0,1,6,5,7,0,1,8,1,6,5,7,0,1,8,1,7,5,6,4,1,8,1,7,
  5,6,4,1,8,0,7,0,0,7,0,1,7,5,6,4,0,1,2,9,0,6,4,1,12,7,5,6,4,0,1,12,7,5,6,4,0,1,6,5,7,0,1,8,1,
  6,5,7,0,1,8,1,7,5,6,4,1,8,1,7,5,6,4,1,8,2,7,0,2,0,0,5,6,1,5,6,4,0,1,8,1,5,6,4,0,1,8,12,0,7,
  2,1,7,5,6,4,1,0,1,7,5,6,4,1,0,1,7,5,6,4,0,1,1,7,2,0,1,4,6,1,7,2,0,4,1,8,1,7,2,0,4,1,8,2,7,
  0,5,6,1,5,6,4,0,1,8,1,5,6,4,0,1,8,12,0,7,3,1,7,5,6,4,1,0,1,7,5,6,4,1,0,1,7,5,6,4,0,1,1,7,3,
  0,1,4,6,1,7,3,0,4,1,8,1,7,3,0,4,1,8,0,5,6,1,5,6,4,0,1,8,1,5,6,4,0,1,8,7]
private theorem hc_13B_67 : checkStream 13 300 10 [[4,3,2,1],[8,4,0],[0],[0],[6,1,0],[7,6],[9,4,5],[5],[1],[6]] [[6,5],[7,6,3,2],[6,4,1],[6,4,1],[3,2],[0],[8,7,3,2,0,1],[6,1],[6],[]] s_13B_67 = some [] := by rfl
private lemma n_13B_67 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[8,4,0],[0],[0],[6,1,0],[7,6],[9,4,5],[5],[1],[6]] [[6,5],[7,6,3,2],[6,4,1],[6,4,1],[3,2],[0],[8,7,3,2,0,1],[6,1],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_67

private lemma n_13B_68 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,4,0],[0],[0],[6,1,0],[7,6],[4,5],[5],[1]] [[5],[7,6,3,2],[4,1],[4,1],[3,2],[0],[1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 6) (by omega) (by decide) (cs := [0,2,3,7,8]) rfl (
    StepProof.c4 4 1 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.sub (fun hs' => n_13B_66 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 4 1 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_67 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_13B_69 : List Nat := [
  8,0,1,4,0,1,0,0,1,0,2,8,9,0,8,1,1,8,6,5,7,4,0,1,8,6,5,7,4,0,9,2,2,2,1,0,4,7,6,8,9,1,0,4,7,
  6,8,9,3,1,0,4,7,6,8,9,1,0,4,7,6,8,9,0,0,2,1,0,4,7,6,8,9,1,0,4,7,6,8,9,2,8,6,0,7,4,2,2,1,6,
  5,7,4,1,0,1,6,5,7,4,1,8,1,6,5,7,4,1,8,11,1,2,6,5,7,4,1,0,2,0,1,2,6,5,7,4,1,1,2,6,7,4,1,8,1,
  2,6,7,4,1,8,11,2,3,1,6,5,7,4,1,0,1,6,5,7,4,1,8,1,6,5,7,4,1,8,11,1,3,6,5,7,4,1,0,3,0,1,3,6,5,
  7,4,1,1,3,6,7,4,1,8,1,3,6,7,4,1,8,11,1,5,7,4,0,1,8,1,5,7,4,0,1,8,11,2,11,1,6,5,7,4,1,0,1,6,5,
  7,4,1,0,0,0,1,1,6,5,7,4,1,8,1,6,5,7,4,1,8,12,1,11,6,5,7,4,1,0,11,0,0,11,0,1,11,6,5,7,4,1,1,11,6,
  7,4,1,8,1,11,6,7,4,1,8,1,6,5,7,4,1,0,1,6,5,7,4,1,0,1,6,5,7,4,0,1,1,6,5,7,4,1,8,1,6,5,7,4,1,
  8,11]
private theorem hc_13B_69 : checkStream 13 300 9 [[4,3,2,1],[8,4,0],[0],[0],[7,1,0],[7,6],[7,5],[6,4,5],[1]] [[7,5],[7,6,3,2],[7,4,1],[7,4,1],[6,3,2],[0],[4,1],[3,2,0,1],[]] s_13B_69 = some [] := by rfl
private lemma n_13B_69 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,4,0],[0],[0],[7,1,0],[7,6],[7,5],[6,4,5],[1]] [[7,5],[7,6,3,2],[7,4,1],[7,4,1],[6,3,2],[0],[4,1],[3,2,0,1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_69

private def s_13B_70 : List Nat := [
  8,0,1,4,0,1,0,0,1,0,2,8,2,6,0,8,1,1,5,7,9,8,1,0,1,5,7,9,8,1,0,0,5,7,9,0,7,4,1,7,5,6,8,1,0,
  1,7,5,6,8,1,0,0,8,6,10,1,6,5,7,9,8,1,1,6,5,7,4,1,0,1,6,5,7,4,1,0,1,6,5,7,4,0,1,1,6,8,1,4,7,
  9,10,9,0,7,4,1,7,5,6,8,1,0,1,7,5,6,8,1,0,0,7,5,2,6,0,8,1,1,8,10,9,7,4,0,1,8,10,9,7,4,0,1,5,7,
  4,0,1,8,9,1,7,4,0,1,8,6,10,0,8,1,1,8,6,5,7,4,0,1,8,6,5,7,4,0,0,8,6,1,8,1,0,4,7,9,9,10,0,8,1,
  1,8,6,5,7,4,0,1,8,6,5,7,4,0,1,8,1,0,4,7,5,1,8,1,0,4,7,9,1,8,1,0,4,7,9,2,6,1,5,7,9,8,1,4,1,
  5,7,9,8,1,0,1,5,7,9,8,1,0,0,5,7,6,8,1,1,0,4,7,5,6,1,1,0,4,7,5,6,10,1,6,5,7,9,8,1,1,6,5,7,4,
  1,0,1,6,5,7,4,1,0,1,6,5,7,4,1,8,2,10,1,6,5,7,4,1,8,1,6,5,7,4,1,8,8,6,2,6,2,2,0,6,0,2,9,0,2,
  6,0,2,0,1,2,6,0,4,1,8,1,2,6,0,4,1,8,12,0,9,2,1,9,7,5,6,2,0,1,9,2,6,0,4,1,1,9,2,0,4,1,8,1,9,
  2,0,4,1,8,1,6,5,7,4,1,8,1,6,5,7,4,1,8,12,0,2,6,0,2,0,1,2,6,5,7,4,1,1,2,6,0,1,4,7,1,2,6,0,4,
  1,8,1,2,6,0,4,1,8,2,3,0,6,0,2,9,0,3,6,0,3,0,1,3,6,0,4,1,8,1,3,6,0,4,1,8,12,0,9,3,1,9,7,5,6,
  3,0,1,9,3,6,0,4,1,1,9,3,0,4,1,8,1,9,3,0,4,1,8,1,6,5,7,4,1,8,1,6,5,7,4,1,8,12,0,3,6,0,3,0,1,
  3,6,5,7,4,1,1,3,6,0,1,4,7,1,3,6,0,4,1,8,1,3,6,0,4,1,8,0,5,7,1,5,7,4,0,1,8,1,5,7,4,0,1,8,12,
  2,12,0,6,0,0,6,0,0,0,1,2,9,0,7,4,0,12,0,0,12,0,1,7,5,6,0,1,8,1,7,5,6,0,1,8,1,6,5,7,4,1,8,1,6,
  5,7,4,1,8,0,6,0,0,6,0,1,6,5,7,4,0,1,2,9,0,7,4,1,12,6,5,7,4,0,1,12,6,5,7,4,0,1,7,5,6,0,1,8,1,
  7,5,6,0,1,8,1,6,5,7,4,1,8,1,6,5,7,4,1,8,2,6,0,2,0,0,5,7,1,5,7,4,0,1,8,1,5,7,4,0,1,8,12,0,6,
  2,1,6,5,7,4,1,0,1,6,5,7,4,1,0,1,6,5,7,4,0,1,1,6,2,0,1,4,7,1,6,2,0,4,1,8,1,6,2,0,4,1,8,2,6,
  0,5,7,1,5,7,4,0,1,8,1,5,7,4,0,1,8,12,0,6,3,1,6,5,7,4,1,0,1,6,5,7,4,1,0,1,6,5,7,4,0,1,1,6,3,
  0,1,4,7,1,6,3,0,4,1,8,1,6,3,0,4,1,8,0,5,7,1,5,7,4,0,1,8,1,5,7,4,0,1,8,6]
private theorem hc_13B_70 : checkStream 13 300 10 [[4,3,2,1],[8,4,0],[0],[0],[7,1,0],[7,6],[5],[9,4,5],[1],[7]] [[7,5],[7,6,3,2],[7,4,1],[7,4,1],[6,3,2],[0],[7,4,1],[8,6,3,2,0,1],[7],[]] s_13B_70 = some [] := by rfl
private lemma n_13B_70 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[8,4,0],[0],[0],[7,1,0],[7,6],[5],[9,4,5],[1],[7]] [[7,5],[7,6,3,2],[7,4,1],[7,4,1],[6,3,2],[0],[7,4,1],[8,6,3,2,0,1],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_70

private lemma n_13B_71 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,4,0],[0],[0],[7,1,0],[7,6],[5],[4,5],[1]] [[5],[7,6,3,2],[4,1],[4,1],[6,3,2],[0],[4,1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,2,3,6,8]) rfl (
    StepProof.c4 4 1 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.sub (fun hs' => n_13B_69 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 4 1 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_70 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_13B_72 : List Nat := [
  8,0,6,5,0,1,4,9,0,4,1,0,4,0,0,4,0,2,9,0,6,5,0,6,8,2,2,2,1,0,1,4,9,6,5,1,0,1,4,9,6,8,1,0,4,
  1,8,6,9,3,1,0,1,4,9,6,5,1,0,1,4,9,6,8,1,0,4,1,8,6,9,0,0,2,1,0,1,4,9,6,5,1,0,1,4,9,6,8,1,0,
  4,1,8,6,9,2,1,4,0,1,8,6,5,2,9,7,1,5,6,8,10,9,4,1,5,6,8,1,4,0,1,5,6,8,1,4,0,2,7,0,6,8,1,5,6,
  8,1,4,9,12,1,7,5,6,8,1,4,1,7,5,6,8,1,0,1,7,5,6,8,1,0,0,7,6,1,7,5,6,8,1,4,1,7,6,8,1,4,9,1,7,
  5,6,8,10,9,1,5,6,8,1,4,9,1,5,6,8,1,4,9,7,9,7,2,7,1,5,6,8,1,4,0,1,5,6,8,1,4,0,2,10,0,8,1,2,2,
  1,10,8,6,5,7,0,1,10,8,1,0,4,9,1,10,8,1,0,4,9,2,3,1,10,8,6,5,7,0,1,10,8,1,0,4,9,1,10,8,1,0,4,9,1,
  8,6,7,0,4,9,1,8,6,7,0,4,9,2,6,0,5,7,1,5,7,10,8,1,0,1,5,7,10,8,1,0,0,5,7,1,5,7,0,1,4,9,1,5,7,
  0,1,4,9,1,5,6,8,1,4,9,1,5,6,8,1,4,9,1,5,6,8,1,4,0,1,5,6,8,1,4,0,2,7,0,6,8,1,5,6,8,1,4,9,1,
  5,6,8,1,4,9,2,7,1,5,6,8,1,4,9,1,5,6,8,1,4,9,1,5,6,8,1,4,9,1,5,6,8,1,4,9]
private theorem hc_13B_72 : checkStream 13 300 10 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[8,5],[5],[6,1],[4]] [[8,5],[7,6,3,2],[8,4,1],[8,4,1],[8,7,6,3,2],[0],[4,1],[4,1],[3,2,0,4],[]] s_13B_72 = some [] := by rfl
private lemma n_13B_72 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[8,5],[5],[6,1],[4]] [[8,5],[7,6,3,2],[8,4,1],[8,4,1],[8,7,6,3,2],[0],[4,1],[4,1],[3,2,0,4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_72

private def s_13B_73 : List Nat := [
  8,0,1,4,9,0,4,1,0,4,0,0,4,0,1,4,0,1,8,7,5,2,9,0,7,8,2,2,2,1,0,1,4,9,7,5,1,0,1,4,9,7,8,1,0,
  4,1,8,7,9,3,1,0,1,4,9,7,5,1,0,1,4,9,7,8,1,0,4,1,8,7,9,0,0,2,1,0,1,4,9,7,5,1,0,1,4,9,7,8,1,
  0,4,1,8,7,9,2,2,9,6,1,5,7,8,10,9,4,1,5,7,8,1,4,0,1,5,7,8,1,4,0,2,6,0,7,8,1,5,7,8,1,4,9,12,1,
  6,5,7,8,1,4,1,6,5,7,8,1,0,1,6,5,7,8,1,0,0,6,7,1,6,5,7,8,1,4,1,6,7,8,1,4,9,1,6,5,7,8,10,9,1,
  5,7,8,1,4,9,1,5,7,8,1,4,9,6,9,6,2,6,1,5,7,8,1,4,0,1,5,7,8,1,4,0,2,10,0,8,1,2,2,1,10,8,7,5,6,
  0,1,10,8,1,0,4,9,1,10,8,1,0,4,9,2,3,1,10,8,7,5,6,0,1,10,8,1,0,4,9,1,10,8,1,0,4,9,1,8,7,6,0,4,9,
  1,8,7,6,0,4,9,2,7,0,5,6,1,5,6,10,8,1,0,1,5,6,10,8,1,0,0,5,6,1,5,6,0,1,4,9,1,5,6,0,1,4,9,1,5,
  7,8,1,4,9,1,5,7,8,1,4,9,1,5,7,8,1,4,0,1,5,7,8,1,4,0,2,6,0,7,8,1,5,7,8,1,4,9,1,5,7,8,1,4,9,
  2,6,1,5,7,8,1,4,9,1,5,7,8,1,4,9,1,5,7,8,1,4,9,1,5,7,8,1,4,9]
private theorem hc_13B_73 : checkStream 13 300 10 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[8,5],[7,1],[4]] [[8,5],[7,6,3,2],[8,4,1],[8,4,1],[8,7,6,3,2],[0],[8,4,1],[4,1],[6,3,2,0,4],[]] s_13B_73 = some [] := by rfl
private lemma n_13B_73 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[8,5],[7,1],[4]] [[8,5],[7,6,3,2],[8,4,1],[8,4,1],[8,7,6,3,2],[0],[8,4,1],[4,1],[6,3,2,0,4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_73

private def s_13B_74 : List Nat := [
  7,2,9,0,4,0,1,6,5,7,0,1,8,1,6,5,7,0,1,8,7,1,5,6,9,4,1,0,1,5,6,9,4,1,0,2,12,0,9,4,2,2,1,12,9,
  6,5,7,0,1,12,9,4,0,1,8,1,12,9,4,0,1,8,2,3,1,12,9,6,5,7,0,1,12,9,4,0,1,8,1,12,9,4,0,1,8,1,9,6,5,
  7,0,1,1,9,6,7,0,1,8,1,9,6,7,0,1,8,1,5,6,9,4,1,8,1,5,6,9,4,1,8,2,6,0,5,7,1,5,7,12,9,4,0,1,5,
  7,12,9,4,0,1,5,7,0,4,1,8,1,5,7,0,4,1,8,0,5,7,1,5,6,9,4,1,0,1,5,6,9,4,1,0,2,7,0,5,6,1,5,6,9,
  4,1,8,1,5,6,9,4,1,8,12,1,7,5,6,9,4,1,1,7,5,6,9,4,0,1,7,5,6,9,4,0,1,7,5,6,9,4,1,0,7,6,1,7,6,
  9,4,1,8,1,7,6,9,4,1,8,0,5,6,1,5,6,9,4,1,8,1,5,6,9,4,1,8,7]
private theorem hc_13B_74 : checkStream 13 300 12 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[9,5],[5],[11,10,1],[6,4],[8],[8]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[8,4,1],[8,4,1],[9,7,6,3,2,0,4],[3,2,0,8],[],[]] s_13B_74 = some [] := by rfl
private lemma n_13B_74 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 12 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[9,5],[5],[11,10,1],[6,4],[8],[8]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[8,4,1],[8,4,1],[9,7,6,3,2,0,4],[3,2,0,8],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_74

private def s_13B_75 : List Nat := [
  6,2,9,1,7,5,6,0,1,8,1,7,5,6,0,1,8,6,1,5,7,9,4,1,0,1,5,7,9,4,1,0,2,12,0,9,4,2,2,1,12,9,7,5,6,
  0,1,12,9,4,0,1,8,1,12,9,4,0,1,8,2,3,1,12,9,7,5,6,0,1,12,9,4,0,1,8,1,12,9,4,0,1,8,1,9,7,5,6,0,1,
  1,9,7,6,0,1,8,1,9,7,6,0,1,8,1,5,7,9,4,1,8,1,5,7,9,4,1,8,2,7,0,5,6,1,5,6,12,9,4,0,1,5,6,12,9,
  4,0,1,5,6,0,4,1,8,1,5,6,0,4,1,8,0,5,6,1,5,7,9,4,1,0,1,5,7,9,4,1,0,2,6,1,5,7,9,4,1,8,1,5,7,
  9,4,1,8,12,1,6,5,7,9,4,1,1,6,5,7,9,4,0,1,6,5,7,9,4,0,1,6,5,7,9,4,1,0,6,7,1,6,7,9,4,1,8,1,6,
  7,9,4,1,8,1,5,7,9,4,1,8,1,5,7,9,4,1,8,6]
private theorem hc_13B_75 : checkStream 13 300 12 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[9,5],[11,10,1],[7,4],[8],[8]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[8,4,1],[9,7,6,3,2,0,4],[6,3,2,0,8],[],[]] s_13B_75 = some [] := by rfl
private lemma n_13B_75 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 12 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[9,5],[11,10,1],[7,4],[8],[8]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[8,4,1],[9,7,6,3,2,0,4],[6,3,2,0,8],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_75

private def s_13B_76 : List Nat := [
  9,0,10,8,2,2,2,2,6,0,2,3,0,2,0,2,7,0,6,2,0,6,2,1,5,6,2,0,1,8,1,5,6,2,0,1,8,1,5,6,2,0,4,9,1,
  2,3,0,1,4,9,1,2,0,4,9,10,8,1,2,0,1,8,10,9,2,7,0,2,3,0,2,0,2,6,0,7,2,0,7,2,1,5,7,2,0,1,8,1,5,
  7,2,0,1,8,1,5,7,2,0,4,9,1,2,3,0,1,4,9,1,2,0,4,9,10,8,1,2,0,1,8,10,9,2,3,2,11,0,8,1,1,8,1,4,0,
  2,3,1,8,1,0,3,6,5,1,8,1,4,0,3,2,1,8,1,0,2,10,9,2,11,0,8,1,1,8,1,0,3,7,5,1,8,1,4,0,2,3,1,8,1,
  4,0,3,2,1,8,1,0,2,10,9,0,0,2,1,0,1,4,9,10,8,1,0,4,1,8,10,9,1,0,1,4,9,10,8,1,0,4,1,8,10,9,2,2,0,
  6,5,2,3,0,0,2,2,3,0,0,2,1,0,1,4,9,10,8,1,0,4,1,8,10,9,0,0,2,1,0,1,4,9,10,8,1,0,4,1,8,10,9,1,0,
  1,4,9,10,8,1,0,4,1,8,10,9,2,2,2,3,2,3,0,0,2,0,0,2,1,0,1,4,9,10,8,1,0,4,1,8,10,9,0,0,2,0,0,2,1,
  0,1,4,9,10,8,1,0,4,1,8,10,9,1,0,1,4,9,10,8,1,0,4,1,8,10,9,2,2,0,10,8,0,10,9,1,0,1,4,9,10,8,1,0,4,
  1,8,10,9]
private theorem hc_13B_76 : checkStream 13 300 12 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[10,4],[9,8],[8]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[7,6,3,2,0,8],[],[]] s_13B_76 = some [] := by rfl
private lemma n_13B_76 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 12 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[10,4],[9,8],[8]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[7,6,3,2,0,8],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_76

private def s_13B_77 : List Nat := [
  9,2,2,2,2,6,0,2,3,0,2,0,2,7,0,6,2,0,6,2,1,5,6,2,0,1,8,1,5,6,2,0,1,8,1,5,6,2,0,4,9,1,2,0,4,
  9,11,8,1,2,3,0,1,4,9,1,2,0,1,8,11,9,2,7,0,2,3,0,2,0,2,6,0,7,2,0,7,2,1,5,7,2,0,1,8,1,5,7,2,0,
  1,8,1,5,7,2,0,4,9,1,2,0,4,9,11,8,1,2,3,0,1,4,9,1,2,0,1,8,11,9,1,0,1,4,9,11,8,2,3,2,10,0,8,1,1,
  8,1,4,0,2,3,1,8,1,0,3,6,5,1,8,1,4,0,3,2,1,8,1,0,2,11,9,2,10,0,8,1,1,8,1,0,3,7,5,1,8,1,4,0,2,
  3,1,8,1,4,0,3,2,1,8,1,0,2,11,9,1,0,1,4,9,11,8,0,0,2,1,0,4,1,8,11,9,1,0,4,1,8,11,9,2,2,0,6,5,1,
  0,1,4,9,11,8,2,3,0,0,2,2,3,1,0,1,4,9,11,8,0,0,2,1,0,4,1,8,11,9,1,0,1,4,9,11,8,0,0,2,1,0,4,1,8,
  11,9,1,0,4,1,8,11,9,2,2,1,0,1,4,9,11,8,2,3,2,3,0,0,2,1,0,1,4,9,11,8,0,0,2,1,0,4,1,8,11,9,0,0,2,
  1,0,1,4,9,11,8,0,0,2,1,0,4,1,8,11,9,1,0,4,1,8,11,9,1,0,1,4,9,11,8,2,2,0,11,9,1,0,4,1,8,11,9]
private theorem hc_13B_77 : checkStream 13 300 12 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[11,4],[8],[9,8]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[10,7,6,3,2,0,8],[9],[]] s_13B_77 = some [] := by rfl
private lemma n_13B_77 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 12 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[11,4],[8],[9,8]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[10,7,6,3,2,0,8],[9],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_77

private def s_13B_78 : List Nat := [
  9]
private theorem hc_13B_78 : checkStream 13 300 13 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[12,4],[8],[8],[9]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[11,10,7,6,3,2,0,8],[9],[9],[]] s_13B_78 = some [] := by rfl
private lemma n_13B_78 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 13 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[12,4],[8],[8],[9]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[11,10,7,6,3,2,0,8],[9],[9],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_78

private lemma n_13B_79 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 12 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[4],[8],[8]] [[8,5],[7,6,3,2],[8,4,1],[8,4,1],[8,7,6,3,2],[0],[8,4,1],[8,4,1],[9,7,6,3,2,0,4],[8],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 9) (by omega) (by decide) (cs := [0,2,3,6,7,10,11]) rfl (
    StepProof.c4 4 1 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.sub (fun hs' => n_13B_74 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_75 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_76 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_77 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13B_78 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    )    ))

private lemma n_13B_80 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[5],[10,1],[4],[8]] [[8,5],[7,6,3,2],[8,4,1],[8,4,1],[8,7,6,3,2],[0],[8,4,1],[8,4,1],[9,7,6,3,2,0,4],[8],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_13B_79 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_13B_81 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[5],[1],[4]] [[5],[7,6,3,2],[4,1],[4,1],[8,7,6,3,2],[0],[4,1],[4,1],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,2,3,6,7,9]) rfl (
    StepProof.c4 1 4 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_13B_72 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_73 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 4 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_80 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_13B_82 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,4,0],[0],[0],[1,0],[7,6],[5],[5],[1]] [[5],[7,6,3,2],[1],[1],[],[0],[1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [2,3,6,7,8]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_13B_68 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_71 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_81 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_13B_83 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[4,0],[0],[0],[1,0],[7,6],[5],[5]] [[5],[3,2],[1],[1],[],[0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 1) (by omega) (by decide) (cs := [6,7]) rfl (
    StepProof.sub (fun hs' => n_13B_60 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_65 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13B_82 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    ))

private def s_13B_84 : List Nat := [
  2,0,3,0,0,0,1,2,3,0,2,0,0,0,1,0,0,2,0,0,1,4,0,0,1,0,0,2,0,0,1,0,0,3,4,6,2,9,0,3,2,0,3,2,1,
  3,2,7,5,6,1,2,9,0,10,4,7,0,2,3,2,8,0,1,6,1,1,6,0,2,3,9,1,1,0,3,9,10,4,1,1,6,0,2,3,9,1,5,6,0,
  2,3,9,1,2,0,3,9,10,4,1,2,3,0,4,10,9,2,9,7,0,2,3,2,8,0,1,6,1,1,0,3,9,11,4,1,1,6,0,2,3,9,1,1,6,
  0,2,3,9,1,2,0,3,9,11,4,1,5,6,0,2,3,9,1,2,3,0,4,11,9,9,2,8,1,1,6,5,7,2,3,1,1,6,5,7,2,3,1,1,6,
  7,2,0,4,1,1,6,7,2,0,4,8,1,5,7,2,3,0,1,2,7,0,2,3,1,2,0,3,9,6,1,0,2,3,1,5,6,9,3,0,4,1,5,6,9,
  3,0,4,8,1,1,6,5,7,2,3,0,1,6,1,1,6,9,3,0,4,1,1,6,9,3,0,4,1,1,6,9,3,2,7,1,5,7,2,3,0,4,1,5,7,
  2,3,0,4,12,0,6,1,0,6,5,0,6,1,1,6,5,7,2,0,3,1,6,5,7,2,0,4,1,6,5,7,2,0,4,0,0,1,3,0,2,0,0,0,1,
  2,4,0,0,1,0,0,3,0,0,1,0,0,2,4,6,2,9,0,2,3,0,2,3,1,2,3,7,5,6,1,2,9,0,10,4,7,0,3,2,2,8,0,1,6,
  1,1,6,0,3,2,9,1,1,0,2,9,10,4,1,1,6,0,3,2,9,1,5,6,0,3,2,9,1,3,0,2,9,10,4,1,3,2,0,4,10,9,2,9,7,
  0,3,2,2,8,0,1,6,1,1,0,2,9,11,4,1,1,6,0,3,2,9,1,1,6,0,3,2,9,1,3,0,2,9,11,4,1,5,6,0,3,2,9,1,3,
  2,0,4,11,9,9,2,8,1,1,6,5,7,3,2,1,1,6,5,7,3,2,1,1,6,7,3,0,4,1,1,6,7,3,0,4,8,1,5,7,3,2,0,1,2,
  7,0,3,2,1,3,0,2,9,6,1,0,3,2,1,5,6,9,2,0,4,1,5,6,9,2,0,4,8,1,1,6,5,7,3,2,0,1,6,1,1,6,9,2,0,
  4,1,1,6,9,2,0,4,1,1,6,9,2,3,7,1,5,7,3,2,0,4,1,5,7,3,2,0,4,12,0,6,1,0,6,5,0,6,1,1,6,5,7,3,0,
  2,1,6,5,7,3,0,4,1,6,5,7,3,0,4,0,0,1,0,0,2,4,0,0,1,2,4,0,0,1,0,0,2,0,0,3,9,0,2,3,1,2,3,0,4,
  7,5,1,2,3,0,1,6,5,2,9,0,2,3,1,8,1,6,5,7,4,6,2,12,0,9,2,1,9,2,0,1,6,5,1,9,2,3,0,6,1,1,9,8,1,
  0,2,3,1,9,8,1,6,0,4,1,1,8,9,2,0,4,1,5,7,4,0,2,9,1,1,8,9,2,0,3,1,1,8,9,2,0,4,1,5,7,4,0,2,9,
  0,2,3,2,9,6,1,5,7,4,11,9,2,1,1,0,2,9,11,4,2,8,0,6,1,0,6,5,1,6,5,7,4,0,3,1,6,1,0,3,2,9,1,6,1,
  0,3,2,9,1,5,7,4,0,2,3,1,5,7,4,0,2,9,1,5,7,4,0,2,9,9,0,0,1,0,0,2,0,0,3,4,9,0,2,3,2,7,2,7,0,
  0,1,0,0,2,0,0,3,0,0,4,0,0,4,1,5,6,9,2,0,1,0,5,6,1,5,6,1,0,2,3,1,5,6,9,2,0,4,1,5,6,9,2,0,4,
  1,2,3,0,1,6,5,2,9,0,2,3,2,10,0,3,2,1,3,0,2,9,8,1,1,3,2,0,1,6,5,1,3,2,0,4,11,9,1,3,2,0,1,8,9,
  1,3,0,2,9,11,4,2,10,0,3,2,1,3,0,2,9,8,1,1,3,2,0,1,6,5,1,3,2,0,4,12,9,1,3,0,2,9,12,4,1,3,2,0,1,
  8,9,0,2,3,2,9,0,11,4,2,9]
private theorem hc_13B_84 : checkStream 13 300 9 [[4,3,2,1],[8,6,0],[3,0],[2,0],[0],[7,6],[1,5],[5],[1]] [[5],[7,4,3,2],[1],[1],[1],[0],[],[1],[]] s_13B_84 = some [] := by rfl
private lemma n_13B_84 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,6,0],[3,0],[2,0],[0],[7,6],[1,5],[5],[1]] [[5],[7,4,3,2],[1],[1],[1],[0],[],[1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_84

private def s_13B_85 : List Nat := [
  2,0,0,1,2,3,0,0,2,0,0,1,0,0,2,0,0,1,3,4,0,0,1,0,0,2,0,0,1,0,0,3,0,0,3,6,2,11,0,4,2,0,4,2,1,
  4,2,7,5,6,1,2,11,0,9,3,7,0,2,4,2,8,0,1,6,1,1,6,0,2,4,11,1,1,0,4,11,9,3,1,1,6,0,2,4,11,1,5,6,0,
  2,4,11,1,2,0,4,11,9,3,1,2,4,0,3,9,11,2,11,7,0,2,4,2,8,0,1,6,1,1,0,4,11,10,3,1,1,6,0,2,4,11,1,1,6,
  0,2,4,11,1,2,0,4,11,10,3,1,5,6,0,2,4,11,1,2,4,0,3,10,11,11,2,8,1,1,6,5,7,2,4,1,1,6,7,2,0,3,1,1,6,
  7,2,0,3,1,1,6,5,7,2,4,8,1,5,7,2,4,0,1,1,5,7,2,4,0,3,1,5,7,2,4,0,3,2,7,0,2,4,1,2,0,4,11,6,1,
  1,5,6,11,4,0,3,1,5,6,11,4,0,3,0,2,4,8,1,1,6,5,7,2,4,1,1,6,11,4,0,3,1,1,6,11,4,0,3,0,1,6,1,1,6,
  11,4,2,7,12,0,6,1,0,6,5,0,6,1,1,6,5,7,2,0,3,1,6,5,7,2,0,3,1,6,5,7,2,0,4,0,0,1,3,0,0,2,0,0,1,
  2,3,0,0,1,0,0,2,4,0,0,1,0,0,3,0,0,1,0,0,2,0,0,3,9,0,2,4,1,2,4,0,3,7,5,1,2,4,0,1,6,5,2,9,1,
  8,1,6,5,7,3,0,2,4,6,2,12,0,9,2,1,9,2,0,1,6,5,1,9,2,4,0,6,1,1,9,8,1,6,0,3,1,9,8,1,0,2,4,1,1,
  8,9,2,0,3,1,5,7,3,0,2,9,1,1,8,9,2,0,3,1,1,8,9,2,0,4,1,5,7,3,0,2,9,2,9,0,2,4,6,1,5,7,3,10,9,
  2,1,1,0,2,9,10,3,2,8,0,6,1,0,6,5,1,6,1,0,4,2,9,1,6,5,7,3,0,4,1,6,1,0,3,10,9,1,5,7,3,0,2,9,1,
  5,7,3,0,2,4,1,5,7,3,0,2,9,0,2,4,9,0,0,1,0,0,2,3,4,0,0,1,2,6,2,9,0,2,4,0,2,4,1,2,4,7,5,6,1,
  2,9,0,10,3,7,0,4,2,2,8,0,1,6,1,1,6,0,4,2,9,1,1,0,2,9,10,3,1,1,6,0,3,10,9,1,5,6,0,4,2,9,1,4,0,
  2,9,10,3,1,4,2,0,3,10,9,2,9,7,0,4,2,2,8,0,1,6,1,1,0,2,9,11,3,1,1,6,0,4,2,9,1,1,6,0,3,11,9,1,4,
  0,2,9,11,3,1,5,6,0,4,2,9,1,4,2,0,3,11,9,9,2,8,1,1,6,5,7,4,2,1,1,6,5,7,4,2,1,1,6,7,4,0,3,1,1,
  6,7,4,0,3,8,1,5,7,4,2,0,1,2,7,0,4,2,1,4,0,2,9,6,1,0,4,2,1,5,6,9,2,0,3,1,5,6,9,2,0,3,8,1,1,
  6,5,7,4,2,0,1,6,1,1,6,9,2,0,3,1,1,6,9,2,0,3,1,1,6,9,2,4,7,1,5,7,4,2,0,3,1,5,7,4,2,0,3,12,0,
  6,1,0,6,5,0,6,1,1,6,5,7,4,0,2,1,6,5,7,4,0,3,1,6,5,7,4,0,3,0,0,1,0,0,2,0,0,3,0,0,3,9,0,2,4,
  2,7,2,7,0,0,1,0,0,2,0,0,3,0,0,3,0,0,4,1,5,6,9,2,0,1,0,5,6,1,5,6,9,2,0,3,1,5,6,9,2,0,3,1,5,
  6,1,0,2,4,1,2,4,0,1,6,5,2,9,2,12,0,4,2,1,4,0,2,9,8,1,1,4,2,0,1,6,5,1,4,2,0,3,10,9,0,4,2,1,4,
  2,0,1,8,9,1,4,0,2,9,10,3,2,12,0,4,2,1,4,0,2,9,8,1,1,4,2,0,1,6,5,1,4,2,0,3,11,9,0,4,2,1,4,0,2,
  9,11,3,1,4,2,0,1,8,9,0,2,4,2,9,0,10,3,0,2,4,2,9,0,2,4,0,2,4]
private theorem hc_13B_85 : checkStream 13 300 9 [[4,3,2,1],[8,6,0],[4,0],[0],[2,0],[7,6],[1,5],[5],[1]] [[5],[7,4,3,2],[3,1],[2,1],[1],[0],[],[1],[]] s_13B_85 = some [] := by rfl
private lemma n_13B_85 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,6,0],[4,0],[0],[2,0],[7,6],[1,5],[5],[1]] [[5],[7,4,3,2],[3,1],[2,1],[1],[0],[],[1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_85

private def s_13B_86 : List Nat := [
  2,0,0,1,3,2,3,0,0,1,0,0,2,0,0,1,0,0,2,4,0,0,1,0,0,2,0,0,1,0,0,2,0,0,3,10,0,3,4,1,3,4,0,2,7,
  5,1,3,4,0,1,6,5,2,10,1,8,1,6,5,7,2,0,3,4,6,2,12,0,10,3,1,10,3,0,1,6,5,1,10,3,4,0,6,1,1,10,8,1,6,
  0,2,1,10,8,1,0,3,4,1,1,8,10,3,0,2,1,5,7,2,0,3,10,1,1,8,10,3,0,2,1,1,8,10,3,0,4,1,5,7,2,0,3,10,2,
  10,0,3,4,6,1,5,7,2,9,10,3,1,1,0,3,10,9,2,2,8,0,6,1,0,6,5,1,6,1,0,4,3,10,1,6,5,7,2,0,4,1,6,1,0,
  2,9,10,1,5,7,2,0,3,10,1,5,7,2,0,3,4,1,5,7,2,0,3,10,0,3,4,10,0,0,1,0,0,2,0,0,1,0,0,2,3,4,0,0,1,
  0,0,2,0,0,1,0,0,2,0,0,3,0,0,3,4]
private theorem hc_13B_86 : checkStream 13 300 9 [[4,3,2,1],[8,6,0],[7,0],[0],[0],[7,6],[1,5],[2,5],[1]] [[5],[7,4,3,2],[6,4,3,1],[2,1],[2,1],[0],[2],[1],[]] s_13B_86 = some [] := by rfl
private lemma n_13B_86 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,6,0],[7,0],[0],[0],[7,6],[1,5],[2,5],[1]] [[5],[7,4,3,2],[6,4,3,1],[2,1],[2,1],[0],[2],[1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_86

private def s_13B_87 : List Nat := [
  2,3,2,3,0,0,1,2,4,0,0,1,0,0,3,0,0,1,0,0,2,0,0,2,6,2,11,0,4,3,0,4,3,1,4,3,7,5,6,1,2,11,0,9,2,
  7,0,3,4,2,8,0,1,6,1,1,6,0,3,4,11,1,1,0,4,11,9,2,1,1,6,0,2,9,11,1,5,6,0,3,4,11,1,3,0,4,11,9,2,1,
  3,4,0,2,9,11,2,11,7,0,3,4,2,8,0,1,6,1,1,0,4,11,10,2,1,1,6,0,3,4,11,1,1,6,0,2,10,11,1,3,0,4,11,10,2,
  1,5,6,0,3,4,11,1,3,4,0,2,10,11,11,2,8,1,1,6,5,7,3,4,1,1,6,7,3,0,2,1,1,6,7,3,0,2,1,1,6,5,7,3,4,
  8,1,5,7,3,4,0,1,1,5,7,3,4,0,2,1,5,7,3,4,0,2,2,7,0,3,4,1,3,0,4,11,6,1,1,5,6,11,4,0,2,1,5,6,11,
  4,0,2,0,3,4,8,1,1,6,5,7,3,4,1,1,6,11,4,0,2,1,1,6,11,4,0,2,0,1,6,1,1,6,11,4,3,7,12,0,6,1,0,6,5,
  0,6,1,1,6,5,7,3,0,2,1,6,5,7,3,0,2,1,6,5,7,3,0,4,0,0,1,0,0,2,0,0,2,4,0,0,1,2,6,2,11,0,3,4,0,
  3,4,1,3,4,7,5,6,1,2,11,0,9,2,7,0,4,3,2,8,0,1,6,1,1,6,0,4,3,11,1,1,0,3,11,9,2,1,1,6,0,2,9,11,1,
  5,6,0,4,3,11,1,4,0,3,11,9,2,1,4,3,0,2,9,11,2,11,7,0,4,3,2,8,0,1,6,1,1,0,3,11,10,2,1,1,6,0,4,3,11,
  1,1,6,0,2,10,11,1,4,0,3,11,10,2,1,5,6,0,4,3,11,1,4,3,0,2,10,11,11,2,8,1,1,6,5,7,4,3,1,1,6,7,4,0,2,
  1,1,6,7,4,0,2,1,1,6,5,7,4,3,8,1,5,7,4,3,0,1,1,5,7,4,3,0,2,1,5,7,4,3,0,2,2,7,0,4,3,1,4,0,3,
  11,6,1,1,5,6,11,3,0,2,1,5,6,11,3,0,2,0,4,3,8,1,1,6,5,7,4,3,1,1,6,11,3,0,2,1,1,6,11,3,0,2,0,1,6,
  1,1,6,11,3,4,7,12,0,6,1,0,6,5,0,6,1,1,6,5,7,4,0,2,1,6,5,7,4,0,2,1,6,5,7,4,0,3,0,0,1,0,0,2,0,
  0,2,0,0,3,11,0,3,4,2,7,2,7,0,0,1,0,0,2,0,0,2,0,0,3,0,0,4,1,5,6,11,3,0,1,1,5,6,11,3,0,2,1,5,6,
  11,3,0,2,0,5,6,1,5,6,1,0,3,4,1,3,4,0,1,6,5,2,11,2,12,0,4,3,1,4,0,3,11,8,1,1,4,3,0,1,6,5,1,4,3,
  0,2,9,11,1,4,3,0,1,8,11,1,4,0,3,11,9,2,0,4,3,2,12,0,4,3,1,4,0,3,11,8,1,1,4,3,0,1,6,5,1,4,3,0,2,
  10,11,1,4,0,3,11,10,2,1,4,3,0,1,8,11,0,4,3,0,3,4,2,11,0,9,2,0,3,4,2,11,0,3,4,0,3,4,0,0,1,2,3,0,0,
  1,0,0,2,0,0,2,4,0,0,1,0,0,3,0,0,1,0,0,2,0,0,2,0,0,3,4,0,0,1,0,0,2,0,0,2,3,4,0,0,1,2,4,0,0,
  1,0,0,2,0,0,2,0,0,3,0,0,3,0,0,1,0,0,2,0,0,2,0,0,3,0,0,3]
private theorem hc_13B_87 : checkStream 13 300 10 [[4,3,2,1],[8,6,0],[9,0],[0],[0],[7,6],[1,5],[5],[1],[2]] [[5],[7,4,3,2],[8,7,6,4,3,1],[2,1],[2,1],[0],[2],[2,1],[2],[]] s_13B_87 = some [] := by rfl
private lemma n_13B_87 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[8,6,0],[9,0],[0],[0],[7,6],[1,5],[5],[1],[2]] [[5],[7,4,3,2],[8,7,6,4,3,1],[2,1],[2,1],[0],[2],[2,1],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_87

private lemma n_13B_88 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,6,0],[0],[0],[0],[7,6],[1,5],[5],[1]] [[5],[7,4,3,2],[1],[1],[1],[0],[],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,6,7,8]) rfl (
    StepProof.sub (fun hs' => n_13B_84 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_85 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.sub (fun hs' => n_13B_86 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_87 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_13B_89 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[6,0],[0],[0],[0],[7,6],[1,5],[5]] [[5],[4,3,2],[1],[1],[1],[0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 1) (by omega) (by decide) (cs := [7]) rfl (
    StepProof.c4 6 5 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_88 hcard hdegr hdeg3 hno44 hr3 hno hs')
    ))

private def s_13B_90 : List Nat := [
  2,0,3,0,2,3,0,2,0,0,0,2,0,0,1,0,0,1,4,0,0,2,0,0,1,0,0,1,0,0,3,4,7,2,9,0,3,2,0,3,2,1,3,2,6,
  5,7,1,2,9,0,10,4,6,0,2,3,2,8,0,1,7,1,1,7,0,2,3,9,1,1,0,3,9,10,4,1,1,7,0,2,3,9,1,5,7,0,2,3,9,
  1,2,0,3,9,10,4,1,2,3,0,4,10,9,2,9,6,0,2,3,2,8,0,1,7,1,1,0,3,9,11,4,1,1,7,0,2,3,9,1,1,7,0,2,3,
  9,1,2,0,3,9,11,4,1,5,7,0,2,3,9,1,2,3,0,4,11,9,9,2,8,1,1,7,5,6,2,3,1,1,7,5,6,2,3,1,1,7,6,2,0,
  4,1,1,7,6,2,0,4,8,1,5,6,2,3,0,1,2,6,0,2,3,1,2,0,3,9,7,1,0,2,3,1,5,7,9,3,0,4,1,5,7,9,3,0,4,
  8,1,1,7,5,6,2,3,0,1,7,1,1,7,9,3,0,4,1,1,7,9,3,0,4,1,1,7,9,3,2,6,1,5,6,2,3,0,4,1,5,6,2,3,0,
  4,12,0,7,1,0,7,5,0,7,1,1,7,5,6,2,0,3,1,7,5,6,2,0,4,1,7,5,6,2,0,4,0,0,1,0,0,1,3,0,2,0,2,4,0,
  0,3,0,0,1,0,0,1,0,0,2,4,7,2,9,0,2,3,0,2,3,1,2,3,6,5,7,1,2,9,0,10,4,6,0,3,2,2,8,0,1,7,1,1,7,
  0,3,2,9,1,1,0,2,9,10,4,1,1,7,0,3,2,9,1,5,7,0,3,2,9,1,3,0,2,9,10,4,1,3,2,0,4,10,9,2,9,6,0,3,2,
  2,8,0,1,7,1,1,0,2,9,11,4,1,1,7,0,3,2,9,1,1,7,0,3,2,9,1,3,0,2,9,11,4,1,5,7,0,3,2,9,1,3,2,0,4,
  11,9,9,2,8,1,1,7,5,6,3,2,1,1,7,5,6,3,2,1,1,7,6,3,0,4,1,1,7,6,3,0,4,8,1,5,6,3,2,0,1,2,6,0,3,
  2,1,3,0,2,9,7,1,0,3,2,1,5,7,9,2,0,4,1,5,7,9,2,0,4,8,1,1,7,5,6,3,2,0,1,7,1,1,7,9,2,0,4,1,1,
  7,9,2,0,4,1,1,7,9,2,3,6,1,5,6,3,2,0,4,1,5,6,3,2,0,4,12,0,7,1,0,7,5,0,7,1,1,7,5,6,3,0,2,1,7,
  5,6,3,0,4,1,7,5,6,3,0,4,0,0,1,0,0,1,0,0,2,4,2,4,0,0,1,0,0,1,0,0,2,0,0,3,9,0,2,3,1,2,3,0,1,
  7,5,1,2,3,0,4,6,5,2,9,0,2,3,1,8,1,7,5,6,4,6,1,5,7,1,8,9,2,1,4,0,2,9,8,1,1,5,7,1,0,2,9,1,5,
  7,1,0,2,3,2,11,0,6,4,0,6,5,1,6,4,0,3,2,9,1,6,5,7,1,0,3,1,6,4,0,1,8,9,1,5,7,1,0,2,9,0,2,3,2,
  9,6,2,12,0,9,2,1,9,2,0,4,6,5,1,9,11,4,6,0,1,1,9,11,4,0,2,3,1,9,2,3,0,6,4,1,4,11,9,2,0,1,1,4,11,
  9,2,0,1,1,4,11,9,2,0,3,1,5,7,1,0,2,9,1,5,7,1,0,2,9,9,0,0,1,0,0,1,0,0,2,0,0,3,4,9,0,2,3,1,2,
  3,0,1,7,5,2,6,2,6,0,0,1,0,0,3,0,0,4,0,0,4,1,5,7,9,2,0,1,1,5,7,1,0,2,3,1,5,7,9,2,0,4,1,5,7,
  9,2,0,4,2,9,0,2,3,2,10,0,3,2,1,3,2,0,1,7,5,1,3,0,2,9,8,1,1,3,2,0,4,11,9,1,3,2,0,1,8,9,1,3,0,
  2,9,11,4,2,10,0,3,2,1,3,2,0,1,7,5,1,3,0,2,9,8,1,1,3,2,0,4,12,9,1,3,0,2,9,12,4,1,3,2,0,1,8,9,0,
  2,3,2,9,0,11,4,2,9]
private theorem hc_13B_90 : checkStream 13 300 9 [[4,3,2,1],[8,7,0],[3,0],[2,0],[0],[7,6],[5],[1,5],[1]] [[5],[6,4,3,2],[1],[1],[1],[0],[1],[],[]] s_13B_90 = some [] := by rfl
private lemma n_13B_90 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,7,0],[3,0],[2,0],[0],[7,6],[5],[1,5],[1]] [[5],[6,4,3,2],[1],[1],[1],[0],[1],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_90

private def s_13B_91 : List Nat := [
  2,2,3,0,0,2,0,0,2,0,0,1,0,0,1,3,4,0,0,2,0,0,1,0,0,1,0,0,3,0,0,3,7,2,11,0,4,2,0,4,2,1,4,2,6,
  5,7,1,2,11,0,9,3,6,0,2,4,2,8,0,1,7,1,1,7,0,2,4,11,1,1,0,4,11,9,3,1,1,7,0,2,4,11,1,5,7,0,2,4,11,
  1,2,0,4,11,9,3,1,2,4,0,3,9,11,2,11,6,0,2,4,2,8,0,1,7,1,1,0,4,11,10,3,1,1,7,0,2,4,11,1,1,7,0,2,4,
  11,1,2,0,4,11,10,3,1,5,7,0,2,4,11,1,2,4,0,3,10,11,11,2,8,1,1,7,5,6,2,4,1,1,7,6,2,0,3,1,1,7,6,2,0,
  3,1,1,7,5,6,2,4,8,1,5,6,2,4,0,1,1,5,6,2,4,0,3,1,5,6,2,4,0,3,2,6,0,2,4,1,2,0,4,11,7,1,1,5,7,
  11,4,0,3,1,5,7,11,4,0,3,0,2,4,8,1,1,7,5,6,2,4,1,1,7,11,4,0,3,1,1,7,11,4,0,3,0,1,7,1,1,7,11,4,2,
  6,12,0,7,1,0,7,5,0,7,1,1,7,5,6,2,0,3,1,7,5,6,2,0,3,1,7,5,6,2,0,4,0,0,1,0,0,1,3,0,0,2,2,3,0,
  0,1,0,0,1,0,0,2,4,0,0,3,0,0,1,0,0,1,0,0,2,0,0,3,9,0,2,4,1,2,4,0,1,7,5,1,2,4,0,3,6,5,2,9,1,
  8,1,7,5,6,3,0,2,4,6,1,5,7,1,8,9,2,1,3,0,2,9,8,1,1,5,7,1,0,2,9,2,10,0,6,3,0,6,5,1,6,3,0,4,2,
  9,1,6,5,7,1,0,4,1,6,3,0,1,8,9,1,5,7,1,0,2,4,1,5,7,1,0,2,9,2,9,0,2,4,6,2,12,0,9,2,1,9,2,0,3,
  6,5,1,9,10,3,6,0,1,1,9,2,4,0,6,3,1,9,10,3,0,2,4,1,3,10,9,2,0,1,1,3,10,9,2,0,1,1,5,7,1,0,2,9,1,
  3,10,9,2,0,4,1,5,7,1,0,2,9,0,2,4,9,0,0,1,0,0,1,0,0,2,3,4,2,7,2,9,0,2,4,0,2,4,1,2,4,6,5,7,1,
  2,9,0,10,3,6,0,4,2,2,8,0,1,7,1,1,7,0,4,2,9,1,1,0,2,9,10,3,1,1,7,0,3,10,9,1,5,7,0,4,2,9,1,4,0,
  2,9,10,3,1,4,2,0,3,10,9,2,9,6,0,4,2,2,8,0,1,7,1,1,0,2,9,11,3,1,1,7,0,4,2,9,1,1,7,0,3,11,9,1,4,
  0,2,9,11,3,1,5,7,0,4,2,9,1,4,2,0,3,11,9,9,2,8,1,1,7,5,6,4,2,1,1,7,5,6,4,2,1,1,7,6,4,0,3,1,1,
  7,6,4,0,3,8,1,5,6,4,2,0,1,2,6,0,4,2,1,4,0,2,9,7,1,0,4,2,1,5,7,9,2,0,3,1,5,7,9,2,0,3,8,1,1,
  7,5,6,4,2,0,1,7,1,1,7,9,2,0,3,1,1,7,9,2,0,3,1,1,7,9,2,4,6,1,5,6,4,2,0,3,1,5,6,4,2,0,3,12,0,
  7,1,0,7,5,0,7,1,1,7,5,6,4,0,2,1,7,5,6,4,0,3,1,7,5,6,4,0,3,0,0,1,0,0,1,0,0,2,0,0,3,0,0,3,9,
  0,2,4,1,2,4,0,1,7,5,2,6,2,6,0,0,1,0,0,3,0,0,3,0,0,4,1,5,7,9,2,0,1,1,5,7,9,2,0,3,1,5,7,9,2,
  0,3,1,5,7,1,0,2,4,2,9,2,12,0,4,2,1,4,2,0,1,7,5,1,4,0,2,9,8,1,1,4,2,0,3,10,9,0,4,2,1,4,2,0,1,
  8,9,1,4,0,2,9,10,3,2,12,0,4,2,1,4,2,0,1,7,5,1,4,0,2,9,8,1,1,4,2,0,3,11,9,0,4,2,1,4,0,2,9,11,3,
  1,4,2,0,1,8,9,0,2,4,2,9,0,10,3,0,2,4,2,9,0,2,4,0,2,4]
private theorem hc_13B_91 : checkStream 13 300 9 [[4,3,2,1],[8,7,0],[4,0],[0],[2,0],[7,6],[5],[1,5],[1]] [[5],[6,4,3,2],[3,1],[2,1],[1],[0],[1],[],[]] s_13B_91 = some [] := by rfl
private lemma n_13B_91 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,7,0],[4,0],[0],[2,0],[7,6],[5],[1,5],[1]] [[5],[6,4,3,2],[3,1],[2,1],[1],[0],[1],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_91

private def s_13B_92 : List Nat := [
  2,0,0,1,0,0,1,3,2,3,0,0,2,0,0,1,0,0,1,0,0,2,4,0,0,2,0,0,1,0,0,1,0,0,2,0,0,3,10,0,3,4,1,3,4,
  0,1,7,5,1,3,4,0,2,6,5,2,10,1,8,1,7,5,6,2,0,3,4,6,1,5,7,1,8,10,3,1,2,0,3,10,8,1,1,5,7,1,0,3,10,
  2,9,0,6,2,0,6,5,1,6,2,0,4,3,10,1,6,5,7,1,0,4,1,6,2,0,1,8,10,1,5,7,1,0,3,4,1,5,7,1,0,3,10,2,10,
  0,3,4,6,2,12,0,10,3,1,10,3,0,2,6,5,1,10,9,2,6,0,1,1,10,3,4,0,6,2,1,10,9,2,0,3,4,1,2,9,10,3,0,1,1,
  2,9,10,3,0,1,1,5,7,1,0,3,10,1,2,9,10,3,0,4,1,5,7,1,0,3,10,0,3,4,10,0,0,2,0,0,1,0,0,1,0,0,2,3,4,
  0,0,2,0,0,1,0,0,1,0,0,2,0,0,3,0,0,3,4]
private theorem hc_13B_92 : checkStream 13 300 9 [[4,3,2,1],[8,7,0],[6,0],[0],[0],[7,6],[2,5],[1,5],[1]] [[5],[6,4,3,2],[4,3,1],[2,1],[2,1],[0],[1],[],[]] s_13B_92 = some [] := by rfl
private lemma n_13B_92 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,7,0],[6,0],[0],[0],[7,6],[2,5],[1,5],[1]] [[5],[6,4,3,2],[4,3,1],[2,1],[2,1],[0],[1],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_92

private def s_13B_93 : List Nat := [
  2,3,2,3,2,4,0,0,3,0,0,1,0,0,1,0,0,2,0,0,2,7,2,11,0,4,3,0,4,3,1,4,3,6,5,7,1,2,11,0,9,2,6,0,3,
  4,2,8,0,1,7,1,1,7,0,3,4,11,1,1,0,4,11,9,2,1,1,7,0,2,9,11,1,5,7,0,3,4,11,1,3,0,4,11,9,2,1,3,4,0,
  2,9,11,2,11,6,0,3,4,2,8,0,1,7,1,1,0,4,11,10,2,1,1,7,0,3,4,11,1,1,7,0,2,10,11,1,3,0,4,11,10,2,1,5,7,
  0,3,4,11,1,3,4,0,2,10,11,11,2,8,1,1,7,5,6,3,4,1,1,7,6,3,0,2,1,1,7,6,3,0,2,1,1,7,5,6,3,4,8,1,5,
  6,3,4,0,1,1,5,6,3,4,0,2,1,5,6,3,4,0,2,2,6,0,3,4,1,3,0,4,11,7,1,1,5,7,11,4,0,2,1,5,7,11,4,0,2,
  0,3,4,8,1,1,7,5,6,3,4,1,1,7,11,4,0,2,1,1,7,11,4,0,2,0,1,7,1,1,7,11,4,3,6,12,0,7,1,0,7,5,0,7,1,
  1,7,5,6,3,0,2,1,7,5,6,3,0,2,1,7,5,6,3,0,4,0,0,1,0,0,1,0,0,2,0,0,2,4,2,7,2,11,0,3,4,0,3,4,1,
  3,4,6,5,7,1,2,11,0,9,2,6,0,4,3,2,8,0,1,7,1,1,7,0,4,3,11,1,1,0,3,11,9,2,1,1,7,0,2,9,11,1,5,7,0,
  4,3,11,1,4,0,3,11,9,2,1,4,3,0,2,9,11,2,11,6,0,4,3,2,8,0,1,7,1,1,0,3,11,10,2,1,1,7,0,4,3,11,1,1,7,
  0,2,10,11,1,4,0,3,11,10,2,1,5,7,0,4,3,11,1,4,3,0,2,10,11,11,2,8,1,1,7,5,6,4,3,1,1,7,6,4,0,2,1,1,7,
  6,4,0,2,1,1,7,5,6,4,3,8,1,5,6,4,3,0,1,1,5,6,4,3,0,2,1,5,6,4,3,0,2,2,6,0,4,3,1,4,0,3,11,7,1,
  1,5,7,11,3,0,2,1,5,7,11,3,0,2,0,4,3,8,1,1,7,5,6,4,3,1,1,7,11,3,0,2,1,1,7,11,3,0,2,0,1,7,1,1,7,
  11,3,4,6,12,0,7,1,0,7,5,0,7,1,1,7,5,6,4,0,2,1,7,5,6,4,0,2,1,7,5,6,4,0,3,0,0,1,0,0,1,0,0,2,0,
  0,2,0,0,3,11,0,3,4,1,3,4,0,1,7,5,2,6,2,6,0,0,1,0,0,2,0,0,2,0,0,4,1,5,7,11,3,0,1,1,5,7,11,3,0,
  2,1,5,7,11,3,0,2,1,5,7,1,0,3,4,2,11,2,12,0,4,3,1,4,3,0,1,7,5,1,4,0,3,11,8,1,1,4,3,0,2,9,11,1,4,
  3,0,1,8,11,1,4,0,3,11,9,2,0,4,3,2,12,0,4,3,1,4,3,0,1,7,5,1,4,0,3,11,8,1,1,4,3,0,2,10,11,1,4,0,3,
  11,10,2,1,4,3,0,1,8,11,0,4,3,0,3,4,2,11,0,9,2,0,3,4,2,11,0,3,4,0,3,4,2,3,0,0,1,0,0,1,0,0,2,0,0,
  2,4,0,0,3,0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,4,0,0,1,0,0,1,0,0,2,0,0,2,3,4,2,4,0,0,1,0,0,1,0,0,
  2,0,0,2,0,0,3,0,0,3,0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,0,0,3]
private theorem hc_13B_93 : checkStream 13 300 10 [[4,3,2,1],[8,7,0],[9,0],[0],[0],[7,6],[5],[1,5],[1],[2]] [[5],[6,4,3,2],[8,7,6,4,3,1],[2,1],[2,1],[0],[2,1],[2],[2],[]] s_13B_93 = some [] := by rfl
private lemma n_13B_93 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[8,7,0],[9,0],[0],[0],[7,6],[5],[1,5],[1],[2]] [[5],[6,4,3,2],[8,7,6,4,3,1],[2,1],[2,1],[0],[2,1],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_93

private lemma n_13B_94 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,7,0],[0],[0],[0],[7,6],[5],[1,5],[1]] [[5],[6,4,3,2],[1],[1],[1],[0],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,6,7,8]) rfl (
    StepProof.sub (fun hs' => n_13B_90 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_91 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_92 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_93 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_13B_95 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[7,0],[0],[0],[0],[7,6],[5],[1,5]] [[5],[6,4,3,2],[1],[1],[1],[0],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 1) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_13B_94 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private def s_13B_96 : List Nat := [
  3,0,2,0,0,0,2,2,4,0,0,2,0,0,3,0,0,1,0,0,1,4,6,0,2,3,0,2,3,1,5,7,3,2,0,1,1,5,7,3,2,0,1,1,5,
  7,3,2,0,4,1,5,7,3,2,0,4,7,0,3,2,1,5,6,2,3,0,1,1,5,6,2,3,0,1,1,5,6,2,3,0,4,1,5,6,2,3,0,4,0,
  5,6,0,0,1,0,0,1,4,0,0,2,2,4,0,0,1,0,0,1,0,0,3,7,2,10,0,3,2,0,3,2,2,10,0,8,1,1,3,2,6,5,7,4,6,
  0,2,3,1,5,7,0,2,3,10,1,2,0,3,10,8,1,2,11,0,4,7,1,4,7,0,2,3,10,1,4,0,3,10,8,1,1,4,7,0,1,8,10,1,2,
  3,0,1,8,10,2,10,1,3,2,6,5,7,4,6,0,2,3,1,2,0,3,10,9,1,1,5,7,0,2,3,10,2,11,0,4,7,1,4,0,3,10,9,1,1,
  4,7,0,2,3,10,1,4,7,0,1,9,10,1,2,3,0,1,9,10,1,3,2,6,5,7,4,10,2,11,1,4,7,5,6,2,3,1,4,7,6,2,0,1,1,
  4,7,6,2,0,1,1,4,7,5,6,2,3,11,1,5,6,2,3,0,1,1,5,6,2,3,0,1,2,6,0,2,3,1,5,7,10,3,0,1,1,5,7,10,3,
  0,1,0,2,3,1,2,0,3,10,7,4,10,0,3,2,1,7,5,6,2,0,1,1,7,5,6,2,0,1,0,7,4,1,3,0,4,7,5,6,1,5,6,2,3,
  0,4,12,0,7,4,0,7,5,1,7,5,6,2,0,1,1,7,5,6,2,0,1,1,7,5,6,2,0,3,0,7,4,0,0,1,0,0,1,0,0,3,4,7,2,
  7,0,0,2,0,0,1,0,0,1,0,0,3,0,0,4,0,0,4,2,7,1,5,6,2,3,0,1,1,5,6,2,3,0,1,2,10,0,3,2,1,7,5,6,2,
  0,1,1,7,5,6,2,0,1,1,7,5,6,2,0,4,1,7,5,6,2,0,4,1,5,6,2,3,0,4,1,5,6,2,3,0,4,1,5,6,2,3,0,1,1,
  5,6,2,3,0,1,2,6,0,2,3,1,5,7,10,3,0,1,1,5,7,10,3,0,1,0,2,3,1,5,7,10,3,0,4,1,5,7,10,3,0,4,1,5,6,
  2,3,0,4,1,5,6,2,3,0,4]
private theorem hc_13B_96 : checkStream 13 300 10 [[4,3,2,1],[9,8,0],[6,3,0],[2,0],[0],[7,6],[2,5],[5],[1],[1]] [[5],[7,6,4,3,2],[4,1],[1],[2,1],[0],[1],[1],[],[]] s_13B_96 = some [] := by rfl
private lemma n_13B_96 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[9,8,0],[6,3,0],[2,0],[0],[7,6],[2,5],[5],[1],[1]] [[5],[7,6,4,3,2],[4,1],[1],[2,1],[0],[1],[1],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_96

private def s_13B_97 : List Nat := [
  3,0,2,0,2,4,0,0,3,0,0,2,0,0,1,0,0,1,4,6,0,3,2,0,3,2,1,5,7,2,3,0,1,1,5,7,2,3,0,1,1,5,7,2,3,
  0,4,1,5,7,2,3,0,4,7,0,2,3,1,5,6,3,2,0,1,1,5,6,3,2,0,1,1,5,6,3,2,0,4,1,5,6,3,2,0,4,0,5,6,0,
  0,2,0,0,1,0,0,1,4,2,4,0,0,2,0,0,1,0,0,1,0,0,3,6,2,10,0,3,2,0,3,2,2,10,0,8,1,1,3,2,7,5,6,4,7,
  0,2,3,1,5,6,0,2,3,10,1,2,0,3,10,8,1,2,11,0,4,6,1,4,6,0,2,3,10,1,4,0,3,10,8,1,1,4,6,0,1,8,10,1,2,
  3,0,1,8,10,2,10,1,3,2,7,5,6,4,7,0,2,3,1,2,0,3,10,9,1,1,5,6,0,2,3,10,2,11,0,4,6,1,4,0,3,10,9,1,1,
  4,6,0,2,3,10,1,4,6,0,1,9,10,1,2,3,0,1,9,10,1,3,2,7,5,6,4,10,2,11,1,4,6,5,7,2,3,1,4,6,7,2,0,1,1,
  4,6,7,2,0,1,1,4,6,5,7,2,3,11,1,5,7,2,3,0,1,1,5,7,2,3,0,1,2,7,0,2,3,1,5,6,10,3,0,1,1,5,6,10,3,
  0,1,0,2,3,1,2,0,3,10,6,4,10,0,3,2,1,6,5,7,2,0,1,1,6,5,7,2,0,1,0,6,4,1,3,0,4,6,5,7,1,5,7,2,3,
  0,4,12,0,6,4,0,6,5,1,6,5,7,2,0,1,1,6,5,7,2,0,1,1,6,5,7,2,0,3,0,6,4,0,0,2,0,0,1,0,0,1,0,0,3,
  4,6,2,6,0,0,2,0,0,1,0,0,1,0,0,3,0,0,4,0,0,4,2,6,1,5,7,2,3,0,1,1,5,7,2,3,0,1,2,10,0,3,2,1,6,
  5,7,2,0,1,1,6,5,7,2,0,1,1,6,5,7,2,0,4,1,6,5,7,2,0,4,1,5,7,2,3,0,4,1,5,7,2,3,0,4,1,5,7,2,3,
  0,1,1,5,7,2,3,0,1,2,6,1,5,7,2,3,0,4,1,5,7,2,3,0,4,1,5,7,2,3,0,4,1,5,7,2,3,0,4]
private theorem hc_13B_97 : checkStream 13 300 10 [[4,3,2,1],[9,8,0],[7,3,0],[2,0],[0],[7,6],[5],[2,5],[1],[1]] [[5],[7,6,4,3,2],[6,4,1],[1],[2,1],[0],[2,1],[1],[],[]] s_13B_97 = some [] := by rfl
private lemma n_13B_97 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[9,8,0],[7,3,0],[2,0],[0],[7,6],[5],[2,5],[1],[1]] [[5],[7,6,4,3,2],[6,4,1],[1],[2,1],[0],[2,1],[1],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_97

private def s_13B_98 : List Nat := [
  4,0,0,3,2,4,0,0,1,0,0,1,0,0,2,7,2,10,0,2,3,0,2,3,2,10,0,8,1,1,2,3,6,5,7,4,6,0,3,2,1,5,7,0,3,
  2,10,1,3,0,2,10,8,1,2,11,0,4,7,1,4,7,0,3,2,10,1,4,0,2,10,8,1,1,4,7,0,1,8,10,1,3,2,0,1,8,10,2,10,1,
  2,3,6,5,7,4,6,0,3,2,1,3,0,2,10,9,1,1,5,7,0,3,2,10,2,11,0,4,7,1,4,0,2,10,9,1,1,4,7,0,3,2,10,1,4,
  7,0,1,9,10,1,3,2,0,1,9,10,1,2,3,6,5,7,4,10,2,11,1,4,7,5,6,3,2,1,4,7,6,3,0,1,1,4,7,6,3,0,1,1,4,
  7,5,6,3,2,11,1,5,6,3,2,0,1,1,5,6,3,2,0,1,2,6,0,3,2,1,5,7,10,2,0,1,1,5,7,10,2,0,1,0,3,2,1,3,0,
  2,10,7,4,10,0,2,3,1,7,5,6,3,0,1,1,7,5,6,3,0,1,0,7,4,1,2,0,4,7,5,6,1,5,6,3,2,0,4,12,0,7,4,0,7,
  5,1,7,5,6,3,0,1,1,7,5,6,3,0,1,1,7,5,6,3,0,2,0,7,4,0,0,1,0,0,1,0,0,2,4,7,2,7,0,0,3,0,0,1,0,
  0,1,0,0,2,0,0,4,0,0,4,2,7,1,5,6,3,2,0,1,1,5,6,3,2,0,1,2,10,0,2,3,1,7,5,6,3,0,1,1,7,5,6,3,0,
  1,1,7,5,6,3,0,4,1,7,5,6,3,0,4,1,5,6,3,2,0,4,1,5,6,3,2,0,4,1,5,6,3,2,0,1,1,5,6,3,2,0,1,2,6,
  0,3,2,1,5,7,10,2,0,1,1,5,7,10,2,0,1,0,3,2,1,5,7,10,2,0,4,1,5,7,10,2,0,4,1,5,6,3,2,0,4,1,5,6,3,
  2,0,4]
private theorem hc_13B_98 : checkStream 13 300 11 [[4,3,2,1],[9,8,0],[10,3,0],[6,2,0],[0],[7,6],[3,5],[5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,1],[4,1],[3,2,1],[0],[2,1],[2,1],[2],[2],[]] s_13B_98 = some [] := by rfl
private lemma n_13B_98 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[4,3,2,1],[9,8,0],[10,3,0],[6,2,0],[0],[7,6],[3,5],[5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,1],[4,1],[3,2,1],[0],[2,1],[2,1],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_98

private def s_13B_99 : List Nat := [
  4,2,4,0,0,3,0,0,1,0,0,1,0,0,2,6,2,10,0,2,3,0,2,3,2,10,0,8,1,1,2,3,7,5,6,4,7,0,3,2,1,5,6,0,3,
  2,10,1,3,0,2,10,8,1,2,11,0,4,6,1,4,6,0,3,2,10,1,4,0,2,10,8,1,1,4,6,0,1,8,10,1,3,2,0,1,8,10,2,10,1,
  2,3,7,5,6,4,7,0,3,2,1,3,0,2,10,9,1,1,5,6,0,3,2,10,2,11,0,4,6,1,4,0,2,10,9,1,1,4,6,0,3,2,10,1,4,
  6,0,1,9,10,1,3,2,0,1,9,10,1,2,3,7,5,6,4,10,2,11,1,4,6,5,7,3,2,1,4,6,7,3,0,1,1,4,6,7,3,0,1,1,4,
  6,5,7,3,2,11,1,5,7,3,2,0,1,1,5,7,3,2,0,1,2,7,0,3,2,1,5,6,10,2,0,1,1,5,6,10,2,0,1,0,3,2,1,3,0,
  2,10,6,4,10,0,2,3,1,6,5,7,3,0,1,1,6,5,7,3,0,1,0,6,4,1,2,0,4,6,5,7,1,5,7,3,2,0,4,12,0,6,4,0,6,
  5,1,6,5,7,3,0,1,1,6,5,7,3,0,1,1,6,5,7,3,0,2,0,6,4,0,0,3,0,0,1,0,0,1,0,0,2,4,6,2,6,0,0,3,0,
  0,1,0,0,1,0,0,2,0,0,4,0,0,4,2,6,1,5,7,3,2,0,1,1,5,7,3,2,0,1,2,10,0,2,3,1,6,5,7,3,0,1,1,6,5,
  7,3,0,1,1,6,5,7,3,0,4,1,6,5,7,3,0,4,1,5,7,3,2,0,4,1,5,7,3,2,0,4,1,5,7,3,2,0,1,1,5,7,3,2,0,
  1,2,6,1,5,7,3,2,0,4,1,5,7,3,2,0,4,1,5,7,3,2,0,4,1,5,7,3,2,0,4]
private theorem hc_13B_99 : checkStream 13 300 11 [[4,3,2,1],[9,8,0],[10,3,0],[7,2,0],[0],[7,6],[5],[3,5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,1],[6,4,1],[3,2,1],[0],[3,2,1],[2,1],[2],[2],[]] s_13B_99 = some [] := by rfl
private lemma n_13B_99 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[4,3,2,1],[9,8,0],[10,3,0],[7,2,0],[0],[7,6],[5],[3,5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,1],[6,4,1],[3,2,1],[0],[3,2,1],[2,1],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_99

private def s_13B_100 : List Nat := [
  4,2,4,0,6,5,0,0,1,0,0,1,0,0,2,0,0,3,10,0,2,3,2,7,2,7,0,0,1,0,0,1,0,0,2,0,0,3,0,0,4,1,5,6,10,
  2,0,1,1,5,6,10,2,0,1,0,5,6,1,5,6,4,0,2,3,1,5,6,10,2,0,4,1,2,3,0,4,6,5,2,10,0,8,1,0,2,3,2,11,0,
  3,2,1,3,0,2,10,12,4,1,3,2,0,4,6,5,1,3,2,0,4,12,10,1,3,0,2,10,8,1,1,3,2,0,1,8,10,2,10,0,2,3,2,11,0,
  3,2,1,3,0,2,10,12,4,1,3,2,0,4,6,5,1,3,0,2,10,9,1,1,3,2,0,4,12,10,1,3,2,0,1,9,10,0,2,3,2,10,2,4,0,
  0,1,0,0,1,0,0,2,0,0,3,10,0,2,3,1,2,3,0,4,7,5,2,6,2,6,0,0,1,0,0,1,0,0,3,0,0,4,1,5,7,10,2,0,1,
  1,5,7,10,2,0,1,1,5,7,4,0,2,3,1,5,7,10,2,0,4,2,10,0,8,1,0,2,3,2,11,0,3,2,1,3,2,0,4,7,5,1,3,0,2,
  10,12,4,1,3,2,0,4,12,10,1,3,0,2,10,8,1,1,3,2,0,1,8,10,2,10,0,2,3,2,11,0,3,2,1,3,2,0,4,7,5,1,3,0,2,
  10,12,4,1,3,0,2,10,9,1,1,3,2,0,4,12,10,1,3,2,0,1,9,10,0,2,3,2,10,0,0,1,0,0,1,0,0,2,0,0,3,4]
private theorem hc_13B_100 : checkStream 13 300 12 [[4,3,2,1],[9,8,0],[10,3,0],[11,2,0],[0],[7,6],[5],[5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,4,1],[10,9,8,7,6,4,1],[3,2,1],[0],[3,2,1],[3,2,1],[3,2],[3,2],[3],[]] s_13B_100 = some [] := by rfl
private lemma n_13B_100 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 12 [[4,3,2,1],[9,8,0],[10,3,0],[11,2,0],[0],[7,6],[5],[5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,4,1],[10,9,8,7,6,4,1],[3,2,1],[0],[3,2,1],[3,2,1],[3,2],[3,2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_100

private lemma n_13B_101 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[4,3,2,1],[9,8,0],[10,3,0],[2,0],[0],[7,6],[5],[5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,1],[1],[2,1],[0],[2,1],[2,1],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,8,9,10]) rfl (
    StepProof.c4 2 0 rfl (
    StepProof.sub (fun hs' => n_13B_98 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_99 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_100 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_13B_102 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[9,8,0],[3,0],[2,0],[0],[7,6],[5],[5],[1],[1]] [[5],[7,6,4,3,2],[1],[1],[1],[0],[1],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [4,6,7,8,9]) rfl (
    StepProof.c4 3 0 rfl (
    StepProof.sub (fun hs' => n_13B_96 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_97 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_101 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_13B_103 : List Nat := [
  3,0,0,2,0,0,2,2,3,0,0,1,0,0,1,4,0,0,2,0,0,3,0,0,1,0,0,1,0,0,3,7,2,11,0,4,2,0,4,2,2,11,0,8,1,
  1,4,2,6,5,7,3,6,0,2,4,1,5,7,0,2,4,11,1,2,0,4,11,8,1,2,10,0,3,7,1,3,7,0,2,4,11,1,3,0,4,11,8,1,1,
  3,7,0,1,8,11,1,2,4,0,1,8,11,2,11,1,4,2,6,5,7,3,6,0,2,4,1,2,0,4,11,9,1,1,5,7,0,2,4,11,2,10,0,3,7,
  1,3,0,4,11,9,1,1,3,7,0,2,4,11,1,3,7,0,1,9,11,1,2,4,0,1,9,11,1,4,2,6,5,7,3,11,2,10,1,3,7,5,6,2,4,
  1,3,7,6,2,0,1,1,3,7,6,2,0,1,1,3,7,5,6,2,4,10,1,5,6,2,4,0,1,1,5,6,2,4,0,1,1,5,6,2,4,0,3,2,6,
  0,2,4,1,5,7,11,4,0,1,1,5,7,11,4,0,1,1,2,0,4,11,7,3,0,2,4,10,1,3,7,5,6,2,4,1,3,7,11,4,0,1,1,3,7,
  11,4,0,1,0,3,7,1,3,7,11,4,2,6,12,0,7,3,0,7,5,1,7,5,6,2,0,1,1,7,5,6,2,0,1,0,7,3,1,7,5,6,2,0,4,
  0,0,1,0,0,1,3,4,0,0,2,2,6,0,2,4,0,2,4,1,5,7,4,2,0,1,1,5,7,4,2,0,1,1,5,7,4,2,0,3,1,5,7,4,2,
  0,3,7,0,4,2,1,5,6,2,4,0,1,1,5,6,2,4,0,1,1,5,6,2,4,0,3,1,5,6,2,4,0,3,0,5,6,0,0,1,0,0,1,0,0,
  3,0,0,3,7,2,7,0,0,2,0,0,1,0,0,1,0,0,3,0,0,3,0,0,4,2,7,1,5,6,2,4,0,1,1,5,6,2,4,0,1,1,5,6,2,
  4,0,3,1,5,6,2,4,0,3,2,12,0,4,2,1,7,5,6,2,0,1,1,7,5,6,2,0,1,1,7,5,6,2,0,3,1,7,5,6,2,0,3,1,5,
  6,2,4,0,1,1,5,6,2,4,0,1,1,5,6,2,4,0,3,1,5,6,2,4,0,3,2,6,0,2,4,1,5,7,12,4,0,1,1,5,7,12,4,0,1,
  1,5,7,12,4,0,3,1,5,7,12,4,0,3,0,2,4]
private theorem hc_13B_103 : checkStream 13 300 10 [[4,3,2,1],[9,8,0],[6,4,0],[0],[2,0],[7,6],[2,5],[5],[1],[1]] [[5],[7,6,4,3,2],[3,1],[2,1],[1],[0],[1],[1],[],[]] s_13B_103 = some [] := by rfl
private lemma n_13B_103 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[9,8,0],[6,4,0],[0],[2,0],[7,6],[2,5],[5],[1],[1]] [[5],[7,6,4,3,2],[3,1],[2,1],[1],[0],[1],[1],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_103

private def s_13B_104 : List Nat := [
  3,0,0,2,2,3,0,0,2,0,0,1,0,0,1,4,0,0,3,0,0,2,0,0,1,0,0,1,0,0,3,6,2,11,0,4,2,0,4,2,2,11,0,8,1,
  1,4,2,7,5,6,3,7,0,2,4,1,5,6,0,2,4,11,1,2,0,4,11,8,1,2,10,0,3,6,1,3,6,0,2,4,11,1,3,0,4,11,8,1,1,
  3,6,0,1,8,11,1,2,4,0,1,8,11,2,11,1,4,2,7,5,6,3,7,0,2,4,1,2,0,4,11,9,1,1,5,6,0,2,4,11,2,10,0,3,6,
  1,3,0,4,11,9,1,1,3,6,0,2,4,11,1,3,6,0,1,9,11,1,2,4,0,1,9,11,1,4,2,7,5,6,3,11,2,10,1,3,6,5,7,2,4,
  1,3,6,7,2,0,1,1,3,6,7,2,0,1,1,3,6,5,7,2,4,10,1,5,7,2,4,0,1,1,5,7,2,4,0,1,1,5,7,2,4,0,3,2,7,
  0,2,4,1,5,6,11,4,0,1,1,5,6,11,4,0,1,1,2,0,4,11,6,3,0,2,4,10,1,3,6,5,7,2,4,1,3,6,11,4,0,1,1,3,6,
  11,4,0,1,0,3,6,1,3,6,11,4,2,7,12,0,6,3,0,6,5,1,6,5,7,2,0,1,1,6,5,7,2,0,1,0,6,3,1,6,5,7,2,0,4,
  0,0,2,0,0,1,0,0,1,3,4,2,6,0,4,2,0,4,2,1,5,7,2,4,0,1,1,5,7,2,4,0,1,1,5,7,2,4,0,3,1,5,7,2,4,
  0,3,7,0,2,4,1,5,6,4,2,0,1,1,5,6,4,2,0,1,1,5,6,4,2,0,3,1,5,6,4,2,0,3,0,5,6,0,0,2,0,0,1,0,0,
  1,0,0,3,0,0,3,6,2,6,0,0,2,0,0,1,0,0,1,0,0,3,0,0,3,0,0,4,2,6,1,5,7,2,4,0,1,1,5,7,2,4,0,1,1,
  5,7,2,4,0,3,1,5,7,2,4,0,3,2,12,0,4,2,1,6,5,7,2,0,1,1,6,5,7,2,0,1,1,6,5,7,2,0,3,1,6,5,7,2,0,
  3,1,5,7,2,4,0,1,1,5,7,2,4,0,1,1,5,7,2,4,0,3,1,5,7,2,4,0,3,2,6]
private theorem hc_13B_104 : checkStream 13 300 10 [[4,3,2,1],[9,8,0],[7,4,0],[0],[2,0],[7,6],[5],[2,5],[1],[1]] [[5],[7,6,4,3,2],[6,3,1],[2,1],[1],[0],[2,1],[1],[],[]] s_13B_104 = some [] := by rfl
private lemma n_13B_104 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[9,8,0],[7,4,0],[0],[2,0],[7,6],[5],[2,5],[1],[1]] [[5],[7,6,4,3,2],[6,3,1],[2,1],[1],[0],[2,1],[1],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_104

private def s_13B_105 : List Nat := [
  3,0,6,5,0,0,1,0,0,1,0,0,2,4,0,0,3,2,6,2,10,0,2,4,0,2,4,2,10,0,8,1,1,2,4,7,5,6,3,7,0,4,2,1,5,
  6,0,4,2,10,1,4,0,2,10,8,1,2,11,0,3,6,1,3,6,0,4,2,10,1,3,0,2,10,8,1,1,3,6,0,1,8,10,1,4,2,0,1,8,10,
  2,10,1,2,4,7,5,6,3,7,0,4,2,1,4,0,2,10,9,1,1,5,6,0,4,2,10,2,11,0,3,6,1,3,0,2,10,9,1,1,3,6,0,4,2,
  10,1,3,6,0,1,9,10,1,4,2,0,1,9,10,1,2,4,7,5,6,3,10,2,11,1,3,6,5,7,4,2,1,3,6,7,4,0,1,1,3,6,7,4,0,
  1,1,3,6,5,7,4,2,11,1,5,7,4,2,0,1,1,5,7,4,2,0,1,2,7,0,4,2,1,5,6,10,2,0,1,1,5,6,10,2,0,1,0,4,2,
  1,4,0,2,10,6,3,10,0,2,4,1,6,5,7,4,0,1,1,6,5,7,4,0,1,0,6,3,1,2,0,3,6,5,7,1,5,7,4,2,0,3,12,0,6,
  3,0,6,5,1,6,5,7,4,0,1,1,6,5,7,4,0,1,1,6,5,7,4,0,2,0,6,3,0,0,1,0,0,1,0,0,2,0,0,3,10,0,2,4,2,
  7,2,7,0,0,1,0,0,1,0,0,2,0,0,3,0,0,4,1,5,6,10,2,0,1,1,5,6,10,2,0,1,0,5,6,1,5,6,10,2,0,3,1,5,6,
  3,0,2,4,1,2,4,0,3,6,5,2,10,0,8,1,2,12,0,4,2,1,4,0,2,10,11,3,1,4,2,0,3,6,5,1,4,2,0,3,11,10,1,4,0,
  2,10,8,1,0,4,2,1,4,2,0,1,8,10,0,2,4,2,10,2,12,0,4,2,1,4,0,2,10,11,3,1,4,2,0,3,6,5,1,4,0,2,10,9,1,
  1,4,2,0,3,11,10,0,4,2,1,4,2,0,1,9,10,0,2,4,2,10,0,2,4,0,2,4]
private theorem hc_13B_105 : checkStream 13 300 11 [[4,3,2,1],[9,8,0],[10,4,0],[6,0],[2,0],[7,6],[3,5],[5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[4,2,1],[3,1],[0],[2,1],[2,1],[2],[2],[]] s_13B_105 = some [] := by rfl
private lemma n_13B_105 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[4,3,2,1],[9,8,0],[10,4,0],[6,0],[2,0],[7,6],[3,5],[5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[4,2,1],[3,1],[0],[2,1],[2,1],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_105

private def s_13B_106 : List Nat := [
  3,0,0,1,0,0,1,0,0,2,4,2,7,2,10,0,2,4,0,2,4,2,10,0,8,1,1,2,4,6,5,7,3,6,0,4,2,1,5,7,0,4,2,10,1,
  4,0,2,10,8,1,2,11,0,3,7,1,3,7,0,4,2,10,1,3,0,2,10,8,1,1,3,7,0,1,8,10,1,4,2,0,1,8,10,2,10,1,2,4,6,
  5,7,3,6,0,4,2,1,4,0,2,10,9,1,1,5,7,0,4,2,10,2,11,0,3,7,1,3,0,2,10,9,1,1,3,7,0,4,2,10,1,3,7,0,1,
  9,10,1,4,2,0,1,9,10,1,2,4,6,5,7,3,10,2,11,1,3,7,5,6,4,2,1,3,7,6,4,0,1,1,3,7,6,4,0,1,1,3,7,5,6,
  4,2,11,1,5,6,4,2,0,1,1,5,6,4,2,0,1,2,6,0,4,2,1,5,7,10,2,0,1,1,5,7,10,2,0,1,0,4,2,1,4,0,2,10,7,
  3,10,0,2,4,1,7,5,6,4,0,1,1,7,5,6,4,0,1,0,7,3,1,2,0,3,7,5,6,1,5,6,4,2,0,3,12,0,7,3,0,7,5,1,7,
  5,6,4,0,1,1,7,5,6,4,0,1,1,7,5,6,4,0,2,0,7,3,0,0,3,0,0,1,0,0,1,0,0,2,0,0,3,10,0,2,4,1,2,4,0,
  3,7,5,2,6,2,6,0,0,1,0,0,1,0,0,3,0,0,4,1,5,7,10,2,0,1,1,5,7,10,2,0,1,1,5,7,10,2,0,3,1,5,7,3,0,
  2,4,2,10,0,8,1,2,12,0,4,2,1,4,2,0,3,7,5,1,4,0,2,10,11,3,1,4,2,0,3,11,10,1,4,0,2,10,8,1,0,4,2,1,4,
  2,0,1,8,10,0,2,4,2,10,2,12,0,4,2,1,4,2,0,3,7,5,1,4,0,2,10,11,3,1,4,0,2,10,9,1,1,4,2,0,3,11,10,0,4,
  2,1,4,2,0,1,9,10,0,2,4,2,10,0,2,4,0,2,4]
private theorem hc_13B_106 : checkStream 13 300 11 [[4,3,2,1],[9,8,0],[10,4,0],[7,0],[2,0],[7,6],[5],[3,5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[6,4,2,1],[3,1],[0],[3,2,1],[2,1],[2],[2],[]] s_13B_106 = some [] := by rfl
private lemma n_13B_106 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[4,3,2,1],[9,8,0],[10,4,0],[7,0],[2,0],[7,6],[5],[3,5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[6,4,2,1],[3,1],[0],[3,2,1],[2,1],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_106

private def s_13B_107 : List Nat := [
  3,4,2,7,2,7,0,0,4,0,0,1,0,0,1,0,0,2,0,0,3,0,0,3,2,7,1,5,6,4,2,0,1,1,5,6,4,2,0,1,2,10,0,2,4,
  1,7,5,6,4,0,1,1,7,5,6,4,0,1,1,7,5,6,4,0,3,1,7,5,6,4,0,3,1,5,6,4,2,0,3,1,5,6,4,2,0,3,1,5,6,
  4,2,0,1,1,5,6,4,2,0,1,2,6,0,4,2,1,5,7,10,2,0,1,1,5,7,10,2,0,1,0,4,2,1,5,7,10,2,0,3,1,5,7,10,2,
  0,3,1,5,6,4,2,0,3,1,5,6,4,2,0,3,2,6,2,6,0,0,4,0,0,1,0,0,1,0,0,2,0,0,3,0,0,3,2,6,1,5,7,4,2,
  0,1,1,5,7,4,2,0,1,2,10,0,2,4,1,6,5,7,4,0,1,1,6,5,7,4,0,1,1,6,5,7,4,0,3,1,6,5,7,4,0,3,1,5,7,
  4,2,0,3,1,5,7,4,2,0,3,1,5,7,4,2,0,1,1,5,7,4,2,0,1,2,6,1,5,7,4,2,0,3,1,5,7,4,2,0,3,1,5,7,4,
  2,0,3,1,5,7,4,2,0,3,0,0,1,0,0,1,0,0,2,0,0,3,0,0,3]
private theorem hc_13B_107 : checkStream 13 300 12 [[4,3,2,1],[9,8,0],[10,4,0],[11,0],[2,0],[7,6],[5],[5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,7,6,4,2,1],[3,1],[0],[3,2,1],[3,2,1],[3,2],[3,2],[3],[]] s_13B_107 = some [] := by rfl
private lemma n_13B_107 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 12 [[4,3,2,1],[9,8,0],[10,4,0],[11,0],[2,0],[7,6],[5],[5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,7,6,4,2,1],[3,1],[0],[3,2,1],[3,2,1],[3,2],[3,2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_107

private lemma n_13B_108 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[4,3,2,1],[9,8,0],[10,4,0],[0],[2,0],[7,6],[5],[5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[2,1],[1],[0],[2,1],[2,1],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,8,9,10]) rfl (
    StepProof.c4 0 2 rfl (
    StepProof.sub (fun hs' => n_13B_105 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_106 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_107 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_13B_109 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[9,8,0],[4,0],[0],[2,0],[7,6],[5],[5],[1],[1]] [[5],[7,6,4,3,2],[3,1],[2,1],[1],[0],[1],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [6,7,8,9]) rfl (
    StepProof.sub (fun hs' => n_13B_103 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_104 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_108 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_13B_110 : List Nat := [
  2,0,6,5,0,0,1,0,0,1,3,2,3,0,0,2,2,4,0,0,2,0,0,3,0,0,1,0,0,1,0,0,2,6,2,11,0,4,3,0,4,3,2,11,0,
  8,1,1,4,3,7,5,6,2,7,0,3,4,1,5,6,0,3,4,11,1,3,0,4,11,8,1,2,10,0,2,6,1,2,6,0,3,4,11,1,2,0,4,11,8,
  1,1,2,6,0,1,8,11,1,3,4,0,1,8,11,2,11,1,4,3,7,5,6,2,7,0,3,4,1,3,0,4,11,9,1,1,5,6,0,3,4,11,2,10,0,
  2,6,1,2,0,4,11,9,1,1,2,6,0,3,4,11,1,2,6,0,1,9,11,1,3,4,0,1,9,11,1,4,3,7,5,6,2,11,2,10,1,2,6,5,7,
  3,4,1,2,6,7,3,0,1,1,2,6,7,3,0,1,1,2,6,5,7,3,4,10,1,5,7,3,4,0,1,1,5,7,3,4,0,1,1,5,7,3,4,0,2,
  2,7,0,3,4,1,5,6,11,4,0,1,1,5,6,11,4,0,1,1,3,0,4,11,6,2,0,3,4,10,1,2,6,5,7,3,4,1,2,6,11,4,0,1,1,
  2,6,11,4,0,1,0,2,6,1,2,6,11,4,3,7,12,0,6,2,0,6,5,1,6,5,7,3,0,1,1,6,5,7,3,0,1,0,6,2,1,6,5,7,3,
  0,4,0,0,1,0,0,1,0,0,2,4,0,0,2,2,6,2,11,0,3,4,0,3,4,2,11,0,8,1,1,3,4,7,5,6,2,7,0,4,3,1,5,6,0,
  4,3,11,1,4,0,3,11,8,1,2,10,0,2,6,1,2,6,0,4,3,11,1,2,0,3,11,8,1,1,2,6,0,1,8,11,1,4,3,0,1,8,11,2,11,
  1,3,4,7,5,6,2,7,0,4,3,1,4,0,3,11,9,1,1,5,6,0,4,3,11,2,10,0,2,6,1,2,0,3,11,9,1,1,2,6,0,4,3,11,1,
  2,6,0,1,9,11,1,4,3,0,1,9,11,1,3,4,7,5,6,2,11,2,10,1,2,6,5,7,4,3,1,2,6,7,4,0,1,1,2,6,7,4,0,1,1,
  2,6,5,7,4,3,10,1,5,7,4,3,0,1,1,5,7,4,3,0,1,1,5,7,4,3,0,2,2,7,0,4,3,1,5,6,11,3,0,1,1,5,6,11,3,
  0,1,1,4,0,3,11,6,2,0,4,3,10,1,2,6,5,7,4,3,1,2,6,11,3,0,1,1,2,6,11,3,0,1,0,2,6,1,2,6,11,3,4,7,12,
  0,6,2,0,6,5,1,6,5,7,4,0,1,1,6,5,7,4,0,1,0,6,2,1,6,5,7,4,0,3,0,0,1,0,0,1,0,0,2,0,0,3,11,0,3,
  4,2,7,2,7,0,0,1,0,0,1,0,0,2,0,0,3,0,0,4,1,5,6,11,3,0,1,1,5,6,11,3,0,1,1,5,6,11,3,0,2,0,5,6,1,
  5,6,2,0,3,4,1,3,4,0,2,6,5,2,11,0,8,1,2,12,0,4,3,1,4,0,3,11,10,2,1,4,3,0,2,6,5,1,4,3,0,2,10,11,1,
  4,0,3,11,8,1,1,4,3,0,1,8,11,0,4,3,0,3,4,2,11,2,12,0,4,3,1,4,0,3,11,10,2,1,4,3,0,2,6,5,1,4,0,3,11,
  9,1,1,4,3,0,2,10,11,1,4,3,0,1,9,11,0,4,3,0,3,4,2,11,0,3,4,0,3,4,0,0,2,2,3,0,0,1,0,0,1,0,0,2,4,
  0,0,2,0,0,3,0,0,1,0,0,1,0,0,2,0,0,3,4,0,0,1,0,0,1,0,0,2,3,4,0,0,2,2,4,0,0,1,0,0,1,0,0,2,0,
  0,3,0,0,3,0,0,1,0,0,1,0,0,2,0,0,3,0,0,3]
private theorem hc_13B_110 : checkStream 13 300 10 [[4,3,2,1],[9,8,0],[6,0],[0],[0],[7,6],[2,5],[5],[1],[1]] [[5],[7,6,4,3,2],[4,3,1],[2,1],[2,1],[0],[1],[1],[],[]] s_13B_110 = some [] := by rfl
private lemma n_13B_110 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[9,8,0],[6,0],[0],[0],[7,6],[2,5],[5],[1],[1]] [[5],[7,6,4,3,2],[4,3,1],[2,1],[2,1],[0],[1],[1],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_110

private def s_13B_111 : List Nat := [
  2,0,0,1,0,0,1,3,2,3,2,4,0,0,3,0,0,2,0,0,1,0,0,1,0,0,2,7,2,11,0,4,3,0,4,3,2,11,0,8,1,1,4,3,6,
  5,7,2,6,0,3,4,1,5,7,0,3,4,11,1,3,0,4,11,8,1,2,10,0,2,7,1,2,7,0,3,4,11,1,2,0,4,11,8,1,1,2,7,0,1,
  8,11,1,3,4,0,1,8,11,2,11,1,4,3,6,5,7,2,6,0,3,4,1,3,0,4,11,9,1,1,5,7,0,3,4,11,2,10,0,2,7,1,2,0,4,
  11,9,1,1,2,7,0,3,4,11,1,2,7,0,1,9,11,1,3,4,0,1,9,11,1,4,3,6,5,7,2,11,2,10,1,2,7,5,6,3,4,1,2,7,6,
  3,0,1,1,2,7,6,3,0,1,1,2,7,5,6,3,4,10,1,5,6,3,4,0,1,1,5,6,3,4,0,1,1,5,6,3,4,0,2,2,6,0,3,4,1,
  5,7,11,4,0,1,1,5,7,11,4,0,1,1,3,0,4,11,7,2,0,3,4,10,1,2,7,5,6,3,4,1,2,7,11,4,0,1,1,2,7,11,4,0,1,
  0,2,7,1,2,7,11,4,3,6,12,0,7,2,0,7,5,1,7,5,6,3,0,1,1,7,5,6,3,0,1,0,7,2,1,7,5,6,3,0,4,0,0,2,0,
  0,1,0,0,1,0,0,2,4,2,7,2,11,0,3,4,0,3,4,2,11,0,8,1,1,3,4,6,5,7,2,6,0,4,3,1,5,7,0,4,3,11,1,4,0,
  3,11,8,1,2,10,0,2,7,1,2,7,0,4,3,11,1,2,0,3,11,8,1,1,2,7,0,1,8,11,1,4,3,0,1,8,11,2,11,1,3,4,6,5,7,
  2,6,0,4,3,1,4,0,3,11,9,1,1,5,7,0,4,3,11,2,10,0,2,7,1,2,0,3,11,9,1,1,2,7,0,4,3,11,1,2,7,0,1,9,11,
  1,4,3,0,1,9,11,1,3,4,6,5,7,2,11,2,10,1,2,7,5,6,4,3,1,2,7,6,4,0,1,1,2,7,6,4,0,1,1,2,7,5,6,4,3,
  10,1,5,6,4,3,0,1,1,5,6,4,3,0,1,1,5,6,4,3,0,2,2,6,0,4,3,1,5,7,11,3,0,1,1,5,7,11,3,0,1,1,4,0,3,
  11,7,2,0,4,3,10,1,2,7,5,6,4,3,1,2,7,11,3,0,1,1,2,7,11,3,0,1,0,2,7,1,2,7,11,3,4,6,12,0,7,2,0,7,5,
  1,7,5,6,4,0,1,1,7,5,6,4,0,1,0,7,2,1,7,5,6,4,0,3,0,0,2,0,0,1,0,0,1,0,0,2,0,0,3,11,0,3,4,1,3,
  4,0,2,7,5,2,6,2,6,0,0,1,0,0,1,0,0,2,0,0,4,1,5,7,11,3,0,1,1,5,7,11,3,0,1,1,5,7,11,3,0,2,1,5,7,
  2,0,3,4,2,11,0,8,1,2,12,0,4,3,1,4,3,0,2,7,5,1,4,0,3,11,10,2,1,4,3,0,2,10,11,1,4,0,3,11,8,1,1,4,3,
  0,1,8,11,0,4,3,0,3,4,2,11,2,12,0,4,3,1,4,3,0,2,7,5,1,4,0,3,11,10,2,1,4,0,3,11,9,1,1,4,3,0,2,10,11,
  1,4,3,0,1,9,11,0,4,3,0,3,4,2,11,0,3,4,0,3,4,2,3,0,0,2,0,0,1,0,0,1,0,0,2,4,0,0,3,0,0,2,0,0,1,
  0,0,1,0,0,2,0,0,3,4,0,0,2,0,0,1,0,0,1,0,0,2,3,4,2,4,0,0,2,0,0,1,0,0,1,0,0,2,0,0,3,0,0,3,0,
  0,2,0,0,1,0,0,1,0,0,2,0,0,3,0,0,3]
private theorem hc_13B_111 : checkStream 13 300 10 [[4,3,2,1],[9,8,0],[7,0],[0],[0],[7,6],[5],[2,5],[1],[1]] [[5],[7,6,4,3,2],[6,4,3,1],[2,1],[2,1],[0],[2,1],[1],[],[]] s_13B_111 = some [] := by rfl
private lemma n_13B_111 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[9,8,0],[7,0],[0],[0],[7,6],[5],[2,5],[1],[1]] [[5],[7,6,4,3,2],[6,4,3,1],[2,1],[2,1],[0],[2,1],[1],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_111

private def s_13B_112 : List Nat := [
  2,3,2,3,2,4,0,0,3,2,6,0,3,4,0,3,4,1,5,7,4,3,0,1,1,5,7,4,3,0,1,1,5,7,4,3,0,2,1,5,7,4,3,0,2,
  7,0,4,3,1,5,6,3,4,0,1,1,5,6,3,4,0,1,1,5,6,3,4,0,2,1,5,6,3,4,0,2,0,5,6,0,0,1,0,0,1,0,0,2,0,
  0,2,7,2,7,0,0,3,0,0,1,0,0,1,0,0,2,0,0,2,0,0,4,2,7,1,5,6,3,4,0,1,1,5,6,3,4,0,1,1,5,6,3,4,0,
  2,1,5,6,3,4,0,2,2,12,0,4,3,1,7,5,6,3,0,1,1,7,5,6,3,0,1,1,7,5,6,3,0,2,1,7,5,6,3,0,2,1,5,6,3,
  4,0,1,1,5,6,3,4,0,1,1,5,6,3,4,0,2,1,5,6,3,4,0,2,2,6,0,3,4,1,5,7,12,4,0,1,1,5,7,12,4,0,1,1,5,
  7,12,4,0,2,1,5,7,12,4,0,2,0,3,4,2,4,2,6,0,4,3,0,4,3,1,5,7,3,4,0,1,1,5,7,3,4,0,1,1,5,7,3,4,0,
  2,1,5,7,3,4,0,2,7,0,3,4,1,5,6,4,3,0,1,1,5,6,4,3,0,1,1,5,6,4,3,0,2,1,5,6,4,3,0,2,0,5,6,0,0,
  3,0,0,1,0,0,1,0,0,2,0,0,2,6,2,6,0,0,3,0,0,1,0,0,1,0,0,2,0,0,2,0,0,4,2,6,1,5,7,3,4,0,1,1,5,
  7,3,4,0,1,1,5,7,3,4,0,2,1,5,7,3,4,0,2,2,12,0,4,3,1,6,5,7,3,0,1,1,6,5,7,3,0,1,1,6,5,7,3,0,2,
  1,6,5,7,3,0,2,1,5,7,3,4,0,1,1,5,7,3,4,0,1,1,5,7,3,4,0,2,1,5,7,3,4,0,2,2,6,0,0,1,0,0,1,0,0,
  2,0,0,2,4,2,7,2,7,0,0,4,0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,2,7,1,5,6,4,3,0,1,1,5,6,4,3,0,1,1,5,
  6,4,3,0,2,1,5,6,4,3,0,2,2,12,0,3,4,1,7,5,6,4,0,1,1,7,5,6,4,0,1,1,7,5,6,4,0,2,1,7,5,6,4,0,2,
  1,5,6,4,3,0,1,1,5,6,4,3,0,1,1,5,6,4,3,0,2,1,5,6,4,3,0,2,2,6,0,4,3,1,5,7,12,3,0,1,1,5,7,12,3,
  0,1,1,5,7,12,3,0,2,1,5,7,12,3,0,2,0,4,3,2,6,2,6,0,0,4,0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,2,6,1,5,
  7,4,3,0,1,1,5,7,4,3,0,1,1,5,7,4,3,0,2,1,5,7,4,3,0,2,2,12,0,3,4,1,6,5,7,4,0,1,1,6,5,7,4,0,1,
  1,6,5,7,4,0,2,1,6,5,7,4,0,2,1,5,7,4,3,0,1,1,5,7,4,3,0,1,1,5,7,4,3,0,2,1,5,7,4,3,0,2,2,6,0,
  0,1,0,0,1,0,0,2,0,0,2,0,0,3,2,3,0,6,5,0,0,1,0,0,1,0,0,2,0,0,2,4,0,0,3,2,4,0,0,1,0,0,1,0,0,
  2,0,0,2,0,0,3,0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,2,3,0,0,1,0,0,1,0,0,2,0,0,2,4,2,4,0,0,3,0,0,1,
  0,0,1,0,0,2,0,0,2,0,0,3,0,0,3,0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,0,0,1,0,0,1,0,0,2,0,0,2,3]
private theorem hc_13B_112 : checkStream 13 300 11 [[4,3,2,1],[9,8,0],[10,0],[0],[0],[7,6],[5],[5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[2,1],[2,1],[0],[2,1],[2,1],[2],[2],[]] s_13B_112 = some [] := by rfl
private lemma n_13B_112 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[4,3,2,1],[9,8,0],[10,0],[0],[0],[7,6],[5],[5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[2,1],[2,1],[0],[2,1],[2,1],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_13B_112

private lemma n_13B_113 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[4,3,2,1],[9,8,0],[0],[0],[0],[7,6],[5],[5],[1],[1]] [[5],[7,6,4,3,2],[1],[1],[1],[0],[1],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,6,7,8,9]) rfl (
    StepProof.sub (fun hs' => n_13B_102 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_109 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_110 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_111 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_13B_112 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_13B_114 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[4,3,2,1],[8,0],[0],[0],[0],[7,6],[5],[5],[1]] [[5],[7,6,4,3,2],[1],[1],[1],[0],[1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 1) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_13B_113 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_13B_115 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[0],[0],[0],[0],[7,6],[5],[5]] [[5],[],[],[],[],[0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 1) (by omega) (by decide) (cs := [2,3,4,6,7]) rfl (
    StepProof.sub (fun hs' => n_13B_27 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_55 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_83 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_89 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_13B_95 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13B_114 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma root_13B {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[4,3,2,1],[0],[0],[0],[0],[7,6],[5],[5]] [[5],[],[],[],[],[0],[],[]]) : False :=
  n_13B_115 hcard hdegr hdeg3 hno44 hr3 hno hs

private def s_14A_0 : List Nat := [
  7,8,0,7,2,1,7,6,5,1,2,0,1,7,6,5,1,2,0,2,8,9,1,8,7,6,5,1,2,1,8,6,5,1,2,0,1,8,6,5,1,2,0,0,8,
  6,9,3,2,3,1,0,1,2,7,8,9,1,0,1,2,7,8,9,4,1,0,1,2,7,8,9,1,0,1,2,7,8,9,0,0,3,12,0,3,4,1,3,0,1,
  5,6,8,1,3,0,1,2,7,6,1,3,0,1,2,7,8,1,3,0,2,7,8,9,1,3,0,2,7,8,9,0,3,4,1,0,1,2,7,8,9,1,0,1,2,
  7,8,9,3,4,1,0,1,2,7,8,9,1,0,1,2,7,8,9,0,0,3,0,0,3,8,3,2,3,2,4,1,0,1,5,6,7,8,1,0,1,5,6,7,8,
  11,0,4,3,1,4,0,2,1,5,6,1,4,0,1,5,6,7,1,4,0,1,2,7,8,1,4,0,1,2,7,8,11,12,0,11,4,1,11,4,0,1,5,6,1,
  11,4,0,1,2,7,1,11,4,0,2,7,8,1,11,4,0,2,7,8,2,12,1,0,1,5,6,7,8,1,0,1,5,6,7,8,11,0,3,4,0,3,0,1,3,
  4,0,1,2,7,1,3,0,2,1,5,6,1,3,0,1,5,6,7,1,3,0,1,2,7,8,1,3,0,1,2,7,8,11,4,2,12,0,11,3,1,11,3,0,1,
  5,6,1,11,3,0,1,2,7,1,11,3,0,2,7,8,1,11,3,0,2,7,8,2,12,1,0,1,5,6,7,8,1,0,1,5,6,7,8,0,3,11,0,3,11,
  2,3,1,0,1,5,6,7,8,1,0,1,5,6,7,8,4,1,0,1,5,6,7,8,1,0,1,5,6,7,8,0,0,3,4,11,2,11,0,0,2,1,0,2,1,
  5,6,7,1,0,1,5,6,7,8,1,0,1,5,6,7,8,0,0,4,0,0,4,0,3,6,1,3,0,1,5,6,7,1,3,0,1,2,7,8,1,3,0,1,2,
  7,8,1,3,6,5,1,0,4,1,3,6,5,1,0,4,1,0,1,5,6,7,8,1,0,1,5,6,7,8,3,4,2,4,1,0,1,5,6,7,8,1,0,1,5,
  6,7,8,0,0,3,0,0,3,13,2,13,0,0,2,1,0,2,1,5,6,7,1,0,1,5,6,7,8,1,0,1,5,6,7,8,0,0,3,0,0,3,0,4,6,
  1,4,0,1,5,6,7,1,4,0,1,2,7,8,1,4,0,1,2,7,8,1,4,6,5,1,0,3,1,4,6,5,1,0,3,1,0,1,5,6,7,8,1,0,1,
  5,6,7,8,0,0,3,0,0,3,4]
private theorem hc_14A_0 : checkStream 14 300 8 [[4,3,2,1],[2,5,0],[7,1,0],[0],[0],[6,1],[7,5],[6,2]] [[7,5],[],[6,4,3],[7,2],[7,2],[0],[2],[4,3,0]] s_14A_0 = some [] := by rfl
private lemma n_14A_0 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[2,5,0],[7,1,0],[0],[0],[6,1],[7,5],[6,2]] [[7,5],[],[6,4,3],[7,2],[7,2],[0],[2],[4,3,0]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_0

private def s_14A_1 : List Nat := [
  3,2,4,0,0,3,1,3,6,5,1,2,7,1,3,6,5,1,2,7,6,0,3,4,1,3,4,0,1,2,7,1,3,4,0,1,2,7,0,3,4,10,0,4,3,
  1,4,3,6,5,1,2,1,4,3,0,1,2,7,1,4,3,0,1,2,7,1,4,0,2,1,5,6,10,11,0,6,3,1,6,3,4,0,1,2,1,6,3,0,1,
  2,7,1,6,3,0,1,2,7,1,6,5,1,0,4,10,1,6,5,1,0,4,10,2,6,0,5,1,1,5,1,2,7,8,3,1,5,1,2,0,4,3,1,5,1,
  0,3,8,7,6,8,0,3,4,0,3,0,1,3,4,0,1,2,7,1,3,0,2,1,5,6,1,3,0,2,1,5,6,12,0,8,3,0,8,3,1,8,3,4,0,
  1,2,0,8,7,1,8,3,0,1,5,6,1,8,3,0,1,5,6,12,2,6,0,5,1,1,5,1,2,7,9,3,1,5,1,0,3,9,7,1,5,1,2,0,4,
  3,6,9,0,3,4,0,3,0,1,3,4,0,1,2,7,1,3,0,2,1,5,6,1,3,0,2,1,5,6,12,0,9,3,0,9,3,1,9,3,4,0,1,2,0,
  9,7,1,9,3,0,1,5,6,1,9,3,0,1,5,6,12,10,0,3,4,0,3,0,1,3,4,0,2,1,5,2,6,0,5,1,1,5,1,2,7,10,3,1,5,
  1,0,3,10,7,1,5,1,0,3,10,7,6,10,1,3,4,0,1,2,7,1,3,4,0,1,2,7,1,3,0,2,1,5,6,1,3,0,2,1,5,6,13,0,10,
  3,0,10,3,1,10,3,4,0,1,2,0,10,7,0,10,7,1,10,3,0,1,5,6,1,10,3,0,1,5,6,1,3,4,0,1,2,7,1,3,4,0,1,2,7,
  10,11,0,10,3,0,10,3,1,10,3,0,2,1,5,1,10,3,4,0,1,2,1,10,3,0,1,2,7,1,10,3,0,1,2,7,2,11,12,0,10,3,0,10,3,
  1,10,3,0,2,1,5,1,10,3,4,0,1,2,1,10,3,0,1,2,7,1,10,3,0,1,2,7,0,10,11,11]
private theorem hc_14A_1 : checkStream 14 300 10 [[4,3,2,1],[2,5,0],[7,1,0],[4,0],[3,0],[6,1],[5],[9,8,2],[7],[7]] [[7,5],[],[6,4,3],[7,2],[7,2],[0],[7,2],[6,4,3,0],[],[]] s_14A_1 = some [] := by rfl
private lemma n_14A_1 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[2,5,0],[7,1,0],[4,0],[3,0],[6,1],[5],[9,8,2],[7],[7]] [[7,5],[],[6,4,3],[7,2],[7,2],[0],[7,2],[6,4,3,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_1

private def s_14A_2 : List Nat := [
  3,1,6,5,1,0,2,7,1,6,5,1,0,2,7,4,0,0,3,2,4,0,8,7,0,0,3,6,0,5,1,2,9,0,7,2,1,7,2,0,1,5,6,1,7,
  2,1,5,6,3,1,7,8,6,3,0,4,9,10,1,3,6,8,7,2,1,1,3,0,1,5,6,8,0,3,6,1,3,0,2,7,8,4,1,3,0,1,2,7,9,
  1,3,0,1,2,7,9,1,5,1,0,4,8,7,2,10,0,6,3,1,3,6,5,1,0,2,1,3,6,5,1,0,4,1,3,6,5,1,2,7,1,3,0,2,7,
  8,4,12,0,10,3,1,10,3,6,5,1,2,1,10,3,0,1,2,7,1,10,3,0,1,2,7,1,10,6,5,1,0,4,12,1,3,0,2,7,8,4,12,0,6,
  3,1,6,5,1,0,4,8,1,6,3,0,1,2,7,1,6,3,0,1,2,7,0,6,3,1,6,5,1,2,0,4,12,2,4,0,0,3,6,0,5,1,1,5,1,
  0,4,9,7,2,8,0,7,2,1,7,2,0,1,5,6,1,7,2,1,5,6,3,1,7,9,6,3,0,4,8,10,1,3,6,9,7,2,1,1,3,0,1,5,6,
  9,0,3,6,1,3,0,2,7,9,4,1,3,0,1,2,7,8,1,3,0,1,2,7,8,2,10,0,6,3,1,3,6,5,1,0,2,1,3,6,5,1,2,7,1,
  3,6,5,1,0,4,1,3,0,2,7,9,4,12,0,10,3,1,10,3,6,5,1,2,1,10,3,0,1,2,7,1,10,3,0,1,2,7,1,10,6,5,1,0,4,
  12,1,3,0,2,7,9,4,12,0,6,3,1,6,5,1,0,4,9,1,6,3,0,1,2,7,1,6,3,0,1,2,7,0,6,3,1,6,5,1,2,0,4,12,0,
  0,3,4,10,2,10,0,0,3,0,0,2,1,3,6,5,1,2,7,1,3,6,5,1,2,7,0,0,4,0,0,4,6,0,3,10,1,3,10,0,1,2,7,1,3,
  10,0,1,2,7,2,11,0,6,3,1,6,3,10,0,1,2,1,6,3,0,1,2,7,1,6,3,0,1,2,7,1,6,5,1,2,0,4,1,6,5,1,0,3,10,
  2,12,0,6,3,1,6,3,10,0,1,2,1,6,3,0,1,2,7,1,6,3,0,1,2,7,1,6,5,1,2,0,4,1,6,5,1,0,3,10,0,3,10,2,10,
  1,3,6,5,1,0,2,1,3,6,5,1,2,7,1,3,6,5,1,2,7,1,3,6,5,1,0,4,1,3,6,5,1,0,4,13,0,10,3,1,10,3,6,5,1,
  2,1,10,3,0,1,2,7,1,10,3,0,1,2,7,1,10,6,5,1,0,4,1,10,6,5,1,0,4,1,3,6,5,1,0,2,1,3,6,5,1,2,7,1,3,
  6,5,1,2,7,1,3,6,5,1,0,4,1,3,6,5,1,0,4,10]
private theorem hc_14A_2 : checkStream 14 300 10 [[4,3,2,1],[2,5,0],[7,1,0],[6,0],[0],[6,1],[3,5],[9,8,2],[7],[7]] [[7,5],[],[6,4,3],[4,7,2],[3,7,2],[0],[7,2],[6,4,3,0],[],[]] s_14A_2 = some [] := by rfl
private lemma n_14A_2 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[2,5,0],[7,1,0],[6,0],[0],[6,1],[3,5],[9,8,2],[7],[7]] [[7,5],[],[6,4,3],[4,7,2],[3,7,2],[0],[7,2],[6,4,3,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_2

private def s_14A_3 : List Nat := [
  3,0,8,7,4,2,4,0,0,3,1,6,5,1,0,2,7,0,0,3,6,0,5,1,2,9,0,7,2,1,7,2,0,1,5,6,1,7,8,6,4,0,3,1,7,
  2,1,5,6,4,9,10,1,3,8,6,5,1,2,0,3,8,1,3,0,2,1,5,6,1,3,0,1,5,6,4,1,3,0,1,2,7,9,1,3,0,1,2,7,9,
  1,5,1,0,3,8,7,1,4,0,2,7,8,3,2,11,0,6,4,1,4,6,5,1,0,2,1,4,6,5,1,0,3,1,4,6,5,1,2,7,1,4,0,2,7,
  8,3,12,0,11,4,1,11,4,6,5,1,2,1,11,4,0,1,2,7,1,11,4,0,1,2,7,1,11,6,5,1,0,3,12,12,0,6,4,1,6,5,1,0,3,
  8,1,6,4,0,1,2,7,1,6,4,0,1,2,7,1,6,5,1,2,0,3,0,6,4,12,0,0,3,2,4,0,0,3,6,0,5,1,1,5,1,0,4,9,7,
  1,5,1,0,3,8,7,1,5,1,2,7,8,3,1,5,1,2,7,9,4,6,8,0,7,2,2,10,1,3,8,9,7,2,1,0,3,8,1,3,0,1,2,7,9,
  0,3,8,1,3,0,2,7,9,4,1,3,0,2,1,5,6,1,3,0,2,1,5,6,2,9,0,7,2,0,7,8,1,7,8,10,3,0,4,1,4,0,2,1,5,
  6,1,4,0,2,1,5,6,1,3,0,2,7,9,4,1,3,0,2,1,5,6,1,3,0,2,1,5,6,0,0,3,4,6,0,5,1,2,6,0,8,7,0,8,3,
  1,8,7,2,1,0,4,1,8,7,2,1,0,4,10,1,3,8,6,5,1,2,0,3,8,1,3,0,2,1,5,6,2,10,1,3,8,7,2,0,4,1,3,8,7,
  2,0,4,1,3,0,2,1,5,6,1,3,8,7,2,0,4,1,3,8,7,2,0,4,1,3,0,2,1,5,6,1,5,1,0,3,8,7,1,5,1,2,7,8,3,
  2,6,0,11,4,11,2,12,0,4,11,1,4,11,6,5,1,2,1,4,11,0,1,2,7,1,4,11,0,1,2,7,1,4,0,2,7,8,3,1,4,0,2,1,5,
  6,1,6,5,1,0,3,8,1,6,5,1,0,2,7,1,6,5,1,0,2,7,1,4,0,2,7,8,3,1,6,5,1,2,0,4,1,4,0,2,1,5,6,2,6,
  12,2,11,0,4,12,1,4,12,6,5,1,2,1,4,12,0,1,2,7,1,4,12,0,1,2,7,1,4,0,2,7,8,3,1,4,0,2,1,5,6,1,6,5,1,
  0,3,8,1,6,5,1,0,2,7,1,6,5,1,0,2,7,1,4,0,2,7,8,3,1,6,5,1,2,0,4,1,4,0,2,1,5,6,6]
private theorem hc_14A_3 : checkStream 14 300 10 [[4,3,2,1],[2,5,0],[7,1,0],[8,0],[0],[6,1],[5],[9,8,2],[3,7],[7]] [[7,5],[],[6,4,3],[6,4,7,2],[3,7,2],[0],[3,7,2],[6,4,3,0],[],[]] s_14A_3 = some [] := by rfl
private lemma n_14A_3 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[2,5,0],[7,1,0],[8,0],[0],[6,1],[5],[9,8,2],[3,7],[7]] [[7,5],[],[6,4,3],[6,4,7,2],[3,7,2],[0],[3,7,2],[6,4,3,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_3

private def s_14A_4 : List Nat := [
  3,4,2,4,1,6,5,1,0,2,7,0,0,3,0,0,3,6,0,5,1,1,5,1,0,3,9,7,2,8,0,7,2,1,7,2,0,1,5,6,1,7,9,6,4,
  0,3,1,7,2,1,5,6,4,8,10,1,3,9,6,5,1,2,0,3,9,1,3,0,2,1,5,6,1,3,0,1,5,6,4,1,3,0,1,2,7,8,1,3,0,
  1,2,7,8,1,4,0,2,7,9,3,2,11,0,6,4,1,4,6,5,1,0,2,1,4,6,5,1,2,7,1,4,6,5,1,0,3,1,4,0,2,7,9,3,12,
  0,11,4,1,11,4,6,5,1,2,1,11,4,0,1,2,7,1,11,4,0,1,2,7,1,11,6,5,1,0,3,12,12,0,6,4,1,6,5,1,0,3,9,1,6,
  4,0,1,2,7,1,6,4,0,1,2,7,1,6,5,1,2,0,3,0,6,4,12,2,4,0,0,3,0,0,3,6,0,5,1,1,5,1,0,3,9,7,1,5,1,
  0,4,8,7,1,5,1,2,7,9,3,1,5,1,2,7,8,4,6,8,0,7,2,2,10,1,3,9,8,7,2,1,0,3,9,0,3,9,1,3,0,1,2,7,8,
  1,3,0,2,7,8,4,1,3,0,2,1,5,6,1,3,0,2,1,5,6,1,4,0,2,7,9,3,2,9,0,7,2,1,7,8,11,4,0,3,0,7,8,1,3,
  0,2,1,5,6,1,3,0,2,1,5,6,1,4,0,2,1,5,6,1,4,0,2,1,5,6,0,0,3,0,0,3,4,6,0,5,1,1,5,1,0,3,9,7,2,
  6,0,9,3,1,9,7,2,1,0,4,1,9,7,2,1,0,4,10,1,3,9,6,5,1,2,0,3,9,2,10,0,8,7,1,3,9,7,2,0,4,1,3,9,7,
  2,0,4,1,3,0,2,1,5,6,1,3,0,2,1,5,6,1,3,9,7,2,0,4,1,3,9,7,2,0,4,1,3,0,2,1,5,6,1,5,1,2,7,9,3,
  2,6,0,11,4,11,2,12,0,4,11,1,4,11,6,5,1,2,1,4,11,0,1,2,7,1,4,11,0,1,2,7,1,4,0,2,7,9,3,1,4,0,2,1,5,
  6,1,6,5,1,0,3,9,1,6,5,1,0,2,7,1,6,5,1,0,2,7,1,4,0,2,7,9,3,1,6,5,1,2,0,4,1,4,0,2,1,5,6,2,6,
  12,2,11,0,4,12,1,4,12,6,5,1,2,1,4,12,0,1,2,7,1,4,12,0,1,2,7,1,4,0,2,7,9,3,1,4,0,2,1,5,6,1,6,5,1,
  0,3,9,1,6,5,1,0,2,7,1,6,5,1,0,2,7,1,4,0,2,7,9,3,1,6,5,1,2,0,4,1,4,0,2,1,5,6,6]
private theorem hc_14A_4 : checkStream 14 300 10 [[4,3,2,1],[2,5,0],[7,1,0],[9,0],[0],[6,1],[5],[9,8,2],[7],[3,7]] [[7,5],[],[6,4,3],[8,6,4,7,2],[3,7,2],[0],[3,7,2],[6,4,3,0],[3],[]] s_14A_4 = some [] := by rfl
private lemma n_14A_4 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[2,5,0],[7,1,0],[9,0],[0],[6,1],[5],[9,8,2],[7],[3,7]] [[7,5],[],[6,4,3],[8,6,4,7,2],[3,7,2],[0],[3,7,2],[6,4,3,0],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_4

private def s_14A_5 : List Nat := [
  4,1,6,5,1,0,2,7,1,6,5,1,0,2,7,0,0,3,0,0,3,12,2,12,0,0,4,0,0,2,1,4,6,5,1,2,7,1,4,6,5,1,2,7,0,
  0,3,0,0,3,6,0,4,12,1,4,12,0,1,2,7,1,4,12,0,1,2,7,2,10,0,6,4,1,6,4,12,0,1,2,1,6,4,0,1,2,7,1,6,4,
  0,1,2,7,1,6,5,1,2,0,3,1,6,5,1,0,4,12,2,11,0,6,4,1,6,4,12,0,1,2,1,6,4,0,1,2,7,1,6,4,0,1,2,7,1,
  6,5,1,2,0,3,1,6,5,1,0,4,12,0,4,12,2,12,1,4,6,5,1,0,2,1,4,6,5,1,2,7,1,4,6,5,1,2,7,1,4,6,5,1,0,
  3,1,4,6,5,1,0,3,13,0,12,4,1,12,4,6,5,1,2,1,12,4,0,1,2,7,1,12,4,0,1,2,7,1,12,6,5,1,0,3,1,12,6,5,1,
  0,3,1,4,6,5,1,0,2,1,4,6,5,1,2,7,1,4,6,5,1,2,7,1,4,6,5,1,0,3,1,4,6,5,1,0,3,12]
private theorem hc_14A_5 : checkStream 14 300 12 [[4,3,2,1],[2,5,0],[7,1,0],[11,10,0],[6,0],[6,1],[4,5],[9,8,2],[7],[7],[3],[3]] [[7,5],[],[6,4,3],[9,8,6,4,7,2],[3,7,2],[0],[3,7,2],[6,4,3,0],[3],[3],[],[]] s_14A_5 = some [] := by rfl
private lemma n_14A_5 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[2,5,0],[7,1,0],[11,10,0],[6,0],[6,1],[4,5],[9,8,2],[7],[7],[3],[3]] [[7,5],[],[6,4,3],[9,8,6,4,7,2],[3,7,2],[0],[3,7,2],[6,4,3,0],[3],[3],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_5

private def s_14A_6 : List Nat := [
  4,0,8,7,0,0,3,0,0,3,6,0,5,1,2,6,0,8,7,1,8,7,2,1,0,3,1,8,7,2,1,0,3,0,8,4,12,1,4,8,6,5,1,2,0,
  4,8,1,4,0,2,1,5,6,2,12,1,4,8,7,2,0,3,1,4,8,7,2,0,3,1,4,0,2,1,5,6,1,4,8,7,2,0,3,1,4,8,7,2,0,
  3,1,4,0,2,1,5,6,1,5,1,0,4,8,7,2,6,0,10,3,1,5,1,2,7,8,4,10,2,11,0,3,10,1,3,10,6,5,1,2,1,3,10,0,1,
  2,7,1,3,10,0,1,2,7,1,3,0,2,7,8,4,1,3,0,2,1,5,6,1,6,5,1,0,4,8,1,6,5,1,0,2,7,1,6,5,1,0,2,7,1,
  6,5,1,2,0,3,1,3,0,2,7,8,4,1,3,0,2,1,5,6,2,6,1,5,1,2,7,8,4,11,2,10,0,3,11,1,3,11,6,5,1,2,1,3,11,
  0,1,2,7,1,3,11,0,1,2,7,1,3,0,2,7,8,4,1,3,0,2,1,5,6,1,6,5,1,0,4,8,1,6,5,1,0,2,7,1,6,5,1,0,2,
  7,1,6,5,1,2,0,3,1,3,0,2,7,8,4,1,3,0,2,1,5,6,1,5,1,2,7,8,4,6]
private theorem hc_14A_6 : checkStream 14 300 12 [[4,3,2,1],[2,5,0],[7,1,0],[11,10,0],[8,0],[6,1],[5],[9,8,2],[4,7],[7],[3],[3]] [[7,5],[],[6,4,3],[9,8,6,4,7,2],[6,3,7,2],[0],[4,3,7,2],[6,4,3,0],[3],[3],[],[]] s_14A_6 = some [] := by rfl
private lemma n_14A_6 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[2,5,0],[7,1,0],[11,10,0],[8,0],[6,1],[5],[9,8,2],[4,7],[7],[3],[3]] [[7,5],[],[6,4,3],[9,8,6,4,7,2],[6,3,7,2],[0],[4,3,7,2],[6,4,3,0],[3],[3],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_6

private def s_14A_7 : List Nat := [
  4,0,0,3,0,0,3,6,0,5,1,1,5,1,0,4,9,7,2,6,1,9,7,2,1,0,3,1,9,7,2,1,0,3,0,9,4,12,1,4,9,6,5,1,2,
  0,4,9,2,12,0,8,7,1,4,9,7,2,0,3,1,4,9,7,2,0,3,1,4,0,2,1,5,6,1,4,0,2,1,5,6,1,4,9,7,2,0,3,1,4,
  9,7,2,0,3,1,4,0,2,1,5,6,2,6,0,10,3,1,5,1,2,7,9,4,10,2,11,0,3,10,1,3,10,6,5,1,2,1,3,10,0,1,2,7,1,
  3,10,0,1,2,7,1,3,0,2,7,9,4,1,3,0,2,1,5,6,1,6,5,1,0,4,9,1,6,5,1,0,2,7,1,6,5,1,0,2,7,1,6,5,1,
  2,0,3,1,3,0,2,7,9,4,1,3,0,2,1,5,6,2,6,1,5,1,2,7,9,4,11,2,10,0,3,11,1,3,11,6,5,1,2,1,3,11,0,1,2,
  7,1,3,11,0,1,2,7,1,3,0,2,7,9,4,1,3,0,2,1,5,6,1,6,5,1,0,4,9,1,6,5,1,0,2,7,1,6,5,1,0,2,7,1,6,
  5,1,2,0,3,1,3,0,2,7,9,4,1,3,0,2,1,5,6,1,5,1,2,7,9,4,6]
private theorem hc_14A_7 : checkStream 14 300 12 [[4,3,2,1],[2,5,0],[7,1,0],[11,10,0],[9,0],[6,1],[5],[9,8,2],[7],[4,7],[3],[3]] [[7,5],[],[6,4,3],[9,8,6,4,7,2],[8,6,3,7,2],[0],[4,3,7,2],[6,4,3,0],[4,3],[3],[],[]] s_14A_7 = some [] := by rfl
private lemma n_14A_7 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[2,5,0],[7,1,0],[11,10,0],[9,0],[6,1],[5],[9,8,2],[7],[4,7],[3],[3]] [[7,5],[],[6,4,3],[9,8,6,4,7,2],[8,6,3,7,2],[0],[4,3,7,2],[6,4,3,0],[4,3],[3],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_7

private def s_14A_8 : List Nat := [
  4,6,0,5,1,2,6,0,8,7,1,8,7,2,1,0,3,1,8,7,2,1,0,3,1,8,7,2,1,0,4,1,8,7,2,1,0,4,2,6,1,9,7,2,1,
  0,3,1,9,7,2,1,0,3,1,9,7,2,1,0,4,1,9,7,2,1,0,4,2,6,0,10,3,2,10,2,11,0,3,10,1,3,10,6,5,1,2,1,3,10,
  0,1,2,7,1,3,10,0,1,2,7,1,3,0,2,1,5,6,1,3,0,10,6,12,4,1,6,12,4,0,1,2,1,6,5,1,0,2,7,1,6,5,1,0,2,
  7,1,6,5,1,2,0,3,1,3,0,2,1,5,6,1,6,5,1,2,0,4,2,10,2,11,0,3,10,1,3,10,6,5,1,2,1,3,10,0,1,2,7,1,3,
  10,0,1,2,7,1,3,0,10,6,13,4,1,3,0,2,1,5,6,1,6,13,4,0,1,2,1,6,5,1,0,2,7,1,6,5,1,0,2,7,1,6,5,1,2,
  0,3,1,6,5,1,2,0,4,1,3,0,2,1,5,6,2,6,2,11,2,10,0,3,11,1,3,11,6,5,1,2,1,3,11,0,1,2,7,1,3,11,0,1,2,
  7,1,3,0,2,1,5,6,1,3,0,11,6,12,4,1,6,12,4,0,1,2,1,6,5,1,0,2,7,1,6,5,1,0,2,7,1,6,5,1,2,0,3,1,3,
  0,2,1,5,6,1,6,5,1,2,0,4,2,11,2,10,0,3,11,1,3,11,6,5,1,2,1,3,11,0,1,2,7,1,3,11,0,1,2,7,1,3,0,11,6,
  13,4,1,3,0,2,1,5,6,1,6,13,4,0,1,2,1,6,5,1,0,2,7,1,6,5,1,0,2,7,1,6,5,1,2,0,3,1,6,5,1,2,0,4,1,
  3,0,2,1,5,6,2,6,0,12,4,2,6]
private theorem hc_14A_8 : checkStream 14 300 13 [[4,3,2,1],[2,5,0],[7,1,0],[11,10,0],[12,0],[6,1],[5],[9,8,2],[7],[7],[3],[3],[4]] [[7,5],[],[6,4,3],[9,8,6,4,7,2],[11,10,9,8,6,3,7,2],[0],[4,3,7,2],[6,4,3,0],[4,3],[4,3],[4],[4],[]] s_14A_8 = some [] := by rfl
private lemma n_14A_8 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[2,5,0],[7,1,0],[11,10,0],[12,0],[6,1],[5],[9,8,2],[7],[7],[3],[3],[4]] [[7,5],[],[6,4,3],[9,8,6,4,7,2],[11,10,9,8,6,3,7,2],[0],[4,3,7,2],[6,4,3,0],[4,3],[4,3],[4],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_8

private lemma n_14A_9 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[2,5,0],[7,1,0],[11,10,0],[0],[6,1],[5],[9,8,2],[7],[7],[3],[3]] [[7,5],[],[6,4,3],[9,8,6,4,7,2],[3,7,2],[0],[3,7,2],[6,4,3,0],[3],[3],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [6,8,9,10,11]) rfl (
    StepProof.sub (fun hs' => n_14A_5 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_6 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_7 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 3 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14A_8 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14A_10 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[2,5,0],[7,1,0],[10,0],[0],[6,1],[5],[9,8,2],[7],[7],[3]] [[7,5],[],[6,4,3],[9,8,6,4,7,2],[3,7,2],[0],[3,7,2],[6,4,3,0],[3],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14A_9 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14A_11 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[2,5,0],[7,1,0],[0],[0],[6,1],[5],[9,8,2],[7],[7]] [[7,5],[],[6,4,3],[7,2],[7,2],[0],[7,2],[6,4,3,0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,8,9]) rfl (
    StepProof.sub (fun hs' => n_14A_1 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_2 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_3 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_4 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14A_10 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private lemma n_14A_12 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[2,5,0],[7,1,0],[0],[0],[6,1],[5],[8,2],[7]] [[7,5],[],[6,4,3],[7,2],[7,2],[0],[7,2],[6,4,3,0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14A_11 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14A_13 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[2,5,0],[7,1,0],[0],[0],[6,1],[5],[2]] [[5],[],[6,4,3],[2],[2],[0],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,3,4,6]) rfl (
    StepProof.c4 2 1 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.sub (fun hs' => n_14A_0 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14A_12 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private lemma n_14A_14 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 7 [[4,3,2,1],[2,5,0],[1,0],[0],[0],[6,1],[5]] [[5],[],[],[],[],[0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,6]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 5 rfl (
    StepProof.nil (fun _ _ hs' => n_14A_13 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    ))

private def s_14A_15 : List Nat := [
  7,8,0,7,3,1,7,6,5,1,3,0,1,7,6,5,1,3,0,2,8,9,1,8,7,6,5,1,3,1,8,6,5,1,3,0,1,8,6,5,1,3,0,0,8,
  6,9,2,2,2,1,0,1,3,7,8,9,1,0,1,3,7,8,9,4,1,0,1,3,7,8,9,1,0,1,3,7,8,9,0,0,2,12,0,2,4,1,2,0,1,
  5,6,8,1,2,0,1,3,7,6,1,2,0,1,3,7,8,1,2,0,3,7,8,9,1,2,0,3,7,8,9,0,2,4,1,0,1,3,7,8,9,1,0,1,3,
  7,8,9,2,4,1,0,1,3,7,8,9,1,0,1,3,7,8,9,0,0,2,0,0,2,8,2,2,2,2,4,1,0,1,5,6,7,8,1,0,1,5,6,7,8,
  11,0,4,2,1,4,0,3,1,5,6,1,4,0,1,5,6,7,1,4,0,1,3,7,8,1,4,0,1,3,7,8,11,12,0,11,4,1,11,4,0,1,5,6,1,
  11,4,0,1,3,7,1,11,4,0,3,7,8,1,11,4,0,3,7,8,2,12,1,0,1,5,6,7,8,1,0,1,5,6,7,8,11,0,2,4,0,2,0,1,2,
  4,0,1,3,7,1,2,0,3,1,5,6,1,2,0,1,5,6,7,1,2,0,1,3,7,8,1,2,0,1,3,7,8,11,4,2,12,0,11,2,1,11,2,0,1,
  5,6,1,11,2,0,1,3,7,1,11,2,0,3,7,8,1,11,2,0,3,7,8,2,12,1,0,1,5,6,7,8,1,0,1,5,6,7,8,0,2,11,0,2,11,
  2,2,1,0,1,5,6,7,8,1,0,1,5,6,7,8,4,1,0,1,5,6,7,8,1,0,1,5,6,7,8,0,0,2,4,11,2,11,0,0,3,1,0,3,1,
  5,6,7,1,0,1,5,6,7,8,1,0,1,5,6,7,8,0,0,4,0,0,4,0,2,6,1,2,0,1,5,6,7,1,2,0,1,3,7,8,1,2,0,1,3,
  7,8,1,2,6,5,1,0,4,1,2,6,5,1,0,4,1,0,1,5,6,7,8,1,0,1,5,6,7,8,2,4,2,4,1,0,1,5,6,7,8,1,0,1,5,
  6,7,8,0,0,2,0,0,2,13,2,13,0,0,3,1,0,3,1,5,6,7,1,0,1,5,6,7,8,1,0,1,5,6,7,8,0,0,2,0,0,2,0,4,6,
  1,4,0,1,5,6,7,1,4,0,1,3,7,8,1,4,0,1,3,7,8,1,4,6,5,1,0,2,1,4,6,5,1,0,2,1,0,1,5,6,7,8,1,0,1,
  5,6,7,8,0,0,2,0,0,2,4]
private theorem hc_14A_15 : checkStream 14 300 8 [[4,3,2,1],[3,5,0],[0],[7,1,0],[0],[6,1],[7,5],[6,3]] [[7,5],[2],[7,3,1],[6,4,2],[7,3],[0],[3],[4,2,0]] s_14A_15 = some [] := by rfl
private lemma n_14A_15 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[3,5,0],[0],[7,1,0],[0],[6,1],[7,5],[6,3]] [[7,5],[2],[7,3,1],[6,4,2],[7,3],[0],[3],[4,2,0]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_15

private def s_14A_16 : List Nat := [
  2,2,4,0,0,2,1,2,6,5,1,3,7,1,2,6,5,1,3,7,6,0,2,4,1,2,4,0,1,3,7,1,2,4,0,1,3,7,0,2,4,10,0,4,2,
  1,4,2,6,5,1,3,1,4,2,0,1,3,7,1,4,2,0,1,3,7,1,4,0,3,1,5,6,10,11,0,6,2,1,6,2,4,0,1,3,1,6,2,0,1,
  3,7,1,6,2,0,1,3,7,1,6,5,1,0,4,10,1,6,5,1,0,4,10,2,6,0,5,1,1,5,1,3,7,8,2,1,5,1,3,0,4,2,1,5,1,
  0,2,8,7,6,8,0,2,4,0,2,0,1,2,4,0,1,3,7,1,2,0,3,1,5,6,1,2,0,3,1,5,6,12,0,8,2,0,8,2,1,8,2,4,0,
  1,3,0,8,7,1,8,2,0,1,5,6,1,8,2,0,1,5,6,12,2,6,0,5,1,1,5,1,3,7,9,2,1,5,1,0,2,9,7,1,5,1,3,0,4,
  2,6,9,0,2,4,0,2,0,1,2,4,0,1,3,7,1,2,0,3,1,5,6,1,2,0,3,1,5,6,12,0,9,2,0,9,2,1,9,2,4,0,1,3,0,
  9,7,1,9,2,0,1,5,6,1,9,2,0,1,5,6,12,10,0,2,4,0,2,0,1,2,4,0,3,1,5,2,6,0,5,1,1,5,1,3,7,10,2,1,5,
  1,0,2,10,7,1,5,1,0,2,10,7,6,10,1,2,4,0,1,3,7,1,2,4,0,1,3,7,1,2,0,3,1,5,6,1,2,0,3,1,5,6,13,0,10,
  2,0,10,2,1,10,2,4,0,1,3,0,10,7,0,10,7,1,10,2,0,1,5,6,1,10,2,0,1,5,6,1,2,4,0,1,3,7,1,2,4,0,1,3,7,
  10,11,0,10,2,0,10,2,1,10,2,0,3,1,5,1,10,2,4,0,1,3,1,10,2,0,1,3,7,1,10,2,0,1,3,7,2,11,12,0,10,2,0,10,2,
  1,10,2,0,3,1,5,1,10,2,4,0,1,3,1,10,2,0,1,3,7,1,10,2,0,1,3,7,0,10,11,11]
private theorem hc_14A_16 : checkStream 14 300 10 [[4,3,2,1],[3,5,0],[4,0],[7,1,0],[2,0],[6,1],[5],[9,8,3],[7],[7]] [[7,5],[2],[7,3,1],[6,4,2],[7,3],[0],[7,3],[6,4,2,0],[],[]] s_14A_16 = some [] := by rfl
private lemma n_14A_16 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[3,5,0],[4,0],[7,1,0],[2,0],[6,1],[5],[9,8,3],[7],[7]] [[7,5],[2],[7,3,1],[6,4,2],[7,3],[0],[7,3],[6,4,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_16

private def s_14A_17 : List Nat := [
  2,1,6,5,1,0,3,7,1,6,5,1,0,3,7,4,0,0,2,2,4,0,8,7,0,0,2,6,0,5,1,2,9,0,7,3,1,7,3,0,1,5,6,1,7,
  3,1,5,6,2,1,7,8,6,2,0,4,9,10,1,2,6,8,7,3,1,1,2,0,1,5,6,8,0,2,6,1,2,0,3,7,8,4,1,2,0,1,3,7,9,
  1,2,0,1,3,7,9,1,5,1,0,4,8,7,2,10,0,6,2,1,2,6,5,1,0,3,1,2,6,5,1,0,4,1,2,6,5,1,3,7,1,2,0,3,7,
  8,4,12,0,10,2,1,10,2,6,5,1,3,1,10,2,0,1,3,7,1,10,2,0,1,3,7,1,10,6,5,1,0,4,12,1,2,0,3,7,8,4,12,0,6,
  2,1,6,5,1,0,4,8,1,6,2,0,1,3,7,1,6,2,0,1,3,7,0,6,2,1,6,5,1,3,0,4,12,2,4,0,0,2,6,0,5,1,1,5,1,
  0,4,9,7,2,8,0,7,3,1,7,3,0,1,5,6,1,7,3,1,5,6,2,1,7,9,6,2,0,4,8,10,1,2,6,9,7,3,1,1,2,0,1,5,6,
  9,0,2,6,1,2,0,3,7,9,4,1,2,0,1,3,7,8,1,2,0,1,3,7,8,2,10,0,6,2,1,2,6,5,1,0,3,1,2,6,5,1,3,7,1,
  2,6,5,1,0,4,1,2,0,3,7,9,4,12,0,10,2,1,10,2,6,5,1,3,1,10,2,0,1,3,7,1,10,2,0,1,3,7,1,10,6,5,1,0,4,
  12,1,2,0,3,7,9,4,12,0,6,2,1,6,5,1,0,4,9,1,6,2,0,1,3,7,1,6,2,0,1,3,7,0,6,2,1,6,5,1,3,0,4,12,0,
  0,2,4,10,2,10,0,0,2,0,0,3,1,2,6,5,1,3,7,1,2,6,5,1,3,7,0,0,4,0,0,4,6,0,2,10,1,2,10,0,1,3,7,1,2,
  10,0,1,3,7,2,11,0,6,2,1,6,2,10,0,1,3,1,6,2,0,1,3,7,1,6,2,0,1,3,7,1,6,5,1,3,0,4,1,6,5,1,0,2,10,
  2,12,0,6,2,1,6,2,10,0,1,3,1,6,2,0,1,3,7,1,6,2,0,1,3,7,1,6,5,1,3,0,4,1,6,5,1,0,2,10,0,2,10,2,10,
  1,2,6,5,1,0,3,1,2,6,5,1,3,7,1,2,6,5,1,3,7,1,2,6,5,1,0,4,1,2,6,5,1,0,4,13,0,10,2,1,10,2,6,5,1,
  3,1,10,2,0,1,3,7,1,10,2,0,1,3,7,1,10,6,5,1,0,4,1,10,6,5,1,0,4,1,2,6,5,1,0,3,1,2,6,5,1,3,7,1,2,
  6,5,1,3,7,1,2,6,5,1,0,4,1,2,6,5,1,0,4,10]
private theorem hc_14A_17 : checkStream 14 300 10 [[4,3,2,1],[3,5,0],[6,0],[7,1,0],[0],[6,1],[2,5],[9,8,3],[7],[7]] [[7,5],[2],[4,7,3,1],[6,4,2],[2,7,3],[0],[7,3],[6,4,2,0],[],[]] s_14A_17 = some [] := by rfl
private lemma n_14A_17 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[3,5,0],[6,0],[7,1,0],[0],[6,1],[2,5],[9,8,3],[7],[7]] [[7,5],[2],[4,7,3,1],[6,4,2],[2,7,3],[0],[7,3],[6,4,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_17

private def s_14A_18 : List Nat := [
  2,0,8,7,4,2,4,0,0,2,1,6,5,1,0,3,7,0,0,2,6,0,5,1,2,9,0,7,3,1,7,3,0,1,5,6,1,7,8,6,4,0,2,1,7,
  3,1,5,6,4,9,10,1,2,8,6,5,1,3,0,2,8,1,2,0,3,1,5,6,1,2,0,1,5,6,4,1,2,0,1,3,7,9,1,2,0,1,3,7,9,
  1,5,1,0,2,8,7,1,4,0,3,7,8,2,2,11,0,6,4,1,4,6,5,1,0,3,1,4,6,5,1,0,2,1,4,6,5,1,3,7,1,4,0,3,7,
  8,2,12,0,11,4,1,11,4,6,5,1,3,1,11,4,0,1,3,7,1,11,4,0,1,3,7,1,11,6,5,1,0,2,12,12,0,6,4,1,6,5,1,0,2,
  8,1,6,4,0,1,3,7,1,6,4,0,1,3,7,1,6,5,1,3,0,2,0,6,4,12,0,0,2,2,4,0,0,2,6,0,5,1,1,5,1,0,4,9,7,
  1,5,1,0,2,8,7,1,5,1,3,7,8,2,1,5,1,3,7,9,4,6,8,0,7,3,2,10,1,2,8,9,7,3,1,0,2,8,1,2,0,1,3,7,9,
  0,2,8,1,2,0,3,7,9,4,1,2,0,3,1,5,6,1,2,0,3,1,5,6,2,9,0,7,3,0,7,8,1,7,8,10,2,0,4,1,4,0,3,1,5,
  6,1,4,0,3,1,5,6,1,2,0,3,7,9,4,1,2,0,3,1,5,6,1,2,0,3,1,5,6,0,0,2,4,6,0,5,1,2,6,0,8,7,0,8,2,
  1,8,7,3,1,0,4,1,8,7,3,1,0,4,10,1,2,8,6,5,1,3,0,2,8,1,2,0,3,1,5,6,2,10,1,2,8,7,3,0,4,1,2,8,7,
  3,0,4,1,2,0,3,1,5,6,1,2,8,7,3,0,4,1,2,8,7,3,0,4,1,2,0,3,1,5,6,1,5,1,0,2,8,7,1,5,1,3,7,8,2,
  2,6,0,11,4,11,2,12,0,4,11,1,4,11,6,5,1,3,1,4,11,0,1,3,7,1,4,11,0,1,3,7,1,4,0,3,7,8,2,1,4,0,3,1,5,
  6,1,6,5,1,0,2,8,1,6,5,1,0,3,7,1,6,5,1,0,3,7,1,4,0,3,7,8,2,1,6,5,1,3,0,4,1,4,0,3,1,5,6,2,6,
  12,2,11,0,4,12,1,4,12,6,5,1,3,1,4,12,0,1,3,7,1,4,12,0,1,3,7,1,4,0,3,7,8,2,1,4,0,3,1,5,6,1,6,5,1,
  0,2,8,1,6,5,1,0,3,7,1,6,5,1,0,3,7,1,4,0,3,7,8,2,1,6,5,1,3,0,4,1,4,0,3,1,5,6,6]
private theorem hc_14A_18 : checkStream 14 300 10 [[4,3,2,1],[3,5,0],[8,0],[7,1,0],[0],[6,1],[5],[9,8,3],[2,7],[7]] [[7,5],[2],[6,4,7,3,1],[6,4,2],[2,7,3],[0],[2,7,3],[6,4,2,0],[],[]] s_14A_18 = some [] := by rfl
private lemma n_14A_18 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[3,5,0],[8,0],[7,1,0],[0],[6,1],[5],[9,8,3],[2,7],[7]] [[7,5],[2],[6,4,7,3,1],[6,4,2],[2,7,3],[0],[2,7,3],[6,4,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_18

private def s_14A_19 : List Nat := [
  2,4,2,4,1,6,5,1,0,3,7,0,0,2,0,0,2,6,0,5,1,1,5,1,0,2,9,7,2,8,0,7,3,1,7,3,0,1,5,6,1,7,9,6,4,
  0,2,1,7,3,1,5,6,4,8,10,1,2,9,6,5,1,3,0,2,9,1,2,0,3,1,5,6,1,2,0,1,5,6,4,1,2,0,1,3,7,8,1,2,0,
  1,3,7,8,1,4,0,3,7,9,2,2,11,0,6,4,1,4,6,5,1,0,3,1,4,6,5,1,3,7,1,4,6,5,1,0,2,1,4,0,3,7,9,2,12,
  0,11,4,1,11,4,6,5,1,3,1,11,4,0,1,3,7,1,11,4,0,1,3,7,1,11,6,5,1,0,2,12,12,0,6,4,1,6,5,1,0,2,9,1,6,
  4,0,1,3,7,1,6,4,0,1,3,7,1,6,5,1,3,0,2,0,6,4,12,2,4,0,0,2,0,0,2,6,0,5,1,1,5,1,0,2,9,7,1,5,1,
  0,4,8,7,1,5,1,3,7,9,2,1,5,1,3,7,8,4,6,8,0,7,3,2,10,1,2,9,8,7,3,1,0,2,9,0,2,9,1,2,0,1,3,7,8,
  1,2,0,3,7,8,4,1,2,0,3,1,5,6,1,2,0,3,1,5,6,1,4,0,3,7,9,2,2,9,0,7,3,1,7,8,11,4,0,2,0,7,8,1,2,
  0,3,1,5,6,1,2,0,3,1,5,6,1,4,0,3,1,5,6,1,4,0,3,1,5,6,0,0,2,0,0,2,4,6,0,5,1,1,5,1,0,2,9,7,2,
  6,0,9,2,1,9,7,3,1,0,4,1,9,7,3,1,0,4,10,1,2,9,6,5,1,3,0,2,9,2,10,0,8,7,1,2,9,7,3,0,4,1,2,9,7,
  3,0,4,1,2,0,3,1,5,6,1,2,0,3,1,5,6,1,2,9,7,3,0,4,1,2,9,7,3,0,4,1,2,0,3,1,5,6,1,5,1,3,7,9,2,
  2,6,0,11,4,11,2,12,0,4,11,1,4,11,6,5,1,3,1,4,11,0,1,3,7,1,4,11,0,1,3,7,1,4,0,3,7,9,2,1,4,0,3,1,5,
  6,1,6,5,1,0,2,9,1,6,5,1,0,3,7,1,6,5,1,0,3,7,1,4,0,3,7,9,2,1,6,5,1,3,0,4,1,4,0,3,1,5,6,2,6,
  12,2,11,0,4,12,1,4,12,6,5,1,3,1,4,12,0,1,3,7,1,4,12,0,1,3,7,1,4,0,3,7,9,2,1,4,0,3,1,5,6,1,6,5,1,
  0,2,9,1,6,5,1,0,3,7,1,6,5,1,0,3,7,1,4,0,3,7,9,2,1,6,5,1,3,0,4,1,4,0,3,1,5,6,6]
private theorem hc_14A_19 : checkStream 14 300 10 [[4,3,2,1],[3,5,0],[9,0],[7,1,0],[0],[6,1],[5],[9,8,3],[7],[2,7]] [[7,5],[2],[8,6,4,7,3,1],[6,4,2],[2,7,3],[0],[2,7,3],[6,4,2,0],[2],[]] s_14A_19 = some [] := by rfl
private lemma n_14A_19 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[3,5,0],[9,0],[7,1,0],[0],[6,1],[5],[9,8,3],[7],[2,7]] [[7,5],[2],[8,6,4,7,3,1],[6,4,2],[2,7,3],[0],[2,7,3],[6,4,2,0],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_19

private def s_14A_20 : List Nat := [
  4,1,6,5,1,0,3,7,1,6,5,1,0,3,7,0,0,2,0,0,2,12,2,12,0,0,4,0,0,3,1,4,6,5,1,3,7,1,4,6,5,1,3,7,0,
  0,2,0,0,2,6,0,4,12,1,4,12,0,1,3,7,1,4,12,0,1,3,7,2,10,0,6,4,1,6,4,12,0,1,3,1,6,4,0,1,3,7,1,6,4,
  0,1,3,7,1,6,5,1,3,0,2,1,6,5,1,0,4,12,2,11,0,6,4,1,6,4,12,0,1,3,1,6,4,0,1,3,7,1,6,4,0,1,3,7,1,
  6,5,1,3,0,2,1,6,5,1,0,4,12,0,4,12,2,12,1,4,6,5,1,0,3,1,4,6,5,1,3,7,1,4,6,5,1,3,7,1,4,6,5,1,0,
  2,1,4,6,5,1,0,2,13,0,12,4,1,12,4,6,5,1,3,1,12,4,0,1,3,7,1,12,4,0,1,3,7,1,12,6,5,1,0,2,1,12,6,5,1,
  0,2,1,4,6,5,1,0,3,1,4,6,5,1,3,7,1,4,6,5,1,3,7,1,4,6,5,1,0,2,1,4,6,5,1,0,2,12]
private theorem hc_14A_20 : checkStream 14 300 12 [[4,3,2,1],[3,5,0],[11,10,0],[7,1,0],[6,0],[6,1],[4,5],[9,8,3],[7],[7],[2],[2]] [[7,5],[2],[9,8,6,4,7,3,1],[6,4,2],[2,7,3],[0],[2,7,3],[6,4,2,0],[2],[2],[],[]] s_14A_20 = some [] := by rfl
private lemma n_14A_20 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[3,5,0],[11,10,0],[7,1,0],[6,0],[6,1],[4,5],[9,8,3],[7],[7],[2],[2]] [[7,5],[2],[9,8,6,4,7,3,1],[6,4,2],[2,7,3],[0],[2,7,3],[6,4,2,0],[2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_20

private def s_14A_21 : List Nat := [
  4,0,8,7,0,0,2,0,0,2,6,0,5,1,2,6,0,8,7,1,8,7,3,1,0,2,1,8,7,3,1,0,2,0,8,4,12,1,4,8,6,5,1,3,0,
  4,8,1,4,0,3,1,5,6,2,12,1,4,8,7,3,0,2,1,4,8,7,3,0,2,1,4,0,3,1,5,6,1,4,8,7,3,0,2,1,4,8,7,3,0,
  2,1,4,0,3,1,5,6,1,5,1,0,4,8,7,2,6,0,10,2,1,5,1,3,7,8,4,10,2,11,0,2,10,1,2,10,6,5,1,3,1,2,10,0,1,
  3,7,1,2,10,0,1,3,7,1,2,0,3,7,8,4,1,2,0,3,1,5,6,1,6,5,1,0,4,8,1,6,5,1,0,3,7,1,6,5,1,0,3,7,1,
  6,5,1,3,0,2,1,2,0,3,7,8,4,1,2,0,3,1,5,6,2,6,1,5,1,3,7,8,4,11,2,10,0,2,11,1,2,11,6,5,1,3,1,2,11,
  0,1,3,7,1,2,11,0,1,3,7,1,2,0,3,7,8,4,1,2,0,3,1,5,6,1,6,5,1,0,4,8,1,6,5,1,0,3,7,1,6,5,1,0,3,
  7,1,6,5,1,3,0,2,1,2,0,3,7,8,4,1,2,0,3,1,5,6,1,5,1,3,7,8,4,6]
private theorem hc_14A_21 : checkStream 14 300 12 [[4,3,2,1],[3,5,0],[11,10,0],[7,1,0],[8,0],[6,1],[5],[9,8,3],[4,7],[7],[2],[2]] [[7,5],[2],[9,8,6,4,7,3,1],[6,4,2],[6,2,7,3],[0],[4,2,7,3],[6,4,2,0],[2],[2],[],[]] s_14A_21 = some [] := by rfl
private lemma n_14A_21 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[3,5,0],[11,10,0],[7,1,0],[8,0],[6,1],[5],[9,8,3],[4,7],[7],[2],[2]] [[7,5],[2],[9,8,6,4,7,3,1],[6,4,2],[6,2,7,3],[0],[4,2,7,3],[6,4,2,0],[2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_21

private def s_14A_22 : List Nat := [
  4,0,0,2,0,0,2,6,0,5,1,1,5,1,0,4,9,7,2,6,1,9,7,3,1,0,2,1,9,7,3,1,0,2,0,9,4,12,1,4,9,6,5,1,3,
  0,4,9,2,12,0,8,7,1,4,9,7,3,0,2,1,4,9,7,3,0,2,1,4,0,3,1,5,6,1,4,0,3,1,5,6,1,4,9,7,3,0,2,1,4,
  9,7,3,0,2,1,4,0,3,1,5,6,2,6,0,10,2,1,5,1,3,7,9,4,10,2,11,0,2,10,1,2,10,6,5,1,3,1,2,10,0,1,3,7,1,
  2,10,0,1,3,7,1,2,0,3,7,9,4,1,2,0,3,1,5,6,1,6,5,1,0,4,9,1,6,5,1,0,3,7,1,6,5,1,0,3,7,1,6,5,1,
  3,0,2,1,2,0,3,7,9,4,1,2,0,3,1,5,6,2,6,1,5,1,3,7,9,4,11,2,10,0,2,11,1,2,11,6,5,1,3,1,2,11,0,1,3,
  7,1,2,11,0,1,3,7,1,2,0,3,7,9,4,1,2,0,3,1,5,6,1,6,5,1,0,4,9,1,6,5,1,0,3,7,1,6,5,1,0,3,7,1,6,
  5,1,3,0,2,1,2,0,3,7,9,4,1,2,0,3,1,5,6,1,5,1,3,7,9,4,6]
private theorem hc_14A_22 : checkStream 14 300 12 [[4,3,2,1],[3,5,0],[11,10,0],[7,1,0],[9,0],[6,1],[5],[9,8,3],[7],[4,7],[2],[2]] [[7,5],[2],[9,8,6,4,7,3,1],[6,4,2],[8,6,2,7,3],[0],[4,2,7,3],[6,4,2,0],[4,2],[2],[],[]] s_14A_22 = some [] := by rfl
private lemma n_14A_22 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[3,5,0],[11,10,0],[7,1,0],[9,0],[6,1],[5],[9,8,3],[7],[4,7],[2],[2]] [[7,5],[2],[9,8,6,4,7,3,1],[6,4,2],[8,6,2,7,3],[0],[4,2,7,3],[6,4,2,0],[4,2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_22

private def s_14A_23 : List Nat := [
  4,6,0,5,1,2,6,0,8,7,1,8,7,3,1,0,2,1,8,7,3,1,0,2,1,8,7,3,1,0,4,1,8,7,3,1,0,4,2,6,1,9,7,3,1,
  0,2,1,9,7,3,1,0,2,1,9,7,3,1,0,4,1,9,7,3,1,0,4,2,6,0,10,2,2,10,2,11,0,2,10,1,2,10,6,5,1,3,1,2,10,
  0,1,3,7,1,2,10,0,1,3,7,1,2,0,3,1,5,6,1,2,0,10,6,12,4,1,6,12,4,0,1,3,1,6,5,1,0,3,7,1,6,5,1,0,3,
  7,1,6,5,1,3,0,2,1,2,0,3,1,5,6,1,6,5,1,3,0,4,2,10,2,11,0,2,10,1,2,10,6,5,1,3,1,2,10,0,1,3,7,1,2,
  10,0,1,3,7,1,2,0,10,6,13,4,1,2,0,3,1,5,6,1,6,13,4,0,1,3,1,6,5,1,0,3,7,1,6,5,1,0,3,7,1,6,5,1,3,
  0,2,1,6,5,1,3,0,4,1,2,0,3,1,5,6,2,6,2,11,2,10,0,2,11,1,2,11,6,5,1,3,1,2,11,0,1,3,7,1,2,11,0,1,3,
  7,1,2,0,3,1,5,6,1,2,0,11,6,12,4,1,6,12,4,0,1,3,1,6,5,1,0,3,7,1,6,5,1,0,3,7,1,6,5,1,3,0,2,1,2,
  0,3,1,5,6,1,6,5,1,3,0,4,2,11,2,10,0,2,11,1,2,11,6,5,1,3,1,2,11,0,1,3,7,1,2,11,0,1,3,7,1,2,0,11,6,
  13,4,1,2,0,3,1,5,6,1,6,13,4,0,1,3,1,6,5,1,0,3,7,1,6,5,1,0,3,7,1,6,5,1,3,0,2,1,6,5,1,3,0,4,1,
  2,0,3,1,5,6,2,6,0,12,4,2,6]
private theorem hc_14A_23 : checkStream 14 300 13 [[4,3,2,1],[3,5,0],[11,10,0],[7,1,0],[12,0],[6,1],[5],[9,8,3],[7],[7],[2],[2],[4]] [[7,5],[2],[9,8,6,4,7,3,1],[6,4,2],[11,10,9,8,6,2,7,3],[0],[4,2,7,3],[6,4,2,0],[4,2],[4,2],[4],[4],[]] s_14A_23 = some [] := by rfl
private lemma n_14A_23 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[3,5,0],[11,10,0],[7,1,0],[12,0],[6,1],[5],[9,8,3],[7],[7],[2],[2],[4]] [[7,5],[2],[9,8,6,4,7,3,1],[6,4,2],[11,10,9,8,6,2,7,3],[0],[4,2,7,3],[6,4,2,0],[4,2],[4,2],[4],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_23

private lemma n_14A_24 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[3,5,0],[11,10,0],[7,1,0],[0],[6,1],[5],[9,8,3],[7],[7],[2],[2]] [[7,5],[2],[9,8,6,4,7,3,1],[6,4,2],[2,7,3],[0],[2,7,3],[6,4,2,0],[2],[2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [6,8,9,10,11]) rfl (
    StepProof.sub (fun hs' => n_14A_20 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_21 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_22 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14A_23 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14A_25 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[3,5,0],[10,0],[7,1,0],[0],[6,1],[5],[9,8,3],[7],[7],[2]] [[7,5],[2],[9,8,6,4,7,3,1],[6,4,2],[2,7,3],[0],[2,7,3],[6,4,2,0],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14A_24 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14A_26 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[3,5,0],[0],[7,1,0],[0],[6,1],[5],[9,8,3],[7],[7]] [[7,5],[2],[7,3,1],[6,4,2],[7,3],[0],[7,3],[6,4,2,0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [4,6,8,9]) rfl (
    StepProof.sub (fun hs' => n_14A_16 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_17 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_18 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_19 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14A_25 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private lemma n_14A_27 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[3,5,0],[0],[7,1,0],[0],[6,1],[5],[8,3],[7]] [[7,5],[2],[7,3,1],[6,4,2],[7,3],[0],[7,3],[6,4,2,0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14A_26 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14A_28 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[3,5,0],[0],[7,1,0],[0],[6,1],[5],[3]] [[5],[2],[3,1],[6,4,2],[3],[0],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,2,4,6]) rfl (
    StepProof.c4 3 1 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.sub (fun hs' => n_14A_15 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14A_27 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private lemma n_14A_29 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 7 [[4,3,2,1],[3,5,0],[0],[1,0],[0],[6,1],[5]] [[5],[2],[1],[],[],[0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [2,4,6]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 5 rfl (
    StepProof.nil (fun _ _ hs' => n_14A_28 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    ))

private def s_14A_30 : List Nat := [
  7,8,0,7,4,1,7,6,5,1,4,0,1,7,6,5,1,4,0,2,8,9,1,8,7,6,5,1,4,1,8,6,5,1,4,0,1,8,6,5,1,4,0,0,8,
  6,9,2,2,2,1,0,1,4,7,8,9,1,0,1,4,7,8,9,3,1,0,1,4,7,8,9,1,0,1,4,7,8,9,0,0,2,12,0,2,3,1,2,0,1,
  5,6,8,1,2,0,1,4,7,6,1,2,0,1,4,7,8,1,2,0,4,7,8,9,1,2,0,4,7,8,9,0,2,3,1,0,1,4,7,8,9,1,0,1,4,
  7,8,9,2,3,1,0,1,4,7,8,9,1,0,1,4,7,8,9,0,0,2,0,0,2,8,2,2,2,2,3,1,0,1,5,6,7,8,1,0,1,5,6,7,8,
  11,0,3,2,1,3,0,4,1,5,6,1,3,0,1,5,6,7,1,3,0,1,4,7,8,1,3,0,1,4,7,8,11,12,0,11,3,1,11,3,0,1,5,6,1,
  11,3,0,1,4,7,1,11,3,0,4,7,8,1,11,3,0,4,7,8,2,12,1,0,1,5,6,7,8,1,0,1,5,6,7,8,11,0,2,3,0,2,0,1,2,
  3,0,1,4,7,1,2,0,4,1,5,6,1,2,0,1,5,6,7,1,2,0,1,4,7,8,1,2,0,1,4,7,8,11,3,2,12,0,11,2,1,11,2,0,1,
  5,6,1,11,2,0,1,4,7,1,11,2,0,4,7,8,1,11,2,0,4,7,8,2,12,1,0,1,5,6,7,8,1,0,1,5,6,7,8,0,2,11,0,2,11,
  2,2,1,0,1,5,6,7,8,1,0,1,5,6,7,8,3,1,0,1,5,6,7,8,1,0,1,5,6,7,8,0,0,2,3,11,2,11,0,0,4,1,0,4,1,
  5,6,7,1,0,1,5,6,7,8,1,0,1,5,6,7,8,0,0,3,0,0,3,0,2,6,1,2,0,1,5,6,7,1,2,0,1,4,7,8,1,2,0,1,4,
  7,8,1,2,6,5,1,0,3,1,2,6,5,1,0,3,1,0,1,5,6,7,8,1,0,1,5,6,7,8,2,3,2,3,1,0,1,5,6,7,8,1,0,1,5,
  6,7,8,0,0,2,0,0,2,13,2,13,0,0,4,1,0,4,1,5,6,7,1,0,1,5,6,7,8,1,0,1,5,6,7,8,0,0,2,0,0,2,0,3,6,
  1,3,0,1,5,6,7,1,3,0,1,4,7,8,1,3,0,1,4,7,8,1,3,6,5,1,0,2,1,3,6,5,1,0,2,1,0,1,5,6,7,8,1,0,1,
  5,6,7,8,0,0,2,0,0,2,3]
private theorem hc_14A_30 : checkStream 14 300 8 [[4,3,2,1],[4,5,0],[0],[0],[7,1,0],[6,1],[7,5],[6,4]] [[7,5],[3,2],[7,4,1],[7,4,1],[6,3,2],[0],[4],[3,2,0]] s_14A_30 = some [] := by rfl
private lemma n_14A_30 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[4,5,0],[0],[0],[7,1,0],[6,1],[7,5],[6,4]] [[7,5],[3,2],[7,4,1],[7,4,1],[6,3,2],[0],[4],[3,2,0]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_30

private def s_14A_31 : List Nat := [
  2,2,3,0,0,2,1,2,6,5,1,4,7,1,2,6,5,1,4,7,6,0,2,3,1,2,3,0,1,4,7,1,2,3,0,1,4,7,0,2,3,10,0,3,2,
  1,3,2,6,5,1,4,1,3,2,0,1,4,7,1,3,2,0,1,4,7,1,3,0,4,1,5,6,10,11,0,6,2,1,6,2,3,0,1,4,1,6,2,0,1,
  4,7,1,6,2,0,1,4,7,1,6,5,1,0,3,10,1,6,5,1,0,3,10,2,6,0,5,1,1,5,1,4,7,8,2,1,5,1,4,0,3,2,1,5,1,
  0,2,8,7,6,8,0,2,3,0,2,0,1,2,3,0,1,4,7,1,2,0,4,1,5,6,1,2,0,4,1,5,6,12,0,8,2,0,8,2,1,8,2,3,0,
  1,4,0,8,7,1,8,2,0,1,5,6,1,8,2,0,1,5,6,12,2,6,0,5,1,1,5,1,4,7,9,2,1,5,1,0,2,9,7,1,5,1,4,0,3,
  2,6,9,0,2,3,0,2,0,1,2,3,0,1,4,7,1,2,0,4,1,5,6,1,2,0,4,1,5,6,12,0,9,2,0,9,2,1,9,2,3,0,1,4,0,
  9,7,1,9,2,0,1,5,6,1,9,2,0,1,5,6,12,10,0,2,3,0,2,0,1,2,3,0,4,1,5,2,6,0,5,1,1,5,1,4,7,10,2,1,5,
  1,0,2,10,7,1,5,1,0,2,10,7,6,10,1,2,3,0,1,4,7,1,2,3,0,1,4,7,1,2,0,4,1,5,6,1,2,0,4,1,5,6,13,0,10,
  2,0,10,2,1,10,2,3,0,1,4,0,10,7,0,10,7,1,10,2,0,1,5,6,1,10,2,0,1,5,6,1,2,3,0,1,4,7,1,2,3,0,1,4,7,
  10,11,0,10,2,0,10,2,1,10,2,0,4,1,5,1,10,2,3,0,1,4,1,10,2,0,1,4,7,1,10,2,0,1,4,7,2,11,12,0,10,2,0,10,2,
  1,10,2,0,4,1,5,1,10,2,3,0,1,4,1,10,2,0,1,4,7,1,10,2,0,1,4,7,0,10,11,11]
private theorem hc_14A_31 : checkStream 14 300 10 [[4,3,2,1],[4,5,0],[3,0],[2,0],[7,1,0],[6,1],[5],[9,8,4],[7],[7]] [[7,5],[3,2],[7,4,1],[7,4,1],[6,3,2],[0],[7,4],[6,3,2,0],[],[]] s_14A_31 = some [] := by rfl
private lemma n_14A_31 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[4,5,0],[3,0],[2,0],[7,1,0],[6,1],[5],[9,8,4],[7],[7]] [[7,5],[3,2],[7,4,1],[7,4,1],[6,3,2],[0],[7,4],[6,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_31

private def s_14A_32 : List Nat := [
  2,1,6,5,1,0,4,7,1,6,5,1,0,4,7,3,0,0,2,2,3,0,8,7,0,0,2,6,0,5,1,2,9,0,7,4,1,7,4,0,1,5,6,1,7,
  4,1,5,6,2,1,7,8,6,2,0,3,9,10,1,2,6,8,7,4,1,1,2,0,1,5,6,8,0,2,6,1,2,0,4,7,8,3,1,2,0,1,4,7,9,
  1,2,0,1,4,7,9,1,5,1,0,3,8,7,2,10,0,6,2,1,2,6,5,1,0,4,1,2,6,5,1,0,3,1,2,6,5,1,4,7,1,2,0,4,7,
  8,3,12,0,10,2,1,10,2,6,5,1,4,1,10,2,0,1,4,7,1,10,2,0,1,4,7,1,10,6,5,1,0,3,12,1,2,0,4,7,8,3,12,0,6,
  2,1,6,5,1,0,3,8,1,6,2,0,1,4,7,1,6,2,0,1,4,7,0,6,2,1,6,5,1,4,0,3,12,2,3,0,0,2,6,0,5,1,1,5,1,
  0,3,9,7,2,8,0,7,4,1,7,4,0,1,5,6,1,7,4,1,5,6,2,1,7,9,6,2,0,3,8,10,1,2,6,9,7,4,1,1,2,0,1,5,6,
  9,0,2,6,1,2,0,4,7,9,3,1,2,0,1,4,7,8,1,2,0,1,4,7,8,2,10,0,6,2,1,2,6,5,1,0,4,1,2,6,5,1,4,7,1,
  2,6,5,1,0,3,1,2,0,4,7,9,3,12,0,10,2,1,10,2,6,5,1,4,1,10,2,0,1,4,7,1,10,2,0,1,4,7,1,10,6,5,1,0,3,
  12,1,2,0,4,7,9,3,12,0,6,2,1,6,5,1,0,3,9,1,6,2,0,1,4,7,1,6,2,0,1,4,7,0,6,2,1,6,5,1,4,0,3,12,0,
  0,2,3,10,2,10,0,0,2,0,0,4,1,2,6,5,1,4,7,1,2,6,5,1,4,7,0,0,3,0,0,3,6,0,2,10,1,2,10,0,1,4,7,1,2,
  10,0,1,4,7,2,11,0,6,2,1,6,2,10,0,1,4,1,6,2,0,1,4,7,1,6,2,0,1,4,7,1,6,5,1,4,0,3,1,6,5,1,0,2,10,
  2,12,0,6,2,1,6,2,10,0,1,4,1,6,2,0,1,4,7,1,6,2,0,1,4,7,1,6,5,1,4,0,3,1,6,5,1,0,2,10,0,2,10,2,10,
  1,2,6,5,1,0,4,1,2,6,5,1,4,7,1,2,6,5,1,4,7,1,2,6,5,1,0,3,1,2,6,5,1,0,3,13,0,10,2,1,10,2,6,5,1,
  4,1,10,2,0,1,4,7,1,10,2,0,1,4,7,1,10,6,5,1,0,3,1,10,6,5,1,0,3,1,2,6,5,1,0,4,1,2,6,5,1,4,7,1,2,
  6,5,1,4,7,1,2,6,5,1,0,3,1,2,6,5,1,0,3,10]
private theorem hc_14A_32 : checkStream 14 300 10 [[4,3,2,1],[4,5,0],[6,0],[0],[7,1,0],[6,1],[2,5],[9,8,4],[7],[7]] [[7,5],[3,2],[3,7,4,1],[2,7,4,1],[6,3,2],[0],[7,4],[6,3,2,0],[],[]] s_14A_32 = some [] := by rfl
private lemma n_14A_32 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[4,5,0],[6,0],[0],[7,1,0],[6,1],[2,5],[9,8,4],[7],[7]] [[7,5],[3,2],[3,7,4,1],[2,7,4,1],[6,3,2],[0],[7,4],[6,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_32

private def s_14A_33 : List Nat := [
  2,0,8,7,3,2,3,0,0,2,1,6,5,1,0,4,7,0,0,2,6,0,5,1,2,9,0,7,4,1,7,4,0,1,5,6,1,7,8,6,3,0,2,1,7,
  4,1,5,6,3,9,10,1,2,8,6,5,1,4,0,2,8,1,2,0,4,1,5,6,1,2,0,1,5,6,3,1,2,0,1,4,7,9,1,2,0,1,4,7,9,
  1,5,1,0,2,8,7,1,3,0,4,7,8,2,2,11,0,6,3,1,3,6,5,1,0,4,1,3,6,5,1,0,2,1,3,6,5,1,4,7,1,3,0,4,7,
  8,2,12,0,11,3,1,11,3,6,5,1,4,1,11,3,0,1,4,7,1,11,3,0,1,4,7,1,11,6,5,1,0,2,12,12,0,6,3,1,6,5,1,0,2,
  8,1,6,3,0,1,4,7,1,6,3,0,1,4,7,1,6,5,1,4,0,2,0,6,3,12,0,0,2,2,3,0,0,2,6,0,5,1,1,5,1,0,3,9,7,
  1,5,1,0,2,8,7,1,5,1,4,7,8,2,1,5,1,4,7,9,3,6,8,0,7,4,2,10,1,2,8,9,7,4,1,0,2,8,1,2,0,1,4,7,9,
  0,2,8,1,2,0,4,7,9,3,1,2,0,4,1,5,6,1,2,0,4,1,5,6,2,9,0,7,4,0,7,8,1,7,8,10,2,0,3,1,3,0,4,1,5,
  6,1,3,0,4,1,5,6,1,2,0,4,7,9,3,1,2,0,4,1,5,6,1,2,0,4,1,5,6,0,0,2,3,6,0,5,1,2,6,0,8,7,0,8,2,
  1,8,7,4,1,0,3,1,8,7,4,1,0,3,10,1,2,8,6,5,1,4,0,2,8,1,2,0,4,1,5,6,2,10,1,2,8,7,4,0,3,1,2,8,7,
  4,0,3,1,2,0,4,1,5,6,1,2,8,7,4,0,3,1,2,8,7,4,0,3,1,2,0,4,1,5,6,1,5,1,0,2,8,7,1,5,1,4,7,8,2,
  2,6,0,11,3,11,2,12,0,3,11,1,3,11,6,5,1,4,1,3,11,0,1,4,7,1,3,11,0,1,4,7,1,3,0,4,7,8,2,1,3,0,4,1,5,
  6,1,6,5,1,0,2,8,1,6,5,1,0,4,7,1,6,5,1,0,4,7,1,3,0,4,7,8,2,1,6,5,1,4,0,3,1,3,0,4,1,5,6,2,6,
  12,2,11,0,3,12,1,3,12,6,5,1,4,1,3,12,0,1,4,7,1,3,12,0,1,4,7,1,3,0,4,7,8,2,1,3,0,4,1,5,6,1,6,5,1,
  0,2,8,1,6,5,1,0,4,7,1,6,5,1,0,4,7,1,3,0,4,7,8,2,1,6,5,1,4,0,3,1,3,0,4,1,5,6,6]
private theorem hc_14A_33 : checkStream 14 300 10 [[4,3,2,1],[4,5,0],[8,0],[0],[7,1,0],[6,1],[5],[9,8,4],[2,7],[7]] [[7,5],[3,2],[6,3,7,4,1],[2,7,4,1],[6,3,2],[0],[2,7,4],[6,3,2,0],[],[]] s_14A_33 = some [] := by rfl
private lemma n_14A_33 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[4,5,0],[8,0],[0],[7,1,0],[6,1],[5],[9,8,4],[2,7],[7]] [[7,5],[3,2],[6,3,7,4,1],[2,7,4,1],[6,3,2],[0],[2,7,4],[6,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_33

private def s_14A_34 : List Nat := [
  2,3,2,3,1,6,5,1,0,4,7,0,0,2,0,0,2,6,0,5,1,1,5,1,0,2,9,7,2,8,0,7,4,1,7,4,0,1,5,6,1,7,9,6,3,
  0,2,1,7,4,1,5,6,3,8,10,1,2,9,6,5,1,4,0,2,9,1,2,0,4,1,5,6,1,2,0,1,5,6,3,1,2,0,1,4,7,8,1,2,0,
  1,4,7,8,1,3,0,4,7,9,2,2,11,0,6,3,1,3,6,5,1,0,4,1,3,6,5,1,4,7,1,3,6,5,1,0,2,1,3,0,4,7,9,2,12,
  0,11,3,1,11,3,6,5,1,4,1,11,3,0,1,4,7,1,11,3,0,1,4,7,1,11,6,5,1,0,2,12,12,0,6,3,1,6,5,1,0,2,9,1,6,
  3,0,1,4,7,1,6,3,0,1,4,7,1,6,5,1,4,0,2,0,6,3,12,2,3,0,0,2,0,0,2,6,0,5,1,1,5,1,0,2,9,7,1,5,1,
  0,3,8,7,1,5,1,4,7,9,2,1,5,1,4,7,8,3,6,8,0,7,4,2,10,1,2,9,8,7,4,1,0,2,9,0,2,9,1,2,0,1,4,7,8,
  1,2,0,4,7,8,3,1,2,0,4,1,5,6,1,2,0,4,1,5,6,1,3,0,4,7,9,2,2,9,0,7,4,1,7,8,11,3,0,2,0,7,8,1,2,
  0,4,1,5,6,1,2,0,4,1,5,6,1,3,0,4,1,5,6,1,3,0,4,1,5,6,0,0,2,0,0,2,3,6,0,5,1,1,5,1,0,2,9,7,2,
  6,0,9,2,1,9,7,4,1,0,3,1,9,7,4,1,0,3,10,1,2,9,6,5,1,4,0,2,9,2,10,0,8,7,1,2,9,7,4,0,3,1,2,9,7,
  4,0,3,1,2,0,4,1,5,6,1,2,0,4,1,5,6,1,2,9,7,4,0,3,1,2,9,7,4,0,3,1,2,0,4,1,5,6,1,5,1,4,7,9,2,
  2,6,0,11,3,11,2,12,0,3,11,1,3,11,6,5,1,4,1,3,11,0,1,4,7,1,3,11,0,1,4,7,1,3,0,4,7,9,2,1,3,0,4,1,5,
  6,1,6,5,1,0,2,9,1,6,5,1,0,4,7,1,6,5,1,0,4,7,1,3,0,4,7,9,2,1,6,5,1,4,0,3,1,3,0,4,1,5,6,2,6,
  12,2,11,0,3,12,1,3,12,6,5,1,4,1,3,12,0,1,4,7,1,3,12,0,1,4,7,1,3,0,4,7,9,2,1,3,0,4,1,5,6,1,6,5,1,
  0,2,9,1,6,5,1,0,4,7,1,6,5,1,0,4,7,1,3,0,4,7,9,2,1,6,5,1,4,0,3,1,3,0,4,1,5,6,6]
private theorem hc_14A_34 : checkStream 14 300 10 [[4,3,2,1],[4,5,0],[9,0],[0],[7,1,0],[6,1],[5],[9,8,4],[7],[2,7]] [[7,5],[3,2],[8,6,3,7,4,1],[2,7,4,1],[6,3,2],[0],[2,7,4],[6,3,2,0],[2],[]] s_14A_34 = some [] := by rfl
private lemma n_14A_34 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[4,5,0],[9,0],[0],[7,1,0],[6,1],[5],[9,8,4],[7],[2,7]] [[7,5],[3,2],[8,6,3,7,4,1],[2,7,4,1],[6,3,2],[0],[2,7,4],[6,3,2,0],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_34

private def s_14A_35 : List Nat := [
  3,1,6,5,1,0,4,7,1,6,5,1,0,4,7,0,0,2,0,0,2,12,2,12,0,0,3,0,0,4,1,3,6,5,1,4,7,1,3,6,5,1,4,7,0,
  0,2,0,0,2,6,0,3,12,1,3,12,0,1,4,7,1,3,12,0,1,4,7,2,10,0,6,3,1,6,3,12,0,1,4,1,6,3,0,1,4,7,1,6,3,
  0,1,4,7,1,6,5,1,4,0,2,1,6,5,1,0,3,12,2,11,0,6,3,1,6,3,12,0,1,4,1,6,3,0,1,4,7,1,6,3,0,1,4,7,1,
  6,5,1,4,0,2,1,6,5,1,0,3,12,0,3,12,2,12,1,3,6,5,1,0,4,1,3,6,5,1,4,7,1,3,6,5,1,4,7,1,3,6,5,1,0,
  2,1,3,6,5,1,0,2,13,0,12,3,1,12,3,6,5,1,4,1,12,3,0,1,4,7,1,12,3,0,1,4,7,1,12,6,5,1,0,2,1,12,6,5,1,
  0,2,1,3,6,5,1,0,4,1,3,6,5,1,4,7,1,3,6,5,1,4,7,1,3,6,5,1,0,2,1,3,6,5,1,0,2,12]
private theorem hc_14A_35 : checkStream 14 300 12 [[4,3,2,1],[4,5,0],[11,10,0],[6,0],[7,1,0],[6,1],[3,5],[9,8,4],[7],[7],[2],[2]] [[7,5],[3,2],[9,8,6,3,7,4,1],[2,7,4,1],[6,3,2],[0],[2,7,4],[6,3,2,0],[2],[2],[],[]] s_14A_35 = some [] := by rfl
private lemma n_14A_35 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[4,5,0],[11,10,0],[6,0],[7,1,0],[6,1],[3,5],[9,8,4],[7],[7],[2],[2]] [[7,5],[3,2],[9,8,6,3,7,4,1],[2,7,4,1],[6,3,2],[0],[2,7,4],[6,3,2,0],[2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_35

private def s_14A_36 : List Nat := [
  3,0,8,7,0,0,2,0,0,2,6,0,5,1,2,6,0,8,7,1,8,7,4,1,0,2,1,8,7,4,1,0,2,0,8,3,12,1,3,8,6,5,1,4,0,
  3,8,1,3,0,4,1,5,6,2,12,1,3,8,7,4,0,2,1,3,8,7,4,0,2,1,3,0,4,1,5,6,1,3,8,7,4,0,2,1,3,8,7,4,0,
  2,1,3,0,4,1,5,6,1,5,1,0,3,8,7,2,6,0,10,2,1,5,1,4,7,8,3,10,2,11,0,2,10,1,2,10,6,5,1,4,1,2,10,0,1,
  4,7,1,2,10,0,1,4,7,1,2,0,4,7,8,3,1,2,0,4,1,5,6,1,6,5,1,0,3,8,1,6,5,1,0,4,7,1,6,5,1,0,4,7,1,
  6,5,1,4,0,2,1,2,0,4,7,8,3,1,2,0,4,1,5,6,2,6,1,5,1,4,7,8,3,11,2,10,0,2,11,1,2,11,6,5,1,4,1,2,11,
  0,1,4,7,1,2,11,0,1,4,7,1,2,0,4,7,8,3,1,2,0,4,1,5,6,1,6,5,1,0,3,8,1,6,5,1,0,4,7,1,6,5,1,0,4,
  7,1,6,5,1,4,0,2,1,2,0,4,7,8,3,1,2,0,4,1,5,6,1,5,1,4,7,8,3,6]
private theorem hc_14A_36 : checkStream 14 300 12 [[4,3,2,1],[4,5,0],[11,10,0],[8,0],[7,1,0],[6,1],[5],[9,8,4],[3,7],[7],[2],[2]] [[7,5],[3,2],[9,8,6,3,7,4,1],[6,2,7,4,1],[6,3,2],[0],[3,2,7,4],[6,3,2,0],[2],[2],[],[]] s_14A_36 = some [] := by rfl
private lemma n_14A_36 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[4,5,0],[11,10,0],[8,0],[7,1,0],[6,1],[5],[9,8,4],[3,7],[7],[2],[2]] [[7,5],[3,2],[9,8,6,3,7,4,1],[6,2,7,4,1],[6,3,2],[0],[3,2,7,4],[6,3,2,0],[2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_36

private def s_14A_37 : List Nat := [
  3,0,0,2,0,0,2,6,0,5,1,1,5,1,0,3,9,7,2,6,1,9,7,4,1,0,2,1,9,7,4,1,0,2,0,9,3,12,1,3,9,6,5,1,4,
  0,3,9,2,12,0,8,7,1,3,9,7,4,0,2,1,3,9,7,4,0,2,1,3,0,4,1,5,6,1,3,0,4,1,5,6,1,3,9,7,4,0,2,1,3,
  9,7,4,0,2,1,3,0,4,1,5,6,2,6,0,10,2,1,5,1,4,7,9,3,10,2,11,0,2,10,1,2,10,6,5,1,4,1,2,10,0,1,4,7,1,
  2,10,0,1,4,7,1,2,0,4,7,9,3,1,2,0,4,1,5,6,1,6,5,1,0,3,9,1,6,5,1,0,4,7,1,6,5,1,0,4,7,1,6,5,1,
  4,0,2,1,2,0,4,7,9,3,1,2,0,4,1,5,6,2,6,1,5,1,4,7,9,3,11,2,10,0,2,11,1,2,11,6,5,1,4,1,2,11,0,1,4,
  7,1,2,11,0,1,4,7,1,2,0,4,7,9,3,1,2,0,4,1,5,6,1,6,5,1,0,3,9,1,6,5,1,0,4,7,1,6,5,1,0,4,7,1,6,
  5,1,4,0,2,1,2,0,4,7,9,3,1,2,0,4,1,5,6,1,5,1,4,7,9,3,6]
private theorem hc_14A_37 : checkStream 14 300 12 [[4,3,2,1],[4,5,0],[11,10,0],[9,0],[7,1,0],[6,1],[5],[9,8,4],[7],[3,7],[2],[2]] [[7,5],[3,2],[9,8,6,3,7,4,1],[8,6,2,7,4,1],[6,3,2],[0],[3,2,7,4],[6,3,2,0],[3,2],[2],[],[]] s_14A_37 = some [] := by rfl
private lemma n_14A_37 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[4,5,0],[11,10,0],[9,0],[7,1,0],[6,1],[5],[9,8,4],[7],[3,7],[2],[2]] [[7,5],[3,2],[9,8,6,3,7,4,1],[8,6,2,7,4,1],[6,3,2],[0],[3,2,7,4],[6,3,2,0],[3,2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_37

private def s_14A_38 : List Nat := [
  3,6,0,5,1,2,6,0,8,7,1,8,7,4,1,0,2,1,8,7,4,1,0,2,1,8,7,4,1,0,3,1,8,7,4,1,0,3,2,6,1,9,7,4,1,
  0,2,1,9,7,4,1,0,2,1,9,7,4,1,0,3,1,9,7,4,1,0,3,2,6,0,10,2,2,10,2,11,0,2,10,1,2,10,6,5,1,4,1,2,10,
  0,1,4,7,1,2,10,0,1,4,7,1,2,0,4,1,5,6,1,2,0,10,6,12,3,1,6,12,3,0,1,4,1,6,5,1,0,4,7,1,6,5,1,0,4,
  7,1,6,5,1,4,0,2,1,2,0,4,1,5,6,1,6,5,1,4,0,3,2,10,2,11,0,2,10,1,2,10,6,5,1,4,1,2,10,0,1,4,7,1,2,
  10,0,1,4,7,1,2,0,10,6,13,3,1,2,0,4,1,5,6,1,6,13,3,0,1,4,1,6,5,1,0,4,7,1,6,5,1,0,4,7,1,6,5,1,4,
  0,2,1,6,5,1,4,0,3,1,2,0,4,1,5,6,2,6,2,11,2,10,0,2,11,1,2,11,6,5,1,4,1,2,11,0,1,4,7,1,2,11,0,1,4,
  7,1,2,0,4,1,5,6,1,2,0,11,6,12,3,1,6,12,3,0,1,4,1,6,5,1,0,4,7,1,6,5,1,0,4,7,1,6,5,1,4,0,2,1,2,
  0,4,1,5,6,1,6,5,1,4,0,3,2,11,2,10,0,2,11,1,2,11,6,5,1,4,1,2,11,0,1,4,7,1,2,11,0,1,4,7,1,2,0,11,6,
  13,3,1,2,0,4,1,5,6,1,6,13,3,0,1,4,1,6,5,1,0,4,7,1,6,5,1,0,4,7,1,6,5,1,4,0,2,1,6,5,1,4,0,3,1,
  2,0,4,1,5,6,2,6,0,12,3,2,6]
private theorem hc_14A_38 : checkStream 14 300 13 [[4,3,2,1],[4,5,0],[11,10,0],[12,0],[7,1,0],[6,1],[5],[9,8,4],[7],[7],[2],[2],[3]] [[7,5],[3,2],[9,8,6,3,7,4,1],[11,10,9,8,6,2,7,4,1],[6,3,2],[0],[3,2,7,4],[6,3,2,0],[3,2],[3,2],[3],[3],[]] s_14A_38 = some [] := by rfl
private lemma n_14A_38 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[4,5,0],[11,10,0],[12,0],[7,1,0],[6,1],[5],[9,8,4],[7],[7],[2],[2],[3]] [[7,5],[3,2],[9,8,6,3,7,4,1],[11,10,9,8,6,2,7,4,1],[6,3,2],[0],[3,2,7,4],[6,3,2,0],[3,2],[3,2],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_38

private lemma n_14A_39 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[4,5,0],[11,10,0],[0],[7,1,0],[6,1],[5],[9,8,4],[7],[7],[2],[2]] [[7,5],[3,2],[9,8,6,3,7,4,1],[2,7,4,1],[6,3,2],[0],[2,7,4],[6,3,2,0],[2],[2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [6,8,9,10,11]) rfl (
    StepProof.sub (fun hs' => n_14A_35 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_36 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_37 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14A_38 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14A_40 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[4,5,0],[10,0],[0],[7,1,0],[6,1],[5],[9,8,4],[7],[7],[2]] [[7,5],[3,2],[9,8,6,3,7,4,1],[2,7,4,1],[6,3,2],[0],[2,7,4],[6,3,2,0],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14A_39 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14A_41 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[4,5,0],[0],[0],[7,1,0],[6,1],[5],[9,8,4],[7],[7]] [[7,5],[3,2],[7,4,1],[7,4,1],[6,3,2],[0],[7,4],[6,3,2,0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,6,8,9]) rfl (
    StepProof.sub (fun hs' => n_14A_31 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_32 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_33 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_34 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14A_40 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private lemma n_14A_42 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[4,5,0],[0],[0],[7,1,0],[6,1],[5],[8,4],[7]] [[7,5],[3,2],[7,4,1],[7,4,1],[6,3,2],[0],[7,4],[6,3,2,0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14A_41 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14A_43 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[4,5,0],[0],[0],[7,1,0],[6,1],[5],[4]] [[5],[3,2],[4,1],[4,1],[6,3,2],[0],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,2,3,6]) rfl (
    StepProof.c4 4 1 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.sub (fun hs' => n_14A_30 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14A_42 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private lemma n_14A_44 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 7 [[4,3,2,1],[4,5,0],[0],[0],[1,0],[6,1],[5]] [[5],[3,2],[1],[1],[],[0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [2,3,6]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 5 rfl (
    StepProof.nil (fun _ _ hs' => n_14A_43 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    ))

private def s_14A_45 : List Nat := [
  2,0,3,0,2,3,0,2,0,0,0,2,4,0,0,2,0,0,3,4,7,0,2,3,0,2,3,2,8,0,3,2,1,3,0,1,5,6,7,1,3,0,2,7,9,
  4,8,9,0,7,2,1,7,6,5,1,0,4,1,7,6,1,0,3,8,1,7,6,1,0,3,8,10,1,4,9,7,6,5,1,0,4,9,1,4,9,7,2,3,8,
  1,4,9,7,2,3,8,0,4,9,2,8,0,3,2,1,3,0,2,7,10,4,1,3,0,1,5,6,7,8,9,1,4,10,7,6,5,1,1,4,0,1,5,6,7,
  1,4,10,7,2,3,8,1,4,10,7,2,3,8,9,11,0,7,2,1,7,6,1,0,2,3,1,7,6,5,1,0,4,1,7,6,5,1,0,4,11,8,0,3,2,
  2,8,0,9,4,1,3,0,1,6,7,11,1,3,0,1,6,7,11,2,8,1,3,0,1,6,7,11,1,3,0,1,6,7,11,1,3,0,1,6,7,11,1,3,0,
  1,6,7,11,8,0,2,3,0,2,0,0,2,0,1,2,3,0,1,5,6,8,3,0,2,0,2,7,0,3,2,0,3,0,1,6,1,0,3,2,8,1,6,1,0,
  3,2,8,11,0,7,3,2,4,1,11,7,3,0,2,8,1,11,7,3,0,2,8,11,1,7,6,1,0,3,2,1,7,6,1,0,2,8,1,7,6,1,0,2,8,
  1,7,6,5,1,0,4,12,1,4,11,7,6,5,1,0,4,11,1,4,11,7,3,0,2,1,4,11,7,3,2,8,1,4,11,7,3,2,8,0,4,11,1,7,6,
  1,0,3,2,1,7,6,1,0,2,8,1,7,6,1,0,2,8,11,4,2,4,0,9,8,1,0,1,5,6,7,11,1,0,1,5,6,7,11,2,4,1,0,1,5,
  6,7,11,1,0,1,5,6,7,11,1,0,1,5,6,7,11,1,0,1,5,6,7,11,0,2,8,0,2,8,7,0,6,1,2,4,1,7,6,1,0,2,8,1,7,
  6,1,0,2,8,0,0,3,7,1,6,1,0,3,2,8,1,6,1,0,3,2,8,1,6,5,1,0,2,3,2,12,0,7,4,1,4,7,6,1,0,2,1,7,4,
  0,3,2,8,1,7,4,0,3,2,8,1,4,7,6,1,0,3,13,0,12,4,0,12,4,1,12,7,4,0,3,2,1,12,4,0,3,2,8,1,12,4,0,3,2,
  8,1,12,7,4,0,2,3,13,0,7,4,1,7,6,1,0,3,2,1,7,4,0,3,2,8,1,7,4,0,3,2,8,1,7,6,1,0,2,3,0,7,4,1,6,
  1,0,3,2,8,1,6,1,0,3,2,8,1,6,5,1,0,2,3,7,11,0,3,2,0,3,0,0,3,2,2,11,0,9,8,1,3,0,1,5,6,7,1,3,0,
  1,5,6,7,2,11,1,3,0,1,5,6,7,1,3,0,1,5,6,7,1,3,0,1,5,6,7,1,3,0,1,5,6,7]
private theorem hc_14A_45 : checkStream 14 300 8 [[4,3,2,1],[6,5,0],[3,0],[2,0],[0],[6,1],[7,1,5],[6]] [[6,5],[4,3,2],[6,1],[6,1],[6,1],[0],[4,3,2,0],[]] s_14A_45 = some [] := by rfl
private lemma n_14A_45 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[6,5,0],[3,0],[2,0],[0],[6,1],[7,1,5],[6]] [[6,5],[4,3,2],[6,1],[6,1],[6,1],[0],[4,3,2,0],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_45

private def s_14A_46 : List Nat := [
  2,2,3,0,0,2,0,0,2,3,4,0,0,2,0,0,3,0,0,3,7,0,2,4,2,8,0,7,2,1,7,6,5,1,0,3,1,7,6,1,0,2,4,9,1,
  3,8,7,6,5,1,0,3,8,1,3,8,7,2,0,4,0,3,8,9,10,0,4,2,0,4,2,1,4,0,1,6,7,8,1,4,2,7,8,3,9,1,4,2,7,
  8,3,9,2,8,1,3,9,7,6,5,1,1,3,0,1,5,6,7,1,3,9,7,2,0,4,8,9,0,7,2,1,7,6,1,0,2,4,0,3,8,0,3,8,10,
  0,4,2,0,4,2,1,4,2,7,9,3,8,1,4,2,7,9,3,8,1,4,0,1,6,7,9,0,2,4,11,0,7,2,1,7,6,5,1,0,3,1,7,6,5,
  1,0,3,1,7,6,1,0,2,4,11,10,0,4,2,2,10,0,8,3,1,4,0,1,6,7,11,1,4,0,1,6,7,11,2,10,1,4,0,1,6,7,11,1,4,
  0,1,6,7,11,1,4,0,1,6,7,11,1,4,0,1,6,7,11,8,0,2,4,0,2,0,0,2,0,1,2,4,0,1,5,6,8,4,0,2,0,2,7,0,4,
  2,0,4,0,1,6,1,0,4,2,8,1,6,1,0,4,2,8,11,0,7,4,2,3,1,11,7,4,0,2,8,1,11,7,4,0,2,8,11,1,7,6,1,0,4,
  2,1,7,6,1,0,2,8,1,7,6,1,0,2,8,1,7,6,5,1,0,3,12,1,3,11,7,6,5,1,0,3,11,1,3,11,7,4,0,2,1,3,11,7,4,
  2,8,1,3,11,7,4,2,8,0,3,11,1,7,6,1,0,4,2,1,7,6,1,0,2,8,1,7,6,1,0,2,8,11,3,2,3,0,9,8,1,0,1,5,6,
  7,11,1,0,1,5,6,7,11,2,3,1,0,1,5,6,7,11,1,0,1,5,6,7,11,1,0,1,5,6,7,11,1,0,1,5,6,7,11,0,2,8,0,2,8,
  7,0,6,1,2,3,1,7,6,1,0,2,8,1,7,6,1,0,2,8,0,0,4,7,1,6,1,0,4,2,8,1,6,1,0,4,2,8,1,6,5,1,0,2,4,
  2,12,0,7,3,1,3,7,6,1,0,2,1,7,3,0,4,2,8,1,7,3,0,4,2,8,1,3,7,6,1,0,4,13,0,12,3,0,12,3,1,12,7,3,0,
  4,2,1,12,3,0,4,2,8,1,12,3,0,4,2,8,1,12,7,3,0,2,4,13,0,7,3,1,7,6,1,0,4,2,1,7,3,0,4,2,8,1,7,3,0,
  4,2,8,1,7,6,1,0,2,4,0,7,3,1,6,1,0,4,2,8,1,6,1,0,4,2,8,1,6,5,1,0,2,4,7,11,0,4,2,0,4,0,0,4,2,
  2,11,0,9,8,1,4,0,1,5,6,7,1,4,0,1,5,6,7,2,11,1,4,0,1,5,6,7,1,4,0,1,5,6,7,1,4,0,1,5,6,7,1,4,0,
  1,5,6,7]
private theorem hc_14A_46 : checkStream 14 300 8 [[4,3,2,1],[6,5,0],[4,0],[0],[2,0],[6,1],[7,1,5],[6]] [[6,5],[4,3,2],[3,6,1],[2,6,1],[6,1],[0],[4,3,2,0],[]] s_14A_46 = some [] := by rfl
private lemma n_14A_46 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[6,5,0],[4,0],[0],[2,0],[6,1],[7,1,5],[6]] [[6,5],[4,3,2],[3,6,1],[2,6,1],[6,1],[0],[4,3,2,0],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_46

private def s_14A_47 : List Nat := [
  2,3,2,3,0,0,2,0,0,2,4,0,0,2,0,0,2,0,0,3,9,0,3,4,1,3,4,0,1,5,6,1,3,0,1,6,7,2,0,3,4,9,7,0,6,
  1,2,8,0,7,2,1,2,7,6,1,0,4,1,7,2,0,4,3,9,1,7,2,0,4,3,9,13,0,8,2,0,8,2,1,8,7,2,0,4,3,1,8,7,2,
  0,3,4,1,8,2,0,4,3,9,1,8,2,0,4,3,9,1,6,5,1,0,3,4,1,6,1,0,4,3,9,1,6,1,0,4,3,9,13,0,7,2,0,7,2,
  1,7,6,1,0,4,3,1,7,6,1,0,3,4,1,7,2,0,4,3,9,1,7,2,0,4,3,9,0,0,2,0,0,2,3,4,0,0,2,0,0,2,0,0,3,
  0,0,3,4,8,2,8,0,0,2,0,0,3,0,0,3,0,0,4,0,0,4,7,0,2,8,2,9,0,7,2,1,7,6,5,1,0,3,1,7,6,5,1,0,4,
  1,7,6,5,1,0,4,1,7,6,1,0,2,8,2,9,1,3,10,7,6,5,1,1,3,0,1,5,6,7,1,3,10,7,2,0,4,1,3,10,7,2,0,4,1,
  3,10,7,2,0,8,2,11,0,7,2,1,7,6,5,1,0,3,1,7,6,5,1,0,3,1,7,6,5,1,0,4,1,7,6,1,0,2,8,2,11,1,4,12,7,
  6,5,1,1,4,12,7,2,0,3,1,4,12,7,2,0,3,1,4,0,1,5,6,7,1,4,12,7,2,0,8,0,2,8,2,8,1,2,7,6,1,0,3,1,2,
  7,6,1,0,3,1,2,7,6,1,0,4,1,2,7,6,1,0,4,13,0,8,2,0,8,2,1,8,7,6,1,0,3,1,8,7,6,1,0,3,1,8,7,6,1,
  0,4,1,8,7,6,1,0,4,1,2,7,6,1,0,3,1,2,7,6,1,0,3,1,2,7,6,1,0,4,1,2,7,6,1,0,4,8]
private theorem hc_14A_47 : checkStream 14 300 8 [[4,3,2,1],[6,5,0],[7,0],[0],[0],[6,1],[7,1,5],[2,6]] [[6,5],[4,3,2],[4,3,6,1],[2,6,1],[2,6,1],[0],[4,3,2,0],[]] s_14A_47 = some [] := by rfl
private lemma n_14A_47 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[6,5,0],[7,0],[0],[0],[6,1],[7,1,5],[2,6]] [[6,5],[4,3,2],[4,3,6,1],[2,6,1],[2,6,1],[0],[4,3,2,0],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_47

private def s_14A_48 : List Nat := [
  3,2,4,0,0,3,0,0,2,0,0,2,7,0,3,4,2,8,0,7,3,1,7,6,5,1,0,2,1,7,6,1,0,3,4,9,1,2,8,7,6,5,1,0,2,
  8,1,2,8,7,3,0,4,0,2,8,9,10,0,4,3,0,4,3,1,4,0,1,6,7,8,1,4,3,7,8,2,9,1,4,3,7,8,2,9,2,8,1,2,9,
  7,6,5,1,1,2,0,1,5,6,7,1,2,9,7,3,0,4,8,9,0,7,3,1,7,6,1,0,3,4,0,2,8,0,2,8,10,0,4,3,0,4,3,1,4,
  3,7,9,2,8,1,4,3,7,9,2,8,1,4,0,1,6,7,9,0,3,4,11,0,7,3,1,7,6,5,1,0,2,1,7,6,5,1,0,2,1,7,6,1,0,
  3,4,11,10,0,4,3,2,10,0,8,2,1,4,0,1,6,7,11,1,4,0,1,6,7,11,2,10,1,4,0,1,6,7,11,1,4,0,1,6,7,11,1,4,0,
  1,6,7,11,1,4,0,1,6,7,11,0,0,2,0,0,2,4,2,7,0,4,3,2,8,0,7,4,1,7,6,5,1,0,2,1,7,6,1,0,4,3,9,1,2,
  8,7,6,5,1,0,2,8,1,2,8,7,4,0,3,0,2,8,9,10,0,3,4,0,3,4,1,3,0,1,6,7,8,1,3,4,7,8,2,9,1,3,4,7,8,
  2,9,2,8,1,2,9,7,6,5,1,1,2,0,1,5,6,7,1,2,9,7,4,0,3,8,9,0,7,4,1,7,6,1,0,4,3,0,2,8,0,2,8,10,0,
  3,4,0,3,4,1,3,4,7,9,2,8,1,3,4,7,9,2,8,1,3,0,1,6,7,9,0,4,3,11,0,7,4,1,7,6,5,1,0,2,1,7,6,5,1,
  0,2,1,7,6,1,0,4,3,11,10,0,3,4,2,10,0,8,2,1,3,0,1,6,7,11,1,3,0,1,6,7,11,2,10,1,3,0,1,6,7,11,1,3,0,
  1,6,7,11,1,3,0,1,6,7,11,1,3,0,1,6,7,11,0,0,2,0,0,2,0,0,3,7,0,6,1,2,7,0,8,2,1,6,5,1,0,4,3,1,6,
  5,1,0,3,4,8,2,12,0,7,8,1,7,6,1,0,8,2,1,7,6,1,0,4,3,1,7,6,1,0,3,4,12,1,7,6,5,1,0,2,1,7,6,1,0,
  4,3,1,7,6,1,0,3,4,1,2,0,1,5,6,7,13,0,8,2,1,8,2,0,1,5,6,0,8,2,1,8,7,6,1,0,3,1,8,7,6,1,0,4,0,
  8,7,2,7,1,6,5,1,0,4,3,1,6,5,1,0,3,4,9,2,12,0,7,9,1,7,6,1,0,9,2,1,7,6,1,0,4,3,1,7,6,1,0,3,4,
  12,1,7,6,5,1,0,2,1,7,6,1,0,4,3,1,7,6,1,0,3,4,1,2,0,1,5,6,7,13,0,9,2,1,9,2,0,1,5,6,0,9,2,1,9,
  7,6,1,0,3,1,9,7,6,1,0,4,0,9,7,1,6,5,1,0,4,3,1,6,5,1,0,3,4,7,10,0,3,4,2,10,0,8,2,0,3,4,1,3,0,
  1,5,6,7,1,3,0,1,5,6,7,2,10,0,3,4,1,3,0,1,5,6,7,1,3,0,1,5,6,7,0,3,4,1,3,0,1,5,6,7,1,3,0,1,5,
  6,7]
private theorem hc_14A_48 : checkStream 14 300 10 [[4,3,2,1],[6,5,0],[9,8,0],[4,0],[3,0],[6,1],[7,1,5],[6],[2],[2]] [[6,5],[4,3,2],[7,4,3,6,1],[2,6,1],[2,6,1],[0],[4,3,2,0],[2],[],[]] s_14A_48 = some [] := by rfl
private lemma n_14A_48 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[6,5,0],[9,8,0],[4,0],[3,0],[6,1],[7,1,5],[6],[2],[2]] [[6,5],[4,3,2],[7,4,3,6,1],[2,6,1],[2,6,1],[0],[4,3,2,0],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_48

private def s_14A_49 : List Nat := [
  3,0,0,2,0,0,2,4,0,0,3,0,0,2,0,0,2,0,0,3,4,10,2,10,0,0,3,0,0,2,0,0,2,0,0,4,0,0,4,7,0,3,10,2,8,
  0,7,3,1,7,6,5,1,0,2,1,7,6,5,1,0,4,1,7,6,5,1,0,4,1,7,6,1,0,3,10,2,8,1,2,9,7,6,5,1,1,2,0,1,5,
  6,7,1,2,9,7,3,0,4,1,2,9,7,3,0,4,1,2,9,7,3,0,10,2,11,0,7,3,1,7,6,5,1,0,2,1,7,6,5,1,0,2,1,7,6,
  5,1,0,4,1,7,6,1,0,3,10,2,11,1,4,12,7,6,5,1,1,4,12,7,3,0,2,1,4,12,7,3,0,2,1,4,0,1,5,6,7,1,4,12,7,
  3,0,10,0,3,10,2,10,1,3,7,6,1,0,2,1,3,7,6,1,0,2,1,3,7,6,1,0,4,1,3,7,6,1,0,4,13,0,10,3,0,10,3,1,10,
  7,6,1,0,2,1,10,7,6,1,0,2,1,10,7,6,1,0,4,1,10,7,6,1,0,4,1,3,7,6,1,0,2,1,3,7,6,1,0,2,1,3,7,6,1,
  0,4,1,3,7,6,1,0,4,10]
private theorem hc_14A_49 : checkStream 14 300 10 [[4,3,2,1],[6,5,0],[9,8,0],[7,0],[0],[6,1],[7,1,5],[3,6],[2],[2]] [[6,5],[4,3,2],[7,4,3,6,1],[4,2,6,1],[3,2,6,1],[0],[4,3,2,0],[2],[],[]] s_14A_49 = some [] := by rfl
private lemma n_14A_49 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[6,5,0],[9,8,0],[7,0],[0],[6,1],[7,1,5],[3,6],[2],[2]] [[6,5],[4,3,2],[7,4,3,6,1],[4,2,6,1],[3,2,6,1],[0],[4,3,2,0],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_49

private def s_14A_50 : List Nat := [
  3,4,2,4,0,0,2,0,0,2,0,0,3,0,0,3,12,2,12,0,0,4,0,0,2,0,0,2,0,0,3,0,0,3,7,0,4,12,2,8,0,7,4,1,7,
  6,5,1,0,2,1,7,6,5,1,0,3,1,7,6,5,1,0,3,1,7,6,1,0,4,12,2,8,1,2,9,7,6,5,1,1,2,0,1,5,6,7,1,2,9,
  7,4,0,3,1,2,9,7,4,0,3,1,2,9,7,4,0,12,2,10,0,7,4,1,7,6,5,1,0,2,1,7,6,5,1,0,2,1,7,6,5,1,0,3,1,
  7,6,1,0,4,12,2,10,1,3,11,7,6,5,1,1,3,11,7,4,0,2,1,3,11,7,4,0,2,1,3,0,1,5,6,7,1,3,11,7,4,0,12,0,4,
  12,2,12,1,4,7,6,1,0,2,1,4,7,6,1,0,2,1,4,7,6,1,0,3,1,4,7,6,1,0,3,13,0,12,4,0,12,4,1,12,7,6,1,0,2,
  1,12,7,6,1,0,2,1,12,7,6,1,0,3,1,12,7,6,1,0,3,1,4,7,6,1,0,2,1,4,7,6,1,0,2,1,4,7,6,1,0,3,1,4,7,
  6,1,0,3,12,0,0,2,0,0,2,0,0,3,0,0,3,4,7,0,6,1,2,8,2,7,0,8,2,2,10,0,7,8,1,7,6,1,0,8,2,1,7,6,5,
  1,0,3,1,7,6,5,1,0,4,1,7,6,5,1,0,4,2,10,1,3,11,7,6,5,1,1,3,11,7,8,0,2,1,3,0,1,5,6,7,1,3,11,7,8,
  0,4,1,3,11,7,8,0,4,2,12,0,7,8,1,7,6,1,0,8,2,1,7,6,5,1,0,3,1,7,6,5,1,0,3,1,7,6,5,1,0,4,2,12,1,
  4,13,7,6,5,1,1,4,13,7,8,0,2,1,4,13,7,8,0,3,1,4,13,7,8,0,3,1,4,0,1,5,6,7,1,7,6,5,1,0,2,1,7,6,5,
  1,0,3,1,7,6,5,1,0,3,1,7,6,5,1,0,4,1,7,6,5,1,0,4,2,9,2,7,2,10,0,7,9,1,7,6,1,0,9,2,1,7,6,5,1,
  0,3,1,7,6,5,1,0,4,1,7,6,5,1,0,4,2,10,1,3,11,7,6,5,1,1,3,11,7,9,0,2,1,3,0,1,5,6,7,1,3,11,7,9,0,
  4,1,3,11,7,9,0,4,2,12,0,7,9,1,7,6,1,0,9,2,1,7,6,5,1,0,3,1,7,6,5,1,0,3,1,7,6,5,1,0,4,2,12,1,4,
  13,7,6,5,1,1,4,13,7,9,0,2,1,4,13,7,9,0,3,1,4,13,7,9,0,3,1,4,0,1,5,6,7,1,7,6,5,1,0,2,1,7,6,5,1,
  0,3,1,7,6,5,1,0,3,1,7,6,5,1,0,4,1,7,6,5,1,0,4,2,10,2,7,0,10,3,2,12,0,7,10,1,7,6,5,1,0,2,1,7,6,
  5,1,0,2,1,7,6,1,0,10,3,1,7,6,5,1,0,4,2,12,1,4,13,7,6,5,1,1,4,13,7,10,0,2,1,4,13,7,10,0,2,1,4,13,7,
  10,0,3,1,4,0,1,5,6,7,1,7,6,5,1,0,2,1,7,6,5,1,0,2,1,7,6,5,1,0,3,1,7,6,5,1,0,4,1,7,6,5,1,0,4,
  2,11,2,7,2,12,0,7,11,1,7,6,5,1,0,2,1,7,6,5,1,0,2,1,7,6,1,0,11,3,1,7,6,5,1,0,4,2,12,1,4,13,7,6,5,
  1,1,4,13,7,11,0,2,1,4,13,7,11,0,2,1,4,13,7,11,0,3,1,4,0,1,5,6,7,1,7,6,5,1,0,2,1,7,6,5,1,0,2,1,7,
  6,5,1,0,3,1,7,6,5,1,0,4,1,7,6,5,1,0,4,2,7,0,12,4,2,7]
private theorem hc_14A_50 : checkStream 14 300 11 [[4,3,2,1],[6,5,0],[9,8,0],[10,0],[0],[6,1],[7,1,5],[6],[2],[2],[3]] [[6,5],[4,3,2],[7,4,3,6,1],[9,8,7,4,2,6,1],[3,2,6,1],[0],[4,3,2,0],[3,2],[3],[3],[]] s_14A_50 = some [] := by rfl
private lemma n_14A_50 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[6,5,0],[9,8,0],[10,0],[0],[6,1],[7,1,5],[6],[2],[2],[3]] [[6,5],[4,3,2],[7,4,3,6,1],[9,8,7,4,2,6,1],[3,2,6,1],[0],[4,3,2,0],[3,2],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_50

private lemma n_14A_51 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[6,5,0],[9,8,0],[0],[0],[6,1],[7,1,5],[6],[2],[2]] [[6,5],[4,3,2],[7,4,3,6,1],[2,6,1],[2,6,1],[0],[4,3,2,0],[2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,7,8,9]) rfl (
    StepProof.sub (fun hs' => n_14A_48 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_49 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14A_50 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private lemma n_14A_52 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[6,5,0],[8,0],[0],[0],[6,1],[7,1,5],[6],[2]] [[6,5],[4,3,2],[7,4,3,6,1],[2,6,1],[2,6,1],[0],[4,3,2,0],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14A_51 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14A_53 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[6,5,0],[0],[0],[0],[6,1],[7,1,5],[6]] [[6,5],[4,3,2],[6,1],[6,1],[6,1],[0],[4,3,2,0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,7]) rfl (
    StepProof.sub (fun hs' => n_14A_45 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_46 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_47 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14A_52 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    ))

private lemma n_14A_54 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 7 [[4,3,2,1],[6,5,0],[0],[0],[0],[6,1],[1,5]] [[5],[4,3,2],[1],[1],[1],[0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 6) (by omega) (by decide) (cs := [0,2,3,4]) rfl (
    StepProof.c4 5 1 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.nil (fun _ _ hs' => n_14A_53 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_14A_55 : List Nat := [
  8,9,0,8,7,1,8,6,5,1,7,0,1,8,6,5,1,7,0,1,8,6,5,1,7,0,2,9,10,1,9,8,6,5,1,7,1,9,6,5,1,7,0,1,9,
  6,5,1,7,0,1,9,6,5,1,7,0,0,9,6,10,2,2,2,0,3,0,1,0,1,5,6,9,10,1,0,1,5,6,9,10,3,0,2,0,1,0,1,5,6,
  9,10,1,0,1,5,6,9,10,0,0,2,2,2,1,0,1,5,6,9,10,1,0,1,5,6,9,10,3,0,0,2,1,0,1,5,6,9,10,1,0,1,5,6,9,
  10,0,0,2,1,0,1,5,6,9,10,1,0,1,5,6,9,10,2,9,10,1,9,8,6,5,1,7,1,9,8,6,5,1,0,1,9,8,6,5,1,0,1,9,8,
  6,5,1,0,0,9,8,2,10,0,8,9,11,1,9,8,6,5,1,7,1,9,8,6,5,1,0,1,9,8,6,5,1,0,1,9,8,6,5,1,0,0,9,8,0,
  9,10,0,9,10,11,2,10,11,1,9,8,6,5,1,7,1,9,8,6,5,1,0,1,9,8,6,5,1,0,1,9,8,6,5,1,0,0,9,8,0,10,9,0,9,
  10,12,1,10,9,8,6,5,1,1,10,9,8,7,1,0,1,10,9,8,7,1,0,1,10,9,8,7,1,0,1,10,9,8,7,1,5,0,10,9,0,10,11,0,10,
  11,10,11,1,9,8,6,5,1,7,1,9,8,6,5,1,0,1,9,8,6,5,1,0,1,9,8,6,5,1,0,0,9,8,2,11,0,9,10,0,9,10,0,9,10,
  0,9,10]
private theorem hc_14A_55 : checkStream 14 300 9 [[7,4,3,2,1],[7,5,0],[0],[0],[0],[6,1],[8,5],[8,0,1],[6,7]] [[8,5],[6,4,3,2],[8,7,1],[8,7,1],[8,7,1],[0],[7,1],[6,4,3,2],[4,3,2,0]] s_14A_55 = some [] := by rfl
private lemma n_14A_55 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[7,4,3,2,1],[7,5,0],[0],[0],[0],[6,1],[8,5],[8,0,1],[6,7]] [[8,5],[6,4,3,2],[8,7,1],[8,7,1],[8,7,1],[0],[7,1],[6,4,3,2],[4,3,2,0]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_55

private def s_14A_56 : List Nat := [
  2,0,3,0,2,3,0,2,0,0,0,2,1,2,6,5,1,7,8,1,2,6,5,1,7,8,6,0,2,3,0,2,0,1,2,3,0,1,7,8,1,2,3,0,1,
  7,8,0,2,3,11,0,3,2,0,3,0,1,3,2,6,5,1,7,1,3,2,0,1,7,8,1,3,2,0,1,7,8,1,3,0,7,1,5,6,11,2,9,0,2,
  3,0,2,0,0,2,0,1,2,3,0,7,1,5,1,2,3,0,1,7,8,3,0,2,0,1,2,9,8,7,1,5,2,10,0,3,2,0,3,0,1,3,2,0,7,
  1,5,0,8,9,11,0,9,2,1,9,8,10,3,2,0,1,9,2,0,7,1,5,1,9,2,3,0,1,7,1,9,2,0,7,8,10,11,0,2,9,6,0,5,1,
  2,4,1,6,5,1,0,7,8,1,6,5,1,0,2,9,0,0,3,10,0,8,7,1,8,9,2,0,1,5,0,8,9,1,8,7,1,0,2,3,1,8,7,1,5,
  6,4,1,5,1,0,2,9,8,1,5,1,0,3,2,9,1,5,1,7,0,2,3,6,2,10,0,2,3,0,2,0,0,2,0,1,2,3,0,7,1,5,1,2,3,
  0,1,7,8,3,0,2,0,1,2,10,8,7,1,5,2,9,0,3,2,0,3,0,1,3,2,0,7,1,5,0,8,10,11,0,10,2,1,10,8,9,3,2,0,1,
  10,2,0,7,1,5,1,10,2,3,0,1,7,1,10,2,0,7,8,9,11,0,2,10,6,0,5,1,2,4,1,6,5,1,0,7,8,1,6,5,1,0,2,10,0,
  0,3,9,0,8,7,1,8,10,2,0,1,5,0,8,10,1,8,7,1,0,2,3,1,8,7,1,5,6,4,1,5,1,0,2,10,8,1,5,1,0,3,2,10,1,
  5,1,7,0,2,3,6,11,0,2,3,0,2,0,0,2,0,1,2,3,0,7,1,5,2,11,1,2,3,0,1,7,8,1,2,3,0,1,7,8,6,0,5,1,1,
  5,1,7,8,11,2,2,4,0,0,2,1,6,5,1,0,7,8,1,6,5,1,0,7,8,1,6,5,1,0,2,11,12,0,11,2,0,11,2,1,11,2,0,7,1,
  5,1,11,2,3,0,1,7,0,11,8,0,11,8,1,11,8,7,1,0,4,1,5,1,0,2,11,8,1,5,1,0,2,11,8,1,5,1,0,3,2,11,6,1,2,
  3,0,1,7,8,1,2,3,0,1,7,8,11,12,0,11,2,0,11,2,2,4,0,0,2,1,12,11,2,0,1,5,1,12,11,2,0,7,8,1,12,11,2,0,7,
  8,0,12,11,1,11,2,0,7,1,5,1,11,2,3,0,1,7,1,11,2,0,1,7,8,1,11,2,0,1,7,8,2,12]
private theorem hc_14A_56 : checkStream 14 300 11 [[7,4,3,2,1],[7,5,0],[3,0],[2,0],[0],[6,1],[5],[8,0,1],[10,9,7],[8],[8]] [[8,5],[6,4,3,2],[8,7,1],[8,7,1],[8,7,1],[0],[8,7,1],[6,4,3,2],[6,4,3,2,0],[],[]] s_14A_56 = some [] := by rfl
private lemma n_14A_56 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[7,4,3,2,1],[7,5,0],[3,0],[2,0],[0],[6,1],[5],[8,0,1],[10,9,7],[8],[8]] [[8,5],[6,4,3,2],[8,7,1],[8,7,1],[8,7,1],[0],[8,7,1],[6,4,3,2],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_56

private def s_14A_57 : List Nat := [
  2,2,4,0,2,0,0,0,2,1,2,6,5,1,7,8,1,2,6,5,1,7,8,6,0,2,4,0,2,0,1,2,4,0,1,7,8,1,2,4,0,1,7,8,0,
  2,4,11,0,4,2,0,4,0,1,4,2,6,5,1,7,1,4,2,0,1,7,8,1,4,2,0,1,7,8,1,4,0,7,1,5,6,11,2,9,0,2,4,0,2,
  0,0,2,0,1,2,4,0,7,1,5,1,2,4,0,1,7,8,4,0,2,0,1,2,9,8,7,1,5,2,10,0,4,2,0,4,0,1,4,2,0,7,1,5,0,
  8,9,11,0,9,2,1,9,8,10,4,2,0,1,9,2,0,7,1,5,1,9,2,4,0,1,7,1,9,2,0,7,8,10,11,0,2,9,6,0,5,1,2,3,1,
  6,5,1,0,7,8,1,6,5,1,0,2,9,0,0,4,10,0,8,7,1,8,9,2,0,1,5,0,8,9,1,8,7,1,0,2,4,1,8,7,1,5,6,3,1,
  5,1,0,2,9,8,1,5,1,0,4,2,9,1,5,1,7,0,2,4,6,2,10,0,2,4,0,2,0,0,2,0,1,2,4,0,7,1,5,1,2,4,0,1,7,
  8,4,0,2,0,1,2,10,8,7,1,5,2,9,0,4,2,0,4,0,1,4,2,0,7,1,5,0,8,10,11,0,10,2,1,10,8,9,4,2,0,1,10,2,0,
  7,1,5,1,10,2,4,0,1,7,1,10,2,0,7,8,9,11,0,2,10,6,0,5,1,2,3,1,6,5,1,0,7,8,1,6,5,1,0,2,10,0,0,4,9,
  0,8,7,1,8,10,2,0,1,5,0,8,10,1,8,7,1,0,2,4,1,8,7,1,5,6,3,1,5,1,0,2,10,8,1,5,1,0,4,2,10,1,5,1,7,
  0,2,4,6,11,0,2,4,0,2,0,0,2,0,1,2,4,0,7,1,5,2,11,1,2,4,0,1,7,8,1,2,4,0,1,7,8,6,0,5,1,2,3,0,0,
  2,1,6,5,1,0,7,8,1,6,5,1,0,7,8,1,6,5,1,0,2,11,12,0,11,2,0,11,2,1,11,2,0,7,1,5,1,11,2,4,0,1,7,0,11,
  8,0,11,8,1,11,8,7,1,0,3,1,5,1,7,8,11,2,1,5,1,0,2,11,8,1,5,1,0,2,11,8,1,5,1,0,4,2,11,6,1,2,4,0,1,
  7,8,1,2,4,0,1,7,8,11,12,0,11,2,2,3,0,0,2,1,12,11,2,0,1,5,1,12,11,2,0,7,8,1,12,11,2,0,7,8,0,12,11,0,11,
  2,1,11,2,0,7,1,5,1,11,2,4,0,1,7,1,11,2,0,1,7,8,1,11,2,0,1,7,8,2,12]
private theorem hc_14A_57 : checkStream 14 300 11 [[7,4,3,2,1],[7,5,0],[4,0],[0],[2,0],[6,1],[5],[8,0,1],[10,9,7],[8],[8]] [[8,5],[6,4,3,2],[3,8,7,1],[2,8,7,1],[8,7,1],[0],[8,7,1],[6,4,3,2],[6,4,3,2,0],[],[]] s_14A_57 = some [] := by rfl
private lemma n_14A_57 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[7,4,3,2,1],[7,5,0],[4,0],[0],[2,0],[6,1],[5],[8,0,1],[10,9,7],[8],[8]] [[8,5],[6,4,3,2],[3,8,7,1],[2,8,7,1],[8,7,1],[0],[8,7,1],[6,4,3,2],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_57

private def s_14A_58 : List Nat := [
  2,1,6,5,1,0,7,8,1,6,5,1,0,7,8,11,2,6,0,2,11,0,2,0,0,2,0,1,2,11,0,1,7,8,1,2,11,0,1,7,8,0,2,0,11,
  0,2,0,0,2,0,0,0,7,1,2,6,5,1,7,8,1,2,6,5,1,7,8,0,2,6,13,0,11,2,0,11,0,0,11,0,1,11,2,6,5,1,7,1,11,
  2,0,1,7,8,1,11,2,0,1,7,8,1,11,0,7,1,5,6,0,2,0,0,2,0,2,11,1,2,6,5,1,0,7,1,2,6,5,1,7,8,1,2,6,5,
  1,7,8,12,0,11,2,1,11,2,6,5,1,0,1,11,2,6,5,1,0,1,11,2,6,5,1,7,1,11,2,0,1,7,8,1,11,2,0,1,7,8,12,1,2,
  6,5,1,0,7,1,2,6,5,1,7,8,1,2,6,5,1,7,8,11,12,0,11,2,1,11,2,6,5,1,0,1,11,2,6,5,1,0,0,11,2,1,11,2,6,
  5,1,7,1,11,2,0,1,7,8,1,11,2,0,1,7,8,2,12]
private theorem hc_14A_58 : checkStream 14 300 11 [[7,4,3,2,1],[7,5,0],[6,0],[0],[0],[6,1],[2,5],[8,0,1],[10,9,7],[8],[8]] [[8,5],[6,4,3,2],[4,3,8,7,1],[2,8,7,1],[2,8,7,1],[0],[8,7,1],[6,4,3,2],[6,4,3,2,0],[],[]] s_14A_58 = some [] := by rfl
private lemma n_14A_58 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[7,4,3,2,1],[7,5,0],[6,0],[0],[0],[6,1],[2,5],[8,0,1],[10,9,7],[8],[8]] [[8,5],[6,4,3,2],[4,3,8,7,1],[2,8,7,1],[2,8,7,1],[0],[8,7,1],[6,4,3,2],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_58

private def s_14A_59 : List Nat := [
  2,0,9,8,3,2,3,2,4,0,0,3,0,0,2,1,3,6,5,1,7,8,0,0,2,6,0,3,4,1,3,4,0,1,7,8,1,3,4,0,1,7,8,1,3,
  0,7,8,9,2,0,3,4,12,0,4,3,1,4,3,6,5,1,7,1,4,3,0,1,7,8,1,4,3,0,1,7,8,1,4,0,7,8,9,2,1,4,0,7,1,
  5,6,0,0,2,2,4,1,3,10,8,7,1,5,0,0,2,0,0,3,0,0,2,6,0,5,1,1,5,1,0,3,10,8,1,5,1,0,2,9,8,1,5,1,7,
  8,9,2,1,5,1,7,0,3,4,6,0,0,2,12,0,3,4,0,3,0,1,3,4,0,7,1,5,2,6,0,5,1,1,5,1,7,8,12,3,1,5,1,0,3,
  12,8,1,5,1,0,2,9,8,1,5,1,7,8,9,2,6,1,3,4,0,1,7,8,1,3,4,0,1,7,8,1,3,0,7,8,9,2,12,2,3,0,0,2,1,
  6,5,1,0,7,8,0,0,2,4,0,0,3,0,0,2,2,4,0,0,2,0,0,3,6,0,5,1,1,5,1,0,4,10,8,1,5,1,0,2,9,8,1,3,0,
  7,8,9,2,2,12,0,6,3,1,3,6,5,1,0,7,1,3,6,5,1,0,2,1,3,6,5,1,0,4,1,3,0,7,8,9,2,1,3,0,7,8,10,4,1,
  3,0,7,8,10,4,0,0,2,0,0,3,4,0,0,2,2,3,0,0,2,4,2,4,0,0,2,0,0,3,0,0,2,0,0,3,6,0,5,1,1,5,1,0,3,
  10,8,1,5,1,0,2,9,8,1,4,0,7,8,9,2,1,4,0,7,8,10,3,2,13,0,6,4,1,4,6,5,1,0,7,1,4,6,5,1,0,2,1,4,6,
  5,1,0,3,1,4,0,7,8,9,2,1,4,0,7,8,10,3,0,0,2,0,0,3,0,0,2,0,0,3,4,0,0,2,3,4,2,4,0,0,2,1,6,5,1,
  0,7,8,0,0,2,0,0,3,0,0,3,0,0,2,2,4,0,0,2,0,0,3,0,0,3,0,0,2,0,0,3,0,0,3]
private theorem hc_14A_59 : checkStream 14 300 11 [[7,4,3,2,1],[7,5,0],[9,0],[0],[0],[6,1],[5],[8,0,1],[10,9,7],[2,8],[8]] [[8,5],[6,4,3,2],[6,4,3,8,7,1],[2,8,7,1],[2,8,7,1],[0],[2,8,7,1],[6,4,3,2],[6,4,3,2,0],[],[]] s_14A_59 = some [] := by rfl
private lemma n_14A_59 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[7,4,3,2,1],[7,5,0],[9,0],[0],[0],[6,1],[5],[8,0,1],[10,9,7],[2,8],[8]] [[8,5],[6,4,3,2],[6,4,3,8,7,1],[2,8,7,1],[2,8,7,1],[0],[2,8,7,1],[6,4,3,2],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_59

private def s_14A_60 : List Nat := [
  2,3,2,3,2,4,0,0,3,1,3,6,5,1,7,8,0,0,2,0,0,2,6,0,3,4,1,3,4,0,1,7,8,1,3,4,0,1,7,8,1,3,0,7,8,
  10,2,0,3,4,12,0,4,3,1,4,3,6,5,1,7,1,4,3,0,1,7,8,1,4,3,0,1,7,8,1,4,0,7,8,10,2,1,4,0,7,1,5,6,2,
  4,1,3,9,8,7,1,5,0,0,3,0,0,2,0,0,2,6,0,5,1,1,5,1,0,2,10,8,1,5,1,0,3,9,8,1,5,1,7,8,10,2,1,5,1,
  7,0,3,4,6,0,0,2,0,0,2,12,0,3,4,0,3,0,1,3,4,0,7,1,5,2,6,0,5,1,1,5,1,7,8,12,3,1,5,1,0,2,10,8,1,
  5,1,0,3,12,8,1,5,1,7,8,10,2,6,1,3,4,0,1,7,8,1,3,4,0,1,7,8,1,3,0,7,8,10,2,12,2,3,1,6,5,1,0,7,8,
  0,0,2,0,0,2,4,0,0,3,2,4,0,0,2,0,0,2,0,0,3,6,0,5,1,1,5,1,0,2,10,8,1,5,1,0,4,9,8,1,3,0,7,8,10,
  2,2,12,0,6,3,1,3,6,5,1,0,7,1,3,6,5,1,0,4,1,3,6,5,1,0,2,1,3,0,7,8,10,2,1,3,0,7,8,9,4,1,3,0,7,
  8,9,4,0,0,2,0,0,2,0,0,3,4,2,3,0,0,2,0,0,2,4,2,4,0,0,3,0,0,2,0,0,2,0,0,3,6,0,5,1,1,5,1,0,2,
  10,8,1,5,1,0,3,9,8,1,4,0,7,8,10,2,1,4,0,7,8,9,3,2,13,0,6,4,1,4,6,5,1,0,7,1,4,6,5,1,0,3,1,4,6,
  5,1,0,2,1,4,0,7,8,10,2,1,4,0,7,8,9,3,0,0,3,0,0,2,0,0,2,0,0,3,4,0,0,2,0,0,2,3,4,2,4,1,6,5,1,
  0,7,8,0,0,2,0,0,2,0,0,3,0,0,3,2,4,0,0,2,0,0,2,0,0,3,0,0,3,0,0,2,0,0,2,0,0,3,0,0,3]
private theorem hc_14A_60 : checkStream 14 300 11 [[7,4,3,2,1],[7,5,0],[10,0],[0],[0],[6,1],[5],[8,0,1],[10,9,7],[8],[2,8]] [[8,5],[6,4,3,2],[9,6,4,3,8,7,1],[2,8,7,1],[2,8,7,1],[0],[2,8,7,1],[6,4,3,2],[6,4,3,2,0],[2],[]] s_14A_60 = some [] := by rfl
private lemma n_14A_60 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[7,4,3,2,1],[7,5,0],[10,0],[0],[0],[6,1],[5],[8,0,1],[10,9,7],[8],[2,8]] [[8,5],[6,4,3,2],[9,6,4,3,8,7,1],[2,8,7,1],[2,8,7,1],[0],[2,8,7,1],[6,4,3,2],[6,4,3,2,0],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_60

private def s_14A_61 : List Nat := [
  2,3,2,3,2,4,0,0,3,1,3,6,5,1,7,8,1,3,6,5,1,7,8,0,0,2,0,0,2,6,0,3,4,1,3,4,0,1,7,8,1,3,4,0,1,
  7,8,2,11,0,6,3,1,6,3,4,0,1,7,1,6,3,0,1,7,8,1,6,3,0,1,7,8,1,6,5,1,7,0,2,1,6,5,1,0,3,4,2,12,0,
  6,3,1,6,3,4,0,1,7,1,6,3,0,1,7,8,1,6,3,0,1,7,8,1,6,5,1,7,0,2,1,6,5,1,0,3,4,0,3,4,2,4,1,3,9,
  8,7,1,5,0,0,3,2,9,0,3,4,1,3,4,0,7,1,5,0,3,4,1,8,10,4,3,0,2,1,8,10,4,3,0,2,10,0,4,3,1,4,3,0,7,
  1,5,1,8,9,3,4,0,2,1,8,9,3,4,0,2,0,8,9,0,0,2,0,0,2,10,0,8,7,1,8,9,3,0,1,5,1,8,7,1,0,4,3,1,8,
  9,3,4,0,2,1,8,9,3,4,0,2,1,8,7,1,0,3,4,2,4,1,3,10,8,7,1,5,2,9,0,4,3,1,4,3,0,7,1,5,0,4,3,1,8,
  10,3,4,0,2,1,8,10,3,4,0,2,10,0,3,4,1,3,4,0,7,1,5,1,8,9,4,3,0,2,1,8,9,4,3,0,2,0,8,9,0,0,3,0,0,
  2,0,0,2,9,0,8,7,1,8,10,3,0,1,5,1,8,7,1,0,4,3,1,8,10,3,4,0,2,1,8,10,3,4,0,2,1,8,7,1,0,3,4,0,0,
  2,0,0,2,4,2,6,0,4,3,1,4,3,0,1,7,8,1,4,3,0,1,7,8,2,11,0,6,4,1,6,4,3,0,1,7,1,6,4,0,1,7,8,1,6,
  4,0,1,7,8,1,6,5,1,7,0,2,1,6,5,1,0,4,3,2,12,0,6,4,1,6,4,3,0,1,7,1,6,4,0,1,7,8,1,6,4,0,1,7,8,
  1,6,5,1,7,0,2,1,6,5,1,0,4,3,0,4,3,2,10,0,8,7,1,8,9,4,0,1,5,1,8,7,1,0,3,4,1,8,9,4,3,0,2,1,8,
  9,4,3,0,2,1,8,7,1,0,4,3,2,9,0,8,7,1,8,10,4,0,1,5,1,8,7,1,0,3,4,1,8,10,4,3,0,2,1,8,10,4,3,0,2,
  1,8,7,1,0,4,3,0,0,2,0,0,2,0,0,3,2,3,1,6,5,1,0,7,8,1,6,5,1,0,7,8,0,0,2,0,0,2,4,0,0,3,2,4,0,
  9,8,0,0,2,0,0,2,0,0,3,2,4,0,0,2,0,0,2,0,0,3,0,0,2,0,0,2,0,0,3,2,3,0,9,8,0,0,2,0,0,2,4,2,4,
  0,0,3,1,6,5,1,0,7,8,0,0,2,0,0,2,0,0,3,0,0,3,2,4,0,0,2,0,0,2,0,0,3,0,0,2,0,0,2,0,0,3,2,3,0,
  0,2,0,0,2,4,2,4,1,6,5,1,0,7,8,0,0,3,0,0,2,0,0,2,0,0,3,2,4,0,0,3,0,0,2,0,0,2,0,0,3,0,0,3,0,
  0,2,0,0,2,0,0,3,0,0,2,0,0,2,3]
private theorem hc_14A_61 : checkStream 14 300 12 [[7,4,3,2,1],[7,5,0],[11,0],[0],[0],[6,1],[5],[8,0,1],[10,9,7],[8],[8],[2]] [[8,5],[6,4,3,2],[10,9,6,4,3,8,7,1],[2,8,7,1],[2,8,7,1],[0],[2,8,7,1],[6,4,3,2],[6,4,3,2,0],[2],[2],[]] s_14A_61 = some [] := by rfl
private lemma n_14A_61 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[7,4,3,2,1],[7,5,0],[11,0],[0],[0],[6,1],[5],[8,0,1],[10,9,7],[8],[8],[2]] [[8,5],[6,4,3,2],[10,9,6,4,3,8,7,1],[2,8,7,1],[2,8,7,1],[0],[2,8,7,1],[6,4,3,2],[6,4,3,2,0],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_61

private lemma n_14A_62 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[7,4,3,2,1],[7,5,0],[0],[0],[0],[6,1],[5],[8,0,1],[10,9,7],[8],[8]] [[8,5],[6,4,3,2],[8,7,1],[8,7,1],[8,7,1],[0],[8,7,1],[6,4,3,2],[6,4,3,2,0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,6,9,10]) rfl (
    StepProof.sub (fun hs' => n_14A_56 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_57 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_58 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_59 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_60 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14A_61 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14A_63 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[7,4,3,2,1],[7,5,0],[0],[0],[0],[6,1],[5],[8,0,1],[9,7],[8]] [[8,5],[6,4,3,2],[8,7,1],[8,7,1],[8,7,1],[0],[8,7,1],[6,4,3,2],[6,4,3,2,0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14A_62 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14A_64 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[7,4,3,2,1],[7,5,0],[0],[0],[0],[6,1],[5],[8,0,1],[7]] [[5],[6,4,3,2],[7,1],[7,1],[7,1],[0],[7,1],[6,4,3,2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,2,3,4,6]) rfl (
    StepProof.c4 7 1 rfl (
    StepProof.c4 7 0 rfl (
    StepProof.c4 7 0 rfl (
    StepProof.c4 7 0 rfl (
    StepProof.sub (fun hs' => n_14A_55 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14A_63 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14A_65 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[7,4,3,2,1],[7,5,0],[0],[0],[0],[6,1],[5],[0,1]] [[5],[6,4,3,2],[1],[1],[1],[0],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [2,3,4,6]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 5 rfl (
    StepProof.nil (fun _ _ hs' => n_14A_64 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_14A_66 : List Nat := [
  3,0,2,0,0,0,2,1,0,2,6,5,1,7,1,0,2,6,5,1,7,4,0,0,2,1,0,2,6,5,1,7,1,0,2,6,5,1,7,0,0,3,4,10,0,
  3,2,0,3,2,1,3,0,2,6,5,1,1,3,2,6,5,1,7,1,3,2,6,5,1,7,2,10,0,11,4,6,0,2,3,2,8,0,6,2,1,6,2,3,0,
  1,7,1,6,5,1,0,3,10,1,6,2,3,10,11,4,1,6,2,0,4,11,10,2,8,0,7,1,1,7,1,0,3,2,6,1,7,1,0,2,3,10,1,7,9,
  6,2,0,4,1,7,1,0,2,3,10,1,5,1,0,2,3,10,1,2,0,3,10,11,4,1,2,3,0,4,11,10,2,10,6,0,2,3,2,8,0,6,2,1,6,
  2,3,0,1,7,1,6,2,3,10,12,4,1,6,5,1,0,3,10,1,6,2,0,4,12,10,2,8,0,7,1,1,7,1,0,3,2,6,1,7,9,6,2,0,4,
  1,7,1,0,2,3,10,1,7,1,0,2,3,10,1,2,0,3,10,12,4,1,5,1,0,2,3,10,1,2,3,0,4,12,10,10]
private theorem hc_14A_66 : checkStream 14 300 10 [[4,3,2,1],[7,5,0],[6,3,0],[2,0],[0],[6,1],[2,5],[9,8,1],[7],[7]] [[7,5],[6,4,3,2],[4,7,1],[7,1],[2,7,1],[0],[7,1],[6,4,3,2,0],[],[]] s_14A_66 = some [] := by rfl
private lemma n_14A_66 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,5,0],[6,3,0],[2,0],[0],[6,1],[2,5],[9,8,1],[7],[7]] [[7,5],[6,4,3,2],[4,7,1],[7,1],[2,7,1],[0],[7,1],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_66

private def s_14A_67 : List Nat := [
  3,0,2,0,1,0,2,8,7,1,5,0,0,2,2,4,1,0,2,8,7,1,5,0,0,2,0,0,3,4,8,0,2,3,1,2,3,9,7,1,5,0,2,3,1,
  7,9,3,2,0,4,1,7,9,3,2,0,4,9,0,3,2,1,3,2,8,7,1,5,1,7,8,2,3,0,4,1,7,8,2,3,0,4,0,7,8,12,0,8,2,
  1,8,2,3,0,1,5,2,12,1,7,8,2,3,0,4,1,7,8,2,3,0,4,0,7,9,1,8,7,9,3,0,4,1,8,7,9,3,0,4,1,8,2,0,1,
  7,9,4,1,0,2,8,7,1,5,0,0,2,2,4,0,0,3,6,0,5,1,1,5,1,0,4,9,7,1,5,1,0,2,8,7,1,5,1,7,8,2,3,2,6,
  8,0,2,3,1,7,1,5,6,11,4,0,2,3,1,2,0,1,7,9,4,1,2,3,0,1,5,6,11,1,4,9,7,8,2,3,0,4,9,1,4,0,3,2,8,
  7,1,4,9,7,1,0,3,1,4,9,7,1,5,6,1,6,5,1,0,2,8,6,11,1,4,9,7,8,2,3,0,4,9,1,4,9,7,1,0,2,1,4,0,3,
  2,8,7,1,4,9,7,1,0,3,1,4,9,7,1,5,6,1,4,9,7,1,5,6,0,0,3,4,9,0,7,1,1,7,8,2,0,1,5,2,9,1,8,7,1,
  0,2,3,1,7,8,2,3,0,4,1,7,8,2,3,0,4,13,2,13,1,0,2,8,7,1,5,0,0,1,0,0,2,0,0,3,0,0,4,0,0,4,1,9,8,
  2,0,1,5,0,9,8,0,9,7,1,9,7,1,0,2,3,1,9,7,8,2,0,4,1,9,7,8,2,0,4,2,9,1,7,8,2,3,0,4,1,7,8,2,3,
  0,4,8,0,2,3,2,10,0,3,2,1,3,2,0,1,7,8,1,3,0,1,5,6,8,0,3,2,1,9,7,8,2,0,4,1,9,7,8,2,0,4,1,3,0,
  2,8,7,9,0,2,3,1,7,9,10,3,0,4,1,7,9,10,3,0,4,0,7,9,1,7,8,2,3,0,4,1,7,8,2,3,0,4,9]
private theorem hc_14A_67 : checkStream 14 300 10 [[4,3,2,1],[7,5,0],[8,3,0],[2,0],[0],[6,1],[5],[9,8,1],[2,7],[7]] [[7,5],[6,4,3,2],[6,4,7,1],[7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[],[]] s_14A_67 = some [] := by rfl
private lemma n_14A_67 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,5,0],[8,3,0],[2,0],[0],[6,1],[5],[9,8,1],[2,7],[7]] [[7,5],[6,4,3,2],[6,4,7,1],[7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_67

private def s_14A_68 : List Nat := [
  3,0,2,0,1,0,2,9,7,1,5,2,4,1,0,2,9,7,1,5,0,0,3,0,0,2,4,8,0,3,2,1,3,2,9,7,1,5,0,3,2,1,7,9,2,
  3,0,4,1,7,9,2,3,0,4,9,0,2,3,1,2,3,8,7,1,5,1,7,8,3,2,0,4,1,7,8,3,2,0,4,0,7,8,12,0,8,3,1,8,3,
  2,0,1,5,2,12,1,7,8,3,2,0,4,1,7,8,3,2,0,4,0,7,9,1,8,7,9,2,0,4,1,8,7,9,2,0,4,1,8,3,0,1,7,9,0,
  0,2,4,1,0,2,9,7,1,5,2,4,0,0,2,0,0,3,6,0,5,1,1,5,1,0,2,9,7,1,5,1,0,4,8,7,1,5,1,7,9,2,3,2,6,
  9,0,2,3,1,7,1,5,6,11,4,0,2,3,1,2,0,1,7,8,4,1,2,3,0,1,5,6,11,1,4,8,7,9,2,3,0,4,8,1,4,0,3,2,9,
  7,1,4,8,7,1,0,3,1,4,8,7,1,5,6,1,6,5,1,0,2,9,6,11,1,4,8,7,9,2,3,0,4,8,1,4,0,3,2,9,7,1,4,8,7,
  1,0,2,1,4,8,7,1,0,3,1,4,8,7,1,5,6,1,4,8,7,1,5,6,0,0,2,0,0,3,4,8,0,7,1,1,7,9,2,0,1,5,2,8,1,
  9,7,1,0,2,3,1,7,9,2,3,0,4,1,7,9,2,3,0,4,13,2,13,1,0,2,9,7,1,5,0,0,1,0,0,2,0,0,3,0,0,4,0,0,4,
  1,8,9,2,0,1,5,0,8,9,0,8,7,1,8,7,1,0,2,3,1,8,7,9,2,0,4,1,8,7,9,2,0,4,2,8,1,7,9,2,3,0,4,1,7,
  9,2,3,0,4,9,0,2,3,2,10,0,3,2,1,3,2,0,1,7,9,1,3,0,1,5,6,9,0,3,2,1,8,7,9,2,0,4,1,8,7,9,2,0,4,
  1,3,0,2,9,7,8,0,2,3,1,7,8,10,3,0,4,1,7,8,10,3,0,4,0,7,8,1,7,9,2,3,0,4,1,7,9,2,3,0,4,8]
private theorem hc_14A_68 : checkStream 14 300 10 [[4,3,2,1],[7,5,0],[9,3,0],[2,0],[0],[6,1],[5],[9,8,1],[7],[2,7]] [[7,5],[6,4,3,2],[8,6,4,7,1],[7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[]] s_14A_68 = some [] := by rfl
private lemma n_14A_68 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,5,0],[9,3,0],[2,0],[0],[6,1],[5],[9,8,1],[7],[2,7]] [[7,5],[6,4,3,2],[8,6,4,7,1],[7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_68

private def s_14A_69 : List Nat := [
  4,0,0,3,1,0,3,6,5,1,7,1,0,3,6,5,1,7,0,0,2,4,10,0,2,3,0,2,3,1,2,0,3,6,5,1,1,2,3,6,5,1,7,1,2,
  3,6,5,1,7,2,10,0,11,4,6,0,3,2,2,8,0,6,3,1,6,3,2,0,1,7,1,6,5,1,0,2,10,1,6,3,2,10,11,4,1,6,3,0,4,
  11,10,2,8,0,7,1,1,7,1,0,2,3,6,1,7,1,0,3,2,10,1,7,9,6,3,0,4,1,7,1,0,3,2,10,1,5,1,0,3,2,10,1,3,0,
  2,10,11,4,1,3,2,0,4,11,10,2,10,6,0,3,2,2,8,0,6,3,1,6,3,2,0,1,7,1,6,3,2,10,12,4,1,6,5,1,0,2,10,1,6,
  3,0,4,12,10,2,8,0,7,1,1,7,1,0,2,3,6,1,7,9,6,3,0,4,1,7,1,0,3,2,10,1,7,1,0,3,2,10,1,3,0,2,10,12,4,
  1,5,1,0,3,2,10,1,3,2,0,4,12,10,10]
private theorem hc_14A_69 : checkStream 14 300 11 [[4,3,2,1],[7,5,0],[10,3,0],[6,2,0],[0],[6,1],[3,5],[9,8,1],[7],[7],[2]] [[7,5],[6,4,3,2],[9,8,6,4,7,1],[4,7,1],[3,2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[2],[]] s_14A_69 = some [] := by rfl
private lemma n_14A_69 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[7,5,0],[10,3,0],[6,2,0],[0],[6,1],[3,5],[9,8,1],[7],[7],[2]] [[7,5],[6,4,3,2],[9,8,6,4,7,1],[4,7,1],[3,2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_69

private def s_14A_70 : List Nat := [
  4,1,0,3,8,7,1,5,0,0,3,2,4,0,0,2,6,0,5,1,1,5,1,0,4,9,7,1,5,1,0,3,8,7,1,5,1,7,8,3,2,2,6,8,0,
  3,2,1,7,1,5,6,11,4,0,3,2,1,3,0,1,7,9,4,1,3,2,0,1,5,6,11,1,4,9,7,8,3,2,0,4,9,1,4,0,2,3,8,7,1,
  4,9,7,1,0,2,1,4,9,7,1,5,6,1,6,5,1,0,3,8,6,11,1,4,9,7,8,3,2,0,4,9,1,4,9,7,1,0,3,1,4,0,2,3,8,
  7,1,4,9,7,1,0,2,1,4,9,7,1,5,6,1,4,9,7,1,5,6,0,0,2,4,9,0,7,1,1,7,8,3,0,1,5,2,9,1,8,7,1,0,3,
  2,1,7,8,3,2,0,4,1,7,8,3,2,0,4,13,2,13,1,0,3,8,7,1,5,0,0,1,0,0,3,0,0,2,0,0,4,0,0,4,1,9,8,3,0,
  1,5,0,9,8,0,9,7,1,9,7,1,0,3,2,1,9,7,8,3,0,4,1,9,7,8,3,0,4,2,9,1,7,8,3,2,0,4,1,7,8,3,2,0,4,
  8,0,3,2,2,10,0,2,3,1,2,3,0,1,7,8,1,2,0,1,5,6,8,0,2,3,1,9,7,8,3,0,4,1,9,7,8,3,0,4,1,2,0,3,8,
  7,9,0,3,2,1,7,9,10,2,0,4,1,7,9,10,2,0,4,0,7,9,1,7,8,3,2,0,4,1,7,8,3,2,0,4,9]
private theorem hc_14A_70 : checkStream 14 300 11 [[4,3,2,1],[7,5,0],[10,3,0],[8,2,0],[0],[6,1],[5],[9,8,1],[3,7],[7],[2]] [[7,5],[6,4,3,2],[9,8,6,4,7,1],[6,4,7,1],[3,2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[2],[2],[]] s_14A_70 = some [] := by rfl
private lemma n_14A_70 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[7,5,0],[10,3,0],[8,2,0],[0],[6,1],[5],[9,8,1],[3,7],[7],[2]] [[7,5],[6,4,3,2],[9,8,6,4,7,1],[6,4,7,1],[3,2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_70

private def s_14A_71 : List Nat := [
  4,1,0,3,9,7,1,5,2,4,0,0,3,0,0,2,6,0,5,1,1,5,1,0,3,9,7,1,5,1,0,4,8,7,1,5,1,7,9,3,2,2,6,9,0,
  3,2,1,7,1,5,6,11,4,0,3,2,1,3,0,1,7,8,4,1,3,2,0,1,5,6,11,1,4,8,7,9,3,2,0,4,8,1,4,0,2,3,9,7,1,
  4,8,7,1,0,2,1,4,8,7,1,5,6,1,6,5,1,0,3,9,6,11,1,4,8,7,9,3,2,0,4,8,1,4,0,2,3,9,7,1,4,8,7,1,0,
  3,1,4,8,7,1,0,2,1,4,8,7,1,5,6,1,4,8,7,1,5,6,0,0,3,0,0,2,4,8,0,7,1,1,7,9,3,0,1,5,2,8,1,9,7,
  1,0,3,2,1,7,9,3,2,0,4,1,7,9,3,2,0,4,13,2,13,1,0,3,9,7,1,5,0,0,1,0,0,3,0,0,2,0,0,4,0,0,4,1,8,
  9,3,0,1,5,0,8,9,0,8,7,1,8,7,1,0,3,2,1,8,7,9,3,0,4,1,8,7,9,3,0,4,2,8,1,7,9,3,2,0,4,1,7,9,3,
  2,0,4,9,0,3,2,2,10,0,2,3,1,2,3,0,1,7,9,1,2,0,1,5,6,9,0,2,3,1,8,7,9,3,0,4,1,8,7,9,3,0,4,1,2,
  0,3,9,7,8,0,3,2,1,7,8,10,2,0,4,1,7,8,10,2,0,4,0,7,8,1,7,9,3,2,0,4,1,7,9,3,2,0,4,8]
private theorem hc_14A_71 : checkStream 14 300 11 [[4,3,2,1],[7,5,0],[10,3,0],[9,2,0],[0],[6,1],[5],[9,8,1],[7],[3,7],[2]] [[7,5],[6,4,3,2],[9,8,6,4,7,1],[8,6,4,7,1],[3,2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[2],[]] s_14A_71 = some [] := by rfl
private lemma n_14A_71 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[7,5,0],[10,3,0],[9,2,0],[0],[6,1],[5],[9,8,1],[7],[3,7],[2]] [[7,5],[6,4,3,2],[9,8,6,4,7,1],[8,6,4,7,1],[3,2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_71

private def s_14A_72 : List Nat := [
  4,2,10,0,2,3,1,2,0,1,7,8,4,1,2,0,4,6,5,1,1,2,0,1,5,6,4,1,2,3,0,4,8,7,0,2,3,10,6,0,5,1,2,9,0,
  7,1,2,9,1,7,8,4,0,2,3,1,7,1,0,3,2,10,1,7,1,0,3,2,10,1,7,8,4,0,2,3,1,7,1,0,3,2,10,1,7,1,0,3,2,
  10,1,5,1,0,4,8,7,1,4,8,7,1,0,3,1,5,1,0,3,2,10,1,5,1,0,3,2,10,2,10,0,2,3,1,2,0,1,7,9,4,1,2,0,4,
  6,5,1,1,2,3,0,4,9,7,1,2,0,1,5,6,4,0,2,3,10,6,0,5,1,1,5,1,0,4,9,7,2,8,0,7,1,2,8,1,7,9,4,0,2,
  3,1,7,1,0,3,2,10,1,7,1,0,3,2,10,1,7,9,4,0,2,3,1,7,1,0,3,2,10,1,7,1,0,3,2,10,1,4,9,7,1,0,3,1,5,
  1,0,3,2,10,1,5,1,0,3,2,10,0,0,2,0,0,3,10,0,2,3,2,10,1,2,0,4,6,5,1,2,8,0,7,1,1,10,2,3,0,1,7,1,10,
  6,4,0,2,3,1,10,6,5,1,0,4,9,0,7,1,0,7,8,1,7,8,10,2,0,3,1,7,8,10,2,0,4,0,7,8,2,8,0,7,1,1,7,1,0,
  3,2,10,1,7,9,10,2,0,3,1,7,9,10,2,0,4,8,0,2,3,0,6,4,13,0,10,2,2,11,0,3,2,1,3,0,4,6,5,1,1,3,0,2,10,
  13,7,1,3,0,2,10,13,7,1,3,0,1,5,6,4,1,3,0,1,5,6,10,1,10,2,3,0,1,7,1,10,2,3,0,1,7,1,10,6,4,0,2,3,1,
  10,6,5,1,0,4,1,2,0,4,6,5,1,2,9,0,7,1,1,7,8,10,2,0,4,1,7,1,0,3,2,10,0,7,8,1,7,8,10,2,0,3,1,7,8,
  10,2,0,4,9,2,8,0,7,1,1,7,9,10,2,0,4,1,7,1,0,3,2,10,1,7,9,10,2,0,3,1,7,9,10,2,0,4,8,0,2,3,1,2,0,
  1,5,6,4,10]
private theorem hc_14A_72 : checkStream 14 300 12 [[4,3,2,1],[7,5,0],[10,3,0],[11,2,0],[6,0],[6,1],[4,5],[9,8,1],[7],[7],[2],[3]] [[7,5],[6,4,3,2],[9,8,6,4,7,1],[10,9,8,6,4,7,1],[3,2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[3,2],[3],[]] s_14A_72 = some [] := by rfl
private lemma n_14A_72 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[7,5,0],[10,3,0],[11,2,0],[6,0],[6,1],[4,5],[9,8,1],[7],[7],[2],[3]] [[7,5],[6,4,3,2],[9,8,6,4,7,1],[10,9,8,6,4,7,1],[3,2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[3,2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_72

private def s_14A_73 : List Nat := [
  4,0,8,7,0,0,2,0,0,3,9,0,7,1,1,7,8,4,0,1,5,2,9,1,7,8,4,0,3,2,1,7,8,4,0,2,3,0,8,4,10,0,2,3,2,
  10,1,2,3,0,4,8,9,1,2,3,0,1,7,9,0,2,3,1,2,0,1,7,8,4,1,2,0,1,7,8,9,1,2,3,0,4,8,9,1,2,3,0,1,7,
  9,0,2,3,1,2,0,1,7,8,4,1,2,0,1,7,8,9,1,7,8,4,0,3,2,1,7,8,4,0,2,3,2,8,0,7,1,1,4,12,9,7,1,5,1,
  7,9,12,4,0,2,1,7,9,12,4,0,3,0,7,9,9,0,7,8,9]
private theorem hc_14A_73 : checkStream 14 300 12 [[4,3,2,1],[7,5,0],[10,3,0],[11,2,0],[8,0],[6,1],[5],[9,8,1],[4,7],[7],[2],[3]] [[7,5],[6,4,3,2],[9,8,6,4,7,1],[10,9,8,6,4,7,1],[6,3,2,7,1],[0],[4,3,2,7,1],[6,4,3,2,0],[3,2],[3,2],[3],[]] s_14A_73 = some [] := by rfl
private lemma n_14A_73 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[7,5,0],[10,3,0],[11,2,0],[8,0],[6,1],[5],[9,8,1],[4,7],[7],[2],[3]] [[7,5],[6,4,3,2],[9,8,6,4,7,1],[10,9,8,6,4,7,1],[6,3,2,7,1],[0],[4,3,2,7,1],[6,4,3,2,0],[3,2],[3,2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_73

private def s_14A_74 : List Nat := [
  4,0,0,2,0,0,3,8,0,7,1,1,7,9,4,0,1,5,2,8,1,7,9,4,0,3,2,1,7,9,4,0,2,3,0,9,4,10,0,2,3,2,10,1,2,
  3,0,4,9,8,1,2,3,0,1,7,8,0,2,3,1,2,0,1,7,9,4,1,2,0,1,7,9,8,1,2,3,0,4,9,8,1,2,3,0,1,7,8,0,2,
  3,1,2,0,1,7,9,4,1,2,0,1,7,9,8,1,7,9,4,0,3,2,1,7,9,4,0,2,3,2,8,9,0,7,1,1,4,12,8,7,1,5,1,7,8,
  12,4,0,2,1,7,8,12,4,0,3,0,7,8,0,7,8,8]
private theorem hc_14A_74 : checkStream 14 300 12 [[4,3,2,1],[7,5,0],[10,3,0],[11,2,0],[9,0],[6,1],[5],[9,8,1],[7],[4,7],[2],[3]] [[7,5],[6,4,3,2],[9,8,6,4,7,1],[10,9,8,6,4,7,1],[8,6,3,2,7,1],[0],[4,3,2,7,1],[6,4,3,2,0],[4,3,2],[3,2],[3],[]] s_14A_74 = some [] := by rfl
private lemma n_14A_74 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[7,5,0],[10,3,0],[11,2,0],[9,0],[6,1],[5],[9,8,1],[7],[4,7],[2],[3]] [[7,5],[6,4,3,2],[9,8,6,4,7,1],[10,9,8,6,4,7,1],[8,6,3,2,7,1],[0],[4,3,2,7,1],[6,4,3,2,0],[4,3,2],[3,2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_74

private def s_14A_75 : List Nat := [
  4,6,0,5,1,2,6,0,8,7,1,8,7,1,0,3,2,1,8,7,1,0,2,3,2,8,0,7,1,1,6,12,4,0,1,7,1,6,5,1,0,3,2,1,6,
  5,1,0,2,3,2,9,0,7,1,1,7,8,12,4,0,2,1,7,8,12,4,0,3,0,7,8,1,7,1,5,6,12,4,1,7,1,5,6,12,4,2,8,0,7,
  1,1,6,13,4,0,1,7,1,6,5,1,0,3,2,1,6,5,1,0,2,3,1,7,1,5,6,13,4,2,9,0,7,1,1,7,8,13,4,0,2,1,7,8,13,
  4,0,3,1,7,1,5,6,13,4,0,7,8,2,6,1,9,7,1,0,3,2,1,9,7,1,0,2,3,2,9,0,7,1,1,6,12,4,0,1,7,1,6,5,1,
  0,3,2,1,6,5,1,0,2,3,2,8,0,7,1,1,7,9,12,4,0,2,1,7,9,12,4,0,3,0,7,9,1,7,1,5,6,12,4,1,7,1,5,6,12,
  4,2,9,0,7,1,1,6,13,4,0,1,7,1,6,5,1,0,3,2,1,6,5,1,0,2,3,1,7,1,5,6,13,4,2,8,0,7,1,1,7,9,13,4,0,
  2,1,7,9,13,4,0,3,1,7,1,5,6,13,4,0,7,9,2,6,2,10,0,2,3,1,2,3,11,6,5,1,1,6,11,3,0,1,7,1,6,11,3,0,1,
  7,0,2,3,1,6,11,3,2,0,4,1,6,11,3,2,0,4,2,12,2,10,0,2,3,1,2,0,12,6,5,1,1,6,12,4,0,1,7,1,6,12,4,0,1,
  7,0,2,3,1,6,5,1,0,12,4,1,6,10,2,3,0,1,1,6,10,2,0,1,7,1,6,10,2,0,1,7,1,6,5,1,0,3,2,1,6,5,1,0,2,
  3,1,6,10,2,3,0,4,2,13,2,10,0,2,3,1,2,0,13,6,5,1,1,6,13,4,0,1,7,1,6,13,4,0,1,7,0,2,3,1,6,5,1,0,13,
  4,1,6,10,2,3,0,1,1,6,10,2,0,1,7,1,6,10,2,0,1,7,1,6,5,1,0,3,2,1,6,5,1,0,2,3,1,6,10,2,3,0,4,2,6,
  2,12,2,11,0,3,2,1,3,0,12,6,5,1,1,6,12,4,0,1,7,1,6,12,4,0,1,7,0,3,2,1,6,5,1,0,12,4,1,6,11,3,2,0,1,
  1,6,11,3,0,1,7,1,6,11,3,0,1,7,1,6,5,1,0,3,2,1,6,5,1,0,2,3,1,6,11,3,2,0,4,2,13,2,11,0,3,2,1,3,0,
  13,6,5,1,1,6,13,4,0,1,7,1,6,13,4,0,1,7,0,3,2,1,6,5,1,0,13,4,1,6,11,3,2,0,1,1,6,11,3,0,1,7,1,6,11,
  3,0,1,7,1,6,5,1,0,3,2,1,6,5,1,0,2,3,1,6,11,3,2,0,4,2,6,0,12,4,2,6]
private theorem hc_14A_75 : checkStream 14 300 13 [[4,3,2,1],[7,5,0],[10,3,0],[11,2,0],[12,0],[6,1],[5],[9,8,1],[7],[7],[2],[3],[4]] [[7,5],[6,4,3,2],[9,8,6,4,7,1],[10,9,8,6,4,7,1],[11,10,9,8,6,3,2,7,1],[0],[4,3,2,7,1],[6,4,3,2,0],[4,3,2],[4,3,2],[4,3],[4],[]] s_14A_75 = some [] := by rfl
private lemma n_14A_75 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[7,5,0],[10,3,0],[11,2,0],[12,0],[6,1],[5],[9,8,1],[7],[7],[2],[3],[4]] [[7,5],[6,4,3,2],[9,8,6,4,7,1],[10,9,8,6,4,7,1],[11,10,9,8,6,3,2,7,1],[0],[4,3,2,7,1],[6,4,3,2,0],[4,3,2],[4,3,2],[4,3],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_75

private lemma n_14A_76 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[7,5,0],[10,3,0],[11,2,0],[0],[6,1],[5],[9,8,1],[7],[7],[2],[3]] [[7,5],[6,4,3,2],[9,8,6,4,7,1],[10,9,8,6,4,7,1],[3,2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[3,2],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [6,8,9,10,11]) rfl (
    StepProof.sub (fun hs' => n_14A_72 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_73 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_74 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14A_75 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14A_77 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[7,5,0],[10,3,0],[2,0],[0],[6,1],[5],[9,8,1],[7],[7],[2]] [[7,5],[6,4,3,2],[9,8,6,4,7,1],[7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,8,9,10]) rfl (
    StepProof.c4 2 0 rfl (
    StepProof.sub (fun hs' => n_14A_69 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_70 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_71 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14A_76 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14A_78 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,5,0],[3,0],[2,0],[0],[6,1],[5],[9,8,1],[7],[7]] [[7,5],[6,4,3,2],[7,1],[7,1],[7,1],[0],[7,1],[6,4,3,2,0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [4,6,8,9]) rfl (
    StepProof.c4 3 0 rfl (
    StepProof.sub (fun hs' => n_14A_66 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_67 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_68 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14A_77 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_14A_79 : List Nat := [
  3,0,0,2,0,0,2,1,0,2,6,5,1,7,1,0,2,6,5,1,7,3,4,0,0,2,1,0,2,6,5,1,7,1,0,2,6,5,1,7,0,0,3,0,0,
  3,12,0,4,2,0,4,2,1,4,0,2,6,5,1,1,4,2,6,5,1,7,1,4,2,6,5,1,7,2,12,0,10,3,6,0,2,4,2,8,0,6,2,1,6,
  2,4,0,1,7,1,6,5,1,0,4,12,1,6,2,4,12,10,3,1,6,2,0,3,10,12,2,8,0,7,1,1,7,1,0,4,2,6,1,7,1,0,2,4,12,
  1,7,9,6,2,0,3,1,7,1,0,2,4,12,1,5,1,0,2,4,12,1,2,0,4,12,10,3,1,2,4,0,3,10,12,2,12,6,0,2,4,2,8,0,6,
  2,1,6,2,4,0,1,7,1,6,2,4,12,11,3,1,6,5,1,0,4,12,1,6,2,0,3,11,12,2,8,0,7,1,1,7,1,0,4,2,6,1,7,9,6,
  2,0,3,1,7,1,0,2,4,12,1,7,1,0,2,4,12,1,2,0,4,12,11,3,1,5,1,0,2,4,12,1,2,4,0,3,11,12,12]
private theorem hc_14A_79 : checkStream 14 300 10 [[4,3,2,1],[7,5,0],[6,4,0],[0],[2,0],[6,1],[2,5],[9,8,1],[7],[7]] [[7,5],[6,4,3,2],[3,7,1],[2,7,1],[7,1],[0],[7,1],[6,4,3,2,0],[],[]] s_14A_79 = some [] := by rfl
private lemma n_14A_79 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,5,0],[6,4,0],[0],[2,0],[6,1],[2,5],[9,8,1],[7],[7]] [[7,5],[6,4,3,2],[3,7,1],[2,7,1],[7,1],[0],[7,1],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_79

private def s_14A_80 : List Nat := [
  3,0,0,2,1,0,2,8,7,1,5,0,0,2,2,3,4,1,0,2,8,7,1,5,0,0,2,0,0,3,0,0,3,6,0,5,1,1,5,1,0,3,9,7,1,
  5,1,0,2,8,7,2,6,1,5,1,7,8,2,4,8,0,2,4,1,7,1,5,6,10,3,1,2,0,1,7,9,3,0,2,4,1,2,4,0,1,5,6,10,1,
  3,9,7,8,2,4,0,3,9,1,3,0,4,2,8,7,1,3,9,7,1,0,4,1,3,9,7,1,5,6,1,6,5,1,0,2,8,1,5,1,7,8,2,4,6,
  10,1,3,9,7,8,2,4,0,3,9,1,3,9,7,1,0,2,1,3,0,4,2,8,7,1,3,9,7,1,0,4,1,3,9,7,1,5,6,1,3,9,7,1,5,
  6,3,4,1,0,2,8,7,1,5,0,0,2,2,8,0,2,4,1,2,4,9,7,1,5,0,2,4,1,7,9,4,2,0,3,1,7,9,4,2,0,3,9,0,4,
  2,1,4,2,8,7,1,5,1,7,8,2,4,0,3,1,7,8,2,4,0,3,0,7,8,12,0,8,2,1,8,2,4,0,1,5,2,12,1,7,8,2,4,0,3,
  1,7,8,2,4,0,3,0,7,9,1,8,7,9,4,0,3,1,8,7,9,4,0,3,1,8,2,0,1,7,9,0,0,3,0,0,3,9,0,7,1,1,7,8,2,
  0,1,5,2,9,1,7,8,2,4,0,3,1,7,8,2,4,0,3,1,8,7,1,0,2,4,13,2,13,1,0,2,8,7,1,5,0,0,1,0,0,2,0,0,3,
  0,0,3,0,0,4,1,9,8,2,0,1,5,0,9,8,0,9,7,1,9,7,8,2,0,3,1,9,7,8,2,0,3,1,9,7,1,0,2,4,1,7,8,2,4,
  0,3,1,7,8,2,4,0,3,2,9,8,0,2,4,2,12,0,4,2,1,4,2,0,1,7,8,1,4,0,1,5,6,8,0,4,2,1,9,7,8,2,0,3,1,
  9,7,8,2,0,3,1,4,0,2,8,7,9,1,7,9,12,4,0,3,1,7,9,12,4,0,3,0,2,4,0,7,9,9]
private theorem hc_14A_80 : checkStream 14 300 10 [[4,3,2,1],[7,5,0],[8,4,0],[0],[2,0],[6,1],[5],[9,8,1],[2,7],[7]] [[7,5],[6,4,3,2],[6,3,7,1],[2,7,1],[7,1],[0],[2,7,1],[6,4,3,2,0],[],[]] s_14A_80 = some [] := by rfl
private lemma n_14A_80 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,5,0],[8,4,0],[0],[2,0],[6,1],[5],[9,8,1],[2,7],[7]] [[7,5],[6,4,3,2],[6,3,7,1],[2,7,1],[7,1],[0],[2,7,1],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_80

private def s_14A_81 : List Nat := [
  3,0,0,2,1,0,2,9,7,1,5,2,3,0,0,2,4,1,0,2,9,7,1,5,0,0,3,0,0,2,0,0,3,6,0,5,1,1,5,1,0,2,9,7,1,
  5,1,0,3,8,7,2,6,1,5,1,7,9,2,4,9,0,2,4,1,7,1,5,6,10,3,1,2,0,1,7,8,3,0,2,4,1,2,4,0,1,5,6,10,1,
  3,8,7,9,2,4,0,3,8,1,3,0,4,2,9,7,1,3,8,7,1,0,4,1,3,8,7,1,5,6,1,6,5,1,0,2,9,1,5,1,7,9,2,4,6,
  10,1,3,8,7,9,2,4,0,3,8,1,3,0,4,2,9,7,1,3,8,7,1,0,2,1,3,8,7,1,0,4,1,3,8,7,1,5,6,1,3,8,7,1,5,
  6,0,0,2,3,4,1,0,2,9,7,1,5,2,8,0,4,2,1,4,2,9,7,1,5,0,4,2,1,7,9,2,4,0,3,1,7,9,2,4,0,3,9,0,2,
  4,1,2,4,8,7,1,5,1,7,8,4,2,0,3,1,7,8,4,2,0,3,0,7,8,12,0,8,4,1,8,4,2,0,1,5,2,12,1,7,8,4,2,0,3,
  1,7,8,4,2,0,3,0,7,9,1,8,7,9,2,0,3,1,8,7,9,2,0,3,1,8,4,0,1,7,9,0,0,2,0,0,3,0,0,3,8,0,7,1,1,
  7,9,2,0,1,5,2,8,1,7,9,2,4,0,3,1,7,9,2,4,0,3,1,9,7,1,0,2,4,13,2,13,1,0,2,9,7,1,5,0,0,1,0,0,2,
  0,0,3,0,0,3,0,0,4,1,8,9,2,0,1,5,0,8,9,0,8,7,1,8,7,9,2,0,3,1,8,7,9,2,0,3,1,8,7,1,0,2,4,1,7,
  9,2,4,0,3,1,7,9,2,4,0,3,2,8,9,0,2,4,2,12,0,4,2,1,4,2,0,1,7,9,1,4,0,1,5,6,9,0,4,2,1,8,7,9,2,
  0,3,1,8,7,9,2,0,3,1,4,0,2,9,7,8,1,7,8,12,4,0,3,1,7,8,12,4,0,3,0,2,4,0,7,8,8]
private theorem hc_14A_81 : checkStream 14 300 10 [[4,3,2,1],[7,5,0],[9,4,0],[0],[2,0],[6,1],[5],[9,8,1],[7],[2,7]] [[7,5],[6,4,3,2],[8,6,3,7,1],[2,7,1],[7,1],[0],[2,7,1],[6,4,3,2,0],[2],[]] s_14A_81 = some [] := by rfl
private lemma n_14A_81 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,5,0],[9,4,0],[0],[2,0],[6,1],[5],[9,8,1],[7],[2,7]] [[7,5],[6,4,3,2],[8,6,3,7,1],[2,7,1],[7,1],[0],[2,7,1],[6,4,3,2,0],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_81

private def s_14A_82 : List Nat := [
  4,0,0,3,1,0,3,6,5,1,7,1,0,3,6,5,1,7,0,0,2,3,2,10,0,2,4,1,2,0,1,7,8,3,1,2,0,3,6,5,1,1,2,0,1,
  5,6,3,1,2,4,0,3,8,7,0,2,4,10,6,0,5,1,2,9,0,7,1,2,9,1,7,8,3,0,2,4,1,7,1,0,4,2,10,1,7,1,0,4,2,
  10,1,7,8,3,0,2,4,1,7,1,0,4,2,10,1,7,1,0,4,2,10,1,5,1,0,3,8,7,1,3,8,7,1,0,4,1,5,1,0,4,2,10,1,5,
  1,0,4,2,10,2,10,0,2,4,1,2,0,1,7,9,3,1,2,0,3,6,5,1,1,2,4,0,3,9,7,1,2,0,1,5,6,3,0,2,4,10,6,0,5,
  1,1,5,1,0,3,9,7,2,8,0,7,1,2,8,1,7,9,3,0,2,4,1,7,1,0,4,2,10,1,7,1,0,4,2,10,1,7,9,3,0,2,4,1,7,
  1,0,4,2,10,1,7,1,0,4,2,10,1,3,9,7,1,0,4,1,5,1,0,4,2,10,1,5,1,0,4,2,10,0,0,2,0,0,4,10,0,2,4,2,10,
  1,2,0,3,6,5,1,2,8,0,7,1,1,10,2,4,0,1,7,1,10,6,3,0,2,4,1,10,6,5,1,0,3,9,0,7,1,0,7,8,1,7,8,10,2,
  0,4,1,7,8,10,2,0,3,0,7,8,2,8,0,7,1,1,7,1,0,3,6,10,1,7,9,10,2,0,4,1,7,9,10,2,0,3,8,0,2,4,0,6,3,
  13,0,10,2,2,11,0,4,2,1,4,0,3,6,5,1,1,4,0,2,10,13,7,1,4,0,2,10,13,7,1,4,0,1,5,6,3,1,4,0,1,5,6,10,1,
  10,2,4,0,1,7,1,10,2,4,0,1,7,1,10,6,3,0,2,4,1,10,6,5,1,0,3,1,2,0,3,6,5,1,2,9,0,7,1,1,7,8,10,2,0,
  3,1,7,1,0,4,2,10,0,7,8,1,7,8,10,2,0,4,1,7,8,10,2,0,3,9,2,8,0,7,1,1,7,9,10,2,0,3,1,7,1,0,4,2,10,
  1,7,9,10,2,0,4,1,7,9,10,2,0,3,8,0,2,4,1,2,0,1,5,6,3,10]
private theorem hc_14A_82 : checkStream 14 300 11 [[4,3,2,1],[7,5,0],[10,4,0],[6,0],[2,0],[6,1],[3,5],[9,8,1],[7],[7],[2]] [[7,5],[6,4,3,2],[9,8,6,3,7,1],[4,2,7,1],[3,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[2],[]] s_14A_82 = some [] := by rfl
private lemma n_14A_82 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[7,5,0],[10,4,0],[6,0],[2,0],[6,1],[3,5],[9,8,1],[7],[7],[2]] [[7,5],[6,4,3,2],[9,8,6,3,7,1],[4,2,7,1],[3,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_82

private def s_14A_83 : List Nat := [
  3,0,8,7,0,0,2,4,1,0,3,8,7,1,5,0,0,3,2,6,0,5,1,1,5,1,0,4,9,7,1,5,1,0,3,8,7,1,5,1,7,9,4,2,2,
  6,9,0,4,2,1,7,1,5,6,11,3,0,4,2,1,4,0,1,7,8,3,1,4,2,0,1,5,6,11,1,3,8,7,9,4,2,0,3,8,1,3,0,2,4,
  9,7,1,3,8,7,1,0,2,1,3,8,7,1,5,6,1,6,5,1,0,4,9,6,11,1,3,8,7,9,4,2,0,3,8,1,3,0,2,4,9,7,1,3,8,
  7,1,0,4,1,3,8,7,1,0,2,1,3,8,7,1,5,6,1,3,8,7,1,5,6,0,0,2,0,0,3,9,0,7,1,1,7,8,3,0,1,5,2,9,1,
  7,8,3,0,4,2,0,8,3,1,7,8,3,0,2,4,10,0,2,4,2,10,1,2,4,0,3,8,9,1,2,4,0,1,7,9,1,2,0,1,7,8,3,0,2,
  4,1,2,0,1,7,8,9,1,2,4,0,3,8,9,1,2,4,0,1,7,9,1,2,0,1,7,8,3,0,2,4,1,2,0,1,7,8,9,1,7,8,3,0,4,
  2,2,8,0,7,1,1,3,11,9,7,1,5,1,7,9,11,3,0,2,0,7,9,1,7,9,11,3,0,4,9,1,7,8,3,0,2,4,0,7,8,1,7,8,3,
  0,2,4,9]
private theorem hc_14A_83 : checkStream 14 300 11 [[4,3,2,1],[7,5,0],[10,4,0],[8,0],[2,0],[6,1],[5],[9,8,1],[3,7],[7],[2]] [[7,5],[6,4,3,2],[9,8,6,3,7,1],[6,4,2,7,1],[3,7,1],[0],[3,2,7,1],[6,4,3,2,0],[2],[2],[]] s_14A_83 = some [] := by rfl
private lemma n_14A_83 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[7,5,0],[10,4,0],[8,0],[2,0],[6,1],[5],[9,8,1],[3,7],[7],[2]] [[7,5],[6,4,3,2],[9,8,6,3,7,1],[6,4,2,7,1],[3,7,1],[0],[3,2,7,1],[6,4,3,2,0],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_83

private def s_14A_84 : List Nat := [
  3,0,0,2,4,1,0,3,9,7,1,5,2,6,0,5,1,1,5,1,0,3,9,7,1,5,1,0,4,8,7,1,5,1,7,8,4,2,2,6,8,0,4,2,1,
  7,1,5,6,11,3,0,4,2,1,4,0,1,7,9,3,1,4,2,0,1,5,6,11,1,3,9,7,8,4,2,0,3,9,1,3,0,2,4,8,7,1,3,9,7,
  1,0,2,1,3,9,7,1,5,6,1,6,5,1,0,4,8,6,11,1,3,9,7,8,4,2,0,3,9,1,3,9,7,1,0,4,1,3,0,2,4,8,7,1,3,
  9,7,1,0,2,1,3,9,7,1,5,6,1,3,9,7,1,5,6,0,0,3,0,0,2,0,0,3,8,0,7,1,1,7,9,3,0,1,5,2,8,1,7,9,3,
  0,4,2,0,9,3,1,7,9,3,0,2,4,10,0,2,4,2,10,1,2,4,0,3,9,8,1,2,4,0,1,7,8,1,2,0,1,7,9,3,0,2,4,1,2,
  0,1,7,9,8,1,2,4,0,3,9,8,1,2,4,0,1,7,8,1,2,0,1,7,9,3,0,2,4,1,2,0,1,7,9,8,1,7,9,3,0,4,2,2,8,
  1,7,9,3,0,2,4,9,0,7,1,1,3,11,8,7,1,5,1,7,8,11,3,0,2,0,7,8,1,7,8,11,3,0,4,0,7,8,1,7,9,3,0,2,4,
  8]
private theorem hc_14A_84 : checkStream 14 300 11 [[4,3,2,1],[7,5,0],[10,4,0],[9,0],[2,0],[6,1],[5],[9,8,1],[7],[3,7],[2]] [[7,5],[6,4,3,2],[9,8,6,3,7,1],[8,6,4,2,7,1],[3,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[2],[]] s_14A_84 = some [] := by rfl
private lemma n_14A_84 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[7,5,0],[10,4,0],[9,0],[2,0],[6,1],[5],[9,8,1],[7],[3,7],[2]] [[7,5],[6,4,3,2],[9,8,6,3,7,1],[8,6,4,2,7,1],[3,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_84

private def s_14A_85 : List Nat := [
  10,0,2,4,0,2,4,1,2,0,4,6,5,1,1,2,4,6,5,1,7,1,2,4,6,5,1,7,2,10,0,11,3,6,0,4,2,2,8,0,6,4,1,6,4,
  2,0,1,7,1,6,5,1,0,2,10,1,6,4,2,10,11,3,1,6,4,0,3,11,10,2,8,0,7,1,1,7,1,0,2,4,6,1,7,1,0,4,2,10,1,
  7,9,6,4,0,3,1,7,1,0,3,11,10,1,5,1,0,4,2,10,1,4,0,2,10,11,3,1,4,2,0,3,11,10,2,10,6,0,4,2,2,8,0,6,4,
  1,6,4,2,0,1,7,1,6,4,2,10,12,3,1,6,5,1,0,2,10,1,6,4,0,3,12,10,2,8,0,7,1,1,7,1,0,2,4,6,1,7,9,6,4,
  0,3,1,7,1,0,4,2,10,1,7,1,0,3,12,10,1,4,0,2,10,12,3,1,5,1,0,4,2,10,1,4,2,0,3,12,10,10]
private theorem hc_14A_85 : checkStream 14 300 13 [[4,3,2,1],[7,5,0],[10,4,0],[12,11,0],[6,2,0],[6,1],[4,5],[9,8,1],[7],[7],[2],[3],[3]] [[7,5],[6,4,3,2],[9,8,6,3,7,1],[10,9,8,6,4,2,7,1],[3,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[3,2],[3],[],[]] s_14A_85 = some [] := by rfl
private lemma n_14A_85 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[7,5,0],[10,4,0],[12,11,0],[6,2,0],[6,1],[4,5],[9,8,1],[7],[7],[2],[3],[3]] [[7,5],[6,4,3,2],[9,8,6,3,7,1],[10,9,8,6,4,2,7,1],[3,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[3,2],[3],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_85

private def s_14A_86 : List Nat := [
  9,0,7,1,1,7,8,4,0,1,5,2,9,1,8,7,1,0,4,2,1,7,8,4,2,0,3,1,7,8,4,2,0,3,13,2,13,1,0,4,8,7,1,5,0,
  0,1,0,0,4,0,0,2,0,0,3,0,0,3,1,9,8,4,0,1,5,0,9,8,0,9,7,1,9,7,1,0,4,2,1,9,7,8,4,0,3,1,9,7,8,
  4,0,3,2,9,1,7,8,4,2,0,3,1,7,8,4,2,0,3,8,0,4,2,2,10,0,2,4,1,2,4,0,1,7,8,1,2,0,1,5,6,8,0,2,4,
  1,9,7,8,4,0,3,1,9,7,8,4,0,3,1,2,0,4,8,7,9,0,4,2,1,7,9,10,2,0,3,1,7,9,10,2,0,3,0,7,9,1,7,8,4,
  2,0,3,1,7,8,4,2,0,3,9]
private theorem hc_14A_86 : checkStream 14 300 13 [[4,3,2,1],[7,5,0],[10,4,0],[12,11,0],[8,2,0],[6,1],[5],[9,8,1],[4,7],[7],[2],[3],[3]] [[7,5],[6,4,3,2],[9,8,6,3,7,1],[10,9,8,6,4,2,7,1],[6,3,7,1],[0],[4,3,2,7,1],[6,4,3,2,0],[3,2],[3,2],[3],[],[]] s_14A_86 = some [] := by rfl
private lemma n_14A_86 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[7,5,0],[10,4,0],[12,11,0],[8,2,0],[6,1],[5],[9,8,1],[4,7],[7],[2],[3],[3]] [[7,5],[6,4,3,2],[9,8,6,3,7,1],[10,9,8,6,4,2,7,1],[6,3,7,1],[0],[4,3,2,7,1],[6,4,3,2,0],[3,2],[3,2],[3],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_86

private def s_14A_87 : List Nat := [
  8,0,7,1,1,7,9,4,0,1,5,2,8,1,9,7,1,0,4,2,1,7,9,4,2,0,3,1,7,9,4,2,0,3,13,2,13,1,0,4,9,7,1,5,0,
  0,1,0,0,4,0,0,2,0,0,3,0,0,3,1,8,9,4,0,1,5,0,8,9,0,8,7,1,8,7,1,0,4,2,1,8,7,9,4,0,3,1,8,7,9,
  4,0,3,2,8,1,7,9,4,2,0,3,1,7,9,4,2,0,3,9,0,4,2,2,10,0,2,4,1,2,4,0,1,7,9,1,2,0,1,5,6,9,0,2,4,
  1,8,7,9,4,0,3,1,8,7,9,4,0,3,1,2,0,4,9,7,8,0,4,2,1,7,8,10,2,0,3,1,7,8,10,2,0,3,0,7,8,1,7,9,4,
  2,0,3,1,7,9,4,2,0,3,8]
private theorem hc_14A_87 : checkStream 14 300 13 [[4,3,2,1],[7,5,0],[10,4,0],[12,11,0],[9,2,0],[6,1],[5],[9,8,1],[7],[4,7],[2],[3],[3]] [[7,5],[6,4,3,2],[9,8,6,3,7,1],[10,9,8,6,4,2,7,1],[8,6,3,7,1],[0],[4,3,2,7,1],[6,4,3,2,0],[4,3,2],[3,2],[3],[],[]] s_14A_87 = some [] := by rfl
private lemma n_14A_87 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[7,5,0],[10,4,0],[12,11,0],[9,2,0],[6,1],[5],[9,8,1],[7],[4,7],[2],[3],[3]] [[7,5],[6,4,3,2],[9,8,6,3,7,1],[10,9,8,6,4,2,7,1],[8,6,3,7,1],[0],[4,3,2,7,1],[6,4,3,2,0],[4,3,2],[3,2],[3],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_87

private def s_14A_88 : List Nat := [
  6,0,5,1,2,6,0,8,7,1,8,7,1,0,4,2,2,8,0,7,1,1,6,11,3,0,1,7,1,6,5,1,0,4,2,2,9,0,7,1,1,7,8,11,3,
  0,2,0,7,8,1,7,1,5,6,11,3,1,7,8,11,3,0,4,1,7,1,5,6,11,3,1,6,5,1,0,2,4,2,8,0,7,1,1,6,12,3,0,1,7,
  1,6,5,1,0,4,2,1,7,1,5,6,12,3,2,9,0,7,1,1,7,8,12,3,0,2,1,7,1,5,6,12,3,0,7,8,1,7,8,12,3,0,4,1,6,
  5,1,0,2,4,1,8,7,1,0,2,4,2,6,1,9,7,1,0,4,2,2,9,0,7,1,1,6,11,3,0,1,7,1,6,5,1,0,4,2,2,8,0,7,1,
  1,7,9,11,3,0,2,0,7,9,1,7,1,5,6,11,3,1,7,9,11,3,0,4,1,7,1,5,6,11,3,1,6,5,1,0,2,4,2,9,0,7,1,1,6,
  12,3,0,1,7,1,6,5,1,0,4,2,1,7,1,5,6,12,3,2,8,0,7,1,1,7,9,12,3,0,2,1,7,1,5,6,12,3,0,7,9,1,7,9,12,
  3,0,4,1,6,5,1,0,2,4,1,9,7,1,0,2,4,2,6,2,11,2,10,0,2,4,1,2,0,11,6,5,1,1,6,11,3,0,1,7,1,6,11,3,0,
  1,7,1,6,5,1,0,11,3,0,2,4,1,6,10,2,4,0,1,1,6,10,2,0,1,7,1,6,10,2,0,1,7,1,6,5,1,0,4,2,1,6,10,2,4,
  0,3,1,6,5,1,0,2,4,2,12,2,10,0,2,4,1,2,0,12,6,5,1,1,6,12,3,0,1,7,1,6,12,3,0,1,7,1,6,5,1,0,12,3,0,
  2,4,1,6,10,2,4,0,1,1,6,10,2,0,1,7,1,6,10,2,0,1,7,1,6,5,1,0,4,2,1,6,10,2,4,0,3,1,6,5,1,0,2,4,2,
  10,0,2,4,1,2,4,13,6,5,1,1,6,13,4,0,1,7,1,6,13,4,0,1,7,1,6,13,4,2,0,3,1,6,13,4,2,0,3,0,2,4,2,6,0,
  11,3,2,11,2,12,0,3,11,1,3,0,11,6,5,1,1,3,11,6,5,1,7,1,3,11,6,5,1,7,1,3,11,6,13,4,2,1,3,11,0,1,5,6,1,
  6,13,4,2,0,1,1,6,13,4,0,1,7,1,6,13,4,0,1,7,1,6,5,1,0,4,2,1,6,13,4,2,0,3,1,6,5,1,0,2,4,2,6,2,12,
  2,11,0,3,12,1,3,0,12,6,5,1,1,3,12,6,5,1,7,1,3,12,6,5,1,7,1,3,12,6,13,4,2,1,3,12,0,1,5,6,1,6,13,4,2,
  0,1,1,6,13,4,0,1,7,1,6,13,4,0,1,7,1,6,5,1,0,4,2,1,6,13,4,2,0,3,1,6,5,1,0,2,4,2,6]
private theorem hc_14A_88 : checkStream 14 300 14 [[4,3,2,1],[7,5,0],[10,4,0],[12,11,0],[13,2,0],[6,1],[5],[9,8,1],[7],[7],[2],[3],[3],[4]] [[7,5],[6,4,3,2],[9,8,6,3,7,1],[10,9,8,6,4,2,7,1],[12,11,10,9,8,6,3,7,1],[0],[4,3,2,7,1],[6,4,3,2,0],[4,3,2],[4,3,2],[4,3],[4],[4],[]] s_14A_88 = some [] := by rfl
private lemma n_14A_88 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[7,5,0],[10,4,0],[12,11,0],[13,2,0],[6,1],[5],[9,8,1],[7],[7],[2],[3],[3],[4]] [[7,5],[6,4,3,2],[9,8,6,3,7,1],[10,9,8,6,4,2,7,1],[12,11,10,9,8,6,3,7,1],[0],[4,3,2,7,1],[6,4,3,2,0],[4,3,2],[4,3,2],[4,3],[4],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_88

private lemma n_14A_89 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[7,5,0],[10,4,0],[12,11,0],[2,0],[6,1],[5],[9,8,1],[7],[7],[2],[3],[3]] [[7,5],[6,4,3,2],[9,8,6,3,7,1],[10,9,8,6,4,2,7,1],[3,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[3,2],[3],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [6,8,9,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_14A_85 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_86 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_87 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14A_88 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14A_90 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[7,5,0],[10,4,0],[11,0],[2,0],[6,1],[5],[9,8,1],[7],[7],[2],[3]] [[7,5],[6,4,3,2],[9,8,6,3,7,1],[10,9,8,6,4,2,7,1],[3,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[3,2],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14A_89 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14A_91 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[7,5,0],[10,4,0],[0],[2,0],[6,1],[5],[9,8,1],[7],[7],[2]] [[7,5],[6,4,3,2],[9,8,6,3,7,1],[2,7,1],[7,1],[0],[2,7,1],[6,4,3,2,0],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,8,9,10]) rfl (
    StepProof.c4 0 2 rfl (
    StepProof.sub (fun hs' => n_14A_82 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_83 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_84 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14A_90 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14A_92 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,5,0],[4,0],[0],[2,0],[6,1],[5],[9,8,1],[7],[7]] [[7,5],[6,4,3,2],[3,7,1],[2,7,1],[7,1],[0],[7,1],[6,4,3,2,0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [6,8,9]) rfl (
    StepProof.sub (fun hs' => n_14A_79 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_80 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_81 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14A_91 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    ))

private def s_14A_93 : List Nat := [
  3,2,3,0,0,2,1,0,2,6,5,1,7,1,0,2,6,5,1,7,4,0,0,2,1,0,2,6,5,1,7,1,0,2,6,5,1,7,0,0,3,2,2,10,0,
  3,4,1,3,0,1,7,8,2,1,3,0,2,6,5,1,1,3,0,1,5,6,2,1,3,4,0,2,8,7,0,3,4,10,6,0,5,1,2,9,0,7,1,2,9,
  1,7,8,2,0,3,4,1,7,1,0,4,3,10,1,7,1,0,4,3,10,1,7,8,2,0,3,4,1,7,1,0,4,3,10,1,7,1,0,4,3,10,1,5,1,
  0,2,8,7,1,2,8,7,1,0,4,1,5,1,0,4,3,10,1,5,1,0,4,3,10,2,10,0,3,4,1,3,0,1,7,9,2,1,3,0,2,6,5,1,1,
  3,4,0,2,9,7,1,3,0,1,5,6,2,0,3,4,10,6,0,5,1,1,5,1,0,2,9,7,2,8,0,7,1,2,8,1,7,9,2,0,3,4,1,7,1,
  0,4,3,10,1,7,1,0,4,3,10,1,7,9,2,0,3,4,1,7,1,0,4,3,10,1,7,1,0,4,3,10,1,2,9,7,1,0,4,1,5,1,0,4,3,
  10,1,5,1,0,4,3,10,0,0,3,0,0,4,10,0,3,4,2,10,1,3,0,2,6,5,1,2,8,0,7,1,1,10,3,4,0,1,7,1,10,6,2,0,3,
  4,1,10,6,5,1,0,2,9,0,7,1,0,7,8,1,7,8,10,3,0,4,1,7,8,10,3,0,2,0,7,8,2,8,0,7,1,1,7,1,0,2,6,10,1,
  7,9,10,3,0,4,1,7,9,10,3,0,2,8,0,3,4,0,6,2,13,0,10,3,2,11,0,4,3,1,4,0,2,6,5,1,1,4,0,3,10,13,7,1,4,
  0,3,10,13,7,1,4,0,1,5,6,2,1,4,0,1,5,6,10,1,10,3,4,0,1,7,1,10,3,4,0,1,7,1,10,6,2,0,3,4,1,10,6,5,1,
  0,2,1,3,0,2,6,5,1,2,9,0,7,1,1,7,8,10,3,0,2,1,7,1,0,4,3,10,0,7,8,1,7,8,10,3,0,4,1,7,8,10,3,0,2,
  9,2,8,0,7,1,1,7,9,10,3,0,2,1,7,1,0,4,3,10,1,7,9,10,3,0,4,1,7,9,10,3,0,2,8,0,3,4,1,3,0,1,5,6,2,
  10,0,0,2,1,0,2,6,5,1,7,1,0,2,6,5,1,7,3,4,0,0,2,1,0,2,6,5,1,7,1,0,2,6,5,1,7,0,0,3,0,0,3,4,2,
  2,6,0,5,1,2,9,0,7,1,2,9,1,7,8,6,2,0,3,1,7,8,6,2,0,3,1,7,8,6,2,0,4,1,7,8,6,2,0,4,1,7,8,6,2,
  0,3,1,7,8,6,2,0,3,1,7,8,6,2,0,4,1,7,8,6,2,0,4,1,5,1,0,2,8,7,1,2,8,7,1,0,3,1,2,8,7,1,0,3,1,
  2,8,7,1,0,4,1,2,8,7,1,0,4,2,6,0,5,1,1,5,1,0,2,9,7,2,8,0,7,1,2,8,1,7,9,6,2,0,3,1,7,9,6,2,0,
  3,1,7,9,6,2,0,4,1,7,9,6,2,0,4,1,7,9,6,2,0,3,1,7,9,6,2,0,3,1,7,9,6,2,0,4,1,7,9,6,2,0,4,1,2,
  9,7,1,0,3,1,2,9,7,1,0,3,1,2,9,7,1,0,4,1,2,9,7,1,0,4,0,0,3,0,0,3,0,0,4,0,0,4]
private theorem hc_14A_93 : checkStream 14 300 10 [[4,3,2,1],[7,5,0],[6,0],[0],[0],[6,1],[2,5],[9,8,1],[7],[7]] [[7,5],[6,4,3,2],[4,3,7,1],[2,7,1],[2,7,1],[0],[7,1],[6,4,3,2,0],[],[]] s_14A_93 = some [] := by rfl
private lemma n_14A_93 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,5,0],[6,0],[0],[0],[6,1],[2,5],[9,8,1],[7],[7]] [[7,5],[6,4,3,2],[4,3,7,1],[2,7,1],[2,7,1],[0],[7,1],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_93

private def s_14A_94 : List Nat := [
  2,0,8,7,3,2,3,1,0,2,8,7,1,5,0,0,2,2,4,1,0,2,8,7,1,5,0,0,2,0,0,3,0,0,2,6,0,5,1,1,5,1,0,3,9,
  7,1,5,1,0,2,8,7,2,6,1,5,1,7,9,3,4,9,0,3,4,1,7,1,5,6,10,2,1,3,0,1,7,8,2,0,3,4,1,3,4,0,1,5,6,
  10,1,2,8,7,9,3,4,0,2,8,1,2,0,4,3,9,7,1,2,8,7,1,0,4,1,2,8,7,1,5,6,1,6,5,1,0,3,9,1,5,1,7,9,3,
  4,6,10,1,2,8,7,9,3,4,0,2,8,1,2,0,4,3,9,7,1,2,8,7,1,0,3,1,2,8,7,1,0,4,1,2,8,7,1,5,6,1,2,8,7,
  1,5,6,0,0,2,4,1,0,2,8,7,1,5,0,0,2,2,6,0,5,1,1,5,1,0,4,9,7,1,5,1,0,2,8,7,2,6,1,5,1,7,9,4,3,
  9,0,4,3,1,7,1,5,6,10,2,1,4,0,1,7,8,2,0,4,3,1,4,3,0,1,5,6,10,1,2,8,7,9,4,3,0,2,8,1,2,0,3,4,9,
  7,1,2,8,7,1,0,3,1,2,8,7,1,5,6,1,6,5,1,0,4,9,1,5,1,7,9,4,3,6,10,1,2,8,7,9,4,3,0,2,8,1,2,0,3,
  4,9,7,1,2,8,7,1,0,4,1,2,8,7,1,0,3,1,2,8,7,1,5,6,1,2,8,7,1,5,6,0,0,2,0,0,3,9,0,7,1,1,7,8,2,
  0,1,5,2,9,0,8,2,1,7,8,2,0,4,3,1,7,8,2,0,3,4,11,0,3,4,2,11,1,3,4,0,2,8,9,1,3,4,0,1,7,9,1,3,0,
  1,7,8,2,0,3,4,1,3,0,1,7,8,9,1,3,4,0,2,8,9,1,3,4,0,1,7,9,1,3,0,1,7,8,2,0,3,4,1,3,0,1,7,8,9,
  2,8,0,7,1,1,2,10,9,7,1,5,0,7,9,1,7,9,10,2,0,3,1,7,9,10,2,0,4,9,1,7,8,2,0,4,3,1,7,8,2,0,3,4,0,
  7,8,1,7,8,2,0,4,3,1,7,8,2,0,3,4,9,1,0,2,8,7,1,5,0,0,2,2,3,0,0,2,4,1,0,2,8,7,1,5,0,0,2,0,0,
  3,0,0,2,0,0,3,4,10,2,10,1,0,2,8,7,1,5,0,0,1,0,0,2,0,0,3,0,0,3,0,0,4,0,0,4,2,10,0,2,8,2,6,0,5,
  1,0,10,2,1,5,1,0,2,8,7,1,10,2,8,7,9,3,1,10,8,7,1,0,4,1,10,8,7,1,0,4,1,2,8,7,1,0,3,1,2,0,1,7,9,
  3,1,2,8,7,1,0,4,1,2,8,7,1,0,4,0,2,8,2,10,0,8,7,1,2,0,1,7,9,3,1,2,8,7,1,0,4,1,2,8,7,1,0,4,1,
  2,8,7,1,0,3,1,2,0,1,7,9,3,1,2,8,7,1,0,4,1,2,8,7,1,0,4,0,0,2,3,4,1,0,2,8,7,1,5,0,0,2,2,4,0,
  0,2,0,0,3,0,0,3,10,2,10,1,0,2,8,7,1,5,0,0,1,0,0,2,0,0,4,0,0,3,0,0,3,0,0,4,2,10,0,2,8,2,6,0,5,
  1,0,10,2,1,5,1,0,2,8,7,1,10,8,7,1,0,3,1,10,8,7,1,0,3,1,10,2,8,7,9,4,1,2,8,7,1,0,4,1,2,8,7,1,0,
  3,1,2,8,7,1,0,3,1,2,0,1,7,9,4,0,2,8,2,10,0,8,7,1,2,8,7,1,0,3,1,2,8,7,1,0,3,1,2,0,1,7,9,4,1,
  2,8,7,1,0,4,1,2,8,7,1,0,3,1,2,8,7,1,0,3,1,2,0,1,7,9,4,0,0,2,0,0,3,0,0,3,4]
private theorem hc_14A_94 : checkStream 14 300 10 [[4,3,2,1],[7,5,0],[8,0],[0],[0],[6,1],[5],[9,8,1],[2,7],[7]] [[7,5],[6,4,3,2],[6,4,3,7,1],[2,7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[],[]] s_14A_94 = some [] := by rfl
private lemma n_14A_94 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,5,0],[8,0],[0],[0],[6,1],[5],[9,8,1],[2,7],[7]] [[7,5],[6,4,3,2],[6,4,3,7,1],[2,7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_94

private def s_14A_95 : List Nat := [
  2,3,2,3,1,0,2,9,7,1,5,2,4,1,0,2,9,7,1,5,0,0,3,0,0,2,0,0,2,6,0,5,1,1,5,1,0,2,9,7,1,5,1,0,3,
  8,7,2,6,1,5,1,7,8,3,4,8,0,3,4,1,7,1,5,6,10,2,1,3,0,1,7,9,2,0,3,4,1,3,4,0,1,5,6,10,1,2,9,7,8,
  3,4,0,2,9,1,2,0,4,3,8,7,1,2,9,7,1,0,4,1,2,9,7,1,5,6,1,6,5,1,0,3,8,1,5,1,7,8,3,4,6,10,1,2,9,
  7,8,3,4,0,2,9,1,2,9,7,1,0,3,1,2,0,4,3,8,7,1,2,9,7,1,0,4,1,2,9,7,1,5,6,1,2,9,7,1,5,6,0,0,2,
  0,0,2,4,1,0,2,9,7,1,5,2,6,0,5,1,1,5,1,0,2,9,7,1,5,1,0,4,8,7,2,6,1,5,1,7,8,4,3,8,0,4,3,1,7,
  1,5,6,10,2,1,4,0,1,7,9,2,0,4,3,1,4,3,0,1,5,6,10,1,2,9,7,8,4,3,0,2,9,1,2,0,3,4,8,7,1,2,9,7,1,
  0,3,1,2,9,7,1,5,6,1,6,5,1,0,4,8,1,5,1,7,8,4,3,6,10,1,2,9,7,8,4,3,0,2,9,1,2,9,7,1,0,4,1,2,0,
  3,4,8,7,1,2,9,7,1,0,3,1,2,9,7,1,5,6,1,2,9,7,1,5,6,0,0,2,0,0,2,0,0,3,8,0,7,1,1,7,9,2,0,1,5,
  2,8,0,9,2,1,7,9,2,0,4,3,1,7,9,2,0,3,4,11,0,3,4,2,11,1,3,4,0,2,9,8,1,3,4,0,1,7,8,1,3,0,1,7,9,
  2,0,3,4,1,3,0,1,7,9,8,1,3,4,0,2,9,8,1,3,4,0,1,7,8,1,3,0,1,7,9,2,0,3,4,1,3,0,1,7,9,8,2,8,1,
  7,9,2,0,4,3,1,7,9,2,0,3,4,9,0,7,1,1,2,10,8,7,1,5,0,7,8,1,7,8,10,2,0,3,1,7,8,10,2,0,4,0,7,8,1,
  7,9,2,0,4,3,1,7,9,2,0,3,4,8,1,0,2,9,7,1,5,2,3,0,0,2,0,0,2,4,1,0,2,9,7,1,5,0,0,3,0,0,2,0,0,
  2,0,0,3,4,10,2,10,1,0,2,9,7,1,5,0,0,1,0,0,3,0,0,2,0,0,3,0,0,4,0,0,4,2,10,0,2,9,1,2,9,7,1,0,3,
  2,6,0,5,1,1,5,1,0,2,9,7,0,10,2,1,10,2,9,7,8,3,1,10,9,7,1,0,4,1,10,9,7,1,0,4,1,2,0,1,7,8,3,1,2,
  9,7,1,0,4,1,2,9,7,1,0,4,0,2,9,1,2,9,7,1,0,3,2,10,1,2,0,1,7,8,3,1,2,9,7,1,0,4,1,2,9,7,1,0,4,
  1,2,0,1,7,8,3,1,2,9,7,1,0,4,1,2,9,7,1,0,4,0,0,2,0,0,2,3,4,1,0,2,9,7,1,5,2,4,0,0,2,0,0,2,0,
  0,3,0,0,3,10,2,10,1,0,2,9,7,1,5,0,0,1,0,0,4,0,0,2,0,0,3,0,0,3,0,0,4,2,10,0,2,9,1,2,9,7,1,0,4,
  2,6,0,5,1,1,5,1,0,2,9,7,0,10,2,1,10,9,7,1,0,3,1,10,9,7,1,0,3,1,10,2,9,7,8,4,1,2,9,7,1,0,3,1,2,
  9,7,1,0,3,1,2,0,1,7,8,4,0,2,9,1,2,9,7,1,0,4,2,10,1,2,9,7,1,0,3,1,2,9,7,1,0,3,1,2,0,1,7,8,4,
  1,2,9,7,1,0,3,1,2,9,7,1,0,3,1,2,0,1,7,8,4,0,0,2,0,0,2,0,0,3,0,0,3,4]
private theorem hc_14A_95 : checkStream 14 300 10 [[4,3,2,1],[7,5,0],[9,0],[0],[0],[6,1],[5],[9,8,1],[7],[2,7]] [[7,5],[6,4,3,2],[8,6,4,3,7,1],[2,7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[]] s_14A_95 = some [] := by rfl
private lemma n_14A_95 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,5,0],[9,0],[0],[0],[6,1],[5],[9,8,1],[7],[2,7]] [[7,5],[6,4,3,2],[8,6,4,3,7,1],[2,7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_95

private def s_14A_96 : List Nat := [
  4,0,0,3,1,0,3,6,5,1,7,1,0,3,6,5,1,7,0,0,2,0,0,2,12,0,4,3,0,4,3,1,4,0,3,6,5,1,1,4,3,6,5,1,7,
  1,4,3,6,5,1,7,2,12,0,10,2,6,0,3,4,2,8,0,6,3,1,6,3,4,0,1,7,1,6,5,1,0,4,12,1,6,3,4,12,10,2,1,6,3,
  0,2,10,12,2,8,0,7,1,1,7,1,0,4,3,6,1,7,1,0,3,4,12,1,7,9,6,3,0,2,1,7,1,0,2,10,12,1,5,1,0,3,4,12,1,
  3,0,4,12,10,2,1,3,4,0,2,10,12,2,12,6,0,3,4,2,8,0,6,3,1,6,3,4,0,1,7,1,6,3,4,12,11,2,1,6,5,1,0,4,12,
  1,6,3,0,2,11,12,2,8,0,7,1,1,7,1,0,4,3,6,1,7,9,6,3,0,2,1,7,1,0,3,4,12,1,7,1,0,2,11,12,1,3,0,4,12,
  11,2,1,5,1,0,3,4,12,1,3,4,0,2,11,12,12]
private theorem hc_14A_96 : checkStream 14 300 12 [[4,3,2,1],[7,5,0],[11,10,0],[6,4,0],[3,0],[6,1],[3,5],[9,8,1],[7],[7],[2],[2]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[2,7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[2],[],[]] s_14A_96 = some [] := by rfl
private lemma n_14A_96 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[7,5,0],[11,10,0],[6,4,0],[3,0],[6,1],[3,5],[9,8,1],[7],[7],[2],[2]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[2,7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_96

private def s_14A_97 : List Nat := [
  4,1,0,3,8,7,1,5,0,0,3,2,8,0,3,4,1,3,4,9,7,1,5,0,3,4,1,7,9,4,3,0,2,1,7,9,4,3,0,2,9,0,4,3,1,
  4,3,8,7,1,5,1,7,8,3,4,0,2,1,7,8,3,4,0,2,0,7,8,12,0,8,3,1,8,3,4,0,1,5,2,12,1,7,8,3,4,0,2,1,7,
  8,3,4,0,2,0,7,9,1,8,7,9,4,0,2,1,8,7,9,4,0,2,1,8,3,0,1,7,9,0,0,2,0,0,2,9,0,7,1,1,7,8,3,0,1,
  5,2,9,1,7,8,3,4,0,2,1,7,8,3,4,0,2,1,8,7,1,0,3,4,13,2,13,1,0,3,8,7,1,5,0,0,1,0,0,3,0,0,2,0,0,
  2,0,0,4,1,9,8,3,0,1,5,0,9,8,0,9,7,1,9,7,8,3,0,2,1,9,7,8,3,0,2,1,9,7,1,0,3,4,1,7,8,3,4,0,2,
  1,7,8,3,4,0,2,2,9,8,0,3,4,2,12,0,4,3,1,4,3,0,1,7,8,1,4,0,1,5,6,8,0,4,3,1,9,7,8,3,0,2,1,9,7,
  8,3,0,2,1,4,0,3,8,7,9,1,7,9,12,4,0,2,1,7,9,12,4,0,2,0,3,4,0,7,9,9]
private theorem hc_14A_97 : checkStream 14 300 12 [[4,3,2,1],[7,5,0],[11,10,0],[8,4,0],[3,0],[6,1],[5],[9,8,1],[3,7],[7],[2],[2]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[6,2,7,1],[2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[2],[2],[],[]] s_14A_97 = some [] := by rfl
private lemma n_14A_97 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[7,5,0],[11,10,0],[8,4,0],[3,0],[6,1],[5],[9,8,1],[3,7],[7],[2],[2]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[6,2,7,1],[2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_97

private def s_14A_98 : List Nat := [
  4,1,0,3,9,7,1,5,2,8,0,4,3,1,4,3,9,7,1,5,0,4,3,1,7,9,3,4,0,2,1,7,9,3,4,0,2,9,0,3,4,1,3,4,8,
  7,1,5,1,7,8,4,3,0,2,1,7,8,4,3,0,2,0,7,8,12,0,8,4,1,8,4,3,0,1,5,2,12,1,7,8,4,3,0,2,1,7,8,4,3,
  0,2,0,7,9,1,8,7,9,3,0,2,1,8,7,9,3,0,2,1,8,4,0,1,7,9,0,0,3,0,0,2,0,0,2,8,0,7,1,1,7,9,3,0,1,
  5,2,8,1,7,9,3,4,0,2,1,7,9,3,4,0,2,1,9,7,1,0,3,4,13,2,13,1,0,3,9,7,1,5,0,0,1,0,0,3,0,0,2,0,0,
  2,0,0,4,1,8,9,3,0,1,5,0,8,9,0,8,7,1,8,7,9,3,0,2,1,8,7,9,3,0,2,1,8,7,1,0,3,4,1,7,9,3,4,0,2,
  1,7,9,3,4,0,2,2,8,9,0,3,4,2,12,0,4,3,1,4,3,0,1,7,9,1,4,0,1,5,6,9,0,4,3,1,8,7,9,3,0,2,1,8,7,
  9,3,0,2,1,4,0,3,9,7,8,1,7,8,12,4,0,2,1,7,8,12,4,0,2,0,3,4,0,7,8,8]
private theorem hc_14A_98 : checkStream 14 300 12 [[4,3,2,1],[7,5,0],[11,10,0],[9,4,0],[3,0],[6,1],[5],[9,8,1],[7],[3,7],[2],[2]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[8,6,2,7,1],[2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[2],[],[]] s_14A_98 = some [] := by rfl
private lemma n_14A_98 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[7,5,0],[11,10,0],[9,4,0],[3,0],[6,1],[5],[9,8,1],[7],[3,7],[2],[2]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[8,6,2,7,1],[2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_98

private def s_14A_99 : List Nat := [
  12,0,3,4,0,3,4,1,3,0,4,6,5,1,1,3,4,6,5,1,7,1,3,4,6,5,1,7,2,12,0,10,2,6,0,4,3,2,8,0,6,4,1,6,4,
  3,0,1,7,1,6,5,1,0,3,12,1,6,4,3,12,10,2,1,6,4,0,2,10,12,2,8,0,7,1,1,7,1,0,3,4,6,1,7,1,0,4,3,12,1,
  7,9,6,4,0,2,1,7,1,0,2,10,12,1,5,1,0,4,3,12,1,4,0,3,12,10,2,1,4,3,0,2,10,12,2,12,6,0,4,3,2,8,0,6,4,
  1,6,4,3,0,1,7,1,6,4,3,12,11,2,1,6,5,1,0,3,12,1,6,4,0,2,11,12,2,8,0,7,1,1,7,1,0,3,4,6,1,7,9,6,4,
  0,2,1,7,1,0,4,3,12,1,7,1,0,2,11,12,1,4,0,3,12,11,2,1,5,1,0,4,3,12,1,4,3,0,2,11,12,12]
private theorem hc_14A_99 : checkStream 14 300 13 [[4,3,2,1],[7,5,0],[11,10,0],[12,4,0],[6,3,0],[6,1],[4,5],[9,8,1],[7],[7],[2],[2],[3]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[11,10,9,8,6,2,7,1],[2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[3,2],[3],[3],[]] s_14A_99 = some [] := by rfl
private lemma n_14A_99 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[7,5,0],[11,10,0],[12,4,0],[6,3,0],[6,1],[4,5],[9,8,1],[7],[7],[2],[2],[3]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[11,10,9,8,6,2,7,1],[2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[3,2],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_99

private def s_14A_100 : List Nat := [
  9,0,7,1,1,7,8,4,0,1,5,2,9,1,7,8,4,3,0,2,1,7,8,4,3,0,2,1,8,7,1,0,4,3,13,2,13,1,0,4,8,7,1,5,0,
  0,1,0,0,4,0,0,2,0,0,2,0,0,3,1,9,8,4,0,1,5,0,9,8,0,9,7,1,9,7,8,4,0,2,1,9,7,8,4,0,2,1,9,7,1,
  0,4,3,1,7,8,4,3,0,2,1,7,8,4,3,0,2,2,9,8,0,4,3,2,12,0,3,4,1,3,4,0,1,7,8,1,3,0,1,5,6,8,0,3,4,
  1,9,7,8,4,0,2,1,9,7,8,4,0,2,1,3,0,4,8,7,9,1,7,9,12,3,0,2,1,7,9,12,3,0,2,0,4,3,0,7,9,9]
private theorem hc_14A_100 : checkStream 14 300 13 [[4,3,2,1],[7,5,0],[11,10,0],[12,4,0],[8,3,0],[6,1],[5],[9,8,1],[4,7],[7],[2],[2],[3]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[11,10,9,8,6,2,7,1],[6,2,7,1],[0],[4,3,2,7,1],[6,4,3,2,0],[3,2],[3,2],[3],[3],[]] s_14A_100 = some [] := by rfl
private lemma n_14A_100 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[7,5,0],[11,10,0],[12,4,0],[8,3,0],[6,1],[5],[9,8,1],[4,7],[7],[2],[2],[3]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[11,10,9,8,6,2,7,1],[6,2,7,1],[0],[4,3,2,7,1],[6,4,3,2,0],[3,2],[3,2],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_100

private def s_14A_101 : List Nat := [
  8,0,7,1,1,7,9,4,0,1,5,2,8,1,7,9,4,3,0,2,1,7,9,4,3,0,2,1,9,7,1,0,4,3,13,2,13,1,0,4,9,7,1,5,0,
  0,1,0,0,4,0,0,2,0,0,2,0,0,3,1,8,9,4,0,1,5,0,8,9,0,8,7,1,8,7,9,4,0,2,1,8,7,9,4,0,2,1,8,7,1,
  0,4,3,1,7,9,4,3,0,2,1,7,9,4,3,0,2,2,8,9,0,4,3,2,12,0,3,4,1,3,4,0,1,7,9,1,3,0,1,5,6,9,0,3,4,
  1,8,7,9,4,0,2,1,8,7,9,4,0,2,1,3,0,4,9,7,8,1,7,8,12,3,0,2,1,7,8,12,3,0,2,0,4,3,0,7,8,8]
private theorem hc_14A_101 : checkStream 14 300 13 [[4,3,2,1],[7,5,0],[11,10,0],[12,4,0],[9,3,0],[6,1],[5],[9,8,1],[7],[4,7],[2],[2],[3]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[11,10,9,8,6,2,7,1],[8,6,2,7,1],[0],[4,3,2,7,1],[6,4,3,2,0],[4,3,2],[3,2],[3],[3],[]] s_14A_101 = some [] := by rfl
private lemma n_14A_101 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[7,5,0],[11,10,0],[12,4,0],[9,3,0],[6,1],[5],[9,8,1],[7],[4,7],[2],[2],[3]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[11,10,9,8,6,2,7,1],[8,6,2,7,1],[0],[4,3,2,7,1],[6,4,3,2,0],[4,3,2],[3,2],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_101

private def s_14A_102 : List Nat := [
  6,0,5,1,2,6,0,8,7,2,8,0,7,1,1,6,10,2,0,1,7,2,9,0,7,1,0,7,8,1,7,1,5,6,10,2,1,7,8,10,2,0,3,1,7,
  8,10,2,0,4,1,7,1,5,6,10,2,1,6,5,1,0,4,3,1,6,5,1,0,3,4,2,8,0,7,1,1,6,11,2,0,1,7,1,7,1,5,6,11,2,
  2,9,0,7,1,1,7,1,5,6,11,2,0,7,8,1,7,8,11,2,0,3,1,7,8,11,2,0,4,1,6,5,1,0,4,3,1,6,5,1,0,3,4,1,8,
  7,1,0,4,3,1,8,7,1,0,3,4,2,6,2,9,0,7,1,1,6,10,2,0,1,7,2,8,0,7,1,0,7,9,1,7,1,5,6,10,2,1,7,9,10,
  2,0,3,1,7,9,10,2,0,4,1,7,1,5,6,10,2,1,6,5,1,0,4,3,1,6,5,1,0,3,4,2,9,0,7,1,1,6,11,2,0,1,7,1,7,
  1,5,6,11,2,2,8,0,7,1,1,7,1,5,6,11,2,0,7,9,1,7,9,11,2,0,3,1,7,9,11,2,0,4,1,6,5,1,0,4,3,1,6,5,1,
  0,3,4,1,9,7,1,0,4,3,1,9,7,1,0,3,4,2,6,0,10,2,2,10,2,11,0,2,10,1,2,0,10,6,5,1,1,2,10,6,5,1,7,1,2,
  10,6,5,1,7,1,2,10,0,1,5,6,1,2,10,6,12,3,4,1,6,12,3,4,0,1,1,6,12,3,0,1,7,1,6,12,3,0,1,7,1,6,12,3,4,
  0,2,1,6,5,1,0,4,3,1,6,5,1,0,3,4,2,10,2,11,0,2,10,1,2,0,10,6,5,1,1,2,10,6,5,1,7,1,2,10,6,5,1,7,1,
  2,10,6,13,4,3,1,2,10,0,1,5,6,1,6,13,4,3,0,1,1,6,13,4,0,1,7,1,6,13,4,0,1,7,1,6,13,4,3,0,2,1,6,5,1,
  0,4,3,1,6,5,1,0,3,4,2,6,2,11,2,10,0,2,11,1,2,0,11,6,5,1,1,2,11,6,5,1,7,1,2,11,6,5,1,7,1,2,11,0,1,
  5,6,1,2,11,6,12,3,4,1,6,12,3,4,0,1,1,6,12,3,0,1,7,1,6,12,3,0,1,7,1,6,12,3,4,0,2,1,6,5,1,0,4,3,1,
  6,5,1,0,3,4,2,11,2,10,0,2,11,1,2,0,11,6,5,1,1,2,11,6,5,1,7,1,2,11,6,5,1,7,1,2,11,6,13,4,3,1,2,11,0,
  1,5,6,1,6,13,4,3,0,1,1,6,13,4,0,1,7,1,6,13,4,0,1,7,1,6,13,4,3,0,2,1,6,5,1,0,4,3,1,6,5,1,0,3,4,
  2,6,2,12,0,3,4,1,3,4,13,6,5,1,1,6,13,4,0,1,7,1,6,13,4,0,1,7,1,6,13,4,3,0,2,1,6,13,4,3,0,2,0,3,4,
  2,6]
private theorem hc_14A_102 : checkStream 14 300 14 [[4,3,2,1],[7,5,0],[11,10,0],[12,4,0],[13,3,0],[6,1],[5],[9,8,1],[7],[7],[2],[2],[3],[4]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[11,10,9,8,6,2,7,1],[12,11,10,9,8,6,2,7,1],[0],[4,3,2,7,1],[6,4,3,2,0],[4,3,2],[4,3,2],[4,3],[4,3],[4],[]] s_14A_102 = some [] := by rfl
private lemma n_14A_102 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[7,5,0],[11,10,0],[12,4,0],[13,3,0],[6,1],[5],[9,8,1],[7],[7],[2],[2],[3],[4]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[11,10,9,8,6,2,7,1],[12,11,10,9,8,6,2,7,1],[0],[4,3,2,7,1],[6,4,3,2,0],[4,3,2],[4,3,2],[4,3],[4,3],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_102

private lemma n_14A_103 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[7,5,0],[11,10,0],[12,4,0],[3,0],[6,1],[5],[9,8,1],[7],[7],[2],[2],[3]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[11,10,9,8,6,2,7,1],[2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[3,2],[3],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [6,8,9,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_14A_99 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_100 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_101 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14A_102 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14A_104 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[7,5,0],[11,10,0],[4,0],[3,0],[6,1],[5],[9,8,1],[7],[7],[2],[2]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[2,7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [6,8,9,10,11]) rfl (
    StepProof.sub (fun hs' => n_14A_96 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_97 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_98 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14A_103 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_14A_105 : List Nat := [
  4,0,0,3,1,0,3,6,5,1,7,1,0,3,6,5,1,7,0,0,2,0,0,2,4,3,2,6,0,5,1,2,9,0,7,1,2,9,1,7,8,6,3,0,2,
  1,7,8,6,3,0,2,1,7,8,6,3,0,4,1,7,8,6,3,0,4,1,7,8,6,3,0,2,1,7,8,6,3,0,2,1,7,8,6,3,0,4,1,7,8,
  6,3,0,4,1,5,1,0,3,8,7,1,3,8,7,1,0,2,1,3,8,7,1,0,2,1,3,8,7,1,0,4,1,3,8,7,1,0,4,2,6,0,5,1,1,
  5,1,0,3,9,7,2,8,0,7,1,2,8,1,7,9,6,3,0,2,1,7,9,6,3,0,2,1,7,9,6,3,0,4,1,7,9,6,3,0,4,1,7,9,6,
  3,0,2,1,7,9,6,3,0,2,1,7,9,6,3,0,4,1,7,9,6,3,0,4,1,3,9,7,1,0,2,1,3,9,7,1,0,2,1,3,9,7,1,0,4,
  1,3,9,7,1,0,4,0,0,2,0,0,2,0,0,4,0,0,4]
private theorem hc_14A_105 : checkStream 14 300 12 [[4,3,2,1],[7,5,0],[11,10,0],[6,0],[0],[6,1],[3,5],[9,8,1],[7],[7],[2],[2]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[4,2,7,1],[3,2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[2],[],[]] s_14A_105 = some [] := by rfl
private lemma n_14A_105 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[7,5,0],[11,10,0],[6,0],[0],[6,1],[3,5],[9,8,1],[7],[7],[2],[2]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[4,2,7,1],[3,2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_105

private def s_14A_106 : List Nat := [
  3,0,8,7,0,0,2,0,0,2,4,1,0,3,8,7,1,5,0,0,3,2,4,0,0,2,0,0,2,0,0,3,12,2,12,1,0,3,8,7,1,5,0,0,1,
  0,0,3,0,0,4,0,0,2,0,0,2,0,0,4,2,12,0,3,8,2,6,0,5,1,0,12,3,1,5,1,0,3,8,7,1,12,8,7,1,0,2,1,12,8,
  7,1,0,2,1,12,3,8,7,9,4,1,3,8,7,1,0,4,1,3,8,7,1,0,2,1,3,8,7,1,0,2,1,3,0,1,7,9,4,0,3,8,2,12,0,
  8,7,1,3,8,7,1,0,2,1,3,8,7,1,0,2,1,3,0,1,7,9,4,1,3,8,7,1,0,4,1,3,8,7,1,0,2,1,3,8,7,1,0,2,1,
  3,0,1,7,9,4,0,0,2,0,0,2,0,0,3,4]
private theorem hc_14A_106 : checkStream 14 300 12 [[4,3,2,1],[7,5,0],[11,10,0],[8,0],[0],[6,1],[5],[9,8,1],[3,7],[7],[2],[2]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[6,4,2,7,1],[3,2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[2],[2],[],[]] s_14A_106 = some [] := by rfl
private lemma n_14A_106 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[7,5,0],[11,10,0],[8,0],[0],[6,1],[5],[9,8,1],[3,7],[7],[2],[2]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[6,4,2,7,1],[3,2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_106

private def s_14A_107 : List Nat := [
  3,0,0,2,0,0,2,4,1,0,3,9,7,1,5,2,4,0,0,3,0,0,2,0,0,2,0,0,3,12,2,12,1,0,3,9,7,1,5,0,0,1,0,0,4,
  0,0,3,0,0,2,0,0,2,0,0,4,2,12,0,3,9,1,3,9,7,1,0,4,2,6,0,5,1,1,5,1,0,3,9,7,0,12,3,1,12,9,7,1,0,
  2,1,12,9,7,1,0,2,1,12,3,9,7,8,4,1,3,9,7,1,0,2,1,3,9,7,1,0,2,1,3,0,1,7,8,4,0,3,9,1,3,9,7,1,0,
  4,2,12,1,3,9,7,1,0,2,1,3,9,7,1,0,2,1,3,0,1,7,8,4,1,3,9,7,1,0,2,1,3,9,7,1,0,2,1,3,0,1,7,8,4,
  0,0,3,0,0,2,0,0,2,0,0,3,4]
private theorem hc_14A_107 : checkStream 14 300 12 [[4,3,2,1],[7,5,0],[11,10,0],[9,0],[0],[6,1],[5],[9,8,1],[7],[3,7],[2],[2]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[8,6,4,2,7,1],[3,2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[2],[],[]] s_14A_107 = some [] := by rfl
private lemma n_14A_107 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[7,5,0],[11,10,0],[9,0],[0],[6,1],[5],[9,8,1],[7],[3,7],[2],[2]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[8,6,4,2,7,1],[3,2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_107

private def s_14A_108 : List Nat := [
  3,4,2,4,2,6,0,5,1,2,9,0,7,1,2,9,1,7,8,6,4,0,2,1,7,8,6,4,0,2,1,7,8,6,4,0,3,1,7,8,6,4,0,3,1,
  7,8,6,4,0,2,1,7,8,6,4,0,2,1,7,8,6,4,0,3,1,7,8,6,4,0,3,1,5,1,0,4,8,7,1,4,8,7,1,0,2,1,4,8,7,
  1,0,2,1,4,8,7,1,0,3,1,4,8,7,1,0,3,2,6,0,5,1,1,5,1,0,4,9,7,2,8,0,7,1,2,8,1,7,9,6,4,0,2,1,7,
  9,6,4,0,2,1,7,9,6,4,0,3,1,7,9,6,4,0,3,1,7,9,6,4,0,2,1,7,9,6,4,0,2,1,7,9,6,4,0,3,1,7,9,6,4,
  0,3,1,4,9,7,1,0,2,1,4,9,7,1,0,2,1,4,9,7,1,0,3,1,4,9,7,1,0,3,0,0,2,0,0,2,0,0,3,0,0,3,2,4,0,
  8,7,0,0,2,0,0,2,0,0,3,0,0,3,2,4,0,0,2,0,0,2,0,0,3,0,0,3,0,0,2,0,0,2,0,0,3,0,0,3]
private theorem hc_14A_108 : checkStream 14 300 13 [[4,3,2,1],[7,5,0],[11,10,0],[12,0],[0],[6,1],[5],[9,8,1],[7],[7],[2],[2],[3]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[11,10,9,8,6,4,2,7,1],[3,2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[3,2],[3],[3],[]] s_14A_108 = some [] := by rfl
private lemma n_14A_108 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[7,5,0],[11,10,0],[12,0],[0],[6,1],[5],[9,8,1],[7],[7],[2],[2],[3]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[11,10,9,8,6,4,2,7,1],[3,2,7,1],[0],[3,2,7,1],[6,4,3,2,0],[3,2],[3,2],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14A_108

private lemma n_14A_109 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[7,5,0],[11,10,0],[0],[0],[6,1],[5],[9,8,1],[7],[7],[2],[2]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[2,7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,8,9,10,11]) rfl (
    StepProof.sub (fun hs' => n_14A_104 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_105 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_106 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_107 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14A_108 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14A_110 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[7,5,0],[10,0],[0],[0],[6,1],[5],[9,8,1],[7],[7],[2]] [[7,5],[6,4,3,2],[9,8,6,4,3,7,1],[2,7,1],[2,7,1],[0],[2,7,1],[6,4,3,2,0],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14A_109 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14A_111 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,5,0],[0],[0],[0],[6,1],[5],[9,8,1],[7],[7]] [[7,5],[6,4,3,2],[7,1],[7,1],[7,1],[0],[7,1],[6,4,3,2,0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,6,8,9]) rfl (
    StepProof.sub (fun hs' => n_14A_78 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_92 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_93 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_94 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_95 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14A_110 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14A_112 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[7,5,0],[0],[0],[0],[6,1],[5],[8,1],[7]] [[7,5],[6,4,3,2],[7,1],[7,1],[7,1],[0],[7,1],[6,4,3,2,0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14A_111 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14A_113 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[7,5,0],[0],[0],[0],[6,1],[5],[1]] [[5],[6,4,3,2],[1],[1],[1],[0],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,2,3,4,6]) rfl (
    StepProof.sub (fun hs' => n_14A_65 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 5 rfl (
    StepProof.nil (fun _ _ hs' => n_14A_112 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14A_114 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 7 [[4,3,2,1],[5,0],[0],[0],[0],[6,1],[5]] [[5],[],[],[],[],[0],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 1) (by omega) (by decide) (cs := [2,3,4,6]) rfl (
    StepProof.sub (fun hs' => n_14A_14 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_29 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_44 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14A_54 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14A_113 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private lemma root_14A {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 7 [[4,3,2,1],[5,0],[0],[0],[0],[6,1],[5]] [[5],[],[],[],[],[0],[]]) : False :=
  n_14A_114 hcard hdegr hdeg3 hno44 hr3 hno hs

private def s_14B_0 : List Nat := [
  6,0,1,2,0,1,0,0,1,0,0,1,2,7,0,2,1,0,2,0,0,2,0,0,5,6,3,2,3,1,0,1,2,7,5,6,1,0,2,1,6,5,7,4,1,
  0,1,2,7,5,6,1,0,2,1,6,5,7,0,0,3,10,0,3,4,1,3,0,2,7,5,6,1,3,0,1,6,5,7,0,3,4,10,8,0,6,1,2,8,1,
  6,1,2,0,3,4,1,6,1,0,4,3,10,1,6,1,0,4,3,10,1,6,1,2,0,3,4,1,6,1,0,4,3,10,1,6,1,0,4,3,10,1,0,1,2,
  7,5,6,1,0,2,1,6,5,7,3,4,1,0,1,2,7,5,6,1,0,2,1,6,5,7,0,0,3,0,0,3,4,8,0,6,1,2,8,1,6,5,7,2,0,
  3,1,6,5,7,2,0,3,1,6,5,7,2,0,4,1,6,5,7,2,0,4,1,6,5,7,2,0,3,1,6,5,7,2,0,3,1,6,5,7,2,0,4,1,6,
  5,7,2,0,4]
private theorem hc_14B_0 : checkStream 14 300 8 [[4,3,2,1],[6,2,0],[7,1,0],[0],[0],[7,6],[1,5],[2,5]] [[5],[4,3],[6,4,3],[2,1],[2,1],[0],[2],[]] s_14B_0 = some [] := by rfl
private lemma n_14B_0 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[6,2,0],[7,1,0],[0],[0],[7,6],[1,5],[2,5]] [[5],[4,3],[6,4,3],[2,1],[2,1],[0],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_0

private def s_14B_1 : List Nat := [
  8,0,2,1,0,2,0,0,2,0,2,8,9,0,8,2,1,8,7,5,6,1,0,1,8,7,5,6,1,0,9,3,2,3,1,0,1,6,7,8,9,1,0,1,6,
  7,8,9,4,1,0,1,6,7,8,9,1,0,1,6,7,8,9,0,0,3,12,0,3,4,1,3,0,1,6,5,7,1,3,0,1,6,7,8,1,3,0,1,2,8,
  9,1,3,0,1,2,8,9,0,3,4,1,0,1,6,7,8,9,1,0,1,6,7,8,9,3,4,1,0,1,6,7,8,9,1,0,1,6,7,8,9,0,0,3,0,
  0,3,8,7,0,6,1,2,3,1,7,5,6,1,2,0,1,7,5,6,1,2,8,1,7,5,6,1,2,8,11,1,3,7,5,6,1,2,0,3,0,1,3,7,5,
  6,1,2,1,3,7,6,1,2,8,1,3,7,6,1,2,8,11,12,0,11,3,1,11,3,7,6,1,0,1,11,3,7,6,1,2,1,11,3,0,1,2,8,1,11,
  3,0,1,2,8,2,12,2,4,1,7,5,6,1,2,0,1,7,5,6,1,2,8,1,7,5,6,1,2,8,11,1,4,7,5,6,1,2,0,4,0,1,4,7,5,
  6,1,2,1,4,7,6,1,2,8,1,4,7,6,1,2,8,11,12,0,11,4,1,11,4,7,6,1,0,1,11,4,7,6,1,2,1,11,4,0,1,2,8,1,11,
  4,0,1,2,8,2,12,1,5,6,1,0,2,8,1,5,6,1,0,2,8,11,2,11,1,7,5,6,1,2,0,1,7,5,6,1,2,0,0,0,2,1,7,5,6,
  1,2,8,1,7,5,6,1,2,8,12,1,11,7,5,6,1,2,0,11,0,0,11,0,1,11,7,5,6,1,2,1,11,7,6,1,2,8,1,11,7,6,1,2,8,
  12,1,7,5,6,1,2,0,1,7,5,6,1,2,0,1,7,5,6,1,0,2,1,7,5,6,1,2,8,1,7,5,6,1,2,8,11,12,1,11,7,5,6,1,2,
  1,11,7,5,6,1,0,1,11,7,5,6,1,0,1,11,7,5,6,1,2,1,11,7,6,1,2,8,1,11,7,6,1,2,8,2,12]
private theorem hc_14B_1 : checkStream 14 300 9 [[4,3,2,1],[6,2,0],[8,1,0],[0],[0],[7,6],[7,1,5],[6,5],[2]] [[6,5],[4,3],[7,6,4,3],[6,2,1],[6,2,1],[0],[4,3,0,2],[2],[]] s_14B_1 = some [] := by rfl
private lemma n_14B_1 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[6,2,0],[8,1,0],[0],[0],[7,6],[7,1,5],[6,5],[2]] [[6,5],[4,3],[7,6,4,3],[6,2,1],[6,2,1],[0],[4,3,0,2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_1

private def s_14B_2 : List Nat := [
  8,2,7,0,8,2,1,5,6,9,8,2,0,1,5,6,9,8,2,0,0,5,6,9,0,6,1,1,6,5,7,8,2,0,1,6,5,7,8,2,0,0,8,7,10,
  1,7,5,6,9,8,2,1,7,5,6,1,2,0,1,7,5,6,1,2,0,1,7,5,6,1,0,2,1,7,8,2,1,6,9,10,3,2,3,1,4,0,1,2,8,
  9,1,0,1,2,8,7,10,1,0,1,2,8,7,10,2,3,1,0,1,2,8,7,10,1,0,1,2,8,7,10,1,0,1,2,8,7,10,1,0,1,2,8,7,10,
  9,0,6,1,1,6,5,7,8,2,0,1,6,5,7,8,2,0,0,6,5,2,7,0,8,2,1,8,10,9,6,1,0,1,8,10,9,6,1,0,1,5,6,1,0,
  2,8,9,1,6,1,0,2,8,7,10,0,8,2,1,8,7,5,6,1,0,1,8,7,5,6,1,0,0,8,7,1,8,2,0,1,6,9,12,1,9,6,5,7,8,
  2,1,9,10,8,2,1,0,1,9,10,8,2,1,0,0,9,10,1,9,6,1,2,8,7,0,9,10,9,10,0,8,2,1,8,7,5,6,1,0,1,8,7,5,6,
  1,0,1,8,2,0,1,6,5,1,8,2,0,1,6,9,1,8,2,0,1,6,9,10]
private theorem hc_14B_2 : checkStream 14 300 10 [[4,3,2,1],[6,2,0],[8,1,0],[0],[0],[7,6],[9,1,5],[8,5],[7,2],[6]] [[8,6,5],[4,3],[7,6,4,3],[8,6,2,1],[8,6,2,1],[0],[8,7,4,3,0,2],[6,2],[4,3,0,6],[]] s_14B_2 = some [] := by rfl
private lemma n_14B_2 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[6,2,0],[8,1,0],[0],[0],[7,6],[9,1,5],[8,5],[7,2],[6]] [[8,6,5],[4,3],[7,6,4,3],[8,6,2,1],[8,6,2,1],[0],[8,7,4,3,0,2],[6,2],[4,3,0,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_2

private def s_14B_3 : List Nat := [
  7,1,5,6,9,8,2,1,1,5,6,9,8,2,0,1,5,6,9,8,2,0,0,5,6,7,8,1,2,0,1,6,5,7,1,2,0,1,6,5,7,10,1,7,5,
  6,9,8,2,1,7,5,6,1,2,0,1,7,5,6,1,2,0,1,7,5,6,1,2,8,2,10,1,7,5,6,1,2,8,11,1,7,5,6,9,8,2,1,7,5,
  6,1,2,0,1,7,5,6,1,2,0,1,7,5,6,1,2,8,1,7,5,6,1,2,8,0,7,10,1,7,5,6,1,2,8,10]
private theorem hc_14B_3 : checkStream 14 300 10 [[4,3,2,1],[6,2,0],[8,1,0],[0],[0],[7,6],[9,1,5],[5],[9,2],[8,6]] [[8,6,5],[4,3],[7,6,4,3],[8,6,2,1],[8,6,2,1],[0],[8,7,4,3,0,2],[8,6,2],[7,4,3,0,6],[]] s_14B_3 = some [] := by rfl
private lemma n_14B_3 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[6,2,0],[8,1,0],[0],[0],[7,6],[9,1,5],[5],[9,2],[8,6]] [[8,6,5],[4,3],[7,6,4,3],[8,6,2,1],[8,6,2,1],[0],[8,7,4,3,0,2],[8,6,2],[7,4,3,0,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_3

private def s_14B_4 : List Nat := [
  8,7,2,7,2,3,0,7,0,2,9,0,3,7,0,3,0,1,3,7,0,1,2,8,1,3,7,0,1,2,8,12,0,9,3,1,9,6,5,7,3,0,1,9,3,
  7,0,1,2,1,9,3,0,1,2,8,1,9,3,0,1,2,8,12,1,7,5,6,1,2,8,1,7,5,6,1,2,8,12,0,3,7,0,3,0,1,3,7,5,6,
  1,2,1,3,7,0,2,1,6,1,3,7,0,1,2,8,1,3,7,0,1,2,8,12,2,4,0,7,0,2,9,0,4,7,0,4,0,1,4,7,0,1,2,8,1,
  4,7,0,1,2,8,12,0,9,4,1,9,6,5,7,4,0,1,9,4,7,0,1,2,1,9,4,0,1,2,8,1,9,4,0,1,2,8,12,1,7,5,6,1,2,
  8,1,7,5,6,1,2,8,12,0,4,7,0,4,0,1,4,7,5,6,1,2,1,4,7,0,2,1,6,1,4,7,0,1,2,8,1,4,7,0,1,2,8,12,0,
  5,6,1,5,6,1,0,2,8,1,5,6,1,0,2,8,12,2,12,0,7,0,0,7,0,0,0,2,2,9,0,6,1,0,12,0,0,12,0,1,6,5,7,0,2,
  8,1,6,5,7,0,2,8,13,0,9,12,1,9,6,5,7,12,0,1,9,6,5,7,12,0,1,9,6,5,7,0,2,1,9,6,1,0,2,8,1,9,6,1,0,
  2,8,1,7,5,6,1,2,8,1,7,5,6,1,2,8,13,0,12,7,0,12,0,0,12,0,1,12,7,5,6,1,2,1,12,7,0,2,1,6,1,12,7,0,1,
  2,8,1,12,7,0,1,2,8,0,7,0,0,7,0,1,7,5,6,1,0,2,2,9,0,6,1,1,12,7,5,6,1,0,1,12,7,5,6,1,0,1,6,5,7,
  0,2,8,1,6,5,7,0,2,8,12,1,7,5,6,1,2,8,1,7,5,6,1,2,8,1,7,0,2,1,6,9,1,7,5,6,1,2,8,1,7,5,6,1,2,
  8,12,2,7,0,3,0,0,5,6,1,5,6,1,0,2,8,1,5,6,1,0,2,8,12,0,7,3,1,7,5,6,1,2,0,1,7,5,6,1,2,0,1,7,5,
  6,1,0,2,1,7,3,0,2,1,6,1,7,3,0,1,2,8,1,7,3,0,1,2,8,12,2,7,0,5,6,1,5,6,1,0,2,8,1,5,6,1,0,2,8,
  12,0,7,4,1,7,5,6,1,2,0,1,7,5,6,1,2,0,1,7,5,6,1,0,2,1,7,4,0,2,1,6,1,7,4,0,1,2,8,1,7,4,0,1,2,
  8,12,0,5,6,1,5,6,1,0,2,8,1,5,6,1,0,2,8,7,12,2,13,0,7,12,1,7,5,6,1,2,0,1,7,5,6,1,2,0,1,7,5,6,1,
  0,2,1,7,12,0,2,1,6,1,7,5,6,1,2,8,1,7,5,6,1,2,8,1,7,5,6,1,2,0,1,7,5,6,1,2,0,1,7,5,6,1,2,0,1,
  7,5,6,1,0,2,2,12,1,7,5,6,1,2,8,1,7,5,6,1,2,8,2,13,1,7,12,9,6,1,2,1,7,5,6,1,2,0,1,7,5,6,1,2,0,
  1,7,5,6,1,0,2,0,7,12,1,7,5,6,1,2,8,1,7,5,6,1,2,8,1,7,5,6,1,2,8,1,7,5,6,1,2,8,2,12]
private theorem hc_14B_4 : checkStream 14 300 11 [[4,3,2,1],[6,2,0],[8,1,0],[0],[0],[7,6],[9,1,5],[5],[10,2],[6],[8]] [[8,6,5],[4,3],[7,6,4,3],[8,6,2,1],[8,6,2,1],[0],[8,7,4,3,0,2],[8,6,2],[9,7,4,3,0,6],[8],[]] s_14B_4 = some [] := by rfl
private lemma n_14B_4 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[6,2,0],[8,1,0],[0],[0],[7,6],[9,1,5],[5],[10,2],[6],[8]] [[8,6,5],[4,3],[7,6,4,3],[8,6,2,1],[8,6,2,1],[0],[8,7,4,3,0,2],[8,6,2],[9,7,4,3,0,6],[8],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_4

private lemma n_14B_5 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[6,2,0],[8,1,0],[0],[0],[7,6],[9,1,5],[5],[2],[6]] [[6,5],[4,3],[7,6,4,3],[6,2,1],[6,2,1],[0],[8,7,4,3,0,2],[6,2],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,3,4,7,9]) rfl (
    StepProof.c4 2 1 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.sub (fun hs' => n_14B_2 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_3 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_4 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_6 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[6,2,0],[8,1,0],[0],[0],[7,6],[1,5],[5],[2]] [[5],[4,3],[7,6,4,3],[2,1],[2,1],[0],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 6) (by omega) (by decide) (cs := [0,3,4,7,8]) rfl (
    StepProof.c4 1 2 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_1 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_5 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_7 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[6,2,0],[1,0],[0],[0],[7,6],[1,5],[5]] [[5],[4,3],[],[1],[1],[0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,6,7]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.sub (fun hs' => n_14B_0 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_6 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_14B_8 : List Nat := [
  6,0,2,1,0,2,0,0,2,0,0,2,1,7,0,1,2,0,1,0,0,1,0,0,5,6,3,2,3,1,0,2,1,7,5,6,1,0,1,2,6,5,7,4,1,
  0,2,1,7,5,6,1,0,1,2,6,5,7,0,0,3,10,0,3,4,1,3,0,1,7,5,6,1,3,0,2,6,5,7,0,3,4,10,8,0,6,2,2,8,1,
  6,2,1,0,3,4,1,6,2,0,4,3,10,1,6,2,0,4,3,10,1,6,2,1,0,3,4,1,6,2,0,4,3,10,1,6,2,0,4,3,10,1,0,2,1,
  7,5,6,1,0,1,2,6,5,7,3,4,1,0,2,1,7,5,6,1,0,1,2,6,5,7,0,0,3,0,0,3,4,8,0,6,2,2,8,1,6,5,7,1,0,
  3,1,6,5,7,1,0,3,1,6,5,7,1,0,4,1,6,5,7,1,0,4,1,6,5,7,1,0,3,1,6,5,7,1,0,3,1,6,5,7,1,0,4,1,6,
  5,7,1,0,4]
private theorem hc_14B_8 : checkStream 14 300 8 [[4,3,2,1],[7,2,0],[6,1,0],[0],[0],[7,6],[2,5],[1,5]] [[5],[6,4,3],[4,3],[2,1],[2,1],[0],[1],[]] s_14B_8 = some [] := by rfl
private lemma n_14B_8 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[7,2,0],[6,1,0],[0],[0],[7,6],[2,5],[1,5]] [[5],[6,4,3],[4,3],[2,1],[2,1],[0],[1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_8

private def s_14B_9 : List Nat := [
  8,0,2,1,0,2,0,0,2,0,2,8,9,0,8,2,1,8,6,5,7,1,0,1,8,6,5,7,1,0,9,3,2,3,1,0,1,7,6,8,9,1,0,1,7,
  6,8,9,4,1,0,1,7,6,8,9,1,0,1,7,6,8,9,0,0,3,12,0,3,4,1,3,0,1,7,5,6,1,3,0,1,7,6,8,1,3,0,1,2,8,
  9,1,3,0,1,2,8,9,0,3,4,1,0,1,7,6,8,9,1,0,1,7,6,8,9,3,4,1,0,1,7,6,8,9,1,0,1,7,6,8,9,0,0,3,0,
  0,3,8,6,0,7,1,2,3,1,6,5,7,1,2,0,1,6,5,7,1,2,8,1,6,5,7,1,2,8,11,1,3,6,5,7,1,2,0,3,0,1,3,6,5,
  7,1,2,1,3,6,7,1,2,8,1,3,6,7,1,2,8,11,12,0,11,3,1,11,3,6,7,1,0,1,11,3,6,7,1,2,1,11,3,0,1,2,8,1,11,
  3,0,1,2,8,2,12,2,4,1,6,5,7,1,2,0,1,6,5,7,1,2,8,1,6,5,7,1,2,8,11,1,4,6,5,7,1,2,0,4,0,1,4,6,5,
  7,1,2,1,4,6,7,1,2,8,1,4,6,7,1,2,8,11,12,0,11,4,1,11,4,6,7,1,0,1,11,4,6,7,1,2,1,11,4,0,1,2,8,1,11,
  4,0,1,2,8,2,12,1,5,7,1,0,2,8,1,5,7,1,0,2,8,11,2,11,1,6,5,7,1,2,0,1,6,5,7,1,2,0,0,0,2,1,6,5,7,
  1,2,8,1,6,5,7,1,2,8,12,1,11,6,5,7,1,2,0,11,0,0,11,0,1,11,6,5,7,1,2,1,11,6,7,1,2,8,1,11,6,7,1,2,8,
  12,1,6,5,7,1,2,0,1,6,5,7,1,2,0,1,6,5,7,1,0,2,1,6,5,7,1,2,8,1,6,5,7,1,2,8,11,12,1,11,6,5,7,1,2,
  1,11,6,5,7,1,0,1,11,6,5,7,1,0,1,11,6,5,7,1,2,1,11,6,7,1,2,8,1,11,6,7,1,2,8,2,12]
private theorem hc_14B_9 : checkStream 14 300 9 [[4,3,2,1],[7,2,0],[8,1,0],[0],[0],[7,6],[7,5],[6,1,5],[2]] [[7,5],[6,4,3],[7,6,4,3],[7,2,1],[7,2,1],[0],[2,1],[4,3,0,2],[]] s_14B_9 = some [] := by rfl
private lemma n_14B_9 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[7,2,0],[8,1,0],[0],[0],[7,6],[7,5],[6,1,5],[2]] [[7,5],[6,4,3],[7,6,4,3],[7,2,1],[7,2,1],[0],[2,1],[4,3,0,2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_9

private def s_14B_10 : List Nat := [
  8,2,6,0,8,2,1,5,7,9,8,2,0,1,5,7,9,8,2,0,0,5,7,9,0,7,1,1,7,5,6,8,2,0,1,7,5,6,8,2,0,0,8,6,10,
  1,6,5,7,9,8,2,1,6,5,7,1,2,0,1,6,5,7,1,2,0,1,6,5,7,1,0,2,1,6,8,2,1,7,9,10,3,2,3,1,4,0,1,2,8,
  9,1,0,1,2,8,6,10,1,0,1,2,8,6,10,2,3,1,0,1,2,8,6,10,1,0,1,2,8,6,10,1,0,1,2,8,6,10,1,0,1,2,8,6,10,
  9,0,7,1,1,7,5,6,8,2,0,1,7,5,6,8,2,0,0,7,5,2,6,0,8,2,1,8,10,9,7,1,0,1,8,10,9,7,1,0,1,5,7,1,0,
  2,8,9,1,7,1,0,2,8,6,10,0,8,2,1,8,6,5,7,1,0,1,8,6,5,7,1,0,0,8,6,1,8,2,0,1,7,9,12,1,9,7,5,6,8,
  2,1,9,10,8,2,1,0,1,9,10,8,2,1,0,0,9,10,1,9,7,1,2,8,6,0,9,10,9,10,0,8,2,1,8,6,5,7,1,0,1,8,6,5,7,
  1,0,1,8,2,0,1,7,5,1,8,2,0,1,7,9,1,8,2,0,1,7,9,10]
private theorem hc_14B_10 : checkStream 14 300 10 [[4,3,2,1],[7,2,0],[8,1,0],[0],[0],[7,6],[8,5],[9,1,5],[6,2],[7]] [[8,7,5],[6,4,3],[7,6,4,3],[8,7,2,1],[8,7,2,1],[0],[7,2,1],[8,6,4,3,0,2],[4,3,0,7],[]] s_14B_10 = some [] := by rfl
private lemma n_14B_10 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,2,0],[8,1,0],[0],[0],[7,6],[8,5],[9,1,5],[6,2],[7]] [[8,7,5],[6,4,3],[7,6,4,3],[8,7,2,1],[8,7,2,1],[0],[7,2,1],[8,6,4,3,0,2],[4,3,0,7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_10

private def s_14B_11 : List Nat := [
  6,1,5,7,9,8,2,1,1,5,7,9,8,2,0,1,5,7,9,8,2,0,0,5,7,6,8,1,2,0,1,7,5,6,1,2,0,1,7,5,6,10,1,6,5,
  7,9,8,2,1,6,5,7,1,2,0,1,6,5,7,1,2,0,1,6,5,7,1,2,8,2,10,1,6,5,7,1,2,8,11,1,6,5,7,9,8,2,1,6,5,
  7,1,2,0,1,6,5,7,1,2,0,1,6,5,7,1,2,8,1,6,5,7,1,2,8,0,6,10,1,6,5,7,1,2,8,10]
private theorem hc_14B_11 : checkStream 14 300 10 [[4,3,2,1],[7,2,0],[8,1,0],[0],[0],[7,6],[5],[9,1,5],[9,2],[8,7]] [[8,7,5],[6,4,3],[7,6,4,3],[8,7,2,1],[8,7,2,1],[0],[8,7,2,1],[8,6,4,3,0,2],[6,4,3,0,7],[]] s_14B_11 = some [] := by rfl
private lemma n_14B_11 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,2,0],[8,1,0],[0],[0],[7,6],[5],[9,1,5],[9,2],[8,7]] [[8,7,5],[6,4,3],[7,6,4,3],[8,7,2,1],[8,7,2,1],[0],[8,7,2,1],[8,6,4,3,0,2],[6,4,3,0,7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_11

private def s_14B_12 : List Nat := [
  8,6,2,6,2,3,0,6,0,2,9,0,3,6,0,3,0,1,3,6,0,1,2,8,1,3,6,0,1,2,8,12,0,9,3,1,9,7,5,6,3,0,1,9,3,
  6,0,1,2,1,9,3,0,1,2,8,1,9,3,0,1,2,8,12,1,6,5,7,1,2,8,1,6,5,7,1,2,8,12,0,3,6,0,3,0,1,3,6,5,7,
  1,2,1,3,6,0,2,1,7,1,3,6,0,1,2,8,1,3,6,0,1,2,8,12,2,4,0,6,0,2,9,0,4,6,0,4,0,1,4,6,0,1,2,8,1,
  4,6,0,1,2,8,12,0,9,4,1,9,7,5,6,4,0,1,9,4,6,0,1,2,1,9,4,0,1,2,8,1,9,4,0,1,2,8,12,1,6,5,7,1,2,
  8,1,6,5,7,1,2,8,12,0,4,6,0,4,0,1,4,6,5,7,1,2,1,4,6,0,2,1,7,1,4,6,0,1,2,8,1,4,6,0,1,2,8,12,0,
  5,7,1,5,7,1,0,2,8,1,5,7,1,0,2,8,12,2,12,0,6,0,0,6,0,0,0,2,2,9,0,7,1,0,12,0,0,12,0,1,7,5,6,0,2,
  8,1,7,5,6,0,2,8,13,0,9,12,1,9,7,5,6,12,0,1,9,7,5,6,12,0,1,9,7,5,6,0,2,1,9,7,1,0,2,8,1,9,7,1,0,
  2,8,1,6,5,7,1,2,8,1,6,5,7,1,2,8,13,0,12,6,0,12,0,0,12,0,1,12,6,5,7,1,2,1,12,6,0,2,1,7,1,12,6,0,1,
  2,8,1,12,6,0,1,2,8,0,6,0,0,6,0,1,6,5,7,1,0,2,2,9,0,7,1,1,12,6,5,7,1,0,1,12,6,5,7,1,0,1,7,5,6,
  0,2,8,1,7,5,6,0,2,8,12,1,6,5,7,1,2,8,1,6,5,7,1,2,8,1,6,0,2,1,7,9,1,6,5,7,1,2,8,1,6,5,7,1,2,
  8,12,2,6,0,3,0,0,5,7,1,5,7,1,0,2,8,1,5,7,1,0,2,8,12,0,6,3,1,6,5,7,1,2,0,1,6,5,7,1,2,0,1,6,5,
  7,1,0,2,1,6,3,0,2,1,7,1,6,3,0,1,2,8,1,6,3,0,1,2,8,12,2,6,0,5,7,1,5,7,1,0,2,8,1,5,7,1,0,2,8,
  12,0,6,4,1,6,5,7,1,2,0,1,6,5,7,1,2,0,1,6,5,7,1,0,2,1,6,4,0,2,1,7,1,6,4,0,1,2,8,1,6,4,0,1,2,
  8,12,0,5,7,1,5,7,1,0,2,8,1,5,7,1,0,2,8,6,12,2,13,0,6,12,1,6,5,7,1,2,0,1,6,5,7,1,2,0,1,6,5,7,1,
  0,2,1,6,12,0,2,1,7,1,6,5,7,1,2,8,1,6,5,7,1,2,8,1,6,5,7,1,2,0,1,6,5,7,1,2,0,1,6,5,7,1,2,0,1,
  6,5,7,1,0,2,2,12,1,6,5,7,1,2,8,1,6,5,7,1,2,8,2,13,1,6,12,9,7,1,2,1,6,5,7,1,2,0,1,6,5,7,1,2,0,
  1,6,5,7,1,0,2,0,6,12,1,6,5,7,1,2,8,1,6,5,7,1,2,8,1,6,5,7,1,2,8,1,6,5,7,1,2,8,2,12]
private theorem hc_14B_12 : checkStream 14 300 11 [[4,3,2,1],[7,2,0],[8,1,0],[0],[0],[7,6],[5],[9,1,5],[10,2],[7],[8]] [[8,7,5],[6,4,3],[7,6,4,3],[8,7,2,1],[8,7,2,1],[0],[8,7,2,1],[8,6,4,3,0,2],[9,6,4,3,0,7],[8],[]] s_14B_12 = some [] := by rfl
private lemma n_14B_12 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[7,2,0],[8,1,0],[0],[0],[7,6],[5],[9,1,5],[10,2],[7],[8]] [[8,7,5],[6,4,3],[7,6,4,3],[8,7,2,1],[8,7,2,1],[0],[8,7,2,1],[8,6,4,3,0,2],[9,6,4,3,0,7],[8],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_12

private lemma n_14B_13 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,2,0],[8,1,0],[0],[0],[7,6],[5],[9,1,5],[2],[7]] [[7,5],[6,4,3],[7,6,4,3],[7,2,1],[7,2,1],[0],[7,2,1],[8,6,4,3,0,2],[7],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,3,4,6,9]) rfl (
    StepProof.c4 2 1 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.sub (fun hs' => n_14B_10 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_11 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_12 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_14 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[7,2,0],[8,1,0],[0],[0],[7,6],[5],[1,5],[2]] [[5],[6,4,3],[7,6,4,3],[2,1],[2,1],[0],[2,1],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,3,4,6,8]) rfl (
    StepProof.c4 1 2 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_9 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_13 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_15 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[7,2,0],[1,0],[0],[0],[7,6],[5],[1,5]] [[5],[6,4,3],[],[1],[1],[0],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,6,7]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_8 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_14 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_14B_16 : List Nat := [
  8,0,1,2,0,1,0,0,1,0,2,8,9,0,8,1,1,8,7,5,6,2,0,1,8,7,5,6,2,0,9,3,2,3,1,0,2,6,7,8,9,1,0,2,6,
  7,8,9,4,1,0,2,6,7,8,9,1,0,2,6,7,8,9,0,0,3,12,0,3,4,1,3,0,1,2,6,7,1,3,0,2,6,7,8,1,3,0,2,1,8,
  9,1,3,0,2,1,8,9,0,3,4,1,0,2,6,7,8,9,1,0,2,6,7,8,9,3,4,1,0,2,6,7,8,9,1,0,2,6,7,8,9,0,0,3,0,
  0,3,8,7,0,6,2,2,3,1,7,5,6,2,1,0,1,7,5,6,2,1,8,1,7,5,6,2,1,8,11,1,3,7,5,6,2,1,0,3,0,1,3,7,5,
  6,2,1,1,3,7,6,2,1,8,1,3,7,6,2,1,8,11,12,0,11,3,1,11,3,7,6,2,0,1,11,3,7,6,2,1,1,11,3,0,2,1,8,1,11,
  3,0,2,1,8,2,12,2,4,1,7,5,6,2,1,0,1,7,5,6,2,1,8,1,7,5,6,2,1,8,11,1,4,7,5,6,2,1,0,4,0,1,4,7,5,
  6,2,1,1,4,7,6,2,1,8,1,4,7,6,2,1,8,11,12,0,11,4,1,11,4,7,6,2,0,1,11,4,7,6,2,1,1,11,4,0,2,1,8,1,11,
  4,0,2,1,8,2,12,1,5,6,2,0,1,8,1,5,6,2,0,1,8,11,2,11,1,7,5,6,2,1,0,1,7,5,6,2,1,0,0,0,1,1,7,5,6,
  2,1,8,1,7,5,6,2,1,8,12,1,11,7,5,6,2,1,0,11,0,0,11,0,1,11,7,5,6,2,1,1,11,7,6,2,1,8,1,11,7,6,2,1,8,
  12,1,7,5,6,2,1,0,1,7,5,6,2,1,0,1,7,5,6,2,0,1,1,7,5,6,2,1,8,1,7,5,6,2,1,8,11,12,1,11,7,5,6,2,1,
  1,11,7,5,6,2,0,1,11,7,5,6,2,0,1,11,7,5,6,2,1,1,11,7,6,2,1,8,1,11,7,6,2,1,8,2,12]
private theorem hc_14B_16 : checkStream 14 300 9 [[4,3,2,1],[8,2,0],[6,1,0],[0],[0],[7,6],[7,2,5],[6,5],[1]] [[6,5],[7,6,4,3],[4,3],[6,2,1],[6,2,1],[0],[4,3,0,1],[1],[]] s_14B_16 = some [] := by rfl
private lemma n_14B_16 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,2,0],[6,1,0],[0],[0],[7,6],[7,2,5],[6,5],[1]] [[6,5],[7,6,4,3],[4,3],[6,2,1],[6,2,1],[0],[4,3,0,1],[1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_16

private def s_14B_17 : List Nat := [
  8,2,7,0,8,1,1,5,6,9,8,1,0,1,5,6,9,8,1,0,0,5,6,9,0,6,2,1,6,5,7,8,1,0,1,6,5,7,8,1,0,0,8,7,10,
  1,7,5,6,9,8,1,1,7,5,6,2,1,0,1,7,5,6,2,1,0,1,7,5,6,2,0,1,1,7,8,1,2,6,9,10,3,2,3,1,4,0,1,2,6,
  9,1,0,2,1,8,7,10,1,0,2,1,8,7,10,2,3,1,0,2,1,8,7,10,1,0,2,1,8,7,10,1,0,2,1,8,7,10,1,0,2,1,8,7,10,
  9,0,6,2,1,6,5,7,8,1,0,1,6,5,7,8,1,0,0,6,5,2,7,0,8,1,1,8,10,9,6,2,0,1,8,10,9,6,2,0,1,5,6,2,0,
  1,8,9,1,6,2,0,1,8,7,10,0,8,1,1,8,7,5,6,2,0,1,8,7,5,6,2,0,0,8,7,1,8,1,0,2,6,9,12,1,9,6,5,7,8,
  1,1,9,10,8,1,2,0,1,9,10,8,1,2,0,0,9,10,1,9,6,2,1,8,7,0,9,10,9,10,0,8,1,1,8,7,5,6,2,0,1,8,7,5,6,
  2,0,1,8,1,0,2,6,5,1,8,1,0,2,6,9,1,8,1,0,2,6,9,10]
private theorem hc_14B_17 : checkStream 14 300 10 [[4,3,2,1],[8,2,0],[6,1,0],[0],[0],[7,6],[9,2,5],[8,5],[7,1],[6]] [[8,6,5],[7,6,4,3],[4,3],[8,6,2,1],[8,6,2,1],[0],[8,7,4,3,0,1],[6,1],[4,3,0,6],[]] s_14B_17 = some [] := by rfl
private lemma n_14B_17 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,2,0],[6,1,0],[0],[0],[7,6],[9,2,5],[8,5],[7,1],[6]] [[8,6,5],[7,6,4,3],[4,3],[8,6,2,1],[8,6,2,1],[0],[8,7,4,3,0,1],[6,1],[4,3,0,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_17

private def s_14B_18 : List Nat := [
  7,1,5,6,9,8,1,2,1,5,6,9,8,1,0,1,5,6,9,8,1,0,0,5,6,7,8,1,1,0,2,6,5,7,1,1,0,2,6,5,7,10,1,7,5,
  6,9,8,1,1,7,5,6,2,1,0,1,7,5,6,2,1,0,1,7,5,6,2,1,8,2,10,1,7,5,6,2,1,8,11,1,7,5,6,9,8,1,1,7,5,
  6,2,1,0,1,7,5,6,2,1,0,1,7,5,6,2,1,8,1,7,5,6,2,1,8,0,7,10,1,7,5,6,2,1,8,10]
private theorem hc_14B_18 : checkStream 14 300 10 [[4,3,2,1],[8,2,0],[6,1,0],[0],[0],[7,6],[9,2,5],[5],[9,1],[8,6]] [[8,6,5],[7,6,4,3],[4,3],[8,6,2,1],[8,6,2,1],[0],[8,7,4,3,0,1],[8,6,1],[7,4,3,0,6],[]] s_14B_18 = some [] := by rfl
private lemma n_14B_18 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,2,0],[6,1,0],[0],[0],[7,6],[9,2,5],[5],[9,1],[8,6]] [[8,6,5],[7,6,4,3],[4,3],[8,6,2,1],[8,6,2,1],[0],[8,7,4,3,0,1],[8,6,1],[7,4,3,0,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_18

private def s_14B_19 : List Nat := [
  8,7,2,7,2,3,0,7,0,2,9,0,3,7,0,3,0,1,3,7,0,2,1,8,1,3,7,0,2,1,8,12,0,9,3,1,9,6,5,7,3,0,1,9,3,
  7,0,2,1,1,9,3,0,2,1,8,1,9,3,0,2,1,8,12,1,7,5,6,2,1,8,1,7,5,6,2,1,8,12,0,3,7,0,3,0,1,3,7,5,6,
  2,1,1,3,7,0,1,2,6,1,3,7,0,2,1,8,1,3,7,0,2,1,8,12,2,4,0,7,0,2,9,0,4,7,0,4,0,1,4,7,0,2,1,8,1,
  4,7,0,2,1,8,12,0,9,4,1,9,6,5,7,4,0,1,9,4,7,0,2,1,1,9,4,0,2,1,8,1,9,4,0,2,1,8,12,1,7,5,6,2,1,
  8,1,7,5,6,2,1,8,12,0,4,7,0,4,0,1,4,7,5,6,2,1,1,4,7,0,1,2,6,1,4,7,0,2,1,8,1,4,7,0,2,1,8,12,0,
  5,6,1,5,6,2,0,1,8,1,5,6,2,0,1,8,12,2,12,0,7,0,0,7,0,0,0,1,2,9,0,6,2,0,12,0,0,12,0,1,6,5,7,0,1,
  8,1,6,5,7,0,1,8,13,0,9,12,1,9,6,5,7,12,0,1,9,6,5,7,12,0,1,9,6,5,7,0,1,1,9,6,2,0,1,8,1,9,6,2,0,
  1,8,1,7,5,6,2,1,8,1,7,5,6,2,1,8,13,0,12,7,0,12,0,0,12,0,1,12,7,5,6,2,1,1,12,7,0,1,2,6,1,12,7,0,2,
  1,8,1,12,7,0,2,1,8,0,7,0,0,7,0,1,7,5,6,2,0,1,2,9,0,6,2,1,12,7,5,6,2,0,1,12,7,5,6,2,0,1,6,5,7,
  0,1,8,1,6,5,7,0,1,8,12,1,7,5,6,2,1,8,1,7,5,6,2,1,8,1,7,0,1,2,6,9,1,7,5,6,2,1,8,1,7,5,6,2,1,
  8,12,2,7,0,3,0,0,5,6,1,5,6,2,0,1,8,1,5,6,2,0,1,8,12,0,7,3,1,7,5,6,2,1,0,1,7,5,6,2,1,0,1,7,5,
  6,2,0,1,1,7,3,0,1,2,6,1,7,3,0,2,1,8,1,7,3,0,2,1,8,12,2,7,0,5,6,1,5,6,2,0,1,8,1,5,6,2,0,1,8,
  12,0,7,4,1,7,5,6,2,1,0,1,7,5,6,2,1,0,1,7,5,6,2,0,1,1,7,4,0,1,2,6,1,7,4,0,2,1,8,1,7,4,0,2,1,
  8,12,0,5,6,1,5,6,2,0,1,8,1,5,6,2,0,1,8,7,12,2,13,0,7,12,1,7,5,6,2,1,0,1,7,5,6,2,1,0,1,7,5,6,2,
  0,1,1,7,12,0,1,2,6,1,7,5,6,2,1,8,1,7,5,6,2,1,8,1,7,5,6,2,1,0,1,7,5,6,2,1,0,1,7,5,6,2,1,0,1,
  7,5,6,2,0,1,2,12,1,7,5,6,2,1,8,1,7,5,6,2,1,8,2,13,1,7,12,9,6,2,1,1,7,5,6,2,1,0,1,7,5,6,2,1,0,
  1,7,5,6,2,0,1,0,7,12,1,7,5,6,2,1,8,1,7,5,6,2,1,8,1,7,5,6,2,1,8,1,7,5,6,2,1,8,2,12]
private theorem hc_14B_19 : checkStream 14 300 11 [[4,3,2,1],[8,2,0],[6,1,0],[0],[0],[7,6],[9,2,5],[5],[10,1],[6],[8]] [[8,6,5],[7,6,4,3],[4,3],[8,6,2,1],[8,6,2,1],[0],[8,7,4,3,0,1],[8,6,1],[9,7,4,3,0,6],[8],[]] s_14B_19 = some [] := by rfl
private lemma n_14B_19 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,2,0],[6,1,0],[0],[0],[7,6],[9,2,5],[5],[10,1],[6],[8]] [[8,6,5],[7,6,4,3],[4,3],[8,6,2,1],[8,6,2,1],[0],[8,7,4,3,0,1],[8,6,1],[9,7,4,3,0,6],[8],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_19

private lemma n_14B_20 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,2,0],[6,1,0],[0],[0],[7,6],[9,2,5],[5],[1],[6]] [[6,5],[7,6,4,3],[4,3],[6,2,1],[6,2,1],[0],[8,7,4,3,0,1],[6,1],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,3,4,7,9]) rfl (
    StepProof.c4 1 2 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_17 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_18 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_19 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_21 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,2,0],[6,1,0],[0],[0],[7,6],[2,5],[5],[1]] [[5],[7,6,4,3],[4,3],[2,1],[2,1],[0],[1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 6) (by omega) (by decide) (cs := [0,3,4,7,8]) rfl (
    StepProof.c4 2 1 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.sub (fun hs' => n_14B_16 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 2 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_20 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_14B_22 : List Nat := [
  8,0,1,2,0,1,0,0,1,0,2,8,9,0,8,1,1,8,6,5,7,2,0,1,8,6,5,7,2,0,9,3,2,3,1,0,2,7,6,8,9,1,0,2,7,
  6,8,9,4,1,0,2,7,6,8,9,1,0,2,7,6,8,9,0,0,3,12,0,3,4,1,3,0,1,2,7,6,1,3,0,2,7,6,8,1,3,0,2,1,8,
  9,1,3,0,2,1,8,9,0,3,4,1,0,2,7,6,8,9,1,0,2,7,6,8,9,3,4,1,0,2,7,6,8,9,1,0,2,7,6,8,9,0,0,3,0,
  0,3,8,6,0,7,2,2,3,1,6,5,7,2,1,0,1,6,5,7,2,1,8,1,6,5,7,2,1,8,11,1,3,6,5,7,2,1,0,3,0,1,3,6,5,
  7,2,1,1,3,6,7,2,1,8,1,3,6,7,2,1,8,11,12,0,11,3,1,11,3,6,7,2,0,1,11,3,6,7,2,1,1,11,3,0,2,1,8,1,11,
  3,0,2,1,8,2,12,2,4,1,6,5,7,2,1,0,1,6,5,7,2,1,8,1,6,5,7,2,1,8,11,1,4,6,5,7,2,1,0,4,0,1,4,6,5,
  7,2,1,1,4,6,7,2,1,8,1,4,6,7,2,1,8,11,12,0,11,4,1,11,4,6,7,2,0,1,11,4,6,7,2,1,1,11,4,0,2,1,8,1,11,
  4,0,2,1,8,2,12,1,5,7,2,0,1,8,1,5,7,2,0,1,8,11,2,11,1,6,5,7,2,1,0,1,6,5,7,2,1,0,0,0,1,1,6,5,7,
  2,1,8,1,6,5,7,2,1,8,12,1,11,6,5,7,2,1,0,11,0,0,11,0,1,11,6,5,7,2,1,1,11,6,7,2,1,8,1,11,6,7,2,1,8,
  12,1,6,5,7,2,1,0,1,6,5,7,2,1,0,1,6,5,7,2,0,1,1,6,5,7,2,1,8,1,6,5,7,2,1,8,11,12,1,11,6,5,7,2,1,
  1,11,6,5,7,2,0,1,11,6,5,7,2,0,1,11,6,5,7,2,1,1,11,6,7,2,1,8,1,11,6,7,2,1,8,2,12]
private theorem hc_14B_22 : checkStream 14 300 9 [[4,3,2,1],[8,2,0],[7,1,0],[0],[0],[7,6],[7,5],[6,2,5],[1]] [[7,5],[7,6,4,3],[6,4,3],[7,2,1],[7,2,1],[0],[2,1],[4,3,0,1],[]] s_14B_22 = some [] := by rfl
private lemma n_14B_22 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,2,0],[7,1,0],[0],[0],[7,6],[7,5],[6,2,5],[1]] [[7,5],[7,6,4,3],[6,4,3],[7,2,1],[7,2,1],[0],[2,1],[4,3,0,1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_22

private def s_14B_23 : List Nat := [
  8,2,6,0,8,1,1,5,7,9,8,1,0,1,5,7,9,8,1,0,0,5,7,9,0,7,2,1,7,5,6,8,1,0,1,7,5,6,8,1,0,0,8,6,10,
  1,6,5,7,9,8,1,1,6,5,7,2,1,0,1,6,5,7,2,1,0,1,6,5,7,2,0,1,1,6,8,1,2,7,9,10,3,2,3,1,4,0,1,2,7,
  9,1,0,2,1,8,6,10,1,0,2,1,8,6,10,2,3,1,0,2,1,8,6,10,1,0,2,1,8,6,10,1,0,2,1,8,6,10,1,0,2,1,8,6,10,
  9,0,7,2,1,7,5,6,8,1,0,1,7,5,6,8,1,0,0,7,5,2,6,0,8,1,1,8,10,9,7,2,0,1,8,10,9,7,2,0,1,5,7,2,0,
  1,8,9,1,7,2,0,1,8,6,10,0,8,1,1,8,6,5,7,2,0,1,8,6,5,7,2,0,0,8,6,1,8,1,0,2,7,9,12,1,9,7,5,6,8,
  1,1,9,10,8,1,2,0,1,9,10,8,1,2,0,0,9,10,1,9,7,2,1,8,6,0,9,10,9,10,0,8,1,1,8,6,5,7,2,0,1,8,6,5,7,
  2,0,1,8,1,0,2,7,5,1,8,1,0,2,7,9,1,8,1,0,2,7,9,10]
private theorem hc_14B_23 : checkStream 14 300 10 [[4,3,2,1],[8,2,0],[7,1,0],[0],[0],[7,6],[8,5],[9,2,5],[6,1],[7]] [[8,7,5],[7,6,4,3],[6,4,3],[8,7,2,1],[8,7,2,1],[0],[7,2,1],[8,6,4,3,0,1],[4,3,0,7],[]] s_14B_23 = some [] := by rfl
private lemma n_14B_23 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,2,0],[7,1,0],[0],[0],[7,6],[8,5],[9,2,5],[6,1],[7]] [[8,7,5],[7,6,4,3],[6,4,3],[8,7,2,1],[8,7,2,1],[0],[7,2,1],[8,6,4,3,0,1],[4,3,0,7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_23

private def s_14B_24 : List Nat := [
  6,1,5,7,9,8,1,2,1,5,7,9,8,1,0,1,5,7,9,8,1,0,0,5,7,6,8,1,1,0,2,7,5,6,1,1,0,2,7,5,6,10,1,6,5,
  7,9,8,1,1,6,5,7,2,1,0,1,6,5,7,2,1,0,1,6,5,7,2,1,8,2,10,1,6,5,7,2,1,8,11,1,6,5,7,9,8,1,1,6,5,
  7,2,1,0,1,6,5,7,2,1,0,1,6,5,7,2,1,8,1,6,5,7,2,1,8,0,6,10,1,6,5,7,2,1,8,10]
private theorem hc_14B_24 : checkStream 14 300 10 [[4,3,2,1],[8,2,0],[7,1,0],[0],[0],[7,6],[5],[9,2,5],[9,1],[8,7]] [[8,7,5],[7,6,4,3],[6,4,3],[8,7,2,1],[8,7,2,1],[0],[8,7,2,1],[8,6,4,3,0,1],[6,4,3,0,7],[]] s_14B_24 = some [] := by rfl
private lemma n_14B_24 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,2,0],[7,1,0],[0],[0],[7,6],[5],[9,2,5],[9,1],[8,7]] [[8,7,5],[7,6,4,3],[6,4,3],[8,7,2,1],[8,7,2,1],[0],[8,7,2,1],[8,6,4,3,0,1],[6,4,3,0,7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_24

private def s_14B_25 : List Nat := [
  8,6,2,6,2,3,0,6,0,2,9,0,3,6,0,3,0,1,3,6,0,2,1,8,1,3,6,0,2,1,8,12,0,9,3,1,9,7,5,6,3,0,1,9,3,
  6,0,2,1,1,9,3,0,2,1,8,1,9,3,0,2,1,8,12,1,6,5,7,2,1,8,1,6,5,7,2,1,8,12,0,3,6,0,3,0,1,3,6,5,7,
  2,1,1,3,6,0,1,2,7,1,3,6,0,2,1,8,1,3,6,0,2,1,8,12,2,4,0,6,0,2,9,0,4,6,0,4,0,1,4,6,0,2,1,8,1,
  4,6,0,2,1,8,12,0,9,4,1,9,7,5,6,4,0,1,9,4,6,0,2,1,1,9,4,0,2,1,8,1,9,4,0,2,1,8,12,1,6,5,7,2,1,
  8,1,6,5,7,2,1,8,12,0,4,6,0,4,0,1,4,6,5,7,2,1,1,4,6,0,1,2,7,1,4,6,0,2,1,8,1,4,6,0,2,1,8,12,0,
  5,7,1,5,7,2,0,1,8,1,5,7,2,0,1,8,12,2,12,0,6,0,0,6,0,0,0,1,2,9,0,7,2,0,12,0,0,12,0,1,7,5,6,0,1,
  8,1,7,5,6,0,1,8,13,0,9,12,1,9,7,5,6,12,0,1,9,7,5,6,12,0,1,9,7,5,6,0,1,1,9,7,2,0,1,8,1,9,7,2,0,
  1,8,1,6,5,7,2,1,8,1,6,5,7,2,1,8,13,0,12,6,0,12,0,0,12,0,1,12,6,5,7,2,1,1,12,6,0,1,2,7,1,12,6,0,2,
  1,8,1,12,6,0,2,1,8,0,6,0,0,6,0,1,6,5,7,2,0,1,2,9,0,7,2,1,12,6,5,7,2,0,1,12,6,5,7,2,0,1,7,5,6,
  0,1,8,1,7,5,6,0,1,8,12,1,6,5,7,2,1,8,1,6,5,7,2,1,8,1,6,0,1,2,7,9,1,6,5,7,2,1,8,1,6,5,7,2,1,
  8,12,2,6,0,3,0,0,5,7,1,5,7,2,0,1,8,1,5,7,2,0,1,8,12,0,6,3,1,6,5,7,2,1,0,1,6,5,7,2,1,0,1,6,5,
  7,2,0,1,1,6,3,0,1,2,7,1,6,3,0,2,1,8,1,6,3,0,2,1,8,12,2,6,0,5,7,1,5,7,2,0,1,8,1,5,7,2,0,1,8,
  12,0,6,4,1,6,5,7,2,1,0,1,6,5,7,2,1,0,1,6,5,7,2,0,1,1,6,4,0,1,2,7,1,6,4,0,2,1,8,1,6,4,0,2,1,
  8,12,0,5,7,1,5,7,2,0,1,8,1,5,7,2,0,1,8,6,12,2,13,0,6,12,1,6,5,7,2,1,0,1,6,5,7,2,1,0,1,6,5,7,2,
  0,1,1,6,12,0,1,2,7,1,6,5,7,2,1,8,1,6,5,7,2,1,8,1,6,5,7,2,1,0,1,6,5,7,2,1,0,1,6,5,7,2,1,0,1,
  6,5,7,2,0,1,2,12,1,6,5,7,2,1,8,1,6,5,7,2,1,8,2,13,1,6,12,9,7,2,1,1,6,5,7,2,1,0,1,6,5,7,2,1,0,
  1,6,5,7,2,0,1,0,6,12,1,6,5,7,2,1,8,1,6,5,7,2,1,8,1,6,5,7,2,1,8,1,6,5,7,2,1,8,2,12]
private theorem hc_14B_25 : checkStream 14 300 11 [[4,3,2,1],[8,2,0],[7,1,0],[0],[0],[7,6],[5],[9,2,5],[10,1],[7],[8]] [[8,7,5],[7,6,4,3],[6,4,3],[8,7,2,1],[8,7,2,1],[0],[8,7,2,1],[8,6,4,3,0,1],[9,6,4,3,0,7],[8],[]] s_14B_25 = some [] := by rfl
private lemma n_14B_25 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,2,0],[7,1,0],[0],[0],[7,6],[5],[9,2,5],[10,1],[7],[8]] [[8,7,5],[7,6,4,3],[6,4,3],[8,7,2,1],[8,7,2,1],[0],[8,7,2,1],[8,6,4,3,0,1],[9,6,4,3,0,7],[8],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_25

private lemma n_14B_26 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,2,0],[7,1,0],[0],[0],[7,6],[5],[9,2,5],[1],[7]] [[7,5],[7,6,4,3],[6,4,3],[7,2,1],[7,2,1],[0],[7,2,1],[8,6,4,3,0,1],[7],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,3,4,6,9]) rfl (
    StepProof.c4 1 2 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_23 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_24 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_25 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_27 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,2,0],[7,1,0],[0],[0],[7,6],[5],[2,5],[1]] [[5],[7,6,4,3],[6,4,3],[2,1],[2,1],[0],[2,1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,3,4,6,8]) rfl (
    StepProof.c4 2 1 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.sub (fun hs' => n_14B_22 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 2 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_26 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_14B_28 : List Nat := [
  8,0,6,5,0,1,2,9,0,2,1,0,2,0,0,2,0,2,9,0,6,5,0,6,8,3,2,3,1,0,1,2,9,6,5,1,0,1,2,9,6,8,1,0,2,
  1,8,6,9,4,1,0,1,2,9,6,5,1,0,1,2,9,6,8,1,0,2,1,8,6,9,0,0,3,12,0,3,4,1,3,0,1,8,6,5,1,3,0,1,2,
  9,6,1,3,0,2,1,8,6,1,3,0,2,9,6,8,1,3,0,1,8,6,9,0,3,4,1,0,1,2,9,6,5,1,0,1,2,9,6,8,1,0,2,1,8,
  6,9,3,4,1,0,1,2,9,6,5,1,0,1,2,9,6,8,1,0,2,1,8,6,9,0,0,3,0,0,3,1,2,0,1,8,6,5,2,9,7,1,5,6,8,
  10,9,2,1,5,6,8,1,2,0,1,5,6,8,1,2,0,2,7,0,6,8,1,5,6,8,1,2,9,12,1,7,5,6,8,1,2,1,7,5,6,8,1,0,1,
  7,5,6,8,1,0,0,7,6,1,7,5,6,8,1,2,1,7,6,8,1,2,9,1,7,5,6,8,10,9,12,1,5,6,8,1,2,9,1,5,6,8,1,2,9,
  7,3,2,3,1,0,1,2,9,10,8,2,4,1,0,1,2,9,10,8,0,0,3,1,0,2,1,8,10,9,1,0,1,8,6,5,7,1,0,1,8,6,5,7,1,
  0,2,1,8,10,9,1,0,1,8,6,5,7,1,0,1,8,6,5,7,1,0,1,2,9,10,8,2,3,0,10,9,1,0,1,8,6,5,7,1,0,1,8,6,5,
  7,1,0,2,1,8,10,9,1,0,1,8,6,5,7,1,0,1,8,6,5,7,9,7,2,7,1,5,6,8,1,2,0,1,5,6,8,1,2,0,2,10,0,8,1,
  2,3,1,10,8,6,5,7,0,1,10,8,1,0,2,9,1,10,8,1,0,2,9,10,0,3,0,1,8,6,7,0,2,9,1,8,6,7,0,2,9,1,8,6,5,
  7,0,3,2,4,1,10,8,6,5,7,0,1,10,8,1,0,2,9,1,10,8,1,0,2,9,10,1,8,6,7,0,2,9,1,8,6,7,0,2,9,1,8,6,5,
  7,0,4,1,8,6,7,0,2,9,1,8,6,7,0,2,9,10,2,6,0,5,7,1,5,7,10,8,1,0,1,5,7,10,8,1,0,0,5,7,1,5,7,0,1,
  2,9,1,5,7,0,1,2,9,10,0,8,1,0,7,0,0,7,0,2,11,0,9,2,1,10,8,6,5,7,0,1,10,8,6,5,7,0,1,9,2,0,7,5,6,
  1,10,7,0,1,2,9,1,9,2,0,1,8,6,2,11,0,9,2,1,9,12,10,8,1,0,1,9,12,10,8,1,0,1,9,2,0,7,5,6,1,9,2,0,1,
  8,10,1,9,2,0,1,8,6,0,8,6,1,5,6,8,1,2,9,1,5,6,8,1,2,9,6,0,5,7,2,3,2,4,1,3,0,7,5,6,8,1,3,6,8,
  1,2,9,1,3,6,8,1,2,9,0,0,7,0,6,8,1,6,5,7,0,2,9,1,6,5,7,0,2,9,0,0,7,2,4,2,3,1,4,0,7,5,6,8,1,
  4,6,8,1,2,9,1,4,6,8,1,2,9,0,0,7,0,6,8,1,6,5,7,0,2,9,1,6,5,7,0,2,9,0,0,7,1,5,7,0,2,1,8,1,5,
  7,0,1,2,9,1,5,7,0,1,2,9,0,5,7,1,5,6,8,1,2,0,1,5,6,8,1,2,0,2,7,0,6,8,1,5,6,8,1,2,9,1,5,6,8,
  1,2,9,13,1,7,5,6,8,1,2,1,7,5,6,8,1,0,1,7,5,6,8,1,0,0,7,6,1,7,5,6,8,1,2,2,13,1,7,6,8,1,2,9,1,
  7,6,8,1,2,9,1,7,6,8,1,2,9,1,7,6,8,1,2,9,2,7,1,5,6,8,1,2,9,1,5,6,8,1,2,9,13,1,7,5,6,8,1,2,1,
  7,5,6,8,1,0,1,7,5,6,8,1,0,0,7,5,0,7,10,1,7,5,6,8,1,2,2,13,1,7,10,8,1,2,9,1,7,10,8,1,2,9,1,7,10,
  8,1,2,9,1,7,10,8,1,2,9,1,5,6,8,1,2,9,1,5,6,8,1,2,9,7]
private theorem hc_14B_28 : checkStream 14 300 10 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[8,5],[5],[6,1],[2]] [[8,5],[7,6,4,3],[8,7,6,4,3],[8,2,1],[8,2,1],[0],[2,1],[2,1],[4,3,0,2],[]] s_14B_28 = some [] := by rfl
private lemma n_14B_28 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[8,5],[5],[6,1],[2]] [[8,5],[7,6,4,3],[8,7,6,4,3],[8,2,1],[8,2,1],[0],[2,1],[2,1],[4,3,0,2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_28

private def s_14B_29 : List Nat := [
  8,0,1,2,9,0,2,1,0,2,0,0,2,0,1,2,0,1,8,7,5,2,9,0,7,8,3,2,3,1,0,1,2,9,7,5,1,0,1,2,9,7,8,1,0,
  2,1,8,7,9,4,1,0,1,2,9,7,5,1,0,1,2,9,7,8,1,0,2,1,8,7,9,0,0,3,12,0,3,4,1,3,0,1,8,7,5,1,3,0,1,
  2,9,7,1,3,0,2,1,8,7,1,3,0,2,9,7,8,1,3,0,1,8,7,9,0,3,4,1,0,1,2,9,7,5,1,0,1,2,9,7,8,1,0,2,1,
  8,7,9,3,4,1,0,1,2,9,7,5,1,0,1,2,9,7,8,1,0,2,1,8,7,9,0,0,3,0,0,3,2,9,6,1,5,7,8,10,9,2,1,5,7,
  8,1,2,0,1,5,7,8,1,2,0,2,6,0,7,8,1,5,7,8,1,2,9,12,1,6,5,7,8,1,2,1,6,5,7,8,1,0,1,6,5,7,8,1,0,
  0,6,7,1,6,5,7,8,1,2,1,6,7,8,1,2,9,1,6,5,7,8,10,9,12,1,5,7,8,1,2,9,1,5,7,8,1,2,9,6,3,2,3,1,0,
  1,2,9,10,8,2,4,1,0,1,2,9,10,8,0,0,3,1,0,2,1,8,10,9,1,0,1,8,7,5,6,1,0,1,8,7,5,6,1,0,2,1,8,10,9,
  1,0,1,8,7,5,6,1,0,1,8,7,5,6,1,0,1,2,9,10,8,2,3,0,10,9,1,0,1,8,7,5,6,1,0,1,8,7,5,6,1,0,2,1,8,
  10,9,1,0,1,8,7,5,6,1,0,1,8,7,5,6,9,6,2,6,1,5,7,8,1,2,0,1,5,7,8,1,2,0,2,10,0,8,1,2,3,1,10,8,7,
  5,6,0,1,10,8,1,0,2,9,1,10,8,1,0,2,9,10,0,3,0,1,8,7,6,0,2,9,1,8,7,6,0,2,9,1,8,7,5,6,0,3,2,4,1,
  10,8,7,5,6,0,1,10,8,1,0,2,9,1,10,8,1,0,2,9,10,1,8,7,6,0,2,9,1,8,7,6,0,2,9,1,8,7,5,6,0,4,1,8,7,
  6,0,2,9,1,8,7,6,0,2,9,10,2,7,0,5,6,1,5,6,10,8,1,0,1,5,6,10,8,1,0,0,5,6,1,5,6,0,1,2,9,1,5,6,0,
  1,2,9,10,0,8,1,0,6,0,0,6,0,2,11,0,9,2,1,10,8,7,5,6,0,1,10,8,7,5,6,0,1,9,2,0,6,5,7,1,10,6,0,1,2,
  9,1,9,2,0,1,8,7,2,11,0,9,2,1,9,12,10,8,1,0,1,9,12,10,8,1,0,1,9,2,0,6,5,7,1,9,2,0,1,8,10,1,9,2,0,
  1,8,7,0,8,7,1,5,7,8,1,2,9,1,5,7,8,1,2,9,7,0,5,6,2,3,2,4,1,3,0,6,5,7,8,1,3,7,8,1,2,9,1,3,7,
  8,1,2,9,0,0,6,0,7,8,1,7,5,6,0,2,9,1,7,5,6,0,2,9,0,0,6,2,4,2,3,1,4,0,6,5,7,8,1,4,7,8,1,2,9,
  1,4,7,8,1,2,9,0,0,6,0,7,8,1,7,5,6,0,2,9,1,7,5,6,0,2,9,0,0,6,1,5,6,0,2,1,8,1,5,6,0,1,2,9,1,
  5,6,0,1,2,9,0,5,6,1,5,7,8,1,2,0,1,5,7,8,1,2,0,2,6,0,7,8,1,5,7,8,1,2,9,1,5,7,8,1,2,9,13,1,6,
  5,7,8,1,2,1,6,5,7,8,1,0,1,6,5,7,8,1,0,0,6,7,1,6,5,7,8,1,2,2,13,1,6,7,8,1,2,9,1,6,7,8,1,2,9,
  1,6,7,8,1,2,9,1,6,7,8,1,2,9,2,6,1,5,7,8,1,2,9,1,5,7,8,1,2,9,13,1,6,5,7,8,1,2,1,6,5,7,8,1,0,
  1,6,5,7,8,1,0,0,6,5,0,6,10,1,6,5,7,8,1,2,2,13,1,6,10,8,1,2,9,1,6,10,8,1,2,9,1,6,10,8,1,2,9,1,6,
  10,8,1,2,9,1,5,7,8,1,2,9,1,5,7,8,1,2,9,6]
private theorem hc_14B_29 : checkStream 14 300 10 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[8,5],[7,1],[2]] [[8,5],[7,6,4,3],[8,7,6,4,3],[8,2,1],[8,2,1],[0],[8,2,1],[2,1],[6,4,3,0,2],[]] s_14B_29 = some [] := by rfl
private lemma n_14B_29 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[8,5],[7,1],[2]] [[8,5],[7,6,4,3],[8,7,6,4,3],[8,2,1],[8,2,1],[0],[8,2,1],[2,1],[6,4,3,0,2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_29

private def s_14B_30 : List Nat := [
  7,2,9,0,2,0,1,6,5,7,0,1,8,1,6,5,7,0,1,8,7,1,5,6,9,2,1,0,1,5,6,9,2,1,0,2,12,0,9,2,2,3,1,12,9,
  6,5,7,0,1,12,9,2,0,1,8,1,12,9,2,0,1,8,12,0,3,0,1,9,6,5,7,0,1,1,9,6,7,0,1,8,1,9,6,7,0,1,8,1,9,
  6,5,7,0,3,2,4,1,12,9,6,5,7,0,1,12,9,2,0,1,8,1,12,9,2,0,1,8,12,1,9,6,5,7,0,1,1,9,6,7,0,1,8,1,9,
  6,7,0,1,8,1,9,6,5,7,0,4,1,9,6,5,7,0,1,1,9,6,7,0,1,8,1,9,6,7,0,1,8,12,1,5,6,9,2,1,8,1,5,6,9,
  2,1,8,2,6,0,5,7,1,5,7,12,9,2,0,1,5,7,12,9,2,0,1,5,7,0,2,1,8,1,5,7,0,2,1,8,0,5,7,12,0,9,2,0,7,
  0,0,7,0,1,7,5,6,9,2,1,2,10,0,8,1,1,12,9,6,5,7,0,1,12,9,6,5,7,0,1,12,7,0,2,1,8,1,8,1,0,2,9,6,2,
  10,0,8,1,1,8,11,12,9,2,0,1,8,11,12,9,2,0,1,8,1,0,2,9,12,1,8,1,0,2,9,6,0,9,6,6,0,5,7,2,3,2,4,1,3,
  6,9,2,1,8,1,3,6,9,2,1,8,1,3,0,7,5,6,9,0,0,7,1,6,5,7,0,1,8,1,6,5,7,0,1,8,0,6,9,0,0,7,2,4,2,
  3,1,4,6,9,2,1,8,1,4,6,9,2,1,8,1,4,0,7,5,6,9,0,0,7,1,6,5,7,0,1,8,1,6,5,7,0,1,8,0,6,9,0,0,7,
  1,5,7,0,2,1,8,1,5,7,0,2,1,8,1,5,7,0,1,2,9,0,5,7,1,5,6,9,2,1,0,1,5,6,9,2,1,0,2,7,0,5,6,1,5,
  6,9,2,1,8,1,5,6,9,2,1,8,12,1,7,5,6,9,2,1,1,7,5,6,9,2,0,1,7,5,6,9,2,0,1,7,5,6,9,2,1,0,7,6,1,
  7,6,9,2,1,8,1,7,6,9,2,1,8,12,0,5,6,1,5,6,9,2,1,8,1,5,6,9,2,1,8,7,3,2,3,2,4,1,3,6,9,2,1,8,1,
  3,6,9,2,1,8,1,0,2,9,6,5,7,1,0,2,9,6,5,7,2,6,0,9,2,1,9,2,1,8,10,3,1,9,2,1,0,4,3,1,9,2,0,3,10,
  8,0,5,7,0,5,7,2,6,0,9,2,1,9,2,1,8,11,3,1,9,2,0,3,11,8,1,9,2,1,0,4,3,0,5,7,0,5,7,1,0,2,9,6,5,
  7,1,0,2,9,6,5,7,2,3,1,6,9,2,0,1,8,1,6,9,2,0,1,8,1,0,2,9,6,5,7,1,0,2,9,6,5,7,2,3,0,10,8,1,0,
  2,9,6,5,7,1,0,2,9,6,5,7,2,3,1,0,2,9,6,5,7,1,0,2,9,6,5,7,1,0,2,9,6,5,7,1,0,2,9,6,5,7]
private theorem hc_14B_30 : checkStream 14 300 12 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[9,5],[5],[11,10,1],[6,2],[8],[8]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[8,2,1],[8,2,1],[9,7,6,4,3,0,2],[4,3,0,8],[],[]] s_14B_30 = some [] := by rfl
private lemma n_14B_30 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[9,5],[5],[11,10,1],[6,2],[8],[8]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[8,2,1],[8,2,1],[9,7,6,4,3,0,2],[4,3,0,8],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_30

private def s_14B_31 : List Nat := [
  6,2,9,1,7,5,6,0,1,8,1,7,5,6,0,1,8,6,1,5,7,9,2,1,0,1,5,7,9,2,1,0,2,12,0,9,2,2,3,1,12,9,7,5,6,
  0,1,12,9,2,0,1,8,1,12,9,2,0,1,8,12,0,3,0,1,9,7,5,6,0,1,1,9,7,6,0,1,8,1,9,7,6,0,1,8,1,9,7,5,6,
  0,3,2,4,1,12,9,7,5,6,0,1,12,9,2,0,1,8,1,12,9,2,0,1,8,12,1,9,7,5,6,0,1,1,9,7,6,0,1,8,1,9,7,6,0,
  1,8,1,9,7,5,6,0,4,1,9,7,5,6,0,1,1,9,7,6,0,1,8,1,9,7,6,0,1,8,12,1,5,7,9,2,1,8,1,5,7,9,2,1,8,
  2,7,0,5,6,1,5,6,12,9,2,0,1,5,6,12,9,2,0,1,5,6,0,2,1,8,1,5,6,0,2,1,8,0,5,6,12,0,9,2,0,6,0,0,6,
  0,1,6,5,7,9,2,1,2,10,0,8,1,1,12,9,7,5,6,0,1,12,9,7,5,6,0,1,12,6,0,2,1,8,1,8,1,0,2,9,7,2,10,0,8,
  1,1,8,11,12,9,2,0,1,8,11,12,9,2,0,1,8,1,0,2,9,12,1,8,1,0,2,9,7,0,9,7,7,0,5,6,2,3,2,4,1,3,7,9,2,
  1,8,1,3,7,9,2,1,8,1,3,0,6,5,7,9,0,0,6,1,7,5,6,0,1,8,1,7,5,6,0,1,8,0,7,9,0,0,6,2,4,2,3,1,4,
  7,9,2,1,8,1,4,7,9,2,1,8,1,4,0,6,5,7,9,0,0,6,1,7,5,6,0,1,8,1,7,5,6,0,1,8,0,7,9,0,0,6,1,5,6,
  0,2,1,8,1,5,6,0,2,1,8,1,5,6,0,1,2,9,0,5,6,1,5,7,9,2,1,0,1,5,7,9,2,1,0,2,6,1,5,7,9,2,1,8,1,
  5,7,9,2,1,8,12,1,6,5,7,9,2,1,1,6,5,7,9,2,0,1,6,5,7,9,2,0,1,6,5,7,9,2,1,0,6,7,1,6,7,9,2,1,8,
  1,6,7,9,2,1,8,12,1,5,7,9,2,1,8,1,5,7,9,2,1,8,6,3,2,3,2,4,1,3,7,9,2,1,8,1,3,7,9,2,1,8,1,0,2,
  9,7,5,6,1,0,2,9,7,5,6,2,7,0,9,2,1,9,2,1,8,10,3,1,9,2,1,0,4,3,1,9,2,0,3,10,8,0,5,6,0,5,6,2,7,
  0,9,2,1,9,2,1,8,11,3,1,9,2,0,3,11,8,1,9,2,1,0,4,3,0,5,6,0,5,6,1,0,2,9,7,5,6,1,0,2,9,7,5,6,2,
  3,1,7,9,2,0,1,8,1,7,9,2,0,1,8,1,0,2,9,7,5,6,1,0,2,9,7,5,6,2,3,0,10,8,1,0,2,9,7,5,6,1,0,2,9,
  7,5,6,2,3,1,0,2,9,7,5,6,1,0,2,9,7,5,6,1,0,2,9,7,5,6,1,0,2,9,7,5,6]
private theorem hc_14B_31 : checkStream 14 300 12 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[9,5],[11,10,1],[7,2],[8],[8]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[8,2,1],[9,7,6,4,3,0,2],[6,4,3,0,8],[],[]] s_14B_31 = some [] := by rfl
private lemma n_14B_31 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[9,5],[11,10,1],[7,2],[8],[8]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[8,2,1],[9,7,6,4,3,0,2],[6,4,3,0,8],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_31

private def s_14B_32 : List Nat := [
  3,2,6,0,3,4,0,3,0,2,7,0,6,3,0,6,3,1,5,6,3,0,1,8,1,5,6,3,0,1,8,1,5,6,3,0,2,9,4,2,11,0,8,1,1,
  8,1,2,0,3,4,1,8,1,0,4,10,9,1,8,1,0,3,6,7,1,0,1,2,9,10,8,1,0,2,1,8,10,9,2,13,0,4,3,1,4,0,1,2,9,
  10,1,4,0,2,1,8,10,1,4,3,0,1,2,9,1,4,0,2,9,10,8,1,4,0,1,8,10,9,1,3,4,0,1,2,9,1,3,0,2,9,10,8,1,3,
  0,1,8,10,9,13,0,6,3,0,6,3,0,6,5,1,6,3,0,2,9,10,1,6,3,0,1,8,10,1,6,3,0,1,2,9,1,6,3,0,2,1,8,1,6,
  3,0,1,2,9,2,7,0,3,4,0,3,0,2,6,0,7,3,0,7,3,1,5,7,3,0,1,8,1,5,7,3,0,1,8,1,5,7,3,0,2,9,4,2,11,
  0,8,1,1,8,1,2,0,3,4,1,8,1,0,4,10,9,1,8,1,0,3,7,6,1,0,1,2,9,10,8,1,0,2,1,8,10,9,2,13,0,4,3,1,4,
  0,1,2,9,10,1,4,0,2,1,8,10,1,4,3,0,1,2,9,1,4,0,2,9,10,8,1,4,0,1,8,10,9,1,3,4,0,1,2,9,1,3,0,2,9,
  10,8,1,3,0,1,8,10,9,13,0,7,3,0,7,3,0,7,5,1,7,3,0,2,9,10,1,7,3,0,1,8,10,1,7,3,0,1,2,9,1,7,3,0,2,
  1,8,1,7,3,0,1,2,9,2,4,2,11,0,8,1,1,8,1,2,0,3,4,1,8,1,0,4,6,5,1,8,1,2,0,4,3,1,8,1,0,3,10,9,11,
  2,11,0,8,1,1,8,1,0,4,7,5,1,8,1,2,0,3,4,1,8,1,2,0,4,3,1,8,1,0,3,10,9,11,0,0,3,1,0,1,2,9,10,8,1,
  0,2,1,8,10,9,11,0,8,1,2,11,0,6,5,1,8,1,2,0,4,3,1,8,1,0,3,10,9,1,8,1,2,0,3,4,2,11,1,8,1,2,0,4,3,
  1,8,1,0,3,10,9,1,8,1,2,0,3,4,1,8,1,2,0,4,3,1,8,1,0,3,10,9,1,8,1,2,0,3,4,1,0,1,2,9,10,8,1,0,2,
  1,8,10,9,13,0,3,4,0,3,0,2,13,0,6,5,1,3,0,1,2,9,10,1,3,0,2,1,8,10,1,3,4,0,1,2,9,1,3,0,2,9,10,8,1,
  3,0,1,8,10,9,2,13,1,3,0,1,2,9,10,1,3,0,2,1,8,10,1,3,4,0,1,2,9,1,3,0,2,9,10,8,1,3,0,1,8,10,9,1,3,
  0,1,2,9,10,1,3,0,2,1,8,10,1,3,4,0,1,2,9,1,3,0,2,9,10,8,1,3,0,1,8,10,9]
private theorem hc_14B_32 : checkStream 14 300 13 [[4,3,2,1],[8,2,0],[9,1,0],[4,0],[3,0],[7,6],[5],[5],[11,10,1],[12,10,2],[9,8],[8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[11,7,6,4,3,0,8],[],[9],[]] s_14B_32 = some [] := by rfl
private lemma n_14B_32 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,2,0],[9,1,0],[4,0],[3,0],[7,6],[5],[5],[11,10,1],[12,10,2],[9,8],[8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[11,7,6,4,3,0,8],[],[9],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_32

private def s_14B_33 : List Nat := [
  3,0,6,5,2,4,0,0,3,2,4,0,0,3,1,0,1,2,9,10,8,1,0,2,1,8,10,9,6,2,11,0,8,1,1,8,1,0,3,6,5,1,8,1,2,
  0,6,3,1,8,1,0,3,10,9,1,8,10,3,6,0,4,1,3,10,8,1,0,4,1,5,7,4,0,1,8,1,3,0,2,9,10,8,1,3,0,1,8,10,9,
  1,3,10,8,1,0,4,0,0,3,1,0,1,2,9,10,8,1,0,2,1,8,10,9,4,1,0,1,2,9,10,8,1,0,2,1,8,10,9,4,0,0,3,2,4,
  2,6,1,5,7,4,10,8,1,1,3,0,1,8,10,4,1,5,7,4,0,1,8,1,3,0,2,9,10,8,1,3,0,1,8,10,9,2,13,0,6,3,0,6,5,
  1,3,0,1,2,9,10,1,3,0,2,1,8,10,1,6,3,0,1,2,9,1,3,0,2,9,10,8,1,3,0,1,8,10,9,1,0,1,2,9,10,8,1,0,2,
  1,8,10,9,0,0,3,2,4,0,10,8,0,10,9,0,0,3,1,0,1,2,9,10,8,1,0,2,1,8,10,9,0,0,3]
private theorem hc_14B_33 : checkStream 14 300 13 [[4,3,2,1],[8,2,0],[9,1,0],[6,0],[0],[7,6],[3,5],[5],[11,10,1],[12,10,2],[9,8],[8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[4,9,8,2,1],[3,9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[11,7,6,4,3,0,8],[],[9],[]] s_14B_33 = some [] := by rfl
private lemma n_14B_33 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,2,0],[9,1,0],[6,0],[0],[7,6],[3,5],[5],[11,10,1],[12,10,2],[9,8],[8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[4,9,8,2,1],[3,9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[11,7,6,4,3,0,8],[],[9],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_33

private def s_14B_34 : List Nat := [
  3,2,4,2,4,0,0,3,0,0,3,1,0,1,2,9,10,8,1,0,2,1,8,10,9,6,1,5,7,3,10,8,1,1,4,0,1,8,10,3,1,5,7,3,0,
  1,8,1,4,0,2,9,10,8,1,4,0,1,8,10,9,2,13,0,6,4,0,6,5,1,4,0,1,2,9,10,1,4,0,2,1,8,10,1,6,4,0,1,2,9,
  1,4,0,2,9,10,8,1,4,0,1,8,10,9,0,0,3,0,0,3,1,0,1,2,9,10,8,1,0,2,1,8,10,9,4,1,0,1,2,9,10,8,1,0,2,
  1,8,10,9,4,2,4,0,0,3,2,6,2,11,0,8,1,1,8,1,0,4,6,5,1,8,1,2,0,6,4,1,8,1,0,4,10,9,1,8,10,4,6,0,3,
  1,4,10,8,1,0,3,1,5,7,3,0,1,8,1,4,0,2,9,10,8,1,4,0,1,8,10,9,1,4,10,8,1,0,3,1,0,1,2,9,10,8,1,0,2,
  1,8,10,9,0,0,3,0,0,3,2,4,0,10,8,0,10,9,0,0,3,1,0,1,2,9,10,8,1,0,2,1,8,10,9,0,0,3]
private theorem hc_14B_34 : checkStream 14 300 13 [[4,3,2,1],[8,2,0],[9,1,0],[7,0],[0],[7,6],[5],[3,5],[11,10,1],[12,10,2],[9,8],[8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[11,7,6,4,3,0,8],[],[9],[]] s_14B_34 = some [] := by rfl
private lemma n_14B_34 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,2,0],[9,1,0],[7,0],[0],[7,6],[5],[3,5],[11,10,1],[12,10,2],[9,8],[8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[11,7,6,4,3,0,8],[],[9],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_34

private def s_14B_35 : List Nat := [
  3,0,10,8,0,10,9,4,2,4,0,6,5,0,0,3,1,0,1,2,9,10,8,1,0,2,1,8,10,9,0,0,3,2,4,0,0,3,1,0,1,2,9,10,8,
  1,0,2,1,8,10,9,0,0,3,0,0,3,1,0,1,2,9,10,8,1,0,2,1,8,10,9,0,0,3]
private theorem hc_14B_35 : checkStream 14 300 13 [[4,3,2,1],[8,2,0],[9,1,0],[10,0],[0],[7,6],[5],[5],[11,10,1],[12,10,2],[3,9,8],[8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[7,6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[3,9,8,2,1],[9,7,6,4,3,0,2],[11,7,6,4,3,0,8],[],[9],[]] s_14B_35 = some [] := by rfl
private lemma n_14B_35 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,2,0],[9,1,0],[10,0],[0],[7,6],[5],[5],[11,10,1],[12,10,2],[3,9,8],[8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[7,6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[3,9,8,2,1],[9,7,6,4,3,0,2],[11,7,6,4,3,0,8],[],[9],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_35

private def s_14B_36 : List Nat := [
  3]
private theorem hc_14B_36 : checkStream 14 300 14 [[4,3,2,1],[8,2,0],[9,1,0],[13,0],[0],[7,6],[5],[5],[11,10,1],[12,10,2],[9,8],[8],[9],[3]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[12,11,10,7,6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[3,9,8,2,1],[9,7,6,4,3,0,2],[11,7,6,4,3,0,8],[3],[3,9],[3],[]] s_14B_36 = some [] := by rfl
private lemma n_14B_36 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,2,0],[9,1,0],[13,0],[0],[7,6],[5],[5],[11,10,1],[12,10,2],[9,8],[8],[9],[3]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[12,11,10,7,6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[3,9,8,2,1],[9,7,6,4,3,0,2],[11,7,6,4,3,0,8],[3],[3,9],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_36

private lemma n_14B_37 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[5],[11,10,1],[12,10,2],[9,8],[8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[11,7,6,4,3,0,8],[],[9],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_14B_32 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_33 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_34 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_35 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c8 0 1 2 9 10 8 rfl (
    StepProof.c8 0 2 1 8 10 9 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_36 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_38 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[5],[11,10,1],[10,2],[9,8],[8]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[7,6,4,3,0,8],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 9) (by omega) (by decide) (cs := [11]) rfl (
    StepProof.c4 10 8 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_37 hcard hdegr hdeg3 hno44 hr3 hno hs')
    ))

private def s_14B_39 : List Nat := [
  3,2,6,0,3,4,0,3,0,2,7,0,6,3,0,6,3,1,5,6,3,0,1,8,1,5,6,3,0,1,8,1,5,6,3,0,2,9,4,1,0,1,2,9,11,
  8,2,10,0,8,1,1,8,1,2,0,3,4,1,8,1,0,4,11,9,1,8,1,0,3,6,7,1,0,2,1,8,11,9,2,13,0,4,3,1,4,0,1,2,9,
  11,1,4,0,2,1,8,11,1,4,0,2,9,11,8,1,4,3,0,1,2,9,1,4,0,1,8,11,9,1,3,0,2,9,11,8,1,3,4,0,1,2,9,1,3,
  0,1,8,11,9,13,0,6,3,0,6,3,0,6,5,1,6,3,0,2,9,11,1,6,3,0,1,8,11,1,6,3,0,2,1,8,1,6,3,0,1,2,9,1,6,
  3,0,1,2,9,2,7,0,3,4,0,3,0,2,6,0,7,3,0,7,3,1,5,7,3,0,1,8,1,5,7,3,0,1,8,1,5,7,3,0,2,9,4,1,0,
  1,2,9,11,8,2,10,0,8,1,1,8,1,2,0,3,4,1,8,1,0,4,11,9,1,8,1,0,3,7,6,1,0,2,1,8,11,9,2,13,0,4,3,1,4,
  0,1,2,9,11,1,4,0,2,1,8,11,1,4,0,2,9,11,8,1,4,3,0,1,2,9,1,4,0,1,8,11,9,1,3,0,2,9,11,8,1,3,4,0,1,
  2,9,1,3,0,1,8,11,9,13,0,7,3,0,7,3,0,7,5,1,7,3,0,2,9,11,1,7,3,0,1,8,11,1,7,3,0,2,1,8,1,7,3,0,1,
  2,9,1,7,3,0,1,2,9,1,0,1,2,9,11,8,2,4,2,10,0,8,1,1,8,1,2,0,3,4,1,8,1,0,4,6,5,1,8,1,2,0,4,3,1,
  8,1,0,3,11,9,10,2,10,0,8,1,1,8,1,0,4,7,5,1,8,1,2,0,3,4,1,8,1,2,0,4,3,1,8,1,0,3,11,9,10,1,0,1,2,
  9,11,8,0,0,3,1,0,2,1,8,11,9,10,0,8,1,2,10,0,6,5,1,8,1,2,0,4,3,1,8,1,0,3,11,9,1,8,1,2,0,3,4,2,10,
  1,8,1,2,0,4,3,1,8,1,0,3,11,9,1,8,1,2,0,3,4,1,8,1,2,0,4,3,1,8,1,0,3,11,9,1,8,1,2,0,3,4,1,0,2,
  1,8,11,9,13,0,3,4,0,3,0,2,13,0,6,5,1,3,0,1,2,9,11,1,3,0,2,1,8,11,1,3,0,2,9,11,8,1,3,4,0,1,2,9,1,
  3,0,1,8,11,9,2,13,1,3,0,1,2,9,11,1,3,0,2,1,8,11,1,3,0,2,9,11,8,1,3,4,0,1,2,9,1,3,0,1,8,11,9,1,3,
  0,1,2,9,11,1,3,0,2,1,8,11,1,3,0,2,9,11,8,1,3,4,0,1,2,9,1,3,0,1,8,11,9]
private theorem hc_14B_39 : checkStream 14 300 13 [[4,3,2,1],[8,2,0],[9,1,0],[4,0],[3,0],[7,6],[5],[5],[11,10,1],[12,11,2],[8],[9,8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[10,7,6,4,3,0,8],[9],[],[]] s_14B_39 = some [] := by rfl
private lemma n_14B_39 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,2,0],[9,1,0],[4,0],[3,0],[7,6],[5],[5],[11,10,1],[12,11,2],[8],[9,8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[10,7,6,4,3,0,8],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_39

private def s_14B_40 : List Nat := [
  3,0,6,5,1,0,1,2,9,11,8,2,4,0,0,3,2,4,1,0,1,2,9,11,8,0,0,3,1,0,2,1,8,11,9,6,2,10,0,8,1,1,8,1,0,
  3,6,5,1,8,1,2,0,6,3,1,8,1,0,3,11,9,1,8,11,3,6,0,4,1,3,11,8,1,0,4,1,3,0,2,9,11,8,1,5,7,4,0,1,8,
  1,3,0,1,8,11,9,1,3,11,8,1,0,4,1,0,1,2,9,11,8,0,0,3,1,0,2,1,8,11,9,4,1,0,2,1,8,11,9,4,0,0,3,2,4,
  1,0,1,2,9,11,8,2,6,1,5,7,4,11,8,1,1,3,0,1,8,11,4,1,3,0,2,9,11,8,1,5,7,4,0,1,8,1,3,0,1,8,11,9,2,
  13,0,6,3,0,6,5,1,3,0,1,2,9,11,1,3,0,2,1,8,11,1,3,0,2,9,11,8,1,6,3,0,1,2,9,1,3,0,1,8,11,9,1,0,2,
  1,8,11,9,0,0,3,1,0,1,2,9,11,8,2,4,0,11,9,0,0,3,1,0,2,1,8,11,9,0,0,3]
private theorem hc_14B_40 : checkStream 14 300 13 [[4,3,2,1],[8,2,0],[9,1,0],[6,0],[0],[7,6],[3,5],[5],[11,10,1],[12,11,2],[8],[9,8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[4,9,8,2,1],[3,9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[10,7,6,4,3,0,8],[9],[],[]] s_14B_40 = some [] := by rfl
private lemma n_14B_40 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,2,0],[9,1,0],[6,0],[0],[7,6],[3,5],[5],[11,10,1],[12,11,2],[8],[9,8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[4,9,8,2,1],[3,9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[10,7,6,4,3,0,8],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_40

private def s_14B_41 : List Nat := [
  3,1,0,1,2,9,11,8,2,4,2,4,0,0,3,1,0,1,2,9,11,8,0,0,3,1,0,2,1,8,11,9,6,1,5,7,3,11,8,1,1,4,0,1,8,
  11,3,1,4,0,2,9,11,8,1,5,7,3,0,1,8,1,4,0,1,8,11,9,2,13,0,6,4,0,6,5,1,4,0,1,2,9,11,1,4,0,2,1,8,11,
  1,4,0,2,9,11,8,1,6,4,0,1,2,9,1,4,0,1,8,11,9,0,0,3,1,0,1,2,9,11,8,0,0,3,1,0,2,1,8,11,9,4,1,0,2,
  1,8,11,9,4,2,4,0,0,3,1,0,1,2,9,11,8,2,6,2,10,0,8,1,1,8,1,0,4,6,5,1,8,1,2,0,6,4,1,8,1,0,4,11,9,
  1,8,11,4,6,0,3,1,4,11,8,1,0,3,1,4,0,2,9,11,8,1,5,7,3,0,1,8,1,4,0,1,8,11,9,1,4,11,8,1,0,3,1,0,2,
  1,8,11,9,0,0,3,0,0,3,1,0,1,2,9,11,8,2,4,0,11,9,0,0,3,1,0,2,1,8,11,9,0,0,3]
private theorem hc_14B_41 : checkStream 14 300 13 [[4,3,2,1],[8,2,0],[9,1,0],[7,0],[0],[7,6],[5],[3,5],[11,10,1],[12,11,2],[8],[9,8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[10,7,6,4,3,0,8],[9],[],[]] s_14B_41 = some [] := by rfl
private lemma n_14B_41 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,2,0],[9,1,0],[7,0],[0],[7,6],[5],[3,5],[11,10,1],[12,11,2],[8],[9,8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[10,7,6,4,3,0,8],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_41

private def s_14B_42 : List Nat := [
  3,0,11,9,4,2,4,0,6,5,1,0,1,2,9,11,8,0,0,3,1,0,2,1,8,11,9,0,0,3,2,4,1,0,1,2,9,11,8,0,0,3,1,0,2,
  1,8,11,9,0,0,3,1,0,1,2,9,11,8,0,0,3,1,0,2,1,8,11,9,0,0,3]
private theorem hc_14B_42 : checkStream 14 300 13 [[4,3,2,1],[8,2,0],[9,1,0],[11,0],[0],[7,6],[5],[5],[11,10,1],[12,11,2],[8],[3,9,8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[10,7,6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[3,9,8,2,1],[9,7,6,4,3,0,2],[10,7,6,4,3,0,8],[3,9],[],[]] s_14B_42 = some [] := by rfl
private lemma n_14B_42 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,2,0],[9,1,0],[11,0],[0],[7,6],[5],[5],[11,10,1],[12,11,2],[8],[3,9,8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[10,7,6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[3,9,8,2,1],[9,7,6,4,3,0,2],[10,7,6,4,3,0,8],[3,9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_42

private def s_14B_43 : List Nat := [
  3]
private theorem hc_14B_43 : checkStream 14 300 14 [[4,3,2,1],[8,2,0],[9,1,0],[13,0],[0],[7,6],[5],[5],[11,10,1],[12,11,2],[8],[9,8],[9],[3]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[12,11,10,7,6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[3,9,8,2,1],[9,7,6,4,3,0,2],[10,7,6,4,3,0,8],[3,9],[3],[3],[]] s_14B_43 = some [] := by rfl
private lemma n_14B_43 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,2,0],[9,1,0],[13,0],[0],[7,6],[5],[5],[11,10,1],[12,11,2],[8],[9,8],[9],[3]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[12,11,10,7,6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[3,9,8,2,1],[9,7,6,4,3,0,2],[10,7,6,4,3,0,8],[3,9],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_43

private lemma n_14B_44 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[5],[11,10,1],[12,11,2],[8],[9,8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[10,7,6,4,3,0,8],[9],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_14B_39 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_40 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_41 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c8 0 1 2 9 11 8 rfl (
    StepProof.sub (fun hs' => n_14B_42 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c8 0 2 1 8 11 9 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_43 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_45 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[5],[11,10,1],[11,2],[8],[9,8]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[10,7,6,4,3,0,8],[9],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 9) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14B_44 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private def s_14B_46 : List Nat := [
  3,2,6,0,3,4,0,3,0,2,7,0,6,3,0,6,3,1,5,6,3,0,1,8,1,5,6,3,0,1,8,1,5,6,3,0,2,9,1,5,6,3,0,2,9,
  1,3,4,0,2,1,8,1,3,4,0,2,1,8,1,3,4,0,1,2,9,1,3,4,0,1,2,9,2,7,0,3,4,0,3,0,2,6,0,7,3,0,7,3,1,
  5,7,3,0,1,8,1,5,7,3,0,1,8,1,5,7,3,0,2,9,1,5,7,3,0,2,9,1,3,4,0,2,1,8,1,3,4,0,2,1,8,1,3,4,0,
  1,2,9,1,3,4,0,1,2,9,2,10,0,3,4,0,3,0,2,4,0,3,10,1,0,1,8,10,6,5,2,11,0,4,3,0,8,10,1,4,0,3,10,6,5,
  0,4,3,1,4,3,0,1,2,9,1,4,3,0,1,2,9,1,3,10,8,1,2,9,1,3,10,8,1,2,9,2,4,1,0,1,8,10,7,5,0,3,10,2,11,
  0,4,3,1,4,0,3,10,7,5,0,8,10,0,4,3,1,4,3,0,1,2,9,1,4,3,0,1,2,9,1,3,10,8,1,2,9,1,3,10,8,1,2,9,1,
  3,4,0,2,1,8,1,3,4,0,1,2,9,1,3,4,0,1,2,9,2,11,0,3,4,0,3,0,2,4,0,3,11,1,0,1,8,11,6,5,2,10,0,4,3,
  0,8,11,1,4,0,3,11,6,5,0,4,3,1,4,3,0,1,2,9,1,4,3,0,1,2,9,1,3,11,8,1,2,9,1,3,11,8,1,2,9,2,4,1,0,
  1,8,11,7,5,0,3,11,2,10,0,4,3,1,4,0,3,11,7,5,0,8,11,0,4,3,1,4,3,0,1,2,9,1,4,3,0,1,2,9,1,3,11,8,1,
  2,9,1,3,11,8,1,2,9,1,3,4,0,2,1,8,1,3,4,0,1,2,9,1,3,4,0,1,2,9,2,4,2,13,0,9,2,1,9,2,1,0,3,4,1,
  9,2,0,4,6,5,1,9,12,3,0,2,1,1,9,12,3,0,1,8,1,9,12,3,0,1,8,1,9,2,1,0,4,3,2,13,0,9,2,1,9,2,0,4,7,
  5,1,9,2,1,0,3,4,1,9,12,3,0,2,1,1,9,12,3,0,1,8,1,9,12,3,0,1,8,1,9,2,1,0,4,3,1,3,12,9,2,1,8,1,3,
  12,9,2,1,8,0,0,3,2,12,0,3,4,2,13,0,4,3,0,9,12,1,4,0,3,12,6,5,1,4,3,12,9,2,1,1,4,3,0,2,1,8,1,4,3,
  0,2,1,8,0,4,3,2,13,0,4,3,1,4,0,3,12,7,5,0,9,12,1,4,3,12,9,2,1,1,4,3,0,2,1,8,1,4,3,0,2,1,8,0,4,
  3,1,3,4,13,9,2,1,1,3,4,0,2,1,8,1,3,4,0,2,1,8,0,3,4,2,4,2,12,0,9,2,1,9,2,1,0,3,4,1,9,2,0,4,6,
  5,1,9,13,3,0,2,1,1,9,13,3,0,1,8,1,9,13,3,0,1,8,1,9,2,1,0,4,3,2,12,0,9,2,1,9,2,0,4,7,5,1,9,2,1,
  0,3,4,1,9,13,3,0,2,1,1,9,13,3,0,1,8,1,9,13,3,0,1,8,1,9,2,1,0,4,3,1,3,13,9,2,1,8,1,3,13,9,2,1,8,
  2,12,0,4,3,2,13,0,3,4,0,9,12,1,3,0,4,12,6,5,1,3,4,12,9,2,1,1,3,4,0,2,1,8,1,3,4,0,2,1,8,0,3,4,2,
  13,0,3,4,1,3,0,4,12,7,5,0,9,12,1,3,4,12,9,2,1,1,3,4,0,2,1,8,1,3,4,0,2,1,8,0,3,4,1,4,3,13,9,2,1,
  1,4,3,0,2,1,8,1,4,3,0,2,1,8,0,4,3,0,0,3]
private theorem hc_14B_46 : checkStream 14 300 14 [[4,3,2,1],[8,2,0],[9,1,0],[4,0],[3,0],[7,6],[5],[5],[11,10,1],[13,12,2],[8],[8],[9],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[11,10,7,6,4,3,0,8],[9],[9],[],[]] s_14B_46 = some [] := by rfl
private lemma n_14B_46 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,2,0],[9,1,0],[4,0],[3,0],[7,6],[5],[5],[11,10,1],[13,12,2],[8],[8],[9],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[11,10,7,6,4,3,0,8],[9],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_46

private def s_14B_47 : List Nat := [
  7,2,3,0,6,5,1,6,5,7,0,1,8,1,6,5,7,0,1,8,1,6,5,7,0,2,9,1,6,5,7,0,2,9,0,5,6,2,7,2,3,1,6,7,4,
  0,1,8,1,6,7,4,0,1,8,1,6,7,4,0,2,9,1,6,7,4,0,2,9,1,5,6,3,0,1,8,1,5,6,3,0,1,8,1,5,6,3,0,2,9,
  1,5,6,3,0,2,9,2,7,1,5,6,3,0,1,8,1,5,6,3,0,1,8,1,5,6,3,0,2,9,1,5,6,3,0,2,9,1,5,6,3,0,1,8,1,
  5,6,3,0,1,8,1,5,6,3,0,2,9,1,5,6,3,0,2,9]
private theorem hc_14B_47 : checkStream 14 300 14 [[4,3,2,1],[8,2,0],[9,1,0],[6,0],[0],[7,6],[3,5],[5],[11,10,1],[13,12,2],[8],[8],[9],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[4,9,8,2,1],[3,9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[11,10,7,6,4,3,0,8],[9],[9],[],[]] s_14B_47 = some [] := by rfl
private lemma n_14B_47 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,2,0],[9,1,0],[6,0],[0],[7,6],[3,5],[5],[11,10,1],[13,12,2],[8],[8],[9],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[4,9,8,2,1],[3,9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[11,10,7,6,4,3,0,8],[9],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_47

private def s_14B_48 : List Nat := [
  6,2,3,1,7,5,6,0,1,8,1,7,5,6,0,1,8,1,7,5,6,0,2,9,1,7,5,6,0,2,9,2,6,2,3,1,7,6,4,0,1,8,1,7,6,
  4,0,1,8,1,7,6,4,0,2,9,1,7,6,4,0,2,9,1,5,7,3,0,1,8,1,5,7,3,0,1,8,1,5,7,3,0,2,9,1,5,7,3,0,2,
  9,2,6,1,5,7,3,0,1,8,1,5,7,3,0,1,8,1,5,7,3,0,2,9,1,5,7,3,0,2,9,1,5,7,3,0,1,8,1,5,7,3,0,1,8,
  1,5,7,3,0,2,9,1,5,7,3,0,2,9]
private theorem hc_14B_48 : checkStream 14 300 14 [[4,3,2,1],[8,2,0],[9,1,0],[7,0],[0],[7,6],[5],[3,5],[11,10,1],[13,12,2],[8],[8],[9],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[11,10,7,6,4,3,0,8],[9],[9],[],[]] s_14B_48 = some [] := by rfl
private lemma n_14B_48 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,2,0],[9,1,0],[7,0],[0],[7,6],[5],[3,5],[11,10,1],[13,12,2],[8],[8],[9],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[11,10,7,6,4,3,0,8],[9],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_48

private def s_14B_49 : List Nat := [
  3,0,10,8,1,10,8,1,0,2,9,1,10,8,1,0,2,9]
private theorem hc_14B_49 : checkStream 14 300 14 [[4,3,2,1],[8,2,0],[9,1,0],[10,0],[0],[7,6],[5],[5],[11,10,1],[13,12,2],[3,8],[8],[9],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[7,6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[3,9,8,2,1],[9,7,6,4,3,0,2],[11,10,7,6,4,3,0,8],[9],[9],[],[]] s_14B_49 = some [] := by rfl
private lemma n_14B_49 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,2,0],[9,1,0],[10,0],[0],[7,6],[5],[5],[11,10,1],[13,12,2],[3,8],[8],[9],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[7,6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[3,9,8,2,1],[9,7,6,4,3,0,2],[11,10,7,6,4,3,0,8],[9],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_49

private def s_14B_50 : List Nat := [
  3,1,11,8,1,0,2,9,1,11,8,1,0,2,9]
private theorem hc_14B_50 : checkStream 14 300 14 [[4,3,2,1],[8,2,0],[9,1,0],[11,0],[0],[7,6],[5],[5],[11,10,1],[13,12,2],[8],[3,8],[9],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[10,7,6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[3,9,8,2,1],[9,7,6,4,3,0,2],[11,10,7,6,4,3,0,8],[3,9],[9],[],[]] s_14B_50 = some [] := by rfl
private lemma n_14B_50 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,2,0],[9,1,0],[11,0],[0],[7,6],[5],[5],[11,10,1],[13,12,2],[8],[3,8],[9],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[10,7,6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[3,9,8,2,1],[9,7,6,4,3,0,2],[11,10,7,6,4,3,0,8],[3,9],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_50

private def s_14B_51 : List Nat := [
  3,0,12,9]
private theorem hc_14B_51 : checkStream 14 300 14 [[4,3,2,1],[8,2,0],[9,1,0],[12,0],[0],[7,6],[5],[5],[11,10,1],[13,12,2],[8],[8],[3,9],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[11,10,7,6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[3,9,8,2,1],[9,7,6,4,3,0,2],[11,10,7,6,4,3,0,8],[3,9],[3,9],[],[]] s_14B_51 = some [] := by rfl
private lemma n_14B_51 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,2,0],[9,1,0],[12,0],[0],[7,6],[5],[5],[11,10,1],[13,12,2],[8],[8],[3,9],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[11,10,7,6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[3,9,8,2,1],[9,7,6,4,3,0,2],[11,10,7,6,4,3,0,8],[3,9],[3,9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_51

private def s_14B_52 : List Nat := [
  3]
private theorem hc_14B_52 : checkStream 14 300 14 [[4,3,2,1],[8,2,0],[9,1,0],[13,0],[0],[7,6],[5],[5],[11,10,1],[13,12,2],[8],[8],[9],[3,9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[12,11,10,7,6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[3,9,8,2,1],[9,7,6,4,3,0,2],[11,10,7,6,4,3,0,8],[3,9],[3,9],[3],[]] s_14B_52 = some [] := by rfl
private lemma n_14B_52 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,2,0],[9,1,0],[13,0],[0],[7,6],[5],[5],[11,10,1],[13,12,2],[8],[8],[9],[3,9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[12,11,10,7,6,4,9,8,2,1],[3,9,8,2,1],[0],[3,9,8,2,1],[3,9,8,2,1],[9,7,6,4,3,0,2],[11,10,7,6,4,3,0,8],[3,9],[3,9],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_52

private lemma n_14B_53 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[5],[11,10,1],[13,12,2],[8],[8],[9],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[11,10,7,6,4,3,0,8],[9],[9],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,10,11,12,13]) rfl (
    StepProof.sub (fun hs' => n_14B_46 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_47 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_48 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_49 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_50 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_51 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_52 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ hmN _ => by omega)
    )    )    )    )    )    )    ))

private lemma n_14B_54 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[5],[11,10,1],[12,2],[8],[8],[9]] [[9,8,5],[7,6,4,3],[8,7,6,4,3],[9,8,2,1],[9,8,2,1],[0],[9,8,2,1],[9,8,2,1],[9,7,6,4,3,0,2],[11,10,7,6,4,3,0,8],[9],[9],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 9) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14B_53 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14B_55 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[5],[11,10,1],[2],[8],[8]] [[8,5],[7,6,4,3],[8,7,6,4,3],[8,2,1],[8,2,1],[0],[8,2,1],[8,2,1],[9,7,6,4,3,0,2],[8],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 9) (by omega) (by decide) (cs := [0,3,4,6,7,10,11]) rfl (
    StepProof.c4 2 1 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.sub (fun hs' => n_14B_30 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_31 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_38 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_45 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_54 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    )    ))

private lemma n_14B_56 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[5],[10,1],[2],[8]] [[8,5],[7,6,4,3],[8,7,6,4,3],[8,2,1],[8,2,1],[0],[8,2,1],[8,2,1],[9,7,6,4,3,0,2],[8],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14B_55 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14B_57 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,2,0],[9,1,0],[0],[0],[7,6],[5],[5],[1],[2]] [[5],[7,6,4,3],[8,7,6,4,3],[2,1],[2,1],[0],[2,1],[2,1],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,3,4,6,7,9]) rfl (
    StepProof.c4 1 2 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_28 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_29 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_56 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_58 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,2,0],[1,0],[0],[0],[7,6],[5],[5],[1]] [[5],[7,6,4,3],[],[1],[1],[0],[1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,6,7,8]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_21 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_27 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_57 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_59 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[2,0],[1,0],[0],[0],[7,6],[5],[5]] [[5],[],[],[],[],[0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 1) (by omega) (by decide) (cs := [3,4,6,7]) rfl (
    StepProof.c4 2 0 rfl (
    StepProof.c4 2 0 rfl (
    StepProof.sub (fun hs' => n_14B_7 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_15 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_58 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_14B_60 : List Nat := [
  6,0,1,3,0,1,0,0,1,0,0,1,3,7,0,3,1,0,3,0,0,3,0,0,5,6,2,2,2,1,0,1,3,7,5,6,1,0,3,1,6,5,7,4,1,
  0,1,3,7,5,6,1,0,3,1,6,5,7,0,0,2,10,0,2,4,1,2,0,3,7,5,6,1,2,0,1,6,5,7,0,2,4,10,8,0,6,1,2,8,1,
  6,1,3,0,2,4,1,6,1,0,4,2,10,1,6,1,0,4,2,10,1,6,1,3,0,2,4,1,6,1,0,4,2,10,1,6,1,0,4,2,10,1,0,1,3,
  7,5,6,1,0,3,1,6,5,7,2,4,1,0,1,3,7,5,6,1,0,3,1,6,5,7,0,0,2,0,0,2,4,8,0,6,1,2,8,1,6,5,7,3,0,
  2,1,6,5,7,3,0,2,1,6,5,7,3,0,4,1,6,5,7,3,0,4,1,6,5,7,3,0,2,1,6,5,7,3,0,2,1,6,5,7,3,0,4,1,6,
  5,7,3,0,4]
private theorem hc_14B_60 : checkStream 14 300 8 [[4,3,2,1],[6,3,0],[0],[7,1,0],[0],[7,6],[1,5],[3,5]] [[5],[4,2],[3,1],[6,4,2],[3,1],[0],[3],[]] s_14B_60 = some [] := by rfl
private lemma n_14B_60 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[6,3,0],[0],[7,1,0],[0],[7,6],[1,5],[3,5]] [[5],[4,2],[3,1],[6,4,2],[3,1],[0],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_60

private def s_14B_61 : List Nat := [
  8,0,3,1,0,3,0,0,3,0,2,8,9,0,8,3,1,8,7,5,6,1,0,1,8,7,5,6,1,0,9,2,2,2,1,0,1,6,7,8,9,1,0,1,6,
  7,8,9,4,1,0,1,6,7,8,9,1,0,1,6,7,8,9,0,0,2,12,0,2,4,1,2,0,1,6,5,7,1,2,0,1,6,7,8,1,2,0,1,3,8,
  9,1,2,0,1,3,8,9,0,2,4,1,0,1,6,7,8,9,1,0,1,6,7,8,9,2,4,1,0,1,6,7,8,9,1,0,1,6,7,8,9,0,0,2,0,
  0,2,8,7,0,6,1,2,2,1,7,5,6,1,3,0,1,7,5,6,1,3,8,1,7,5,6,1,3,8,11,1,2,7,5,6,1,3,0,2,0,1,2,7,5,
  6,1,3,1,2,7,6,1,3,8,1,2,7,6,1,3,8,11,12,0,11,2,1,11,2,7,6,1,0,1,11,2,7,6,1,3,1,11,2,0,1,3,8,1,11,
  2,0,1,3,8,2,12,2,4,1,7,5,6,1,3,0,1,7,5,6,1,3,8,1,7,5,6,1,3,8,11,1,4,7,5,6,1,3,0,4,0,1,4,7,5,
  6,1,3,1,4,7,6,1,3,8,1,4,7,6,1,3,8,11,12,0,11,4,1,11,4,7,6,1,0,1,11,4,7,6,1,3,1,11,4,0,1,3,8,1,11,
  4,0,1,3,8,2,12,1,5,6,1,0,3,8,1,5,6,1,0,3,8,11,2,11,1,7,5,6,1,3,0,1,7,5,6,1,3,0,0,0,3,1,7,5,6,
  1,3,8,1,7,5,6,1,3,8,12,1,11,7,5,6,1,3,0,11,0,0,11,0,1,11,7,5,6,1,3,1,11,7,6,1,3,8,1,11,7,6,1,3,8,
  12,1,7,5,6,1,3,0,1,7,5,6,1,3,0,1,7,5,6,1,0,3,1,7,5,6,1,3,8,1,7,5,6,1,3,8,11,12,1,11,7,5,6,1,3,
  1,11,7,5,6,1,0,1,11,7,5,6,1,0,1,11,7,5,6,1,3,1,11,7,6,1,3,8,1,11,7,6,1,3,8,2,12]
private theorem hc_14B_61 : checkStream 14 300 9 [[4,3,2,1],[6,3,0],[0],[8,1,0],[0],[7,6],[7,1,5],[6,5],[3]] [[6,5],[4,2],[6,3,1],[7,6,4,2],[6,3,1],[0],[4,2,0,3],[3],[]] s_14B_61 = some [] := by rfl
private lemma n_14B_61 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[6,3,0],[0],[8,1,0],[0],[7,6],[7,1,5],[6,5],[3]] [[6,5],[4,2],[6,3,1],[7,6,4,2],[6,3,1],[0],[4,2,0,3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_61

private def s_14B_62 : List Nat := [
  8,2,7,0,8,3,1,5,6,9,8,3,0,1,5,6,9,8,3,0,0,5,6,9,0,6,1,1,6,5,7,8,3,0,1,6,5,7,8,3,0,0,8,7,10,
  1,7,5,6,9,8,3,1,7,5,6,1,3,0,1,7,5,6,1,3,0,1,7,5,6,1,0,3,1,7,8,3,1,6,9,10,2,2,2,1,4,0,1,3,8,
  9,1,0,1,3,8,7,10,1,0,1,3,8,7,10,2,2,1,0,1,3,8,7,10,1,0,1,3,8,7,10,1,0,1,3,8,7,10,1,0,1,3,8,7,10,
  9,0,6,1,1,6,5,7,8,3,0,1,6,5,7,8,3,0,0,6,5,2,7,0,8,3,1,8,10,9,6,1,0,1,8,10,9,6,1,0,1,5,6,1,0,
  3,8,9,1,6,1,0,3,8,7,10,0,8,3,1,8,7,5,6,1,0,1,8,7,5,6,1,0,0,8,7,1,8,3,0,1,6,9,12,1,9,6,5,7,8,
  3,1,9,10,8,3,1,0,1,9,10,8,3,1,0,0,9,10,1,9,6,1,3,8,7,0,9,10,9,10,0,8,3,1,8,7,5,6,1,0,1,8,7,5,6,
  1,0,1,8,3,0,1,6,5,1,8,3,0,1,6,9,1,8,3,0,1,6,9,10]
private theorem hc_14B_62 : checkStream 14 300 10 [[4,3,2,1],[6,3,0],[0],[8,1,0],[0],[7,6],[9,1,5],[8,5],[7,3],[6]] [[8,6,5],[4,2],[8,6,3,1],[7,6,4,2],[8,6,3,1],[0],[8,7,4,2,0,3],[6,3],[4,2,0,6],[]] s_14B_62 = some [] := by rfl
private lemma n_14B_62 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[6,3,0],[0],[8,1,0],[0],[7,6],[9,1,5],[8,5],[7,3],[6]] [[8,6,5],[4,2],[8,6,3,1],[7,6,4,2],[8,6,3,1],[0],[8,7,4,2,0,3],[6,3],[4,2,0,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_62

private def s_14B_63 : List Nat := [
  7,1,5,6,9,8,3,1,1,5,6,9,8,3,0,1,5,6,9,8,3,0,0,5,6,7,8,1,3,0,1,6,5,7,1,3,0,1,6,5,7,10,1,7,5,
  6,9,8,3,1,7,5,6,1,3,0,1,7,5,6,1,3,0,1,7,5,6,1,3,8,2,10,1,7,5,6,1,3,8,11,1,7,5,6,9,8,3,1,7,5,
  6,1,3,0,1,7,5,6,1,3,0,1,7,5,6,1,3,8,1,7,5,6,1,3,8,0,7,10,1,7,5,6,1,3,8,10]
private theorem hc_14B_63 : checkStream 14 300 10 [[4,3,2,1],[6,3,0],[0],[8,1,0],[0],[7,6],[9,1,5],[5],[9,3],[8,6]] [[8,6,5],[4,2],[8,6,3,1],[7,6,4,2],[8,6,3,1],[0],[8,7,4,2,0,3],[8,6,3],[7,4,2,0,6],[]] s_14B_63 = some [] := by rfl
private lemma n_14B_63 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[6,3,0],[0],[8,1,0],[0],[7,6],[9,1,5],[5],[9,3],[8,6]] [[8,6,5],[4,2],[8,6,3,1],[7,6,4,2],[8,6,3,1],[0],[8,7,4,2,0,3],[8,6,3],[7,4,2,0,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_63

private def s_14B_64 : List Nat := [
  8,7,2,7,2,2,0,7,0,2,9,0,2,7,0,2,0,1,2,7,0,1,3,8,1,2,7,0,1,3,8,12,0,9,2,1,9,6,5,7,2,0,1,9,2,
  7,0,1,3,1,9,2,0,1,3,8,1,9,2,0,1,3,8,12,1,7,5,6,1,3,8,1,7,5,6,1,3,8,12,0,2,7,0,2,0,1,2,7,5,6,
  1,3,1,2,7,0,3,1,6,1,2,7,0,1,3,8,1,2,7,0,1,3,8,12,2,4,0,7,0,2,9,0,4,7,0,4,0,1,4,7,0,1,3,8,1,
  4,7,0,1,3,8,12,0,9,4,1,9,6,5,7,4,0,1,9,4,7,0,1,3,1,9,4,0,1,3,8,1,9,4,0,1,3,8,12,1,7,5,6,1,3,
  8,1,7,5,6,1,3,8,12,0,4,7,0,4,0,1,4,7,5,6,1,3,1,4,7,0,3,1,6,1,4,7,0,1,3,8,1,4,7,0,1,3,8,12,0,
  5,6,1,5,6,1,0,3,8,1,5,6,1,0,3,8,12,2,12,0,7,0,0,7,0,0,0,3,2,9,0,6,1,0,12,0,0,12,0,1,6,5,7,0,3,
  8,1,6,5,7,0,3,8,13,0,9,12,1,9,6,5,7,12,0,1,9,6,5,7,12,0,1,9,6,5,7,0,3,1,9,6,1,0,3,8,1,9,6,1,0,
  3,8,1,7,5,6,1,3,8,1,7,5,6,1,3,8,13,0,12,7,0,12,0,0,12,0,1,12,7,5,6,1,3,1,12,7,0,3,1,6,1,12,7,0,1,
  3,8,1,12,7,0,1,3,8,0,7,0,0,7,0,1,7,5,6,1,0,3,2,9,0,6,1,1,12,7,5,6,1,0,1,12,7,5,6,1,0,1,6,5,7,
  0,3,8,1,6,5,7,0,3,8,12,1,7,5,6,1,3,8,1,7,5,6,1,3,8,1,7,0,3,1,6,9,1,7,5,6,1,3,8,1,7,5,6,1,3,
  8,12,2,7,0,2,0,0,5,6,1,5,6,1,0,3,8,1,5,6,1,0,3,8,12,0,7,2,1,7,5,6,1,3,0,1,7,5,6,1,3,0,1,7,5,
  6,1,0,3,1,7,2,0,3,1,6,1,7,2,0,1,3,8,1,7,2,0,1,3,8,12,2,7,0,5,6,1,5,6,1,0,3,8,1,5,6,1,0,3,8,
  12,0,7,4,1,7,5,6,1,3,0,1,7,5,6,1,3,0,1,7,5,6,1,0,3,1,7,4,0,3,1,6,1,7,4,0,1,3,8,1,7,4,0,1,3,
  8,12,0,5,6,1,5,6,1,0,3,8,1,5,6,1,0,3,8,7,12,2,13,0,7,12,1,7,5,6,1,3,0,1,7,5,6,1,3,0,1,7,5,6,1,
  0,3,1,7,12,0,3,1,6,1,7,5,6,1,3,8,1,7,5,6,1,3,8,1,7,5,6,1,3,0,1,7,5,6,1,3,0,1,7,5,6,1,3,0,1,
  7,5,6,1,0,3,2,12,1,7,5,6,1,3,8,1,7,5,6,1,3,8,2,13,1,7,12,9,6,1,3,1,7,5,6,1,3,0,1,7,5,6,1,3,0,
  1,7,5,6,1,0,3,0,7,12,1,7,5,6,1,3,8,1,7,5,6,1,3,8,1,7,5,6,1,3,8,1,7,5,6,1,3,8,2,12]
private theorem hc_14B_64 : checkStream 14 300 11 [[4,3,2,1],[6,3,0],[0],[8,1,0],[0],[7,6],[9,1,5],[5],[10,3],[6],[8]] [[8,6,5],[4,2],[8,6,3,1],[7,6,4,2],[8,6,3,1],[0],[8,7,4,2,0,3],[8,6,3],[9,7,4,2,0,6],[8],[]] s_14B_64 = some [] := by rfl
private lemma n_14B_64 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[6,3,0],[0],[8,1,0],[0],[7,6],[9,1,5],[5],[10,3],[6],[8]] [[8,6,5],[4,2],[8,6,3,1],[7,6,4,2],[8,6,3,1],[0],[8,7,4,2,0,3],[8,6,3],[9,7,4,2,0,6],[8],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_64

private lemma n_14B_65 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[6,3,0],[0],[8,1,0],[0],[7,6],[9,1,5],[5],[3],[6]] [[6,5],[4,2],[6,3,1],[7,6,4,2],[6,3,1],[0],[8,7,4,2,0,3],[6,3],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,2,4,7,9]) rfl (
    StepProof.c4 3 1 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.sub (fun hs' => n_14B_62 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_63 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_64 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_66 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[6,3,0],[0],[8,1,0],[0],[7,6],[1,5],[5],[3]] [[5],[4,2],[3,1],[7,6,4,2],[3,1],[0],[3],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 6) (by omega) (by decide) (cs := [0,2,4,7,8]) rfl (
    StepProof.c4 1 3 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_61 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_65 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_67 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[6,3,0],[0],[1,0],[0],[7,6],[1,5],[5]] [[5],[4,2],[1],[],[1],[0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [2,4,6,7]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.sub (fun hs' => n_14B_60 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_66 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_14B_68 : List Nat := [
  6,0,3,1,0,3,0,0,3,0,0,3,1,7,0,1,3,0,1,0,0,1,0,0,5,6,2,2,2,1,0,3,1,7,5,6,1,0,1,3,6,5,7,4,1,
  0,3,1,7,5,6,1,0,1,3,6,5,7,0,0,2,10,0,2,4,1,2,0,1,7,5,6,1,2,0,3,6,5,7,0,2,4,10,8,0,6,3,2,8,1,
  6,3,1,0,2,4,1,6,3,0,4,2,10,1,6,3,0,4,2,10,1,6,3,1,0,2,4,1,6,3,0,4,2,10,1,6,3,0,4,2,10,1,0,3,1,
  7,5,6,1,0,1,3,6,5,7,2,4,1,0,3,1,7,5,6,1,0,1,3,6,5,7,0,0,2,0,0,2,4,8,0,6,3,2,8,1,6,5,7,1,0,
  2,1,6,5,7,1,0,2,1,6,5,7,1,0,4,1,6,5,7,1,0,4,1,6,5,7,1,0,2,1,6,5,7,1,0,2,1,6,5,7,1,0,4,1,6,
  5,7,1,0,4]
private theorem hc_14B_68 : checkStream 14 300 8 [[4,3,2,1],[7,3,0],[0],[6,1,0],[0],[7,6],[3,5],[1,5]] [[5],[6,4,2],[3,1],[4,2],[3,1],[0],[1],[]] s_14B_68 = some [] := by rfl
private lemma n_14B_68 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[7,3,0],[0],[6,1,0],[0],[7,6],[3,5],[1,5]] [[5],[6,4,2],[3,1],[4,2],[3,1],[0],[1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_68

private def s_14B_69 : List Nat := [
  8,0,3,1,0,3,0,0,3,0,2,8,9,0,8,3,1,8,6,5,7,1,0,1,8,6,5,7,1,0,9,2,2,2,1,0,1,7,6,8,9,1,0,1,7,
  6,8,9,4,1,0,1,7,6,8,9,1,0,1,7,6,8,9,0,0,2,12,0,2,4,1,2,0,1,7,5,6,1,2,0,1,7,6,8,1,2,0,1,3,8,
  9,1,2,0,1,3,8,9,0,2,4,1,0,1,7,6,8,9,1,0,1,7,6,8,9,2,4,1,0,1,7,6,8,9,1,0,1,7,6,8,9,0,0,2,0,
  0,2,8,6,0,7,1,2,2,1,6,5,7,1,3,0,1,6,5,7,1,3,8,1,6,5,7,1,3,8,11,1,2,6,5,7,1,3,0,2,0,1,2,6,5,
  7,1,3,1,2,6,7,1,3,8,1,2,6,7,1,3,8,11,12,0,11,2,1,11,2,6,7,1,0,1,11,2,6,7,1,3,1,11,2,0,1,3,8,1,11,
  2,0,1,3,8,2,12,2,4,1,6,5,7,1,3,0,1,6,5,7,1,3,8,1,6,5,7,1,3,8,11,1,4,6,5,7,1,3,0,4,0,1,4,6,5,
  7,1,3,1,4,6,7,1,3,8,1,4,6,7,1,3,8,11,12,0,11,4,1,11,4,6,7,1,0,1,11,4,6,7,1,3,1,11,4,0,1,3,8,1,11,
  4,0,1,3,8,2,12,1,5,7,1,0,3,8,1,5,7,1,0,3,8,11,2,11,1,6,5,7,1,3,0,1,6,5,7,1,3,0,0,0,3,1,6,5,7,
  1,3,8,1,6,5,7,1,3,8,12,1,11,6,5,7,1,3,0,11,0,0,11,0,1,11,6,5,7,1,3,1,11,6,7,1,3,8,1,11,6,7,1,3,8,
  12,1,6,5,7,1,3,0,1,6,5,7,1,3,0,1,6,5,7,1,0,3,1,6,5,7,1,3,8,1,6,5,7,1,3,8,11,12,1,11,6,5,7,1,3,
  1,11,6,5,7,1,0,1,11,6,5,7,1,0,1,11,6,5,7,1,3,1,11,6,7,1,3,8,1,11,6,7,1,3,8,2,12]
private theorem hc_14B_69 : checkStream 14 300 9 [[4,3,2,1],[7,3,0],[0],[8,1,0],[0],[7,6],[7,5],[6,1,5],[3]] [[7,5],[6,4,2],[7,3,1],[7,6,4,2],[7,3,1],[0],[3,1],[4,2,0,3],[]] s_14B_69 = some [] := by rfl
private lemma n_14B_69 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[7,3,0],[0],[8,1,0],[0],[7,6],[7,5],[6,1,5],[3]] [[7,5],[6,4,2],[7,3,1],[7,6,4,2],[7,3,1],[0],[3,1],[4,2,0,3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_69

private def s_14B_70 : List Nat := [
  8,2,6,0,8,3,1,5,7,9,8,3,0,1,5,7,9,8,3,0,0,5,7,9,0,7,1,1,7,5,6,8,3,0,1,7,5,6,8,3,0,0,8,6,10,
  1,6,5,7,9,8,3,1,6,5,7,1,3,0,1,6,5,7,1,3,0,1,6,5,7,1,0,3,1,6,8,3,1,7,9,10,2,2,2,1,4,0,1,3,8,
  9,1,0,1,3,8,6,10,1,0,1,3,8,6,10,2,2,1,0,1,3,8,6,10,1,0,1,3,8,6,10,1,0,1,3,8,6,10,1,0,1,3,8,6,10,
  9,0,7,1,1,7,5,6,8,3,0,1,7,5,6,8,3,0,0,7,5,2,6,0,8,3,1,8,10,9,7,1,0,1,8,10,9,7,1,0,1,5,7,1,0,
  3,8,9,1,7,1,0,3,8,6,10,0,8,3,1,8,6,5,7,1,0,1,8,6,5,7,1,0,0,8,6,1,8,3,0,1,7,9,12,1,9,7,5,6,8,
  3,1,9,10,8,3,1,0,1,9,10,8,3,1,0,0,9,10,1,9,7,1,3,8,6,0,9,10,9,10,0,8,3,1,8,6,5,7,1,0,1,8,6,5,7,
  1,0,1,8,3,0,1,7,5,1,8,3,0,1,7,9,1,8,3,0,1,7,9,10]
private theorem hc_14B_70 : checkStream 14 300 10 [[4,3,2,1],[7,3,0],[0],[8,1,0],[0],[7,6],[8,5],[9,1,5],[6,3],[7]] [[8,7,5],[6,4,2],[8,7,3,1],[7,6,4,2],[8,7,3,1],[0],[7,3,1],[8,6,4,2,0,3],[4,2,0,7],[]] s_14B_70 = some [] := by rfl
private lemma n_14B_70 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,3,0],[0],[8,1,0],[0],[7,6],[8,5],[9,1,5],[6,3],[7]] [[8,7,5],[6,4,2],[8,7,3,1],[7,6,4,2],[8,7,3,1],[0],[7,3,1],[8,6,4,2,0,3],[4,2,0,7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_70

private def s_14B_71 : List Nat := [
  6,1,5,7,9,8,3,1,1,5,7,9,8,3,0,1,5,7,9,8,3,0,0,5,7,6,8,1,3,0,1,7,5,6,1,3,0,1,7,5,6,10,1,6,5,
  7,9,8,3,1,6,5,7,1,3,0,1,6,5,7,1,3,0,1,6,5,7,1,3,8,2,10,1,6,5,7,1,3,8,11,1,6,5,7,9,8,3,1,6,5,
  7,1,3,0,1,6,5,7,1,3,0,1,6,5,7,1,3,8,1,6,5,7,1,3,8,0,6,10,1,6,5,7,1,3,8,10]
private theorem hc_14B_71 : checkStream 14 300 10 [[4,3,2,1],[7,3,0],[0],[8,1,0],[0],[7,6],[5],[9,1,5],[9,3],[8,7]] [[8,7,5],[6,4,2],[8,7,3,1],[7,6,4,2],[8,7,3,1],[0],[8,7,3,1],[8,6,4,2,0,3],[6,4,2,0,7],[]] s_14B_71 = some [] := by rfl
private lemma n_14B_71 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,3,0],[0],[8,1,0],[0],[7,6],[5],[9,1,5],[9,3],[8,7]] [[8,7,5],[6,4,2],[8,7,3,1],[7,6,4,2],[8,7,3,1],[0],[8,7,3,1],[8,6,4,2,0,3],[6,4,2,0,7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_71

private def s_14B_72 : List Nat := [
  8,6,2,6,2,2,0,6,0,2,9,0,2,6,0,2,0,1,2,6,0,1,3,8,1,2,6,0,1,3,8,12,0,9,2,1,9,7,5,6,2,0,1,9,2,
  6,0,1,3,1,9,2,0,1,3,8,1,9,2,0,1,3,8,12,1,6,5,7,1,3,8,1,6,5,7,1,3,8,12,0,2,6,0,2,0,1,2,6,5,7,
  1,3,1,2,6,0,3,1,7,1,2,6,0,1,3,8,1,2,6,0,1,3,8,12,2,4,0,6,0,2,9,0,4,6,0,4,0,1,4,6,0,1,3,8,1,
  4,6,0,1,3,8,12,0,9,4,1,9,7,5,6,4,0,1,9,4,6,0,1,3,1,9,4,0,1,3,8,1,9,4,0,1,3,8,12,1,6,5,7,1,3,
  8,1,6,5,7,1,3,8,12,0,4,6,0,4,0,1,4,6,5,7,1,3,1,4,6,0,3,1,7,1,4,6,0,1,3,8,1,4,6,0,1,3,8,12,0,
  5,7,1,5,7,1,0,3,8,1,5,7,1,0,3,8,12,2,12,0,6,0,0,6,0,0,0,3,2,9,0,7,1,0,12,0,0,12,0,1,7,5,6,0,3,
  8,1,7,5,6,0,3,8,13,0,9,12,1,9,7,5,6,12,0,1,9,7,5,6,12,0,1,9,7,5,6,0,3,1,9,7,1,0,3,8,1,9,7,1,0,
  3,8,1,6,5,7,1,3,8,1,6,5,7,1,3,8,13,0,12,6,0,12,0,0,12,0,1,12,6,5,7,1,3,1,12,6,0,3,1,7,1,12,6,0,1,
  3,8,1,12,6,0,1,3,8,0,6,0,0,6,0,1,6,5,7,1,0,3,2,9,0,7,1,1,12,6,5,7,1,0,1,12,6,5,7,1,0,1,7,5,6,
  0,3,8,1,7,5,6,0,3,8,12,1,6,5,7,1,3,8,1,6,5,7,1,3,8,1,6,0,3,1,7,9,1,6,5,7,1,3,8,1,6,5,7,1,3,
  8,12,2,6,0,2,0,0,5,7,1,5,7,1,0,3,8,1,5,7,1,0,3,8,12,0,6,2,1,6,5,7,1,3,0,1,6,5,7,1,3,0,1,6,5,
  7,1,0,3,1,6,2,0,3,1,7,1,6,2,0,1,3,8,1,6,2,0,1,3,8,12,2,6,0,5,7,1,5,7,1,0,3,8,1,5,7,1,0,3,8,
  12,0,6,4,1,6,5,7,1,3,0,1,6,5,7,1,3,0,1,6,5,7,1,0,3,1,6,4,0,3,1,7,1,6,4,0,1,3,8,1,6,4,0,1,3,
  8,12,0,5,7,1,5,7,1,0,3,8,1,5,7,1,0,3,8,6,12,2,13,0,6,12,1,6,5,7,1,3,0,1,6,5,7,1,3,0,1,6,5,7,1,
  0,3,1,6,12,0,3,1,7,1,6,5,7,1,3,8,1,6,5,7,1,3,8,1,6,5,7,1,3,0,1,6,5,7,1,3,0,1,6,5,7,1,3,0,1,
  6,5,7,1,0,3,2,12,1,6,5,7,1,3,8,1,6,5,7,1,3,8,2,13,1,6,12,9,7,1,3,1,6,5,7,1,3,0,1,6,5,7,1,3,0,
  1,6,5,7,1,0,3,0,6,12,1,6,5,7,1,3,8,1,6,5,7,1,3,8,1,6,5,7,1,3,8,1,6,5,7,1,3,8,2,12]
private theorem hc_14B_72 : checkStream 14 300 11 [[4,3,2,1],[7,3,0],[0],[8,1,0],[0],[7,6],[5],[9,1,5],[10,3],[7],[8]] [[8,7,5],[6,4,2],[8,7,3,1],[7,6,4,2],[8,7,3,1],[0],[8,7,3,1],[8,6,4,2,0,3],[9,6,4,2,0,7],[8],[]] s_14B_72 = some [] := by rfl
private lemma n_14B_72 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[7,3,0],[0],[8,1,0],[0],[7,6],[5],[9,1,5],[10,3],[7],[8]] [[8,7,5],[6,4,2],[8,7,3,1],[7,6,4,2],[8,7,3,1],[0],[8,7,3,1],[8,6,4,2,0,3],[9,6,4,2,0,7],[8],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_72

private lemma n_14B_73 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,3,0],[0],[8,1,0],[0],[7,6],[5],[9,1,5],[3],[7]] [[7,5],[6,4,2],[7,3,1],[7,6,4,2],[7,3,1],[0],[7,3,1],[8,6,4,2,0,3],[7],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,2,4,6,9]) rfl (
    StepProof.c4 3 1 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.sub (fun hs' => n_14B_70 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_71 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_72 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_74 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[7,3,0],[0],[8,1,0],[0],[7,6],[5],[1,5],[3]] [[5],[6,4,2],[3,1],[7,6,4,2],[3,1],[0],[3,1],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,2,4,6,8]) rfl (
    StepProof.c4 1 3 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_69 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_73 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_75 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[7,3,0],[0],[1,0],[0],[7,6],[5],[1,5]] [[5],[6,4,2],[1],[],[1],[0],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [2,4,6,7]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_68 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_74 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_14B_76 : List Nat := [
  8,0,1,3,0,1,0,0,1,0,2,8,9,0,8,1,1,8,7,5,6,3,0,1,8,7,5,6,3,0,9,2,2,2,1,0,3,6,7,8,9,1,0,3,6,
  7,8,9,4,1,0,3,6,7,8,9,1,0,3,6,7,8,9,0,0,2,12,0,2,4,1,2,0,1,3,6,7,1,2,0,3,6,7,8,1,2,0,3,1,8,
  9,1,2,0,3,1,8,9,0,2,4,1,0,3,6,7,8,9,1,0,3,6,7,8,9,2,4,1,0,3,6,7,8,9,1,0,3,6,7,8,9,0,0,2,0,
  0,2,8,7,0,6,3,2,2,1,7,5,6,3,1,0,1,7,5,6,3,1,8,1,7,5,6,3,1,8,11,1,2,7,5,6,3,1,0,2,0,1,2,7,5,
  6,3,1,1,2,7,6,3,1,8,1,2,7,6,3,1,8,11,12,0,11,2,1,11,2,7,6,3,0,1,11,2,7,6,3,1,1,11,2,0,3,1,8,1,11,
  2,0,3,1,8,2,12,2,4,1,7,5,6,3,1,0,1,7,5,6,3,1,8,1,7,5,6,3,1,8,11,1,4,7,5,6,3,1,0,4,0,1,4,7,5,
  6,3,1,1,4,7,6,3,1,8,1,4,7,6,3,1,8,11,12,0,11,4,1,11,4,7,6,3,0,1,11,4,7,6,3,1,1,11,4,0,3,1,8,1,11,
  4,0,3,1,8,2,12,1,5,6,3,0,1,8,1,5,6,3,0,1,8,11,2,11,1,7,5,6,3,1,0,1,7,5,6,3,1,0,0,0,1,1,7,5,6,
  3,1,8,1,7,5,6,3,1,8,12,1,11,7,5,6,3,1,0,11,0,0,11,0,1,11,7,5,6,3,1,1,11,7,6,3,1,8,1,11,7,6,3,1,8,
  12,1,7,5,6,3,1,0,1,7,5,6,3,1,0,1,7,5,6,3,0,1,1,7,5,6,3,1,8,1,7,5,6,3,1,8,11,12,1,11,7,5,6,3,1,
  1,11,7,5,6,3,0,1,11,7,5,6,3,0,1,11,7,5,6,3,1,1,11,7,6,3,1,8,1,11,7,6,3,1,8,2,12]
private theorem hc_14B_76 : checkStream 14 300 9 [[4,3,2,1],[8,3,0],[0],[6,1,0],[0],[7,6],[7,3,5],[6,5],[1]] [[6,5],[7,6,4,2],[6,3,1],[4,2],[6,3,1],[0],[4,2,0,1],[1],[]] s_14B_76 = some [] := by rfl
private lemma n_14B_76 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,3,0],[0],[6,1,0],[0],[7,6],[7,3,5],[6,5],[1]] [[6,5],[7,6,4,2],[6,3,1],[4,2],[6,3,1],[0],[4,2,0,1],[1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_76

private def s_14B_77 : List Nat := [
  8,2,7,0,8,1,1,5,6,9,8,1,0,1,5,6,9,8,1,0,0,5,6,9,0,6,3,1,6,5,7,8,1,0,1,6,5,7,8,1,0,0,8,7,10,
  1,7,5,6,9,8,1,1,7,5,6,3,1,0,1,7,5,6,3,1,0,1,7,5,6,3,0,1,1,7,8,1,3,6,9,10,2,2,2,1,4,0,1,3,6,
  9,1,0,3,1,8,7,10,1,0,3,1,8,7,10,2,2,1,0,3,1,8,7,10,1,0,3,1,8,7,10,1,0,3,1,8,7,10,1,0,3,1,8,7,10,
  9,0,6,3,1,6,5,7,8,1,0,1,6,5,7,8,1,0,0,6,5,2,7,0,8,1,1,8,10,9,6,3,0,1,8,10,9,6,3,0,1,5,6,3,0,
  1,8,9,1,6,3,0,1,8,7,10,0,8,1,1,8,7,5,6,3,0,1,8,7,5,6,3,0,0,8,7,1,8,1,0,3,6,9,12,1,9,6,5,7,8,
  1,1,9,10,8,1,3,0,1,9,10,8,1,3,0,0,9,10,1,9,6,3,1,8,7,0,9,10,9,10,0,8,1,1,8,7,5,6,3,0,1,8,7,5,6,
  3,0,1,8,1,0,3,6,5,1,8,1,0,3,6,9,1,8,1,0,3,6,9,10]
private theorem hc_14B_77 : checkStream 14 300 10 [[4,3,2,1],[8,3,0],[0],[6,1,0],[0],[7,6],[9,3,5],[8,5],[7,1],[6]] [[8,6,5],[7,6,4,2],[8,6,3,1],[4,2],[8,6,3,1],[0],[8,7,4,2,0,1],[6,1],[4,2,0,6],[]] s_14B_77 = some [] := by rfl
private lemma n_14B_77 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,3,0],[0],[6,1,0],[0],[7,6],[9,3,5],[8,5],[7,1],[6]] [[8,6,5],[7,6,4,2],[8,6,3,1],[4,2],[8,6,3,1],[0],[8,7,4,2,0,1],[6,1],[4,2,0,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_77

private def s_14B_78 : List Nat := [
  7,1,5,6,9,8,1,3,1,5,6,9,8,1,0,1,5,6,9,8,1,0,0,5,6,7,8,1,1,0,3,6,5,7,1,1,0,3,6,5,7,10,1,7,5,
  6,9,8,1,1,7,5,6,3,1,0,1,7,5,6,3,1,0,1,7,5,6,3,1,8,2,10,1,7,5,6,3,1,8,11,1,7,5,6,9,8,1,1,7,5,
  6,3,1,0,1,7,5,6,3,1,0,1,7,5,6,3,1,8,1,7,5,6,3,1,8,0,7,10,1,7,5,6,3,1,8,10]
private theorem hc_14B_78 : checkStream 14 300 10 [[4,3,2,1],[8,3,0],[0],[6,1,0],[0],[7,6],[9,3,5],[5],[9,1],[8,6]] [[8,6,5],[7,6,4,2],[8,6,3,1],[4,2],[8,6,3,1],[0],[8,7,4,2,0,1],[8,6,1],[7,4,2,0,6],[]] s_14B_78 = some [] := by rfl
private lemma n_14B_78 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,3,0],[0],[6,1,0],[0],[7,6],[9,3,5],[5],[9,1],[8,6]] [[8,6,5],[7,6,4,2],[8,6,3,1],[4,2],[8,6,3,1],[0],[8,7,4,2,0,1],[8,6,1],[7,4,2,0,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_78

private def s_14B_79 : List Nat := [
  8,7,2,7,2,2,0,7,0,2,9,0,2,7,0,2,0,1,2,7,0,3,1,8,1,2,7,0,3,1,8,12,0,9,2,1,9,6,5,7,2,0,1,9,2,
  7,0,3,1,1,9,2,0,3,1,8,1,9,2,0,3,1,8,12,1,7,5,6,3,1,8,1,7,5,6,3,1,8,12,0,2,7,0,2,0,1,2,7,5,6,
  3,1,1,2,7,0,1,3,6,1,2,7,0,3,1,8,1,2,7,0,3,1,8,12,2,4,0,7,0,2,9,0,4,7,0,4,0,1,4,7,0,3,1,8,1,
  4,7,0,3,1,8,12,0,9,4,1,9,6,5,7,4,0,1,9,4,7,0,3,1,1,9,4,0,3,1,8,1,9,4,0,3,1,8,12,1,7,5,6,3,1,
  8,1,7,5,6,3,1,8,12,0,4,7,0,4,0,1,4,7,5,6,3,1,1,4,7,0,1,3,6,1,4,7,0,3,1,8,1,4,7,0,3,1,8,12,0,
  5,6,1,5,6,3,0,1,8,1,5,6,3,0,1,8,12,2,12,0,7,0,0,7,0,0,0,1,2,9,0,6,3,0,12,0,0,12,0,1,6,5,7,0,1,
  8,1,6,5,7,0,1,8,13,0,9,12,1,9,6,5,7,12,0,1,9,6,5,7,12,0,1,9,6,5,7,0,1,1,9,6,3,0,1,8,1,9,6,3,0,
  1,8,1,7,5,6,3,1,8,1,7,5,6,3,1,8,13,0,12,7,0,12,0,0,12,0,1,12,7,5,6,3,1,1,12,7,0,1,3,6,1,12,7,0,3,
  1,8,1,12,7,0,3,1,8,0,7,0,0,7,0,1,7,5,6,3,0,1,2,9,0,6,3,1,12,7,5,6,3,0,1,12,7,5,6,3,0,1,6,5,7,
  0,1,8,1,6,5,7,0,1,8,12,1,7,5,6,3,1,8,1,7,5,6,3,1,8,1,7,0,1,3,6,9,1,7,5,6,3,1,8,1,7,5,6,3,1,
  8,12,2,7,0,2,0,0,5,6,1,5,6,3,0,1,8,1,5,6,3,0,1,8,12,0,7,2,1,7,5,6,3,1,0,1,7,5,6,3,1,0,1,7,5,
  6,3,0,1,1,7,2,0,1,3,6,1,7,2,0,3,1,8,1,7,2,0,3,1,8,12,2,7,0,5,6,1,5,6,3,0,1,8,1,5,6,3,0,1,8,
  12,0,7,4,1,7,5,6,3,1,0,1,7,5,6,3,1,0,1,7,5,6,3,0,1,1,7,4,0,1,3,6,1,7,4,0,3,1,8,1,7,4,0,3,1,
  8,12,0,5,6,1,5,6,3,0,1,8,1,5,6,3,0,1,8,7,12,2,13,0,7,12,1,7,5,6,3,1,0,1,7,5,6,3,1,0,1,7,5,6,3,
  0,1,1,7,12,0,1,3,6,1,7,5,6,3,1,8,1,7,5,6,3,1,8,1,7,5,6,3,1,0,1,7,5,6,3,1,0,1,7,5,6,3,1,0,1,
  7,5,6,3,0,1,2,12,1,7,5,6,3,1,8,1,7,5,6,3,1,8,2,13,1,7,12,9,6,3,1,1,7,5,6,3,1,0,1,7,5,6,3,1,0,
  1,7,5,6,3,0,1,0,7,12,1,7,5,6,3,1,8,1,7,5,6,3,1,8,1,7,5,6,3,1,8,1,7,5,6,3,1,8,2,12]
private theorem hc_14B_79 : checkStream 14 300 11 [[4,3,2,1],[8,3,0],[0],[6,1,0],[0],[7,6],[9,3,5],[5],[10,1],[6],[8]] [[8,6,5],[7,6,4,2],[8,6,3,1],[4,2],[8,6,3,1],[0],[8,7,4,2,0,1],[8,6,1],[9,7,4,2,0,6],[8],[]] s_14B_79 = some [] := by rfl
private lemma n_14B_79 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,3,0],[0],[6,1,0],[0],[7,6],[9,3,5],[5],[10,1],[6],[8]] [[8,6,5],[7,6,4,2],[8,6,3,1],[4,2],[8,6,3,1],[0],[8,7,4,2,0,1],[8,6,1],[9,7,4,2,0,6],[8],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_79

private lemma n_14B_80 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,3,0],[0],[6,1,0],[0],[7,6],[9,3,5],[5],[1],[6]] [[6,5],[7,6,4,2],[6,3,1],[4,2],[6,3,1],[0],[8,7,4,2,0,1],[6,1],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,2,4,7,9]) rfl (
    StepProof.c4 1 3 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_77 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_78 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_79 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_81 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,3,0],[0],[6,1,0],[0],[7,6],[3,5],[5],[1]] [[5],[7,6,4,2],[3,1],[4,2],[3,1],[0],[1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 6) (by omega) (by decide) (cs := [0,2,4,7,8]) rfl (
    StepProof.c4 3 1 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.sub (fun hs' => n_14B_76 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 3 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_80 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_14B_82 : List Nat := [
  8,0,1,3,0,1,0,0,1,0,2,8,9,0,8,1,1,8,6,5,7,3,0,1,8,6,5,7,3,0,9,2,2,2,1,0,3,7,6,8,9,1,0,3,7,
  6,8,9,4,1,0,3,7,6,8,9,1,0,3,7,6,8,9,0,0,2,12,0,2,4,1,2,0,1,3,7,6,1,2,0,3,7,6,8,1,2,0,3,1,8,
  9,1,2,0,3,1,8,9,0,2,4,1,0,3,7,6,8,9,1,0,3,7,6,8,9,2,4,1,0,3,7,6,8,9,1,0,3,7,6,8,9,0,0,2,0,
  0,2,8,6,0,7,3,2,2,1,6,5,7,3,1,0,1,6,5,7,3,1,8,1,6,5,7,3,1,8,11,1,2,6,5,7,3,1,0,2,0,1,2,6,5,
  7,3,1,1,2,6,7,3,1,8,1,2,6,7,3,1,8,11,12,0,11,2,1,11,2,6,7,3,0,1,11,2,6,7,3,1,1,11,2,0,3,1,8,1,11,
  2,0,3,1,8,2,12,2,4,1,6,5,7,3,1,0,1,6,5,7,3,1,8,1,6,5,7,3,1,8,11,1,4,6,5,7,3,1,0,4,0,1,4,6,5,
  7,3,1,1,4,6,7,3,1,8,1,4,6,7,3,1,8,11,12,0,11,4,1,11,4,6,7,3,0,1,11,4,6,7,3,1,1,11,4,0,3,1,8,1,11,
  4,0,3,1,8,2,12,1,5,7,3,0,1,8,1,5,7,3,0,1,8,11,2,11,1,6,5,7,3,1,0,1,6,5,7,3,1,0,0,0,1,1,6,5,7,
  3,1,8,1,6,5,7,3,1,8,12,1,11,6,5,7,3,1,0,11,0,0,11,0,1,11,6,5,7,3,1,1,11,6,7,3,1,8,1,11,6,7,3,1,8,
  12,1,6,5,7,3,1,0,1,6,5,7,3,1,0,1,6,5,7,3,0,1,1,6,5,7,3,1,8,1,6,5,7,3,1,8,11,12,1,11,6,5,7,3,1,
  1,11,6,5,7,3,0,1,11,6,5,7,3,0,1,11,6,5,7,3,1,1,11,6,7,3,1,8,1,11,6,7,3,1,8,2,12]
private theorem hc_14B_82 : checkStream 14 300 9 [[4,3,2,1],[8,3,0],[0],[7,1,0],[0],[7,6],[7,5],[6,3,5],[1]] [[7,5],[7,6,4,2],[7,3,1],[6,4,2],[7,3,1],[0],[3,1],[4,2,0,1],[]] s_14B_82 = some [] := by rfl
private lemma n_14B_82 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,3,0],[0],[7,1,0],[0],[7,6],[7,5],[6,3,5],[1]] [[7,5],[7,6,4,2],[7,3,1],[6,4,2],[7,3,1],[0],[3,1],[4,2,0,1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_82

private def s_14B_83 : List Nat := [
  8,2,6,0,8,1,1,5,7,9,8,1,0,1,5,7,9,8,1,0,0,5,7,9,0,7,3,1,7,5,6,8,1,0,1,7,5,6,8,1,0,0,8,6,10,
  1,6,5,7,9,8,1,1,6,5,7,3,1,0,1,6,5,7,3,1,0,1,6,5,7,3,0,1,1,6,8,1,3,7,9,10,2,2,2,1,4,0,1,3,7,
  9,1,0,3,1,8,6,10,1,0,3,1,8,6,10,2,2,1,0,3,1,8,6,10,1,0,3,1,8,6,10,1,0,3,1,8,6,10,1,0,3,1,8,6,10,
  9,0,7,3,1,7,5,6,8,1,0,1,7,5,6,8,1,0,0,7,5,2,6,0,8,1,1,8,10,9,7,3,0,1,8,10,9,7,3,0,1,5,7,3,0,
  1,8,9,1,7,3,0,1,8,6,10,0,8,1,1,8,6,5,7,3,0,1,8,6,5,7,3,0,0,8,6,1,8,1,0,3,7,9,12,1,9,7,5,6,8,
  1,1,9,10,8,1,3,0,1,9,10,8,1,3,0,0,9,10,1,9,7,3,1,8,6,0,9,10,9,10,0,8,1,1,8,6,5,7,3,0,1,8,6,5,7,
  3,0,1,8,1,0,3,7,5,1,8,1,0,3,7,9,1,8,1,0,3,7,9,10]
private theorem hc_14B_83 : checkStream 14 300 10 [[4,3,2,1],[8,3,0],[0],[7,1,0],[0],[7,6],[8,5],[9,3,5],[6,1],[7]] [[8,7,5],[7,6,4,2],[8,7,3,1],[6,4,2],[8,7,3,1],[0],[7,3,1],[8,6,4,2,0,1],[4,2,0,7],[]] s_14B_83 = some [] := by rfl
private lemma n_14B_83 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,3,0],[0],[7,1,0],[0],[7,6],[8,5],[9,3,5],[6,1],[7]] [[8,7,5],[7,6,4,2],[8,7,3,1],[6,4,2],[8,7,3,1],[0],[7,3,1],[8,6,4,2,0,1],[4,2,0,7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_83

private def s_14B_84 : List Nat := [
  6,1,5,7,9,8,1,3,1,5,7,9,8,1,0,1,5,7,9,8,1,0,0,5,7,6,8,1,1,0,3,7,5,6,1,1,0,3,7,5,6,10,1,6,5,
  7,9,8,1,1,6,5,7,3,1,0,1,6,5,7,3,1,0,1,6,5,7,3,1,8,2,10,1,6,5,7,3,1,8,11,1,6,5,7,9,8,1,1,6,5,
  7,3,1,0,1,6,5,7,3,1,0,1,6,5,7,3,1,8,1,6,5,7,3,1,8,0,6,10,1,6,5,7,3,1,8,10]
private theorem hc_14B_84 : checkStream 14 300 10 [[4,3,2,1],[8,3,0],[0],[7,1,0],[0],[7,6],[5],[9,3,5],[9,1],[8,7]] [[8,7,5],[7,6,4,2],[8,7,3,1],[6,4,2],[8,7,3,1],[0],[8,7,3,1],[8,6,4,2,0,1],[6,4,2,0,7],[]] s_14B_84 = some [] := by rfl
private lemma n_14B_84 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,3,0],[0],[7,1,0],[0],[7,6],[5],[9,3,5],[9,1],[8,7]] [[8,7,5],[7,6,4,2],[8,7,3,1],[6,4,2],[8,7,3,1],[0],[8,7,3,1],[8,6,4,2,0,1],[6,4,2,0,7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_84

private def s_14B_85 : List Nat := [
  8,6,2,6,2,2,0,6,0,2,9,0,2,6,0,2,0,1,2,6,0,3,1,8,1,2,6,0,3,1,8,12,0,9,2,1,9,7,5,6,2,0,1,9,2,
  6,0,3,1,1,9,2,0,3,1,8,1,9,2,0,3,1,8,12,1,6,5,7,3,1,8,1,6,5,7,3,1,8,12,0,2,6,0,2,0,1,2,6,5,7,
  3,1,1,2,6,0,1,3,7,1,2,6,0,3,1,8,1,2,6,0,3,1,8,12,2,4,0,6,0,2,9,0,4,6,0,4,0,1,4,6,0,3,1,8,1,
  4,6,0,3,1,8,12,0,9,4,1,9,7,5,6,4,0,1,9,4,6,0,3,1,1,9,4,0,3,1,8,1,9,4,0,3,1,8,12,1,6,5,7,3,1,
  8,1,6,5,7,3,1,8,12,0,4,6,0,4,0,1,4,6,5,7,3,1,1,4,6,0,1,3,7,1,4,6,0,3,1,8,1,4,6,0,3,1,8,12,0,
  5,7,1,5,7,3,0,1,8,1,5,7,3,0,1,8,12,2,12,0,6,0,0,6,0,0,0,1,2,9,0,7,3,0,12,0,0,12,0,1,7,5,6,0,1,
  8,1,7,5,6,0,1,8,13,0,9,12,1,9,7,5,6,12,0,1,9,7,5,6,12,0,1,9,7,5,6,0,1,1,9,7,3,0,1,8,1,9,7,3,0,
  1,8,1,6,5,7,3,1,8,1,6,5,7,3,1,8,13,0,12,6,0,12,0,0,12,0,1,12,6,5,7,3,1,1,12,6,0,1,3,7,1,12,6,0,3,
  1,8,1,12,6,0,3,1,8,0,6,0,0,6,0,1,6,5,7,3,0,1,2,9,0,7,3,1,12,6,5,7,3,0,1,12,6,5,7,3,0,1,7,5,6,
  0,1,8,1,7,5,6,0,1,8,12,1,6,5,7,3,1,8,1,6,5,7,3,1,8,1,6,0,1,3,7,9,1,6,5,7,3,1,8,1,6,5,7,3,1,
  8,12,2,6,0,2,0,0,5,7,1,5,7,3,0,1,8,1,5,7,3,0,1,8,12,0,6,2,1,6,5,7,3,1,0,1,6,5,7,3,1,0,1,6,5,
  7,3,0,1,1,6,2,0,1,3,7,1,6,2,0,3,1,8,1,6,2,0,3,1,8,12,2,6,0,5,7,1,5,7,3,0,1,8,1,5,7,3,0,1,8,
  12,0,6,4,1,6,5,7,3,1,0,1,6,5,7,3,1,0,1,6,5,7,3,0,1,1,6,4,0,1,3,7,1,6,4,0,3,1,8,1,6,4,0,3,1,
  8,12,0,5,7,1,5,7,3,0,1,8,1,5,7,3,0,1,8,6,12,2,13,0,6,12,1,6,5,7,3,1,0,1,6,5,7,3,1,0,1,6,5,7,3,
  0,1,1,6,12,0,1,3,7,1,6,5,7,3,1,8,1,6,5,7,3,1,8,1,6,5,7,3,1,0,1,6,5,7,3,1,0,1,6,5,7,3,1,0,1,
  6,5,7,3,0,1,2,12,1,6,5,7,3,1,8,1,6,5,7,3,1,8,2,13,1,6,12,9,7,3,1,1,6,5,7,3,1,0,1,6,5,7,3,1,0,
  1,6,5,7,3,0,1,0,6,12,1,6,5,7,3,1,8,1,6,5,7,3,1,8,1,6,5,7,3,1,8,1,6,5,7,3,1,8,2,12]
private theorem hc_14B_85 : checkStream 14 300 11 [[4,3,2,1],[8,3,0],[0],[7,1,0],[0],[7,6],[5],[9,3,5],[10,1],[7],[8]] [[8,7,5],[7,6,4,2],[8,7,3,1],[6,4,2],[8,7,3,1],[0],[8,7,3,1],[8,6,4,2,0,1],[9,6,4,2,0,7],[8],[]] s_14B_85 = some [] := by rfl
private lemma n_14B_85 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,3,0],[0],[7,1,0],[0],[7,6],[5],[9,3,5],[10,1],[7],[8]] [[8,7,5],[7,6,4,2],[8,7,3,1],[6,4,2],[8,7,3,1],[0],[8,7,3,1],[8,6,4,2,0,1],[9,6,4,2,0,7],[8],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_85

private lemma n_14B_86 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,3,0],[0],[7,1,0],[0],[7,6],[5],[9,3,5],[1],[7]] [[7,5],[7,6,4,2],[7,3,1],[6,4,2],[7,3,1],[0],[7,3,1],[8,6,4,2,0,1],[7],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,2,4,6,9]) rfl (
    StepProof.c4 1 3 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_83 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_84 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_85 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_87 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,3,0],[0],[7,1,0],[0],[7,6],[5],[3,5],[1]] [[5],[7,6,4,2],[3,1],[6,4,2],[3,1],[0],[3,1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,2,4,6,8]) rfl (
    StepProof.c4 3 1 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.sub (fun hs' => n_14B_82 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 3 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_86 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_14B_88 : List Nat := [
  8,0,6,5,0,1,3,9,0,3,1,0,3,0,0,3,0,2,9,0,6,5,0,6,8,2,2,2,1,0,1,3,9,6,5,1,0,1,3,9,6,8,1,0,3,
  1,8,6,9,4,1,0,1,3,9,6,5,1,0,1,3,9,6,8,1,0,3,1,8,6,9,0,0,2,12,0,2,4,1,2,0,1,8,6,5,1,2,0,1,3,
  9,6,1,2,0,3,1,8,6,1,2,0,3,9,6,8,1,2,0,1,8,6,9,0,2,4,1,0,1,3,9,6,5,1,0,1,3,9,6,8,1,0,3,1,8,
  6,9,2,4,1,0,1,3,9,6,5,1,0,1,3,9,6,8,1,0,3,1,8,6,9,0,0,2,0,0,2,1,3,0,1,8,6,5,2,9,7,1,5,6,8,
  10,9,3,1,5,6,8,1,3,0,1,5,6,8,1,3,0,2,7,0,6,8,1,5,6,8,1,3,9,12,1,7,5,6,8,1,3,1,7,5,6,8,1,0,1,
  7,5,6,8,1,0,0,7,6,1,7,5,6,8,1,3,1,7,6,8,1,3,9,1,7,5,6,8,10,9,12,1,5,6,8,1,3,9,1,5,6,8,1,3,9,
  7,2,2,2,1,0,1,3,9,10,8,2,4,1,0,1,3,9,10,8,0,0,2,1,0,3,1,8,10,9,1,0,1,8,6,5,7,1,0,1,8,6,5,7,1,
  0,3,1,8,10,9,1,0,1,8,6,5,7,1,0,1,8,6,5,7,1,0,1,3,9,10,8,2,2,0,10,9,1,0,1,8,6,5,7,1,0,1,8,6,5,
  7,1,0,3,1,8,10,9,1,0,1,8,6,5,7,1,0,1,8,6,5,7,9,7,2,7,1,5,6,8,1,3,0,1,5,6,8,1,3,0,2,10,0,8,1,
  2,2,1,10,8,6,5,7,0,1,10,8,1,0,3,9,1,10,8,1,0,3,9,10,0,2,0,1,8,6,7,0,3,9,1,8,6,7,0,3,9,1,8,6,5,
  7,0,2,2,4,1,10,8,6,5,7,0,1,10,8,1,0,3,9,1,10,8,1,0,3,9,10,1,8,6,7,0,3,9,1,8,6,7,0,3,9,1,8,6,5,
  7,0,4,1,8,6,7,0,3,9,1,8,6,7,0,3,9,10,2,6,0,5,7,1,5,7,10,8,1,0,1,5,7,10,8,1,0,0,5,7,1,5,7,0,1,
  3,9,1,5,7,0,1,3,9,10,0,8,1,0,7,0,0,7,0,2,11,0,9,3,1,10,8,6,5,7,0,1,10,8,6,5,7,0,1,9,3,0,7,5,6,
  1,10,7,0,1,3,9,1,9,3,0,1,8,6,2,11,0,9,3,1,9,12,10,8,1,0,1,9,12,10,8,1,0,1,9,3,0,7,5,6,1,9,3,0,1,
  8,10,1,9,3,0,1,8,6,0,8,6,1,5,6,8,1,3,9,1,5,6,8,1,3,9,6,0,5,7,2,2,2,4,1,2,0,7,5,6,8,1,2,6,8,
  1,3,9,1,2,6,8,1,3,9,0,0,7,0,6,8,1,6,5,7,0,3,9,1,6,5,7,0,3,9,0,0,7,2,4,2,2,1,4,0,7,5,6,8,1,
  4,6,8,1,3,9,1,4,6,8,1,3,9,0,0,7,0,6,8,1,6,5,7,0,3,9,1,6,5,7,0,3,9,0,0,7,1,5,7,0,3,1,8,1,5,
  7,0,1,3,9,1,5,7,0,1,3,9,0,5,7,1,5,6,8,1,3,0,1,5,6,8,1,3,0,2,7,0,6,8,1,5,6,8,1,3,9,1,5,6,8,
  1,3,9,13,1,7,5,6,8,1,3,1,7,5,6,8,1,0,1,7,5,6,8,1,0,0,7,6,1,7,5,6,8,1,3,2,13,1,7,6,8,1,3,9,1,
  7,6,8,1,3,9,1,7,6,8,1,3,9,1,7,6,8,1,3,9,2,7,1,5,6,8,1,3,9,1,5,6,8,1,3,9,13,1,7,5,6,8,1,3,1,
  7,5,6,8,1,0,1,7,5,6,8,1,0,0,7,5,0,7,10,1,7,5,6,8,1,3,2,13,1,7,10,8,1,3,9,1,7,10,8,1,3,9,1,7,10,
  8,1,3,9,1,7,10,8,1,3,9,1,5,6,8,1,3,9,1,5,6,8,1,3,9,7]
private theorem hc_14B_88 : checkStream 14 300 10 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[8,5],[5],[6,1],[3]] [[8,5],[7,6,4,2],[8,3,1],[8,7,6,4,2],[8,3,1],[0],[3,1],[3,1],[4,2,0,3],[]] s_14B_88 = some [] := by rfl
private lemma n_14B_88 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[8,5],[5],[6,1],[3]] [[8,5],[7,6,4,2],[8,3,1],[8,7,6,4,2],[8,3,1],[0],[3,1],[3,1],[4,2,0,3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_88

private def s_14B_89 : List Nat := [
  8,0,1,3,9,0,3,1,0,3,0,0,3,0,1,3,0,1,8,7,5,2,9,0,7,8,2,2,2,1,0,1,3,9,7,5,1,0,1,3,9,7,8,1,0,
  3,1,8,7,9,4,1,0,1,3,9,7,5,1,0,1,3,9,7,8,1,0,3,1,8,7,9,0,0,2,12,0,2,4,1,2,0,1,8,7,5,1,2,0,1,
  3,9,7,1,2,0,3,1,8,7,1,2,0,3,9,7,8,1,2,0,1,8,7,9,0,2,4,1,0,1,3,9,7,5,1,0,1,3,9,7,8,1,0,3,1,
  8,7,9,2,4,1,0,1,3,9,7,5,1,0,1,3,9,7,8,1,0,3,1,8,7,9,0,0,2,0,0,2,2,9,6,1,5,7,8,10,9,3,1,5,7,
  8,1,3,0,1,5,7,8,1,3,0,2,6,0,7,8,1,5,7,8,1,3,9,12,1,6,5,7,8,1,3,1,6,5,7,8,1,0,1,6,5,7,8,1,0,
  0,6,7,1,6,5,7,8,1,3,1,6,7,8,1,3,9,1,6,5,7,8,10,9,12,1,5,7,8,1,3,9,1,5,7,8,1,3,9,6,2,2,2,1,0,
  1,3,9,10,8,2,4,1,0,1,3,9,10,8,0,0,2,1,0,3,1,8,10,9,1,0,1,8,7,5,6,1,0,1,8,7,5,6,1,0,3,1,8,10,9,
  1,0,1,8,7,5,6,1,0,1,8,7,5,6,1,0,1,3,9,10,8,2,2,0,10,9,1,0,1,8,7,5,6,1,0,1,8,7,5,6,1,0,3,1,8,
  10,9,1,0,1,8,7,5,6,1,0,1,8,7,5,6,9,6,2,6,1,5,7,8,1,3,0,1,5,7,8,1,3,0,2,10,0,8,1,2,2,1,10,8,7,
  5,6,0,1,10,8,1,0,3,9,1,10,8,1,0,3,9,10,0,2,0,1,8,7,6,0,3,9,1,8,7,6,0,3,9,1,8,7,5,6,0,2,2,4,1,
  10,8,7,5,6,0,1,10,8,1,0,3,9,1,10,8,1,0,3,9,10,1,8,7,6,0,3,9,1,8,7,6,0,3,9,1,8,7,5,6,0,4,1,8,7,
  6,0,3,9,1,8,7,6,0,3,9,10,2,7,0,5,6,1,5,6,10,8,1,0,1,5,6,10,8,1,0,0,5,6,1,5,6,0,1,3,9,1,5,6,0,
  1,3,9,10,0,8,1,0,6,0,0,6,0,2,11,0,9,3,1,10,8,7,5,6,0,1,10,8,7,5,6,0,1,9,3,0,6,5,7,1,10,6,0,1,3,
  9,1,9,3,0,1,8,7,2,11,0,9,3,1,9,12,10,8,1,0,1,9,12,10,8,1,0,1,9,3,0,6,5,7,1,9,3,0,1,8,10,1,9,3,0,
  1,8,7,0,8,7,1,5,7,8,1,3,9,1,5,7,8,1,3,9,7,0,5,6,2,2,2,4,1,2,0,6,5,7,8,1,2,7,8,1,3,9,1,2,7,
  8,1,3,9,0,0,6,0,7,8,1,7,5,6,0,3,9,1,7,5,6,0,3,9,0,0,6,2,4,2,2,1,4,0,6,5,7,8,1,4,7,8,1,3,9,
  1,4,7,8,1,3,9,0,0,6,0,7,8,1,7,5,6,0,3,9,1,7,5,6,0,3,9,0,0,6,1,5,6,0,3,1,8,1,5,6,0,1,3,9,1,
  5,6,0,1,3,9,0,5,6,1,5,7,8,1,3,0,1,5,7,8,1,3,0,2,6,0,7,8,1,5,7,8,1,3,9,1,5,7,8,1,3,9,13,1,6,
  5,7,8,1,3,1,6,5,7,8,1,0,1,6,5,7,8,1,0,0,6,7,1,6,5,7,8,1,3,2,13,1,6,7,8,1,3,9,1,6,7,8,1,3,9,
  1,6,7,8,1,3,9,1,6,7,8,1,3,9,2,6,1,5,7,8,1,3,9,1,5,7,8,1,3,9,13,1,6,5,7,8,1,3,1,6,5,7,8,1,0,
  1,6,5,7,8,1,0,0,6,5,0,6,10,1,6,5,7,8,1,3,2,13,1,6,10,8,1,3,9,1,6,10,8,1,3,9,1,6,10,8,1,3,9,1,6,
  10,8,1,3,9,1,5,7,8,1,3,9,1,5,7,8,1,3,9,6]
private theorem hc_14B_89 : checkStream 14 300 10 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[8,5],[7,1],[3]] [[8,5],[7,6,4,2],[8,3,1],[8,7,6,4,2],[8,3,1],[0],[8,3,1],[3,1],[6,4,2,0,3],[]] s_14B_89 = some [] := by rfl
private lemma n_14B_89 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[8,5],[7,1],[3]] [[8,5],[7,6,4,2],[8,3,1],[8,7,6,4,2],[8,3,1],[0],[8,3,1],[3,1],[6,4,2,0,3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_89

private def s_14B_90 : List Nat := [
  7,2,9,0,3,0,1,6,5,7,0,1,8,1,6,5,7,0,1,8,7,1,5,6,9,3,1,0,1,5,6,9,3,1,0,2,12,0,9,3,2,2,1,12,9,
  6,5,7,0,1,12,9,3,0,1,8,1,12,9,3,0,1,8,12,0,2,0,1,9,6,5,7,0,1,1,9,6,7,0,1,8,1,9,6,7,0,1,8,1,9,
  6,5,7,0,2,2,4,1,12,9,6,5,7,0,1,12,9,3,0,1,8,1,12,9,3,0,1,8,12,1,9,6,5,7,0,1,1,9,6,7,0,1,8,1,9,
  6,7,0,1,8,1,9,6,5,7,0,4,1,9,6,5,7,0,1,1,9,6,7,0,1,8,1,9,6,7,0,1,8,12,1,5,6,9,3,1,8,1,5,6,9,
  3,1,8,2,6,0,5,7,1,5,7,12,9,3,0,1,5,7,12,9,3,0,1,5,7,0,3,1,8,1,5,7,0,3,1,8,0,5,7,12,0,9,3,0,7,
  0,0,7,0,1,7,5,6,9,3,1,2,10,0,8,1,1,12,9,6,5,7,0,1,12,9,6,5,7,0,1,12,7,0,3,1,8,1,8,1,0,3,9,6,2,
  10,0,8,1,1,8,11,12,9,3,0,1,8,11,12,9,3,0,1,8,1,0,3,9,12,1,8,1,0,3,9,6,0,9,6,6,0,5,7,2,2,2,4,1,2,
  6,9,3,1,8,1,2,6,9,3,1,8,1,2,0,7,5,6,9,0,0,7,1,6,5,7,0,1,8,1,6,5,7,0,1,8,0,6,9,0,0,7,2,4,2,
  2,1,4,6,9,3,1,8,1,4,6,9,3,1,8,1,4,0,7,5,6,9,0,0,7,1,6,5,7,0,1,8,1,6,5,7,0,1,8,0,6,9,0,0,7,
  1,5,7,0,3,1,8,1,5,7,0,3,1,8,1,5,7,0,1,3,9,0,5,7,1,5,6,9,3,1,0,1,5,6,9,3,1,0,2,7,0,5,6,1,5,
  6,9,3,1,8,1,5,6,9,3,1,8,12,1,7,5,6,9,3,1,1,7,5,6,9,3,0,1,7,5,6,9,3,0,1,7,5,6,9,3,1,0,7,6,1,
  7,6,9,3,1,8,1,7,6,9,3,1,8,12,0,5,6,1,5,6,9,3,1,8,1,5,6,9,3,1,8,7,2,2,2,2,4,1,2,6,9,3,1,8,1,
  2,6,9,3,1,8,1,0,3,9,6,5,7,1,0,3,9,6,5,7,2,6,0,9,3,1,9,3,1,8,10,2,1,9,3,1,0,4,2,1,9,3,0,2,10,
  8,0,5,7,0,5,7,2,6,0,9,3,1,9,3,1,8,11,2,1,9,3,0,2,11,8,1,9,3,1,0,4,2,0,5,7,0,5,7,1,0,3,9,6,5,
  7,1,0,3,9,6,5,7,2,2,1,6,9,3,0,1,8,1,6,9,3,0,1,8,1,0,3,9,6,5,7,1,0,3,9,6,5,7,2,2,0,10,8,1,0,
  3,9,6,5,7,1,0,3,9,6,5,7,2,2,1,0,3,9,6,5,7,1,0,3,9,6,5,7,1,0,3,9,6,5,7,1,0,3,9,6,5,7]
private theorem hc_14B_90 : checkStream 14 300 12 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[9,5],[5],[11,10,1],[6,3],[8],[8]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[8,3,1],[8,3,1],[9,7,6,4,2,0,3],[4,2,0,8],[],[]] s_14B_90 = some [] := by rfl
private lemma n_14B_90 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[9,5],[5],[11,10,1],[6,3],[8],[8]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[8,3,1],[8,3,1],[9,7,6,4,2,0,3],[4,2,0,8],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_90

private def s_14B_91 : List Nat := [
  6,2,9,1,7,5,6,0,1,8,1,7,5,6,0,1,8,6,1,5,7,9,3,1,0,1,5,7,9,3,1,0,2,12,0,9,3,2,2,1,12,9,7,5,6,
  0,1,12,9,3,0,1,8,1,12,9,3,0,1,8,12,0,2,0,1,9,7,5,6,0,1,1,9,7,6,0,1,8,1,9,7,6,0,1,8,1,9,7,5,6,
  0,2,2,4,1,12,9,7,5,6,0,1,12,9,3,0,1,8,1,12,9,3,0,1,8,12,1,9,7,5,6,0,1,1,9,7,6,0,1,8,1,9,7,6,0,
  1,8,1,9,7,5,6,0,4,1,9,7,5,6,0,1,1,9,7,6,0,1,8,1,9,7,6,0,1,8,12,1,5,7,9,3,1,8,1,5,7,9,3,1,8,
  2,7,0,5,6,1,5,6,12,9,3,0,1,5,6,12,9,3,0,1,5,6,0,3,1,8,1,5,6,0,3,1,8,0,5,6,12,0,9,3,0,6,0,0,6,
  0,1,6,5,7,9,3,1,2,10,0,8,1,1,12,9,7,5,6,0,1,12,9,7,5,6,0,1,12,6,0,3,1,8,1,8,1,0,3,9,7,2,10,0,8,
  1,1,8,11,12,9,3,0,1,8,11,12,9,3,0,1,8,1,0,3,9,12,1,8,1,0,3,9,7,0,9,7,7,0,5,6,2,2,2,4,1,2,7,9,3,
  1,8,1,2,7,9,3,1,8,1,2,0,6,5,7,9,0,0,6,1,7,5,6,0,1,8,1,7,5,6,0,1,8,0,7,9,0,0,6,2,4,2,2,1,4,
  7,9,3,1,8,1,4,7,9,3,1,8,1,4,0,6,5,7,9,0,0,6,1,7,5,6,0,1,8,1,7,5,6,0,1,8,0,7,9,0,0,6,1,5,6,
  0,3,1,8,1,5,6,0,3,1,8,1,5,6,0,1,3,9,0,5,6,1,5,7,9,3,1,0,1,5,7,9,3,1,0,2,6,1,5,7,9,3,1,8,1,
  5,7,9,3,1,8,12,1,6,5,7,9,3,1,1,6,5,7,9,3,0,1,6,5,7,9,3,0,1,6,5,7,9,3,1,0,6,7,1,6,7,9,3,1,8,
  1,6,7,9,3,1,8,12,1,5,7,9,3,1,8,1,5,7,9,3,1,8,6,2,2,2,2,4,1,2,7,9,3,1,8,1,2,7,9,3,1,8,1,0,3,
  9,7,5,6,1,0,3,9,7,5,6,2,7,0,9,3,1,9,3,1,8,10,2,1,9,3,1,0,4,2,1,9,3,0,2,10,8,0,5,6,0,5,6,2,7,
  0,9,3,1,9,3,1,8,11,2,1,9,3,0,2,11,8,1,9,3,1,0,4,2,0,5,6,0,5,6,1,0,3,9,7,5,6,1,0,3,9,7,5,6,2,
  2,1,7,9,3,0,1,8,1,7,9,3,0,1,8,1,0,3,9,7,5,6,1,0,3,9,7,5,6,2,2,0,10,8,1,0,3,9,7,5,6,1,0,3,9,
  7,5,6,2,2,1,0,3,9,7,5,6,1,0,3,9,7,5,6,1,0,3,9,7,5,6,1,0,3,9,7,5,6]
private theorem hc_14B_91 : checkStream 14 300 12 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[9,5],[11,10,1],[7,3],[8],[8]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[8,3,1],[9,7,6,4,2,0,3],[6,4,2,0,8],[],[]] s_14B_91 = some [] := by rfl
private lemma n_14B_91 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[9,5],[11,10,1],[7,3],[8],[8]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[8,3,1],[9,7,6,4,2,0,3],[6,4,2,0,8],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_91

private def s_14B_92 : List Nat := [
  2,2,6,0,2,4,0,2,0,2,7,0,6,2,0,6,2,1,5,6,2,0,1,8,1,5,6,2,0,1,8,1,5,6,2,0,3,9,4,2,11,0,8,1,1,
  8,1,3,0,2,4,1,8,1,0,4,10,9,1,8,1,0,2,6,7,1,0,1,3,9,10,8,1,0,3,1,8,10,9,2,13,0,4,2,1,4,0,1,3,9,
  10,1,4,0,3,1,8,10,1,4,2,0,1,3,9,1,4,0,3,9,10,8,1,4,0,1,8,10,9,1,2,4,0,1,3,9,1,2,0,3,9,10,8,1,2,
  0,1,8,10,9,13,0,6,2,0,6,2,0,6,5,1,6,2,0,3,9,10,1,6,2,0,1,8,10,1,6,2,0,1,3,9,1,6,2,0,3,1,8,1,6,
  2,0,1,3,9,2,7,0,2,4,0,2,0,2,6,0,7,2,0,7,2,1,5,7,2,0,1,8,1,5,7,2,0,1,8,1,5,7,2,0,3,9,4,2,11,
  0,8,1,1,8,1,3,0,2,4,1,8,1,0,4,10,9,1,8,1,0,2,7,6,1,0,1,3,9,10,8,1,0,3,1,8,10,9,2,13,0,4,2,1,4,
  0,1,3,9,10,1,4,0,3,1,8,10,1,4,2,0,1,3,9,1,4,0,3,9,10,8,1,4,0,1,8,10,9,1,2,4,0,1,3,9,1,2,0,3,9,
  10,8,1,2,0,1,8,10,9,13,0,7,2,0,7,2,0,7,5,1,7,2,0,3,9,10,1,7,2,0,1,8,10,1,7,2,0,1,3,9,1,7,2,0,3,
  1,8,1,7,2,0,1,3,9,2,4,2,11,0,8,1,1,8,1,3,0,2,4,1,8,1,0,4,6,5,1,8,1,3,0,4,2,1,8,1,0,2,10,9,11,
  2,11,0,8,1,1,8,1,0,4,7,5,1,8,1,3,0,2,4,1,8,1,3,0,4,2,1,8,1,0,2,10,9,11,0,0,2,1,0,1,3,9,10,8,1,
  0,3,1,8,10,9,11,0,8,1,2,11,0,6,5,1,8,1,3,0,4,2,1,8,1,0,2,10,9,1,8,1,3,0,2,4,2,11,1,8,1,3,0,4,2,
  1,8,1,0,2,10,9,1,8,1,3,0,2,4,1,8,1,3,0,4,2,1,8,1,0,2,10,9,1,8,1,3,0,2,4,1,0,1,3,9,10,8,1,0,3,
  1,8,10,9,13,0,2,4,0,2,0,2,13,0,6,5,1,2,0,1,3,9,10,1,2,0,3,1,8,10,1,2,4,0,1,3,9,1,2,0,3,9,10,8,1,
  2,0,1,8,10,9,2,13,1,2,0,1,3,9,10,1,2,0,3,1,8,10,1,2,4,0,1,3,9,1,2,0,3,9,10,8,1,2,0,1,8,10,9,1,2,
  0,1,3,9,10,1,2,0,3,1,8,10,1,2,4,0,1,3,9,1,2,0,3,9,10,8,1,2,0,1,8,10,9]
private theorem hc_14B_92 : checkStream 14 300 13 [[4,3,2,1],[8,3,0],[4,0],[9,1,0],[2,0],[7,6],[5],[5],[11,10,1],[12,10,3],[9,8],[8],[9]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[11,7,6,4,2,0,8],[],[9],[]] s_14B_92 = some [] := by rfl
private lemma n_14B_92 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,3,0],[4,0],[9,1,0],[2,0],[7,6],[5],[5],[11,10,1],[12,10,3],[9,8],[8],[9]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[11,7,6,4,2,0,8],[],[9],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_92

private def s_14B_93 : List Nat := [
  2,0,6,5,2,4,0,0,2,2,4,0,0,2,1,0,1,3,9,10,8,1,0,3,1,8,10,9,6,2,11,0,8,1,1,8,1,0,2,6,5,1,8,1,3,
  0,6,2,1,8,1,0,2,10,9,1,8,10,2,6,0,4,1,2,10,8,1,0,4,1,5,7,4,0,1,8,1,2,0,3,9,10,8,1,2,0,1,8,10,9,
  1,2,10,8,1,0,4,0,0,2,1,0,1,3,9,10,8,1,0,3,1,8,10,9,4,1,0,1,3,9,10,8,1,0,3,1,8,10,9,4,0,0,2,2,4,
  2,6,1,5,7,4,10,8,1,1,2,0,1,8,10,4,1,5,7,4,0,1,8,1,2,0,3,9,10,8,1,2,0,1,8,10,9,2,13,0,6,2,0,6,5,
  1,2,0,1,3,9,10,1,2,0,3,1,8,10,1,6,2,0,1,3,9,1,2,0,3,9,10,8,1,2,0,1,8,10,9,1,0,1,3,9,10,8,1,0,3,
  1,8,10,9,0,0,2,2,4,0,10,8,0,10,9,0,0,2,1,0,1,3,9,10,8,1,0,3,1,8,10,9,0,0,2]
private theorem hc_14B_93 : checkStream 14 300 13 [[4,3,2,1],[8,3,0],[6,0],[9,1,0],[0],[7,6],[2,5],[5],[11,10,1],[12,10,3],[9,8],[8],[9]] [[9,8,5],[7,6,4,2],[4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[11,7,6,4,2,0,8],[],[9],[]] s_14B_93 = some [] := by rfl
private lemma n_14B_93 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,3,0],[6,0],[9,1,0],[0],[7,6],[2,5],[5],[11,10,1],[12,10,3],[9,8],[8],[9]] [[9,8,5],[7,6,4,2],[4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[11,7,6,4,2,0,8],[],[9],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_93

private def s_14B_94 : List Nat := [
  2,2,4,2,4,0,0,2,0,0,2,1,0,1,3,9,10,8,1,0,3,1,8,10,9,6,1,5,7,2,10,8,1,1,4,0,1,8,10,2,1,5,7,2,0,
  1,8,1,4,0,3,9,10,8,1,4,0,1,8,10,9,2,13,0,6,4,0,6,5,1,4,0,1,3,9,10,1,4,0,3,1,8,10,1,6,4,0,1,3,9,
  1,4,0,3,9,10,8,1,4,0,1,8,10,9,0,0,2,0,0,2,1,0,1,3,9,10,8,1,0,3,1,8,10,9,4,1,0,1,3,9,10,8,1,0,3,
  1,8,10,9,4,2,4,0,0,2,2,6,2,11,0,8,1,1,8,1,0,4,6,5,1,8,1,3,0,6,4,1,8,1,0,4,10,9,1,8,10,4,6,0,2,
  1,4,10,8,1,0,2,1,5,7,2,0,1,8,1,4,0,3,9,10,8,1,4,0,1,8,10,9,1,4,10,8,1,0,2,1,0,1,3,9,10,8,1,0,3,
  1,8,10,9,0,0,2,0,0,2,2,4,0,10,8,0,10,9,0,0,2,1,0,1,3,9,10,8,1,0,3,1,8,10,9,0,0,2]
private theorem hc_14B_94 : checkStream 14 300 13 [[4,3,2,1],[8,3,0],[7,0],[9,1,0],[0],[7,6],[5],[2,5],[11,10,1],[12,10,3],[9,8],[8],[9]] [[9,8,5],[7,6,4,2],[6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[11,7,6,4,2,0,8],[],[9],[]] s_14B_94 = some [] := by rfl
private lemma n_14B_94 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,3,0],[7,0],[9,1,0],[0],[7,6],[5],[2,5],[11,10,1],[12,10,3],[9,8],[8],[9]] [[9,8,5],[7,6,4,2],[6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[11,7,6,4,2,0,8],[],[9],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_94

private def s_14B_95 : List Nat := [
  2,0,10,8,0,10,9,4,2,4,0,6,5,0,0,2,1,0,1,3,9,10,8,1,0,3,1,8,10,9,0,0,2,2,4,0,0,2,1,0,1,3,9,10,8,
  1,0,3,1,8,10,9,0,0,2,0,0,2,1,0,1,3,9,10,8,1,0,3,1,8,10,9,0,0,2]
private theorem hc_14B_95 : checkStream 14 300 13 [[4,3,2,1],[8,3,0],[10,0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[12,10,3],[2,9,8],[8],[9]] [[9,8,5],[7,6,4,2],[7,6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[2,9,8,3,1],[9,7,6,4,2,0,3],[11,7,6,4,2,0,8],[],[9],[]] s_14B_95 = some [] := by rfl
private lemma n_14B_95 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,3,0],[10,0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[12,10,3],[2,9,8],[8],[9]] [[9,8,5],[7,6,4,2],[7,6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[2,9,8,3,1],[9,7,6,4,2,0,3],[11,7,6,4,2,0,8],[],[9],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_95

private def s_14B_96 : List Nat := [
  2]
private theorem hc_14B_96 : checkStream 14 300 14 [[4,3,2,1],[8,3,0],[13,0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[12,10,3],[9,8],[8],[9],[2]] [[9,8,5],[7,6,4,2],[12,11,10,7,6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[2,9,8,3,1],[9,7,6,4,2,0,3],[11,7,6,4,2,0,8],[2],[2,9],[2],[]] s_14B_96 = some [] := by rfl
private lemma n_14B_96 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,3,0],[13,0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[12,10,3],[9,8],[8],[9],[2]] [[9,8,5],[7,6,4,2],[12,11,10,7,6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[2,9,8,3,1],[9,7,6,4,2,0,3],[11,7,6,4,2,0,8],[2],[2,9],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_96

private lemma n_14B_97 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[12,10,3],[9,8],[8],[9]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[11,7,6,4,2,0,8],[],[9],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [4,6,7,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_14B_92 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_93 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_94 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_95 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c8 0 1 3 9 10 8 rfl (
    StepProof.c8 0 3 1 8 10 9 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_96 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_98 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[10,3],[9,8],[8]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[7,6,4,2,0,8],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 9) (by omega) (by decide) (cs := [11]) rfl (
    StepProof.c4 10 8 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_97 hcard hdegr hdeg3 hno44 hr3 hno hs')
    ))

private def s_14B_99 : List Nat := [
  2,2,6,0,2,4,0,2,0,2,7,0,6,2,0,6,2,1,5,6,2,0,1,8,1,5,6,2,0,1,8,1,5,6,2,0,3,9,4,1,0,1,3,9,11,
  8,2,10,0,8,1,1,8,1,3,0,2,4,1,8,1,0,4,11,9,1,8,1,0,2,6,7,1,0,3,1,8,11,9,2,13,0,4,2,1,4,0,1,3,9,
  11,1,4,0,3,1,8,11,1,4,0,3,9,11,8,1,4,2,0,1,3,9,1,4,0,1,8,11,9,1,2,0,3,9,11,8,1,2,4,0,1,3,9,1,2,
  0,1,8,11,9,13,0,6,2,0,6,2,0,6,5,1,6,2,0,3,9,11,1,6,2,0,1,8,11,1,6,2,0,3,1,8,1,6,2,0,1,3,9,1,6,
  2,0,1,3,9,2,7,0,2,4,0,2,0,2,6,0,7,2,0,7,2,1,5,7,2,0,1,8,1,5,7,2,0,1,8,1,5,7,2,0,3,9,4,1,0,
  1,3,9,11,8,2,10,0,8,1,1,8,1,3,0,2,4,1,8,1,0,4,11,9,1,8,1,0,2,7,6,1,0,3,1,8,11,9,2,13,0,4,2,1,4,
  0,1,3,9,11,1,4,0,3,1,8,11,1,4,0,3,9,11,8,1,4,2,0,1,3,9,1,4,0,1,8,11,9,1,2,0,3,9,11,8,1,2,4,0,1,
  3,9,1,2,0,1,8,11,9,13,0,7,2,0,7,2,0,7,5,1,7,2,0,3,9,11,1,7,2,0,1,8,11,1,7,2,0,3,1,8,1,7,2,0,1,
  3,9,1,7,2,0,1,3,9,1,0,1,3,9,11,8,2,4,2,10,0,8,1,1,8,1,3,0,2,4,1,8,1,0,4,6,5,1,8,1,3,0,4,2,1,
  8,1,0,2,11,9,10,2,10,0,8,1,1,8,1,0,4,7,5,1,8,1,3,0,2,4,1,8,1,3,0,4,2,1,8,1,0,2,11,9,10,1,0,1,3,
  9,11,8,0,0,2,1,0,3,1,8,11,9,10,0,8,1,2,10,0,6,5,1,8,1,3,0,4,2,1,8,1,0,2,11,9,1,8,1,3,0,2,4,2,10,
  1,8,1,3,0,4,2,1,8,1,0,2,11,9,1,8,1,3,0,2,4,1,8,1,3,0,4,2,1,8,1,0,2,11,9,1,8,1,3,0,2,4,1,0,3,
  1,8,11,9,13,0,2,4,0,2,0,2,13,0,6,5,1,2,0,1,3,9,11,1,2,0,3,1,8,11,1,2,0,3,9,11,8,1,2,4,0,1,3,9,1,
  2,0,1,8,11,9,2,13,1,2,0,1,3,9,11,1,2,0,3,1,8,11,1,2,0,3,9,11,8,1,2,4,0,1,3,9,1,2,0,1,8,11,9,1,2,
  0,1,3,9,11,1,2,0,3,1,8,11,1,2,0,3,9,11,8,1,2,4,0,1,3,9,1,2,0,1,8,11,9]
private theorem hc_14B_99 : checkStream 14 300 13 [[4,3,2,1],[8,3,0],[4,0],[9,1,0],[2,0],[7,6],[5],[5],[11,10,1],[12,11,3],[8],[9,8],[9]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[10,7,6,4,2,0,8],[9],[],[]] s_14B_99 = some [] := by rfl
private lemma n_14B_99 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,3,0],[4,0],[9,1,0],[2,0],[7,6],[5],[5],[11,10,1],[12,11,3],[8],[9,8],[9]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[10,7,6,4,2,0,8],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_99

private def s_14B_100 : List Nat := [
  2,0,6,5,1,0,1,3,9,11,8,2,4,0,0,2,2,4,1,0,1,3,9,11,8,0,0,2,1,0,3,1,8,11,9,6,2,10,0,8,1,1,8,1,0,
  2,6,5,1,8,1,3,0,6,2,1,8,1,0,2,11,9,1,8,11,2,6,0,4,1,2,11,8,1,0,4,1,2,0,3,9,11,8,1,5,7,4,0,1,8,
  1,2,0,1,8,11,9,1,2,11,8,1,0,4,1,0,1,3,9,11,8,0,0,2,1,0,3,1,8,11,9,4,1,0,3,1,8,11,9,4,0,0,2,2,4,
  1,0,1,3,9,11,8,2,6,1,5,7,4,11,8,1,1,2,0,1,8,11,4,1,2,0,3,9,11,8,1,5,7,4,0,1,8,1,2,0,1,8,11,9,2,
  13,0,6,2,0,6,5,1,2,0,1,3,9,11,1,2,0,3,1,8,11,1,2,0,3,9,11,8,1,6,2,0,1,3,9,1,2,0,1,8,11,9,1,0,3,
  1,8,11,9,0,0,2,1,0,1,3,9,11,8,2,4,0,11,9,0,0,2,1,0,3,1,8,11,9,0,0,2]
private theorem hc_14B_100 : checkStream 14 300 13 [[4,3,2,1],[8,3,0],[6,0],[9,1,0],[0],[7,6],[2,5],[5],[11,10,1],[12,11,3],[8],[9,8],[9]] [[9,8,5],[7,6,4,2],[4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[10,7,6,4,2,0,8],[9],[],[]] s_14B_100 = some [] := by rfl
private lemma n_14B_100 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,3,0],[6,0],[9,1,0],[0],[7,6],[2,5],[5],[11,10,1],[12,11,3],[8],[9,8],[9]] [[9,8,5],[7,6,4,2],[4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[10,7,6,4,2,0,8],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_100

private def s_14B_101 : List Nat := [
  2,1,0,1,3,9,11,8,2,4,2,4,0,0,2,1,0,1,3,9,11,8,0,0,2,1,0,3,1,8,11,9,6,1,5,7,2,11,8,1,1,4,0,1,8,
  11,2,1,4,0,3,9,11,8,1,5,7,2,0,1,8,1,4,0,1,8,11,9,2,13,0,6,4,0,6,5,1,4,0,1,3,9,11,1,4,0,3,1,8,11,
  1,4,0,3,9,11,8,1,6,4,0,1,3,9,1,4,0,1,8,11,9,0,0,2,1,0,1,3,9,11,8,0,0,2,1,0,3,1,8,11,9,4,1,0,3,
  1,8,11,9,4,2,4,0,0,2,1,0,1,3,9,11,8,2,6,2,10,0,8,1,1,8,1,0,4,6,5,1,8,1,3,0,6,4,1,8,1,0,4,11,9,
  1,8,11,4,6,0,2,1,4,11,8,1,0,2,1,4,0,3,9,11,8,1,5,7,2,0,1,8,1,4,0,1,8,11,9,1,4,11,8,1,0,2,1,0,3,
  1,8,11,9,0,0,2,0,0,2,1,0,1,3,9,11,8,2,4,0,11,9,0,0,2,1,0,3,1,8,11,9,0,0,2]
private theorem hc_14B_101 : checkStream 14 300 13 [[4,3,2,1],[8,3,0],[7,0],[9,1,0],[0],[7,6],[5],[2,5],[11,10,1],[12,11,3],[8],[9,8],[9]] [[9,8,5],[7,6,4,2],[6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[10,7,6,4,2,0,8],[9],[],[]] s_14B_101 = some [] := by rfl
private lemma n_14B_101 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,3,0],[7,0],[9,1,0],[0],[7,6],[5],[2,5],[11,10,1],[12,11,3],[8],[9,8],[9]] [[9,8,5],[7,6,4,2],[6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[10,7,6,4,2,0,8],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_101

private def s_14B_102 : List Nat := [
  2,0,11,9,4,2,4,0,6,5,1,0,1,3,9,11,8,0,0,2,1,0,3,1,8,11,9,0,0,2,2,4,1,0,1,3,9,11,8,0,0,2,1,0,3,
  1,8,11,9,0,0,2,1,0,1,3,9,11,8,0,0,2,1,0,3,1,8,11,9,0,0,2]
private theorem hc_14B_102 : checkStream 14 300 13 [[4,3,2,1],[8,3,0],[11,0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[12,11,3],[8],[2,9,8],[9]] [[9,8,5],[7,6,4,2],[10,7,6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[2,9,8,3,1],[9,7,6,4,2,0,3],[10,7,6,4,2,0,8],[2,9],[],[]] s_14B_102 = some [] := by rfl
private lemma n_14B_102 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,3,0],[11,0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[12,11,3],[8],[2,9,8],[9]] [[9,8,5],[7,6,4,2],[10,7,6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[2,9,8,3,1],[9,7,6,4,2,0,3],[10,7,6,4,2,0,8],[2,9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_102

private def s_14B_103 : List Nat := [
  2]
private theorem hc_14B_103 : checkStream 14 300 14 [[4,3,2,1],[8,3,0],[13,0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[12,11,3],[8],[9,8],[9],[2]] [[9,8,5],[7,6,4,2],[12,11,10,7,6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[2,9,8,3,1],[9,7,6,4,2,0,3],[10,7,6,4,2,0,8],[2,9],[2],[2],[]] s_14B_103 = some [] := by rfl
private lemma n_14B_103 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,3,0],[13,0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[12,11,3],[8],[9,8],[9],[2]] [[9,8,5],[7,6,4,2],[12,11,10,7,6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[2,9,8,3,1],[9,7,6,4,2,0,3],[10,7,6,4,2,0,8],[2,9],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_103

private lemma n_14B_104 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[12,11,3],[8],[9,8],[9]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[10,7,6,4,2,0,8],[9],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [4,6,7,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_14B_99 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_100 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_101 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c8 0 1 3 9 11 8 rfl (
    StepProof.sub (fun hs' => n_14B_102 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c8 0 3 1 8 11 9 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_103 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_105 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[11,3],[8],[9,8]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[10,7,6,4,2,0,8],[9],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 9) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14B_104 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private def s_14B_106 : List Nat := [
  2,2,6,0,2,4,0,2,0,2,7,0,6,2,0,6,2,1,5,6,2,0,1,8,1,5,6,2,0,1,8,1,5,6,2,0,3,9,1,5,6,2,0,3,9,
  1,2,4,0,3,1,8,1,2,4,0,3,1,8,1,2,4,0,1,3,9,1,2,4,0,1,3,9,2,7,0,2,4,0,2,0,2,6,0,7,2,0,7,2,1,
  5,7,2,0,1,8,1,5,7,2,0,1,8,1,5,7,2,0,3,9,1,5,7,2,0,3,9,1,2,4,0,3,1,8,1,2,4,0,3,1,8,1,2,4,0,
  1,3,9,1,2,4,0,1,3,9,2,10,0,2,4,0,2,0,2,4,0,2,10,1,0,1,8,10,6,5,2,11,0,4,2,0,8,10,1,4,0,2,10,6,5,
  0,4,2,1,4,2,0,1,3,9,1,4,2,0,1,3,9,1,2,10,8,1,3,9,1,2,10,8,1,3,9,2,4,1,0,1,8,10,7,5,0,2,10,2,11,
  0,4,2,1,4,0,2,10,7,5,0,8,10,0,4,2,1,4,2,0,1,3,9,1,4,2,0,1,3,9,1,2,10,8,1,3,9,1,2,10,8,1,3,9,1,
  2,4,0,3,1,8,1,2,4,0,1,3,9,1,2,4,0,1,3,9,2,11,0,2,4,0,2,0,2,4,0,2,11,1,0,1,8,11,6,5,2,10,0,4,2,
  0,8,11,1,4,0,2,11,6,5,0,4,2,1,4,2,0,1,3,9,1,4,2,0,1,3,9,1,2,11,8,1,3,9,1,2,11,8,1,3,9,2,4,1,0,
  1,8,11,7,5,0,2,11,2,10,0,4,2,1,4,0,2,11,7,5,0,8,11,0,4,2,1,4,2,0,1,3,9,1,4,2,0,1,3,9,1,2,11,8,1,
  3,9,1,2,11,8,1,3,9,1,2,4,0,3,1,8,1,2,4,0,1,3,9,1,2,4,0,1,3,9,2,4,2,13,0,9,3,1,9,3,1,0,2,4,1,
  9,3,0,4,6,5,1,9,12,2,0,3,1,1,9,12,2,0,1,8,1,9,12,2,0,1,8,1,9,3,1,0,4,2,2,13,0,9,3,1,9,3,0,4,7,
  5,1,9,3,1,0,2,4,1,9,12,2,0,3,1,1,9,12,2,0,1,8,1,9,12,2,0,1,8,1,9,3,1,0,4,2,1,2,12,9,3,1,8,1,2,
  12,9,3,1,8,0,0,2,2,12,0,2,4,2,13,0,4,2,0,9,12,1,4,0,2,12,6,5,1,4,2,12,9,3,1,1,4,2,0,3,1,8,1,4,2,
  0,3,1,8,0,4,2,2,13,0,4,2,1,4,0,2,12,7,5,0,9,12,1,4,2,12,9,3,1,1,4,2,0,3,1,8,1,4,2,0,3,1,8,0,4,
  2,1,2,4,13,9,3,1,1,2,4,0,3,1,8,1,2,4,0,3,1,8,0,2,4,2,4,2,12,0,9,3,1,9,3,1,0,2,4,1,9,3,0,4,6,
  5,1,9,13,2,0,3,1,1,9,13,2,0,1,8,1,9,13,2,0,1,8,1,9,3,1,0,4,2,2,12,0,9,3,1,9,3,0,4,7,5,1,9,3,1,
  0,2,4,1,9,13,2,0,3,1,1,9,13,2,0,1,8,1,9,13,2,0,1,8,1,9,3,1,0,4,2,1,2,13,9,3,1,8,1,2,13,9,3,1,8,
  2,12,0,4,2,2,13,0,2,4,0,9,12,1,2,0,4,12,6,5,1,2,4,12,9,3,1,1,2,4,0,3,1,8,1,2,4,0,3,1,8,0,2,4,2,
  13,0,2,4,1,2,0,4,12,7,5,0,9,12,1,2,4,12,9,3,1,1,2,4,0,3,1,8,1,2,4,0,3,1,8,0,2,4,1,4,2,13,9,3,1,
  1,4,2,0,3,1,8,1,4,2,0,3,1,8,0,4,2,0,0,2]
private theorem hc_14B_106 : checkStream 14 300 14 [[4,3,2,1],[8,3,0],[4,0],[9,1,0],[2,0],[7,6],[5],[5],[11,10,1],[13,12,3],[8],[8],[9],[9]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[11,10,7,6,4,2,0,8],[9],[9],[],[]] s_14B_106 = some [] := by rfl
private lemma n_14B_106 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,3,0],[4,0],[9,1,0],[2,0],[7,6],[5],[5],[11,10,1],[13,12,3],[8],[8],[9],[9]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[11,10,7,6,4,2,0,8],[9],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_106

private def s_14B_107 : List Nat := [
  7,2,2,0,6,5,1,6,5,7,0,1,8,1,6,5,7,0,1,8,1,6,5,7,0,3,9,1,6,5,7,0,3,9,0,5,6,2,7,2,2,1,6,7,4,
  0,1,8,1,6,7,4,0,1,8,1,6,7,4,0,3,9,1,6,7,4,0,3,9,1,5,6,2,0,1,8,1,5,6,2,0,1,8,1,5,6,2,0,3,9,
  1,5,6,2,0,3,9,2,7,1,5,6,2,0,1,8,1,5,6,2,0,1,8,1,5,6,2,0,3,9,1,5,6,2,0,3,9,1,5,6,2,0,1,8,1,
  5,6,2,0,1,8,1,5,6,2,0,3,9,1,5,6,2,0,3,9]
private theorem hc_14B_107 : checkStream 14 300 14 [[4,3,2,1],[8,3,0],[6,0],[9,1,0],[0],[7,6],[2,5],[5],[11,10,1],[13,12,3],[8],[8],[9],[9]] [[9,8,5],[7,6,4,2],[4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[11,10,7,6,4,2,0,8],[9],[9],[],[]] s_14B_107 = some [] := by rfl
private lemma n_14B_107 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,3,0],[6,0],[9,1,0],[0],[7,6],[2,5],[5],[11,10,1],[13,12,3],[8],[8],[9],[9]] [[9,8,5],[7,6,4,2],[4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[11,10,7,6,4,2,0,8],[9],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_107

private def s_14B_108 : List Nat := [
  6,2,2,1,7,5,6,0,1,8,1,7,5,6,0,1,8,1,7,5,6,0,3,9,1,7,5,6,0,3,9,2,6,2,2,1,7,6,4,0,1,8,1,7,6,
  4,0,1,8,1,7,6,4,0,3,9,1,7,6,4,0,3,9,1,5,7,2,0,1,8,1,5,7,2,0,1,8,1,5,7,2,0,3,9,1,5,7,2,0,3,
  9,2,6,1,5,7,2,0,1,8,1,5,7,2,0,1,8,1,5,7,2,0,3,9,1,5,7,2,0,3,9,1,5,7,2,0,1,8,1,5,7,2,0,1,8,
  1,5,7,2,0,3,9,1,5,7,2,0,3,9]
private theorem hc_14B_108 : checkStream 14 300 14 [[4,3,2,1],[8,3,0],[7,0],[9,1,0],[0],[7,6],[5],[2,5],[11,10,1],[13,12,3],[8],[8],[9],[9]] [[9,8,5],[7,6,4,2],[6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[11,10,7,6,4,2,0,8],[9],[9],[],[]] s_14B_108 = some [] := by rfl
private lemma n_14B_108 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,3,0],[7,0],[9,1,0],[0],[7,6],[5],[2,5],[11,10,1],[13,12,3],[8],[8],[9],[9]] [[9,8,5],[7,6,4,2],[6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[11,10,7,6,4,2,0,8],[9],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_108

private def s_14B_109 : List Nat := [
  2,0,10,8,1,10,8,1,0,3,9,1,10,8,1,0,3,9]
private theorem hc_14B_109 : checkStream 14 300 14 [[4,3,2,1],[8,3,0],[10,0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[13,12,3],[2,8],[8],[9],[9]] [[9,8,5],[7,6,4,2],[7,6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[2,9,8,3,1],[9,7,6,4,2,0,3],[11,10,7,6,4,2,0,8],[9],[9],[],[]] s_14B_109 = some [] := by rfl
private lemma n_14B_109 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,3,0],[10,0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[13,12,3],[2,8],[8],[9],[9]] [[9,8,5],[7,6,4,2],[7,6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[2,9,8,3,1],[9,7,6,4,2,0,3],[11,10,7,6,4,2,0,8],[9],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_109

private def s_14B_110 : List Nat := [
  2,1,11,8,1,0,3,9,1,11,8,1,0,3,9]
private theorem hc_14B_110 : checkStream 14 300 14 [[4,3,2,1],[8,3,0],[11,0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[13,12,3],[8],[2,8],[9],[9]] [[9,8,5],[7,6,4,2],[10,7,6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[2,9,8,3,1],[9,7,6,4,2,0,3],[11,10,7,6,4,2,0,8],[2,9],[9],[],[]] s_14B_110 = some [] := by rfl
private lemma n_14B_110 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,3,0],[11,0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[13,12,3],[8],[2,8],[9],[9]] [[9,8,5],[7,6,4,2],[10,7,6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[2,9,8,3,1],[9,7,6,4,2,0,3],[11,10,7,6,4,2,0,8],[2,9],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_110

private def s_14B_111 : List Nat := [
  2,0,12,9]
private theorem hc_14B_111 : checkStream 14 300 14 [[4,3,2,1],[8,3,0],[12,0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[13,12,3],[8],[8],[2,9],[9]] [[9,8,5],[7,6,4,2],[11,10,7,6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[2,9,8,3,1],[9,7,6,4,2,0,3],[11,10,7,6,4,2,0,8],[2,9],[2,9],[],[]] s_14B_111 = some [] := by rfl
private lemma n_14B_111 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,3,0],[12,0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[13,12,3],[8],[8],[2,9],[9]] [[9,8,5],[7,6,4,2],[11,10,7,6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[2,9,8,3,1],[9,7,6,4,2,0,3],[11,10,7,6,4,2,0,8],[2,9],[2,9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_111

private def s_14B_112 : List Nat := [
  2]
private theorem hc_14B_112 : checkStream 14 300 14 [[4,3,2,1],[8,3,0],[13,0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[13,12,3],[8],[8],[9],[2,9]] [[9,8,5],[7,6,4,2],[12,11,10,7,6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[2,9,8,3,1],[9,7,6,4,2,0,3],[11,10,7,6,4,2,0,8],[2,9],[2,9],[2],[]] s_14B_112 = some [] := by rfl
private lemma n_14B_112 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,3,0],[13,0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[13,12,3],[8],[8],[9],[2,9]] [[9,8,5],[7,6,4,2],[12,11,10,7,6,4,9,8,3,1],[8,7,6,4,2],[2,9,8,3,1],[0],[2,9,8,3,1],[2,9,8,3,1],[9,7,6,4,2,0,3],[11,10,7,6,4,2,0,8],[2,9],[2,9],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_112

private lemma n_14B_113 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[13,12,3],[8],[8],[9],[9]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[11,10,7,6,4,2,0,8],[9],[9],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [4,6,7,10,11,12,13]) rfl (
    StepProof.sub (fun hs' => n_14B_106 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_107 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_108 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_109 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_110 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_111 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_112 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ hmN _ => by omega)
    )    )    )    )    )    )    ))

private lemma n_14B_114 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[12,3],[8],[8],[9]] [[9,8,5],[7,6,4,2],[9,8,3,1],[8,7,6,4,2],[9,8,3,1],[0],[9,8,3,1],[9,8,3,1],[9,7,6,4,2,0,3],[11,10,7,6,4,2,0,8],[9],[9],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 9) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14B_113 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14B_115 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[5],[11,10,1],[3],[8],[8]] [[8,5],[7,6,4,2],[8,3,1],[8,7,6,4,2],[8,3,1],[0],[8,3,1],[8,3,1],[9,7,6,4,2,0,3],[8],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 9) (by omega) (by decide) (cs := [0,2,4,6,7,10,11]) rfl (
    StepProof.c4 3 1 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.c4 3 0 rfl (
    StepProof.sub (fun hs' => n_14B_90 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_91 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_98 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_105 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_114 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    )    ))

private lemma n_14B_116 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[5],[10,1],[3],[8]] [[8,5],[7,6,4,2],[8,3,1],[8,7,6,4,2],[8,3,1],[0],[8,3,1],[8,3,1],[9,7,6,4,2,0,3],[8],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14B_115 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14B_117 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,3,0],[0],[9,1,0],[0],[7,6],[5],[5],[1],[3]] [[5],[7,6,4,2],[3,1],[8,7,6,4,2],[3,1],[0],[3,1],[3,1],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,2,4,6,7,9]) rfl (
    StepProof.c4 1 3 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_88 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_89 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_116 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_118 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,3,0],[0],[1,0],[0],[7,6],[5],[5],[1]] [[5],[7,6,4,2],[1],[],[1],[0],[1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [2,4,6,7,8]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_81 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_87 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_117 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_119 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[3,0],[0],[1,0],[0],[7,6],[5],[5]] [[5],[2],[1],[],[],[0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 1) (by omega) (by decide) (cs := [4,6,7]) rfl (
    StepProof.c4 3 0 rfl (
    StepProof.sub (fun hs' => n_14B_67 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_75 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_118 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    ))

private def s_14B_120 : List Nat := [
  6,0,1,4,0,1,0,0,1,0,0,1,4,7,0,4,1,0,4,0,0,4,0,0,5,6,2,2,2,1,0,1,4,7,5,6,1,0,4,1,6,5,7,3,1,
  0,1,4,7,5,6,1,0,4,1,6,5,7,0,0,2,10,0,2,3,1,2,0,4,7,5,6,1,2,0,1,6,5,7,0,2,3,10,8,0,6,1,2,8,1,
  6,1,4,0,2,3,1,6,1,0,3,2,10,1,6,1,0,3,2,10,1,6,1,4,0,2,3,1,6,1,0,3,2,10,1,6,1,0,3,2,10,1,0,1,4,
  7,5,6,1,0,4,1,6,5,7,2,3,1,0,1,4,7,5,6,1,0,4,1,6,5,7,0,0,2,0,0,2,3,8,0,6,1,2,8,1,6,5,7,4,0,
  2,1,6,5,7,4,0,2,1,6,5,7,4,0,3,1,6,5,7,4,0,3,1,6,5,7,4,0,2,1,6,5,7,4,0,2,1,6,5,7,4,0,3,1,6,
  5,7,4,0,3]
private theorem hc_14B_120 : checkStream 14 300 8 [[4,3,2,1],[6,4,0],[0],[0],[7,1,0],[7,6],[1,5],[4,5]] [[5],[3,2],[4,1],[4,1],[6,3,2],[0],[4],[]] s_14B_120 = some [] := by rfl
private lemma n_14B_120 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[6,4,0],[0],[0],[7,1,0],[7,6],[1,5],[4,5]] [[5],[3,2],[4,1],[4,1],[6,3,2],[0],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_120

private def s_14B_121 : List Nat := [
  8,0,4,1,0,4,0,0,4,0,2,8,9,0,8,4,1,8,7,5,6,1,0,1,8,7,5,6,1,0,9,2,2,2,1,0,1,6,7,8,9,1,0,1,6,
  7,8,9,3,1,0,1,6,7,8,9,1,0,1,6,7,8,9,0,0,2,12,0,2,3,1,2,0,1,6,5,7,1,2,0,1,6,7,8,1,2,0,1,4,8,
  9,1,2,0,1,4,8,9,0,2,3,1,0,1,6,7,8,9,1,0,1,6,7,8,9,2,3,1,0,1,6,7,8,9,1,0,1,6,7,8,9,0,0,2,0,
  0,2,8,7,0,6,1,2,2,1,7,5,6,1,4,0,1,7,5,6,1,4,8,1,7,5,6,1,4,8,11,1,2,7,5,6,1,4,0,2,0,1,2,7,5,
  6,1,4,1,2,7,6,1,4,8,1,2,7,6,1,4,8,11,12,0,11,2,1,11,2,7,6,1,0,1,11,2,7,6,1,4,1,11,2,0,1,4,8,1,11,
  2,0,1,4,8,2,12,2,3,1,7,5,6,1,4,0,1,7,5,6,1,4,8,1,7,5,6,1,4,8,11,1,3,7,5,6,1,4,0,3,0,1,3,7,5,
  6,1,4,1,3,7,6,1,4,8,1,3,7,6,1,4,8,11,12,0,11,3,1,11,3,7,6,1,0,1,11,3,7,6,1,4,1,11,3,0,1,4,8,1,11,
  3,0,1,4,8,2,12,1,5,6,1,0,4,8,1,5,6,1,0,4,8,11,2,11,1,7,5,6,1,4,0,1,7,5,6,1,4,0,0,0,4,1,7,5,6,
  1,4,8,1,7,5,6,1,4,8,12,1,11,7,5,6,1,4,0,11,0,0,11,0,1,11,7,5,6,1,4,1,11,7,6,1,4,8,1,11,7,6,1,4,8,
  12,1,7,5,6,1,4,0,1,7,5,6,1,4,0,1,7,5,6,1,0,4,1,7,5,6,1,4,8,1,7,5,6,1,4,8,11,12,1,11,7,5,6,1,4,
  1,11,7,5,6,1,0,1,11,7,5,6,1,0,1,11,7,5,6,1,4,1,11,7,6,1,4,8,1,11,7,6,1,4,8,2,12]
private theorem hc_14B_121 : checkStream 14 300 9 [[4,3,2,1],[6,4,0],[0],[0],[8,1,0],[7,6],[7,1,5],[6,5],[4]] [[6,5],[3,2],[6,4,1],[6,4,1],[7,6,3,2],[0],[3,2,0,4],[4],[]] s_14B_121 = some [] := by rfl
private lemma n_14B_121 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[6,4,0],[0],[0],[8,1,0],[7,6],[7,1,5],[6,5],[4]] [[6,5],[3,2],[6,4,1],[6,4,1],[7,6,3,2],[0],[3,2,0,4],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_121

private def s_14B_122 : List Nat := [
  8,2,7,0,8,4,1,5,6,9,8,4,0,1,5,6,9,8,4,0,0,5,6,9,0,6,1,1,6,5,7,8,4,0,1,6,5,7,8,4,0,0,8,7,10,
  1,7,5,6,9,8,4,1,7,5,6,1,4,0,1,7,5,6,1,4,0,1,7,5,6,1,0,4,1,7,8,4,1,6,9,10,2,2,2,1,3,0,1,4,8,
  9,1,0,1,4,8,7,10,1,0,1,4,8,7,10,2,2,1,0,1,4,8,7,10,1,0,1,4,8,7,10,1,0,1,4,8,7,10,1,0,1,4,8,7,10,
  9,0,6,1,1,6,5,7,8,4,0,1,6,5,7,8,4,0,0,6,5,2,7,0,8,4,1,8,10,9,6,1,0,1,8,10,9,6,1,0,1,5,6,1,0,
  4,8,9,1,6,1,0,4,8,7,10,0,8,4,1,8,7,5,6,1,0,1,8,7,5,6,1,0,0,8,7,1,8,4,0,1,6,9,12,1,9,6,5,7,8,
  4,1,9,10,8,4,1,0,1,9,10,8,4,1,0,0,9,10,1,9,6,1,4,8,7,0,9,10,9,10,0,8,4,1,8,7,5,6,1,0,1,8,7,5,6,
  1,0,1,8,4,0,1,6,5,1,8,4,0,1,6,9,1,8,4,0,1,6,9,10]
private theorem hc_14B_122 : checkStream 14 300 10 [[4,3,2,1],[6,4,0],[0],[0],[8,1,0],[7,6],[9,1,5],[8,5],[7,4],[6]] [[8,6,5],[3,2],[8,6,4,1],[8,6,4,1],[7,6,3,2],[0],[8,7,3,2,0,4],[6,4],[3,2,0,6],[]] s_14B_122 = some [] := by rfl
private lemma n_14B_122 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[6,4,0],[0],[0],[8,1,0],[7,6],[9,1,5],[8,5],[7,4],[6]] [[8,6,5],[3,2],[8,6,4,1],[8,6,4,1],[7,6,3,2],[0],[8,7,3,2,0,4],[6,4],[3,2,0,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_122

private def s_14B_123 : List Nat := [
  7,1,5,6,9,8,4,1,1,5,6,9,8,4,0,1,5,6,9,8,4,0,0,5,6,7,8,1,4,0,1,6,5,7,1,4,0,1,6,5,7,10,1,7,5,
  6,9,8,4,1,7,5,6,1,4,0,1,7,5,6,1,4,0,1,7,5,6,1,4,8,2,10,1,7,5,6,1,4,8,11,1,7,5,6,9,8,4,1,7,5,
  6,1,4,0,1,7,5,6,1,4,0,1,7,5,6,1,4,8,1,7,5,6,1,4,8,0,7,10,1,7,5,6,1,4,8,10]
private theorem hc_14B_123 : checkStream 14 300 10 [[4,3,2,1],[6,4,0],[0],[0],[8,1,0],[7,6],[9,1,5],[5],[9,4],[8,6]] [[8,6,5],[3,2],[8,6,4,1],[8,6,4,1],[7,6,3,2],[0],[8,7,3,2,0,4],[8,6,4],[7,3,2,0,6],[]] s_14B_123 = some [] := by rfl
private lemma n_14B_123 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[6,4,0],[0],[0],[8,1,0],[7,6],[9,1,5],[5],[9,4],[8,6]] [[8,6,5],[3,2],[8,6,4,1],[8,6,4,1],[7,6,3,2],[0],[8,7,3,2,0,4],[8,6,4],[7,3,2,0,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_123

private def s_14B_124 : List Nat := [
  8,7,2,7,2,2,0,7,0,2,9,0,2,7,0,2,0,1,2,7,0,1,4,8,1,2,7,0,1,4,8,12,0,9,2,1,9,6,5,7,2,0,1,9,2,
  7,0,1,4,1,9,2,0,1,4,8,1,9,2,0,1,4,8,12,1,7,5,6,1,4,8,1,7,5,6,1,4,8,12,0,2,7,0,2,0,1,2,7,5,6,
  1,4,1,2,7,0,4,1,6,1,2,7,0,1,4,8,1,2,7,0,1,4,8,12,2,3,0,7,0,2,9,0,3,7,0,3,0,1,3,7,0,1,4,8,1,
  3,7,0,1,4,8,12,0,9,3,1,9,6,5,7,3,0,1,9,3,7,0,1,4,1,9,3,0,1,4,8,1,9,3,0,1,4,8,12,1,7,5,6,1,4,
  8,1,7,5,6,1,4,8,12,0,3,7,0,3,0,1,3,7,5,6,1,4,1,3,7,0,4,1,6,1,3,7,0,1,4,8,1,3,7,0,1,4,8,12,0,
  5,6,1,5,6,1,0,4,8,1,5,6,1,0,4,8,12,2,12,0,7,0,0,7,0,0,0,4,2,9,0,6,1,0,12,0,0,12,0,1,6,5,7,0,4,
  8,1,6,5,7,0,4,8,13,0,9,12,1,9,6,5,7,12,0,1,9,6,5,7,12,0,1,9,6,5,7,0,4,1,9,6,1,0,4,8,1,9,6,1,0,
  4,8,1,7,5,6,1,4,8,1,7,5,6,1,4,8,13,0,12,7,0,12,0,0,12,0,1,12,7,5,6,1,4,1,12,7,0,4,1,6,1,12,7,0,1,
  4,8,1,12,7,0,1,4,8,0,7,0,0,7,0,1,7,5,6,1,0,4,2,9,0,6,1,1,12,7,5,6,1,0,1,12,7,5,6,1,0,1,6,5,7,
  0,4,8,1,6,5,7,0,4,8,12,1,7,5,6,1,4,8,1,7,5,6,1,4,8,1,7,0,4,1,6,9,1,7,5,6,1,4,8,1,7,5,6,1,4,
  8,12,2,7,0,2,0,0,5,6,1,5,6,1,0,4,8,1,5,6,1,0,4,8,12,0,7,2,1,7,5,6,1,4,0,1,7,5,6,1,4,0,1,7,5,
  6,1,0,4,1,7,2,0,4,1,6,1,7,2,0,1,4,8,1,7,2,0,1,4,8,12,2,7,0,5,6,1,5,6,1,0,4,8,1,5,6,1,0,4,8,
  12,0,7,3,1,7,5,6,1,4,0,1,7,5,6,1,4,0,1,7,5,6,1,0,4,1,7,3,0,4,1,6,1,7,3,0,1,4,8,1,7,3,0,1,4,
  8,12,0,5,6,1,5,6,1,0,4,8,1,5,6,1,0,4,8,7,12,2,13,0,7,12,1,7,5,6,1,4,0,1,7,5,6,1,4,0,1,7,5,6,1,
  0,4,1,7,12,0,4,1,6,1,7,5,6,1,4,8,1,7,5,6,1,4,8,1,7,5,6,1,4,0,1,7,5,6,1,4,0,1,7,5,6,1,4,0,1,
  7,5,6,1,0,4,2,12,1,7,5,6,1,4,8,1,7,5,6,1,4,8,2,13,1,7,12,9,6,1,4,1,7,5,6,1,4,0,1,7,5,6,1,4,0,
  1,7,5,6,1,0,4,0,7,12,1,7,5,6,1,4,8,1,7,5,6,1,4,8,1,7,5,6,1,4,8,1,7,5,6,1,4,8,2,12]
private theorem hc_14B_124 : checkStream 14 300 11 [[4,3,2,1],[6,4,0],[0],[0],[8,1,0],[7,6],[9,1,5],[5],[10,4],[6],[8]] [[8,6,5],[3,2],[8,6,4,1],[8,6,4,1],[7,6,3,2],[0],[8,7,3,2,0,4],[8,6,4],[9,7,3,2,0,6],[8],[]] s_14B_124 = some [] := by rfl
private lemma n_14B_124 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[6,4,0],[0],[0],[8,1,0],[7,6],[9,1,5],[5],[10,4],[6],[8]] [[8,6,5],[3,2],[8,6,4,1],[8,6,4,1],[7,6,3,2],[0],[8,7,3,2,0,4],[8,6,4],[9,7,3,2,0,6],[8],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_124

private lemma n_14B_125 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[6,4,0],[0],[0],[8,1,0],[7,6],[9,1,5],[5],[4],[6]] [[6,5],[3,2],[6,4,1],[6,4,1],[7,6,3,2],[0],[8,7,3,2,0,4],[6,4],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,2,3,7,9]) rfl (
    StepProof.c4 4 1 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.sub (fun hs' => n_14B_122 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_123 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_124 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_126 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[6,4,0],[0],[0],[8,1,0],[7,6],[1,5],[5],[4]] [[5],[3,2],[4,1],[4,1],[7,6,3,2],[0],[4],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 6) (by omega) (by decide) (cs := [0,2,3,7,8]) rfl (
    StepProof.c4 1 4 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_121 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 4 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_125 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_127 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[6,4,0],[0],[0],[1,0],[7,6],[1,5],[5]] [[5],[3,2],[1],[1],[],[0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [2,3,6,7]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.sub (fun hs' => n_14B_120 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_126 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_14B_128 : List Nat := [
  6,0,4,1,0,4,0,0,4,0,0,4,1,7,0,1,4,0,1,0,0,1,0,0,5,6,2,2,2,1,0,4,1,7,5,6,1,0,1,4,6,5,7,3,1,
  0,4,1,7,5,6,1,0,1,4,6,5,7,0,0,2,10,0,2,3,1,2,0,1,7,5,6,1,2,0,4,6,5,7,0,2,3,10,8,0,6,4,2,8,1,
  6,4,1,0,2,3,1,6,4,0,3,2,10,1,6,4,0,3,2,10,1,6,4,1,0,2,3,1,6,4,0,3,2,10,1,6,4,0,3,2,10,1,0,4,1,
  7,5,6,1,0,1,4,6,5,7,2,3,1,0,4,1,7,5,6,1,0,1,4,6,5,7,0,0,2,0,0,2,3,8,0,6,4,2,8,1,6,5,7,1,0,
  2,1,6,5,7,1,0,2,1,6,5,7,1,0,3,1,6,5,7,1,0,3,1,6,5,7,1,0,2,1,6,5,7,1,0,2,1,6,5,7,1,0,3,1,6,
  5,7,1,0,3]
private theorem hc_14B_128 : checkStream 14 300 8 [[4,3,2,1],[7,4,0],[0],[0],[6,1,0],[7,6],[4,5],[1,5]] [[5],[6,3,2],[4,1],[4,1],[3,2],[0],[1],[]] s_14B_128 = some [] := by rfl
private lemma n_14B_128 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[7,4,0],[0],[0],[6,1,0],[7,6],[4,5],[1,5]] [[5],[6,3,2],[4,1],[4,1],[3,2],[0],[1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_128

private def s_14B_129 : List Nat := [
  8,0,4,1,0,4,0,0,4,0,2,8,9,0,8,4,1,8,6,5,7,1,0,1,8,6,5,7,1,0,9,2,2,2,1,0,1,7,6,8,9,1,0,1,7,
  6,8,9,3,1,0,1,7,6,8,9,1,0,1,7,6,8,9,0,0,2,12,0,2,3,1,2,0,1,7,5,6,1,2,0,1,7,6,8,1,2,0,1,4,8,
  9,1,2,0,1,4,8,9,0,2,3,1,0,1,7,6,8,9,1,0,1,7,6,8,9,2,3,1,0,1,7,6,8,9,1,0,1,7,6,8,9,0,0,2,0,
  0,2,8,6,0,7,1,2,2,1,6,5,7,1,4,0,1,6,5,7,1,4,8,1,6,5,7,1,4,8,11,1,2,6,5,7,1,4,0,2,0,1,2,6,5,
  7,1,4,1,2,6,7,1,4,8,1,2,6,7,1,4,8,11,12,0,11,2,1,11,2,6,7,1,0,1,11,2,6,7,1,4,1,11,2,0,1,4,8,1,11,
  2,0,1,4,8,2,12,2,3,1,6,5,7,1,4,0,1,6,5,7,1,4,8,1,6,5,7,1,4,8,11,1,3,6,5,7,1,4,0,3,0,1,3,6,5,
  7,1,4,1,3,6,7,1,4,8,1,3,6,7,1,4,8,11,12,0,11,3,1,11,3,6,7,1,0,1,11,3,6,7,1,4,1,11,3,0,1,4,8,1,11,
  3,0,1,4,8,2,12,1,5,7,1,0,4,8,1,5,7,1,0,4,8,11,2,11,1,6,5,7,1,4,0,1,6,5,7,1,4,0,0,0,4,1,6,5,7,
  1,4,8,1,6,5,7,1,4,8,12,1,11,6,5,7,1,4,0,11,0,0,11,0,1,11,6,5,7,1,4,1,11,6,7,1,4,8,1,11,6,7,1,4,8,
  12,1,6,5,7,1,4,0,1,6,5,7,1,4,0,1,6,5,7,1,0,4,1,6,5,7,1,4,8,1,6,5,7,1,4,8,11,12,1,11,6,5,7,1,4,
  1,11,6,5,7,1,0,1,11,6,5,7,1,0,1,11,6,5,7,1,4,1,11,6,7,1,4,8,1,11,6,7,1,4,8,2,12]
private theorem hc_14B_129 : checkStream 14 300 9 [[4,3,2,1],[7,4,0],[0],[0],[8,1,0],[7,6],[7,5],[6,1,5],[4]] [[7,5],[6,3,2],[7,4,1],[7,4,1],[7,6,3,2],[0],[4,1],[3,2,0,4],[]] s_14B_129 = some [] := by rfl
private lemma n_14B_129 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[7,4,0],[0],[0],[8,1,0],[7,6],[7,5],[6,1,5],[4]] [[7,5],[6,3,2],[7,4,1],[7,4,1],[7,6,3,2],[0],[4,1],[3,2,0,4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_129

private def s_14B_130 : List Nat := [
  8,2,6,0,8,4,1,5,7,9,8,4,0,1,5,7,9,8,4,0,0,5,7,9,0,7,1,1,7,5,6,8,4,0,1,7,5,6,8,4,0,0,8,6,10,
  1,6,5,7,9,8,4,1,6,5,7,1,4,0,1,6,5,7,1,4,0,1,6,5,7,1,0,4,1,6,8,4,1,7,9,10,2,2,2,1,3,0,1,4,8,
  9,1,0,1,4,8,6,10,1,0,1,4,8,6,10,2,2,1,0,1,4,8,6,10,1,0,1,4,8,6,10,1,0,1,4,8,6,10,1,0,1,4,8,6,10,
  9,0,7,1,1,7,5,6,8,4,0,1,7,5,6,8,4,0,0,7,5,2,6,0,8,4,1,8,10,9,7,1,0,1,8,10,9,7,1,0,1,5,7,1,0,
  4,8,9,1,7,1,0,4,8,6,10,0,8,4,1,8,6,5,7,1,0,1,8,6,5,7,1,0,0,8,6,1,8,4,0,1,7,9,12,1,9,7,5,6,8,
  4,1,9,10,8,4,1,0,1,9,10,8,4,1,0,0,9,10,1,9,7,1,4,8,6,0,9,10,9,10,0,8,4,1,8,6,5,7,1,0,1,8,6,5,7,
  1,0,1,8,4,0,1,7,5,1,8,4,0,1,7,9,1,8,4,0,1,7,9,10]
private theorem hc_14B_130 : checkStream 14 300 10 [[4,3,2,1],[7,4,0],[0],[0],[8,1,0],[7,6],[8,5],[9,1,5],[6,4],[7]] [[8,7,5],[6,3,2],[8,7,4,1],[8,7,4,1],[7,6,3,2],[0],[7,4,1],[8,6,3,2,0,4],[3,2,0,7],[]] s_14B_130 = some [] := by rfl
private lemma n_14B_130 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,4,0],[0],[0],[8,1,0],[7,6],[8,5],[9,1,5],[6,4],[7]] [[8,7,5],[6,3,2],[8,7,4,1],[8,7,4,1],[7,6,3,2],[0],[7,4,1],[8,6,3,2,0,4],[3,2,0,7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_130

private def s_14B_131 : List Nat := [
  6,1,5,7,9,8,4,1,1,5,7,9,8,4,0,1,5,7,9,8,4,0,0,5,7,6,8,1,4,0,1,7,5,6,1,4,0,1,7,5,6,10,1,6,5,
  7,9,8,4,1,6,5,7,1,4,0,1,6,5,7,1,4,0,1,6,5,7,1,4,8,2,10,1,6,5,7,1,4,8,11,1,6,5,7,9,8,4,1,6,5,
  7,1,4,0,1,6,5,7,1,4,0,1,6,5,7,1,4,8,1,6,5,7,1,4,8,0,6,10,1,6,5,7,1,4,8,10]
private theorem hc_14B_131 : checkStream 14 300 10 [[4,3,2,1],[7,4,0],[0],[0],[8,1,0],[7,6],[5],[9,1,5],[9,4],[8,7]] [[8,7,5],[6,3,2],[8,7,4,1],[8,7,4,1],[7,6,3,2],[0],[8,7,4,1],[8,6,3,2,0,4],[6,3,2,0,7],[]] s_14B_131 = some [] := by rfl
private lemma n_14B_131 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,4,0],[0],[0],[8,1,0],[7,6],[5],[9,1,5],[9,4],[8,7]] [[8,7,5],[6,3,2],[8,7,4,1],[8,7,4,1],[7,6,3,2],[0],[8,7,4,1],[8,6,3,2,0,4],[6,3,2,0,7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_131

private def s_14B_132 : List Nat := [
  8,6,2,6,2,2,0,6,0,2,9,0,2,6,0,2,0,1,2,6,0,1,4,8,1,2,6,0,1,4,8,12,0,9,2,1,9,7,5,6,2,0,1,9,2,
  6,0,1,4,1,9,2,0,1,4,8,1,9,2,0,1,4,8,12,1,6,5,7,1,4,8,1,6,5,7,1,4,8,12,0,2,6,0,2,0,1,2,6,5,7,
  1,4,1,2,6,0,4,1,7,1,2,6,0,1,4,8,1,2,6,0,1,4,8,12,2,3,0,6,0,2,9,0,3,6,0,3,0,1,3,6,0,1,4,8,1,
  3,6,0,1,4,8,12,0,9,3,1,9,7,5,6,3,0,1,9,3,6,0,1,4,1,9,3,0,1,4,8,1,9,3,0,1,4,8,12,1,6,5,7,1,4,
  8,1,6,5,7,1,4,8,12,0,3,6,0,3,0,1,3,6,5,7,1,4,1,3,6,0,4,1,7,1,3,6,0,1,4,8,1,3,6,0,1,4,8,12,0,
  5,7,1,5,7,1,0,4,8,1,5,7,1,0,4,8,12,2,12,0,6,0,0,6,0,0,0,4,2,9,0,7,1,0,12,0,0,12,0,1,7,5,6,0,4,
  8,1,7,5,6,0,4,8,13,0,9,12,1,9,7,5,6,12,0,1,9,7,5,6,12,0,1,9,7,5,6,0,4,1,9,7,1,0,4,8,1,9,7,1,0,
  4,8,1,6,5,7,1,4,8,1,6,5,7,1,4,8,13,0,12,6,0,12,0,0,12,0,1,12,6,5,7,1,4,1,12,6,0,4,1,7,1,12,6,0,1,
  4,8,1,12,6,0,1,4,8,0,6,0,0,6,0,1,6,5,7,1,0,4,2,9,0,7,1,1,12,6,5,7,1,0,1,12,6,5,7,1,0,1,7,5,6,
  0,4,8,1,7,5,6,0,4,8,12,1,6,5,7,1,4,8,1,6,5,7,1,4,8,1,6,0,4,1,7,9,1,6,5,7,1,4,8,1,6,5,7,1,4,
  8,12,2,6,0,2,0,0,5,7,1,5,7,1,0,4,8,1,5,7,1,0,4,8,12,0,6,2,1,6,5,7,1,4,0,1,6,5,7,1,4,0,1,6,5,
  7,1,0,4,1,6,2,0,4,1,7,1,6,2,0,1,4,8,1,6,2,0,1,4,8,12,2,6,0,5,7,1,5,7,1,0,4,8,1,5,7,1,0,4,8,
  12,0,6,3,1,6,5,7,1,4,0,1,6,5,7,1,4,0,1,6,5,7,1,0,4,1,6,3,0,4,1,7,1,6,3,0,1,4,8,1,6,3,0,1,4,
  8,12,0,5,7,1,5,7,1,0,4,8,1,5,7,1,0,4,8,6,12,2,13,0,6,12,1,6,5,7,1,4,0,1,6,5,7,1,4,0,1,6,5,7,1,
  0,4,1,6,12,0,4,1,7,1,6,5,7,1,4,8,1,6,5,7,1,4,8,1,6,5,7,1,4,0,1,6,5,7,1,4,0,1,6,5,7,1,4,0,1,
  6,5,7,1,0,4,2,12,1,6,5,7,1,4,8,1,6,5,7,1,4,8,2,13,1,6,12,9,7,1,4,1,6,5,7,1,4,0,1,6,5,7,1,4,0,
  1,6,5,7,1,0,4,0,6,12,1,6,5,7,1,4,8,1,6,5,7,1,4,8,1,6,5,7,1,4,8,1,6,5,7,1,4,8,2,12]
private theorem hc_14B_132 : checkStream 14 300 11 [[4,3,2,1],[7,4,0],[0],[0],[8,1,0],[7,6],[5],[9,1,5],[10,4],[7],[8]] [[8,7,5],[6,3,2],[8,7,4,1],[8,7,4,1],[7,6,3,2],[0],[8,7,4,1],[8,6,3,2,0,4],[9,6,3,2,0,7],[8],[]] s_14B_132 = some [] := by rfl
private lemma n_14B_132 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[7,4,0],[0],[0],[8,1,0],[7,6],[5],[9,1,5],[10,4],[7],[8]] [[8,7,5],[6,3,2],[8,7,4,1],[8,7,4,1],[7,6,3,2],[0],[8,7,4,1],[8,6,3,2,0,4],[9,6,3,2,0,7],[8],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_132

private lemma n_14B_133 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[7,4,0],[0],[0],[8,1,0],[7,6],[5],[9,1,5],[4],[7]] [[7,5],[6,3,2],[7,4,1],[7,4,1],[7,6,3,2],[0],[7,4,1],[8,6,3,2,0,4],[7],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,2,3,6,9]) rfl (
    StepProof.c4 4 1 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.sub (fun hs' => n_14B_130 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_131 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_132 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_134 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[7,4,0],[0],[0],[8,1,0],[7,6],[5],[1,5],[4]] [[5],[6,3,2],[4,1],[4,1],[7,6,3,2],[0],[4,1],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,2,3,6,8]) rfl (
    StepProof.c4 1 4 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_129 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 4 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_133 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_135 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[7,4,0],[0],[0],[1,0],[7,6],[5],[1,5]] [[5],[6,3,2],[1],[1],[],[0],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [2,3,6,7]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_128 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_134 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_14B_136 : List Nat := [
  8,0,1,4,0,1,0,0,1,0,2,8,9,0,8,1,1,8,7,5,6,4,0,1,8,7,5,6,4,0,9,2,2,2,1,0,4,6,7,8,9,1,0,4,6,
  7,8,9,3,1,0,4,6,7,8,9,1,0,4,6,7,8,9,0,0,2,12,0,2,3,1,2,0,1,4,6,7,1,2,0,4,6,7,8,1,2,0,4,1,8,
  9,1,2,0,4,1,8,9,0,2,3,1,0,4,6,7,8,9,1,0,4,6,7,8,9,2,3,1,0,4,6,7,8,9,1,0,4,6,7,8,9,0,0,2,0,
  0,2,8,7,0,6,4,2,2,1,7,5,6,4,1,0,1,7,5,6,4,1,8,1,7,5,6,4,1,8,11,1,2,7,5,6,4,1,0,2,0,1,2,7,5,
  6,4,1,1,2,7,6,4,1,8,1,2,7,6,4,1,8,11,12,0,11,2,1,11,2,7,6,4,0,1,11,2,7,6,4,1,1,11,2,0,4,1,8,1,11,
  2,0,4,1,8,2,12,2,3,1,7,5,6,4,1,0,1,7,5,6,4,1,8,1,7,5,6,4,1,8,11,1,3,7,5,6,4,1,0,3,0,1,3,7,5,
  6,4,1,1,3,7,6,4,1,8,1,3,7,6,4,1,8,11,12,0,11,3,1,11,3,7,6,4,0,1,11,3,7,6,4,1,1,11,3,0,4,1,8,1,11,
  3,0,4,1,8,2,12,1,5,6,4,0,1,8,1,5,6,4,0,1,8,11,2,11,1,7,5,6,4,1,0,1,7,5,6,4,1,0,0,0,1,1,7,5,6,
  4,1,8,1,7,5,6,4,1,8,12,1,11,7,5,6,4,1,0,11,0,0,11,0,1,11,7,5,6,4,1,1,11,7,6,4,1,8,1,11,7,6,4,1,8,
  12,1,7,5,6,4,1,0,1,7,5,6,4,1,0,1,7,5,6,4,0,1,1,7,5,6,4,1,8,1,7,5,6,4,1,8,11,12,1,11,7,5,6,4,1,
  1,11,7,5,6,4,0,1,11,7,5,6,4,0,1,11,7,5,6,4,1,1,11,7,6,4,1,8,1,11,7,6,4,1,8,2,12]
private theorem hc_14B_136 : checkStream 14 300 9 [[4,3,2,1],[8,4,0],[0],[0],[6,1,0],[7,6],[7,4,5],[6,5],[1]] [[6,5],[7,6,3,2],[6,4,1],[6,4,1],[3,2],[0],[3,2,0,1],[1],[]] s_14B_136 = some [] := by rfl
private lemma n_14B_136 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,4,0],[0],[0],[6,1,0],[7,6],[7,4,5],[6,5],[1]] [[6,5],[7,6,3,2],[6,4,1],[6,4,1],[3,2],[0],[3,2,0,1],[1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_136

private def s_14B_137 : List Nat := [
  8,2,7,0,8,1,1,5,6,9,8,1,0,1,5,6,9,8,1,0,0,5,6,9,0,6,4,1,6,5,7,8,1,0,1,6,5,7,8,1,0,0,8,7,10,
  1,7,5,6,9,8,1,1,7,5,6,4,1,0,1,7,5,6,4,1,0,1,7,5,6,4,0,1,1,7,8,1,4,6,9,10,2,2,2,1,3,0,1,4,6,
  9,1,0,4,1,8,7,10,1,0,4,1,8,7,10,2,2,1,0,4,1,8,7,10,1,0,4,1,8,7,10,1,0,4,1,8,7,10,1,0,4,1,8,7,10,
  9,0,6,4,1,6,5,7,8,1,0,1,6,5,7,8,1,0,0,6,5,2,7,0,8,1,1,8,10,9,6,4,0,1,8,10,9,6,4,0,1,5,6,4,0,
  1,8,9,1,6,4,0,1,8,7,10,0,8,1,1,8,7,5,6,4,0,1,8,7,5,6,4,0,0,8,7,1,8,1,0,4,6,9,12,1,9,6,5,7,8,
  1,1,9,10,8,1,4,0,1,9,10,8,1,4,0,0,9,10,1,9,6,4,1,8,7,0,9,10,9,10,0,8,1,1,8,7,5,6,4,0,1,8,7,5,6,
  4,0,1,8,1,0,4,6,5,1,8,1,0,4,6,9,1,8,1,0,4,6,9,10]
private theorem hc_14B_137 : checkStream 14 300 10 [[4,3,2,1],[8,4,0],[0],[0],[6,1,0],[7,6],[9,4,5],[8,5],[7,1],[6]] [[8,6,5],[7,6,3,2],[8,6,4,1],[8,6,4,1],[3,2],[0],[8,7,3,2,0,1],[6,1],[3,2,0,6],[]] s_14B_137 = some [] := by rfl
private lemma n_14B_137 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,4,0],[0],[0],[6,1,0],[7,6],[9,4,5],[8,5],[7,1],[6]] [[8,6,5],[7,6,3,2],[8,6,4,1],[8,6,4,1],[3,2],[0],[8,7,3,2,0,1],[6,1],[3,2,0,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_137

private def s_14B_138 : List Nat := [
  7,1,5,6,9,8,1,4,1,5,6,9,8,1,0,1,5,6,9,8,1,0,0,5,6,7,8,1,1,0,4,6,5,7,1,1,0,4,6,5,7,10,1,7,5,
  6,9,8,1,1,7,5,6,4,1,0,1,7,5,6,4,1,0,1,7,5,6,4,1,8,2,10,1,7,5,6,4,1,8,11,1,7,5,6,9,8,1,1,7,5,
  6,4,1,0,1,7,5,6,4,1,0,1,7,5,6,4,1,8,1,7,5,6,4,1,8,0,7,10,1,7,5,6,4,1,8,10]
private theorem hc_14B_138 : checkStream 14 300 10 [[4,3,2,1],[8,4,0],[0],[0],[6,1,0],[7,6],[9,4,5],[5],[9,1],[8,6]] [[8,6,5],[7,6,3,2],[8,6,4,1],[8,6,4,1],[3,2],[0],[8,7,3,2,0,1],[8,6,1],[7,3,2,0,6],[]] s_14B_138 = some [] := by rfl
private lemma n_14B_138 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,4,0],[0],[0],[6,1,0],[7,6],[9,4,5],[5],[9,1],[8,6]] [[8,6,5],[7,6,3,2],[8,6,4,1],[8,6,4,1],[3,2],[0],[8,7,3,2,0,1],[8,6,1],[7,3,2,0,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_138

private def s_14B_139 : List Nat := [
  8,7,2,7,2,2,0,7,0,2,9,0,2,7,0,2,0,1,2,7,0,4,1,8,1,2,7,0,4,1,8,12,0,9,2,1,9,6,5,7,2,0,1,9,2,
  7,0,4,1,1,9,2,0,4,1,8,1,9,2,0,4,1,8,12,1,7,5,6,4,1,8,1,7,5,6,4,1,8,12,0,2,7,0,2,0,1,2,7,5,6,
  4,1,1,2,7,0,1,4,6,1,2,7,0,4,1,8,1,2,7,0,4,1,8,12,2,3,0,7,0,2,9,0,3,7,0,3,0,1,3,7,0,4,1,8,1,
  3,7,0,4,1,8,12,0,9,3,1,9,6,5,7,3,0,1,9,3,7,0,4,1,1,9,3,0,4,1,8,1,9,3,0,4,1,8,12,1,7,5,6,4,1,
  8,1,7,5,6,4,1,8,12,0,3,7,0,3,0,1,3,7,5,6,4,1,1,3,7,0,1,4,6,1,3,7,0,4,1,8,1,3,7,0,4,1,8,12,0,
  5,6,1,5,6,4,0,1,8,1,5,6,4,0,1,8,12,2,12,0,7,0,0,7,0,0,0,1,2,9,0,6,4,0,12,0,0,12,0,1,6,5,7,0,1,
  8,1,6,5,7,0,1,8,13,0,9,12,1,9,6,5,7,12,0,1,9,6,5,7,12,0,1,9,6,5,7,0,1,1,9,6,4,0,1,8,1,9,6,4,0,
  1,8,1,7,5,6,4,1,8,1,7,5,6,4,1,8,13,0,12,7,0,12,0,0,12,0,1,12,7,5,6,4,1,1,12,7,0,1,4,6,1,12,7,0,4,
  1,8,1,12,7,0,4,1,8,0,7,0,0,7,0,1,7,5,6,4,0,1,2,9,0,6,4,1,12,7,5,6,4,0,1,12,7,5,6,4,0,1,6,5,7,
  0,1,8,1,6,5,7,0,1,8,12,1,7,5,6,4,1,8,1,7,5,6,4,1,8,1,7,0,1,4,6,9,1,7,5,6,4,1,8,1,7,5,6,4,1,
  8,12,2,7,0,2,0,0,5,6,1,5,6,4,0,1,8,1,5,6,4,0,1,8,12,0,7,2,1,7,5,6,4,1,0,1,7,5,6,4,1,0,1,7,5,
  6,4,0,1,1,7,2,0,1,4,6,1,7,2,0,4,1,8,1,7,2,0,4,1,8,12,2,7,0,5,6,1,5,6,4,0,1,8,1,5,6,4,0,1,8,
  12,0,7,3,1,7,5,6,4,1,0,1,7,5,6,4,1,0,1,7,5,6,4,0,1,1,7,3,0,1,4,6,1,7,3,0,4,1,8,1,7,3,0,4,1,
  8,12,0,5,6,1,5,6,4,0,1,8,1,5,6,4,0,1,8,7,12,2,13,0,7,12,1,7,5,6,4,1,0,1,7,5,6,4,1,0,1,7,5,6,4,
  0,1,1,7,12,0,1,4,6,1,7,5,6,4,1,8,1,7,5,6,4,1,8,1,7,5,6,4,1,0,1,7,5,6,4,1,0,1,7,5,6,4,1,0,1,
  7,5,6,4,0,1,2,12,1,7,5,6,4,1,8,1,7,5,6,4,1,8,2,13,1,7,12,9,6,4,1,1,7,5,6,4,1,0,1,7,5,6,4,1,0,
  1,7,5,6,4,0,1,0,7,12,1,7,5,6,4,1,8,1,7,5,6,4,1,8,1,7,5,6,4,1,8,1,7,5,6,4,1,8,2,12]
private theorem hc_14B_139 : checkStream 14 300 11 [[4,3,2,1],[8,4,0],[0],[0],[6,1,0],[7,6],[9,4,5],[5],[10,1],[6],[8]] [[8,6,5],[7,6,3,2],[8,6,4,1],[8,6,4,1],[3,2],[0],[8,7,3,2,0,1],[8,6,1],[9,7,3,2,0,6],[8],[]] s_14B_139 = some [] := by rfl
private lemma n_14B_139 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,4,0],[0],[0],[6,1,0],[7,6],[9,4,5],[5],[10,1],[6],[8]] [[8,6,5],[7,6,3,2],[8,6,4,1],[8,6,4,1],[3,2],[0],[8,7,3,2,0,1],[8,6,1],[9,7,3,2,0,6],[8],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_139

private lemma n_14B_140 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,4,0],[0],[0],[6,1,0],[7,6],[9,4,5],[5],[1],[6]] [[6,5],[7,6,3,2],[6,4,1],[6,4,1],[3,2],[0],[8,7,3,2,0,1],[6,1],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,2,3,7,9]) rfl (
    StepProof.c4 1 4 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_137 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_138 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_139 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_141 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,4,0],[0],[0],[6,1,0],[7,6],[4,5],[5],[1]] [[5],[7,6,3,2],[4,1],[4,1],[3,2],[0],[1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 6) (by omega) (by decide) (cs := [0,2,3,7,8]) rfl (
    StepProof.c4 4 1 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.sub (fun hs' => n_14B_136 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 4 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_140 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_14B_142 : List Nat := [
  8,0,1,4,0,1,0,0,1,0,2,8,9,0,8,1,1,8,6,5,7,4,0,1,8,6,5,7,4,0,9,2,2,2,1,0,4,7,6,8,9,1,0,4,7,
  6,8,9,3,1,0,4,7,6,8,9,1,0,4,7,6,8,9,0,0,2,12,0,2,3,1,2,0,1,4,7,6,1,2,0,4,7,6,8,1,2,0,4,1,8,
  9,1,2,0,4,1,8,9,0,2,3,1,0,4,7,6,8,9,1,0,4,7,6,8,9,2,3,1,0,4,7,6,8,9,1,0,4,7,6,8,9,0,0,2,0,
  0,2,8,6,0,7,4,2,2,1,6,5,7,4,1,0,1,6,5,7,4,1,8,1,6,5,7,4,1,8,11,1,2,6,5,7,4,1,0,2,0,1,2,6,5,
  7,4,1,1,2,6,7,4,1,8,1,2,6,7,4,1,8,11,12,0,11,2,1,11,2,6,7,4,0,1,11,2,6,7,4,1,1,11,2,0,4,1,8,1,11,
  2,0,4,1,8,2,12,2,3,1,6,5,7,4,1,0,1,6,5,7,4,1,8,1,6,5,7,4,1,8,11,1,3,6,5,7,4,1,0,3,0,1,3,6,5,
  7,4,1,1,3,6,7,4,1,8,1,3,6,7,4,1,8,11,12,0,11,3,1,11,3,6,7,4,0,1,11,3,6,7,4,1,1,11,3,0,4,1,8,1,11,
  3,0,4,1,8,2,12,1,5,7,4,0,1,8,1,5,7,4,0,1,8,11,2,11,1,6,5,7,4,1,0,1,6,5,7,4,1,0,0,0,1,1,6,5,7,
  4,1,8,1,6,5,7,4,1,8,12,1,11,6,5,7,4,1,0,11,0,0,11,0,1,11,6,5,7,4,1,1,11,6,7,4,1,8,1,11,6,7,4,1,8,
  12,1,6,5,7,4,1,0,1,6,5,7,4,1,0,1,6,5,7,4,0,1,1,6,5,7,4,1,8,1,6,5,7,4,1,8,11,12,1,11,6,5,7,4,1,
  1,11,6,5,7,4,0,1,11,6,5,7,4,0,1,11,6,5,7,4,1,1,11,6,7,4,1,8,1,11,6,7,4,1,8,2,12]
private theorem hc_14B_142 : checkStream 14 300 9 [[4,3,2,1],[8,4,0],[0],[0],[7,1,0],[7,6],[7,5],[6,4,5],[1]] [[7,5],[7,6,3,2],[7,4,1],[7,4,1],[6,3,2],[0],[4,1],[3,2,0,1],[]] s_14B_142 = some [] := by rfl
private lemma n_14B_142 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,4,0],[0],[0],[7,1,0],[7,6],[7,5],[6,4,5],[1]] [[7,5],[7,6,3,2],[7,4,1],[7,4,1],[6,3,2],[0],[4,1],[3,2,0,1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_142

private def s_14B_143 : List Nat := [
  8,2,6,0,8,1,1,5,7,9,8,1,0,1,5,7,9,8,1,0,0,5,7,9,0,7,4,1,7,5,6,8,1,0,1,7,5,6,8,1,0,0,8,6,10,
  1,6,5,7,9,8,1,1,6,5,7,4,1,0,1,6,5,7,4,1,0,1,6,5,7,4,0,1,1,6,8,1,4,7,9,10,2,2,2,1,3,0,1,4,7,
  9,1,0,4,1,8,6,10,1,0,4,1,8,6,10,2,2,1,0,4,1,8,6,10,1,0,4,1,8,6,10,1,0,4,1,8,6,10,1,0,4,1,8,6,10,
  9,0,7,4,1,7,5,6,8,1,0,1,7,5,6,8,1,0,0,7,5,2,6,0,8,1,1,8,10,9,7,4,0,1,8,10,9,7,4,0,1,5,7,4,0,
  1,8,9,1,7,4,0,1,8,6,10,0,8,1,1,8,6,5,7,4,0,1,8,6,5,7,4,0,0,8,6,1,8,1,0,4,7,9,12,1,9,7,5,6,8,
  1,1,9,10,8,1,4,0,1,9,10,8,1,4,0,0,9,10,1,9,7,4,1,8,6,0,9,10,9,10,0,8,1,1,8,6,5,7,4,0,1,8,6,5,7,
  4,0,1,8,1,0,4,7,5,1,8,1,0,4,7,9,1,8,1,0,4,7,9,10]
private theorem hc_14B_143 : checkStream 14 300 10 [[4,3,2,1],[8,4,0],[0],[0],[7,1,0],[7,6],[8,5],[9,4,5],[6,1],[7]] [[8,7,5],[7,6,3,2],[8,7,4,1],[8,7,4,1],[6,3,2],[0],[7,4,1],[8,6,3,2,0,1],[3,2,0,7],[]] s_14B_143 = some [] := by rfl
private lemma n_14B_143 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,4,0],[0],[0],[7,1,0],[7,6],[8,5],[9,4,5],[6,1],[7]] [[8,7,5],[7,6,3,2],[8,7,4,1],[8,7,4,1],[6,3,2],[0],[7,4,1],[8,6,3,2,0,1],[3,2,0,7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_143

private def s_14B_144 : List Nat := [
  6,1,5,7,9,8,1,4,1,5,7,9,8,1,0,1,5,7,9,8,1,0,0,5,7,6,8,1,1,0,4,7,5,6,1,1,0,4,7,5,6,10,1,6,5,
  7,9,8,1,1,6,5,7,4,1,0,1,6,5,7,4,1,0,1,6,5,7,4,1,8,2,10,1,6,5,7,4,1,8,11,1,6,5,7,9,8,1,1,6,5,
  7,4,1,0,1,6,5,7,4,1,0,1,6,5,7,4,1,8,1,6,5,7,4,1,8,0,6,10,1,6,5,7,4,1,8,10]
private theorem hc_14B_144 : checkStream 14 300 10 [[4,3,2,1],[8,4,0],[0],[0],[7,1,0],[7,6],[5],[9,4,5],[9,1],[8,7]] [[8,7,5],[7,6,3,2],[8,7,4,1],[8,7,4,1],[6,3,2],[0],[8,7,4,1],[8,6,3,2,0,1],[6,3,2,0,7],[]] s_14B_144 = some [] := by rfl
private lemma n_14B_144 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,4,0],[0],[0],[7,1,0],[7,6],[5],[9,4,5],[9,1],[8,7]] [[8,7,5],[7,6,3,2],[8,7,4,1],[8,7,4,1],[6,3,2],[0],[8,7,4,1],[8,6,3,2,0,1],[6,3,2,0,7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_144

private def s_14B_145 : List Nat := [
  8,6,2,6,2,2,0,6,0,2,9,0,2,6,0,2,0,1,2,6,0,4,1,8,1,2,6,0,4,1,8,12,0,9,2,1,9,7,5,6,2,0,1,9,2,
  6,0,4,1,1,9,2,0,4,1,8,1,9,2,0,4,1,8,12,1,6,5,7,4,1,8,1,6,5,7,4,1,8,12,0,2,6,0,2,0,1,2,6,5,7,
  4,1,1,2,6,0,1,4,7,1,2,6,0,4,1,8,1,2,6,0,4,1,8,12,2,3,0,6,0,2,9,0,3,6,0,3,0,1,3,6,0,4,1,8,1,
  3,6,0,4,1,8,12,0,9,3,1,9,7,5,6,3,0,1,9,3,6,0,4,1,1,9,3,0,4,1,8,1,9,3,0,4,1,8,12,1,6,5,7,4,1,
  8,1,6,5,7,4,1,8,12,0,3,6,0,3,0,1,3,6,5,7,4,1,1,3,6,0,1,4,7,1,3,6,0,4,1,8,1,3,6,0,4,1,8,12,0,
  5,7,1,5,7,4,0,1,8,1,5,7,4,0,1,8,12,2,12,0,6,0,0,6,0,0,0,1,2,9,0,7,4,0,12,0,0,12,0,1,7,5,6,0,1,
  8,1,7,5,6,0,1,8,13,0,9,12,1,9,7,5,6,12,0,1,9,7,5,6,12,0,1,9,7,5,6,0,1,1,9,7,4,0,1,8,1,9,7,4,0,
  1,8,1,6,5,7,4,1,8,1,6,5,7,4,1,8,13,0,12,6,0,12,0,0,12,0,1,12,6,5,7,4,1,1,12,6,0,1,4,7,1,12,6,0,4,
  1,8,1,12,6,0,4,1,8,0,6,0,0,6,0,1,6,5,7,4,0,1,2,9,0,7,4,1,12,6,5,7,4,0,1,12,6,5,7,4,0,1,7,5,6,
  0,1,8,1,7,5,6,0,1,8,12,1,6,5,7,4,1,8,1,6,5,7,4,1,8,1,6,0,1,4,7,9,1,6,5,7,4,1,8,1,6,5,7,4,1,
  8,12,2,6,0,2,0,0,5,7,1,5,7,4,0,1,8,1,5,7,4,0,1,8,12,0,6,2,1,6,5,7,4,1,0,1,6,5,7,4,1,0,1,6,5,
  7,4,0,1,1,6,2,0,1,4,7,1,6,2,0,4,1,8,1,6,2,0,4,1,8,12,2,6,0,5,7,1,5,7,4,0,1,8,1,5,7,4,0,1,8,
  12,0,6,3,1,6,5,7,4,1,0,1,6,5,7,4,1,0,1,6,5,7,4,0,1,1,6,3,0,1,4,7,1,6,3,0,4,1,8,1,6,3,0,4,1,
  8,12,0,5,7,1,5,7,4,0,1,8,1,5,7,4,0,1,8,6,12,2,13,0,6,12,1,6,5,7,4,1,0,1,6,5,7,4,1,0,1,6,5,7,4,
  0,1,1,6,12,0,1,4,7,1,6,5,7,4,1,8,1,6,5,7,4,1,8,1,6,5,7,4,1,0,1,6,5,7,4,1,0,1,6,5,7,4,1,0,1,
  6,5,7,4,0,1,2,12,1,6,5,7,4,1,8,1,6,5,7,4,1,8,2,13,1,6,12,9,7,4,1,1,6,5,7,4,1,0,1,6,5,7,4,1,0,
  1,6,5,7,4,0,1,0,6,12,1,6,5,7,4,1,8,1,6,5,7,4,1,8,1,6,5,7,4,1,8,1,6,5,7,4,1,8,2,12]
private theorem hc_14B_145 : checkStream 14 300 11 [[4,3,2,1],[8,4,0],[0],[0],[7,1,0],[7,6],[5],[9,4,5],[10,1],[7],[8]] [[8,7,5],[7,6,3,2],[8,7,4,1],[8,7,4,1],[6,3,2],[0],[8,7,4,1],[8,6,3,2,0,1],[9,6,3,2,0,7],[8],[]] s_14B_145 = some [] := by rfl
private lemma n_14B_145 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,4,0],[0],[0],[7,1,0],[7,6],[5],[9,4,5],[10,1],[7],[8]] [[8,7,5],[7,6,3,2],[8,7,4,1],[8,7,4,1],[6,3,2],[0],[8,7,4,1],[8,6,3,2,0,1],[9,6,3,2,0,7],[8],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_145

private lemma n_14B_146 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,4,0],[0],[0],[7,1,0],[7,6],[5],[9,4,5],[1],[7]] [[7,5],[7,6,3,2],[7,4,1],[7,4,1],[6,3,2],[0],[7,4,1],[8,6,3,2,0,1],[7],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,2,3,6,9]) rfl (
    StepProof.c4 1 4 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_143 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_144 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_145 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_147 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,4,0],[0],[0],[7,1,0],[7,6],[5],[4,5],[1]] [[5],[7,6,3,2],[4,1],[4,1],[6,3,2],[0],[4,1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 7) (by omega) (by decide) (cs := [0,2,3,6,8]) rfl (
    StepProof.c4 4 1 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.sub (fun hs' => n_14B_142 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 4 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_146 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_14B_148 : List Nat := [
  8,0,6,5,0,1,4,9,0,4,1,0,4,0,0,4,0,2,9,0,6,5,0,6,8,2,2,2,1,0,1,4,9,6,5,1,0,1,4,9,6,8,1,0,4,
  1,8,6,9,3,1,0,1,4,9,6,5,1,0,1,4,9,6,8,1,0,4,1,8,6,9,0,0,2,12,0,2,3,1,2,0,1,8,6,5,1,2,0,1,4,
  9,6,1,2,0,4,1,8,6,1,2,0,4,9,6,8,1,2,0,1,8,6,9,0,2,3,1,0,1,4,9,6,5,1,0,1,4,9,6,8,1,0,4,1,8,
  6,9,2,3,1,0,1,4,9,6,5,1,0,1,4,9,6,8,1,0,4,1,8,6,9,0,0,2,0,0,2,1,4,0,1,8,6,5,2,9,7,1,5,6,8,
  10,9,4,1,5,6,8,1,4,0,1,5,6,8,1,4,0,2,7,0,6,8,1,5,6,8,1,4,9,12,1,7,5,6,8,1,4,1,7,5,6,8,1,0,1,
  7,5,6,8,1,0,0,7,6,1,7,5,6,8,1,4,1,7,6,8,1,4,9,1,7,5,6,8,10,9,12,1,5,6,8,1,4,9,1,5,6,8,1,4,9,
  7,2,2,2,1,0,1,4,9,10,8,2,3,1,0,1,4,9,10,8,0,0,2,1,0,4,1,8,10,9,1,0,1,8,6,5,7,1,0,1,8,6,5,7,1,
  0,4,1,8,10,9,1,0,1,8,6,5,7,1,0,1,8,6,5,7,1,0,1,4,9,10,8,2,2,0,10,9,1,0,1,8,6,5,7,1,0,1,8,6,5,
  7,1,0,4,1,8,10,9,1,0,1,8,6,5,7,1,0,1,8,6,5,7,9,7,2,7,1,5,6,8,1,4,0,1,5,6,8,1,4,0,2,10,0,8,1,
  2,2,1,10,8,6,5,7,0,1,10,8,1,0,4,9,1,10,8,1,0,4,9,10,0,2,0,1,8,6,7,0,4,9,1,8,6,7,0,4,9,1,8,6,5,
  7,0,2,2,3,1,10,8,6,5,7,0,1,10,8,1,0,4,9,1,10,8,1,0,4,9,10,1,8,6,7,0,4,9,1,8,6,7,0,4,9,1,8,6,5,
  7,0,3,1,8,6,7,0,4,9,1,8,6,7,0,4,9,10,2,6,0,5,7,1,5,7,10,8,1,0,1,5,7,10,8,1,0,0,5,7,1,5,7,0,1,
  4,9,1,5,7,0,1,4,9,10,0,8,1,0,7,0,0,7,0,2,11,0,9,4,1,10,8,6,5,7,0,1,10,8,6,5,7,0,1,9,4,0,7,5,6,
  1,10,7,0,1,4,9,1,9,4,0,1,8,6,2,11,0,9,4,1,9,12,10,8,1,0,1,9,12,10,8,1,0,1,9,4,0,7,5,6,1,9,4,0,1,
  8,10,1,9,4,0,1,8,6,0,8,6,1,5,6,8,1,4,9,1,5,6,8,1,4,9,6,0,5,7,2,2,2,3,1,2,0,7,5,6,8,1,2,6,8,
  1,4,9,1,2,6,8,1,4,9,0,0,7,0,6,8,1,6,5,7,0,4,9,1,6,5,7,0,4,9,0,0,7,2,3,2,2,1,3,0,7,5,6,8,1,
  3,6,8,1,4,9,1,3,6,8,1,4,9,0,0,7,0,6,8,1,6,5,7,0,4,9,1,6,5,7,0,4,9,0,0,7,1,5,7,0,4,1,8,1,5,
  7,0,1,4,9,1,5,7,0,1,4,9,0,5,7,1,5,6,8,1,4,0,1,5,6,8,1,4,0,2,7,0,6,8,1,5,6,8,1,4,9,1,5,6,8,
  1,4,9,13,1,7,5,6,8,1,4,1,7,5,6,8,1,0,1,7,5,6,8,1,0,0,7,6,1,7,5,6,8,1,4,2,13,1,7,6,8,1,4,9,1,
  7,6,8,1,4,9,1,7,6,8,1,4,9,1,7,6,8,1,4,9,2,7,1,5,6,8,1,4,9,1,5,6,8,1,4,9,13,1,7,5,6,8,1,4,1,
  7,5,6,8,1,0,1,7,5,6,8,1,0,0,7,5,0,7,10,1,7,5,6,8,1,4,2,13,1,7,10,8,1,4,9,1,7,10,8,1,4,9,1,7,10,
  8,1,4,9,1,7,10,8,1,4,9,1,5,6,8,1,4,9,1,5,6,8,1,4,9,7]
private theorem hc_14B_148 : checkStream 14 300 10 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[8,5],[5],[6,1],[4]] [[8,5],[7,6,3,2],[8,4,1],[8,4,1],[8,7,6,3,2],[0],[4,1],[4,1],[3,2,0,4],[]] s_14B_148 = some [] := by rfl
private lemma n_14B_148 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[8,5],[5],[6,1],[4]] [[8,5],[7,6,3,2],[8,4,1],[8,4,1],[8,7,6,3,2],[0],[4,1],[4,1],[3,2,0,4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_148

private def s_14B_149 : List Nat := [
  8,0,1,4,9,0,4,1,0,4,0,0,4,0,1,4,0,1,8,7,5,2,9,0,7,8,2,2,2,1,0,1,4,9,7,5,1,0,1,4,9,7,8,1,0,
  4,1,8,7,9,3,1,0,1,4,9,7,5,1,0,1,4,9,7,8,1,0,4,1,8,7,9,0,0,2,12,0,2,3,1,2,0,1,8,7,5,1,2,0,1,
  4,9,7,1,2,0,4,1,8,7,1,2,0,4,9,7,8,1,2,0,1,8,7,9,0,2,3,1,0,1,4,9,7,5,1,0,1,4,9,7,8,1,0,4,1,
  8,7,9,2,3,1,0,1,4,9,7,5,1,0,1,4,9,7,8,1,0,4,1,8,7,9,0,0,2,0,0,2,2,9,6,1,5,7,8,10,9,4,1,5,7,
  8,1,4,0,1,5,7,8,1,4,0,2,6,0,7,8,1,5,7,8,1,4,9,12,1,6,5,7,8,1,4,1,6,5,7,8,1,0,1,6,5,7,8,1,0,
  0,6,7,1,6,5,7,8,1,4,1,6,7,8,1,4,9,1,6,5,7,8,10,9,12,1,5,7,8,1,4,9,1,5,7,8,1,4,9,6,2,2,2,1,0,
  1,4,9,10,8,2,3,1,0,1,4,9,10,8,0,0,2,1,0,4,1,8,10,9,1,0,1,8,7,5,6,1,0,1,8,7,5,6,1,0,4,1,8,10,9,
  1,0,1,8,7,5,6,1,0,1,8,7,5,6,1,0,1,4,9,10,8,2,2,0,10,9,1,0,1,8,7,5,6,1,0,1,8,7,5,6,1,0,4,1,8,
  10,9,1,0,1,8,7,5,6,1,0,1,8,7,5,6,9,6,2,6,1,5,7,8,1,4,0,1,5,7,8,1,4,0,2,10,0,8,1,2,2,1,10,8,7,
  5,6,0,1,10,8,1,0,4,9,1,10,8,1,0,4,9,10,0,2,0,1,8,7,6,0,4,9,1,8,7,6,0,4,9,1,8,7,5,6,0,2,2,3,1,
  10,8,7,5,6,0,1,10,8,1,0,4,9,1,10,8,1,0,4,9,10,1,8,7,6,0,4,9,1,8,7,6,0,4,9,1,8,7,5,6,0,3,1,8,7,
  6,0,4,9,1,8,7,6,0,4,9,10,2,7,0,5,6,1,5,6,10,8,1,0,1,5,6,10,8,1,0,0,5,6,1,5,6,0,1,4,9,1,5,6,0,
  1,4,9,10,0,8,1,0,6,0,0,6,0,2,11,0,9,4,1,10,8,7,5,6,0,1,10,8,7,5,6,0,1,9,4,0,6,5,7,1,10,6,0,1,4,
  9,1,9,4,0,1,8,7,2,11,0,9,4,1,9,12,10,8,1,0,1,9,12,10,8,1,0,1,9,4,0,6,5,7,1,9,4,0,1,8,10,1,9,4,0,
  1,8,7,0,8,7,1,5,7,8,1,4,9,1,5,7,8,1,4,9,7,0,5,6,2,2,2,3,1,2,0,6,5,7,8,1,2,7,8,1,4,9,1,2,7,
  8,1,4,9,0,0,6,0,7,8,1,7,5,6,0,4,9,1,7,5,6,0,4,9,0,0,6,2,3,2,2,1,3,0,6,5,7,8,1,3,7,8,1,4,9,
  1,3,7,8,1,4,9,0,0,6,0,7,8,1,7,5,6,0,4,9,1,7,5,6,0,4,9,0,0,6,1,5,6,0,4,1,8,1,5,6,0,1,4,9,1,
  5,6,0,1,4,9,0,5,6,1,5,7,8,1,4,0,1,5,7,8,1,4,0,2,6,0,7,8,1,5,7,8,1,4,9,1,5,7,8,1,4,9,13,1,6,
  5,7,8,1,4,1,6,5,7,8,1,0,1,6,5,7,8,1,0,0,6,7,1,6,5,7,8,1,4,2,13,1,6,7,8,1,4,9,1,6,7,8,1,4,9,
  1,6,7,8,1,4,9,1,6,7,8,1,4,9,2,6,1,5,7,8,1,4,9,1,5,7,8,1,4,9,13,1,6,5,7,8,1,4,1,6,5,7,8,1,0,
  1,6,5,7,8,1,0,0,6,5,0,6,10,1,6,5,7,8,1,4,2,13,1,6,10,8,1,4,9,1,6,10,8,1,4,9,1,6,10,8,1,4,9,1,6,
  10,8,1,4,9,1,5,7,8,1,4,9,1,5,7,8,1,4,9,6]
private theorem hc_14B_149 : checkStream 14 300 10 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[8,5],[7,1],[4]] [[8,5],[7,6,3,2],[8,4,1],[8,4,1],[8,7,6,3,2],[0],[8,4,1],[4,1],[6,3,2,0,4],[]] s_14B_149 = some [] := by rfl
private lemma n_14B_149 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[8,5],[7,1],[4]] [[8,5],[7,6,3,2],[8,4,1],[8,4,1],[8,7,6,3,2],[0],[8,4,1],[4,1],[6,3,2,0,4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_149

private def s_14B_150 : List Nat := [
  7,2,9,0,4,0,1,6,5,7,0,1,8,1,6,5,7,0,1,8,7,1,5,6,9,4,1,0,1,5,6,9,4,1,0,2,12,0,9,4,2,2,1,12,9,
  6,5,7,0,1,12,9,4,0,1,8,1,12,9,4,0,1,8,12,0,2,0,1,9,6,5,7,0,1,1,9,6,7,0,1,8,1,9,6,7,0,1,8,1,9,
  6,5,7,0,2,2,3,1,12,9,6,5,7,0,1,12,9,4,0,1,8,1,12,9,4,0,1,8,12,1,9,6,5,7,0,1,1,9,6,7,0,1,8,1,9,
  6,7,0,1,8,1,9,6,5,7,0,3,1,9,6,5,7,0,1,1,9,6,7,0,1,8,1,9,6,7,0,1,8,12,1,5,6,9,4,1,8,1,5,6,9,
  4,1,8,2,6,0,5,7,1,5,7,12,9,4,0,1,5,7,12,9,4,0,1,5,7,0,4,1,8,1,5,7,0,4,1,8,0,5,7,12,0,9,4,0,7,
  0,0,7,0,1,7,5,6,9,4,1,2,10,0,8,1,1,12,9,6,5,7,0,1,12,9,6,5,7,0,1,12,7,0,4,1,8,1,8,1,0,4,9,6,2,
  10,0,8,1,1,8,11,12,9,4,0,1,8,11,12,9,4,0,1,8,1,0,4,9,12,1,8,1,0,4,9,6,0,9,6,6,0,5,7,2,2,2,3,1,2,
  6,9,4,1,8,1,2,6,9,4,1,8,1,2,0,7,5,6,9,0,0,7,1,6,5,7,0,1,8,1,6,5,7,0,1,8,0,6,9,0,0,7,2,3,2,
  2,1,3,6,9,4,1,8,1,3,6,9,4,1,8,1,3,0,7,5,6,9,0,0,7,1,6,5,7,0,1,8,1,6,5,7,0,1,8,0,6,9,0,0,7,
  1,5,7,0,4,1,8,1,5,7,0,4,1,8,1,5,7,0,1,4,9,0,5,7,1,5,6,9,4,1,0,1,5,6,9,4,1,0,2,7,0,5,6,1,5,
  6,9,4,1,8,1,5,6,9,4,1,8,12,1,7,5,6,9,4,1,1,7,5,6,9,4,0,1,7,5,6,9,4,0,1,7,5,6,9,4,1,0,7,6,1,
  7,6,9,4,1,8,1,7,6,9,4,1,8,12,0,5,6,1,5,6,9,4,1,8,1,5,6,9,4,1,8,7,2,2,2,2,3,1,2,6,9,4,1,8,1,
  2,6,9,4,1,8,1,0,4,9,6,5,7,1,0,4,9,6,5,7,2,6,0,9,4,1,9,4,1,8,10,2,1,9,4,1,0,3,2,1,9,4,0,2,10,
  8,0,5,7,0,5,7,2,6,0,9,4,1,9,4,1,8,11,2,1,9,4,0,2,11,8,1,9,4,1,0,3,2,0,5,7,0,5,7,1,0,4,9,6,5,
  7,1,0,4,9,6,5,7,2,2,1,6,9,4,0,1,8,1,6,9,4,0,1,8,1,0,4,9,6,5,7,1,0,4,9,6,5,7,2,2,0,10,8,1,0,
  4,9,6,5,7,1,0,4,9,6,5,7,2,2,1,0,4,9,6,5,7,1,0,4,9,6,5,7,1,0,4,9,6,5,7,1,0,4,9,6,5,7]
private theorem hc_14B_150 : checkStream 14 300 12 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[9,5],[5],[11,10,1],[6,4],[8],[8]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[8,4,1],[8,4,1],[9,7,6,3,2,0,4],[3,2,0,8],[],[]] s_14B_150 = some [] := by rfl
private lemma n_14B_150 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[9,5],[5],[11,10,1],[6,4],[8],[8]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[8,4,1],[8,4,1],[9,7,6,3,2,0,4],[3,2,0,8],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_150

private def s_14B_151 : List Nat := [
  6,2,9,1,7,5,6,0,1,8,1,7,5,6,0,1,8,6,1,5,7,9,4,1,0,1,5,7,9,4,1,0,2,12,0,9,4,2,2,1,12,9,7,5,6,
  0,1,12,9,4,0,1,8,1,12,9,4,0,1,8,12,0,2,0,1,9,7,5,6,0,1,1,9,7,6,0,1,8,1,9,7,6,0,1,8,1,9,7,5,6,
  0,2,2,3,1,12,9,7,5,6,0,1,12,9,4,0,1,8,1,12,9,4,0,1,8,12,1,9,7,5,6,0,1,1,9,7,6,0,1,8,1,9,7,6,0,
  1,8,1,9,7,5,6,0,3,1,9,7,5,6,0,1,1,9,7,6,0,1,8,1,9,7,6,0,1,8,12,1,5,7,9,4,1,8,1,5,7,9,4,1,8,
  2,7,0,5,6,1,5,6,12,9,4,0,1,5,6,12,9,4,0,1,5,6,0,4,1,8,1,5,6,0,4,1,8,0,5,6,12,0,9,4,0,6,0,0,6,
  0,1,6,5,7,9,4,1,2,10,0,8,1,1,12,9,7,5,6,0,1,12,9,7,5,6,0,1,12,6,0,4,1,8,1,8,1,0,4,9,7,2,10,0,8,
  1,1,8,11,12,9,4,0,1,8,11,12,9,4,0,1,8,1,0,4,9,12,1,8,1,0,4,9,7,0,9,7,7,0,5,6,2,2,2,3,1,2,7,9,4,
  1,8,1,2,7,9,4,1,8,1,2,0,6,5,7,9,0,0,6,1,7,5,6,0,1,8,1,7,5,6,0,1,8,0,7,9,0,0,6,2,3,2,2,1,3,
  7,9,4,1,8,1,3,7,9,4,1,8,1,3,0,6,5,7,9,0,0,6,1,7,5,6,0,1,8,1,7,5,6,0,1,8,0,7,9,0,0,6,1,5,6,
  0,4,1,8,1,5,6,0,4,1,8,1,5,6,0,1,4,9,0,5,6,1,5,7,9,4,1,0,1,5,7,9,4,1,0,2,6,1,5,7,9,4,1,8,1,
  5,7,9,4,1,8,12,1,6,5,7,9,4,1,1,6,5,7,9,4,0,1,6,5,7,9,4,0,1,6,5,7,9,4,1,0,6,7,1,6,7,9,4,1,8,
  1,6,7,9,4,1,8,12,1,5,7,9,4,1,8,1,5,7,9,4,1,8,6,2,2,2,2,3,1,2,7,9,4,1,8,1,2,7,9,4,1,8,1,0,4,
  9,7,5,6,1,0,4,9,7,5,6,2,7,0,9,4,1,9,4,1,8,10,2,1,9,4,1,0,3,2,1,9,4,0,2,10,8,0,5,6,0,5,6,2,7,
  0,9,4,1,9,4,1,8,11,2,1,9,4,0,2,11,8,1,9,4,1,0,3,2,0,5,6,0,5,6,1,0,4,9,7,5,6,1,0,4,9,7,5,6,2,
  2,1,7,9,4,0,1,8,1,7,9,4,0,1,8,1,0,4,9,7,5,6,1,0,4,9,7,5,6,2,2,0,10,8,1,0,4,9,7,5,6,1,0,4,9,
  7,5,6,2,2,1,0,4,9,7,5,6,1,0,4,9,7,5,6,1,0,4,9,7,5,6,1,0,4,9,7,5,6]
private theorem hc_14B_151 : checkStream 14 300 12 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[9,5],[11,10,1],[7,4],[8],[8]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[8,4,1],[9,7,6,3,2,0,4],[6,3,2,0,8],[],[]] s_14B_151 = some [] := by rfl
private lemma n_14B_151 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[9,5],[11,10,1],[7,4],[8],[8]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[8,4,1],[9,7,6,3,2,0,4],[6,3,2,0,8],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_151

private def s_14B_152 : List Nat := [
  2,2,6,0,2,3,0,2,0,2,7,0,6,2,0,6,2,1,5,6,2,0,1,8,1,5,6,2,0,1,8,1,5,6,2,0,4,9,3,2,11,0,8,1,1,
  8,1,4,0,2,3,1,8,1,0,3,10,9,1,8,1,0,2,6,7,1,0,1,4,9,10,8,1,0,4,1,8,10,9,2,13,0,3,2,1,3,0,1,4,9,
  10,1,3,0,4,1,8,10,1,3,2,0,1,4,9,1,3,0,4,9,10,8,1,3,0,1,8,10,9,1,2,3,0,1,4,9,1,2,0,4,9,10,8,1,2,
  0,1,8,10,9,13,0,6,2,0,6,2,0,6,5,1,6,2,0,4,9,10,1,6,2,0,1,8,10,1,6,2,0,1,4,9,1,6,2,0,4,1,8,1,6,
  2,0,1,4,9,2,7,0,2,3,0,2,0,2,6,0,7,2,0,7,2,1,5,7,2,0,1,8,1,5,7,2,0,1,8,1,5,7,2,0,4,9,3,2,11,
  0,8,1,1,8,1,4,0,2,3,1,8,1,0,3,10,9,1,8,1,0,2,7,6,1,0,1,4,9,10,8,1,0,4,1,8,10,9,2,13,0,3,2,1,3,
  0,1,4,9,10,1,3,0,4,1,8,10,1,3,2,0,1,4,9,1,3,0,4,9,10,8,1,3,0,1,8,10,9,1,2,3,0,1,4,9,1,2,0,4,9,
  10,8,1,2,0,1,8,10,9,13,0,7,2,0,7,2,0,7,5,1,7,2,0,4,9,10,1,7,2,0,1,8,10,1,7,2,0,1,4,9,1,7,2,0,4,
  1,8,1,7,2,0,1,4,9,2,3,2,11,0,8,1,1,8,1,4,0,2,3,1,8,1,0,3,6,5,1,8,1,4,0,3,2,1,8,1,0,2,10,9,11,
  2,11,0,8,1,1,8,1,0,3,7,5,1,8,1,4,0,2,3,1,8,1,4,0,3,2,1,8,1,0,2,10,9,11,0,0,2,1,0,1,4,9,10,8,1,
  0,4,1,8,10,9,11,0,8,1,2,11,0,6,5,1,8,1,4,0,3,2,1,8,1,0,2,10,9,1,8,1,4,0,2,3,2,11,1,8,1,4,0,3,2,
  1,8,1,0,2,10,9,1,8,1,4,0,2,3,1,8,1,4,0,3,2,1,8,1,0,2,10,9,1,8,1,4,0,2,3,1,0,1,4,9,10,8,1,0,4,
  1,8,10,9,13,0,2,3,0,2,0,2,13,0,6,5,1,2,0,1,4,9,10,1,2,0,4,1,8,10,1,2,3,0,1,4,9,1,2,0,4,9,10,8,1,
  2,0,1,8,10,9,2,13,1,2,0,1,4,9,10,1,2,0,4,1,8,10,1,2,3,0,1,4,9,1,2,0,4,9,10,8,1,2,0,1,8,10,9,1,2,
  0,1,4,9,10,1,2,0,4,1,8,10,1,2,3,0,1,4,9,1,2,0,4,9,10,8,1,2,0,1,8,10,9]
private theorem hc_14B_152 : checkStream 14 300 13 [[4,3,2,1],[8,4,0],[3,0],[2,0],[9,1,0],[7,6],[5],[5],[11,10,1],[12,10,4],[9,8],[8],[9]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[11,7,6,3,2,0,8],[],[9],[]] s_14B_152 = some [] := by rfl
private lemma n_14B_152 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,4,0],[3,0],[2,0],[9,1,0],[7,6],[5],[5],[11,10,1],[12,10,4],[9,8],[8],[9]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[11,7,6,3,2,0,8],[],[9],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_152

private def s_14B_153 : List Nat := [
  2,0,6,5,2,3,0,0,2,2,3,0,0,2,1,0,1,4,9,10,8,1,0,4,1,8,10,9,6,2,11,0,8,1,1,8,1,0,2,6,5,1,8,1,4,
  0,6,2,1,8,1,0,2,10,9,1,8,10,2,6,0,3,1,2,10,8,1,0,3,1,5,7,3,0,1,8,1,2,0,4,9,10,8,1,2,0,1,8,10,9,
  1,2,10,8,1,0,3,0,0,2,1,0,1,4,9,10,8,1,0,4,1,8,10,9,3,1,0,1,4,9,10,8,1,0,4,1,8,10,9,3,0,0,2,2,3,
  2,6,1,5,7,3,10,8,1,1,2,0,1,8,10,3,1,5,7,3,0,1,8,1,2,0,4,9,10,8,1,2,0,1,8,10,9,2,13,0,6,2,0,6,5,
  1,2,0,1,4,9,10,1,2,0,4,1,8,10,1,6,2,0,1,4,9,1,2,0,4,9,10,8,1,2,0,1,8,10,9,1,0,1,4,9,10,8,1,0,4,
  1,8,10,9,0,0,2,2,3,0,10,8,0,10,9,0,0,2,1,0,1,4,9,10,8,1,0,4,1,8,10,9,0,0,2]
private theorem hc_14B_153 : checkStream 14 300 13 [[4,3,2,1],[8,4,0],[6,0],[0],[9,1,0],[7,6],[2,5],[5],[11,10,1],[12,10,4],[9,8],[8],[9]] [[9,8,5],[7,6,3,2],[3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[11,7,6,3,2,0,8],[],[9],[]] s_14B_153 = some [] := by rfl
private lemma n_14B_153 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,4,0],[6,0],[0],[9,1,0],[7,6],[2,5],[5],[11,10,1],[12,10,4],[9,8],[8],[9]] [[9,8,5],[7,6,3,2],[3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[11,7,6,3,2,0,8],[],[9],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_153

private def s_14B_154 : List Nat := [
  2,2,3,2,3,0,0,2,0,0,2,1,0,1,4,9,10,8,1,0,4,1,8,10,9,6,1,5,7,2,10,8,1,1,3,0,1,8,10,2,1,5,7,2,0,
  1,8,1,3,0,4,9,10,8,1,3,0,1,8,10,9,2,13,0,6,3,0,6,5,1,3,0,1,4,9,10,1,3,0,4,1,8,10,1,6,3,0,1,4,9,
  1,3,0,4,9,10,8,1,3,0,1,8,10,9,0,0,2,0,0,2,1,0,1,4,9,10,8,1,0,4,1,8,10,9,3,1,0,1,4,9,10,8,1,0,4,
  1,8,10,9,3,2,3,0,0,2,2,6,2,11,0,8,1,1,8,1,0,3,6,5,1,8,1,4,0,6,3,1,8,1,0,3,10,9,1,8,10,3,6,0,2,
  1,3,10,8,1,0,2,1,5,7,2,0,1,8,1,3,0,4,9,10,8,1,3,0,1,8,10,9,1,3,10,8,1,0,2,1,0,1,4,9,10,8,1,0,4,
  1,8,10,9,0,0,2,0,0,2,2,3,0,10,8,0,10,9,0,0,2,1,0,1,4,9,10,8,1,0,4,1,8,10,9,0,0,2]
private theorem hc_14B_154 : checkStream 14 300 13 [[4,3,2,1],[8,4,0],[7,0],[0],[9,1,0],[7,6],[5],[2,5],[11,10,1],[12,10,4],[9,8],[8],[9]] [[9,8,5],[7,6,3,2],[6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[11,7,6,3,2,0,8],[],[9],[]] s_14B_154 = some [] := by rfl
private lemma n_14B_154 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,4,0],[7,0],[0],[9,1,0],[7,6],[5],[2,5],[11,10,1],[12,10,4],[9,8],[8],[9]] [[9,8,5],[7,6,3,2],[6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[11,7,6,3,2,0,8],[],[9],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_154

private def s_14B_155 : List Nat := [
  2,0,10,8,0,10,9,3,2,3,0,6,5,0,0,2,1,0,1,4,9,10,8,1,0,4,1,8,10,9,0,0,2,2,3,0,0,2,1,0,1,4,9,10,8,
  1,0,4,1,8,10,9,0,0,2,0,0,2,1,0,1,4,9,10,8,1,0,4,1,8,10,9,0,0,2]
private theorem hc_14B_155 : checkStream 14 300 13 [[4,3,2,1],[8,4,0],[10,0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[12,10,4],[2,9,8],[8],[9]] [[9,8,5],[7,6,3,2],[7,6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[2,9,8,4,1],[9,7,6,3,2,0,4],[11,7,6,3,2,0,8],[],[9],[]] s_14B_155 = some [] := by rfl
private lemma n_14B_155 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,4,0],[10,0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[12,10,4],[2,9,8],[8],[9]] [[9,8,5],[7,6,3,2],[7,6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[2,9,8,4,1],[9,7,6,3,2,0,4],[11,7,6,3,2,0,8],[],[9],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_155

private def s_14B_156 : List Nat := [
  2]
private theorem hc_14B_156 : checkStream 14 300 14 [[4,3,2,1],[8,4,0],[13,0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[12,10,4],[9,8],[8],[9],[2]] [[9,8,5],[7,6,3,2],[12,11,10,7,6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[2,9,8,4,1],[9,7,6,3,2,0,4],[11,7,6,3,2,0,8],[2],[2,9],[2],[]] s_14B_156 = some [] := by rfl
private lemma n_14B_156 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,4,0],[13,0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[12,10,4],[9,8],[8],[9],[2]] [[9,8,5],[7,6,3,2],[12,11,10,7,6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[2,9,8,4,1],[9,7,6,3,2,0,4],[11,7,6,3,2,0,8],[2],[2,9],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_156

private lemma n_14B_157 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[12,10,4],[9,8],[8],[9]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[11,7,6,3,2,0,8],[],[9],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,6,7,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_14B_152 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_153 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_154 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_155 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c8 0 1 4 9 10 8 rfl (
    StepProof.c8 0 4 1 8 10 9 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_156 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_158 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[10,4],[9,8],[8]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[7,6,3,2,0,8],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 9) (by omega) (by decide) (cs := [11]) rfl (
    StepProof.c4 10 8 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_157 hcard hdegr hdeg3 hno44 hr3 hno hs')
    ))

private def s_14B_159 : List Nat := [
  2,2,6,0,2,3,0,2,0,2,7,0,6,2,0,6,2,1,5,6,2,0,1,8,1,5,6,2,0,1,8,1,5,6,2,0,4,9,3,1,0,1,4,9,11,
  8,2,10,0,8,1,1,8,1,4,0,2,3,1,8,1,0,3,11,9,1,8,1,0,2,6,7,1,0,4,1,8,11,9,2,13,0,3,2,1,3,0,1,4,9,
  11,1,3,0,4,1,8,11,1,3,0,4,9,11,8,1,3,2,0,1,4,9,1,3,0,1,8,11,9,1,2,0,4,9,11,8,1,2,3,0,1,4,9,1,2,
  0,1,8,11,9,13,0,6,2,0,6,2,0,6,5,1,6,2,0,4,9,11,1,6,2,0,1,8,11,1,6,2,0,4,1,8,1,6,2,0,1,4,9,1,6,
  2,0,1,4,9,2,7,0,2,3,0,2,0,2,6,0,7,2,0,7,2,1,5,7,2,0,1,8,1,5,7,2,0,1,8,1,5,7,2,0,4,9,3,1,0,
  1,4,9,11,8,2,10,0,8,1,1,8,1,4,0,2,3,1,8,1,0,3,11,9,1,8,1,0,2,7,6,1,0,4,1,8,11,9,2,13,0,3,2,1,3,
  0,1,4,9,11,1,3,0,4,1,8,11,1,3,0,4,9,11,8,1,3,2,0,1,4,9,1,3,0,1,8,11,9,1,2,0,4,9,11,8,1,2,3,0,1,
  4,9,1,2,0,1,8,11,9,13,0,7,2,0,7,2,0,7,5,1,7,2,0,4,9,11,1,7,2,0,1,8,11,1,7,2,0,4,1,8,1,7,2,0,1,
  4,9,1,7,2,0,1,4,9,1,0,1,4,9,11,8,2,3,2,10,0,8,1,1,8,1,4,0,2,3,1,8,1,0,3,6,5,1,8,1,4,0,3,2,1,
  8,1,0,2,11,9,10,2,10,0,8,1,1,8,1,0,3,7,5,1,8,1,4,0,2,3,1,8,1,4,0,3,2,1,8,1,0,2,11,9,10,1,0,1,4,
  9,11,8,0,0,2,1,0,4,1,8,11,9,10,0,8,1,2,10,0,6,5,1,8,1,4,0,3,2,1,8,1,0,2,11,9,1,8,1,4,0,2,3,2,10,
  1,8,1,4,0,3,2,1,8,1,0,2,11,9,1,8,1,4,0,2,3,1,8,1,4,0,3,2,1,8,1,0,2,11,9,1,8,1,4,0,2,3,1,0,4,
  1,8,11,9,13,0,2,3,0,2,0,2,13,0,6,5,1,2,0,1,4,9,11,1,2,0,4,1,8,11,1,2,0,4,9,11,8,1,2,3,0,1,4,9,1,
  2,0,1,8,11,9,2,13,1,2,0,1,4,9,11,1,2,0,4,1,8,11,1,2,0,4,9,11,8,1,2,3,0,1,4,9,1,2,0,1,8,11,9,1,2,
  0,1,4,9,11,1,2,0,4,1,8,11,1,2,0,4,9,11,8,1,2,3,0,1,4,9,1,2,0,1,8,11,9]
private theorem hc_14B_159 : checkStream 14 300 13 [[4,3,2,1],[8,4,0],[3,0],[2,0],[9,1,0],[7,6],[5],[5],[11,10,1],[12,11,4],[8],[9,8],[9]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[10,7,6,3,2,0,8],[9],[],[]] s_14B_159 = some [] := by rfl
private lemma n_14B_159 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,4,0],[3,0],[2,0],[9,1,0],[7,6],[5],[5],[11,10,1],[12,11,4],[8],[9,8],[9]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[10,7,6,3,2,0,8],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_159

private def s_14B_160 : List Nat := [
  2,0,6,5,1,0,1,4,9,11,8,2,3,0,0,2,2,3,1,0,1,4,9,11,8,0,0,2,1,0,4,1,8,11,9,6,2,10,0,8,1,1,8,1,0,
  2,6,5,1,8,1,4,0,6,2,1,8,1,0,2,11,9,1,8,11,2,6,0,3,1,2,11,8,1,0,3,1,2,0,4,9,11,8,1,5,7,3,0,1,8,
  1,2,0,1,8,11,9,1,2,11,8,1,0,3,1,0,1,4,9,11,8,0,0,2,1,0,4,1,8,11,9,3,1,0,4,1,8,11,9,3,0,0,2,2,3,
  1,0,1,4,9,11,8,2,6,1,5,7,3,11,8,1,1,2,0,1,8,11,3,1,2,0,4,9,11,8,1,5,7,3,0,1,8,1,2,0,1,8,11,9,2,
  13,0,6,2,0,6,5,1,2,0,1,4,9,11,1,2,0,4,1,8,11,1,2,0,4,9,11,8,1,6,2,0,1,4,9,1,2,0,1,8,11,9,1,0,4,
  1,8,11,9,0,0,2,1,0,1,4,9,11,8,2,3,0,11,9,0,0,2,1,0,4,1,8,11,9,0,0,2]
private theorem hc_14B_160 : checkStream 14 300 13 [[4,3,2,1],[8,4,0],[6,0],[0],[9,1,0],[7,6],[2,5],[5],[11,10,1],[12,11,4],[8],[9,8],[9]] [[9,8,5],[7,6,3,2],[3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[10,7,6,3,2,0,8],[9],[],[]] s_14B_160 = some [] := by rfl
private lemma n_14B_160 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,4,0],[6,0],[0],[9,1,0],[7,6],[2,5],[5],[11,10,1],[12,11,4],[8],[9,8],[9]] [[9,8,5],[7,6,3,2],[3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[10,7,6,3,2,0,8],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_160

private def s_14B_161 : List Nat := [
  2,1,0,1,4,9,11,8,2,3,2,3,0,0,2,1,0,1,4,9,11,8,0,0,2,1,0,4,1,8,11,9,6,1,5,7,2,11,8,1,1,3,0,1,8,
  11,2,1,3,0,4,9,11,8,1,5,7,2,0,1,8,1,3,0,1,8,11,9,2,13,0,6,3,0,6,5,1,3,0,1,4,9,11,1,3,0,4,1,8,11,
  1,3,0,4,9,11,8,1,6,3,0,1,4,9,1,3,0,1,8,11,9,0,0,2,1,0,1,4,9,11,8,0,0,2,1,0,4,1,8,11,9,3,1,0,4,
  1,8,11,9,3,2,3,0,0,2,1,0,1,4,9,11,8,2,6,2,10,0,8,1,1,8,1,0,3,6,5,1,8,1,4,0,6,3,1,8,1,0,3,11,9,
  1,8,11,3,6,0,2,1,3,11,8,1,0,2,1,3,0,4,9,11,8,1,5,7,2,0,1,8,1,3,0,1,8,11,9,1,3,11,8,1,0,2,1,0,4,
  1,8,11,9,0,0,2,0,0,2,1,0,1,4,9,11,8,2,3,0,11,9,0,0,2,1,0,4,1,8,11,9,0,0,2]
private theorem hc_14B_161 : checkStream 14 300 13 [[4,3,2,1],[8,4,0],[7,0],[0],[9,1,0],[7,6],[5],[2,5],[11,10,1],[12,11,4],[8],[9,8],[9]] [[9,8,5],[7,6,3,2],[6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[10,7,6,3,2,0,8],[9],[],[]] s_14B_161 = some [] := by rfl
private lemma n_14B_161 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,4,0],[7,0],[0],[9,1,0],[7,6],[5],[2,5],[11,10,1],[12,11,4],[8],[9,8],[9]] [[9,8,5],[7,6,3,2],[6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[10,7,6,3,2,0,8],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_161

private def s_14B_162 : List Nat := [
  2,0,11,9,3,2,3,0,6,5,1,0,1,4,9,11,8,0,0,2,1,0,4,1,8,11,9,0,0,2,2,3,1,0,1,4,9,11,8,0,0,2,1,0,4,
  1,8,11,9,0,0,2,1,0,1,4,9,11,8,0,0,2,1,0,4,1,8,11,9,0,0,2]
private theorem hc_14B_162 : checkStream 14 300 13 [[4,3,2,1],[8,4,0],[11,0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[12,11,4],[8],[2,9,8],[9]] [[9,8,5],[7,6,3,2],[10,7,6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[2,9,8,4,1],[9,7,6,3,2,0,4],[10,7,6,3,2,0,8],[2,9],[],[]] s_14B_162 = some [] := by rfl
private lemma n_14B_162 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,4,0],[11,0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[12,11,4],[8],[2,9,8],[9]] [[9,8,5],[7,6,3,2],[10,7,6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[2,9,8,4,1],[9,7,6,3,2,0,4],[10,7,6,3,2,0,8],[2,9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_162

private def s_14B_163 : List Nat := [
  2]
private theorem hc_14B_163 : checkStream 14 300 14 [[4,3,2,1],[8,4,0],[13,0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[12,11,4],[8],[9,8],[9],[2]] [[9,8,5],[7,6,3,2],[12,11,10,7,6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[2,9,8,4,1],[9,7,6,3,2,0,4],[10,7,6,3,2,0,8],[2,9],[2],[2],[]] s_14B_163 = some [] := by rfl
private lemma n_14B_163 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,4,0],[13,0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[12,11,4],[8],[9,8],[9],[2]] [[9,8,5],[7,6,3,2],[12,11,10,7,6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[2,9,8,4,1],[9,7,6,3,2,0,4],[10,7,6,3,2,0,8],[2,9],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_163

private lemma n_14B_164 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[12,11,4],[8],[9,8],[9]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[10,7,6,3,2,0,8],[9],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,6,7,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_14B_159 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_160 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_161 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c8 0 1 4 9 11 8 rfl (
    StepProof.sub (fun hs' => n_14B_162 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c8 0 4 1 8 11 9 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_163 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_165 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[11,4],[8],[9,8]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[10,7,6,3,2,0,8],[9],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 9) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14B_164 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private def s_14B_166 : List Nat := [
  2,2,6,0,2,3,0,2,0,2,7,0,6,2,0,6,2,1,5,6,2,0,1,8,1,5,6,2,0,1,8,1,5,6,2,0,4,9,1,5,6,2,0,4,9,
  1,2,3,0,4,1,8,1,2,3,0,4,1,8,1,2,3,0,1,4,9,1,2,3,0,1,4,9,2,7,0,2,3,0,2,0,2,6,0,7,2,0,7,2,1,
  5,7,2,0,1,8,1,5,7,2,0,1,8,1,5,7,2,0,4,9,1,5,7,2,0,4,9,1,2,3,0,4,1,8,1,2,3,0,4,1,8,1,2,3,0,
  1,4,9,1,2,3,0,1,4,9,2,10,0,2,3,0,2,0,2,3,0,2,10,1,0,1,8,10,6,5,2,11,0,3,2,0,8,10,1,3,0,2,10,6,5,
  0,3,2,1,3,2,0,1,4,9,1,3,2,0,1,4,9,1,2,10,8,1,4,9,1,2,10,8,1,4,9,2,3,1,0,1,8,10,7,5,0,2,10,2,11,
  0,3,2,1,3,0,2,10,7,5,0,8,10,0,3,2,1,3,2,0,1,4,9,1,3,2,0,1,4,9,1,2,10,8,1,4,9,1,2,10,8,1,4,9,1,
  2,3,0,4,1,8,1,2,3,0,1,4,9,1,2,3,0,1,4,9,2,11,0,2,3,0,2,0,2,3,0,2,11,1,0,1,8,11,6,5,2,10,0,3,2,
  0,8,11,1,3,0,2,11,6,5,0,3,2,1,3,2,0,1,4,9,1,3,2,0,1,4,9,1,2,11,8,1,4,9,1,2,11,8,1,4,9,2,3,1,0,
  1,8,11,7,5,0,2,11,2,10,0,3,2,1,3,0,2,11,7,5,0,8,11,0,3,2,1,3,2,0,1,4,9,1,3,2,0,1,4,9,1,2,11,8,1,
  4,9,1,2,11,8,1,4,9,1,2,3,0,4,1,8,1,2,3,0,1,4,9,1,2,3,0,1,4,9,2,3,2,13,0,9,4,1,9,4,1,0,2,3,1,
  9,4,0,3,6,5,1,9,12,2,0,4,1,1,9,12,2,0,1,8,1,9,12,2,0,1,8,1,9,4,1,0,3,2,2,13,0,9,4,1,9,4,0,3,7,
  5,1,9,4,1,0,2,3,1,9,12,2,0,4,1,1,9,12,2,0,1,8,1,9,12,2,0,1,8,1,9,4,1,0,3,2,1,2,12,9,4,1,8,1,2,
  12,9,4,1,8,0,0,2,2,12,0,2,3,2,13,0,3,2,0,9,12,1,3,0,2,12,6,5,1,3,2,12,9,4,1,1,3,2,0,4,1,8,1,3,2,
  0,4,1,8,0,3,2,2,13,0,3,2,1,3,0,2,12,7,5,0,9,12,1,3,2,12,9,4,1,1,3,2,0,4,1,8,1,3,2,0,4,1,8,0,3,
  2,1,2,3,13,9,4,1,1,2,3,0,4,1,8,1,2,3,0,4,1,8,0,2,3,2,3,2,12,0,9,4,1,9,4,1,0,2,3,1,9,4,0,3,6,
  5,1,9,13,2,0,4,1,1,9,13,2,0,1,8,1,9,13,2,0,1,8,1,9,4,1,0,3,2,2,12,0,9,4,1,9,4,0,3,7,5,1,9,4,1,
  0,2,3,1,9,13,2,0,4,1,1,9,13,2,0,1,8,1,9,13,2,0,1,8,1,9,4,1,0,3,2,1,2,13,9,4,1,8,1,2,13,9,4,1,8,
  2,12,0,3,2,2,13,0,2,3,0,9,12,1,2,0,3,12,6,5,1,2,3,12,9,4,1,1,2,3,0,4,1,8,1,2,3,0,4,1,8,0,2,3,2,
  13,0,2,3,1,2,0,3,12,7,5,0,9,12,1,2,3,12,9,4,1,1,2,3,0,4,1,8,1,2,3,0,4,1,8,0,2,3,1,3,2,13,9,4,1,
  1,3,2,0,4,1,8,1,3,2,0,4,1,8,0,3,2,0,0,2]
private theorem hc_14B_166 : checkStream 14 300 14 [[4,3,2,1],[8,4,0],[3,0],[2,0],[9,1,0],[7,6],[5],[5],[11,10,1],[13,12,4],[8],[8],[9],[9]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[11,10,7,6,3,2,0,8],[9],[9],[],[]] s_14B_166 = some [] := by rfl
private lemma n_14B_166 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,4,0],[3,0],[2,0],[9,1,0],[7,6],[5],[5],[11,10,1],[13,12,4],[8],[8],[9],[9]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[11,10,7,6,3,2,0,8],[9],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_166

private def s_14B_167 : List Nat := [
  7,2,2,0,6,5,1,6,5,7,0,1,8,1,6,5,7,0,1,8,1,6,5,7,0,4,9,1,6,5,7,0,4,9,0,5,6,2,7,2,2,1,6,7,3,
  0,1,8,1,6,7,3,0,1,8,1,6,7,3,0,4,9,1,6,7,3,0,4,9,1,5,6,2,0,1,8,1,5,6,2,0,1,8,1,5,6,2,0,4,9,
  1,5,6,2,0,4,9,2,7,1,5,6,2,0,1,8,1,5,6,2,0,1,8,1,5,6,2,0,4,9,1,5,6,2,0,4,9,1,5,6,2,0,1,8,1,
  5,6,2,0,1,8,1,5,6,2,0,4,9,1,5,6,2,0,4,9]
private theorem hc_14B_167 : checkStream 14 300 14 [[4,3,2,1],[8,4,0],[6,0],[0],[9,1,0],[7,6],[2,5],[5],[11,10,1],[13,12,4],[8],[8],[9],[9]] [[9,8,5],[7,6,3,2],[3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[11,10,7,6,3,2,0,8],[9],[9],[],[]] s_14B_167 = some [] := by rfl
private lemma n_14B_167 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,4,0],[6,0],[0],[9,1,0],[7,6],[2,5],[5],[11,10,1],[13,12,4],[8],[8],[9],[9]] [[9,8,5],[7,6,3,2],[3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[11,10,7,6,3,2,0,8],[9],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_167

private def s_14B_168 : List Nat := [
  6,2,2,1,7,5,6,0,1,8,1,7,5,6,0,1,8,1,7,5,6,0,4,9,1,7,5,6,0,4,9,2,6,2,2,1,7,6,3,0,1,8,1,7,6,
  3,0,1,8,1,7,6,3,0,4,9,1,7,6,3,0,4,9,1,5,7,2,0,1,8,1,5,7,2,0,1,8,1,5,7,2,0,4,9,1,5,7,2,0,4,
  9,2,6,1,5,7,2,0,1,8,1,5,7,2,0,1,8,1,5,7,2,0,4,9,1,5,7,2,0,4,9,1,5,7,2,0,1,8,1,5,7,2,0,1,8,
  1,5,7,2,0,4,9,1,5,7,2,0,4,9]
private theorem hc_14B_168 : checkStream 14 300 14 [[4,3,2,1],[8,4,0],[7,0],[0],[9,1,0],[7,6],[5],[2,5],[11,10,1],[13,12,4],[8],[8],[9],[9]] [[9,8,5],[7,6,3,2],[6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[11,10,7,6,3,2,0,8],[9],[9],[],[]] s_14B_168 = some [] := by rfl
private lemma n_14B_168 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,4,0],[7,0],[0],[9,1,0],[7,6],[5],[2,5],[11,10,1],[13,12,4],[8],[8],[9],[9]] [[9,8,5],[7,6,3,2],[6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[11,10,7,6,3,2,0,8],[9],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_168

private def s_14B_169 : List Nat := [
  2,0,10,8,1,10,8,1,0,4,9,1,10,8,1,0,4,9]
private theorem hc_14B_169 : checkStream 14 300 14 [[4,3,2,1],[8,4,0],[10,0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[13,12,4],[2,8],[8],[9],[9]] [[9,8,5],[7,6,3,2],[7,6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[2,9,8,4,1],[9,7,6,3,2,0,4],[11,10,7,6,3,2,0,8],[9],[9],[],[]] s_14B_169 = some [] := by rfl
private lemma n_14B_169 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,4,0],[10,0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[13,12,4],[2,8],[8],[9],[9]] [[9,8,5],[7,6,3,2],[7,6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[2,9,8,4,1],[9,7,6,3,2,0,4],[11,10,7,6,3,2,0,8],[9],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_169

private def s_14B_170 : List Nat := [
  2,1,11,8,1,0,4,9,1,11,8,1,0,4,9]
private theorem hc_14B_170 : checkStream 14 300 14 [[4,3,2,1],[8,4,0],[11,0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[13,12,4],[8],[2,8],[9],[9]] [[9,8,5],[7,6,3,2],[10,7,6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[2,9,8,4,1],[9,7,6,3,2,0,4],[11,10,7,6,3,2,0,8],[2,9],[9],[],[]] s_14B_170 = some [] := by rfl
private lemma n_14B_170 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,4,0],[11,0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[13,12,4],[8],[2,8],[9],[9]] [[9,8,5],[7,6,3,2],[10,7,6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[2,9,8,4,1],[9,7,6,3,2,0,4],[11,10,7,6,3,2,0,8],[2,9],[9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_170

private def s_14B_171 : List Nat := [
  2,0,12,9]
private theorem hc_14B_171 : checkStream 14 300 14 [[4,3,2,1],[8,4,0],[12,0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[13,12,4],[8],[8],[2,9],[9]] [[9,8,5],[7,6,3,2],[11,10,7,6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[2,9,8,4,1],[9,7,6,3,2,0,4],[11,10,7,6,3,2,0,8],[2,9],[2,9],[],[]] s_14B_171 = some [] := by rfl
private lemma n_14B_171 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,4,0],[12,0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[13,12,4],[8],[8],[2,9],[9]] [[9,8,5],[7,6,3,2],[11,10,7,6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[2,9,8,4,1],[9,7,6,3,2,0,4],[11,10,7,6,3,2,0,8],[2,9],[2,9],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_171

private def s_14B_172 : List Nat := [
  2]
private theorem hc_14B_172 : checkStream 14 300 14 [[4,3,2,1],[8,4,0],[13,0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[13,12,4],[8],[8],[9],[2,9]] [[9,8,5],[7,6,3,2],[12,11,10,7,6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[2,9,8,4,1],[9,7,6,3,2,0,4],[11,10,7,6,3,2,0,8],[2,9],[2,9],[2],[]] s_14B_172 = some [] := by rfl
private lemma n_14B_172 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,4,0],[13,0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[13,12,4],[8],[8],[9],[2,9]] [[9,8,5],[7,6,3,2],[12,11,10,7,6,3,9,8,4,1],[2,9,8,4,1],[8,7,6,3,2],[0],[2,9,8,4,1],[2,9,8,4,1],[9,7,6,3,2,0,4],[11,10,7,6,3,2,0,8],[2,9],[2,9],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_172

private lemma n_14B_173 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[13,12,4],[8],[8],[9],[9]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[11,10,7,6,3,2,0,8],[9],[9],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,6,7,10,11,12,13]) rfl (
    StepProof.sub (fun hs' => n_14B_166 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_167 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_168 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_169 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_170 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_171 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_172 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ hmN _ => by omega)
    )    )    )    )    )    )    ))

private lemma n_14B_174 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[12,4],[8],[8],[9]] [[9,8,5],[7,6,3,2],[9,8,4,1],[9,8,4,1],[8,7,6,3,2],[0],[9,8,4,1],[9,8,4,1],[9,7,6,3,2,0,4],[11,10,7,6,3,2,0,8],[9],[9],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 9) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14B_173 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14B_175 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[5],[11,10,1],[4],[8],[8]] [[8,5],[7,6,3,2],[8,4,1],[8,4,1],[8,7,6,3,2],[0],[8,4,1],[8,4,1],[9,7,6,3,2,0,4],[8],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 9) (by omega) (by decide) (cs := [0,2,3,6,7,10,11]) rfl (
    StepProof.c4 4 1 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.c4 4 0 rfl (
    StepProof.sub (fun hs' => n_14B_150 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_151 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_158 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_165 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_174 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    )    ))

private lemma n_14B_176 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[5],[10,1],[4],[8]] [[8,5],[7,6,3,2],[8,4,1],[8,4,1],[8,7,6,3,2],[0],[8,4,1],[8,4,1],[9,7,6,3,2,0,4],[8],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14B_175 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14B_177 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,4,0],[0],[0],[9,1,0],[7,6],[5],[5],[1],[4]] [[5],[7,6,3,2],[4,1],[4,1],[8,7,6,3,2],[0],[4,1],[4,1],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 8) (by omega) (by decide) (cs := [0,2,3,6,7,9]) rfl (
    StepProof.c4 1 4 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_148 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_149 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 1 4 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_176 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_178 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,4,0],[0],[0],[1,0],[7,6],[5],[5],[1]] [[5],[7,6,3,2],[1],[1],[],[0],[1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [2,3,6,7,8]) rfl (
    StepProof.c4 1 0 rfl (
    StepProof.c4 1 0 rfl (
    StepProof.sub (fun hs' => n_14B_141 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_147 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_177 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_179 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[4,0],[0],[0],[1,0],[7,6],[5],[5]] [[5],[3,2],[1],[1],[],[0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 1) (by omega) (by decide) (cs := [6,7]) rfl (
    StepProof.sub (fun hs' => n_14B_127 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_135 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_178 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    ))

private def s_14B_180 : List Nat := [
  3,0,2,0,0,0,1,0,0,2,0,0,1,4,0,0,1,0,0,2,0,0,1,0,0,3,4,6,2,9,0,3,2,0,3,2,1,3,2,7,5,6,1,2,9,
  0,10,4,7,0,2,3,2,8,0,1,6,1,1,6,0,2,3,9,1,1,0,3,9,10,4,1,1,6,0,2,3,9,13,0,8,1,1,8,1,6,0,2,3,1,
  8,1,0,2,3,9,1,8,7,2,3,0,4,1,8,1,0,2,3,9,1,5,6,0,2,3,9,1,2,0,3,9,10,4,1,2,3,0,4,10,9,8,0,1,6,
  1,1,6,0,2,3,9,1,1,0,3,9,10,4,1,1,6,0,2,3,9,1,1,6,0,3,2,7,2,9,7,0,2,3,2,8,0,1,6,1,1,0,3,9,11,
  4,1,1,6,0,2,3,9,1,1,6,0,2,3,9,13,0,8,1,1,8,1,6,0,2,3,1,8,7,2,3,0,4,1,8,1,0,2,3,9,1,8,1,0,2,
  3,9,1,2,0,3,9,11,4,1,5,6,0,2,3,9,1,2,3,0,4,11,9,8,0,1,6,1,1,0,3,9,11,4,1,1,6,0,2,3,9,1,1,6,0,
  2,3,9,1,1,6,0,3,2,7,9,7,0,2,3,2,8,0,1,6,1,7,5,6,1,0,4,1,7,5,6,1,0,4,1,1,6,0,2,3,9,1,1,6,0,
  2,3,9,2,8,0,1,6,1,1,6,0,3,2,7,1,1,0,2,7,10,4,1,1,6,0,2,3,9,1,1,6,0,2,3,9,2,8,0,1,6,1,1,0,2,
  7,11,4,1,1,6,0,3,2,7,1,1,6,0,2,3,9,1,1,6,0,2,3,9,1,5,6,0,2,3,9,1,5,6,0,2,3,9,2,8,1,1,6,5,7,
  2,3,1,1,6,5,7,2,3,1,1,6,7,2,0,4,1,1,6,7,2,0,4,8,9,0,3,2,2,9,0,10,4,1,3,2,7,6,1,8,1,3,2,7,6,
  1,8,2,9,1,3,2,7,6,1,8,1,3,2,7,6,1,8,1,3,2,7,6,1,8,1,3,2,7,6,1,8,1,5,7,2,3,0,1,2,7,0,2,3,1,
  2,0,3,9,6,1,0,2,3,1,5,6,9,3,0,4,1,5,6,9,3,0,4,8,1,1,6,5,7,2,3,0,1,6,1,1,6,9,3,0,4,1,1,6,9,
  3,0,4,1,1,6,9,3,2,7,8,1,5,7,2,3,0,4,1,5,7,2,3,0,4,12,0,6,1,0,6,5,0,6,1,1,6,5,7,2,0,3,1,6,5,
  7,2,0,4,1,6,5,7,2,0,4,12]
private theorem hc_14B_180 : checkStream 14 300 9 [[4,3,2,1],[8,6,0],[7,3,0],[2,0],[0],[7,6],[1,5],[2,5],[1]] [[5],[7,4,3,2],[6,4,1],[1],[2,1],[0],[2],[1],[]] s_14B_180 = some [] := by rfl
private lemma n_14B_180 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,6,0],[7,3,0],[2,0],[0],[7,6],[1,5],[2,5],[1]] [[5],[7,4,3,2],[6,4,1],[1],[2,1],[0],[2],[1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_180

private def s_14B_181 : List Nat := [
  4,0,0,1,0,0,3,0,0,1,0,0,2,4,6,2,9,0,2,3,0,2,3,1,2,3,7,5,6,1,2,9,0,10,4,7,0,3,2,2,8,0,1,6,1,
  1,6,0,3,2,9,1,1,0,2,9,10,4,1,1,6,0,3,2,9,13,0,8,1,1,8,1,6,0,3,2,1,8,1,0,3,2,9,1,8,7,3,2,0,4,
  1,8,1,0,3,2,9,1,5,6,0,3,2,9,1,3,0,2,9,10,4,1,3,2,0,4,10,9,8,0,1,6,1,1,6,0,3,2,9,1,1,0,2,9,10,
  4,1,1,6,0,3,2,9,1,1,6,0,2,3,7,2,9,7,0,3,2,2,8,0,1,6,1,1,0,2,9,11,4,1,1,6,0,3,2,9,1,1,6,0,3,
  2,9,13,0,8,1,1,8,1,6,0,3,2,1,8,7,3,2,0,4,1,8,1,0,3,2,9,1,8,1,0,3,2,9,1,3,0,2,9,11,4,1,5,6,0,
  3,2,9,1,3,2,0,4,11,9,8,0,1,6,1,1,0,2,9,11,4,1,1,6,0,3,2,9,1,1,6,0,3,2,9,1,1,6,0,2,3,7,9,7,0,
  3,2,2,8,0,1,6,1,7,5,6,1,0,4,1,7,5,6,1,0,4,1,1,6,0,3,2,9,1,1,6,0,3,2,9,2,8,0,1,6,1,1,6,0,2,
  3,7,1,1,0,3,7,10,4,1,1,6,0,3,2,9,1,1,6,0,3,2,9,2,8,0,1,6,1,1,0,3,7,11,4,1,1,6,0,2,3,7,1,1,6,
  0,3,2,9,1,1,6,0,3,2,9,1,5,6,0,3,2,9,1,5,6,0,3,2,9,2,8,1,1,6,5,7,3,2,1,1,6,5,7,3,2,1,1,6,7,
  3,0,4,1,1,6,7,3,0,4,8,9,0,2,3,2,9,0,10,4,1,2,3,7,6,1,8,1,2,3,7,6,1,8,2,9,1,2,3,7,6,1,8,1,2,
  3,7,6,1,8,1,2,3,7,6,1,8,1,2,3,7,6,1,8,1,5,7,3,2,0,1,2,7,0,3,2,1,3,0,2,9,6,1,0,3,2,1,5,6,9,
  2,0,4,1,5,6,9,2,0,4,8,1,1,6,5,7,3,2,0,1,6,1,1,6,9,2,0,4,1,1,6,9,2,0,4,1,1,6,9,2,3,7,8,1,5,
  7,3,2,0,4,1,5,7,3,2,0,4,12,0,6,1,0,6,5,0,6,1,1,6,5,7,3,0,2,1,6,5,7,3,0,4,1,6,5,7,3,0,4,12]
private theorem hc_14B_181 : checkStream 14 300 10 [[4,3,2,1],[8,6,0],[9,3,0],[7,2,0],[0],[7,6],[1,5],[3,5],[1],[2]] [[5],[7,4,3,2],[8,7,6,4,1],[6,4,1],[3,2,1],[0],[3,2],[2,1],[2],[]] s_14B_181 = some [] := by rfl
private lemma n_14B_181 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,6,0],[9,3,0],[7,2,0],[0],[7,6],[1,5],[3,5],[1],[2]] [[5],[7,4,3,2],[8,7,6,4,1],[6,4,1],[3,2,1],[0],[3,2],[2,1],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_181

private def s_14B_182 : List Nat := [
  4,0,0,1,0,0,2,0,0,3,9,0,2,3,1,2,3,0,4,7,5,1,2,3,0,1,6,5,2,9,0,2,3,1,8,1,6,5,7,4,6,2,12,0,9,
  2,1,9,2,0,1,6,5,1,9,2,3,0,6,1,1,9,8,1,0,2,3,1,9,8,1,6,0,4,12,1,1,8,9,2,0,4,1,5,7,4,0,2,9,1,
  1,8,9,2,0,3,1,1,8,9,2,0,4,1,5,7,4,0,2,9,7,1,5,6,1,8,9,2,1,5,6,1,0,2,9,1,5,6,1,0,2,3,2,10,0,
  3,2,2,10,1,3,0,1,6,5,7,0,8,9,1,3,0,4,7,5,6,1,3,0,1,6,5,7,1,3,2,0,1,8,9,1,3,0,4,7,5,6,1,5,6,
  1,0,2,9,0,5,6,0,2,3,2,9,6,1,5,7,4,11,9,2,1,1,0,2,9,11,4,2,8,0,6,1,0,6,5,1,6,5,7,4,0,3,1,6,1,
  0,3,2,9,1,6,1,0,3,2,9,10,0,3,2,1,3,0,1,8,6,5,2,10,0,11,9,1,3,2,0,1,6,8,1,3,2,0,4,11,9,1,3,2,0,
  1,6,8,1,5,7,4,0,2,3,1,5,7,4,0,2,9,1,5,7,4,0,2,9,13,0,6,1,0,6,5,0,6,1,1,6,5,7,4,0,2,1,6,5,7,
  4,0,3,1,6,1,0,3,2,9,1,6,1,0,3,2,9,9,6,2,7,0,5,6,2,8,0,1,6,1,7,5,6,0,2,3,0,7,4,1,1,6,0,3,2,
  9,1,1,6,0,3,2,9,1,5,6,1,0,2,3,2,11,0,7,4,1,4,7,5,6,0,1,1,4,7,5,6,0,3,1,7,4,0,3,2,9,1,7,4,0,
  3,2,9,1,5,6,0,3,2,9,1,5,6,0,3,2,9,2,10,0,3,2,1,3,0,4,7,6,1,1,3,0,1,6,7,4,2,10,0,12,9,2,10,2,7,
  2,8,0,6,1,1,1,6,5,7,0,3,1,1,6,5,7,0,4,1,6,1,0,3,2,9,1,6,1,0,3,2,9,0,5,6,1,5,6,1,0,2,3,1,5,
  6,8,1,0,4,1,5,6,1,0,2,9,1,5,6,1,0,2,9,1,5,7,4,0,2,3,2,11,0,6,1,0,6,5,0,6,1,1,6,5,7,4,0,3,1,
  6,1,0,3,2,9,1,6,1,0,3,2,9,1,5,7,4,0,2,9,1,5,7,4,0,2,9]
private theorem hc_14B_182 : checkStream 14 300 11 [[4,3,2,1],[8,6,0],[9,3,0],[10,2,0],[7,0],[7,6],[1,5],[4,5],[1],[2],[3]] [[5],[7,4,3,2],[8,7,6,4,1],[9,8,7,6,4,1],[6,3,2,1],[0],[4,3,2],[3,2,1],[3,2],[3],[]] s_14B_182 = some [] := by rfl
private lemma n_14B_182 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,6,0],[9,3,0],[10,2,0],[7,0],[7,6],[1,5],[4,5],[1],[2],[3]] [[5],[7,4,3,2],[8,7,6,4,1],[9,8,7,6,4,1],[6,3,2,1],[0],[4,3,2],[3,2,1],[3,2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_182

private def s_14B_183 : List Nat := [
  4,9,0,2,3,2,7,2,7,0,0,1,0,0,2,0,0,3,0,0,4,0,0,4,13,1,7,5,6,9,2,3,1,7,0,2,9,6,1,1,7,5,6,1,0,
  2,1,7,5,6,1,0,3,1,7,5,6,1,0,4,1,7,5,6,1,0,4,1,5,6,9,2,0,1,0,5,6,1,5,6,1,0,2,3,1,5,6,9,2,0,
  4,1,5,6,9,2,0,4,7,1,2,3,0,1,6,5,2,9,0,2,3,2,10,0,3,2,1,3,0,2,9,8,1,1,3,2,0,1,6,5,1,3,2,0,4,
  11,9,1,3,2,0,1,8,9,1,3,0,2,9,11,4,10,2,10,0,3,2,1,3,0,2,9,8,1,1,3,2,0,1,6,5,1,3,2,0,4,12,9,1,3,
  0,2,9,12,4,1,3,2,0,1,8,9,10,7,1,5,6,1,8,9,2,2,7,0,6,1,1,5,6,1,0,2,3,2,11,1,7,6,1,8,9,2,1,7,6,
  1,0,2,9,1,7,5,6,1,0,3,1,7,5,6,1,0,4,1,7,5,6,1,8,9,2,12,1,7,6,1,8,9,2,1,7,6,1,0,2,9,1,7,5,6,
  1,0,3,1,7,5,6,1,0,4,1,7,5,6,1,8,9,1,5,6,1,0,2,9,1,5,6,1,0,2,9,1,5,6,1,0,2,3,2,7,0,11,4,1,5,
  6,1,0,2,9,2,7,1,5,6,1,0,2,9,1,5,6,1,0,2,9,0,2,3,2,9,0,11,4,10,0,3,2,2,10,0,6,5,0,6,1,1,6,1,0,
  3,2,9,1,3,0,2,9,11,4,1,3,2,0,4,11,9,1,3,2,0,1,6,5,2,10,1,8,1,0,3,2,9,1,3,0,2,9,11,4,1,3,2,0,4,
  11,9,2,10,0,11,4,0,11,9,1,3,0,2,9,11,4,1,3,2,0,4,11,9,2,9,10,0,3,2,2,10,0,6,5,0,6,1,1,3,0,2,9,12,4,
  1,6,1,0,3,2,9,1,3,2,0,4,12,9,1,3,2,0,1,6,5,2,10,1,3,0,2,9,12,4,1,8,1,0,3,2,9,1,3,2,0,4,12,9,1,
  3,0,2,9,12,4,2,10,0,12,9,1,3,2,0,4,12,9,9]
private theorem hc_14B_183 : checkStream 14 300 12 [[4,3,2,1],[8,6,0],[9,3,0],[10,2,0],[11,0],[7,6],[1,5],[5],[1],[2],[3],[4]] [[5],[7,4,3,2],[8,7,6,4,1],[9,8,7,6,4,1],[10,9,8,7,6,3,2,1],[0],[4,3,2],[4,3,2,1],[4,3,2],[4,3],[4],[]] s_14B_183 = some [] := by rfl
private lemma n_14B_183 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,6,0],[9,3,0],[10,2,0],[11,0],[7,6],[1,5],[5],[1],[2],[3],[4]] [[5],[7,4,3,2],[8,7,6,4,1],[9,8,7,6,4,1],[10,9,8,7,6,3,2,1],[0],[4,3,2],[4,3,2,1],[4,3,2],[4,3],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_183

private lemma n_14B_184 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,6,0],[9,3,0],[10,2,0],[0],[7,6],[1,5],[5],[1],[2],[3]] [[5],[7,4,3,2],[8,7,6,4,1],[9,8,7,6,4,1],[3,2,1],[0],[3,2],[3,2,1],[3,2],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [6,7,8,9,10]) rfl (
    StepProof.c4 0 1 rfl (
    StepProof.sub (fun hs' => n_14B_182 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_183 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_185 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,6,0],[9,3,0],[2,0],[0],[7,6],[1,5],[5],[1],[2]] [[5],[7,4,3,2],[8,7,6,4,1],[1],[2,1],[0],[2],[2,1],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,8,9]) rfl (
    StepProof.c4 2 0 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.sub (fun hs' => n_14B_181 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_184 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_186 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,6,0],[3,0],[2,0],[0],[7,6],[1,5],[5],[1]] [[5],[7,4,3,2],[1],[1],[1],[0],[],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [4,6,7,8]) rfl (
    StepProof.c4 3 0 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.sub (fun hs' => n_14B_180 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_185 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_14B_187 : List Nat := [
  3,0,0,2,0,0,1,0,0,2,0,0,1,3,4,0,0,1,0,0,2,0,0,1,0,0,3,0,0,3,6,2,11,0,4,2,0,4,2,1,4,2,7,5,6,
  1,2,11,0,9,3,7,0,2,4,2,8,0,1,6,1,1,6,0,2,4,11,1,1,0,4,11,9,3,1,1,6,0,2,4,11,13,0,8,1,1,8,1,0,2,
  4,11,1,8,7,2,4,0,3,1,8,1,6,0,2,4,1,8,1,0,2,4,11,1,5,6,0,2,4,11,1,2,0,4,11,9,3,1,2,4,0,3,9,11,8,
  0,1,6,1,1,6,0,2,4,11,1,1,0,4,11,9,3,1,1,6,0,2,4,11,1,1,6,0,4,2,7,2,11,7,0,2,4,2,8,0,1,6,1,1,0,
  4,11,10,3,1,1,6,0,2,4,11,1,1,6,0,2,4,11,13,0,8,1,1,8,7,2,4,0,3,1,8,1,0,2,4,11,1,8,1,6,0,2,4,1,8,
  1,0,2,4,11,1,2,0,4,11,10,3,1,5,6,0,2,4,11,1,2,4,0,3,10,11,8,0,1,6,1,1,0,4,11,10,3,1,1,6,0,2,4,11,1,
  1,6,0,2,4,11,1,1,6,0,4,2,7,11,7,0,2,4,2,8,0,1,6,1,7,5,6,1,0,3,1,7,5,6,1,0,3,1,1,6,0,2,4,11,1,
  1,6,0,2,4,11,2,8,0,1,6,1,1,6,0,4,2,7,1,1,0,2,7,9,3,1,1,6,0,2,4,11,1,1,6,0,2,4,11,2,8,0,1,6,1,
  1,0,2,7,10,3,1,1,6,0,4,2,7,1,1,6,0,2,4,11,1,1,6,0,2,4,11,1,5,6,0,2,4,11,1,5,6,0,2,4,11,2,8,1,1,
  6,5,7,2,4,1,1,6,7,2,0,3,1,1,6,7,2,0,3,1,1,6,5,7,2,4,8,11,0,4,2,2,11,0,9,3,1,4,2,7,6,1,8,1,4,
  2,7,6,1,8,2,11,1,4,2,7,6,1,8,1,4,2,7,6,1,8,1,4,2,7,6,1,8,1,4,2,7,6,1,8,1,5,7,2,4,0,1,1,5,7,
  2,4,0,3,1,5,7,2,4,0,3,2,7,0,2,4,1,2,0,4,11,6,1,1,5,6,11,4,0,3,1,5,6,11,4,0,3,0,2,4,8,1,1,6,5,
  7,2,4,1,1,6,11,4,0,3,1,1,6,11,4,0,3,0,1,6,1,1,6,11,4,2,7,8,12,0,6,1,0,6,5,0,6,1,1,6,5,7,2,0,3,
  1,6,5,7,2,0,3,1,6,5,7,2,0,4,12]
private theorem hc_14B_187 : checkStream 14 300 9 [[4,3,2,1],[8,6,0],[7,4,0],[0],[2,0],[7,6],[1,5],[2,5],[1]] [[5],[7,4,3,2],[6,3,1],[2,1],[1],[0],[2],[1],[]] s_14B_187 = some [] := by rfl
private lemma n_14B_187 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,6,0],[7,4,0],[0],[2,0],[7,6],[1,5],[2,5],[1]] [[5],[7,4,3,2],[6,3,1],[2,1],[1],[0],[2],[1],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_187

private def s_14B_188 : List Nat := [
  3,0,0,1,0,0,2,4,0,0,1,0,0,3,0,0,1,0,0,2,0,0,3,9,0,2,4,1,2,4,0,3,7,5,1,2,4,0,1,6,5,2,9,1,8,
  1,6,5,7,3,0,2,4,6,2,12,0,9,2,1,9,2,0,1,6,5,1,9,2,4,0,6,1,1,9,8,1,6,0,3,1,9,8,1,0,2,4,12,1,1,
  8,9,2,0,3,1,5,7,3,0,2,9,1,1,8,9,2,0,3,1,1,8,9,2,0,4,1,5,7,3,0,2,9,7,1,5,6,1,8,9,2,1,5,6,1,
  0,2,9,2,10,0,7,3,1,7,3,0,4,2,9,1,7,5,6,1,0,4,1,7,3,0,1,8,9,2,13,0,6,1,0,6,1,1,6,5,7,3,0,2,1,
  6,1,8,9,2,4,1,6,1,0,4,2,9,1,5,6,1,0,2,4,1,5,6,1,0,2,9,0,5,6,2,9,0,2,4,6,1,5,7,3,10,9,2,1,1,
  0,2,9,10,3,2,8,0,6,1,0,6,5,1,6,1,0,4,2,9,1,6,5,7,3,0,4,1,6,1,0,3,10,9,11,0,4,2,1,4,0,1,8,6,5,
  2,11,0,10,9,1,4,2,0,1,6,8,1,4,2,0,3,10,9,1,4,2,0,1,6,8,1,5,7,3,0,2,9,1,5,7,3,0,2,4,1,5,7,3,0,
  2,9,13,0,6,1,0,6,5,0,6,1,1,6,5,7,3,0,2,1,6,1,0,4,2,9,1,6,5,7,3,0,4,1,6,1,0,3,10,9,0,2,4,9,6,
  2,7,0,5,6,2,8,0,1,6,0,7,3,1,7,5,6,0,2,4,1,1,6,0,4,2,9,1,1,6,0,4,2,9,2,10,0,7,3,1,3,7,5,6,0,
  1,1,3,7,5,6,0,4,1,7,3,0,4,2,9,1,7,3,0,4,2,9,1,5,6,1,0,2,4,1,5,6,0,4,2,9,1,5,6,0,4,2,9,2,11,
  0,4,2,1,4,0,3,7,6,1,1,4,0,1,6,7,3,2,11,0,12,9,2,11,2,7,2,8,0,6,1,1,1,6,5,7,0,3,1,1,6,5,7,0,4,
  1,6,1,0,4,2,9,1,6,1,0,4,2,9,0,5,6,1,5,6,8,1,0,3,1,5,6,1,0,2,4,1,5,6,1,0,2,9,1,5,6,1,0,2,9,
  2,10,0,6,1,0,6,5,0,6,1,1,6,5,7,3,0,4,1,6,1,0,4,2,9,1,6,1,0,4,2,9,1,5,7,3,0,2,4,1,5,7,3,0,2,
  9,1,5,7,3,0,2,9]
private theorem hc_14B_188 : checkStream 14 300 10 [[4,3,2,1],[8,6,0],[9,4,0],[7,0],[2,0],[7,6],[1,5],[3,5],[1],[2]] [[5],[7,4,3,2],[8,7,6,3,1],[6,4,2,1],[3,1],[0],[3,2],[2,1],[2],[]] s_14B_188 = some [] := by rfl
private lemma n_14B_188 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,6,0],[9,4,0],[7,0],[2,0],[7,6],[1,5],[3,5],[1],[2]] [[5],[7,4,3,2],[8,7,6,3,1],[6,4,2,1],[3,1],[0],[3,2],[2,1],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_188

private def s_14B_189 : List Nat := [
  6,2,9,0,2,4,0,2,4,1,2,4,7,5,6,1,2,9,0,10,3,7,0,4,2,2,8,0,1,6,1,1,6,0,4,2,9,1,1,0,2,9,10,3,1,
  1,6,0,3,10,9,13,0,8,1,1,8,1,6,0,3,10,1,8,1,0,4,2,9,1,8,7,4,2,0,3,1,8,1,0,3,10,9,1,5,6,0,4,2,9,
  1,4,0,2,9,10,3,1,4,2,0,3,10,9,8,0,1,6,1,1,6,0,4,2,9,1,1,0,2,9,10,3,1,1,6,0,3,10,9,1,1,6,0,2,4,
  7,2,9,7,0,4,2,2,8,0,1,6,1,1,0,2,9,11,3,1,1,6,0,4,2,9,1,1,6,0,3,11,9,13,0,8,1,1,8,1,6,0,3,11,1,
  8,7,4,2,0,3,1,8,1,0,4,2,9,1,8,1,0,3,11,9,1,4,0,2,9,11,3,1,5,6,0,4,2,9,1,4,2,0,3,11,9,8,0,1,6,
  1,1,0,2,9,11,3,1,1,6,0,4,2,9,1,1,6,0,3,11,9,1,1,6,0,2,4,7,9,7,0,4,2,2,8,0,1,6,1,7,5,6,1,0,3,
  1,7,5,6,1,0,3,1,1,6,0,4,2,9,1,1,6,0,4,2,9,2,8,0,1,6,1,1,6,0,2,4,7,1,1,0,4,7,10,3,1,1,6,0,4,
  2,9,1,1,6,0,4,2,9,2,8,0,1,6,1,1,0,4,7,11,3,1,1,6,0,2,4,7,1,1,6,0,4,2,9,1,1,6,0,4,2,9,1,5,6,
  0,4,2,9,1,5,6,0,4,2,9,2,8,1,1,6,5,7,4,2,1,1,6,5,7,4,2,1,1,6,7,4,0,3,1,1,6,7,4,0,3,8,9,0,2,
  4,2,9,0,10,3,1,2,4,7,6,1,8,1,2,4,7,6,1,8,2,9,1,2,4,7,6,1,8,1,2,4,7,6,1,8,1,2,4,7,6,1,8,1,2,
  4,7,6,1,8,1,5,7,4,2,0,1,2,7,0,4,2,1,4,0,2,9,6,1,0,4,2,1,5,6,9,2,0,3,1,5,6,9,2,0,3,8,1,1,6,
  5,7,4,2,0,1,6,1,1,6,9,2,0,3,1,1,6,9,2,0,3,1,1,6,9,2,4,7,8,1,5,7,4,2,0,3,1,5,7,4,2,0,3,12,0,
  6,1,0,6,5,0,6,1,1,6,5,7,4,0,2,1,6,5,7,4,0,3,1,6,5,7,4,0,3,12]
private theorem hc_14B_189 : checkStream 14 300 12 [[4,3,2,1],[8,6,0],[9,4,0],[11,10,0],[7,2,0],[7,6],[1,5],[4,5],[1],[2],[3],[3]] [[5],[7,4,3,2],[8,7,6,3,1],[9,8,7,6,4,2,1],[6,3,1],[0],[4,3,2],[3,2,1],[3,2],[3],[],[]] s_14B_189 = some [] := by rfl
private lemma n_14B_189 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,6,0],[9,4,0],[11,10,0],[7,2,0],[7,6],[1,5],[4,5],[1],[2],[3],[3]] [[5],[7,4,3,2],[8,7,6,3,1],[9,8,7,6,4,2,1],[6,3,1],[0],[4,3,2],[3,2,1],[3,2],[3],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_189

private def s_14B_190 : List Nat := [
  9,0,2,4,2,7,2,7,0,0,1,0,0,2,0,0,3,0,0,3,0,0,4,13,1,7,5,6,9,2,4,1,7,0,2,9,6,1,1,7,5,6,1,0,2,
  1,7,5,6,1,0,3,1,7,5,6,1,0,3,1,7,5,6,1,0,4,1,5,6,9,2,0,1,0,5,6,1,5,6,9,2,0,3,1,5,6,9,2,0,3,
  1,5,6,1,0,2,4,7,1,2,4,0,1,6,5,2,9,2,12,0,4,2,1,4,0,2,9,8,1,1,4,2,0,1,6,5,1,4,2,0,3,10,9,0,4,
  2,1,4,2,0,1,8,9,1,4,0,2,9,10,3,12,2,12,0,4,2,1,4,0,2,9,8,1,1,4,2,0,1,6,5,1,4,2,0,3,11,9,0,4,2,
  1,4,0,2,9,11,3,1,4,2,0,1,8,9,12,0,2,4,7,1,5,6,1,8,9,2,2,7,0,6,1,2,10,1,7,6,1,8,9,2,1,7,6,1,0,
  2,9,1,7,5,6,1,0,3,1,7,5,6,1,0,4,1,7,5,6,1,8,9,2,11,1,7,6,1,8,9,2,1,7,6,1,0,2,9,1,7,5,6,1,0,
  3,1,7,5,6,1,0,4,1,7,5,6,1,8,9,1,5,6,1,0,2,4,1,5,6,1,0,2,9,1,5,6,1,0,2,9,2,7,0,10,3,1,5,6,1,
  0,2,4,1,5,6,1,0,2,9,2,7,1,5,6,1,0,2,4,1,5,6,1,0,2,9,1,5,6,1,0,2,4,1,5,6,1,0,2,9,2,9,0,10,3,
  0,2,4,12,0,4,2,2,12,0,6,5,0,6,1,1,6,1,0,4,2,9,1,4,0,2,9,10,3,1,4,2,0,3,10,9,1,4,2,0,1,6,5,2,12,
  1,8,1,0,4,2,9,1,4,0,2,9,10,3,1,4,2,0,3,10,9,2,12,0,10,3,0,10,9,1,4,0,2,9,10,3,1,4,2,0,3,10,9,2,9,
  0,2,4,12,0,4,2,2,12,0,6,5,0,6,1,1,4,0,2,9,11,3,1,6,1,0,4,2,9,1,4,2,0,3,11,9,1,4,2,0,1,6,5,2,12,
  1,4,0,2,9,11,3,1,8,1,0,4,2,9,1,4,2,0,3,11,9,1,4,0,2,9,11,3,2,12,0,11,9,1,4,2,0,3,11,9,0,2,4,9]
private theorem hc_14B_190 : checkStream 14 300 13 [[4,3,2,1],[8,6,0],[9,4,0],[11,10,0],[12,2,0],[7,6],[1,5],[5],[1],[2],[3],[3],[4]] [[5],[7,4,3,2],[8,7,6,3,1],[9,8,7,6,4,2,1],[11,10,9,8,7,6,3,1],[0],[4,3,2],[4,3,2,1],[4,3,2],[4,3],[4],[4],[]] s_14B_190 = some [] := by rfl
private lemma n_14B_190 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,6,0],[9,4,0],[11,10,0],[12,2,0],[7,6],[1,5],[5],[1],[2],[3],[3],[4]] [[5],[7,4,3,2],[8,7,6,3,1],[9,8,7,6,4,2,1],[11,10,9,8,7,6,3,1],[0],[4,3,2],[4,3,2,1],[4,3,2],[4,3],[4],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_190

private lemma n_14B_191 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,6,0],[9,4,0],[11,10,0],[2,0],[7,6],[1,5],[5],[1],[2],[3],[3]] [[5],[7,4,3,2],[8,7,6,3,1],[9,8,7,6,4,2,1],[3,1],[0],[3,2],[3,2,1],[3,2],[3],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [6,7,8,9,10,11]) rfl (
    StepProof.c4 0 1 rfl (
    StepProof.sub (fun hs' => n_14B_189 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_190 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_192 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,6,0],[9,4,0],[10,0],[2,0],[7,6],[1,5],[5],[1],[2],[3]] [[5],[7,4,3,2],[8,7,6,3,1],[9,8,7,6,4,2,1],[3,1],[0],[3,2],[3,2,1],[3,2],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14B_191 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14B_193 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,6,0],[9,4,0],[0],[2,0],[7,6],[1,5],[5],[1],[2]] [[5],[7,4,3,2],[8,7,6,3,1],[2,1],[1],[0],[2],[2,1],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,8,9]) rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.sub (fun hs' => n_14B_188 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_192 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_194 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,6,0],[4,0],[0],[2,0],[7,6],[1,5],[5],[1]] [[5],[7,4,3,2],[3,1],[2,1],[1],[0],[],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [6,7,8]) rfl (
    StepProof.c4 0 1 rfl (
    StepProof.sub (fun hs' => n_14B_187 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_193 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    ))

private def s_14B_195 : List Nat := [
  3,0,0,1,0,0,2,0,0,1,0,0,2,4,0,0,1,0,0,2,0,0,1,0,0,2,0,0,3,10,0,3,4,1,3,4,0,2,7,5,1,3,4,0,1,
  6,5,2,10,1,8,1,6,5,7,2,0,3,4,6,2,12,0,10,3,1,10,3,0,1,6,5,1,10,3,4,0,6,1,1,10,8,1,6,0,2,1,10,8,1,
  0,3,4,12,1,1,8,10,3,0,2,1,5,7,2,0,3,10,1,1,8,10,3,0,2,1,1,8,10,3,0,4,1,5,7,2,0,3,10,7,1,5,6,1,8,
  10,3,1,5,6,1,0,3,10,2,9,0,7,2,1,7,2,0,4,3,10,1,7,5,6,1,0,4,1,7,2,0,1,8,10,2,13,0,6,1,0,6,1,1,6,
  5,7,2,0,3,1,6,1,8,10,3,4,1,6,1,0,4,3,10,1,5,6,1,0,3,4,1,5,6,1,0,3,10,0,5,6,2,10,0,3,4,6,1,5,7,
  2,9,10,3,1,1,0,3,10,9,2,2,8,0,6,1,0,6,5,1,6,1,0,4,3,10,1,6,5,7,2,0,4,1,6,1,0,2,9,10,11,0,4,3,1,
  4,0,1,8,6,5,2,11,0,9,10,1,4,3,0,1,6,8,1,4,3,0,2,9,10,1,4,3,0,1,6,8,1,5,7,2,0,3,10,1,5,7,2,0,3,
  4,1,5,7,2,0,3,10,13,0,6,1,0,6,5,0,6,1,1,6,1,0,4,3,10,1,6,5,7,2,0,3,1,6,5,7,2,0,4,1,6,1,0,2,9,
  10,0,3,4,10,6,2,7,0,5,6,2,8,0,1,6,0,7,2,1,7,5,6,0,3,4,1,1,6,0,4,3,10,1,1,6,0,4,3,10,2,9,0,7,2,
  1,2,7,5,6,0,1,1,2,7,5,6,0,4,1,7,2,0,4,3,10,1,7,2,0,4,3,10,1,5,6,1,0,3,4,1,5,6,0,4,3,10,1,5,6,
  0,4,3,10,2,11,0,4,3,1,4,0,2,7,6,1,1,4,0,1,6,7,2,2,11,0,12,10,2,11,2,7,2,8,0,6,1,1,1,6,5,7,0,2,1,
  1,6,5,7,0,4,1,6,1,0,4,3,10,1,6,1,0,4,3,10,0,5,6,1,5,6,8,1,0,2,1,5,6,1,0,3,4,1,5,6,1,0,3,10,1,
  5,6,1,0,3,10,2,9,0,6,1,0,6,5,0,6,1,1,6,5,7,2,0,4,1,6,1,0,4,3,10,1,6,1,0,4,3,10,1,5,7,2,0,3,4,
  1,5,7,2,0,3,10,1,5,7,2,0,3,10]
private theorem hc_14B_195 : checkStream 14 300 10 [[4,3,2,1],[8,6,0],[9,7,0],[4,0],[3,0],[7,6],[1,5],[2,5],[1],[2]] [[5],[7,4,3,2],[8,6,4,3,1],[2,1],[2,1],[0],[2],[1],[2],[]] s_14B_195 = some [] := by rfl
private lemma n_14B_195 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,6,0],[9,7,0],[4,0],[3,0],[7,6],[1,5],[2,5],[1],[2]] [[5],[7,4,3,2],[8,6,4,3,1],[2,1],[2,1],[0],[2],[1],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_195

private def s_14B_196 : List Nat := [
  3,4,0,0,1,0,0,2,0,0,1,0,0,2,0,0,3,0,0,3,4,6,2,9,2,9,0,0,2,0,0,1,0,0,3,0,0,3,0,0,4,0,0,4,2,
  9,1,2,7,5,6,0,1,1,2,7,5,6,0,3,1,2,7,5,6,0,3,1,2,7,5,6,0,4,1,2,7,5,6,0,4,1,2,7,5,6,0,1,1,2,
  7,5,6,0,3,1,2,7,5,6,0,3,1,2,7,5,6,0,4,1,2,7,5,6,0,4,2,8,2,8,0,0,2,0,0,3,0,0,3,0,0,4,0,0,4,
  2,8,1,1,6,7,2,0,3,1,1,6,7,2,0,3,1,1,6,7,2,0,4,1,1,6,7,2,0,4,1,1,6,7,2,0,3,1,1,6,7,2,0,3,1,
  1,6,7,2,0,4,1,1,6,7,2,0,4,2,7,2,8,0,6,1,1,1,6,5,7,0,2,1,1,6,5,7,0,3,1,1,6,5,7,0,3,1,1,6,5,
  7,0,4,1,1,6,5,7,0,4,0,5,6,1,5,6,8,1,0,2,1,5,6,8,1,0,3,1,5,6,8,1,0,3,1,5,6,8,1,0,4,1,5,6,8,
  1,0,4,2,9,0,6,1,0,6,5,0,6,1,1,6,5,7,2,0,3,1,6,5,7,2,0,3,1,6,5,7,2,0,4,1,6,5,7,2,0,4,2,7,2,
  11,1,3,10,6,5,7,2,1,3,0,7,5,6,1,1,3,10,6,1,0,2,1,3,0,2,7,5,6,1,3,10,6,1,0,4,1,3,10,6,1,0,4,1,2,
  0,3,10,6,1,1,5,6,10,3,0,2,0,5,6,1,2,0,1,6,10,3,1,5,6,10,3,0,4,1,5,6,10,3,0,4,2,7,2,10,1,3,11,6,5,
  7,2,1,3,0,7,5,6,1,1,3,11,6,1,0,2,1,3,0,2,7,5,6,1,3,11,6,1,0,4,1,3,11,6,1,0,4,1,2,0,3,11,6,1,1,
  5,6,11,3,0,2,1,2,0,1,6,11,3,0,5,6,1,5,6,11,3,0,4,1,5,6,11,3,0,4,2,7,2,13,1,4,12,6,5,7,2,1,4,0,7,
  5,6,1,1,4,12,6,1,0,2,1,4,12,6,1,0,3,1,4,12,6,1,0,3,1,4,0,2,7,5,6,1,2,0,4,12,6,1,1,5,6,12,4,0,2,
  1,5,6,12,4,0,3,1,5,6,12,4,0,3,0,5,6,1,2,0,1,6,12,4,2,7,2,12,1,4,13,6,5,7,2,1,4,0,7,5,6,1,1,4,13,
  6,1,0,2,1,4,13,6,1,0,3,1,4,13,6,1,0,3,1,4,0,2,7,5,6,1,2,0,4,13,6,1,1,5,6,13,4,0,2,1,5,6,13,4,0,
  3,1,5,6,13,4,0,3,1,2,0,1,6,13,4,0,5,6]
private theorem hc_14B_196 : checkStream 14 300 11 [[4,3,2,1],[8,6,0],[9,7,0],[10,0],[0],[7,6],[1,5],[2,5],[1],[2],[3]] [[5],[7,4,3,2],[8,6,4,3,1],[9,8,7,6,4,2,1],[3,2,1],[0],[3,2],[3,1],[3,2],[3],[]] s_14B_196 = some [] := by rfl
private lemma n_14B_196 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,6,0],[9,7,0],[10,0],[0],[7,6],[1,5],[2,5],[1],[2],[3]] [[5],[7,4,3,2],[8,6,4,3,1],[9,8,7,6,4,2,1],[3,2,1],[0],[3,2],[3,1],[3,2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_196

private lemma n_14B_197 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,6,0],[9,7,0],[0],[0],[7,6],[1,5],[2,5],[1],[2]] [[5],[7,4,3,2],[8,6,4,3,1],[2,1],[2,1],[0],[2],[1],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,8,9]) rfl (
    StepProof.sub (fun hs' => n_14B_195 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_196 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_198 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,6,0],[7,0],[0],[0],[7,6],[1,5],[2,5],[1]] [[5],[7,4,3,2],[6,4,3,1],[2,1],[2,1],[0],[2],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [8]) rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_197 hcard hdegr hdeg3 hno44 hr3 hno hs')
    ))

private def s_14B_199 : List Nat := [
  4,0,0,1,0,0,3,0,0,1,0,0,2,0,0,2,6,2,11,0,4,3,0,4,3,1,4,3,7,5,6,1,2,11,0,9,2,7,0,3,4,2,8,0,1,
  6,1,1,6,0,3,4,11,1,1,0,4,11,9,2,1,1,6,0,2,9,11,13,0,8,1,1,8,1,0,3,4,11,1,8,7,3,4,0,2,1,8,1,6,0,
  2,9,1,8,1,0,2,9,11,1,5,6,0,3,4,11,1,3,0,4,11,9,2,1,3,4,0,2,9,11,8,0,1,6,1,1,6,0,3,4,11,1,1,0,4,
  11,9,2,1,1,6,0,2,9,11,1,1,6,0,4,3,7,2,11,7,0,3,4,2,8,0,1,6,1,1,0,4,11,10,2,1,1,6,0,3,4,11,1,1,6,
  0,2,10,11,13,0,8,1,1,8,7,3,4,0,2,1,8,1,0,3,4,11,1,8,1,6,0,2,10,1,8,1,0,2,10,11,1,3,0,4,11,10,2,1,5,
  6,0,3,4,11,1,3,4,0,2,10,11,8,0,1,6,1,1,0,4,11,10,2,1,1,6,0,3,4,11,1,1,6,0,2,10,11,1,1,6,0,4,3,7,11,
  7,0,3,4,2,8,0,1,6,1,7,5,6,1,0,2,1,7,5,6,1,0,2,1,1,6,0,3,4,11,1,1,6,0,3,4,11,2,8,0,1,6,1,1,6,
  0,4,3,7,1,1,0,3,7,9,2,1,1,6,0,3,4,11,1,1,6,0,3,4,11,2,8,0,1,6,1,1,0,3,7,10,2,1,1,6,0,4,3,7,1,
  1,6,0,3,4,11,1,1,6,0,3,4,11,1,5,6,0,3,4,11,1,5,6,0,3,4,11,2,8,1,1,6,5,7,3,4,1,1,6,7,3,0,2,1,1,
  6,7,3,0,2,1,1,6,5,7,3,4,8,11,0,4,3,2,11,0,9,2,1,4,3,7,6,1,8,1,4,3,7,6,1,8,2,11,1,4,3,7,6,1,8,
  1,4,3,7,6,1,8,1,4,3,7,6,1,8,1,4,3,7,6,1,8,1,5,7,3,4,0,1,1,5,7,3,4,0,2,1,5,7,3,4,0,2,2,7,0,
  3,4,1,3,0,4,11,6,1,1,5,6,11,4,0,2,1,5,6,11,4,0,2,0,3,4,8,1,1,6,5,7,3,4,1,1,6,11,4,0,2,1,1,6,11,
  4,0,2,0,1,6,1,1,6,11,4,3,7,8,12,0,6,1,0,6,5,0,6,1,1,6,5,7,3,0,2,1,6,5,7,3,0,2,1,6,5,7,3,0,4,
  12]
private theorem hc_14B_199 : checkStream 14 300 11 [[4,3,2,1],[8,6,0],[10,9,0],[7,4,0],[3,0],[7,6],[1,5],[3,5],[1],[2],[2]] [[5],[7,4,3,2],[8,7,6,4,3,1],[6,2,1],[2,1],[0],[3,2],[2,1],[2],[],[]] s_14B_199 = some [] := by rfl
private lemma n_14B_199 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,6,0],[10,9,0],[7,4,0],[3,0],[7,6],[1,5],[3,5],[1],[2],[2]] [[5],[7,4,3,2],[8,7,6,4,3,1],[6,2,1],[2,1],[0],[3,2],[2,1],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_199

private def s_14B_200 : List Nat := [
  6,2,11,0,3,4,0,3,4,1,3,4,7,5,6,1,2,11,0,9,2,7,0,4,3,2,8,0,1,6,1,1,6,0,4,3,11,1,1,0,3,11,9,2,1,
  1,6,0,2,9,11,13,0,8,1,1,8,1,0,4,3,11,1,8,7,4,3,0,2,1,8,1,6,0,2,9,1,8,1,0,2,9,11,1,5,6,0,4,3,11,
  1,4,0,3,11,9,2,1,4,3,0,2,9,11,8,0,1,6,1,1,6,0,4,3,11,1,1,0,3,11,9,2,1,1,6,0,2,9,11,1,1,6,0,3,4,
  7,2,11,7,0,4,3,2,8,0,1,6,1,1,0,3,11,10,2,1,1,6,0,4,3,11,1,1,6,0,2,10,11,13,0,8,1,1,8,7,4,3,0,2,1,
  8,1,0,4,3,11,1,8,1,6,0,2,10,1,8,1,0,2,10,11,1,4,0,3,11,10,2,1,5,6,0,4,3,11,1,4,3,0,2,10,11,8,0,1,6,
  1,1,0,3,11,10,2,1,1,6,0,4,3,11,1,1,6,0,2,10,11,1,1,6,0,3,4,7,11,7,0,4,3,2,8,0,1,6,1,7,5,6,1,0,2,
  1,7,5,6,1,0,2,1,1,6,0,4,3,11,1,1,6,0,4,3,11,2,8,0,1,6,1,1,6,0,3,4,7,1,1,0,4,7,9,2,1,1,6,0,4,
  3,11,1,1,6,0,4,3,11,2,8,0,1,6,1,1,0,4,7,10,2,1,1,6,0,3,4,7,1,1,6,0,4,3,11,1,1,6,0,4,3,11,1,5,6,
  0,4,3,11,1,5,6,0,4,3,11,2,8,1,1,6,5,7,4,3,1,1,6,7,4,0,2,1,1,6,7,4,0,2,1,1,6,5,7,4,3,8,11,0,3,
  4,2,11,0,9,2,1,3,4,7,6,1,8,1,3,4,7,6,1,8,2,11,1,3,4,7,6,1,8,1,3,4,7,6,1,8,1,3,4,7,6,1,8,1,3,
  4,7,6,1,8,1,5,7,4,3,0,1,1,5,7,4,3,0,2,1,5,7,4,3,0,2,2,7,0,4,3,1,4,0,3,11,6,1,1,5,6,11,3,0,2,
  1,5,6,11,3,0,2,0,4,3,8,1,1,6,5,7,4,3,1,1,6,11,3,0,2,1,1,6,11,3,0,2,0,1,6,1,1,6,11,3,4,7,8,12,0,
  6,1,0,6,5,0,6,1,1,6,5,7,4,0,2,1,6,5,7,4,0,2,1,6,5,7,4,0,3,12]
private theorem hc_14B_200 : checkStream 14 300 12 [[4,3,2,1],[8,6,0],[10,9,0],[11,4,0],[7,3,0],[7,6],[1,5],[4,5],[1],[2],[2],[3]] [[5],[7,4,3,2],[8,7,6,4,3,1],[10,9,8,7,6,2,1],[6,2,1],[0],[4,3,2],[3,2,1],[3,2],[3],[3],[]] s_14B_200 = some [] := by rfl
private lemma n_14B_200 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,6,0],[10,9,0],[11,4,0],[7,3,0],[7,6],[1,5],[4,5],[1],[2],[2],[3]] [[5],[7,4,3,2],[8,7,6,4,3,1],[10,9,8,7,6,2,1],[6,2,1],[0],[4,3,2],[3,2,1],[3,2],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_200

private def s_14B_201 : List Nat := [
  11,0,3,4,2,7,2,7,0,0,1,0,0,2,0,0,2,0,0,3,0,0,4,13,1,7,5,6,11,3,4,1,7,0,3,11,6,1,1,7,5,6,1,0,2,
  1,7,5,6,1,0,2,1,7,5,6,1,0,3,1,7,5,6,1,0,4,1,5,6,11,3,0,1,1,5,6,11,3,0,2,1,5,6,11,3,0,2,0,5,6,
  1,5,6,1,0,3,4,7,1,3,4,0,1,6,5,2,11,2,12,0,4,3,1,4,0,3,11,8,1,1,4,3,0,1,6,5,1,4,3,0,2,9,11,1,4,
  3,0,1,8,11,1,4,0,3,11,9,2,0,4,3,12,2,12,0,4,3,1,4,0,3,11,8,1,1,4,3,0,1,6,5,1,4,3,0,2,10,11,1,4,0,
  3,11,10,2,1,4,3,0,1,8,11,0,4,3,12,0,3,4,7,1,5,6,1,8,11,3,2,7,0,6,1,2,9,1,7,6,1,8,11,3,1,7,6,1,0,
  3,11,1,7,5,6,1,0,2,1,7,5,6,1,0,4,1,7,5,6,1,8,11,2,10,1,7,6,1,8,11,3,1,7,6,1,0,3,11,1,7,5,6,1,0,
  2,1,7,5,6,1,0,4,1,7,5,6,1,8,11,1,5,6,1,0,3,4,1,5,6,1,0,3,11,1,5,6,1,0,3,11,2,7,0,9,2,1,5,6,1,
  0,3,4,1,5,6,1,0,3,11,2,7,1,5,6,1,0,3,4,1,5,6,1,0,3,11,1,5,6,1,0,3,4,1,5,6,1,0,3,11,2,11,0,9,2,
  0,3,4,12,0,4,3,2,12,0,6,5,0,6,1,1,6,1,0,4,3,11,1,4,0,3,11,9,2,1,4,3,0,2,9,11,1,4,3,0,1,6,5,2,12,
  1,8,1,0,4,3,11,1,4,0,3,11,9,2,1,4,3,0,2,9,11,2,12,0,9,2,0,9,11,1,4,0,3,11,9,2,1,4,3,0,2,9,11,2,11,
  0,3,4,12,0,4,3,2,12,0,6,5,0,6,1,1,4,0,3,11,10,2,1,6,1,0,4,3,11,1,4,3,0,2,10,11,1,4,3,0,1,6,5,2,12,
  1,4,0,3,11,10,2,1,8,1,0,4,3,11,1,4,3,0,2,10,11,1,4,0,3,11,10,2,2,12,0,10,11,1,4,3,0,2,10,11,0,3,4,11]
private theorem hc_14B_201 : checkStream 14 300 13 [[4,3,2,1],[8,6,0],[10,9,0],[11,4,0],[12,3,0],[7,6],[1,5],[5],[1],[2],[2],[3],[4]] [[5],[7,4,3,2],[8,7,6,4,3,1],[10,9,8,7,6,2,1],[11,10,9,8,7,6,2,1],[0],[4,3,2],[4,3,2,1],[4,3,2],[4,3],[4,3],[4],[]] s_14B_201 = some [] := by rfl
private lemma n_14B_201 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,6,0],[10,9,0],[11,4,0],[12,3,0],[7,6],[1,5],[5],[1],[2],[2],[3],[4]] [[5],[7,4,3,2],[8,7,6,4,3,1],[10,9,8,7,6,2,1],[11,10,9,8,7,6,2,1],[0],[4,3,2],[4,3,2,1],[4,3,2],[4,3],[4,3],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_201

private lemma n_14B_202 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,6,0],[10,9,0],[11,4,0],[3,0],[7,6],[1,5],[5],[1],[2],[2],[3]] [[5],[7,4,3,2],[8,7,6,4,3,1],[10,9,8,7,6,2,1],[2,1],[0],[3,2],[3,2,1],[3,2],[3],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [6,7,8,9,10,11]) rfl (
    StepProof.c4 0 1 rfl (
    StepProof.sub (fun hs' => n_14B_200 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_201 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_203 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,6,0],[10,9,0],[4,0],[3,0],[7,6],[1,5],[5],[1],[2],[2]] [[5],[7,4,3,2],[8,7,6,4,3,1],[2,1],[2,1],[0],[2],[2,1],[2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [6,7,8,9,10]) rfl (
    StepProof.c4 0 1 rfl (
    StepProof.sub (fun hs' => n_14B_199 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_202 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_14B_204 : List Nat := [
  3,0,0,1,0,0,2,0,0,2,4,0,0,1,0,0,3,0,0,1,0,0,2,0,0,2,0,0,3,4,6,2,11,2,11,0,0,3,0,0,1,0,0,2,0,
  0,2,0,0,4,0,0,4,2,11,1,3,7,5,6,0,1,1,3,7,5,6,0,2,1,3,7,5,6,0,2,1,3,7,5,6,0,4,1,3,7,5,6,0,4,
  1,3,7,5,6,0,1,1,3,7,5,6,0,2,1,3,7,5,6,0,2,1,3,7,5,6,0,4,1,3,7,5,6,0,4,2,8,2,8,0,0,2,0,0,2,
  0,0,3,0,0,4,0,0,4,1,1,6,7,3,0,2,1,1,6,7,3,0,2,2,8,1,1,6,7,3,0,4,1,1,6,7,3,0,4,1,1,6,7,3,0,
  4,1,1,6,7,3,0,4,2,7,2,8,0,6,1,1,1,6,5,7,0,2,1,1,6,5,7,0,2,1,1,6,5,7,0,3,1,1,6,5,7,0,4,1,1,
  6,5,7,0,4,0,5,6,1,5,6,8,1,0,2,1,5,6,8,1,0,2,1,5,6,8,1,0,3,1,5,6,8,1,0,4,1,5,6,8,1,0,4,2,7,
  2,10,1,2,9,6,5,7,3,1,2,0,7,5,6,1,1,2,0,3,7,5,6,1,2,9,6,1,0,3,1,2,9,6,1,0,4,1,2,9,6,1,0,4,1,
  3,0,2,9,6,1,0,5,6,1,3,0,1,6,9,2,1,5,6,9,2,0,3,1,5,6,9,2,0,4,1,5,6,9,2,0,4,2,7,2,9,1,2,10,6,
  5,7,3,1,2,0,7,5,6,1,1,2,0,3,7,5,6,1,2,10,6,1,0,3,1,2,10,6,1,0,4,1,2,10,6,1,0,4,1,3,0,2,10,6,1,
  1,3,0,1,6,10,2,0,5,6,1,5,6,10,2,0,3,1,5,6,10,2,0,4,1,5,6,10,2,0,4,2,11,0,6,1,0,6,5,0,6,1,1,6,5,
  7,3,0,2,1,6,5,7,3,0,2,1,6,5,7,3,0,4,1,6,5,7,3,0,4,2,7,2,13,1,4,12,6,5,7,3,1,4,0,7,5,6,1,1,4,
  12,6,1,0,2,1,4,12,6,1,0,2,1,4,12,6,1,0,3,1,4,0,3,7,5,6,1,3,0,4,12,6,1,1,5,6,12,4,0,2,1,5,6,12,4,
  0,2,1,5,6,12,4,0,3,0,5,6,1,3,0,1,6,12,4,2,7,2,12,1,4,13,6,5,7,3,1,4,0,7,5,6,1,1,4,13,6,1,0,2,1,
  4,13,6,1,0,2,1,4,13,6,1,0,3,1,4,0,3,7,5,6,1,3,0,4,13,6,1,1,5,6,13,4,0,2,1,5,6,13,4,0,2,1,5,6,13,
  4,0,3,1,3,0,1,6,13,4,0,5,6]
private theorem hc_14B_204 : checkStream 14 300 11 [[4,3,2,1],[8,6,0],[10,9,0],[7,0],[0],[7,6],[1,5],[3,5],[1],[2],[2]] [[5],[7,4,3,2],[8,7,6,4,3,1],[6,4,2,1],[3,2,1],[0],[3,2],[2,1],[2],[],[]] s_14B_204 = some [] := by rfl
private lemma n_14B_204 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,6,0],[10,9,0],[7,0],[0],[7,6],[1,5],[3,5],[1],[2],[2]] [[5],[7,4,3,2],[8,7,6,4,3,1],[6,4,2,1],[3,2,1],[0],[3,2],[2,1],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_204

private def s_14B_205 : List Nat := [
  3,4,0,0,1,2,4,0,0,1,0,0,2,0,0,2,0,0,3,0,0,3,6,2,13,2,13,0,0,4,0,0,1,0,0,2,0,0,2,0,0,3,0,0,3,
  2,13,1,4,7,5,6,0,1,1,4,7,5,6,0,2,1,4,7,5,6,0,2,1,4,7,5,6,0,3,1,4,7,5,6,0,3,1,4,7,5,6,0,1,1,
  4,7,5,6,0,2,1,4,7,5,6,0,2,1,4,7,5,6,0,3,1,4,7,5,6,0,3,2,8,2,8,0,0,2,0,0,2,0,0,3,0,0,3,0,0,
  4,1,1,6,7,4,0,2,1,1,6,7,4,0,2,1,1,6,7,4,0,3,1,1,6,7,4,0,3,2,8,2,7,2,8,0,6,1,1,1,6,5,7,0,2,
  1,1,6,5,7,0,2,1,1,6,5,7,0,3,1,1,6,5,7,0,3,1,1,6,5,7,0,4,0,5,6,1,5,6,8,1,0,2,1,5,6,8,1,0,2,
  1,5,6,8,1,0,3,1,5,6,8,1,0,3,1,5,6,8,1,0,4,2,7,2,10,1,2,9,6,5,7,4,1,2,0,7,5,6,1,1,2,0,4,7,5,
  6,1,2,9,6,1,0,3,1,2,9,6,1,0,3,1,2,9,6,1,0,4,1,4,0,2,9,6,1,0,5,6,1,4,0,1,6,9,2,1,5,6,9,2,0,
  3,1,5,6,9,2,0,3,1,5,6,9,2,0,4,2,7,2,9,1,2,10,6,5,7,4,1,2,0,7,5,6,1,1,2,0,4,7,5,6,1,2,10,6,1,
  0,3,1,2,10,6,1,0,3,1,2,10,6,1,0,4,1,4,0,2,10,6,1,1,4,0,1,6,10,2,0,5,6,1,5,6,10,2,0,3,1,5,6,10,2,
  0,3,1,5,6,10,2,0,4,2,7,2,12,1,3,11,6,5,7,4,1,3,0,7,5,6,1,1,3,11,6,1,0,2,1,3,11,6,1,0,2,1,3,0,4,
  7,5,6,1,3,11,6,1,0,4,1,4,0,3,11,6,1,1,5,6,11,3,0,2,1,5,6,11,3,0,2,0,5,6,1,4,0,1,6,11,3,1,5,6,11,
  3,0,4,2,7,2,11,1,3,12,6,5,7,4,1,3,0,7,5,6,1,1,3,12,6,1,0,2,1,3,12,6,1,0,2,1,3,0,4,7,5,6,1,3,12,
  6,1,0,4,1,4,0,3,12,6,1,1,5,6,12,3,0,2,1,5,6,12,3,0,2,1,4,0,1,6,12,3,0,5,6,1,5,6,12,3,0,4,2,13,0,
  6,1,0,6,5,0,6,1,1,6,5,7,4,0,2,1,6,5,7,4,0,2,1,6,5,7,4,0,3,1,6,5,7,4,0,3,0,0,1,0,0,2,0,0,2,
  0,0,3,0,0,3,4]
private theorem hc_14B_205 : checkStream 14 300 12 [[4,3,2,1],[8,6,0],[10,9,0],[11,0],[0],[7,6],[1,5],[5],[1],[2],[2],[3]] [[5],[7,4,3,2],[8,7,6,4,3,1],[10,9,8,7,6,4,2,1],[3,2,1],[0],[3,2],[3,2,1],[3,2],[3],[3],[]] s_14B_205 = some [] := by rfl
private lemma n_14B_205 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,6,0],[10,9,0],[11,0],[0],[7,6],[1,5],[5],[1],[2],[2],[3]] [[5],[7,4,3,2],[8,7,6,4,3,1],[10,9,8,7,6,4,2,1],[3,2,1],[0],[3,2],[3,2,1],[3,2],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_205

private lemma n_14B_206 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,6,0],[10,9,0],[0],[0],[7,6],[1,5],[5],[1],[2],[2]] [[5],[7,4,3,2],[8,7,6,4,3,1],[2,1],[2,1],[0],[2],[2,1],[2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,8,9,10]) rfl (
    StepProof.sub (fun hs' => n_14B_203 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.sub (fun hs' => n_14B_204 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_205 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_207 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,6,0],[9,0],[0],[0],[7,6],[1,5],[5],[1],[2]] [[5],[7,4,3,2],[8,7,6,4,3,1],[2,1],[2,1],[0],[2],[2,1],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14B_206 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14B_208 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,6,0],[0],[0],[0],[7,6],[1,5],[5],[1]] [[5],[7,4,3,2],[1],[1],[1],[0],[],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,6,7,8]) rfl (
    StepProof.sub (fun hs' => n_14B_186 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_194 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.sub (fun hs' => n_14B_198 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_207 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_209 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[6,0],[0],[0],[0],[7,6],[1,5],[5]] [[5],[4,3,2],[1],[1],[1],[0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 1) (by omega) (by decide) (cs := [7]) rfl (
    StepProof.c4 6 5 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_208 hcard hdegr hdeg3 hno44 hr3 hno hs')
    ))

private def s_14B_210 : List Nat := [
  3,0,2,0,0,0,2,0,0,1,0,0,1,4,0,0,2,0,0,1,0,0,1,0,0,3,4,7,2,9,0,3,2,0,3,2,1,3,2,6,5,7,1,2,9,
  0,10,4,6,0,2,3,2,8,0,1,7,1,1,7,0,2,3,9,1,1,0,3,9,10,4,1,1,7,0,2,3,9,13,0,8,1,1,8,1,7,0,2,3,1,
  8,1,0,2,3,9,1,8,6,2,3,0,4,1,8,1,0,2,3,9,1,5,7,0,2,3,9,1,2,0,3,9,10,4,1,2,3,0,4,10,9,8,0,1,7,
  1,1,7,0,2,3,9,1,1,0,3,9,10,4,1,1,7,0,2,3,9,1,1,7,0,3,2,6,2,9,6,0,2,3,2,8,0,1,7,1,1,0,3,9,11,
  4,1,1,7,0,2,3,9,1,1,7,0,2,3,9,13,0,8,1,1,8,1,7,0,2,3,1,8,6,2,3,0,4,1,8,1,0,2,3,9,1,8,1,0,2,
  3,9,1,2,0,3,9,11,4,1,5,7,0,2,3,9,1,2,3,0,4,11,9,8,0,1,7,1,1,0,3,9,11,4,1,1,7,0,2,3,9,1,1,7,0,
  2,3,9,1,1,7,0,3,2,6,9,6,0,2,3,2,8,0,1,7,1,6,5,7,1,0,4,1,6,5,7,1,0,4,1,1,7,0,2,3,9,1,1,7,0,
  2,3,9,2,8,0,1,7,1,1,7,0,3,2,6,1,1,0,2,6,10,4,1,1,7,0,2,3,9,1,1,7,0,2,3,9,2,8,0,1,7,1,1,0,2,
  6,11,4,1,1,7,0,3,2,6,1,1,7,0,2,3,9,1,1,7,0,2,3,9,1,5,7,0,2,3,9,1,5,7,0,2,3,9,2,8,1,1,7,5,6,
  2,3,1,1,7,5,6,2,3,1,1,7,6,2,0,4,1,1,7,6,2,0,4,8,9,0,3,2,2,9,0,10,4,1,3,2,6,7,1,8,1,3,2,6,7,
  1,8,2,9,1,3,2,6,7,1,8,1,3,2,6,7,1,8,1,3,2,6,7,1,8,1,3,2,6,7,1,8,1,5,6,2,3,0,1,2,6,0,2,3,1,
  2,0,3,9,7,1,0,2,3,1,5,7,9,3,0,4,1,5,7,9,3,0,4,8,1,1,7,5,6,2,3,0,1,7,1,1,7,9,3,0,4,1,1,7,9,
  3,0,4,1,1,7,9,3,2,6,8,1,5,6,2,3,0,4,1,5,6,2,3,0,4,12,0,7,1,0,7,5,0,7,1,1,7,5,6,2,0,3,1,7,5,
  6,2,0,4,1,7,5,6,2,0,4,12]
private theorem hc_14B_210 : checkStream 14 300 9 [[4,3,2,1],[8,7,0],[6,3,0],[2,0],[0],[7,6],[2,5],[1,5],[1]] [[5],[6,4,3,2],[4,1],[1],[2,1],[0],[1],[],[]] s_14B_210 = some [] := by rfl
private lemma n_14B_210 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,7,0],[6,3,0],[2,0],[0],[7,6],[2,5],[1,5],[1]] [[5],[6,4,3,2],[4,1],[1],[2,1],[0],[1],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_210

private def s_14B_211 : List Nat := [
  4,0,0,3,0,0,1,0,0,1,0,0,2,4,7,2,9,0,2,3,0,2,3,1,2,3,6,5,7,1,2,9,0,10,4,6,0,3,2,2,8,0,1,7,1,
  1,7,0,3,2,9,1,1,0,2,9,10,4,1,1,7,0,3,2,9,13,0,8,1,1,8,1,7,0,3,2,1,8,1,0,3,2,9,1,8,6,3,2,0,4,
  1,8,1,0,3,2,9,1,5,7,0,3,2,9,1,3,0,2,9,10,4,1,3,2,0,4,10,9,8,0,1,7,1,1,7,0,3,2,9,1,1,0,2,9,10,
  4,1,1,7,0,3,2,9,1,1,7,0,2,3,6,2,9,6,0,3,2,2,8,0,1,7,1,1,0,2,9,11,4,1,1,7,0,3,2,9,1,1,7,0,3,
  2,9,13,0,8,1,1,8,1,7,0,3,2,1,8,6,3,2,0,4,1,8,1,0,3,2,9,1,8,1,0,3,2,9,1,3,0,2,9,11,4,1,5,7,0,
  3,2,9,1,3,2,0,4,11,9,8,0,1,7,1,1,0,2,9,11,4,1,1,7,0,3,2,9,1,1,7,0,3,2,9,1,1,7,0,2,3,6,9,6,0,
  3,2,2,8,0,1,7,1,6,5,7,1,0,4,1,6,5,7,1,0,4,1,1,7,0,3,2,9,1,1,7,0,3,2,9,2,8,0,1,7,1,1,7,0,2,
  3,6,1,1,0,3,6,10,4,1,1,7,0,3,2,9,1,1,7,0,3,2,9,2,8,0,1,7,1,1,0,3,6,11,4,1,1,7,0,2,3,6,1,1,7,
  0,3,2,9,1,1,7,0,3,2,9,1,5,7,0,3,2,9,1,5,7,0,3,2,9,2,8,1,1,7,5,6,3,2,1,1,7,5,6,3,2,1,1,7,6,
  3,0,4,1,1,7,6,3,0,4,8,9,0,2,3,2,9,0,10,4,1,2,3,6,7,1,8,1,2,3,6,7,1,8,2,9,1,2,3,6,7,1,8,1,2,
  3,6,7,1,8,1,2,3,6,7,1,8,1,2,3,6,7,1,8,1,5,6,3,2,0,1,2,6,0,3,2,1,3,0,2,9,7,1,0,3,2,1,5,7,9,
  2,0,4,1,5,7,9,2,0,4,8,1,1,7,5,6,3,2,0,1,7,1,1,7,9,2,0,4,1,1,7,9,2,0,4,1,1,7,9,2,3,6,8,1,5,
  6,3,2,0,4,1,5,6,3,2,0,4,12,0,7,1,0,7,5,0,7,1,1,7,5,6,3,0,2,1,7,5,6,3,0,4,1,7,5,6,3,0,4,12]
private theorem hc_14B_211 : checkStream 14 300 10 [[4,3,2,1],[8,7,0],[9,3,0],[6,2,0],[0],[7,6],[3,5],[1,5],[1],[2]] [[5],[6,4,3,2],[8,7,6,4,1],[4,1],[3,2,1],[0],[2,1],[2],[2],[]] s_14B_211 = some [] := by rfl
private lemma n_14B_211 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,7,0],[9,3,0],[6,2,0],[0],[7,6],[3,5],[1,5],[1],[2]] [[5],[6,4,3,2],[8,7,6,4,1],[4,1],[3,2,1],[0],[2,1],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_211

private def s_14B_212 : List Nat := [
  4,0,0,1,0,0,1,0,0,2,0,0,3,9,0,2,3,1,2,3,0,1,7,5,1,2,3,0,4,6,5,2,9,0,2,3,1,8,1,7,5,6,4,6,1,
  5,7,1,8,9,2,1,4,0,2,9,8,1,1,5,7,1,0,2,9,1,5,7,1,0,2,3,2,11,0,6,4,0,6,5,1,6,4,0,3,2,9,1,6,5,
  7,1,0,3,1,6,4,0,1,8,9,10,0,3,2,1,3,0,2,9,8,1,2,10,0,8,9,1,3,2,0,4,6,11,1,3,2,0,1,8,9,1,3,2,0,
  4,6,11,1,5,7,1,0,2,9,13,0,6,4,0,6,5,1,6,4,0,3,2,9,1,6,5,7,1,0,2,1,6,5,7,1,0,3,0,6,4,1,6,4,0,
  1,8,9,0,2,3,2,9,6,2,12,0,9,2,1,9,2,0,4,6,5,1,9,11,4,6,0,1,1,9,11,4,0,2,3,1,9,2,3,0,6,4,12,1,4,
  11,9,2,0,1,1,4,11,9,2,0,1,1,4,11,9,2,0,3,1,5,7,1,0,2,9,1,5,7,1,0,2,9,7,1,5,6,4,11,9,2,2,8,0,7,
  1,1,7,5,6,4,0,3,1,7,1,0,3,2,9,1,7,1,0,3,2,9,2,13,0,6,4,1,6,5,7,1,0,2,1,6,4,11,9,2,3,0,6,4,1,
  6,4,0,3,2,9,1,5,6,4,0,2,3,1,5,6,4,0,2,9,1,5,6,4,0,2,9,0,5,6,9,6,2,7,0,5,6,2,8,0,7,1,1,1,7,
  5,6,0,3,1,1,7,5,6,0,4,1,7,1,0,3,2,9,1,7,1,0,3,2,9,1,5,6,4,0,2,3,2,11,0,4,6,0,7,1,1,7,5,6,0,
  2,3,1,4,6,0,3,2,9,1,4,6,0,3,2,9,1,5,6,0,3,2,9,1,5,6,0,3,2,9,2,10,0,3,2,1,3,0,4,6,7,1,1,3,0,
  1,7,6,4,2,10,0,12,9,2,10,2,8,0,6,4,0,6,5,1,6,5,7,1,0,3,0,6,4,1,6,4,0,3,2,9,1,6,4,0,3,2,9,1,5,
  7,1,0,2,3,2,7,2,11,0,6,4,1,4,6,5,7,0,1,1,4,6,5,7,0,3,1,6,4,0,3,2,9,1,6,4,0,3,2,9,1,5,6,11,4,
  0,1,1,5,6,4,0,2,3,0,5,6,1,5,6,4,0,2,9,1,5,6,4,0,2,9,1,5,7,1,0,2,9,1,5,7,1,0,2,9]
private theorem hc_14B_212 : checkStream 14 300 11 [[4,3,2,1],[8,7,0],[9,3,0],[10,2,0],[6,0],[7,6],[4,5],[1,5],[1],[2],[3]] [[5],[6,4,3,2],[8,7,6,4,1],[9,8,7,6,4,1],[3,2,1],[0],[3,2,1],[3,2],[3,2],[3],[]] s_14B_212 = some [] := by rfl
private lemma n_14B_212 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,7,0],[9,3,0],[10,2,0],[6,0],[7,6],[4,5],[1,5],[1],[2],[3]] [[5],[6,4,3,2],[8,7,6,4,1],[9,8,7,6,4,1],[3,2,1],[0],[3,2,1],[3,2],[3,2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_212

private def s_14B_213 : List Nat := [
  4,9,0,2,3,1,2,3,0,1,7,5,2,6,2,6,0,0,1,0,0,3,0,0,4,0,0,4,13,1,6,5,7,9,2,3,1,6,0,2,9,7,1,1,6,
  5,7,1,0,2,1,6,5,7,1,0,3,1,6,5,7,1,0,4,1,6,5,7,1,0,4,1,5,7,9,2,0,1,1,5,7,1,0,2,3,1,5,7,9,2,
  0,4,1,5,7,9,2,0,4,6,2,9,0,2,3,2,10,0,3,2,1,3,2,0,1,7,5,1,3,0,2,9,8,1,1,3,2,0,4,11,9,1,3,2,0,
  1,8,9,1,3,0,2,9,11,4,10,2,10,0,3,2,1,3,2,0,1,7,5,1,3,0,2,9,8,1,1,3,2,0,4,12,9,1,3,0,2,9,12,4,1,
  3,2,0,1,8,9,10,6,1,5,7,1,8,9,2,2,6,0,7,1,1,5,7,1,0,2,3,2,11,1,6,7,1,8,9,2,1,6,7,1,0,2,9,1,6,
  5,7,1,0,3,1,6,5,7,1,0,4,1,6,5,7,1,8,9,2,12,1,6,7,1,8,9,2,1,6,7,1,0,2,9,1,6,5,7,1,0,3,1,6,5,
  7,1,0,4,1,6,5,7,1,8,9,1,5,7,1,0,2,9,1,5,7,1,0,2,9,1,5,7,1,0,2,3,2,6,0,11,4,1,5,7,1,0,2,9,2,
  6,1,5,7,1,0,2,9,1,5,7,1,0,2,9,0,2,3,2,9,0,11,4,10,0,3,2,1,3,2,0,1,7,5,2,10,0,7,1,1,7,1,0,3,2,
  9,1,3,0,2,9,11,4,1,3,2,0,4,11,9,2,10,1,8,1,0,3,2,9,1,3,0,2,9,11,4,1,3,2,0,4,11,9,2,10,0,11,4,0,11,
  9,1,3,0,2,9,11,4,1,3,2,0,4,11,9,2,9,10,0,3,2,1,3,2,0,1,7,5,2,10,0,7,1,1,3,0,2,9,12,4,1,7,1,0,3,
  2,9,1,3,2,0,4,12,9,2,10,1,3,0,2,9,12,4,1,8,1,0,3,2,9,1,3,2,0,4,12,9,1,3,0,2,9,12,4,2,10,0,12,9,1,
  3,2,0,4,12,9,9]
private theorem hc_14B_213 : checkStream 14 300 12 [[4,3,2,1],[8,7,0],[9,3,0],[10,2,0],[11,0],[7,6],[5],[1,5],[1],[2],[3],[4]] [[5],[6,4,3,2],[8,7,6,4,1],[9,8,7,6,4,1],[10,9,8,7,6,3,2,1],[0],[4,3,2,1],[4,3,2],[4,3,2],[4,3],[4],[]] s_14B_213 = some [] := by rfl
private lemma n_14B_213 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,7,0],[9,3,0],[10,2,0],[11,0],[7,6],[5],[1,5],[1],[2],[3],[4]] [[5],[6,4,3,2],[8,7,6,4,1],[9,8,7,6,4,1],[10,9,8,7,6,3,2,1],[0],[4,3,2,1],[4,3,2],[4,3,2],[4,3],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_213

private lemma n_14B_214 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,7,0],[9,3,0],[10,2,0],[0],[7,6],[5],[1,5],[1],[2],[3]] [[5],[6,4,3,2],[8,7,6,4,1],[9,8,7,6,4,1],[3,2,1],[0],[3,2,1],[3,2],[3,2],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [6,7,8,9,10]) rfl (
    StepProof.sub (fun hs' => n_14B_212 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_213 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_215 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,7,0],[9,3,0],[2,0],[0],[7,6],[5],[1,5],[1],[2]] [[5],[6,4,3,2],[8,7,6,4,1],[1],[2,1],[0],[2,1],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,8,9]) rfl (
    StepProof.c4 2 0 rfl (
    StepProof.sub (fun hs' => n_14B_211 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_214 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_216 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,7,0],[3,0],[2,0],[0],[7,6],[5],[1,5],[1]] [[5],[6,4,3,2],[1],[1],[1],[0],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [4,6,7,8]) rfl (
    StepProof.c4 3 0 rfl (
    StepProof.sub (fun hs' => n_14B_210 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_215 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_14B_217 : List Nat := [
  3,0,0,2,0,0,2,0,0,1,0,0,1,3,4,0,0,2,0,0,1,0,0,1,0,0,3,0,0,3,7,2,11,0,4,2,0,4,2,1,4,2,6,5,7,
  1,2,11,0,9,3,6,0,2,4,2,8,0,1,7,1,1,7,0,2,4,11,1,1,0,4,11,9,3,1,1,7,0,2,4,11,13,0,8,1,1,8,1,0,2,
  4,11,1,8,6,2,4,0,3,1,8,1,7,0,2,4,1,8,1,0,2,4,11,1,5,7,0,2,4,11,1,2,0,4,11,9,3,1,2,4,0,3,9,11,8,
  0,1,7,1,1,7,0,2,4,11,1,1,0,4,11,9,3,1,1,7,0,2,4,11,1,1,7,0,4,2,6,2,11,6,0,2,4,2,8,0,1,7,1,1,0,
  4,11,10,3,1,1,7,0,2,4,11,1,1,7,0,2,4,11,13,0,8,1,1,8,6,2,4,0,3,1,8,1,0,2,4,11,1,8,1,7,0,2,4,1,8,
  1,0,2,4,11,1,2,0,4,11,10,3,1,5,7,0,2,4,11,1,2,4,0,3,10,11,8,0,1,7,1,1,0,4,11,10,3,1,1,7,0,2,4,11,1,
  1,7,0,2,4,11,1,1,7,0,4,2,6,11,6,0,2,4,2,8,0,1,7,1,6,5,7,1,0,3,1,6,5,7,1,0,3,1,1,7,0,2,4,11,1,
  1,7,0,2,4,11,2,8,0,1,7,1,1,7,0,4,2,6,1,1,0,2,6,9,3,1,1,7,0,2,4,11,1,1,7,0,2,4,11,2,8,0,1,7,1,
  1,0,2,6,10,3,1,1,7,0,4,2,6,1,1,7,0,2,4,11,1,1,7,0,2,4,11,1,5,7,0,2,4,11,1,5,7,0,2,4,11,2,8,1,1,
  7,5,6,2,4,1,1,7,6,2,0,3,1,1,7,6,2,0,3,1,1,7,5,6,2,4,8,11,0,4,2,2,11,0,9,3,1,4,2,6,7,1,8,1,4,
  2,6,7,1,8,2,11,1,4,2,6,7,1,8,1,4,2,6,7,1,8,1,4,2,6,7,1,8,1,4,2,6,7,1,8,1,5,6,2,4,0,1,1,5,6,
  2,4,0,3,1,5,6,2,4,0,3,2,6,0,2,4,1,2,0,4,11,7,1,1,5,7,11,4,0,3,1,5,7,11,4,0,3,0,2,4,8,1,1,7,5,
  6,2,4,1,1,7,11,4,0,3,1,1,7,11,4,0,3,0,1,7,1,1,7,11,4,2,6,8,12,0,7,1,0,7,5,0,7,1,1,7,5,6,2,0,3,
  1,7,5,6,2,0,3,1,7,5,6,2,0,4,12]
private theorem hc_14B_217 : checkStream 14 300 9 [[4,3,2,1],[8,7,0],[6,4,0],[0],[2,0],[7,6],[2,5],[1,5],[1]] [[5],[6,4,3,2],[3,1],[2,1],[1],[0],[1],[],[]] s_14B_217 = some [] := by rfl
private lemma n_14B_217 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,7,0],[6,4,0],[0],[2,0],[7,6],[2,5],[1,5],[1]] [[5],[6,4,3,2],[3,1],[2,1],[1],[0],[1],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_217

private def s_14B_218 : List Nat := [
  3,0,0,1,0,0,1,0,0,2,4,0,0,3,0,0,1,0,0,1,0,0,2,0,0,3,9,0,2,4,1,2,4,0,1,7,5,1,2,4,0,3,6,5,2,
  9,1,8,1,7,5,6,3,0,2,4,6,1,5,7,1,8,9,2,1,3,0,2,9,8,1,1,5,7,1,0,2,9,2,10,0,6,3,0,6,5,1,6,3,0,
  4,2,9,1,6,5,7,1,0,4,1,6,3,0,1,8,9,11,0,4,2,1,4,0,2,9,8,1,2,11,0,8,9,1,4,2,0,3,6,10,1,4,2,0,1,
  8,9,1,4,2,0,3,6,10,1,5,7,1,0,2,4,1,5,7,1,0,2,9,13,0,6,3,0,6,5,1,6,3,0,4,2,9,1,6,5,7,1,0,2,0,
  6,3,1,6,5,7,1,0,4,1,6,3,0,1,8,9,2,9,0,2,4,6,2,12,0,9,2,1,9,2,0,3,6,5,1,9,10,3,6,0,1,1,9,2,4,
  0,6,3,1,9,10,3,0,2,4,12,1,3,10,9,2,0,1,1,3,10,9,2,0,1,1,5,7,1,0,2,9,1,3,10,9,2,0,4,1,5,7,1,0,2,
  9,7,1,5,6,3,10,9,2,2,8,0,7,1,1,7,1,0,4,2,9,1,7,5,6,3,0,4,1,7,1,0,3,10,9,2,13,0,6,3,1,6,5,7,1,
  0,2,0,6,3,1,6,3,10,9,2,4,1,6,3,0,4,2,9,1,5,6,3,0,2,9,1,5,6,3,0,2,4,1,5,6,3,0,2,9,0,5,6,0,2,
  4,9,6,2,7,0,5,6,2,8,0,7,1,1,1,7,5,6,0,3,1,1,7,5,6,0,4,1,7,1,0,4,2,9,1,7,1,0,4,2,9,2,10,0,3,
  6,0,7,1,1,7,5,6,0,2,4,1,3,6,0,4,2,9,1,3,6,0,4,2,9,1,5,6,3,0,2,4,1,5,6,0,4,2,9,1,5,6,0,4,2,
  9,2,11,0,4,2,1,4,0,3,6,7,1,1,4,0,1,7,6,3,2,11,0,12,9,2,11,2,8,0,6,3,0,6,5,0,6,3,1,6,5,7,1,0,4,
  1,6,3,0,4,2,9,1,6,3,0,4,2,9,2,7,2,10,0,6,3,1,3,6,5,7,0,1,1,3,6,5,7,0,4,1,6,3,0,4,2,9,1,6,3,
  0,4,2,9,1,5,6,10,3,0,1,0,5,6,1,5,6,3,0,2,4,1,5,6,3,0,2,9,1,5,6,3,0,2,9,1,5,7,1,0,2,4,1,5,7,
  1,0,2,9,1,5,7,1,0,2,9]
private theorem hc_14B_218 : checkStream 14 300 10 [[4,3,2,1],[8,7,0],[9,4,0],[6,0],[2,0],[7,6],[3,5],[1,5],[1],[2]] [[5],[6,4,3,2],[8,7,6,3,1],[4,2,1],[3,1],[0],[2,1],[2],[2],[]] s_14B_218 = some [] := by rfl
private lemma n_14B_218 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,7,0],[9,4,0],[6,0],[2,0],[7,6],[3,5],[1,5],[1],[2]] [[5],[6,4,3,2],[8,7,6,3,1],[4,2,1],[3,1],[0],[2,1],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_218

private def s_14B_219 : List Nat := [
  7,2,9,0,2,4,0,2,4,1,2,4,6,5,7,1,2,9,0,10,3,6,0,4,2,2,8,0,1,7,1,1,7,0,4,2,9,1,1,0,2,9,10,3,1,
  1,7,0,3,10,9,13,0,8,1,1,8,1,7,0,3,10,1,8,1,0,4,2,9,1,8,6,4,2,0,3,1,8,1,0,3,10,9,1,5,7,0,4,2,9,
  1,4,0,2,9,10,3,1,4,2,0,3,10,9,8,0,1,7,1,1,7,0,4,2,9,1,1,0,2,9,10,3,1,1,7,0,3,10,9,1,1,7,0,2,4,
  6,2,9,6,0,4,2,2,8,0,1,7,1,1,0,2,9,11,3,1,1,7,0,4,2,9,1,1,7,0,3,11,9,13,0,8,1,1,8,1,7,0,3,11,1,
  8,6,4,2,0,3,1,8,1,0,4,2,9,1,8,1,0,3,11,9,1,4,0,2,9,11,3,1,5,7,0,4,2,9,1,4,2,0,3,11,9,8,0,1,7,
  1,1,0,2,9,11,3,1,1,7,0,4,2,9,1,1,7,0,3,11,9,1,1,7,0,2,4,6,9,6,0,4,2,2,8,0,1,7,1,6,5,7,1,0,3,
  1,6,5,7,1,0,3,1,1,7,0,4,2,9,1,1,7,0,4,2,9,2,8,0,1,7,1,1,7,0,2,4,6,1,1,0,4,6,10,3,1,1,7,0,4,
  2,9,1,1,7,0,4,2,9,2,8,0,1,7,1,1,0,4,6,11,3,1,1,7,0,2,4,6,1,1,7,0,4,2,9,1,1,7,0,4,2,9,1,5,7,
  0,4,2,9,1,5,7,0,4,2,9,2,8,1,1,7,5,6,4,2,1,1,7,5,6,4,2,1,1,7,6,4,0,3,1,1,7,6,4,0,3,8,9,0,2,
  4,2,9,0,10,3,1,2,4,6,7,1,8,1,2,4,6,7,1,8,2,9,1,2,4,6,7,1,8,1,2,4,6,7,1,8,1,2,4,6,7,1,8,1,2,
  4,6,7,1,8,1,5,6,4,2,0,1,2,6,0,4,2,1,4,0,2,9,7,1,0,4,2,1,5,7,9,2,0,3,1,5,7,9,2,0,3,8,1,1,7,
  5,6,4,2,0,1,7,1,1,7,9,2,0,3,1,1,7,9,2,0,3,1,1,7,9,2,4,6,8,1,5,6,4,2,0,3,1,5,6,4,2,0,3,12,0,
  7,1,0,7,5,0,7,1,1,7,5,6,4,0,2,1,7,5,6,4,0,3,1,7,5,6,4,0,3,12]
private theorem hc_14B_219 : checkStream 14 300 12 [[4,3,2,1],[8,7,0],[9,4,0],[11,10,0],[6,2,0],[7,6],[4,5],[1,5],[1],[2],[3],[3]] [[5],[6,4,3,2],[8,7,6,3,1],[9,8,7,6,4,2,1],[3,1],[0],[3,2,1],[3,2],[3,2],[3],[],[]] s_14B_219 = some [] := by rfl
private lemma n_14B_219 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,7,0],[9,4,0],[11,10,0],[6,2,0],[7,6],[4,5],[1,5],[1],[2],[3],[3]] [[5],[6,4,3,2],[8,7,6,3,1],[9,8,7,6,4,2,1],[3,1],[0],[3,2,1],[3,2],[3,2],[3],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_219

private def s_14B_220 : List Nat := [
  9,0,2,4,1,2,4,0,1,7,5,2,6,2,6,0,0,1,0,0,3,0,0,3,0,0,4,13,1,6,5,7,9,2,4,1,6,0,2,9,7,1,1,6,5,
  7,1,0,2,1,6,5,7,1,0,3,1,6,5,7,1,0,3,1,6,5,7,1,0,4,1,5,7,9,2,0,1,1,5,7,9,2,0,3,1,5,7,9,2,0,
  3,1,5,7,1,0,2,4,6,2,9,2,12,0,4,2,1,4,2,0,1,7,5,1,4,0,2,9,8,1,1,4,2,0,3,10,9,0,4,2,1,4,2,0,1,
  8,9,1,4,0,2,9,10,3,12,2,12,0,4,2,1,4,2,0,1,7,5,1,4,0,2,9,8,1,1,4,2,0,3,11,9,0,4,2,1,4,0,2,9,11,
  3,1,4,2,0,1,8,9,12,0,2,4,6,1,5,7,1,8,9,2,2,6,0,7,1,2,10,1,6,7,1,8,9,2,1,6,7,1,0,2,9,1,6,5,7,
  1,0,3,1,6,5,7,1,0,4,1,6,5,7,1,8,9,2,11,1,6,7,1,8,9,2,1,6,7,1,0,2,9,1,6,5,7,1,0,3,1,6,5,7,1,
  0,4,1,6,5,7,1,8,9,1,5,7,1,0,2,4,1,5,7,1,0,2,9,1,5,7,1,0,2,9,2,6,0,10,3,1,5,7,1,0,2,4,1,5,7,
  1,0,2,9,2,6,1,5,7,1,0,2,4,1,5,7,1,0,2,9,1,5,7,1,0,2,4,1,5,7,1,0,2,9,2,9,0,10,3,0,2,4,12,0,4,
  2,1,4,2,0,1,7,5,2,12,0,7,1,1,7,1,0,4,2,9,1,4,0,2,9,10,3,1,4,2,0,3,10,9,2,12,1,8,1,0,4,2,9,1,4,
  0,2,9,10,3,1,4,2,0,3,10,9,2,12,0,10,3,0,10,9,1,4,0,2,9,10,3,1,4,2,0,3,10,9,2,9,0,2,4,12,0,4,2,1,4,
  2,0,1,7,5,2,12,0,7,1,1,4,0,2,9,11,3,1,7,1,0,4,2,9,1,4,2,0,3,11,9,2,12,1,4,0,2,9,11,3,1,8,1,0,4,
  2,9,1,4,2,0,3,11,9,1,4,0,2,9,11,3,2,12,0,11,9,1,4,2,0,3,11,9,0,2,4,9]
private theorem hc_14B_220 : checkStream 14 300 13 [[4,3,2,1],[8,7,0],[9,4,0],[11,10,0],[12,2,0],[7,6],[5],[1,5],[1],[2],[3],[3],[4]] [[5],[6,4,3,2],[8,7,6,3,1],[9,8,7,6,4,2,1],[11,10,9,8,7,6,3,1],[0],[4,3,2,1],[4,3,2],[4,3,2],[4,3],[4],[4],[]] s_14B_220 = some [] := by rfl
private lemma n_14B_220 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,7,0],[9,4,0],[11,10,0],[12,2,0],[7,6],[5],[1,5],[1],[2],[3],[3],[4]] [[5],[6,4,3,2],[8,7,6,3,1],[9,8,7,6,4,2,1],[11,10,9,8,7,6,3,1],[0],[4,3,2,1],[4,3,2],[4,3,2],[4,3],[4],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_220

private lemma n_14B_221 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,7,0],[9,4,0],[11,10,0],[2,0],[7,6],[5],[1,5],[1],[2],[3],[3]] [[5],[6,4,3,2],[8,7,6,3,1],[9,8,7,6,4,2,1],[3,1],[0],[3,2,1],[3,2],[3,2],[3],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [6,7,8,9,10,11]) rfl (
    StepProof.sub (fun hs' => n_14B_219 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_220 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_222 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,7,0],[9,4,0],[10,0],[2,0],[7,6],[5],[1,5],[1],[2],[3]] [[5],[6,4,3,2],[8,7,6,3,1],[9,8,7,6,4,2,1],[3,1],[0],[3,2,1],[3,2],[3,2],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14B_221 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14B_223 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,7,0],[9,4,0],[0],[2,0],[7,6],[5],[1,5],[1],[2]] [[5],[6,4,3,2],[8,7,6,3,1],[2,1],[1],[0],[2,1],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,8,9]) rfl (
    StepProof.c4 0 2 rfl (
    StepProof.sub (fun hs' => n_14B_218 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_222 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_224 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,7,0],[4,0],[0],[2,0],[7,6],[5],[1,5],[1]] [[5],[6,4,3,2],[3,1],[2,1],[1],[0],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [6,7,8]) rfl (
    StepProof.sub (fun hs' => n_14B_217 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_223 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    ))

private def s_14B_225 : List Nat := [
  3,0,0,2,0,0,1,0,0,1,0,0,2,4,0,0,2,0,0,1,0,0,1,0,0,2,0,0,3,10,0,3,4,1,3,4,0,1,7,5,1,3,4,0,2,
  6,5,2,10,1,8,1,7,5,6,2,0,3,4,6,1,5,7,1,8,10,3,1,2,0,3,10,8,1,1,5,7,1,0,3,10,2,9,0,6,2,0,6,5,1,
  6,2,0,4,3,10,1,6,5,7,1,0,4,1,6,2,0,1,8,10,11,0,4,3,1,4,0,2,9,6,5,2,11,0,8,10,1,4,3,0,2,6,9,1,4,
  3,0,1,8,10,1,4,3,0,2,6,9,1,5,7,1,0,3,4,1,5,7,1,0,3,10,13,0,6,2,0,6,5,1,6,2,0,4,3,10,0,6,2,1,6,
  5,7,1,0,3,1,6,5,7,1,0,4,1,6,2,0,1,8,10,2,10,0,3,4,6,2,12,0,10,3,1,10,3,0,2,6,5,1,10,9,2,6,0,1,1,
  10,3,4,0,6,2,1,10,9,2,0,3,4,12,1,2,9,10,3,0,1,1,2,9,10,3,0,1,1,5,7,1,0,3,10,1,2,9,10,3,0,4,1,5,7,
  1,0,3,10,7,1,5,6,2,9,10,3,2,8,0,7,1,1,7,1,0,4,3,10,1,7,5,6,2,0,4,1,7,1,0,2,9,10,2,13,0,6,2,0,6,
  2,1,6,5,7,1,0,3,1,6,2,9,10,3,4,1,6,2,0,4,3,10,1,5,6,2,0,3,10,1,5,6,2,0,3,4,1,5,6,2,0,3,10,0,5,
  6,0,3,4,10,6,2,7,0,5,6,2,8,0,7,1,1,1,7,5,6,0,2,1,1,7,5,6,0,4,1,7,1,0,4,3,10,1,7,1,0,4,3,10,2,
  9,0,2,6,0,7,1,1,7,5,6,0,3,4,1,2,6,0,4,3,10,1,2,6,0,4,3,10,1,5,6,2,0,3,4,1,5,6,0,4,3,10,1,5,6,
  0,4,3,10,2,11,0,4,3,1,4,0,2,6,7,1,1,4,0,1,7,6,2,2,11,0,12,10,2,11,2,8,0,6,2,0,6,5,0,6,2,1,6,5,7,
  1,0,4,1,6,2,0,4,3,10,1,6,2,0,4,3,10,2,7,2,9,0,6,2,1,2,6,5,7,0,1,1,2,6,5,7,0,4,1,6,2,0,4,3,10,
  1,6,2,0,4,3,10,1,5,6,9,2,0,1,0,5,6,1,5,6,2,0,3,4,1,5,6,2,0,3,10,1,5,6,2,0,3,10,1,5,7,1,0,3,4,
  1,5,7,1,0,3,10,1,5,7,1,0,3,10]
private theorem hc_14B_225 : checkStream 14 300 10 [[4,3,2,1],[8,7,0],[9,6,0],[4,0],[3,0],[7,6],[2,5],[1,5],[1],[2]] [[5],[6,4,3,2],[8,7,4,3,1],[2,1],[2,1],[0],[1],[2],[2],[]] s_14B_225 = some [] := by rfl
private lemma n_14B_225 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,7,0],[9,6,0],[4,0],[3,0],[7,6],[2,5],[1,5],[1],[2]] [[5],[6,4,3,2],[8,7,4,3,1],[2,1],[2,1],[0],[1],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_225

private def s_14B_226 : List Nat := [
  3,4,0,0,2,0,0,1,0,0,1,0,0,2,0,0,3,0,0,3,4,6,2,8,2,8,0,0,1,0,0,2,0,0,3,0,0,3,0,0,4,0,0,4,2,
  8,1,1,7,5,6,0,2,1,1,7,5,6,0,3,1,1,7,5,6,0,3,1,1,7,5,6,0,4,1,1,7,5,6,0,4,1,1,7,5,6,0,2,1,1,
  7,5,6,0,3,1,1,7,5,6,0,3,1,1,7,5,6,0,4,1,1,7,5,6,0,4,2,8,2,8,0,0,2,0,0,3,0,0,3,0,0,4,0,0,4,
  2,8,1,1,7,6,2,0,3,1,1,7,6,2,0,3,1,1,7,6,2,0,4,1,1,7,6,2,0,4,1,1,7,6,2,0,3,1,1,7,6,2,0,3,1,
  1,7,6,2,0,4,1,1,7,6,2,0,4,2,8,0,6,2,0,6,5,0,6,2,1,6,5,7,1,0,3,1,6,5,7,1,0,3,1,6,5,7,1,0,4,
  1,6,5,7,1,0,4,2,7,2,9,0,6,2,1,2,6,5,7,0,1,1,2,6,5,7,0,3,1,2,6,5,7,0,3,1,2,6,5,7,0,4,1,2,6,
  5,7,0,4,1,5,6,9,2,0,1,0,5,6,1,5,6,9,2,0,3,1,5,6,9,2,0,3,1,5,6,9,2,0,4,1,5,6,9,2,0,4,2,7,2,
  11,1,3,10,6,5,7,1,1,3,10,6,2,0,1,1,3,0,7,5,6,2,1,3,0,1,7,5,6,1,3,10,6,2,0,4,1,3,10,6,2,0,4,1,5,
  6,10,3,0,1,1,1,0,3,10,6,2,0,5,6,1,1,0,2,6,10,3,1,5,6,10,3,0,4,1,5,6,10,3,0,4,2,7,2,10,1,3,11,6,5,
  7,1,1,3,11,6,2,0,1,1,3,0,7,5,6,2,1,3,0,1,7,5,6,1,3,11,6,2,0,4,1,3,11,6,2,0,4,1,5,6,11,3,0,1,1,
  1,0,3,11,6,2,1,1,0,2,6,11,3,0,5,6,1,5,6,11,3,0,4,1,5,6,11,3,0,4,2,7,2,13,1,4,12,6,5,7,1,1,4,12,6,
  2,0,1,1,4,0,7,5,6,2,1,4,12,6,2,0,3,1,4,12,6,2,0,3,1,4,0,1,7,5,6,1,5,6,12,4,0,1,1,1,0,4,12,6,2,
  1,5,6,12,4,0,3,1,5,6,12,4,0,3,0,5,6,1,1,0,2,6,12,4,2,7,2,12,1,4,13,6,5,7,1,1,4,13,6,2,0,1,1,4,0,
  7,5,6,2,1,4,13,6,2,0,3,1,4,13,6,2,0,3,1,4,0,1,7,5,6,1,5,6,13,4,0,1,1,1,0,4,13,6,2,1,5,6,13,4,0,
  3,1,5,6,13,4,0,3,1,1,0,2,6,13,4,0,5,6]
private theorem hc_14B_226 : checkStream 14 300 11 [[4,3,2,1],[8,7,0],[9,6,0],[10,0],[0],[7,6],[2,5],[1,5],[1],[2],[3]] [[5],[6,4,3,2],[8,7,4,3,1],[9,8,7,6,4,2,1],[3,2,1],[0],[3,1],[3,2],[3,2],[3],[]] s_14B_226 = some [] := by rfl
private lemma n_14B_226 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,7,0],[9,6,0],[10,0],[0],[7,6],[2,5],[1,5],[1],[2],[3]] [[5],[6,4,3,2],[8,7,4,3,1],[9,8,7,6,4,2,1],[3,2,1],[0],[3,1],[3,2],[3,2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_226

private lemma n_14B_227 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,7,0],[9,6,0],[0],[0],[7,6],[2,5],[1,5],[1],[2]] [[5],[6,4,3,2],[8,7,4,3,1],[2,1],[2,1],[0],[1],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,8,9]) rfl (
    StepProof.sub (fun hs' => n_14B_225 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_226 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_228 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,7,0],[6,0],[0],[0],[7,6],[2,5],[1,5],[1]] [[5],[6,4,3,2],[4,3,1],[2,1],[2,1],[0],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [7,8]) rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_227 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    ))

private def s_14B_229 : List Nat := [
  4,0,0,3,0,0,1,0,0,1,0,0,2,0,0,2,7,2,11,0,4,3,0,4,3,1,4,3,6,5,7,1,2,11,0,9,2,6,0,3,4,2,8,0,1,
  7,1,1,7,0,3,4,11,1,1,0,4,11,9,2,1,1,7,0,2,9,11,13,0,8,1,1,8,1,0,3,4,11,1,8,6,3,4,0,2,1,8,1,7,0,
  2,9,1,8,1,0,2,9,11,1,5,7,0,3,4,11,1,3,0,4,11,9,2,1,3,4,0,2,9,11,8,0,1,7,1,1,7,0,3,4,11,1,1,0,4,
  11,9,2,1,1,7,0,2,9,11,1,1,7,0,4,3,6,2,11,6,0,3,4,2,8,0,1,7,1,1,0,4,11,10,2,1,1,7,0,3,4,11,1,1,7,
  0,2,10,11,13,0,8,1,1,8,6,3,4,0,2,1,8,1,0,3,4,11,1,8,1,7,0,2,10,1,8,1,0,2,10,11,1,3,0,4,11,10,2,1,5,
  7,0,3,4,11,1,3,4,0,2,10,11,8,0,1,7,1,1,0,4,11,10,2,1,1,7,0,3,4,11,1,1,7,0,2,10,11,1,1,7,0,4,3,6,11,
  6,0,3,4,2,8,0,1,7,1,6,5,7,1,0,2,1,6,5,7,1,0,2,1,1,7,0,3,4,11,1,1,7,0,3,4,11,2,8,0,1,7,1,1,7,
  0,4,3,6,1,1,0,3,6,9,2,1,1,7,0,3,4,11,1,1,7,0,3,4,11,2,8,0,1,7,1,1,0,3,6,10,2,1,1,7,0,4,3,6,1,
  1,7,0,3,4,11,1,1,7,0,3,4,11,1,5,7,0,3,4,11,1,5,7,0,3,4,11,2,8,1,1,7,5,6,3,4,1,1,7,6,3,0,2,1,1,
  7,6,3,0,2,1,1,7,5,6,3,4,8,11,0,4,3,2,11,0,9,2,1,4,3,6,7,1,8,1,4,3,6,7,1,8,2,11,1,4,3,6,7,1,8,
  1,4,3,6,7,1,8,1,4,3,6,7,1,8,1,4,3,6,7,1,8,1,5,6,3,4,0,1,1,5,6,3,4,0,2,1,5,6,3,4,0,2,2,6,0,
  3,4,1,3,0,4,11,7,1,1,5,7,11,4,0,2,1,5,7,11,4,0,2,0,3,4,8,1,1,7,5,6,3,4,1,1,7,11,4,0,2,1,1,7,11,
  4,0,2,0,1,7,1,1,7,11,4,3,6,8,12,0,7,1,0,7,5,0,7,1,1,7,5,6,3,0,2,1,7,5,6,3,0,2,1,7,5,6,3,0,4,
  12]
private theorem hc_14B_229 : checkStream 14 300 11 [[4,3,2,1],[8,7,0],[10,9,0],[6,4,0],[3,0],[7,6],[3,5],[1,5],[1],[2],[2]] [[5],[6,4,3,2],[8,7,6,4,3,1],[2,1],[2,1],[0],[2,1],[2],[2],[],[]] s_14B_229 = some [] := by rfl
private lemma n_14B_229 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,7,0],[10,9,0],[6,4,0],[3,0],[7,6],[3,5],[1,5],[1],[2],[2]] [[5],[6,4,3,2],[8,7,6,4,3,1],[2,1],[2,1],[0],[2,1],[2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_229

private def s_14B_230 : List Nat := [
  7,2,11,0,3,4,0,3,4,1,3,4,6,5,7,1,2,11,0,9,2,6,0,4,3,2,8,0,1,7,1,1,7,0,4,3,11,1,1,0,3,11,9,2,1,
  1,7,0,2,9,11,13,0,8,1,1,8,1,0,4,3,11,1,8,6,4,3,0,2,1,8,1,7,0,2,9,1,8,1,0,2,9,11,1,5,7,0,4,3,11,
  1,4,0,3,11,9,2,1,4,3,0,2,9,11,8,0,1,7,1,1,7,0,4,3,11,1,1,0,3,11,9,2,1,1,7,0,2,9,11,1,1,7,0,3,4,
  6,2,11,6,0,4,3,2,8,0,1,7,1,1,0,3,11,10,2,1,1,7,0,4,3,11,1,1,7,0,2,10,11,13,0,8,1,1,8,6,4,3,0,2,1,
  8,1,0,4,3,11,1,8,1,7,0,2,10,1,8,1,0,2,10,11,1,4,0,3,11,10,2,1,5,7,0,4,3,11,1,4,3,0,2,10,11,8,0,1,7,
  1,1,0,3,11,10,2,1,1,7,0,4,3,11,1,1,7,0,2,10,11,1,1,7,0,3,4,6,11,6,0,4,3,2,8,0,1,7,1,6,5,7,1,0,2,
  1,6,5,7,1,0,2,1,1,7,0,4,3,11,1,1,7,0,4,3,11,2,8,0,1,7,1,1,7,0,3,4,6,1,1,0,4,6,9,2,1,1,7,0,4,
  3,11,1,1,7,0,4,3,11,2,8,0,1,7,1,1,0,4,6,10,2,1,1,7,0,3,4,6,1,1,7,0,4,3,11,1,1,7,0,4,3,11,1,5,7,
  0,4,3,11,1,5,7,0,4,3,11,2,8,1,1,7,5,6,4,3,1,1,7,6,4,0,2,1,1,7,6,4,0,2,1,1,7,5,6,4,3,8,11,0,3,
  4,2,11,0,9,2,1,3,4,6,7,1,8,1,3,4,6,7,1,8,2,11,1,3,4,6,7,1,8,1,3,4,6,7,1,8,1,3,4,6,7,1,8,1,3,
  4,6,7,1,8,1,5,6,4,3,0,1,1,5,6,4,3,0,2,1,5,6,4,3,0,2,2,6,0,4,3,1,4,0,3,11,7,1,1,5,7,11,3,0,2,
  1,5,7,11,3,0,2,0,4,3,8,1,1,7,5,6,4,3,1,1,7,11,3,0,2,1,1,7,11,3,0,2,0,1,7,1,1,7,11,3,4,6,8,12,0,
  7,1,0,7,5,0,7,1,1,7,5,6,4,0,2,1,7,5,6,4,0,2,1,7,5,6,4,0,3,12]
private theorem hc_14B_230 : checkStream 14 300 12 [[4,3,2,1],[8,7,0],[10,9,0],[11,4,0],[6,3,0],[7,6],[4,5],[1,5],[1],[2],[2],[3]] [[5],[6,4,3,2],[8,7,6,4,3,1],[10,9,8,7,6,2,1],[2,1],[0],[3,2,1],[3,2],[3,2],[3],[3],[]] s_14B_230 = some [] := by rfl
private lemma n_14B_230 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,7,0],[10,9,0],[11,4,0],[6,3,0],[7,6],[4,5],[1,5],[1],[2],[2],[3]] [[5],[6,4,3,2],[8,7,6,4,3,1],[10,9,8,7,6,2,1],[2,1],[0],[3,2,1],[3,2],[3,2],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_230

private def s_14B_231 : List Nat := [
  11,0,3,4,1,3,4,0,1,7,5,2,6,2,6,0,0,1,0,0,2,0,0,2,0,0,4,13,1,6,5,7,11,3,4,1,6,0,3,11,7,1,1,6,5,
  7,1,0,2,1,6,5,7,1,0,2,1,6,5,7,1,0,3,1,6,5,7,1,0,4,1,5,7,11,3,0,1,1,5,7,11,3,0,2,1,5,7,11,3,0,
  2,1,5,7,1,0,3,4,6,2,11,2,12,0,4,3,1,4,3,0,1,7,5,1,4,0,3,11,8,1,1,4,3,0,2,9,11,1,4,3,0,1,8,11,1,
  4,0,3,11,9,2,0,4,3,12,2,12,0,4,3,1,4,3,0,1,7,5,1,4,0,3,11,8,1,1,4,3,0,2,10,11,1,4,0,3,11,10,2,1,4,
  3,0,1,8,11,0,4,3,12,0,3,4,6,1,5,7,1,8,11,3,2,6,0,7,1,2,9,1,6,7,1,8,11,3,1,6,7,1,0,3,11,1,6,5,7,
  1,0,2,1,6,5,7,1,0,4,1,6,5,7,1,8,11,2,10,1,6,7,1,8,11,3,1,6,7,1,0,3,11,1,6,5,7,1,0,2,1,6,5,7,1,
  0,4,1,6,5,7,1,8,11,1,5,7,1,0,3,4,1,5,7,1,0,3,11,1,5,7,1,0,3,11,2,6,0,9,2,1,5,7,1,0,3,4,1,5,7,
  1,0,3,11,2,6,1,5,7,1,0,3,4,1,5,7,1,0,3,11,1,5,7,1,0,3,4,1,5,7,1,0,3,11,2,11,0,9,2,0,3,4,12,0,4,
  3,1,4,3,0,1,7,5,2,12,0,7,1,1,7,1,0,4,3,11,1,4,0,3,11,9,2,1,4,3,0,2,9,11,2,12,1,8,1,0,4,3,11,1,4,
  0,3,11,9,2,1,4,3,0,2,9,11,2,12,0,9,2,0,9,11,1,4,0,3,11,9,2,1,4,3,0,2,9,11,2,11,0,3,4,12,0,4,3,1,4,
  3,0,1,7,5,2,12,0,7,1,1,4,0,3,11,10,2,1,7,1,0,4,3,11,1,4,3,0,2,10,11,2,12,1,4,0,3,11,10,2,1,8,1,0,4,
  3,11,1,4,3,0,2,10,11,1,4,0,3,11,10,2,2,12,0,10,11,1,4,3,0,2,10,11,0,3,4,11]
private theorem hc_14B_231 : checkStream 14 300 13 [[4,3,2,1],[8,7,0],[10,9,0],[11,4,0],[12,3,0],[7,6],[5],[1,5],[1],[2],[2],[3],[4]] [[5],[6,4,3,2],[8,7,6,4,3,1],[10,9,8,7,6,2,1],[11,10,9,8,7,6,2,1],[0],[4,3,2,1],[4,3,2],[4,3,2],[4,3],[4,3],[4],[]] s_14B_231 = some [] := by rfl
private lemma n_14B_231 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[8,7,0],[10,9,0],[11,4,0],[12,3,0],[7,6],[5],[1,5],[1],[2],[2],[3],[4]] [[5],[6,4,3,2],[8,7,6,4,3,1],[10,9,8,7,6,2,1],[11,10,9,8,7,6,2,1],[0],[4,3,2,1],[4,3,2],[4,3,2],[4,3],[4,3],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_231

private lemma n_14B_232 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,7,0],[10,9,0],[11,4,0],[3,0],[7,6],[5],[1,5],[1],[2],[2],[3]] [[5],[6,4,3,2],[8,7,6,4,3,1],[10,9,8,7,6,2,1],[2,1],[0],[3,2,1],[3,2],[3,2],[3],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [6,7,8,9,10,11]) rfl (
    StepProof.sub (fun hs' => n_14B_230 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_231 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_233 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,7,0],[10,9,0],[4,0],[3,0],[7,6],[5],[1,5],[1],[2],[2]] [[5],[6,4,3,2],[8,7,6,4,3,1],[2,1],[2,1],[0],[2,1],[2],[2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [6,7,8,9,10]) rfl (
    StepProof.sub (fun hs' => n_14B_229 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_232 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_14B_234 : List Nat := [
  3,0,0,1,0,0,1,0,0,2,0,0,2,4,0,0,3,0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,4,6,2,8,2,8,0,0,1,0,0,2,0,
  0,2,0,0,3,0,0,4,0,0,4,2,8,1,1,7,5,6,0,2,1,1,7,5,6,0,2,1,1,7,5,6,0,3,1,1,7,5,6,0,4,1,1,7,5,
  6,0,4,1,1,7,5,6,0,2,1,1,7,5,6,0,2,1,1,7,5,6,0,3,1,1,7,5,6,0,4,1,1,7,5,6,0,4,2,8,2,8,0,0,2,
  0,0,2,0,0,3,0,0,4,0,0,4,1,1,7,6,3,0,2,1,1,7,6,3,0,2,2,8,1,1,7,6,3,0,4,1,1,7,6,3,0,4,1,1,7,
  6,3,0,4,1,1,7,6,3,0,4,2,8,0,6,3,0,6,5,1,6,5,7,1,0,2,1,6,5,7,1,0,2,0,6,3,1,6,5,7,1,0,4,1,6,
  5,7,1,0,4,2,7,2,10,1,2,9,6,5,7,1,1,2,9,6,3,0,1,1,2,0,1,7,5,6,1,2,0,7,5,6,3,1,2,9,6,3,0,4,1,
  2,9,6,3,0,4,1,5,6,9,2,0,1,0,5,6,1,1,0,3,6,9,2,1,1,0,2,9,6,3,1,5,6,9,2,0,4,1,5,6,9,2,0,4,2,
  7,2,9,1,2,10,6,5,7,1,1,2,10,6,3,0,1,1,2,0,1,7,5,6,1,2,0,7,5,6,3,1,2,10,6,3,0,4,1,2,10,6,3,0,4,
  1,5,6,10,2,0,1,1,1,0,3,6,10,2,0,5,6,1,1,0,2,10,6,3,1,5,6,10,2,0,4,1,5,6,10,2,0,4,2,7,2,11,0,6,3,
  1,3,6,5,7,0,1,1,3,6,5,7,0,2,1,3,6,5,7,0,2,1,3,6,5,7,0,4,1,3,6,5,7,0,4,1,5,6,11,3,0,1,1,5,6,
  11,3,0,2,1,5,6,11,3,0,2,0,5,6,1,5,6,11,3,0,4,1,5,6,11,3,0,4,2,7,2,13,1,4,12,6,5,7,1,1,4,12,6,3,0,
  1,1,4,12,6,3,0,2,1,4,12,6,3,0,2,1,4,0,7,5,6,3,1,4,0,1,7,5,6,1,5,6,12,4,0,1,1,5,6,12,4,0,2,1,5,
  6,12,4,0,2,1,1,0,4,12,6,3,0,5,6,1,1,0,3,6,12,4,2,7,2,12,1,4,13,6,5,7,1,1,4,13,6,3,0,1,1,4,13,6,3,
  0,2,1,4,13,6,3,0,2,1,4,0,7,5,6,3,1,4,0,1,7,5,6,1,5,6,13,4,0,1,1,5,6,13,4,0,2,1,5,6,13,4,0,2,1,
  1,0,4,13,6,3,1,1,0,3,6,13,4,0,5,6]
private theorem hc_14B_234 : checkStream 14 300 11 [[4,3,2,1],[8,7,0],[10,9,0],[6,0],[0],[7,6],[3,5],[1,5],[1],[2],[2]] [[5],[6,4,3,2],[8,7,6,4,3,1],[4,2,1],[3,2,1],[0],[2,1],[2],[2],[],[]] s_14B_234 = some [] := by rfl
private lemma n_14B_234 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,7,0],[10,9,0],[6,0],[0],[7,6],[3,5],[1,5],[1],[2],[2]] [[5],[6,4,3,2],[8,7,6,4,3,1],[4,2,1],[3,2,1],[0],[2,1],[2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_234

private def s_14B_235 : List Nat := [
  3,4,2,4,0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,0,0,3,6,2,8,2,8,0,0,1,0,0,2,0,0,2,0,0,3,0,0,3,0,0,4,
  2,8,1,1,7,5,6,0,2,1,1,7,5,6,0,2,1,1,7,5,6,0,3,1,1,7,5,6,0,3,1,1,7,5,6,0,4,1,1,7,5,6,0,2,1,
  1,7,5,6,0,2,1,1,7,5,6,0,3,1,1,7,5,6,0,3,1,1,7,5,6,0,4,2,8,2,8,0,0,2,0,0,2,0,0,3,0,0,3,0,0,
  4,1,1,7,6,4,0,2,1,1,7,6,4,0,2,1,1,7,6,4,0,3,1,1,7,6,4,0,3,2,8,2,8,0,6,4,0,6,5,1,6,5,7,1,0,
  2,1,6,5,7,1,0,2,1,6,5,7,1,0,3,1,6,5,7,1,0,3,0,6,4,2,7,2,10,1,2,9,6,5,7,1,1,2,9,6,4,0,1,1,2,
  0,1,7,5,6,1,2,9,6,4,0,3,1,2,9,6,4,0,3,1,2,0,7,5,6,4,1,5,6,9,2,0,1,0,5,6,1,1,0,4,6,9,2,1,5,
  6,9,2,0,3,1,5,6,9,2,0,3,1,1,0,2,9,6,4,2,7,2,9,1,2,10,6,5,7,1,1,2,10,6,4,0,1,1,2,0,1,7,5,6,1,
  2,10,6,4,0,3,1,2,10,6,4,0,3,1,2,0,7,5,6,4,1,5,6,10,2,0,1,1,1,0,4,6,10,2,0,5,6,1,5,6,10,2,0,3,1,
  5,6,10,2,0,3,1,1,0,2,10,6,4,2,7,2,12,1,3,11,6,5,7,1,1,3,11,6,4,0,1,1,3,11,6,4,0,2,1,3,11,6,4,0,2,
  1,3,0,1,7,5,6,1,3,0,7,5,6,4,1,5,6,11,3,0,1,1,5,6,11,3,0,2,1,5,6,11,3,0,2,0,5,6,1,1,0,4,6,11,3,
  1,1,0,3,11,6,4,2,7,2,11,1,3,12,6,5,7,1,1,3,12,6,4,0,1,1,3,12,6,4,0,2,1,3,12,6,4,0,2,1,3,0,1,7,5,
  6,1,3,0,7,5,6,4,1,5,6,12,3,0,1,1,5,6,12,3,0,2,1,5,6,12,3,0,2,1,1,0,4,6,12,3,0,5,6,1,1,0,3,12,6,
  4,2,7,2,13,0,6,4,1,4,6,5,7,0,1,1,4,6,5,7,0,2,1,4,6,5,7,0,2,1,4,6,5,7,0,3,1,4,6,5,7,0,3,1,5,
  6,13,4,0,1,1,5,6,13,4,0,2,1,5,6,13,4,0,2,1,5,6,13,4,0,3,1,5,6,13,4,0,3,0,5,6,0,0,1,0,0,1,0,0,2,
  0,0,2,0,0,3,0,0,3,4]
private theorem hc_14B_235 : checkStream 14 300 12 [[4,3,2,1],[8,7,0],[10,9,0],[11,0],[0],[7,6],[5],[1,5],[1],[2],[2],[3]] [[5],[6,4,3,2],[8,7,6,4,3,1],[10,9,8,7,6,4,2,1],[3,2,1],[0],[3,2,1],[3,2],[3,2],[3],[3],[]] s_14B_235 = some [] := by rfl
private lemma n_14B_235 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[8,7,0],[10,9,0],[11,0],[0],[7,6],[5],[1,5],[1],[2],[2],[3]] [[5],[6,4,3,2],[8,7,6,4,3,1],[10,9,8,7,6,4,2,1],[3,2,1],[0],[3,2,1],[3,2],[3,2],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_235

private lemma n_14B_236 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[8,7,0],[10,9,0],[0],[0],[7,6],[5],[1,5],[1],[2],[2]] [[5],[6,4,3,2],[8,7,6,4,3,1],[2,1],[2,1],[0],[2,1],[2],[2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,8,9,10]) rfl (
    StepProof.sub (fun hs' => n_14B_233 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_234 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_235 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_237 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[8,7,0],[9,0],[0],[0],[7,6],[5],[1,5],[1],[2]] [[5],[6,4,3,2],[8,7,6,4,3,1],[2,1],[2,1],[0],[2,1],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14B_236 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14B_238 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,7,0],[0],[0],[0],[7,6],[5],[1,5],[1]] [[5],[6,4,3,2],[1],[1],[1],[0],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,6,7,8]) rfl (
    StepProof.sub (fun hs' => n_14B_216 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_224 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_228 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_237 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma n_14B_239 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[7,0],[0],[0],[0],[7,6],[5],[1,5]] [[5],[6,4,3,2],[1],[1],[1],[0],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 1) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14B_238 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private def s_14B_240 : List Nat := [
  4,0,0,2,0,0,3,0,0,1,0,0,1,4,6,0,2,3,0,2,3,1,5,7,3,2,0,1,1,5,7,3,2,0,1,1,5,7,3,2,0,4,1,5,7,
  3,2,0,4,7,0,3,2,1,5,6,2,3,0,1,1,5,6,2,3,0,1,1,5,6,2,3,0,4,1,5,6,2,3,0,4,0,5,6,12,0,6,2,1,6,
  5,7,3,0,1,1,6,5,7,3,0,1,1,6,5,7,3,0,4,1,6,5,7,3,0,4,2,12]
private theorem hc_14B_240 : checkStream 14 300 10 [[4,3,2,1],[9,8,0],[6,3,0],[7,2,0],[0],[7,6],[2,5],[3,5],[1],[1]] [[5],[7,6,4,3,2],[4,1],[6,4,1],[3,2,1],[0],[3,1],[1],[],[]] s_14B_240 = some [] := by rfl
private lemma n_14B_240 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[9,8,0],[6,3,0],[7,2,0],[0],[7,6],[2,5],[3,5],[1],[1]] [[5],[7,6,4,3,2],[4,1],[6,4,1],[3,2,1],[0],[3,1],[1],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_240

private def s_14B_241 : List Nat := [
  4,0,0,2,2,4,0,0,1,0,0,1,0,0,3,7,2,10,0,3,2,0,3,2,2,10,0,8,1,1,3,2,6,5,7,4,6,0,2,3,1,5,7,0,2,
  3,10,1,2,0,3,10,8,1,2,11,0,4,7,1,4,7,0,2,3,10,1,4,0,3,10,8,1,1,4,7,0,1,8,10,13,0,11,4,1,11,4,0,2,3,
  10,1,11,6,2,3,0,1,1,11,4,7,0,1,8,1,11,4,0,1,8,10,1,2,3,0,1,8,10,11,0,4,7,1,4,7,0,2,3,10,1,4,0,3,10,
  8,1,1,4,7,0,1,8,10,1,4,7,0,3,2,6,2,10,1,3,2,6,5,7,4,6,0,2,3,1,2,0,3,10,9,1,1,5,7,0,2,3,10,2,11,
  0,4,7,1,4,0,3,10,9,1,1,4,7,0,2,3,10,1,4,7,0,1,9,10,13,0,11,4,1,11,6,2,3,0,1,1,11,4,0,2,3,10,1,11,4,
  7,0,1,9,1,11,4,0,1,9,10,1,2,3,0,1,9,10,11,0,4,7,1,4,0,3,10,9,1,1,4,7,0,2,3,10,1,4,7,0,1,9,10,1,4,
  7,0,3,2,6,1,3,2,6,5,7,4,10,6,0,2,3,2,8,0,6,2,1,6,5,7,4,0,1,1,6,2,3,0,7,4,1,6,5,7,0,3,10,1,6,
  5,7,0,3,10,2,8,1,1,9,6,5,7,4,1,1,0,4,7,5,6,1,1,9,6,2,0,4,1,1,9,6,2,3,10,1,1,9,6,2,3,10,2,11,0,
  4,7,1,6,5,7,4,0,1,1,6,5,7,4,0,1,1,4,7,0,2,3,10,1,4,7,0,2,3,10,1,5,7,0,2,3,10,1,5,7,0,2,3,10,2,
  11,1,4,7,5,6,2,3,1,4,7,6,2,0,1,1,4,7,6,2,0,1,1,4,7,5,6,2,3,11,10,0,3,2,2,10,0,8,1,1,3,2,6,7,4,
  11,1,3,2,6,7,4,11,2,10,1,3,2,6,7,4,11,1,3,2,6,7,4,11,1,3,2,6,7,4,11,1,3,2,6,7,4,11,1,5,6,2,3,0,1,
  1,5,6,2,3,0,1,2,6,0,2,3,1,5,7,10,3,0,1,1,5,7,10,3,0,1,0,2,3,1,2,0,3,10,7,4,10,0,3,2,1,7,5,6,2,
  0,1,1,7,5,6,2,0,1,0,7,4,1,3,0,4,7,5,6,12,0,6,2,1,6,5,7,4,0,1,1,6,5,7,4,0,1,1,6,2,3,10,7,4,1,
  6,2,0,4,7,10,1,5,6,2,3,0,4,12,0,7,4,0,7,5,1,7,5,6,2,0,1,1,7,5,6,2,0,1,1,7,5,6,2,0,3,0,7,4,12,
  0,0,1,0,0,1,0,0,3,4,7,2,7,0,0,2,0,0,1,0,0,1,0,0,3,0,0,4,0,0,4,13,2,13,0,0,2,0,0,1,0,0,1,0,0,
  3,0,0,4,0,0,4,0,7,5,1,7,5,6,2,0,1,1,7,5,6,2,0,1,1,7,5,6,2,0,3,1,7,5,6,2,0,4,1,7,5,6,2,0,4,
  2,7,1,5,6,2,3,0,1,1,5,6,2,3,0,1,2,10,0,3,2,1,7,5,6,2,0,1,1,7,5,6,2,0,1,1,7,5,6,2,0,4,1,7,5,
  6,2,0,4,13,0,10,3,1,10,7,6,2,0,1,1,10,7,6,2,0,1,1,10,7,6,2,0,4,1,10,7,6,2,0,4,1,5,6,2,3,0,4,1,5,
  6,2,3,0,4,13,2,13,0,0,1,0,0,1,0,0,3,0,0,4,0,0,4,1,7,5,6,2,0,1,1,7,5,6,2,0,1,1,7,5,6,2,0,3,1,
  7,5,6,2,0,4,1,7,5,6,2,0,4,1,5,6,2,3,0,1,1,5,6,2,3,0,1,2,6,0,2,3,1,5,7,10,3,0,1,1,5,7,10,3,0,
  1,0,2,3,1,5,7,10,3,0,4,1,5,7,10,3,0,4,7,1,5,6,2,3,0,4,1,5,6,2,3,0,4,0,5,6,1,5,6,2,3,0,4,1,5,
  6,2,3,0,4,7]
private theorem hc_14B_241 : checkStream 14 300 11 [[4,3,2,1],[9,8,0],[6,3,0],[10,2,0],[0],[7,6],[2,5],[5],[1],[1],[3]] [[5],[7,6,4,3,2],[4,1],[9,8,7,6,4,1],[3,2,1],[0],[3,1],[3,1],[3],[3],[]] s_14B_241 = some [] := by rfl
private lemma n_14B_241 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[9,8,0],[6,3,0],[10,2,0],[0],[7,6],[2,5],[5],[1],[1],[3]] [[5],[7,6,4,3,2],[4,1],[9,8,7,6,4,1],[3,2,1],[0],[3,1],[3,1],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_241

private lemma n_14B_242 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[9,8,0],[6,3,0],[2,0],[0],[7,6],[2,5],[5],[1],[1]] [[5],[7,6,4,3,2],[4,1],[1],[2,1],[0],[1],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,8,9]) rfl (
    StepProof.c4 2 0 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.sub (fun hs' => n_14B_240 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_241 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_14B_243 : List Nat := [
  4,0,0,3,0,0,2,0,0,1,0,0,1,4,6,0,3,2,0,3,2,1,5,7,2,3,0,1,1,5,7,2,3,0,1,1,5,7,2,3,0,4,1,5,7,
  2,3,0,4,7,0,2,3,1,5,6,3,2,0,1,1,5,6,3,2,0,1,1,5,6,3,2,0,4,1,5,6,3,2,0,4,0,5,6,12,0,6,3,1,6,
  5,7,2,0,1,1,6,5,7,2,0,1,1,6,5,7,2,0,4,1,6,5,7,2,0,4,2,12]
private theorem hc_14B_243 : checkStream 14 300 10 [[4,3,2,1],[9,8,0],[7,3,0],[6,2,0],[0],[7,6],[3,5],[2,5],[1],[1]] [[5],[7,6,4,3,2],[6,4,1],[4,1],[3,2,1],[0],[2,1],[1],[],[]] s_14B_243 = some [] := by rfl
private lemma n_14B_243 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[9,8,0],[7,3,0],[6,2,0],[0],[7,6],[3,5],[2,5],[1],[1]] [[5],[7,6,4,3,2],[6,4,1],[4,1],[3,2,1],[0],[2,1],[1],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_243

private def s_14B_244 : List Nat := [
  4,2,4,0,0,2,0,0,1,0,0,1,0,0,3,6,2,10,0,3,2,0,3,2,2,10,0,8,1,1,3,2,7,5,6,4,7,0,2,3,1,5,6,0,2,
  3,10,1,2,0,3,10,8,1,2,11,0,4,6,1,4,6,0,2,3,10,1,4,0,3,10,8,1,1,4,6,0,1,8,10,13,0,11,4,1,11,4,0,2,3,
  10,1,11,7,2,3,0,1,1,11,4,6,0,1,8,1,11,4,0,1,8,10,1,2,3,0,1,8,10,11,0,4,6,1,4,6,0,2,3,10,1,4,0,3,10,
  8,1,1,4,6,0,1,8,10,1,4,6,0,3,2,7,2,10,1,3,2,7,5,6,4,7,0,2,3,1,2,0,3,10,9,1,1,5,6,0,2,3,10,2,11,
  0,4,6,1,4,0,3,10,9,1,1,4,6,0,2,3,10,1,4,6,0,1,9,10,13,0,11,4,1,11,7,2,3,0,1,1,11,4,0,2,3,10,1,11,4,
  6,0,1,9,1,11,4,0,1,9,10,1,2,3,0,1,9,10,11,0,4,6,1,4,0,3,10,9,1,1,4,6,0,2,3,10,1,4,6,0,1,9,10,1,4,
  6,0,3,2,7,1,3,2,7,5,6,4,10,7,0,2,3,2,8,0,7,2,1,7,5,6,4,0,1,1,7,2,3,0,6,4,1,7,5,6,0,3,10,1,7,
  5,6,0,3,10,2,8,1,1,9,7,5,6,4,1,1,0,4,6,5,7,1,1,9,7,2,0,4,1,1,9,7,2,3,10,1,1,9,7,2,3,10,2,11,0,
  4,6,1,7,5,6,4,0,1,1,7,5,6,4,0,1,1,4,6,0,2,3,10,1,4,6,0,2,3,10,1,5,6,0,2,3,10,1,5,6,0,2,3,10,2,
  11,1,4,6,5,7,2,3,1,4,6,7,2,0,1,1,4,6,7,2,0,1,1,4,6,5,7,2,3,11,10,0,3,2,2,10,0,8,1,1,3,2,7,6,4,
  11,1,3,2,7,6,4,11,2,10,1,3,2,7,6,4,11,1,3,2,7,6,4,11,1,3,2,7,6,4,11,1,3,2,7,6,4,11,1,5,7,2,3,0,1,
  1,5,7,2,3,0,1,2,7,0,2,3,1,5,6,10,3,0,1,1,5,6,10,3,0,1,0,2,3,1,2,0,3,10,6,4,10,0,3,2,1,6,5,7,2,
  0,1,1,6,5,7,2,0,1,0,6,4,1,3,0,4,6,5,7,12,0,7,2,1,7,5,6,4,0,1,1,7,5,6,4,0,1,1,7,2,3,10,6,4,1,
  7,2,0,4,6,10,1,5,7,2,3,0,4,12,0,6,4,0,6,5,1,6,5,7,2,0,1,1,6,5,7,2,0,1,1,6,5,7,2,0,3,0,6,4,12,
  0,0,2,0,0,1,0,0,1,0,0,3,4,6,2,6,0,0,2,0,0,1,0,0,1,0,0,3,0,0,4,0,0,4,13,2,13,0,0,2,0,0,1,0,0,
  1,0,0,3,0,0,4,0,0,4,0,6,5,1,6,5,7,2,0,1,1,6,5,7,2,0,1,1,6,5,7,2,0,3,1,6,5,7,2,0,4,1,6,5,7,
  2,0,4,2,6,1,5,7,2,3,0,1,1,5,7,2,3,0,1,2,10,0,3,2,1,6,5,7,2,0,1,1,6,5,7,2,0,1,1,6,5,7,2,0,4,
  1,6,5,7,2,0,4,13,0,10,3,1,10,6,7,2,0,1,1,10,6,7,2,0,1,1,10,6,7,2,0,4,1,10,6,7,2,0,4,1,5,7,2,3,0,
  4,1,5,7,2,3,0,4,13,2,13,0,0,1,0,0,1,0,0,3,0,0,4,0,0,4,1,6,5,7,2,0,1,1,6,5,7,2,0,1,1,6,5,7,2,
  0,3,1,6,5,7,2,0,4,1,6,5,7,2,0,4,1,5,7,2,3,0,1,1,5,7,2,3,0,1,2,6,1,5,7,2,3,0,4,1,5,7,2,3,0,
  4,7,0,2,3,1,5,6,10,3,0,1,1,5,6,10,3,0,1,0,2,3,1,5,6,10,3,0,4,1,5,6,10,3,0,4,0,5,6,1,5,7,2,3,0,
  4,1,5,7,2,3,0,4,6]
private theorem hc_14B_244 : checkStream 14 300 11 [[4,3,2,1],[9,8,0],[7,3,0],[10,2,0],[0],[7,6],[5],[2,5],[1],[1],[3]] [[5],[7,6,4,3,2],[6,4,1],[9,8,7,6,4,1],[3,2,1],[0],[3,2,1],[3,1],[3],[3],[]] s_14B_244 = some [] := by rfl
private lemma n_14B_244 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[9,8,0],[7,3,0],[10,2,0],[0],[7,6],[5],[2,5],[1],[1],[3]] [[5],[7,6,4,3,2],[6,4,1],[9,8,7,6,4,1],[3,2,1],[0],[3,2,1],[3,1],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_244

private lemma n_14B_245 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[9,8,0],[7,3,0],[2,0],[0],[7,6],[5],[2,5],[1],[1]] [[5],[7,6,4,3,2],[6,4,1],[1],[2,1],[0],[2,1],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,8,9]) rfl (
    StepProof.c4 2 0 rfl (
    StepProof.sub (fun hs' => n_14B_243 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_244 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_14B_246 : List Nat := [
  4,0,0,3,2,4,0,0,1,0,0,1,0,0,2,7,2,10,0,2,3,0,2,3,2,10,0,8,1,1,2,3,6,5,7,4,6,0,3,2,1,5,7,0,3,
  2,10,1,3,0,2,10,8,1,2,11,0,4,7,1,4,7,0,3,2,10,1,4,0,2,10,8,1,1,4,7,0,1,8,10,13,0,11,4,1,11,4,0,3,2,
  10,1,11,6,3,2,0,1,1,11,4,7,0,1,8,1,11,4,0,1,8,10,1,3,2,0,1,8,10,11,0,4,7,1,4,7,0,3,2,10,1,4,0,2,10,
  8,1,1,4,7,0,1,8,10,1,4,7,0,2,3,6,2,10,1,2,3,6,5,7,4,6,0,3,2,1,3,0,2,10,9,1,1,5,7,0,3,2,10,2,11,
  0,4,7,1,4,0,2,10,9,1,1,4,7,0,3,2,10,1,4,7,0,1,9,10,13,0,11,4,1,11,6,3,2,0,1,1,11,4,0,3,2,10,1,11,4,
  7,0,1,9,1,11,4,0,1,9,10,1,3,2,0,1,9,10,11,0,4,7,1,4,0,2,10,9,1,1,4,7,0,3,2,10,1,4,7,0,1,9,10,1,4,
  7,0,2,3,6,1,2,3,6,5,7,4,10,6,0,3,2,2,8,0,6,3,1,6,5,7,4,0,1,1,6,3,2,0,7,4,1,6,5,7,0,2,10,1,6,
  5,7,0,2,10,2,8,1,1,9,6,5,7,4,1,1,0,4,7,5,6,1,1,9,6,3,0,4,1,1,9,6,3,2,10,1,1,9,6,3,2,10,2,11,0,
  4,7,1,6,5,7,4,0,1,1,6,5,7,4,0,1,1,4,7,0,3,2,10,1,4,7,0,3,2,10,1,5,7,0,3,2,10,1,5,7,0,3,2,10,2,
  11,1,4,7,5,6,3,2,1,4,7,6,3,0,1,1,4,7,6,3,0,1,1,4,7,5,6,3,2,11,10,0,2,3,2,10,0,8,1,1,2,3,6,7,4,
  11,1,2,3,6,7,4,11,2,10,1,2,3,6,7,4,11,1,2,3,6,7,4,11,1,2,3,6,7,4,11,1,2,3,6,7,4,11,1,5,6,3,2,0,1,
  1,5,6,3,2,0,1,2,6,0,3,2,1,5,7,10,2,0,1,1,5,7,10,2,0,1,0,3,2,1,3,0,2,10,7,4,10,0,2,3,1,7,5,6,3,
  0,1,1,7,5,6,3,0,1,0,7,4,1,2,0,4,7,5,6,12,0,6,3,1,6,5,7,4,0,1,1,6,5,7,4,0,1,1,6,3,2,10,7,4,1,
  6,3,0,4,7,10,1,5,6,3,2,0,4,12,0,7,4,0,7,5,1,7,5,6,3,0,1,1,7,5,6,3,0,1,1,7,5,6,3,0,2,0,7,4,12,
  0,0,1,0,0,1,0,0,2,4,7,2,7,0,0,3,0,0,1,0,0,1,0,0,2,0,0,4,0,0,4,13,2,13,0,0,3,0,0,1,0,0,1,0,0,
  2,0,0,4,0,0,4,0,7,5,1,7,5,6,3,0,1,1,7,5,6,3,0,1,1,7,5,6,3,0,2,1,7,5,6,3,0,4,1,7,5,6,3,0,4,
  2,7,1,5,6,3,2,0,1,1,5,6,3,2,0,1,2,10,0,2,3,1,7,5,6,3,0,1,1,7,5,6,3,0,1,1,7,5,6,3,0,4,1,7,5,
  6,3,0,4,13,0,10,2,1,10,7,6,3,0,1,1,10,7,6,3,0,1,1,10,7,6,3,0,4,1,10,7,6,3,0,4,1,5,6,3,2,0,4,1,5,
  6,3,2,0,4,13,2,13,0,0,1,0,0,1,0,0,2,0,0,4,0,0,4,1,7,5,6,3,0,1,1,7,5,6,3,0,1,1,7,5,6,3,0,2,1,
  7,5,6,3,0,4,1,7,5,6,3,0,4,1,5,6,3,2,0,1,1,5,6,3,2,0,1,2,6,0,3,2,1,5,7,10,2,0,1,1,5,7,10,2,0,
  1,0,3,2,1,5,7,10,2,0,4,1,5,7,10,2,0,4,7,1,5,6,3,2,0,4,1,5,6,3,2,0,4,0,5,6,1,5,6,3,2,0,4,1,5,
  6,3,2,0,4,7]
private theorem hc_14B_246 : checkStream 14 300 11 [[4,3,2,1],[9,8,0],[10,3,0],[6,2,0],[0],[7,6],[3,5],[5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,1],[4,1],[3,2,1],[0],[2,1],[2,1],[2],[2],[]] s_14B_246 = some [] := by rfl
private lemma n_14B_246 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[9,8,0],[10,3,0],[6,2,0],[0],[7,6],[3,5],[5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,1],[4,1],[3,2,1],[0],[2,1],[2,1],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_246

private def s_14B_247 : List Nat := [
  4,2,4,0,0,3,0,0,1,0,0,1,0,0,2,6,2,10,0,2,3,0,2,3,2,10,0,8,1,1,2,3,7,5,6,4,7,0,3,2,1,5,6,0,3,
  2,10,1,3,0,2,10,8,1,2,11,0,4,6,1,4,6,0,3,2,10,1,4,0,2,10,8,1,1,4,6,0,1,8,10,13,0,11,4,1,11,4,0,3,2,
  10,1,11,7,3,2,0,1,1,11,4,6,0,1,8,1,11,4,0,1,8,10,1,3,2,0,1,8,10,11,0,4,6,1,4,6,0,3,2,10,1,4,0,2,10,
  8,1,1,4,6,0,1,8,10,1,4,6,0,2,3,7,2,10,1,2,3,7,5,6,4,7,0,3,2,1,3,0,2,10,9,1,1,5,6,0,3,2,10,2,11,
  0,4,6,1,4,0,2,10,9,1,1,4,6,0,3,2,10,1,4,6,0,1,9,10,13,0,11,4,1,11,7,3,2,0,1,1,11,4,0,3,2,10,1,11,4,
  6,0,1,9,1,11,4,0,1,9,10,1,3,2,0,1,9,10,11,0,4,6,1,4,0,2,10,9,1,1,4,6,0,3,2,10,1,4,6,0,1,9,10,1,4,
  6,0,2,3,7,1,2,3,7,5,6,4,10,7,0,3,2,2,8,0,7,3,1,7,5,6,4,0,1,1,7,3,2,0,6,4,1,7,5,6,0,2,10,1,7,
  5,6,0,2,10,2,8,1,1,9,7,5,6,4,1,1,0,4,6,5,7,1,1,9,7,3,0,4,1,1,9,7,3,2,10,1,1,9,7,3,2,10,2,11,0,
  4,6,1,7,5,6,4,0,1,1,7,5,6,4,0,1,1,4,6,0,3,2,10,1,4,6,0,3,2,10,1,5,6,0,3,2,10,1,5,6,0,3,2,10,2,
  11,1,4,6,5,7,3,2,1,4,6,7,3,0,1,1,4,6,7,3,0,1,1,4,6,5,7,3,2,11,10,0,2,3,2,10,0,8,1,1,2,3,7,6,4,
  11,1,2,3,7,6,4,11,2,10,1,2,3,7,6,4,11,1,2,3,7,6,4,11,1,2,3,7,6,4,11,1,2,3,7,6,4,11,1,5,7,3,2,0,1,
  1,5,7,3,2,0,1,2,7,0,3,2,1,5,6,10,2,0,1,1,5,6,10,2,0,1,0,3,2,1,3,0,2,10,6,4,10,0,2,3,1,6,5,7,3,
  0,1,1,6,5,7,3,0,1,0,6,4,1,2,0,4,6,5,7,12,0,7,3,1,7,5,6,4,0,1,1,7,5,6,4,0,1,1,7,3,2,10,6,4,1,
  7,3,0,4,6,10,1,5,7,3,2,0,4,12,0,6,4,0,6,5,1,6,5,7,3,0,1,1,6,5,7,3,0,1,1,6,5,7,3,0,2,0,6,4,12,
  0,0,3,0,0,1,0,0,1,0,0,2,4,6,2,6,0,0,3,0,0,1,0,0,1,0,0,2,0,0,4,0,0,4,13,2,13,0,0,3,0,0,1,0,0,
  1,0,0,2,0,0,4,0,0,4,0,6,5,1,6,5,7,3,0,1,1,6,5,7,3,0,1,1,6,5,7,3,0,2,1,6,5,7,3,0,4,1,6,5,7,
  3,0,4,2,6,1,5,7,3,2,0,1,1,5,7,3,2,0,1,2,10,0,2,3,1,6,5,7,3,0,1,1,6,5,7,3,0,1,1,6,5,7,3,0,4,
  1,6,5,7,3,0,4,13,0,10,2,1,10,6,7,3,0,1,1,10,6,7,3,0,1,1,10,6,7,3,0,4,1,10,6,7,3,0,4,1,5,7,3,2,0,
  4,1,5,7,3,2,0,4,13,2,13,0,0,1,0,0,1,0,0,2,0,0,4,0,0,4,1,6,5,7,3,0,1,1,6,5,7,3,0,1,1,6,5,7,3,
  0,2,1,6,5,7,3,0,4,1,6,5,7,3,0,4,1,5,7,3,2,0,1,1,5,7,3,2,0,1,2,6,1,5,7,3,2,0,4,1,5,7,3,2,0,
  4,7,0,3,2,1,5,6,10,2,0,1,1,5,6,10,2,0,1,0,3,2,1,5,6,10,2,0,4,1,5,6,10,2,0,4,0,5,6,1,5,7,3,2,0,
  4,1,5,7,3,2,0,4,6]
private theorem hc_14B_247 : checkStream 14 300 11 [[4,3,2,1],[9,8,0],[10,3,0],[7,2,0],[0],[7,6],[5],[3,5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,1],[6,4,1],[3,2,1],[0],[3,2,1],[2,1],[2],[2],[]] s_14B_247 = some [] := by rfl
private lemma n_14B_247 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[9,8,0],[10,3,0],[7,2,0],[0],[7,6],[5],[3,5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,1],[6,4,1],[3,2,1],[0],[3,2,1],[2,1],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_247

private def s_14B_248 : List Nat := [
  4,0,6,5,0,0,1,0,0,1,0,0,2,0,0,3,10,0,2,3,2,7,2,7,0,0,1,0,0,1,0,0,2,0,0,3,0,0,4,13,1,7,5,6,10,
  2,3,1,7,5,6,4,0,1,1,7,5,6,4,0,1,1,7,5,6,4,0,2,1,7,5,6,4,0,3,1,7,0,2,10,6,4,1,5,6,10,2,0,1,1,
  5,6,10,2,0,1,0,5,6,1,5,6,4,0,2,3,1,5,6,10,2,0,4,7,1,2,3,0,4,6,5,2,10,0,8,1,0,2,3,2,11,0,3,2,1,
  3,0,2,10,12,4,1,3,2,0,4,6,5,1,3,2,0,4,12,10,1,3,0,2,10,8,1,1,3,2,0,1,8,10,11,11,0,3,2,2,11,0,6,5,1,
  6,4,0,3,2,10,1,3,0,2,10,8,1,0,6,4,1,3,2,0,1,8,10,1,3,2,0,4,6,5,2,11,0,8,1,1,8,10,2,3,0,4,0,8,10,
  1,3,0,2,10,8,1,2,11,1,3,2,0,1,8,10,1,3,2,0,1,8,10,2,10,0,2,3,2,11,0,3,2,1,3,0,2,10,12,4,1,3,2,0,4,
  6,5,1,3,0,2,10,9,1,1,3,2,0,4,12,10,1,3,2,0,1,9,10,11,11,0,3,2,2,11,0,6,5,1,3,0,2,10,9,1,1,6,4,0,3,
  2,10,0,6,4,1,3,2,0,1,9,10,1,3,2,0,4,6,5,1,3,0,2,10,9,1,2,11,1,9,10,2,3,0,4,0,9,10,2,11,1,3,2,0,1,
  9,10,1,3,2,0,1,9,10,0,2,3,2,10,7,1,5,6,4,12,10,2,2,7,2,8,1,7,6,4,12,10,2,1,7,5,6,4,0,1,1,7,5,6,4,
  0,3,1,7,6,4,0,2,10,1,7,5,6,4,12,10,2,9,1,7,6,4,12,10,2,1,7,5,6,4,0,1,1,7,5,6,4,0,3,1,7,6,4,0,2,
  10,1,7,5,6,4,12,10,1,5,6,4,0,2,3,0,6,4,1,5,6,4,0,2,10,2,7,0,8,1,1,5,6,4,0,2,3,1,5,6,4,0,2,10,1,
  5,6,4,0,2,10,2,7,1,5,6,4,0,2,3,1,5,6,4,0,2,10,1,5,6,4,0,2,10,1,5,6,4,0,2,3,1,5,6,4,0,2,10,1,5,
  6,4,0,2,10,10]
private theorem hc_14B_248 : checkStream 14 300 12 [[4,3,2,1],[9,8,0],[10,3,0],[11,2,0],[6,0],[7,6],[4,5],[5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,4,1],[10,9,8,7,6,4,1],[3,2,1],[0],[3,2,1],[3,2,1],[3,2],[3,2],[3],[]] s_14B_248 = some [] := by rfl
private lemma n_14B_248 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[10,3,0],[11,2,0],[6,0],[7,6],[4,5],[5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,4,1],[10,9,8,7,6,4,1],[3,2,1],[0],[3,2,1],[3,2,1],[3,2],[3,2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_248

private def s_14B_249 : List Nat := [
  4,0,0,1,0,0,1,0,0,2,0,0,3,10,0,2,3,1,2,3,0,4,7,5,2,6,2,6,0,0,1,0,0,1,0,0,3,0,0,4,13,1,6,5,7,
  10,2,3,1,6,5,7,4,0,1,1,6,5,7,4,0,1,1,6,5,7,4,0,2,1,6,5,7,4,0,3,1,6,0,2,10,7,4,1,5,7,10,2,0,1,
  1,5,7,10,2,0,1,1,5,7,4,0,2,3,1,5,7,10,2,0,4,6,2,10,0,8,1,0,2,3,2,11,0,3,2,1,3,2,0,4,7,5,1,3,0,
  2,10,12,4,1,3,2,0,4,12,10,1,3,0,2,10,8,1,1,3,2,0,1,8,10,11,11,0,3,2,1,3,2,0,4,7,5,2,11,1,7,4,0,3,2,
  10,1,3,0,2,10,8,1,0,7,4,1,3,2,0,1,8,10,2,11,0,8,1,1,8,10,2,3,0,4,0,8,10,1,3,0,2,10,8,1,2,11,1,3,2,
  0,1,8,10,1,3,2,0,1,8,10,2,10,0,2,3,2,11,0,3,2,1,3,2,0,4,7,5,1,3,0,2,10,12,4,1,3,0,2,10,9,1,1,3,2,
  0,4,12,10,1,3,2,0,1,9,10,11,11,0,3,2,1,3,2,0,4,7,5,2,11,1,3,0,2,10,9,1,1,7,4,0,3,2,10,0,7,4,1,3,2,
  0,1,9,10,1,3,0,2,10,9,1,2,11,1,9,10,2,3,0,4,0,9,10,2,11,1,3,2,0,1,9,10,1,3,2,0,1,9,10,0,2,3,2,10,6,
  1,5,7,4,12,10,2,2,6,2,8,1,6,7,4,12,10,2,1,6,5,7,4,0,1,1,6,5,7,4,0,3,1,6,7,4,0,2,10,1,6,5,7,4,12,
  10,2,9,1,6,7,4,12,10,2,1,6,5,7,4,0,1,1,6,5,7,4,0,3,1,6,7,4,0,2,10,1,6,5,7,4,12,10,1,5,7,4,0,2,3,
  0,7,4,1,5,7,4,0,2,10,2,6,0,8,1,1,5,7,4,0,2,3,1,5,7,4,0,2,10,1,5,7,4,0,2,10,2,6,1,5,7,4,0,2,3,
  1,5,7,4,0,2,10,1,5,7,4,0,2,10,1,5,7,4,0,2,3,1,5,7,4,0,2,10,1,5,7,4,0,2,10,10]
private theorem hc_14B_249 : checkStream 14 300 12 [[4,3,2,1],[9,8,0],[10,3,0],[11,2,0],[7,0],[7,6],[5],[4,5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,4,1],[10,9,8,7,6,4,1],[6,3,2,1],[0],[4,3,2,1],[3,2,1],[3,2],[3,2],[3],[]] s_14B_249 = some [] := by rfl
private lemma n_14B_249 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[10,3,0],[11,2,0],[7,0],[7,6],[5],[4,5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,4,1],[10,9,8,7,6,4,1],[6,3,2,1],[0],[4,3,2,1],[3,2,1],[3,2],[3,2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_249

private def s_14B_250 : List Nat := [
  4,10,0,2,3,2,7,2,7,2,10,2,8,0,10,2,1,10,6,5,7,0,1,1,10,6,5,7,0,3,1,10,6,5,7,0,4,1,10,6,5,7,0,4,2,
  8,1,1,9,10,6,5,7,1,1,0,7,5,6,10,1,1,9,10,2,0,3,1,1,9,10,2,0,4,1,1,9,10,2,0,4,0,2,3,2,12,0,10,2,1,
  10,6,5,7,0,1,1,10,6,5,7,0,1,1,10,6,5,7,0,3,1,10,6,5,7,0,4,2,12,1,4,13,10,6,5,7,1,4,13,10,2,0,1,1,4,
  13,10,2,0,1,1,4,13,10,2,0,3,1,4,0,7,5,6,10,0,0,1,0,0,1,0,0,2,0,0,3,0,0,4,0,0,4,2,7,1,5,6,10,2,0,
  1,1,5,6,10,2,0,1,0,5,6,1,5,6,10,2,0,3,1,5,6,10,2,0,4,1,5,6,10,2,0,4,1,5,6,10,2,0,1,1,5,6,10,2,0,
  1,0,5,6,1,5,6,10,2,0,3,1,5,6,10,2,0,4,1,5,6,10,2,0,4,2,6,2,6,2,10,2,8,0,10,2,1,10,7,5,6,0,1,1,10,
  7,5,6,0,3,1,10,7,5,6,0,4,1,10,7,5,6,0,4,2,8,1,1,9,10,7,5,6,1,1,0,6,5,7,10,1,1,9,10,2,0,3,1,1,9,
  10,2,0,4,1,1,9,10,2,0,4,0,2,3,2,12,0,10,2,1,10,7,5,6,0,1,1,10,7,5,6,0,1,1,10,7,5,6,0,3,1,10,7,5,6,
  0,4,2,12,1,4,13,10,7,5,6,1,4,13,10,2,0,1,1,4,13,10,2,0,1,1,4,13,10,2,0,3,1,4,0,6,5,7,10,0,0,1,0,0,1,
  0,0,3,0,0,4,0,0,4,2,6,1,5,7,10,2,0,1,1,5,7,10,2,0,1,1,5,7,10,2,0,3,1,5,7,10,2,0,4,1,5,7,10,2,0,
  4,1,5,7,10,2,0,1,1,5,7,10,2,0,1,1,5,7,10,2,0,3,1,5,7,10,2,0,4,1,5,7,10,2,0,4,2,10,0,8,1,0,2,3,2,
  11,0,3,2,2,11,0,6,5,1,3,2,0,4,12,10,1,3,0,2,10,8,1,1,3,2,0,1,8,10,1,3,0,2,10,12,4,2,11,1,3,2,0,4,12,
  10,1,3,0,2,10,8,1,1,3,2,0,1,8,10,1,3,0,2,10,12,4,1,3,2,0,4,12,10,1,3,0,2,10,8,1,1,3,2,0,1,8,10,1,3,
  0,2,10,12,4,2,11,0,3,2,2,11,0,6,5,1,3,2,0,4,13,10,1,3,0,2,10,8,1,1,3,0,2,10,13,4,1,3,2,0,1,8,10,2,11,
  1,3,2,0,4,13,10,1,3,0,2,10,8,1,1,3,0,2,10,13,4,1,3,2,0,1,8,10,1,3,2,0,4,13,10,1,3,0,2,10,8,1,1,3,0,
  2,10,13,4,1,3,2,0,1,8,10,2,10,0,2,3,2,11,0,3,2,2,11,0,6,5,1,3,0,2,10,9,1,1,3,2,0,4,12,10,1,3,2,0,1,
  9,10,1,3,0,2,10,12,4,2,11,1,3,0,2,10,9,1,1,3,2,0,4,12,10,1,3,2,0,1,9,10,1,3,0,2,10,12,4,1,3,0,2,10,9,
  1,1,3,2,0,4,12,10,1,3,2,0,1,9,10,1,3,0,2,10,12,4,2,11,0,3,2,2,11,0,6,5,1,3,0,2,10,9,1,1,3,2,0,4,13,
  10,1,3,0,2,10,13,4,1,3,2,0,1,9,10,2,11,1,3,0,2,10,9,1,1,3,2,0,4,13,10,1,3,0,2,10,13,4,1,3,2,0,1,9,10,
  1,3,0,2,10,9,1,1,3,2,0,4,13,10,1,3,0,2,10,13,4,1,3,2,0,1,9,10,0,2,3,2,10,0,12,4,2,10]
private theorem hc_14B_250 : checkStream 14 300 13 [[4,3,2,1],[9,8,0],[10,3,0],[11,2,0],[12,0],[7,6],[5],[5],[1],[1],[2],[3],[4]] [[5],[7,6,4,3,2],[9,8,7,6,4,1],[10,9,8,7,6,4,1],[11,10,9,8,7,6,3,2,1],[0],[4,3,2,1],[4,3,2,1],[4,3,2],[4,3,2],[4,3],[4],[]] s_14B_250 = some [] := by rfl
private lemma n_14B_250 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[9,8,0],[10,3,0],[11,2,0],[12,0],[7,6],[5],[5],[1],[1],[2],[3],[4]] [[5],[7,6,4,3,2],[9,8,7,6,4,1],[10,9,8,7,6,4,1],[11,10,9,8,7,6,3,2,1],[0],[4,3,2,1],[4,3,2,1],[4,3,2],[4,3,2],[4,3],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_250

private lemma n_14B_251 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[10,3,0],[11,2,0],[0],[7,6],[5],[5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,4,1],[10,9,8,7,6,4,1],[3,2,1],[0],[3,2,1],[3,2,1],[3,2],[3,2],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [6,7,8,9,10,11]) rfl (
    StepProof.sub (fun hs' => n_14B_248 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_249 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_250 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_252 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[9,8,0],[10,3,0],[2,0],[0],[7,6],[5],[5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,1],[1],[2,1],[0],[2,1],[2,1],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,8,9,10]) rfl (
    StepProof.c4 2 0 rfl (
    StepProof.sub (fun hs' => n_14B_246 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_247 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_251 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_253 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[9,8,0],[3,0],[2,0],[0],[7,6],[5],[5],[1],[1]] [[5],[7,6,4,3,2],[1],[1],[1],[0],[1],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [4,6,7,8,9]) rfl (
    StepProof.c4 3 0 rfl (
    StepProof.sub (fun hs' => n_14B_242 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_245 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_252 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_14B_254 : List Nat := [
  3,0,0,1,0,0,1,4,0,0,2,0,0,3,0,0,1,0,0,1,0,0,3,7,2,11,0,4,2,0,4,2,2,11,0,8,1,1,4,2,6,5,7,3,6,
  0,2,4,1,5,7,0,2,4,11,1,2,0,4,11,8,1,2,10,0,3,7,1,3,7,0,2,4,11,1,3,0,4,11,8,1,1,3,7,0,1,8,11,13,0,
  10,3,1,10,3,0,2,4,11,1,10,6,2,4,0,1,1,10,3,7,0,1,8,1,10,3,0,1,8,11,1,2,4,0,1,8,11,10,0,3,7,1,3,7,0,
  2,4,11,1,3,0,4,11,8,1,1,3,7,0,1,8,11,1,3,7,0,4,2,6,2,11,1,4,2,6,5,7,3,6,0,2,4,1,2,0,4,11,9,1,1,
  5,7,0,2,4,11,2,10,0,3,7,1,3,0,4,11,9,1,1,3,7,0,2,4,11,1,3,7,0,1,9,11,13,0,10,3,1,10,6,2,4,0,1,1,10,
  3,0,2,4,11,1,10,3,7,0,1,9,1,10,3,0,1,9,11,1,2,4,0,1,9,11,10,0,3,7,1,3,0,4,11,9,1,1,3,7,0,2,4,11,1,
  3,7,0,1,9,11,1,3,7,0,4,2,6,1,4,2,6,5,7,3,11,6,0,2,4,2,8,0,6,2,1,6,5,7,3,0,1,1,6,2,4,0,7,3,1,
  6,5,7,0,4,11,1,6,5,7,0,4,11,2,8,1,1,9,6,5,7,3,1,1,0,3,7,5,6,1,1,9,6,2,0,3,1,1,9,6,2,4,11,1,1,
  9,6,2,4,11,2,10,0,3,7,1,6,5,7,3,0,1,1,6,5,7,3,0,1,1,3,7,0,2,4,11,1,3,7,0,2,4,11,1,5,7,0,2,4,11,
  1,5,7,0,2,4,11,2,10,1,3,7,5,6,2,4,1,3,7,6,2,0,1,1,3,7,6,2,0,1,1,3,7,5,6,2,4,10,11,0,4,2,2,11,0,
  8,1,1,4,2,6,7,3,10,1,4,2,6,7,3,10,2,11,1,4,2,6,7,3,10,1,4,2,6,7,3,10,1,4,2,6,7,3,10,1,4,2,6,7,3,
  10,1,5,6,2,4,0,1,1,5,6,2,4,0,1,1,5,6,2,4,0,3,2,6,0,2,4,1,5,7,11,4,0,1,1,5,7,11,4,0,1,1,2,0,4,
  11,7,3,0,2,4,10,1,3,7,5,6,2,4,1,3,7,11,4,0,1,1,3,7,11,4,0,1,0,3,7,1,3,7,11,4,2,6,10,12,0,7,3,0,7,
  5,1,7,5,6,2,0,1,1,7,5,6,2,0,1,0,7,3,1,7,5,6,2,0,4,12]
private theorem hc_14B_254 : checkStream 14 300 10 [[4,3,2,1],[9,8,0],[6,4,0],[7,0],[2,0],[7,6],[2,5],[3,5],[1],[1]] [[5],[7,6,4,3,2],[3,1],[6,4,2,1],[3,1],[0],[3,1],[1],[],[]] s_14B_254 = some [] := by rfl
private lemma n_14B_254 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[9,8,0],[6,4,0],[7,0],[2,0],[7,6],[2,5],[3,5],[1],[1]] [[5],[7,6,4,3,2],[3,1],[6,4,2,1],[3,1],[0],[3,1],[1],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_254

private def s_14B_255 : List Nat := [
  3,4,0,0,2,2,6,0,2,4,0,2,4,1,5,7,4,2,0,1,1,5,7,4,2,0,1,1,5,7,4,2,0,3,1,5,7,4,2,0,3,7,0,4,2,
  1,5,6,2,4,0,1,1,5,6,2,4,0,1,1,5,6,2,4,0,3,1,5,6,2,4,0,3,0,5,6,12,0,6,2,1,6,5,7,4,0,1,1,6,5,
  7,4,0,1,1,6,5,7,4,0,3,1,6,5,7,4,0,3,2,12,0,0,1,0,0,1,0,0,3,0,0,3,7,2,7,0,0,2,0,0,1,0,0,1,0,
  0,3,0,0,3,0,0,4,13,2,13,0,0,2,0,0,1,0,0,1,0,0,3,0,0,3,0,0,4,0,7,5,1,7,5,6,2,0,1,1,7,5,6,2,0,
  1,1,7,5,6,2,0,3,1,7,5,6,2,0,3,1,7,5,6,2,0,4,2,7,1,5,6,2,4,0,1,1,5,6,2,4,0,1,1,5,6,2,4,0,3,
  1,5,6,2,4,0,3,2,12,0,4,2,1,7,5,6,2,0,1,1,7,5,6,2,0,1,1,7,5,6,2,0,3,1,7,5,6,2,0,3,13,0,12,4,1,
  12,7,6,2,0,1,1,12,7,6,2,0,1,1,12,7,6,2,0,3,1,12,7,6,2,0,3,13,2,13,0,0,1,0,0,1,0,0,3,0,0,3,0,0,4,
  1,7,5,6,2,0,1,1,7,5,6,2,0,1,1,7,5,6,2,0,3,1,7,5,6,2,0,3,1,7,5,6,2,0,4,1,5,6,2,4,0,1,1,5,6,
  2,4,0,1,1,5,6,2,4,0,3,1,5,6,2,4,0,3,2,6,0,2,4,1,5,7,12,4,0,1,1,5,7,12,4,0,1,1,5,7,12,4,0,3,1,
  5,7,12,4,0,3,0,2,4,7,0,5,6,7]
private theorem hc_14B_255 : checkStream 14 300 11 [[4,3,2,1],[9,8,0],[6,4,0],[10,0],[2,0],[7,6],[2,5],[5],[1],[1],[3]] [[5],[7,6,4,3,2],[3,1],[9,8,7,6,4,2,1],[3,1],[0],[3,1],[3,1],[3],[3],[]] s_14B_255 = some [] := by rfl
private lemma n_14B_255 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[9,8,0],[6,4,0],[10,0],[2,0],[7,6],[2,5],[5],[1],[1],[3]] [[5],[7,6,4,3,2],[3,1],[9,8,7,6,4,2,1],[3,1],[0],[3,1],[3,1],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_255

private lemma n_14B_256 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[9,8,0],[6,4,0],[0],[2,0],[7,6],[2,5],[5],[1],[1]] [[5],[7,6,4,3,2],[3,1],[2,1],[1],[0],[1],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,8,9]) rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.sub (fun hs' => n_14B_254 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_255 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_14B_257 : List Nat := [
  3,0,0,2,0,0,1,0,0,1,4,0,0,3,0,0,2,0,0,1,0,0,1,0,0,3,6,2,11,0,4,2,0,4,2,2,11,0,8,1,1,4,2,7,5,
  6,3,7,0,2,4,1,5,6,0,2,4,11,1,2,0,4,11,8,1,2,10,0,3,6,1,3,6,0,2,4,11,1,3,0,4,11,8,1,1,3,6,0,1,8,
  11,13,0,10,3,1,10,3,0,2,4,11,1,10,7,2,4,0,1,1,10,3,6,0,1,8,1,10,3,0,1,8,11,1,2,4,0,1,8,11,10,0,3,6,1,
  3,6,0,2,4,11,1,3,0,4,11,8,1,1,3,6,0,1,8,11,1,3,6,0,4,2,7,2,11,1,4,2,7,5,6,3,7,0,2,4,1,2,0,4,11,
  9,1,1,5,6,0,2,4,11,2,10,0,3,6,1,3,0,4,11,9,1,1,3,6,0,2,4,11,1,3,6,0,1,9,11,13,0,10,3,1,10,7,2,4,0,
  1,1,10,3,0,2,4,11,1,10,3,6,0,1,9,1,10,3,0,1,9,11,1,2,4,0,1,9,11,10,0,3,6,1,3,0,4,11,9,1,1,3,6,0,2,
  4,11,1,3,6,0,1,9,11,1,3,6,0,4,2,7,1,4,2,7,5,6,3,11,7,0,2,4,2,8,0,7,2,1,7,5,6,3,0,1,1,7,2,4,0,
  6,3,1,7,5,6,0,4,11,1,7,5,6,0,4,11,2,8,1,1,9,7,5,6,3,1,1,0,3,6,5,7,1,1,9,7,2,0,3,1,1,9,7,2,4,
  11,1,1,9,7,2,4,11,2,10,0,3,6,1,7,5,6,3,0,1,1,7,5,6,3,0,1,1,3,6,0,2,4,11,1,3,6,0,2,4,11,1,5,6,0,
  2,4,11,1,5,6,0,2,4,11,2,10,1,3,6,5,7,2,4,1,3,6,7,2,0,1,1,3,6,7,2,0,1,1,3,6,5,7,2,4,10,11,0,4,2,
  2,11,0,8,1,1,4,2,7,6,3,10,1,4,2,7,6,3,10,2,11,1,4,2,7,6,3,10,1,4,2,7,6,3,10,1,4,2,7,6,3,10,1,4,2,
  7,6,3,10,1,5,7,2,4,0,1,1,5,7,2,4,0,1,1,5,7,2,4,0,3,2,7,0,2,4,1,5,6,11,4,0,1,1,5,6,11,4,0,1,1,
  2,0,4,11,6,3,0,2,4,10,1,3,6,5,7,2,4,1,3,6,11,4,0,1,1,3,6,11,4,0,1,0,3,6,1,3,6,11,4,2,7,10,12,0,6,
  3,0,6,5,1,6,5,7,2,0,1,1,6,5,7,2,0,1,0,6,3,1,6,5,7,2,0,4,12]
private theorem hc_14B_257 : checkStream 14 300 10 [[4,3,2,1],[9,8,0],[7,4,0],[6,0],[2,0],[7,6],[3,5],[2,5],[1],[1]] [[5],[7,6,4,3,2],[6,3,1],[4,2,1],[3,1],[0],[2,1],[1],[],[]] s_14B_257 = some [] := by rfl
private lemma n_14B_257 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[9,8,0],[7,4,0],[6,0],[2,0],[7,6],[3,5],[2,5],[1],[1]] [[5],[7,6,4,3,2],[6,3,1],[4,2,1],[3,1],[0],[2,1],[1],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_257

private def s_14B_258 : List Nat := [
  3,4,2,6,0,4,2,0,4,2,1,5,7,2,4,0,1,1,5,7,2,4,0,1,1,5,7,2,4,0,3,1,5,7,2,4,0,3,7,0,2,4,1,5,6,
  4,2,0,1,1,5,6,4,2,0,1,1,5,6,4,2,0,3,1,5,6,4,2,0,3,0,5,6,12,0,6,4,1,6,5,7,2,0,1,1,6,5,7,2,0,
  1,1,6,5,7,2,0,3,1,6,5,7,2,0,3,2,12,0,0,2,0,0,1,0,0,1,0,0,3,0,0,3,6,2,6,0,0,2,0,0,1,0,0,1,0,
  0,3,0,0,3,0,0,4,13,2,13,0,0,2,0,0,1,0,0,1,0,0,3,0,0,3,0,0,4,0,6,5,1,6,5,7,2,0,1,1,6,5,7,2,0,
  1,1,6,5,7,2,0,3,1,6,5,7,2,0,3,1,6,5,7,2,0,4,2,6,1,5,7,2,4,0,1,1,5,7,2,4,0,1,1,5,7,2,4,0,3,
  1,5,7,2,4,0,3,2,12,0,4,2,1,6,5,7,2,0,1,1,6,5,7,2,0,1,1,6,5,7,2,0,3,1,6,5,7,2,0,3,13,0,12,4,1,
  12,6,7,2,0,1,1,12,6,7,2,0,1,1,12,6,7,2,0,3,1,12,6,7,2,0,3,13,2,13,0,0,1,0,0,1,0,0,3,0,0,3,0,0,4,
  1,6,5,7,2,0,1,1,6,5,7,2,0,1,1,6,5,7,2,0,3,1,6,5,7,2,0,3,1,6,5,7,2,0,4,1,5,7,2,4,0,1,1,5,7,
  2,4,0,1,1,5,7,2,4,0,3,1,5,7,2,4,0,3,2,6,7,0,2,4,1,5,6,12,4,0,1,1,5,6,12,4,0,1,1,5,6,12,4,0,3,
  1,5,6,12,4,0,3,0,2,4,0,5,6,6]
private theorem hc_14B_258 : checkStream 14 300 11 [[4,3,2,1],[9,8,0],[7,4,0],[10,0],[2,0],[7,6],[5],[2,5],[1],[1],[3]] [[5],[7,6,4,3,2],[6,3,1],[9,8,7,6,4,2,1],[3,1],[0],[3,2,1],[3,1],[3],[3],[]] s_14B_258 = some [] := by rfl
private lemma n_14B_258 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[9,8,0],[7,4,0],[10,0],[2,0],[7,6],[5],[2,5],[1],[1],[3]] [[5],[7,6,4,3,2],[6,3,1],[9,8,7,6,4,2,1],[3,1],[0],[3,2,1],[3,1],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_258

private lemma n_14B_259 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[9,8,0],[7,4,0],[0],[2,0],[7,6],[5],[2,5],[1],[1]] [[5],[7,6,4,3,2],[6,3,1],[2,1],[1],[0],[2,1],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,8,9]) rfl (
    StepProof.c4 0 2 rfl (
    StepProof.sub (fun hs' => n_14B_257 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_258 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_14B_260 : List Nat := [
  6,2,10,0,2,4,0,2,4,2,10,0,8,1,1,2,4,7,5,6,3,7,0,4,2,1,5,6,0,4,2,10,1,4,0,2,10,8,1,2,11,0,3,6,1,
  3,6,0,4,2,10,1,3,0,2,10,8,1,1,3,6,0,1,8,10,13,0,11,3,1,11,3,0,4,2,10,1,11,7,4,2,0,1,1,11,3,6,0,1,8,
  1,11,3,0,1,8,10,1,4,2,0,1,8,10,11,0,3,6,1,3,6,0,4,2,10,1,3,0,2,10,8,1,1,3,6,0,1,8,10,1,3,6,0,2,4,
  7,2,10,1,2,4,7,5,6,3,7,0,4,2,1,4,0,2,10,9,1,1,5,6,0,4,2,10,2,11,0,3,6,1,3,0,2,10,9,1,1,3,6,0,4,
  2,10,1,3,6,0,1,9,10,13,0,11,3,1,11,7,4,2,0,1,1,11,3,0,4,2,10,1,11,3,6,0,1,9,1,11,3,0,1,9,10,1,4,2,0,
  1,9,10,11,0,3,6,1,3,0,2,10,9,1,1,3,6,0,4,2,10,1,3,6,0,1,9,10,1,3,6,0,2,4,7,1,2,4,7,5,6,3,10,7,0,
  4,2,2,8,0,7,4,1,7,5,6,3,0,1,1,7,4,2,0,6,3,1,7,5,6,0,2,10,1,7,5,6,0,2,10,2,8,1,1,9,7,5,6,3,1,
  1,0,3,6,5,7,1,1,9,7,4,0,3,1,1,9,7,4,2,10,1,1,9,7,4,2,10,2,11,0,3,6,1,7,5,6,3,0,1,1,7,5,6,3,0,
  1,1,3,6,0,4,2,10,1,3,6,0,4,2,10,1,5,6,0,4,2,10,1,5,6,0,4,2,10,2,11,1,3,6,5,7,4,2,1,3,6,7,4,0,1,
  1,3,6,7,4,0,1,1,3,6,5,7,4,2,11,10,0,2,4,2,10,0,8,1,1,2,4,7,6,3,11,1,2,4,7,6,3,11,2,10,1,2,4,7,6,
  3,11,1,2,4,7,6,3,11,1,2,4,7,6,3,11,1,2,4,7,6,3,11,1,5,7,4,2,0,1,1,5,7,4,2,0,1,2,7,0,4,2,1,5,6,
  10,2,0,1,1,5,6,10,2,0,1,0,4,2,1,4,0,2,10,6,3,10,0,2,4,1,6,5,7,4,0,1,1,6,5,7,4,0,1,0,6,3,1,2,0,
  3,6,5,7,12,0,7,4,1,7,5,6,3,0,1,1,7,5,6,3,0,1,1,7,4,2,10,6,3,1,7,4,0,3,6,10,1,5,7,4,2,0,3,12,0,
  6,3,0,6,5,1,6,5,7,4,0,1,1,6,5,7,4,0,1,1,6,5,7,4,0,2,0,6,3,12]
private theorem hc_14B_260 : checkStream 14 300 12 [[4,3,2,1],[9,8,0],[10,4,0],[11,6,0],[7,2,0],[7,6],[3,5],[4,5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,7,4,2,1],[6,3,1],[0],[4,2,1],[3,2,1],[3,2],[3,2],[3],[]] s_14B_260 = some [] := by rfl
private lemma n_14B_260 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[10,4,0],[11,6,0],[7,2,0],[7,6],[3,5],[4,5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,7,4,2,1],[6,3,1],[0],[4,2,1],[3,2,1],[3,2],[3,2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_260

private def s_14B_261 : List Nat := [
  10,0,2,4,2,7,2,7,0,0,1,0,0,1,0,0,2,0,0,3,0,0,4,13,1,7,5,6,10,2,4,1,7,5,6,3,0,1,1,7,5,6,3,0,1,
  1,7,5,6,3,0,2,1,7,0,2,10,6,3,1,7,5,6,3,0,4,1,5,6,10,2,0,1,1,5,6,10,2,0,1,0,5,6,1,5,6,10,2,0,3,
  1,5,6,3,0,2,4,7,1,2,4,0,3,6,5,2,10,0,8,1,2,12,0,4,2,1,4,0,2,10,11,3,1,4,2,0,3,6,5,1,4,2,0,3,11,
  10,1,4,0,2,10,8,1,0,4,2,1,4,2,0,1,8,10,12,0,2,4,12,0,4,2,2,12,0,6,5,1,6,3,0,4,2,10,1,4,0,2,10,8,1,
  0,6,3,1,4,2,0,1,8,10,1,4,2,0,3,6,5,2,12,0,8,1,1,8,10,2,4,0,3,0,8,10,1,4,0,2,10,8,1,2,12,1,4,2,0,
  1,8,10,1,4,2,0,1,8,10,2,10,2,12,0,4,2,1,4,0,2,10,11,3,1,4,2,0,3,6,5,1,4,0,2,10,9,1,1,4,2,0,3,11,10,
  0,4,2,1,4,2,0,1,9,10,12,0,2,4,12,0,4,2,2,12,0,6,5,1,4,0,2,10,9,1,1,6,3,0,4,2,10,0,6,3,1,4,2,0,1,
  9,10,1,4,2,0,3,6,5,1,4,0,2,10,9,1,2,12,1,9,10,2,4,0,3,0,9,10,2,12,1,4,2,0,1,9,10,1,4,2,0,1,9,10,2,
  10,0,2,4,7,1,5,6,3,11,10,2,2,7,2,8,1,7,6,3,11,10,2,1,7,5,6,3,0,1,1,7,6,3,0,2,10,1,7,5,6,3,0,4,1,
  7,5,6,3,11,10,2,9,1,7,6,3,11,10,2,1,7,5,6,3,0,1,1,7,6,3,0,2,10,1,7,5,6,3,0,4,1,7,5,6,3,11,10,0,6,
  3,1,5,6,3,0,2,4,1,5,6,3,0,2,10,2,7,0,8,1,1,5,6,3,0,2,10,1,5,6,3,0,2,4,1,5,6,3,0,2,10,2,7,1,5,
  6,3,0,2,10,1,5,6,3,0,2,4,1,5,6,3,0,2,10,1,5,6,3,0,2,10,1,5,6,3,0,2,4,1,5,6,3,0,2,10,0,2,4,10]
private theorem hc_14B_261 : checkStream 14 300 13 [[4,3,2,1],[9,8,0],[10,4,0],[11,6,0],[12,2,0],[7,6],[3,5],[5],[1],[1],[2],[3],[4]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,7,4,2,1],[11,10,9,8,7,6,3,1],[0],[4,2,1],[4,3,2,1],[4,3,2],[4,3,2],[4,3],[4],[]] s_14B_261 = some [] := by rfl
private lemma n_14B_261 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[9,8,0],[10,4,0],[11,6,0],[12,2,0],[7,6],[3,5],[5],[1],[1],[2],[3],[4]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,7,4,2,1],[11,10,9,8,7,6,3,1],[0],[4,2,1],[4,3,2,1],[4,3,2],[4,3,2],[4,3],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_261

private lemma n_14B_262 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[10,4,0],[11,6,0],[2,0],[7,6],[3,5],[5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,7,4,2,1],[3,1],[0],[2,1],[3,2,1],[3,2],[3,2],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [6,7,8,9,10,11]) rfl (
    StepProof.c4 0 3 rfl (
    StepProof.sub (fun hs' => n_14B_260 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_261 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_263 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[9,8,0],[10,4,0],[6,0],[2,0],[7,6],[3,5],[5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[4,2,1],[3,1],[0],[2,1],[2,1],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [7,8,9,10]) rfl (
    StepProof.c4 6 5 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_262 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_14B_264 : List Nat := [
  7,2,10,0,2,4,0,2,4,2,10,0,8,1,1,2,4,6,5,7,3,6,0,4,2,1,5,7,0,4,2,10,1,4,0,2,10,8,1,2,11,0,3,7,1,
  3,7,0,4,2,10,1,3,0,2,10,8,1,1,3,7,0,1,8,10,13,0,11,3,1,11,3,0,4,2,10,1,11,6,4,2,0,1,1,11,3,7,0,1,8,
  1,11,3,0,1,8,10,1,4,2,0,1,8,10,11,0,3,7,1,3,7,0,4,2,10,1,3,0,2,10,8,1,1,3,7,0,1,8,10,1,3,7,0,2,4,
  6,2,10,1,2,4,6,5,7,3,6,0,4,2,1,4,0,2,10,9,1,1,5,7,0,4,2,10,2,11,0,3,7,1,3,0,2,10,9,1,1,3,7,0,4,
  2,10,1,3,7,0,1,9,10,13,0,11,3,1,11,6,4,2,0,1,1,11,3,0,4,2,10,1,11,3,7,0,1,9,1,11,3,0,1,9,10,1,4,2,0,
  1,9,10,11,0,3,7,1,3,0,2,10,9,1,1,3,7,0,4,2,10,1,3,7,0,1,9,10,1,3,7,0,2,4,6,1,2,4,6,5,7,3,10,6,0,
  4,2,2,8,0,6,4,1,6,5,7,3,0,1,1,6,4,2,0,7,3,1,6,5,7,0,2,10,1,6,5,7,0,2,10,2,8,1,1,9,6,5,7,3,1,
  1,0,3,7,5,6,1,1,9,6,4,0,3,1,1,9,6,4,2,10,1,1,9,6,4,2,10,2,11,0,3,7,1,6,5,7,3,0,1,1,6,5,7,3,0,
  1,1,3,7,0,4,2,10,1,3,7,0,4,2,10,1,5,7,0,4,2,10,1,5,7,0,4,2,10,2,11,1,3,7,5,6,4,2,1,3,7,6,4,0,1,
  1,3,7,6,4,0,1,1,3,7,5,6,4,2,11,10,0,2,4,2,10,0,8,1,1,2,4,6,7,3,11,1,2,4,6,7,3,11,2,10,1,2,4,6,7,
  3,11,1,2,4,6,7,3,11,1,2,4,6,7,3,11,1,2,4,6,7,3,11,1,5,6,4,2,0,1,1,5,6,4,2,0,1,2,6,0,4,2,1,5,7,
  10,2,0,1,1,5,7,10,2,0,1,0,4,2,1,4,0,2,10,7,3,10,0,2,4,1,7,5,6,4,0,1,1,7,5,6,4,0,1,0,7,3,1,2,0,
  3,7,5,6,12,0,6,4,1,6,5,7,3,0,1,1,6,5,7,3,0,1,1,6,4,2,10,7,3,1,6,4,0,3,7,10,1,5,6,4,2,0,3,12,0,
  7,3,0,7,5,1,7,5,6,4,0,1,1,7,5,6,4,0,1,1,7,5,6,4,0,2,0,7,3,12]
private theorem hc_14B_264 : checkStream 14 300 12 [[4,3,2,1],[9,8,0],[10,4,0],[11,7,0],[6,2,0],[7,6],[4,5],[3,5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,6,4,2,1],[3,1],[0],[3,2,1],[2,1],[3,2],[3,2],[3],[]] s_14B_264 = some [] := by rfl
private lemma n_14B_264 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[10,4,0],[11,7,0],[6,2,0],[7,6],[4,5],[3,5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,6,4,2,1],[3,1],[0],[3,2,1],[2,1],[3,2],[3,2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_264

private def s_14B_265 : List Nat := [
  10,0,2,4,1,2,4,0,3,7,5,2,6,2,6,0,0,1,0,0,1,0,0,3,0,0,4,13,1,6,5,7,10,2,4,1,6,5,7,3,0,1,1,6,5,
  7,3,0,1,1,6,5,7,3,0,2,1,6,0,2,10,7,3,1,6,5,7,3,0,4,1,5,7,10,2,0,1,1,5,7,10,2,0,1,1,5,7,10,2,0,
  3,1,5,7,3,0,2,4,6,2,10,0,8,1,2,12,0,4,2,1,4,2,0,3,7,5,1,4,0,2,10,11,3,1,4,2,0,3,11,10,1,4,0,2,10,
  8,1,0,4,2,1,4,2,0,1,8,10,12,0,2,4,12,0,4,2,1,4,2,0,3,7,5,2,12,1,7,3,0,4,2,10,1,4,0,2,10,8,1,0,7,
  3,1,4,2,0,1,8,10,2,12,0,8,1,1,8,10,2,4,0,3,0,8,10,1,4,0,2,10,8,1,2,12,1,4,2,0,1,8,10,1,4,2,0,1,8,
  10,2,10,2,12,0,4,2,1,4,2,0,3,7,5,1,4,0,2,10,11,3,1,4,0,2,10,9,1,1,4,2,0,3,11,10,0,4,2,1,4,2,0,1,9,
  10,12,0,2,4,12,0,4,2,1,4,2,0,3,7,5,2,12,1,4,0,2,10,9,1,1,7,3,0,4,2,10,0,7,3,1,4,2,0,1,9,10,1,4,0,
  2,10,9,1,2,12,1,9,10,2,4,0,3,0,9,10,2,12,1,4,2,0,1,9,10,1,4,2,0,1,9,10,2,10,0,2,4,6,1,5,7,3,11,10,2,
  2,6,2,8,1,6,7,3,11,10,2,1,6,5,7,3,0,1,1,6,7,3,0,2,10,1,6,5,7,3,0,4,1,6,5,7,3,11,10,2,9,1,6,7,3,
  11,10,2,1,6,5,7,3,0,1,1,6,7,3,0,2,10,1,6,5,7,3,0,4,1,6,5,7,3,11,10,0,7,3,1,5,7,3,0,2,4,1,5,7,3,
  0,2,10,2,6,0,8,1,1,5,7,3,0,2,10,1,5,7,3,0,2,4,1,5,7,3,0,2,10,2,6,1,5,7,3,0,2,10,1,5,7,3,0,2,4,
  1,5,7,3,0,2,10,1,5,7,3,0,2,10,1,5,7,3,0,2,4,1,5,7,3,0,2,10,0,2,4,10]
private theorem hc_14B_265 : checkStream 14 300 13 [[4,3,2,1],[9,8,0],[10,4,0],[11,7,0],[12,2,0],[7,6],[5],[3,5],[1],[1],[2],[3],[4]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,6,4,2,1],[11,10,9,8,7,6,3,1],[0],[4,3,2,1],[4,2,1],[4,3,2],[4,3,2],[4,3],[4],[]] s_14B_265 = some [] := by rfl
private lemma n_14B_265 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[9,8,0],[10,4,0],[11,7,0],[12,2,0],[7,6],[5],[3,5],[1],[1],[2],[3],[4]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,6,4,2,1],[11,10,9,8,7,6,3,1],[0],[4,3,2,1],[4,2,1],[4,3,2],[4,3,2],[4,3],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_265

private lemma n_14B_266 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[10,4,0],[11,7,0],[2,0],[7,6],[5],[3,5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,6,4,2,1],[3,1],[0],[3,2,1],[2,1],[3,2],[3,2],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [6,7,8,9,10,11]) rfl (
    StepProof.sub (fun hs' => n_14B_264 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 3 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_265 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_267 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[9,8,0],[10,4,0],[7,0],[2,0],[7,6],[5],[3,5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[6,4,2,1],[3,1],[0],[3,2,1],[2,1],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [8,9,10]) rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_266 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    ))

private def s_14B_268 : List Nat := [
  7,2,7,0,0,4,0,0,1,0,0,1,0,0,2,0,0,3,0,0,3,13,2,13,0,0,4,0,0,1,0,0,1,0,0,2,0,0,3,0,0,3,0,7,5,
  1,7,5,6,4,0,1,1,7,5,6,4,0,1,1,7,5,6,4,0,2,1,7,5,6,4,0,3,1,7,5,6,4,0,3,2,7,1,5,6,4,2,0,1,1,
  5,6,4,2,0,1,2,10,0,2,4,1,7,5,6,4,0,1,1,7,5,6,4,0,1,1,7,5,6,4,0,3,1,7,5,6,4,0,3,13,0,10,2,1,10,
  7,6,4,0,1,1,10,7,6,4,0,1,1,10,7,6,4,0,3,1,10,7,6,4,0,3,1,5,6,4,2,0,3,1,5,6,4,2,0,3,13,2,13,0,0,
  1,0,0,1,0,0,2,0,0,3,0,0,3,1,7,5,6,4,0,1,1,7,5,6,4,0,1,1,7,5,6,4,0,2,1,7,5,6,4,0,3,1,7,5,6,
  4,0,3,1,5,6,4,2,0,1,1,5,6,4,2,0,1,2,6,0,4,2,1,5,7,10,2,0,1,1,5,7,10,2,0,1,0,4,2,1,5,7,10,2,0,
  3,1,5,7,10,2,0,3,7,1,5,6,4,2,0,3,1,5,6,4,2,0,3,0,5,6,1,5,6,4,2,0,3,1,5,6,4,2,0,3,7]
private theorem hc_14B_268 : checkStream 14 300 13 [[4,3,2,1],[9,8,0],[10,4,0],[12,11,0],[6,2,0],[7,6],[4,5],[5],[1],[1],[2],[3],[3]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,7,6,4,2,1],[3,1],[0],[3,2,1],[3,2,1],[3,2],[3,2],[3],[],[]] s_14B_268 = some [] := by rfl
private lemma n_14B_268 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[9,8,0],[10,4,0],[12,11,0],[6,2,0],[7,6],[4,5],[5],[1],[1],[2],[3],[3]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,7,6,4,2,1],[3,1],[0],[3,2,1],[3,2,1],[3,2],[3,2],[3],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_268

private def s_14B_269 : List Nat := [
  6,2,6,0,0,4,0,0,1,0,0,1,0,0,2,0,0,3,0,0,3,13,2,13,0,0,4,0,0,1,0,0,1,0,0,2,0,0,3,0,0,3,0,6,5,
  1,6,5,7,4,0,1,1,6,5,7,4,0,1,1,6,5,7,4,0,2,1,6,5,7,4,0,3,1,6,5,7,4,0,3,2,6,1,5,7,4,2,0,1,1,
  5,7,4,2,0,1,2,10,0,2,4,1,6,5,7,4,0,1,1,6,5,7,4,0,1,1,6,5,7,4,0,3,1,6,5,7,4,0,3,13,0,10,2,1,10,
  6,7,4,0,1,1,10,6,7,4,0,1,1,10,6,7,4,0,3,1,10,6,7,4,0,3,1,5,7,4,2,0,3,1,5,7,4,2,0,3,13,2,13,0,0,
  1,0,0,1,0,0,2,0,0,3,0,0,3,1,6,5,7,4,0,1,1,6,5,7,4,0,1,1,6,5,7,4,0,2,1,6,5,7,4,0,3,1,6,5,7,
  4,0,3,1,5,7,4,2,0,1,1,5,7,4,2,0,1,2,6,1,5,7,4,2,0,3,1,5,7,4,2,0,3,7,0,4,2,1,5,6,10,2,0,1,1,
  5,6,10,2,0,1,0,4,2,1,5,6,10,2,0,3,1,5,6,10,2,0,3,0,5,6,1,5,7,4,2,0,3,1,5,7,4,2,0,3,6]
private theorem hc_14B_269 : checkStream 14 300 13 [[4,3,2,1],[9,8,0],[10,4,0],[12,11,0],[7,2,0],[7,6],[5],[4,5],[1],[1],[2],[3],[3]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,7,6,4,2,1],[6,3,1],[0],[4,3,2,1],[3,2,1],[3,2],[3,2],[3],[],[]] s_14B_269 = some [] := by rfl
private lemma n_14B_269 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[9,8,0],[10,4,0],[12,11,0],[7,2,0],[7,6],[5],[4,5],[1],[1],[2],[3],[3]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,7,6,4,2,1],[6,3,1],[0],[4,3,2,1],[3,2,1],[3,2],[3,2],[3],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_269

private def s_14B_270 : List Nat := [
  10,0,2,4,2,7,2,7,2,10,2,8,0,10,2,1,10,6,5,7,0,1,1,10,6,5,7,0,3,1,10,6,5,7,0,3,1,10,6,5,7,0,4,2,8,
  1,1,9,10,6,5,7,1,1,0,7,5,6,10,1,1,9,10,2,0,3,1,1,9,10,2,0,3,1,1,9,10,2,0,4,2,11,0,10,2,1,10,6,5,7,
  0,1,1,10,6,5,7,0,1,1,10,6,5,7,0,3,1,10,6,5,7,0,4,2,11,1,3,12,10,6,5,7,1,3,12,10,2,0,1,1,3,12,10,2,0,
  1,1,3,0,7,5,6,10,1,3,12,10,2,0,4,0,2,4,0,0,1,0,0,1,0,0,2,0,0,3,0,0,3,0,0,4,2,7,1,5,6,10,2,0,1,
  1,5,6,10,2,0,1,0,5,6,1,5,6,10,2,0,3,1,5,6,10,2,0,3,1,5,6,10,2,0,4,1,5,6,10,2,0,1,1,5,6,10,2,0,1,
  0,5,6,1,5,6,10,2,0,3,1,5,6,10,2,0,3,1,5,6,10,2,0,4,2,6,2,6,2,10,2,8,0,10,2,1,10,7,5,6,0,1,1,10,7,
  5,6,0,3,1,10,7,5,6,0,3,1,10,7,5,6,0,4,2,8,1,1,9,10,7,5,6,1,1,0,6,5,7,10,1,1,9,10,2,0,3,1,1,9,10,
  2,0,3,1,1,9,10,2,0,4,2,11,0,10,2,1,10,7,5,6,0,1,1,10,7,5,6,0,1,1,10,7,5,6,0,3,1,10,7,5,6,0,4,2,11,
  1,3,12,10,7,5,6,1,3,12,10,2,0,1,1,3,12,10,2,0,1,1,3,0,6,5,7,10,1,3,12,10,2,0,4,0,2,4,0,0,1,0,0,1,0,
  0,3,0,0,3,0,0,4,2,6,1,5,7,10,2,0,1,1,5,7,10,2,0,1,1,5,7,10,2,0,3,1,5,7,10,2,0,3,1,5,7,10,2,0,4,
  1,5,7,10,2,0,1,1,5,7,10,2,0,1,1,5,7,10,2,0,3,1,5,7,10,2,0,3,1,5,7,10,2,0,4,2,10,0,8,1,2,13,0,4,2,
  2,13,0,6,5,1,4,2,0,3,11,10,1,4,0,2,10,8,1,0,4,2,1,4,2,0,1,8,10,1,4,0,2,10,11,3,2,13,1,4,2,0,3,11,10,
  1,4,0,2,10,8,1,0,4,2,1,4,2,0,1,8,10,1,4,0,2,10,11,3,1,4,2,0,3,11,10,1,4,0,2,10,8,1,0,4,2,1,4,2,0,
  1,8,10,1,4,0,2,10,11,3,2,13,0,4,2,2,13,0,6,5,1,4,2,0,3,12,10,1,4,0,2,10,8,1,0,4,2,1,4,0,2,10,12,3,1,
  4,2,0,1,8,10,2,13,1,4,2,0,3,12,10,1,4,0,2,10,8,1,0,4,2,1,4,0,2,10,12,3,1,4,2,0,1,8,10,1,4,2,0,3,12,
  10,1,4,0,2,10,8,1,0,4,2,1,4,0,2,10,12,3,1,4,2,0,1,8,10,0,2,4,2,10,2,13,0,4,2,2,13,0,6,5,1,4,0,2,10,
  9,1,1,4,2,0,3,11,10,0,4,2,1,4,2,0,1,9,10,1,4,0,2,10,11,3,2,13,1,4,0,2,10,9,1,1,4,2,0,3,11,10,0,4,2,
  1,4,2,0,1,9,10,1,4,0,2,10,11,3,1,4,0,2,10,9,1,1,4,2,0,3,11,10,0,4,2,1,4,2,0,1,9,10,1,4,0,2,10,11,3,
  2,13,0,4,2,2,13,0,6,5,1,4,0,2,10,9,1,1,4,2,0,3,12,10,0,4,2,1,4,0,2,10,12,3,1,4,2,0,1,9,10,2,13,1,4,
  0,2,10,9,1,1,4,2,0,3,12,10,0,4,2,1,4,0,2,10,12,3,1,4,2,0,1,9,10,1,4,0,2,10,9,1,1,4,2,0,3,12,10,0,4,
  2,1,4,0,2,10,12,3,1,4,2,0,1,9,10,0,2,4,2,10,0,11,3,0,2,4,2,10,0,2,4,0,2,4]
private theorem hc_14B_270 : checkStream 14 300 14 [[4,3,2,1],[9,8,0],[10,4,0],[12,11,0],[13,2,0],[7,6],[5],[5],[1],[1],[2],[3],[3],[4]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,7,6,4,2,1],[12,11,10,9,8,7,6,3,1],[0],[4,3,2,1],[4,3,2,1],[4,3,2],[4,3,2],[4,3],[4],[4],[]] s_14B_270 = some [] := by rfl
private lemma n_14B_270 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[9,8,0],[10,4,0],[12,11,0],[13,2,0],[7,6],[5],[5],[1],[1],[2],[3],[3],[4]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,7,6,4,2,1],[12,11,10,9,8,7,6,3,1],[0],[4,3,2,1],[4,3,2,1],[4,3,2],[4,3,2],[4,3],[4],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_270

private lemma n_14B_271 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[9,8,0],[10,4,0],[12,11,0],[2,0],[7,6],[5],[5],[1],[1],[2],[3],[3]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,7,6,4,2,1],[3,1],[0],[3,2,1],[3,2,1],[3,2],[3,2],[3],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [6,7,8,9,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_14B_268 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_269 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_270 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    )    ))

private lemma n_14B_272 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[10,4,0],[11,0],[2,0],[7,6],[5],[5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[10,9,8,7,6,4,2,1],[3,1],[0],[3,2,1],[3,2,1],[3,2],[3,2],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14B_271 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14B_273 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[9,8,0],[10,4,0],[0],[2,0],[7,6],[5],[5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,3,1],[2,1],[1],[0],[2,1],[2,1],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,8,9,10]) rfl (
    StepProof.c4 0 2 rfl (
    StepProof.sub (fun hs' => n_14B_263 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_267 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_272 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_274 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[9,8,0],[4,0],[0],[2,0],[7,6],[5],[5],[1],[1]] [[5],[7,6,4,3,2],[3,1],[2,1],[1],[0],[1],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [6,7,8,9]) rfl (
    StepProof.sub (fun hs' => n_14B_256 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_259 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_273 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    ))

private def s_14B_275 : List Nat := [
  4,0,0,2,0,0,3,0,0,1,0,0,1,0,0,2,6,2,11,0,4,3,0,4,3,2,11,0,8,1,1,4,3,7,5,6,2,7,0,3,4,1,5,6,0,
  3,4,11,1,3,0,4,11,8,1,2,10,0,2,6,1,2,6,0,3,4,11,1,2,0,4,11,8,1,1,2,6,0,1,8,11,13,0,10,2,1,10,2,0,3,
  4,11,1,10,7,3,4,0,1,1,10,2,6,0,1,8,1,10,2,0,1,8,11,1,3,4,0,1,8,11,10,0,2,6,1,2,6,0,3,4,11,1,2,0,4,
  11,8,1,1,2,6,0,1,8,11,1,2,6,0,4,3,7,2,11,1,4,3,7,5,6,2,7,0,3,4,1,3,0,4,11,9,1,1,5,6,0,3,4,11,2,
  10,0,2,6,1,2,0,4,11,9,1,1,2,6,0,3,4,11,1,2,6,0,1,9,11,13,0,10,2,1,10,7,3,4,0,1,1,10,2,0,3,4,11,1,10,
  2,6,0,1,9,1,10,2,0,1,9,11,1,3,4,0,1,9,11,10,0,2,6,1,2,0,4,11,9,1,1,2,6,0,3,4,11,1,2,6,0,1,9,11,1,
  2,6,0,4,3,7,1,4,3,7,5,6,2,11,7,0,3,4,2,8,0,7,3,1,7,5,6,2,0,1,1,7,3,4,0,6,2,1,7,5,6,0,4,11,1,
  7,5,6,0,4,11,2,8,1,1,9,7,5,6,2,1,1,0,2,6,5,7,1,1,9,7,3,0,2,1,1,9,7,3,4,11,1,1,9,7,3,4,11,2,10,
  0,2,6,1,7,5,6,2,0,1,1,7,5,6,2,0,1,1,2,6,0,3,4,11,1,2,6,0,3,4,11,1,5,6,0,3,4,11,1,5,6,0,3,4,11,
  2,10,1,2,6,5,7,3,4,1,2,6,7,3,0,1,1,2,6,7,3,0,1,1,2,6,5,7,3,4,10,11,0,4,3,2,11,0,8,1,1,4,3,7,6,
  2,10,1,4,3,7,6,2,10,2,11,1,4,3,7,6,2,10,1,4,3,7,6,2,10,1,4,3,7,6,2,10,1,4,3,7,6,2,10,1,5,7,3,4,0,
  1,1,5,7,3,4,0,1,1,5,7,3,4,0,2,2,7,0,3,4,1,5,6,11,4,0,1,1,5,6,11,4,0,1,1,3,0,4,11,6,2,0,3,4,10,
  1,2,6,5,7,3,4,1,2,6,11,4,0,1,1,2,6,11,4,0,1,0,2,6,1,2,6,11,4,3,7,10,12,0,6,2,0,6,5,1,6,5,7,3,0,
  1,1,6,5,7,3,0,1,0,6,2,1,6,5,7,3,0,4,12]
private theorem hc_14B_275 : checkStream 14 300 11 [[4,3,2,1],[9,8,0],[10,6,0],[7,4,0],[3,0],[7,6],[2,5],[3,5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,4,3,1],[6,2,1],[2,1],[0],[3,1],[2,1],[2],[2],[]] s_14B_275 = some [] := by rfl
private lemma n_14B_275 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[9,8,0],[10,6,0],[7,4,0],[3,0],[7,6],[2,5],[3,5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,4,3,1],[6,2,1],[2,1],[0],[3,1],[2,1],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_275

private def s_14B_276 : List Nat := [
  6,2,11,0,3,4,0,3,4,2,11,0,8,1,1,3,4,7,5,6,2,7,0,4,3,1,5,6,0,4,3,11,1,4,0,3,11,8,1,2,10,0,2,6,1,
  2,6,0,4,3,11,1,2,0,3,11,8,1,1,2,6,0,1,8,11,13,0,10,2,1,10,2,0,4,3,11,1,10,7,4,3,0,1,1,10,2,6,0,1,8,
  1,10,2,0,1,8,11,1,4,3,0,1,8,11,10,0,2,6,1,2,6,0,4,3,11,1,2,0,3,11,8,1,1,2,6,0,1,8,11,1,2,6,0,3,4,
  7,2,11,1,3,4,7,5,6,2,7,0,4,3,1,4,0,3,11,9,1,1,5,6,0,4,3,11,2,10,0,2,6,1,2,0,3,11,9,1,1,2,6,0,4,
  3,11,1,2,6,0,1,9,11,13,0,10,2,1,10,7,4,3,0,1,1,10,2,0,4,3,11,1,10,2,6,0,1,9,1,10,2,0,1,9,11,1,4,3,0,
  1,9,11,10,0,2,6,1,2,0,3,11,9,1,1,2,6,0,4,3,11,1,2,6,0,1,9,11,1,2,6,0,3,4,7,1,3,4,7,5,6,2,11,7,0,
  4,3,2,8,0,7,4,1,7,5,6,2,0,1,1,7,4,3,0,6,2,1,7,5,6,0,3,11,1,7,5,6,0,3,11,2,8,1,1,9,7,5,6,2,1,
  1,0,2,6,5,7,1,1,9,7,4,0,2,1,1,9,7,4,3,11,1,1,9,7,4,3,11,2,10,0,2,6,1,7,5,6,2,0,1,1,7,5,6,2,0,
  1,1,2,6,0,4,3,11,1,2,6,0,4,3,11,1,5,6,0,4,3,11,1,5,6,0,4,3,11,2,10,1,2,6,5,7,4,3,1,2,6,7,4,0,1,
  1,2,6,7,4,0,1,1,2,6,5,7,4,3,10,11,0,3,4,2,11,0,8,1,1,3,4,7,6,2,10,1,3,4,7,6,2,10,2,11,1,3,4,7,6,
  2,10,1,3,4,7,6,2,10,1,3,4,7,6,2,10,1,3,4,7,6,2,10,1,5,7,4,3,0,1,1,5,7,4,3,0,1,1,5,7,4,3,0,2,2,
  7,0,4,3,1,5,6,11,3,0,1,1,5,6,11,3,0,1,1,4,0,3,11,6,2,0,4,3,10,1,2,6,5,7,4,3,1,2,6,11,3,0,1,1,2,
  6,11,3,0,1,0,2,6,1,2,6,11,3,4,7,10,12,0,6,2,0,6,5,1,6,5,7,4,0,1,1,6,5,7,4,0,1,0,6,2,1,6,5,7,4,
  0,3,12]
private theorem hc_14B_276 : checkStream 14 300 12 [[4,3,2,1],[9,8,0],[10,6,0],[11,4,0],[7,3,0],[7,6],[2,5],[4,5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,4,3,1],[10,9,8,7,6,2,1],[6,2,1],[0],[4,3,1],[3,2,1],[3,2],[3,2],[3],[]] s_14B_276 = some [] := by rfl
private lemma n_14B_276 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[10,6,0],[11,4,0],[7,3,0],[7,6],[2,5],[4,5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,4,3,1],[10,9,8,7,6,2,1],[6,2,1],[0],[4,3,1],[3,2,1],[3,2],[3,2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_276

private def s_14B_277 : List Nat := [
  11,0,3,4,2,7,2,7,0,0,1,0,0,1,0,0,2,0,0,3,0,0,4,13,1,7,5,6,11,3,4,1,7,5,6,2,0,1,1,7,5,6,2,0,1,
  1,7,0,3,11,6,2,1,7,5,6,2,0,3,1,7,5,6,2,0,4,1,5,6,11,3,0,1,1,5,6,11,3,0,1,1,5,6,11,3,0,2,0,5,6,
  1,5,6,2,0,3,4,7,1,3,4,0,2,6,5,2,11,0,8,1,2,12,0,4,3,1,4,0,3,11,10,2,1,4,3,0,2,6,5,1,4,3,0,2,10,
  11,1,4,0,3,11,8,1,1,4,3,0,1,8,11,0,4,3,12,0,3,4,12,0,4,3,2,12,0,6,5,1,6,2,0,4,3,11,1,4,0,3,11,8,1,
  0,6,2,1,4,3,0,1,8,11,1,4,3,0,2,6,5,2,12,0,8,1,1,8,11,3,4,0,2,0,8,11,1,4,0,3,11,8,1,2,12,1,4,3,0,
  1,8,11,1,4,3,0,1,8,11,2,11,2,12,0,4,3,1,4,0,3,11,10,2,1,4,3,0,2,6,5,1,4,0,3,11,9,1,1,4,3,0,2,10,11,
  1,4,3,0,1,9,11,0,4,3,12,0,3,4,12,0,4,3,2,12,0,6,5,1,4,0,3,11,9,1,1,6,2,0,4,3,11,0,6,2,1,4,3,0,1,
  9,11,1,4,3,0,2,6,5,1,4,0,3,11,9,1,2,12,1,9,11,3,4,0,2,0,9,11,2,12,1,4,3,0,1,9,11,1,4,3,0,1,9,11,2,
  11,0,3,4,7,1,5,6,2,10,11,3,2,7,2,8,1,7,6,2,10,11,3,1,7,5,6,2,0,1,1,7,6,2,0,3,11,1,7,5,6,2,0,4,1,
  7,5,6,2,10,11,2,9,1,7,6,2,10,11,3,1,7,5,6,2,0,1,1,7,6,2,0,3,11,1,7,5,6,2,0,4,1,7,5,6,2,10,11,0,6,
  2,1,5,6,2,0,3,4,1,5,6,2,0,3,11,2,7,0,8,1,1,5,6,2,0,3,11,1,5,6,2,0,3,4,1,5,6,2,0,3,11,2,7,1,5,
  6,2,0,3,11,1,5,6,2,0,3,4,1,5,6,2,0,3,11,1,5,6,2,0,3,11,1,5,6,2,0,3,4,1,5,6,2,0,3,11,0,3,4,11]
private theorem hc_14B_277 : checkStream 14 300 13 [[4,3,2,1],[9,8,0],[10,6,0],[11,4,0],[12,3,0],[7,6],[2,5],[5],[1],[1],[2],[3],[4]] [[5],[7,6,4,3,2],[9,8,7,4,3,1],[10,9,8,7,6,2,1],[11,10,9,8,7,6,2,1],[0],[4,3,1],[4,3,2,1],[4,3,2],[4,3,2],[4,3],[4],[]] s_14B_277 = some [] := by rfl
private lemma n_14B_277 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[9,8,0],[10,6,0],[11,4,0],[12,3,0],[7,6],[2,5],[5],[1],[1],[2],[3],[4]] [[5],[7,6,4,3,2],[9,8,7,4,3,1],[10,9,8,7,6,2,1],[11,10,9,8,7,6,2,1],[0],[4,3,1],[4,3,2,1],[4,3,2],[4,3,2],[4,3],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_277

private lemma n_14B_278 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[10,6,0],[11,4,0],[3,0],[7,6],[2,5],[5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,4,3,1],[10,9,8,7,6,2,1],[2,1],[0],[3,1],[3,2,1],[3,2],[3,2],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [6,7,8,9,10,11]) rfl (
    StepProof.c4 0 2 rfl (
    StepProof.sub (fun hs' => n_14B_276 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_277 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_279 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[9,8,0],[10,6,0],[4,0],[3,0],[7,6],[2,5],[5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,4,3,1],[2,1],[2,1],[0],[1],[2,1],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [6,7,8,9,10]) rfl (
    StepProof.c4 0 2 rfl (
    StepProof.sub (fun hs' => n_14B_275 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_278 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_14B_280 : List Nat := [
  3,0,0,1,0,0,1,0,0,2,4,0,0,2,0,0,3,0,0,1,0,0,1,0,0,2,0,0,3,4,6,2,11,2,11,0,0,3,0,0,1,0,0,1,0,
  0,2,0,0,4,0,0,4,2,11,1,3,7,5,6,0,1,1,3,7,5,6,0,1,1,3,7,5,6,0,2,1,3,7,5,6,0,4,1,3,7,5,6,0,4,
  1,3,7,5,6,0,1,1,3,7,5,6,0,1,1,3,7,5,6,0,2,1,3,7,5,6,0,4,1,3,7,5,6,0,4,2,10,2,10,0,0,1,0,0,1,
  0,0,3,0,0,4,0,0,4,1,2,6,7,3,0,1,1,2,6,7,3,0,1,2,10,1,2,6,7,3,0,4,1,2,6,7,3,0,4,1,2,6,7,3,0,
  4,1,2,6,7,3,0,4,2,7,2,9,1,1,8,6,5,7,3,1,1,0,3,7,5,6,1,1,0,7,5,6,2,1,1,8,6,2,0,3,1,1,8,6,2,
  0,4,1,1,8,6,2,0,4,0,5,6,1,3,0,2,6,8,1,1,3,0,1,8,6,2,1,5,6,8,1,0,3,1,5,6,8,1,0,4,1,5,6,8,1,
  0,4,2,7,2,8,1,1,9,6,5,7,3,1,1,0,3,7,5,6,1,1,0,7,5,6,2,1,1,9,6,2,0,3,1,1,9,6,2,0,4,1,1,9,6,
  2,0,4,1,3,0,2,6,9,1,0,5,6,1,3,0,1,9,6,2,1,5,6,9,1,0,3,1,5,6,9,1,0,4,1,5,6,9,1,0,4,2,7,2,10,
  0,6,2,1,2,6,5,7,0,1,1,2,6,5,7,0,1,1,2,6,5,7,0,3,1,2,6,5,7,0,4,1,2,6,5,7,0,4,1,5,6,10,2,0,1,
  1,5,6,10,2,0,1,0,5,6,1,5,6,10,2,0,3,1,5,6,10,2,0,4,1,5,6,10,2,0,4,2,11,0,6,2,0,6,5,1,6,5,7,3,0,
  1,1,6,5,7,3,0,1,0,6,2,1,6,5,7,3,0,4,1,6,5,7,3,0,4,2,7,2,13,1,4,12,6,5,7,3,1,4,12,6,2,0,1,1,4,
  12,6,2,0,1,1,4,0,7,5,6,2,1,4,12,6,2,0,3,1,4,0,3,7,5,6,1,5,6,12,4,0,1,1,5,6,12,4,0,1,1,3,0,4,12,
  6,2,1,5,6,12,4,0,3,0,5,6,1,3,0,2,6,12,4,2,7,2,12,1,4,13,6,5,7,3,1,4,13,6,2,0,1,1,4,13,6,2,0,1,1,
  4,0,7,5,6,2,1,4,13,6,2,0,3,1,4,0,3,7,5,6,1,5,6,13,4,0,1,1,5,6,13,4,0,1,1,3,0,4,13,6,2,1,5,6,13,
  4,0,3,1,3,0,2,6,13,4,0,5,6]
private theorem hc_14B_280 : checkStream 14 300 11 [[4,3,2,1],[9,8,0],[10,6,0],[7,0],[0],[7,6],[2,5],[3,5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,4,3,1],[6,4,2,1],[3,2,1],[0],[3,1],[2,1],[2],[2],[]] s_14B_280 = some [] := by rfl
private lemma n_14B_280 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[9,8,0],[10,6,0],[7,0],[0],[7,6],[2,5],[3,5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,4,3,1],[6,4,2,1],[3,2,1],[0],[3,1],[2,1],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_280

private def s_14B_281 : List Nat := [
  3,4,0,0,2,2,4,0,0,1,0,0,1,0,0,2,0,0,3,0,0,3,6,2,13,2,13,0,0,4,0,0,1,0,0,1,0,0,2,0,0,3,0,0,3,
  2,13,1,4,7,5,6,0,1,1,4,7,5,6,0,1,1,4,7,5,6,0,2,1,4,7,5,6,0,3,1,4,7,5,6,0,3,1,4,7,5,6,0,1,1,
  4,7,5,6,0,1,1,4,7,5,6,0,2,1,4,7,5,6,0,3,1,4,7,5,6,0,3,2,10,2,10,0,0,1,0,0,1,0,0,3,0,0,3,0,0,
  4,1,2,6,7,4,0,1,1,2,6,7,4,0,1,1,2,6,7,4,0,3,1,2,6,7,4,0,3,2,10,2,7,2,9,1,1,8,6,5,7,4,1,1,0,
  4,7,5,6,1,1,0,7,5,6,2,1,1,8,6,2,0,3,1,1,8,6,2,0,3,1,1,8,6,2,0,4,0,5,6,1,4,0,2,6,8,1,1,4,0,
  1,8,6,2,1,5,6,8,1,0,3,1,5,6,8,1,0,3,1,5,6,8,1,0,4,2,7,2,8,1,1,9,6,5,7,4,1,1,0,4,7,5,6,1,1,
  0,7,5,6,2,1,1,9,6,2,0,3,1,1,9,6,2,0,3,1,1,9,6,2,0,4,1,4,0,2,6,9,1,0,5,6,1,4,0,1,9,6,2,1,5,
  6,9,1,0,3,1,5,6,9,1,0,3,1,5,6,9,1,0,4,2,7,2,10,0,6,2,1,2,6,5,7,0,1,1,2,6,5,7,0,1,1,2,6,5,7,
  0,3,1,2,6,5,7,0,3,1,2,6,5,7,0,4,1,5,6,10,2,0,1,1,5,6,10,2,0,1,0,5,6,1,5,6,10,2,0,3,1,5,6,10,2,
  0,3,1,5,6,10,2,0,4,2,7,2,12,1,3,11,6,5,7,4,1,3,11,6,2,0,1,1,3,11,6,2,0,1,1,3,0,7,5,6,2,1,3,0,4,
  7,5,6,1,3,11,6,2,0,4,1,5,6,11,3,0,1,1,5,6,11,3,0,1,1,4,0,3,11,6,2,0,5,6,1,4,0,2,6,11,3,1,5,6,11,
  3,0,4,2,7,2,11,1,3,12,6,5,7,4,1,3,12,6,2,0,1,1,3,12,6,2,0,1,1,3,0,7,5,6,2,1,3,0,4,7,5,6,1,3,12,
  6,2,0,4,1,5,6,12,3,0,1,1,5,6,12,3,0,1,1,4,0,3,12,6,2,1,4,0,2,6,12,3,0,5,6,1,5,6,12,3,0,4,2,13,0,
  6,2,0,6,5,1,6,5,7,4,0,1,1,6,5,7,4,0,1,0,6,2,1,6,5,7,4,0,3,1,6,5,7,4,0,3,0,0,1,0,0,1,0,0,2,
  0,0,3,0,0,3,4]
private theorem hc_14B_281 : checkStream 14 300 12 [[4,3,2,1],[9,8,0],[10,6,0],[11,0],[0],[7,6],[2,5],[5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,4,3,1],[10,9,8,7,6,4,2,1],[3,2,1],[0],[3,1],[3,2,1],[3,2],[3,2],[3],[]] s_14B_281 = some [] := by rfl
private lemma n_14B_281 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[10,6,0],[11,0],[0],[7,6],[2,5],[5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,4,3,1],[10,9,8,7,6,4,2,1],[3,2,1],[0],[3,1],[3,2,1],[3,2],[3,2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_281

private lemma n_14B_282 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[9,8,0],[10,6,0],[0],[0],[7,6],[2,5],[5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,4,3,1],[2,1],[2,1],[0],[1],[2,1],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,8,9,10]) rfl (
    StepProof.sub (fun hs' => n_14B_279 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 2 rfl (
    StepProof.sub (fun hs' => n_14B_280 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_281 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_283 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[9,8,0],[6,0],[0],[0],[7,6],[2,5],[5],[1],[1]] [[5],[7,6,4,3,2],[4,3,1],[2,1],[2,1],[0],[1],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [7,8,9]) rfl (
    StepProof.c4 6 5 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_282 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    ))

private def s_14B_284 : List Nat := [
  4,0,0,3,0,0,2,0,0,1,0,0,1,0,0,2,7,2,11,0,4,3,0,4,3,2,11,0,8,1,1,4,3,6,5,7,2,6,0,3,4,1,5,7,0,
  3,4,11,1,3,0,4,11,8,1,2,10,0,2,7,1,2,7,0,3,4,11,1,2,0,4,11,8,1,1,2,7,0,1,8,11,13,0,10,2,1,10,2,0,3,
  4,11,1,10,6,3,4,0,1,1,10,2,7,0,1,8,1,10,2,0,1,8,11,1,3,4,0,1,8,11,10,0,2,7,1,2,7,0,3,4,11,1,2,0,4,
  11,8,1,1,2,7,0,1,8,11,1,2,7,0,4,3,6,2,11,1,4,3,6,5,7,2,6,0,3,4,1,3,0,4,11,9,1,1,5,7,0,3,4,11,2,
  10,0,2,7,1,2,0,4,11,9,1,1,2,7,0,3,4,11,1,2,7,0,1,9,11,13,0,10,2,1,10,6,3,4,0,1,1,10,2,0,3,4,11,1,10,
  2,7,0,1,9,1,10,2,0,1,9,11,1,3,4,0,1,9,11,10,0,2,7,1,2,0,4,11,9,1,1,2,7,0,3,4,11,1,2,7,0,1,9,11,1,
  2,7,0,4,3,6,1,4,3,6,5,7,2,11,6,0,3,4,2,8,0,6,3,1,6,5,7,2,0,1,1,6,3,4,0,7,2,1,6,5,7,0,4,11,1,
  6,5,7,0,4,11,2,8,1,1,9,6,5,7,2,1,1,0,2,7,5,6,1,1,9,6,3,0,2,1,1,9,6,3,4,11,1,1,9,6,3,4,11,2,10,
  0,2,7,1,6,5,7,2,0,1,1,6,5,7,2,0,1,1,2,7,0,3,4,11,1,2,7,0,3,4,11,1,5,7,0,3,4,11,1,5,7,0,3,4,11,
  2,10,1,2,7,5,6,3,4,1,2,7,6,3,0,1,1,2,7,6,3,0,1,1,2,7,5,6,3,4,10,11,0,4,3,2,11,0,8,1,1,4,3,6,7,
  2,10,1,4,3,6,7,2,10,2,11,1,4,3,6,7,2,10,1,4,3,6,7,2,10,1,4,3,6,7,2,10,1,4,3,6,7,2,10,1,5,6,3,4,0,
  1,1,5,6,3,4,0,1,1,5,6,3,4,0,2,2,6,0,3,4,1,5,7,11,4,0,1,1,5,7,11,4,0,1,1,3,0,4,11,7,2,0,3,4,10,
  1,2,7,5,6,3,4,1,2,7,11,4,0,1,1,2,7,11,4,0,1,0,2,7,1,2,7,11,4,3,6,10,12,0,7,2,0,7,5,1,7,5,6,3,0,
  1,1,7,5,6,3,0,1,0,7,2,1,7,5,6,3,0,4,12]
private theorem hc_14B_284 : checkStream 14 300 11 [[4,3,2,1],[9,8,0],[10,7,0],[6,4,0],[3,0],[7,6],[3,5],[2,5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,6,4,3,1],[2,1],[2,1],[0],[2,1],[1],[2],[2],[]] s_14B_284 = some [] := by rfl
private lemma n_14B_284 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[9,8,0],[10,7,0],[6,4,0],[3,0],[7,6],[3,5],[2,5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,6,4,3,1],[2,1],[2,1],[0],[2,1],[1],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_284

private def s_14B_285 : List Nat := [
  7,2,11,0,3,4,0,3,4,2,11,0,8,1,1,3,4,6,5,7,2,6,0,4,3,1,5,7,0,4,3,11,1,4,0,3,11,8,1,2,10,0,2,7,1,
  2,7,0,4,3,11,1,2,0,3,11,8,1,1,2,7,0,1,8,11,13,0,10,2,1,10,2,0,4,3,11,1,10,6,4,3,0,1,1,10,2,7,0,1,8,
  1,10,2,0,1,8,11,1,4,3,0,1,8,11,10,0,2,7,1,2,7,0,4,3,11,1,2,0,3,11,8,1,1,2,7,0,1,8,11,1,2,7,0,3,4,
  6,2,11,1,3,4,6,5,7,2,6,0,4,3,1,4,0,3,11,9,1,1,5,7,0,4,3,11,2,10,0,2,7,1,2,0,3,11,9,1,1,2,7,0,4,
  3,11,1,2,7,0,1,9,11,13,0,10,2,1,10,6,4,3,0,1,1,10,2,0,4,3,11,1,10,2,7,0,1,9,1,10,2,0,1,9,11,1,4,3,0,
  1,9,11,10,0,2,7,1,2,0,3,11,9,1,1,2,7,0,4,3,11,1,2,7,0,1,9,11,1,2,7,0,3,4,6,1,3,4,6,5,7,2,11,6,0,
  4,3,2,8,0,6,4,1,6,5,7,2,0,1,1,6,4,3,0,7,2,1,6,5,7,0,3,11,1,6,5,7,0,3,11,2,8,1,1,9,6,5,7,2,1,
  1,0,2,7,5,6,1,1,9,6,4,0,2,1,1,9,6,4,3,11,1,1,9,6,4,3,11,2,10,0,2,7,1,6,5,7,2,0,1,1,6,5,7,2,0,
  1,1,2,7,0,4,3,11,1,2,7,0,4,3,11,1,5,7,0,4,3,11,1,5,7,0,4,3,11,2,10,1,2,7,5,6,4,3,1,2,7,6,4,0,1,
  1,2,7,6,4,0,1,1,2,7,5,6,4,3,10,11,0,3,4,2,11,0,8,1,1,3,4,6,7,2,10,1,3,4,6,7,2,10,2,11,1,3,4,6,7,
  2,10,1,3,4,6,7,2,10,1,3,4,6,7,2,10,1,3,4,6,7,2,10,1,5,6,4,3,0,1,1,5,6,4,3,0,1,1,5,6,4,3,0,2,2,
  6,0,4,3,1,5,7,11,3,0,1,1,5,7,11,3,0,1,1,4,0,3,11,7,2,0,4,3,10,1,2,7,5,6,4,3,1,2,7,11,3,0,1,1,2,
  7,11,3,0,1,0,2,7,1,2,7,11,3,4,6,10,12,0,7,2,0,7,5,1,7,5,6,4,0,1,1,7,5,6,4,0,1,0,7,2,1,7,5,6,4,
  0,3,12]
private theorem hc_14B_285 : checkStream 14 300 12 [[4,3,2,1],[9,8,0],[10,7,0],[11,4,0],[6,3,0],[7,6],[4,5],[2,5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,6,4,3,1],[10,9,8,7,6,2,1],[2,1],[0],[3,2,1],[3,1],[3,2],[3,2],[3],[]] s_14B_285 = some [] := by rfl
private lemma n_14B_285 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[10,7,0],[11,4,0],[6,3,0],[7,6],[4,5],[2,5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,6,4,3,1],[10,9,8,7,6,2,1],[2,1],[0],[3,2,1],[3,1],[3,2],[3,2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_285

private def s_14B_286 : List Nat := [
  11,0,3,4,1,3,4,0,2,7,5,2,6,2,6,0,0,1,0,0,1,0,0,2,0,0,4,13,1,6,5,7,11,3,4,1,6,5,7,2,0,1,1,6,5,
  7,2,0,1,1,6,0,3,11,7,2,1,6,5,7,2,0,3,1,6,5,7,2,0,4,1,5,7,11,3,0,1,1,5,7,11,3,0,1,1,5,7,11,3,0,
  2,1,5,7,2,0,3,4,6,2,11,0,8,1,2,12,0,4,3,1,4,3,0,2,7,5,1,4,0,3,11,10,2,1,4,3,0,2,10,11,1,4,0,3,11,
  8,1,1,4,3,0,1,8,11,0,4,3,12,0,3,4,12,0,4,3,1,4,3,0,2,7,5,2,12,1,7,2,0,4,3,11,1,4,0,3,11,8,1,0,7,
  2,1,4,3,0,1,8,11,2,12,0,8,1,1,8,11,3,4,0,2,0,8,11,1,4,0,3,11,8,1,2,12,1,4,3,0,1,8,11,1,4,3,0,1,8,
  11,2,11,2,12,0,4,3,1,4,3,0,2,7,5,1,4,0,3,11,10,2,1,4,0,3,11,9,1,1,4,3,0,2,10,11,1,4,3,0,1,9,11,0,4,
  3,12,0,3,4,12,0,4,3,1,4,3,0,2,7,5,2,12,1,4,0,3,11,9,1,1,7,2,0,4,3,11,0,7,2,1,4,3,0,1,9,11,1,4,0,
  3,11,9,1,2,12,1,9,11,3,4,0,2,0,9,11,2,12,1,4,3,0,1,9,11,1,4,3,0,1,9,11,2,11,0,3,4,6,1,5,7,2,10,11,3,
  2,6,2,8,1,6,7,2,10,11,3,1,6,5,7,2,0,1,1,6,7,2,0,3,11,1,6,5,7,2,0,4,1,6,5,7,2,10,11,2,9,1,6,7,2,
  10,11,3,1,6,5,7,2,0,1,1,6,7,2,0,3,11,1,6,5,7,2,0,4,1,6,5,7,2,10,11,0,7,2,1,5,7,2,0,3,4,1,5,7,2,
  0,3,11,2,6,0,8,1,1,5,7,2,0,3,11,1,5,7,2,0,3,4,1,5,7,2,0,3,11,2,6,1,5,7,2,0,3,11,1,5,7,2,0,3,4,
  1,5,7,2,0,3,11,1,5,7,2,0,3,11,1,5,7,2,0,3,4,1,5,7,2,0,3,11,0,3,4,11]
private theorem hc_14B_286 : checkStream 14 300 13 [[4,3,2,1],[9,8,0],[10,7,0],[11,4,0],[12,3,0],[7,6],[5],[2,5],[1],[1],[2],[3],[4]] [[5],[7,6,4,3,2],[9,8,6,4,3,1],[10,9,8,7,6,2,1],[11,10,9,8,7,6,2,1],[0],[4,3,2,1],[4,3,1],[4,3,2],[4,3,2],[4,3],[4],[]] s_14B_286 = some [] := by rfl
private lemma n_14B_286 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[9,8,0],[10,7,0],[11,4,0],[12,3,0],[7,6],[5],[2,5],[1],[1],[2],[3],[4]] [[5],[7,6,4,3,2],[9,8,6,4,3,1],[10,9,8,7,6,2,1],[11,10,9,8,7,6,2,1],[0],[4,3,2,1],[4,3,1],[4,3,2],[4,3,2],[4,3],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_286

private lemma n_14B_287 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[10,7,0],[11,4,0],[3,0],[7,6],[5],[2,5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,6,4,3,1],[10,9,8,7,6,2,1],[2,1],[0],[3,2,1],[3,1],[3,2],[3,2],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [6,7,8,9,10,11]) rfl (
    StepProof.sub (fun hs' => n_14B_285 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_286 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_288 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[9,8,0],[10,7,0],[4,0],[3,0],[7,6],[5],[2,5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,6,4,3,1],[2,1],[2,1],[0],[2,1],[1],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [6,7,8,9,10]) rfl (
    StepProof.sub (fun hs' => n_14B_284 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_287 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private def s_14B_289 : List Nat := [
  3,0,0,2,0,0,1,0,0,1,0,0,2,4,0,0,3,0,0,2,0,0,1,0,0,1,0,0,2,0,0,3,4,6,2,10,2,10,0,0,2,0,0,1,0,
  0,1,0,0,3,0,0,4,0,0,4,2,10,1,2,7,5,6,0,1,1,2,7,5,6,0,1,1,2,7,5,6,0,3,1,2,7,5,6,0,4,1,2,7,5,
  6,0,4,1,2,7,5,6,0,1,1,2,7,5,6,0,1,1,2,7,5,6,0,3,1,2,7,5,6,0,4,1,2,7,5,6,0,4,2,10,2,10,0,0,1,
  0,0,1,0,0,3,0,0,4,0,0,4,1,2,7,6,3,0,1,1,2,7,6,3,0,1,2,10,1,2,7,6,3,0,4,1,2,7,6,3,0,4,1,2,7,
  6,3,0,4,1,2,7,6,3,0,4,2,7,2,9,1,1,8,6,5,7,2,1,1,0,2,7,5,6,1,1,8,6,3,0,2,1,1,0,7,5,6,3,1,1,
  8,6,3,0,4,1,1,8,6,3,0,4,0,5,6,1,2,0,3,6,8,1,1,5,6,8,1,0,2,1,2,0,1,8,6,3,1,5,6,8,1,0,4,1,5,
  6,8,1,0,4,2,7,2,8,1,1,9,6,5,7,2,1,1,0,2,7,5,6,1,1,9,6,3,0,2,1,1,0,7,5,6,3,1,1,9,6,3,0,4,1,
  1,9,6,3,0,4,1,2,0,3,6,9,1,0,5,6,1,5,6,9,1,0,2,1,2,0,1,9,6,3,1,5,6,9,1,0,4,1,5,6,9,1,0,4,2,
  10,0,6,3,0,6,5,1,6,5,7,2,0,1,1,6,5,7,2,0,1,0,6,3,1,6,5,7,2,0,4,1,6,5,7,2,0,4,2,7,2,11,0,6,3,
  1,3,6,5,7,0,1,1,3,6,5,7,0,1,1,3,6,5,7,0,2,1,3,6,5,7,0,4,1,3,6,5,7,0,4,1,5,6,11,3,0,1,1,5,6,
  11,3,0,1,1,5,6,11,3,0,2,0,5,6,1,5,6,11,3,0,4,1,5,6,11,3,0,4,2,7,2,13,1,4,12,6,5,7,2,1,4,12,6,3,0,
  1,1,4,12,6,3,0,1,1,4,12,6,3,0,2,1,4,0,7,5,6,3,1,4,0,2,7,5,6,1,5,6,12,4,0,1,1,5,6,12,4,0,1,1,5,
  6,12,4,0,2,1,2,0,4,12,6,3,0,5,6,1,2,0,3,6,12,4,2,7,2,12,1,4,13,6,5,7,2,1,4,13,6,3,0,1,1,4,13,6,3,
  0,1,1,4,13,6,3,0,2,1,4,0,7,5,6,3,1,4,0,2,7,5,6,1,5,6,13,4,0,1,1,5,6,13,4,0,1,1,5,6,13,4,0,2,1,
  2,0,4,13,6,3,1,2,0,3,6,13,4,0,5,6]
private theorem hc_14B_289 : checkStream 14 300 11 [[4,3,2,1],[9,8,0],[10,7,0],[6,0],[0],[7,6],[3,5],[2,5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,6,4,3,1],[4,2,1],[3,2,1],[0],[2,1],[1],[2],[2],[]] s_14B_289 = some [] := by rfl
private lemma n_14B_289 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[9,8,0],[10,7,0],[6,0],[0],[7,6],[3,5],[2,5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,6,4,3,1],[4,2,1],[3,2,1],[0],[2,1],[1],[2],[2],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_289

private def s_14B_290 : List Nat := [
  3,4,2,4,0,0,2,0,0,1,0,0,1,0,0,2,0,0,3,0,0,3,6,2,10,2,10,0,0,2,0,0,1,0,0,1,0,0,3,0,0,3,0,0,4,
  2,10,1,2,7,5,6,0,1,1,2,7,5,6,0,1,1,2,7,5,6,0,3,1,2,7,5,6,0,3,1,2,7,5,6,0,4,1,2,7,5,6,0,1,1,
  2,7,5,6,0,1,1,2,7,5,6,0,3,1,2,7,5,6,0,3,1,2,7,5,6,0,4,2,10,2,10,0,0,1,0,0,1,0,0,3,0,0,3,0,0,
  4,1,2,7,6,4,0,1,1,2,7,6,4,0,1,1,2,7,6,4,0,3,1,2,7,6,4,0,3,2,10,2,7,2,9,1,1,8,6,5,7,2,1,1,0,
  2,7,5,6,1,1,8,6,4,0,2,1,1,8,6,4,0,3,1,1,8,6,4,0,3,1,1,0,7,5,6,4,0,5,6,1,2,0,4,6,8,1,1,5,6,
  8,1,0,2,1,5,6,8,1,0,3,1,5,6,8,1,0,3,1,2,0,1,8,6,4,2,7,2,8,1,1,9,6,5,7,2,1,1,0,2,7,5,6,1,1,
  9,6,4,0,2,1,1,9,6,4,0,3,1,1,9,6,4,0,3,1,1,0,7,5,6,4,1,2,0,4,6,9,1,0,5,6,1,5,6,9,1,0,2,1,5,
  6,9,1,0,3,1,5,6,9,1,0,3,1,2,0,1,9,6,4,2,10,0,6,4,0,6,5,1,6,5,7,2,0,1,1,6,5,7,2,0,1,1,6,5,7,
  2,0,3,1,6,5,7,2,0,3,0,6,4,2,7,2,12,1,3,11,6,5,7,2,1,3,11,6,4,0,1,1,3,11,6,4,0,1,1,3,11,6,4,0,2,
  1,3,0,2,7,5,6,1,3,0,7,5,6,4,1,5,6,11,3,0,1,1,5,6,11,3,0,1,1,5,6,11,3,0,2,0,5,6,1,2,0,4,6,11,3,
  1,2,0,3,11,6,4,2,7,2,11,1,3,12,6,5,7,2,1,3,12,6,4,0,1,1,3,12,6,4,0,1,1,3,12,6,4,0,2,1,3,0,2,7,5,
  6,1,3,0,7,5,6,4,1,5,6,12,3,0,1,1,5,6,12,3,0,1,1,5,6,12,3,0,2,1,2,0,4,6,12,3,0,5,6,1,2,0,3,12,6,
  4,2,7,2,13,0,6,4,1,4,6,5,7,0,1,1,4,6,5,7,0,1,1,4,6,5,7,0,2,1,4,6,5,7,0,3,1,4,6,5,7,0,3,1,5,
  6,13,4,0,1,1,5,6,13,4,0,1,1,5,6,13,4,0,2,1,5,6,13,4,0,3,1,5,6,13,4,0,3,0,5,6,0,0,2,0,0,1,0,0,1,
  0,0,2,0,0,3,0,0,3,4]
private theorem hc_14B_290 : checkStream 14 300 12 [[4,3,2,1],[9,8,0],[10,7,0],[11,0],[0],[7,6],[5],[2,5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,6,4,3,1],[10,9,8,7,6,4,2,1],[3,2,1],[0],[3,2,1],[3,1],[3,2],[3,2],[3],[]] s_14B_290 = some [] := by rfl
private lemma n_14B_290 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[10,7,0],[11,0],[0],[7,6],[5],[2,5],[1],[1],[2],[3]] [[5],[7,6,4,3,2],[9,8,6,4,3,1],[10,9,8,7,6,4,2,1],[3,2,1],[0],[3,2,1],[3,1],[3,2],[3,2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_290

private lemma n_14B_291 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[9,8,0],[10,7,0],[0],[0],[7,6],[5],[2,5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,6,4,3,1],[2,1],[2,1],[0],[2,1],[1],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,8,9,10]) rfl (
    StepProof.sub (fun hs' => n_14B_288 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_289 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_290 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_292 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[9,8,0],[7,0],[0],[0],[7,6],[5],[2,5],[1],[1]] [[5],[7,6,4,3,2],[6,4,3,1],[2,1],[2,1],[0],[2,1],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [8,9]) rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_291 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    ))

private def s_14B_293 : List Nat := [
  4,0,0,3,2,6,0,3,4,0,3,4,1,5,7,4,3,0,1,1,5,7,4,3,0,1,1,5,7,4,3,0,2,1,5,7,4,3,0,2,7,0,4,3,1,
  5,6,3,4,0,1,1,5,6,3,4,0,1,1,5,6,3,4,0,2,1,5,6,3,4,0,2,0,5,6,12,0,6,3,1,6,5,7,4,0,1,1,6,5,7,
  4,0,1,1,6,5,7,4,0,2,1,6,5,7,4,0,2,2,12,0,0,1,0,0,1,0,0,2,0,0,2,7,2,7,0,0,3,0,0,1,0,0,1,0,0,
  2,0,0,2,0,0,4,13,2,13,0,0,3,0,0,1,0,0,1,0,0,2,0,0,2,0,0,4,0,7,5,1,7,5,6,3,0,1,1,7,5,6,3,0,1,
  1,7,5,6,3,0,2,1,7,5,6,3,0,2,1,7,5,6,3,0,4,2,7,1,5,6,3,4,0,1,1,5,6,3,4,0,1,1,5,6,3,4,0,2,1,
  5,6,3,4,0,2,2,12,0,4,3,1,7,5,6,3,0,1,1,7,5,6,3,0,1,1,7,5,6,3,0,2,1,7,5,6,3,0,2,13,0,12,4,1,12,
  7,6,3,0,1,1,12,7,6,3,0,1,1,12,7,6,3,0,2,1,12,7,6,3,0,2,13,2,13,0,0,1,0,0,1,0,0,2,0,0,2,0,0,4,1,
  7,5,6,3,0,1,1,7,5,6,3,0,1,1,7,5,6,3,0,2,1,7,5,6,3,0,2,1,7,5,6,3,0,4,1,5,6,3,4,0,1,1,5,6,3,
  4,0,1,1,5,6,3,4,0,2,1,5,6,3,4,0,2,2,6,0,3,4,1,5,7,12,4,0,1,1,5,7,12,4,0,1,1,5,7,12,4,0,2,1,5,
  7,12,4,0,2,0,3,4,7,0,5,6,7]
private theorem hc_14B_293 : checkStream 14 300 12 [[4,3,2,1],[9,8,0],[11,10,0],[6,4,0],[3,0],[7,6],[3,5],[5],[1],[1],[2],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[2,1],[2,1],[0],[2,1],[2,1],[2],[2],[],[]] s_14B_293 = some [] := by rfl
private lemma n_14B_293 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[11,10,0],[6,4,0],[3,0],[7,6],[3,5],[5],[1],[1],[2],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[2,1],[2,1],[0],[2,1],[2,1],[2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_293

private def s_14B_294 : List Nat := [
  4,2,6,0,4,3,0,4,3,1,5,7,3,4,0,1,1,5,7,3,4,0,1,1,5,7,3,4,0,2,1,5,7,3,4,0,2,7,0,3,4,1,5,6,4,
  3,0,1,1,5,6,4,3,0,1,1,5,6,4,3,0,2,1,5,6,4,3,0,2,0,5,6,12,0,6,4,1,6,5,7,3,0,1,1,6,5,7,3,0,1,
  1,6,5,7,3,0,2,1,6,5,7,3,0,2,2,12,0,0,3,0,0,1,0,0,1,0,0,2,0,0,2,6,2,6,0,0,3,0,0,1,0,0,1,0,0,
  2,0,0,2,0,0,4,13,2,13,0,0,3,0,0,1,0,0,1,0,0,2,0,0,2,0,0,4,0,6,5,1,6,5,7,3,0,1,1,6,5,7,3,0,1,
  1,6,5,7,3,0,2,1,6,5,7,3,0,2,1,6,5,7,3,0,4,2,6,1,5,7,3,4,0,1,1,5,7,3,4,0,1,1,5,7,3,4,0,2,1,
  5,7,3,4,0,2,2,12,0,4,3,1,6,5,7,3,0,1,1,6,5,7,3,0,1,1,6,5,7,3,0,2,1,6,5,7,3,0,2,13,0,12,4,1,12,
  6,7,3,0,1,1,12,6,7,3,0,1,1,12,6,7,3,0,2,1,12,6,7,3,0,2,13,2,13,0,0,1,0,0,1,0,0,2,0,0,2,0,0,4,1,
  6,5,7,3,0,1,1,6,5,7,3,0,1,1,6,5,7,3,0,2,1,6,5,7,3,0,2,1,6,5,7,3,0,4,1,5,7,3,4,0,1,1,5,7,3,
  4,0,1,1,5,7,3,4,0,2,1,5,7,3,4,0,2,2,6,7,0,3,4,1,5,6,12,4,0,1,1,5,6,12,4,0,1,1,5,6,12,4,0,2,1,
  5,6,12,4,0,2,0,3,4,0,5,6,6]
private theorem hc_14B_294 : checkStream 14 300 12 [[4,3,2,1],[9,8,0],[11,10,0],[7,4,0],[3,0],[7,6],[5],[3,5],[1],[1],[2],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[6,2,1],[2,1],[0],[3,2,1],[2,1],[2],[2],[],[]] s_14B_294 = some [] := by rfl
private lemma n_14B_294 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[11,10,0],[7,4,0],[3,0],[7,6],[5],[3,5],[1],[1],[2],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[6,2,1],[2,1],[0],[3,2,1],[2,1],[2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_294

private def s_14B_295 : List Nat := [
  7,2,7,0,0,4,0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,13,2,13,0,0,4,0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,0,7,5,
  1,7,5,6,4,0,1,1,7,5,6,4,0,1,1,7,5,6,4,0,2,1,7,5,6,4,0,2,1,7,5,6,4,0,3,2,7,1,5,6,4,3,0,1,1,
  5,6,4,3,0,1,1,5,6,4,3,0,2,1,5,6,4,3,0,2,2,12,0,3,4,1,7,5,6,4,0,1,1,7,5,6,4,0,1,1,7,5,6,4,0,
  2,1,7,5,6,4,0,2,13,0,12,3,1,12,7,6,4,0,1,1,12,7,6,4,0,1,1,12,7,6,4,0,2,1,12,7,6,4,0,2,13,2,13,0,0,
  1,0,0,1,0,0,2,0,0,2,0,0,3,1,7,5,6,4,0,1,1,7,5,6,4,0,1,1,7,5,6,4,0,2,1,7,5,6,4,0,2,1,7,5,6,
  4,0,3,1,5,6,4,3,0,1,1,5,6,4,3,0,1,1,5,6,4,3,0,2,1,5,6,4,3,0,2,2,6,0,4,3,1,5,7,12,3,0,1,1,5,
  7,12,3,0,1,1,5,7,12,3,0,2,1,5,7,12,3,0,2,0,4,3,7,0,5,6,7]
private theorem hc_14B_295 : checkStream 14 300 13 [[4,3,2,1],[9,8,0],[11,10,0],[12,4,0],[6,3,0],[7,6],[4,5],[5],[1],[1],[2],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[11,10,9,8,7,6,2,1],[2,1],[0],[3,2,1],[3,2,1],[3,2],[3,2],[3],[3],[]] s_14B_295 = some [] := by rfl
private lemma n_14B_295 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[9,8,0],[11,10,0],[12,4,0],[6,3,0],[7,6],[4,5],[5],[1],[1],[2],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[11,10,9,8,7,6,2,1],[2,1],[0],[3,2,1],[3,2,1],[3,2],[3,2],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_295

private def s_14B_296 : List Nat := [
  6,2,6,0,0,4,0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,13,2,13,0,0,4,0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,0,6,5,
  1,6,5,7,4,0,1,1,6,5,7,4,0,1,1,6,5,7,4,0,2,1,6,5,7,4,0,2,1,6,5,7,4,0,3,2,6,1,5,7,4,3,0,1,1,
  5,7,4,3,0,1,1,5,7,4,3,0,2,1,5,7,4,3,0,2,2,12,0,3,4,1,6,5,7,4,0,1,1,6,5,7,4,0,1,1,6,5,7,4,0,
  2,1,6,5,7,4,0,2,13,0,12,3,1,12,6,7,4,0,1,1,12,6,7,4,0,1,1,12,6,7,4,0,2,1,12,6,7,4,0,2,13,2,13,0,0,
  1,0,0,1,0,0,2,0,0,2,0,0,3,1,6,5,7,4,0,1,1,6,5,7,4,0,1,1,6,5,7,4,0,2,1,6,5,7,4,0,2,1,6,5,7,
  4,0,3,1,5,7,4,3,0,1,1,5,7,4,3,0,1,1,5,7,4,3,0,2,1,5,7,4,3,0,2,2,6,7,0,4,3,1,5,6,12,3,0,1,1,
  5,6,12,3,0,1,1,5,6,12,3,0,2,1,5,6,12,3,0,2,0,4,3,0,5,6,6]
private theorem hc_14B_296 : checkStream 14 300 13 [[4,3,2,1],[9,8,0],[11,10,0],[12,4,0],[7,3,0],[7,6],[5],[4,5],[1],[1],[2],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[11,10,9,8,7,6,2,1],[6,2,1],[0],[4,3,2,1],[3,2,1],[3,2],[3,2],[3],[3],[]] s_14B_296 = some [] := by rfl
private lemma n_14B_296 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[9,8,0],[11,10,0],[12,4,0],[7,3,0],[7,6],[5],[4,5],[1],[1],[2],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[11,10,9,8,7,6,2,1],[6,2,1],[0],[4,3,2,1],[3,2,1],[3,2],[3,2],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_296

private def s_14B_297 : List Nat := [
  12,0,3,4,2,7,2,7,2,12,2,8,0,12,3,1,12,6,5,7,0,1,1,12,6,5,7,0,2,1,12,6,5,7,0,2,1,12,6,5,7,0,4,2,8,
  1,1,9,12,6,5,7,1,1,0,7,5,6,12,1,1,9,12,3,0,2,1,1,9,12,3,0,2,1,1,9,12,3,0,4,2,10,0,12,3,1,12,6,5,7,
  0,1,1,12,6,5,7,0,1,1,12,6,5,7,0,2,1,12,6,5,7,0,4,2,10,1,2,11,12,6,5,7,1,2,11,12,3,0,1,1,2,11,12,3,0,
  1,1,2,0,7,5,6,12,1,2,11,12,3,0,4,0,3,4,0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,0,0,4,2,7,1,5,6,12,3,0,1,
  1,5,6,12,3,0,1,1,5,6,12,3,0,2,1,5,6,12,3,0,2,0,5,6,1,5,6,12,3,0,4,1,5,6,12,3,0,1,1,5,6,12,3,0,1,
  1,5,6,12,3,0,2,1,5,6,12,3,0,2,0,5,6,1,5,6,12,3,0,4,2,6,2,6,2,12,2,8,0,12,3,1,12,7,5,6,0,1,1,12,7,
  5,6,0,2,1,12,7,5,6,0,2,1,12,7,5,6,0,4,2,8,1,1,9,12,7,5,6,1,1,0,6,5,7,12,1,1,9,12,3,0,2,1,1,9,12,
  3,0,2,1,1,9,12,3,0,4,2,10,0,12,3,1,12,7,5,6,0,1,1,12,7,5,6,0,1,1,12,7,5,6,0,2,1,12,7,5,6,0,4,2,10,
  1,2,11,12,7,5,6,1,2,11,12,3,0,1,1,2,11,12,3,0,1,1,2,0,6,5,7,12,1,2,11,12,3,0,4,0,3,4,0,0,1,0,0,1,0,
  0,2,0,0,2,0,0,4,2,6,1,5,7,12,3,0,1,1,5,7,12,3,0,1,1,5,7,12,3,0,2,1,5,7,12,3,0,2,1,5,7,12,3,0,4,
  1,5,7,12,3,0,1,1,5,7,12,3,0,1,1,5,7,12,3,0,2,1,5,7,12,3,0,2,1,5,7,12,3,0,4,2,12,0,8,1,2,13,0,4,3,
  2,13,0,6,5,1,4,3,0,2,10,12,1,4,0,3,12,8,1,1,4,3,0,1,8,12,1,4,0,3,12,10,2,0,4,3,2,13,1,4,3,0,2,10,12,
  1,4,0,3,12,8,1,1,4,3,0,1,8,12,1,4,0,3,12,10,2,0,4,3,1,4,3,0,2,10,12,1,4,0,3,12,8,1,1,4,3,0,1,8,12,
  1,4,0,3,12,10,2,0,4,3,2,13,0,4,3,2,13,0,6,5,1,4,3,0,2,11,12,1,4,0,3,12,8,1,1,4,0,3,12,11,2,1,4,3,0,
  1,8,12,0,4,3,2,13,1,4,3,0,2,11,12,1,4,0,3,12,8,1,1,4,0,3,12,11,2,1,4,3,0,1,8,12,0,4,3,1,4,3,0,2,11,
  12,1,4,0,3,12,8,1,1,4,0,3,12,11,2,1,4,3,0,1,8,12,0,4,3,0,3,4,2,12,2,13,0,4,3,2,13,0,6,5,1,4,0,3,12,
  9,1,1,4,3,0,2,10,12,1,4,3,0,1,9,12,1,4,0,3,12,10,2,0,4,3,2,13,1,4,0,3,12,9,1,1,4,3,0,2,10,12,1,4,3,
  0,1,9,12,1,4,0,3,12,10,2,0,4,3,1,4,0,3,12,9,1,1,4,3,0,2,10,12,1,4,3,0,1,9,12,1,4,0,3,12,10,2,0,4,3,
  2,13,0,4,3,2,13,0,6,5,1,4,0,3,12,9,1,1,4,3,0,2,11,12,1,4,0,3,12,11,2,1,4,3,0,1,9,12,0,4,3,2,13,1,4,
  0,3,12,9,1,1,4,3,0,2,11,12,1,4,0,3,12,11,2,1,4,3,0,1,9,12,0,4,3,1,4,0,3,12,9,1,1,4,3,0,2,11,12,1,4,
  0,3,12,11,2,1,4,3,0,1,9,12,0,4,3,0,3,4,2,12,0,10,2,0,3,4,2,12,0,3,4,0,3,4]
private theorem hc_14B_297 : checkStream 14 300 14 [[4,3,2,1],[9,8,0],[11,10,0],[12,4,0],[13,3,0],[7,6],[5],[5],[1],[1],[2],[2],[3],[4]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[11,10,9,8,7,6,2,1],[12,11,10,9,8,7,6,2,1],[0],[4,3,2,1],[4,3,2,1],[4,3,2],[4,3,2],[4,3],[4,3],[4],[]] s_14B_297 = some [] := by rfl
private lemma n_14B_297 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 14 [[4,3,2,1],[9,8,0],[11,10,0],[12,4,0],[13,3,0],[7,6],[5],[5],[1],[1],[2],[2],[3],[4]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[11,10,9,8,7,6,2,1],[12,11,10,9,8,7,6,2,1],[0],[4,3,2,1],[4,3,2,1],[4,3,2],[4,3,2],[4,3],[4,3],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_297

private lemma n_14B_298 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[9,8,0],[11,10,0],[12,4,0],[3,0],[7,6],[5],[5],[1],[1],[2],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[11,10,9,8,7,6,2,1],[2,1],[0],[3,2,1],[3,2,1],[3,2],[3,2],[3],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 4) (by omega) (by decide) (cs := [6,7,8,9,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_14B_295 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_296 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 3 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_297 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    )    ))

private lemma n_14B_299 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[11,10,0],[4,0],[3,0],[7,6],[5],[5],[1],[1],[2],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[2,1],[2,1],[0],[2,1],[2,1],[2],[2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [6,7,8,9,10,11]) rfl (
    StepProof.sub (fun hs' => n_14B_293 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_294 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_298 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private def s_14B_300 : List Nat := [
  3,0,6,5,0,0,1,0,0,1,0,0,2,0,0,2,4,0,0,3,2,4,0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,6,2,13,2,13,0,0,4,
  0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,2,13,1,4,7,5,6,0,1,1,4,7,5,6,0,1,1,4,7,5,6,0,2,1,4,7,5,6,0,2,
  1,4,7,5,6,0,3,1,4,7,5,6,0,1,1,4,7,5,6,0,1,1,4,7,5,6,0,2,1,4,7,5,6,0,2,1,4,7,5,6,0,3,2,12,2,
  12,0,0,1,0,0,1,0,0,2,0,0,2,0,0,4,1,3,6,7,4,0,1,1,3,6,7,4,0,1,1,3,6,7,4,0,2,1,3,6,7,4,0,2,2,
  12,2,7,2,9,1,1,8,6,5,7,4,1,1,0,4,7,5,6,1,1,8,6,3,0,2,1,1,8,6,3,0,2,1,1,0,7,5,6,3,1,1,8,6,3,
  0,4,0,5,6,1,4,0,3,6,8,1,1,5,6,8,1,0,2,1,5,6,8,1,0,2,1,4,0,1,8,6,3,1,5,6,8,1,0,4,2,7,2,8,1,
  1,9,6,5,7,4,1,1,0,4,7,5,6,1,1,9,6,3,0,2,1,1,9,6,3,0,2,1,1,0,7,5,6,3,1,1,9,6,3,0,4,1,4,0,3,
  6,9,1,0,5,6,1,5,6,9,1,0,2,1,5,6,9,1,0,2,1,4,0,1,9,6,3,1,5,6,9,1,0,4,2,7,2,11,1,2,10,6,5,7,4,
  1,2,10,6,3,0,1,1,2,10,6,3,0,1,1,2,0,4,7,5,6,1,2,0,7,5,6,3,1,2,10,6,3,0,4,1,5,6,10,2,0,1,1,5,6,
  10,2,0,1,0,5,6,1,4,0,3,6,10,2,1,4,0,2,10,6,3,1,5,6,10,2,0,4,2,7,2,10,1,2,11,6,5,7,4,1,2,11,6,3,0,
  1,1,2,11,6,3,0,1,1,2,0,4,7,5,6,1,2,0,7,5,6,3,1,2,11,6,3,0,4,1,5,6,11,2,0,1,1,5,6,11,2,0,1,1,4,
  0,3,6,11,2,0,5,6,1,4,0,2,11,6,3,1,5,6,11,2,0,4,2,7,2,12,0,6,3,1,3,6,5,7,0,1,1,3,6,5,7,0,1,1,3,
  6,5,7,0,2,1,3,6,5,7,0,2,1,3,6,5,7,0,4,1,5,6,12,3,0,1,1,5,6,12,3,0,1,1,5,6,12,3,0,2,1,5,6,12,3,
  0,2,0,5,6,1,5,6,12,3,0,4,2,13,0,6,3,0,6,5,1,6,5,7,4,0,1,1,6,5,7,4,0,1,1,6,5,7,4,0,2,1,6,5,7,
  4,0,2,0,6,3,0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,4]
private theorem hc_14B_300 : checkStream 14 300 12 [[4,3,2,1],[9,8,0],[11,10,0],[6,0],[0],[7,6],[3,5],[5],[1],[1],[2],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[4,2,1],[3,2,1],[0],[2,1],[2,1],[2],[2],[],[]] s_14B_300 = some [] := by rfl
private lemma n_14B_300 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[11,10,0],[6,0],[0],[7,6],[3,5],[5],[1],[1],[2],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[4,2,1],[3,2,1],[0],[2,1],[2,1],[2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_300

private def s_14B_301 : List Nat := [
  3,0,0,1,0,0,1,0,0,2,0,0,2,4,2,4,0,0,3,0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,6,2,12,2,12,0,0,3,0,0,1,
  0,0,1,0,0,2,0,0,2,0,0,4,2,12,1,3,7,5,6,0,1,1,3,7,5,6,0,1,1,3,7,5,6,0,2,1,3,7,5,6,0,2,1,3,7,
  5,6,0,4,1,3,7,5,6,0,1,1,3,7,5,6,0,1,1,3,7,5,6,0,2,1,3,7,5,6,0,2,1,3,7,5,6,0,4,2,12,2,12,0,0,
  1,0,0,1,0,0,2,0,0,2,0,0,4,1,3,7,6,4,0,1,1,3,7,6,4,0,1,1,3,7,6,4,0,2,1,3,7,6,4,0,2,2,12,2,7,
  2,9,1,1,8,6,5,7,3,1,1,0,3,7,5,6,1,1,8,6,4,0,2,1,1,8,6,4,0,2,1,1,8,6,4,0,3,1,1,0,7,5,6,4,0,
  5,6,1,3,0,4,6,8,1,1,5,6,8,1,0,2,1,5,6,8,1,0,2,1,5,6,8,1,0,3,1,3,0,1,8,6,4,2,7,2,8,1,1,9,6,
  5,7,3,1,1,0,3,7,5,6,1,1,9,6,4,0,2,1,1,9,6,4,0,2,1,1,9,6,4,0,3,1,1,0,7,5,6,4,1,3,0,4,6,9,1,
  0,5,6,1,5,6,9,1,0,2,1,5,6,9,1,0,2,1,5,6,9,1,0,3,1,3,0,1,9,6,4,2,7,2,11,1,2,10,6,5,7,3,1,2,10,
  6,4,0,1,1,2,10,6,4,0,1,1,2,0,3,7,5,6,1,2,10,6,4,0,3,1,2,0,7,5,6,4,1,5,6,10,2,0,1,1,5,6,10,2,0,
  1,0,5,6,1,3,0,4,6,10,2,1,5,6,10,2,0,3,1,3,0,2,10,6,4,2,7,2,10,1,2,11,6,5,7,3,1,2,11,6,4,0,1,1,2,
  11,6,4,0,1,1,2,0,3,7,5,6,1,2,11,6,4,0,3,1,2,0,7,5,6,4,1,5,6,11,2,0,1,1,5,6,11,2,0,1,1,3,0,4,6,
  11,2,0,5,6,1,5,6,11,2,0,3,1,3,0,2,11,6,4,2,12,0,6,4,0,6,5,1,6,5,7,3,0,1,1,6,5,7,3,0,1,1,6,5,7,
  3,0,2,1,6,5,7,3,0,2,0,6,4,2,7,2,13,0,6,4,1,4,6,5,7,0,1,1,4,6,5,7,0,1,1,4,6,5,7,0,2,1,4,6,5,
  7,0,2,1,4,6,5,7,0,3,1,5,6,13,4,0,1,1,5,6,13,4,0,1,1,5,6,13,4,0,2,1,5,6,13,4,0,2,1,5,6,13,4,0,3,
  0,5,6,0,0,3,0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,4]
private theorem hc_14B_301 : checkStream 14 300 12 [[4,3,2,1],[9,8,0],[11,10,0],[7,0],[0],[7,6],[5],[3,5],[1],[1],[2],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[6,4,2,1],[3,2,1],[0],[3,2,1],[2,1],[2],[2],[],[]] s_14B_301 = some [] := by rfl
private lemma n_14B_301 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[11,10,0],[7,0],[0],[7,6],[5],[3,5],[1],[1],[2],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[6,4,2,1],[3,2,1],[0],[3,2,1],[2,1],[2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_301

private def s_14B_302 : List Nat := [
  3,4,2,4,0,6,5,0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,0,0,3,2,4,0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,0,0,3,
  0,0,1,0,0,1,0,0,2,0,0,2,0,0,3,0,0,3]
private theorem hc_14B_302 : checkStream 14 300 13 [[4,3,2,1],[9,8,0],[11,10,0],[12,0],[0],[7,6],[5],[5],[1],[1],[2],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[11,10,9,8,7,6,4,2,1],[3,2,1],[0],[3,2,1],[3,2,1],[3,2],[3,2],[3],[3],[]] s_14B_302 = some [] := by rfl
private lemma n_14B_302 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 13 [[4,3,2,1],[9,8,0],[11,10,0],[12,0],[0],[7,6],[5],[5],[1],[1],[2],[2],[3]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[11,10,9,8,7,6,4,2,1],[3,2,1],[0],[3,2,1],[3,2,1],[3,2],[3,2],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno44 hr3 hno 300).1 _ _ _ _ _ f hs hc_14B_302

private lemma n_14B_303 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 12 [[4,3,2,1],[9,8,0],[11,10,0],[0],[0],[7,6],[5],[5],[1],[1],[2],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[2,1],[2,1],[0],[2,1],[2,1],[2],[2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 3) (by omega) (by decide) (cs := [4,6,7,8,9,10,11]) rfl (
    StepProof.sub (fun hs' => n_14B_299 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_300 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_301 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.c4 0 2 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_302 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    )    ))

private lemma n_14B_304 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 11 [[4,3,2,1],[9,8,0],[10,0],[0],[0],[7,6],[5],[5],[1],[1],[2]] [[5],[7,6,4,3,2],[9,8,7,6,4,3,1],[2,1],[2,1],[0],[2,1],[2,1],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14B_303 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14B_305 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 10 [[4,3,2,1],[9,8,0],[0],[0],[0],[7,6],[5],[5],[1],[1]] [[5],[7,6,4,3,2],[1],[1],[1],[0],[1],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4,6,7,8,9]) rfl (
    StepProof.sub (fun hs' => n_14B_253 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_274 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_283 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_292 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_14B_304 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    )    ))

private lemma n_14B_306 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 9 [[4,3,2,1],[8,0],[0],[0],[0],[7,6],[5],[5],[1]] [[5],[7,6,4,3,2],[1],[1],[1],[0],[1],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 1) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_14B_305 hcard hdegr hdeg3 hno44 hr3 hno hs')
)

private lemma n_14B_307 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[0],[0],[0],[0],[7,6],[5],[5]] [[5],[],[],[],[],[0],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno44 hr3 hno hs (u := 1) (by omega) (by decide) (cs := [2,3,4,6,7]) rfl (
    StepProof.sub (fun hs' => n_14B_59 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_119 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_179 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_209 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.sub (fun hs' => n_14B_239 hcard hdegr hdeg3 hno44 hr3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_14B_306 hcard hdegr hdeg3 hno44 hr3 hno hs')
    )    )    )    )    ))

private lemma root_14B {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 14) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 14 f 8 [[4,3,2,1],[0],[0],[0],[0],[7,6],[5],[5]] [[5],[],[],[],[],[0],[],[]]) : False :=
  n_14B_307 hcard hdegr hdeg3 hno44 hr3 hno hs



theorem solve_leaf2_h1 {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V)
    (h12 : 12 < Fintype.card V) (h14 : Fintype.card V ≤ 14)
    (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hno44 : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3)
    (hr3 : ∀ x, G.Adj r x → G.degree x = 3)
    (hhas4 : ∃ x, x ≠ r ∧ 4 ≤ G.degree x) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  by_contra hno
  have h13_or_14 : Fintype.card V = 13 ∨ Fintype.card V = 14 := by omega
  rcases h13_or_14 with h13 | h14'
  · rcases init_cases (N := 13) (G := G) (r := r) (by omega) hdegr hr3 hhas4 hno with ⟨f, hsA⟩ | ⟨f, hsB⟩
    · exact root_13A h13 hdegr hdeg3 hno44 hr3 hno hsA
    · exact root_13B h13 hdegr hdeg3 hno44 hr3 hno hsB
  · rcases init_cases (N := 14) (G := G) (r := r) (by omega) hdegr hr3 hhas4 hno with ⟨f, hsA⟩ | ⟨f, hsB⟩
    · exact root_14A h14' hdegr hdeg3 hno44 hr3 hno hsA
    · exact root_14B h14' hdegr hdeg3 hno44 hr3 hno hsB

end Leaf2Cert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V G _ _ r h12 h14 hdegr hdeg3 _ hno44 hr3 _ hhas4
  exact Leaf2Cert.solve_leaf2_h1 G r h12 h14 hdegr hdeg3 hno44 hr3 hhas4
