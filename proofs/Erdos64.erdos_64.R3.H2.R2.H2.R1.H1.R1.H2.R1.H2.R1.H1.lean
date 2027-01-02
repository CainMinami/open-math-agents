-- PROVENANCE by Odysseus, source erdos64/proofs/Erdos64.erdos_64.R3.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.lean, 2026-12-31
import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-! Leaf 1 branch-and-bound soundness core. -/

open SimpleGraph Finset

namespace Leaf1Cert

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => match Nat.beq x y with | true => true | false => memNat x ys

def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => match memNat x xs with | true => false | false => nodupNat xs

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

def targetDeg : Nat → Nat
  | 0 => 2
  | _ + 1 => 3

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
          | false => Nat.blt (getRow adj v).length (targetDeg v)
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
      match Nat.blt u m && Nat.blt (getRow adj u).length (targetDeg u) with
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
    (hd : (getRow adj v).length < targetDeg v) :
    v ∈ candsAux m u adj forb k acc := by
  induction k generalizing acc with
  | zero => omega
  | succ j ih =>
    unfold candsAux
    by_cases hvj : v = j
    · subst hvj
      have hbeq : Nat.beq v u = false := by cases hb : Nat.beq v u; rfl; exact (hne (Nat.eq_of_beq_eq_true hb)).elim
      have hblt : Nat.blt (getRow adj v).length (targetDeg v) = true := by
        simp [Nat.blt_eq, hd]
      simp only [hbeq, hna, hnf, hblt]
      exact mem_candsAux_acc List.mem_cons_self
    · exact ih (by omega)

lemma mem_candsOf {m u v : Nat} {adj forb : List (List Nat)}
    (hv : v < m) (hne : v ≠ u) (hna : isAdj adj u v = false) (hnf : isAdj forb u v = false)
    (hd : (getRow adj v).length < targetDeg v) :
    v ∈ candsOf m u adj forb :=
  mem_candsAux hv hne hna hnf hd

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
        · cases hlt : Nat.blt (getRow adj j).length (targetDeg j)
          · simp [hbeq, hadj, hforb, hlt] at hx; exact hacc x hx
          · simp [hbeq, hadj, hforb, hlt] at hx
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

structure ValidState {V : Type} (G : SimpleGraph V) (r : V) (N : Nat)
    (f : Nat → V) (m : Nat) (adj forb : List (List Nat)) : Prop where
  hm : m ≤ N
  hm_pos : 0 < m
  hr : f 0 = r
  hinj : ∀ i j, i < m → j < m → f i = f j → i = j
  hlen_adj : adj.length = m
  hlen_forb : forb.length = m
  hbound : ∀ u v, u < m → v ∈ getRow adj u → v < m
  hforb_bound : ∀ u v, u < m → v ∈ getRow forb u → v < m
  hnodup : ∀ u, u < m → (getRow adj u).Nodup
  hsym : ∀ u v, u < m → v < m → (v ∈ getRow adj u ↔ u ∈ getRow adj v)
  hadj : ∀ u v, u < m → v < m → v ∈ getRow adj u → G.Adj (f u) (f v)
  hforb : ∀ u v, u < m → v < m → v ∈ getRow forb u → ¬ G.Adj (f u) (f v)

lemma validState_addForb {V : Type} {G : SimpleGraph V} {r : V} {N : Nat}
    {f : Nat → V} {m u v : Nat} {adj forb : List (List Nat)}
    (hs : ValidState G r N f m adj forb)
    (hu : u < m) (hv : v < m) (hnadj : ¬ G.Adj (f u) (f v)) :
    ValidState G r N f m adj (addEdge forb u v) := by
  refine ⟨hs.hm, hs.hm_pos, hs.hr, hs.hinj, hs.hlen_adj, ?_, hs.hbound, ?_, hs.hnodup, hs.hsym, hs.hadj, ?_⟩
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

lemma validState_addEdge {V : Type} {G : SimpleGraph V} {r : V} {N : Nat}
    {f : Nat → V} {m u v : Nat} {adj forb : List (List Nat)}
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
  refine ⟨hs.hm, hs.hm_pos, hs.hr, hs.hinj, ?_, hs.hlen_forb, ?_, hs.hforb_bound, ?_, ?_, ?_, hs.hforb⟩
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

lemma validState_addFresh {V : Type} {G : SimpleGraph V} {r : V} {N : Nat}
    {f : Nat → V} {m u : Nat} {adj forb : List (List Nat)} {w : V}
    (hs : ValidState G r N f m adj forb)
    (hmN : m < N) (hu : u < m) (hfresh : ∀ i, i < m → f i ≠ w) (hG : G.Adj (f u) w) :
    ValidState G r N (fun i => if i = m then w else f i) (m + 1)
      (addEdge (appendEmpty adj) u m) (appendEmpty forb) := by
  let f' : Nat → V := fun i => if i = m then w else f i
  have hf'_lt : ∀ i, i < m → f' i = f i := fun i hi => if_neg (by omega)
  have hf'_m : f' m = w := if_pos rfl
  have hs0 : ValidState G r N f' (m + 1) (appendEmpty adj) (appendEmpty forb) := by
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf'_lt 0 hs.hm_pos, hs.hr]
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

lemma deg_eq_target {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V}
    (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    {N m u : Nat} {f : Nat → V} {adj forb : List (List Nat)}
    (hs : ValidState G r N f m adj forb) (hu : u < m) :
    G.degree (f u) = targetDeg u := by
  cases u with
  | zero => dsimp only [targetDeg]; rw [hs.hr]; exact hdegr
  | succ k =>
    simp only [targetDeg]
    apply hdeg3
    intro h
    have := hs.hinj (k + 1) 0 hu hs.hm_pos (h.trans hs.hr.symm)
    omega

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

lemma full_row_contains_all {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {r : V} {N m v : Nat} {f : Nat → V} {adj forb : List (List Nat)}
    (hs : ValidState G r N f m adj forb) (hv : v < m)
    (hge : G.degree (f v) ≤ (getRow adj v).length) {w : V} (hw : G.Adj (f v) w) :
    ∃ x ∈ getRow adj v, f x = w := by
  let S : Finset V := ((getRow adj v).map f).toFinset
  have hnodup_map : ((getRow adj v).map f).Nodup := by
    rw [List.nodup_map_iff_inj_on (hs.hnodup v hv)]
    intro x hx y hy hxy
    exact hs.hinj x y (hs.hbound v x hv hx) (hs.hbound v y hv hy) hxy
  have hcard : S.card = (getRow adj v).length := by
    rw [List.toFinset_card_of_nodup hnodup_map, List.length_map]
  have hsub : S ⊆ G.neighborFinset (f v) := by
    intro z hz
    rw [List.mem_toFinset, List.mem_map] at hz
    rcases hz with ⟨x, hx, rfl⟩
    rw [mem_neighborFinset]
    exact hs.hadj v x hv (hs.hbound v x hv hx) hx
  have heq : S = G.neighborFinset (f v) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hcard]; exact hge)
  have hwS : w ∈ S := by rw [heq, mem_neighborFinset]; exact hw
  rw [List.mem_toFinset, List.mem_map] at hwS
  exact hwS

lemma exists_fresh_lt_N {V : Type} [DecidableEq V] [Fintype V] {N m : Nat} {f : Nat → V}
    (hcard : Fintype.card V = N) (hm : m ≤ N)
    (hinj : ∀ i j, i < m → j < m → f i = f j → i = j)
    {w : V} (hfresh : ∀ i, i < m → f i ≠ w) : m < N := by
  by_contra hge
  have hmeq : m = N := by omega
  subst hmeq
  let g : Fin m → V := fun i => f i.1
  have hginj : Function.Injective g := fun i j hij =>
    Fin.ext (hinj i.1 j.1 i.2 j.2 hij)
  have hgsurj : Function.Surjective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by simp [hcard]⟩ |>.2
  obtain ⟨i, hi⟩ := hgsurj w
  exact hfresh i.1 i.2 hi

lemma checkC4_sound {V : Type} {G : SimpleGraph V} {r : V} {N m u v a b : Nat}
    {f : Nat → V} {adj forb : List (List Nat)}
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

lemma checkC8_sound {V : Type} {G : SimpleGraph V} {r : V} {N m u v a1 a2 a3 a4 a5 a6 : Nat}
    {f : Nat → V} {adj forb : List (List Nat)}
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
    (hcard : Fintype.card V = N) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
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
        cases hcond : (Nat.blt u m && Nat.blt (getRow adj u).length (targetDeg u))
        · rw [hcond] at hchk; simp at hchk
        · rw [hcond] at hchk
          simp only [Bool.and_eq_true, Nat.blt_eq] at hcond
          rcases hcond with ⟨hu, hlt⟩
          have hdeg_u := deg_eq_target hdegr hdeg3 hs hu
          obtain ⟨w, hGw, hw_new⟩ := exists_new_neighbor hs hu (by omega)
          apply ihCands m u adj forb (candsOf m u adj forb) tail rest f w hs hu hGw candsOf_props _ hchk
          by_cases hex : ∃ v, v < m ∧ f v = w
          · left
            rcases hex with ⟨v, hv, rfl⟩
            refine ⟨v, mem_candsOf hv ?_ ?_ ?_ ?_, rfl⟩
            · intro hvu; subst hvu; exact G.loopless.irrefl (f v) hGw
            · cases ha : isAdj adj u v
              · rfl
              · rw [isAdj, memNat_iff] at ha
                exact (hw_new v ha rfl).elim
            · cases hf : isAdj forb u v
              · rfl
              · rw [isAdj, memNat_iff] at hf
                exact (hs.hforb u v hu hv hf hGw).elim
            · by_contra hge
              have hdeg_v := deg_eq_target hdegr hdeg3 hs hv
              obtain ⟨x, hx, hfx⟩ := full_row_contains_all hs hv (by omega) hGw.symm
              have hxu : x = u := hs.hinj x u (hs.hbound v x hv hx) hu hfx
              rw [hxu] at hx
              have hvu : v ∈ getRow adj u := (hs.hsym u v hu hv).mpr hx
              exact hw_new v hvu rfl
          · right
            intro i hi hfi
            exact hex ⟨i, hi, hfi⟩
    · intro m u adj forb cs s rest f w hs hu hGw hprops hcase hchk
      cases cs with
      | nil =>
        unfold checkCands at hchk; dsimp only at hchk
        have hfresh : ∀ i, i < m → f i ≠ w := by
          rcases hcase with ⟨v, hv, _⟩ | hf
          · simp at hv
          · exact hf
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


inductive StepProof {V : Type} (G : SimpleGraph V) (r : V) (N : Nat)
    (f : Nat → V) (m u : Nat) (adj : List (List Nat)) : List (List Nat) → List Nat → Prop where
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
    (hcard : Fintype.card V = N) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r N f m adj forb)
    (hu : u < m) (hlt : (getRow adj u).length < targetDeg u)
    {cs : List Nat} (hcs : cs = candsOf m u adj forb)
    (hp : StepProof G r N f m u adj forb cs) : False := by
  subst hcs
  have hdeg_u := deg_eq_target hdegr hdeg3 hs hu
  obtain ⟨w, hGw, hw_new⟩ := exists_new_neighbor hs hu (by omega)
  apply sound_stepProof hcard hno hp hs hu hGw candsOf_props
  by_cases hex : ∃ v, v < m ∧ f v = w
  · left
    rcases hex with ⟨v, hv, rfl⟩
    refine ⟨v, mem_candsOf hv ?_ ?_ ?_ ?_, rfl⟩
    · intro hvu; subst hvu; exact G.loopless.irrefl (f v) hGw
    · cases ha : isAdj adj u v
      · rfl
      · rw [isAdj, memNat_iff] at ha; exact (hw_new v ha rfl).elim
    · cases hf : isAdj forb u v
      · rfl
      · rw [isAdj, memNat_iff] at hf; exact (hs.hforb u v hu hv hf hGw).elim
    · by_contra hge
      have hdeg_v := deg_eq_target hdegr hdeg3 hs hv
      obtain ⟨x, hx, hfx⟩ := full_row_contains_all hs hv (by omega) hGw.symm
      have hxu : x = u := hs.hinj x u (hs.hbound v x hv hx) hu hfx
      rw [hxu] at hx
      exact hw_new v ((hs.hsym u v hu hv).mpr hx) rfl
  · right; intro i hi hfi; exact hex ⟨i, hi, hfi⟩

end Leaf1Cert


namespace Leaf1Cert

private def s_13_0 : List Nat := [
  4,0,5,3,5,2,6,0,5,4,7,1,4,2,0,1,3,6,7,8,1,6,3,1,2,4,7,1,6,3,1,2,4,7,8,9,2,9,1,7,
  4,5,3,6,8,1,7,4,5,3,6,8,1,7,4,5,3,6,8,1,7,4,5,3,6,8,2,6,0,3,5,6,7,1,4,2,0,1,3,6,
  1,4,2,0,1,3,6,10,1,7,4,2,1,3,6,1,7,4,2,1,3,6,10,8,2,8,1,6,3,5,4,7,10,1,6,3,5,4,7,10,
  1,6,3,5,4,7,10,1,6,3,5,4,7,10,8,0,5,3,0,5,4,8,6,2,6,1,3,1,2,4,5,8,1,3,1,2,4,5,8,7,
  1,4,2,1,3,5,8,1,4,2,1,3,5,8,1,4,2,0,1,3,6,11,2,9,1,11,6,7,4,5,8,1,11,6,3,5,4,7,2,10,
  1,11,6,7,4,5,8,1,11,6,3,5,4,7,0,6,7,1,3,1,2,4,5,8,1,3,1,2,4,5,8,6,7,1,4,2,1,3,5,8,
  1,4,2,1,3,5,8,1,4,2,0,1,3,6,1,4,2,0,1,3,6]
private theorem hc_13_0 : checkStream 13 300 7 [[2,1],[3,2,0],[4,1,0],[6,5,1],[5,2],[4,3],[3]] [[],[],[3],[4,2],[3],[],[]] s_13_0 = some [] := by rfl
private lemma n_13_0 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 7 [[2,1],[3,2,0],[4,1,0],[6,5,1],[5,2],[4,3],[3]] [[],[],[3],[4,2],[3],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_13_0

private def s_13_1 : List Nat := [
  4,5,2,5,0,6,4,7,1,4,2,0,1,3,5,7,8,1,5,3,1,2,4,7,1,5,3,1,2,4,7,8,9,2,9,1,7,4,6,3,
  5,8,1,7,4,6,3,5,8,1,7,4,6,3,5,8,1,7,4,6,3,5,8,2,5,6,0,3,5,0,3,5,7,1,4,2,0,1,3,5,
  0,4,6,8,1,5,3,1,2,4,6,0,5,7,8,10,1,7,4,2,1,3,6,1,7,4,6,3,5,8,1,7,4,6,3,5,8,5,6,2,
  7,1,4,2,0,1,3,5,1,4,2,0,1,3,5,10,1,7,4,2,1,3,5,1,7,4,2,1,3,5,10,8,2,8,1,5,3,6,4,7,
  10,1,5,3,6,4,7,10,1,5,3,6,4,7,10,1,5,3,6,4,7,10,0,3,5,0,3,5,7,1,4,2,0,1,3,5,1,4,2,0,
  1,3,5,0,4,6,7,10,1,6,4,2,1,3,5,1,6,4,2,1,3,5,1,6,3,1,2,4,7,1,6,3,1,2,4,7]
private theorem hc_13_1 : checkStream 13 300 7 [[2,1],[3,2,0],[4,1,0],[6,5,1],[6,2],[3],[4,3]] [[],[],[3],[4,2],[5,3],[4],[]] s_13_1 = some [] := by rfl
private lemma n_13_1 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 7 [[2,1],[3,2,0],[4,1,0],[6,5,1],[6,2],[3],[4,3]] [[],[],[3],[4,2],[5,3],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_13_1

private def s_13_2 : List Nat := [
  4,5,2,5,1,6,3,1,0,2,4,1,6,3,1,0,2,4,6,1,5,3,1,0,2,4,1,5,3,1,0,2,4,0,3,5,9,1,5,3,
  1,0,2,4,1,5,3,1,0,2,4,0,5,6,9,7,2,7,1,4,2,0,1,3,6,1,4,2,1,3,5,9,1,4,2,1,3,5,9,1,
  4,2,0,1,3,6,1,4,2,1,3,5,9,1,4,2,1,3,5,9,2,5,0,7,4,7,0,5,3,1,5,3,1,0,2,4,1,4,2,0,
  1,3,5,9,0,5,3,1,5,3,1,0,2,4,0,5,7,9,8,2,8,0,4,7,1,4,2,1,3,5,9,1,4,2,1,3,5,9,0,4,
  7,1,4,2,1,3,5,9,1,4,2,1,3,5,9,2,5,8,0,5,3,1,5,3,1,0,2,4,1,4,2,0,1,3,5,9,0,5,3,1,
  5,3,1,0,2,4,0,5,8,9,7,2,7,0,4,8,1,4,2,1,3,5,9,1,4,2,1,3,5,9,0,4,8,1,4,2,1,3,5,9,
  1,4,2,1,3,5,9,5,9,0,5,3,1,5,3,1,0,2,4,1,5,3,1,0,2,4,2,9,10,0,5,3,1,5,3,1,0,2,4,1,
  5,3,1,0,2,4,0,5,9,11,2,11,1,6,3,1,0,2,4,1,6,3,1,0,2,4,0,9,10,1,9,5,3,1,2,4,1,9,5,3,
  1,2,4,0,9,10,9,10,0,5,3,1,5,3,1,0,2,4,1,5,3,1,0,2,4,0,5,9,0,5,9]
private theorem hc_13_2 : checkStream 13 300 8 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,2],[3],[3],[4]] [[],[],[3],[4,2],[6,5,3],[4],[4],[]] s_13_2 = some [] := by rfl
private lemma n_13_2 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,2],[3],[3],[4]] [[],[],[3],[4,2],[6,5,3],[4],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_13_2

private lemma n_13_3 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 7 [[2,1],[3,2,0],[4,1,0],[6,5,1],[2],[3],[3]] [[],[],[3],[4,2],[3],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [5,6]) rfl (
    StepProof.sub (fun hs' => n_13_0 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_13_1 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13_2 hcard hdegr hdeg3 hno hs')
    )    ))

private lemma n_13_4 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 6 [[2,1],[3,2,0],[4,1,0],[5,1],[2],[3]] [[],[],[3],[4,2],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_13_3 hcard hdegr hdeg3 hno hs')
)

private lemma n_13_5 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 5 [[2,1],[3,2,0],[4,1,0],[1],[2]] [[],[],[3],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := [4]) rfl (
    StepProof.c4 1 2 rfl (
    StepProof.nil (fun _ _ hs' => n_13_4 hcard hdegr hdeg3 hno hs')
    ))

private lemma n_13_6 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 4 [[2,1],[3,2,0],[1,0],[1]] [[],[],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 2) (by omega) (by decide) (cs := [3]) rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_13_5 hcard hdegr hdeg3 hno hs')
    ))

private lemma n_13_7 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 3 [[2,1],[2,0],[1,0]] [[],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 1) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_13_6 hcard hdegr hdeg3 hno hs')
)

private def s_13_8 : List Nat := [
  4,0,1,3,2,5,0,3,4,6,0,2,5,7,1,5,2,0,1,4,6,7,8,1,6,4,1,3,5,7,1,6,4,1,3,5,7,8,9,2,
  9,1,7,5,3,4,6,8,1,7,5,3,4,6,8,1,7,5,3,4,6,8,1,7,5,3,4,6,8,5,2,6,1,5,2,0,1,3,4,7,
  1,4,1,0,2,5,6,7,8,1,6,2,0,1,4,7,1,6,2,0,1,4,7,8,9,2,9,1,7,4,3,5,6,8,1,7,4,3,5,6,
  8,1,7,4,3,5,6,8,1,7,4,3,5,6,8,0,3,4,8,0,5,2,1,5,2,0,1,3,4,8,6,2,6,1,2,0,1,3,5,8,
  1,2,0,1,3,5,8,7,1,4,1,0,2,5,8,1,4,1,0,2,5,8,1,4,1,3,5,2,6,11,1,6,7,4,3,5,8,1,6,7,
  4,3,5,8,0,6,7,1,2,0,1,3,5,8,1,2,0,1,3,5,8,6,7,1,4,1,0,2,5,8,1,4,1,0,2,5,8,1,4,1,
  3,5,2,6,1,4,1,3,5,2,6]
private theorem hc_13_8 : checkStream 13 300 7 [[2,1],[4,3,0],[6,5,0],[5,4,1],[3,1],[3,2],[2]] [[],[2],[4,3,1],[2],[2],[],[]] s_13_8 = some [] := by rfl
private lemma n_13_8 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 7 [[2,1],[4,3,0],[6,5,0],[5,4,1],[3,1],[3,2],[2]] [[],[2],[4,3,1],[2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_13_8

private def s_13_9 : List Nat := [
  4,2,5,0,4,3,6,0,2,5,7,1,5,2,0,1,3,6,7,8,1,6,3,1,4,5,7,1,6,3,1,4,5,7,8,9,2,9,1,7,
  5,4,3,6,8,1,7,5,4,3,6,8,1,7,5,4,3,6,8,1,7,5,4,3,6,8,0,1,3,6,2,5,1,6,2,0,1,3,4,7,
  1,4,1,0,2,6,5,7,8,1,5,2,0,1,4,7,1,5,2,0,1,4,7,8,9,2,9,1,7,4,3,6,5,8,1,7,4,3,6,5,
  8,1,7,4,3,6,5,8,1,7,4,3,6,5,8,0,3,4,8,0,6,2,1,6,2,0,1,3,4,8,5,2,5,1,2,0,1,3,6,8,
  1,2,0,1,3,6,8,7,1,4,1,0,2,6,8,1,4,1,0,2,6,8,1,4,1,3,6,2,5,11,1,5,7,4,3,6,8,1,5,7,
  4,3,6,8,0,5,7,1,2,0,1,3,6,8,1,2,0,1,3,6,8,5,7,1,4,1,0,2,6,8,1,4,1,0,2,6,8,1,4,1,
  3,6,2,5,1,4,1,3,6,2,5]
private theorem hc_13_9 : checkStream 13 300 7 [[2,1],[4,3,0],[6,5,0],[6,4,1],[3,1],[2],[3,2]] [[],[2],[4,3,1],[5,2],[2],[3],[]] s_13_9 = some [] := by rfl
private lemma n_13_9 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 7 [[2,1],[4,3,0],[6,5,0],[6,4,1],[3,1],[2],[3,2]] [[],[2],[4,3,1],[5,2],[2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_13_9

private def s_13_10 : List Nat := [
  4,2,5,2,6,1,5,2,0,1,4,3,7,1,3,1,0,2,5,6,7,8,1,6,2,0,1,3,7,1,6,2,0,1,3,7,8,9,2,9,
  1,7,3,4,5,6,8,1,7,3,4,5,6,8,1,7,3,4,5,6,8,1,7,3,4,5,6,8,0,4,3,8,0,5,2,1,5,2,0,1,
  4,3,8,6,2,6,1,2,0,1,4,5,8,1,2,0,1,4,5,8,7,1,3,1,0,2,5,8,1,3,1,0,2,5,8,1,3,1,4,5,
  2,6,11,1,6,7,3,4,5,8,1,6,7,3,4,5,8,0,6,7,1,2,0,1,4,5,8,1,2,0,1,4,5,8,6,7,1,3,1,0,
  2,5,8,1,3,1,0,2,5,8,1,3,1,4,5,2,6,1,3,1,4,5,2,6,2,6,2,5,1,6,2,0,1,4,3,7,1,3,1,0,
  2,6,5,7,8,1,5,2,0,1,3,7,1,5,2,0,1,3,7,8,9,2,9,1,7,3,4,6,5,8,1,7,3,4,6,5,8,1,7,3,
  4,6,5,8,1,7,3,4,6,5,8,0,4,3,8,0,6,2,1,6,2,0,1,4,3,8,5,2,5,1,2,0,1,4,6,8,1,2,0,1,
  4,6,8,7,1,3,1,0,2,6,8,1,3,1,0,2,6,8,1,3,1,4,6,2,5,11,1,5,7,3,4,6,8,1,5,7,3,4,6,8,
  0,5,7,1,2,0,1,4,6,8,1,2,0,1,4,6,8,5,7,1,3,1,0,2,6,8,1,3,1,0,2,6,8,1,3,1,4,6,2,5,
  1,3,1,4,6,2,5,0,1,3,7,2,6,1,2,0,1,4,3,7,0,2,5,1,2,5,7,3,1,4,6,7,0,3,4,1,3,4,1,0,
  2,6,1,3,4,1,0,2,6,11,1,7,3,4,1,0,2,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,11,2,
  5,1,2,0,1,4,3,7,1,2,6,7,3,1,4,5,7,0,3,4,1,3,4,1,0,2,5,1,3,4,1,0,2,5,11,1,7,3,4,1,
  0,2,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,11,0,3,4,7,5,2,5,1,6,2,0,1,3,4,1,2,
  0,1,4,3,7,1,2,0,1,4,3,7,6,1,5,2,0,1,3,4,1,2,0,1,4,3,7,1,2,0,1,4,3,7,0,2,5,11,1,5,
  2,0,1,3,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,0,5,6,2,5,1,2,0,1,4,3,7,1,2,0,1,4,3,7,6,0,
  2,5,1,2,0,1,4,3,7,1,2,0,1,4,3,7,0,2,5,6,1,2,0,1,4,3,7,1,2,0,1,4,3,7,5,6,2,6,1,2,
  0,1,4,3,7,1,2,0,1,4,3,7,0,2,5,0,2,5,1,2,0,1,4,3,7,1,2,0,1,4,3,7,0,2,5,0,2,5]
private theorem hc_13_10 : checkStream 13 300 8 [[2,1],[4,3,0],[6,5,0],[7,4,1],[3,1],[2],[2],[3]] [[],[2],[4,3,1],[6,5,2],[2],[3],[3],[]] s_13_10 = some [] := by rfl
private lemma n_13_10 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[2,1],[4,3,0],[6,5,0],[7,4,1],[3,1],[2],[2],[3]] [[],[2],[4,3,1],[6,5,2],[2],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_13_10

private lemma n_13_11 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 7 [[2,1],[4,3,0],[6,5,0],[4,1],[3,1],[2],[2]] [[],[2],[4,3,1],[2],[2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := [5,6]) rfl (
    StepProof.sub (fun hs' => n_13_8 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_13_9 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13_10 hcard hdegr hdeg3 hno hs')
    )    ))

private def s_13_12 : List Nat := [
  4,0,1,3,7,2,6,0,2,5,1,2,5,7,3,1,4,7,1,3,1,0,2,6,4,1,5,2,0,1,4,6,8,0,4,6,1,4,1,0,
  2,5,7,8,9,1,6,2,0,1,3,7,1,6,2,0,1,4,8,1,6,2,0,1,4,8,1,3,5,2,0,1,4,1,3,1,0,2,6,4,
  7,5,2,8,1,4,6,2,5,3,7,1,4,6,2,5,3,7,8,9,2,9,1,7,3,5,6,4,8,1,7,3,5,6,4,8,1,7,3,5,
  6,4,8,1,7,3,5,6,4,8,1,3,1,0,2,6,4,0,3,7,0,3,7,11,0,5,2,2,6,1,2,0,1,3,5,11,1,4,8,11,
  5,3,7,1,4,8,11,5,3,7,8,1,4,6,2,5,3,7,1,4,6,2,5,3,7,0,4,6,1,5,2,0,1,3,7,1,5,2,0,1,
  3,7,11]
private theorem hc_13_12 : checkStream 13 300 8 [[2,1],[4,3,0],[6,5,0],[7,5,1],[6,1],[3,2],[4,2],[3]] [[],[2],[4,3,1],[6,4,2],[5,3,2],[4],[3],[]] s_13_12 = some [] := by rfl
private lemma n_13_12 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[2,1],[4,3,0],[6,5,0],[7,5,1],[6,1],[3,2],[4,2],[3]] [[],[2],[4,3,1],[6,4,2],[5,3,2],[4],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_13_12

private def s_13_13 : List Nat := [
  4,7,2,6,0,2,5,1,2,5,7,3,1,4,1,2,5,7,3,1,4,6,7,1,3,5,2,0,1,4,1,3,5,2,0,1,4,1,5,3,
  1,0,2,6,1,5,3,1,0,2,6,12,1,7,5,2,0,1,4,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,
  2,5,0,3,7,1,2,6,7,3,1,4,1,2,6,7,3,1,4,7,1,3,5,2,0,1,4,1,3,5,2,0,1,4,0,3,5,11,2,11,
  1,6,2,5,3,1,4,1,6,2,5,3,1,4,1,6,2,0,1,3,5,12,1,11,6,2,0,1,4,1,11,6,2,0,1,4,2,10,1,12,
  11,7,3,1,4,1,12,11,7,3,1,4,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,3,1,0,2,5,11,1,3,5,2,0,1,
  4,1,3,5,2,0,1,4,7,5,2,6,2,8,1,6,2,5,3,1,4,1,6,2,0,1,3,7,1,6,2,0,1,3,7,9,1,4,8,6,
  5,3,7,1,4,8,6,5,3,7,0,4,8,2,8,1,4,1,0,2,5,6,1,4,9,6,5,3,7,1,4,9,6,5,3,7,8,1,5,2,
  0,1,3,7,1,5,2,0,1,3,7,12,1,6,2,5,3,1,4,1,6,2,5,3,1,4,1,6,2,0,1,3,7,1,6,2,0,1,3,7,
  2,8,0,5,2,2,6,1,2,0,1,3,5,8,2,6,0,10,7,9,1,4,1,3,5,2,6,1,8,5,2,6,10,7,1,4,1,3,5,2,
  6,2,6,9,1,8,5,2,6,11,7,1,4,1,3,5,2,6,1,4,1,3,5,2,6,6,1,5,2,0,1,3,7,1,5,2,0,1,3,7,
  12,1,8,4,1,3,5,2,0,8,4,2,10,1,12,8,4,1,0,2,1,12,8,5,3,1,4,1,12,8,4,1,3,7,2,11,1,12,8,4,
  1,0,2,1,12,8,5,3,1,4,1,12,8,4,1,3,7,2,9,0,5,2,2,6,1,2,0,1,3,5,9,2,6,0,10,7,8,1,4,1,
  3,5,2,6,1,9,5,2,6,10,7,1,4,1,3,5,2,6,2,6,8,1,9,5,2,6,11,7,1,4,1,3,5,2,6,1,4,1,3,5,
  2,6,6,1,5,2,0,1,3,7,1,5,2,0,1,3,7,12,1,9,4,1,3,5,2,0,9,4,2,10,1,12,9,4,1,0,2,1,12,9,
  5,3,1,4,1,12,9,4,1,3,7,2,11,1,12,9,4,1,0,2,1,12,9,5,3,1,4,1,12,9,4,1,3,7,0,3,7,0,3,7,
  12,0,5,2,2,12,0,8,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,2,12,1,5,2,0,1,3,7,1,5,2,0,1,3,7,1,
  5,2,0,1,3,7,1,5,2,0,1,3,7]
private theorem hc_13_13 : checkStream 13 300 9 [[2,1],[4,3,0],[6,5,0],[7,5,1],[8,1],[3,2],[2],[3],[4]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[4],[4,3],[4],[]] s_13_13 = some [] := by rfl
private lemma n_13_13 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[2,1],[4,3,0],[6,5,0],[7,5,1],[8,1],[3,2],[2],[3],[4]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[4],[4,3],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_13_13

private lemma n_13_14 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[2,1],[4,3,0],[6,5,0],[7,5,1],[1],[3,2],[2],[3]] [[],[2],[4,3,1],[6,4,2],[3,2],[],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [5,6,7]) rfl (
    StepProof.c4 1 3 rfl (
    StepProof.sub (fun hs' => n_13_12 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_13_13 hcard hdegr hdeg3 hno hs')
    )    )    ))

private lemma n_13_15 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 7 [[2,1],[4,3,0],[6,5,0],[5,1],[1],[3,2],[2]] [[],[2],[4,3,1],[4,2],[3,2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := [6]) rfl (
    StepProof.c4 5 2 rfl (
    StepProof.nil (fun _ _ hs' => n_13_14 hcard hdegr hdeg3 hno hs')
    ))

private def s_13_16 : List Nat := [
  4,0,1,3,0,1,3,7,1,3,6,2,0,1,4,2,5,1,2,6,7,3,1,4,7,1,3,1,0,2,5,4,1,6,2,0,1,4,5,8,
  0,4,5,1,4,1,0,2,6,7,8,9,1,5,2,0,1,3,7,1,5,2,0,1,4,8,1,5,2,0,1,4,8,1,3,1,0,2,5,4,
  7,6,2,8,1,4,5,2,6,3,7,1,4,5,2,6,3,7,8,9,2,9,1,7,3,6,5,4,8,1,7,3,6,5,4,8,1,7,3,6,
  5,4,8,1,7,3,6,5,4,8,1,3,1,0,2,5,4,0,3,7,0,3,7,11,0,6,2,2,5,1,2,0,1,3,6,11,1,4,8,11,
  6,3,7,1,4,8,11,6,3,7,8,1,4,5,2,6,3,7,1,4,5,2,6,3,7,0,4,5,1,6,2,0,1,3,7,1,6,2,0,1,
  3,7,11]
private theorem hc_13_16 : checkStream 13 300 8 [[2,1],[4,3,0],[6,5,0],[7,6,1],[5,1],[4,2],[3,2],[3]] [[],[2],[4,3,1],[5,4,2],[3,2],[3],[],[]] s_13_16 = some [] := by rfl
private lemma n_13_16 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[2,1],[4,3,0],[6,5,0],[7,6,1],[5,1],[4,2],[3,2],[3]] [[],[2],[4,3,1],[5,4,2],[3,2],[3],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_13_16

private def s_13_17 : List Nat := [
  4,7,2,6,0,3,7,0,2,5,1,2,5,7,3,1,4,1,2,5,7,3,1,4,7,1,3,6,2,0,1,4,1,3,6,2,0,1,4,0,
  3,6,11,2,11,1,5,2,6,3,1,4,1,5,2,6,3,1,4,1,5,2,0,1,3,6,12,1,11,5,2,0,1,4,1,11,5,2,0,1,
  4,2,10,1,12,11,7,3,1,4,1,12,11,7,3,1,4,1,7,5,2,0,1,4,1,7,5,2,0,1,4,1,7,3,1,0,2,6,11,2,
  5,1,2,6,7,3,1,4,1,2,6,7,3,1,4,5,7,1,3,6,2,0,1,4,1,3,6,2,0,1,4,1,6,3,1,0,2,5,1,6,
  3,1,0,2,5,12,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,3,6,2,0,1,
  4,1,3,6,2,0,1,4,7,6,2,5,2,8,1,5,2,6,3,1,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,9,1,4,8,5,
  6,3,7,1,4,8,5,6,3,7,0,4,8,2,8,1,4,1,0,2,6,5,1,4,9,5,6,3,7,1,4,9,5,6,3,7,8,1,6,2,
  0,1,3,7,1,6,2,0,1,3,7,12,1,5,2,6,3,1,4,1,5,2,6,3,1,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,
  2,8,0,6,2,2,5,1,2,0,1,3,6,8,2,5,0,10,7,9,1,4,1,3,6,2,5,1,8,6,2,5,10,7,1,4,1,3,6,2,
  5,2,5,9,1,8,6,2,5,11,7,1,4,1,3,6,2,5,1,4,1,3,6,2,5,5,1,6,2,0,1,3,7,1,6,2,0,1,3,7,
  12,1,8,4,1,3,6,2,0,8,4,2,10,1,12,8,4,1,0,2,1,12,8,6,3,1,4,1,12,8,4,1,3,7,2,11,1,12,8,4,
  1,0,2,1,12,8,6,3,1,4,1,12,8,4,1,3,7,2,9,0,6,2,2,5,1,2,0,1,3,6,9,2,5,0,10,7,8,1,4,1,
  3,6,2,5,1,9,6,2,5,10,7,1,4,1,3,6,2,5,2,5,8,1,9,6,2,5,11,7,1,4,1,3,6,2,5,1,4,1,3,6,
  2,5,5,1,6,2,0,1,3,7,1,6,2,0,1,3,7,12,1,9,4,1,3,6,2,0,9,4,2,10,1,12,9,4,1,0,2,1,12,9,
  6,3,1,4,1,12,9,4,1,3,7,2,11,1,12,9,4,1,0,2,1,12,9,6,3,1,4,1,12,9,4,1,3,7,0,3,7,0,3,7,
  12,0,6,2,2,12,0,8,4,1,6,2,0,1,3,7,1,6,2,0,1,3,7,2,12,1,6,2,0,1,3,7,1,6,2,0,1,3,7,1,
  6,2,0,1,3,7,1,6,2,0,1,3,7]
private theorem hc_13_17 : checkStream 13 300 9 [[2,1],[4,3,0],[6,5,0],[7,6,1],[8,1],[2],[3,2],[3],[4]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[4,3],[4],[4],[]] s_13_17 = some [] := by rfl
private lemma n_13_17 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[2,1],[4,3,0],[6,5,0],[7,6,1],[8,1],[2],[3,2],[3],[4]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[4,3],[4],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_13_17

private lemma n_13_18 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[2,1],[4,3,0],[6,5,0],[7,6,1],[1],[2],[3,2],[3]] [[],[2],[4,3,1],[5,4,2],[3,2],[3],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [5,6,7]) rfl (
    StepProof.sub (fun hs' => n_13_16 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 1 3 rfl (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_13_17 hcard hdegr hdeg3 hno hs')
    )    )    ))

private lemma n_13_19 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 7 [[2,1],[4,3,0],[6,5,0],[6,1],[1],[2],[3,2]] [[],[2],[4,3,1],[5,4,2],[3,2],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_13_18 hcard hdegr hdeg3 hno hs')
)

private def s_13_20 : List Nat := [
  4,0,5,2,0,1,3,0,1,3,9,2,6,1,2,5,9,4,1,3,1,2,5,9,4,1,3,0,2,5,6,9,1,4,5,2,0,1,3,1,
  4,5,2,0,1,3,1,5,4,1,0,2,6,1,5,4,1,0,2,6,12,1,9,5,2,0,1,3,1,9,5,2,0,1,3,1,9,4,1,0,
  2,6,1,9,4,1,0,2,6,2,5,0,4,9,1,2,6,9,4,1,3,1,2,6,9,4,1,3,9,1,4,5,2,0,1,3,1,4,5,2,
  0,1,3,0,4,5,11,2,11,1,6,2,5,4,1,3,1,6,2,5,4,1,3,1,6,2,0,1,4,5,12,1,11,6,2,0,1,3,1,11,
  6,2,0,1,3,2,10,1,12,11,9,4,1,3,1,12,11,9,4,1,3,1,9,6,2,0,1,3,1,9,6,2,0,1,3,1,9,4,1,0,
  2,5,11,1,4,5,2,0,1,3,1,4,5,2,0,1,3,9,5,2,6,2,7,1,6,2,5,4,1,3,1,6,2,0,1,4,9,1,6,2,
  0,1,4,9,8,1,3,7,6,5,4,9,1,3,7,6,5,4,9,0,3,7,2,7,1,3,1,0,2,5,6,1,3,8,6,5,4,9,1,3,
  8,6,5,4,9,7,1,5,2,0,1,4,9,1,5,2,0,1,4,9,12,1,6,2,5,4,1,3,1,6,2,5,4,1,3,1,6,2,0,1,
  4,9,1,6,2,0,1,4,9,2,7,0,5,2,2,6,1,2,0,1,4,5,7,2,6,0,10,9,8,1,3,1,4,5,2,6,1,7,5,2,
  6,10,9,1,3,1,4,5,2,6,2,6,8,1,7,5,2,6,11,9,1,3,1,4,5,2,6,1,3,1,4,5,2,6,6,1,5,2,0,1,
  4,9,1,5,2,0,1,4,9,12,1,7,3,1,4,5,2,0,7,3,2,10,1,12,7,3,1,0,2,1,12,7,5,4,1,3,1,12,7,3,
  1,4,9,2,11,1,12,7,3,1,0,2,1,12,7,5,4,1,3,1,12,7,3,1,4,9,2,8,0,5,2,2,6,1,2,0,1,4,5,8,
  2,6,0,10,9,7,1,3,1,4,5,2,6,1,8,5,2,6,10,9,1,3,1,4,5,2,6,2,6,7,1,8,5,2,6,11,9,1,3,1,
  4,5,2,6,1,3,1,4,5,2,6,6,1,5,2,0,1,4,9,1,5,2,0,1,4,9,12,1,8,3,1,4,5,2,0,8,3,2,10,1,
  12,8,3,1,0,2,1,12,8,5,4,1,3,1,12,8,3,1,4,9,2,11,1,12,8,3,1,0,2,1,12,8,5,4,1,3,1,12,8,3,
  1,4,9,0,4,9,0,4,9,12,0,5,2,2,12,0,7,3,1,5,2,0,1,4,9,1,5,2,0,1,4,9,2,12,1,5,2,0,1,4,
  9,1,5,2,0,1,4,9,1,5,2,0,1,4,9,1,5,2,0,1,4,9]
private theorem hc_13_20 : checkStream 13 300 9 [[2,1],[4,3,0],[6,5,0],[8,7,1],[5,1],[4,2],[2],[3],[3]] [[],[2],[4,3,1],[6,5,4,2],[3,2],[3],[3],[],[]] s_13_20 = some [] := by rfl
private lemma n_13_20 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[2,1],[4,3,0],[6,5,0],[8,7,1],[5,1],[4,2],[2],[3],[3]] [[],[2],[4,3,1],[6,5,4,2],[3,2],[3],[3],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_13_20

private def s_13_21 : List Nat := [
  4,0,1,3,0,1,3,9,2,6,0,4,9,1,2,5,9,4,1,3,1,2,5,9,4,1,3,0,2,5,9,1,4,6,2,0,1,3,1,4,
  6,2,0,1,3,0,4,6,11,2,11,1,5,2,6,4,1,3,1,5,2,6,4,1,3,1,5,2,0,1,4,6,12,1,11,5,2,0,1,3,
  1,11,5,2,0,1,3,2,10,1,12,11,9,4,1,3,1,12,11,9,4,1,3,1,9,5,2,0,1,3,1,9,5,2,0,1,3,1,9,4,
  1,0,2,6,11,2,5,1,2,6,9,4,1,3,1,2,6,9,4,1,3,5,9,1,4,6,2,0,1,3,1,4,6,2,0,1,3,1,6,4,
  1,0,2,5,1,6,4,1,0,2,5,12,1,9,6,2,0,1,3,1,9,6,2,0,1,3,1,9,4,1,0,2,5,1,9,4,1,0,2,5,
  1,4,6,2,0,1,3,1,4,6,2,0,1,3,9,6,2,5,2,7,1,5,2,6,4,1,3,1,5,2,0,1,4,9,1,5,2,0,1,4,
  9,8,1,3,7,5,6,4,9,1,3,7,5,6,4,9,0,3,7,2,7,1,3,1,0,2,6,5,1,3,8,5,6,4,9,1,3,8,5,6,
  4,9,7,1,6,2,0,1,4,9,1,6,2,0,1,4,9,12,1,5,2,6,4,1,3,1,5,2,6,4,1,3,1,5,2,0,1,4,9,1,
  5,2,0,1,4,9,2,7,0,6,2,2,5,1,2,0,1,4,6,7,2,5,0,10,9,8,1,3,1,4,6,2,5,1,7,6,2,5,10,9,
  1,3,1,4,6,2,5,2,5,8,1,7,6,2,5,11,9,1,3,1,4,6,2,5,1,3,1,4,6,2,5,5,1,6,2,0,1,4,9,1,
  6,2,0,1,4,9,12,1,7,3,1,4,6,2,0,7,3,2,10,1,12,7,3,1,0,2,1,12,7,6,4,1,3,1,12,7,3,1,4,9,
  2,11,1,12,7,3,1,0,2,1,12,7,6,4,1,3,1,12,7,3,1,4,9,2,8,0,6,2,2,5,1,2,0,1,4,6,8,2,5,0,
  10,9,7,1,3,1,4,6,2,5,1,8,6,2,5,10,9,1,3,1,4,6,2,5,2,5,7,1,8,6,2,5,11,9,1,3,1,4,6,2,
  5,1,3,1,4,6,2,5,5,1,6,2,0,1,4,9,1,6,2,0,1,4,9,12,1,8,3,1,4,6,2,0,8,3,2,10,1,12,8,3,
  1,0,2,1,12,8,6,4,1,3,1,12,8,3,1,4,9,2,11,1,12,8,3,1,0,2,1,12,8,6,4,1,3,1,12,8,3,1,4,9,
  0,4,9,0,4,9,12,0,6,2,2,12,0,7,3,1,6,2,0,1,4,9,1,6,2,0,1,4,9,2,12,1,6,2,0,1,4,9,1,6,
  2,0,1,4,9,1,6,2,0,1,4,9,1,6,2,0,1,4,9]
private theorem hc_13_21 : checkStream 13 300 9 [[2,1],[4,3,0],[6,5,0],[8,7,1],[6,1],[2],[4,2],[3],[3]] [[],[2],[4,3,1],[6,5,4,2],[5,3,2],[4,3],[3],[],[]] s_13_21 = some [] := by rfl
private lemma n_13_21 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[2,1],[4,3,0],[6,5,0],[8,7,1],[6,1],[2],[4,2],[3],[3]] [[],[2],[4,3,1],[6,5,4,2],[5,3,2],[4,3],[3],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_13_21

private def s_13_22 : List Nat := [
  5,2,7,0,5,2,1,5,6,2,0,1,3,1,5,6,2,0,1,4,1,5,6,2,0,1,4,11,0,7,5,0,7,3,1,7,5,2,0,1,
  4,1,7,5,2,0,1,4,11,2,8,0,5,2,1,5,6,2,0,1,3,1,5,6,2,0,1,4,1,5,6,2,0,1,4,11,0,8,5,0,
  8,3,1,8,5,2,0,1,4,1,8,5,2,0,1,4,11,2,9,0,5,2,1,5,6,2,0,1,3,1,5,6,2,0,1,3,1,5,6,2,
  0,1,4,11,0,9,5,1,9,5,2,0,1,3,1,9,5,2,0,1,3,0,9,4,11,2,10,0,5,2,1,5,6,2,0,1,3,1,5,6,
  2,0,1,3,1,5,6,2,0,1,4,11,0,10,5,1,10,5,2,0,1,3,1,10,5,2,0,1,3,0,10,4,11,11,0,5,2,1,5,6,
  2,0,1,3,1,5,6,2,0,1,3,1,5,6,2,0,1,4,1,5,6,2,0,1,4,11]
private theorem hc_13_22 : checkStream 13 300 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[6,2],[5,2],[3],[3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[4,3],[4,3],[4],[4],[],[]] s_13_22 = some [] := by rfl
private lemma n_13_22 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[6,2],[5,2],[3],[3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[4,3],[4,3],[4],[4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_13_22

private def s_13_23 : List Nat := [
  6,0,2,5,2,5,0,2,6,1,2,6,8,3,1,4,1,2,6,8,3,1,4,6,1,2,5,7,3,1,4,1,2,5,7,3,1,4,0,2,
  5,7,2,9,2,9,1,4,1,3,8,7,5,1,4,1,3,7,8,6,1,4,1,3,8,7,5,1,4,1,3,7,8,6,2,9,0,7,3,1,
  7,5,2,0,1,4,0,7,5,1,7,3,1,0,2,6,2,10,0,7,3,1,7,5,2,0,1,4,0,7,5,1,7,3,1,0,2,6,2,11,
  0,7,3,1,7,5,2,0,1,4,1,7,5,2,0,1,4,1,7,3,1,0,2,6,2,8,1,6,12,7,3,1,4,1,6,12,7,3,1,4,
  1,3,7,12,6,2,5,0,3,7,1,2,5,7,3,1,4,1,2,5,7,3,1,4,6,5,0,7,3,2,7,2,8,0,7,5,1,7,5,2,
  0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,8,2,8,1,3,7,9,5,2,6,1,3,7,9,5,2,6,1,3,7,9,5,
  2,6,1,3,7,9,5,2,6,2,9,1,5,7,10,4,1,3,0,5,7,1,4,10,7,5,2,6,1,4,10,7,5,2,6,2,11,0,7,3,
  0,7,5,1,7,5,2,0,1,4,1,7,3,1,0,2,6,2,12,0,7,3,0,7,5,1,7,5,2,0,1,4,1,7,3,1,0,2,6,2,
  7,2,8,1,7,5,2,0,1,4,0,7,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,9,0,7,3,0,7,5,1,7,3,1,0,
  2,6,1,7,3,1,0,2,6,2,8,2,8,1,3,7,10,5,2,6,1,3,7,10,5,2,6,1,3,7,10,5,2,6,1,3,7,10,5,2,
  6,2,11,0,7,3,1,7,5,2,0,1,4,0,7,5,1,7,3,1,0,2,6,2,12,0,7,3,1,7,5,2,0,1,4,0,7,5,1,7,
  3,1,0,2,6,0,2,6,0,2,6]
private theorem hc_13_23 : checkStream 13 300 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[7,2],[2],[5,3],[3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[6,4,3],[5,4,3],[4],[4],[],[]] s_13_23 = some [] := by rfl
private lemma n_13_23 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[7,2],[2],[5,3],[3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[6,4,3],[5,4,3],[4],[4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_13_23

private def s_13_24 : List Nat := [
  6,2,5,1,2,6,7,3,1,4,1,2,6,7,3,1,4,6,0,2,5,1,2,5,8,3,1,4,1,2,5,8,3,1,4,0,2,5,7,2,
  9,2,9,1,4,1,3,7,8,5,1,4,1,3,8,7,6,1,4,1,3,7,8,5,1,4,1,3,8,7,6,2,9,0,7,3,1,7,6,2,
  0,1,4,1,7,3,1,0,2,5,0,7,6,2,10,0,7,3,1,7,6,2,0,1,4,1,7,3,1,0,2,5,0,7,6,2,8,1,5,11,
  7,3,1,4,1,5,11,7,3,1,4,0,3,7,1,3,7,11,5,2,6,2,12,0,7,3,1,7,6,2,0,1,4,1,7,6,2,0,1,4,
  1,7,3,1,0,2,5,0,2,5,1,2,5,8,3,1,4,1,2,5,8,3,1,4,6,5,2,7,2,7,0,8,5,1,8,5,2,0,1,4,
  1,8,3,1,0,2,6,1,8,3,1,0,2,6,2,7,0,9,4,1,9,4,1,0,2,6,1,9,4,1,0,2,6,2,7,1,10,4,1,0,
  2,6,1,10,4,1,0,2,6,2,7,0,11,6,2,7,2,7,2,7,1,8,5,2,0,1,4,0,8,5,1,8,3,1,0,2,6,1,8,3,
  1,0,2,6,2,7,0,9,4,1,9,4,1,0,2,6,1,9,4,1,0,2,6,2,7,1,10,4,1,0,2,6,1,10,4,1,0,2,6,2,
  7,0,11,6,2,7,0,2,6,0,2,6]
private theorem hc_13_24 : checkStream 13 300 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[8,2],[2],[3],[5,3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[7,6,4,3],[5,4,3],[5,4],[4],[],[]] s_13_24 = some [] := by rfl
private lemma n_13_24 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[8,2],[2],[3],[5,3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[7,6,4,3],[5,4,3],[5,4],[4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_13_24

private def s_13_25 : List Nat := [
  5,0,9,4,6,1,2,5,9,4,1,3,1,2,5,9,4,1,3,0,2,5,2,6,0,2,5,7,2,7,1,8,3,1,0,2,5,1,8,3,
  1,0,2,6,1,8,3,1,0,2,5,1,8,3,1,0,2,6,2,7,0,9,4,0,9,5,1,9,4,1,0,2,6,2,7,1,10,4,1,0,
  2,5,0,10,6,2,7,1,11,5,9,4,10,6,2,7,0,2,5,6]
private theorem hc_13_25 : checkStream 13 300 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,2],[2],[3],[3],[5,4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,7,6,4,3],[5,4,3],[5,4],[5,4],[],[]] s_13_25 = some [] := by rfl
private lemma n_13_25 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,2],[2],[3],[3],[5,4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,7,6,4,3],[5,4,3],[5,4],[5,4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_13_25

private def s_13_26 : List Nat := [
  5,6,1,2,5,10,4,1,3,1,2,5,10,4,1,3,2,6,0,2,5,0,2,5,7,2,7,1,8,3,1,0,2,6,1,8,3,1,0,2,
  5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,2,7,0,9,4,1,9,4,1,0,2,5,0,9,6,2,7,0,10,5,1,10,4,1,0,
  2,6,2,7,1,11,5,10,4,9,6,2,7,0,2,5,0,2,5,6]
private theorem hc_13_26 : checkStream 13 300 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,2],[2],[3],[3],[4],[5,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[5,4,3],[5,4],[5,4],[5],[]] s_13_26 = some [] := by rfl
private lemma n_13_26 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,2],[2],[3],[3],[4],[5,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[5,4,3],[5,4],[5,4],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_13_26

private def s_13_27 : List Nat := [
  5,6,2,6,0,7,3,2,7,2,8,0,7,6,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,2,8,2,8,1,
  3,7,9,6,2,5,1,3,7,9,6,2,5,1,3,7,9,6,2,5,1,3,7,9,6,2,5,2,9,1,6,7,10,4,1,3,0,6,7,1,
  4,10,7,6,2,5,1,4,10,7,6,2,5,2,11,0,7,3,0,7,6,1,7,6,2,0,1,4,1,7,3,1,0,2,5,2,12,0,7,3,
  0,7,6,1,7,6,2,0,1,4,1,7,3,1,0,2,5,2,7,2,8,1,7,6,2,0,1,4,0,7,6,1,7,3,1,0,2,5,1,7,
  3,1,0,2,5,2,9,0,7,3,0,7,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,2,8,2,8,1,3,7,10,6,2,5,1,3,
  7,10,6,2,5,1,3,7,10,6,2,5,1,3,7,10,6,2,5,2,11,0,7,3,1,7,6,2,0,1,4,0,7,6,1,7,3,1,0,2,
  5,2,12,0,7,3,1,7,6,2,0,1,4,0,7,6,1,7,3,1,0,2,5,0,2,5,0,2,5,2,6,2,7,2,7,0,8,6,1,8,
  6,2,0,1,4,1,8,3,1,0,2,5,1,8,3,1,0,2,5,2,7,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,2,7,
  1,10,4,1,0,2,5,1,10,4,1,0,2,5,2,7,0,11,5,2,7,2,7,2,7,1,8,6,2,0,1,4,0,8,6,1,8,3,1,0,
  2,5,1,8,3,1,0,2,5,2,7,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,2,7,1,10,4,1,0,2,5,1,10,4,
  1,0,2,5,2,7,0,11,5,2,7,0,2,5,0,2,5,2,6,0,9,4,0,2,5,0,2,5,2,6,0,2,5,0,2,5,0,2,5,0,
  2,5]
private theorem hc_13_27 : checkStream 13 300 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,2],[2],[3],[3],[4],[4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[5,4,3],[5,4],[5,4],[5],[5],[]] s_13_27 = some [] := by rfl
private lemma n_13_27 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,2],[2],[3],[3],[4],[4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[5,4,3],[5,4],[5,4],[5],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_13_27

private lemma n_13_28 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[2],[2],[3],[3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[4,3],[4,3],[4],[4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [6,7,8,9,10]) rfl (
    StepProof.sub (fun hs' => n_13_22 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_13_23 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_13_24 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_13_25 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_13_26 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13_27 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_13_29 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,1],[2],[2],[3],[3],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[4,3],[4,3],[4],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_13_28 hcard hdegr hdeg3 hno hs')
)

private lemma n_13_30 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 9 [[2,1],[4,3,0],[6,5,0],[8,7,1],[1],[2],[2],[3],[3]] [[],[2],[4,3,1],[6,5,4,2],[3,2],[3],[3],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [5,6,7,8]) rfl (
    StepProof.sub (fun hs' => n_13_20 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_13_21 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 1 3 rfl (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_13_29 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private lemma n_13_31 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 8 [[2,1],[4,3,0],[6,5,0],[7,1],[1],[2],[2],[3]] [[],[2],[4,3,1],[6,5,4,2],[3,2],[3],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_13_30 hcard hdegr hdeg3 hno hs')
)

private lemma n_13_32 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 7 [[2,1],[4,3,0],[6,5,0],[1],[1],[2],[2]] [[],[2],[4,3,1],[2],[2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := [4,5,6]) rfl (
    StepProof.sub (fun hs' => n_13_11 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_13_15 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_13_19 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13_31 hcard hdegr hdeg3 hno hs')
    )    )    ))

private lemma n_13_33 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 6 [[2,1],[4,3,0],[5,0],[1],[1],[2]] [[],[2],[4,3,1],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 2) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_13_32 hcard hdegr hdeg3 hno hs')
)

private lemma n_13_34 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 5 [[2,1],[4,3,0],[0],[1],[1]] [[],[2],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4]) rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_13_33 hcard hdegr hdeg3 hno hs')
    )    ))

private lemma n_13_35 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 4 [[2,1],[3,0],[0],[1]] [[],[2],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 1) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_13_34 hcard hdegr hdeg3 hno hs')
)

private lemma n_13_36 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 3 [[2,1],[0],[0]] [[],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 1) (by omega) (by decide) (cs := [2]) rfl (
    StepProof.sub (fun hs' => n_13_7 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_13_35 hcard hdegr hdeg3 hno hs')
    ))

private lemma root_13 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 13) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 13 f 3 [[2,1],[0],[0]] [[],[],[]]) : False :=
  n_13_36 hcard hdegr hdeg3 hno hs

private def s_15_0 : List Nat := [
  4,0,5,3,5,2,6,0,5,4,7,1,4,2,0,1,3,6,7,8,1,6,3,1,2,4,7,1,6,3,1,2,4,7,8,9,2,9,1,7,
  4,5,3,6,8,1,7,4,5,3,6,8,10,1,7,4,5,3,6,8,1,7,4,5,3,6,8,0,7,9,13,1,9,7,4,5,6,8,1,9,
  7,4,5,6,8,0,9,10,1,7,4,5,3,6,8,1,7,4,5,3,6,8,9,10,1,7,4,5,3,6,8,1,7,4,5,3,6,8,0,7,
  9,0,7,9,2,6,0,3,5,6,7,1,4,2,0,1,3,6,1,4,2,0,1,3,6,10,1,7,4,2,1,3,6,1,7,4,2,1,3,6,
  10,8,2,8,1,6,3,5,4,7,10,1,6,3,5,4,7,10,9,1,6,3,5,4,7,10,1,6,3,5,4,7,10,0,6,8,13,1,8,6,
  3,5,7,10,1,8,6,3,5,7,10,0,8,9,1,6,3,5,4,7,10,1,6,3,5,4,7,10,8,9,1,6,3,5,4,7,10,1,6,3,
  5,4,7,10,0,6,8,0,6,8,8,0,5,3,0,5,4,8,6,2,6,1,3,1,2,4,5,8,1,3,1,2,4,5,8,7,1,4,2,1,
  3,5,8,1,4,2,1,3,5,8,1,4,2,0,1,3,6,11,2,9,1,11,6,7,4,5,8,1,11,6,3,5,4,7,11,0,9,8,0,6,
  7,1,6,7,4,5,8,9,13,0,9,8,1,9,8,5,3,6,7,0,9,11,2,10,1,11,6,7,4,5,8,1,11,6,3,5,4,7,11,0,
  6,7,1,6,7,4,5,8,10,13,0,10,8,1,10,8,5,3,6,7,0,10,11,0,6,7,11,13,1,11,6,7,4,5,8,1,11,6,7,4,
  5,8,1,11,6,3,5,4,7,2,13,1,3,1,2,4,5,8,1,3,1,2,4,5,8,6,7,1,4,2,1,3,5,8,1,4,2,1,3,5,
  8,1,4,2,0,1,3,6,1,4,2,0,1,3,6,7,11,2,9,2,11,0,9,8,1,9,10,8,5,3,6,1,6,3,1,2,4,7,1,6,
  3,1,2,4,7,0,11,6,1,11,6,3,5,4,7,1,11,6,3,5,4,7,2,10,2,11,1,10,9,8,5,3,6,1,6,3,1,2,4,7,
  1,6,3,1,2,4,7,0,11,6,1,11,6,3,5,4,7,1,11,6,3,5,4,7,2,11,1,6,3,1,2,4,7,1,6,3,1,2,4,7,
  1,6,3,1,2,4,7,1,6,3,1,2,4,7]
private theorem hc_15_0 : checkStream 15 300 7 [[2,1],[3,2,0],[4,1,0],[6,5,1],[5,2],[4,3],[3]] [[],[],[3],[4,2],[3],[],[]] s_15_0 = some [] := by rfl
private lemma n_15_0 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 7 [[2,1],[3,2,0],[4,1,0],[6,5,1],[5,2],[4,3],[3]] [[],[],[3],[4,2],[3],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_0

private def s_15_1 : List Nat := [
  4,5,2,5,0,6,4,7,1,4,2,0,1,3,5,7,8,1,5,3,1,2,4,7,1,5,3,1,2,4,7,8,9,2,9,1,7,4,6,3,
  5,8,1,7,4,6,3,5,8,10,1,7,4,6,3,5,8,1,7,4,6,3,5,8,0,7,9,13,1,9,7,4,6,5,8,1,9,7,4,6,
  5,8,0,9,10,1,7,4,6,3,5,8,1,7,4,6,3,5,8,9,10,1,7,4,6,3,5,8,1,7,4,6,3,5,8,0,7,9,0,7,
  9,2,5,6,0,3,5,0,3,5,7,1,4,2,0,1,3,5,0,4,6,8,1,5,3,1,2,4,6,0,5,7,8,10,1,7,4,2,1,3,
  6,1,7,4,6,3,5,8,1,7,4,6,3,5,8,10,9,2,11,1,9,6,4,7,5,8,1,9,6,3,5,7,10,1,9,6,3,5,7,10,
  2,12,1,9,6,4,7,5,8,1,9,6,3,5,7,10,1,9,6,3,5,7,10,2,9,0,13,10,2,9,5,6,2,7,1,4,2,0,1,3,
  5,1,4,2,0,1,3,5,10,1,7,4,2,1,3,5,1,7,4,2,1,3,5,10,8,2,8,1,5,3,6,4,7,10,1,5,3,6,4,7,
  10,9,1,5,3,6,4,7,10,1,5,3,6,4,7,10,0,5,8,13,1,8,5,3,6,7,10,1,8,5,3,6,7,10,0,8,9,1,5,3,
  6,4,7,10,1,5,3,6,4,7,10,8,9,1,5,3,6,4,7,10,1,5,3,6,4,7,10,0,5,8,0,5,8,0,3,5,0,3,5,7,
  1,4,2,0,1,3,5,1,4,2,0,1,3,5,0,4,6,7,10,1,6,4,2,1,3,5,1,6,4,2,1,3,5,1,6,3,1,2,4,7,
  1,6,3,1,2,4,7,10,8,2,8,1,5,3,1,2,4,7,1,5,3,1,2,4,7,2,13,0,8,5,1,8,5,3,6,4,7,1,8,5,
  3,6,4,7,1,8,9,5,3,6,10,2,14,0,8,5,1,8,5,3,6,4,7,1,8,5,3,6,4,7,1,8,9,5,3,6,10,1,5,3,
  1,2,4,7,1,5,3,1,2,4,7,2,8,0,13,10,2,8]
private theorem hc_15_1 : checkStream 15 300 7 [[2,1],[3,2,0],[4,1,0],[6,5,1],[6,2],[3],[4,3]] [[],[],[3],[4,2],[5,3],[4],[]] s_15_1 = some [] := by rfl
private lemma n_15_1 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 7 [[2,1],[3,2,0],[4,1,0],[6,5,1],[6,2],[3],[4,3]] [[],[],[3],[4,2],[5,3],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_1

private def s_15_2 : List Nat := [
  5,1,6,3,1,0,2,4,1,6,3,1,0,2,4,6,1,5,3,1,0,2,4,1,5,3,1,0,2,4,0,3,5,9,1,5,3,1,0,2,
  4,1,5,3,1,0,2,4,0,5,6,9,7,2,7,1,4,2,0,1,3,6,1,4,2,1,3,5,9,1,4,2,1,3,5,9,8,1,4,2,
  0,1,3,6,1,4,2,1,3,5,9,1,4,2,1,3,5,9,0,4,7,10,2,10,0,11,9,1,6,3,1,2,4,7,1,6,3,1,2,4,
  8,2,10,1,6,3,1,2,4,7,1,6,3,1,2,4,8,1,6,3,1,2,4,7,1,6,3,1,2,4,8,1,4,2,0,1,3,6,1,4,
  2,1,3,5,9,1,4,2,1,3,5,9,7,8,1,4,2,0,1,3,6,1,4,2,1,3,5,9,1,4,2,1,3,5,9,0,4,7,0,4,
  7]
private theorem hc_15_2 : checkStream 15 300 9 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[6,3],[5,3],[4],[4]] [[],[],[3],[4,2],[6,5,3],[4],[4],[],[]] s_15_2 = some [] := by rfl
private lemma n_15_2 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 9 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[6,3],[5,3],[4],[4]] [[],[],[3],[4,2],[6,5,3],[4],[4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_2

private def s_15_3 : List Nat := [
  5,0,7,4,7,0,5,3,1,5,3,1,0,2,4,1,4,2,0,1,3,5,9,0,5,3,1,5,3,1,0,2,4,0,5,7,9,8,2,8,
  0,4,7,1,4,2,1,3,5,9,1,4,2,1,3,5,9,6,1,3,1,0,2,4,7,2,10,1,7,4,2,1,3,6,1,7,4,8,6,11,
  9,1,7,5,9,11,6,8,10,2,10,1,7,4,8,6,12,9,1,7,4,2,1,3,6,1,7,5,9,12,6,8,10,1,3,1,0,2,4,8,
  14,1,6,3,1,2,4,7,1,6,8,4,7,5,9,1,6,8,4,7,5,9,0,6,8,0,4,7,1,4,2,1,3,5,9,1,4,2,1,3,
  5,9,8,6,1,3,1,0,2,4,7,2,6,0,11,9,1,3,1,0,2,4,8,1,3,1,0,2,4,8,2,6,1,3,1,0,2,4,8,1,
  3,1,0,2,4,8,1,3,1,0,2,4,8,1,3,1,0,2,4,8]
private theorem hc_15_3 : checkStream 15 300 9 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[7,3],[3],[5,4],[4]] [[],[],[3],[4,2],[6,5,3],[6,4],[5,4],[],[]] s_15_3 = some [] := by rfl
private lemma n_15_3 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 9 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[7,3],[3],[5,4],[4]] [[],[],[3],[4,2],[6,5,3],[6,4],[5,4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_3

private def s_15_4 : List Nat := [
  5,8,0,5,3,1,5,3,1,0,2,4,1,4,2,0,1,3,5,9,0,5,3,1,5,3,1,0,2,4,0,5,8,9,7,2,7,0,4,8,
  1,4,2,1,3,5,9,1,4,2,1,3,5,9,6,1,3,1,0,2,4,8,2,10,1,8,4,2,1,3,6,1,8,4,7,6,11,9,1,8,
  5,9,11,6,7,10,2,10,1,8,4,7,6,12,9,1,8,4,2,1,3,6,1,8,5,9,12,6,7,10,1,3,1,0,2,4,7,14,1,6,
  3,1,2,4,8,1,6,7,4,8,5,9,1,6,7,4,8,5,9,0,6,7,0,4,8,1,4,2,1,3,5,9,1,4,2,1,3,5,9,7,
  6,1,3,1,0,2,4,8,2,6,0,11,9,1,3,1,0,2,4,7,1,3,1,0,2,4,7,2,6,1,3,1,0,2,4,7,1,3,1,0,
  2,4,7,1,3,1,0,2,4,7,1,3,1,0,2,4,7]
private theorem hc_15_4 : checkStream 15 300 9 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[8,3],[3],[4],[5,4]] [[],[],[3],[4,2],[6,5,3],[7,6,4],[5,4],[5],[]] s_15_4 = some [] := by rfl
private lemma n_15_4 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 9 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[8,3],[3],[4],[5,4]] [[],[],[3],[4,2],[6,5,3],[7,6,4],[5,4],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_4

private def s_15_5 : List Nat := [
  5,9,0,5,3,1,5,3,1,0,2,4,1,5,3,1,0,2,4,2,9,10,0,5,3,1,5,3,1,0,2,4,1,5,3,1,0,2,4,0,
  5,9,11,2,11,1,6,3,1,0,2,4,1,6,3,1,0,2,4,0,9,10,12,2,12,1,6,3,1,0,2,4,1,6,3,1,0,2,4,0,
  6,11,13,1,11,6,3,1,2,4,1,11,6,3,1,2,4,1,11,6,3,5,10,12,1,10,5,3,1,2,4,1,10,5,3,1,2,4,1,10,
  9,5,3,6,11,12,1,9,5,3,1,2,4,1,9,5,3,1,2,4,0,9,10,11,12,2,12,1,6,3,1,0,2,4,1,6,3,1,0,2,
  4,1,6,3,5,10,9,11,1,6,3,5,10,9,11,1,10,5,3,1,2,4,1,10,5,3,1,2,4,2,12,0,13,11,2,12,9,10,0,5,
  3,1,5,3,1,0,2,4,1,5,3,1,0,2,4,0,5,9,0,5,9,10,7,2,7,1,6,3,1,0,2,4,1,4,2,1,3,5,9,1,
  4,2,1,3,5,9,1,4,2,1,3,5,10,1,4,2,1,3,5,10,2,7,1,4,2,1,3,5,9,1,4,2,1,3,5,9,1,4,2,1,
  3,5,10,1,4,2,1,3,5,10,1,4,2,1,3,5,9,1,4,2,1,3,5,9,1,4,2,1,3,5,10,1,4,2,1,3,5,10]
private theorem hc_15_5 : checkStream 15 300 10 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[9,3],[3],[4],[4],[5]] [[],[],[3],[4,2],[6,5,3],[8,7,6,4],[5,4],[5],[5],[]] s_15_5 = some [] := by rfl
private lemma n_15_5 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 10 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[9,3],[3],[4],[4],[5]] [[],[],[3],[4,2],[6,5,3],[8,7,6,4],[5,4],[5],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_5

private lemma n_15_6 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 9 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[3],[3],[4],[4]] [[],[],[3],[4,2],[6,5,3],[4],[4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [6,7,8]) rfl (
    StepProof.sub (fun hs' => n_15_2 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_3 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_4 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_15_5 hcard hdegr hdeg3 hno hs')
    )    )    ))

private lemma n_15_7 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 8 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,2],[3],[3],[4]] [[],[],[3],[4,2],[6,5,3],[4],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_15_6 hcard hdegr hdeg3 hno hs')
)

private lemma n_15_8 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 7 [[2,1],[3,2,0],[4,1,0],[6,5,1],[2],[3],[3]] [[],[],[3],[4,2],[3],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [5,6]) rfl (
    StepProof.sub (fun hs' => n_15_0 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_1 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_15_7 hcard hdegr hdeg3 hno hs')
    )    ))

private lemma n_15_9 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 6 [[2,1],[3,2,0],[4,1,0],[5,1],[2],[3]] [[],[],[3],[4,2],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_15_8 hcard hdegr hdeg3 hno hs')
)

private lemma n_15_10 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 5 [[2,1],[3,2,0],[4,1,0],[1],[2]] [[],[],[3],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := [4]) rfl (
    StepProof.c4 1 2 rfl (
    StepProof.nil (fun _ _ hs' => n_15_9 hcard hdegr hdeg3 hno hs')
    ))

private lemma n_15_11 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 4 [[2,1],[3,2,0],[1,0],[1]] [[],[],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 2) (by omega) (by decide) (cs := [3]) rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_15_10 hcard hdegr hdeg3 hno hs')
    ))

private lemma n_15_12 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 3 [[2,1],[2,0],[1,0]] [[],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 1) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_15_11 hcard hdegr hdeg3 hno hs')
)

private def s_15_13 : List Nat := [
  4,0,1,3,2,5,0,3,4,6,0,2,5,7,1,5,2,0,1,4,6,7,8,1,6,4,1,3,5,7,1,6,4,1,3,5,7,8,9,2,
  9,1,7,5,3,4,6,8,1,7,5,3,4,6,8,10,1,7,5,3,4,6,8,1,7,5,3,4,6,8,0,7,9,13,1,9,7,5,2,6,
  8,1,9,7,5,2,6,8,0,9,10,1,7,5,3,4,6,8,1,7,5,3,4,6,8,9,10,1,7,5,3,4,6,8,1,7,5,3,4,6,
  8,0,7,9,0,7,9,5,2,6,1,5,2,0,1,3,4,7,1,4,1,0,2,5,6,7,8,1,6,2,0,1,4,7,1,6,2,0,1,4,
  7,8,9,2,9,1,7,4,3,5,6,8,1,7,4,3,5,6,8,10,1,7,4,3,5,6,8,1,7,4,3,5,6,8,0,7,9,13,2,13,
  0,11,8,0,9,10,2,13,0,9,10,0,9,10,1,7,4,3,5,6,8,1,7,4,3,5,6,8,9,10,1,7,4,3,5,6,8,1,7,4,
  3,5,6,8,0,7,9,0,7,9,0,3,4,8,0,5,2,1,5,2,0,1,3,4,8,6,2,6,1,2,0,1,3,5,8,1,2,0,1,3,
  5,8,7,1,4,1,0,2,5,8,1,4,1,0,2,5,8,1,4,1,3,5,2,6,11,1,6,7,4,3,5,8,1,6,7,4,3,5,8,0,
  6,7,11,12,1,7,4,1,3,5,8,1,7,4,1,3,5,8,2,12,0,13,11,2,12,1,2,0,1,3,5,8,1,2,0,1,3,5,8,6,
  7,1,4,1,0,2,5,8,1,4,1,0,2,5,8,1,4,1,3,5,2,6,1,4,1,3,5,2,6,7,13,1,7,4,1,3,5,8,1,7,
  4,1,3,5,8,1,7,4,1,0,2,6,1,7,4,1,0,2,6,2,13]
private theorem hc_15_13 : checkStream 15 300 7 [[2,1],[4,3,0],[6,5,0],[5,4,1],[3,1],[3,2],[2]] [[],[2],[4,3,1],[2],[2],[],[]] s_15_13 = some [] := by rfl
private lemma n_15_13 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 7 [[2,1],[4,3,0],[6,5,0],[5,4,1],[3,1],[3,2],[2]] [[],[2],[4,3,1],[2],[2],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_13

private def s_15_14 : List Nat := [
  4,2,5,0,4,3,6,0,2,5,7,1,5,2,0,1,3,6,7,8,1,6,3,1,4,5,7,1,6,3,1,4,5,7,8,9,2,9,1,7,
  5,4,3,6,8,1,7,5,4,3,6,8,10,1,7,5,4,3,6,8,1,7,5,4,3,6,8,0,7,9,13,1,9,7,5,2,6,8,1,9,
  7,5,2,6,8,0,9,10,1,7,5,4,3,6,8,1,7,5,4,3,6,8,9,10,1,7,5,4,3,6,8,1,7,5,4,3,6,8,0,7,
  9,0,7,9,0,1,3,6,2,5,1,6,2,0,1,3,4,7,1,4,1,0,2,6,5,7,8,1,5,2,0,1,4,7,1,5,2,0,1,4,
  7,8,9,2,9,1,7,4,3,6,5,8,1,7,4,3,6,5,8,10,1,7,4,3,6,5,8,1,7,4,3,6,5,8,0,7,9,13,2,13,
  0,11,8,0,9,10,2,13,0,9,10,0,9,10,1,7,4,3,6,5,8,1,7,4,3,6,5,8,9,10,1,7,4,3,6,5,8,1,7,4,
  3,6,5,8,0,7,9,0,7,9,0,3,4,8,0,6,2,1,6,2,0,1,3,4,8,5,2,5,1,2,0,1,3,6,8,1,2,0,1,3,
  6,8,7,1,4,1,0,2,6,8,1,4,1,0,2,6,8,1,4,1,3,6,2,5,11,1,5,7,4,3,6,8,1,5,7,4,3,6,8,0,
  5,7,11,12,1,7,4,1,3,6,8,1,7,4,1,3,6,8,2,12,0,13,11,2,12,1,2,0,1,3,6,8,1,2,0,1,3,6,8,5,
  7,1,4,1,0,2,6,8,1,4,1,0,2,6,8,1,4,1,3,6,2,5,1,4,1,3,6,2,5,7,13,1,7,4,1,3,6,8,1,7,
  4,1,3,6,8,1,7,4,1,0,2,5,1,7,4,1,0,2,5,2,13]
private theorem hc_15_14 : checkStream 15 300 7 [[2,1],[4,3,0],[6,5,0],[6,4,1],[3,1],[2],[3,2]] [[],[2],[4,3,1],[5,2],[2],[3],[]] s_15_14 = some [] := by rfl
private lemma n_15_14 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 7 [[2,1],[4,3,0],[6,5,0],[6,4,1],[3,1],[2],[3,2]] [[],[2],[4,3,1],[5,2],[2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_14

private def s_15_15 : List Nat := [
  5,2,6,1,5,2,0,1,4,3,7,1,3,1,0,2,5,6,7,8,1,6,2,0,1,3,7,1,6,2,0,1,3,7,8,9,2,9,1,7,
  3,4,5,6,8,1,7,3,4,5,6,8,10,1,7,3,4,5,6,8,1,7,3,4,5,6,8,0,7,9,13,2,13,0,11,8,0,9,10,2,
  13,0,9,10,0,9,10,1,7,3,4,5,6,8,1,7,3,4,5,6,8,9,10,1,7,3,4,5,6,8,1,7,3,4,5,6,8,0,7,9,
  0,7,9,0,4,3,8,0,5,2,1,5,2,0,1,4,3,8,6,2,6,1,2,0,1,4,5,8,1,2,0,1,4,5,8,7,1,3,1,0,
  2,5,8,1,3,1,0,2,5,8,1,3,1,4,5,2,6,11,1,6,7,3,4,5,8,1,6,7,3,4,5,8,0,6,7,11,12,1,7,3,
  1,4,5,8,1,7,3,1,4,5,8,2,12,0,13,11,2,12,1,2,0,1,4,5,8,1,2,0,1,4,5,8,6,7,1,3,1,0,2,5,
  8,1,3,1,0,2,5,8,1,3,1,4,5,2,6,1,3,1,4,5,2,6,7,13,1,7,3,1,4,5,8,1,7,3,1,4,5,8,1,7,
  3,1,0,2,6,1,7,3,1,0,2,6,2,13]
private theorem hc_15_15 : checkStream 15 300 8 [[2,1],[4,3,0],[6,5,0],[7,4,1],[5,3,1],[4,2],[2],[3]] [[],[2],[4,3,1],[6,5,2],[2],[3],[3],[]] s_15_15 = some [] := by rfl
private lemma n_15_15 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 8 [[2,1],[4,3,0],[6,5,0],[7,4,1],[5,3,1],[4,2],[2],[3]] [[],[2],[4,3,1],[6,5,2],[2],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_15

private def s_15_16 : List Nat := [
  6,2,5,1,6,2,0,1,4,3,7,1,3,1,0,2,6,5,7,8,1,5,2,0,1,3,7,1,5,2,0,1,3,7,8,9,2,9,1,7,
  3,4,6,5,8,1,7,3,4,6,5,8,10,1,7,3,4,6,5,8,1,7,3,4,6,5,8,0,7,9,13,2,13,0,11,8,0,9,10,2,
  13,0,9,10,0,9,10,1,7,3,4,6,5,8,1,7,3,4,6,5,8,9,10,1,7,3,4,6,5,8,1,7,3,4,6,5,8,0,7,9,
  0,7,9,0,4,3,8,0,6,2,1,6,2,0,1,4,3,8,5,2,5,1,2,0,1,4,6,8,1,2,0,1,4,6,8,7,1,3,1,0,
  2,6,8,1,3,1,0,2,6,8,1,3,1,4,6,2,5,11,1,5,7,3,4,6,8,1,5,7,3,4,6,8,0,5,7,11,12,1,7,3,
  1,4,6,8,1,7,3,1,4,6,8,2,12,0,13,11,2,12,1,2,0,1,4,6,8,1,2,0,1,4,6,8,5,7,1,3,1,0,2,6,
  8,1,3,1,0,2,6,8,1,3,1,4,6,2,5,1,3,1,4,6,2,5,7,13,1,7,3,1,4,6,8,1,7,3,1,4,6,8,1,7,
  3,1,0,2,5,1,7,3,1,0,2,5,2,13]
private theorem hc_15_16 : checkStream 15 300 8 [[2,1],[4,3,0],[6,5,0],[7,4,1],[6,3,1],[2],[4,2],[3]] [[],[2],[4,3,1],[6,5,2],[5,2],[4,3],[3],[]] s_15_16 = some [] := by rfl
private lemma n_15_16 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 8 [[2,1],[4,3,0],[6,5,0],[7,4,1],[6,3,1],[2],[4,2],[3]] [[],[2],[4,3,1],[6,5,2],[5,2],[4,3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_16

private def s_15_17 : List Nat := [
  6,1,2,0,1,4,3,7,0,2,5,1,2,5,7,3,1,4,6,7,0,3,4,1,3,4,1,0,2,6,1,3,4,1,0,2,6,11,1,7,
  3,4,1,0,2,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,11,5,2,8,1,4,3,1,0,2,6,1,4,3,
  1,0,2,6,2,12,1,8,4,1,0,2,6,1,8,4,1,0,2,6,1,8,4,1,3,7,11,13,1,11,12,8,5,2,6,1,11,12,8,5,
  2,6,0,11,12,2,12,1,11,13,8,5,2,6,1,11,13,8,5,2,6,1,11,7,3,1,4,8,12,14,1,8,4,1,0,2,6,1,8,4,
  1,0,2,6,1,8,4,1,3,7,11,1,8,4,1,3,7,11,0,2,6,0,2,6,0,7,11,0,7,11,8,1,4,3,1,0,2,6,1,4,
  3,1,0,2,6,2,8,0,12,11,1,4,3,1,0,2,5,2,8,1,4,3,1,0,2,5,1,4,3,1,0,2,5]
private theorem hc_15_17 : checkStream 15 300 9 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[7,2],[2],[5,3],[4]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[4,3],[4,3],[4],[]] s_15_17 = some [] := by rfl
private lemma n_15_17 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 9 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[7,2],[2],[5,3],[4]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[4,3],[4,3],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_17

private def s_15_18 : List Nat := [
  5,1,2,0,1,4,3,7,1,2,6,7,3,1,4,5,7,0,3,4,1,3,4,1,0,2,5,1,3,4,1,0,2,5,11,1,7,3,4,1,
  0,2,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,11,6,2,8,1,4,3,1,0,2,5,1,4,3,1,0,2,
  5,2,12,1,8,4,1,0,2,5,1,8,4,1,0,2,5,1,8,4,1,3,7,11,13,1,11,12,8,6,2,5,1,11,12,8,6,2,5,0,
  11,12,2,12,1,11,13,8,6,2,5,1,11,13,8,6,2,5,1,11,7,3,1,4,8,12,14,1,8,4,1,0,2,5,1,8,4,1,0,2,
  5,1,8,4,1,3,7,11,1,8,4,1,3,7,11,0,2,5,0,2,5,0,7,11,0,7,11,8,1,4,3,1,0,2,5,1,4,3,1,0,
  2,5,2,8,0,12,11,1,4,3,1,0,2,6,2,8,1,4,3,1,0,2,6,1,4,3,1,0,2,6]
private theorem hc_15_18 : checkStream 15 300 9 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[2],[7,2],[6,3],[4]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[7,4,3],[4,3],[5,4],[]] s_15_18 = some [] := by rfl
private lemma n_15_18 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 9 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[2],[7,2],[6,3],[4]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[7,4,3],[4,3],[5,4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_18

private def s_15_19 : List Nat := [
  7,5,2,5,1,6,2,0,1,3,4,1,2,0,1,4,3,7,1,2,0,1,4,3,7,6,1,5,2,0,1,3,4,1,2,0,1,4,3,7,
  1,2,0,1,4,3,7,0,2,5,11,1,5,2,0,1,3,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,0,5,6,11,8,2,8,0,
  9,7,1,4,1,0,2,5,6,1,4,1,0,2,5,11,1,4,1,0,2,5,11,2,8,1,4,1,0,2,5,6,1,4,1,0,2,5,11,1,
  4,1,0,2,5,11,1,4,1,0,2,5,6,1,4,1,0,2,5,11,1,4,1,0,2,5,11,2,5,1,2,0,1,4,3,7,1,2,0,1,
  4,3,7,6,0,2,5,1,2,0,1,4,3,7,1,2,0,1,4,3,7,0,2,5,6,8,1,5,2,0,1,3,7,1,5,2,0,1,3,7,
  1,4,3,1,0,2,5,1,4,3,1,0,2,6,1,4,3,1,0,2,6,9,2,9,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,
  3,1,0,2,6,1,10,7,3,1,4,8,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,9,1,2,0,1,4,
  3,7,1,2,0,1,4,3,7,5,6,2,6,1,2,0,1,4,3,7,1,2,0,1,4,3,7,0,2,5,0,2,5,8,1,6,2,0,1,3,
  7,1,6,2,0,1,3,7,1,4,3,1,0,2,5,1,4,3,1,0,2,5,1,4,3,1,0,2,6,9,2,9,1,7,3,1,0,2,5,1,
  7,3,1,0,2,5,1,7,3,1,0,2,6,1,10,7,3,1,4,8,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,
  6,2,9,1,2,0,1,4,3,7,1,2,0,1,4,3,7,0,2,5,0,2,5,6,8,2,8,0,9,7,1,4,3,1,0,2,5,1,4,3,
  1,0,2,5,1,4,3,1,0,2,6,1,4,3,1,0,2,6,2,8,1,4,3,1,0,2,5,1,4,3,1,0,2,5,1,4,3,1,0,2,
  6,1,4,3,1,0,2,6,1,4,3,1,0,2,5,1,4,3,1,0,2,5,1,4,3,1,0,2,6,1,4,3,1,0,2,6]
private theorem hc_15_19 : checkStream 15 300 10 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[2],[2],[9,3],[4],[7]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[7,4,3],[7,4,3],[8,6,5,4],[7],[]] s_15_19 = some [] := by rfl
private lemma n_15_19 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 10 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[2],[2],[9,3],[4],[7]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[7,4,3],[7,4,3],[8,6,5,4],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_19

private lemma n_15_20 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 9 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[2],[2],[3],[4]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[4,3],[4,3],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [5,6,8]) rfl (
    StepProof.sub (fun hs' => n_15_17 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_18 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 3 4 rfl (
    StepProof.nil (fun _ _ hs' => n_15_19 hcard hdegr hdeg3 hno hs')
    )    )    ))

private lemma n_15_21 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 8 [[2,1],[4,3,0],[6,5,0],[7,4,1],[3,1],[2],[2],[3]] [[],[2],[4,3,1],[6,5,2],[2],[3],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [5,6,7]) rfl (
    StepProof.sub (fun hs' => n_15_15 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_16 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_15_20 hcard hdegr hdeg3 hno hs')
    )    )    ))

private lemma n_15_22 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 7 [[2,1],[4,3,0],[6,5,0],[4,1],[3,1],[2],[2]] [[],[2],[4,3,1],[2],[2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := [5,6]) rfl (
    StepProof.sub (fun hs' => n_15_13 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_14 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_15_21 hcard hdegr hdeg3 hno hs')
    )    ))

private def s_15_23 : List Nat := [
  4,0,1,3,7,2,6,0,2,5,1,2,5,7,3,1,4,7,1,3,1,0,2,6,4,1,5,2,0,1,4,6,8,0,4,6,1,4,1,0,
  2,5,7,8,9,1,6,2,0,1,3,7,1,6,2,0,1,4,8,1,6,2,0,1,4,8,9,10,1,7,5,2,6,4,8,1,7,5,2,6,
  4,8,1,7,3,1,4,6,9,1,7,3,1,4,6,9,1,3,5,2,0,1,4,1,3,1,0,2,6,4,7,5,2,8,1,4,6,2,5,3,
  7,1,4,6,2,5,3,7,8,9,2,9,1,7,3,5,6,4,8,1,7,3,5,6,4,8,10,1,7,3,5,6,4,8,1,7,3,5,6,4,
  8,0,7,9,13,1,9,7,3,1,4,8,1,9,7,3,1,4,8,0,9,10,1,7,3,5,6,4,8,1,7,3,5,6,4,8,9,10,1,7,
  3,5,6,4,8,1,7,3,5,6,4,8,0,7,9,0,7,9,1,3,1,0,2,6,4,0,3,7,0,3,7,11,0,5,2,2,6,1,2,0,
  1,3,5,11,1,4,8,11,5,3,7,1,4,8,11,5,3,7,8,1,4,6,2,5,3,7,1,4,6,2,5,3,7,0,4,6,11,1,5,2,
  0,1,3,7,1,5,2,0,1,3,7,1,5,2,0,1,4,6,1,5,2,0,1,4,8,12,1,6,2,0,1,3,7,1,6,2,0,1,3,7,
  1,6,2,0,1,4,8,1,6,4,1,3,5,11,1,5,2,0,1,3,7,1,5,2,0,1,3,7,11,8,2,8,1,4,6,2,5,3,7,1,
  4,6,2,5,3,7,1,4,1,0,2,5,11,1,4,1,0,2,5,11,14,1,8,6,2,5,3,7,1,8,6,2,5,3,7,1,8,4,1,3,
  5,11,1,8,4,1,3,5,11,1,4,6,2,5,3,7,1,4,6,2,5,3,7,1,4,1,0,2,5,11,1,4,1,0,2,5,11,8]
private theorem hc_15_23 : checkStream 15 300 8 [[2,1],[4,3,0],[6,5,0],[7,5,1],[6,1],[3,2],[4,2],[3]] [[],[2],[4,3,1],[6,4,2],[5,3,2],[4],[3],[]] s_15_23 = some [] := by rfl
private lemma n_15_23 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 8 [[2,1],[4,3,0],[6,5,0],[7,5,1],[6,1],[3,2],[4,2],[3]] [[],[2],[4,3,1],[6,4,2],[5,3,2],[4],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_23

private def s_15_24 : List Nat := [
  6,0,2,5,1,2,5,7,3,1,4,1,2,5,7,3,1,4,6,7,1,3,5,2,0,1,4,1,3,5,2,0,1,4,1,5,3,1,0,2,
  6,1,5,3,1,0,2,6,12,1,7,5,2,0,1,4,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,12,8,2,
  8,1,4,1,3,5,2,6,1,4,1,3,5,2,6,1,4,1,3,5,7,12,1,4,1,3,5,7,12,1,4,1,3,5,2,6,1,4,1,3,
  5,2,6,1,4,1,3,5,7,12,1,4,1,3,5,7,12]
private theorem hc_15_24 : checkStream 15 300 10 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[7,3,2],[2],[5,3],[4],[4]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[4],[4,3],[4],[],[]] s_15_24 = some [] := by rfl
private lemma n_15_24 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 10 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[7,3,2],[2],[5,3],[4],[4]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[4],[4,3],[4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_24

private def s_15_25 : List Nat := [
  5,0,3,7,1,2,6,7,3,1,4,1,2,6,7,3,1,4,7,1,3,5,2,0,1,4,1,3,5,2,0,1,4,0,3,5,11,2,11,1,
  6,2,5,3,1,4,1,6,2,5,3,1,4,1,6,2,0,1,3,5,12,1,11,6,2,0,1,4,1,11,6,2,0,1,4,2,10,1,12,11,
  7,3,1,4,1,12,11,7,3,1,4,12,1,11,6,7,3,5,10,13,1,10,5,2,0,1,4,1,10,5,2,0,1,4,0,10,12,12,13,1,
  12,11,7,3,1,4,1,12,11,7,3,1,4,1,12,11,6,7,3,5,2,13,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,3,1,
  0,2,5,11,6,2,8,1,6,2,5,3,1,4,1,6,2,0,1,3,5,1,6,2,5,3,7,11,1,6,2,5,3,7,11,14,0,8,4,1,
  8,4,1,0,2,5,1,8,4,1,3,7,11,1,8,4,1,3,7,11,2,9,1,6,2,5,3,1,4,1,6,2,0,1,3,5,1,6,2,5,
  3,7,11,1,6,2,5,3,7,11,14,0,9,4,1,9,4,1,0,2,5,1,9,4,1,3,7,11,1,9,4,1,3,7,11,0,2,5,0,7,
  11,0,7,11,14,1,6,2,5,3,1,4,1,6,2,5,3,1,4,1,6,2,0,1,3,5,1,6,2,5,3,7,11,1,6,2,5,3,7,11]
private theorem hc_15_25 : checkStream 15 300 10 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[3,2],[7,2],[6,3],[4],[4]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[7,4],[4,3],[5,4],[],[]] s_15_25 = some [] := by rfl
private lemma n_15_25 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 10 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[3,2],[7,2],[6,3],[4],[4]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[7,4],[4,3],[5,4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_25

private def s_15_26 : List Nat := [
  6,2,8,1,6,2,5,3,1,4,1,6,2,0,1,3,7,1,6,2,0,1,3,7,9,1,4,8,6,5,3,7,1,4,8,6,5,3,7,0,
  4,8,9,12,1,8,6,2,5,3,7,1,8,6,2,5,3,7,2,12,0,13,9,2,12,2,8,1,4,1,0,2,5,6,1,4,9,6,5,3,
  7,1,4,9,6,5,3,7,8,9,1,6,2,0,1,3,7,1,6,2,0,1,3,7,0,4,8,0,4,8,14,1,9,6,2,5,3,7,1,9,
  6,2,5,3,7,2,14,0,12,8,2,14,1,5,2,0,1,3,7,1,5,2,0,1,3,7,12,1,6,2,5,3,1,4,1,6,2,5,3,1,
  4,1,6,2,0,1,3,7,1,6,2,0,1,3,7,12,13,1,12,6,2,0,1,4,1,12,6,2,0,1,4,1,12,6,2,5,3,7,1,12,
  6,2,5,3,7,2,13]
private theorem hc_15_26 : checkStream 15 300 12 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[6,3,2],[5,2],[11,10,3],[4],[4],[7],[7]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[7,4],[7,4,3],[9,8,6,5,4],[7],[7],[],[]] s_15_26 = some [] := by rfl
private lemma n_15_26 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[6,3,2],[5,2],[11,10,3],[4],[4],[7],[7]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[7,4],[7,4,3],[9,8,6,5,4],[7],[7],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_26

private def s_15_27 : List Nat := [
  8,0,5,2,2,6,1,2,0,1,3,5,8,2,6,0,10,7,9,1,4,1,3,5,2,6,1,8,5,2,6,10,7,1,4,1,3,5,2,6,
  10,1,6,2,0,1,3,7,1,7,3,1,0,2,6,1,6,2,0,1,4,9,11,1,7,3,1,0,2,6,1,7,3,1,4,8,9,0,7,10,
  2,6,9,1,8,5,2,6,11,7,1,4,1,3,5,2,6,1,4,1,3,5,2,6,10,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,
  7,3,1,4,8,9,10,6,12,1,6,2,0,1,4,8,1,6,2,0,1,3,7,1,6,2,0,1,3,7,2,12,13,1,6,2,0,1,4,8,
  1,6,2,0,1,3,7,1,6,2,0,1,3,7,0,6,12,12,1,5,2,0,1,3,7,1,5,2,0,1,3,7,12,1,8,4,1,3,5,2,
  0,8,4,2,10,1,12,8,4,1,0,2,1,12,8,5,3,1,4,1,12,8,4,1,3,7,12,0,10,7,1,8,4,1,3,7,10,13,1,10,
  7,3,1,0,2,1,10,7,3,5,8,4,0,10,7,0,10,12,2,11,1,12,8,4,1,0,2,1,12,8,5,3,1,4,1,12,8,4,1,3,
  7,12,1,8,4,1,3,7,11,13,1,11,7,3,1,0,2,1,11,7,3,5,8,4,0,11,7,0,11,12,12,13,1,12,8,4,1,0,2,1,
  12,8,5,3,1,4,1,12,8,4,1,3,7,1,12,8,4,1,3,7,2,13]
private theorem hc_15_27 : checkStream 15 300 12 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[8,3,2],[2],[11,10,3],[5,4],[4],[7],[7]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[6,7,4],[5,7,4,3],[9,8,6,5,4],[7],[7],[],[]] s_15_27 = some [] := by rfl
private lemma n_15_27 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[8,3,2],[2],[11,10,3],[5,4],[4],[7],[7]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[6,7,4],[5,7,4,3],[9,8,6,5,4],[7],[7],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_27

private def s_15_28 : List Nat := [
  9,0,5,2,2,6,1,2,0,1,3,5,9,2,6,0,10,7,8,1,4,1,3,5,2,6,1,9,5,2,6,10,7,1,4,1,3,5,2,6,
  10,1,6,2,0,1,3,7,1,7,3,1,0,2,6,1,6,2,0,1,4,8,11,1,7,3,1,0,2,6,1,7,3,1,4,9,8,0,7,10,
  2,6,8,1,9,5,2,6,11,7,1,4,1,3,5,2,6,1,4,1,3,5,2,6,10,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,
  7,3,1,4,9,8,10,6,12,1,6,2,0,1,4,9,1,6,2,0,1,3,7,1,6,2,0,1,3,7,2,12,13,1,6,2,0,1,4,9,
  1,6,2,0,1,3,7,1,6,2,0,1,3,7,0,6,12,12,1,5,2,0,1,3,7,1,5,2,0,1,3,7,12,1,9,4,1,3,5,2,
  0,9,4,2,10,1,12,9,4,1,0,2,1,12,9,5,3,1,4,1,12,9,4,1,3,7,12,0,10,7,1,9,4,1,3,7,10,13,1,10,
  7,3,1,0,2,1,10,7,3,5,9,4,0,10,7,0,10,12,2,11,1,12,9,4,1,0,2,1,12,9,5,3,1,4,1,12,9,4,1,3,
  7,12,1,9,4,1,3,7,11,13,1,11,7,3,1,0,2,1,11,7,3,5,9,4,0,11,7,0,11,12,12,13,1,12,9,4,1,0,2,1,
  12,9,5,3,1,4,1,12,9,4,1,3,7,1,12,9,4,1,3,7,2,13]
private theorem hc_15_28 : checkStream 15 300 12 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[9,3,2],[2],[11,10,3],[4],[5,4],[7],[7]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[8,6,7,4],[5,7,4,3],[9,8,6,5,4],[5,7],[7],[],[]] s_15_28 = some [] := by rfl
private lemma n_15_28 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[9,3,2],[2],[11,10,3],[4],[5,4],[7],[7]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[8,6,7,4],[5,7,4,3],[9,8,6,5,4],[5,7],[7],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_28

private def s_15_29 : List Nat := [
  12,0,5,2,2,12,0,8,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,13,1,12,5,3,1,0,2,1,12,5,2,0,1,4,1,12,
  5,2,0,1,4,1,12,8,4,1,3,7,1,12,8,4,1,3,7,13,2,12,1,5,2,0,1,3,7,1,5,2,0,1,3,7,13,1,12,5,
  3,1,0,2,1,12,5,2,0,1,4,1,12,5,2,0,1,4,1,12,9,4,1,3,7,1,12,9,4,1,3,7,13,1,5,2,0,1,3,7,
  1,5,2,0,1,3,7,12,13,1,12,5,3,1,0,2,1,12,5,2,0,1,4,1,12,5,2,0,1,4,2,13,0,10,7,2,10,2,14,0,
  13,10,1,12,5,2,0,1,4,1,12,5,2,0,1,4,1,12,5,2,6,10,7,1,13,12,5,3,1,4,1,13,12,5,3,1,4,1,13,14,
  12,5,3,7,0,13,12,2,13,2,11,2,14,0,13,11,1,12,5,2,0,1,4,1,12,5,2,0,1,4,1,12,5,2,6,11,7,1,13,12,
  5,3,1,4,1,13,12,5,3,1,4,1,13,14,12,5,3,7,0,13,12,2,13]
private theorem hc_15_29 : checkStream 15 300 13 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[12,3,2],[2],[11,10,3],[4],[4],[7],[7],[5]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[11,10,9,8,6,7,4],[5,7,4,3],[9,8,6,5,4],[5,7],[5,7],[5],[5],[]] s_15_29 = some [] := by rfl
private lemma n_15_29 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[12,3,2],[2],[11,10,3],[4],[4],[7],[7],[5]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[11,10,9,8,6,7,4],[5,7,4,3],[9,8,6,5,4],[5,7],[5,7],[5],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_29

private lemma n_15_30 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[3,2],[2],[11,10,3],[4],[4],[7],[7]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[7,4],[7,4,3],[9,8,6,5,4],[7],[7],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [6,8,9,10,11]) rfl (
    StepProof.sub (fun hs' => n_15_26 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_27 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_28 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 3 7 rfl (
    StepProof.c4 3 7 rfl (
    StepProof.nil (fun _ _ hs' => n_15_29 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_15_31 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 11 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[3,2],[2],[10,3],[4],[4],[7]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[7,4],[7,4,3],[9,8,6,5,4],[7],[7],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_15_30 hcard hdegr hdeg3 hno hs')
)

private lemma n_15_32 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 10 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[3,2],[2],[3],[4],[4]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[4],[4,3],[4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [5,6,8,9]) rfl (
    StepProof.sub (fun hs' => n_15_24 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_25 hcard hdegr hdeg3 hno hs') (
    StepProof.c8 3 5 2 0 1 4 rfl (
    StepProof.c8 3 5 2 0 1 4 rfl (
    StepProof.nil (fun _ _ hs' => n_15_31 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private lemma n_15_33 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 9 [[2,1],[4,3,0],[6,5,0],[7,5,1],[8,1],[3,2],[2],[3],[4]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[4],[4,3],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_15_32 hcard hdegr hdeg3 hno hs')
)

private lemma n_15_34 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 8 [[2,1],[4,3,0],[6,5,0],[7,5,1],[1],[3,2],[2],[3]] [[],[2],[4,3,1],[6,4,2],[3,2],[],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [5,6,7]) rfl (
    StepProof.c4 1 3 rfl (
    StepProof.sub (fun hs' => n_15_23 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_15_33 hcard hdegr hdeg3 hno hs')
    )    )    ))

private lemma n_15_35 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 7 [[2,1],[4,3,0],[6,5,0],[5,1],[1],[3,2],[2]] [[],[2],[4,3,1],[4,2],[3,2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := [6]) rfl (
    StepProof.c4 5 2 rfl (
    StepProof.nil (fun _ _ hs' => n_15_34 hcard hdegr hdeg3 hno hs')
    ))

private def s_15_36 : List Nat := [
  4,0,1,3,0,1,3,7,1,3,6,2,0,1,4,2,5,1,2,6,7,3,1,4,7,1,3,1,0,2,5,4,1,6,2,0,1,4,5,8,
  0,4,5,1,4,1,0,2,6,7,8,9,1,5,2,0,1,3,7,1,5,2,0,1,4,8,1,5,2,0,1,4,8,9,10,1,7,6,2,5,
  4,8,1,7,6,2,5,4,8,1,7,3,1,4,5,9,1,7,3,1,4,5,9,1,3,1,0,2,5,4,7,6,2,8,1,4,5,2,6,3,
  7,1,4,5,2,6,3,7,8,9,2,9,1,7,3,6,5,4,8,1,7,3,6,5,4,8,10,1,7,3,6,5,4,8,1,7,3,6,5,4,
  8,0,7,9,13,1,9,7,3,1,4,8,1,9,7,3,1,4,8,0,9,10,1,7,3,6,5,4,8,1,7,3,6,5,4,8,9,10,1,7,
  3,6,5,4,8,1,7,3,6,5,4,8,0,7,9,0,7,9,1,3,1,0,2,5,4,0,3,7,0,3,7,11,0,6,2,2,5,1,2,0,
  1,3,6,11,1,4,8,11,6,3,7,1,4,8,11,6,3,7,8,1,4,5,2,6,3,7,1,4,5,2,6,3,7,0,4,5,11,1,6,2,
  0,1,3,7,1,6,2,0,1,3,7,1,6,2,0,1,4,5,1,6,2,0,1,4,8,12,1,5,2,0,1,3,7,1,5,2,0,1,3,7,
  1,5,2,0,1,4,8,1,5,4,1,3,6,11,1,6,2,0,1,3,7,1,6,2,0,1,3,7,11,8,2,8,1,4,5,2,6,3,7,1,
  4,5,2,6,3,7,1,4,1,0,2,6,11,1,4,1,0,2,6,11,14,1,8,5,2,6,3,7,1,8,5,2,6,3,7,1,8,4,1,3,
  6,11,1,8,4,1,3,6,11,1,4,5,2,6,3,7,1,4,5,2,6,3,7,1,4,1,0,2,6,11,1,4,1,0,2,6,11,8]
private theorem hc_15_36 : checkStream 15 300 8 [[2,1],[4,3,0],[6,5,0],[7,6,1],[5,1],[4,2],[3,2],[3]] [[],[2],[4,3,1],[5,4,2],[3,2],[3],[],[]] s_15_36 = some [] := by rfl
private lemma n_15_36 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 8 [[2,1],[4,3,0],[6,5,0],[7,6,1],[5,1],[4,2],[3,2],[3]] [[],[2],[4,3,1],[5,4,2],[3,2],[3],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_36

private def s_15_37 : List Nat := [
  6,0,3,7,0,2,5,1,2,5,7,3,1,4,1,2,5,7,3,1,4,7,1,3,6,2,0,1,4,1,3,6,2,0,1,4,0,3,6,11,
  2,11,1,5,2,6,3,1,4,1,5,2,6,3,1,4,1,5,2,0,1,3,6,12,1,11,5,2,0,1,4,1,11,5,2,0,1,4,2,10,
  1,12,11,7,3,1,4,1,12,11,7,3,1,4,12,1,11,5,7,3,6,10,13,1,10,6,2,0,1,4,1,10,6,2,0,1,4,0,10,12,
  12,13,1,12,11,7,3,1,4,1,12,11,7,3,1,4,1,12,11,5,7,3,6,2,13,1,7,5,2,0,1,4,1,7,5,2,0,1,4,1,
  7,3,1,0,2,6,11,5,2,8,1,5,2,6,3,1,4,1,5,2,0,1,3,6,1,5,2,6,3,7,11,1,5,2,6,3,7,11,14,0,
  8,4,1,8,4,1,0,2,6,1,8,4,1,3,7,11,1,8,4,1,3,7,11,2,9,1,5,2,6,3,1,4,1,5,2,0,1,3,6,1,
  5,2,6,3,7,11,1,5,2,6,3,7,11,14,0,9,4,1,9,4,1,0,2,6,1,9,4,1,3,7,11,1,9,4,1,3,7,11,0,2,
  6,0,7,11,0,7,11,14,1,5,2,6,3,1,4,1,5,2,6,3,1,4,1,5,2,0,1,3,6,1,5,2,6,3,7,11,1,5,2,6,
  3,7,11]
private theorem hc_15_37 : checkStream 15 300 10 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[7,2],[3,2],[5,3],[4],[4]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[4,3],[4],[4],[],[]] s_15_37 = some [] := by rfl
private lemma n_15_37 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 10 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[7,2],[3,2],[5,3],[4],[4]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[4,3],[4],[4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_37

private def s_15_38 : List Nat := [
  5,1,2,6,7,3,1,4,1,2,6,7,3,1,4,5,7,1,3,6,2,0,1,4,1,3,6,2,0,1,4,1,6,3,1,0,2,5,1,6,
  3,1,0,2,5,12,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,12,8,2,8,1,4,
  1,3,6,2,5,1,4,1,3,6,2,5,1,4,1,3,6,7,12,1,4,1,3,6,7,12,1,4,1,3,6,2,5,1,4,1,3,6,2,5,
  1,4,1,3,6,7,12,1,4,1,3,6,7,12]
private theorem hc_15_38 : checkStream 15 300 10 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[7,3,2],[6,3],[4],[4]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[7,4,3],[4],[5,4],[],[]] s_15_38 = some [] := by rfl
private lemma n_15_38 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 10 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[7,3,2],[6,3],[4],[4]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[7,4,3],[4],[5,4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_38

private def s_15_39 : List Nat := [
  5,2,8,1,5,2,6,3,1,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,9,1,4,8,5,6,3,7,1,4,8,5,6,3,7,0,
  4,8,9,12,1,8,5,2,6,3,7,1,8,5,2,6,3,7,2,12,0,13,9,2,12,2,8,1,4,1,0,2,6,5,1,4,9,5,6,3,
  7,1,4,9,5,6,3,7,8,9,1,5,2,0,1,3,7,1,5,2,0,1,3,7,0,4,8,0,4,8,14,1,9,5,2,6,3,7,1,9,
  5,2,6,3,7,2,14,0,12,8,2,14,1,6,2,0,1,3,7,1,6,2,0,1,3,7,12,1,5,2,6,3,1,4,1,5,2,6,3,1,
  4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,12,13,1,12,5,2,0,1,4,1,12,5,2,0,1,4,1,12,5,2,6,3,7,1,12,
  5,2,6,3,7,2,13]
private theorem hc_15_39 : checkStream 15 300 12 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[6,2],[5,3,2],[11,10,3],[4],[4],[7],[7]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[7,4,3],[7,4],[9,8,6,5,4],[7],[7],[],[]] s_15_39 = some [] := by rfl
private lemma n_15_39 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[6,2],[5,3,2],[11,10,3],[4],[4],[7],[7]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[7,4,3],[7,4],[9,8,6,5,4],[7],[7],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_39

private def s_15_40 : List Nat := [
  8,0,6,2,2,5,1,2,0,1,3,6,8,2,5,0,10,7,9,1,4,1,3,6,2,5,1,8,6,2,5,10,7,1,4,1,3,6,2,5,
  10,1,5,2,0,1,3,7,1,7,3,1,0,2,5,1,5,2,0,1,4,9,11,1,7,3,1,0,2,5,1,7,3,1,4,8,9,0,7,10,
  2,5,9,1,8,6,2,5,11,7,1,4,1,3,6,2,5,1,4,1,3,6,2,5,10,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,
  7,3,1,4,8,9,10,5,12,1,5,2,0,1,4,8,1,5,2,0,1,3,7,1,5,2,0,1,3,7,2,12,13,1,5,2,0,1,4,8,
  1,5,2,0,1,3,7,1,5,2,0,1,3,7,0,5,12,12,1,6,2,0,1,3,7,1,6,2,0,1,3,7,12,1,8,4,1,3,6,2,
  0,8,4,2,10,1,12,8,4,1,0,2,1,12,8,6,3,1,4,1,12,8,4,1,3,7,12,0,10,7,1,8,4,1,3,7,10,13,1,10,
  7,3,1,0,2,1,10,7,3,6,8,4,0,10,7,0,10,12,2,11,1,12,8,4,1,0,2,1,12,8,6,3,1,4,1,12,8,4,1,3,
  7,12,1,8,4,1,3,7,11,13,1,11,7,3,1,0,2,1,11,7,3,6,8,4,0,11,7,0,11,12,12,13,1,12,8,4,1,0,2,1,
  12,8,6,3,1,4,1,12,8,4,1,3,7,1,12,8,4,1,3,7,2,13]
private theorem hc_15_40 : checkStream 15 300 12 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[8,3,2],[11,10,3],[6,4],[4],[7],[7]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[6,7,4,3],[5,7,4],[9,8,6,5,4],[7],[7],[],[]] s_15_40 = some [] := by rfl
private lemma n_15_40 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[8,3,2],[11,10,3],[6,4],[4],[7],[7]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[6,7,4,3],[5,7,4],[9,8,6,5,4],[7],[7],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_40

private def s_15_41 : List Nat := [
  9,0,6,2,2,5,1,2,0,1,3,6,9,2,5,0,10,7,8,1,4,1,3,6,2,5,1,9,6,2,5,10,7,1,4,1,3,6,2,5,
  10,1,5,2,0,1,3,7,1,7,3,1,0,2,5,1,5,2,0,1,4,8,11,1,7,3,1,0,2,5,1,7,3,1,4,9,8,0,7,10,
  2,5,8,1,9,6,2,5,11,7,1,4,1,3,6,2,5,1,4,1,3,6,2,5,10,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,
  7,3,1,4,9,8,10,5,12,1,5,2,0,1,4,9,1,5,2,0,1,3,7,1,5,2,0,1,3,7,2,12,13,1,5,2,0,1,4,9,
  1,5,2,0,1,3,7,1,5,2,0,1,3,7,0,5,12,12,1,6,2,0,1,3,7,1,6,2,0,1,3,7,12,1,9,4,1,3,6,2,
  0,9,4,2,10,1,12,9,4,1,0,2,1,12,9,6,3,1,4,1,12,9,4,1,3,7,12,0,10,7,1,9,4,1,3,7,10,13,1,10,
  7,3,1,0,2,1,10,7,3,6,9,4,0,10,7,0,10,12,2,11,1,12,9,4,1,0,2,1,12,9,6,3,1,4,1,12,9,4,1,3,
  7,12,1,9,4,1,3,7,11,13,1,11,7,3,1,0,2,1,11,7,3,6,9,4,0,11,7,0,11,12,12,13,1,12,9,4,1,0,2,1,
  12,9,6,3,1,4,1,12,9,4,1,3,7,1,12,9,4,1,3,7,2,13]
private theorem hc_15_41 : checkStream 15 300 12 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[9,3,2],[11,10,3],[4],[6,4],[7],[7]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[6,7,4,3],[8,5,7,4],[9,8,6,5,4],[6,7],[7],[],[]] s_15_41 = some [] := by rfl
private lemma n_15_41 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[9,3,2],[11,10,3],[4],[6,4],[7],[7]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[6,7,4,3],[8,5,7,4],[9,8,6,5,4],[6,7],[7],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_41

private def s_15_42 : List Nat := [
  12,0,6,2,2,12,0,8,4,1,6,2,0,1,3,7,1,6,2,0,1,3,7,13,1,12,6,3,1,0,2,1,12,6,2,0,1,4,1,12,
  6,2,0,1,4,1,12,8,4,1,3,7,1,12,8,4,1,3,7,13,2,12,1,6,2,0,1,3,7,1,6,2,0,1,3,7,13,1,12,6,
  3,1,0,2,1,12,6,2,0,1,4,1,12,6,2,0,1,4,1,12,9,4,1,3,7,1,12,9,4,1,3,7,13,1,6,2,0,1,3,7,
  1,6,2,0,1,3,7,12,13,1,12,6,3,1,0,2,1,12,6,2,0,1,4,1,12,6,2,0,1,4,2,13,0,10,7,2,10,2,14,0,
  13,10,1,12,6,2,0,1,4,1,12,6,2,0,1,4,1,12,6,2,5,10,7,1,13,12,6,3,1,4,1,13,12,6,3,1,4,1,13,14,
  12,6,3,7,0,13,12,2,13,2,11,2,14,0,13,11,1,12,6,2,0,1,4,1,12,6,2,0,1,4,1,12,6,2,5,11,7,1,13,12,
  6,3,1,4,1,13,12,6,3,1,4,1,13,14,12,6,3,7,0,13,12,2,13]
private theorem hc_15_42 : checkStream 15 300 13 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[12,3,2],[11,10,3],[4],[4],[7],[7],[6]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[6,7,4,3],[11,10,9,8,5,7,4],[9,8,6,5,4],[6,7],[6,7],[6],[6],[]] s_15_42 = some [] := by rfl
private lemma n_15_42 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[12,3,2],[11,10,3],[4],[4],[7],[7],[6]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[6,7,4,3],[11,10,9,8,5,7,4],[9,8,6,5,4],[6,7],[6,7],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_42

private lemma n_15_43 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[3,2],[11,10,3],[4],[4],[7],[7]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[7,4,3],[7,4],[9,8,6,5,4],[7],[7],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [5,8,9,10,11]) rfl (
    StepProof.sub (fun hs' => n_15_39 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_40 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_41 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 3 7 rfl (
    StepProof.c4 3 7 rfl (
    StepProof.nil (fun _ _ hs' => n_15_42 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_15_44 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 11 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[3,2],[10,3],[4],[4],[7]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[7,4,3],[7,4],[9,8,6,5,4],[7],[7],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_15_43 hcard hdegr hdeg3 hno hs')
)

private lemma n_15_45 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 10 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[3,2],[3],[4],[4]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[4,3],[4],[4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [5,6,8,9]) rfl (
    StepProof.sub (fun hs' => n_15_37 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_38 hcard hdegr hdeg3 hno hs') (
    StepProof.c8 3 6 2 0 1 4 rfl (
    StepProof.c8 3 6 2 0 1 4 rfl (
    StepProof.nil (fun _ _ hs' => n_15_44 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private lemma n_15_46 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 9 [[2,1],[4,3,0],[6,5,0],[7,6,1],[8,1],[2],[3,2],[3],[4]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[4,3],[4],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_15_45 hcard hdegr hdeg3 hno hs')
)

private lemma n_15_47 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 8 [[2,1],[4,3,0],[6,5,0],[7,6,1],[1],[2],[3,2],[3]] [[],[2],[4,3,1],[5,4,2],[3,2],[3],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [5,6,7]) rfl (
    StepProof.sub (fun hs' => n_15_36 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 1 3 rfl (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_15_46 hcard hdegr hdeg3 hno hs')
    )    )    ))

private lemma n_15_48 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 7 [[2,1],[4,3,0],[6,5,0],[6,1],[1],[2],[3,2]] [[],[2],[4,3,1],[5,4,2],[3,2],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_15_47 hcard hdegr hdeg3 hno hs')
)

private def s_15_49 : List Nat := [
  6,1,2,5,9,4,1,3,1,2,5,9,4,1,3,0,2,5,6,9,1,4,5,2,0,1,3,1,4,5,2,0,1,3,1,5,4,1,0,2,
  6,1,5,4,1,0,2,6,12,1,9,5,2,0,1,3,1,9,5,2,0,1,3,1,9,4,1,0,2,6,1,9,4,1,0,2,6,12,7,2,
  7,1,3,1,4,5,2,6,1,3,1,4,5,2,6,1,3,1,4,5,9,12,1,3,1,4,5,9,12,1,3,1,4,5,2,6,1,3,1,4,
  5,2,6,1,3,1,4,5,9,12,1,3,1,4,5,9,12]
private theorem hc_15_49 : checkStream 15 300 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[9,4,2],[2],[3],[3],[5,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[3],[4,3],[4],[4],[]] s_15_49 = some [] := by rfl
private lemma n_15_49 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[9,4,2],[2],[3],[3],[5,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[3],[4,3],[4],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_49

private def s_15_50 : List Nat := [
  5,0,4,9,1,2,6,9,4,1,3,1,2,6,9,4,1,3,9,1,4,5,2,0,1,3,1,4,5,2,0,1,3,0,4,5,11,2,11,1,
  6,2,5,4,1,3,1,6,2,5,4,1,3,1,6,2,0,1,4,5,12,1,11,6,2,0,1,3,1,11,6,2,0,1,3,2,10,1,12,11,
  9,4,1,3,1,12,11,9,4,1,3,12,1,11,6,9,4,5,10,13,1,10,5,2,0,1,3,1,10,5,2,0,1,3,0,10,12,12,13,1,
  12,11,9,4,1,3,1,12,11,9,4,1,3,1,12,11,6,9,4,5,2,13,1,9,6,2,0,1,3,1,9,6,2,0,1,3,1,9,4,1,
  0,2,5,11,6,2,7,1,6,2,5,4,1,3,1,6,2,0,1,4,5,1,6,2,5,4,9,11,1,6,2,5,4,9,11,14,0,7,3,1,
  7,3,1,0,2,5,1,7,3,1,4,9,11,1,7,3,1,4,9,11,2,8,1,6,2,5,4,1,3,1,6,2,0,1,4,5,1,6,2,5,
  4,9,11,1,6,2,5,4,9,11,14,0,8,3,1,8,3,1,0,2,5,1,8,3,1,4,9,11,1,8,3,1,4,9,11,0,2,5,0,9,
  11,0,9,11,14,1,6,2,5,4,1,3,1,6,2,5,4,1,3,1,6,2,0,1,4,5,1,6,2,5,4,9,11,1,6,2,5,4,9,11]
private theorem hc_15_50 : checkStream 15 300 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[4,2],[9,2],[3],[3],[6,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[9,3],[4,3],[4],[4],[5]] s_15_50 = some [] := by rfl
private lemma n_15_50 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[4,2],[9,2],[3],[3],[6,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[9,3],[4,3],[4],[4],[5]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_50

private def s_15_51 : List Nat := [
  6,2,7,1,6,2,5,4,1,3,1,6,2,0,1,4,9,1,6,2,0,1,4,9,8,1,3,7,6,5,4,9,1,3,7,6,5,4,9,0,
  3,7,8,12,1,7,6,2,5,4,9,1,7,6,2,5,4,9,2,12,0,13,8,2,12,2,7,1,3,1,0,2,5,6,1,3,8,6,5,4,
  9,1,3,8,6,5,4,9,7,8,1,6,2,0,1,4,9,1,6,2,0,1,4,9,0,3,7,0,3,7,14,1,8,6,2,5,4,9,1,8,
  6,2,5,4,9,2,14,0,12,7,2,14,1,5,2,0,1,4,9,1,5,2,0,1,4,9,12,1,6,2,5,4,1,3,1,6,2,5,4,1,
  3,1,6,2,0,1,4,9,1,6,2,0,1,4,9,12,13,1,12,6,2,0,1,3,1,12,6,2,0,1,3,1,12,6,2,5,4,9,1,12,
  6,2,5,4,9,2,13]
private theorem hc_15_51 : checkStream 15 300 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[6,4,2],[5,2],[3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[9,3],[9,4,3],[9,4],[9,4],[8,7,6,5],[],[]] s_15_51 = some [] := by rfl
private lemma n_15_51 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[6,4,2],[5,2],[3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[9,3],[9,4,3],[9,4],[9,4],[8,7,6,5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_51

private def s_15_52 : List Nat := [
  7,0,5,2,2,6,1,2,0,1,4,5,7,2,6,0,10,9,8,1,3,1,4,5,2,6,1,7,5,2,6,10,9,1,3,1,4,5,2,6,
  10,1,6,2,0,1,4,9,1,9,4,1,0,2,6,1,6,2,0,1,3,8,11,1,9,4,1,0,2,6,1,9,4,1,3,7,8,0,9,10,
  2,6,8,1,7,5,2,6,11,9,1,3,1,4,5,2,6,1,3,1,4,5,2,6,10,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,
  9,4,1,3,7,8,10,6,12,1,6,2,0,1,3,7,1,6,2,0,1,4,9,1,6,2,0,1,4,9,2,12,13,1,6,2,0,1,3,7,
  1,6,2,0,1,4,9,1,6,2,0,1,4,9,0,6,12,12,1,5,2,0,1,4,9,1,5,2,0,1,4,9,12,1,7,3,1,4,5,2,
  0,7,3,2,10,1,12,7,3,1,0,2,1,12,7,5,4,1,3,1,12,7,3,1,4,9,12,0,10,9,1,7,3,1,4,9,10,13,1,10,
  9,4,1,0,2,1,10,9,4,5,7,3,0,10,9,0,10,12,2,11,1,12,7,3,1,0,2,1,12,7,5,4,1,3,1,12,7,3,1,4,
  9,12,1,7,3,1,4,9,11,13,1,11,9,4,1,0,2,1,11,9,4,5,7,3,0,11,9,0,11,12,12,13,1,12,7,3,1,0,2,1,
  12,7,5,4,1,3,1,12,7,3,1,4,9,1,12,7,3,1,4,9,2,13]
private theorem hc_15_52 : checkStream 15 300 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[7,4,2],[2],[5,3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[6,9,3],[5,9,4,3],[9,4],[9,4],[8,7,6,5],[],[]] s_15_52 = some [] := by rfl
private lemma n_15_52 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[7,4,2],[2],[5,3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[6,9,3],[5,9,4,3],[9,4],[9,4],[8,7,6,5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_52

private def s_15_53 : List Nat := [
  8,0,5,2,2,6,1,2,0,1,4,5,8,2,6,0,10,9,7,1,3,1,4,5,2,6,1,8,5,2,6,10,9,1,3,1,4,5,2,6,
  10,1,6,2,0,1,4,9,1,9,4,1,0,2,6,1,6,2,0,1,3,7,11,1,9,4,1,0,2,6,1,9,4,1,3,8,7,0,9,10,
  2,6,7,1,8,5,2,6,11,9,1,3,1,4,5,2,6,1,3,1,4,5,2,6,10,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,
  9,4,1,3,8,7,10,6,12,1,6,2,0,1,3,8,1,6,2,0,1,4,9,1,6,2,0,1,4,9,2,12,13,1,6,2,0,1,3,8,
  1,6,2,0,1,4,9,1,6,2,0,1,4,9,0,6,12,12,1,5,2,0,1,4,9,1,5,2,0,1,4,9,12,1,8,3,1,4,5,2,
  0,8,3,2,10,1,12,8,3,1,0,2,1,12,8,5,4,1,3,1,12,8,3,1,4,9,12,0,10,9,1,8,3,1,4,9,10,13,1,10,
  9,4,1,0,2,1,10,9,4,5,8,3,0,10,9,0,10,12,2,11,1,12,8,3,1,0,2,1,12,8,5,4,1,3,1,12,8,3,1,4,
  9,12,1,8,3,1,4,9,11,13,1,11,9,4,1,0,2,1,11,9,4,5,8,3,0,11,9,0,11,12,12,13,1,12,8,3,1,0,2,1,
  12,8,5,4,1,3,1,12,8,3,1,4,9,1,12,8,3,1,4,9,2,13]
private theorem hc_15_53 : checkStream 15 300 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[8,4,2],[2],[3],[5,3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[7,6,9,3],[5,9,4,3],[5,9,4],[9,4],[8,7,6,5],[],[]] s_15_53 = some [] := by rfl
private lemma n_15_53 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[8,4,2],[2],[3],[5,3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[7,6,9,3],[5,9,4,3],[5,9,4],[9,4],[8,7,6,5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_53

private def s_15_54 : List Nat := [
  12,0,5,2,2,12,0,7,3,1,5,2,0,1,4,9,1,5,2,0,1,4,9,13,1,12,5,4,1,0,2,1,12,5,2,0,1,3,1,12,
  5,2,0,1,3,1,12,7,3,1,4,9,1,12,7,3,1,4,9,13,2,12,1,5,2,0,1,4,9,1,5,2,0,1,4,9,13,1,12,5,
  4,1,0,2,1,12,5,2,0,1,3,1,12,5,2,0,1,3,1,12,8,3,1,4,9,1,12,8,3,1,4,9,13,1,5,2,0,1,4,9,
  1,5,2,0,1,4,9,12,13,1,12,5,4,1,0,2,1,12,5,2,0,1,3,1,12,5,2,0,1,3,2,13,0,10,9,2,10,2,14,0,
  13,10,1,12,5,2,0,1,3,1,12,5,2,0,1,3,1,12,5,2,6,10,9,1,13,12,5,4,1,3,1,13,12,5,4,1,3,1,13,14,
  12,5,4,9,0,13,12,2,13,2,11,2,14,0,13,11,1,12,5,2,0,1,3,1,12,5,2,0,1,3,1,12,5,2,6,11,9,1,13,12,
  5,4,1,3,1,13,12,5,4,1,3,1,13,14,12,5,4,9,0,13,12,2,13]
private theorem hc_15_54 : checkStream 15 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[12,4,2],[2],[3],[3],[11,10,4],[9],[9],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[11,10,8,7,6,9,3],[5,9,4,3],[5,9,4],[5,9,4],[8,7,6,5],[5],[5],[]] s_15_54 = some [] := by rfl
private lemma n_15_54 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[12,4,2],[2],[3],[3],[11,10,4],[9],[9],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[11,10,8,7,6,9,3],[5,9,4,3],[5,9,4],[5,9,4],[8,7,6,5],[5],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_54

private lemma n_15_55 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[4,2],[2],[3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[9,3],[9,4,3],[9,4],[9,4],[8,7,6,5],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [6,7,8,10,11]) rfl (
    StepProof.sub (fun hs' => n_15_51 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_52 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_53 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 4 9 rfl (
    StepProof.c4 4 9 rfl (
    StepProof.nil (fun _ _ hs' => n_15_54 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_15_56 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[4,2],[2],[3],[3],[10,4],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[9,3],[9,4,3],[9,4],[9,4],[8,7,6,5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 9) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_15_55 hcard hdegr hdeg3 hno hs')
)

private lemma n_15_57 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[4,2],[2],[3],[3],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[3],[4,3],[4],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 9) (by omega) (by decide) (cs := [5,6,7,8]) rfl (
    StepProof.sub (fun hs' => n_15_49 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_50 hcard hdegr hdeg3 hno hs') (
    StepProof.c8 4 5 2 0 1 3 rfl (
    StepProof.c8 4 5 2 0 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_15_56 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private lemma n_15_58 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 9 [[2,1],[4,3,0],[6,5,0],[8,7,1],[5,1],[4,2],[2],[3],[3]] [[],[2],[4,3,1],[6,5,4,2],[3,2],[3],[3],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [6,7,8]) rfl (
    StepProof.c4 5 2 rfl (
    StepProof.c4 1 3 rfl (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_15_57 hcard hdegr hdeg3 hno hs')
    )    )    ))

private def s_15_59 : List Nat := [
  6,0,4,9,1,2,5,9,4,1,3,1,2,5,9,4,1,3,0,2,5,9,1,4,6,2,0,1,3,1,4,6,2,0,1,3,0,4,6,11,
  2,11,1,5,2,6,4,1,3,1,5,2,6,4,1,3,1,5,2,0,1,4,6,12,1,11,5,2,0,1,3,1,11,5,2,0,1,3,2,10,
  1,12,11,9,4,1,3,1,12,11,9,4,1,3,12,1,11,5,9,4,6,10,13,1,10,6,2,0,1,3,1,10,6,2,0,1,3,0,10,12,
  12,13,1,12,11,9,4,1,3,1,12,11,9,4,1,3,1,12,11,5,9,4,6,2,13,1,9,5,2,0,1,3,1,9,5,2,0,1,3,1,
  9,4,1,0,2,6,11,5,2,7,1,5,2,6,4,1,3,1,5,2,0,1,4,6,1,5,2,6,4,9,11,1,5,2,6,4,9,11,14,0,
  7,3,1,7,3,1,0,2,6,1,7,3,1,4,9,11,1,7,3,1,4,9,11,2,8,1,5,2,6,4,1,3,1,5,2,0,1,4,6,1,
  5,2,6,4,9,11,1,5,2,6,4,9,11,14,0,8,3,1,8,3,1,0,2,6,1,8,3,1,4,9,11,1,8,3,1,4,9,11,0,2,
  6,0,9,11,0,9,11,14,1,5,2,6,4,1,3,1,5,2,6,4,1,3,1,5,2,0,1,4,6,1,5,2,6,4,9,11,1,5,2,6,
  4,9,11]
private theorem hc_15_59 : checkStream 15 300 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[9,2],[4,2],[3],[3],[5,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[4,3],[3],[4],[4],[]] s_15_59 = some [] := by rfl
private lemma n_15_59 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[9,2],[4,2],[3],[3],[5,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[4,3],[3],[4],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_59

private def s_15_60 : List Nat := [
  5,1,2,6,9,4,1,3,1,2,6,9,4,1,3,5,9,1,4,6,2,0,1,3,1,4,6,2,0,1,3,1,6,4,1,0,2,5,1,6,
  4,1,0,2,5,12,1,9,6,2,0,1,3,1,9,6,2,0,1,3,1,9,4,1,0,2,5,1,9,4,1,0,2,5,12,7,2,7,1,3,
  1,4,6,2,5,1,3,1,4,6,2,5,1,3,1,4,6,9,12,1,3,1,4,6,9,12,1,3,1,4,6,2,5,1,3,1,4,6,2,5,
  1,3,1,4,6,9,12,1,3,1,4,6,9,12]
private theorem hc_15_60 : checkStream 15 300 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[9,4,2],[3],[3],[6,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[9,4,3],[3],[4],[4],[5]] s_15_60 = some [] := by rfl
private lemma n_15_60 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[9,4,2],[3],[3],[6,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[9,4,3],[3],[4],[4],[5]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_60

private def s_15_61 : List Nat := [
  5,2,7,1,5,2,6,4,1,3,1,5,2,0,1,4,9,1,5,2,0,1,4,9,8,1,3,7,5,6,4,9,1,3,7,5,6,4,9,0,
  3,7,8,12,1,7,5,2,6,4,9,1,7,5,2,6,4,9,2,12,0,13,8,2,12,2,7,1,3,1,0,2,6,5,1,3,8,5,6,4,
  9,1,3,8,5,6,4,9,7,8,1,5,2,0,1,4,9,1,5,2,0,1,4,9,0,3,7,0,3,7,14,1,8,5,2,6,4,9,1,8,
  5,2,6,4,9,2,14,0,12,7,2,14,1,6,2,0,1,4,9,1,6,2,0,1,4,9,12,1,5,2,6,4,1,3,1,5,2,6,4,1,
  3,1,5,2,0,1,4,9,1,5,2,0,1,4,9,12,13,1,12,5,2,0,1,3,1,12,5,2,0,1,3,1,12,5,2,6,4,9,1,12,
  5,2,6,4,9,2,13]
private theorem hc_15_61 : checkStream 15 300 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[6,2],[5,4,2],[3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[9,4,3],[9,3],[9,4],[9,4],[8,7,6,5],[],[]] s_15_61 = some [] := by rfl
private lemma n_15_61 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[6,2],[5,4,2],[3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[9,4,3],[9,3],[9,4],[9,4],[8,7,6,5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_61

private def s_15_62 : List Nat := [
  7,0,6,2,2,5,1,2,0,1,4,6,7,2,5,0,10,9,8,1,3,1,4,6,2,5,1,7,6,2,5,10,9,1,3,1,4,6,2,5,
  10,1,5,2,0,1,4,9,1,9,4,1,0,2,5,1,5,2,0,1,3,8,11,1,9,4,1,0,2,5,1,9,4,1,3,7,8,0,9,10,
  2,5,8,1,7,6,2,5,11,9,1,3,1,4,6,2,5,1,3,1,4,6,2,5,10,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,
  9,4,1,3,7,8,10,5,12,1,5,2,0,1,3,7,1,5,2,0,1,4,9,1,5,2,0,1,4,9,2,12,13,1,5,2,0,1,3,7,
  1,5,2,0,1,4,9,1,5,2,0,1,4,9,0,5,12,12,1,6,2,0,1,4,9,1,6,2,0,1,4,9,12,1,7,3,1,4,6,2,
  0,7,3,2,10,1,12,7,3,1,0,2,1,12,7,6,4,1,3,1,12,7,3,1,4,9,12,0,10,9,1,7,3,1,4,9,10,13,1,10,
  9,4,1,0,2,1,10,9,4,6,7,3,0,10,9,0,10,12,2,11,1,12,7,3,1,0,2,1,12,7,6,4,1,3,1,12,7,3,1,4,
  9,12,1,7,3,1,4,9,11,13,1,11,9,4,1,0,2,1,11,9,4,6,7,3,0,11,9,0,11,12,12,13,1,12,7,3,1,0,2,1,
  12,7,6,4,1,3,1,12,7,3,1,4,9,1,12,7,3,1,4,9,2,13]
private theorem hc_15_62 : checkStream 15 300 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[7,4,2],[6,3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[6,9,4,3],[5,9,3],[9,4],[9,4],[8,7,6,5],[],[]] s_15_62 = some [] := by rfl
private lemma n_15_62 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[7,4,2],[6,3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[6,9,4,3],[5,9,3],[9,4],[9,4],[8,7,6,5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_62

private def s_15_63 : List Nat := [
  8,0,6,2,2,5,1,2,0,1,4,6,8,2,5,0,10,9,7,1,3,1,4,6,2,5,1,8,6,2,5,10,9,1,3,1,4,6,2,5,
  10,1,5,2,0,1,4,9,1,9,4,1,0,2,5,1,5,2,0,1,3,7,11,1,9,4,1,0,2,5,1,9,4,1,3,8,7,0,9,10,
  2,5,7,1,8,6,2,5,11,9,1,3,1,4,6,2,5,1,3,1,4,6,2,5,10,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,
  9,4,1,3,8,7,10,5,12,1,5,2,0,1,3,8,1,5,2,0,1,4,9,1,5,2,0,1,4,9,2,12,13,1,5,2,0,1,3,8,
  1,5,2,0,1,4,9,1,5,2,0,1,4,9,0,5,12,12,1,6,2,0,1,4,9,1,6,2,0,1,4,9,12,1,8,3,1,4,6,2,
  0,8,3,2,10,1,12,8,3,1,0,2,1,12,8,6,4,1,3,1,12,8,3,1,4,9,12,0,10,9,1,8,3,1,4,9,10,13,1,10,
  9,4,1,0,2,1,10,9,4,6,8,3,0,10,9,0,10,12,2,11,1,12,8,3,1,0,2,1,12,8,6,4,1,3,1,12,8,3,1,4,
  9,12,1,8,3,1,4,9,11,13,1,11,9,4,1,0,2,1,11,9,4,6,8,3,0,11,9,0,11,12,12,13,1,12,8,3,1,0,2,1,
  12,8,6,4,1,3,1,12,8,3,1,4,9,1,12,8,3,1,4,9,2,13]
private theorem hc_15_63 : checkStream 15 300 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[8,4,2],[3],[6,3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[6,9,4,3],[7,5,9,3],[6,9,4],[9,4],[8,7,6,5],[],[]] s_15_63 = some [] := by rfl
private lemma n_15_63 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[8,4,2],[3],[6,3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[6,9,4,3],[7,5,9,3],[6,9,4],[9,4],[8,7,6,5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_63

private def s_15_64 : List Nat := [
  12,0,6,2,2,12,0,7,3,1,6,2,0,1,4,9,1,6,2,0,1,4,9,13,1,12,6,4,1,0,2,1,12,6,2,0,1,3,1,12,
  6,2,0,1,3,1,12,7,3,1,4,9,1,12,7,3,1,4,9,13,2,12,1,6,2,0,1,4,9,1,6,2,0,1,4,9,13,1,12,6,
  4,1,0,2,1,12,6,2,0,1,3,1,12,6,2,0,1,3,1,12,8,3,1,4,9,1,12,8,3,1,4,9,13,1,6,2,0,1,4,9,
  1,6,2,0,1,4,9,12,13,1,12,6,4,1,0,2,1,12,6,2,0,1,3,1,12,6,2,0,1,3,2,13,0,10,9,2,10,2,14,0,
  13,10,1,12,6,2,0,1,3,1,12,6,2,0,1,3,1,12,6,2,5,10,9,1,13,12,6,4,1,3,1,13,12,6,4,1,3,1,13,14,
  12,6,4,9,0,13,12,2,13,2,11,2,14,0,13,11,1,12,6,2,0,1,3,1,12,6,2,0,1,3,1,12,6,2,5,11,9,1,13,12,
  6,4,1,3,1,13,12,6,4,1,3,1,13,14,12,6,4,9,0,13,12,2,13]
private theorem hc_15_64 : checkStream 15 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[12,4,2],[3],[3],[11,10,4],[9],[9],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[6,9,4,3],[11,10,8,7,5,9,3],[6,9,4],[6,9,4],[8,7,6,5],[6],[6],[]] s_15_64 = some [] := by rfl
private lemma n_15_64 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[12,4,2],[3],[3],[11,10,4],[9],[9],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[6,9,4,3],[11,10,8,7,5,9,3],[6,9,4],[6,9,4],[8,7,6,5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_64

private lemma n_15_65 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[4,2],[3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[9,4,3],[9,3],[9,4],[9,4],[8,7,6,5],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [5,7,8,10,11]) rfl (
    StepProof.sub (fun hs' => n_15_61 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_62 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_63 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 4 9 rfl (
    StepProof.c4 4 9 rfl (
    StepProof.nil (fun _ _ hs' => n_15_64 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_15_66 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[4,2],[3],[3],[10,4],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[9,4,3],[9,3],[9,4],[9,4],[8,7,6,5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 9) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_15_65 hcard hdegr hdeg3 hno hs')
)

private lemma n_15_67 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[4,2],[3],[3],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[4,3],[3],[4],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 9) (by omega) (by decide) (cs := [5,6,7,8]) rfl (
    StepProof.sub (fun hs' => n_15_59 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_60 hcard hdegr hdeg3 hno hs') (
    StepProof.c8 4 6 2 0 1 3 rfl (
    StepProof.c8 4 6 2 0 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_15_66 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private lemma n_15_68 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 9 [[2,1],[4,3,0],[6,5,0],[8,7,1],[6,1],[2],[4,2],[3],[3]] [[],[2],[4,3,1],[6,5,4,2],[5,3,2],[4,3],[3],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [7,8]) rfl (
    StepProof.c4 1 3 rfl (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_15_67 hcard hdegr hdeg3 hno hs')
    )    ))

private def s_15_69 : List Nat := [
  7,0,5,2,1,5,6,2,0,1,3,1,5,6,2,0,1,4,1,5,6,2,0,1,4,11,0,7,5,0,7,3,1,7,5,2,0,1,4,1,
  7,5,2,0,1,4,11,6,2,8,1,6,5,2,0,1,4,1,6,5,2,0,1,4,2,12,1,8,6,2,0,1,4,1,8,6,2,0,1,4,
  1,8,6,2,5,7,11,13,1,11,12,8,3,1,4,1,11,12,8,3,1,4,0,11,12,2,12,1,11,13,8,3,1,4,1,11,13,8,3,1,
  4,1,11,7,5,2,6,8,12,14,1,8,6,2,0,1,4,1,8,6,2,0,1,4,1,8,6,2,5,7,11,1,8,6,2,5,7,11,1,2,
  5,7,3,1,4,1,2,5,7,3,1,4,1,2,0,1,3,7,11,1,2,0,1,3,7,11,14,1,6,5,2,0,1,3,1,6,5,2,0,1,
  4,1,6,5,2,0,1,4,2,12,1,14,6,2,0,1,3,1,14,6,2,0,1,4,1,14,6,2,0,1,4,1,14,6,2,5,7,11,2,13,
  1,14,6,2,0,1,3,1,14,6,2,0,1,4,1,14,6,2,0,1,4,1,14,6,2,5,7,11]
private theorem hc_15_69 : checkStream 15 300 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[7,6,2],[5,2],[5,3],[3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[4,3],[4,3],[4],[4],[],[]] s_15_69 = some [] := by rfl
private lemma n_15_69 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[7,6,2],[5,2],[5,3],[3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[4,3],[4,3],[4],[4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_69

private def s_15_70 : List Nat := [
  8,0,5,2,1,5,6,2,0,1,3,1,5,6,2,0,1,4,1,5,6,2,0,1,4,11,0,8,5,0,8,3,1,8,5,2,0,1,4,1,
  8,5,2,0,1,4,11,6,2,7,1,6,5,2,0,1,4,1,6,5,2,0,1,4,2,12,1,7,6,2,0,1,4,1,7,6,2,0,1,4,
  1,7,6,2,5,8,11,13,1,11,12,7,3,1,4,1,11,12,7,3,1,4,0,11,12,2,12,1,11,13,7,3,1,4,1,11,13,7,3,1,
  4,1,11,8,5,2,6,7,12,14,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,6,2,5,8,11,1,7,6,2,5,8,11,1,2,
  5,8,3,1,4,1,2,5,8,3,1,4,1,2,0,1,3,8,11,1,2,0,1,3,8,11,14,1,6,5,2,0,1,3,1,6,5,2,0,1,
  4,1,6,5,2,0,1,4,2,12,1,14,6,2,0,1,3,1,14,6,2,0,1,4,1,14,6,2,0,1,4,1,14,6,2,5,8,11,2,13,
  1,14,6,2,0,1,3,1,14,6,2,0,1,4,1,14,6,2,0,1,4,1,14,6,2,5,8,11]
private theorem hc_15_70 : checkStream 15 300 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[8,6,2],[5,2],[3],[5,3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[7,4,3],[4,3],[5,4],[4],[],[]] s_15_70 = some [] := by rfl
private lemma n_15_70 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[8,6,2],[5,2],[3],[5,3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[7,4,3],[4,3],[5,4],[4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_70

private def s_15_71 : List Nat := [
  9,0,5,2,1,5,6,2,0,1,3,1,5,6,2,0,1,3,1,5,6,2,0,1,4,11,0,9,5,1,9,5,2,0,1,3,1,9,5,2,
  0,1,3,0,9,4,11,6,1,2,5,9,4,1,3,1,2,5,9,4,1,3,2,10,1,6,5,2,0,1,3,1,6,5,2,0,1,3,2,12,
  1,10,6,2,0,1,3,1,10,6,2,0,1,3,1,10,6,2,5,9,11,13,1,11,12,10,4,1,3,1,11,12,10,4,1,3,0,11,12,2,
  12,1,11,13,10,4,1,3,1,11,13,10,4,1,3,1,11,9,5,2,6,10,12,14,1,10,6,2,0,1,3,1,10,6,2,0,1,3,1,10,
  6,2,5,9,11,1,10,6,2,5,9,11,1,2,0,1,4,9,11,1,2,0,1,4,9,11,14,1,6,5,2,0,1,3,1,6,5,2,0,1,
  3,1,6,5,2,0,1,4,2,12,1,14,6,2,0,1,3,1,14,6,2,0,1,3,1,14,6,2,0,1,4,1,14,6,2,5,9,11,2,13,
  1,14,6,2,0,1,3,1,14,6,2,0,1,3,1,14,6,2,0,1,4,1,14,6,2,5,9,11]
private theorem hc_15_71 : checkStream 15 300 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,6,2],[5,2],[3],[3],[5,4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,7,4,3],[4,3],[5,4],[5,4],[],[]] s_15_71 = some [] := by rfl
private lemma n_15_71 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,6,2],[5,2],[3],[3],[5,4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,7,4,3],[4,3],[5,4],[5,4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_71

private def s_15_72 : List Nat := [
  10,0,5,2,1,5,6,2,0,1,3,1,5,6,2,0,1,3,1,5,6,2,0,1,4,11,0,10,5,1,10,5,2,0,1,3,1,10,5,2,
  0,1,3,0,10,4,11,6,1,2,5,10,4,1,3,1,2,5,10,4,1,3,2,9,1,6,5,2,0,1,3,1,6,5,2,0,1,3,2,12,
  1,9,6,2,0,1,3,1,9,6,2,0,1,3,1,9,6,2,5,10,11,13,1,11,12,9,4,1,3,1,11,12,9,4,1,3,0,11,12,2,
  12,1,11,13,9,4,1,3,1,11,13,9,4,1,3,1,11,10,5,2,6,9,12,14,1,9,6,2,0,1,3,1,9,6,2,0,1,3,1,9,
  6,2,5,10,11,1,9,6,2,5,10,11,1,2,0,1,4,10,11,1,2,0,1,4,10,11,14,1,6,5,2,0,1,3,1,6,5,2,0,1,
  3,1,6,5,2,0,1,4,2,12,1,14,6,2,0,1,3,1,14,6,2,0,1,3,1,14,6,2,0,1,4,1,14,6,2,5,10,11,2,13,
  1,14,6,2,0,1,3,1,14,6,2,0,1,3,1,14,6,2,0,1,4,1,14,6,2,5,10,11]
private theorem hc_15_72 : checkStream 15 300 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,6,2],[5,2],[3],[3],[4],[5,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,4,3],[4,3],[5,4],[5,4],[5],[]] s_15_72 = some [] := by rfl
private lemma n_15_72 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,6,2],[5,2],[3],[3],[4],[5,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,4,3],[4,3],[5,4],[5,4],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_72

private def s_15_73 : List Nat := [
  11,0,5,2,1,5,6,2,0,1,3,1,5,6,2,0,1,3,1,5,6,2,0,1,4,1,5,6,2,0,1,4,11,12,0,11,5,1,11,5,
  2,0,1,3,1,11,5,2,0,1,3,1,11,5,2,0,1,4,1,11,5,2,0,1,4,2,12,13,0,11,5,1,11,5,2,0,1,3,1,11,
  5,2,0,1,3,1,11,5,2,0,1,4,1,11,5,2,0,1,4,0,11,12,12]
private theorem hc_15_73 : checkStream 15 300 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[3],[3],[4],[4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[4,3],[5,4],[5,4],[5],[5],[]] s_15_73 = some [] := by rfl
private lemma n_15_73 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[3],[3],[4],[4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[4,3],[5,4],[5,4],[5],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_73

private lemma n_15_74 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[6,2],[5,2],[3],[3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[4,3],[4,3],[4],[4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [7,8,9,10]) rfl (
    StepProof.sub (fun hs' => n_15_69 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_70 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_71 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_72 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_15_73 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private def s_15_75 : List Nat := [
  5,0,2,6,1,2,6,8,3,1,4,1,2,6,8,3,1,4,6,1,2,5,7,3,1,4,1,2,5,7,3,1,4,0,2,5,7,2,9,2,
  9,1,4,1,3,8,7,5,1,4,1,3,7,8,6,10,1,4,1,3,8,7,5,1,4,1,3,7,8,6,0,4,9,13,1,9,4,1,0,2,
  5,1,9,4,1,0,2,6,0,9,10,1,4,1,3,8,7,5,1,4,1,3,7,8,6,9,10,1,4,1,3,8,7,5,1,4,1,3,7,8,
  6,0,4,9,0,4,9,2,9,0,7,3,1,7,5,2,0,1,4,0,7,5,1,7,3,1,0,2,6,13,1,9,4,1,0,2,6,0,9,4,
  1,9,4,1,0,2,5,1,9,4,1,0,2,6,13,2,10,0,7,3,1,7,5,2,0,1,4,0,7,5,1,7,3,1,0,2,6,13,1,10,
  4,1,0,2,6,0,10,4,1,10,4,1,0,2,5,1,10,4,1,0,2,6,13,2,11,0,7,3,1,7,5,2,0,1,4,1,7,5,2,0,
  1,4,1,7,3,1,0,2,6,13,1,11,5,2,0,1,3,1,11,5,2,0,1,4,1,11,5,2,0,1,4,1,11,5,7,3,8,6,13,2,
  8,1,6,12,7,3,1,4,1,6,12,7,3,1,4,1,3,7,12,6,2,5,0,3,7,12,1,7,5,2,0,1,4,1,7,5,2,0,1,4,
  0,7,5,0,6,8,13,1,8,6,2,0,1,4,1,8,6,2,0,1,4,1,8,3,1,0,2,5,1,8,6,2,5,7,12,13,0,7,3,1,
  7,5,2,0,1,4,1,7,5,2,0,1,4,0,7,5,1,7,3,1,0,2,6,13]
private theorem hc_15_75 : checkStream 15 300 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[7,2],[8,2],[5,3],[6,3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[6,4,3],[7,5,4,3],[6,4],[4],[],[]] s_15_75 = some [] := by rfl
private lemma n_15_75 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[7,2],[8,2],[5,3],[6,3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[6,4,3],[7,5,4,3],[6,4],[4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_75

private def s_15_76 : List Nat := [
  7,2,8,0,7,5,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,13,1,8,3,1,0,2,5,1,8,3,7,5,
  9,4,1,8,3,1,0,2,6,1,8,3,1,0,2,6,13,2,8,2,8,1,3,7,9,5,2,6,1,3,7,9,5,2,6,10,1,4,9,7,
  5,2,6,1,4,9,7,5,2,6,1,4,9,5,7,3,8,13,1,8,3,1,0,2,6,1,8,3,1,0,2,6,0,8,10,1,3,7,9,5,
  2,6,1,3,7,9,5,2,6,8,10,1,4,9,7,5,2,6,1,4,9,7,5,2,6,1,4,9,5,7,3,8,1,4,9,5,7,3,8,2,
  9,1,5,7,10,4,1,3,0,5,7,1,4,10,7,5,2,6,1,4,10,7,5,2,6,10,0,7,3,1,7,3,1,0,2,6,1,7,3,1,
  0,2,6,0,4,9,13,1,9,5,2,0,1,3,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,3,7,10,2,11,0,7,3,
  0,7,5,1,7,5,2,0,1,4,1,7,3,1,0,2,6,13,1,11,6,2,0,1,3,1,11,6,2,0,1,4,1,11,6,2,0,1,4,0,
  11,6,13,2,12,0,7,3,0,7,5,1,7,5,2,0,1,4,1,7,3,1,0,2,6,13,1,12,6,2,0,1,3,1,12,6,2,0,1,4,
  1,12,6,2,0,1,4,0,12,6,13,13,0,7,3,0,7,5,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,13]
private theorem hc_15_76 : checkStream 15 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,7,2],[12,11,2],[5,3],[3],[5,4],[4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,6,4,3],[10,9,8,7,5,4,3],[6,4],[5,6,4],[6],[6],[],[]] s_15_76 = some [] := by rfl
private lemma n_15_76 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,7,2],[12,11,2],[5,3],[3],[5,4],[4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,6,4,3],[10,9,8,7,5,4,3],[6,4],[5,6,4],[6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_76

private def s_15_77 : List Nat := [
  7,2,8,1,7,5,2,0,1,4,0,7,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,13,1,8,3,7,5,10,4,1,8,3,1,0,
  2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,13,2,9,0,7,3,0,7,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,10,
  1,5,7,9,4,1,3,1,4,9,7,5,2,6,1,4,9,7,5,2,6,0,4,9,13,1,9,4,10,5,7,3,1,9,4,1,0,2,6,1,
  9,4,1,0,2,6,1,9,7,3,1,4,10,2,8,2,8,1,3,7,10,5,2,6,1,3,7,10,5,2,6,9,1,4,10,7,5,2,6,1,
  4,10,7,5,2,6,1,4,10,5,7,3,8,13,1,8,3,1,0,2,6,1,8,3,1,0,2,6,0,8,9,1,3,7,10,5,2,6,1,3,
  7,10,5,2,6,8,9,1,4,10,7,5,2,6,1,4,10,7,5,2,6,1,4,10,5,7,3,8,1,4,10,5,7,3,8,2,11,0,7,3,
  1,7,5,2,0,1,4,0,7,5,1,7,3,1,0,2,6,13,1,11,6,2,0,1,3,1,11,6,2,0,1,4,1,11,6,2,0,1,4,0,
  11,6,13,2,12,0,7,3,1,7,5,2,0,1,4,0,7,5,1,7,3,1,0,2,6,13,1,12,6,2,0,1,3,1,12,6,2,0,1,4,
  1,12,6,2,0,1,4,0,12,6,13,13,0,7,3,1,7,5,2,0,1,4,0,7,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,13]
private theorem hc_15_77 : checkStream 15 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,7,2],[12,11,2],[5,3],[3],[4],[5,4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,6,4,3],[10,9,8,7,5,4,3],[6,4],[5,6,4],[5,6],[6],[],[]] s_15_77 = some [] := by rfl
private lemma n_15_77 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,7,2],[12,11,2],[5,3],[3],[4],[5,4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,6,4,3],[10,9,8,7,5,4,3],[6,4],[5,6,4],[5,6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_77

private def s_15_78 : List Nat := [
  7,2,8,1,7,5,2,0,1,4,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,5,13,1,5,7,8,3,
  1,4,1,5,7,8,3,1,4,2,13,0,11,6,1,5,2,0,1,3,8,2,13,1,5,2,0,1,3,8,1,5,2,0,1,3,8,2,9,0,
  7,3,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,5,14,2,8,1,14,9,7,3,1,4,1,14,9,7,
  5,2,6,1,14,9,7,5,2,6,1,3,1,4,9,7,5,0,9,4,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,0,2,
  5,2,10,0,7,3,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,5,14,2,8,1,14,10,7,3,1,4,
  1,14,10,7,5,2,6,1,14,10,7,5,2,6,1,3,1,4,10,7,5,0,10,4,1,10,4,1,0,2,6,1,10,4,1,0,2,6,1,10,
  4,1,0,2,5,2,11,0,7,3,1,7,5,2,0,1,4,1,7,5,2,0,1,4,1,7,3,1,0,2,6,0,7,5,14,1,11,6,2,0,
  1,3,1,11,6,2,0,1,4,1,11,6,2,0,1,4,0,11,6,2,13,1,5,2,6,11,7,3,1,14,11,7,3,1,4,1,14,11,7,3,
  1,4,1,14,11,7,5,2,6,2,12,0,7,3,1,7,5,2,0,1,4,1,7,5,2,0,1,4,1,7,3,1,0,2,6,0,7,5,14,1,
  12,6,2,0,1,3,1,12,6,2,0,1,4,1,12,6,2,0,1,4,0,12,6,2,13,1,5,2,6,12,7,3,1,14,12,7,3,1,4,1,
  14,12,7,3,1,4,1,14,12,7,5,2,6,2,13,0,7,3,1,7,5,2,0,1,4,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,
  7,3,1,0,2,6,8,2,8,0,9,4,1,3,7,13,5,2,6,1,3,7,13,5,2,6,1,3,1,0,2,5,13,2,8,1,3,7,13,5,
  2,6,1,3,7,13,5,2,6,1,3,1,0,2,5,13,1,3,7,13,5,2,6,1,3,7,13,5,2,6,1,3,1,0,2,5,13,14,0,7,
  3,1,7,5,2,0,1,4,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,5]
private theorem hc_15_78 : checkStream 15 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,7,2],[12,11,2],[5,3],[3],[4],[4],[6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,8,6,4,3],[10,9,8,7,5,4,3],[6,4],[5,6,4],[5,6],[5,6],[5],[5],[]] s_15_78 = some [] := by rfl
private lemma n_15_78 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,7,2],[12,11,2],[5,3],[3],[4],[4],[6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,8,6,4,3],[10,9,8,7,5,4,3],[6,4],[5,6,4],[5,6],[5,6],[5],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_78

private lemma n_15_79 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[7,2],[12,11,2],[5,3],[3],[4],[4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[6,4,3],[10,9,8,7,5,4,3],[6,4],[6,4],[6],[6],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [8,9,10,11,12]) rfl (
    StepProof.c4 7 3 rfl (
    StepProof.sub (fun hs' => n_15_76 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_77 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 2 6 rfl (
    StepProof.c4 2 6 rfl (
    StepProof.nil (fun _ _ hs' => n_15_78 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_15_80 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[7,2],[11,2],[5,3],[3],[4],[4],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[6,4,3],[10,9,8,7,5,4,3],[6,4],[6,4],[6],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_15_79 hcard hdegr hdeg3 hno hs')
)

private lemma n_15_81 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[7,2],[2],[5,3],[3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[6,4,3],[5,4,3],[4],[4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [7,8,9,10]) rfl (
    StepProof.c4 2 5 rfl (
    StepProof.sub (fun hs' => n_15_75 hcard hdegr hdeg3 hno hs') (
    StepProof.c8 2 5 7 3 1 4 rfl (
    StepProof.c8 2 5 7 3 1 4 rfl (
    StepProof.nil (fun _ _ hs' => n_15_80 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private def s_15_82 : List Nat := [
  5,1,2,6,7,3,1,4,1,2,6,7,3,1,4,6,0,2,5,1,2,5,8,3,1,4,1,2,5,8,3,1,4,0,2,5,7,2,9,2,
  9,1,4,1,3,7,8,5,1,4,1,3,8,7,6,10,1,4,1,3,7,8,5,1,4,1,3,8,7,6,0,4,9,13,1,9,4,1,0,2,
  5,1,9,4,1,0,2,6,0,9,10,1,4,1,3,7,8,5,1,4,1,3,8,7,6,9,10,1,4,1,3,7,8,5,1,4,1,3,8,7,
  6,0,4,9,0,4,9,2,9,0,7,3,1,7,6,2,0,1,4,1,7,3,1,0,2,5,0,7,6,13,1,9,4,1,0,2,5,0,9,4,
  1,9,4,1,0,2,5,1,9,4,1,0,2,6,13,2,10,0,7,3,1,7,6,2,0,1,4,1,7,3,1,0,2,5,0,7,6,13,1,10,
  4,1,0,2,5,0,10,4,1,10,4,1,0,2,5,1,10,4,1,0,2,6,13,2,8,1,5,11,7,3,1,4,1,5,11,7,3,1,4,0,
  3,7,1,3,7,11,5,2,6,11,1,7,6,2,0,1,4,1,7,6,2,0,1,4,0,7,6,0,5,8,13,1,8,5,2,0,1,4,1,8,
  5,2,0,1,4,1,8,3,1,0,2,6,1,8,5,2,6,7,11,2,12,0,7,3,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,
  3,1,0,2,5,13,1,12,6,2,0,1,3,1,12,6,2,0,1,4,1,12,6,2,0,1,4,1,12,6,7,3,8,5,13,13,0,7,3,1,
  7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,3,1,0,2,5,0,7,6,13]
private theorem hc_15_82 : checkStream 15 300 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[8,2],[7,2],[6,3],[5,3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[7,6,4,3],[5,4,3],[5,4],[4],[],[]] s_15_82 = some [] := by rfl
private lemma n_15_82 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[8,2],[7,2],[6,3],[5,3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[7,6,4,3],[5,4,3],[5,4],[4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_82

private def s_15_83 : List Nat := [
  7,2,7,0,8,5,1,8,5,2,0,1,4,1,8,3,1,0,2,6,1,8,3,1,0,2,6,13,1,7,3,1,0,2,5,1,7,3,8,5,
  9,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,13,2,7,0,9,4,1,9,4,1,0,2,6,1,9,4,1,0,2,6,8,1,5,9,
  7,3,1,4,1,3,7,9,5,2,6,1,3,7,9,5,2,6,0,3,7,13,1,7,3,8,5,9,4,1,7,3,1,0,2,6,1,7,3,1,
  0,2,6,1,7,9,4,1,3,8,2,7,1,10,4,1,0,2,6,1,10,4,1,0,2,6,10,0,7,3,1,7,3,1,0,2,5,1,7,3,
  1,0,2,6,1,7,3,1,0,2,6,1,4,9,5,8,3,7,13,0,7,3,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,
  0,2,6,0,7,10,2,7,0,11,6,11,0,7,3,1,7,3,1,0,2,5,1,7,3,8,5,9,4,1,7,3,1,0,2,6,1,6,2,0,
  1,3,7,13,0,7,3,1,7,3,1,0,2,5,1,7,3,8,5,9,4,1,7,3,1,0,2,6,0,7,11,2,7,12,0,7,3,1,7,3,
  1,0,2,5,1,7,3,8,5,9,4,1,7,3,1,0,2,6,1,6,2,0,1,3,7,13,0,7,3,1,7,3,1,0,2,5,1,7,3,8,
  5,9,4,1,7,3,1,0,2,6,0,7,12,7,13,0,7,3,1,7,3,1,0,2,5,1,7,3,8,5,9,4,1,7,3,1,0,2,6,1,
  7,3,1,0,2,6,2,13]
private theorem hc_15_83 : checkStream 15 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,8,2],[12,11,2],[3],[5,3],[5,4],[4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[7,6,4,3],[10,9,8,7,5,4,3],[6,5,4],[6,4],[6],[6],[],[]] s_15_83 = some [] := by rfl
private lemma n_15_83 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,8,2],[12,11,2],[3],[5,3],[5,4],[4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[7,6,4,3],[10,9,8,7,5,4,3],[6,5,4],[6,4],[6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_83

private def s_15_84 : List Nat := [
  7,2,7,1,8,5,2,0,1,4,0,8,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,13,1,7,3,8,5,10,4,1,7,3,1,0,
  2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,13,2,7,0,9,4,1,9,4,1,0,2,6,1,9,4,1,0,2,6,9,0,7,3,
  1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,4,10,5,8,3,7,13,0,7,3,1,7,3,1,0,2,5,1,
  7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,9,2,7,1,10,4,1,0,2,6,1,10,4,1,0,2,6,8,1,5,10,7,3,1,4,
  1,3,7,10,5,2,6,1,3,7,10,5,2,6,0,3,7,13,1,7,3,8,5,10,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,
  7,10,4,1,3,8,2,7,0,11,6,11,0,7,3,1,7,3,8,5,10,4,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,6,2,0,
  1,3,7,13,0,7,3,1,7,3,8,5,10,4,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,11,2,7,12,0,7,3,1,7,3,
  8,5,10,4,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,6,2,0,1,3,7,13,0,7,3,1,7,3,8,5,10,4,1,7,3,1,
  0,2,5,1,7,3,1,0,2,6,0,7,12,7,13,0,7,3,1,7,3,8,5,10,4,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,
  7,3,1,0,2,6,2,13]
private theorem hc_15_84 : checkStream 15 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,8,2],[12,11,2],[3],[5,3],[4],[5,4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,7,6,4,3],[10,9,8,7,5,4,3],[6,5,4],[6,4],[5,6],[6],[],[]] s_15_84 = some [] := by rfl
private lemma n_15_84 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,8,2],[12,11,2],[3],[5,3],[4],[5,4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,7,6,4,3],[10,9,8,7,5,4,3],[6,5,4],[6,4],[5,6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_84

private def s_15_85 : List Nat := [
  7,2,7,1,8,5,2,0,1,4,1,8,5,2,0,1,4,1,8,3,1,0,2,6,1,8,3,1,0,2,6,0,8,5,13,1,5,8,7,3,
  1,4,1,5,8,7,3,1,4,2,13,0,11,6,1,5,2,0,1,3,7,2,13,1,5,2,0,1,3,7,1,5,2,0,1,3,7,2,7,0,
  9,4,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,0,2,5,9,0,7,3,2,10,1,9,4,1,0,2,5,1,9,4,1,
  0,2,6,1,9,4,1,0,2,6,1,4,9,7,3,8,5,0,9,7,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,0,2,
  5,2,14,0,7,3,0,9,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,0,2,5,2,7,1,10,4,1,0,2,6,1,
  10,4,1,0,2,6,1,10,4,1,0,2,5,10,0,7,3,2,9,1,10,4,1,0,2,5,1,10,4,1,0,2,6,1,10,4,1,0,2,6,
  1,4,10,7,3,8,5,0,10,7,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,0,2,5,2,14,0,7,3,0,10,4,1,
  7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,0,2,5,2,7,0,11,6,2,8,1,5,13,7,3,1,4,1,5,13,7,3,1,
  4,0,3,7,1,3,7,13,5,2,6,0,3,7,12,1,6,11,7,3,1,4,1,6,11,7,3,1,4,1,6,2,0,1,3,7,1,6,2,0,
  1,3,7,1,6,2,0,1,3,8,12,2,11,1,6,12,8,3,1,4,1,6,12,8,3,1,4,1,6,2,0,1,3,8,1,7,3,1,0,2,
  5,1,6,2,0,1,3,7,1,6,11,7,3,1,4,1,6,11,7,3,1,4,1,6,2,0,1,3,7,1,6,11,7,3,8,5,1,6,2,0,
  1,3,7,2,7,2,8,1,5,13,7,3,1,4,1,5,13,7,3,1,4,1,3,7,13,5,2,6,0,3,7,0,3,7,11,1,6,12,7,3,
  1,4,1,6,12,7,3,1,4,1,6,2,0,1,3,7,1,6,2,0,1,3,7,1,6,2,0,1,3,8,11,2,11,1,6,12,7,3,1,4,
  1,6,12,7,3,1,4,1,6,2,0,1,3,7,0,8,5,1,6,2,0,1,3,7,1,6,12,7,3,1,4,1,6,12,7,3,1,4,1,6,
  2,0,1,3,7,1,6,12,7,3,8,5,1,6,2,0,1,3,7,2,7,8,1,5,13,7,3,1,4,1,5,13,7,3,1,4,1,3,7,13,
  5,2,6,1,3,7,13,5,2,6,0,3,7,0,3,7,7]
private theorem hc_15_85 : checkStream 15 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,8,2],[12,11,2],[3],[5,3],[4],[4],[6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,7,6,4,3],[10,9,8,7,5,4,3],[6,5,4],[6,4],[5,6],[5,6],[5],[5],[]] s_15_85 = some [] := by rfl
private lemma n_15_85 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,8,2],[12,11,2],[3],[5,3],[4],[4],[6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,7,6,4,3],[10,9,8,7,5,4,3],[6,5,4],[6,4],[5,6],[5,6],[5],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_85

private lemma n_15_86 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[8,2],[12,11,2],[3],[5,3],[4],[4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[7,6,4,3],[10,9,8,7,5,4,3],[6,5,4],[6,4],[6],[6],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [9,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_15_83 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_84 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 2 6 rfl (
    StepProof.c4 2 6 rfl (
    StepProof.nil (fun _ _ hs' => n_15_85 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private lemma n_15_87 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[8,2],[11,2],[3],[5,3],[4],[4],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[7,6,4,3],[10,9,8,7,5,4,3],[6,5,4],[6,4],[6],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_15_86 hcard hdegr hdeg3 hno hs')
)

private lemma n_15_88 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[8,2],[2],[3],[5,3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[7,6,4,3],[5,4,3],[5,4],[4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [7,8,9,10]) rfl (
    StepProof.sub (fun hs' => n_15_82 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 2 5 rfl (
    StepProof.c8 2 5 8 3 1 4 rfl (
    StepProof.c8 2 5 8 3 1 4 rfl (
    StepProof.nil (fun _ _ hs' => n_15_87 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private def s_15_89 : List Nat := [
  6,0,2,5,7,2,7,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,5,1,8,3,1,0,2,6,8,1,7,3,1,
  0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,3,7,13,1,7,3,1,0,2,5,1,7,3,1,0,
  2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,8,2,7,0,9,4,0,9,5,1,9,4,1,0,2,6,13,0,7,3,1,7,
  3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,13,2,7,1,10,4,1,0,2,5,0,10,6,13,0,7,3,1,7,3,1,
  0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,13,2,7,1,11,5,9,4,10,6,11,0,7,3,1,7,3,1,0,2,5,1,7,
  3,1,0,2,6,1,7,3,1,0,2,6,1,5,2,0,1,3,7,13,0,7,3,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,
  1,0,2,6,0,7,11,2,7,12,0,7,3,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,6,2,0,1,3,
  7,13,0,7,3,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,5,0,7,12,7,13,0,7,3,1,7,3,1,0,2,
  5,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,13]
private theorem hc_15_89 : checkStream 15 300 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[10,2],[3],[3],[5,4],[6,4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[9,8,7,5,4,3],[6,5,4],[6,5,4],[6],[5],[]] s_15_89 = some [] := by rfl
private lemma n_15_89 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[10,2],[3],[3],[5,4],[6,4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[9,8,7,5,4,3],[6,5,4],[6,5,4],[6],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_89

private def s_15_90 : List Nat := [
  6,7,2,7,1,8,3,1,0,2,5,2,8,1,7,3,1,0,2,5,0,3,7,1,3,7,10,4,9,5,1,7,3,1,0,2,6,1,7,3,
  1,0,2,6,10,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,8,1,8,3,1,
  0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,8,1,7,3,1,0,2,5,2,10,1,8,3,1,0,2,5,1,8,3,1,0,2,
  5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,0,8,7,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,
  3,7,2,7,0,9,4,0,9,5,1,9,4,1,0,2,6,1,9,4,1,0,2,6,14,0,7,3,2,10,1,14,7,9,4,1,3,1,4,1,
  3,7,9,5,1,14,7,9,5,2,6,1,14,7,9,5,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,
  7,1,10,4,1,0,2,5,1,10,4,1,0,2,6,1,10,4,1,0,2,6,10,0,7,3,1,7,3,1,0,2,5,1,7,3,1,0,2,5,
  1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,14,0,7,3,0,10,4,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,
  0,2,6,2,8,2,7,1,3,8,9,5,2,6,1,3,8,9,5,2,6,8,0,9,4,0,3,7,1,3,7,11,5,2,6,1,3,7,11,5,
  2,6,0,3,7,1,3,7,11,5,9,4,0,3,7,1,3,7,11,5,2,6,1,3,7,11,5,2,6,8,2,7,0,12,6,12,0,7,3,1,
  7,3,1,0,2,5,2,8,1,3,7,12,6,2,5,1,3,1,0,2,6,12,1,3,7,12,6,2,5,1,3,1,4,10,12,6,0,3,7,1,
  7,3,1,0,2,5,1,7,3,1,0,2,6,1,6,2,0,1,3,7,2,7,13,0,7,3,1,7,3,1,0,2,5,2,8,1,3,7,13,6,
  2,5,1,3,1,0,2,6,13,1,3,7,13,6,2,5,1,3,1,4,10,13,6,0,3,7,1,7,3,1,0,2,5,1,7,3,1,0,2,6,
  1,6,2,0,1,3,7,7]
private theorem hc_15_90 : checkStream 15 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[12,2],[3],[3],[5,4],[4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[11,10,9,8,7,5,4,3],[6,5,4],[6,5,4],[6],[6,5],[6],[]] s_15_90 = some [] := by rfl
private lemma n_15_90 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[12,2],[3],[3],[5,4],[4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[11,10,9,8,7,5,4,3],[6,5,4],[6,5,4],[6],[6,5],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_90

private lemma n_15_91 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[2],[3],[3],[5,4],[4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[5,4,3],[5,4],[5,4],[],[5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [7,8,9,10,11]) rfl (
    StepProof.c8 2 5 9 4 1 3 rfl (
    StepProof.c8 2 5 9 4 1 3 rfl (
    StepProof.c4 2 5 rfl (
    StepProof.sub (fun hs' => n_15_89 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 2 5 rfl (
    StepProof.nil (fun _ _ hs' => n_15_90 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_15_92 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,2],[2],[3],[3],[5,4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,7,6,4,3],[5,4,3],[5,4],[5,4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [10]) rfl (
    StepProof.c4 9 4 rfl (
    StepProof.nil (fun _ _ hs' => n_15_91 hcard hdegr hdeg3 hno hs')
    ))

private def s_15_93 : List Nat := [
  6,0,2,5,0,2,5,7,2,7,1,8,3,1,0,2,6,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,8,1,
  7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,3,7,13,1,7,3,1,0,2,6,1,7,
  3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,8,2,7,0,9,4,1,9,4,1,0,2,5,0,9,6,13,0,7,
  3,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,13,2,7,0,10,5,1,10,4,1,0,2,6,13,0,7,3,1,
  7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,13,2,7,1,11,5,10,4,9,6,11,0,7,3,1,7,3,1,0,2,
  6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,5,2,0,1,3,7,13,0,7,3,1,7,3,1,0,2,6,1,7,3,1,0,2,5,
  1,7,3,1,0,2,6,0,7,11,2,7,12,0,7,3,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,6,2,
  0,1,3,7,13,0,7,3,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,0,7,12,7,13,0,7,3,1,7,3,
  1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,13]
private theorem hc_15_93 : checkStream 15 300 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[9,2],[3],[3],[6,4],[5,4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[8,7,5,4,3],[6,5,4],[6,5,4],[5],[],[]] s_15_93 = some [] := by rfl
private lemma n_15_93 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[9,2],[3],[3],[6,4],[5,4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[8,7,5,4,3],[6,5,4],[6,5,4],[5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_93

private def s_15_94 : List Nat := [
  6,7,2,7,2,8,0,3,7,1,7,3,1,0,2,5,1,3,7,9,4,10,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,9,1,7,
  3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,8,1,8,3,1,0,2,5,1,8,3,1,
  0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,8,2,9,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,
  6,1,8,3,1,0,2,6,0,8,7,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,
  3,7,2,7,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,6,1,9,4,1,0,2,6,9,0,7,3,1,7,3,1,0,2,5,1,
  7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,14,0,7,3,0,9,4,1,7,3,1,0,2,5,1,7,3,1,0,
  2,6,1,7,3,1,0,2,6,2,7,0,10,5,1,10,4,1,0,2,6,1,10,4,1,0,2,6,14,0,7,3,2,9,1,14,7,10,4,1,
  3,1,4,1,3,7,10,5,1,14,7,10,5,2,6,1,14,7,10,5,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,
  0,2,6,2,8,1,3,7,11,5,10,4,2,7,1,3,8,10,5,2,6,1,3,8,10,5,2,6,8,0,3,7,1,3,7,11,5,2,6,1,
  3,7,11,5,2,6,0,3,7,0,3,7,1,3,7,11,5,2,6,1,3,7,11,5,2,6,8,2,7,0,12,6,12,0,7,3,2,8,1,3,
  1,0,2,6,12,1,3,7,12,6,2,5,1,3,7,12,6,2,5,1,3,1,4,9,12,6,0,3,7,1,7,3,1,0,2,5,1,7,3,1,
  0,2,5,1,7,3,1,0,2,6,1,6,2,0,1,3,7,2,7,13,0,7,3,2,8,1,3,1,0,2,6,13,1,3,7,13,6,2,5,1,
  3,7,13,6,2,5,1,3,1,4,9,13,6,0,3,7,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,6,2,
  0,1,3,7,7]
private theorem hc_15_94 : checkStream 15 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[12,2],[3],[3],[4],[5,4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[11,10,9,8,7,5,4,3],[6,5,4],[6,5,4],[6,5],[6],[6],[]] s_15_94 = some [] := by rfl
private lemma n_15_94 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[12,2],[3],[3],[4],[5,4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[11,10,9,8,7,5,4,3],[6,5,4],[6,5,4],[6,5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_94

private lemma n_15_95 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[2],[3],[3],[4],[5,4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[5,4,3],[5,4],[5,4],[5],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [7,8,9,10,11]) rfl (
    StepProof.c8 2 5 10 4 1 3 rfl (
    StepProof.c8 2 5 10 4 1 3 rfl (
    StepProof.sub (fun hs' => n_15_93 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 2 5 rfl (
    StepProof.c4 2 5 rfl (
    StepProof.nil (fun _ _ hs' => n_15_94 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_15_96 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,2],[2],[3],[3],[4],[5,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[5,4,3],[5,4],[5,4],[5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_15_95 hcard hdegr hdeg3 hno hs')
)

private def s_15_97 : List Nat := [
  7,2,8,0,7,6,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,13,1,8,3,1,0,2,6,1,8,3,7,6,
  9,4,1,8,3,1,0,2,5,1,8,3,1,0,2,5,13,2,8,2,8,1,3,7,9,6,2,5,1,3,7,9,6,2,5,10,1,4,9,7,
  6,2,5,1,4,9,7,6,2,5,1,4,9,6,7,3,8,13,1,8,3,1,0,2,5,1,8,3,1,0,2,5,0,8,10,1,3,7,9,6,
  2,5,1,3,7,9,6,2,5,8,10,1,4,9,7,6,2,5,1,4,9,7,6,2,5,1,4,9,6,7,3,8,1,4,9,6,7,3,8,2,
  9,1,6,7,10,4,1,3,0,6,7,1,4,10,7,6,2,5,1,4,10,7,6,2,5,10,0,7,3,1,7,3,1,0,2,5,1,7,3,1,
  0,2,5,0,4,9,13,1,9,6,2,0,1,3,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,3,7,10,2,11,0,7,3,
  0,7,6,1,7,6,2,0,1,4,1,7,3,1,0,2,5,13,1,11,5,2,0,1,3,1,11,5,2,0,1,4,1,11,5,2,0,1,4,0,
  11,5,13,2,12,0,7,3,0,7,6,1,7,6,2,0,1,4,1,7,3,1,0,2,5,13,1,12,5,2,0,1,3,1,12,5,2,0,1,4,
  1,12,5,2,0,1,4,0,12,5,13,13,0,7,3,0,7,6,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,13]
private theorem hc_15_97 : checkStream 15 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,7,2],[6,3],[3],[6,4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[8,5,4,3],[5,4],[6,5,4],[5],[5],[],[]] s_15_97 = some [] := by rfl
private lemma n_15_97 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,7,2],[6,3],[3],[6,4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[8,5,4,3],[5,4],[6,5,4],[5],[5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_97

private def s_15_98 : List Nat := [
  7,2,8,1,7,6,2,0,1,4,0,7,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,13,1,8,3,7,6,10,4,1,8,3,1,0,
  2,6,1,8,3,1,0,2,5,1,8,3,1,0,2,5,13,2,9,0,7,3,0,7,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,10,
  1,6,7,9,4,1,3,1,4,9,7,6,2,5,1,4,9,7,6,2,5,0,4,9,13,1,9,4,10,6,7,3,1,9,4,1,0,2,5,1,
  9,4,1,0,2,5,1,9,7,3,1,4,10,2,8,2,8,1,3,7,10,6,2,5,1,3,7,10,6,2,5,9,1,4,10,7,6,2,5,1,
  4,10,7,6,2,5,1,4,10,6,7,3,8,13,1,8,3,1,0,2,5,1,8,3,1,0,2,5,0,8,9,1,3,7,10,6,2,5,1,3,
  7,10,6,2,5,8,9,1,4,10,7,6,2,5,1,4,10,7,6,2,5,1,4,10,6,7,3,8,1,4,10,6,7,3,8,2,11,0,7,3,
  1,7,6,2,0,1,4,0,7,6,1,7,3,1,0,2,5,13,1,11,5,2,0,1,3,1,11,5,2,0,1,4,1,11,5,2,0,1,4,0,
  11,5,13,2,12,0,7,3,1,7,6,2,0,1,4,0,7,6,1,7,3,1,0,2,5,13,1,12,5,2,0,1,3,1,12,5,2,0,1,4,
  1,12,5,2,0,1,4,0,12,5,13,13,0,7,3,1,7,6,2,0,1,4,0,7,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,13]
private theorem hc_15_98 : checkStream 15 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,7,2],[6,3],[3],[4],[6,4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,8,5,4,3],[5,4],[6,5,4],[6,5],[5],[],[]] s_15_98 = some [] := by rfl
private lemma n_15_98 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,7,2],[6,3],[3],[4],[6,4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,8,5,4,3],[5,4],[6,5,4],[6,5],[5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_98

private def s_15_99 : List Nat := [
  7,2,8,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,0,7,6,13,1,6,7,8,3,
  1,4,1,6,7,8,3,1,4,2,13,0,11,5,1,6,2,0,1,3,8,2,13,1,6,2,0,1,3,8,1,6,2,0,1,3,8,2,9,0,
  7,3,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,0,7,6,14,2,8,1,14,9,7,3,1,4,1,14,9,7,
  6,2,5,1,14,9,7,6,2,5,1,3,1,4,9,7,6,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,0,2,
  6,2,10,0,7,3,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,0,7,6,14,2,8,1,14,10,7,3,1,4,
  1,14,10,7,6,2,5,1,14,10,7,6,2,5,1,3,1,4,10,7,6,0,10,4,1,10,4,1,0,2,5,1,10,4,1,0,2,5,1,10,
  4,1,0,2,6,2,11,0,7,3,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,3,1,0,2,5,0,7,6,14,1,11,5,2,0,
  1,3,1,11,5,2,0,1,4,1,11,5,2,0,1,4,0,11,5,2,13,1,6,2,5,11,7,3,1,14,11,7,3,1,4,1,14,11,7,3,
  1,4,1,14,11,7,6,2,5,2,12,0,7,3,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,3,1,0,2,5,0,7,6,14,1,
  12,5,2,0,1,3,1,12,5,2,0,1,4,1,12,5,2,0,1,4,0,12,5,2,13,1,6,2,5,12,7,3,1,14,12,7,3,1,4,1,
  14,12,7,3,1,4,1,14,12,7,6,2,5,2,13,0,7,3,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,
  7,3,1,0,2,5,8,2,8,0,9,4,1,3,7,13,6,2,5,1,3,7,13,6,2,5,1,3,1,0,2,6,13,2,8,1,3,7,13,6,
  2,5,1,3,7,13,6,2,5,1,3,1,0,2,6,13,1,3,7,13,6,2,5,1,3,7,13,6,2,5,1,3,1,0,2,6,13,14,0,7,
  3,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,0,7,6]
private theorem hc_15_99 : checkStream 15 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,7,2],[6,3],[3],[4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,5,4,3],[5,4],[6,5,4],[6,5],[6,5],[6],[6],[]] s_15_99 = some [] := by rfl
private lemma n_15_99 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,7,2],[6,3],[3],[4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,5,4,3],[5,4],[6,5,4],[6,5],[6,5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_99

private lemma n_15_100 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[7,2],[6,3],[3],[4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[5,4,3],[5,4],[5,4],[5],[5],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [8,9,10,11,12]) rfl (
    StepProof.c4 7 3 rfl (
    StepProof.sub (fun hs' => n_15_97 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_98 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 2 5 rfl (
    StepProof.c4 2 5 rfl (
    StepProof.nil (fun _ _ hs' => n_15_99 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private def s_15_101 : List Nat := [
  7,2,7,0,8,6,1,8,6,2,0,1,4,1,8,3,1,0,2,5,1,8,3,1,0,2,5,13,1,7,3,1,0,2,6,1,7,3,8,6,
  9,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,13,2,7,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,8,1,6,9,
  7,3,1,4,1,3,7,9,6,2,5,1,3,7,9,6,2,5,0,3,7,13,1,7,3,8,6,9,4,1,7,3,1,0,2,5,1,7,3,1,
  0,2,5,1,7,9,4,1,3,8,2,7,1,10,4,1,0,2,5,1,10,4,1,0,2,5,10,0,7,3,1,7,3,1,0,2,6,1,7,3,
  1,0,2,5,1,7,3,1,0,2,5,1,4,9,6,8,3,7,13,0,7,3,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,
  0,2,5,0,7,10,2,7,0,11,5,11,0,7,3,1,7,3,1,0,2,6,1,7,3,8,6,9,4,1,7,3,1,0,2,5,1,5,2,0,
  1,3,7,13,0,7,3,1,7,3,1,0,2,6,1,7,3,8,6,9,4,1,7,3,1,0,2,5,0,7,11,2,7,12,0,7,3,1,7,3,
  1,0,2,6,1,7,3,8,6,9,4,1,7,3,1,0,2,5,1,5,2,0,1,3,7,13,0,7,3,1,7,3,1,0,2,6,1,7,3,8,
  6,9,4,1,7,3,1,0,2,5,0,7,12,7,13,0,7,3,1,7,3,1,0,2,6,1,7,3,8,6,9,4,1,7,3,1,0,2,5,1,
  7,3,1,0,2,5,2,13]
private theorem hc_15_101 : checkStream 15 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,8,2],[3],[6,3],[6,4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[7,5,4,3],[6,5,4],[5,4],[5],[5],[],[]] s_15_101 = some [] := by rfl
private lemma n_15_101 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,8,2],[3],[6,3],[6,4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[7,5,4,3],[6,5,4],[5,4],[5],[5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_101

private def s_15_102 : List Nat := [
  7,2,7,1,8,6,2,0,1,4,0,8,6,1,8,3,1,0,2,5,1,8,3,1,0,2,5,13,1,7,3,8,6,10,4,1,7,3,1,0,
  2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,13,2,7,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,9,0,7,3,
  1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,4,10,6,8,3,7,13,0,7,3,1,7,3,1,0,2,6,1,
  7,3,1,0,2,5,1,7,3,1,0,2,5,0,7,9,2,7,1,10,4,1,0,2,5,1,10,4,1,0,2,5,8,1,6,10,7,3,1,4,
  1,3,7,10,6,2,5,1,3,7,10,6,2,5,0,3,7,13,1,7,3,8,6,10,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,
  7,10,4,1,3,8,2,7,0,11,5,11,0,7,3,1,7,3,8,6,10,4,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,5,2,0,
  1,3,7,13,0,7,3,1,7,3,8,6,10,4,1,7,3,1,0,2,6,1,7,3,1,0,2,5,0,7,11,2,7,12,0,7,3,1,7,3,
  8,6,10,4,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,5,2,0,1,3,7,13,0,7,3,1,7,3,8,6,10,4,1,7,3,1,
  0,2,6,1,7,3,1,0,2,5,0,7,12,7,13,0,7,3,1,7,3,8,6,10,4,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,
  7,3,1,0,2,5,2,13]
private theorem hc_15_102 : checkStream 15 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,8,2],[3],[6,3],[4],[6,4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,7,5,4,3],[6,5,4],[5,4],[6,5],[5],[],[]] s_15_102 = some [] := by rfl
private lemma n_15_102 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,8,2],[3],[6,3],[4],[6,4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,7,5,4,3],[6,5,4],[5,4],[6,5],[5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_102

private def s_15_103 : List Nat := [
  7,2,7,1,8,6,2,0,1,4,1,8,6,2,0,1,4,1,8,3,1,0,2,5,1,8,3,1,0,2,5,0,8,6,13,1,6,8,7,3,
  1,4,1,6,8,7,3,1,4,2,13,0,11,5,1,6,2,0,1,3,7,2,13,1,6,2,0,1,3,7,1,6,2,0,1,3,7,2,7,0,
  9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,0,2,6,9,0,7,3,2,10,1,9,4,1,0,2,6,1,9,4,1,
  0,2,5,1,9,4,1,0,2,5,1,4,9,7,3,8,6,0,9,7,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,
  6,2,14,0,7,3,0,9,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,7,1,10,4,1,0,2,5,1,
  10,4,1,0,2,5,1,10,4,1,0,2,6,10,0,7,3,2,9,1,10,4,1,0,2,6,1,10,4,1,0,2,5,1,10,4,1,0,2,5,
  1,4,10,7,3,8,6,0,10,7,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,14,0,7,3,0,10,4,1,
  7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,7,0,11,5,2,8,1,6,13,7,3,1,4,1,6,13,7,3,1,
  4,0,3,7,1,3,7,13,6,2,5,0,3,7,12,1,5,11,7,3,1,4,1,5,11,7,3,1,4,1,5,2,0,1,3,7,1,5,2,0,
  1,3,7,1,5,2,0,1,3,8,12,2,11,1,5,12,8,3,1,4,1,5,12,8,3,1,4,1,5,2,0,1,3,8,1,7,3,1,0,2,
  6,1,5,2,0,1,3,7,1,5,11,7,3,1,4,1,5,11,7,3,1,4,1,5,2,0,1,3,7,1,5,11,7,3,8,6,1,5,2,0,
  1,3,7,2,7,2,8,1,6,13,7,3,1,4,1,6,13,7,3,1,4,1,3,7,13,6,2,5,0,3,7,0,3,7,11,1,5,12,7,3,
  1,4,1,5,12,7,3,1,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,1,5,2,0,1,3,8,11,2,11,1,5,12,7,3,1,4,
  1,5,12,7,3,1,4,1,5,2,0,1,3,7,0,8,6,1,5,2,0,1,3,7,1,5,12,7,3,1,4,1,5,12,7,3,1,4,1,5,
  2,0,1,3,7,1,5,12,7,3,8,6,1,5,2,0,1,3,7,2,7,8,1,6,13,7,3,1,4,1,6,13,7,3,1,4,1,3,7,13,
  6,2,5,1,3,7,13,6,2,5,0,3,7,0,3,7,7]
private theorem hc_15_103 : checkStream 15 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,8,2],[3],[6,3],[4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,7,5,4,3],[6,5,4],[5,4],[6,5],[6,5],[6],[6],[]] s_15_103 = some [] := by rfl
private lemma n_15_103 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,8,2],[3],[6,3],[4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,7,5,4,3],[6,5,4],[5,4],[6,5],[6,5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_103

private lemma n_15_104 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[8,2],[3],[6,3],[4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[7,5,4,3],[6,5,4],[5,4],[5],[5],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [9,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_15_101 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_102 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 2 5 rfl (
    StepProof.c4 2 5 rfl (
    StepProof.nil (fun _ _ hs' => n_15_103 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private def s_15_105 : List Nat := [
  6,0,9,4,0,2,5,0,2,5,7,2,7,1,8,3,1,0,2,6,2,8,1,7,3,1,0,2,6,0,3,7,1,7,3,1,0,2,5,1,
  7,3,1,0,2,5,1,3,7,10,4,9,6,10,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,
  2,6,0,7,8,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,8,1,7,3,1,0,2,6,2,10,1,8,3,1,
  0,2,6,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,0,8,7,1,7,3,1,0,2,5,1,7,3,1,0,2,
  5,1,7,3,1,0,2,6,0,3,7,2,7,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,0,9,6,14,0,7,3,2,10,1,
  14,7,9,4,1,3,1,14,7,9,6,2,5,1,14,7,9,6,2,5,1,4,1,3,7,9,6,1,7,3,1,0,2,5,1,7,3,1,0,2,
  5,1,7,3,1,0,2,6,2,7,1,10,4,1,0,2,5,1,10,4,1,0,2,5,1,10,4,1,0,2,6,10,0,7,3,1,7,3,1,0,
  2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,14,0,7,3,0,10,4,1,7,3,1,0,2,5,1,7,
  3,1,0,2,5,1,7,3,1,0,2,6,2,7,0,11,5,2,8,1,3,7,11,5,2,6,1,3,7,13,6,9,4,0,3,7,1,3,7,13,
  6,2,5,0,3,7,8,11,0,7,3,1,7,3,1,0,2,6,2,8,1,3,7,11,5,2,6,1,3,1,0,2,5,11,1,3,1,4,10,11,
  5,1,3,7,11,5,2,6,0,3,7,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,5,2,0,1,3,7,2,7,2,8,1,3,7,12,
  5,2,6,1,3,7,13,6,9,4,1,3,7,13,6,2,5,0,3,7,0,3,7,8,12,0,7,3,1,7,3,1,0,2,6,2,8,1,3,7,
  12,5,2,6,1,3,1,0,2,5,12,1,3,1,4,10,12,5,1,3,7,12,5,2,6,0,3,7,1,7,3,1,0,2,5,1,7,3,1,0,
  2,6,1,5,2,0,1,3,7,2,7,8,2,8,0,9,4,1,3,7,13,6,2,5,1,3,7,13,6,2,5,0,3,7,0,3,7,1,3,7,
  13,6,9,4,1,3,7,13,6,2,5,1,3,7,13,6,2,5,0,3,7,0,3,7,7]
private theorem hc_15_105 : checkStream 15 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,2],[3],[3],[6,4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[8,7,5,4,3],[6,5,4],[6,5,4],[5],[5],[],[]] s_15_105 = some [] := by rfl
private lemma n_15_105 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,2],[3],[3],[6,4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[8,7,5,4,3],[6,5,4],[6,5,4],[5],[5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_105

private def s_15_106 : List Nat := [
  6,0,2,5,0,2,5,7,2,7,2,8,0,3,7,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,3,7,9,
  4,10,6,9,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,8,1,8,3,1,0,
  2,6,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,8,2,9,1,8,3,1,0,2,6,1,8,3,1,0,2,5,
  1,8,3,1,0,2,5,1,8,3,1,0,2,6,0,8,7,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,
  3,1,0,2,6,0,3,7,2,7,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,0,2,6,9,0,7,3,1,7,
  3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,14,0,7,3,0,9,4,1,7,3,1,0,2,
  5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,7,1,10,4,1,0,2,5,1,10,4,1,0,2,5,0,10,6,14,0,7,3,2,9,
  1,14,7,10,4,1,3,1,14,7,10,6,2,5,1,14,7,10,6,2,5,1,4,1,3,7,10,6,1,7,3,1,0,2,5,1,7,3,1,0,
  2,5,1,7,3,1,0,2,6,2,7,0,11,5,2,8,1,3,7,13,6,10,4,1,3,7,11,5,2,6,0,3,7,1,3,7,13,6,2,5,
  0,3,7,8,11,0,7,3,2,8,1,3,1,0,2,5,11,1,3,7,11,5,2,6,1,3,1,4,9,11,5,1,3,7,11,5,2,6,0,3,
  7,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,5,2,0,1,3,7,2,7,2,8,1,3,7,13,6,10,4,
  1,3,7,12,5,2,6,1,3,7,13,6,2,5,0,3,7,0,3,7,8,12,0,7,3,2,8,1,3,1,0,2,5,12,1,3,7,12,5,2,
  6,1,3,1,4,9,12,5,1,3,7,12,5,2,6,0,3,7,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,
  5,2,0,1,3,7,2,7,8,1,3,7,13,6,10,4,2,8,1,3,7,13,6,2,5,1,3,7,13,6,2,5,0,3,7,0,3,7,1,3,
  7,13,6,2,5,1,3,7,13,6,2,5,0,3,7,0,3,7,7]
private theorem hc_15_106 : checkStream 15 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,2],[3],[3],[4],[6,4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,8,7,5,4,3],[6,5,4],[6,5,4],[6,5],[5],[],[]] s_15_106 = some [] := by rfl
private lemma n_15_106 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,2],[3],[3],[4],[6,4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,8,7,5,4,3],[6,5,4],[6,5,4],[6,5],[5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_106

private def s_15_107 : List Nat := [
  6,7,2,7,2,8,0,3,7,2,9,0,7,8,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,
  2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,8,2,9,0,8,7,1,8,3,
  1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,0,3,7,1,7,3,1,0,2,5,1,7,3,1,0,
  2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,3,
  1,0,2,6,2,7,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,0,2,6,1,9,4,1,0,2,6,2,7,1,
  10,4,1,0,2,5,1,10,4,1,0,2,5,1,10,4,1,0,2,6,1,10,4,1,0,2,6,2,7,0,11,5,2,12,1,5,2,6,13,7,
  3,1,5,11,7,3,1,4,1,5,11,7,3,1,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,2,12,2,12,1,5,2,6,14,7,3,
  1,5,11,7,3,1,4,1,5,11,7,3,1,4,1,5,2,0,1,3,7,2,12,0,13,6,1,5,2,0,1,3,7,2,7,2,11,1,5,2,
  6,13,7,3,1,5,12,7,3,1,4,1,5,12,7,3,1,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,2,11,2,11,1,5,2,6,
  14,7,3,1,5,12,7,3,1,4,1,5,12,7,3,1,4,1,5,2,0,1,3,7,2,11,0,13,6,1,5,2,0,1,3,7,2,7,0,13,
  6,2,7]
private theorem hc_15_107 : checkStream 15 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,2],[3],[3],[4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[6,5,4],[6,5,4],[6,5],[6,5],[6],[6],[]] s_15_107 = some [] := by rfl
private lemma n_15_107 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,2],[3],[3],[4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[6,5,4],[6,5,4],[6,5],[6,5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_15_107

private lemma n_15_108 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[2],[3],[3],[4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[5,4,3],[5,4],[5,4],[5],[5],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [7,8,9,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_15_100 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_104 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_105 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_106 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 2 5 rfl (
    StepProof.c4 2 5 rfl (
    StepProof.nil (fun _ _ hs' => n_15_107 hcard hdegr hdeg3 hno hs')
    )    )    )    )    )    ))

private lemma n_15_109 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,2],[2],[3],[3],[4],[4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[5,4,3],[5,4],[5,4],[5],[5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_15_108 hcard hdegr hdeg3 hno hs')
)

private lemma n_15_110 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[2],[2],[3],[3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[4,3],[4,3],[4],[4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [6,7,8,9,10]) rfl (
    StepProof.sub (fun hs' => n_15_74 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_81 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_88 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_92 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_96 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_15_109 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_15_111 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,1],[2],[2],[3],[3],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[4,3],[4,3],[4],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_15_110 hcard hdegr hdeg3 hno hs')
)

private lemma n_15_112 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 9 [[2,1],[4,3,0],[6,5,0],[8,7,1],[1],[2],[2],[3],[3]] [[],[2],[4,3,1],[6,5,4,2],[3,2],[3],[3],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [5,6,7,8]) rfl (
    StepProof.sub (fun hs' => n_15_58 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_68 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 1 3 rfl (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_15_111 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private lemma n_15_113 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 8 [[2,1],[4,3,0],[6,5,0],[7,1],[1],[2],[2],[3]] [[],[2],[4,3,1],[6,5,4,2],[3,2],[3],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_15_112 hcard hdegr hdeg3 hno hs')
)

private lemma n_15_114 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 7 [[2,1],[4,3,0],[6,5,0],[1],[1],[2],[2]] [[],[2],[4,3,1],[2],[2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := [4,5,6]) rfl (
    StepProof.sub (fun hs' => n_15_22 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_35 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_15_48 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_15_113 hcard hdegr hdeg3 hno hs')
    )    )    ))

private lemma n_15_115 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 6 [[2,1],[4,3,0],[5,0],[1],[1],[2]] [[],[2],[4,3,1],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 2) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_15_114 hcard hdegr hdeg3 hno hs')
)

private lemma n_15_116 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 5 [[2,1],[4,3,0],[0],[1],[1]] [[],[2],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4]) rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_15_115 hcard hdegr hdeg3 hno hs')
    )    ))

private lemma n_15_117 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 4 [[2,1],[3,0],[0],[1]] [[],[2],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 1) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_15_116 hcard hdegr hdeg3 hno hs')
)

private lemma n_15_118 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 3 [[2,1],[0],[0]] [[],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 1) (by omega) (by decide) (cs := [2]) rfl (
    StepProof.sub (fun hs' => n_15_12 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_15_117 hcard hdegr hdeg3 hno hs')
    ))

private lemma root_15 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 15) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 15 f 3 [[2,1],[0],[0]] [[],[],[]]) : False :=
  n_15_118 hcard hdegr hdeg3 hno hs



private lemma init_validState {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {r : V} {N : Nat} (hN : 3 ≤ N) (hdegr : G.degree r = 2) :
    ∃ f : Nat → V, ValidState G r N f 3 [[2,1],[0],[0]] [[],[],[]] := by
  have hcard : (G.neighborFinset r).card = 2 := by rw [card_neighborFinset_eq_degree]; exact hdegr
  obtain ⟨v1, v2, hv12, hset⟩ := Finset.card_eq_two.mp hcard
  have hr1 : G.Adj r v1 := (mem_neighborFinset G r v1).mp (by rw [hset]; simp)
  have hr2 : G.Adj r v2 := (mem_neighborFinset G r v2).mp (by rw [hset]; simp)
  let f : Nat → V := fun i => match i with | 0 => r | 1 => v1 | _ => v2
  refine ⟨f, hN, by omega, rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj hij
    interval_cases i <;> interval_cases j <;> simp only [f] at hij ⊢
    · exact (hr1.ne hij).elim
    · exact (hr2.ne hij).elim
    · exact (hr1.ne hij.symm).elim
    · exact (hv12 hij).elim
    · exact (hr2.ne hij.symm).elim
    · exact (hv12 hij.symm).elim
  · intro u v hu hv
    interval_cases u <;> simp [getRow] at hv <;> rcases hv with rfl | rfl <;> omega
  · intro u v hu hv
    interval_cases u <;> simp [getRow] at hv
  · intro u hu
    interval_cases u <;> simp [getRow]
  · intro u v hu hv
    interval_cases u <;> interval_cases v <;> simp [getRow]
  · intro u v hu hv hmem
    interval_cases u <;> interval_cases v <;> simp [getRow] at hmem
    · exact hr1
    · exact hr2
    · exact hr1.symm
    · exact hr2.symm
  · intro u v hu hv hmem
    interval_cases u <;> simp [getRow] at hmem

theorem solve_leaf1_h1 {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V)
    (h12 : 12 < Fintype.card V) (h16 : Fintype.card V ≤ 16)
    (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hodd : Odd (Fintype.card V)) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  by_contra hno
  have h13_or_15 : Fintype.card V = 13 ∨ Fintype.card V = 15 := by
    rcases hodd with ⟨k, hk⟩; omega
  rcases h13_or_15 with h13 | h15
  · obtain ⟨f, hs⟩ := init_validState (N := 13) (G := G) (r := r) (by omega) hdegr
    exact root_13 h13 hdegr hdeg3 hno hs
  · obtain ⟨f, hs⟩ := init_validState (N := 15) (G := G) (r := r) (by omega) hdegr
    exact root_15 h15 hdegr hdeg3 hno hs

end Leaf1Cert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro V G _ _ r h12 h16 hdegr _ _ _ _ _ hdeg3 hodd
  exact Leaf1Cert.solve_leaf1_h1 G r h12 h16 hdegr hdeg3 hodd
