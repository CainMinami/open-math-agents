-- PROVENANCE by Odysseus, source erdos64/proofs/Erdos64.erdos_64.R3.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean, 2026-12-31
import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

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

private def s_17_0 : List Nat := [
  6,0,5,4,7,1,4,2,0,1,3,6,7,8,1,6,3,1,2,4,7,1,6,3,1,2,4,7,8,9,2,9,1,7,4,5,3,6,8,1,
  7,4,5,3,6,8,10,1,7,4,5,3,6,8,1,7,4,5,3,6,8,0,7,9,13,1,9,7,4,5,6,8,1,9,7,4,5,6,8,0,
  9,10,13,14,1,10,7,4,5,6,8,1,10,7,4,5,6,8,2,14,0,15,13,2,14,1,7,4,5,3,6,8,1,7,4,5,3,6,8,9,
  10,1,7,4,5,3,6,8,1,7,4,5,3,6,8,0,7,9,0,7,9,10,11,2,11,1,8,6,5,4,7,9,1,8,6,5,4,7,9,1,
  8,6,5,4,7,10,1,8,6,5,4,7,10,1,8,6,5,4,7,9,1,8,6,5,4,7,9,1,8,6,5,4,7,10,1,8,6,5,4,7,
  10]
private theorem hc_17_0 : checkStream 17 300 8 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,5,2],[6,4,3],[5,3],[4]] [[],[],[3],[4,2],[6,3],[],[4],[]] s_17_0 = some [] := by rfl
private lemma n_17_0 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,5,2],[6,4,3],[5,3],[4]] [[],[],[3],[4,2],[6,3],[],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_0

private def s_17_1 : List Nat := [
  6,0,3,5,6,7,1,4,2,0,1,3,6,1,4,2,0,1,3,6,10,1,7,4,2,1,3,6,1,7,4,2,1,3,6,10,8,2,8,1,
  6,3,5,4,7,10,1,6,3,5,4,7,10,9,1,6,3,5,4,7,10,1,6,3,5,4,7,10,0,6,8,13,1,8,6,3,5,7,10,1,
  8,6,3,5,7,10,0,8,9,13,14,1,9,6,3,5,7,10,1,9,6,3,5,7,10,2,14,0,15,13,2,14,1,6,3,5,4,7,10,1,
  6,3,5,4,7,10,8,9,1,6,3,5,4,7,10,1,6,3,5,4,7,10,0,6,8,0,6,8,9,11,2,11,1,10,7,5,3,6,8,1,
  10,7,5,3,6,8,1,10,7,5,3,6,9,1,10,7,5,3,6,9,1,10,7,5,3,6,8,1,10,7,5,3,6,8,1,10,7,5,3,6,
  9,1,10,7,5,3,6,9]
private theorem hc_17_1 : checkStream 17 300 8 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,5,2],[7,4,3],[3],[5,4]] [[],[],[3],[4,2],[6,3],[6],[5,4],[]] s_17_1 = some [] := by rfl
private lemma n_17_1 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,5,2],[7,4,3],[3],[5,4]] [[],[],[3],[4,2],[6,3],[6],[5,4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_1

private def s_17_2 : List Nat := [
  6,1,3,1,2,4,5,8,1,3,1,2,4,5,8,7,1,4,2,1,3,5,8,1,4,2,1,3,5,8,1,4,2,0,1,3,6,11,2,9,
  1,11,6,7,4,5,8,1,11,6,3,5,4,7,11,0,9,8,0,6,7,1,6,7,4,5,8,9,13,0,9,8,1,9,8,5,3,6,7,0,
  9,11,13,12,2,10,1,8,5,4,7,6,11,1,12,7,6,11,9,13,1,12,7,6,11,9,13,1,7,4,5,3,6,11,1,7,4,5,8,9,
  13,1,7,4,5,8,9,13,2,10,1,11,6,7,4,5,8,1,11,6,3,5,4,7,11,0,6,7,1,6,7,4,5,8,10,13,0,10,8,1,
  10,8,5,3,6,7,0,10,11,13,12,2,9,1,8,5,4,7,6,11,1,12,7,6,11,10,13,1,12,7,6,11,10,13,1,7,4,5,3,6,
  11,1,7,4,5,8,10,13,1,7,4,5,8,10,13,0,6,7,11,13,1,11,6,7,4,5,8,1,11,6,7,4,5,8,1,11,6,3,5,4,
  7,2,13,14,1,11,6,7,4,5,8,1,11,6,7,4,5,8,1,11,6,3,5,4,7,0,11,13,15,1,13,11,6,3,5,8,1,13,11,6,
  3,5,8,2,15,0,13,14,0,13,14,13,14,1,11,6,7,4,5,8,1,11,6,7,4,5,8,1,11,6,3,5,4,7,0,11,13,0,11,13]
private theorem hc_17_2 : checkStream 17 300 11 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,5,2],[8,4,3],[7,3],[6,4],[10,9,5],[8],[8]] [[],[],[3],[4,2],[6,3],[7,6],[8,5,4],[8,5],[7,6],[],[]] s_17_2 = some [] := by rfl
private lemma n_17_2 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,5,2],[8,4,3],[7,3],[6,4],[10,9,5],[8],[8]] [[],[],[3],[4,2],[6,3],[7,6],[8,5,4],[8,5],[7,6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_2

private def s_17_3 : List Nat := [
  6,7,1,4,2,1,3,5,8,1,4,2,1,3,5,8,1,4,2,0,1,3,6,1,4,2,0,1,3,6,7,11,2,9,2,11,0,9,8,1,
  9,10,8,5,3,6,1,6,3,1,2,4,7,1,6,3,1,2,4,7,15,0,11,9,0,11,6,1,11,6,3,5,4,7,1,11,6,3,5,4,
  7,15,0,11,6,1,11,6,3,5,4,7,1,11,6,3,5,4,7,11,0,9,8,2,12,2,10,1,12,6,3,5,4,7,1,12,6,3,5,4,
  7,0,8,9,13,2,13,1,14,7,4,5,8,9,1,14,7,4,5,8,10,2,13,1,15,9,11,6,12,10,2,13,1,6,3,1,2,4,7,1,
  6,3,1,2,4,7,0,11,9,16,1,12,11,6,3,5,8,1,12,6,3,5,4,7,1,12,6,3,5,4,7,1,12,6,3,5,8,9,1,6,
  3,1,2,4,7,1,6,3,1,2,4,7,2,15,0,9,8,0,11,6,1,11,6,3,5,4,7,1,11,6,3,5,4,7,16,1,15,11,6,3,
  5,8,1,15,9,8,5,3,6,1,15,9,8,5,4,7,1,15,9,8,5,4,7,16,2,16,0,11,6,1,11,6,3,5,4,7,1,11,6,3,
  5,4,7,0,11,9,0,11,6,1,11,6,3,5,4,7,1,11,6,3,5,4,7,0,11,9,2,10,2,11,1,10,9,8,5,3,6,1,6,3,
  1,2,4,7,1,6,3,1,2,4,7,15,0,11,10,0,11,6,1,11,6,3,5,4,7,1,11,6,3,5,4,7,15,0,11,6,1,11,6,3,
  5,4,7,1,11,6,3,5,4,7,11,2,12,2,9,1,12,6,3,5,4,7,1,12,6,3,5,4,7,0,8,10,13,2,13,1,14,7,4,5,
  8,10,1,14,7,4,5,8,9,2,13,1,15,10,11,6,12,9,2,13,1,6,3,1,2,4,7,1,6,3,1,2,4,7,0,11,10,16,1,12,
  11,6,3,5,8,1,12,6,3,5,4,7,1,12,6,3,5,4,7,1,12,6,3,5,8,10,1,6,3,1,2,4,7,1,6,3,1,2,4,7,
  2,15,0,10,8,0,11,6,1,11,6,3,5,4,7,1,11,6,3,5,4,7,16,1,15,11,6,3,5,8,1,15,10,8,5,3,6,1,15,10,
  8,5,4,7,1,15,10,8,5,4,7,16,2,16,0,11,6,1,11,6,3,5,4,7,1,11,6,3,5,4,7,0,11,10,0,11,6,1,11,6,
  3,5,4,7,1,11,6,3,5,4,7,0,11,10,2,11,1,6,3,1,2,4,7,1,6,3,1,2,4,7,15,1,11,12,6,3,5,8,1,11,
  12,6,3,5,8,0,11,6,1,11,6,3,5,4,7,1,11,6,3,5,4,7,15,1,6,3,1,2,4,7,1,6,3,1,2,4,7,11,12,2,
  12,0,9,8,1,6,3,1,2,4,7,1,6,3,1,2,4,7,0,6,11,0,6,11,2,12,1,6,3,1,2,4,7,1,6,3,1,2,4,7,
  0,6,11,0,6,11,1,6,3,1,2,4,7,1,6,3,1,2,4,7,0,6,11,0,6,11]
private theorem hc_17_3 : checkStream 17 300 12 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,5,2],[8,4,3],[11,3],[4],[10,9,5],[8],[8],[6]] [[],[],[3],[4,2],[6,3],[7,6],[10,9,7,8,5,4],[6,8,5],[7,6],[6],[6],[]] s_17_3 = some [] := by rfl
private lemma n_17_3 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,5,2],[8,4,3],[11,3],[4],[10,9,5],[8],[8],[6]] [[],[],[3],[4,2],[6,3],[7,6],[10,9,7,8,5,4],[6,8,5],[7,6],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_3

private lemma n_17_4 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,5,2],[8,4,3],[3],[4],[10,9,5],[8],[8]] [[],[],[3],[4,2],[6,3],[7,6],[8,5,4],[8,5],[7,6],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [7,9,10]) rfl (
    StepProof.sub (fun hs' => n_17_2 hcard hdegr hdeg3 hno hs') (
    StepProof.c8 3 1 2 4 5 8 rfl (
    StepProof.c8 3 1 2 4 5 8 rfl (
    StepProof.nil (fun _ _ hs' => n_17_3 hcard hdegr hdeg3 hno hs')
    )    )    ))

private lemma n_17_5 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 10 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,5,2],[8,4,3],[3],[4],[9,5],[8]] [[],[],[3],[4,2],[6,3],[7,6],[8,5,4],[8,5],[7,6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 8) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_4 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_6 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 9 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,5,2],[8,4,3],[3],[4],[5]] [[],[],[3],[4,2],[6,3],[7,6],[5,4],[5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 8) (by omega) (by decide) (cs := [6,7]) rfl (
    StepProof.c4 5 3 rfl (
    StepProof.c4 5 4 rfl (
    StepProof.nil (fun _ _ hs' => n_17_5 hcard hdegr hdeg3 hno hs')
    )    ))

private lemma n_17_7 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,5,2],[4,3],[3],[4]] [[],[],[3],[4,2],[6,3],[],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [6,7]) rfl (
    StepProof.sub (fun hs' => n_17_0 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_1 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_6 hcard hdegr hdeg3 hno hs')
    )    ))

private lemma n_17_8 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 7 [[2,1],[3,2,0],[4,1,0],[6,5,1],[5,2],[4,3],[3]] [[],[],[3],[4,2],[3],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [6]) rfl (
    StepProof.c4 5 3 rfl (
    StepProof.nil (fun _ _ hs' => n_17_7 hcard hdegr hdeg3 hno hs')
    ))

private def s_17_9 : List Nat := [
  5,0,6,4,7,1,4,2,0,1,3,5,7,8,1,5,3,1,2,4,7,1,5,3,1,2,4,7,8,9,2,9,1,7,4,6,3,5,8,1,
  7,4,6,3,5,8,10,1,7,4,6,3,5,8,1,7,4,6,3,5,8,0,7,9,13,1,9,7,4,6,5,8,1,9,7,4,6,5,8,0,
  9,10,13,14,1,10,7,4,6,5,8,1,10,7,4,6,5,8,2,14,0,15,13,2,14,1,7,4,6,3,5,8,1,7,4,6,3,5,8,9,
  10,1,7,4,6,3,5,8,1,7,4,6,3,5,8,0,7,9,0,7,9,10,11,2,11,1,8,5,6,4,7,9,1,8,5,6,4,7,9,1,
  8,5,6,4,7,10,1,8,5,6,4,7,10,1,8,5,6,4,7,9,1,8,5,6,4,7,9,1,8,5,6,4,7,10,1,8,5,6,4,7,
  10]
private theorem hc_17_9 : checkStream 17 300 8 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,6,2],[6,3],[5,4,3],[4]] [[],[],[3],[4,2],[5,3],[4],[],[]] s_17_9 = some [] := by rfl
private lemma n_17_9 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,6,2],[6,3],[5,4,3],[4]] [[],[],[3],[4,2],[5,3],[4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_9

private def s_17_10 : List Nat := [
  5,6,0,3,5,0,3,5,7,1,4,2,0,1,3,5,0,4,6,8,1,5,3,1,2,4,6,0,5,7,8,10,1,7,4,2,1,3,6,1,
  7,4,6,3,5,8,1,7,4,6,3,5,8,10,9,2,11,1,9,6,4,7,5,8,1,9,6,3,5,7,10,1,9,6,3,5,7,10,15,1,
  11,8,5,7,4,6,0,11,8,1,11,9,6,4,7,10,1,11,9,6,4,7,10,15,2,12,1,9,6,4,7,5,8,1,9,6,3,5,7,10,
  1,9,6,3,5,7,10,15,1,12,8,5,7,4,6,0,12,8,1,12,9,6,4,7,10,1,12,9,6,4,7,10,15,2,9,0,13,10,13,1,
  9,6,4,7,5,8,1,9,6,4,7,5,8,1,9,6,3,5,7,10,1,10,7,5,3,6,9,15,1,9,6,4,7,5,8,1,9,6,4,7,
  5,8,1,9,6,3,5,7,10,0,9,13,2,9,14,1,9,6,4,7,5,8,1,9,6,4,7,5,8,1,9,6,3,5,7,10,1,10,7,5,
  3,6,9,15,1,9,6,4,7,5,8,1,9,6,4,7,5,8,1,9,6,3,5,7,10,0,9,14,9,15,1,9,6,4,7,5,8,1,9,6,
  4,7,5,8,1,9,6,3,5,7,10,1,9,6,3,5,7,10,2,15]
private theorem hc_17_10 : checkStream 17 300 8 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,6,2],[7,3],[4,3],[5,4]] [[],[],[3],[4,2],[5,3],[6,4],[5],[]] s_17_10 = some [] := by rfl
private lemma n_17_10 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,6,2],[7,3],[4,3],[5,4]] [[],[],[3],[4,2],[5,3],[6,4],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_10

private def s_17_11 : List Nat := [
  5,6,2,7,1,4,2,0,1,3,5,1,4,2,0,1,3,5,10,1,7,4,2,1,3,5,1,7,4,2,1,3,5,10,8,2,8,1,5,3,
  6,4,7,10,1,5,3,6,4,7,10,9,1,5,3,6,4,7,10,1,5,3,6,4,7,10,0,5,8,13,1,8,5,3,6,7,10,1,8,5,
  3,6,7,10,0,8,9,13,14,1,9,5,3,6,7,10,1,9,5,3,6,7,10,2,14,0,15,13,2,14,1,5,3,6,4,7,10,1,5,3,
  6,4,7,10,8,9,1,5,3,6,4,7,10,1,5,3,6,4,7,10,0,5,8,0,5,8,9,11,2,11,1,10,7,6,3,5,8,1,10,7,
  6,3,5,8,1,10,7,6,3,5,9,1,10,7,6,3,5,9,1,10,7,6,3,5,8,1,10,7,6,3,5,8,1,10,7,6,3,5,9,1,
  10,7,6,3,5,9,0,3,5,0,3,5,7,1,4,2,0,1,3,5,1,4,2,0,1,3,5,0,4,6,7,10,1,6,4,2,1,3,5,1,
  6,4,2,1,3,5,1,6,3,1,2,4,7,1,6,3,1,2,4,7,10,8,2,8,1,5,3,1,2,4,7,1,5,3,1,2,4,7,2,13,
  0,8,5,1,8,5,3,6,4,7,1,8,5,3,6,4,7,1,8,9,5,3,6,10,9,1,5,3,1,2,4,7,1,5,3,1,2,4,7,2,
  14,1,9,5,3,6,4,7,1,9,5,3,6,4,7,0,10,13,11,2,11,1,12,7,4,6,10,13,1,12,7,4,6,10,14,2,11,1,15,13,
  8,5,9,14,2,11,0,8,13,16,1,9,5,3,6,4,7,1,9,5,3,6,4,7,1,9,8,5,3,6,10,1,9,5,3,6,10,13,2,14,
  0,8,5,1,8,5,3,6,4,7,1,8,5,3,6,4,7,1,8,9,5,3,6,10,9,1,5,3,1,2,4,7,1,5,3,1,2,4,7,2,
  13,1,9,5,3,6,4,7,1,9,5,3,6,4,7,0,10,14,11,2,11,1,12,7,4,6,10,14,1,12,7,4,6,10,13,2,11,1,15,14,
  8,5,9,13,2,11,0,8,14,16,1,9,5,3,6,4,7,1,9,5,3,6,4,7,1,9,8,5,3,6,10,1,9,5,3,6,10,14,15,0,
  8,5,1,8,5,3,6,4,7,1,8,5,3,6,4,7,1,8,9,5,3,6,10,1,8,9,5,3,6,10,15,1,5,3,1,2,4,7,1,5,
  3,1,2,4,7,2,8,0,13,10,9,1,5,3,1,2,4,7,1,5,3,1,2,4,7,0,5,8,2,9,0,5,8,11,2,11,1,7,4,6,
  3,5,8,1,7,4,6,3,5,9,1,7,4,6,3,5,8,1,7,4,6,3,5,9,1,7,4,6,3,5,8,1,7,4,6,3,5,9,1,7,
  4,6,3,5,8,1,7,4,6,3,5,9,0,5,8,9,2,8,9,1,5,3,1,2,4,7,1,5,3,1,2,4,7,2,9,0,5,8,0,5,
  8,11,2,11,1,7,4,6,3,5,9,1,7,4,6,3,5,8,1,7,4,6,3,5,8,1,7,4,6,3,5,9,1,7,4,6,3,5,9,1,
  7,4,6,3,5,8,1,7,4,6,3,5,8,1,7,4,6,3,5,9,0,5,8,0,5,8,9,8,9,1,5,3,1,2,4,7,1,5,3,1,
  2,4,7,2,9,0,13,10,0,5,8,0,5,8,2,9,0,5,8,0,5,8,0,5,8,0,5,8]
private theorem hc_17_11 : checkStream 17 300 9 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,6,2],[8,3],[4,3],[4],[5]] [[],[],[3],[4,2],[5,3],[7,6,4],[5],[5],[]] s_17_11 = some [] := by rfl
private lemma n_17_11 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 9 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,6,2],[8,3],[4,3],[4],[5]] [[],[],[3],[4,2],[5,3],[7,6,4],[5],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_11

private lemma n_17_12 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,6,2],[3],[4,3],[4]] [[],[],[3],[4,2],[5,3],[4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [6,7]) rfl (
    StepProof.sub (fun hs' => n_17_9 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_10 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_11 hcard hdegr hdeg3 hno hs')
    )    ))

private lemma n_17_13 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 7 [[2,1],[3,2,0],[4,1,0],[6,5,1],[6,2],[3],[4,3]] [[],[],[3],[4,2],[5,3],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_12 hcard hdegr hdeg3 hno hs')
)

private def s_17_14 : List Nat := [
  5,1,6,3,1,0,2,4,1,6,3,1,0,2,4,6,1,5,3,1,0,2,4,1,5,3,1,0,2,4,0,3,5,9,1,5,3,1,0,2,
  4,1,5,3,1,0,2,4,0,5,6,9,7,2,7,1,4,2,0,1,3,6,1,4,2,1,3,5,9,1,4,2,1,3,5,9,8,1,4,2,
  0,1,3,6,1,4,2,1,3,5,9,1,4,2,1,3,5,9,0,4,7,10,2,10,0,11,9,1,6,3,1,2,4,7,1,6,3,1,2,4,
  8,13,2,13,0,11,9,0,7,8,0,11,10,12,1,9,11,13,7,4,8,2,12,1,9,5,6,10,11,13,1,9,5,6,10,11,13,2,13,0,
  7,8,1,12,9,5,3,6,10,11,2,15,1,10,11,12,13,7,8,1,10,6,5,9,12,13,1,9,12,13,7,4,8,2,15,0,11,9,1,11,
  9,12,13,7,8,1,10,6,5,9,12,13,1,10,6,5,9,12,13,0,7,8,2,13,11,2,12,1,11,10,15,13,7,8,0,11,10,1,9,5,
  6,10,15,13,1,10,15,13,7,4,8,2,12,1,9,11,15,13,7,8,1,9,5,6,10,15,13,1,9,5,6,10,15,13,13,2,10,1,6,3,
  1,2,4,7,1,6,3,1,2,4,8,13,2,13,0,11,9,0,7,8,1,11,9,5,3,6,10,12,2,15,1,10,12,11,13,7,8,1,10,6,
  5,9,11,13,1,9,11,13,7,4,8,2,15,0,12,9,1,12,9,11,13,7,8,1,10,6,5,9,11,13,1,10,6,5,9,11,13,2,13,0,
  7,8,0,12,10,11,1,9,12,13,7,4,8,2,11,1,9,5,6,10,12,13,1,9,5,6,10,12,13,0,7,8,2,13,12,2,11,1,12,10,
  15,13,7,8,0,12,10,1,9,5,6,10,15,13,1,10,15,13,7,4,8,2,11,1,9,12,15,13,7,8,1,9,5,6,10,15,13,1,9,5,
  6,10,15,13,13,1,6,3,1,2,4,7,1,6,3,1,2,4,8,10,13,2,13,0,11,9,0,7,8,1,11,9,5,3,6,10,1,11,9,5,
  3,6,10,2,13,0,7,8,1,12,9,5,3,6,10,1,12,9,5,3,6,10,0,7,8,2,13,0,15,10,2,13,1,4,2,0,1,3,6,1,
  4,2,1,3,5,9,1,4,2,1,3,5,9,7,8,1,4,2,0,1,3,6,1,4,2,1,3,5,9,1,4,2,1,3,5,9,0,4,7,0,
  4,7,8,10,2,10,0,11,9,1,6,3,1,2,4,7,1,6,3,1,2,4,7,1,6,3,1,2,4,8,1,6,3,1,2,4,8,2,10,1,
  6,3,1,2,4,7,1,6,3,1,2,4,7,1,6,3,1,2,4,8,1,6,3,1,2,4,8,1,6,3,1,2,4,7,1,6,3,1,2,4,
  7,1,6,3,1,2,4,8,1,6,3,1,2,4,8]
private theorem hc_17_14 : checkStream 17 300 9 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[6,3],[5,3],[4],[4]] [[],[],[3],[4,2],[6,5,3],[4],[4],[],[]] s_17_14 = some [] := by rfl
private lemma n_17_14 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 9 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[6,3],[5,3],[4],[4]] [[],[],[3],[4,2],[6,5,3],[4],[4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_14

private def s_17_15 : List Nat := [
  5,0,7,4,7,0,5,3,1,5,3,1,0,2,4,1,4,2,0,1,3,5,9,0,5,3,1,5,3,1,0,2,4,0,5,7,9,8,2,8,
  0,4,7,1,4,2,1,3,5,9,1,4,2,1,3,5,9,6,1,3,1,0,2,4,7,2,10,1,7,4,2,1,3,6,1,7,4,8,6,11,
  9,1,7,5,9,11,6,8,10,13,0,8,6,2,13,1,8,6,3,5,7,10,1,8,6,3,5,7,10,16,1,13,8,4,7,5,9,1,13,8,
  4,7,5,9,1,13,12,9,5,7,10,1,13,12,9,5,7,10,1,8,6,3,5,7,10,1,8,6,3,5,7,10,13,2,10,1,7,4,8,6,
  12,9,1,7,4,2,1,3,6,1,7,5,9,12,6,8,10,13,2,13,0,8,6,1,8,6,3,5,7,10,1,8,6,3,5,7,10,16,1,13,
  8,4,7,5,9,1,13,8,4,7,5,9,1,13,11,9,5,7,10,1,13,11,9,5,7,10,0,8,6,1,8,6,3,5,7,10,1,8,6,3,
  5,7,10,13,1,3,1,0,2,4,8,14,1,6,3,1,2,4,7,1,6,8,4,7,5,9,1,6,8,4,7,5,9,0,6,8,14,10,2,10,
  0,11,9,1,11,9,5,3,6,8,1,11,9,5,3,6,14,1,11,9,5,3,6,14,2,10,1,12,9,5,3,6,8,1,12,9,5,3,6,14,
  1,12,9,5,3,6,14,2,10,2,16,1,14,15,10,7,5,9,1,14,15,10,7,5,9,1,14,6,3,5,7,10,1,14,6,3,5,7,10,2,
  15,1,14,16,10,7,5,9,1,14,16,10,7,5,9,1,14,6,3,5,7,10,1,14,6,3,5,7,10,2,10,0,15,14,2,10,0,4,7,1,
  4,2,1,3,5,9,1,4,2,1,3,5,9,8,6,1,3,1,0,2,4,7,2,6,0,11,9,1,3,1,0,2,4,8,1,3,1,0,2,4,
  8,10,1,7,4,2,1,3,6,1,7,5,3,6,11,9,2,10,0,13,8,1,7,4,2,1,3,6,14,1,8,4,2,1,3,6,1,8,13,10,
  7,5,9,2,14,1,8,4,2,1,3,6,0,13,10,1,8,4,2,1,3,6,2,14,2,10,1,7,4,2,1,3,6,13,1,8,4,2,1,3,
  6,1,8,14,10,7,5,9,2,13,1,8,4,2,1,3,6,0,14,10,1,8,4,2,1,3,6,2,13,1,7,4,2,1,3,6,10,2,6,1,
  3,1,0,2,4,8,1,3,1,0,2,4,8,10,1,7,5,3,6,12,9,1,7,4,2,1,3,6,2,10,0,13,8,1,7,4,2,1,3,6,
  14,1,8,13,10,7,5,9,1,8,4,2,1,3,6,2,14,1,8,4,2,1,3,6,0,13,10,1,8,4,2,1,3,6,2,14,2,10,1,7,
  4,2,1,3,6,13,1,8,14,10,7,5,9,1,8,4,2,1,3,6,2,13,1,8,4,2,1,3,6,0,14,10,1,8,4,2,1,3,6,2,
  13,1,7,4,2,1,3,6,10,1,3,1,0,2,4,8,1,3,1,0,2,4,8,6,15,1,6,3,1,2,4,7,2,15,0,11,9,1,6,3,
  1,2,4,8,1,6,3,1,2,4,8,2,16,1,6,3,1,2,4,7,0,6,15,2,10,1,7,5,3,6,16,15,1,7,5,3,6,15,16,2,
  10,0,13,8,2,10,1,6,3,1,2,4,8,1,6,3,1,2,4,8,2,15,1,6,3,1,2,4,8,1,6,3,1,2,4,8,2,16,1,6,
  3,1,2,4,7,2,10,1,7,5,3,6,15,16,1,7,5,3,6,16,15,2,10,0,13,8,2,10,0,6,15,1,6,3,1,2,4,8,1,6,
  3,1,2,4,8,1,6,3,1,2,4,8,1,6,3,1,2,4,8,2,15]
private theorem hc_17_15 : checkStream 17 300 9 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[7,3],[3],[5,4],[4]] [[],[],[3],[4,2],[6,5,3],[6,4],[5,4],[],[]] s_17_15 = some [] := by rfl
private lemma n_17_15 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 9 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[7,3],[3],[5,4],[4]] [[],[],[3],[4,2],[6,5,3],[6,4],[5,4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_15

private def s_17_16 : List Nat := [
  5,8,0,5,3,1,5,3,1,0,2,4,1,4,2,0,1,3,5,9,0,5,3,1,5,3,1,0,2,4,0,5,8,9,7,2,7,0,4,8,
  1,4,2,1,3,5,9,1,4,2,1,3,5,9,6,1,3,1,0,2,4,8,2,10,1,8,4,2,1,3,6,1,8,4,7,6,11,9,1,8,
  5,9,11,6,7,10,13,0,7,6,2,13,1,7,6,3,5,8,10,1,7,6,3,5,8,10,16,1,13,7,4,8,5,9,1,13,7,4,8,5,
  9,1,13,12,9,5,8,10,1,13,12,9,5,8,10,1,7,6,3,5,8,10,1,7,6,3,5,8,10,13,2,10,1,8,4,7,6,12,9,1,
  8,4,2,1,3,6,1,8,5,9,12,6,7,10,13,2,13,0,7,6,1,7,6,3,5,8,10,1,7,6,3,5,8,10,16,1,13,7,4,8,
  5,9,1,13,7,4,8,5,9,1,13,11,9,5,8,10,1,13,11,9,5,8,10,0,7,6,1,7,6,3,5,8,10,1,7,6,3,5,8,10,
  13,1,3,1,0,2,4,7,14,1,6,3,1,2,4,8,1,6,7,4,8,5,9,1,6,7,4,8,5,9,0,6,7,14,10,2,10,0,11,9,
  1,11,9,5,3,6,7,1,11,9,5,3,6,14,1,11,9,5,3,6,14,2,10,1,12,9,5,3,6,7,1,12,9,5,3,6,14,1,12,9,
  5,3,6,14,2,10,2,16,1,14,15,10,8,5,9,1,14,15,10,8,5,9,1,14,6,3,5,8,10,1,14,6,3,5,8,10,2,15,1,14,
  16,10,8,5,9,1,14,16,10,8,5,9,1,14,6,3,5,8,10,1,14,6,3,5,8,10,2,10,0,15,14,2,10,0,4,8,1,4,2,1,
  3,5,9,1,4,2,1,3,5,9,7,6,1,3,1,0,2,4,8,2,6,0,11,9,1,3,1,0,2,4,7,1,3,1,0,2,4,7,10,1,
  8,4,2,1,3,6,1,8,5,3,6,11,9,2,10,0,13,7,1,8,4,2,1,3,6,14,1,7,4,2,1,3,6,1,7,13,10,8,5,9,
  2,14,1,7,4,2,1,3,6,0,13,10,1,7,4,2,1,3,6,2,14,2,10,1,8,4,2,1,3,6,13,1,7,4,2,1,3,6,1,7,
  14,10,8,5,9,2,13,1,7,4,2,1,3,6,0,14,10,1,7,4,2,1,3,6,2,13,1,8,4,2,1,3,6,10,2,6,1,3,1,0,
  2,4,7,1,3,1,0,2,4,7,10,1,8,5,3,6,12,9,1,8,4,2,1,3,6,2,10,0,13,7,1,8,4,2,1,3,6,14,1,7,
  13,10,8,5,9,1,7,4,2,1,3,6,2,14,1,7,4,2,1,3,6,0,13,10,1,7,4,2,1,3,6,2,14,2,10,1,8,4,2,1,
  3,6,13,1,7,14,10,8,5,9,1,7,4,2,1,3,6,2,13,1,7,4,2,1,3,6,0,14,10,1,7,4,2,1,3,6,2,13,1,8,
  4,2,1,3,6,10,1,3,1,0,2,4,7,1,3,1,0,2,4,7,6,15,1,6,3,1,2,4,8,2,15,0,11,9,1,6,3,1,2,4,
  7,1,6,3,1,2,4,7,2,16,1,6,3,1,2,4,8,0,6,15,2,10,1,8,5,3,6,16,15,1,8,5,3,6,15,16,2,10,0,13,
  7,2,10,1,6,3,1,2,4,7,1,6,3,1,2,4,7,2,15,1,6,3,1,2,4,7,1,6,3,1,2,4,7,2,16,1,6,3,1,2,
  4,8,2,10,1,8,5,3,6,15,16,1,8,5,3,6,16,15,2,10,0,13,7,2,10,0,6,15,1,6,3,1,2,4,7,1,6,3,1,2,
  4,7,1,6,3,1,2,4,7,1,6,3,1,2,4,7,2,15]
private theorem hc_17_16 : checkStream 17 300 9 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[8,3],[3],[4],[5,4]] [[],[],[3],[4,2],[6,5,3],[7,6,4],[5,4],[5],[]] s_17_16 = some [] := by rfl
private lemma n_17_16 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 9 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[8,3],[3],[4],[5,4]] [[],[],[3],[4,2],[6,5,3],[7,6,4],[5,4],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_16

private def s_17_17 : List Nat := [
  9,10,0,5,3,1,5,3,1,0,2,4,1,5,3,1,0,2,4,0,5,9,11,2,11,1,6,3,1,0,2,4,1,6,3,1,0,2,4,0,
  9,10,12,2,12,1,6,3,1,0,2,4,1,6,3,1,0,2,4,0,6,11,13,1,11,6,3,1,2,4,1,11,6,3,1,2,4,1,11,6,
  3,5,10,12,13,14,1,12,6,3,1,2,4,1,12,6,3,1,2,4,1,12,10,5,9,11,13,1,12,10,5,9,11,13,1,10,5,3,1,2,
  4,1,10,5,3,1,2,4,1,10,9,5,3,6,11,12,13,2,13,1,6,3,1,0,2,4,1,6,3,1,0,2,4,1,6,3,5,9,10,12,
  1,6,3,5,9,10,12,16,1,13,6,3,1,2,4,1,13,6,3,1,2,4,1,13,6,3,5,10,12,1,13,6,3,5,10,12,1,11,6,3,
  1,2,4,1,11,6,3,1,2,4,1,11,6,3,5,10,12,1,11,6,3,5,10,12,13,1,9,5,3,1,2,4,1,9,5,3,1,2,4,0,
  9,10,11,12,2,12,1,6,3,1,0,2,4,1,6,3,1,0,2,4,1,6,3,5,10,9,11,1,6,3,5,10,9,11,15,2,15,1,6,3,
  1,0,2,4,1,6,3,1,0,2,4,1,6,3,5,10,9,11,1,6,3,5,10,9,11,16,1,15,6,3,1,2,4,1,15,6,3,1,2,4,
  1,15,6,3,5,9,11,1,15,6,3,5,9,11,1,12,6,3,1,2,4,1,12,6,3,1,2,4,1,12,6,3,5,9,11,1,12,6,3,5,
  9,11,15,1,10,5,3,1,2,4,1,10,5,3,1,2,4,2,12,0,13,11,6,2,7,1,6,3,1,0,2,4,1,6,3,5,9,10,12,1,
  6,3,5,10,9,11,1,6,3,5,9,10,12,16,1,7,4,2,0,1,3,0,7,4,1,7,6,3,5,9,11,1,7,6,3,5,9,11,1,7,
  6,3,5,10,12,2,8,1,6,3,1,0,2,4,1,6,3,5,9,10,12,1,6,3,5,10,9,11,1,6,3,5,9,10,12,16,1,8,4,2,
  0,1,3,0,8,4,1,8,6,3,5,9,11,1,8,6,3,5,9,11,1,8,6,3,5,10,12,2,6,0,13,11,0,13,12,16,1,6,3,1,
  0,2,4,1,6,3,1,0,2,4,1,6,3,5,10,9,11,1,6,3,5,9,10,12,1,3,5,10,12,13,11,1,3,5,9,11,13,12,6,2,
  12,6,2,7,1,6,3,1,0,2,4,1,6,3,5,10,9,11,1,6,3,5,9,10,12,1,6,3,5,9,10,12,16,1,7,4,2,0,1,3,
  0,7,4,1,7,6,3,5,9,11,1,7,6,3,5,9,11,1,7,6,3,5,10,12,2,8,1,6,3,1,0,2,4,1,6,3,5,10,9,11,
  1,6,3,5,9,10,12,1,6,3,5,9,10,12,16,1,8,4,2,0,1,3,0,8,4,1,8,6,3,5,9,11,1,8,6,3,5,9,11,1,
  8,6,3,5,10,12,1,3,5,10,12,14,11,2,6,0,14,12,16,1,6,3,1,0,2,4,1,6,3,1,0,2,4,1,6,3,5,10,9,11,
  1,6,3,5,9,10,12,1,3,5,9,11,14,12,6,12,6,2,7,1,6,3,1,0,2,4,1,6,3,5,10,9,11,1,6,3,5,10,9,11,
  1,6,3,5,9,10,12,1,6,3,5,9,10,12,2,8,1,6,3,1,0,2,4,1,6,3,5,10,9,11,1,6,3,5,10,9,11,1,6,3,
  5,9,10,12,1,6,3,5,9,10,12,2,6,0,13,11,1,13,11,9,5,10,12,1,13,11,9,5,10,12,2,6,1,14,11,9,5,10,12,1,
  14,11,9,5,10,12,2,6,0,15,12,2,6]
private theorem hc_17_17 : checkStream 17 300 11 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[10,9,3],[3],[4],[4],[10,5],[9,5]] [[],[],[3],[4,2],[6,5,3],[8,7,6,4],[9,5,4],[9,5],[9,5],[8,7,6],[]] s_17_17 = some [] := by rfl
private lemma n_17_17 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[10,9,3],[3],[4],[4],[10,5],[9,5]] [[],[],[3],[4,2],[6,5,3],[8,7,6,4],[9,5,4],[9,5],[9,5],[8,7,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_17

private def s_17_18 : List Nat := [
  9,10,0,5,3,1,5,3,1,0,2,4,1,5,3,1,0,2,4,0,5,9,0,5,9,10,7,2,7,1,6,3,1,0,2,4,1,4,2,1,
  3,5,9,1,4,2,1,3,5,9,1,4,2,1,3,5,10,1,4,2,1,3,5,10,8,0,4,7,1,4,2,1,3,5,9,1,4,2,1,3,
  5,9,1,4,2,1,3,5,10,1,4,2,1,3,5,10,0,4,7,8,2,7,1,4,2,1,3,5,9,1,4,2,1,3,5,9,1,4,2,1,
  3,5,10,1,4,2,1,3,5,10,8,1,7,4,2,0,1,3,1,4,2,1,3,5,9,1,4,2,1,3,5,9,1,4,2,1,3,5,10,1,
  4,2,1,3,5,10,0,4,7,6,2,6,0,11,9,2,11,2,13,0,6,11,1,6,11,12,9,5,10,1,6,3,1,2,4,7,1,6,3,1,
  2,4,8,2,12,1,9,5,3,6,13,10,2,15,1,12,9,11,6,13,10,0,7,8,2,12,1,9,5,3,6,13,10,1,6,3,1,2,4,7,
  1,6,3,1,2,4,8,2,11,2,14,0,6,11,1,6,11,12,9,5,10,1,6,3,1,2,4,7,1,6,3,1,2,4,8,1,9,5,3,6,
  14,10,2,12,1,9,5,3,6,14,10,2,15,1,12,9,11,6,14,10,0,7,8,2,12,1,6,3,1,2,4,7,1,6,3,1,2,4,8,1,
  3,1,0,2,4,7,1,3,1,0,2,4,8,2,6,2,12,2,13,0,6,12,1,6,12,11,9,5,10,1,6,3,1,2,4,7,1,6,3,1,
  2,4,8,2,11,1,9,5,3,6,13,10,2,15,1,11,9,12,6,13,10,0,7,8,2,11,1,9,5,3,6,13,10,1,6,3,1,2,4,7,
  1,6,3,1,2,4,8,2,12,2,14,0,6,12,1,6,12,11,9,5,10,1,6,3,1,2,4,7,1,6,3,1,2,4,8,1,9,5,3,6,
  14,10,2,11,1,9,5,3,6,14,10,2,15,1,11,9,12,6,14,10,0,7,8,2,11,1,6,3,1,2,4,7,1,6,3,1,2,4,8,1,
  3,1,0,2,4,7,1,3,1,0,2,4,8,2,6,0,13,10,1,3,1,0,2,4,7,1,3,1,0,2,4,8,2,6,1,3,1,0,2,4,
  7,1,3,1,0,2,4,8,1,3,1,0,2,4,7,1,3,1,0,2,4,8,1,4,2,1,3,5,9,1,4,2,1,3,5,9,1,4,2,1,
  3,5,10,1,4,2,1,3,5,10,7,8,2,8,1,4,2,1,3,5,9,1,4,2,1,3,5,9,1,4,2,1,3,5,10,1,4,2,1,3,
  5,10,0,4,7,0,4,7,1,4,2,1,3,5,9,1,4,2,1,3,5,9,1,4,2,1,3,5,10,1,4,2,1,3,5,10,0,4,7,0,
  4,7]
private theorem hc_17_18 : checkStream 17 300 12 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[10,9,3],[3],[4],[4],[11,5],[5],[9]] [[],[],[3],[4,2],[6,5,3],[8,7,6,4],[9,5,4],[9,5],[9,5],[10,8,7,6],[9],[]] s_17_18 = some [] := by rfl
private lemma n_17_18 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[10,9,3],[3],[4],[4],[11,5],[5],[9]] [[],[],[3],[4,2],[6,5,3],[8,7,6,4],[9,5,4],[9,5],[9,5],[10,8,7,6],[9],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_18

private lemma n_17_19 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[10,9,3],[3],[4],[4],[5],[5]] [[],[],[3],[4,2],[6,5,3],[8,7,6,4],[5,4],[5],[5],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 9) (by omega) (by decide) (cs := [6,7,8,10]) rfl (
    StepProof.c4 5 3 rfl (
    StepProof.c8 5 3 1 0 2 4 rfl (
    StepProof.c8 5 3 1 0 2 4 rfl (
    StepProof.sub (fun hs' => n_17_17 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_18 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private lemma n_17_20 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 10 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[9,3],[3],[4],[4],[5]] [[],[],[3],[4,2],[6,5,3],[8,7,6,4],[5,4],[5],[5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_19 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_21 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 9 [[2,1],[3,2,0],[4,1,0],[6,5,1],[8,7,2],[3],[3],[4],[4]] [[],[],[3],[4,2],[6,5,3],[4],[4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [6,7,8]) rfl (
    StepProof.sub (fun hs' => n_17_14 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_15 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_16 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_20 hcard hdegr hdeg3 hno hs')
    )    )    ))

private lemma n_17_22 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[3,2,0],[4,1,0],[6,5,1],[7,2],[3],[3],[4]] [[],[],[3],[4,2],[6,5,3],[4],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_21 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_23 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 7 [[2,1],[3,2,0],[4,1,0],[6,5,1],[2],[3],[3]] [[],[],[3],[4,2],[3],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [5,6]) rfl (
    StepProof.sub (fun hs' => n_17_8 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_13 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_22 hcard hdegr hdeg3 hno hs')
    )    ))

private lemma n_17_24 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 6 [[2,1],[3,2,0],[4,1,0],[5,1],[2],[3]] [[],[],[3],[4,2],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_23 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_25 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 5 [[2,1],[3,2,0],[4,1,0],[1],[2]] [[],[],[3],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := [4]) rfl (
    StepProof.c4 1 2 rfl (
    StepProof.nil (fun _ _ hs' => n_17_24 hcard hdegr hdeg3 hno hs')
    ))

private lemma n_17_26 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 4 [[2,1],[3,2,0],[1,0],[1]] [[],[],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 2) (by omega) (by decide) (cs := [3]) rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_17_25 hcard hdegr hdeg3 hno hs')
    ))

private lemma n_17_27 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 3 [[2,1],[2,0],[1,0]] [[],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 1) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_26 hcard hdegr hdeg3 hno hs')
)

private def s_17_28 : List Nat := [
  5,0,3,4,6,0,2,5,7,1,5,2,0,1,4,6,7,8,1,6,4,1,3,5,7,1,6,4,1,3,5,7,8,9,2,9,1,7,5,3,
  4,6,8,1,7,5,3,4,6,8,10,1,7,5,3,4,6,8,1,7,5,3,4,6,8,0,7,9,13,1,9,7,5,2,6,8,1,9,7,5,
  2,6,8,0,9,10,13,14,1,10,7,5,2,6,8,1,10,7,5,2,6,8,2,14,0,15,13,2,14,1,7,5,3,4,6,8,1,7,5,3,
  4,6,8,9,10,1,7,5,3,4,6,8,1,7,5,3,4,6,8,0,7,9,0,7,9,10,11,2,11,1,8,6,2,5,7,9,1,8,6,2,
  5,7,9,1,8,6,2,5,7,10,1,8,6,2,5,7,10,1,8,6,2,5,7,9,1,8,6,2,5,7,9,1,8,6,2,5,7,10,1,8,
  6,2,5,7,10]
private theorem hc_17_28 : checkStream 17 300 7 [[2,1],[4,3,0],[6,5,0],[5,4,1],[6,3,1],[3,2],[4,2]] [[],[2],[4,3,1],[2],[5,2],[4],[]] s_17_28 = some [] := by rfl
private lemma n_17_28 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 7 [[2,1],[4,3,0],[6,5,0],[5,4,1],[6,3,1],[3,2],[4,2]] [[],[2],[4,3,1],[2],[5,2],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_28

private def s_17_29 : List Nat := [
  6,1,5,2,0,1,3,4,7,1,4,1,0,2,5,6,7,8,1,6,2,0,1,4,7,1,6,2,0,1,4,7,8,9,2,9,1,7,4,3,
  5,6,8,1,7,4,3,5,6,8,10,1,7,4,3,5,6,8,1,7,4,3,5,6,8,0,7,9,13,2,13,0,11,8,0,9,10,12,2,12,
  1,8,11,13,9,7,10,0,11,13,14,2,14,1,10,7,9,13,11,12,1,10,7,9,13,11,12,1,8,11,13,9,7,10,2,11,1,8,12,15,
  13,9,10,0,8,12,12,0,8,11,12,2,13,0,9,10,11,2,11,1,8,12,13,9,7,10,0,12,13,14,2,14,1,10,7,9,13,12,11,1,
  10,7,9,13,12,11,1,8,12,13,9,7,10,2,11,12,1,8,11,15,13,9,10,0,8,11,0,8,11,11,0,9,10,13,11,2,11,2,12,0,
  8,11,1,8,11,14,10,9,13,1,8,11,14,10,9,13,2,12,1,8,11,15,13,9,10,0,8,11,2,14,1,10,9,13,16,12,11,1,10,9,
  13,15,11,12,2,12,1,8,11,16,13,9,10,2,14,1,10,9,13,16,11,12,1,10,9,13,15,12,11,0,8,11,2,12,0,8,11,1,8,11,
  14,10,9,13,1,8,11,14,10,9,13,2,11,0,15,13,2,11,1,7,4,3,5,6,8,1,7,4,3,5,6,8,9,10,1,7,4,3,5,6,
  8,1,7,4,3,5,6,8,0,7,9,0,7,9,10,11,2,11,2,12,0,8,11,2,13,0,11,12,1,11,12,14,9,7,10,1,11,12,14,9,
  7,10,1,8,11,13,9,7,10,1,8,11,13,9,7,10,2,12,2,13,0,12,11,1,12,11,14,9,7,10,1,12,11,14,9,7,10,0,8,11,
  1,8,11,14,9,7,10,1,8,11,14,9,7,10,2,12,1,8,11,15,10,7,9,1,8,11,15,10,7,9,0,8,11,2,15,1,11,12,16,10,
  7,9,1,11,12,16,10,7,9,0,11,12,2,12,1,8,11,16,10,7,9,1,8,11,16,10,7,9,2,15,1,12,11,16,10,7,9,1,12,11,
  16,10,7,9,0,12,11,0,8,11,2,12,0,8,11,2,11,0,8,12,1,8,12,14,9,7,10,1,8,12,14,9,7,10,1,8,11,13,9,7,
  10,1,8,11,13,9,7,10,2,12,2,11,1,8,12,13,9,7,10,1,8,12,13,9,7,10,0,8,11,1,8,11,14,9,7,10,1,8,11,14,
  9,7,10,2,11,0,15,10,2,11]
private theorem hc_17_29 : checkStream 17 300 8 [[2,1],[4,3,0],[6,5,0],[5,4,1],[7,3,1],[6,3,2],[5,2],[4]] [[],[2],[4,3,1],[2],[6,5,2],[4],[4],[]] s_17_29 = some [] := by rfl
private lemma n_17_29 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[4,3,0],[6,5,0],[5,4,1],[7,3,1],[6,3,2],[5,2],[4]] [[],[2],[4,3,1],[2],[6,5,2],[4],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_29

private def s_17_30 : List Nat := [
  8,0,5,2,1,5,2,0,1,3,4,8,6,2,6,1,2,0,1,3,5,8,1,2,0,1,3,5,8,7,1,4,1,0,2,5,8,1,4,1,
  0,2,5,8,1,4,1,3,5,2,6,11,1,6,7,4,3,5,8,1,6,7,4,3,5,8,0,6,7,11,12,1,7,4,1,3,5,8,1,7,
  4,1,3,5,8,2,12,0,13,11,9,2,9,1,8,5,2,6,7,12,1,10,8,5,2,6,11,1,8,5,2,6,7,12,10,1,8,5,2,6,
  7,12,1,9,8,5,2,6,11,1,8,5,2,6,7,12,0,8,9,1,8,5,2,6,7,12,2,9,1,8,5,2,6,7,12,10,1,8,5,2,
  6,7,12,0,8,9,1,8,5,2,6,7,12,0,8,9,1,8,5,2,6,7,12,9,2,12,9,2,9,1,10,8,5,2,6,11,1,8,5,2,
  6,7,12,1,8,5,2,6,7,12,10,1,9,8,5,2,6,11,1,8,5,2,6,7,12,1,8,5,2,6,7,12,0,8,9,2,9,0,13,11,
  1,8,5,2,6,7,12,10,0,8,9,1,8,5,2,6,7,12,1,8,5,2,6,7,12,0,8,9,1,8,5,2,6,7,12,1,8,5,2,6,
  7,12,9,12,9,2,9,1,10,8,5,2,6,11,1,10,8,5,2,6,11,1,8,5,2,6,7,12,1,8,5,2,6,7,12,2,9,0,13,11,
  1,8,5,2,6,7,12,1,8,5,2,6,7,12,2,9,1,8,5,2,6,7,12,1,8,5,2,6,7,12,1,8,5,2,6,7,12,1,8,5,
  2,6,7,12,1,2,0,1,3,5,8,1,2,0,1,3,5,8,6,7,1,4,1,0,2,5,8,1,4,1,0,2,5,8,1,4,1,3,5,2,
  6,1,4,1,3,5,2,6,7,13,1,7,4,1,3,5,8,1,7,4,1,3,5,8,1,7,4,1,0,2,6,1,7,4,1,0,2,6,2,13,
  14,1,7,4,1,3,5,8,1,7,4,1,3,5,8,1,7,4,1,0,2,6,1,7,4,1,0,2,6,0,7,13,15,1,13,7,4,3,5,8,
  1,13,7,4,3,5,8,2,15,0,11,6,0,13,14,2,15,0,13,14,0,13,14,13,14,1,7,4,1,3,5,8,1,7,4,1,3,5,8,1,
  7,4,1,0,2,6,1,7,4,1,0,2,6,0,7,13,0,7,13]
private theorem hc_17_30 : checkStream 17 300 9 [[2,1],[4,3,0],[6,5,0],[5,4,1],[7,3,1],[8,3,2],[2],[4],[5]] [[],[2],[4,3,1],[2],[6,5,2],[7,6,4],[5,4],[5],[]] s_17_30 = some [] := by rfl
private lemma n_17_30 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 9 [[2,1],[4,3,0],[6,5,0],[5,4,1],[7,3,1],[8,3,2],[2],[4],[5]] [[],[2],[4,3,1],[2],[6,5,2],[7,6,4],[5,4],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_30

private lemma n_17_31 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[4,3,0],[6,5,0],[5,4,1],[7,3,1],[3,2],[2],[4]] [[],[2],[4,3,1],[2],[6,5,2],[4],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [6,7]) rfl (
    StepProof.sub (fun hs' => n_17_29 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 3 4 rfl (
    StepProof.nil (fun _ _ hs' => n_17_30 hcard hdegr hdeg3 hno hs')
    )    ))

private lemma n_17_32 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 7 [[2,1],[4,3,0],[6,5,0],[5,4,1],[3,1],[3,2],[2]] [[],[2],[4,3,1],[2],[2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [5,6]) rfl (
    StepProof.c4 1 3 rfl (
    StepProof.sub (fun hs' => n_17_28 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_31 hcard hdegr hdeg3 hno hs')
    )    ))

private def s_17_33 : List Nat := [
  5,0,4,3,6,0,2,5,7,1,5,2,0,1,3,6,7,8,1,6,3,1,4,5,7,1,6,3,1,4,5,7,8,9,2,9,1,7,5,4,
  3,6,8,1,7,5,4,3,6,8,10,1,7,5,4,3,6,8,1,7,5,4,3,6,8,0,7,9,13,1,9,7,5,2,6,8,1,9,7,5,
  2,6,8,0,9,10,13,14,1,10,7,5,2,6,8,1,10,7,5,2,6,8,2,14,0,15,13,2,14,1,7,5,4,3,6,8,1,7,5,4,
  3,6,8,9,10,1,7,5,4,3,6,8,1,7,5,4,3,6,8,0,7,9,0,7,9,10,11,2,11,1,8,6,2,5,7,9,1,8,6,2,
  5,7,9,1,8,6,2,5,7,10,1,8,6,2,5,7,10,1,8,6,2,5,7,9,1,8,6,2,5,7,9,1,8,6,2,5,7,10,1,8,
  6,2,5,7,10]
private theorem hc_17_33 : checkStream 17 300 7 [[2,1],[4,3,0],[6,5,0],[6,4,1],[5,3,1],[4,2],[3,2]] [[],[2],[4,3,1],[5,2],[2],[3],[]] s_17_33 = some [] := by rfl
private lemma n_17_33 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 7 [[2,1],[4,3,0],[6,5,0],[6,4,1],[5,3,1],[4,2],[3,2]] [[],[2],[4,3,1],[5,2],[2],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_33

private def s_17_34 : List Nat := [
  5,1,6,2,0,1,3,4,7,1,4,1,0,2,6,5,7,8,1,5,2,0,1,4,7,1,5,2,0,1,4,7,8,9,2,9,1,7,4,3,
  6,5,8,1,7,4,3,6,5,8,10,1,7,4,3,6,5,8,1,7,4,3,6,5,8,0,7,9,13,2,13,0,11,8,0,9,10,12,2,12,
  1,8,11,13,9,7,10,0,11,13,14,2,14,1,10,7,9,13,11,12,1,10,7,9,13,11,12,1,8,11,13,9,7,10,2,11,1,8,12,15,
  13,9,10,0,8,12,12,0,8,11,12,2,13,0,9,10,11,2,11,1,8,12,13,9,7,10,0,12,13,14,2,14,1,10,7,9,13,12,11,1,
  10,7,9,13,12,11,1,8,12,13,9,7,10,2,11,12,1,8,11,15,13,9,10,0,8,11,0,8,11,11,0,9,10,13,11,2,11,2,12,0,
  8,11,1,8,11,14,10,9,13,1,8,11,14,10,9,13,2,12,1,8,11,15,13,9,10,0,8,11,2,14,1,10,9,13,16,12,11,1,10,9,
  13,15,11,12,2,12,1,8,11,16,13,9,10,2,14,1,10,9,13,16,11,12,1,10,9,13,15,12,11,0,8,11,2,12,0,8,11,1,8,11,
  14,10,9,13,1,8,11,14,10,9,13,2,11,0,15,13,2,11,1,7,4,3,6,5,8,1,7,4,3,6,5,8,9,10,1,7,4,3,6,5,
  8,1,7,4,3,6,5,8,0,7,9,0,7,9,10,11,2,11,2,12,0,8,11,2,13,0,11,12,1,11,12,14,9,7,10,1,11,12,14,9,
  7,10,1,8,11,13,9,7,10,1,8,11,13,9,7,10,2,12,2,13,0,12,11,1,12,11,14,9,7,10,1,12,11,14,9,7,10,0,8,11,
  1,8,11,14,9,7,10,1,8,11,14,9,7,10,2,12,1,8,11,15,10,7,9,1,8,11,15,10,7,9,0,8,11,2,15,1,11,12,16,10,
  7,9,1,11,12,16,10,7,9,0,11,12,2,12,1,8,11,16,10,7,9,1,8,11,16,10,7,9,2,15,1,12,11,16,10,7,9,1,12,11,
  16,10,7,9,0,12,11,0,8,11,2,12,0,8,11,2,11,0,8,12,1,8,12,14,9,7,10,1,8,12,14,9,7,10,1,8,11,13,9,7,
  10,1,8,11,13,9,7,10,2,12,2,11,1,8,12,13,9,7,10,1,8,12,13,9,7,10,0,8,11,1,8,11,14,9,7,10,1,8,11,14,
  9,7,10,2,11,0,15,10,2,11]
private theorem hc_17_34 : checkStream 17 300 8 [[2,1],[4,3,0],[6,5,0],[6,4,1],[7,3,1],[6,2],[5,3,2],[4]] [[],[2],[4,3,1],[5,2],[6,5,2],[4,3],[4],[]] s_17_34 = some [] := by rfl
private lemma n_17_34 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[4,3,0],[6,5,0],[6,4,1],[7,3,1],[6,2],[5,3,2],[4]] [[],[2],[4,3,1],[5,2],[6,5,2],[4,3],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_34

private def s_17_35 : List Nat := [
  8,0,6,2,1,6,2,0,1,3,4,8,5,2,5,1,2,0,1,3,6,8,1,2,0,1,3,6,8,7,1,4,1,0,2,6,8,1,4,1,
  0,2,6,8,1,4,1,3,6,2,5,11,1,5,7,4,3,6,8,1,5,7,4,3,6,8,0,5,7,11,12,1,7,4,1,3,6,8,1,7,
  4,1,3,6,8,2,12,0,13,11,9,2,9,1,8,6,2,5,7,12,1,10,8,6,2,5,11,1,8,6,2,5,7,12,10,1,8,6,2,5,
  7,12,1,9,8,6,2,5,11,1,8,6,2,5,7,12,0,8,9,1,8,6,2,5,7,12,2,9,1,8,6,2,5,7,12,10,1,8,6,2,
  5,7,12,0,8,9,1,8,6,2,5,7,12,0,8,9,1,8,6,2,5,7,12,9,2,12,9,2,9,1,10,8,6,2,5,11,1,8,6,2,
  5,7,12,1,8,6,2,5,7,12,10,1,9,8,6,2,5,11,1,8,6,2,5,7,12,1,8,6,2,5,7,12,0,8,9,2,9,0,13,11,
  1,8,6,2,5,7,12,10,0,8,9,1,8,6,2,5,7,12,1,8,6,2,5,7,12,0,8,9,1,8,6,2,5,7,12,1,8,6,2,5,
  7,12,9,12,9,2,9,1,10,8,6,2,5,11,1,10,8,6,2,5,11,1,8,6,2,5,7,12,1,8,6,2,5,7,12,2,9,0,13,11,
  1,8,6,2,5,7,12,1,8,6,2,5,7,12,2,9,1,8,6,2,5,7,12,1,8,6,2,5,7,12,1,8,6,2,5,7,12,1,8,6,
  2,5,7,12,1,2,0,1,3,6,8,1,2,0,1,3,6,8,5,7,1,4,1,0,2,6,8,1,4,1,0,2,6,8,1,4,1,3,6,2,
  5,1,4,1,3,6,2,5,7,13,1,7,4,1,3,6,8,1,7,4,1,3,6,8,1,7,4,1,0,2,5,1,7,4,1,0,2,5,2,13,
  14,1,7,4,1,3,6,8,1,7,4,1,3,6,8,1,7,4,1,0,2,5,1,7,4,1,0,2,5,0,7,13,15,1,13,7,4,3,6,8,
  1,13,7,4,3,6,8,2,15,0,11,5,0,13,14,2,15,0,13,14,0,13,14,13,14,1,7,4,1,3,6,8,1,7,4,1,3,6,8,1,
  7,4,1,0,2,5,1,7,4,1,0,2,5,0,7,13,0,7,13]
private theorem hc_17_35 : checkStream 17 300 9 [[2,1],[4,3,0],[6,5,0],[6,4,1],[7,3,1],[2],[8,3,2],[4],[6]] [[],[2],[4,3,1],[5,2],[6,5,2],[6,4,3],[7,5,4],[6],[]] s_17_35 = some [] := by rfl
private lemma n_17_35 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 9 [[2,1],[4,3,0],[6,5,0],[6,4,1],[7,3,1],[2],[8,3,2],[4],[6]] [[],[2],[4,3,1],[5,2],[6,5,2],[6,4,3],[7,5,4],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_35

private lemma n_17_36 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[4,3,0],[6,5,0],[6,4,1],[7,3,1],[2],[3,2],[4]] [[],[2],[4,3,1],[5,2],[6,5,2],[4,3],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [5,7]) rfl (
    StepProof.sub (fun hs' => n_17_34 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 3 4 rfl (
    StepProof.nil (fun _ _ hs' => n_17_35 hcard hdegr hdeg3 hno hs')
    )    ))

private lemma n_17_37 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 7 [[2,1],[4,3,0],[6,5,0],[6,4,1],[3,1],[2],[3,2]] [[],[2],[4,3,1],[5,2],[2],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [5,6]) rfl (
    StepProof.sub (fun hs' => n_17_33 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_17_36 hcard hdegr hdeg3 hno hs')
    )    ))

private def s_17_38 : List Nat := [
  6,1,5,2,0,1,4,3,7,1,3,1,0,2,5,6,7,8,1,6,2,0,1,3,7,1,6,2,0,1,3,7,8,9,2,9,1,7,3,4,
  5,6,8,1,7,3,4,5,6,8,10,1,7,3,4,5,6,8,1,7,3,4,5,6,8,0,7,9,13,2,13,0,11,8,0,9,10,12,2,12,
  1,8,11,13,9,7,10,0,11,13,14,2,14,1,10,7,9,13,11,12,1,10,7,9,13,11,12,1,8,11,13,9,7,10,2,11,1,8,12,15,
  13,9,10,0,8,12,12,0,8,11,12,2,13,0,9,10,11,2,11,1,8,12,13,9,7,10,0,12,13,14,2,14,1,10,7,9,13,12,11,1,
  10,7,9,13,12,11,1,8,12,13,9,7,10,2,11,12,1,8,11,15,13,9,10,0,8,11,0,8,11,11,0,9,10,13,11,2,11,2,12,0,
  8,11,1,8,11,14,10,9,13,1,8,11,14,10,9,13,2,12,1,8,11,15,13,9,10,0,8,11,2,14,1,10,9,13,16,12,11,1,10,9,
  13,15,11,12,2,12,1,8,11,16,13,9,10,2,14,1,10,9,13,16,11,12,1,10,9,13,15,12,11,0,8,11,2,12,0,8,11,1,8,11,
  14,10,9,13,1,8,11,14,10,9,13,2,11,0,15,13,2,11,1,7,3,4,5,6,8,1,7,3,4,5,6,8,9,10,1,7,3,4,5,6,
  8,1,7,3,4,5,6,8,0,7,9,0,7,9,10,11,2,11,2,12,0,8,11,2,13,0,11,12,1,11,12,14,9,7,10,1,11,12,14,9,
  7,10,1,8,11,13,9,7,10,1,8,11,13,9,7,10,2,12,2,13,0,12,11,1,12,11,14,9,7,10,1,12,11,14,9,7,10,0,8,11,
  1,8,11,14,9,7,10,1,8,11,14,9,7,10,2,12,1,8,11,15,10,7,9,1,8,11,15,10,7,9,0,8,11,2,15,1,11,12,16,10,
  7,9,1,11,12,16,10,7,9,0,11,12,2,12,1,8,11,16,10,7,9,1,8,11,16,10,7,9,2,15,1,12,11,16,10,7,9,1,12,11,
  16,10,7,9,0,12,11,0,8,11,2,12,0,8,11,2,11,0,8,12,1,8,12,14,9,7,10,1,8,12,14,9,7,10,1,8,11,13,9,7,
  10,1,8,11,13,9,7,10,2,12,2,11,1,8,12,13,9,7,10,1,8,12,13,9,7,10,0,8,11,1,8,11,14,9,7,10,1,8,11,14,
  9,7,10,2,11,0,15,10,2,11]
private theorem hc_17_38 : checkStream 17 300 8 [[2,1],[4,3,0],[6,5,0],[7,4,1],[5,3,1],[6,4,2],[5,2],[3]] [[],[2],[4,3,1],[6,5,2],[2],[3],[3],[]] s_17_38 = some [] := by rfl
private lemma n_17_38 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[4,3,0],[6,5,0],[7,4,1],[5,3,1],[6,4,2],[5,2],[3]] [[],[2],[4,3,1],[6,5,2],[2],[3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_38

private def s_17_39 : List Nat := [
  8,0,5,2,1,5,2,0,1,4,3,8,6,2,6,1,2,0,1,4,5,8,1,2,0,1,4,5,8,7,1,3,1,0,2,5,8,1,3,1,
  0,2,5,8,1,3,1,4,5,2,6,11,1,6,7,3,4,5,8,1,6,7,3,4,5,8,0,6,7,11,12,1,7,3,1,4,5,8,1,7,
  3,1,4,5,8,2,12,0,13,11,9,2,9,1,8,5,2,6,7,12,1,10,8,5,2,6,11,1,8,5,2,6,7,12,10,1,8,5,2,6,
  7,12,1,9,8,5,2,6,11,1,8,5,2,6,7,12,0,8,9,1,8,5,2,6,7,12,2,9,1,8,5,2,6,7,12,10,1,8,5,2,
  6,7,12,0,8,9,1,8,5,2,6,7,12,0,8,9,1,8,5,2,6,7,12,9,2,12,9,2,9,1,10,8,5,2,6,11,1,8,5,2,
  6,7,12,1,8,5,2,6,7,12,10,1,9,8,5,2,6,11,1,8,5,2,6,7,12,1,8,5,2,6,7,12,0,8,9,2,9,0,13,11,
  1,8,5,2,6,7,12,10,0,8,9,1,8,5,2,6,7,12,1,8,5,2,6,7,12,0,8,9,1,8,5,2,6,7,12,1,8,5,2,6,
  7,12,9,12,9,2,9,1,10,8,5,2,6,11,1,10,8,5,2,6,11,1,8,5,2,6,7,12,1,8,5,2,6,7,12,2,9,0,13,11,
  1,8,5,2,6,7,12,1,8,5,2,6,7,12,2,9,1,8,5,2,6,7,12,1,8,5,2,6,7,12,1,8,5,2,6,7,12,1,8,5,
  2,6,7,12,1,2,0,1,4,5,8,1,2,0,1,4,5,8,6,7,1,3,1,0,2,5,8,1,3,1,0,2,5,8,1,3,1,4,5,2,
  6,1,3,1,4,5,2,6,7,13,1,7,3,1,4,5,8,1,7,3,1,4,5,8,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,13,
  14,1,7,3,1,4,5,8,1,7,3,1,4,5,8,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,13,15,1,13,7,3,4,5,8,
  1,13,7,3,4,5,8,2,15,0,11,6,0,13,14,2,15,0,13,14,0,13,14,13,14,1,7,3,1,4,5,8,1,7,3,1,4,5,8,1,
  7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,13,0,7,13]
private theorem hc_17_39 : checkStream 17 300 9 [[2,1],[4,3,0],[6,5,0],[7,4,1],[5,3,1],[8,4,2],[2],[3],[5]] [[],[2],[4,3,1],[6,5,2],[2],[7,6,3],[5,3],[5],[]] s_17_39 = some [] := by rfl
private lemma n_17_39 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 9 [[2,1],[4,3,0],[6,5,0],[7,4,1],[5,3,1],[8,4,2],[2],[3],[5]] [[],[2],[4,3,1],[6,5,2],[2],[7,6,3],[5,3],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_39

private lemma n_17_40 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[4,3,0],[6,5,0],[7,4,1],[5,3,1],[4,2],[2],[3]] [[],[2],[4,3,1],[6,5,2],[2],[3],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [6,7]) rfl (
    StepProof.sub (fun hs' => n_17_38 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 4 3 rfl (
    StepProof.nil (fun _ _ hs' => n_17_39 hcard hdegr hdeg3 hno hs')
    )    ))

private def s_17_41 : List Nat := [
  5,1,6,2,0,1,4,3,7,1,3,1,0,2,6,5,7,8,1,5,2,0,1,3,7,1,5,2,0,1,3,7,8,9,2,9,1,7,3,4,
  6,5,8,1,7,3,4,6,5,8,10,1,7,3,4,6,5,8,1,7,3,4,6,5,8,0,7,9,13,2,13,0,11,8,0,9,10,12,2,12,
  1,8,11,13,9,7,10,0,11,13,14,2,14,1,10,7,9,13,11,12,1,10,7,9,13,11,12,1,8,11,13,9,7,10,2,11,1,8,12,15,
  13,9,10,0,8,12,12,0,8,11,12,2,13,0,9,10,11,2,11,1,8,12,13,9,7,10,0,12,13,14,2,14,1,10,7,9,13,12,11,1,
  10,7,9,13,12,11,1,8,12,13,9,7,10,2,11,12,1,8,11,15,13,9,10,0,8,11,0,8,11,11,0,9,10,13,11,2,11,2,12,0,
  8,11,1,8,11,14,10,9,13,1,8,11,14,10,9,13,2,12,1,8,11,15,13,9,10,0,8,11,2,14,1,10,9,13,16,12,11,1,10,9,
  13,15,11,12,2,12,1,8,11,16,13,9,10,2,14,1,10,9,13,16,11,12,1,10,9,13,15,12,11,0,8,11,2,12,0,8,11,1,8,11,
  14,10,9,13,1,8,11,14,10,9,13,2,11,0,15,13,2,11,1,7,3,4,6,5,8,1,7,3,4,6,5,8,9,10,1,7,3,4,6,5,
  8,1,7,3,4,6,5,8,0,7,9,0,7,9,10,11,2,11,2,12,0,8,11,2,13,0,11,12,1,11,12,14,9,7,10,1,11,12,14,9,
  7,10,1,8,11,13,9,7,10,1,8,11,13,9,7,10,2,12,2,13,0,12,11,1,12,11,14,9,7,10,1,12,11,14,9,7,10,0,8,11,
  1,8,11,14,9,7,10,1,8,11,14,9,7,10,2,12,1,8,11,15,10,7,9,1,8,11,15,10,7,9,0,8,11,2,15,1,11,12,16,10,
  7,9,1,11,12,16,10,7,9,0,11,12,2,12,1,8,11,16,10,7,9,1,8,11,16,10,7,9,2,15,1,12,11,16,10,7,9,1,12,11,
  16,10,7,9,0,12,11,0,8,11,2,12,0,8,11,2,11,0,8,12,1,8,12,14,9,7,10,1,8,12,14,9,7,10,1,8,11,13,9,7,
  10,1,8,11,13,9,7,10,2,12,2,11,1,8,12,13,9,7,10,1,8,12,13,9,7,10,0,8,11,1,8,11,14,9,7,10,1,8,11,14,
  9,7,10,2,11,0,15,10,2,11]
private theorem hc_17_41 : checkStream 17 300 8 [[2,1],[4,3,0],[6,5,0],[7,4,1],[6,3,1],[6,2],[5,4,2],[3]] [[],[2],[4,3,1],[6,5,2],[5,2],[4,3],[3],[]] s_17_41 = some [] := by rfl
private lemma n_17_41 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[4,3,0],[6,5,0],[7,4,1],[6,3,1],[6,2],[5,4,2],[3]] [[],[2],[4,3,1],[6,5,2],[5,2],[4,3],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_41

private def s_17_42 : List Nat := [
  8,0,6,2,1,6,2,0,1,4,3,8,5,2,5,1,2,0,1,4,6,8,1,2,0,1,4,6,8,7,1,3,1,0,2,6,8,1,3,1,
  0,2,6,8,1,3,1,4,6,2,5,11,1,5,7,3,4,6,8,1,5,7,3,4,6,8,0,5,7,11,12,1,7,3,1,4,6,8,1,7,
  3,1,4,6,8,2,12,0,13,11,9,2,9,1,8,6,2,5,7,12,1,10,8,6,2,5,11,1,8,6,2,5,7,12,10,1,8,6,2,5,
  7,12,1,9,8,6,2,5,11,1,8,6,2,5,7,12,0,8,9,1,8,6,2,5,7,12,2,9,1,8,6,2,5,7,12,10,1,8,6,2,
  5,7,12,0,8,9,1,8,6,2,5,7,12,0,8,9,1,8,6,2,5,7,12,9,2,12,9,2,9,1,10,8,6,2,5,11,1,8,6,2,
  5,7,12,1,8,6,2,5,7,12,10,1,9,8,6,2,5,11,1,8,6,2,5,7,12,1,8,6,2,5,7,12,0,8,9,2,9,0,13,11,
  1,8,6,2,5,7,12,10,0,8,9,1,8,6,2,5,7,12,1,8,6,2,5,7,12,0,8,9,1,8,6,2,5,7,12,1,8,6,2,5,
  7,12,9,12,9,2,9,1,10,8,6,2,5,11,1,10,8,6,2,5,11,1,8,6,2,5,7,12,1,8,6,2,5,7,12,2,9,0,13,11,
  1,8,6,2,5,7,12,1,8,6,2,5,7,12,2,9,1,8,6,2,5,7,12,1,8,6,2,5,7,12,1,8,6,2,5,7,12,1,8,6,
  2,5,7,12,1,2,0,1,4,6,8,1,2,0,1,4,6,8,5,7,1,3,1,0,2,6,8,1,3,1,0,2,6,8,1,3,1,4,6,2,
  5,1,3,1,4,6,2,5,7,13,1,7,3,1,4,6,8,1,7,3,1,4,6,8,1,7,3,1,0,2,5,1,7,3,1,0,2,5,2,13,
  14,1,7,3,1,4,6,8,1,7,3,1,4,6,8,1,7,3,1,0,2,5,1,7,3,1,0,2,5,0,7,13,15,1,13,7,3,4,6,8,
  1,13,7,3,4,6,8,2,15,0,11,5,0,13,14,2,15,0,13,14,0,13,14,13,14,1,7,3,1,4,6,8,1,7,3,1,4,6,8,1,
  7,3,1,0,2,5,1,7,3,1,0,2,5,0,7,13,0,7,13]
private theorem hc_17_42 : checkStream 17 300 9 [[2,1],[4,3,0],[6,5,0],[7,4,1],[6,3,1],[2],[8,4,2],[3],[6]] [[],[2],[4,3,1],[6,5,2],[5,2],[6,4,3],[7,5,3],[6],[]] s_17_42 = some [] := by rfl
private lemma n_17_42 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 9 [[2,1],[4,3,0],[6,5,0],[7,4,1],[6,3,1],[2],[8,4,2],[3],[6]] [[],[2],[4,3,1],[6,5,2],[5,2],[6,4,3],[7,5,3],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_42

private lemma n_17_43 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[4,3,0],[6,5,0],[7,4,1],[6,3,1],[2],[4,2],[3]] [[],[2],[4,3,1],[6,5,2],[5,2],[4,3],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [5,7]) rfl (
    StepProof.sub (fun hs' => n_17_41 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 4 3 rfl (
    StepProof.nil (fun _ _ hs' => n_17_42 hcard hdegr hdeg3 hno hs')
    )    ))

private def s_17_44 : List Nat := [
  6,1,2,0,1,4,3,7,0,2,5,1,2,5,7,3,1,4,6,7,0,3,4,1,3,4,1,0,2,6,1,3,4,1,0,2,6,11,1,7,
  3,4,1,0,2,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,11,5,2,8,1,4,3,1,0,2,6,1,4,3,
  1,0,2,6,2,12,1,8,4,1,0,2,6,1,8,4,1,0,2,6,1,8,4,1,3,7,11,13,1,11,12,8,5,2,6,1,11,12,8,5,
  2,6,0,11,12,13,14,1,12,11,7,5,2,6,1,12,11,7,5,2,6,1,12,8,5,7,11,13,1,12,8,5,7,11,13,2,12,1,11,13,
  8,5,2,6,1,11,13,8,5,2,6,1,11,7,3,1,4,8,12,13,1,8,4,1,0,2,6,1,8,4,1,0,2,6,0,11,12,0,11,12,
  16,1,13,11,7,5,2,6,1,13,11,7,5,2,6,1,13,8,5,7,11,12,1,13,8,5,7,11,12,14,1,8,4,1,0,2,6,1,8,4,
  1,0,2,6,1,8,4,1,3,7,11,1,8,4,1,3,7,11,14,12,2,9,1,12,11,7,5,2,6,0,12,11,1,12,11,7,5,8,14,1,
  12,11,7,5,8,14,2,10,1,12,11,7,5,2,6,0,12,11,1,12,11,7,5,8,14,1,12,11,7,5,8,14,2,12,1,11,7,3,4,8,
  14,1,11,7,3,4,8,14,1,11,7,3,4,8,14,1,11,7,3,4,8,14,0,2,6,0,2,6,0,7,11,0,7,11,8,1,4,3,1,0,
  2,6,1,4,3,1,0,2,6,2,8,0,12,11,1,4,3,1,0,2,5,12,1,8,4,1,0,2,6,1,8,4,1,0,2,6,1,8,4,1,
  3,7,11,1,8,4,1,0,2,5,1,11,7,3,1,4,8,15,1,8,4,1,0,2,6,1,8,4,1,0,2,6,1,8,4,1,3,7,11,1,
  8,4,1,0,2,5,0,8,12,2,8,1,4,3,1,0,2,5,13,1,8,4,1,0,2,6,1,8,4,1,0,2,6,1,8,4,1,3,7,11,
  1,8,4,1,0,2,5,1,11,7,3,1,4,8,15,1,8,4,1,0,2,6,1,8,4,1,0,2,6,1,8,4,1,3,7,11,1,8,4,1,
  0,2,5,0,8,13,1,4,3,1,0,2,5,8,15,1,8,4,1,0,2,6,1,8,4,1,0,2,6,1,8,4,1,3,7,11,1,8,4,1,
  3,7,11,1,8,4,1,0,2,5,2,15]
private theorem hc_17_44 : checkStream 17 300 9 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[7,2],[2],[5,3],[4]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[4,3],[4,3],[4],[]] s_17_44 = some [] := by rfl
private lemma n_17_44 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 9 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[7,2],[2],[5,3],[4]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[4,3],[4,3],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_44

private def s_17_45 : List Nat := [
  5,1,2,0,1,4,3,7,1,2,6,7,3,1,4,5,7,0,3,4,1,3,4,1,0,2,5,1,3,4,1,0,2,5,11,1,7,3,4,1,
  0,2,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,11,6,2,8,1,4,3,1,0,2,5,1,4,3,1,0,2,
  5,2,12,1,8,4,1,0,2,5,1,8,4,1,0,2,5,1,8,4,1,3,7,11,13,1,11,12,8,6,2,5,1,11,12,8,6,2,5,0,
  11,12,13,14,1,12,11,7,6,2,5,1,12,11,7,6,2,5,1,12,8,6,7,11,13,1,12,8,6,7,11,13,2,12,1,11,13,8,6,2,
  5,1,11,13,8,6,2,5,1,11,7,3,1,4,8,12,13,1,8,4,1,0,2,5,1,8,4,1,0,2,5,0,11,12,0,11,12,16,1,13,
  11,7,6,2,5,1,13,11,7,6,2,5,1,13,8,6,7,11,12,1,13,8,6,7,11,12,14,1,8,4,1,0,2,5,1,8,4,1,0,2,
  5,1,8,4,1,3,7,11,1,8,4,1,3,7,11,14,12,2,9,1,12,11,7,6,2,5,0,12,11,1,12,11,7,6,8,14,1,12,11,7,
  6,8,14,2,10,1,12,11,7,6,2,5,0,12,11,1,12,11,7,6,8,14,1,12,11,7,6,8,14,2,12,1,11,7,3,4,8,14,1,11,
  7,3,4,8,14,1,11,7,3,4,8,14,1,11,7,3,4,8,14,0,2,5,0,2,5,0,7,11,0,7,11,8,1,4,3,1,0,2,5,1,
  4,3,1,0,2,5,2,8,0,12,11,1,4,3,1,0,2,6,12,1,8,4,1,0,2,5,1,8,4,1,0,2,5,1,8,4,1,3,7,11,
  1,8,4,1,0,2,6,1,11,7,3,1,4,8,15,1,8,4,1,0,2,5,1,8,4,1,0,2,5,1,8,4,1,3,7,11,1,8,4,1,
  0,2,6,0,8,12,2,8,1,4,3,1,0,2,6,13,1,8,4,1,0,2,5,1,8,4,1,0,2,5,1,8,4,1,3,7,11,1,8,4,
  1,0,2,6,1,11,7,3,1,4,8,15,1,8,4,1,0,2,5,1,8,4,1,0,2,5,1,8,4,1,3,7,11,1,8,4,1,0,2,6,
  0,8,13,1,4,3,1,0,2,6,8,15,1,8,4,1,0,2,5,1,8,4,1,0,2,5,1,8,4,1,3,7,11,1,8,4,1,3,7,11,
  1,8,4,1,0,2,6,2,15]
private theorem hc_17_45 : checkStream 17 300 9 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[2],[7,2],[6,3],[4]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[7,4,3],[4,3],[5,4],[]] s_17_45 = some [] := by rfl
private lemma n_17_45 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 9 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[2],[7,2],[6,3],[4]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[7,4,3],[4,3],[5,4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_45

private def s_17_46 : List Nat := [
  8,0,9,7,1,4,1,0,2,5,6,1,4,1,0,2,5,11,1,4,1,0,2,5,11,12,1,6,2,0,1,3,7,1,6,2,0,1,3,7,
  2,12,0,13,11,1,6,2,0,1,4,8,9,2,10,2,15,1,8,9,7,10,13,11,1,8,9,7,10,13,12,2,15,1,8,9,7,10,14,11,
  1,8,4,1,3,7,10,2,13,1,12,16,15,8,9,10,1,11,14,10,9,8,15,0,9,8,2,15,1,8,9,7,10,16,12,2,13,1,12,16,
  10,9,8,15,1,11,14,15,8,9,10,1,8,4,1,3,7,10,2,10,2,10,2,14,1,10,7,3,1,4,8,1,10,15,8,9,13,12,1,14,
  11,5,2,6,12,2,10,2,14,1,11,5,6,12,16,10,1,11,13,9,8,15,10,2,10,2,10,2,10,0,7,9,2,14,0,9,8,1,9,8,
  15,10,13,12,0,13,12,0,7,9,2,10,1,7,9,14,11,13,12,1,7,9,14,11,13,12,2,10,2,10,0,13,11,0,7,9,0,13,12,2,
  10,0,7,9,1,14,11,5,2,6,12,0,7,9,2,10,2,10,2,10,0,13,11,2,14,1,11,5,6,12,13,10,1,11,13,10,15,8,9,0,
  7,9,1,7,9,16,12,13,11,2,10,0,7,9,0,7,9,2,12,1,6,2,0,1,4,8,9,2,10,2,15,1,8,4,1,3,7,10,1,8,
  9,7,10,13,11,2,13,1,10,9,8,15,16,12,1,10,7,3,4,8,15,2,15,1,8,9,7,10,14,11,1,8,9,7,10,14,12,0,9,8,
  2,15,2,13,1,15,8,9,10,16,12,1,15,8,4,3,7,10,1,8,9,7,10,16,12,1,8,4,1,3,7,10,2,10,0,7,9,2,10,2,
  13,0,9,8,1,9,8,15,10,14,12,0,14,12,2,10,1,7,9,13,11,14,12,1,7,9,13,11,14,12,2,10,2,10,2,13,1,10,7,3,
  1,4,8,1,10,15,8,9,14,12,1,13,11,5,2,6,12,2,10,2,13,1,11,5,6,12,16,10,1,11,14,9,8,15,10,2,10,2,10,2,
  10,0,13,11,0,7,9,1,13,11,5,2,6,12,2,10,0,7,9,0,14,12,0,7,9,2,10,2,10,1,7,9,16,12,14,11,2,10,2,13,
  1,11,5,6,12,14,10,1,11,14,10,15,8,9,0,7,9,2,10,0,7,9,0,7,9,1,6,2,0,1,4,8,12]
private theorem hc_17_46 : checkStream 17 300 15 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[11,6,2],[12,5,2],[10,9,3],[9,4],[8,7],[7],[14,13,5],[6],[11],[11]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[10,9,8,7,4,3],[11,10,9,8,7,4,3],[8,6,5,4],[11,6,5,7],[11,6,5],[11,6,5],[12,10,9,8,6],[11],[],[]] s_17_46 = some [] := by rfl
private lemma n_17_46 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[11,6,2],[12,5,2],[10,9,3],[9,4],[8,7],[7],[14,13,5],[6],[11],[11]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[10,9,8,7,4,3],[11,10,9,8,7,4,3],[8,6,5,4],[11,6,5,7],[11,6,5],[11,6,5],[12,10,9,8,6],[11],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_46

private def s_17_47 : List Nat := [
  8,1,4,1,0,2,5,6,1,4,1,0,2,5,11,1,4,1,0,2,5,11,12,1,6,2,0,1,3,7,1,6,2,0,1,3,7,2,12,0,
  13,11,1,6,2,0,1,4,8,9,2,9,2,15,1,8,10,7,9,13,11,1,8,10,7,9,13,12,2,15,1,8,10,7,9,14,11,1,8,4,
  1,3,7,9,2,13,1,12,16,15,8,10,9,1,11,14,9,10,8,15,0,10,8,2,15,1,8,10,7,9,16,12,2,13,1,12,16,9,10,8,
  15,1,11,14,15,8,10,9,1,8,4,1,3,7,9,2,9,0,13,11,2,15,0,9,7,1,8,10,7,9,13,11,1,8,10,7,9,13,12,0,
  13,12,2,9,2,15,0,9,7,1,8,10,7,9,14,11,1,8,4,1,3,7,9,1,9,14,11,5,6,12,1,14,11,5,2,6,12,2,9,2,
  15,0,9,7,1,8,10,7,9,16,12,1,9,16,12,6,5,11,1,8,4,1,3,7,9,2,9,2,12,1,6,2,0,1,4,8,9,2,9,2,
  15,1,8,4,1,3,7,9,1,8,10,7,9,13,11,2,13,1,9,10,8,15,16,12,1,9,7,3,4,8,15,2,15,1,8,10,7,9,14,11,
  1,8,10,7,9,14,12,0,10,8,2,15,2,13,1,15,8,10,9,16,12,1,15,8,4,3,7,9,1,8,10,7,9,16,12,1,8,4,1,3,
  7,9,2,9,0,13,11,2,15,0,9,7,1,8,4,1,3,7,9,1,8,10,7,9,13,11,1,9,13,11,5,6,12,1,13,11,5,2,6,12,
  2,9,2,15,0,9,7,1,8,10,7,9,14,11,1,8,10,7,9,14,12,0,14,12,2,9,2,15,0,9,7,1,9,16,12,6,5,11,1,8,
  10,7,9,16,12,1,8,4,1,3,7,9,2,9,1,6,2,0,1,4,8,12]
private theorem hc_17_47 : checkStream 17 300 15 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[11,6,2],[12,5,2],[10,9,3],[10,4],[7],[8,7],[14,13,5],[6],[11],[11]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[10,9,8,7,4,3],[11,10,9,8,7,4,3],[8,6,5,4],[9,11,6,5,7],[8,11,6,5],[11,6,5],[12,10,9,8,6],[11],[],[]] s_17_47 = some [] := by rfl
private lemma n_17_47 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[11,6,2],[12,5,2],[10,9,3],[10,4],[7],[8,7],[14,13,5],[6],[11],[11]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[10,9,8,7,4,3],[11,10,9,8,7,4,3],[8,6,5,4],[9,11,6,5,7],[8,11,6,5],[11,6,5],[12,10,9,8,6],[11],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_47

private def s_17_48 : List Nat := [
  8,12,1,6,2,0,1,3,7,1,6,2,0,1,3,7,2,12,0,13,11,1,6,2,0,1,4,8,1,6,2,0,1,4,8,2,12,1,6,2,
  0,1,4,8,1,6,2,0,1,4,8,1,6,2,0,1,4,8,1,6,2,0,1,4,8]
private theorem hc_17_48 : checkStream 17 300 16 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[11,6,2],[12,5,2],[10,9,3],[15,4],[7],[7],[14,13,5],[6],[11],[11],[8]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[10,9,8,7,4,3],[11,10,9,8,7,4,3],[8,6,5,4],[14,13,12,10,9,11,6,5,7],[8,11,6,5],[8,11,6,5],[12,10,9,8,6],[8,11],[8],[8],[]] s_17_48 = some [] := by rfl
private lemma n_17_48 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 16 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[11,6,2],[12,5,2],[10,9,3],[15,4],[7],[7],[14,13,5],[6],[11],[11],[8]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[10,9,8,7,4,3],[11,10,9,8,7,4,3],[8,6,5,4],[14,13,12,10,9,11,6,5,7],[8,11,6,5],[8,11,6,5],[12,10,9,8,6],[8,11],[8],[8],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_48

private lemma n_17_49 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[11,6,2],[12,5,2],[10,9,3],[4],[7],[7],[14,13,5],[6],[11],[11]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[10,9,8,7,4,3],[11,10,9,8,7,4,3],[8,6,5,4],[11,6,5,7],[11,6,5],[11,6,5],[12,10,9,8,6],[11],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 8) (by omega) (by decide) (cs := [9,10,12,13,14]) rfl (
    StepProof.sub (fun hs' => n_17_46 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_47 hcard hdegr hdeg3 hno hs') (
    StepProof.c8 4 1 0 2 5 6 rfl (
    StepProof.c8 4 1 0 2 5 11 rfl (
    StepProof.c8 4 1 0 2 5 11 rfl (
    StepProof.nil (fun _ _ hs' => n_17_48 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_17_50 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[11,6,2],[12,5,2],[10,9,3],[4],[7],[7],[13,5],[6],[11]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[10,9,8,7,4,3],[11,10,9,8,7,4,3],[8,6,5,4],[11,6,5,7],[11,6,5],[11,6,5],[12,10,9,8,6],[11],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 11) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_49 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_51 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[11,6,2],[12,5,2],[10,9,3],[4],[7],[7],[5],[6]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[10,9,8,7,4,3],[11,10,9,8,7,4,3],[8,6,5,4],[6,5,7],[6,5],[6,5],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 11) (by omega) (by decide) (cs := [8,9,10,12]) rfl (
    StepProof.c8 5 2 0 1 3 4 rfl (
    StepProof.c8 5 2 0 1 3 7 rfl (
    StepProof.c8 5 2 0 1 3 7 rfl (
    StepProof.c4 5 6 rfl (
    StepProof.nil (fun _ _ hs' => n_17_50 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private lemma n_17_52 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[11,6,2],[5,2],[10,9,3],[4],[7],[7],[5]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[10,9,8,7,4,3],[7,4,3],[8,6,5,4],[5,7],[5],[5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [8,9,10,11]) rfl (
    StepProof.c8 5 2 0 1 3 4 rfl (
    StepProof.c8 2 0 1 4 3 7 rfl (
    StepProof.c8 2 0 1 4 3 7 rfl (
    StepProof.c4 2 5 rfl (
    StepProof.nil (fun _ _ hs' => n_17_51 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private lemma n_17_53 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[6,2],[5,2],[10,9,3],[4],[7],[7]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[7,4,3],[7,4,3],[8,6,5,4],[7],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [8,9,10]) rfl (
    StepProof.c8 6 2 0 1 3 4 rfl (
    StepProof.c8 2 0 1 4 3 7 rfl (
    StepProof.c8 2 0 1 4 3 7 rfl (
    StepProof.nil (fun _ _ hs' => n_17_52 hcard hdegr hdeg3 hno hs')
    )    )    ))

private def s_17_54 : List Nat := [
  5,1,2,0,1,4,3,7,1,2,0,1,4,3,7,6,0,2,5,1,2,0,1,4,3,7,1,2,0,1,4,3,7,0,2,5,6,8,1,5,
  2,0,1,3,7,1,5,2,0,1,3,7,1,4,3,1,0,2,5,1,4,3,1,0,2,6,1,4,3,1,0,2,6,9,2,9,1,7,3,1,
  0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,10,7,3,1,4,8,10,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,
  7,3,1,0,2,6,1,9,7,3,1,4,8,0,7,9,14,0,8,5,1,8,4,1,0,2,6,1,8,4,1,0,2,6,1,8,4,1,3,7,
  9,1,8,4,1,3,7,10,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,9,10,1,7,3,1,0,2,5,1,
  7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,9,0,7,9,10,9,10,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,
  0,2,6,2,10,0,7,9,0,7,9,0,7,9,0,7,9]
private theorem hc_17_54 : checkStream 17 300 11 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[8,2],[2],[10,9,3],[5,4],[7],[7]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[6,7,4,3],[5,7,4,3],[8,6,5,4],[7],[],[]] s_17_54 = some [] := by rfl
private lemma n_17_54 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[8,2],[2],[10,9,3],[5,4],[7],[7]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[6,7,4,3],[5,7,4,3],[8,6,5,4],[7],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_54

private def s_17_55 : List Nat := [
  5,6,2,6,1,2,0,1,4,3,7,1,2,0,1,4,3,7,0,2,5,0,2,5,8,1,6,2,0,1,3,7,1,6,2,0,1,3,7,1,
  4,3,1,0,2,5,1,4,3,1,0,2,5,1,4,3,1,0,2,6,9,2,9,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,
  1,0,2,6,1,10,7,3,1,4,8,10,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,9,7,3,1,4,8,
  0,7,9,14,1,8,4,1,0,2,5,1,8,4,1,0,2,5,0,8,6,1,8,4,1,3,7,9,1,8,4,1,3,7,10,1,7,3,1,0,
  2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,9,10,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,
  0,7,9,0,7,9,10,9,10,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,10,0,7,9,0,7,9,0,7,
  9,0,7,9,1,2,0,1,4,3,7,1,2,0,1,4,3,7,0,2,5,0,2,5,6,8,2,8,0,9,7,1,4,3,1,0,2,5,1,4,
  3,1,0,2,5,1,4,3,1,0,2,6,1,4,3,1,0,2,6,9,2,10,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,
  0,2,6,1,7,3,1,0,2,6,0,9,8,15,1,8,4,1,0,2,5,1,8,4,1,0,2,5,1,8,4,1,0,2,6,1,8,4,1,0,
  2,6,1,8,4,1,3,7,10,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,10,1,
  7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,9,10,10,1,7,3,1,0,2,5,1,
  7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,10,0,7,9,0,7,9,2,8,1,4,3,1,0,2,5,1,4,3,
  1,0,2,5,1,4,3,1,0,2,6,1,4,3,1,0,2,6,9,2,9,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,
  2,6,1,7,3,1,0,2,6,0,10,8,15,1,8,4,1,0,2,5,1,8,4,1,0,2,5,1,8,4,1,0,2,6,1,8,4,1,0,2,
  6,1,8,4,1,3,7,9,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,9,10,1,
  7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,9,0,7,9,9,1,4,3,1,0,2,
  5,1,4,3,1,0,2,5,1,4,3,1,0,2,6,1,4,3,1,0,2,6,8,9,2,9,1,7,3,1,0,2,5,1,7,3,1,0,2,5,
  1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,10,7,3,1,4,8,1,10,7,3,1,4,8,1,7,3,1,0,2,5,1,7,3,1,0,
  2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,9,0,15,8,2,9]
private theorem hc_17_55 : checkStream 17 300 12 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[11,2],[2],[10,9,3],[4],[7],[7],[5]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[10,9,8,6,7,4,3],[5,7,4,3],[8,6,5,4],[5,7],[5],[5],[]] s_17_55 = some [] := by rfl
private lemma n_17_55 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[11,2],[2],[10,9,3],[4],[7],[7],[5]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[10,9,8,6,7,4,3],[5,7,4,3],[8,6,5,4],[5,7],[5],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_55

private lemma n_17_56 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[2],[2],[10,9,3],[4],[7],[7]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[7,4,3],[7,4,3],[8,6,5,4],[7],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [6,8,9,10]) rfl (
    StepProof.sub (fun hs' => n_17_53 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_54 hcard hdegr hdeg3 hno hs') (
    StepProof.c8 2 0 1 4 3 7 rfl (
    StepProof.c8 2 0 1 4 3 7 rfl (
    StepProof.nil (fun _ _ hs' => n_17_55 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private lemma n_17_57 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 10 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[2],[2],[9,3],[4],[7]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[7,4,3],[7,4,3],[8,6,5,4],[7],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_56 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_58 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 9 [[2,1],[4,3,0],[6,5,0],[7,4,1],[8,3,1],[2],[2],[3],[4]] [[],[2],[4,3,1],[6,5,2],[7,6,5,2],[4,3],[4,3],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [5,6,8]) rfl (
    StepProof.sub (fun hs' => n_17_44 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_45 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 3 4 rfl (
    StepProof.nil (fun _ _ hs' => n_17_57 hcard hdegr hdeg3 hno hs')
    )    )    ))

private lemma n_17_59 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[4,3,0],[6,5,0],[7,4,1],[3,1],[2],[2],[3]] [[],[2],[4,3,1],[6,5,2],[2],[3],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [5,6,7]) rfl (
    StepProof.sub (fun hs' => n_17_40 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_43 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_17_58 hcard hdegr hdeg3 hno hs')
    )    )    ))

private lemma n_17_60 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 7 [[2,1],[4,3,0],[6,5,0],[4,1],[3,1],[2],[2]] [[],[2],[4,3,1],[2],[2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := [5,6]) rfl (
    StepProof.sub (fun hs' => n_17_32 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_37 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_59 hcard hdegr hdeg3 hno hs')
    )    ))

private def s_17_61 : List Nat := [
  4,0,1,3,7,2,6,0,2,5,1,2,5,7,3,1,4,7,1,3,1,0,2,6,4,1,5,2,0,1,4,6,8,0,4,6,1,4,1,0,
  2,5,7,8,9,1,6,2,0,1,3,7,1,6,2,0,1,4,8,1,6,2,0,1,4,8,9,10,1,7,5,2,6,4,8,1,7,5,2,6,
  4,8,1,7,3,1,4,6,9,1,7,3,1,4,6,9,10,15,1,10,7,3,1,4,8,1,10,7,3,1,4,8,1,10,7,5,2,6,9,1,
  10,7,5,2,6,9,2,15,1,3,5,2,0,1,4,1,3,1,0,2,6,4,7,5,2,8,1,4,6,2,5,3,7,1,4,6,2,5,3,7,
  8,9,2,9,1,7,3,5,6,4,8,1,7,3,5,6,4,8,10,1,7,3,5,6,4,8,1,7,3,5,6,4,8,0,7,9,13,1,9,7,
  3,1,4,8,1,9,7,3,1,4,8,0,9,10,13,14,1,10,7,3,1,4,8,1,10,7,3,1,4,8,2,14,0,15,13,2,14,1,7,3,
  5,6,4,8,1,7,3,5,6,4,8,9,10,1,7,3,5,6,4,8,1,7,3,5,6,4,8,0,7,9,0,7,9,10,11,2,11,1,8,4,
  1,3,7,9,1,8,4,1,3,7,9,1,8,4,1,3,7,10,1,8,4,1,3,7,10,1,8,4,1,3,7,9,1,8,4,1,3,7,9,1,
  8,4,1,3,7,10,1,8,4,1,3,7,10,1,3,1,0,2,6,4,0,3,7,0,3,7,11,0,5,2,2,6,1,2,0,1,3,5,11,1,
  4,8,11,5,3,7,1,4,8,11,5,3,7,8,1,4,6,2,5,3,7,1,4,6,2,5,3,7,0,4,6,11,1,5,2,0,1,3,7,1,
  5,2,0,1,3,7,1,5,2,0,1,4,6,1,5,2,0,1,4,8,12,1,6,2,0,1,3,7,1,6,2,0,1,3,7,1,6,2,0,1,
  4,8,1,6,4,1,3,5,11,12,9,2,9,1,10,7,3,1,4,8,1,7,3,1,4,8,11,1,7,3,1,4,6,12,1,7,3,1,4,6,
  12,2,9,1,7,3,1,4,8,11,1,7,3,1,4,6,12,1,7,3,1,4,6,12,1,7,3,1,4,8,11,1,7,3,1,4,6,12,1,7,
  3,1,4,6,12,1,5,2,0,1,3,7,1,5,2,0,1,3,7,11,8,2,8,1,4,6,2,5,3,7,1,4,6,2,5,3,7,1,4,1,
  0,2,5,11,1,4,1,0,2,5,11,14,1,8,6,2,5,3,7,1,8,6,2,5,3,7,1,8,4,1,3,5,11,1,8,4,1,3,5,11,
  14,15,1,14,8,4,1,3,7,1,14,8,4,1,3,7,1,14,8,6,2,5,11,1,14,8,6,2,5,11,2,15,1,4,6,2,5,3,7,1,
  4,6,2,5,3,7,1,4,1,0,2,5,11,1,4,1,0,2,5,11,8,6,2,9,1,6,2,0,1,3,7,1,6,4,1,3,5,11,1,6,
  4,1,3,5,11,1,6,2,0,1,4,8,1,6,2,0,1,4,8,10,1,7,9,6,2,5,11,1,7,9,6,2,5,11,2,10,0,14,8,0,
  7,9,2,10,0,7,9,0,7,9,2,10,1,6,2,0,1,3,7,1,6,4,1,3,5,11,1,6,4,1,3,5,11,1,6,2,0,1,4,8,
  1,6,2,0,1,4,8,9,1,7,10,6,2,5,11,1,7,10,6,2,5,11,2,9,0,14,8,0,7,10,2,9,0,7,10,0,7,10,1,2,
  0,1,3,5,11,1,2,0,1,3,5,11,0,4,8,0,4,8,16,1,6,2,0,1,3,7,1,6,2,0,1,3,7,1,6,4,1,3,5,11,
  1,6,4,1,3,5,11,1,6,2,0,1,4,8,1,6,2,0,1,4,8]
private theorem hc_17_61 : checkStream 17 300 8 [[2,1],[4,3,0],[6,5,0],[7,5,1],[6,1],[3,2],[4,2],[3]] [[],[2],[4,3,1],[6,4,2],[5,3,2],[4],[3],[]] s_17_61 = some [] := by rfl
private lemma n_17_61 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[4,3,0],[6,5,0],[7,5,1],[6,1],[3,2],[4,2],[3]] [[],[2],[4,3,1],[6,4,2],[5,3,2],[4],[3],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_61

private def s_17_62 : List Nat := [
  6,0,2,5,1,2,5,7,3,1,4,1,2,5,7,3,1,4,6,7,1,3,5,2,0,1,4,1,3,5,2,0,1,4,1,5,3,1,0,2,
  6,1,5,3,1,0,2,6,12,1,7,5,2,0,1,4,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,12,8,2,
  8,1,4,1,3,5,2,6,1,4,1,3,5,2,6,1,4,1,3,5,7,12,1,4,1,3,5,7,12,9,1,4,1,3,5,2,6,1,4,1,
  3,5,2,6,1,4,1,3,5,7,12,1,4,1,3,5,7,12,0,4,8,15,1,8,4,1,0,2,6,1,8,4,1,0,2,6,1,8,4,1,
  3,7,12,1,8,4,1,3,7,12,0,8,9,1,4,1,3,5,2,6,1,4,1,3,5,2,6,1,4,1,3,5,7,12,1,4,1,3,5,7,
  12,8,9,1,4,1,3,5,2,6,1,4,1,3,5,2,6,1,4,1,3,5,7,12,1,4,1,3,5,7,12,0,4,8,0,4,8]
private theorem hc_17_62 : checkStream 17 300 10 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[7,3,2],[2],[5,3],[4],[4]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[4],[4,3],[4],[],[]] s_17_62 = some [] := by rfl
private lemma n_17_62 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 10 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[7,3,2],[2],[5,3],[4],[4]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[4],[4,3],[4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_62

private def s_17_63 : List Nat := [
  5,0,3,7,1,2,6,7,3,1,4,1,2,6,7,3,1,4,7,1,3,5,2,0,1,4,1,3,5,2,0,1,4,0,3,5,11,2,11,1,
  6,2,5,3,1,4,1,6,2,5,3,1,4,1,6,2,0,1,3,5,12,1,11,6,2,0,1,4,1,11,6,2,0,1,4,2,10,1,12,11,
  7,3,1,4,1,12,11,7,3,1,4,12,1,11,6,7,3,5,10,13,1,10,5,2,0,1,4,1,10,5,2,0,1,4,0,10,12,13,8,2,
  8,1,4,1,3,5,10,12,1,4,1,3,5,10,13,1,4,1,3,5,10,13,1,4,1,3,5,10,12,1,4,1,3,5,10,13,1,4,1,3,
  5,10,13,12,13,1,12,11,7,3,1,4,1,12,11,7,3,1,4,1,12,11,6,7,3,5,2,13,14,1,12,11,7,3,1,4,1,12,11,7,
  3,1,4,1,12,11,6,7,3,5,0,12,13,10,2,10,0,8,4,1,5,2,6,11,12,13,1,5,2,6,11,12,14,2,10,1,5,2,6,11,
  12,13,1,5,2,6,11,12,14,1,5,2,6,11,12,13,1,5,2,6,11,12,14,13,14,1,12,11,7,3,1,4,1,12,11,7,3,1,4,1,
  12,11,6,7,3,5,0,12,13,0,12,13,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,3,1,0,2,5,11,6,2,8,1,6,2,
  5,3,1,4,1,6,2,0,1,3,5,1,6,2,5,3,7,11,1,6,2,5,3,7,11,14,0,8,4,1,8,4,1,0,2,5,1,8,4,1,
  3,7,11,1,8,4,1,3,7,11,14,10,1,5,3,7,6,8,4,2,10,0,12,11,1,5,3,1,4,8,14,1,5,3,1,4,8,14,2,10,
  1,5,3,1,4,8,14,1,5,3,1,4,8,14,1,5,3,1,4,8,14,1,5,3,1,4,8,14,2,9,1,6,2,5,3,1,4,1,6,2,
  0,1,3,5,1,6,2,5,3,7,11,1,6,2,5,3,7,11,14,0,9,4,1,9,4,1,0,2,5,1,9,4,1,3,7,11,1,9,4,1,
  3,7,11,14,10,1,5,3,7,6,9,4,2,10,0,12,11,1,5,3,1,4,9,14,1,5,3,1,4,9,14,2,10,1,5,3,1,4,9,14,
  1,5,3,1,4,9,14,1,5,3,1,4,9,14,1,5,3,1,4,9,14,0,2,5,0,7,11,0,7,11,14,1,6,2,5,3,1,4,1,6,
  2,5,3,1,4,1,6,2,0,1,3,5,1,6,2,5,3,7,11,1,6,2,5,3,7,11,14,8,2,8,1,9,4,1,0,2,5,1,9,4,
  1,3,7,11,1,9,4,1,3,7,11,1,4,1,0,2,6,14,1,4,1,0,2,6,14,2,8,1,10,5,2,6,7,11,1,10,5,2,6,7,
  11,1,4,1,0,2,6,14,1,4,1,0,2,6,14,2,8,0,12,11,1,4,1,0,2,6,14,1,4,1,0,2,6,14,2,8,1,4,1,0,
  2,6,14,1,4,1,0,2,6,14,1,4,1,0,2,6,14,1,4,1,0,2,6,14]
private theorem hc_17_63 : checkStream 17 300 10 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[3,2],[7,2],[6,3],[4],[4]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[7,4],[4,3],[5,4],[],[]] s_17_63 = some [] := by rfl
private lemma n_17_63 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 10 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[3,2],[7,2],[6,3],[4],[4]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[7,4],[4,3],[5,4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_63

private def s_17_64 : List Nat := [
  6,2,8,1,6,2,5,3,1,4,1,6,2,0,1,3,7,1,6,2,0,1,3,7,9,1,4,8,6,5,3,7,1,4,8,6,5,3,7,0,
  4,8,9,12,1,8,6,2,5,3,7,1,8,6,2,5,3,7,2,12,0,13,9,10,2,10,1,7,3,1,4,8,12,1,11,7,3,1,4,9,
  1,7,3,1,4,8,12,11,1,7,3,1,4,8,12,1,10,7,3,1,4,9,1,7,3,1,4,8,12,0,7,10,1,7,3,1,4,8,12,2,
  10,1,7,3,1,4,8,12,11,1,7,3,1,4,8,12,0,7,10,1,7,3,1,4,8,12,0,7,10,1,7,3,1,4,8,12,10,2,12,10,
  2,10,1,11,7,3,1,4,9,1,7,3,1,4,8,12,1,7,3,1,4,8,12,11,1,10,7,3,1,4,9,1,7,3,1,4,8,12,1,7,
  3,1,4,8,12,0,7,10,2,10,0,13,9,1,7,3,1,4,8,12,11,0,7,10,1,7,3,1,4,8,12,1,7,3,1,4,8,12,0,7,
  10,1,7,3,1,4,8,12,1,7,3,1,4,8,12,10,12,10,2,10,1,11,7,3,1,4,9,1,11,7,3,1,4,9,1,7,3,1,4,8,
  12,1,7,3,1,4,8,12,2,10,0,13,9,1,7,3,1,4,8,12,1,7,3,1,4,8,12,2,10,1,7,3,1,4,8,12,1,7,3,1,
  4,8,12,1,7,3,1,4,8,12,1,7,3,1,4,8,12,2,8,1,4,1,0,2,5,6,1,4,9,6,5,3,7,1,4,9,6,5,3,7,
  8,9,1,6,2,0,1,3,7,1,6,2,0,1,3,7,0,4,8,0,4,8,14,1,9,6,2,5,3,7,1,9,6,2,5,3,7,2,14,0,
  12,8,10,2,10,1,7,3,1,4,9,14,1,11,7,3,1,4,8,1,7,3,1,4,9,14,11,1,7,3,1,4,9,14,1,10,7,3,1,4,
  8,1,7,3,1,4,9,14,0,7,10,1,7,3,1,4,9,14,2,10,1,7,3,1,4,9,14,11,1,7,3,1,4,9,14,0,7,10,1,7,
  3,1,4,9,14,0,7,10,1,7,3,1,4,9,14,10,2,14,10,2,10,1,11,7,3,1,4,8,1,7,3,1,4,9,14,1,7,3,1,4,
  9,14,11,1,10,7,3,1,4,8,1,7,3,1,4,9,14,1,7,3,1,4,9,14,0,7,10,2,10,0,12,8,1,7,3,1,4,9,14,11,
  0,7,10,1,7,3,1,4,9,14,1,7,3,1,4,9,14,0,7,10,1,7,3,1,4,9,14,1,7,3,1,4,9,14,10,14,10,2,10,1,
  11,7,3,1,4,8,1,11,7,3,1,4,8,1,7,3,1,4,9,14,1,7,3,1,4,9,14,2,10,0,12,8,1,7,3,1,4,9,14,1,
  7,3,1,4,9,14,2,10,1,7,3,1,4,9,14,1,7,3,1,4,9,14,1,7,3,1,4,9,14,1,7,3,1,4,9,14,1,5,2,0,
  1,3,7,1,5,2,0,1,3,7,12,1,6,2,5,3,1,4,1,6,2,5,3,1,4,1,6,2,0,1,3,7,1,6,2,0,1,3,7,12,
  13,1,12,6,2,0,1,4,1,12,6,2,0,1,4,1,12,6,2,5,3,7,1,12,6,2,5,3,7,2,13,14,1,12,6,2,0,1,4,1,
  12,6,2,0,1,4,1,12,6,2,5,3,7,1,12,6,2,5,3,7,0,12,13,15,2,15,0,8,4,1,13,12,6,5,3,7,1,13,12,6,
  5,3,7,0,13,14,2,15,1,13,12,6,5,3,7,1,13,12,6,5,3,7,0,13,14,1,13,12,6,5,3,7,1,13,12,6,5,3,7,0,
  13,14,13,14,1,12,6,2,0,1,4,1,12,6,2,0,1,4,1,12,6,2,5,3,7,1,12,6,2,5,3,7,0,12,13,0,12,13]
private theorem hc_17_64 : checkStream 17 300 12 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[6,3,2],[5,2],[11,10,3],[4],[4],[7],[7]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[7,4],[7,4,3],[9,8,6,5,4],[7],[7],[],[]] s_17_64 = some [] := by rfl
private lemma n_17_64 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[6,3,2],[5,2],[11,10,3],[4],[4],[7],[7]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[7,4],[7,4,3],[9,8,6,5,4],[7],[7],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_64

private def s_17_65 : List Nat := [
  8,0,5,2,2,6,1,2,0,1,3,5,8,2,6,0,10,7,9,1,4,1,3,5,2,6,1,8,5,2,6,10,7,1,4,1,3,5,2,6,
  10,1,6,2,0,1,3,7,1,7,3,1,0,2,6,1,6,2,0,1,4,9,11,1,7,3,1,0,2,6,1,7,3,1,4,8,9,0,7,10,
  11,12,1,6,2,0,1,4,9,0,6,10,1,6,2,5,3,7,11,1,6,2,5,3,7,11,2,6,9,1,8,5,2,6,11,7,1,4,1,3,
  5,2,6,1,4,1,3,5,2,6,10,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,4,8,9,10,11,1,7,3,1,0,2,
  6,1,6,2,0,1,4,9,0,7,10,0,7,10,12,1,6,2,0,1,4,9,1,6,2,5,3,7,10,1,6,2,5,3,7,10,0,6,11,6,
  12,1,6,2,0,1,4,8,1,6,2,0,1,3,7,1,6,2,0,1,3,7,2,12,13,1,6,2,0,1,4,8,1,6,2,0,1,3,7,1,
  6,2,0,1,3,7,0,6,12,14,1,12,6,2,0,1,4,1,12,6,2,5,3,7,1,12,6,2,5,3,7,0,12,13,14,12,13,1,6,2,
  0,1,4,8,1,6,2,0,1,3,7,1,6,2,0,1,3,7,0,6,12,0,6,12,13,1,5,2,0,1,3,7,1,5,2,0,1,3,7,12,
  1,8,4,1,3,5,2,0,8,4,2,10,1,12,8,4,1,0,2,1,12,8,5,3,1,4,1,12,8,4,1,3,7,12,0,10,7,1,8,4,
  1,3,7,10,13,1,10,7,3,1,0,2,1,10,7,3,5,8,4,0,10,7,0,10,12,13,6,2,6,1,2,5,8,12,10,7,1,2,0,1,
  4,8,12,1,2,5,3,7,10,13,1,2,5,3,7,10,13,1,2,5,8,12,10,7,1,2,0,1,4,8,12,1,2,5,3,7,10,13,1,2,
  5,3,7,10,13,2,11,1,12,8,4,1,0,2,1,12,8,5,3,1,4,1,12,8,4,1,3,7,12,1,8,4,1,3,7,11,13,1,11,7,
  3,1,0,2,1,11,7,3,5,8,4,0,11,7,0,11,12,13,6,2,6,1,2,5,8,12,11,7,1,2,0,1,4,8,12,1,2,5,3,7,
  11,13,1,2,5,3,7,11,13,1,2,5,8,12,11,7,1,2,0,1,4,8,12,1,2,5,3,7,11,13,1,2,5,3,7,11,13,12,13,1,
  12,8,4,1,0,2,1,12,8,5,3,1,4,1,12,8,4,1,3,7,1,12,8,4,1,3,7,2,13,14,1,12,8,4,1,0,2,1,12,8,
  5,3,1,4,1,12,8,4,1,3,7,1,12,8,4,1,3,7,0,12,13,15,1,13,14,12,8,5,2,2,15,1,9,4,8,5,3,7,1,9,
  4,8,5,3,7,0,13,14,1,13,12,8,5,3,7,1,13,12,8,5,3,7,0,13,14,13,14,1,12,8,4,1,0,2,1,12,8,5,3,1,
  4,1,12,8,4,1,3,7,1,12,8,4,1,3,7,0,12,13,0,12,13]
private theorem hc_17_65 : checkStream 17 300 12 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[8,3,2],[2],[11,10,3],[5,4],[4],[7],[7]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[6,7,4],[5,7,4,3],[9,8,6,5,4],[7],[7],[],[]] s_17_65 = some [] := by rfl
private lemma n_17_65 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[8,3,2],[2],[11,10,3],[5,4],[4],[7],[7]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[6,7,4],[5,7,4,3],[9,8,6,5,4],[7],[7],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_65

private def s_17_66 : List Nat := [
  9,0,5,2,2,6,1,2,0,1,3,5,9,2,6,0,10,7,8,1,4,1,3,5,2,6,1,9,5,2,6,10,7,1,4,1,3,5,2,6,
  10,1,6,2,0,1,3,7,1,7,3,1,0,2,6,1,6,2,0,1,4,8,11,1,7,3,1,0,2,6,1,7,3,1,4,9,8,0,7,10,
  11,12,1,6,2,0,1,4,8,0,6,10,1,6,2,5,3,7,11,1,6,2,5,3,7,11,2,6,8,1,9,5,2,6,11,7,1,4,1,3,
  5,2,6,1,4,1,3,5,2,6,10,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,4,9,8,10,11,1,7,3,1,0,2,
  6,1,6,2,0,1,4,8,0,7,10,0,7,10,12,1,6,2,0,1,4,8,1,6,2,5,3,7,10,1,6,2,5,3,7,10,0,6,11,6,
  12,1,6,2,0,1,4,9,1,6,2,0,1,3,7,1,6,2,0,1,3,7,2,12,13,1,6,2,0,1,4,9,1,6,2,0,1,3,7,1,
  6,2,0,1,3,7,0,6,12,14,1,12,6,2,0,1,4,1,12,6,2,5,3,7,1,12,6,2,5,3,7,0,12,13,14,12,13,1,6,2,
  0,1,4,9,1,6,2,0,1,3,7,1,6,2,0,1,3,7,0,6,12,0,6,12,13,1,5,2,0,1,3,7,1,5,2,0,1,3,7,12,
  1,9,4,1,3,5,2,0,9,4,2,10,1,12,9,4,1,0,2,1,12,9,5,3,1,4,1,12,9,4,1,3,7,12,0,10,7,1,9,4,
  1,3,7,10,13,1,10,7,3,1,0,2,1,10,7,3,5,9,4,0,10,7,0,10,12,13,6,2,6,1,2,5,9,12,10,7,1,2,0,1,
  4,9,12,1,2,5,3,7,10,13,1,2,5,3,7,10,13,1,2,5,9,12,10,7,1,2,0,1,4,9,12,1,2,5,3,7,10,13,1,2,
  5,3,7,10,13,2,11,1,12,9,4,1,0,2,1,12,9,5,3,1,4,1,12,9,4,1,3,7,12,1,9,4,1,3,7,11,13,1,11,7,
  3,1,0,2,1,11,7,3,5,9,4,0,11,7,0,11,12,13,6,2,6,1,2,5,9,12,11,7,1,2,0,1,4,9,12,1,2,5,3,7,
  11,13,1,2,5,3,7,11,13,1,2,5,9,12,11,7,1,2,0,1,4,9,12,1,2,5,3,7,11,13,1,2,5,3,7,11,13,12,13,1,
  12,9,4,1,0,2,1,12,9,5,3,1,4,1,12,9,4,1,3,7,1,12,9,4,1,3,7,2,13,14,1,12,9,4,1,0,2,1,12,9,
  5,3,1,4,1,12,9,4,1,3,7,1,12,9,4,1,3,7,0,12,13,15,1,13,14,12,9,5,2,2,15,1,8,4,9,5,3,7,1,8,
  4,9,5,3,7,0,13,14,1,13,12,9,5,3,7,1,13,12,9,5,3,7,0,13,14,13,14,1,12,9,4,1,0,2,1,12,9,5,3,1,
  4,1,12,9,4,1,3,7,1,12,9,4,1,3,7,0,12,13,0,12,13]
private theorem hc_17_66 : checkStream 17 300 12 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[9,3,2],[2],[11,10,3],[4],[5,4],[7],[7]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[8,6,7,4],[5,7,4,3],[9,8,6,5,4],[5,7],[7],[],[]] s_17_66 = some [] := by rfl
private lemma n_17_66 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[9,3,2],[2],[11,10,3],[4],[5,4],[7],[7]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[8,6,7,4],[5,7,4,3],[9,8,6,5,4],[5,7],[7],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_66

private def s_17_67 : List Nat := [
  12,0,8,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,13,1,12,5,3,1,0,2,1,12,5,2,0,1,4,1,12,5,2,0,1,4,
  1,12,8,4,1,3,7,1,12,8,4,1,3,7,13,9,2,9,1,4,1,0,2,5,12,1,4,8,12,5,3,7,1,4,8,12,5,3,7,1,
  4,1,3,5,12,13,1,4,1,3,5,12,13,16,1,9,4,1,3,5,2,0,9,4,1,9,6,2,5,3,7,1,9,6,2,5,3,7,1,9,
  6,2,5,12,13,1,9,6,2,5,12,13,1,4,1,0,2,5,12,1,4,8,12,5,3,7,1,4,8,12,5,3,7,1,4,1,3,5,12,13,
  1,4,1,3,5,12,13,9]
private theorem hc_17_67 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[12,3,2],[2],[11,10,3],[12,4],[4],[7],[7],[8,5]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[11,10,9,8,6,7,4],[12,5,7,4,3],[9,8,6,5,4],[5,7],[5,7],[5],[5],[6]] s_17_67 = some [] := by rfl
private lemma n_17_67 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[12,3,2],[2],[11,10,3],[12,4],[4],[7],[7],[8,5]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[11,10,9,8,6,7,4],[12,5,7,4,3],[9,8,6,5,4],[5,7],[5,7],[5],[5],[6]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_67

private def s_17_68 : List Nat := [
  12,1,5,2,0,1,3,7,1,5,2,0,1,3,7,13,1,12,5,3,1,0,2,1,12,5,2,0,1,4,1,12,5,2,0,1,4,1,12,9,
  4,1,3,7,1,12,9,4,1,3,7,13,8,2,8,1,4,1,0,2,5,12,1,4,9,12,5,3,7,1,4,9,12,5,3,7,1,4,1,3,
  5,12,13,1,4,1,3,5,12,13,16,1,8,4,1,3,5,2,0,8,4,1,8,6,2,5,3,7,1,8,6,2,5,3,7,1,8,6,2,5,
  12,13,1,8,6,2,5,12,13,1,4,1,0,2,5,12,1,4,9,12,5,3,7,1,4,9,12,5,3,7,1,4,1,3,5,12,13,1,4,1,
  3,5,12,13,8]
private theorem hc_17_68 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[12,3,2],[2],[11,10,3],[4],[12,4],[7],[7],[9,5]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[11,10,9,8,6,7,4],[12,5,7,4,3],[9,8,6,5,4],[12,5,7],[5,7],[5],[5],[8,6]] s_17_68 = some [] := by rfl
private lemma n_17_68 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[12,3,2],[2],[11,10,3],[4],[12,4],[7],[7],[9,5]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[11,10,9,8,6,7,4],[12,5,7,4,3],[9,8,6,5,4],[12,5,7],[5,7],[5],[5],[8,6]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_68

private def s_17_69 : List Nat := [
  12,13,1,12,5,3,1,0,2,1,12,5,2,0,1,4,1,12,5,2,0,1,4,2,13,0,10,7,2,10,2,14,0,13,10,1,12,5,2,0,
  1,4,1,12,5,2,0,1,4,1,12,5,2,6,10,7,15,1,14,12,5,3,7,10,1,14,12,5,3,1,4,1,14,12,5,3,1,4,1,14,
  13,12,5,3,7,15,1,13,12,5,3,1,4,1,13,12,5,3,1,4,1,13,14,12,5,3,7,0,13,12,14,1,12,5,3,1,0,2,1,12,
  5,2,0,1,4,1,12,5,2,0,1,4,2,11,1,7,10,13,12,5,2,1,14,12,5,3,1,4,1,14,12,5,3,1,4,0,7,10,6,2,
  6,0,8,4,1,2,0,1,3,7,10,1,2,0,1,3,7,11,2,6,1,2,0,1,3,7,10,1,2,0,1,3,7,11,1,2,0,1,3,7,
  10,1,2,0,1,3,7,11,0,13,10,16,2,16,1,6,2,5,3,1,4,1,6,2,5,3,1,4,1,6,2,0,1,3,7,1,6,2,5,3,
  7,10,1,14,12,5,3,1,4,1,14,12,5,3,1,4,1,14,13,12,5,3,7,1,14,12,5,3,7,10,14,1,12,5,3,1,0,2,1,12,
  5,2,0,1,4,1,12,5,2,0,1,4,0,12,13,2,14,0,12,13,6,2,6,0,8,4,1,2,5,12,14,11,7,1,2,5,12,13,10,7,
  1,2,5,3,7,10,13,1,2,5,3,7,11,14,2,6,1,2,5,12,14,11,7,1,2,5,12,13,10,7,1,2,5,3,7,10,13,1,2,5,
  3,7,11,14,1,2,5,12,14,11,7,1,2,5,12,13,10,7,1,2,5,3,7,10,13,1,2,5,3,7,11,14,0,12,13,14,2,13,2,11,
  2,14,0,13,11,1,12,5,2,0,1,4,1,12,5,2,0,1,4,1,12,5,2,6,11,7,15,1,14,12,5,3,7,11,1,14,12,5,3,1,
  4,1,14,12,5,3,1,4,1,14,13,12,5,3,7,15,1,13,12,5,3,1,4,1,13,12,5,3,1,4,1,13,14,12,5,3,7,0,13,12,
  14,1,12,5,3,1,0,2,1,12,5,2,0,1,4,1,12,5,2,0,1,4,2,10,1,7,11,13,12,5,2,1,14,12,5,3,1,4,1,14,
  12,5,3,1,4,0,7,11,6,2,6,0,8,4,1,2,0,1,3,7,11,1,2,0,1,3,7,10,2,6,1,2,0,1,3,7,11,1,2,0,
  1,3,7,10,1,2,0,1,3,7,11,1,2,0,1,3,7,10,0,13,11,16,2,16,1,6,2,5,3,1,4,1,6,2,5,3,1,4,1,6,
  2,0,1,3,7,1,6,2,5,3,7,11,1,14,12,5,3,1,4,1,14,12,5,3,1,4,1,14,13,12,5,3,7,1,14,12,5,3,7,11,
  14,1,12,5,3,1,0,2,1,12,5,2,0,1,4,1,12,5,2,0,1,4,2,14,0,10,7,0,12,13,6,2,6,0,8,4,1,2,5,12,
  13,11,7,1,2,5,12,14,10,7,1,2,5,3,7,11,13,1,2,5,3,7,10,14,2,6,1,2,5,12,13,11,7,1,2,5,12,14,10,7,
  1,2,5,3,7,11,13,1,2,5,3,7,10,14,1,2,5,12,13,11,7,1,2,5,12,14,10,7,1,2,5,3,7,11,13,1,2,5,3,7,
  10,14,0,12,13,0,12,13,14,2,13,15,2,15,1,6,2,5,3,1,4,1,6,2,5,3,1,4,1,6,2,0,1,3,7,1,6,2,0,1,
  3,7,0,13,12,16,1,15,13,14,12,5,2,1,15,6,2,0,1,4,1,15,6,2,0,1,4,1,15,6,2,5,3,7,1,15,6,2,5,3,
  7,0,15,13,1,13,12,5,3,1,4,1,13,12,5,3,1,4,1,13,14,12,5,3,7,1,13,14,12,5,3,7,0,13,12,15,13,14,1,12,
  5,3,1,0,2,1,12,5,2,0,1,4,1,12,5,2,0,1,4,2,14,0,10,7,0,12,13,0,12,13,2,14,0,12,13,0,12,13,0,12,
  13,0,12,13]
private theorem hc_17_69 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[12,3,2],[2],[11,10,3],[4],[4],[7],[7],[13,5],[12]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[11,10,9,8,6,7,4],[12,5,7,4,3],[9,8,6,5,4],[12,5,7],[12,5,7],[12,5],[12,5],[11,10,9,8,6],[]] s_17_69 = some [] := by rfl
private lemma n_17_69 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[12,3,2],[2],[11,10,3],[4],[4],[7],[7],[13,5],[12]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[11,10,9,8,6,7,4],[12,5,7,4,3],[9,8,6,5,4],[12,5,7],[12,5,7],[12,5],[12,5],[11,10,9,8,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_69

private lemma n_17_70 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[12,3,2],[2],[11,10,3],[4],[4],[7],[7],[5]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[11,10,9,8,6,7,4],[5,7,4,3],[9,8,6,5,4],[5,7],[5,7],[5],[5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 12) (by omega) (by decide) (cs := [6,8,9,10,11]) rfl (
    StepProof.c4 5 2 rfl (
    StepProof.sub (fun hs' => n_17_67 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_68 hcard hdegr hdeg3 hno hs') (
    StepProof.c8 5 2 0 1 3 7 rfl (
    StepProof.c8 5 2 0 1 3 7 rfl (
    StepProof.nil (fun _ _ hs' => n_17_69 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_17_71 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[3,2],[2],[11,10,3],[4],[4],[7],[7]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[7,4],[7,4,3],[9,8,6,5,4],[7],[7],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [6,8,9,10,11]) rfl (
    StepProof.sub (fun hs' => n_17_64 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_65 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_66 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 3 7 rfl (
    StepProof.c4 3 7 rfl (
    StepProof.nil (fun _ _ hs' => n_17_70 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_17_72 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[3,2],[2],[10,3],[4],[4],[7]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[7,4],[7,4,3],[9,8,6,5,4],[7],[7],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_71 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_73 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 10 [[2,1],[4,3,0],[6,5,0],[7,5,1],[9,8,1],[3,2],[2],[3],[4],[4]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[4],[4,3],[4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [5,6,8,9]) rfl (
    StepProof.sub (fun hs' => n_17_62 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_63 hcard hdegr hdeg3 hno hs') (
    StepProof.c8 3 5 2 0 1 4 rfl (
    StepProof.c8 3 5 2 0 1 4 rfl (
    StepProof.nil (fun _ _ hs' => n_17_72 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private lemma n_17_74 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 9 [[2,1],[4,3,0],[6,5,0],[7,5,1],[8,1],[3,2],[2],[3],[4]] [[],[2],[4,3,1],[6,4,2],[7,6,5,3,2],[4],[4,3],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_73 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_75 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[4,3,0],[6,5,0],[7,5,1],[1],[3,2],[2],[3]] [[],[2],[4,3,1],[6,4,2],[3,2],[],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [5,6,7]) rfl (
    StepProof.c4 1 3 rfl (
    StepProof.sub (fun hs' => n_17_61 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_17_74 hcard hdegr hdeg3 hno hs')
    )    )    ))

private lemma n_17_76 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 7 [[2,1],[4,3,0],[6,5,0],[5,1],[1],[3,2],[2]] [[],[2],[4,3,1],[4,2],[3,2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := [6]) rfl (
    StepProof.c4 5 2 rfl (
    StepProof.nil (fun _ _ hs' => n_17_75 hcard hdegr hdeg3 hno hs')
    ))

private def s_17_77 : List Nat := [
  4,0,1,3,0,1,3,7,1,3,6,2,0,1,4,2,5,1,2,6,7,3,1,4,7,1,3,1,0,2,5,4,1,6,2,0,1,4,5,8,
  0,4,5,1,4,1,0,2,6,7,8,9,1,5,2,0,1,3,7,1,5,2,0,1,4,8,1,5,2,0,1,4,8,9,10,1,7,6,2,5,
  4,8,1,7,6,2,5,4,8,1,7,3,1,4,5,9,1,7,3,1,4,5,9,10,15,1,10,7,3,1,4,8,1,10,7,3,1,4,8,1,
  10,7,6,2,5,9,1,10,7,6,2,5,9,2,15,1,3,1,0,2,5,4,7,6,2,8,1,4,5,2,6,3,7,1,4,5,2,6,3,7,
  8,9,2,9,1,7,3,6,5,4,8,1,7,3,6,5,4,8,10,1,7,3,6,5,4,8,1,7,3,6,5,4,8,0,7,9,13,1,9,7,
  3,1,4,8,1,9,7,3,1,4,8,0,9,10,13,14,1,10,7,3,1,4,8,1,10,7,3,1,4,8,2,14,0,15,13,2,14,1,7,3,
  6,5,4,8,1,7,3,6,5,4,8,9,10,1,7,3,6,5,4,8,1,7,3,6,5,4,8,0,7,9,0,7,9,10,11,2,11,1,8,4,
  1,3,7,9,1,8,4,1,3,7,9,1,8,4,1,3,7,10,1,8,4,1,3,7,10,1,8,4,1,3,7,9,1,8,4,1,3,7,9,1,
  8,4,1,3,7,10,1,8,4,1,3,7,10,1,3,1,0,2,5,4,0,3,7,0,3,7,11,0,6,2,2,5,1,2,0,1,3,6,11,1,
  4,8,11,6,3,7,1,4,8,11,6,3,7,8,1,4,5,2,6,3,7,1,4,5,2,6,3,7,0,4,5,11,1,6,2,0,1,3,7,1,
  6,2,0,1,3,7,1,6,2,0,1,4,5,1,6,2,0,1,4,8,12,1,5,2,0,1,3,7,1,5,2,0,1,3,7,1,5,2,0,1,
  4,8,1,5,4,1,3,6,11,12,9,2,9,1,10,7,3,1,4,8,1,7,3,1,4,8,11,1,7,3,1,4,5,12,1,7,3,1,4,5,
  12,2,9,1,7,3,1,4,8,11,1,7,3,1,4,5,12,1,7,3,1,4,5,12,1,7,3,1,4,8,11,1,7,3,1,4,5,12,1,7,
  3,1,4,5,12,1,6,2,0,1,3,7,1,6,2,0,1,3,7,11,8,2,8,1,4,5,2,6,3,7,1,4,5,2,6,3,7,1,4,1,
  0,2,6,11,1,4,1,0,2,6,11,14,1,8,5,2,6,3,7,1,8,5,2,6,3,7,1,8,4,1,3,6,11,1,8,4,1,3,6,11,
  14,15,1,14,8,4,1,3,7,1,14,8,4,1,3,7,1,14,8,5,2,6,11,1,14,8,5,2,6,11,2,15,1,4,5,2,6,3,7,1,
  4,5,2,6,3,7,1,4,1,0,2,6,11,1,4,1,0,2,6,11,8,5,2,9,1,5,2,0,1,3,7,1,5,4,1,3,6,11,1,5,
  4,1,3,6,11,1,5,2,0,1,4,8,1,5,2,0,1,4,8,10,1,7,9,5,2,6,11,1,7,9,5,2,6,11,2,10,0,14,8,0,
  7,9,2,10,0,7,9,0,7,9,2,10,1,5,2,0,1,3,7,1,5,4,1,3,6,11,1,5,4,1,3,6,11,1,5,2,0,1,4,8,
  1,5,2,0,1,4,8,9,1,7,10,5,2,6,11,1,7,10,5,2,6,11,2,9,0,14,8,0,7,10,2,9,0,7,10,0,7,10,1,2,
  0,1,3,6,11,1,2,0,1,3,6,11,0,4,8,0,4,8,16,1,5,2,0,1,3,7,1,5,2,0,1,3,7,1,5,4,1,3,6,11,
  1,5,4,1,3,6,11,1,5,2,0,1,4,8,1,5,2,0,1,4,8]
private theorem hc_17_77 : checkStream 17 300 8 [[2,1],[4,3,0],[6,5,0],[7,6,1],[5,1],[4,2],[3,2],[3]] [[],[2],[4,3,1],[5,4,2],[3,2],[3],[],[]] s_17_77 = some [] := by rfl
private lemma n_17_77 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[4,3,0],[6,5,0],[7,6,1],[5,1],[4,2],[3,2],[3]] [[],[2],[4,3,1],[5,4,2],[3,2],[3],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_77

private def s_17_78 : List Nat := [
  6,0,3,7,0,2,5,1,2,5,7,3,1,4,1,2,5,7,3,1,4,7,1,3,6,2,0,1,4,1,3,6,2,0,1,4,0,3,6,11,
  2,11,1,5,2,6,3,1,4,1,5,2,6,3,1,4,1,5,2,0,1,3,6,12,1,11,5,2,0,1,4,1,11,5,2,0,1,4,2,10,
  1,12,11,7,3,1,4,1,12,11,7,3,1,4,12,1,11,5,7,3,6,10,13,1,10,6,2,0,1,4,1,10,6,2,0,1,4,0,10,12,
  13,8,2,8,1,4,1,3,6,10,12,1,4,1,3,6,10,13,1,4,1,3,6,10,13,1,4,1,3,6,10,12,1,4,1,3,6,10,13,1,
  4,1,3,6,10,13,12,13,1,12,11,7,3,1,4,1,12,11,7,3,1,4,1,12,11,5,7,3,6,2,13,14,1,12,11,7,3,1,4,1,
  12,11,7,3,1,4,1,12,11,5,7,3,6,0,12,13,10,2,10,0,8,4,1,6,2,5,11,12,13,1,6,2,5,11,12,14,2,10,1,6,
  2,5,11,12,13,1,6,2,5,11,12,14,1,6,2,5,11,12,13,1,6,2,5,11,12,14,13,14,1,12,11,7,3,1,4,1,12,11,7,3,
  1,4,1,12,11,5,7,3,6,0,12,13,0,12,13,1,7,5,2,0,1,4,1,7,5,2,0,1,4,1,7,3,1,0,2,6,11,5,2,8,
  1,5,2,6,3,1,4,1,5,2,0,1,3,6,1,5,2,6,3,7,11,1,5,2,6,3,7,11,14,0,8,4,1,8,4,1,0,2,6,1,
  8,4,1,3,7,11,1,8,4,1,3,7,11,14,10,1,6,3,7,5,8,4,2,10,0,12,11,1,6,3,1,4,8,14,1,6,3,1,4,8,
  14,2,10,1,6,3,1,4,8,14,1,6,3,1,4,8,14,1,6,3,1,4,8,14,1,6,3,1,4,8,14,2,9,1,5,2,6,3,1,4,
  1,5,2,0,1,3,6,1,5,2,6,3,7,11,1,5,2,6,3,7,11,14,0,9,4,1,9,4,1,0,2,6,1,9,4,1,3,7,11,1,
  9,4,1,3,7,11,14,10,1,6,3,7,5,9,4,2,10,0,12,11,1,6,3,1,4,9,14,1,6,3,1,4,9,14,2,10,1,6,3,1,
  4,9,14,1,6,3,1,4,9,14,1,6,3,1,4,9,14,1,6,3,1,4,9,14,0,2,6,0,7,11,0,7,11,14,1,5,2,6,3,1,
  4,1,5,2,6,3,1,4,1,5,2,0,1,3,6,1,5,2,6,3,7,11,1,5,2,6,3,7,11,14,8,2,8,1,9,4,1,0,2,6,
  1,9,4,1,3,7,11,1,9,4,1,3,7,11,1,4,1,0,2,5,14,1,4,1,0,2,5,14,2,8,1,10,6,2,5,7,11,1,10,6,
  2,5,7,11,1,4,1,0,2,5,14,1,4,1,0,2,5,14,2,8,0,12,11,1,4,1,0,2,5,14,1,4,1,0,2,5,14,2,8,1,
  4,1,0,2,5,14,1,4,1,0,2,5,14,1,4,1,0,2,5,14,1,4,1,0,2,5,14]
private theorem hc_17_78 : checkStream 17 300 10 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[7,2],[3,2],[5,3],[4],[4]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[4,3],[4],[4],[],[]] s_17_78 = some [] := by rfl
private lemma n_17_78 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 10 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[7,2],[3,2],[5,3],[4],[4]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[4,3],[4],[4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_78

private def s_17_79 : List Nat := [
  5,1,2,6,7,3,1,4,1,2,6,7,3,1,4,5,7,1,3,6,2,0,1,4,1,3,6,2,0,1,4,1,6,3,1,0,2,5,1,6,
  3,1,0,2,5,12,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,12,8,2,8,1,4,
  1,3,6,2,5,1,4,1,3,6,2,5,1,4,1,3,6,7,12,1,4,1,3,6,7,12,9,1,4,1,3,6,2,5,1,4,1,3,6,2,
  5,1,4,1,3,6,7,12,1,4,1,3,6,7,12,0,4,8,15,1,8,4,1,0,2,5,1,8,4,1,0,2,5,1,8,4,1,3,7,12,
  1,8,4,1,3,7,12,0,8,9,1,4,1,3,6,2,5,1,4,1,3,6,2,5,1,4,1,3,6,7,12,1,4,1,3,6,7,12,8,9,
  1,4,1,3,6,2,5,1,4,1,3,6,2,5,1,4,1,3,6,7,12,1,4,1,3,6,7,12,0,4,8,0,4,8]
private theorem hc_17_79 : checkStream 17 300 10 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[7,3,2],[6,3],[4],[4]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[7,4,3],[4],[5,4],[],[]] s_17_79 = some [] := by rfl
private lemma n_17_79 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 10 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[7,3,2],[6,3],[4],[4]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[7,4,3],[4],[5,4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_79

private def s_17_80 : List Nat := [
  5,2,8,1,5,2,6,3,1,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,9,1,4,8,5,6,3,7,1,4,8,5,6,3,7,0,
  4,8,9,12,1,8,5,2,6,3,7,1,8,5,2,6,3,7,2,12,0,13,9,10,2,10,1,7,3,1,4,8,12,1,11,7,3,1,4,9,
  1,7,3,1,4,8,12,11,1,7,3,1,4,8,12,1,10,7,3,1,4,9,1,7,3,1,4,8,12,0,7,10,1,7,3,1,4,8,12,2,
  10,1,7,3,1,4,8,12,11,1,7,3,1,4,8,12,0,7,10,1,7,3,1,4,8,12,0,7,10,1,7,3,1,4,8,12,10,2,12,10,
  2,10,1,11,7,3,1,4,9,1,7,3,1,4,8,12,1,7,3,1,4,8,12,11,1,10,7,3,1,4,9,1,7,3,1,4,8,12,1,7,
  3,1,4,8,12,0,7,10,2,10,0,13,9,1,7,3,1,4,8,12,11,0,7,10,1,7,3,1,4,8,12,1,7,3,1,4,8,12,0,7,
  10,1,7,3,1,4,8,12,1,7,3,1,4,8,12,10,12,10,2,10,1,11,7,3,1,4,9,1,11,7,3,1,4,9,1,7,3,1,4,8,
  12,1,7,3,1,4,8,12,2,10,0,13,9,1,7,3,1,4,8,12,1,7,3,1,4,8,12,2,10,1,7,3,1,4,8,12,1,7,3,1,
  4,8,12,1,7,3,1,4,8,12,1,7,3,1,4,8,12,2,8,1,4,1,0,2,6,5,1,4,9,5,6,3,7,1,4,9,5,6,3,7,
  8,9,1,5,2,0,1,3,7,1,5,2,0,1,3,7,0,4,8,0,4,8,14,1,9,5,2,6,3,7,1,9,5,2,6,3,7,2,14,0,
  12,8,10,2,10,1,7,3,1,4,9,14,1,11,7,3,1,4,8,1,7,3,1,4,9,14,11,1,7,3,1,4,9,14,1,10,7,3,1,4,
  8,1,7,3,1,4,9,14,0,7,10,1,7,3,1,4,9,14,2,10,1,7,3,1,4,9,14,11,1,7,3,1,4,9,14,0,7,10,1,7,
  3,1,4,9,14,0,7,10,1,7,3,1,4,9,14,10,2,14,10,2,10,1,11,7,3,1,4,8,1,7,3,1,4,9,14,1,7,3,1,4,
  9,14,11,1,10,7,3,1,4,8,1,7,3,1,4,9,14,1,7,3,1,4,9,14,0,7,10,2,10,0,12,8,1,7,3,1,4,9,14,11,
  0,7,10,1,7,3,1,4,9,14,1,7,3,1,4,9,14,0,7,10,1,7,3,1,4,9,14,1,7,3,1,4,9,14,10,14,10,2,10,1,
  11,7,3,1,4,8,1,11,7,3,1,4,8,1,7,3,1,4,9,14,1,7,3,1,4,9,14,2,10,0,12,8,1,7,3,1,4,9,14,1,
  7,3,1,4,9,14,2,10,1,7,3,1,4,9,14,1,7,3,1,4,9,14,1,7,3,1,4,9,14,1,7,3,1,4,9,14,1,6,2,0,
  1,3,7,1,6,2,0,1,3,7,12,1,5,2,6,3,1,4,1,5,2,6,3,1,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,12,
  13,1,12,5,2,0,1,4,1,12,5,2,0,1,4,1,12,5,2,6,3,7,1,12,5,2,6,3,7,2,13,14,1,12,5,2,0,1,4,1,
  12,5,2,0,1,4,1,12,5,2,6,3,7,1,12,5,2,6,3,7,0,12,13,15,2,15,0,8,4,1,13,12,5,6,3,7,1,13,12,5,
  6,3,7,0,13,14,2,15,1,13,12,5,6,3,7,1,13,12,5,6,3,7,0,13,14,1,13,12,5,6,3,7,1,13,12,5,6,3,7,0,
  13,14,13,14,1,12,5,2,0,1,4,1,12,5,2,0,1,4,1,12,5,2,6,3,7,1,12,5,2,6,3,7,0,12,13,0,12,13]
private theorem hc_17_80 : checkStream 17 300 12 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[6,2],[5,3,2],[11,10,3],[4],[4],[7],[7]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[7,4,3],[7,4],[9,8,6,5,4],[7],[7],[],[]] s_17_80 = some [] := by rfl
private lemma n_17_80 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[6,2],[5,3,2],[11,10,3],[4],[4],[7],[7]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[7,4,3],[7,4],[9,8,6,5,4],[7],[7],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_80

private def s_17_81 : List Nat := [
  8,0,6,2,2,5,1,2,0,1,3,6,8,2,5,0,10,7,9,1,4,1,3,6,2,5,1,8,6,2,5,10,7,1,4,1,3,6,2,5,
  10,1,5,2,0,1,3,7,1,7,3,1,0,2,5,1,5,2,0,1,4,9,11,1,7,3,1,0,2,5,1,7,3,1,4,8,9,0,7,10,
  11,12,1,5,2,0,1,4,9,0,5,10,1,5,2,6,3,7,11,1,5,2,6,3,7,11,2,5,9,1,8,6,2,5,11,7,1,4,1,3,
  6,2,5,1,4,1,3,6,2,5,10,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,4,8,9,10,11,1,7,3,1,0,2,
  5,1,5,2,0,1,4,9,0,7,10,0,7,10,12,1,5,2,0,1,4,9,1,5,2,6,3,7,10,1,5,2,6,3,7,10,0,5,11,5,
  12,1,5,2,0,1,4,8,1,5,2,0,1,3,7,1,5,2,0,1,3,7,2,12,13,1,5,2,0,1,4,8,1,5,2,0,1,3,7,1,
  5,2,0,1,3,7,0,5,12,14,1,12,5,2,0,1,4,1,12,5,2,6,3,7,1,12,5,2,6,3,7,0,12,13,14,12,13,1,5,2,
  0,1,4,8,1,5,2,0,1,3,7,1,5,2,0,1,3,7,0,5,12,0,5,12,13,1,6,2,0,1,3,7,1,6,2,0,1,3,7,12,
  1,8,4,1,3,6,2,0,8,4,2,10,1,12,8,4,1,0,2,1,12,8,6,3,1,4,1,12,8,4,1,3,7,12,0,10,7,1,8,4,
  1,3,7,10,13,1,10,7,3,1,0,2,1,10,7,3,6,8,4,0,10,7,0,10,12,13,5,2,5,1,2,6,8,12,10,7,1,2,0,1,
  4,8,12,1,2,6,3,7,10,13,1,2,6,3,7,10,13,1,2,6,8,12,10,7,1,2,0,1,4,8,12,1,2,6,3,7,10,13,1,2,
  6,3,7,10,13,2,11,1,12,8,4,1,0,2,1,12,8,6,3,1,4,1,12,8,4,1,3,7,12,1,8,4,1,3,7,11,13,1,11,7,
  3,1,0,2,1,11,7,3,6,8,4,0,11,7,0,11,12,13,5,2,5,1,2,6,8,12,11,7,1,2,0,1,4,8,12,1,2,6,3,7,
  11,13,1,2,6,3,7,11,13,1,2,6,8,12,11,7,1,2,0,1,4,8,12,1,2,6,3,7,11,13,1,2,6,3,7,11,13,12,13,1,
  12,8,4,1,0,2,1,12,8,6,3,1,4,1,12,8,4,1,3,7,1,12,8,4,1,3,7,2,13,14,1,12,8,4,1,0,2,1,12,8,
  6,3,1,4,1,12,8,4,1,3,7,1,12,8,4,1,3,7,0,12,13,15,1,13,14,12,8,6,2,2,15,1,9,4,8,6,3,7,1,9,
  4,8,6,3,7,0,13,14,1,13,12,8,6,3,7,1,13,12,8,6,3,7,0,13,14,13,14,1,12,8,4,1,0,2,1,12,8,6,3,1,
  4,1,12,8,4,1,3,7,1,12,8,4,1,3,7,0,12,13,0,12,13]
private theorem hc_17_81 : checkStream 17 300 12 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[8,3,2],[11,10,3],[6,4],[4],[7],[7]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[6,7,4,3],[5,7,4],[9,8,6,5,4],[7],[7],[],[]] s_17_81 = some [] := by rfl
private lemma n_17_81 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[8,3,2],[11,10,3],[6,4],[4],[7],[7]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[6,7,4,3],[5,7,4],[9,8,6,5,4],[7],[7],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_81

private def s_17_82 : List Nat := [
  9,0,6,2,2,5,1,2,0,1,3,6,9,2,5,0,10,7,8,1,4,1,3,6,2,5,1,9,6,2,5,10,7,1,4,1,3,6,2,5,
  10,1,5,2,0,1,3,7,1,7,3,1,0,2,5,1,5,2,0,1,4,8,11,1,7,3,1,0,2,5,1,7,3,1,4,9,8,0,7,10,
  11,12,1,5,2,0,1,4,8,0,5,10,1,5,2,6,3,7,11,1,5,2,6,3,7,11,2,5,8,1,9,6,2,5,11,7,1,4,1,3,
  6,2,5,1,4,1,3,6,2,5,10,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,4,9,8,10,11,1,7,3,1,0,2,
  5,1,5,2,0,1,4,8,0,7,10,0,7,10,12,1,5,2,0,1,4,8,1,5,2,6,3,7,10,1,5,2,6,3,7,10,0,5,11,5,
  12,1,5,2,0,1,4,9,1,5,2,0,1,3,7,1,5,2,0,1,3,7,2,12,13,1,5,2,0,1,4,9,1,5,2,0,1,3,7,1,
  5,2,0,1,3,7,0,5,12,14,1,12,5,2,0,1,4,1,12,5,2,6,3,7,1,12,5,2,6,3,7,0,12,13,14,12,13,1,5,2,
  0,1,4,9,1,5,2,0,1,3,7,1,5,2,0,1,3,7,0,5,12,0,5,12,13,1,6,2,0,1,3,7,1,6,2,0,1,3,7,12,
  1,9,4,1,3,6,2,0,9,4,2,10,1,12,9,4,1,0,2,1,12,9,6,3,1,4,1,12,9,4,1,3,7,12,0,10,7,1,9,4,
  1,3,7,10,13,1,10,7,3,1,0,2,1,10,7,3,6,9,4,0,10,7,0,10,12,13,5,2,5,1,2,6,9,12,10,7,1,2,0,1,
  4,9,12,1,2,6,3,7,10,13,1,2,6,3,7,10,13,1,2,6,9,12,10,7,1,2,0,1,4,9,12,1,2,6,3,7,10,13,1,2,
  6,3,7,10,13,2,11,1,12,9,4,1,0,2,1,12,9,6,3,1,4,1,12,9,4,1,3,7,12,1,9,4,1,3,7,11,13,1,11,7,
  3,1,0,2,1,11,7,3,6,9,4,0,11,7,0,11,12,13,5,2,5,1,2,6,9,12,11,7,1,2,0,1,4,9,12,1,2,6,3,7,
  11,13,1,2,6,3,7,11,13,1,2,6,9,12,11,7,1,2,0,1,4,9,12,1,2,6,3,7,11,13,1,2,6,3,7,11,13,12,13,1,
  12,9,4,1,0,2,1,12,9,6,3,1,4,1,12,9,4,1,3,7,1,12,9,4,1,3,7,2,13,14,1,12,9,4,1,0,2,1,12,9,
  6,3,1,4,1,12,9,4,1,3,7,1,12,9,4,1,3,7,0,12,13,15,1,13,14,12,9,6,2,2,15,1,8,4,9,6,3,7,1,8,
  4,9,6,3,7,0,13,14,1,13,12,9,6,3,7,1,13,12,9,6,3,7,0,13,14,13,14,1,12,9,4,1,0,2,1,12,9,6,3,1,
  4,1,12,9,4,1,3,7,1,12,9,4,1,3,7,0,12,13,0,12,13]
private theorem hc_17_82 : checkStream 17 300 12 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[9,3,2],[11,10,3],[4],[6,4],[7],[7]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[6,7,4,3],[8,5,7,4],[9,8,6,5,4],[6,7],[7],[],[]] s_17_82 = some [] := by rfl
private lemma n_17_82 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[9,3,2],[11,10,3],[4],[6,4],[7],[7]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[6,7,4,3],[8,5,7,4],[9,8,6,5,4],[6,7],[7],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_82

private def s_17_83 : List Nat := [
  12,0,8,4,1,6,2,0,1,3,7,1,6,2,0,1,3,7,13,1,12,6,3,1,0,2,1,12,6,2,0,1,4,1,12,6,2,0,1,4,
  1,12,8,4,1,3,7,1,12,8,4,1,3,7,13,9,2,9,1,4,1,0,2,6,12,1,4,8,12,6,3,7,1,4,8,12,6,3,7,1,
  4,1,3,6,12,13,1,4,1,3,6,12,13,16,1,9,4,1,3,6,2,0,9,4,1,9,5,2,6,3,7,1,9,5,2,6,3,7,1,9,
  5,2,6,12,13,1,9,5,2,6,12,13,1,4,1,0,2,6,12,1,4,8,12,6,3,7,1,4,8,12,6,3,7,1,4,1,3,6,12,13,
  1,4,1,3,6,12,13,9]
private theorem hc_17_83 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[12,3,2],[11,10,3],[12,4],[4],[7],[7],[8,6]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[12,6,7,4,3],[11,10,9,8,5,7,4],[9,8,6,5,4],[6,7],[6,7],[6],[6],[5]] s_17_83 = some [] := by rfl
private lemma n_17_83 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[12,3,2],[11,10,3],[12,4],[4],[7],[7],[8,6]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[12,6,7,4,3],[11,10,9,8,5,7,4],[9,8,6,5,4],[6,7],[6,7],[6],[6],[5]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_83

private def s_17_84 : List Nat := [
  12,1,6,2,0,1,3,7,1,6,2,0,1,3,7,13,1,12,6,3,1,0,2,1,12,6,2,0,1,4,1,12,6,2,0,1,4,1,12,9,
  4,1,3,7,1,12,9,4,1,3,7,13,8,2,8,1,4,1,0,2,6,12,1,4,9,12,6,3,7,1,4,9,12,6,3,7,1,4,1,3,
  6,12,13,1,4,1,3,6,12,13,16,1,8,4,1,3,6,2,0,8,4,1,8,5,2,6,3,7,1,8,5,2,6,3,7,1,8,5,2,6,
  12,13,1,8,5,2,6,12,13,1,4,1,0,2,6,12,1,4,9,12,6,3,7,1,4,9,12,6,3,7,1,4,1,3,6,12,13,1,4,1,
  3,6,12,13,8]
private theorem hc_17_84 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[12,3,2],[11,10,3],[4],[12,4],[7],[7],[9,6]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[12,6,7,4,3],[11,10,9,8,5,7,4],[9,8,6,5,4],[12,6,7],[6,7],[6],[6],[8,5]] s_17_84 = some [] := by rfl
private lemma n_17_84 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[12,3,2],[11,10,3],[4],[12,4],[7],[7],[9,6]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[12,6,7,4,3],[11,10,9,8,5,7,4],[9,8,6,5,4],[12,6,7],[6,7],[6],[6],[8,5]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_84

private def s_17_85 : List Nat := [
  12,13,1,12,6,3,1,0,2,1,12,6,2,0,1,4,1,12,6,2,0,1,4,2,13,0,10,7,2,10,2,14,0,13,10,1,12,6,2,0,
  1,4,1,12,6,2,0,1,4,1,12,6,2,5,10,7,15,1,14,12,6,3,7,10,1,14,12,6,3,1,4,1,14,12,6,3,1,4,1,14,
  13,12,6,3,7,15,1,13,12,6,3,1,4,1,13,12,6,3,1,4,1,13,14,12,6,3,7,0,13,12,14,1,12,6,3,1,0,2,1,12,
  6,2,0,1,4,1,12,6,2,0,1,4,2,11,1,7,10,13,12,6,2,1,14,12,6,3,1,4,1,14,12,6,3,1,4,0,7,10,5,2,
  5,0,8,4,1,2,0,1,3,7,10,1,2,0,1,3,7,11,2,5,1,2,0,1,3,7,10,1,2,0,1,3,7,11,1,2,0,1,3,7,
  10,1,2,0,1,3,7,11,0,13,10,16,2,16,1,5,2,6,3,1,4,1,5,2,6,3,1,4,1,5,2,0,1,3,7,1,5,2,6,3,
  7,10,1,14,12,6,3,1,4,1,14,12,6,3,1,4,1,14,13,12,6,3,7,1,14,12,6,3,7,10,14,1,12,6,3,1,0,2,1,12,
  6,2,0,1,4,1,12,6,2,0,1,4,0,12,13,2,14,0,12,13,5,2,5,0,8,4,1,2,6,12,14,11,7,1,2,6,12,13,10,7,
  1,2,6,3,7,10,13,1,2,6,3,7,11,14,2,5,1,2,6,12,14,11,7,1,2,6,12,13,10,7,1,2,6,3,7,10,13,1,2,6,
  3,7,11,14,1,2,6,12,14,11,7,1,2,6,12,13,10,7,1,2,6,3,7,10,13,1,2,6,3,7,11,14,0,12,13,14,2,13,2,11,
  2,14,0,13,11,1,12,6,2,0,1,4,1,12,6,2,0,1,4,1,12,6,2,5,11,7,15,1,14,12,6,3,7,11,1,14,12,6,3,1,
  4,1,14,12,6,3,1,4,1,14,13,12,6,3,7,15,1,13,12,6,3,1,4,1,13,12,6,3,1,4,1,13,14,12,6,3,7,0,13,12,
  14,1,12,6,3,1,0,2,1,12,6,2,0,1,4,1,12,6,2,0,1,4,2,10,1,7,11,13,12,6,2,1,14,12,6,3,1,4,1,14,
  12,6,3,1,4,0,7,11,5,2,5,0,8,4,1,2,0,1,3,7,11,1,2,0,1,3,7,10,2,5,1,2,0,1,3,7,11,1,2,0,
  1,3,7,10,1,2,0,1,3,7,11,1,2,0,1,3,7,10,0,13,11,16,2,16,1,5,2,6,3,1,4,1,5,2,6,3,1,4,1,5,
  2,0,1,3,7,1,5,2,6,3,7,11,1,14,12,6,3,1,4,1,14,12,6,3,1,4,1,14,13,12,6,3,7,1,14,12,6,3,7,11,
  14,1,12,6,3,1,0,2,1,12,6,2,0,1,4,1,12,6,2,0,1,4,2,14,0,10,7,0,12,13,5,2,5,0,8,4,1,2,6,12,
  13,11,7,1,2,6,12,14,10,7,1,2,6,3,7,11,13,1,2,6,3,7,10,14,2,5,1,2,6,12,13,11,7,1,2,6,12,14,10,7,
  1,2,6,3,7,11,13,1,2,6,3,7,10,14,1,2,6,12,13,11,7,1,2,6,12,14,10,7,1,2,6,3,7,11,13,1,2,6,3,7,
  10,14,0,12,13,0,12,13,14,2,13,15,2,15,1,5,2,6,3,1,4,1,5,2,6,3,1,4,1,5,2,0,1,3,7,1,5,2,0,1,
  3,7,0,13,12,16,1,15,13,14,12,6,2,1,15,5,2,0,1,4,1,15,5,2,0,1,4,1,15,5,2,6,3,7,1,15,5,2,6,3,
  7,0,15,13,1,13,12,6,3,1,4,1,13,12,6,3,1,4,1,13,14,12,6,3,7,1,13,14,12,6,3,7,0,13,12,15,13,14,1,12,
  6,3,1,0,2,1,12,6,2,0,1,4,1,12,6,2,0,1,4,2,14,0,10,7,0,12,13,0,12,13,2,14,0,12,13,0,12,13,0,12,
  13,0,12,13]
private theorem hc_17_85 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[12,3,2],[11,10,3],[4],[4],[7],[7],[13,6],[12]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[12,6,7,4,3],[11,10,9,8,5,7,4],[9,8,6,5,4],[12,6,7],[12,6,7],[12,6],[12,6],[11,10,9,8,5],[]] s_17_85 = some [] := by rfl
private lemma n_17_85 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[12,3,2],[11,10,3],[4],[4],[7],[7],[13,6],[12]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[12,6,7,4,3],[11,10,9,8,5,7,4],[9,8,6,5,4],[12,6,7],[12,6,7],[12,6],[12,6],[11,10,9,8,5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_85

private lemma n_17_86 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[12,3,2],[11,10,3],[4],[4],[7],[7],[6]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[6,7,4,3],[11,10,9,8,5,7,4],[9,8,6,5,4],[6,7],[6,7],[6],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 12) (by omega) (by decide) (cs := [5,8,9,10,11]) rfl (
    StepProof.c4 6 2 rfl (
    StepProof.sub (fun hs' => n_17_83 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_84 hcard hdegr hdeg3 hno hs') (
    StepProof.c8 6 2 0 1 3 7 rfl (
    StepProof.c8 6 2 0 1 3 7 rfl (
    StepProof.nil (fun _ _ hs' => n_17_85 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_17_87 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[3,2],[11,10,3],[4],[4],[7],[7]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[7,4,3],[7,4],[9,8,6,5,4],[7],[7],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [5,8,9,10,11]) rfl (
    StepProof.sub (fun hs' => n_17_80 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_81 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_82 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 3 7 rfl (
    StepProof.c4 3 7 rfl (
    StepProof.nil (fun _ _ hs' => n_17_86 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_17_88 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[3,2],[10,3],[4],[4],[7]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[7,4,3],[7,4],[9,8,6,5,4],[7],[7],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_87 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_89 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 10 [[2,1],[4,3,0],[6,5,0],[7,6,1],[9,8,1],[2],[3,2],[3],[4],[4]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[4,3],[4],[4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [5,6,8,9]) rfl (
    StepProof.sub (fun hs' => n_17_78 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_79 hcard hdegr hdeg3 hno hs') (
    StepProof.c8 3 6 2 0 1 4 rfl (
    StepProof.c8 3 6 2 0 1 4 rfl (
    StepProof.nil (fun _ _ hs' => n_17_88 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private lemma n_17_90 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 9 [[2,1],[4,3,0],[6,5,0],[7,6,1],[8,1],[2],[3,2],[3],[4]] [[],[2],[4,3,1],[5,4,2],[7,6,5,3,2],[4,3],[4],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_89 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_91 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[4,3,0],[6,5,0],[7,6,1],[1],[2],[3,2],[3]] [[],[2],[4,3,1],[5,4,2],[3,2],[3],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [5,6,7]) rfl (
    StepProof.sub (fun hs' => n_17_77 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 1 3 rfl (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_17_90 hcard hdegr hdeg3 hno hs')
    )    )    ))

private lemma n_17_92 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 7 [[2,1],[4,3,0],[6,5,0],[6,1],[1],[2],[3,2]] [[],[2],[4,3,1],[5,4,2],[3,2],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_91 hcard hdegr hdeg3 hno hs')
)

private def s_17_93 : List Nat := [
  6,1,2,5,9,4,1,3,1,2,5,9,4,1,3,0,2,5,6,9,1,4,5,2,0,1,3,1,4,5,2,0,1,3,1,5,4,1,0,2,
  6,1,5,4,1,0,2,6,12,1,9,5,2,0,1,3,1,9,5,2,0,1,3,1,9,4,1,0,2,6,1,9,4,1,0,2,6,12,7,2,
  7,1,3,1,4,5,2,6,1,3,1,4,5,2,6,1,3,1,4,5,9,12,1,3,1,4,5,9,12,8,1,3,1,4,5,2,6,1,3,1,
  4,5,2,6,1,3,1,4,5,9,12,1,3,1,4,5,9,12,0,3,7,15,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,
  4,9,12,1,7,3,1,4,9,12,0,7,8,1,3,1,4,5,2,6,1,3,1,4,5,2,6,1,3,1,4,5,9,12,1,3,1,4,5,9,
  12,7,8,1,3,1,4,5,2,6,1,3,1,4,5,2,6,1,3,1,4,5,9,12,1,3,1,4,5,9,12,0,3,7,0,3,7]
private theorem hc_17_93 : checkStream 17 300 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[9,4,2],[2],[3],[3],[5,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[3],[4,3],[4],[4],[]] s_17_93 = some [] := by rfl
private lemma n_17_93 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[9,4,2],[2],[3],[3],[5,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[3],[4,3],[4],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_93

private def s_17_94 : List Nat := [
  5,0,4,9,1,2,6,9,4,1,3,1,2,6,9,4,1,3,9,1,4,5,2,0,1,3,1,4,5,2,0,1,3,0,4,5,11,2,11,1,
  6,2,5,4,1,3,1,6,2,5,4,1,3,1,6,2,0,1,4,5,12,1,11,6,2,0,1,3,1,11,6,2,0,1,3,2,10,1,12,11,
  9,4,1,3,1,12,11,9,4,1,3,12,1,11,6,9,4,5,10,13,1,10,5,2,0,1,3,1,10,5,2,0,1,3,0,10,12,13,7,2,
  7,1,3,1,4,5,10,12,1,3,1,4,5,10,13,1,3,1,4,5,10,13,1,3,1,4,5,10,12,1,3,1,4,5,10,13,1,3,1,4,
  5,10,13,12,13,1,12,11,9,4,1,3,1,12,11,9,4,1,3,1,12,11,6,9,4,5,2,13,14,1,12,11,9,4,1,3,1,12,11,9,
  4,1,3,1,12,11,6,9,4,5,0,12,13,10,2,10,0,7,3,1,5,2,6,11,12,13,1,5,2,6,11,12,14,2,10,1,5,2,6,11,
  12,13,1,5,2,6,11,12,14,1,5,2,6,11,12,13,1,5,2,6,11,12,14,13,14,1,12,11,9,4,1,3,1,12,11,9,4,1,3,1,
  12,11,6,9,4,5,0,12,13,0,12,13,1,9,6,2,0,1,3,1,9,6,2,0,1,3,1,9,4,1,0,2,5,11,6,2,7,1,6,2,
  5,4,1,3,1,6,2,0,1,4,5,1,6,2,5,4,9,11,1,6,2,5,4,9,11,14,0,7,3,1,7,3,1,0,2,5,1,7,3,1,
  4,9,11,1,7,3,1,4,9,11,14,10,1,5,4,9,6,7,3,2,10,0,12,11,1,5,4,1,3,7,14,1,5,4,1,3,7,14,2,10,
  1,5,4,1,3,7,14,1,5,4,1,3,7,14,1,5,4,1,3,7,14,1,5,4,1,3,7,14,2,8,1,6,2,5,4,1,3,1,6,2,
  0,1,4,5,1,6,2,5,4,9,11,1,6,2,5,4,9,11,14,0,8,3,1,8,3,1,0,2,5,1,8,3,1,4,9,11,1,8,3,1,
  4,9,11,14,10,1,5,4,9,6,8,3,2,10,0,12,11,1,5,4,1,3,8,14,1,5,4,1,3,8,14,2,10,1,5,4,1,3,8,14,
  1,5,4,1,3,8,14,1,5,4,1,3,8,14,1,5,4,1,3,8,14,0,2,5,0,9,11,0,9,11,14,1,6,2,5,4,1,3,1,6,
  2,5,4,1,3,1,6,2,0,1,4,5,1,6,2,5,4,9,11,1,6,2,5,4,9,11,14,7,2,7,1,8,3,1,0,2,5,1,8,3,
  1,4,9,11,1,8,3,1,4,9,11,1,3,1,0,2,6,14,1,3,1,0,2,6,14,2,7,1,10,5,2,6,9,11,1,10,5,2,6,9,
  11,1,3,1,0,2,6,14,1,3,1,0,2,6,14,2,7,0,12,11,1,3,1,0,2,6,14,1,3,1,0,2,6,14,2,7,1,3,1,0,
  2,6,14,1,3,1,0,2,6,14,1,3,1,0,2,6,14,1,3,1,0,2,6,14]
private theorem hc_17_94 : checkStream 17 300 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[4,2],[9,2],[3],[3],[6,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[9,3],[4,3],[4],[4],[5]] s_17_94 = some [] := by rfl
private lemma n_17_94 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[4,2],[9,2],[3],[3],[6,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[9,3],[4,3],[4],[4],[5]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_94

private def s_17_95 : List Nat := [
  6,2,7,1,6,2,5,4,1,3,1,6,2,0,1,4,9,1,6,2,0,1,4,9,8,1,3,7,6,5,4,9,1,3,7,6,5,4,9,0,
  3,7,8,12,1,7,6,2,5,4,9,1,7,6,2,5,4,9,2,12,0,13,8,10,2,10,1,9,4,1,3,7,12,1,11,9,4,1,3,8,
  1,9,4,1,3,7,12,11,1,9,4,1,3,7,12,1,10,9,4,1,3,8,1,9,4,1,3,7,12,0,9,10,1,9,4,1,3,7,12,2,
  10,1,9,4,1,3,7,12,11,1,9,4,1,3,7,12,0,9,10,1,9,4,1,3,7,12,0,9,10,1,9,4,1,3,7,12,10,2,12,10,
  2,10,1,11,9,4,1,3,8,1,9,4,1,3,7,12,1,9,4,1,3,7,12,11,1,10,9,4,1,3,8,1,9,4,1,3,7,12,1,9,
  4,1,3,7,12,0,9,10,2,10,0,13,8,1,9,4,1,3,7,12,11,0,9,10,1,9,4,1,3,7,12,1,9,4,1,3,7,12,0,9,
  10,1,9,4,1,3,7,12,1,9,4,1,3,7,12,10,12,10,2,10,1,11,9,4,1,3,8,1,11,9,4,1,3,8,1,9,4,1,3,7,
  12,1,9,4,1,3,7,12,2,10,0,13,8,1,9,4,1,3,7,12,1,9,4,1,3,7,12,2,10,1,9,4,1,3,7,12,1,9,4,1,
  3,7,12,1,9,4,1,3,7,12,1,9,4,1,3,7,12,2,7,1,3,1,0,2,5,6,1,3,8,6,5,4,9,1,3,8,6,5,4,9,
  7,8,1,6,2,0,1,4,9,1,6,2,0,1,4,9,0,3,7,0,3,7,14,1,8,6,2,5,4,9,1,8,6,2,5,4,9,2,14,0,
  12,7,10,2,10,1,9,4,1,3,8,14,1,11,9,4,1,3,7,1,9,4,1,3,8,14,11,1,9,4,1,3,8,14,1,10,9,4,1,3,
  7,1,9,4,1,3,8,14,0,9,10,1,9,4,1,3,8,14,2,10,1,9,4,1,3,8,14,11,1,9,4,1,3,8,14,0,9,10,1,9,
  4,1,3,8,14,0,9,10,1,9,4,1,3,8,14,10,2,14,10,2,10,1,11,9,4,1,3,7,1,9,4,1,3,8,14,1,9,4,1,3,
  8,14,11,1,10,9,4,1,3,7,1,9,4,1,3,8,14,1,9,4,1,3,8,14,0,9,10,2,10,0,12,7,1,9,4,1,3,8,14,11,
  0,9,10,1,9,4,1,3,8,14,1,9,4,1,3,8,14,0,9,10,1,9,4,1,3,8,14,1,9,4,1,3,8,14,10,14,10,2,10,1,
  11,9,4,1,3,7,1,11,9,4,1,3,7,1,9,4,1,3,8,14,1,9,4,1,3,8,14,2,10,0,12,7,1,9,4,1,3,8,14,1,
  9,4,1,3,8,14,2,10,1,9,4,1,3,8,14,1,9,4,1,3,8,14,1,9,4,1,3,8,14,1,9,4,1,3,8,14,1,5,2,0,
  1,4,9,1,5,2,0,1,4,9,12,1,6,2,5,4,1,3,1,6,2,5,4,1,3,1,6,2,0,1,4,9,1,6,2,0,1,4,9,12,
  13,1,12,6,2,0,1,3,1,12,6,2,0,1,3,1,12,6,2,5,4,9,1,12,6,2,5,4,9,2,13,14,1,12,6,2,0,1,3,1,
  12,6,2,0,1,3,1,12,6,2,5,4,9,1,12,6,2,5,4,9,0,12,13,15,2,15,0,7,3,1,13,12,6,5,4,9,1,13,12,6,
  5,4,9,0,13,14,2,15,1,13,12,6,5,4,9,1,13,12,6,5,4,9,0,13,14,1,13,12,6,5,4,9,1,13,12,6,5,4,9,0,
  13,14,13,14,1,12,6,2,0,1,3,1,12,6,2,0,1,3,1,12,6,2,5,4,9,1,12,6,2,5,4,9,0,12,13,0,12,13]
private theorem hc_17_95 : checkStream 17 300 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[6,4,2],[5,2],[3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[9,3],[9,4,3],[9,4],[9,4],[8,7,6,5],[],[]] s_17_95 = some [] := by rfl
private lemma n_17_95 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[6,4,2],[5,2],[3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[9,3],[9,4,3],[9,4],[9,4],[8,7,6,5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_95

private def s_17_96 : List Nat := [
  7,0,5,2,2,6,1,2,0,1,4,5,7,2,6,0,10,9,8,1,3,1,4,5,2,6,1,7,5,2,6,10,9,1,3,1,4,5,2,6,
  10,1,6,2,0,1,4,9,1,9,4,1,0,2,6,1,6,2,0,1,3,8,11,1,9,4,1,0,2,6,1,9,4,1,3,7,8,0,9,10,
  11,12,1,6,2,0,1,3,8,0,6,10,1,6,2,5,4,9,11,1,6,2,5,4,9,11,2,6,8,1,7,5,2,6,11,9,1,3,1,4,
  5,2,6,1,3,1,4,5,2,6,10,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,3,7,8,10,11,1,9,4,1,0,2,
  6,1,6,2,0,1,3,8,0,9,10,0,9,10,12,1,6,2,0,1,3,8,1,6,2,5,4,9,10,1,6,2,5,4,9,10,0,6,11,6,
  12,1,6,2,0,1,3,7,1,6,2,0,1,4,9,1,6,2,0,1,4,9,2,12,13,1,6,2,0,1,3,7,1,6,2,0,1,4,9,1,
  6,2,0,1,4,9,0,6,12,14,1,12,6,2,0,1,3,1,12,6,2,5,4,9,1,12,6,2,5,4,9,0,12,13,14,12,13,1,6,2,
  0,1,3,7,1,6,2,0,1,4,9,1,6,2,0,1,4,9,0,6,12,0,6,12,13,1,5,2,0,1,4,9,1,5,2,0,1,4,9,12,
  1,7,3,1,4,5,2,0,7,3,2,10,1,12,7,3,1,0,2,1,12,7,5,4,1,3,1,12,7,3,1,4,9,12,0,10,9,1,7,3,
  1,4,9,10,13,1,10,9,4,1,0,2,1,10,9,4,5,7,3,0,10,9,0,10,12,13,6,2,6,1,2,5,7,12,10,9,1,2,0,1,
  3,7,12,1,2,5,4,9,10,13,1,2,5,4,9,10,13,1,2,5,7,12,10,9,1,2,0,1,3,7,12,1,2,5,4,9,10,13,1,2,
  5,4,9,10,13,2,11,1,12,7,3,1,0,2,1,12,7,5,4,1,3,1,12,7,3,1,4,9,12,1,7,3,1,4,9,11,13,1,11,9,
  4,1,0,2,1,11,9,4,5,7,3,0,11,9,0,11,12,13,6,2,6,1,2,5,7,12,11,9,1,2,0,1,3,7,12,1,2,5,4,9,
  11,13,1,2,5,4,9,11,13,1,2,5,7,12,11,9,1,2,0,1,3,7,12,1,2,5,4,9,11,13,1,2,5,4,9,11,13,12,13,1,
  12,7,3,1,0,2,1,12,7,5,4,1,3,1,12,7,3,1,4,9,1,12,7,3,1,4,9,2,13,14,1,12,7,3,1,0,2,1,12,7,
  5,4,1,3,1,12,7,3,1,4,9,1,12,7,3,1,4,9,0,12,13,15,1,13,14,12,7,5,2,2,15,1,8,3,7,5,4,9,1,8,
  3,7,5,4,9,0,13,14,1,13,12,7,5,4,9,1,13,12,7,5,4,9,0,13,14,13,14,1,12,7,3,1,0,2,1,12,7,5,4,1,
  3,1,12,7,3,1,4,9,1,12,7,3,1,4,9,0,12,13,0,12,13]
private theorem hc_17_96 : checkStream 17 300 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[7,4,2],[2],[5,3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[6,9,3],[5,9,4,3],[9,4],[9,4],[8,7,6,5],[],[]] s_17_96 = some [] := by rfl
private lemma n_17_96 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[7,4,2],[2],[5,3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[6,9,3],[5,9,4,3],[9,4],[9,4],[8,7,6,5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_96

private def s_17_97 : List Nat := [
  8,0,5,2,2,6,1,2,0,1,4,5,8,2,6,0,10,9,7,1,3,1,4,5,2,6,1,8,5,2,6,10,9,1,3,1,4,5,2,6,
  10,1,6,2,0,1,4,9,1,9,4,1,0,2,6,1,6,2,0,1,3,7,11,1,9,4,1,0,2,6,1,9,4,1,3,8,7,0,9,10,
  11,12,1,6,2,0,1,3,7,0,6,10,1,6,2,5,4,9,11,1,6,2,5,4,9,11,2,6,7,1,8,5,2,6,11,9,1,3,1,4,
  5,2,6,1,3,1,4,5,2,6,10,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,3,8,7,10,11,1,9,4,1,0,2,
  6,1,6,2,0,1,3,7,0,9,10,0,9,10,12,1,6,2,0,1,3,7,1,6,2,5,4,9,10,1,6,2,5,4,9,10,0,6,11,6,
  12,1,6,2,0,1,3,8,1,6,2,0,1,4,9,1,6,2,0,1,4,9,2,12,13,1,6,2,0,1,3,8,1,6,2,0,1,4,9,1,
  6,2,0,1,4,9,0,6,12,14,1,12,6,2,0,1,3,1,12,6,2,5,4,9,1,12,6,2,5,4,9,0,12,13,14,12,13,1,6,2,
  0,1,3,8,1,6,2,0,1,4,9,1,6,2,0,1,4,9,0,6,12,0,6,12,13,1,5,2,0,1,4,9,1,5,2,0,1,4,9,12,
  1,8,3,1,4,5,2,0,8,3,2,10,1,12,8,3,1,0,2,1,12,8,5,4,1,3,1,12,8,3,1,4,9,12,0,10,9,1,8,3,
  1,4,9,10,13,1,10,9,4,1,0,2,1,10,9,4,5,8,3,0,10,9,0,10,12,13,6,2,6,1,2,5,8,12,10,9,1,2,0,1,
  3,8,12,1,2,5,4,9,10,13,1,2,5,4,9,10,13,1,2,5,8,12,10,9,1,2,0,1,3,8,12,1,2,5,4,9,10,13,1,2,
  5,4,9,10,13,2,11,1,12,8,3,1,0,2,1,12,8,5,4,1,3,1,12,8,3,1,4,9,12,1,8,3,1,4,9,11,13,1,11,9,
  4,1,0,2,1,11,9,4,5,8,3,0,11,9,0,11,12,13,6,2,6,1,2,5,8,12,11,9,1,2,0,1,3,8,12,1,2,5,4,9,
  11,13,1,2,5,4,9,11,13,1,2,5,8,12,11,9,1,2,0,1,3,8,12,1,2,5,4,9,11,13,1,2,5,4,9,11,13,12,13,1,
  12,8,3,1,0,2,1,12,8,5,4,1,3,1,12,8,3,1,4,9,1,12,8,3,1,4,9,2,13,14,1,12,8,3,1,0,2,1,12,8,
  5,4,1,3,1,12,8,3,1,4,9,1,12,8,3,1,4,9,0,12,13,15,1,13,14,12,8,5,2,2,15,1,7,3,8,5,4,9,1,7,
  3,8,5,4,9,0,13,14,1,13,12,8,5,4,9,1,13,12,8,5,4,9,0,13,14,13,14,1,12,8,3,1,0,2,1,12,8,5,4,1,
  3,1,12,8,3,1,4,9,1,12,8,3,1,4,9,0,12,13,0,12,13]
private theorem hc_17_97 : checkStream 17 300 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[8,4,2],[2],[3],[5,3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[7,6,9,3],[5,9,4,3],[5,9,4],[9,4],[8,7,6,5],[],[]] s_17_97 = some [] := by rfl
private lemma n_17_97 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[8,4,2],[2],[3],[5,3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[7,6,9,3],[5,9,4,3],[5,9,4],[9,4],[8,7,6,5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_97

private def s_17_98 : List Nat := [
  12,0,7,3,1,5,2,0,1,4,9,1,5,2,0,1,4,9,13,1,12,5,4,1,0,2,1,12,5,2,0,1,3,1,12,5,2,0,1,3,
  1,12,7,3,1,4,9,1,12,7,3,1,4,9,13,8,2,8,1,3,1,0,2,5,12,1,3,7,12,5,4,9,1,3,7,12,5,4,9,1,
  3,1,4,5,12,13,1,3,1,4,5,12,13,16,1,8,3,1,4,5,2,0,8,3,1,8,6,2,5,4,9,1,8,6,2,5,4,9,1,8,
  6,2,5,12,13,1,8,6,2,5,12,13,1,3,1,0,2,5,12,1,3,7,12,5,4,9,1,3,7,12,5,4,9,1,3,1,4,5,12,13,
  1,3,1,4,5,12,13,8]
private theorem hc_17_98 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[12,4,2],[2],[12,3],[3],[11,10,4],[9],[9],[7,5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[11,10,8,7,6,9,3],[12,5,9,4,3],[5,9,4],[5,9,4],[8,7,6,5],[5],[5],[6]] s_17_98 = some [] := by rfl
private lemma n_17_98 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[12,4,2],[2],[12,3],[3],[11,10,4],[9],[9],[7,5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[11,10,8,7,6,9,3],[12,5,9,4,3],[5,9,4],[5,9,4],[8,7,6,5],[5],[5],[6]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_98

private def s_17_99 : List Nat := [
  12,1,5,2,0,1,4,9,1,5,2,0,1,4,9,13,1,12,5,4,1,0,2,1,12,5,2,0,1,3,1,12,5,2,0,1,3,1,12,8,
  3,1,4,9,1,12,8,3,1,4,9,13,7,2,7,1,3,1,0,2,5,12,1,3,8,12,5,4,9,1,3,8,12,5,4,9,1,3,1,4,
  5,12,13,1,3,1,4,5,12,13,16,1,7,3,1,4,5,2,0,7,3,1,7,6,2,5,4,9,1,7,6,2,5,4,9,1,7,6,2,5,
  12,13,1,7,6,2,5,12,13,1,3,1,0,2,5,12,1,3,8,12,5,4,9,1,3,8,12,5,4,9,1,3,1,4,5,12,13,1,3,1,
  4,5,12,13,7]
private theorem hc_17_99 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[12,4,2],[2],[3],[12,3],[11,10,4],[9],[9],[8,5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[11,10,8,7,6,9,3],[12,5,9,4,3],[12,5,9,4],[5,9,4],[8,7,6,5],[5],[5],[7,6]] s_17_99 = some [] := by rfl
private lemma n_17_99 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[12,4,2],[2],[3],[12,3],[11,10,4],[9],[9],[8,5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[11,10,8,7,6,9,3],[12,5,9,4,3],[12,5,9,4],[5,9,4],[8,7,6,5],[5],[5],[7,6]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_99

private def s_17_100 : List Nat := [
  12,13,1,12,5,4,1,0,2,1,12,5,2,0,1,3,1,12,5,2,0,1,3,2,13,0,10,9,2,10,2,14,0,13,10,1,12,5,2,0,
  1,3,1,12,5,2,0,1,3,1,12,5,2,6,10,9,15,1,14,12,5,4,9,10,1,14,12,5,4,1,3,1,14,12,5,4,1,3,1,14,
  13,12,5,4,9,15,1,13,12,5,4,1,3,1,13,12,5,4,1,3,1,13,14,12,5,4,9,0,13,12,14,1,12,5,4,1,0,2,1,12,
  5,2,0,1,3,1,12,5,2,0,1,3,2,11,1,9,10,13,12,5,2,1,14,12,5,4,1,3,1,14,12,5,4,1,3,0,9,10,6,2,
  6,0,7,3,1,2,0,1,4,9,10,1,2,0,1,4,9,11,2,6,1,2,0,1,4,9,10,1,2,0,1,4,9,11,1,2,0,1,4,9,
  10,1,2,0,1,4,9,11,0,13,10,16,2,16,1,6,2,5,4,1,3,1,6,2,5,4,1,3,1,6,2,0,1,4,9,1,6,2,5,4,
  9,10,1,14,12,5,4,1,3,1,14,12,5,4,1,3,1,14,13,12,5,4,9,1,14,12,5,4,9,10,14,1,12,5,4,1,0,2,1,12,
  5,2,0,1,3,1,12,5,2,0,1,3,0,12,13,2,14,0,12,13,6,2,6,0,7,3,1,2,5,12,14,11,9,1,2,5,12,13,10,9,
  1,2,5,4,9,10,13,1,2,5,4,9,11,14,2,6,1,2,5,12,14,11,9,1,2,5,12,13,10,9,1,2,5,4,9,10,13,1,2,5,
  4,9,11,14,1,2,5,12,14,11,9,1,2,5,12,13,10,9,1,2,5,4,9,10,13,1,2,5,4,9,11,14,0,12,13,14,2,13,2,11,
  2,14,0,13,11,1,12,5,2,0,1,3,1,12,5,2,0,1,3,1,12,5,2,6,11,9,15,1,14,12,5,4,9,11,1,14,12,5,4,1,
  3,1,14,12,5,4,1,3,1,14,13,12,5,4,9,15,1,13,12,5,4,1,3,1,13,12,5,4,1,3,1,13,14,12,5,4,9,0,13,12,
  14,1,12,5,4,1,0,2,1,12,5,2,0,1,3,1,12,5,2,0,1,3,2,10,1,9,11,13,12,5,2,1,14,12,5,4,1,3,1,14,
  12,5,4,1,3,0,9,11,6,2,6,0,7,3,1,2,0,1,4,9,11,1,2,0,1,4,9,10,2,6,1,2,0,1,4,9,11,1,2,0,
  1,4,9,10,1,2,0,1,4,9,11,1,2,0,1,4,9,10,0,13,11,16,2,16,1,6,2,5,4,1,3,1,6,2,5,4,1,3,1,6,
  2,0,1,4,9,1,6,2,5,4,9,11,1,14,12,5,4,1,3,1,14,12,5,4,1,3,1,14,13,12,5,4,9,1,14,12,5,4,9,11,
  14,1,12,5,4,1,0,2,1,12,5,2,0,1,3,1,12,5,2,0,1,3,2,14,0,10,9,0,12,13,6,2,6,0,7,3,1,2,5,12,
  13,11,9,1,2,5,12,14,10,9,1,2,5,4,9,11,13,1,2,5,4,9,10,14,2,6,1,2,5,12,13,11,9,1,2,5,12,14,10,9,
  1,2,5,4,9,11,13,1,2,5,4,9,10,14,1,2,5,12,13,11,9,1,2,5,12,14,10,9,1,2,5,4,9,11,13,1,2,5,4,9,
  10,14,0,12,13,0,12,13,14,2,13,15,2,15,1,6,2,5,4,1,3,1,6,2,5,4,1,3,1,6,2,0,1,4,9,1,6,2,0,1,
  4,9,0,13,12,16,1,15,13,14,12,5,2,1,15,6,2,0,1,3,1,15,6,2,0,1,3,1,15,6,2,5,4,9,1,15,6,2,5,4,
  9,0,15,13,1,13,12,5,4,1,3,1,13,12,5,4,1,3,1,13,14,12,5,4,9,1,13,14,12,5,4,9,0,13,12,15,13,14,1,12,
  5,4,1,0,2,1,12,5,2,0,1,3,1,12,5,2,0,1,3,2,14,0,10,9,0,12,13,0,12,13,2,14,0,12,13,0,12,13,0,12,
  13,0,12,13]
private theorem hc_17_100 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[12,4,2],[2],[3],[3],[11,10,4],[9],[9],[13,5],[12]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[11,10,8,7,6,9,3],[12,5,9,4,3],[12,5,9,4],[12,5,9,4],[8,7,6,5],[12,5],[12,5],[11,10,8,7,6],[]] s_17_100 = some [] := by rfl
private lemma n_17_100 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[12,4,2],[2],[3],[3],[11,10,4],[9],[9],[13,5],[12]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[11,10,8,7,6,9,3],[12,5,9,4,3],[12,5,9,4],[12,5,9,4],[8,7,6,5],[12,5],[12,5],[11,10,8,7,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_100

private lemma n_17_101 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[12,4,2],[2],[3],[3],[11,10,4],[9],[9],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[11,10,8,7,6,9,3],[5,9,4,3],[5,9,4],[5,9,4],[8,7,6,5],[5],[5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 12) (by omega) (by decide) (cs := [6,7,8,10,11]) rfl (
    StepProof.c4 5 2 rfl (
    StepProof.sub (fun hs' => n_17_98 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_99 hcard hdegr hdeg3 hno hs') (
    StepProof.c8 5 2 0 1 4 9 rfl (
    StepProof.c8 5 2 0 1 4 9 rfl (
    StepProof.nil (fun _ _ hs' => n_17_100 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_17_102 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[4,2],[2],[3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[9,3],[9,4,3],[9,4],[9,4],[8,7,6,5],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [6,7,8,10,11]) rfl (
    StepProof.sub (fun hs' => n_17_95 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_96 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_97 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 4 9 rfl (
    StepProof.c4 4 9 rfl (
    StepProof.nil (fun _ _ hs' => n_17_101 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_17_103 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[4,2],[2],[3],[3],[10,4],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[9,3],[9,4,3],[9,4],[9,4],[8,7,6,5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 9) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_102 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_104 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,5,1],[4,2],[2],[3],[3],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,3,2],[3],[4,3],[4],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 9) (by omega) (by decide) (cs := [5,6,7,8]) rfl (
    StepProof.sub (fun hs' => n_17_93 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_94 hcard hdegr hdeg3 hno hs') (
    StepProof.c8 4 5 2 0 1 3 rfl (
    StepProof.c8 4 5 2 0 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_17_103 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private lemma n_17_105 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 9 [[2,1],[4,3,0],[6,5,0],[8,7,1],[5,1],[4,2],[2],[3],[3]] [[],[2],[4,3,1],[6,5,4,2],[3,2],[3],[3],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [6,7,8]) rfl (
    StepProof.c4 5 2 rfl (
    StepProof.c4 1 3 rfl (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_17_104 hcard hdegr hdeg3 hno hs')
    )    )    ))

private def s_17_106 : List Nat := [
  6,0,4,9,1,2,5,9,4,1,3,1,2,5,9,4,1,3,0,2,5,9,1,4,6,2,0,1,3,1,4,6,2,0,1,3,0,4,6,11,
  2,11,1,5,2,6,4,1,3,1,5,2,6,4,1,3,1,5,2,0,1,4,6,12,1,11,5,2,0,1,3,1,11,5,2,0,1,3,2,10,
  1,12,11,9,4,1,3,1,12,11,9,4,1,3,12,1,11,5,9,4,6,10,13,1,10,6,2,0,1,3,1,10,6,2,0,1,3,0,10,12,
  13,7,2,7,1,3,1,4,6,10,12,1,3,1,4,6,10,13,1,3,1,4,6,10,13,1,3,1,4,6,10,12,1,3,1,4,6,10,13,1,
  3,1,4,6,10,13,12,13,1,12,11,9,4,1,3,1,12,11,9,4,1,3,1,12,11,5,9,4,6,2,13,14,1,12,11,9,4,1,3,1,
  12,11,9,4,1,3,1,12,11,5,9,4,6,0,12,13,10,2,10,0,7,3,1,6,2,5,11,12,13,1,6,2,5,11,12,14,2,10,1,6,
  2,5,11,12,13,1,6,2,5,11,12,14,1,6,2,5,11,12,13,1,6,2,5,11,12,14,13,14,1,12,11,9,4,1,3,1,12,11,9,4,
  1,3,1,12,11,5,9,4,6,0,12,13,0,12,13,1,9,5,2,0,1,3,1,9,5,2,0,1,3,1,9,4,1,0,2,6,11,5,2,7,
  1,5,2,6,4,1,3,1,5,2,0,1,4,6,1,5,2,6,4,9,11,1,5,2,6,4,9,11,14,0,7,3,1,7,3,1,0,2,6,1,
  7,3,1,4,9,11,1,7,3,1,4,9,11,14,10,1,6,4,9,5,7,3,2,10,0,12,11,1,6,4,1,3,7,14,1,6,4,1,3,7,
  14,2,10,1,6,4,1,3,7,14,1,6,4,1,3,7,14,1,6,4,1,3,7,14,1,6,4,1,3,7,14,2,8,1,5,2,6,4,1,3,
  1,5,2,0,1,4,6,1,5,2,6,4,9,11,1,5,2,6,4,9,11,14,0,8,3,1,8,3,1,0,2,6,1,8,3,1,4,9,11,1,
  8,3,1,4,9,11,14,10,1,6,4,9,5,8,3,2,10,0,12,11,1,6,4,1,3,8,14,1,6,4,1,3,8,14,2,10,1,6,4,1,
  3,8,14,1,6,4,1,3,8,14,1,6,4,1,3,8,14,1,6,4,1,3,8,14,0,2,6,0,9,11,0,9,11,14,1,5,2,6,4,1,
  3,1,5,2,6,4,1,3,1,5,2,0,1,4,6,1,5,2,6,4,9,11,1,5,2,6,4,9,11,14,7,2,7,1,8,3,1,0,2,6,
  1,8,3,1,4,9,11,1,8,3,1,4,9,11,1,3,1,0,2,5,14,1,3,1,0,2,5,14,2,7,1,10,6,2,5,9,11,1,10,6,
  2,5,9,11,1,3,1,0,2,5,14,1,3,1,0,2,5,14,2,7,0,12,11,1,3,1,0,2,5,14,1,3,1,0,2,5,14,2,7,1,
  3,1,0,2,5,14,1,3,1,0,2,5,14,1,3,1,0,2,5,14,1,3,1,0,2,5,14]
private theorem hc_17_106 : checkStream 17 300 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[9,2],[4,2],[3],[3],[5,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[4,3],[3],[4],[4],[]] s_17_106 = some [] := by rfl
private lemma n_17_106 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[9,2],[4,2],[3],[3],[5,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[4,3],[3],[4],[4],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_106

private def s_17_107 : List Nat := [
  5,1,2,6,9,4,1,3,1,2,6,9,4,1,3,5,9,1,4,6,2,0,1,3,1,4,6,2,0,1,3,1,6,4,1,0,2,5,1,6,
  4,1,0,2,5,12,1,9,6,2,0,1,3,1,9,6,2,0,1,3,1,9,4,1,0,2,5,1,9,4,1,0,2,5,12,7,2,7,1,3,
  1,4,6,2,5,1,3,1,4,6,2,5,1,3,1,4,6,9,12,1,3,1,4,6,9,12,8,1,3,1,4,6,2,5,1,3,1,4,6,2,
  5,1,3,1,4,6,9,12,1,3,1,4,6,9,12,0,3,7,15,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,4,9,12,
  1,7,3,1,4,9,12,0,7,8,1,3,1,4,6,2,5,1,3,1,4,6,2,5,1,3,1,4,6,9,12,1,3,1,4,6,9,12,7,8,
  1,3,1,4,6,2,5,1,3,1,4,6,2,5,1,3,1,4,6,9,12,1,3,1,4,6,9,12,0,3,7,0,3,7]
private theorem hc_17_107 : checkStream 17 300 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[9,4,2],[3],[3],[6,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[9,4,3],[3],[4],[4],[5]] s_17_107 = some [] := by rfl
private lemma n_17_107 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[9,4,2],[3],[3],[6,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[9,4,3],[3],[4],[4],[5]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_107

private def s_17_108 : List Nat := [
  5,2,7,1,5,2,6,4,1,3,1,5,2,0,1,4,9,1,5,2,0,1,4,9,8,1,3,7,5,6,4,9,1,3,7,5,6,4,9,0,
  3,7,8,12,1,7,5,2,6,4,9,1,7,5,2,6,4,9,2,12,0,13,8,10,2,10,1,9,4,1,3,7,12,1,11,9,4,1,3,8,
  1,9,4,1,3,7,12,11,1,9,4,1,3,7,12,1,10,9,4,1,3,8,1,9,4,1,3,7,12,0,9,10,1,9,4,1,3,7,12,2,
  10,1,9,4,1,3,7,12,11,1,9,4,1,3,7,12,0,9,10,1,9,4,1,3,7,12,0,9,10,1,9,4,1,3,7,12,10,2,12,10,
  2,10,1,11,9,4,1,3,8,1,9,4,1,3,7,12,1,9,4,1,3,7,12,11,1,10,9,4,1,3,8,1,9,4,1,3,7,12,1,9,
  4,1,3,7,12,0,9,10,2,10,0,13,8,1,9,4,1,3,7,12,11,0,9,10,1,9,4,1,3,7,12,1,9,4,1,3,7,12,0,9,
  10,1,9,4,1,3,7,12,1,9,4,1,3,7,12,10,12,10,2,10,1,11,9,4,1,3,8,1,11,9,4,1,3,8,1,9,4,1,3,7,
  12,1,9,4,1,3,7,12,2,10,0,13,8,1,9,4,1,3,7,12,1,9,4,1,3,7,12,2,10,1,9,4,1,3,7,12,1,9,4,1,
  3,7,12,1,9,4,1,3,7,12,1,9,4,1,3,7,12,2,7,1,3,1,0,2,6,5,1,3,8,5,6,4,9,1,3,8,5,6,4,9,
  7,8,1,5,2,0,1,4,9,1,5,2,0,1,4,9,0,3,7,0,3,7,14,1,8,5,2,6,4,9,1,8,5,2,6,4,9,2,14,0,
  12,7,10,2,10,1,9,4,1,3,8,14,1,11,9,4,1,3,7,1,9,4,1,3,8,14,11,1,9,4,1,3,8,14,1,10,9,4,1,3,
  7,1,9,4,1,3,8,14,0,9,10,1,9,4,1,3,8,14,2,10,1,9,4,1,3,8,14,11,1,9,4,1,3,8,14,0,9,10,1,9,
  4,1,3,8,14,0,9,10,1,9,4,1,3,8,14,10,2,14,10,2,10,1,11,9,4,1,3,7,1,9,4,1,3,8,14,1,9,4,1,3,
  8,14,11,1,10,9,4,1,3,7,1,9,4,1,3,8,14,1,9,4,1,3,8,14,0,9,10,2,10,0,12,7,1,9,4,1,3,8,14,11,
  0,9,10,1,9,4,1,3,8,14,1,9,4,1,3,8,14,0,9,10,1,9,4,1,3,8,14,1,9,4,1,3,8,14,10,14,10,2,10,1,
  11,9,4,1,3,7,1,11,9,4,1,3,7,1,9,4,1,3,8,14,1,9,4,1,3,8,14,2,10,0,12,7,1,9,4,1,3,8,14,1,
  9,4,1,3,8,14,2,10,1,9,4,1,3,8,14,1,9,4,1,3,8,14,1,9,4,1,3,8,14,1,9,4,1,3,8,14,1,6,2,0,
  1,4,9,1,6,2,0,1,4,9,12,1,5,2,6,4,1,3,1,5,2,6,4,1,3,1,5,2,0,1,4,9,1,5,2,0,1,4,9,12,
  13,1,12,5,2,0,1,3,1,12,5,2,0,1,3,1,12,5,2,6,4,9,1,12,5,2,6,4,9,2,13,14,1,12,5,2,0,1,3,1,
  12,5,2,0,1,3,1,12,5,2,6,4,9,1,12,5,2,6,4,9,0,12,13,15,2,15,0,7,3,1,13,12,5,6,4,9,1,13,12,5,
  6,4,9,0,13,14,2,15,1,13,12,5,6,4,9,1,13,12,5,6,4,9,0,13,14,1,13,12,5,6,4,9,1,13,12,5,6,4,9,0,
  13,14,13,14,1,12,5,2,0,1,3,1,12,5,2,0,1,3,1,12,5,2,6,4,9,1,12,5,2,6,4,9,0,12,13,0,12,13]
private theorem hc_17_108 : checkStream 17 300 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[6,2],[5,4,2],[3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[9,4,3],[9,3],[9,4],[9,4],[8,7,6,5],[],[]] s_17_108 = some [] := by rfl
private lemma n_17_108 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[6,2],[5,4,2],[3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[9,4,3],[9,3],[9,4],[9,4],[8,7,6,5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_108

private def s_17_109 : List Nat := [
  7,0,6,2,2,5,1,2,0,1,4,6,7,2,5,0,10,9,8,1,3,1,4,6,2,5,1,7,6,2,5,10,9,1,3,1,4,6,2,5,
  10,1,5,2,0,1,4,9,1,9,4,1,0,2,5,1,5,2,0,1,3,8,11,1,9,4,1,0,2,5,1,9,4,1,3,7,8,0,9,10,
  11,12,1,5,2,0,1,3,8,0,5,10,1,5,2,6,4,9,11,1,5,2,6,4,9,11,2,5,8,1,7,6,2,5,11,9,1,3,1,4,
  6,2,5,1,3,1,4,6,2,5,10,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,3,7,8,10,11,1,9,4,1,0,2,
  5,1,5,2,0,1,3,8,0,9,10,0,9,10,12,1,5,2,0,1,3,8,1,5,2,6,4,9,10,1,5,2,6,4,9,10,0,5,11,5,
  12,1,5,2,0,1,3,7,1,5,2,0,1,4,9,1,5,2,0,1,4,9,2,12,13,1,5,2,0,1,3,7,1,5,2,0,1,4,9,1,
  5,2,0,1,4,9,0,5,12,14,1,12,5,2,0,1,3,1,12,5,2,6,4,9,1,12,5,2,6,4,9,0,12,13,14,12,13,1,5,2,
  0,1,3,7,1,5,2,0,1,4,9,1,5,2,0,1,4,9,0,5,12,0,5,12,13,1,6,2,0,1,4,9,1,6,2,0,1,4,9,12,
  1,7,3,1,4,6,2,0,7,3,2,10,1,12,7,3,1,0,2,1,12,7,6,4,1,3,1,12,7,3,1,4,9,12,0,10,9,1,7,3,
  1,4,9,10,13,1,10,9,4,1,0,2,1,10,9,4,6,7,3,0,10,9,0,10,12,13,5,2,5,1,2,6,7,12,10,9,1,2,0,1,
  3,7,12,1,2,6,4,9,10,13,1,2,6,4,9,10,13,1,2,6,7,12,10,9,1,2,0,1,3,7,12,1,2,6,4,9,10,13,1,2,
  6,4,9,10,13,2,11,1,12,7,3,1,0,2,1,12,7,6,4,1,3,1,12,7,3,1,4,9,12,1,7,3,1,4,9,11,13,1,11,9,
  4,1,0,2,1,11,9,4,6,7,3,0,11,9,0,11,12,13,5,2,5,1,2,6,7,12,11,9,1,2,0,1,3,7,12,1,2,6,4,9,
  11,13,1,2,6,4,9,11,13,1,2,6,7,12,11,9,1,2,0,1,3,7,12,1,2,6,4,9,11,13,1,2,6,4,9,11,13,12,13,1,
  12,7,3,1,0,2,1,12,7,6,4,1,3,1,12,7,3,1,4,9,1,12,7,3,1,4,9,2,13,14,1,12,7,3,1,0,2,1,12,7,
  6,4,1,3,1,12,7,3,1,4,9,1,12,7,3,1,4,9,0,12,13,15,1,13,14,12,7,6,2,2,15,1,8,3,7,6,4,9,1,8,
  3,7,6,4,9,0,13,14,1,13,12,7,6,4,9,1,13,12,7,6,4,9,0,13,14,13,14,1,12,7,3,1,0,2,1,12,7,6,4,1,
  3,1,12,7,3,1,4,9,1,12,7,3,1,4,9,0,12,13,0,12,13]
private theorem hc_17_109 : checkStream 17 300 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[7,4,2],[6,3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[6,9,4,3],[5,9,3],[9,4],[9,4],[8,7,6,5],[],[]] s_17_109 = some [] := by rfl
private lemma n_17_109 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[7,4,2],[6,3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[6,9,4,3],[5,9,3],[9,4],[9,4],[8,7,6,5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_109

private def s_17_110 : List Nat := [
  8,0,6,2,2,5,1,2,0,1,4,6,8,2,5,0,10,9,7,1,3,1,4,6,2,5,1,8,6,2,5,10,9,1,3,1,4,6,2,5,
  10,1,5,2,0,1,4,9,1,9,4,1,0,2,5,1,5,2,0,1,3,7,11,1,9,4,1,0,2,5,1,9,4,1,3,8,7,0,9,10,
  11,12,1,5,2,0,1,3,7,0,5,10,1,5,2,6,4,9,11,1,5,2,6,4,9,11,2,5,7,1,8,6,2,5,11,9,1,3,1,4,
  6,2,5,1,3,1,4,6,2,5,10,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,3,8,7,10,11,1,9,4,1,0,2,
  5,1,5,2,0,1,3,7,0,9,10,0,9,10,12,1,5,2,0,1,3,7,1,5,2,6,4,9,10,1,5,2,6,4,9,10,0,5,11,5,
  12,1,5,2,0,1,3,8,1,5,2,0,1,4,9,1,5,2,0,1,4,9,2,12,13,1,5,2,0,1,3,8,1,5,2,0,1,4,9,1,
  5,2,0,1,4,9,0,5,12,14,1,12,5,2,0,1,3,1,12,5,2,6,4,9,1,12,5,2,6,4,9,0,12,13,14,12,13,1,5,2,
  0,1,3,8,1,5,2,0,1,4,9,1,5,2,0,1,4,9,0,5,12,0,5,12,13,1,6,2,0,1,4,9,1,6,2,0,1,4,9,12,
  1,8,3,1,4,6,2,0,8,3,2,10,1,12,8,3,1,0,2,1,12,8,6,4,1,3,1,12,8,3,1,4,9,12,0,10,9,1,8,3,
  1,4,9,10,13,1,10,9,4,1,0,2,1,10,9,4,6,8,3,0,10,9,0,10,12,13,5,2,5,1,2,6,8,12,10,9,1,2,0,1,
  3,8,12,1,2,6,4,9,10,13,1,2,6,4,9,10,13,1,2,6,8,12,10,9,1,2,0,1,3,8,12,1,2,6,4,9,10,13,1,2,
  6,4,9,10,13,2,11,1,12,8,3,1,0,2,1,12,8,6,4,1,3,1,12,8,3,1,4,9,12,1,8,3,1,4,9,11,13,1,11,9,
  4,1,0,2,1,11,9,4,6,8,3,0,11,9,0,11,12,13,5,2,5,1,2,6,8,12,11,9,1,2,0,1,3,8,12,1,2,6,4,9,
  11,13,1,2,6,4,9,11,13,1,2,6,8,12,11,9,1,2,0,1,3,8,12,1,2,6,4,9,11,13,1,2,6,4,9,11,13,12,13,1,
  12,8,3,1,0,2,1,12,8,6,4,1,3,1,12,8,3,1,4,9,1,12,8,3,1,4,9,2,13,14,1,12,8,3,1,0,2,1,12,8,
  6,4,1,3,1,12,8,3,1,4,9,1,12,8,3,1,4,9,0,12,13,15,1,13,14,12,8,6,2,2,15,1,7,3,8,6,4,9,1,7,
  3,8,6,4,9,0,13,14,1,13,12,8,6,4,9,1,13,12,8,6,4,9,0,13,14,13,14,1,12,8,3,1,0,2,1,12,8,6,4,1,
  3,1,12,8,3,1,4,9,1,12,8,3,1,4,9,0,12,13,0,12,13]
private theorem hc_17_110 : checkStream 17 300 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[8,4,2],[3],[6,3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[6,9,4,3],[7,5,9,3],[6,9,4],[9,4],[8,7,6,5],[],[]] s_17_110 = some [] := by rfl
private lemma n_17_110 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[8,4,2],[3],[6,3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[6,9,4,3],[7,5,9,3],[6,9,4],[9,4],[8,7,6,5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_110

private def s_17_111 : List Nat := [
  12,0,7,3,1,6,2,0,1,4,9,1,6,2,0,1,4,9,13,1,12,6,4,1,0,2,1,12,6,2,0,1,3,1,12,6,2,0,1,3,
  1,12,7,3,1,4,9,1,12,7,3,1,4,9,13,8,2,8,1,3,1,0,2,6,12,1,3,7,12,6,4,9,1,3,7,12,6,4,9,1,
  3,1,4,6,12,13,1,3,1,4,6,12,13,16,1,8,3,1,4,6,2,0,8,3,1,8,5,2,6,4,9,1,8,5,2,6,4,9,1,8,
  5,2,6,12,13,1,8,5,2,6,12,13,1,3,1,0,2,6,12,1,3,7,12,6,4,9,1,3,7,12,6,4,9,1,3,1,4,6,12,13,
  1,3,1,4,6,12,13,8]
private theorem hc_17_111 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[12,4,2],[12,3],[3],[11,10,4],[9],[9],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[12,6,9,4,3],[11,10,8,7,5,9,3],[6,9,4],[6,9,4],[8,7,6,5],[6],[6],[5]] s_17_111 = some [] := by rfl
private lemma n_17_111 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[12,4,2],[12,3],[3],[11,10,4],[9],[9],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[12,6,9,4,3],[11,10,8,7,5,9,3],[6,9,4],[6,9,4],[8,7,6,5],[6],[6],[5]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_111

private def s_17_112 : List Nat := [
  12,1,6,2,0,1,4,9,1,6,2,0,1,4,9,13,1,12,6,4,1,0,2,1,12,6,2,0,1,3,1,12,6,2,0,1,3,1,12,8,
  3,1,4,9,1,12,8,3,1,4,9,13,7,2,7,1,3,1,0,2,6,12,1,3,8,12,6,4,9,1,3,8,12,6,4,9,1,3,1,4,
  6,12,13,1,3,1,4,6,12,13,16,1,7,3,1,4,6,2,0,7,3,1,7,5,2,6,4,9,1,7,5,2,6,4,9,1,7,5,2,6,
  12,13,1,7,5,2,6,12,13,1,3,1,0,2,6,12,1,3,8,12,6,4,9,1,3,8,12,6,4,9,1,3,1,4,6,12,13,1,3,1,
  4,6,12,13,7]
private theorem hc_17_112 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[12,4,2],[3],[12,3],[11,10,4],[9],[9],[8,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[12,6,9,4,3],[11,10,8,7,5,9,3],[12,6,9,4],[6,9,4],[8,7,6,5],[6],[6],[7,5]] s_17_112 = some [] := by rfl
private lemma n_17_112 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[12,4,2],[3],[12,3],[11,10,4],[9],[9],[8,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[12,6,9,4,3],[11,10,8,7,5,9,3],[12,6,9,4],[6,9,4],[8,7,6,5],[6],[6],[7,5]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_112

private def s_17_113 : List Nat := [
  12,13,1,12,6,4,1,0,2,1,12,6,2,0,1,3,1,12,6,2,0,1,3,2,13,0,10,9,2,10,2,14,0,13,10,1,12,6,2,0,
  1,3,1,12,6,2,0,1,3,1,12,6,2,5,10,9,15,1,14,12,6,4,9,10,1,14,12,6,4,1,3,1,14,12,6,4,1,3,1,14,
  13,12,6,4,9,15,1,13,12,6,4,1,3,1,13,12,6,4,1,3,1,13,14,12,6,4,9,0,13,12,14,1,12,6,4,1,0,2,1,12,
  6,2,0,1,3,1,12,6,2,0,1,3,2,11,1,9,10,13,12,6,2,1,14,12,6,4,1,3,1,14,12,6,4,1,3,0,9,10,5,2,
  5,0,7,3,1,2,0,1,4,9,10,1,2,0,1,4,9,11,2,5,1,2,0,1,4,9,10,1,2,0,1,4,9,11,1,2,0,1,4,9,
  10,1,2,0,1,4,9,11,0,13,10,16,2,16,1,5,2,6,4,1,3,1,5,2,6,4,1,3,1,5,2,0,1,4,9,1,5,2,6,4,
  9,10,1,14,12,6,4,1,3,1,14,12,6,4,1,3,1,14,13,12,6,4,9,1,14,12,6,4,9,10,14,1,12,6,4,1,0,2,1,12,
  6,2,0,1,3,1,12,6,2,0,1,3,0,12,13,2,14,0,12,13,5,2,5,0,7,3,1,2,6,12,14,11,9,1,2,6,12,13,10,9,
  1,2,6,4,9,10,13,1,2,6,4,9,11,14,2,5,1,2,6,12,14,11,9,1,2,6,12,13,10,9,1,2,6,4,9,10,13,1,2,6,
  4,9,11,14,1,2,6,12,14,11,9,1,2,6,12,13,10,9,1,2,6,4,9,10,13,1,2,6,4,9,11,14,0,12,13,14,2,13,2,11,
  2,14,0,13,11,1,12,6,2,0,1,3,1,12,6,2,0,1,3,1,12,6,2,5,11,9,15,1,14,12,6,4,9,11,1,14,12,6,4,1,
  3,1,14,12,6,4,1,3,1,14,13,12,6,4,9,15,1,13,12,6,4,1,3,1,13,12,6,4,1,3,1,13,14,12,6,4,9,0,13,12,
  14,1,12,6,4,1,0,2,1,12,6,2,0,1,3,1,12,6,2,0,1,3,2,10,1,9,11,13,12,6,2,1,14,12,6,4,1,3,1,14,
  12,6,4,1,3,0,9,11,5,2,5,0,7,3,1,2,0,1,4,9,11,1,2,0,1,4,9,10,2,5,1,2,0,1,4,9,11,1,2,0,
  1,4,9,10,1,2,0,1,4,9,11,1,2,0,1,4,9,10,0,13,11,16,2,16,1,5,2,6,4,1,3,1,5,2,6,4,1,3,1,5,
  2,0,1,4,9,1,5,2,6,4,9,11,1,14,12,6,4,1,3,1,14,12,6,4,1,3,1,14,13,12,6,4,9,1,14,12,6,4,9,11,
  14,1,12,6,4,1,0,2,1,12,6,2,0,1,3,1,12,6,2,0,1,3,2,14,0,10,9,0,12,13,5,2,5,0,7,3,1,2,6,12,
  13,11,9,1,2,6,12,14,10,9,1,2,6,4,9,11,13,1,2,6,4,9,10,14,2,5,1,2,6,12,13,11,9,1,2,6,12,14,10,9,
  1,2,6,4,9,11,13,1,2,6,4,9,10,14,1,2,6,12,13,11,9,1,2,6,12,14,10,9,1,2,6,4,9,11,13,1,2,6,4,9,
  10,14,0,12,13,0,12,13,14,2,13,15,2,15,1,5,2,6,4,1,3,1,5,2,6,4,1,3,1,5,2,0,1,4,9,1,5,2,0,1,
  4,9,0,13,12,16,1,15,13,14,12,6,2,1,15,5,2,0,1,3,1,15,5,2,0,1,3,1,15,5,2,6,4,9,1,15,5,2,6,4,
  9,0,15,13,1,13,12,6,4,1,3,1,13,12,6,4,1,3,1,13,14,12,6,4,9,1,13,14,12,6,4,9,0,13,12,15,13,14,1,12,
  6,4,1,0,2,1,12,6,2,0,1,3,1,12,6,2,0,1,3,2,14,0,10,9,0,12,13,0,12,13,2,14,0,12,13,0,12,13,0,12,
  13,0,12,13]
private theorem hc_17_113 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[12,4,2],[3],[3],[11,10,4],[9],[9],[13,6],[12]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[12,6,9,4,3],[11,10,8,7,5,9,3],[12,6,9,4],[12,6,9,4],[8,7,6,5],[12,6],[12,6],[11,10,8,7,5],[]] s_17_113 = some [] := by rfl
private lemma n_17_113 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[12,4,2],[3],[3],[11,10,4],[9],[9],[13,6],[12]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[12,6,9,4,3],[11,10,8,7,5,9,3],[12,6,9,4],[12,6,9,4],[8,7,6,5],[12,6],[12,6],[11,10,8,7,5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_113

private lemma n_17_114 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[12,4,2],[3],[3],[11,10,4],[9],[9],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[6,9,4,3],[11,10,8,7,5,9,3],[6,9,4],[6,9,4],[8,7,6,5],[6],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 12) (by omega) (by decide) (cs := [5,7,8,10,11]) rfl (
    StepProof.c4 6 2 rfl (
    StepProof.sub (fun hs' => n_17_111 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_112 hcard hdegr hdeg3 hno hs') (
    StepProof.c8 6 2 0 1 4 9 rfl (
    StepProof.c8 6 2 0 1 4 9 rfl (
    StepProof.nil (fun _ _ hs' => n_17_113 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_17_115 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[4,2],[3],[3],[11,10,4],[9],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[9,4,3],[9,3],[9,4],[9,4],[8,7,6,5],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [5,7,8,10,11]) rfl (
    StepProof.sub (fun hs' => n_17_108 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_109 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_110 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 4 9 rfl (
    StepProof.c4 4 9 rfl (
    StepProof.nil (fun _ _ hs' => n_17_114 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_17_116 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[4,2],[3],[3],[10,4],[9]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[9,4,3],[9,3],[9,4],[9,4],[8,7,6,5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 9) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_115 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_117 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,6,1],[2],[4,2],[3],[3],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,5,3,2],[4,3],[3],[4],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 9) (by omega) (by decide) (cs := [5,6,7,8]) rfl (
    StepProof.sub (fun hs' => n_17_106 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_107 hcard hdegr hdeg3 hno hs') (
    StepProof.c8 4 6 2 0 1 3 rfl (
    StepProof.c8 4 6 2 0 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_17_116 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private lemma n_17_118 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 9 [[2,1],[4,3,0],[6,5,0],[8,7,1],[6,1],[2],[4,2],[3],[3]] [[],[2],[4,3,1],[6,5,4,2],[5,3,2],[4,3],[3],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [7,8]) rfl (
    StepProof.c4 1 3 rfl (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_17_117 hcard hdegr hdeg3 hno hs')
    )    ))

private def s_17_119 : List Nat := [
  7,0,5,2,1,5,6,2,0,1,3,1,5,6,2,0,1,4,1,5,6,2,0,1,4,11,0,7,5,0,7,3,1,7,5,2,0,1,4,1,
  7,5,2,0,1,4,11,6,2,8,1,6,5,2,0,1,4,1,6,5,2,0,1,4,2,12,1,8,6,2,0,1,4,1,8,6,2,0,1,4,
  1,8,6,2,5,7,11,13,1,11,12,8,3,1,4,1,11,12,8,3,1,4,0,11,12,13,14,1,12,11,7,3,1,4,1,12,11,7,3,1,
  4,1,12,8,3,7,11,13,1,12,8,3,7,11,13,2,12,1,11,13,8,3,1,4,1,11,13,8,3,1,4,1,11,7,5,2,6,8,12,13,
  1,8,6,2,0,1,4,1,8,6,2,0,1,4,0,11,12,0,11,12,16,1,13,11,7,3,1,4,1,13,11,7,3,1,4,1,13,8,3,7,
  11,12,1,13,8,3,7,11,12,14,1,8,6,2,0,1,4,1,8,6,2,0,1,4,1,8,6,2,5,7,11,1,8,6,2,5,7,11,14,12,
  2,9,1,12,11,7,3,1,4,0,12,11,1,12,11,7,3,8,14,1,12,11,7,3,8,14,2,10,1,12,11,7,3,1,4,0,12,11,1,12,
  11,7,3,8,14,1,12,11,7,3,8,14,2,12,1,11,7,5,6,8,14,1,11,7,5,6,8,14,1,11,7,5,6,8,14,1,11,7,5,6,
  8,14,1,2,5,7,3,1,4,1,2,5,7,3,1,4,1,2,0,1,3,7,11,1,2,0,1,3,7,11,14,1,6,5,2,0,1,3,1,6,
  5,2,0,1,4,1,6,5,2,0,1,4,2,12,1,14,6,2,0,1,3,1,14,6,2,0,1,4,1,14,6,2,0,1,4,1,14,6,2,5,
  7,11,14,0,12,11,1,6,2,5,7,11,12,15,1,12,14,6,5,7,3,1,12,11,7,3,1,4,1,12,11,7,3,1,4,0,12,11,0,12,
  14,2,13,1,14,6,2,0,1,3,1,14,6,2,0,1,4,1,14,6,2,0,1,4,1,14,6,2,5,7,11,14,1,6,2,5,7,11,13,15,
  1,13,14,6,5,7,3,1,13,11,7,3,1,4,1,13,11,7,3,1,4,0,13,11,0,13,14,14,15,1,14,6,2,0,1,3,1,14,6,2,
  0,1,4,1,14,6,2,0,1,4,1,14,6,2,5,7,11,1,14,6,2,5,7,11,2,15]
private theorem hc_17_119 : checkStream 17 300 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[7,6,2],[5,2],[5,3],[3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[4,3],[4,3],[4],[4],[],[]] s_17_119 = some [] := by rfl
private lemma n_17_119 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[7,6,2],[5,2],[5,3],[3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[4,3],[4,3],[4],[4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_119

private def s_17_120 : List Nat := [
  8,0,5,2,1,5,6,2,0,1,3,1,5,6,2,0,1,4,1,5,6,2,0,1,4,11,0,8,5,0,8,3,1,8,5,2,0,1,4,1,
  8,5,2,0,1,4,11,6,2,7,1,6,5,2,0,1,4,1,6,5,2,0,1,4,2,12,1,7,6,2,0,1,4,1,7,6,2,0,1,4,
  1,7,6,2,5,8,11,13,1,11,12,7,3,1,4,1,11,12,7,3,1,4,0,11,12,13,14,1,12,11,8,3,1,4,1,12,11,8,3,1,
  4,1,12,7,3,8,11,13,1,12,7,3,8,11,13,2,12,1,11,13,7,3,1,4,1,11,13,7,3,1,4,1,11,8,5,2,6,7,12,13,
  1,7,6,2,0,1,4,1,7,6,2,0,1,4,0,11,12,0,11,12,16,1,13,11,8,3,1,4,1,13,11,8,3,1,4,1,13,7,3,8,
  11,12,1,13,7,3,8,11,12,14,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,6,2,5,8,11,1,7,6,2,5,8,11,14,12,
  2,9,1,12,11,8,3,1,4,0,12,11,1,12,11,8,3,7,14,1,12,11,8,3,7,14,2,10,1,12,11,8,3,1,4,0,12,11,1,12,
  11,8,3,7,14,1,12,11,8,3,7,14,2,12,1,11,8,5,6,7,14,1,11,8,5,6,7,14,1,11,8,5,6,7,14,1,11,8,5,6,
  7,14,1,2,5,8,3,1,4,1,2,5,8,3,1,4,1,2,0,1,3,8,11,1,2,0,1,3,8,11,14,1,6,5,2,0,1,3,1,6,
  5,2,0,1,4,1,6,5,2,0,1,4,2,12,1,14,6,2,0,1,3,1,14,6,2,0,1,4,1,14,6,2,0,1,4,1,14,6,2,5,
  8,11,14,0,12,11,1,6,2,5,8,11,12,15,1,12,14,6,5,8,3,1,12,11,8,3,1,4,1,12,11,8,3,1,4,0,12,11,0,12,
  14,2,13,1,14,6,2,0,1,3,1,14,6,2,0,1,4,1,14,6,2,0,1,4,1,14,6,2,5,8,11,14,1,6,2,5,8,11,13,15,
  1,13,14,6,5,8,3,1,13,11,8,3,1,4,1,13,11,8,3,1,4,0,13,11,0,13,14,14,15,1,14,6,2,0,1,3,1,14,6,2,
  0,1,4,1,14,6,2,0,1,4,1,14,6,2,5,8,11,1,14,6,2,5,8,11,2,15]
private theorem hc_17_120 : checkStream 17 300 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[8,6,2],[5,2],[3],[5,3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[7,4,3],[4,3],[5,4],[4],[],[]] s_17_120 = some [] := by rfl
private lemma n_17_120 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[8,6,2],[5,2],[3],[5,3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[7,4,3],[4,3],[5,4],[4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_120

private def s_17_121 : List Nat := [
  9,0,5,2,1,5,6,2,0,1,3,1,5,6,2,0,1,3,1,5,6,2,0,1,4,11,0,9,5,1,9,5,2,0,1,3,1,9,5,2,
  0,1,3,0,9,4,11,6,1,2,5,9,4,1,3,1,2,5,9,4,1,3,2,10,1,6,5,2,0,1,3,1,6,5,2,0,1,3,2,12,
  1,10,6,2,0,1,3,1,10,6,2,0,1,3,1,10,6,2,5,9,11,13,1,11,12,10,4,1,3,1,11,12,10,4,1,3,0,11,12,13,
  14,1,12,11,9,4,1,3,1,12,11,9,4,1,3,1,12,10,4,9,11,13,1,12,10,4,9,11,13,2,12,1,11,13,10,4,1,3,1,11,
  13,10,4,1,3,1,11,9,5,2,6,10,12,13,1,10,6,2,0,1,3,1,10,6,2,0,1,3,0,11,12,0,11,12,16,1,13,11,9,4,
  1,3,1,13,11,9,4,1,3,1,13,10,4,9,11,12,1,13,10,4,9,11,12,14,1,10,6,2,0,1,3,1,10,6,2,0,1,3,1,10,
  6,2,5,9,11,1,10,6,2,5,9,11,14,12,2,7,1,12,11,9,4,1,3,0,12,11,1,12,11,9,4,10,14,1,12,11,9,4,10,14,
  2,8,1,12,11,9,4,1,3,0,12,11,1,12,11,9,4,10,14,1,12,11,9,4,10,14,2,12,1,11,9,5,6,10,14,1,11,9,5,6,
  10,14,1,11,9,5,6,10,14,1,11,9,5,6,10,14,1,2,0,1,4,9,11,1,2,0,1,4,9,11,14,1,6,5,2,0,1,3,1,6,
  5,2,0,1,3,1,6,5,2,0,1,4,2,12,1,14,6,2,0,1,3,1,14,6,2,0,1,3,1,14,6,2,0,1,4,1,14,6,2,5,
  9,11,14,0,12,11,1,6,2,5,9,11,12,15,1,12,11,9,4,1,3,1,12,11,9,4,1,3,1,12,14,6,5,9,4,0,12,11,0,12,
  14,2,13,1,14,6,2,0,1,3,1,14,6,2,0,1,3,1,14,6,2,0,1,4,1,14,6,2,5,9,11,14,1,6,2,5,9,11,13,15,
  1,13,11,9,4,1,3,1,13,11,9,4,1,3,1,13,14,6,5,9,4,0,13,11,0,13,14,14,15,1,14,6,2,0,1,3,1,14,6,2,
  0,1,3,1,14,6,2,0,1,4,1,14,6,2,5,9,11,1,14,6,2,5,9,11,2,15]
private theorem hc_17_121 : checkStream 17 300 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,6,2],[5,2],[3],[3],[5,4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,7,4,3],[4,3],[5,4],[5,4],[],[]] s_17_121 = some [] := by rfl
private lemma n_17_121 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,6,2],[5,2],[3],[3],[5,4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,7,4,3],[4,3],[5,4],[5,4],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_121

private def s_17_122 : List Nat := [
  10,0,5,2,1,5,6,2,0,1,3,1,5,6,2,0,1,3,1,5,6,2,0,1,4,11,0,10,5,1,10,5,2,0,1,3,1,10,5,2,
  0,1,3,0,10,4,11,6,1,2,5,10,4,1,3,1,2,5,10,4,1,3,2,9,1,6,5,2,0,1,3,1,6,5,2,0,1,3,2,12,
  1,9,6,2,0,1,3,1,9,6,2,0,1,3,1,9,6,2,5,10,11,13,1,11,12,9,4,1,3,1,11,12,9,4,1,3,0,11,12,13,
  14,1,12,11,10,4,1,3,1,12,11,10,4,1,3,1,12,9,4,10,11,13,1,12,9,4,10,11,13,2,12,1,11,13,9,4,1,3,1,11,
  13,9,4,1,3,1,11,10,5,2,6,9,12,13,1,9,6,2,0,1,3,1,9,6,2,0,1,3,0,11,12,0,11,12,16,1,13,11,10,4,
  1,3,1,13,11,10,4,1,3,1,13,9,4,10,11,12,1,13,9,4,10,11,12,14,1,9,6,2,0,1,3,1,9,6,2,0,1,3,1,9,
  6,2,5,10,11,1,9,6,2,5,10,11,14,12,2,7,1,12,11,10,4,1,3,0,12,11,1,12,11,10,4,9,14,1,12,11,10,4,9,14,
  2,8,1,12,11,10,4,1,3,0,12,11,1,12,11,10,4,9,14,1,12,11,10,4,9,14,2,12,1,11,10,5,6,9,14,1,11,10,5,6,
  9,14,1,11,10,5,6,9,14,1,11,10,5,6,9,14,1,2,0,1,4,10,11,1,2,0,1,4,10,11,14,1,6,5,2,0,1,3,1,6,
  5,2,0,1,3,1,6,5,2,0,1,4,2,12,1,14,6,2,0,1,3,1,14,6,2,0,1,3,1,14,6,2,0,1,4,1,14,6,2,5,
  10,11,14,0,12,11,1,6,2,5,10,11,12,15,1,12,11,10,4,1,3,1,12,11,10,4,1,3,1,12,14,6,5,10,4,0,12,11,0,12,
  14,2,13,1,14,6,2,0,1,3,1,14,6,2,0,1,3,1,14,6,2,0,1,4,1,14,6,2,5,10,11,14,1,6,2,5,10,11,13,15,
  1,13,11,10,4,1,3,1,13,11,10,4,1,3,1,13,14,6,5,10,4,0,13,11,0,13,14,14,15,1,14,6,2,0,1,3,1,14,6,2,
  0,1,3,1,14,6,2,0,1,4,1,14,6,2,5,10,11,1,14,6,2,5,10,11,2,15]
private theorem hc_17_122 : checkStream 17 300 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,6,2],[5,2],[3],[3],[4],[5,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,4,3],[4,3],[5,4],[5,4],[5],[]] s_17_122 = some [] := by rfl
private lemma n_17_122 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,6,2],[5,2],[3],[3],[4],[5,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,4,3],[4,3],[5,4],[5,4],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_122

private def s_17_123 : List Nat := [
  14,1,6,5,2,0,1,3,1,6,5,2,0,1,3,1,6,5,2,0,1,4,1,6,5,2,0,1,4,0,12,13,16,1,14,6,2,0,1,3,
  1,14,6,2,0,1,3,1,14,6,2,0,1,4,1,14,6,2,0,1,4,1,14,6,2,5,11,13]
private theorem hc_17_123 : checkStream 17 300 16 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[14,5,2],[3],[3],[4],[4],[13,12,5],[14,13,11],[15,12,11],[6,12],[13]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[13,12,11,4,3],[13,12,11,5,4],[13,12,11,5,4],[13,12,11,5],[13,12,11,5],[10,9,8,7,6],[10,9,8,7,6],[14,10,9,8,7,6],[13],[]] s_17_123 = some [] := by rfl
private lemma n_17_123 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 16 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[14,5,2],[3],[3],[4],[4],[13,12,5],[14,13,11],[15,12,11],[6,12],[13]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[13,12,11,4,3],[13,12,11,5,4],[13,12,11,5,4],[13,12,11,5],[13,12,11,5],[10,9,8,7,6],[10,9,8,7,6],[14,10,9,8,7,6],[13],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_123

private def s_17_124 : List Nat := [
  14,0,7,3,2,6,1,2,0,1,4,9,14,1,5,11,12,14,7,3,1,2,0,1,3,7,14,1,5,11,12,14,9,4,2,15,1,6,2,5,
  11,12,14,1,6,5,2,0,1,3,1,6,2,5,11,12,14,1,6,5,2,0,1,4,16,1,15,6,2,0,1,3,1,15,6,2,0,1,3,1,
  15,6,2,0,1,4,1,15,6,2,0,1,4,16,1,6,2,5,11,12,14,1,6,5,2,0,1,3,1,6,2,5,11,12,14,1,6,5,2,0,
  1,4,1,6,2,5,11,12,13,2,6,1,2,0,1,4,10,14,1,5,11,12,14,7,3,1,5,11,12,14,10,4,1,2,0,1,3,7,14,2,
  15,1,6,2,5,11,12,14,1,6,5,2,0,1,3,1,6,5,2,0,1,4,1,6,2,5,11,12,14,16,1,15,6,2,0,1,3,1,15,6,
  2,0,1,3,1,15,6,2,0,1,4,1,15,6,2,0,1,4,16,1,6,2,5,11,12,14,1,6,5,2,0,1,3,1,6,5,2,0,1,4,
  1,6,2,5,11,12,14,1,6,2,5,11,12,13,0,12,13,6,1,2,5,11,13,12,14,1,5,11,12,14,7,3,2,9,1,6,2,5,11,12,
  14,1,6,5,2,0,1,3,1,6,5,2,0,1,4,1,6,2,5,11,12,13,1,6,2,5,11,12,14,2,10,1,6,2,5,11,12,14,1,6,
  5,2,0,1,3,1,6,5,2,0,1,4,1,6,2,5,11,12,13,1,6,2,5,11,12,14,2,15,1,6,2,5,11,12,14,1,6,5,2,0,
  1,3,1,6,5,2,0,1,4,1,6,5,2,0,1,4,1,6,2,5,11,12,14,1,2,0,1,3,7,14]
private theorem hc_17_124 : checkStream 17 300 16 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[14,3],[3],[4],[4],[13,12,5],[14,13,11],[15,12,11],[7,12],[13]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[14,13,12,11,4,3],[13,12,11,5,4],[13,12,11,5,4],[13,12,11,5],[13,12,11,5],[10,9,8,7,6],[10,9,8,7,6],[14,10,9,8,7,6],[6,13],[]] s_17_124 = some [] := by rfl
private lemma n_17_124 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 16 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[14,3],[3],[4],[4],[13,12,5],[14,13,11],[15,12,11],[7,12],[13]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[14,13,12,11,4,3],[13,12,11,5,4],[13,12,11,5,4],[13,12,11,5],[13,12,11,5],[10,9,8,7,6],[10,9,8,7,6],[14,10,9,8,7,6],[6,13],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_124

private def s_17_125 : List Nat := [
  14,2,6,1,5,11,12,14,8,3,1,2,0,1,4,9,14,1,2,0,1,3,8,14,1,5,11,12,14,9,4,2,15,1,6,5,2,0,1,3,
  1,6,2,5,11,12,14,1,6,2,5,11,12,14,1,6,5,2,0,1,4,16,1,15,6,2,0,1,3,1,15,6,2,0,1,3,1,15,6,2,
  0,1,4,1,15,6,2,0,1,4,16,1,6,5,2,0,1,3,1,6,2,5,11,12,14,1,6,2,5,11,12,14,1,6,5,2,0,1,4,1,
  6,2,5,11,12,13,2,6,1,5,11,12,14,8,3,1,2,0,1,4,10,14,1,5,11,12,14,10,4,1,2,0,1,3,8,14,2,15,1,6,
  5,2,0,1,3,1,6,2,5,11,12,14,1,6,5,2,0,1,4,1,6,2,5,11,12,14,16,1,15,6,2,0,1,3,1,15,6,2,0,1,
  3,1,15,6,2,0,1,4,1,15,6,2,0,1,4,16,1,6,5,2,0,1,3,1,6,2,5,11,12,14,1,6,5,2,0,1,4,1,6,2,
  5,11,12,14,1,6,2,5,11,12,13,0,12,13,6,1,5,11,12,14,8,3,1,2,5,11,13,12,14,2,9,1,6,5,2,0,1,3,1,6,
  2,5,11,12,14,1,6,5,2,0,1,4,1,6,2,5,11,12,13,1,6,2,5,11,12,14,2,10,1,6,5,2,0,1,3,1,6,2,5,11,
  12,14,1,6,5,2,0,1,4,1,6,2,5,11,12,13,1,6,2,5,11,12,14,2,15,1,6,5,2,0,1,3,1,6,2,5,11,12,14,1,
  6,5,2,0,1,4,1,6,5,2,0,1,4,1,6,2,5,11,12,14,1,2,0,1,3,8,14]
private theorem hc_17_125 : checkStream 17 300 16 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[3],[14,3],[4],[4],[13,12,5],[14,13,11],[15,12,11],[8,12],[13]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[14,13,12,11,4,3],[14,13,12,11,5,4],[13,12,11,5,4],[13,12,11,5],[13,12,11,5],[10,9,8,7,6],[10,9,8,7,6],[14,10,9,8,7,6],[7,6,13],[]] s_17_125 = some [] := by rfl
private lemma n_17_125 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 16 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[3],[14,3],[4],[4],[13,12,5],[14,13,11],[15,12,11],[8,12],[13]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[14,13,12,11,4,3],[14,13,12,11,5,4],[13,12,11,5,4],[13,12,11,5],[13,12,11,5],[10,9,8,7,6],[10,9,8,7,6],[14,10,9,8,7,6],[7,6,13],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_125

private def s_17_126 : List Nat := [
  14,0,9,4,0,12,13,6,2,7,1,6,5,2,0,1,3,1,6,2,5,11,12,14,1,6,5,2,0,1,4,1,6,2,5,11,12,13,1,6,
  2,5,11,12,14,2,8,1,6,5,2,0,1,3,1,6,2,5,11,12,14,1,6,5,2,0,1,4,1,6,2,5,11,12,13,1,6,2,5,11,
  12,14,1,2,5,11,13,12,14,1,5,11,12,14,9,4,2,15,1,6,5,2,0,1,3,1,6,5,2,0,1,3,1,6,2,5,11,12,14,1,
  6,5,2,0,1,4,1,6,2,5,11,12,14,1,2,0,1,4,9,14]
private theorem hc_17_126 : checkStream 17 300 16 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[3],[3],[14,4],[4],[13,12,5],[14,13,11],[15,12,11],[9,12],[13]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[14,13,12,11,4,3],[14,13,12,11,5,4],[14,13,12,11,5,4],[13,12,11,5],[13,12,11,5],[10,9,8,7,6],[10,9,8,7,6],[14,10,9,8,7,6],[8,7,6,13],[]] s_17_126 = some [] := by rfl
private lemma n_17_126 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 16 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[3],[3],[14,4],[4],[13,12,5],[14,13,11],[15,12,11],[9,12],[13]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[14,13,12,11,4,3],[14,13,12,11,5,4],[14,13,12,11,5,4],[13,12,11,5],[13,12,11,5],[10,9,8,7,6],[10,9,8,7,6],[14,10,9,8,7,6],[8,7,6,13],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_126

private def s_17_127 : List Nat := [
  14,0,12,13,6,2,7,1,6,5,2,0,1,3,1,6,5,2,0,1,4,1,6,2,5,11,12,14,1,6,2,5,11,12,13,1,6,2,5,11,
  12,14,2,8,1,6,5,2,0,1,3,1,6,5,2,0,1,4,1,6,2,5,11,12,14,1,6,2,5,11,12,13,1,6,2,5,11,12,14,1,
  5,11,12,14,10,4,1,2,5,11,13,12,14,2,15,1,6,5,2,0,1,3,1,6,5,2,0,1,3,1,6,5,2,0,1,4,1,6,2,5,
  11,12,14,1,6,2,5,11,12,14,1,2,0,1,4,10,14]
private theorem hc_17_127 : checkStream 17 300 16 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[3],[3],[4],[14,4],[13,12,5],[14,13,11],[15,12,11],[10,12],[13]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[14,13,12,11,4,3],[14,13,12,11,5,4],[14,13,12,11,5,4],[14,13,12,11,5],[13,12,11,5],[10,9,8,7,6],[10,9,8,7,6],[14,10,9,8,7,6],[9,8,7,6,13],[]] s_17_127 = some [] := by rfl
private lemma n_17_127 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 16 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[3],[3],[4],[14,4],[13,12,5],[14,13,11],[15,12,11],[10,12],[13]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[14,13,12,11,4,3],[14,13,12,11,5,4],[14,13,12,11,5,4],[14,13,12,11,5],[13,12,11,5],[10,9,8,7,6],[10,9,8,7,6],[14,10,9,8,7,6],[9,8,7,6,13],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_127

private def s_17_128 : List Nat := [
  14]
private theorem hc_17_128 : checkStream 17 300 17 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[3],[3],[4],[4],[13,12,5],[14,13,11],[15,12,11],[16,12],[13],[14]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[14,13,12,11,4,3],[14,13,12,11,5,4],[14,13,12,11,5,4],[14,13,12,11,5],[14,13,12,11,5],[10,9,8,7,6],[10,9,8,7,6],[14,10,9,8,7,6],[15,10,9,8,7,6,13],[14],[]] s_17_128 = some [] := by rfl
private lemma n_17_128 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 17 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[3],[3],[4],[4],[13,12,5],[14,13,11],[15,12,11],[16,12],[13],[14]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[14,13,12,11,4,3],[14,13,12,11,5,4],[14,13,12,11,5,4],[14,13,12,11,5],[14,13,12,11,5],[10,9,8,7,6],[10,9,8,7,6],[14,10,9,8,7,6],[15,10,9,8,7,6,13],[14],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_128

private lemma n_17_129 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 16 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[3],[3],[4],[4],[13,12,5],[14,13,11],[15,12,11],[12],[13]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[13,12,11,4,3],[13,12,11,5,4],[13,12,11,5,4],[13,12,11,5],[13,12,11,5],[10,9,8,7,6],[10,9,8,7,6],[14,10,9,8,7,6],[13],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 14) (by omega) (by decide) (cs := [6,7,8,9,10,15]) rfl (
    StepProof.sub (fun hs' => n_17_123 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_124 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_125 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_126 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_127 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 12 13 rfl (
    StepProof.nil (fun _ _ hs' => n_17_128 hcard hdegr hdeg3 hno hs')
    )    )    )    )    )    ))

private lemma n_17_130 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[3],[3],[4],[4],[13,12,5],[14,13,11],[12,11],[12]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[12,11,4,3],[12,11,5,4],[12,11,5,4],[12,11,5],[12,11,5],[10,9,8,7,6],[10,9,8,7,6],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 13) (by omega) (by decide) (cs := [6,7,8,9,10,14]) rfl (
    StepProof.c4 11 5 rfl (
    StepProof.c8 11 5 2 0 1 3 rfl (
    StepProof.c8 11 5 2 0 1 3 rfl (
    StepProof.c8 11 5 2 0 1 4 rfl (
    StepProof.c8 11 5 2 0 1 4 rfl (
    StepProof.c4 11 12 rfl (
    StepProof.nil (fun _ _ hs' => n_17_129 hcard hdegr hdeg3 hno hs')
    )    )    )    )    )    ))

private lemma n_17_131 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[3],[3],[4],[4],[13,12,5],[13,11],[12,11]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[12,11,4,3],[12,11,5,4],[12,11,5,4],[12,11,5],[12,11,5],[10,9,8,7,6],[10,9,8,7,6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 12) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_130 hcard hdegr hdeg3 hno hs')
)

private def s_17_132 : List Nat := [
  12,13,0,11,5,1,11,5,2,0,1,3,1,11,5,2,0,1,3,1,11,5,2,0,1,4,1,11,5,2,0,1,4,0,11,12,0,11,12,13]
private theorem hc_17_132 : checkStream 17 300 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[3],[3],[4],[4],[13,12,5],[14,11],[11],[12]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[12,11,4,3],[12,11,5,4],[12,11,5,4],[12,11,5],[12,11,5],[10,9,8,7,6],[13,10,9,8,7,6],[12],[]] s_17_132 = some [] := by rfl
private lemma n_17_132 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[3],[3],[4],[4],[13,12,5],[14,11],[11],[12]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[12,11,4,3],[12,11,5,4],[12,11,5,4],[12,11,5],[12,11,5],[10,9,8,7,6],[13,10,9,8,7,6],[12],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_132

private lemma n_17_133 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[3],[3],[4],[4],[13,12,5],[11],[11]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[11,4,3],[11,5,4],[11,5,4],[11,5],[11,5],[10,9,8,7,6],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 12) (by omega) (by decide) (cs := [6,7,8,9,10,13]) rfl (
    StepProof.c4 11 5 rfl (
    StepProof.c8 11 5 2 0 1 3 rfl (
    StepProof.c8 11 5 2 0 1 3 rfl (
    StepProof.c8 11 5 2 0 1 4 rfl (
    StepProof.c8 11 5 2 0 1 4 rfl (
    StepProof.sub (fun hs' => n_17_131 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_132 hcard hdegr hdeg3 hno hs')
    )    )    )    )    )    ))

private lemma n_17_134 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[3],[3],[4],[4],[12,5],[11]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[11,4,3],[11,5,4],[11,5,4],[11,5],[11,5],[10,9,8,7,6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 11) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_133 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_135 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,6,2],[5,2],[3],[3],[4],[4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,4,3],[4,3],[5,4],[5,4],[5],[5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 11) (by omega) (by decide) (cs := [6,7,8,9,10]) rfl (
    StepProof.c4 5 2 rfl (
    StepProof.c8 5 6 2 0 1 3 rfl (
    StepProof.c8 5 6 2 0 1 3 rfl (
    StepProof.c8 5 6 2 0 1 4 rfl (
    StepProof.c8 5 6 2 0 1 4 rfl (
    StepProof.nil (fun _ _ hs' => n_17_134 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_17_136 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[6,2],[5,2],[3],[3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[4,3],[4,3],[4],[4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [7,8,9,10]) rfl (
    StepProof.sub (fun hs' => n_17_119 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_120 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_121 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_122 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_135 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private def s_17_137 : List Nat := [
  9,2,9,1,4,1,3,8,7,5,1,4,1,3,7,8,6,10,1,4,1,3,8,7,5,1,4,1,3,7,8,6,0,4,9,13,1,9,4,1,
  0,2,5,1,9,4,1,0,2,6,0,9,10,13,14,1,10,4,1,0,2,5,1,10,4,1,0,2,6,2,14,0,15,13,2,14,1,4,1,3,
  8,7,5,1,4,1,3,7,8,6,9,10,1,4,1,3,8,7,5,1,4,1,3,7,8,6,0,4,9,0,4,9,10,11,2,11,1,5,2,0,
  1,4,9,1,5,2,0,1,4,9,1,5,2,0,1,4,10,1,5,2,0,1,4,10,1,5,2,0,1,4,9,1,5,2,0,1,4,9,1,5,
  2,0,1,4,10,1,5,2,0,1,4,10]
private theorem hc_17_137 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,7,2],[12,8,2],[8,5,3],[7,6,3],[4],[4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,6,4,3],[11,10,9,7,5,4,3],[6,4],[5,4],[6,5],[6,5],[6],[]] s_17_137 = some [] := by rfl
private lemma n_17_137 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,7,2],[12,8,2],[8,5,3],[7,6,3],[4],[4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,6,4,3],[11,10,9,7,5,4,3],[6,4],[5,4],[6,5],[6,5],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_137

private def s_17_138 : List Nat := [
  9,0,7,3,1,7,5,2,0,1,4,0,7,5,1,7,3,1,0,2,6,13,1,9,4,1,0,2,6,0,9,4,1,9,4,1,0,2,5,1,
  9,4,1,0,2,6,13,8,1,6,2,5,7,9,4,1,3,1,4,9,7,5,2,12,1,6,2,5,7,9,4,1,8,3,1,0,2,5,1,6,
  2,5,7,9,13,1,6,2,5,7,9,13,16,1,12,6,2,0,1,4,1,12,6,8,3,7,5,1,12,8,3,7,9,13,1,12,8,3,7,9,
  13,1,6,2,5,7,9,13,1,6,2,5,7,9,13,16,1,8,6,2,0,1,4,1,8,3,1,0,2,5,0,8,6,1,8,3,1,4,9,13,
  1,8,3,1,4,9,13]
private theorem hc_17_138 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,7,2],[12,8,2],[9,5,3],[6,3],[7,4],[4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,6,4,3],[11,10,9,7,5,4,3],[8,6,4],[7,5,4],[6,5],[6,5],[6],[]] s_17_138 = some [] := by rfl
private lemma n_17_138 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,7,2],[12,8,2],[9,5,3],[6,3],[7,4],[4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,6,4,3],[11,10,9,7,5,4,3],[8,6,4],[7,5,4],[6,5],[6,5],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_138

private def s_17_139 : List Nat := [
  10,0,7,3,1,7,5,2,0,1,4,0,7,5,1,7,3,1,0,2,6,13,1,10,4,1,0,2,6,0,10,4,1,10,4,1,0,2,5,1,
  10,4,1,0,2,6,13,8,1,6,2,5,7,10,4,1,3,1,4,10,7,5,2,12,1,6,2,5,7,10,4,1,8,3,1,0,2,5,1,6,
  2,5,7,10,13,1,6,2,5,7,10,13,16,1,12,6,2,0,1,4,1,12,6,8,3,7,5,1,12,8,3,7,10,13,1,12,8,3,7,10,
  13,1,6,2,5,7,10,13,1,6,2,5,7,10,13,16,1,8,6,2,0,1,4,1,8,3,1,0,2,5,0,8,6,1,8,3,1,4,10,13,
  1,8,3,1,4,10,13]
private theorem hc_17_139 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,7,2],[12,8,2],[10,5,3],[6,3],[4],[7,4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,6,4,3],[11,10,9,7,5,4,3],[9,8,6,4],[7,5,4],[7,6,5],[6,5],[6],[]] s_17_139 = some [] := by rfl
private lemma n_17_139 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,7,2],[12,8,2],[10,5,3],[6,3],[4],[7,4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,6,4,3],[11,10,9,7,5,4,3],[9,8,6,4],[7,5,4],[7,6,5],[6,5],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_139

private def s_17_140 : List Nat := [
  11,0,7,3,1,7,5,2,0,1,4,1,7,5,2,0,1,4,1,7,3,1,0,2,6,13,1,11,5,2,0,1,3,1,11,5,2,0,1,4,
  1,11,5,2,0,1,4,1,11,5,7,3,8,6,13,14,1,13,11,7,5,2,6,1,13,11,7,3,1,4,1,13,11,7,3,1,4,1,13,11,
  7,3,8,6,2,14,15,1,13,11,7,5,2,6,1,13,11,7,3,1,4,1,13,11,7,3,1,4,1,13,11,7,3,8,6,0,13,14,14]
private theorem hc_17_140 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,7,2],[12,8,2],[11,5,3],[6,3],[4],[4],[7,5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,6,4,3],[11,10,9,7,5,4,3],[10,9,8,6,4],[7,5,4],[7,6,5],[7,6,5],[6],[]] s_17_140 = some [] := by rfl
private lemma n_17_140 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,7,2],[12,8,2],[11,5,3],[6,3],[4],[4],[7,5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,6,4,3],[11,10,9,7,5,4,3],[10,9,8,6,4],[7,5,4],[7,6,5],[7,6,5],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_140

private def s_17_141 : List Nat := [
  8,1,6,12,7,3,1,4,1,6,12,7,3,1,4,1,3,7,12,6,2,5,0,3,7,12,1,7,5,2,0,1,4,1,7,5,2,0,1,4,
  0,7,5,0,6,8,13,1,8,6,2,0,1,4,1,8,6,2,0,1,4,1,8,3,1,0,2,5,1,8,6,2,5,7,12,13,11,2,9,1,
  11,5,2,0,1,4,1,4,1,0,2,6,12,1,11,5,2,6,8,13,1,11,5,2,6,8,13,2,10,1,11,5,2,0,1,4,1,4,1,0,
  2,6,12,1,11,5,2,6,8,13,1,11,5,2,6,8,13,1,5,7,3,8,6,12,1,5,7,12,6,8,13,1,5,7,12,6,8,13]
private theorem hc_17_141 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,7,2],[12,8,2],[12,5,3],[6,3],[4],[4],[5],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,6,4,3],[11,10,9,7,5,4,3],[11,10,9,8,6,4],[7,5,4],[7,6,5],[7,6,5],[7,6],[]] s_17_141 = some [] := by rfl
private lemma n_17_141 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,7,2],[12,8,2],[12,5,3],[6,3],[4],[4],[5],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,6,4,3],[11,10,9,7,5,4,3],[11,10,9,8,6,4],[7,5,4],[7,6,5],[7,6,5],[7,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_141

private def s_17_142 : List Nat := [
  13,0,7,3,1,7,5,2,0,1,4,1,7,5,2,0,1,4,0,7,5,1,7,3,1,0,2,6,13,8,2,9,1,8,6,2,0,1,4,1,
  8,3,1,0,2,5,0,8,6,1,8,6,2,5,7,13,1,8,6,2,5,7,13,16,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,
  6,1,9,4,1,3,7,13,1,9,4,1,3,7,13,2,10,1,8,6,2,0,1,4,1,8,3,1,0,2,5,0,8,6,1,8,6,2,5,7,
  13,1,8,6,2,5,7,13,16,0,10,4,1,10,4,1,0,2,5,1,10,4,1,0,2,6,1,10,4,1,3,7,13,1,10,4,1,3,7,13,
  2,11,1,8,6,2,0,1,4,1,8,6,2,0,1,4,0,8,6,1,8,6,2,5,7,13,1,8,6,2,5,7,13,12,2,9,1,12,6,2,
  0,1,4,1,12,6,2,5,7,13,1,12,6,2,5,7,13,1,4,1,0,2,5,11,2,10,1,12,6,2,0,1,4,1,12,6,2,5,7,13,
  1,12,6,2,5,7,13,1,4,1,0,2,5,11,1,6,8,11,5,7,13,1,6,8,11,5,7,13,1,6,8,3,7,5,11,2,12,1,8,6,
  2,0,1,4,1,8,6,2,0,1,4,1,8,3,1,0,2,5,1,8,6,2,5,7,13,1,8,6,2,5,7,13,16,1,12,6,2,0,1,4,
  1,12,6,2,0,1,4,1,12,6,8,3,7,5,1,12,6,2,5,7,13,1,12,6,2,5,7,13,2,14,1,8,6,2,0,1,4,1,8,6,
  2,0,1,4,1,8,3,1,0,2,5,0,8,6,1,8,6,2,5,7,13,15,1,13,14,8,3,1,4,1,13,14,8,3,1,4,1,13,14,8,
  3,7,5,2,12,1,15,13,7,3,1,4,1,15,13,7,3,1,4,1,6,8,14,13,7,5,1,6,2,5,7,13,14,0,13,14,2,15,1,8,
  6,2,0,1,4,1,8,6,2,0,1,4,1,8,3,1,0,2,5,0,8,6,1,8,6,2,5,7,13,14,1,13,15,8,3,1,4,1,13,15,
  8,3,1,4,1,13,15,8,3,7,5,2,12,1,14,13,7,3,1,4,1,14,13,7,3,1,4,1,6,8,15,13,7,5,1,6,2,5,7,13,
  15,0,13,15,16,1,8,6,2,0,1,4,1,8,6,2,0,1,4,1,8,3,1,0,2,5,0,8,6,1,8,6,2,5,7,13,1,8,6,2,
  5,7,13]
private theorem hc_17_142 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,7,2],[12,8,2],[13,5,3],[6,3],[4],[4],[5],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,6,4,3],[11,10,9,7,5,4,3],[12,11,10,9,8,6,4],[7,5,4],[7,6,5],[7,6,5],[7,6],[7],[]] s_17_142 = some [] := by rfl
private lemma n_17_142 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,7,2],[12,8,2],[13,5,3],[6,3],[4],[4],[5],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,6,4,3],[11,10,9,7,5,4,3],[12,11,10,9,8,6,4],[7,5,4],[7,6,5],[7,6,5],[7,6],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_142

private lemma n_17_143 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,7,2],[12,8,2],[5,3],[6,3],[4],[4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,6,4,3],[11,10,9,7,5,4,3],[6,4],[5,4],[6,5],[6,5],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [8,9,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_17_137 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_138 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_139 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_140 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_141 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_142 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_17_144 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,7,2],[8,2],[5,3],[6,3],[4],[4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,6,4,3],[7,5,4,3],[6,4],[5,4],[5],[5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [9,10,11]) rfl (
    StepProof.c8 2 5 7 3 1 4 rfl (
    StepProof.c8 2 5 7 3 1 4 rfl (
    StepProof.c4 2 5 rfl (
    StepProof.nil (fun _ _ hs' => n_17_143 hcard hdegr hdeg3 hno hs')
    )    )    ))

private lemma n_17_145 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[7,2],[8,2],[5,3],[6,3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[6,4,3],[7,5,4,3],[6,4],[4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [8,9,10]) rfl (
    StepProof.c4 2 6 rfl (
    StepProof.c8 2 6 8 3 1 4 rfl (
    StepProof.c8 2 6 8 3 1 4 rfl (
    StepProof.nil (fun _ _ hs' => n_17_144 hcard hdegr hdeg3 hno hs')
    )    )    ))

private def s_17_146 : List Nat := [
  8,0,7,5,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,13,1,8,3,1,0,2,5,1,8,3,7,5,9,4,
  1,8,3,1,0,2,6,1,8,3,1,0,2,6,13,14,1,13,8,7,3,1,4,1,13,8,7,3,1,4,1,13,8,7,5,2,6,1,13,8,
  7,5,2,6,2,14,15,1,13,8,7,3,1,4,1,13,8,7,3,1,4,1,13,8,7,5,2,6,1,13,8,7,5,2,6,0,13,14,14]
private theorem hc_17_146 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,7,2],[12,11,2],[8,5,3],[7,3],[5,4],[4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,6,4,3],[10,9,8,7,5,4,3],[6,4],[5,6,4],[6],[6],[],[]] s_17_146 = some [] := by rfl
private lemma n_17_146 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,7,2],[12,11,2],[8,5,3],[7,3],[5,4],[4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,6,4,3],[10,9,8,7,5,4,3],[6,4],[5,6,4],[6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_146

private def s_17_147 : List Nat := [
  8,2,8,1,3,7,9,5,2,6,1,3,7,9,5,2,6,10,1,4,9,7,5,2,6,1,4,9,7,5,2,6,1,4,9,5,7,3,8,13,
  1,8,3,1,0,2,6,1,8,3,1,0,2,6,0,8,10,13,14,1,10,4,1,0,2,6,1,10,4,1,0,2,6,1,10,4,1,3,8,13,
  1,10,4,1,3,8,13,1,3,7,9,5,2,6,1,3,7,9,5,2,6,8,10,1,4,9,7,5,2,6,1,4,9,7,5,2,6,1,4,9,
  5,7,3,8,1,4,9,5,7,3,8,10,11,2,11,1,6,2,0,1,3,8,1,6,2,0,1,3,8,1,6,2,0,1,4,10,1,6,2,0,
  1,4,10,1,6,2,0,1,3,8,1,6,2,0,1,3,8,1,6,2,0,1,4,10,1,6,2,0,1,4,10]
private theorem hc_17_147 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,7,2],[12,11,2],[9,5,3],[3],[7,5,4],[4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,6,4,3],[10,9,8,7,5,4,3],[8,6,4],[7,5,6,4],[6],[6],[],[]] s_17_147 = some [] := by rfl
private lemma n_17_147 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,7,2],[12,11,2],[9,5,3],[3],[7,5,4],[4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,6,4,3],[10,9,8,7,5,4,3],[8,6,4],[7,5,6,4],[6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_147

private def s_17_148 : List Nat := [
  9,1,5,7,10,4,1,3,0,5,7,1,4,10,7,5,2,6,1,4,10,7,5,2,6,10,0,7,3,1,7,3,1,0,2,6,1,7,3,1,
  0,2,6,0,4,9,13,1,9,5,2,0,1,3,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,3,7,10,13,8,2,8,0,
  11,6,1,3,7,5,9,4,10,1,3,7,10,4,9,13,1,3,7,10,4,9,13,2,8,1,3,7,5,9,4,10,1,3,7,10,4,9,13,1,
  3,7,10,4,9,13,1,3,7,5,9,4,10,1,3,7,10,4,9,13,1,3,7,10,4,9,13]
private theorem hc_17_148 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,7,2],[12,11,2],[10,5,3],[3],[5,4],[7,4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,6,4,3],[10,9,8,7,5,4,3],[9,8,6,4],[7,5,6,4],[7,6],[6],[],[]] s_17_148 = some [] := by rfl
private lemma n_17_148 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,7,2],[12,11,2],[10,5,3],[3],[5,4],[7,4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,6,4,3],[10,9,8,7,5,4,3],[9,8,6,4],[7,5,6,4],[7,6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_148

private def s_17_149 : List Nat := [
  11,0,7,3,0,7,5,1,7,5,2,0,1,4,1,7,3,1,0,2,6,13,1,11,6,2,0,1,3,1,11,6,2,0,1,4,1,11,6,2,
  0,1,4,0,11,6,13,9,1,5,2,6,11,7,3,2,10,1,9,5,2,0,1,3,1,4,1,3,7,11,6,1,4,1,3,7,11,13,1,4,
  1,3,7,11,13,16,1,10,4,9,5,7,3,1,10,4,1,0,2,6,1,10,9,5,7,11,13,1,10,9,5,7,11,13,1,4,1,3,7,11,
  6,1,4,1,3,7,11,13,1,4,1,3,7,11,13,16,1,9,5,2,0,1,3,0,9,4,1,9,4,1,0,2,6,1,9,5,2,6,11,13,
  1,9,5,2,6,11,13]
private theorem hc_17_149 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,7,2],[12,11,2],[11,5,3],[3],[5,4],[4],[7,6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,6,4,3],[10,9,8,7,5,4,3],[10,9,8,6,4],[7,5,6,4],[7,6],[7,6],[],[]] s_17_149 = some [] := by rfl
private lemma n_17_149 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,7,2],[12,11,2],[11,5,3],[3],[5,4],[4],[7,6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,6,4,3],[10,9,8,7,5,4,3],[10,9,8,6,4],[7,5,6,4],[7,6],[7,6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_149

private def s_17_150 : List Nat := [
  12,0,7,3,0,7,5,1,7,5,2,0,1,4,1,7,3,1,0,2,6,13,1,12,6,2,0,1,3,1,12,6,2,0,1,4,1,12,6,2,
  0,1,4,0,12,6,13,9,1,5,2,6,12,7,3,2,10,1,9,5,2,0,1,3,1,4,1,3,7,12,6,1,4,1,3,7,12,13,1,4,
  1,3,7,12,13,16,1,10,4,9,5,7,3,1,10,4,1,0,2,6,1,10,9,5,7,12,13,1,10,9,5,7,12,13,1,4,1,3,7,12,
  6,1,4,1,3,7,12,13,1,4,1,3,7,12,13,16,1,9,5,2,0,1,3,0,9,4,1,9,4,1,0,2,6,1,9,5,2,6,12,13,
  1,9,5,2,6,12,13]
private theorem hc_17_150 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,7,2],[12,11,2],[12,5,3],[3],[5,4],[4],[6],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,6,4,3],[10,9,8,7,5,4,3],[11,10,9,8,6,4],[7,5,6,4],[7,6],[7,6],[7],[]] s_17_150 = some [] := by rfl
private lemma n_17_150 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,7,2],[12,11,2],[12,5,3],[3],[5,4],[4],[6],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,6,4,3],[10,9,8,7,5,4,3],[11,10,9,8,6,4],[7,5,6,4],[7,6],[7,6],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_150

private def s_17_151 : List Nat := [
  13,0,7,3,0,7,5,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,13,8,2,8,0,9,4,1,9,4,1,0,
  2,6,1,9,4,1,0,2,6,1,9,4,1,3,7,13,1,9,4,1,3,7,13,10,2,10,0,11,6,1,4,9,8,3,7,13,1,4,9,8,
  3,7,13,1,4,9,5,7,3,8,2,10,1,4,9,8,3,7,13,1,4,9,8,3,7,13,1,4,9,5,7,3,8,1,4,9,8,3,7,13,
  1,4,9,8,3,7,13,1,4,9,5,7,3,8,2,8,1,10,4,1,0,2,6,1,10,4,1,0,2,6,1,10,4,1,3,7,13,1,10,4,
  1,3,7,13,9,1,5,2,0,1,3,8,2,11,0,9,4,1,9,4,1,0,2,6,1,9,4,1,3,7,13,1,9,4,1,3,7,13,1,6,
  2,0,1,3,8,2,11,1,6,2,0,1,3,8,1,6,2,0,1,4,9,1,6,12,9,5,7,13,1,6,12,9,5,7,13,1,6,2,0,1,
  3,8,1,4,10,8,3,7,13,1,4,10,8,3,7,13,1,5,2,0,1,3,8,2,8,0,11,6,1,11,6,2,5,7,13,1,11,6,2,5,
  7,13,12,1,6,11,8,3,1,4,1,6,11,8,3,1,4,1,6,2,0,1,3,8,1,6,11,8,3,7,13,1,6,11,8,3,7,13,1,6,
  2,0,1,3,8,2,8,1,12,6,2,5,7,13,1,12,6,2,5,7,13,11,1,6,12,8,3,1,4,1,6,12,8,3,1,4,1,6,2,0,
  1,3,8,1,6,12,8,3,7,13,1,6,12,8,3,7,13,1,6,2,0,1,3,8,2,8,0,14,13,14,1,8,3,1,0,2,5,1,8,3,
  7,5,9,4,1,8,3,1,0,2,6,1,8,3,1,0,2,6,2,15,1,13,14,8,3,1,4,1,13,14,8,3,1,4,1,14,13,7,5,2,
  6,1,14,13,7,5,2,6,0,14,8,2,16,1,8,3,1,0,2,5,1,8,3,7,5,9,4,1,8,3,1,0,2,6,1,8,3,1,0,2,
  6,0,14,13,2,8,15,1,8,3,1,0,2,5,1,8,3,7,5,9,4,1,8,3,1,0,2,6,1,8,3,1,0,2,6,2,14,1,13,15,
  8,3,1,4,1,13,15,8,3,1,4,1,15,13,7,5,2,6,1,15,13,7,5,2,6,0,15,8,2,16,1,8,3,1,0,2,5,1,8,3,
  7,5,9,4,1,8,3,1,0,2,6,1,8,3,1,0,2,6,0,15,13,8]
private theorem hc_17_151 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,7,2],[12,11,2],[13,5,3],[3],[5,4],[4],[6],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,6,4,3],[10,9,8,7,5,4,3],[12,11,10,9,8,6,4],[7,5,6,4],[7,6],[7,6],[7],[7],[]] s_17_151 = some [] := by rfl
private lemma n_17_151 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,7,2],[12,11,2],[13,5,3],[3],[5,4],[4],[6],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,6,4,3],[10,9,8,7,5,4,3],[12,11,10,9,8,6,4],[7,5,6,4],[7,6],[7,6],[7],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_151

private lemma n_17_152 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,7,2],[12,11,2],[5,3],[3],[5,4],[4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,6,4,3],[10,9,8,7,5,4,3],[6,4],[5,6,4],[6],[6],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [8,9,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_17_146 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_147 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_148 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_149 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_150 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_151 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private def s_17_153 : List Nat := [
  8,1,7,5,2,0,1,4,0,7,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,13,1,8,3,7,5,10,4,1,8,3,1,0,2,5,
  1,8,3,1,0,2,6,1,8,3,1,0,2,6,13,14,1,13,8,7,3,1,4,1,13,8,7,3,1,4,1,13,8,7,5,2,6,1,13,8,
  7,5,2,6,2,14,15,1,13,8,7,3,1,4,1,13,8,7,3,1,4,1,13,8,7,5,2,6,1,13,8,7,5,2,6,0,13,14,14]
private theorem hc_17_153 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,7,2],[12,11,2],[8,5,3],[7,3],[4],[5,4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,6,4,3],[10,9,8,7,5,4,3],[6,4],[5,6,4],[5,6],[6],[],[]] s_17_153 = some [] := by rfl
private lemma n_17_153 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,7,2],[12,11,2],[8,5,3],[7,3],[4],[5,4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,6,4,3],[10,9,8,7,5,4,3],[6,4],[5,6,4],[5,6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_153

private def s_17_154 : List Nat := [
  9,0,7,3,0,7,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,10,1,5,7,9,4,1,3,1,4,9,7,5,2,6,1,4,9,7,
  5,2,6,0,4,9,13,1,9,4,10,5,7,3,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,7,3,1,4,10,13,11,2,11,1,
  8,3,1,0,2,6,1,6,2,0,1,4,10,1,6,2,5,7,9,13,1,6,2,5,7,9,13,2,11,1,6,2,0,1,4,10,1,6,2,5,
  7,9,13,1,6,2,5,7,9,13,1,6,2,0,1,4,10,1,6,2,5,7,9,13,1,6,2,5,7,9,13]
private theorem hc_17_154 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,7,2],[12,11,2],[9,5,3],[3],[7,4],[5,4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,6,4,3],[10,9,8,7,5,4,3],[8,6,4],[7,5,6,4],[5,6],[6],[],[]] s_17_154 = some [] := by rfl
private lemma n_17_154 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,7,2],[12,11,2],[9,5,3],[3],[7,4],[5,4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,6,4,3],[10,9,8,7,5,4,3],[8,6,4],[7,5,6,4],[5,6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_154

private def s_17_155 : List Nat := [
  8,2,8,1,3,7,10,5,2,6,1,3,7,10,5,2,6,9,1,4,10,7,5,2,6,1,4,10,7,5,2,6,1,4,10,5,7,3,8,13,
  1,8,3,1,0,2,6,1,8,3,1,0,2,6,0,8,9,13,14,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,3,8,13,
  1,9,4,1,3,8,13,1,3,7,10,5,2,6,1,3,7,10,5,2,6,8,9,1,4,10,7,5,2,6,1,4,10,7,5,2,6,1,4,10,
  5,7,3,8,1,4,10,5,7,3,8,9,11,2,11,1,6,2,0,1,3,8,1,6,2,0,1,3,8,1,6,2,0,1,4,9,1,6,2,0,
  1,4,9,1,6,2,0,1,3,8,1,6,2,0,1,3,8,1,6,2,0,1,4,9,1,6,2,0,1,4,9]
private theorem hc_17_155 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,7,2],[12,11,2],[10,5,3],[3],[4],[7,5,4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,6,4,3],[10,9,8,7,5,4,3],[9,8,6,4],[7,5,6,4],[7,5,6],[6],[],[]] s_17_155 = some [] := by rfl
private lemma n_17_155 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,7,2],[12,11,2],[10,5,3],[3],[4],[7,5,4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,6,4,3],[10,9,8,7,5,4,3],[9,8,6,4],[7,5,6,4],[7,5,6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_155

private def s_17_156 : List Nat := [
  11,0,7,3,1,7,5,2,0,1,4,0,7,5,1,7,3,1,0,2,6,13,1,11,6,2,0,1,3,1,11,6,2,0,1,4,1,11,6,2,
  0,1,4,0,11,6,13,10,1,5,2,6,11,7,3,2,9,1,10,5,2,0,1,3,1,4,1,3,7,11,6,1,4,1,3,7,11,13,1,4,
  1,3,7,11,13,16,1,9,4,10,5,7,3,1,9,4,1,0,2,6,1,9,10,5,7,11,13,1,9,10,5,7,11,13,1,4,1,3,7,11,
  6,1,4,1,3,7,11,13,1,4,1,3,7,11,13,16,1,10,5,2,0,1,3,0,10,4,1,10,4,1,0,2,6,1,10,5,2,6,11,13,
  1,10,5,2,6,11,13]
private theorem hc_17_156 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,7,2],[12,11,2],[11,5,3],[3],[4],[5,4],[7,6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,6,4,3],[10,9,8,7,5,4,3],[10,9,8,6,4],[7,5,6,4],[7,5,6],[7,6],[],[]] s_17_156 = some [] := by rfl
private lemma n_17_156 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,7,2],[12,11,2],[11,5,3],[3],[4],[5,4],[7,6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,6,4,3],[10,9,8,7,5,4,3],[10,9,8,6,4],[7,5,6,4],[7,5,6],[7,6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_156

private def s_17_157 : List Nat := [
  12,0,7,3,1,7,5,2,0,1,4,0,7,5,1,7,3,1,0,2,6,13,1,12,6,2,0,1,3,1,12,6,2,0,1,4,1,12,6,2,
  0,1,4,0,12,6,13,10,1,5,2,6,12,7,3,2,9,1,10,5,2,0,1,3,1,4,1,3,7,12,6,1,4,1,3,7,12,13,1,4,
  1,3,7,12,13,16,1,9,4,10,5,7,3,1,9,4,1,0,2,6,1,9,10,5,7,12,13,1,9,10,5,7,12,13,1,4,1,3,7,12,
  6,1,4,1,3,7,12,13,1,4,1,3,7,12,13,16,1,10,5,2,0,1,3,0,10,4,1,10,4,1,0,2,6,1,10,5,2,6,12,13,
  1,10,5,2,6,12,13]
private theorem hc_17_157 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,7,2],[12,11,2],[12,5,3],[3],[4],[5,4],[6],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,6,4,3],[10,9,8,7,5,4,3],[11,10,9,8,6,4],[7,5,6,4],[7,5,6],[7,6],[7],[]] s_17_157 = some [] := by rfl
private lemma n_17_157 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,7,2],[12,11,2],[12,5,3],[3],[4],[5,4],[6],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,6,4,3],[10,9,8,7,5,4,3],[11,10,9,8,6,4],[7,5,6,4],[7,5,6],[7,6],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_157

private def s_17_158 : List Nat := [
  13,0,7,3,1,7,5,2,0,1,4,0,7,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,13,8,2,8,0,9,4,1,9,4,1,0,
  2,6,1,9,4,1,0,2,6,1,9,4,1,3,7,13,1,9,4,1,3,7,13,9,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,
  3,1,0,2,6,2,14,0,9,4,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,3,7,13,0,9,8,2,15,0,9,4,1,
  9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,3,7,13,0,9,8,1,4,10,5,7,3,8,2,8,1,10,4,1,0,2,6,1,
  10,4,1,0,2,6,1,10,4,1,3,7,13,1,10,4,1,3,7,13,9,2,9,0,11,6,1,4,10,8,3,7,13,1,4,10,8,3,7,13,
  1,4,10,5,7,3,8,2,9,1,4,10,8,3,7,13,1,4,10,8,3,7,13,1,4,10,5,7,3,8,1,4,10,8,3,7,13,1,4,10,
  8,3,7,13,1,4,10,5,7,3,8,2,8,0,11,6,1,11,6,2,5,7,13,1,11,6,2,5,7,13,12,1,6,11,8,3,1,4,1,6,
  11,8,3,1,4,1,6,2,0,1,3,8,1,6,11,8,3,7,13,1,6,11,8,3,7,13,1,6,2,0,1,3,8,2,8,1,12,6,2,5,
  7,13,1,12,6,2,5,7,13,11,1,6,12,8,3,1,4,1,6,12,8,3,1,4,1,6,2,0,1,3,8,1,6,12,8,3,7,13,1,6,
  12,8,3,7,13,1,6,2,0,1,3,8,2,8,0,14,13,14,1,8,3,7,5,10,4,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,
  8,3,1,0,2,6,2,15,1,13,14,8,3,1,4,1,13,14,8,3,1,4,1,14,13,7,5,2,6,1,14,13,7,5,2,6,0,14,8,2,
  16,1,8,3,7,5,10,4,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,0,14,13,2,8,15,1,8,3,7,5,
  10,4,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,2,14,1,13,15,8,3,1,4,1,13,15,8,3,1,4,1,
  15,13,7,5,2,6,1,15,13,7,5,2,6,0,15,8,2,16,1,8,3,7,5,10,4,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,
  8,3,1,0,2,6,0,15,13,8]
private theorem hc_17_158 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,7,2],[12,11,2],[13,5,3],[3],[4],[5,4],[6],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,6,4,3],[10,9,8,7,5,4,3],[12,11,10,9,8,6,4],[7,5,6,4],[7,5,6],[7,6],[7],[7],[]] s_17_158 = some [] := by rfl
private lemma n_17_158 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,7,2],[12,11,2],[13,5,3],[3],[4],[5,4],[6],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,6,4,3],[10,9,8,7,5,4,3],[12,11,10,9,8,6,4],[7,5,6,4],[7,5,6],[7,6],[7],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_158

private lemma n_17_159 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,7,2],[12,11,2],[5,3],[3],[4],[5,4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,6,4,3],[10,9,8,7,5,4,3],[6,4],[5,6,4],[5,6],[6],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [8,9,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_17_153 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_154 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_155 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_156 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_157 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_158 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private def s_17_160 : List Nat := [
  8,1,7,5,2,0,1,4,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,5,13,1,5,7,8,3,1,4,
  1,5,7,8,3,1,4,2,13,0,11,6,1,5,2,0,1,3,8,11,1,13,5,2,0,1,4,1,13,5,2,0,1,4,2,12,1,11,6,2,
  0,1,4,1,11,6,2,0,1,4,1,6,2,0,1,3,8,0,11,13,16,1,12,6,2,0,1,4,1,12,6,2,0,1,4,1,12,6,2,5,
  7,8,1,12,11,6,2,5,13,1,6,2,0,1,3,8,2,15,1,11,6,2,0,1,4,1,11,6,2,0,1,4,0,11,6,1,11,6,2,5,
  7,8,12,2,9,1,12,6,2,0,1,4,1,12,6,2,5,7,8,1,12,6,2,5,13,15,2,10,1,12,6,2,0,1,4,1,12,6,2,5,
  7,8,1,12,6,2,5,13,15,1,6,2,0,1,3,8,1,6,2,5,13,11,15,16,1,11,6,2,0,1,4,1,11,6,2,0,1,4,0,11,
  6,1,11,6,2,5,7,8,0,11,13,2,13,1,5,2,0,1,3,8,12,1,13,5,2,0,1,4,1,13,5,2,0,1,4,2,11,1,12,6,
  2,0,1,4,1,12,6,2,0,1,4,1,6,2,0,1,3,8,0,12,13,16,1,11,6,2,0,1,4,1,11,6,2,0,1,4,1,11,6,2,
  5,7,8,1,11,12,6,2,5,13,1,6,2,0,1,3,8,2,15,1,12,6,2,0,1,4,1,12,6,2,0,1,4,0,12,6,1,12,6,2,
  5,7,8,11,2,9,1,11,6,2,0,1,4,1,11,6,2,5,7,8,1,11,6,2,5,13,15,2,10,1,11,6,2,0,1,4,1,11,6,2,
  5,7,8,1,11,6,2,5,13,15,1,6,2,0,1,3,8,1,6,2,5,13,12,15,16,1,12,6,2,0,1,4,1,12,6,2,0,1,4,0,
  12,6,1,12,6,2,5,7,8,0,12,13,1,5,2,0,1,3,8,13,9,2,9,1,10,4,1,0,2,6,1,10,4,1,0,2,6,1,10,4,
  1,3,7,8,1,4,1,0,2,5,13,1,4,1,0,2,5,13,2,9,0,11,6,1,11,6,2,5,7,8,1,4,1,0,2,5,13,1,4,1,
  0,2,5,13,2,9,1,12,6,2,5,7,8,1,4,1,0,2,5,13,1,4,1,0,2,5,13,2,9,1,4,1,0,2,5,13,1,4,1,0,
  2,5,13,1,4,1,0,2,5,13,1,4,1,0,2,5,13]
private theorem hc_17_160 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,7,2],[12,11,2],[8,5,3],[7,3],[4],[4],[6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,8,6,4,3],[10,9,8,7,5,4,3],[6,4],[5,6,4],[5,6],[5,6],[5],[5],[]] s_17_160 = some [] := by rfl
private lemma n_17_160 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,7,2],[12,11,2],[8,5,3],[7,3],[4],[4],[6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,8,6,4,3],[10,9,8,7,5,4,3],[6,4],[5,6,4],[5,6],[5,6],[5],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_160

private def s_17_161 : List Nat := [
  9,0,7,3,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,5,14,2,8,1,14,9,7,3,1,4,1,14,
  9,7,5,2,6,1,14,9,7,5,2,6,1,3,1,4,9,7,5,14,0,9,4,1,8,3,1,0,2,6,1,8,3,1,0,2,6,1,8,3,
  1,0,2,5,2,15,1,14,8,3,7,9,4,1,8,3,1,0,2,6,1,8,3,1,0,2,6,1,8,3,1,0,2,5,10,1,4,9,7,5,
  2,6,1,4,9,7,5,2,6,2,10,1,4,1,3,8,14,15,1,4,1,3,8,14,15,15,2,10,1,4,9,7,5,2,6,1,4,9,7,5,
  2,6,1,15,8,14,9,7,5,1,4,1,3,7,9,14,1,8,3,1,0,2,6,1,8,3,1,0,2,6,1,8,3,1,0,2,5,0,8,14,
  0,9,4,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,0,2,5,14,10,2,10,1,4,9,7,5,2,6,1,4,9,7,5,
  2,6,1,8,3,1,0,2,5,1,4,1,3,7,9,14,1,4,1,3,7,9,14,1,4,9,7,5,2,6,1,4,9,7,5,2,6,2,10,1,
  4,1,3,7,9,14,1,4,1,3,7,9,14,1,4,1,3,7,9,14,1,4,1,3,7,9,14]
private theorem hc_17_161 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,7,2],[12,11,2],[9,5,3],[3],[7,4],[4],[6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,8,6,4,3],[10,9,8,7,5,4,3],[8,6,4],[7,5,6,4],[5,6],[5,6],[5],[5],[]] s_17_161 = some [] := by rfl
private lemma n_17_161 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,7,2],[12,11,2],[9,5,3],[3],[7,4],[4],[6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,8,6,4,3],[10,9,8,7,5,4,3],[8,6,4],[7,5,6,4],[5,6],[5,6],[5],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_161

private def s_17_162 : List Nat := [
  10,0,7,3,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,5,14,2,8,1,14,10,7,3,1,4,1,14,
  10,7,5,2,6,1,14,10,7,5,2,6,1,3,1,4,10,7,5,14,0,10,4,1,8,3,1,0,2,6,1,8,3,1,0,2,6,1,8,3,
  1,0,2,5,2,15,1,14,8,3,7,10,4,1,8,3,1,0,2,6,1,8,3,1,0,2,6,1,8,3,1,0,2,5,9,1,4,10,7,5,
  2,6,1,4,10,7,5,2,6,2,9,1,4,1,3,8,14,15,1,4,1,3,8,14,15,15,2,9,1,4,10,7,5,2,6,1,4,10,7,5,
  2,6,1,15,8,14,10,7,5,1,4,1,3,7,10,14,1,8,3,1,0,2,6,1,8,3,1,0,2,6,1,8,3,1,0,2,5,0,8,14,
  0,10,4,1,10,4,1,0,2,6,1,10,4,1,0,2,6,1,10,4,1,0,2,5,14,9,2,9,1,4,10,7,5,2,6,1,4,10,7,5,
  2,6,1,8,3,1,0,2,5,1,4,1,3,7,10,14,1,4,1,3,7,10,14,1,4,10,7,5,2,6,1,4,10,7,5,2,6,2,9,1,
  4,1,3,7,10,14,1,4,1,3,7,10,14,1,4,1,3,7,10,14,1,4,1,3,7,10,14]
private theorem hc_17_162 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,7,2],[12,11,2],[10,5,3],[3],[4],[7,4],[6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,8,6,4,3],[10,9,8,7,5,4,3],[9,8,6,4],[7,5,6,4],[7,5,6],[5,6],[5],[5],[]] s_17_162 = some [] := by rfl
private lemma n_17_162 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,7,2],[12,11,2],[10,5,3],[3],[4],[7,4],[6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,8,6,4,3],[10,9,8,7,5,4,3],[9,8,6,4],[7,5,6,4],[7,5,6],[5,6],[5],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_162

private def s_17_163 : List Nat := [
  11,0,7,3,1,7,5,2,0,1,4,1,7,5,2,0,1,4,1,7,3,1,0,2,6,0,7,5,14,1,11,6,2,0,1,3,1,11,6,2,
  0,1,4,1,11,6,2,0,1,4,0,11,6,2,13,1,5,2,6,11,7,3,1,14,11,7,3,1,4,1,14,11,7,3,1,4,1,14,11,7,
  5,2,6,14,2,15,1,13,5,2,0,1,3,1,13,5,2,0,1,4,1,13,5,2,0,1,4,1,14,11,7,5,2,6,12,2,8,1,12,6,
  2,0,1,4,1,12,6,2,0,1,4,1,3,7,5,13,14,15,1,6,11,7,3,1,4,1,6,11,7,3,1,4,1,6,2,5,13,14,15,15,
  1,13,5,2,0,1,3,1,13,5,2,0,1,4,1,13,5,2,0,1,4,2,12,1,15,13,14,11,7,3,1,6,11,7,3,1,4,1,6,11,
  7,3,1,4,1,6,2,5,7,11,14,0,13,14,14,12,2,12,1,6,11,7,3,1,4,1,6,11,7,3,1,4,1,8,3,1,0,2,5,1,
  6,2,5,7,11,14,1,6,2,5,7,11,14,1,6,11,7,3,1,4,1,6,11,7,3,1,4,2,12,1,6,2,5,7,11,14,1,6,2,5,
  7,11,14,1,6,2,5,7,11,14,1,6,2,5,7,11,14]
private theorem hc_17_163 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,7,2],[12,11,2],[11,5,3],[3],[4],[4],[7,6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,8,6,4,3],[10,9,8,7,5,4,3],[10,9,8,6,4],[7,5,6,4],[7,5,6],[7,5,6],[5],[5],[]] s_17_163 = some [] := by rfl
private lemma n_17_163 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,7,2],[12,11,2],[11,5,3],[3],[4],[4],[7,6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,8,6,4,3],[10,9,8,7,5,4,3],[10,9,8,6,4],[7,5,6,4],[7,5,6],[7,5,6],[5],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_163

private def s_17_164 : List Nat := [
  12,0,7,3,1,7,5,2,0,1,4,1,7,5,2,0,1,4,1,7,3,1,0,2,6,0,7,5,14,1,12,6,2,0,1,3,1,12,6,2,
  0,1,4,1,12,6,2,0,1,4,0,12,6,2,13,1,5,2,6,12,7,3,1,14,12,7,3,1,4,1,14,12,7,3,1,4,1,14,12,7,
  5,2,6,14,2,15,1,13,5,2,0,1,3,1,13,5,2,0,1,4,1,13,5,2,0,1,4,1,14,12,7,5,2,6,11,2,8,1,11,6,
  2,0,1,4,1,11,6,2,0,1,4,1,3,7,5,13,14,15,1,6,12,7,3,1,4,1,6,12,7,3,1,4,1,6,2,5,13,14,15,15,
  1,13,5,2,0,1,3,1,13,5,2,0,1,4,1,13,5,2,0,1,4,2,11,1,15,13,14,12,7,3,1,6,12,7,3,1,4,1,6,12,
  7,3,1,4,1,6,2,5,7,12,14,0,13,14,14,11,2,11,1,6,12,7,3,1,4,1,6,12,7,3,1,4,1,8,3,1,0,2,5,1,
  6,2,5,7,12,14,1,6,2,5,7,12,14,1,6,12,7,3,1,4,1,6,12,7,3,1,4,2,11,1,6,2,5,7,12,14,1,6,2,5,
  7,12,14,1,6,2,5,7,12,14,1,6,2,5,7,12,14]
private theorem hc_17_164 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,7,2],[12,11,2],[12,5,3],[3],[4],[4],[6],[7,6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,8,6,4,3],[10,9,8,7,5,4,3],[11,10,9,8,6,4],[7,5,6,4],[7,5,6],[7,5,6],[7,5],[5],[]] s_17_164 = some [] := by rfl
private lemma n_17_164 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,7,2],[12,11,2],[12,5,3],[3],[4],[4],[6],[7,6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,8,6,4,3],[10,9,8,7,5,4,3],[11,10,9,8,6,4],[7,5,6,4],[7,5,6],[7,5,6],[7,5],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_164

private def s_17_165 : List Nat := [
  13,0,7,3,1,7,5,2,0,1,4,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,8,2,8,0,9,4,1,3,
  7,13,5,2,6,1,3,7,13,5,2,6,1,3,1,0,2,5,13,9,2,10,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,4,1,0,
  2,5,13,0,9,8,16,1,10,4,1,0,2,6,1,10,4,1,0,2,6,1,10,4,1,3,7,13,1,10,9,4,1,3,8,1,8,3,1,0,
  2,6,1,8,3,1,0,2,6,1,4,1,0,2,5,13,2,15,0,9,4,1,8,3,1,0,2,6,1,8,3,1,0,2,6,1,9,4,1,3,
  7,13,10,2,10,0,11,6,1,4,1,0,2,5,13,1,4,1,3,8,9,15,2,10,1,4,1,0,2,5,13,1,4,1,3,8,9,15,1,4,
  1,0,2,5,13,1,4,1,3,8,9,15,16,0,9,4,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,3,7,13,0,9,8,
  2,8,1,3,7,13,5,2,6,1,3,7,13,5,2,6,1,3,1,0,2,5,13,10,2,9,1,10,4,1,0,2,6,1,10,4,1,0,2,6,
  1,4,1,0,2,5,13,0,10,8,16,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,3,7,13,1,9,10,4,1,3,8,1,
  8,3,1,0,2,6,1,8,3,1,0,2,6,1,4,1,0,2,5,13,2,15,0,10,4,1,8,3,1,0,2,6,1,8,3,1,0,2,6,1,
  10,4,1,3,7,13,9,2,9,0,11,6,1,4,1,0,2,5,13,1,4,1,3,8,10,15,2,9,1,4,1,0,2,5,13,1,4,1,3,8,
  10,15,1,4,1,0,2,5,13,1,4,1,3,8,10,15,16,0,10,4,1,10,4,1,0,2,6,1,10,4,1,0,2,6,1,10,4,1,3,7,
  13,0,10,8,1,3,7,13,5,2,6,1,3,7,13,5,2,6,1,3,1,0,2,5,13,8,11,2,11,0,9,4,1,9,4,1,0,2,6,1,
  9,4,1,3,7,13,1,6,2,0,1,3,8,1,6,2,0,1,3,8,2,11,1,10,4,1,0,2,6,1,10,4,1,3,7,13,1,6,2,0,
  1,3,8,1,6,2,0,1,3,8,2,11,1,12,6,2,5,7,13,1,6,2,0,1,3,8,1,6,2,0,1,3,8,2,11,1,6,2,0,1,
  3,8,1,6,2,0,1,3,8,1,6,2,0,1,3,8,1,6,2,0,1,3,8]
private theorem hc_17_165 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,7,2],[12,11,2],[13,5,3],[3],[4],[4],[6],[6],[7,5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,8,6,4,3],[10,9,8,7,5,4,3],[12,11,10,9,8,6,4],[7,5,6,4],[7,5,6],[7,5,6],[7,5],[7,5],[]] s_17_165 = some [] := by rfl
private lemma n_17_165 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,7,2],[12,11,2],[13,5,3],[3],[4],[4],[6],[6],[7,5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,8,6,4,3],[10,9,8,7,5,4,3],[12,11,10,9,8,6,4],[7,5,6,4],[7,5,6],[7,5,6],[7,5],[7,5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_165

private def s_17_166 : List Nat := [
  14,0,7,3,1,7,5,2,0,1,4,1,7,5,2,0,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,5,14,8,2,8,0,
  9,4,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,0,2,5,1,9,4,1,3,7,14,1,9,4,1,3,7,14,2,8,1,
  10,4,1,0,2,6,1,10,4,1,0,2,6,1,10,4,1,0,2,5,1,10,4,1,3,7,14,1,10,4,1,3,7,14,2,12,0,6,11,1,
  6,11,8,3,1,4,1,6,11,8,3,1,4,1,6,2,0,1,3,8,1,6,11,8,3,7,5,1,6,11,8,3,7,14,1,6,11,8,3,7,
  14,2,11,1,6,12,8,3,1,4,1,6,12,8,3,1,4,1,6,2,0,1,3,8,1,6,12,8,3,7,5,1,6,12,8,3,7,14,1,6,
  12,8,3,7,14,2,8,2,13,2,10,1,4,1,0,2,5,13,1,4,9,13,5,2,6,1,4,9,13,5,2,6,1,4,9,13,5,7,14,1,
  4,1,3,8,15,14,2,9,1,4,1,0,2,5,13,1,4,10,13,5,2,6,1,4,10,13,5,2,6,1,4,10,13,5,7,14,1,4,1,3,
  8,15,14,1,8,3,1,0,2,6,1,8,3,1,0,2,6,1,5,2,0,1,3,8,1,5,7,3,8,15,14,2,13,2,10,1,4,1,0,2,
  5,13,1,4,9,13,5,2,6,1,4,9,13,5,2,6,1,4,1,3,8,16,14,1,4,9,13,5,7,14,2,9,1,4,1,0,2,5,13,1,
  4,10,13,5,2,6,1,4,10,13,5,2,6,1,4,1,3,8,16,14,1,4,10,13,5,7,14,1,8,3,1,0,2,6,1,8,3,1,0,2,
  6,1,5,7,3,8,16,14,1,5,2,0,1,3,8,2,8,0,15,14,2,8]
private theorem hc_17_166 : checkStream 17 300 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,7,2],[12,11,2],[14,5,3],[3],[4],[4],[6],[6],[5],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,8,6,4,3],[10,9,8,7,5,4,3],[13,12,11,10,9,8,6,4],[7,5,6,4],[7,5,6],[7,5,6],[7,5],[7,5],[7],[]] s_17_166 = some [] := by rfl
private lemma n_17_166 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,7,2],[12,11,2],[14,5,3],[3],[4],[4],[6],[6],[5],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,8,6,4,3],[10,9,8,7,5,4,3],[13,12,11,10,9,8,6,4],[7,5,6,4],[7,5,6],[7,5,6],[7,5],[7,5],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_166

private lemma n_17_167 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,7,2],[12,11,2],[5,3],[3],[4],[4],[6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,8,6,4,3],[10,9,8,7,5,4,3],[6,4],[5,6,4],[5,6],[5,6],[5],[5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [8,9,10,11,12,13]) rfl (
    StepProof.sub (fun hs' => n_17_160 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_161 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_162 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_163 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_164 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_165 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_166 hcard hdegr hdeg3 hno hs')
    )    )    )    )    )    ))

private lemma n_17_168 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[7,2],[12,11,2],[5,3],[3],[4],[4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[6,4,3],[10,9,8,7,5,4,3],[6,4],[6,4],[6],[6],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [8,9,10,11,12]) rfl (
    StepProof.c4 7 3 rfl (
    StepProof.sub (fun hs' => n_17_152 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_159 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 2 6 rfl (
    StepProof.c4 2 6 rfl (
    StepProof.nil (fun _ _ hs' => n_17_167 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_17_169 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[7,2],[11,2],[5,3],[3],[4],[4],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[6,4,3],[10,9,8,7,5,4,3],[6,4],[6,4],[6],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_168 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_170 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[7,2],[2],[5,3],[3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[6,4,3],[5,4,3],[4],[4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [7,8,9,10]) rfl (
    StepProof.c4 2 5 rfl (
    StepProof.sub (fun hs' => n_17_145 hcard hdegr hdeg3 hno hs') (
    StepProof.c8 2 5 7 3 1 4 rfl (
    StepProof.c8 2 5 7 3 1 4 rfl (
    StepProof.nil (fun _ _ hs' => n_17_169 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private def s_17_171 : List Nat := [
  9,2,9,1,4,1,3,7,8,5,1,4,1,3,8,7,6,10,1,4,1,3,7,8,5,1,4,1,3,8,7,6,0,4,9,13,1,9,4,1,
  0,2,5,1,9,4,1,0,2,6,0,9,10,13,14,1,10,4,1,0,2,5,1,10,4,1,0,2,6,2,14,0,15,13,2,14,1,4,1,3,
  7,8,5,1,4,1,3,8,7,6,9,10,1,4,1,3,7,8,5,1,4,1,3,8,7,6,0,4,9,0,4,9,10,11,2,11,1,5,2,0,
  1,4,9,1,5,2,0,1,4,9,1,5,2,0,1,4,10,1,5,2,0,1,4,10,1,5,2,0,1,4,9,1,5,2,0,1,4,9,1,5,
  2,0,1,4,10,1,5,2,0,1,4,10]
private theorem hc_17_171 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,8,2],[12,7,2],[8,6,3],[7,5,3],[4],[4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,7,6,4,3],[11,10,9,8,5,4,3],[5,4],[6,4],[6,5],[6,5],[6],[]] s_17_171 = some [] := by rfl
private lemma n_17_171 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,8,2],[12,7,2],[8,6,3],[7,5,3],[4],[4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,7,6,4,3],[11,10,9,8,5,4,3],[5,4],[6,4],[6,5],[6,5],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_171

private def s_17_172 : List Nat := [
  9,0,7,3,1,7,6,2,0,1,4,1,7,3,1,0,2,5,0,7,6,13,1,9,4,1,0,2,5,0,9,4,1,9,4,1,0,2,5,1,
  9,4,1,0,2,6,13,8,1,5,2,6,7,9,4,2,11,1,5,2,6,7,9,4,1,8,3,1,0,2,6,1,5,2,6,7,9,13,1,5,
  2,6,7,9,13,16,1,11,5,2,0,1,4,1,11,5,8,3,7,6,1,11,8,3,7,9,13,1,11,8,3,7,9,13,1,3,1,4,9,7,
  6,1,5,2,6,7,9,13,1,5,2,6,7,9,13,16,1,8,5,2,0,1,4,0,8,5,1,8,3,1,0,2,6,1,8,3,1,4,9,13,
  1,8,3,1,4,9,13]
private theorem hc_17_172 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,8,2],[12,7,2],[9,6,3],[5,3],[7,4],[4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,7,6,4,3],[11,10,9,8,5,4,3],[8,5,4],[7,6,4],[6,5],[6,5],[6],[]] s_17_172 = some [] := by rfl
private lemma n_17_172 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,8,2],[12,7,2],[9,6,3],[5,3],[7,4],[4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,7,6,4,3],[11,10,9,8,5,4,3],[8,5,4],[7,6,4],[6,5],[6,5],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_172

private def s_17_173 : List Nat := [
  10,0,7,3,1,7,6,2,0,1,4,1,7,3,1,0,2,5,0,7,6,13,1,10,4,1,0,2,5,0,10,4,1,10,4,1,0,2,5,1,
  10,4,1,0,2,6,13,8,1,5,2,6,7,10,4,2,11,1,5,2,6,7,10,4,1,8,3,1,0,2,6,1,5,2,6,7,10,13,1,5,
  2,6,7,10,13,16,1,11,5,2,0,1,4,1,11,5,8,3,7,6,1,11,8,3,7,10,13,1,11,8,3,7,10,13,1,3,1,4,10,7,
  6,1,5,2,6,7,10,13,1,5,2,6,7,10,13,16,1,8,5,2,0,1,4,0,8,5,1,8,3,1,0,2,6,1,8,3,1,4,10,13,
  1,8,3,1,4,10,13]
private theorem hc_17_173 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,8,2],[12,7,2],[10,6,3],[5,3],[4],[7,4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,7,6,4,3],[11,10,9,8,5,4,3],[9,8,5,4],[7,6,4],[7,6,5],[6,5],[6],[]] s_17_173 = some [] := by rfl
private lemma n_17_173 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,8,2],[12,7,2],[10,6,3],[5,3],[4],[7,4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,7,6,4,3],[11,10,9,8,5,4,3],[9,8,5,4],[7,6,4],[7,6,5],[6,5],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_173

private def s_17_174 : List Nat := [
  8,1,5,11,7,3,1,4,1,5,11,7,3,1,4,0,3,7,1,3,7,11,5,2,6,11,1,7,6,2,0,1,4,1,7,6,2,0,1,4,
  0,7,6,0,5,8,13,1,8,5,2,0,1,4,1,8,5,2,0,1,4,1,8,3,1,0,2,6,1,8,5,2,6,7,11,13,12,2,9,1,
  12,6,2,0,1,4,1,4,1,0,2,5,11,1,12,6,2,5,8,13,1,12,6,2,5,8,13,2,10,1,12,6,2,0,1,4,1,4,1,0,
  2,5,11,1,12,6,2,5,8,13,1,12,6,2,5,8,13,1,6,7,3,8,5,11,1,6,7,11,5,8,13,1,6,7,11,5,8,13]
private theorem hc_17_174 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,8,2],[12,7,2],[11,6,3],[5,3],[4],[4],[7,5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,7,6,4,3],[11,10,9,8,5,4,3],[10,9,8,5,4],[7,6,4],[7,6,5],[7,6,5],[6],[]] s_17_174 = some [] := by rfl
private lemma n_17_174 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,8,2],[12,7,2],[11,6,3],[5,3],[4],[4],[7,5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,7,6,4,3],[11,10,9,8,5,4,3],[10,9,8,5,4],[7,6,4],[7,6,5],[7,6,5],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_174

private def s_17_175 : List Nat := [
  12,0,7,3,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,3,1,0,2,5,13,1,12,6,2,0,1,3,1,12,6,2,0,1,4,
  1,12,6,2,0,1,4,1,12,6,7,3,8,5,13,14,1,13,12,7,6,2,5,1,13,12,7,3,1,4,1,13,12,7,3,1,4,1,13,12,
  7,3,8,5,2,14,15,1,13,12,7,6,2,5,1,13,12,7,3,1,4,1,13,12,7,3,1,4,1,13,12,7,3,8,5,0,13,14,14]
private theorem hc_17_175 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,8,2],[12,7,2],[12,6,3],[5,3],[4],[4],[5],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,7,6,4,3],[11,10,9,8,5,4,3],[11,10,9,8,5,4],[7,6,4],[7,6,5],[7,6,5],[7,6],[]] s_17_175 = some [] := by rfl
private lemma n_17_175 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,8,2],[12,7,2],[12,6,3],[5,3],[4],[4],[5],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,7,6,4,3],[11,10,9,8,5,4,3],[11,10,9,8,5,4],[7,6,4],[7,6,5],[7,6,5],[7,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_175

private def s_17_176 : List Nat := [
  13,0,7,3,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,3,1,0,2,5,0,7,6,13,8,2,9,1,8,5,2,0,1,4,0,
  8,5,1,8,3,1,0,2,6,1,8,5,2,6,7,13,1,8,5,2,6,7,13,16,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,
  6,1,9,4,1,3,7,13,1,9,4,1,3,7,13,2,10,1,8,5,2,0,1,4,0,8,5,1,8,3,1,0,2,6,1,8,5,2,6,7,
  13,1,8,5,2,6,7,13,16,0,10,4,1,10,4,1,0,2,5,1,10,4,1,0,2,6,1,10,4,1,3,7,13,1,10,4,1,3,7,13,
  2,11,1,8,5,2,0,1,4,1,8,5,2,0,1,4,1,8,3,1,0,2,6,1,8,5,2,6,7,13,1,8,5,2,6,7,13,16,1,11,
  5,2,0,1,4,1,11,5,2,0,1,4,1,11,5,8,3,7,6,1,11,5,2,6,7,13,1,11,5,2,6,7,13,2,12,1,8,5,2,0,
  1,4,1,8,5,2,0,1,4,0,8,5,1,8,5,2,6,7,13,1,8,5,2,6,7,13,11,2,9,1,11,5,2,0,1,4,1,11,5,2,
  6,7,13,1,11,5,2,6,7,13,1,4,1,0,2,6,12,2,10,1,11,5,2,0,1,4,1,11,5,2,6,7,13,1,11,5,2,6,7,13,
  1,4,1,0,2,6,12,1,5,8,12,6,7,13,1,5,8,12,6,7,13,1,5,8,3,7,6,12,2,14,1,8,5,2,0,1,4,1,8,5,
  2,0,1,4,0,8,5,1,8,3,1,0,2,6,1,8,5,2,6,7,13,15,1,13,14,8,3,1,4,1,13,14,8,3,1,4,2,11,1,15,
  13,7,3,1,4,1,15,13,7,3,1,4,1,5,8,14,13,7,6,1,5,2,6,7,13,14,1,13,14,8,3,7,6,0,13,14,2,15,1,8,
  5,2,0,1,4,1,8,5,2,0,1,4,0,8,5,1,8,3,1,0,2,6,1,8,5,2,6,7,13,14,1,13,15,8,3,1,4,1,13,15,
  8,3,1,4,2,11,1,14,13,7,3,1,4,1,14,13,7,3,1,4,1,5,8,15,13,7,6,1,5,2,6,7,13,15,1,13,15,8,3,7,
  6,0,13,15,16,1,8,5,2,0,1,4,1,8,5,2,0,1,4,0,8,5,1,8,3,1,0,2,6,1,8,5,2,6,7,13,1,8,5,2,
  6,7,13]
private theorem hc_17_176 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,8,2],[12,7,2],[13,6,3],[5,3],[4],[4],[5],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,7,6,4,3],[11,10,9,8,5,4,3],[12,11,10,9,8,5,4],[7,6,4],[7,6,5],[7,6,5],[7,6],[7],[]] s_17_176 = some [] := by rfl
private lemma n_17_176 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,8,2],[12,7,2],[13,6,3],[5,3],[4],[4],[5],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,7,6,4,3],[11,10,9,8,5,4,3],[12,11,10,9,8,5,4],[7,6,4],[7,6,5],[7,6,5],[7,6],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_176

private lemma n_17_177 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,8,2],[12,7,2],[6,3],[5,3],[4],[4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,7,6,4,3],[11,10,9,8,5,4,3],[5,4],[6,4],[6,5],[6,5],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [8,9,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_17_171 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_172 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_173 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_174 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_175 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_176 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_17_178 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,8,2],[7,2],[6,3],[5,3],[4],[4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,7,6,4,3],[5,4,3],[5,4],[4],[5],[5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [8,9,10,11]) rfl (
    StepProof.c4 2 5 rfl (
    StepProof.c8 2 5 8 3 1 4 rfl (
    StepProof.c8 2 5 8 3 1 4 rfl (
    StepProof.c4 2 5 rfl (
    StepProof.nil (fun _ _ hs' => n_17_177 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private lemma n_17_179 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[8,2],[7,2],[6,3],[5,3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[7,6,4,3],[5,4,3],[5,4],[4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [9,10]) rfl (
    StepProof.c8 2 6 7 3 1 4 rfl (
    StepProof.c8 2 6 7 3 1 4 rfl (
    StepProof.nil (fun _ _ hs' => n_17_178 hcard hdegr hdeg3 hno hs')
    )    ))

private def s_17_180 : List Nat := [
  7,2,7,0,8,5,1,8,5,2,0,1,4,1,8,3,1,0,2,6,1,8,3,1,0,2,6,13,1,7,3,1,0,2,5,1,7,3,8,5,
  9,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,13,14,1,13,7,8,3,1,4,1,13,7,8,3,1,4,1,13,7,8,5,2,6,1,
  13,7,8,5,2,6,2,14,15,1,13,7,8,3,1,4,1,13,7,8,3,1,4,1,13,7,8,5,2,6,1,13,7,8,5,2,6,0,13,14,
  14,2,7,0,9,4,1,9,4,1,0,2,6,1,9,4,1,0,2,6,8,1,5,9,7,3,1,4,1,3,7,9,5,2,6,1,3,7,9,5,
  2,6,0,3,7,13,1,7,3,8,5,9,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,9,4,1,3,8,13,11,2,11,1,10,
  4,1,0,2,6,1,6,2,0,1,3,8,1,6,2,5,9,7,13,1,6,2,5,9,7,13,2,11,1,6,2,0,1,3,8,1,6,2,5,9,
  7,13,1,6,2,5,9,7,13,1,6,2,0,1,3,8,1,6,2,5,9,7,13,1,6,2,5,9,7,13,2,7,1,10,4,1,0,2,6,1,
  10,4,1,0,2,6,10,0,7,3,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,4,9,5,8,3,7,13,0,
  7,3,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,10,13,14,1,10,4,1,0,2,5,0,10,4,1,10,
  4,1,0,2,6,1,10,4,1,0,2,6,1,10,4,1,3,7,13,1,10,4,1,3,7,13,2,7,0,11,6,11,0,7,3,1,7,3,1,0,
  2,5,1,7,3,8,5,9,4,1,7,3,1,0,2,6,1,6,2,0,1,3,7,13,0,7,3,1,7,3,1,0,2,5,1,7,3,8,5,9,
  4,1,7,3,1,0,2,6,0,7,11,13,9,1,5,2,6,11,7,3,2,10,0,9,5,1,4,1,3,7,11,6,1,4,1,0,2,6,11,1,
  9,4,1,3,7,13,1,9,4,1,3,7,13,1,4,1,3,7,11,6,1,4,1,0,2,6,11,1,5,2,6,11,7,13,1,5,2,6,11,7,
  13,2,7,12,0,7,3,1,7,3,1,0,2,5,1,7,3,8,5,9,4,1,7,3,1,0,2,6,1,6,2,0,1,3,7,13,0,7,3,1,
  7,3,1,0,2,5,1,7,3,8,5,9,4,1,7,3,1,0,2,6,0,7,12,13,9,1,5,2,6,12,7,3,2,10,0,9,5,1,4,1,
  3,7,12,6,1,4,1,0,2,6,12,1,9,4,1,3,7,13,1,9,4,1,3,7,13,1,4,1,3,7,12,6,1,4,1,0,2,6,12,1,
  5,2,6,12,7,13,1,5,2,6,12,7,13,7,13,0,7,3,1,7,3,1,0,2,5,1,7,3,8,5,9,4,1,7,3,1,0,2,6,1,
  7,3,1,0,2,6,2,13,14,0,7,3,1,7,3,1,0,2,5,1,7,3,8,5,9,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,
  0,7,13,15,2,15,0,8,5,1,8,5,2,0,1,4,1,8,3,1,0,2,6,1,8,3,1,0,2,6,0,13,14,1,13,14,7,3,1,4,
  1,13,14,7,3,1,4,2,15,0,11,6,0,13,14,2,15,0,13,14,0,13,14,13,14,0,7,3,1,7,3,1,0,2,5,1,7,3,8,5,
  9,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,13,0,7,13]
private theorem hc_17_180 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,8,2],[12,11,2],[3],[5,3],[5,4],[4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[7,6,4,3],[10,9,8,7,5,4,3],[6,5,4],[6,4],[6],[6],[],[]] s_17_180 = some [] := by rfl
private lemma n_17_180 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,8,2],[12,11,2],[3],[5,3],[5,4],[4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[7,6,4,3],[10,9,8,7,5,4,3],[6,5,4],[6,4],[6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_180

private def s_17_181 : List Nat := [
  7,2,7,1,8,5,2,0,1,4,0,8,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,13,1,7,3,8,5,10,4,1,7,3,1,0,
  2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,13,14,1,13,7,8,3,1,4,1,13,7,8,3,1,4,1,13,7,8,5,2,6,1,
  13,7,8,5,2,6,2,14,15,1,13,7,8,3,1,4,1,13,7,8,3,1,4,1,13,7,8,5,2,6,1,13,7,8,5,2,6,0,13,14,
  14,2,7,0,9,4,1,9,4,1,0,2,6,1,9,4,1,0,2,6,9,0,7,3,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,
  3,1,0,2,6,1,4,10,5,8,3,7,13,0,7,3,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,9,
  13,14,1,9,4,1,0,2,5,0,9,4,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,3,7,13,1,9,4,1,3,7,13,
  2,7,1,10,4,1,0,2,6,1,10,4,1,0,2,6,8,1,5,10,7,3,1,4,1,3,7,10,5,2,6,1,3,7,10,5,2,6,0,3,
  7,13,1,7,3,8,5,10,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,10,4,1,3,8,13,11,2,11,1,9,4,1,0,2,
  6,1,6,2,0,1,3,8,1,6,2,5,10,7,13,1,6,2,5,10,7,13,2,11,1,6,2,0,1,3,8,1,6,2,5,10,7,13,1,6,
  2,5,10,7,13,1,6,2,0,1,3,8,1,6,2,5,10,7,13,1,6,2,5,10,7,13,2,7,0,11,6,11,0,7,3,1,7,3,8,5,
  10,4,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,6,2,0,1,3,7,13,0,7,3,1,7,3,8,5,10,4,1,7,3,1,0,2,
  5,1,7,3,1,0,2,6,0,7,11,13,10,1,5,2,6,11,7,3,2,9,0,10,5,1,4,1,3,7,11,6,1,4,1,0,2,6,11,1,
  10,4,1,3,7,13,1,10,4,1,3,7,13,1,4,1,3,7,11,6,1,4,1,0,2,6,11,1,5,2,6,11,7,13,1,5,2,6,11,7,
  13,2,7,12,0,7,3,1,7,3,8,5,10,4,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,6,2,0,1,3,7,13,0,7,3,1,
  7,3,8,5,10,4,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,12,13,10,1,5,2,6,12,7,3,2,9,0,10,5,1,4,1,
  3,7,12,6,1,4,1,0,2,6,12,1,10,4,1,3,7,13,1,10,4,1,3,7,13,1,4,1,3,7,12,6,1,4,1,0,2,6,12,1,
  5,2,6,12,7,13,1,5,2,6,12,7,13,7,13,0,7,3,1,7,3,8,5,10,4,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,
  7,3,1,0,2,6,2,13,14,0,7,3,1,7,3,8,5,10,4,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,
  0,7,13,15,2,15,1,8,5,2,0,1,4,0,8,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,0,13,14,1,13,14,7,3,1,4,
  1,13,14,7,3,1,4,2,15,0,11,6,0,13,14,2,15,0,13,14,0,13,14,13,14,0,7,3,1,7,3,8,5,10,4,1,7,3,1,0,
  2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,13,0,7,13]
private theorem hc_17_181 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,8,2],[12,11,2],[3],[5,3],[4],[5,4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,7,6,4,3],[10,9,8,7,5,4,3],[6,5,4],[6,4],[5,6],[6],[],[]] s_17_181 = some [] := by rfl
private lemma n_17_181 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,8,2],[12,11,2],[3],[5,3],[4],[5,4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,7,6,4,3],[10,9,8,7,5,4,3],[6,5,4],[6,4],[5,6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_181

private def s_17_182 : List Nat := [
  7,1,8,5,2,0,1,4,1,8,5,2,0,1,4,1,8,3,1,0,2,6,1,8,3,1,0,2,6,0,8,5,13,1,5,8,7,3,1,4,
  1,5,8,7,3,1,4,2,13,0,11,6,1,5,2,0,1,3,7,11,1,13,5,2,0,1,4,1,13,5,2,0,1,4,2,12,1,11,6,2,
  0,1,4,1,11,6,2,0,1,4,1,6,2,0,1,3,7,0,11,13,16,1,12,6,2,0,1,4,1,12,6,2,0,1,4,1,12,6,2,5,
  8,7,1,12,11,6,2,5,13,1,6,2,0,1,3,7,2,15,1,11,6,2,0,1,4,1,11,6,2,0,1,4,0,11,6,1,11,6,2,5,
  8,7,12,2,9,1,12,6,2,0,1,4,1,12,6,2,5,8,7,1,12,6,2,5,13,15,2,10,1,12,6,2,0,1,4,1,12,6,2,5,
  8,7,1,12,6,2,5,13,15,1,6,2,0,1,3,7,1,6,2,5,13,11,15,16,1,11,6,2,0,1,4,1,11,6,2,0,1,4,0,11,
  6,1,11,6,2,5,8,7,0,11,13,2,13,1,5,2,0,1,3,7,12,1,13,5,2,0,1,4,1,13,5,2,0,1,4,2,11,1,12,6,
  2,0,1,4,1,12,6,2,0,1,4,1,6,2,0,1,3,7,0,12,13,16,1,11,6,2,0,1,4,1,11,6,2,0,1,4,1,11,6,2,
  5,8,7,1,11,12,6,2,5,13,1,6,2,0,1,3,7,2,15,1,12,6,2,0,1,4,1,12,6,2,0,1,4,0,12,6,1,12,6,2,
  5,8,7,11,2,9,1,11,6,2,0,1,4,1,11,6,2,5,8,7,1,11,6,2,5,13,15,2,10,1,11,6,2,0,1,4,1,11,6,2,
  5,8,7,1,11,6,2,5,13,15,1,6,2,0,1,3,7,1,6,2,5,13,12,15,16,1,12,6,2,0,1,4,1,12,6,2,0,1,4,0,
  12,6,1,12,6,2,5,8,7,0,12,13,1,5,2,0,1,3,7,13,9,2,9,1,10,4,1,0,2,6,1,10,4,1,0,2,6,1,10,4,
  1,3,8,7,1,4,1,0,2,5,13,1,4,1,0,2,5,13,2,9,0,11,6,1,11,6,2,5,8,7,1,4,1,0,2,5,13,1,4,1,
  0,2,5,13,2,9,1,12,6,2,5,8,7,1,4,1,0,2,5,13,1,4,1,0,2,5,13,2,9,1,4,1,0,2,5,13,1,4,1,0,
  2,5,13,1,4,1,0,2,5,13,1,4,1,0,2,5,13]
private theorem hc_17_182 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,8,2],[12,11,2],[8,3],[7,5,3],[4],[4],[6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,7,6,4,3],[10,9,8,7,5,4,3],[6,5,4],[6,4],[5,6],[5,6],[5],[5],[]] s_17_182 = some [] := by rfl
private lemma n_17_182 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,8,2],[12,11,2],[8,3],[7,5,3],[4],[4],[6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,7,6,4,3],[10,9,8,7,5,4,3],[6,5,4],[6,4],[5,6],[5,6],[5],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_182

private def s_17_183 : List Nat := [
  7,0,9,4,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,0,2,5,9,0,7,3,2,10,1,9,4,1,0,2,5,1,9,
  4,1,0,2,6,1,9,4,1,0,2,6,1,4,9,7,3,8,5,0,9,7,14,0,7,3,1,7,3,1,0,2,6,1,7,3,1,0,2,6,
  1,7,3,1,0,2,5,1,7,3,1,4,9,10,14,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,0,2,5,2,14,0,7,
  3,0,9,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,0,2,5,15,1,14,7,9,4,1,3,1,14,9,7,3,1,4,
  2,15,0,11,6,1,14,9,7,3,8,5,10,2,10,1,4,1,3,7,14,15,1,4,9,14,15,11,6,0,8,5,1,4,1,3,7,14,15,1,
  4,1,3,7,14,15,1,4,9,14,15,11,6,1,4,9,7,3,8,5,1,4,1,3,7,14,15,2,15,1,14,9,7,3,8,5,10,2,10,1,
  4,9,14,15,12,6,1,4,1,3,7,14,15,0,8,5,1,4,1,3,7,14,15,1,4,9,14,15,12,6,1,4,1,3,7,14,15,1,4,9,
  7,3,8,5,1,4,1,3,7,14,15,1,14,9,7,3,8,5,15,15,1,9,4,1,0,2,5,0,9,4,1,9,4,1,0,2,6,1,9,4,
  1,0,2,6,1,9,4,1,0,2,5,0,9,7,15]
private theorem hc_17_183 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,8,2],[12,11,2],[9,3],[5,3],[7,4],[4],[6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,7,6,4,3],[10,9,8,7,5,4,3],[8,6,5,4],[7,6,4],[5,6],[5,6],[5],[5],[]] s_17_183 = some [] := by rfl
private lemma n_17_183 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,8,2],[12,11,2],[9,3],[5,3],[7,4],[4],[6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,7,6,4,3],[10,9,8,7,5,4,3],[8,6,5,4],[7,6,4],[5,6],[5,6],[5],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_183

private def s_17_184 : List Nat := [
  7,1,10,4,1,0,2,6,1,10,4,1,0,2,6,1,10,4,1,0,2,5,10,0,7,3,2,9,1,10,4,1,0,2,5,1,10,4,1,0,
  2,6,1,10,4,1,0,2,6,1,4,10,7,3,8,5,0,10,7,14,0,7,3,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,
  1,0,2,5,1,7,3,1,4,10,9,14,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,0,2,5,2,14,0,7,3,0,10,
  4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,0,2,5,15,1,14,7,10,4,1,3,1,14,10,7,3,1,4,2,15,0,
  11,6,1,14,10,7,3,8,5,9,2,9,1,4,1,3,7,14,15,1,4,10,14,15,11,6,0,8,5,1,4,1,3,7,14,15,1,4,1,3,
  7,14,15,1,4,10,14,15,11,6,1,4,10,7,3,8,5,1,4,1,3,7,14,15,2,15,1,14,10,7,3,8,5,9,2,9,1,4,10,14,
  15,12,6,1,4,1,3,7,14,15,0,8,5,1,4,1,3,7,14,15,1,4,10,14,15,12,6,1,4,1,3,7,14,15,1,4,10,7,3,8,
  5,1,4,1,3,7,14,15,1,14,10,7,3,8,5,15,15,1,10,4,1,0,2,5,0,10,4,1,10,4,1,0,2,6,1,10,4,1,0,2,
  6,1,10,4,1,0,2,5,0,10,7,15]
private theorem hc_17_184 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,8,2],[12,11,2],[10,3],[5,3],[4],[7,4],[6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,7,6,4,3],[10,9,8,7,5,4,3],[9,8,6,5,4],[7,6,4],[7,5,6],[5,6],[5],[5],[]] s_17_184 = some [] := by rfl
private lemma n_17_184 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,8,2],[12,11,2],[10,3],[5,3],[4],[7,4],[6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,7,6,4,3],[10,9,8,7,5,4,3],[9,8,6,5,4],[7,6,4],[7,5,6],[5,6],[5],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_184

private def s_17_185 : List Nat := [
  7,0,11,6,2,8,1,5,13,7,3,1,4,1,5,13,7,3,1,4,0,3,7,1,3,7,13,5,2,6,0,3,7,12,1,6,11,7,3,1,
  4,1,6,11,7,3,1,4,1,6,2,0,1,3,7,1,6,2,0,1,3,7,1,6,2,0,1,3,8,12,14,1,8,5,2,0,1,4,1,8,
  5,2,0,1,4,1,8,3,1,0,2,6,0,8,5,1,8,3,7,11,6,12,1,8,3,7,11,6,12,12,2,11,1,6,12,8,3,1,4,1,
  6,12,8,3,1,4,1,6,2,0,1,3,8,1,7,3,1,0,2,5,1,6,2,0,1,3,7,12,1,6,11,7,3,1,4,1,6,11,7,3,
  1,4,0,8,5,1,6,2,0,1,3,7,0,6,11,15,1,11,6,2,0,1,4,1,11,6,2,0,1,4,2,13,1,15,11,7,3,1,4,1,
  15,11,7,3,1,4,1,5,2,0,1,3,7,1,15,11,7,3,8,12,0,11,7,1,11,6,2,5,8,12,1,6,11,7,3,1,4,1,6,11,
  7,3,1,4,1,6,2,0,1,3,7,1,6,11,7,3,8,5,1,6,2,0,1,3,7,12,8,2,9,1,8,5,2,0,1,4,1,8,3,1,
  0,2,6,0,8,5,1,8,5,2,6,11,7,1,4,1,0,2,6,12,1,4,1,0,2,6,12,2,10,1,8,5,2,0,1,4,1,8,3,1,
  0,2,6,0,8,5,1,8,5,2,6,11,7,1,4,1,0,2,6,12,1,4,1,0,2,6,12,0,3,7,1,3,7,11,6,2,5,0,3,7,
  1,3,1,0,2,6,12,1,3,1,0,2,6,12]
private theorem hc_17_185 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,8,2],[12,11,2],[11,3],[5,3],[4],[4],[7,6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,7,6,4,3],[10,9,8,7,5,4,3],[10,9,8,6,5,4],[7,6,4],[7,5,6],[7,5,6],[5],[5],[]] s_17_185 = some [] := by rfl
private lemma n_17_185 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,8,2],[12,11,2],[11,3],[5,3],[4],[4],[7,6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,7,6,4,3],[10,9,8,7,5,4,3],[10,9,8,6,5,4],[7,6,4],[7,5,6],[7,5,6],[5],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_185

private def s_17_186 : List Nat := [
  7,2,8,1,5,13,7,3,1,4,1,5,13,7,3,1,4,1,3,7,13,5,2,6,0,3,7,0,3,7,11,1,6,12,7,3,1,4,1,6,
  12,7,3,1,4,1,6,2,0,1,3,7,1,6,2,0,1,3,7,1,6,2,0,1,3,8,11,14,1,8,5,2,0,1,4,1,8,5,2,0,
  1,4,1,8,3,1,0,2,6,0,8,5,1,8,3,7,12,6,11,1,8,3,7,12,6,11,11,2,11,1,6,12,7,3,1,4,1,6,12,7,
  3,1,4,1,6,2,0,1,3,7,0,8,5,1,6,2,0,1,3,7,12,1,6,11,8,3,1,4,1,6,11,8,3,1,4,1,7,3,1,0,
  2,5,1,6,2,0,1,3,7,0,6,11,16,1,12,6,2,0,1,4,1,12,6,2,0,1,4,2,13,1,16,12,7,3,1,4,1,16,12,7,
  3,1,4,1,5,2,0,1,3,7,1,16,12,7,3,8,11,0,12,7,1,12,6,2,5,8,11,1,6,12,7,3,1,4,1,6,12,7,3,1,
  4,1,6,2,0,1,3,7,1,6,12,7,3,8,5,1,6,2,0,1,3,7,11,8,2,9,1,8,5,2,0,1,4,1,8,3,1,0,2,6,
  0,8,5,1,8,5,2,6,12,7,1,4,1,0,2,6,11,1,4,1,0,2,6,11,2,10,1,8,5,2,0,1,4,1,8,3,1,0,2,6,
  0,8,5,1,8,5,2,6,12,7,1,4,1,0,2,6,11,1,4,1,0,2,6,11,0,3,7,1,3,7,12,6,2,5,0,3,7,1,3,1,
  0,2,6,11,1,3,1,0,2,6,11]
private theorem hc_17_186 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,8,2],[12,11,2],[12,3],[5,3],[4],[4],[6],[7,6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,7,6,4,3],[10,9,8,7,5,4,3],[11,10,9,8,6,5,4],[7,6,4],[7,5,6],[7,5,6],[7,5],[5],[]] s_17_186 = some [] := by rfl
private lemma n_17_186 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,8,2],[12,11,2],[12,3],[5,3],[4],[4],[6],[7,6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,7,6,4,3],[10,9,8,7,5,4,3],[11,10,9,8,6,5,4],[7,6,4],[7,5,6],[7,5,6],[7,5],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_186

private def s_17_187 : List Nat := [
  7,8,1,5,13,7,3,1,4,1,5,13,7,3,1,4,1,3,7,13,5,2,6,1,3,7,13,5,2,6,0,3,7,0,3,7,15,1,8,5,
  2,0,1,4,1,8,5,2,0,1,4,1,8,3,1,0,2,6,1,8,3,1,0,2,6,0,8,5,2,15,13,2,10,1,4,1,0,2,5,13,
  1,4,9,13,5,2,6,1,4,9,13,5,2,6,1,4,9,13,5,8,15,1,4,1,3,7,14,15,2,9,1,4,1,0,2,5,13,1,4,10,
  13,5,2,6,1,4,10,13,5,2,6,1,4,10,13,5,8,15,1,4,1,3,7,14,15,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,
  5,2,0,1,3,7,1,5,8,3,7,14,15,15]
private theorem hc_17_187 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,8,2],[12,11,2],[13,3],[5,3],[4],[4],[6],[6],[7,5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,7,6,4,3],[10,9,8,7,5,4,3],[12,11,10,9,8,6,5,4],[7,6,4],[7,5,6],[7,5,6],[7,5],[7,5],[]] s_17_187 = some [] := by rfl
private lemma n_17_187 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,8,2],[12,11,2],[13,3],[5,3],[4],[4],[6],[6],[7,5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,7,6,4,3],[10,9,8,7,5,4,3],[12,11,10,9,8,6,5,4],[7,6,4],[7,5,6],[7,5,6],[7,5],[7,5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_187

private def s_17_188 : List Nat := [
  7,14,0,7,3,2,14,0,9,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,0,2,5,2,15,0,7,3,0,7,14,2,
  9,1,4,10,15,14,7,3,0,14,15,2,10,1,4,9,11,6,2,5,0,4,9,1,15,7,14,9,11,6,1,4,9,11,6,2,5,11,1,9,
  4,1,0,2,5,1,9,4,1,0,2,6,1,9,4,1,0,2,5,1,6,2,0,1,4,10,2,10,1,4,9,12,6,2,5,1,15,7,14,9,
  12,6,0,4,9,1,4,9,12,6,2,5,12,1,9,4,1,0,2,5,1,9,4,1,0,2,6,1,9,4,1,0,2,5,1,6,2,0,1,4,
  10,1,14,15,7,3,8,5,16,1,9,4,1,0,2,5,0,9,4,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,0,2,5,
  1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,0,2,5,16,1,15,14,9,4,1,3,0,15,14,1,15,14,7,3,1,4,2,
  16,0,11,6,1,15,14,7,3,8,5,2,16,1,15,14,7,3,8,5,1,15,14,7,3,8,5,15,0,7,3,0,7,14,2,15,1,7,3,1,
  0,2,6,1,7,3,1,0,2,6,1,7,3,1,0,2,5,0,7,14,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,0,2,
  5,0,7,14,2,14,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,0,2,5,2,15,0,7,3,2,9,1,4,10,14,15,7,
  3,0,15,14,2,10,1,4,9,11,6,2,5,0,4,9,1,14,7,15,9,11,6,1,4,9,11,6,2,5,11,1,9,4,1,0,2,5,1,9,
  4,1,0,2,6,1,9,4,1,0,2,5,1,6,2,0,1,4,10,2,10,1,4,9,12,6,2,5,1,14,7,15,9,12,6,0,4,9,1,4,
  9,12,6,2,5,12,1,9,4,1,0,2,5,1,9,4,1,0,2,6,1,9,4,1,0,2,5,1,6,2,0,1,4,10,1,15,14,7,3,8,
  5,16,1,9,4,1,0,2,5,0,9,4,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,0,2,5,0,7,14,1,7,3,1,
  0,2,6,1,7,3,1,0,2,6,1,7,3,1,0,2,5,16,1,15,14,10,4,1,3,1,15,14,7,3,1,4,0,15,14,2,16,0,11,6,
  1,15,14,7,3,8,5,2,16,1,15,14,7,3,8,5,1,15,14,7,3,8,5,15,0,7,3,2,15,0,7,14,1,7,3,1,0,2,6,1,
  7,3,1,0,2,6,1,7,3,1,0,2,5,0,7,14,0,7,14,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,0,2,5,
  0,7,14,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,0,2,5,2,14,15,0,7,3,2,16,1,14,15,9,4,1,3,0,
  14,15,1,14,15,7,3,1,4,2,16,0,11,6,1,14,15,7,3,8,5,2,16,1,14,15,7,3,8,5,1,14,15,7,3,8,5,2,16,1,
  14,15,10,4,1,3,1,14,15,7,3,1,4,0,14,15,2,16,0,11,6,1,14,15,7,3,8,5,2,16,1,14,15,7,3,8,5,1,14,15,
  7,3,8,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,0,2,5,0,7,14,14]
private theorem hc_17_188 : checkStream 17 300 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,8,2],[12,11,2],[14,3],[5,3],[4],[4],[6],[6],[5],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,7,6,4,3],[10,9,8,7,5,4,3],[13,12,11,10,9,8,6,5,4],[7,6,4],[7,5,6],[7,5,6],[7,5],[7,5],[7],[]] s_17_188 = some [] := by rfl
private lemma n_17_188 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,8,2],[12,11,2],[14,3],[5,3],[4],[4],[6],[6],[5],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,7,6,4,3],[10,9,8,7,5,4,3],[13,12,11,10,9,8,6,5,4],[7,6,4],[7,5,6],[7,5,6],[7,5],[7,5],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_188

private lemma n_17_189 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[13,8,2],[12,11,2],[3],[5,3],[4],[4],[6],[6],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[12,11,10,9,7,6,4,3],[10,9,8,7,5,4,3],[6,5,4],[6,4],[5,6],[5,6],[5],[5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [8,9,10,11,12,13]) rfl (
    StepProof.sub (fun hs' => n_17_182 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_183 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_184 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_185 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_186 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_187 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_188 hcard hdegr hdeg3 hno hs')
    )    )    )    )    )    ))

private lemma n_17_190 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[8,2],[12,11,2],[3],[5,3],[4],[4],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[7,6,4,3],[10,9,8,7,5,4,3],[6,5,4],[6,4],[6],[6],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [9,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_17_180 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_181 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 2 6 rfl (
    StepProof.c4 2 6 rfl (
    StepProof.nil (fun _ _ hs' => n_17_189 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private lemma n_17_191 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[8,2],[11,2],[3],[5,3],[4],[4],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[7,6,4,3],[10,9,8,7,5,4,3],[6,5,4],[6,4],[6],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_190 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_192 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[8,2],[2],[3],[5,3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[7,6,4,3],[5,4,3],[5,4],[4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [7,8,9,10]) rfl (
    StepProof.sub (fun hs' => n_17_179 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 2 5 rfl (
    StepProof.c8 2 5 8 3 1 4 rfl (
    StepProof.c8 2 5 8 3 1 4 rfl (
    StepProof.nil (fun _ _ hs' => n_17_191 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private def s_17_193 : List Nat := [
  6,0,2,5,7,2,7,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,5,1,8,3,1,0,2,6,8,1,7,3,1,
  0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,3,7,13,1,7,3,1,0,2,5,1,7,3,1,0,
  2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,8,13,14,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,
  2,5,1,8,3,1,0,2,6,2,14,0,15,13,2,14,2,7,0,9,4,0,9,5,1,9,4,1,0,2,6,13,0,7,3,1,7,3,1,0,
  2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,13,8,1,3,7,9,5,2,6,2,8,1,3,7,9,4,10,6,1,3,1,4,9,7,
  13,1,3,1,4,9,7,13,16,1,8,3,1,0,2,6,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,11,5,9,7,13,1,8,11,
  5,9,7,13,1,3,7,9,4,10,6,1,3,1,4,9,7,13,1,3,1,4,9,7,13,8,2,7,1,10,4,1,0,2,5,0,10,6,13,0,
  7,3,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,13,8,1,3,7,10,6,2,5,1,3,7,10,4,9,5,2,
  8,1,3,1,4,10,7,13,1,3,1,4,10,7,13,16,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,12,
  6,10,7,13,1,8,12,6,10,7,13,1,3,1,4,10,7,13,1,3,1,4,10,7,13,8,2,7,1,11,5,9,4,10,6,11,0,7,3,1,
  7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,5,2,0,1,3,7,13,0,7,3,1,7,3,1,0,2,5,1,7,
  3,1,0,2,6,1,7,3,1,0,2,6,0,7,11,13,10,1,4,9,5,11,7,3,1,4,1,3,7,11,5,2,12,1,6,2,5,11,7,3,
  0,10,4,1,6,10,4,9,5,11,1,6,2,5,11,7,13,1,6,2,5,11,7,13,1,4,1,0,2,5,11,1,4,9,5,11,7,13,1,4,
  9,5,11,7,13,2,7,12,0,7,3,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,6,2,0,1,3,7,13,
  0,7,3,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,5,0,7,12,13,9,1,4,10,6,12,7,3,1,4,1,3,
  7,12,6,2,11,1,5,2,6,12,7,3,0,9,4,1,5,9,4,10,6,12,1,5,2,6,12,7,13,1,5,2,6,12,7,13,1,4,1,0,
  2,6,12,1,4,10,6,12,7,13,1,4,10,6,12,7,13,7,13,0,7,3,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,
  0,2,5,1,7,3,1,0,2,6,2,13,14,0,7,3,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,
  1,0,2,6,0,7,13,15,2,15,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,5,1,8,3,1,0,2,6,0,13,
  14,1,13,14,7,3,1,4,1,13,14,7,3,1,4,2,15,1,11,5,9,4,10,6,0,13,14,2,15,0,13,14,0,13,14,13,14,0,7,3,
  1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,13,0,7,13]
private theorem hc_17_193 : checkStream 17 300 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[10,2],[3],[3],[5,4],[6,4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[9,8,7,5,4,3],[6,5,4],[6,5,4],[6],[5],[]] s_17_193 = some [] := by rfl
private lemma n_17_193 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[10,2],[3],[3],[5,4],[6,4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[9,8,7,5,4,3],[6,5,4],[6,5,4],[6],[5],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_193

private def s_17_194 : List Nat := [
  7,1,8,3,1,0,2,5,2,8,1,7,3,1,0,2,5,0,3,7,1,3,7,10,4,9,5,1,7,3,1,0,2,6,1,7,3,1,0,2,
  6,10,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,8,14,1,8,3,1,0,2,
  5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,1,8,7,3,1,4,10,14,1,8,3,1,0,2,5,1,8,3,
  1,0,2,6,1,8,3,1,0,2,6,8,1,7,3,1,0,2,5,2,10,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,
  2,6,1,8,3,1,0,2,6,0,8,7,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,
  6,1,7,8,3,1,4,10,14,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,3,7,14,1,7,3,1,0,2,
  5,2,14,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,8,15,1,8,3,1,0,2,5,2,15,1,8,3,
  1,0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,0,10,14,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,
  2,6,1,8,3,1,4,10,14,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,8,14]
private theorem hc_17_194 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[13,12,2],[8,3],[7,3],[5,4],[4],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[11,10,9,8,7,5,4,3],[6,5,4],[6,5,4],[6],[6,5],[6],[],[]] s_17_194 = some [] := by rfl
private lemma n_17_194 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[13,12,2],[8,3],[7,3],[5,4],[4],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[11,10,9,8,7,5,4,3],[6,5,4],[6,5,4],[6],[6,5],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_194

private def s_17_195 : List Nat := [
  7,0,9,4,0,9,5,1,9,4,1,0,2,6,1,9,4,1,0,2,6,14,0,7,3,2,10,1,14,7,9,4,1,3,1,4,1,3,7,9,
  5,1,14,7,9,5,2,6,1,14,7,9,5,2,6,14,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,15,1,
  14,7,9,4,1,3,1,10,4,1,0,2,5,1,10,4,1,0,2,6,1,10,4,1,0,2,6,8,2,8,1,3,7,9,5,2,6,1,3,7,
  9,5,2,6,1,3,1,4,10,14,15,1,3,7,9,5,2,6,1,3,7,9,5,2,6,1,3,1,4,10,14,15,15,2,8,1,15,10,14,7,
  9,5,1,3,7,9,5,2,6,1,3,7,9,5,2,6,1,3,1,4,9,7,14,1,10,4,1,0,2,5,1,10,4,1,0,2,6,1,10,4,
  1,0,2,6,0,10,14,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,14,8,2,8,1,10,4,1,0,2,5,1,
  3,7,9,5,2,6,1,3,7,9,5,2,6,1,3,1,4,9,7,14,1,3,1,4,9,7,14,2,8,1,3,7,9,5,2,6,1,3,7,9,
  5,2,6,1,3,1,4,9,7,14,1,3,1,4,9,7,14,1,3,7,9,5,2,6,1,3,7,9,5,2,6,1,3,1,4,9,7,14,1,3,
  1,4,9,7,14]
private theorem hc_17_195 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[13,12,2],[9,3],[3],[7,5,4],[4],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[11,10,9,8,7,5,4,3],[8,6,5,4],[7,6,5,4],[6],[6,5],[6],[],[]] s_17_195 = some [] := by rfl
private lemma n_17_195 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[13,12,2],[9,3],[3],[7,5,4],[4],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[11,10,9,8,7,5,4,3],[8,6,5,4],[7,6,5,4],[6],[6,5],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_195

private def s_17_196 : List Nat := [
  7,1,10,4,1,0,2,5,1,10,4,1,0,2,6,1,10,4,1,0,2,6,10,0,7,3,1,7,3,1,0,2,5,1,7,3,1,0,2,5,
  1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,14,0,7,3,0,10,4,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,
  0,2,6,15,1,14,7,10,4,1,3,1,14,10,7,3,1,4,1,14,7,10,4,9,5,2,15,0,12,6,8,2,8,0,9,5,1,3,1,4,
  10,14,15,1,3,7,14,15,12,6,1,3,1,4,10,14,15,1,3,7,10,4,9,5,1,3,1,4,10,14,15,1,3,7,14,15,12,6,1,3,
  1,4,10,14,15,2,15,8,2,8,0,9,5,1,3,7,14,15,13,6,1,3,1,4,10,14,15,1,3,1,4,10,14,15,1,3,7,10,4,9,
  5,1,3,7,14,15,13,6,1,3,1,4,10,14,15,1,3,1,4,10,14,15,15,14,0,7,3,1,7,3,1,0,2,5,1,7,3,1,0,2,
  5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,10,14]
private theorem hc_17_196 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[13,12,2],[10,3],[3],[5,4],[7,4],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[11,10,9,8,7,5,4,3],[9,8,6,5,4],[7,6,5,4],[7,6],[6,5],[6],[],[]] s_17_196 = some [] := by rfl
private lemma n_17_196 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[13,12,2],[10,3],[3],[5,4],[7,4],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[11,10,9,8,7,5,4,3],[9,8,6,5,4],[7,6,5,4],[7,6],[6,5],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_196

private def s_17_197 : List Nat := [
  8,2,7,1,3,8,9,5,2,6,1,3,8,9,5,2,6,8,0,9,4,0,3,7,1,3,7,11,5,2,6,1,3,7,11,5,2,6,0,3,
  7,11,1,5,9,8,3,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,5,2,0,1,3,7,1,5,2,0,1,3,8,14,2,10,
  1,14,7,11,5,2,6,1,14,7,11,5,2,6,1,14,7,11,5,9,8,1,4,1,0,2,5,11,1,7,3,1,0,2,6,1,7,3,1,0,
  2,6,1,7,3,1,4,9,8,0,7,11,1,3,7,11,5,9,4,0,3,7,1,3,7,11,5,2,6,1,3,7,11,5,2,6,8,11,1,7,
  3,1,0,2,5,2,9,0,5,11,1,4,10,11,5,2,6,1,4,10,11,5,2,6,1,4,10,11,7,3,8,1,4,10,11,7,3,8,16,1,
  9,5,2,0,1,3,0,9,4,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,5,11,7,3,8,1,9,5,11,7,3,8,1,7,3,
  1,0,2,6,1,7,3,1,0,2,6,1,5,2,0,1,3,8,1,5,2,0,1,3,8,7,2,9,1,5,11,7,3,1,4,1,5,2,0,1,
  3,7,1,4,1,3,7,12,6,1,5,2,0,1,3,8,1,5,2,0,1,3,8,0,5,11,2,9,1,5,11,7,3,1,4,1,4,1,3,7,
  13,6,1,5,2,0,1,3,7,1,5,2,0,1,3,8,1,5,2,0,1,3,8,0,5,11,0,3,8,0,3,8,1,3,1,0,2,5,11]
private theorem hc_17_197 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[13,12,2],[11,3],[3],[5,4],[4],[7,5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[11,10,9,8,7,5,4,3],[10,9,8,6,5,4],[7,6,5,4],[7,6],[7,6,5],[6],[],[]] s_17_197 = some [] := by rfl
private lemma n_17_197 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[13,12,2],[11,3],[3],[5,4],[4],[7,5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[11,10,9,8,7,5,4,3],[10,9,8,6,5,4],[7,6,5,4],[7,6],[7,6,5],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_197

private def s_17_198 : List Nat := [
  7,0,12,6,12,0,7,3,1,7,3,1,0,2,5,2,8,1,3,7,12,6,2,5,1,3,1,0,2,6,12,1,3,7,12,6,2,5,1,3,
  1,4,10,12,6,0,3,7,8,9,1,4,1,0,2,6,12,1,4,10,12,6,2,5,1,4,1,3,7,12,6,1,5,2,0,1,3,7,1,4,
  10,12,7,3,8,1,4,10,12,7,3,8,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,6,2,0,1,3,7,14,0,7,3,1,7,3,
  1,0,2,5,2,14,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,12,9,1,5,2,6,12,7,3,1,5,2,6,12,7,14,2,11,
  1,5,2,6,12,7,3,0,9,4,1,9,4,1,0,2,6,1,9,4,1,3,7,12,1,5,2,6,12,7,14,1,4,1,3,7,12,6,1,4,
  1,0,2,6,12,1,5,2,6,12,7,14,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,12,14]
private theorem hc_17_198 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[13,12,2],[12,3],[3],[5,4],[4],[5],[7,6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[11,10,9,8,7,5,4,3],[11,10,9,8,6,5,4],[7,6,5,4],[7,6],[7,6,5],[7,6],[],[]] s_17_198 = some [] := by rfl
private lemma n_17_198 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[13,12,2],[12,3],[3],[5,4],[4],[5],[7,6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[11,10,9,8,7,5,4,3],[11,10,9,8,6,5,4],[7,6,5,4],[7,6],[7,6,5],[7,6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_198

private def s_17_199 : List Nat := [
  7,13,0,7,3,1,7,3,1,0,2,5,2,8,1,3,7,13,6,2,5,1,3,1,0,2,6,13,1,3,7,13,6,2,5,1,3,1,4,10,
  13,6,0,3,7,8,9,1,4,1,0,2,6,13,1,4,10,13,6,2,5,1,4,1,3,7,13,6,1,5,2,0,1,3,7,1,4,10,13,7,
  3,8,1,4,10,13,7,3,8,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,6,2,0,1,3,7,14,0,7,3,1,7,3,1,0,2,
  5,2,14,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,13,9,1,5,2,6,13,7,3,1,5,2,6,13,7,14,2,11,1,5,2,
  6,13,7,3,0,9,4,1,9,4,1,0,2,6,1,9,4,1,3,7,13,1,5,2,6,13,7,14,1,4,1,3,7,13,6,1,4,1,0,2,
  6,13,1,5,2,6,13,7,14,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,13,14]
private theorem hc_17_199 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[13,12,2],[13,3],[3],[5,4],[4],[5],[6],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[11,10,9,8,7,5,4,3],[12,11,10,9,8,6,5,4],[7,6,5,4],[7,6],[7,6,5],[7,6],[7],[]] s_17_199 = some [] := by rfl
private lemma n_17_199 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[13,12,2],[13,3],[3],[5,4],[4],[5],[6],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[11,10,9,8,7,5,4,3],[12,11,10,9,8,6,5,4],[7,6,5,4],[7,6],[7,6,5],[7,6],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_199

private def s_17_200 : List Nat := [
  7,14,0,7,3,1,7,3,1,0,2,5,2,14,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,15,0,7,3,
  1,7,3,1,0,2,5,0,7,14,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,16,1,15,14,10,4,1,3,1,
  15,14,7,3,1,4,0,15,14,1,15,14,10,4,9,5,2,16,0,12,6,2,16,15,0,7,3,1,7,3,1,0,2,5,0,7,14,1,7,3,
  1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,14,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,
  2,6,2,14,15,0,7,3,1,7,3,1,0,2,5,2,16,1,14,15,10,4,1,3,1,14,15,7,3,1,4,0,14,15,1,14,15,10,4,9,
  5,2,16,0,12,6,2,16,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,14,14]
private theorem hc_17_200 : checkStream 17 300 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[13,12,2],[14,3],[3],[5,4],[4],[5],[6],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[11,10,9,8,7,5,4,3],[13,12,11,10,9,8,6,5,4],[7,6,5,4],[7,6],[7,6,5],[7,6],[7],[7],[]] s_17_200 = some [] := by rfl
private lemma n_17_200 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[13,12,2],[14,3],[3],[5,4],[4],[5],[6],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[11,10,9,8,7,5,4,3],[13,12,11,10,9,8,6,5,4],[7,6,5,4],[7,6],[7,6,5],[7,6],[7],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_200

private lemma n_17_201 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[13,12,2],[3],[3],[5,4],[4],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[11,10,9,8,7,5,4,3],[6,5,4],[6,5,4],[6],[6,5],[6],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [8,9,10,11,12,13]) rfl (
    StepProof.sub (fun hs' => n_17_194 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_195 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_196 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_197 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_198 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_199 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_200 hcard hdegr hdeg3 hno hs')
    )    )    )    )    )    ))

private lemma n_17_202 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[12,2],[3],[3],[5,4],[4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[11,10,9,8,7,5,4,3],[6,5,4],[6,5,4],[6],[6,5],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_201 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_203 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,9,2],[2],[3],[3],[5,4],[4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,8,7,6,4,3],[5,4,3],[5,4],[5,4],[],[5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [7,8,9,10,11]) rfl (
    StepProof.c8 2 5 9 4 1 3 rfl (
    StepProof.c8 2 5 9 4 1 3 rfl (
    StepProof.c4 2 5 rfl (
    StepProof.sub (fun hs' => n_17_193 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 2 5 rfl (
    StepProof.nil (fun _ _ hs' => n_17_202 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_17_204 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[9,2],[2],[3],[3],[5,4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[8,7,6,4,3],[5,4,3],[5,4],[5,4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [10]) rfl (
    StepProof.c4 9 4 rfl (
    StepProof.nil (fun _ _ hs' => n_17_203 hcard hdegr hdeg3 hno hs')
    ))

private def s_17_205 : List Nat := [
  6,0,2,5,0,2,5,7,2,7,1,8,3,1,0,2,6,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,8,1,
  7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,3,7,13,1,7,3,1,0,2,6,1,7,
  3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,8,13,14,1,8,3,1,0,2,6,1,8,3,1,0,2,5,1,8,
  3,1,0,2,5,1,8,3,1,0,2,6,2,14,0,15,13,2,14,2,7,0,9,4,1,9,4,1,0,2,5,0,9,6,13,0,7,3,1,7,
  3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,13,8,1,3,7,9,6,2,5,1,3,7,9,4,10,5,2,8,1,3,1,
  4,9,7,13,1,3,1,4,9,7,13,16,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,12,6,9,7,13,
  1,8,12,6,9,7,13,1,3,1,4,9,7,13,1,3,1,4,9,7,13,8,2,7,0,10,5,1,10,4,1,0,2,6,13,0,7,3,1,7,
  3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,13,8,1,3,7,10,5,2,6,2,8,1,3,7,10,4,9,6,1,3,1,
  4,10,7,13,1,3,1,4,10,7,13,16,1,8,3,1,0,2,6,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,11,5,10,7,13,
  1,8,11,5,10,7,13,1,3,7,10,4,9,6,1,3,1,4,10,7,13,1,3,1,4,10,7,13,8,2,7,1,11,5,10,4,9,6,11,0,
  7,3,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,5,2,0,1,3,7,13,0,7,3,1,7,3,1,0,2,
  6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,11,13,9,1,4,10,5,11,7,3,1,4,1,3,7,11,5,2,12,1,6,2,5,
  11,7,3,0,9,4,1,6,9,4,10,5,11,1,6,2,5,11,7,13,1,6,2,5,11,7,13,1,4,1,0,2,5,11,1,4,10,5,11,7,
  13,1,4,10,5,11,7,13,2,7,12,0,7,3,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,6,2,0,1,
  3,7,13,0,7,3,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,0,7,12,13,10,1,4,9,6,12,7,3,1,
  4,1,3,7,12,6,2,11,1,5,2,6,12,7,3,0,10,4,1,5,10,4,9,6,12,1,5,2,6,12,7,13,1,5,2,6,12,7,13,1,
  4,1,0,2,6,12,1,4,9,6,12,7,13,1,4,9,6,12,7,13,7,13,0,7,3,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,
  7,3,1,0,2,5,1,7,3,1,0,2,6,2,13,14,0,7,3,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,
  1,7,3,1,0,2,6,0,7,13,15,2,15,1,8,3,1,0,2,6,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,
  6,0,13,14,1,13,14,7,3,1,4,1,13,14,7,3,1,4,2,15,1,11,5,10,4,9,6,0,13,14,2,15,0,13,14,0,13,14,13,14,
  0,7,3,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,13,0,7,13]
private theorem hc_17_205 : checkStream 17 300 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[9,2],[3],[3],[6,4],[5,4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[8,7,5,4,3],[6,5,4],[6,5,4],[5],[],[]] s_17_205 = some [] := by rfl
private lemma n_17_205 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[9,2],[3],[3],[6,4],[5,4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[8,7,5,4,3],[6,5,4],[6,5,4],[5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_205

private def s_17_206 : List Nat := [
  7,2,8,0,3,7,1,7,3,1,0,2,5,1,3,7,9,4,10,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,9,1,7,3,1,0,
  2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,8,14,1,8,3,1,0,2,5,1,8,3,1,0,2,
  5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,1,8,7,3,1,4,9,14,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,
  1,0,2,6,1,8,3,1,0,2,6,8,2,9,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,
  2,6,0,8,7,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,8,3,1,4,
  9,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,3,7,14,2,14,0,9,4,1,
  7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,8,15,2,15,0,9,4,1,8,3,1,0,2,5,1,8,3,1,
  0,2,6,1,8,3,1,0,2,6,0,9,14,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,
  6,1,8,3,1,4,9,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,8,14]
private theorem hc_17_206 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[13,12,2],[8,3],[7,3],[4],[5,4],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[11,10,9,8,7,5,4,3],[6,5,4],[6,5,4],[6,5],[6],[6],[],[]] s_17_206 = some [] := by rfl
private lemma n_17_206 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[13,12,2],[8,3],[7,3],[4],[5,4],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[11,10,9,8,7,5,4,3],[6,5,4],[6,5,4],[6,5],[6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_206

private def s_17_207 : List Nat := [
  7,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,6,1,9,4,1,0,2,6,9,0,7,3,1,7,3,1,0,2,5,1,7,3,1,
  0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,14,0,7,3,0,9,4,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,
  7,3,1,0,2,6,15,1,14,7,9,4,1,3,1,14,9,7,3,1,4,1,14,7,9,4,10,5,2,15,0,12,6,8,2,8,0,10,5,1,
  3,1,4,9,14,15,1,3,7,14,15,12,6,1,3,1,4,9,14,15,1,3,7,9,4,10,5,1,3,1,4,9,14,15,1,3,7,14,15,12,
  6,1,3,1,4,9,14,15,2,15,8,2,8,0,10,5,1,3,7,14,15,13,6,1,3,1,4,9,14,15,1,3,1,4,9,14,15,1,3,7,
  9,4,10,5,1,3,7,14,15,13,6,1,3,1,4,9,14,15,1,3,1,4,9,14,15,15,14,0,7,3,1,7,3,1,0,2,5,1,7,3,
  1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,9,14]
private theorem hc_17_207 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[13,12,2],[9,3],[3],[7,4],[5,4],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[11,10,9,8,7,5,4,3],[8,6,5,4],[7,6,5,4],[6,5],[6],[6],[],[]] s_17_207 = some [] := by rfl
private lemma n_17_207 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[13,12,2],[9,3],[3],[7,4],[5,4],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[11,10,9,8,7,5,4,3],[8,6,5,4],[7,6,5,4],[6,5],[6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_207

private def s_17_208 : List Nat := [
  7,0,10,5,1,10,4,1,0,2,6,1,10,4,1,0,2,6,14,0,7,3,2,9,1,14,7,10,4,1,3,1,4,1,3,7,10,5,1,14,
  7,10,5,2,6,1,14,7,10,5,2,6,14,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,15,1,14,7,10,
  4,1,3,1,9,4,1,0,2,5,1,9,4,1,0,2,6,1,9,4,1,0,2,6,8,2,8,1,3,7,10,5,2,6,1,3,7,10,5,2,
  6,1,3,1,4,9,14,15,1,3,7,10,5,2,6,1,3,7,10,5,2,6,1,3,1,4,9,14,15,15,2,8,1,15,9,14,7,10,5,1,
  3,7,10,5,2,6,1,3,7,10,5,2,6,1,3,1,4,10,7,14,1,9,4,1,0,2,5,1,9,4,1,0,2,6,1,9,4,1,0,2,
  6,0,9,14,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,14,8,2,8,1,9,4,1,0,2,5,1,3,7,10,
  5,2,6,1,3,7,10,5,2,6,1,3,1,4,10,7,14,1,3,1,4,10,7,14,2,8,1,3,7,10,5,2,6,1,3,7,10,5,2,6,
  1,3,1,4,10,7,14,1,3,1,4,10,7,14,1,3,7,10,5,2,6,1,3,7,10,5,2,6,1,3,1,4,10,7,14,1,3,1,4,10,
  7,14]
private theorem hc_17_208 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[13,12,2],[10,3],[3],[4],[7,5,4],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[11,10,9,8,7,5,4,3],[9,8,6,5,4],[7,6,5,4],[7,6,5],[6],[6],[],[]] s_17_208 = some [] := by rfl
private lemma n_17_208 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[13,12,2],[10,3],[3],[4],[7,5,4],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[11,10,9,8,7,5,4,3],[9,8,6,5,4],[7,6,5,4],[7,6,5],[6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_208

private def s_17_209 : List Nat := [
  8,1,3,7,11,5,10,4,2,7,1,3,8,10,5,2,6,1,3,8,10,5,2,6,8,0,3,7,1,3,7,11,5,2,6,1,3,7,11,5,
  2,6,0,3,7,11,1,5,10,8,3,1,4,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,5,2,0,1,3,7,1,5,2,0,1,3,
  8,14,2,9,1,14,7,11,5,2,6,1,14,7,11,5,2,6,1,14,7,11,5,10,8,1,4,1,0,2,5,11,1,7,3,1,0,2,6,1,
  7,3,1,0,2,6,1,7,3,1,4,10,8,0,7,11,0,3,7,1,3,7,11,5,2,6,1,3,7,11,5,2,6,8,11,2,10,0,5,11,
  1,4,9,11,5,2,6,1,4,9,11,5,2,6,1,4,9,11,7,3,8,1,4,9,11,7,3,8,16,1,10,5,2,0,1,3,0,10,4,1,
  10,4,1,0,2,6,1,10,4,1,0,2,6,1,10,5,11,7,3,8,1,10,5,11,7,3,8,1,7,3,1,0,2,5,1,7,3,1,0,2,
  6,1,7,3,1,0,2,6,1,5,2,0,1,3,8,1,5,2,0,1,3,8,7,2,10,1,5,11,7,3,1,4,1,5,2,0,1,3,7,1,
  4,1,3,7,12,6,1,5,2,0,1,3,8,1,5,2,0,1,3,8,0,5,11,2,10,1,5,11,7,3,1,4,1,4,1,3,7,13,6,1,
  5,2,0,1,3,7,1,5,2,0,1,3,8,1,5,2,0,1,3,8,0,5,11,0,3,8,0,3,8,1,3,1,0,2,5,11]
private theorem hc_17_209 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[13,12,2],[11,3],[3],[4],[5,4],[7,5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[11,10,9,8,7,5,4,3],[10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,6],[6],[],[]] s_17_209 = some [] := by rfl
private lemma n_17_209 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[13,12,2],[11,3],[3],[4],[5,4],[7,5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[11,10,9,8,7,5,4,3],[10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_209

private def s_17_210 : List Nat := [
  7,0,12,6,12,0,7,3,2,8,1,3,1,0,2,6,12,1,3,7,12,6,2,5,1,3,7,12,6,2,5,1,3,1,4,9,12,6,0,3,
  7,8,10,1,4,1,0,2,6,12,1,4,9,12,6,2,5,1,4,1,3,7,12,6,1,5,2,0,1,3,7,1,4,9,12,7,3,8,1,4,
  9,12,7,3,8,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,6,2,0,1,3,7,14,0,7,3,2,14,0,
  9,4,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,12,10,1,5,2,6,12,7,3,1,5,2,6,12,7,14,2,11,1,5,2,6,
  12,7,3,0,10,4,1,10,4,1,0,2,6,1,10,4,1,3,7,12,1,5,2,6,12,7,14,1,4,1,3,7,12,6,1,4,1,0,2,6,
  12,1,5,2,6,12,7,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,12,14]
private theorem hc_17_210 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[13,12,2],[12,3],[3],[4],[5,4],[5],[7,6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[11,10,9,8,7,5,4,3],[11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,6],[7,6],[],[]] s_17_210 = some [] := by rfl
private lemma n_17_210 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[13,12,2],[12,3],[3],[4],[5,4],[5],[7,6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[11,10,9,8,7,5,4,3],[11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,6],[7,6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_210

private def s_17_211 : List Nat := [
  7,13,0,7,3,2,8,1,3,1,0,2,6,13,1,3,7,13,6,2,5,1,3,7,13,6,2,5,1,3,1,4,9,13,6,0,3,7,8,10,
  1,4,1,0,2,6,13,1,4,9,13,6,2,5,1,4,1,3,7,13,6,1,5,2,0,1,3,7,1,4,9,13,7,3,8,1,4,9,13,7,
  3,8,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,6,2,0,1,3,7,14,0,7,3,2,14,0,9,4,1,
  7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,13,10,1,5,2,6,13,7,3,1,5,2,6,13,7,14,2,11,1,5,2,6,13,7,3,
  0,10,4,1,10,4,1,0,2,6,1,10,4,1,3,7,13,1,5,2,6,13,7,14,1,4,1,3,7,13,6,1,4,1,0,2,6,13,1,5,
  2,6,13,7,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,13,14]
private theorem hc_17_211 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[13,12,2],[13,3],[3],[4],[5,4],[5],[6],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[11,10,9,8,7,5,4,3],[12,11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,6],[7,6],[7],[]] s_17_211 = some [] := by rfl
private lemma n_17_211 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[13,12,2],[13,3],[3],[4],[5,4],[5],[6],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[11,10,9,8,7,5,4,3],[12,11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,6],[7,6],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_211

private def s_17_212 : List Nat := [
  7,14,0,7,3,2,14,0,9,4,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,15,0,7,3,0,7,14,1,
  7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,16,1,15,14,9,4,1,3,0,15,14,1,15,
  14,7,3,1,4,1,15,14,9,4,10,5,2,16,0,12,6,2,16,15,0,7,3,0,7,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,
  1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,
  3,1,0,2,6,2,14,15,0,7,3,2,16,1,14,15,9,4,1,3,0,14,15,1,14,15,7,3,1,4,1,14,15,9,4,10,5,2,16,0,
  12,6,2,16,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,14,14]
private theorem hc_17_212 : checkStream 17 300 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[13,12,2],[14,3],[3],[4],[5,4],[5],[6],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[11,10,9,8,7,5,4,3],[13,12,11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,6],[7,6],[7],[7],[]] s_17_212 = some [] := by rfl
private lemma n_17_212 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[13,12,2],[14,3],[3],[4],[5,4],[5],[6],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[11,10,9,8,7,5,4,3],[13,12,11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,6],[7,6],[7],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_212

private lemma n_17_213 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[13,12,2],[3],[3],[4],[5,4],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[11,10,9,8,7,5,4,3],[6,5,4],[6,5,4],[6,5],[6],[6],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [8,9,10,11,12,13]) rfl (
    StepProof.sub (fun hs' => n_17_206 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_207 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_208 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_209 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_210 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_211 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_212 hcard hdegr hdeg3 hno hs')
    )    )    )    )    )    ))

private lemma n_17_214 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[12,2],[3],[3],[4],[5,4],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[11,10,9,8,7,5,4,3],[6,5,4],[6,5,4],[6,5],[6],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_213 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_215 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,10,2],[2],[3],[3],[4],[5,4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[5,4,3],[5,4],[5,4],[5],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [7,8,9,10,11]) rfl (
    StepProof.c8 2 5 10 4 1 3 rfl (
    StepProof.c8 2 5 10 4 1 3 rfl (
    StepProof.sub (fun hs' => n_17_205 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 2 5 rfl (
    StepProof.c4 2 5 rfl (
    StepProof.nil (fun _ _ hs' => n_17_214 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_17_216 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[10,2],[2],[3],[3],[4],[5,4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[9,8,7,6,4,3],[5,4,3],[5,4],[5,4],[5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_215 hcard hdegr hdeg3 hno hs')
)

private def s_17_217 : List Nat := [
  8,0,7,6,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,13,1,8,3,1,0,2,6,1,8,3,7,6,9,4,
  1,8,3,1,0,2,5,1,8,3,1,0,2,5,13,14,1,13,8,7,3,1,4,1,13,8,7,3,1,4,1,13,8,7,6,2,5,1,13,8,
  7,6,2,5,2,14,15,1,13,8,7,3,1,4,1,13,8,7,3,1,4,1,13,8,7,6,2,5,1,13,8,7,6,2,5,0,13,14,14]
private theorem hc_17_217 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,7,2],[8,6,3],[7,3],[6,4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[8,5,4,3],[5,4],[6,5,4],[5],[5],[],[]] s_17_217 = some [] := by rfl
private lemma n_17_217 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,7,2],[8,6,3],[7,3],[6,4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[8,5,4,3],[5,4],[6,5,4],[5],[5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_217

private def s_17_218 : List Nat := [
  8,2,8,1,3,7,9,6,2,5,1,3,7,9,6,2,5,10,1,4,9,7,6,2,5,1,4,9,7,6,2,5,1,4,9,6,7,3,8,13,
  1,8,3,1,0,2,5,1,8,3,1,0,2,5,0,8,10,13,14,1,10,4,1,0,2,5,1,10,4,1,0,2,5,1,10,4,1,3,8,13,
  1,10,4,1,3,8,13,1,3,7,9,6,2,5,1,3,7,9,6,2,5,8,10,1,4,9,7,6,2,5,1,4,9,7,6,2,5,1,4,9,
  6,7,3,8,1,4,9,6,7,3,8,10,11,2,11,1,5,2,0,1,3,8,1,5,2,0,1,3,8,1,5,2,0,1,4,10,1,5,2,0,
  1,4,10,1,5,2,0,1,3,8,1,5,2,0,1,3,8,1,5,2,0,1,4,10,1,5,2,0,1,4,10]
private theorem hc_17_218 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,7,2],[9,6,3],[3],[7,6,4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[8,5,4,3],[8,5,4],[7,6,5,4],[5],[5],[],[]] s_17_218 = some [] := by rfl
private lemma n_17_218 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,7,2],[9,6,3],[3],[7,6,4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[8,5,4,3],[8,5,4],[7,6,5,4],[5],[5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_218

private def s_17_219 : List Nat := [
  9,1,6,7,10,4,1,3,0,6,7,1,4,10,7,6,2,5,1,4,10,7,6,2,5,10,0,7,3,1,7,3,1,0,2,5,1,7,3,1,
  0,2,5,0,4,9,13,1,9,6,2,0,1,3,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,3,7,10,13,8,2,8,0,
  11,5,1,3,7,6,9,4,10,1,3,7,10,4,9,13,1,3,7,10,4,9,13,2,8,1,3,7,6,9,4,10,1,3,7,10,4,9,13,1,
  3,7,10,4,9,13,1,3,7,6,9,4,10,1,3,7,10,4,9,13,1,3,7,10,4,9,13]
private theorem hc_17_219 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,7,2],[10,6,3],[3],[6,4],[7,4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[8,5,4,3],[9,8,5,4],[7,6,5,4],[7,5],[5],[],[]] s_17_219 = some [] := by rfl
private lemma n_17_219 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,7,2],[10,6,3],[3],[6,4],[7,4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[8,5,4,3],[9,8,5,4],[7,6,5,4],[7,5],[5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_219

private def s_17_220 : List Nat := [
  11,0,7,3,0,7,6,1,7,6,2,0,1,4,1,7,3,1,0,2,5,13,1,11,5,2,0,1,3,1,11,5,2,0,1,4,1,11,5,2,
  0,1,4,0,11,5,13,9,1,6,2,5,11,7,3,2,10,1,9,6,2,0,1,3,1,4,1,3,7,11,5,1,4,1,3,7,11,13,1,4,
  1,3,7,11,13,16,1,10,4,9,6,7,3,1,10,4,1,0,2,5,1,10,9,6,7,11,13,1,10,9,6,7,11,13,1,4,1,3,7,11,
  5,1,4,1,3,7,11,13,1,4,1,3,7,11,13,16,1,9,6,2,0,1,3,0,9,4,1,9,4,1,0,2,5,1,9,6,2,5,11,13,
  1,9,6,2,5,11,13]
private theorem hc_17_220 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,7,2],[11,6,3],[3],[6,4],[4],[7,5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[8,5,4,3],[10,9,8,5,4],[7,6,5,4],[7,5],[7,5],[],[]] s_17_220 = some [] := by rfl
private lemma n_17_220 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,7,2],[11,6,3],[3],[6,4],[4],[7,5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[8,5,4,3],[10,9,8,5,4],[7,6,5,4],[7,5],[7,5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_220

private def s_17_221 : List Nat := [
  12,0,7,3,0,7,6,1,7,6,2,0,1,4,1,7,3,1,0,2,5,13,1,12,5,2,0,1,3,1,12,5,2,0,1,4,1,12,5,2,
  0,1,4,0,12,5,13,9,1,6,2,5,12,7,3,2,10,1,9,6,2,0,1,3,1,4,1,3,7,12,5,1,4,1,3,7,12,13,1,4,
  1,3,7,12,13,16,1,10,4,9,6,7,3,1,10,4,1,0,2,5,1,10,9,6,7,12,13,1,10,9,6,7,12,13,1,4,1,3,7,12,
  5,1,4,1,3,7,12,13,1,4,1,3,7,12,13,16,1,9,6,2,0,1,3,0,9,4,1,9,4,1,0,2,5,1,9,6,2,5,12,13,
  1,9,6,2,5,12,13]
private theorem hc_17_221 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,7,2],[12,6,3],[3],[6,4],[4],[5],[7,5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[8,5,4,3],[11,10,9,8,5,4],[7,6,5,4],[7,5],[7,5],[7],[]] s_17_221 = some [] := by rfl
private lemma n_17_221 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,7,2],[12,6,3],[3],[6,4],[4],[5],[7,5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[8,5,4,3],[11,10,9,8,5,4],[7,6,5,4],[7,5],[7,5],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_221

private def s_17_222 : List Nat := [
  13,0,7,3,0,7,6,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,13,8,2,8,0,9,4,1,9,4,1,0,
  2,5,1,9,4,1,0,2,5,1,9,4,1,3,7,13,1,9,4,1,3,7,13,10,2,10,0,11,5,1,4,9,8,3,7,13,1,4,9,8,
  3,7,13,1,4,9,6,7,3,8,2,10,1,4,9,8,3,7,13,1,4,9,8,3,7,13,1,4,9,6,7,3,8,1,4,9,8,3,7,13,
  1,4,9,8,3,7,13,1,4,9,6,7,3,8,2,8,1,10,4,1,0,2,5,1,10,4,1,0,2,5,1,10,4,1,3,7,13,1,10,4,
  1,3,7,13,9,1,6,2,0,1,3,8,2,11,0,9,4,1,9,4,1,0,2,5,1,9,4,1,3,7,13,1,9,4,1,3,7,13,1,5,
  2,0,1,3,8,2,11,1,5,2,0,1,3,8,1,5,2,0,1,4,9,1,5,12,9,6,7,13,1,5,12,9,6,7,13,1,5,2,0,1,
  3,8,1,4,10,8,3,7,13,1,4,10,8,3,7,13,1,6,2,0,1,3,8,2,8,0,11,5,1,11,5,2,6,7,13,1,11,5,2,6,
  7,13,12,1,5,11,8,3,1,4,1,5,11,8,3,1,4,1,5,2,0,1,3,8,1,5,11,8,3,7,13,1,5,11,8,3,7,13,1,5,
  2,0,1,3,8,2,8,1,12,5,2,6,7,13,1,12,5,2,6,7,13,11,1,5,12,8,3,1,4,1,5,12,8,3,1,4,1,5,2,0,
  1,3,8,1,5,12,8,3,7,13,1,5,12,8,3,7,13,1,5,2,0,1,3,8,2,8,0,14,13,14,1,8,3,1,0,2,6,1,8,3,
  7,6,9,4,1,8,3,1,0,2,5,1,8,3,1,0,2,5,2,15,1,13,14,8,3,1,4,1,13,14,8,3,1,4,1,14,13,7,6,2,
  5,1,14,13,7,6,2,5,0,14,8,2,16,1,8,3,1,0,2,6,1,8,3,7,6,9,4,1,8,3,1,0,2,5,1,8,3,1,0,2,
  5,0,14,13,2,8,15,1,8,3,1,0,2,6,1,8,3,7,6,9,4,1,8,3,1,0,2,5,1,8,3,1,0,2,5,2,14,1,13,15,
  8,3,1,4,1,13,15,8,3,1,4,1,15,13,7,6,2,5,1,15,13,7,6,2,5,0,15,8,2,16,1,8,3,1,0,2,6,1,8,3,
  7,6,9,4,1,8,3,1,0,2,5,1,8,3,1,0,2,5,0,15,13,8]
private theorem hc_17_222 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,7,2],[13,6,3],[3],[6,4],[4],[5],[5],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[8,5,4,3],[12,11,10,9,8,5,4],[7,6,5,4],[7,5],[7,5],[7],[7],[]] s_17_222 = some [] := by rfl
private lemma n_17_222 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,7,2],[13,6,3],[3],[6,4],[4],[5],[5],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[8,5,4,3],[12,11,10,9,8,5,4],[7,6,5,4],[7,5],[7,5],[7],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_222

private lemma n_17_223 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,7,2],[6,3],[3],[6,4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[8,5,4,3],[5,4],[6,5,4],[5],[5],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [8,9,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_17_217 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_218 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_219 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_220 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_221 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_222 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private def s_17_224 : List Nat := [
  8,1,7,6,2,0,1,4,0,7,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,13,1,8,3,7,6,10,4,1,8,3,1,0,2,6,
  1,8,3,1,0,2,5,1,8,3,1,0,2,5,13,14,1,13,8,7,3,1,4,1,13,8,7,3,1,4,1,13,8,7,6,2,5,1,13,8,
  7,6,2,5,2,14,15,1,13,8,7,3,1,4,1,13,8,7,3,1,4,1,13,8,7,6,2,5,1,13,8,7,6,2,5,0,13,14,14]
private theorem hc_17_224 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,7,2],[8,6,3],[7,3],[4],[6,4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,8,5,4,3],[5,4],[6,5,4],[6,5],[5],[],[]] s_17_224 = some [] := by rfl
private lemma n_17_224 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,7,2],[8,6,3],[7,3],[4],[6,4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,8,5,4,3],[5,4],[6,5,4],[6,5],[5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_224

private def s_17_225 : List Nat := [
  9,0,7,3,0,7,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,10,1,6,7,9,4,1,3,1,4,9,7,6,2,5,1,4,9,7,
  6,2,5,0,4,9,13,1,9,4,10,6,7,3,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,7,3,1,4,10,13,11,2,11,1,
  8,3,1,0,2,5,1,5,2,0,1,4,10,1,5,2,6,7,9,13,1,5,2,6,7,9,13,2,11,1,5,2,0,1,4,10,1,5,2,6,
  7,9,13,1,5,2,6,7,9,13,1,5,2,0,1,4,10,1,5,2,6,7,9,13,1,5,2,6,7,9,13]
private theorem hc_17_225 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,7,2],[9,6,3],[3],[7,4],[6,4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,8,5,4,3],[8,5,4],[7,6,5,4],[6,5],[5],[],[]] s_17_225 = some [] := by rfl
private lemma n_17_225 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,7,2],[9,6,3],[3],[7,4],[6,4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,8,5,4,3],[8,5,4],[7,6,5,4],[6,5],[5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_225

private def s_17_226 : List Nat := [
  8,2,8,1,3,7,10,6,2,5,1,3,7,10,6,2,5,9,1,4,10,7,6,2,5,1,4,10,7,6,2,5,1,4,10,6,7,3,8,13,
  1,8,3,1,0,2,5,1,8,3,1,0,2,5,0,8,9,13,14,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,3,8,13,
  1,9,4,1,3,8,13,1,3,7,10,6,2,5,1,3,7,10,6,2,5,8,9,1,4,10,7,6,2,5,1,4,10,7,6,2,5,1,4,10,
  6,7,3,8,1,4,10,6,7,3,8,9,11,2,11,1,5,2,0,1,3,8,1,5,2,0,1,3,8,1,5,2,0,1,4,9,1,5,2,0,
  1,4,9,1,5,2,0,1,3,8,1,5,2,0,1,3,8,1,5,2,0,1,4,9,1,5,2,0,1,4,9]
private theorem hc_17_226 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,7,2],[10,6,3],[3],[4],[7,6,4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,8,5,4,3],[9,8,5,4],[7,6,5,4],[7,6,5],[5],[],[]] s_17_226 = some [] := by rfl
private lemma n_17_226 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,7,2],[10,6,3],[3],[4],[7,6,4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,8,5,4,3],[9,8,5,4],[7,6,5,4],[7,6,5],[5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_226

private def s_17_227 : List Nat := [
  11,0,7,3,1,7,6,2,0,1,4,0,7,6,1,7,3,1,0,2,5,13,1,11,5,2,0,1,3,1,11,5,2,0,1,4,1,11,5,2,
  0,1,4,0,11,5,13,10,1,6,2,5,11,7,3,2,9,1,10,6,2,0,1,3,1,4,1,3,7,11,5,1,4,1,3,7,11,13,1,4,
  1,3,7,11,13,16,1,9,4,10,6,7,3,1,9,4,1,0,2,5,1,9,10,6,7,11,13,1,9,10,6,7,11,13,1,4,1,3,7,11,
  5,1,4,1,3,7,11,13,1,4,1,3,7,11,13,16,1,10,6,2,0,1,3,0,10,4,1,10,4,1,0,2,5,1,10,6,2,5,11,13,
  1,10,6,2,5,11,13]
private theorem hc_17_227 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,7,2],[11,6,3],[3],[4],[6,4],[7,5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,8,5,4,3],[10,9,8,5,4],[7,6,5,4],[7,6,5],[7,5],[],[]] s_17_227 = some [] := by rfl
private lemma n_17_227 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,7,2],[11,6,3],[3],[4],[6,4],[7,5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,8,5,4,3],[10,9,8,5,4],[7,6,5,4],[7,6,5],[7,5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_227

private def s_17_228 : List Nat := [
  12,0,7,3,1,7,6,2,0,1,4,0,7,6,1,7,3,1,0,2,5,13,1,12,5,2,0,1,3,1,12,5,2,0,1,4,1,12,5,2,
  0,1,4,0,12,5,13,10,1,6,2,5,12,7,3,2,9,1,10,6,2,0,1,3,1,4,1,3,7,12,5,1,4,1,3,7,12,13,1,4,
  1,3,7,12,13,16,1,9,4,10,6,7,3,1,9,4,1,0,2,5,1,9,10,6,7,12,13,1,9,10,6,7,12,13,1,4,1,3,7,12,
  5,1,4,1,3,7,12,13,1,4,1,3,7,12,13,16,1,10,6,2,0,1,3,0,10,4,1,10,4,1,0,2,5,1,10,6,2,5,12,13,
  1,10,6,2,5,12,13]
private theorem hc_17_228 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,7,2],[12,6,3],[3],[4],[6,4],[5],[7,5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,8,5,4,3],[11,10,9,8,5,4],[7,6,5,4],[7,6,5],[7,5],[7],[]] s_17_228 = some [] := by rfl
private lemma n_17_228 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,7,2],[12,6,3],[3],[4],[6,4],[5],[7,5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,8,5,4,3],[11,10,9,8,5,4],[7,6,5,4],[7,6,5],[7,5],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_228

private def s_17_229 : List Nat := [
  13,0,7,3,1,7,6,2,0,1,4,0,7,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,13,8,2,8,0,9,4,1,9,4,1,0,
  2,5,1,9,4,1,0,2,5,1,9,4,1,3,7,13,1,9,4,1,3,7,13,9,1,8,3,1,0,2,6,1,8,3,1,0,2,5,1,8,
  3,1,0,2,5,2,14,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,3,7,13,0,9,8,2,15,0,9,4,1,
  9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,3,7,13,0,9,8,1,4,10,6,7,3,8,2,8,1,10,4,1,0,2,5,1,
  10,4,1,0,2,5,1,10,4,1,3,7,13,1,10,4,1,3,7,13,9,2,9,0,11,5,1,4,10,8,3,7,13,1,4,10,8,3,7,13,
  1,4,10,6,7,3,8,2,9,1,4,10,8,3,7,13,1,4,10,8,3,7,13,1,4,10,6,7,3,8,1,4,10,8,3,7,13,1,4,10,
  8,3,7,13,1,4,10,6,7,3,8,2,8,0,11,5,1,11,5,2,6,7,13,1,11,5,2,6,7,13,12,1,5,11,8,3,1,4,1,5,
  11,8,3,1,4,1,5,2,0,1,3,8,1,5,11,8,3,7,13,1,5,11,8,3,7,13,1,5,2,0,1,3,8,2,8,1,12,5,2,6,
  7,13,1,12,5,2,6,7,13,11,1,5,12,8,3,1,4,1,5,12,8,3,1,4,1,5,2,0,1,3,8,1,5,12,8,3,7,13,1,5,
  12,8,3,7,13,1,5,2,0,1,3,8,2,8,0,14,13,14,1,8,3,7,6,10,4,1,8,3,1,0,2,6,1,8,3,1,0,2,5,1,
  8,3,1,0,2,5,2,15,1,13,14,8,3,1,4,1,13,14,8,3,1,4,1,14,13,7,6,2,5,1,14,13,7,6,2,5,0,14,8,2,
  16,1,8,3,7,6,10,4,1,8,3,1,0,2,6,1,8,3,1,0,2,5,1,8,3,1,0,2,5,0,14,13,2,8,15,1,8,3,7,6,
  10,4,1,8,3,1,0,2,6,1,8,3,1,0,2,5,1,8,3,1,0,2,5,2,14,1,13,15,8,3,1,4,1,13,15,8,3,1,4,1,
  15,13,7,6,2,5,1,15,13,7,6,2,5,0,15,8,2,16,1,8,3,7,6,10,4,1,8,3,1,0,2,6,1,8,3,1,0,2,5,1,
  8,3,1,0,2,5,0,15,13,8]
private theorem hc_17_229 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,7,2],[13,6,3],[3],[4],[6,4],[5],[5],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,8,5,4,3],[12,11,10,9,8,5,4],[7,6,5,4],[7,6,5],[7,5],[7],[7],[]] s_17_229 = some [] := by rfl
private lemma n_17_229 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,7,2],[13,6,3],[3],[4],[6,4],[5],[5],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,8,5,4,3],[12,11,10,9,8,5,4],[7,6,5,4],[7,6,5],[7,5],[7],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_229

private lemma n_17_230 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,7,2],[6,3],[3],[4],[6,4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,8,5,4,3],[5,4],[6,5,4],[6,5],[5],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [8,9,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_17_224 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_225 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_226 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_227 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_228 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_229 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private def s_17_231 : List Nat := [
  8,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,0,7,6,13,1,6,7,8,3,1,4,
  1,6,7,8,3,1,4,2,13,0,11,5,1,6,2,0,1,3,8,11,1,13,6,2,0,1,4,1,13,6,2,0,1,4,2,12,1,11,5,2,
  0,1,4,1,11,5,2,0,1,4,1,5,2,0,1,3,8,0,11,13,16,1,12,5,2,0,1,4,1,12,5,2,0,1,4,1,12,5,2,6,
  7,8,1,12,11,5,2,6,13,1,5,2,0,1,3,8,2,15,1,11,5,2,0,1,4,1,11,5,2,0,1,4,0,11,5,1,11,5,2,6,
  7,8,12,2,9,1,12,5,2,0,1,4,1,12,5,2,6,7,8,1,12,5,2,6,13,15,2,10,1,12,5,2,0,1,4,1,12,5,2,6,
  7,8,1,12,5,2,6,13,15,1,5,2,0,1,3,8,1,5,2,6,13,11,15,16,1,11,5,2,0,1,4,1,11,5,2,0,1,4,0,11,
  5,1,11,5,2,6,7,8,0,11,13,2,13,1,6,2,0,1,3,8,12,1,13,6,2,0,1,4,1,13,6,2,0,1,4,2,11,1,12,5,
  2,0,1,4,1,12,5,2,0,1,4,1,5,2,0,1,3,8,0,12,13,16,1,11,5,2,0,1,4,1,11,5,2,0,1,4,1,11,5,2,
  6,7,8,1,11,12,5,2,6,13,1,5,2,0,1,3,8,2,15,1,12,5,2,0,1,4,1,12,5,2,0,1,4,0,12,5,1,12,5,2,
  6,7,8,11,2,9,1,11,5,2,0,1,4,1,11,5,2,6,7,8,1,11,5,2,6,13,15,2,10,1,11,5,2,0,1,4,1,11,5,2,
  6,7,8,1,11,5,2,6,13,15,1,5,2,0,1,3,8,1,5,2,6,13,12,15,16,1,12,5,2,0,1,4,1,12,5,2,0,1,4,0,
  12,5,1,12,5,2,6,7,8,0,12,13,1,6,2,0,1,3,8,13,9,2,9,1,10,4,1,0,2,5,1,10,4,1,0,2,5,1,10,4,
  1,3,7,8,1,4,1,0,2,6,13,1,4,1,0,2,6,13,2,9,0,11,5,1,11,5,2,6,7,8,1,4,1,0,2,6,13,1,4,1,
  0,2,6,13,2,9,1,12,5,2,6,7,8,1,4,1,0,2,6,13,1,4,1,0,2,6,13,2,9,1,4,1,0,2,6,13,1,4,1,0,
  2,6,13,1,4,1,0,2,6,13,1,4,1,0,2,6,13]
private theorem hc_17_231 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,7,2],[8,6,3],[7,3],[4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,5,4,3],[5,4],[6,5,4],[6,5],[6,5],[6],[6],[]] s_17_231 = some [] := by rfl
private lemma n_17_231 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,7,2],[8,6,3],[7,3],[4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,5,4,3],[5,4],[6,5,4],[6,5],[6,5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_231

private def s_17_232 : List Nat := [
  9,0,7,3,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,0,7,6,14,2,8,1,14,9,7,3,1,4,1,14,
  9,7,6,2,5,1,14,9,7,6,2,5,1,3,1,4,9,7,6,14,0,9,4,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,
  1,0,2,6,2,15,1,14,8,3,7,9,4,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,10,1,4,9,7,6,
  2,5,1,4,9,7,6,2,5,2,10,1,4,1,3,8,14,15,1,4,1,3,8,14,15,15,2,10,1,4,9,7,6,2,5,1,4,9,7,6,
  2,5,1,15,8,14,9,7,6,1,4,1,3,7,9,14,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,0,8,14,
  0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,0,2,6,14,10,2,10,1,4,9,7,6,2,5,1,4,9,7,6,
  2,5,1,8,3,1,0,2,6,1,4,1,3,7,9,14,1,4,1,3,7,9,14,1,4,9,7,6,2,5,1,4,9,7,6,2,5,2,10,1,
  4,1,3,7,9,14,1,4,1,3,7,9,14,1,4,1,3,7,9,14,1,4,1,3,7,9,14]
private theorem hc_17_232 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,7,2],[9,6,3],[3],[7,4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,5,4,3],[8,5,4],[7,6,5,4],[6,5],[6,5],[6],[6],[]] s_17_232 = some [] := by rfl
private lemma n_17_232 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,7,2],[9,6,3],[3],[7,4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,5,4,3],[8,5,4],[7,6,5,4],[6,5],[6,5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_232

private def s_17_233 : List Nat := [
  10,0,7,3,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,0,7,6,14,2,8,1,14,10,7,3,1,4,1,14,
  10,7,6,2,5,1,14,10,7,6,2,5,1,3,1,4,10,7,6,14,0,10,4,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,
  1,0,2,6,2,15,1,14,8,3,7,10,4,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,9,1,4,10,7,6,
  2,5,1,4,10,7,6,2,5,2,9,1,4,1,3,8,14,15,1,4,1,3,8,14,15,15,2,9,1,4,10,7,6,2,5,1,4,10,7,6,
  2,5,1,15,8,14,10,7,6,1,4,1,3,7,10,14,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,0,8,14,
  0,10,4,1,10,4,1,0,2,5,1,10,4,1,0,2,5,1,10,4,1,0,2,6,14,9,2,9,1,4,10,7,6,2,5,1,4,10,7,6,
  2,5,1,8,3,1,0,2,6,1,4,1,3,7,10,14,1,4,1,3,7,10,14,1,4,10,7,6,2,5,1,4,10,7,6,2,5,2,9,1,
  4,1,3,7,10,14,1,4,1,3,7,10,14,1,4,1,3,7,10,14,1,4,1,3,7,10,14]
private theorem hc_17_233 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,7,2],[10,6,3],[3],[4],[7,4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,5,4,3],[9,8,5,4],[7,6,5,4],[7,6,5],[6,5],[6],[6],[]] s_17_233 = some [] := by rfl
private lemma n_17_233 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,7,2],[10,6,3],[3],[4],[7,4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,5,4,3],[9,8,5,4],[7,6,5,4],[7,6,5],[6,5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_233

private def s_17_234 : List Nat := [
  11,0,7,3,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,3,1,0,2,5,0,7,6,14,1,11,5,2,0,1,3,1,11,5,2,
  0,1,4,1,11,5,2,0,1,4,0,11,5,2,13,1,6,2,5,11,7,3,1,14,11,7,3,1,4,1,14,11,7,3,1,4,1,14,11,7,
  6,2,5,14,2,15,1,13,6,2,0,1,3,1,13,6,2,0,1,4,1,13,6,2,0,1,4,1,14,11,7,6,2,5,12,2,8,1,12,5,
  2,0,1,4,1,12,5,2,0,1,4,1,3,7,6,13,14,15,1,5,11,7,3,1,4,1,5,11,7,3,1,4,1,5,2,6,13,14,15,15,
  1,13,6,2,0,1,3,1,13,6,2,0,1,4,1,13,6,2,0,1,4,2,12,1,15,13,14,11,7,3,1,5,11,7,3,1,4,1,5,11,
  7,3,1,4,1,5,2,6,7,11,14,0,13,14,14,12,2,12,1,5,11,7,3,1,4,1,5,11,7,3,1,4,1,8,3,1,0,2,6,1,
  5,2,6,7,11,14,1,5,2,6,7,11,14,1,5,11,7,3,1,4,1,5,11,7,3,1,4,2,12,1,5,2,6,7,11,14,1,5,2,6,
  7,11,14,1,5,2,6,7,11,14,1,5,2,6,7,11,14]
private theorem hc_17_234 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,7,2],[11,6,3],[3],[4],[4],[7,5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,5,4,3],[10,9,8,5,4],[7,6,5,4],[7,6,5],[7,6,5],[6],[6],[]] s_17_234 = some [] := by rfl
private lemma n_17_234 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,7,2],[11,6,3],[3],[4],[4],[7,5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,5,4,3],[10,9,8,5,4],[7,6,5,4],[7,6,5],[7,6,5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_234

private def s_17_235 : List Nat := [
  12,0,7,3,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,3,1,0,2,5,0,7,6,14,1,12,5,2,0,1,3,1,12,5,2,
  0,1,4,1,12,5,2,0,1,4,0,12,5,2,13,1,6,2,5,12,7,3,1,14,12,7,3,1,4,1,14,12,7,3,1,4,1,14,12,7,
  6,2,5,14,2,15,1,13,6,2,0,1,3,1,13,6,2,0,1,4,1,13,6,2,0,1,4,1,14,12,7,6,2,5,11,2,8,1,11,5,
  2,0,1,4,1,11,5,2,0,1,4,1,3,7,6,13,14,15,1,5,12,7,3,1,4,1,5,12,7,3,1,4,1,5,2,6,13,14,15,15,
  1,13,6,2,0,1,3,1,13,6,2,0,1,4,1,13,6,2,0,1,4,2,11,1,15,13,14,12,7,3,1,5,12,7,3,1,4,1,5,12,
  7,3,1,4,1,5,2,6,7,12,14,0,13,14,14,11,2,11,1,5,12,7,3,1,4,1,5,12,7,3,1,4,1,8,3,1,0,2,6,1,
  5,2,6,7,12,14,1,5,2,6,7,12,14,1,5,12,7,3,1,4,1,5,12,7,3,1,4,2,11,1,5,2,6,7,12,14,1,5,2,6,
  7,12,14,1,5,2,6,7,12,14,1,5,2,6,7,12,14]
private theorem hc_17_235 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,7,2],[12,6,3],[3],[4],[4],[5],[7,5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,5,4,3],[11,10,9,8,5,4],[7,6,5,4],[7,6,5],[7,6,5],[7,6],[6],[]] s_17_235 = some [] := by rfl
private lemma n_17_235 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,7,2],[12,6,3],[3],[4],[4],[5],[7,5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,5,4,3],[11,10,9,8,5,4],[7,6,5,4],[7,6,5],[7,6,5],[7,6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_235

private def s_17_236 : List Nat := [
  13,0,7,3,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,8,2,8,0,9,4,1,3,
  7,13,6,2,5,1,3,7,13,6,2,5,1,3,1,0,2,6,13,9,2,10,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,4,1,0,
  2,6,13,0,9,8,16,1,10,4,1,0,2,5,1,10,4,1,0,2,5,1,10,4,1,3,7,13,1,10,9,4,1,3,8,1,8,3,1,0,
  2,5,1,8,3,1,0,2,5,1,4,1,0,2,6,13,2,15,0,9,4,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,9,4,1,3,
  7,13,10,2,10,0,11,5,1,4,1,0,2,6,13,1,4,1,3,8,9,15,2,10,1,4,1,0,2,6,13,1,4,1,3,8,9,15,1,4,
  1,0,2,6,13,1,4,1,3,8,9,15,16,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,3,7,13,0,9,8,
  2,8,1,3,7,13,6,2,5,1,3,7,13,6,2,5,1,3,1,0,2,6,13,10,2,9,1,10,4,1,0,2,5,1,10,4,1,0,2,5,
  1,4,1,0,2,6,13,0,10,8,16,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,3,7,13,1,9,10,4,1,3,8,1,
  8,3,1,0,2,5,1,8,3,1,0,2,5,1,4,1,0,2,6,13,2,15,0,10,4,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,
  10,4,1,3,7,13,9,2,9,0,11,5,1,4,1,0,2,6,13,1,4,1,3,8,10,15,2,9,1,4,1,0,2,6,13,1,4,1,3,8,
  10,15,1,4,1,0,2,6,13,1,4,1,3,8,10,15,16,0,10,4,1,10,4,1,0,2,5,1,10,4,1,0,2,5,1,10,4,1,3,7,
  13,0,10,8,1,3,7,13,6,2,5,1,3,7,13,6,2,5,1,3,1,0,2,6,13,8,11,2,11,0,9,4,1,9,4,1,0,2,5,1,
  9,4,1,3,7,13,1,5,2,0,1,3,8,1,5,2,0,1,3,8,2,11,1,10,4,1,0,2,5,1,10,4,1,3,7,13,1,5,2,0,
  1,3,8,1,5,2,0,1,3,8,2,11,1,12,5,2,6,7,13,1,5,2,0,1,3,8,1,5,2,0,1,3,8,2,11,1,5,2,0,1,
  3,8,1,5,2,0,1,3,8,1,5,2,0,1,3,8,1,5,2,0,1,3,8]
private theorem hc_17_236 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,7,2],[13,6,3],[3],[4],[4],[5],[5],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,5,4,3],[12,11,10,9,8,5,4],[7,6,5,4],[7,6,5],[7,6,5],[7,6],[7,6],[]] s_17_236 = some [] := by rfl
private lemma n_17_236 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,7,2],[13,6,3],[3],[4],[4],[5],[5],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,5,4,3],[12,11,10,9,8,5,4],[7,6,5,4],[7,6,5],[7,6,5],[7,6],[7,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_236

private def s_17_237 : List Nat := [
  14,0,7,3,1,7,6,2,0,1,4,1,7,6,2,0,1,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,0,7,6,14,8,2,8,0,
  9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,0,2,6,1,9,4,1,3,7,14,1,9,4,1,3,7,14,2,8,1,
  10,4,1,0,2,5,1,10,4,1,0,2,5,1,10,4,1,0,2,6,1,10,4,1,3,7,14,1,10,4,1,3,7,14,2,12,0,5,11,1,
  5,11,8,3,1,4,1,5,11,8,3,1,4,1,5,2,0,1,3,8,1,5,11,8,3,7,6,1,5,11,8,3,7,14,1,5,11,8,3,7,
  14,2,11,1,5,12,8,3,1,4,1,5,12,8,3,1,4,1,5,2,0,1,3,8,1,5,12,8,3,7,6,1,5,12,8,3,7,14,1,5,
  12,8,3,7,14,2,8,2,13,2,10,1,4,1,0,2,6,13,1,4,9,13,6,2,5,1,4,9,13,6,2,5,1,4,9,13,6,7,14,1,
  4,1,3,8,15,14,2,9,1,4,1,0,2,6,13,1,4,10,13,6,2,5,1,4,10,13,6,2,5,1,4,10,13,6,7,14,1,4,1,3,
  8,15,14,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,6,2,0,1,3,8,1,6,7,3,8,15,14,2,13,2,10,1,4,1,0,2,
  6,13,1,4,9,13,6,2,5,1,4,9,13,6,2,5,1,4,1,3,8,16,14,1,4,9,13,6,7,14,2,9,1,4,1,0,2,6,13,1,
  4,10,13,6,2,5,1,4,10,13,6,2,5,1,4,1,3,8,16,14,1,4,10,13,6,7,14,1,8,3,1,0,2,5,1,8,3,1,0,2,
  5,1,6,7,3,8,16,14,1,6,2,0,1,3,8,2,8,0,15,14,2,8]
private theorem hc_17_237 : checkStream 17 300 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,7,2],[14,6,3],[3],[4],[4],[5],[5],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,5,4,3],[13,12,11,10,9,8,5,4],[7,6,5,4],[7,6,5],[7,6,5],[7,6],[7,6],[7],[]] s_17_237 = some [] := by rfl
private lemma n_17_237 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,7,2],[14,6,3],[3],[4],[4],[5],[5],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,5,4,3],[13,12,11,10,9,8,5,4],[7,6,5,4],[7,6,5],[7,6,5],[7,6],[7,6],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_237

private lemma n_17_238 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,7,2],[6,3],[3],[4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,5,4,3],[5,4],[6,5,4],[6,5],[6,5],[6],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [8,9,10,11,12,13]) rfl (
    StepProof.sub (fun hs' => n_17_231 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_232 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_233 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_234 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_235 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_236 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_237 hcard hdegr hdeg3 hno hs')
    )    )    )    )    )    ))

private lemma n_17_239 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[7,2],[6,3],[3],[4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[5,4,3],[5,4],[5,4],[5],[5],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [8,9,10,11,12]) rfl (
    StepProof.c4 7 3 rfl (
    StepProof.sub (fun hs' => n_17_223 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_230 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 2 5 rfl (
    StepProof.c4 2 5 rfl (
    StepProof.nil (fun _ _ hs' => n_17_238 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private def s_17_240 : List Nat := [
  7,2,7,0,8,6,1,8,6,2,0,1,4,1,8,3,1,0,2,5,1,8,3,1,0,2,5,13,1,7,3,1,0,2,6,1,7,3,8,6,
  9,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,13,14,1,13,7,8,3,1,4,1,13,7,8,3,1,4,1,13,7,8,6,2,5,1,
  13,7,8,6,2,5,2,14,15,1,13,7,8,3,1,4,1,13,7,8,3,1,4,1,13,7,8,6,2,5,1,13,7,8,6,2,5,0,13,14,
  14,2,7,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,8,1,6,9,7,3,1,4,1,3,7,9,6,2,5,1,3,7,9,6,
  2,5,0,3,7,13,1,7,3,8,6,9,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,9,4,1,3,8,13,11,2,11,1,10,
  4,1,0,2,5,1,5,2,0,1,3,8,1,5,2,6,9,7,13,1,5,2,6,9,7,13,2,11,1,5,2,0,1,3,8,1,5,2,6,9,
  7,13,1,5,2,6,9,7,13,1,5,2,0,1,3,8,1,5,2,6,9,7,13,1,5,2,6,9,7,13,2,7,1,10,4,1,0,2,5,1,
  10,4,1,0,2,5,10,0,7,3,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,4,9,6,8,3,7,13,0,
  7,3,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,0,7,10,13,14,1,10,4,1,0,2,6,0,10,4,1,10,
  4,1,0,2,5,1,10,4,1,0,2,5,1,10,4,1,3,7,13,1,10,4,1,3,7,13,2,7,0,11,5,11,0,7,3,1,7,3,1,0,
  2,6,1,7,3,8,6,9,4,1,7,3,1,0,2,5,1,5,2,0,1,3,7,13,0,7,3,1,7,3,1,0,2,6,1,7,3,8,6,9,
  4,1,7,3,1,0,2,5,0,7,11,13,9,1,6,2,5,11,7,3,2,10,0,9,6,1,4,1,3,7,11,5,1,4,1,0,2,5,11,1,
  9,4,1,3,7,13,1,9,4,1,3,7,13,1,4,1,3,7,11,5,1,4,1,0,2,5,11,1,6,2,5,11,7,13,1,6,2,5,11,7,
  13,2,7,12,0,7,3,1,7,3,1,0,2,6,1,7,3,8,6,9,4,1,7,3,1,0,2,5,1,5,2,0,1,3,7,13,0,7,3,1,
  7,3,1,0,2,6,1,7,3,8,6,9,4,1,7,3,1,0,2,5,0,7,12,13,9,1,6,2,5,12,7,3,2,10,0,9,6,1,4,1,
  3,7,12,5,1,4,1,0,2,5,12,1,9,4,1,3,7,13,1,9,4,1,3,7,13,1,4,1,3,7,12,5,1,4,1,0,2,5,12,1,
  6,2,5,12,7,13,1,6,2,5,12,7,13,7,13,0,7,3,1,7,3,1,0,2,6,1,7,3,8,6,9,4,1,7,3,1,0,2,5,1,
  7,3,1,0,2,5,2,13,14,0,7,3,1,7,3,1,0,2,6,1,7,3,8,6,9,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,
  0,7,13,15,2,15,0,8,6,1,8,6,2,0,1,4,1,8,3,1,0,2,5,1,8,3,1,0,2,5,0,13,14,1,13,14,7,3,1,4,
  1,13,14,7,3,1,4,2,15,0,11,5,0,13,14,2,15,0,13,14,0,13,14,13,14,0,7,3,1,7,3,1,0,2,6,1,7,3,8,6,
  9,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,0,7,13,0,7,13]
private theorem hc_17_240 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,8,2],[3],[6,3],[6,4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[7,5,4,3],[6,5,4],[5,4],[5],[5],[],[]] s_17_240 = some [] := by rfl
private lemma n_17_240 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,8,2],[3],[6,3],[6,4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[7,5,4,3],[6,5,4],[5,4],[5],[5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_240

private def s_17_241 : List Nat := [
  7,2,7,1,8,6,2,0,1,4,0,8,6,1,8,3,1,0,2,5,1,8,3,1,0,2,5,13,1,7,3,8,6,10,4,1,7,3,1,0,
  2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,13,14,1,13,7,8,3,1,4,1,13,7,8,3,1,4,1,13,7,8,6,2,5,1,
  13,7,8,6,2,5,2,14,15,1,13,7,8,3,1,4,1,13,7,8,3,1,4,1,13,7,8,6,2,5,1,13,7,8,6,2,5,0,13,14,
  14,2,7,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,9,0,7,3,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,
  3,1,0,2,5,1,4,10,6,8,3,7,13,0,7,3,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,0,7,9,
  13,14,1,9,4,1,0,2,6,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,3,7,13,1,9,4,1,3,7,13,
  2,7,1,10,4,1,0,2,5,1,10,4,1,0,2,5,8,1,6,10,7,3,1,4,1,3,7,10,6,2,5,1,3,7,10,6,2,5,0,3,
  7,13,1,7,3,8,6,10,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,10,4,1,3,8,13,11,2,11,1,9,4,1,0,2,
  5,1,5,2,0,1,3,8,1,5,2,6,10,7,13,1,5,2,6,10,7,13,2,11,1,5,2,0,1,3,8,1,5,2,6,10,7,13,1,5,
  2,6,10,7,13,1,5,2,0,1,3,8,1,5,2,6,10,7,13,1,5,2,6,10,7,13,2,7,0,11,5,11,0,7,3,1,7,3,8,6,
  10,4,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,5,2,0,1,3,7,13,0,7,3,1,7,3,8,6,10,4,1,7,3,1,0,2,
  6,1,7,3,1,0,2,5,0,7,11,13,10,1,6,2,5,11,7,3,2,9,0,10,6,1,4,1,3,7,11,5,1,4,1,0,2,5,11,1,
  10,4,1,3,7,13,1,10,4,1,3,7,13,1,4,1,3,7,11,5,1,4,1,0,2,5,11,1,6,2,5,11,7,13,1,6,2,5,11,7,
  13,2,7,12,0,7,3,1,7,3,8,6,10,4,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,5,2,0,1,3,7,13,0,7,3,1,
  7,3,8,6,10,4,1,7,3,1,0,2,6,1,7,3,1,0,2,5,0,7,12,13,10,1,6,2,5,12,7,3,2,9,0,10,6,1,4,1,
  3,7,12,5,1,4,1,0,2,5,12,1,10,4,1,3,7,13,1,10,4,1,3,7,13,1,4,1,3,7,12,5,1,4,1,0,2,5,12,1,
  6,2,5,12,7,13,1,6,2,5,12,7,13,7,13,0,7,3,1,7,3,8,6,10,4,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,
  7,3,1,0,2,5,2,13,14,0,7,3,1,7,3,8,6,10,4,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,
  0,7,13,15,2,15,1,8,6,2,0,1,4,0,8,6,1,8,3,1,0,2,5,1,8,3,1,0,2,5,0,13,14,1,13,14,7,3,1,4,
  1,13,14,7,3,1,4,2,15,0,11,5,0,13,14,2,15,0,13,14,0,13,14,13,14,0,7,3,1,7,3,8,6,10,4,1,7,3,1,0,
  2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,0,7,13,0,7,13]
private theorem hc_17_241 : checkStream 17 300 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,8,2],[3],[6,3],[4],[6,4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,7,5,4,3],[6,5,4],[5,4],[6,5],[5],[],[]] s_17_241 = some [] := by rfl
private lemma n_17_241 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,8,2],[3],[6,3],[4],[6,4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,7,5,4,3],[6,5,4],[5,4],[6,5],[5],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_241

private def s_17_242 : List Nat := [
  7,1,8,6,2,0,1,4,1,8,6,2,0,1,4,1,8,3,1,0,2,5,1,8,3,1,0,2,5,0,8,6,13,1,6,8,7,3,1,4,
  1,6,8,7,3,1,4,2,13,0,11,5,1,6,2,0,1,3,7,11,1,13,6,2,0,1,4,1,13,6,2,0,1,4,2,12,1,11,5,2,
  0,1,4,1,11,5,2,0,1,4,1,5,2,0,1,3,7,0,11,13,16,1,12,5,2,0,1,4,1,12,5,2,0,1,4,1,12,5,2,6,
  8,7,1,12,11,5,2,6,13,1,5,2,0,1,3,7,2,15,1,11,5,2,0,1,4,1,11,5,2,0,1,4,0,11,5,1,11,5,2,6,
  8,7,12,2,9,1,12,5,2,0,1,4,1,12,5,2,6,8,7,1,12,5,2,6,13,15,2,10,1,12,5,2,0,1,4,1,12,5,2,6,
  8,7,1,12,5,2,6,13,15,1,5,2,0,1,3,7,1,5,2,6,13,11,15,16,1,11,5,2,0,1,4,1,11,5,2,0,1,4,0,11,
  5,1,11,5,2,6,8,7,0,11,13,2,13,1,6,2,0,1,3,7,12,1,13,6,2,0,1,4,1,13,6,2,0,1,4,2,11,1,12,5,
  2,0,1,4,1,12,5,2,0,1,4,1,5,2,0,1,3,7,0,12,13,16,1,11,5,2,0,1,4,1,11,5,2,0,1,4,1,11,5,2,
  6,8,7,1,11,12,5,2,6,13,1,5,2,0,1,3,7,2,15,1,12,5,2,0,1,4,1,12,5,2,0,1,4,0,12,5,1,12,5,2,
  6,8,7,11,2,9,1,11,5,2,0,1,4,1,11,5,2,6,8,7,1,11,5,2,6,13,15,2,10,1,11,5,2,0,1,4,1,11,5,2,
  6,8,7,1,11,5,2,6,13,15,1,5,2,0,1,3,7,1,5,2,6,13,12,15,16,1,12,5,2,0,1,4,1,12,5,2,0,1,4,0,
  12,5,1,12,5,2,6,8,7,0,12,13,1,6,2,0,1,3,7,13,9,2,9,1,10,4,1,0,2,5,1,10,4,1,0,2,5,1,10,4,
  1,3,8,7,1,4,1,0,2,6,13,1,4,1,0,2,6,13,2,9,0,11,5,1,11,5,2,6,8,7,1,4,1,0,2,6,13,1,4,1,
  0,2,6,13,2,9,1,12,5,2,6,8,7,1,4,1,0,2,6,13,1,4,1,0,2,6,13,2,9,1,4,1,0,2,6,13,1,4,1,0,
  2,6,13,1,4,1,0,2,6,13,1,4,1,0,2,6,13]
private theorem hc_17_242 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,8,2],[8,3],[7,6,3],[4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,7,5,4,3],[6,5,4],[5,4],[6,5],[6,5],[6],[6],[]] s_17_242 = some [] := by rfl
private lemma n_17_242 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,8,2],[8,3],[7,6,3],[4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,7,5,4,3],[6,5,4],[5,4],[6,5],[6,5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_242

private def s_17_243 : List Nat := [
  7,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,0,2,6,9,0,7,3,2,10,1,9,4,1,0,2,6,1,9,
  4,1,0,2,5,1,9,4,1,0,2,5,1,4,9,7,3,8,6,0,9,7,14,0,7,3,1,7,3,1,0,2,5,1,7,3,1,0,2,5,
  1,7,3,1,0,2,6,1,7,3,1,4,9,10,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,14,0,7,
  3,0,9,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,15,1,14,7,9,4,1,3,1,14,9,7,3,1,4,
  2,15,0,11,5,1,14,9,7,3,8,6,10,2,10,1,4,1,3,7,14,15,1,4,9,14,15,11,5,0,8,6,1,4,1,3,7,14,15,1,
  4,1,3,7,14,15,1,4,9,14,15,11,5,1,4,9,7,3,8,6,1,4,1,3,7,14,15,2,15,1,14,9,7,3,8,6,10,2,10,1,
  4,9,14,15,12,5,1,4,1,3,7,14,15,0,8,6,1,4,1,3,7,14,15,1,4,9,14,15,12,5,1,4,1,3,7,14,15,1,4,9,
  7,3,8,6,1,4,1,3,7,14,15,1,14,9,7,3,8,6,15,15,1,9,4,1,0,2,6,0,9,4,1,9,4,1,0,2,5,1,9,4,
  1,0,2,5,1,9,4,1,0,2,6,0,9,7,15]
private theorem hc_17_243 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,8,2],[9,3],[6,3],[7,4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,7,5,4,3],[8,6,5,4],[7,5,4],[6,5],[6,5],[6],[6],[]] s_17_243 = some [] := by rfl
private lemma n_17_243 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,8,2],[9,3],[6,3],[7,4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,7,5,4,3],[8,6,5,4],[7,5,4],[6,5],[6,5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_243

private def s_17_244 : List Nat := [
  7,1,10,4,1,0,2,5,1,10,4,1,0,2,5,1,10,4,1,0,2,6,10,0,7,3,2,9,1,10,4,1,0,2,6,1,10,4,1,0,
  2,5,1,10,4,1,0,2,5,1,4,10,7,3,8,6,0,10,7,14,0,7,3,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,
  1,0,2,6,1,7,3,1,4,10,9,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,14,0,7,3,0,10,
  4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,15,1,14,7,10,4,1,3,1,14,10,7,3,1,4,2,15,0,
  11,5,1,14,10,7,3,8,6,9,2,9,1,4,1,3,7,14,15,1,4,10,14,15,11,5,0,8,6,1,4,1,3,7,14,15,1,4,1,3,
  7,14,15,1,4,10,14,15,11,5,1,4,10,7,3,8,6,1,4,1,3,7,14,15,2,15,1,14,10,7,3,8,6,9,2,9,1,4,10,14,
  15,12,5,1,4,1,3,7,14,15,0,8,6,1,4,1,3,7,14,15,1,4,10,14,15,12,5,1,4,1,3,7,14,15,1,4,10,7,3,8,
  6,1,4,1,3,7,14,15,1,14,10,7,3,8,6,15,15,1,10,4,1,0,2,6,0,10,4,1,10,4,1,0,2,5,1,10,4,1,0,2,
  5,1,10,4,1,0,2,6,0,10,7,15]
private theorem hc_17_244 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,8,2],[10,3],[6,3],[4],[7,4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,7,5,4,3],[9,8,6,5,4],[7,5,4],[7,6,5],[6,5],[6],[6],[]] s_17_244 = some [] := by rfl
private lemma n_17_244 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,8,2],[10,3],[6,3],[4],[7,4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,7,5,4,3],[9,8,6,5,4],[7,5,4],[7,6,5],[6,5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_244

private def s_17_245 : List Nat := [
  7,0,11,5,2,8,1,6,13,7,3,1,4,1,6,13,7,3,1,4,0,3,7,1,3,7,13,6,2,5,0,3,7,12,1,5,11,7,3,1,
  4,1,5,11,7,3,1,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,1,5,2,0,1,3,8,12,14,1,8,6,2,0,1,4,1,8,
  6,2,0,1,4,1,8,3,1,0,2,5,0,8,6,1,8,3,7,11,5,12,1,8,3,7,11,5,12,12,2,11,1,5,12,8,3,1,4,1,
  5,12,8,3,1,4,1,5,2,0,1,3,8,1,7,3,1,0,2,6,1,5,2,0,1,3,7,12,1,5,11,7,3,1,4,1,5,11,7,3,
  1,4,0,8,6,1,5,2,0,1,3,7,0,5,11,15,1,11,5,2,0,1,4,1,11,5,2,0,1,4,2,13,1,15,11,7,3,1,4,1,
  15,11,7,3,1,4,1,6,2,0,1,3,7,1,15,11,7,3,8,12,0,11,7,1,11,5,2,6,8,12,1,5,11,7,3,1,4,1,5,11,
  7,3,1,4,1,5,2,0,1,3,7,1,5,11,7,3,8,6,1,5,2,0,1,3,7,12,8,2,9,1,8,6,2,0,1,4,1,8,3,1,
  0,2,5,0,8,6,1,8,6,2,5,11,7,1,4,1,0,2,5,12,1,4,1,0,2,5,12,2,10,1,8,6,2,0,1,4,1,8,3,1,
  0,2,5,0,8,6,1,8,6,2,5,11,7,1,4,1,0,2,5,12,1,4,1,0,2,5,12,0,3,7,1,3,7,11,5,2,6,0,3,7,
  1,3,1,0,2,5,12,1,3,1,0,2,5,12]
private theorem hc_17_245 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,8,2],[11,3],[6,3],[4],[4],[7,5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,7,5,4,3],[10,9,8,6,5,4],[7,5,4],[7,6,5],[7,6,5],[6],[6],[]] s_17_245 = some [] := by rfl
private lemma n_17_245 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,8,2],[11,3],[6,3],[4],[4],[7,5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,7,5,4,3],[10,9,8,6,5,4],[7,5,4],[7,6,5],[7,6,5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_245

private def s_17_246 : List Nat := [
  7,2,8,1,6,13,7,3,1,4,1,6,13,7,3,1,4,1,3,7,13,6,2,5,0,3,7,0,3,7,11,1,5,12,7,3,1,4,1,5,
  12,7,3,1,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,1,5,2,0,1,3,8,11,14,1,8,6,2,0,1,4,1,8,6,2,0,
  1,4,1,8,3,1,0,2,5,0,8,6,1,8,3,7,12,5,11,1,8,3,7,12,5,11,11,2,11,1,5,12,7,3,1,4,1,5,12,7,
  3,1,4,1,5,2,0,1,3,7,0,8,6,1,5,2,0,1,3,7,12,1,5,11,8,3,1,4,1,5,11,8,3,1,4,1,7,3,1,0,
  2,6,1,5,2,0,1,3,7,0,5,11,16,1,12,5,2,0,1,4,1,12,5,2,0,1,4,2,13,1,16,12,7,3,1,4,1,16,12,7,
  3,1,4,1,6,2,0,1,3,7,1,16,12,7,3,8,11,0,12,7,1,12,5,2,6,8,11,1,5,12,7,3,1,4,1,5,12,7,3,1,
  4,1,5,2,0,1,3,7,1,5,12,7,3,8,6,1,5,2,0,1,3,7,11,8,2,9,1,8,6,2,0,1,4,1,8,3,1,0,2,5,
  0,8,6,1,8,6,2,5,12,7,1,4,1,0,2,5,11,1,4,1,0,2,5,11,2,10,1,8,6,2,0,1,4,1,8,3,1,0,2,5,
  0,8,6,1,8,6,2,5,12,7,1,4,1,0,2,5,11,1,4,1,0,2,5,11,0,3,7,1,3,7,12,5,2,6,0,3,7,1,3,1,
  0,2,5,11,1,3,1,0,2,5,11]
private theorem hc_17_246 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,8,2],[12,3],[6,3],[4],[4],[5],[7,5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,7,5,4,3],[11,10,9,8,6,5,4],[7,5,4],[7,6,5],[7,6,5],[7,6],[6],[]] s_17_246 = some [] := by rfl
private lemma n_17_246 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,8,2],[12,3],[6,3],[4],[4],[5],[7,5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,7,5,4,3],[11,10,9,8,6,5,4],[7,5,4],[7,6,5],[7,6,5],[7,6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_246

private def s_17_247 : List Nat := [
  7,8,1,6,13,7,3,1,4,1,6,13,7,3,1,4,1,3,7,13,6,2,5,1,3,7,13,6,2,5,0,3,7,0,3,7,15,1,8,6,
  2,0,1,4,1,8,6,2,0,1,4,1,8,3,1,0,2,5,1,8,3,1,0,2,5,0,8,6,2,15,13,2,10,1,4,1,0,2,6,13,
  1,4,9,13,6,2,5,1,4,9,13,6,2,5,1,4,9,13,6,8,15,1,4,1,3,7,14,15,2,9,1,4,1,0,2,6,13,1,4,10,
  13,6,2,5,1,4,10,13,6,2,5,1,4,10,13,6,8,15,1,4,1,3,7,14,15,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,
  6,2,0,1,3,7,1,6,8,3,7,14,15,15]
private theorem hc_17_247 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,8,2],[13,3],[6,3],[4],[4],[5],[5],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,7,5,4,3],[12,11,10,9,8,6,5,4],[7,5,4],[7,6,5],[7,6,5],[7,6],[7,6],[]] s_17_247 = some [] := by rfl
private lemma n_17_247 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,8,2],[13,3],[6,3],[4],[4],[5],[5],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,7,5,4,3],[12,11,10,9,8,6,5,4],[7,5,4],[7,6,5],[7,6,5],[7,6],[7,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_247

private def s_17_248 : List Nat := [
  7,14,0,7,3,2,14,0,9,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,15,0,7,3,0,7,14,2,
  9,1,4,10,15,14,7,3,0,14,15,2,10,1,4,9,11,5,2,6,0,4,9,1,15,7,14,9,11,5,1,4,9,11,5,2,6,11,1,9,
  4,1,0,2,6,1,9,4,1,0,2,5,1,9,4,1,0,2,6,1,5,2,0,1,4,10,2,10,1,4,9,12,5,2,6,1,15,7,14,9,
  12,5,0,4,9,1,4,9,12,5,2,6,12,1,9,4,1,0,2,6,1,9,4,1,0,2,5,1,9,4,1,0,2,6,1,5,2,0,1,4,
  10,1,14,15,7,3,8,6,16,1,9,4,1,0,2,6,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,0,2,6,
  1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,16,1,15,14,9,4,1,3,0,15,14,1,15,14,7,3,1,4,2,
  16,0,11,5,1,15,14,7,3,8,6,2,16,1,15,14,7,3,8,6,1,15,14,7,3,8,6,15,0,7,3,0,7,14,2,15,1,7,3,1,
  0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,
  6,0,7,14,2,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,15,0,7,3,2,9,1,4,10,14,15,7,
  3,0,15,14,2,10,1,4,9,11,5,2,6,0,4,9,1,14,7,15,9,11,5,1,4,9,11,5,2,6,11,1,9,4,1,0,2,6,1,9,
  4,1,0,2,5,1,9,4,1,0,2,6,1,5,2,0,1,4,10,2,10,1,4,9,12,5,2,6,1,14,7,15,9,12,5,0,4,9,1,4,
  9,12,5,2,6,12,1,9,4,1,0,2,6,1,9,4,1,0,2,5,1,9,4,1,0,2,6,1,5,2,0,1,4,10,1,15,14,7,3,8,
  6,16,1,9,4,1,0,2,6,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,0,2,6,0,7,14,1,7,3,1,
  0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,16,1,15,14,10,4,1,3,1,15,14,7,3,1,4,0,15,14,2,16,0,11,5,
  1,15,14,7,3,8,6,2,16,1,15,14,7,3,8,6,1,15,14,7,3,8,6,15,0,7,3,2,15,0,7,14,1,7,3,1,0,2,5,1,
  7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,14,0,7,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,
  0,7,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,14,15,0,7,3,2,16,1,14,15,9,4,1,3,0,
  14,15,1,14,15,7,3,1,4,2,16,0,11,5,1,14,15,7,3,8,6,2,16,1,14,15,7,3,8,6,1,14,15,7,3,8,6,2,16,1,
  14,15,10,4,1,3,1,14,15,7,3,1,4,0,14,15,2,16,0,11,5,1,14,15,7,3,8,6,2,16,1,14,15,7,3,8,6,1,14,15,
  7,3,8,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,14,14]
private theorem hc_17_248 : checkStream 17 300 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,8,2],[14,3],[6,3],[4],[4],[5],[5],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,7,5,4,3],[13,12,11,10,9,8,6,5,4],[7,5,4],[7,6,5],[7,6,5],[7,6],[7,6],[7],[]] s_17_248 = some [] := by rfl
private lemma n_17_248 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,8,2],[14,3],[6,3],[4],[4],[5],[5],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,7,5,4,3],[13,12,11,10,9,8,6,5,4],[7,5,4],[7,6,5],[7,6,5],[7,6],[7,6],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_248

private lemma n_17_249 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,8,2],[3],[6,3],[4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,7,5,4,3],[6,5,4],[5,4],[6,5],[6,5],[6],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [8,9,10,11,12,13]) rfl (
    StepProof.sub (fun hs' => n_17_242 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_243 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_244 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_245 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_246 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_247 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_248 hcard hdegr hdeg3 hno hs')
    )    )    )    )    )    ))

private lemma n_17_250 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[8,2],[3],[6,3],[4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[7,5,4,3],[6,5,4],[5,4],[5],[5],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [9,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_17_240 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_241 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 2 5 rfl (
    StepProof.c4 2 5 rfl (
    StepProof.nil (fun _ _ hs' => n_17_249 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private def s_17_251 : List Nat := [
  7,1,8,3,1,0,2,6,2,8,1,7,3,1,0,2,6,0,3,7,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,3,7,10,4,9,
  6,10,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,8,14,1,8,3,1,0,2,
  6,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,7,3,1,4,10,14,1,8,3,1,0,2,5,1,8,3,
  1,0,2,5,1,8,3,1,0,2,6,8,1,7,3,1,0,2,6,2,10,1,8,3,1,0,2,6,1,8,3,1,0,2,5,1,8,3,1,0,
  2,5,1,8,3,1,0,2,6,0,8,7,14,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,
  6,1,7,8,3,1,4,10,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,3,7,14,1,7,3,1,0,2,
  6,2,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,8,15,1,8,3,1,0,2,6,2,15,1,8,3,
  1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,0,10,14,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,
  2,6,1,8,3,1,4,10,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,8,14]
private theorem hc_17_251 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,9,2],[8,3],[7,3],[6,4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,8,7,5,4,3],[6,5,4],[6,5,4],[5],[6,5],[6],[6],[]] s_17_251 = some [] := by rfl
private lemma n_17_251 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,9,2],[8,3],[7,3],[6,4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,8,7,5,4,3],[6,5,4],[6,5,4],[5],[6,5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_251

private def s_17_252 : List Nat := [
  7,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,0,9,6,14,0,7,3,2,10,1,14,7,9,4,1,3,1,14,7,9,6,2,
  5,1,14,7,9,6,2,5,1,4,1,3,7,9,6,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,15,1,
  14,7,9,4,1,3,1,10,4,1,0,2,5,1,10,4,1,0,2,5,1,10,4,1,0,2,6,8,1,3,7,9,6,2,5,1,3,7,9,6,
  2,5,2,8,1,3,1,4,10,14,15,1,3,1,4,10,14,15,15,2,8,1,3,7,9,6,2,5,1,3,7,9,6,2,5,1,15,10,14,7,
  9,6,1,3,1,4,9,7,14,1,10,4,1,0,2,5,1,10,4,1,0,2,5,1,10,4,1,0,2,6,0,10,14,1,7,3,1,0,2,5,
  1,7,3,1,0,2,5,1,7,3,1,0,2,6,14,8,2,8,1,3,7,9,6,2,5,1,3,7,9,6,2,5,1,10,4,1,0,2,6,1,
  3,1,4,9,7,14,1,3,1,4,9,7,14,1,3,7,9,6,2,5,1,3,7,9,6,2,5,2,8,1,3,1,4,9,7,14,1,3,1,4,
  9,7,14,1,3,1,4,9,7,14,1,3,1,4,9,7,14]
private theorem hc_17_252 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,9,2],[9,3],[3],[7,6,4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,8,7,5,4,3],[8,6,5,4],[7,6,5,4],[5],[6,5],[6],[6],[]] s_17_252 = some [] := by rfl
private lemma n_17_252 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,9,2],[9,3],[3],[7,6,4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,8,7,5,4,3],[8,6,5,4],[7,6,5,4],[5],[6,5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_252

private def s_17_253 : List Nat := [
  7,1,10,4,1,0,2,5,1,10,4,1,0,2,5,1,10,4,1,0,2,6,10,0,7,3,1,7,3,1,0,2,6,1,7,3,1,0,2,5,
  1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,14,0,7,3,0,10,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,
  0,2,6,15,1,14,7,10,4,1,3,1,14,10,7,3,1,4,2,15,0,11,5,1,14,7,10,4,9,6,8,2,8,1,3,1,4,10,14,15,
  1,3,7,14,15,11,5,0,9,6,1,3,1,4,10,14,15,1,3,1,4,10,14,15,1,3,7,14,15,11,5,1,3,7,10,4,9,6,1,3,
  1,4,10,14,15,2,15,1,14,7,10,4,9,6,8,2,8,1,3,7,14,15,12,5,1,3,1,4,10,14,15,0,9,6,1,3,1,4,10,14,
  15,1,3,7,14,15,12,5,1,3,1,4,10,14,15,1,3,7,10,4,9,6,1,3,1,4,10,14,15,1,14,7,10,4,9,6,15,14,0,7,
  3,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,10,14]
private theorem hc_17_253 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,9,2],[10,3],[3],[6,4],[7,4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,8,7,5,4,3],[9,8,6,5,4],[7,6,5,4],[7,5],[6,5],[6],[6],[]] s_17_253 = some [] := by rfl
private lemma n_17_253 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,9,2],[10,3],[3],[6,4],[7,4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,8,7,5,4,3],[9,8,6,5,4],[7,6,5,4],[7,5],[6,5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_253

private def s_17_254 : List Nat := [
  7,0,11,5,2,8,1,3,7,11,5,2,6,1,3,7,13,6,9,4,0,3,7,1,3,7,13,6,2,5,0,3,7,8,9,1,6,13,7,3,
  1,4,1,6,2,0,1,3,7,1,4,1,3,7,11,5,1,6,2,0,1,3,7,1,6,2,0,1,3,8,1,6,2,0,1,3,8,12,1,5,
  11,7,3,1,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,1,5,2,0,1,3,8,1,5,2,0,1,3,8,1,5,2,0,1,4,9,
  11,0,7,3,1,7,3,1,0,2,6,2,8,1,3,7,11,5,2,6,1,3,1,0,2,5,11,1,3,1,4,10,11,5,1,3,7,11,5,2,
  6,0,3,7,8,9,1,4,1,0,2,5,11,1,4,1,3,7,11,5,1,4,10,11,5,2,6,1,6,2,0,1,3,7,1,4,10,11,7,3,
  8,1,4,10,11,7,3,8,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,5,2,0,1,3,7,14,0,7,3,1,7,3,1,0,2,6,
  2,14,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,11,9,1,6,2,5,11,7,3,1,6,2,5,11,7,14,1,4,1,3,7,11,
  5,2,13,1,6,2,5,11,7,3,0,9,4,1,9,4,1,0,2,5,1,9,4,1,3,7,11,1,6,2,5,11,7,14,1,4,1,0,2,5,
  11,1,6,2,5,11,7,14,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,11,14]
private theorem hc_17_254 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,9,2],[11,3],[3],[6,4],[4],[7,5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,8,7,5,4,3],[10,9,8,6,5,4],[7,6,5,4],[7,5],[7,6,5],[6],[6],[]] s_17_254 = some [] := by rfl
private lemma n_17_254 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,9,2],[11,3],[3],[6,4],[4],[7,5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,8,7,5,4,3],[10,9,8,6,5,4],[7,6,5,4],[7,5],[7,6,5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_254

private def s_17_255 : List Nat := [
  7,2,8,1,3,7,12,5,2,6,1,3,7,13,6,9,4,1,3,7,13,6,2,5,0,3,7,0,3,7,8,9,1,6,13,7,3,1,4,1,
  4,1,3,7,12,5,1,6,2,0,1,3,7,1,6,2,0,1,3,7,1,6,2,0,1,3,8,1,6,2,0,1,3,8,11,1,5,12,7,3,
  1,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,1,5,2,0,1,3,8,1,5,2,0,1,3,8,1,5,2,0,1,4,9,12,0,7,
  3,1,7,3,1,0,2,6,2,8,1,3,7,12,5,2,6,1,3,1,0,2,5,12,1,3,1,4,10,12,5,1,3,7,12,5,2,6,0,3,
  7,8,9,1,4,1,0,2,5,12,1,4,1,3,7,12,5,1,4,10,12,5,2,6,1,6,2,0,1,3,7,1,4,10,12,7,3,8,1,4,
  10,12,7,3,8,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,5,2,0,1,3,7,14,0,7,3,1,7,3,1,0,2,6,2,14,1,
  7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,12,9,1,6,2,5,12,7,3,1,6,2,5,12,7,14,1,4,1,3,7,12,5,2,13,
  1,6,2,5,12,7,3,0,9,4,1,9,4,1,0,2,5,1,9,4,1,3,7,12,1,6,2,5,12,7,14,1,4,1,0,2,5,12,1,6,
  2,5,12,7,14,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,12,14]
private theorem hc_17_255 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,9,2],[12,3],[3],[6,4],[4],[5],[7,5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,8,7,5,4,3],[11,10,9,8,6,5,4],[7,6,5,4],[7,5],[7,6,5],[7,6],[6],[]] s_17_255 = some [] := by rfl
private lemma n_17_255 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,9,2],[12,3],[3],[6,4],[4],[5],[7,5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,8,7,5,4,3],[11,10,9,8,6,5,4],[7,6,5,4],[7,5],[7,6,5],[7,6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_255

private def s_17_256 : List Nat := [
  7,8,2,8,0,9,4,1,3,7,13,6,2,5,1,3,7,13,6,2,5,0,3,7,0,3,7,13,1,6,9,8,3,1,4,1,7,3,1,0,
  2,5,1,7,3,1,0,2,5,1,6,2,0,1,3,7,1,6,2,0,1,3,8,14,2,10,1,14,7,13,6,2,5,1,14,7,13,6,2,5,
  1,14,7,13,6,9,8,1,4,1,0,2,6,13,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,4,9,8,0,7,13,1,3,
  7,13,6,9,4,1,3,7,13,6,2,5,1,3,7,13,6,2,5,0,3,7,0,3,7,8,13,1,7,3,1,0,2,6,2,9,0,6,13,1,
  4,10,13,6,2,5,1,4,10,13,6,2,5,1,6,2,0,1,3,7,1,4,10,13,7,3,8,1,4,10,13,7,3,8,1,7,3,1,0,2,
  5,1,7,3,1,0,2,5,1,6,2,0,1,3,7,1,6,2,0,1,3,8,1,6,2,0,1,3,8]
private theorem hc_17_256 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,9,2],[13,3],[3],[6,4],[4],[5],[5],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,8,7,5,4,3],[12,11,10,9,8,6,5,4],[7,6,5,4],[7,5],[7,6,5],[7,6],[7,6],[]] s_17_256 = some [] := by rfl
private lemma n_17_256 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,9,2],[13,3],[3],[6,4],[4],[5],[5],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,8,7,5,4,3],[12,11,10,9,8,6,5,4],[7,6,5,4],[7,5],[7,6,5],[7,6],[7,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_256

private def s_17_257 : List Nat := [
  7,14,0,7,3,1,7,3,1,0,2,6,2,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,15,0,7,3,
  1,7,3,1,0,2,6,0,7,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,16,1,15,14,10,4,1,3,1,
  15,14,7,3,1,4,0,15,14,2,16,0,11,5,1,15,14,10,4,9,6,2,16,1,15,14,10,4,9,6,1,15,14,10,4,9,6,15,0,7,
  3,1,7,3,1,0,2,6,0,7,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,14,1,7,3,1,0,
  2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,14,15,0,7,3,1,7,3,1,0,2,6,2,16,1,14,15,10,4,1,3,1,14,
  15,7,3,1,4,0,14,15,2,16,0,11,5,1,14,15,10,4,9,6,2,16,1,14,15,10,4,9,6,1,14,15,10,4,9,6,1,7,3,1,
  0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,14,14]
private theorem hc_17_257 : checkStream 17 300 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,9,2],[14,3],[3],[6,4],[4],[5],[5],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,8,7,5,4,3],[13,12,11,10,9,8,6,5,4],[7,6,5,4],[7,5],[7,6,5],[7,6],[7,6],[7],[]] s_17_257 = some [] := by rfl
private lemma n_17_257 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,9,2],[14,3],[3],[6,4],[4],[5],[5],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,8,7,5,4,3],[13,12,11,10,9,8,6,5,4],[7,6,5,4],[7,5],[7,6,5],[7,6],[7,6],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_257

private lemma n_17_258 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,9,2],[3],[3],[6,4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,8,7,5,4,3],[6,5,4],[6,5,4],[5],[6,5],[6],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [8,9,10,11,12,13]) rfl (
    StepProof.sub (fun hs' => n_17_251 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_252 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_253 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_254 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_255 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_256 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_257 hcard hdegr hdeg3 hno hs')
    )    )    )    )    )    ))

private lemma n_17_259 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[9,2],[3],[3],[6,4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[8,7,5,4,3],[6,5,4],[6,5,4],[5],[5],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [10,11,12]) rfl (
    StepProof.c4 9 4 rfl (
    StepProof.c4 2 5 rfl (
    StepProof.c4 2 5 rfl (
    StepProof.nil (fun _ _ hs' => n_17_258 hcard hdegr hdeg3 hno hs')
    )    )    ))

private def s_17_260 : List Nat := [
  7,2,8,0,3,7,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,3,7,9,4,10,6,9,1,7,3,1,0,
  2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,8,14,1,8,3,1,0,2,6,1,8,3,1,0,2,
  5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,7,3,1,4,9,14,1,8,3,1,0,2,6,1,8,3,1,0,2,5,1,8,3,
  1,0,2,5,1,8,3,1,0,2,6,8,2,9,1,8,3,1,0,2,6,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,
  2,6,0,8,7,14,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,8,3,1,4,
  9,14,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,3,7,14,2,14,0,9,4,1,
  7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,8,15,2,15,0,9,4,1,8,3,1,0,2,5,1,8,3,1,
  0,2,5,1,8,3,1,0,2,6,0,9,14,1,8,3,1,0,2,6,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,
  6,1,8,3,1,4,9,14,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,8,14]
private theorem hc_17_260 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,10,2],[8,3],[7,3],[4],[6,4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,9,8,7,5,4,3],[6,5,4],[6,5,4],[6,5],[5],[6],[6],[]] s_17_260 = some [] := by rfl
private lemma n_17_260 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,10,2],[8,3],[7,3],[4],[6,4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,9,8,7,5,4,3],[6,5,4],[6,5,4],[6,5],[5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_260

private def s_17_261 : List Nat := [
  7,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,0,2,6,9,0,7,3,1,7,3,1,0,2,6,1,7,3,1,
  0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,14,0,7,3,0,9,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,
  7,3,1,0,2,6,15,1,14,7,9,4,1,3,1,14,9,7,3,1,4,2,15,0,11,5,1,14,7,9,4,10,6,8,2,8,1,3,1,4,
  9,14,15,1,3,7,14,15,11,5,0,10,6,1,3,1,4,9,14,15,1,3,1,4,9,14,15,1,3,7,14,15,11,5,1,3,7,9,4,10,
  6,1,3,1,4,9,14,15,2,15,1,14,7,9,4,10,6,8,2,8,1,3,7,14,15,12,5,1,3,1,4,9,14,15,0,10,6,1,3,1,
  4,9,14,15,1,3,7,14,15,12,5,1,3,1,4,9,14,15,1,3,7,9,4,10,6,1,3,1,4,9,14,15,1,14,7,9,4,10,6,15,
  14,0,7,3,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,9,14]
private theorem hc_17_261 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,10,2],[9,3],[3],[7,4],[6,4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,9,8,7,5,4,3],[8,6,5,4],[7,6,5,4],[6,5],[5],[6],[6],[]] s_17_261 = some [] := by rfl
private lemma n_17_261 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,10,2],[9,3],[3],[7,4],[6,4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,9,8,7,5,4,3],[8,6,5,4],[7,6,5,4],[6,5],[5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_261

private def s_17_262 : List Nat := [
  7,1,10,4,1,0,2,5,1,10,4,1,0,2,5,0,10,6,14,0,7,3,2,9,1,14,7,10,4,1,3,1,14,7,10,6,2,5,1,14,
  7,10,6,2,5,1,4,1,3,7,10,6,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,15,1,14,7,10,
  4,1,3,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,0,2,6,8,1,3,7,10,6,2,5,1,3,7,10,6,2,5,2,
  8,1,3,1,4,9,14,15,1,3,1,4,9,14,15,15,2,8,1,3,7,10,6,2,5,1,3,7,10,6,2,5,1,15,9,14,7,10,6,1,
  3,1,4,10,7,14,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,0,2,6,0,9,14,1,7,3,1,0,2,5,1,7,3,
  1,0,2,5,1,7,3,1,0,2,6,14,8,2,8,1,3,7,10,6,2,5,1,3,7,10,6,2,5,1,9,4,1,0,2,6,1,3,1,4,
  10,7,14,1,3,1,4,10,7,14,1,3,7,10,6,2,5,1,3,7,10,6,2,5,2,8,1,3,1,4,10,7,14,1,3,1,4,10,7,14,
  1,3,1,4,10,7,14,1,3,1,4,10,7,14]
private theorem hc_17_262 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,10,2],[10,3],[3],[4],[7,6,4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,9,8,7,5,4,3],[9,8,6,5,4],[7,6,5,4],[7,6,5],[5],[6],[6],[]] s_17_262 = some [] := by rfl
private lemma n_17_262 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,10,2],[10,3],[3],[4],[7,6,4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,9,8,7,5,4,3],[9,8,6,5,4],[7,6,5,4],[7,6,5],[5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_262

private def s_17_263 : List Nat := [
  7,0,11,5,2,8,1,3,7,13,6,10,4,1,3,7,11,5,2,6,0,3,7,1,3,7,13,6,2,5,0,3,7,8,10,1,6,13,7,3,
  1,4,1,6,2,0,1,3,7,1,4,1,3,7,11,5,1,6,2,0,1,3,7,1,6,2,0,1,3,8,1,6,2,0,1,3,8,12,1,5,
  11,7,3,1,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,1,5,2,0,1,3,8,1,5,2,0,1,3,8,1,5,2,0,1,4,10,
  11,0,7,3,2,8,1,3,1,0,2,5,11,1,3,7,11,5,2,6,1,3,1,4,9,11,5,1,3,7,11,5,2,6,0,3,7,8,10,1,
  4,1,0,2,5,11,1,4,1,3,7,11,5,1,4,9,11,5,2,6,1,6,2,0,1,3,7,1,4,9,11,7,3,8,1,4,9,11,7,3,
  8,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,5,2,0,1,3,7,14,0,7,3,2,14,0,9,4,1,7,
  3,1,0,2,5,1,7,3,1,0,2,6,0,7,11,10,1,6,2,5,11,7,3,1,6,2,5,11,7,14,1,4,1,3,7,11,5,2,13,1,
  6,2,5,11,7,3,0,10,4,1,10,4,1,0,2,5,1,10,4,1,3,7,11,1,6,2,5,11,7,14,1,4,1,0,2,5,11,1,6,2,
  5,11,7,14,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,11,14]
private theorem hc_17_263 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,10,2],[11,3],[3],[4],[6,4],[7,5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,9,8,7,5,4,3],[10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,5],[6],[6],[]] s_17_263 = some [] := by rfl
private lemma n_17_263 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,10,2],[11,3],[3],[4],[6,4],[7,5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,9,8,7,5,4,3],[10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,5],[6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_263

private def s_17_264 : List Nat := [
  7,2,8,1,3,7,13,6,10,4,1,3,7,12,5,2,6,1,3,7,13,6,2,5,0,3,7,0,3,7,8,10,1,6,13,7,3,1,4,1,
  4,1,3,7,12,5,1,6,2,0,1,3,7,1,6,2,0,1,3,7,1,6,2,0,1,3,8,1,6,2,0,1,3,8,11,1,5,12,7,3,
  1,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,1,5,2,0,1,3,8,1,5,2,0,1,3,8,1,5,2,0,1,4,10,12,0,7,
  3,2,8,1,3,1,0,2,5,12,1,3,7,12,5,2,6,1,3,1,4,9,12,5,1,3,7,12,5,2,6,0,3,7,8,10,1,4,1,0,
  2,5,12,1,4,1,3,7,12,5,1,4,9,12,5,2,6,1,6,2,0,1,3,7,1,4,9,12,7,3,8,1,4,9,12,7,3,8,1,7,
  3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,5,2,0,1,3,7,14,0,7,3,2,14,0,9,4,1,7,3,1,0,
  2,5,1,7,3,1,0,2,6,0,7,12,10,1,6,2,5,12,7,3,1,6,2,5,12,7,14,1,4,1,3,7,12,5,2,13,1,6,2,5,
  12,7,3,0,10,4,1,10,4,1,0,2,5,1,10,4,1,3,7,12,1,6,2,5,12,7,14,1,4,1,0,2,5,12,1,6,2,5,12,7,
  14,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,12,14]
private theorem hc_17_264 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,10,2],[12,3],[3],[4],[6,4],[5],[7,5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,9,8,7,5,4,3],[11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,5],[7,6],[6],[]] s_17_264 = some [] := by rfl
private lemma n_17_264 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,10,2],[12,3],[3],[4],[6,4],[5],[7,5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,9,8,7,5,4,3],[11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,5],[7,6],[6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_264

private def s_17_265 : List Nat := [
  7,8,1,3,7,13,6,10,4,2,8,1,3,7,13,6,2,5,1,3,7,13,6,2,5,0,3,7,0,3,7,13,1,6,10,8,3,1,4,1,
  7,3,1,0,2,5,1,7,3,1,0,2,5,1,6,2,0,1,3,7,1,6,2,0,1,3,8,14,2,9,1,14,7,13,6,2,5,1,14,7,
  13,6,2,5,1,14,7,13,6,10,8,1,4,1,0,2,6,13,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,4,10,8,0,
  7,13,1,3,7,13,6,2,5,1,3,7,13,6,2,5,0,3,7,0,3,7,8,13,2,10,0,6,13,1,4,9,13,6,2,5,1,4,9,13,
  6,2,5,1,6,2,0,1,3,7,1,4,9,13,7,3,8,1,4,9,13,7,3,8,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,
  3,1,0,2,5,1,6,2,0,1,3,7,1,6,2,0,1,3,8,1,6,2,0,1,3,8]
private theorem hc_17_265 : checkStream 17 300 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,10,2],[13,3],[3],[4],[6,4],[5],[5],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,9,8,7,5,4,3],[12,11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,5],[7,6],[7,6],[]] s_17_265 = some [] := by rfl
private lemma n_17_265 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,10,2],[13,3],[3],[4],[6,4],[5],[5],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,9,8,7,5,4,3],[12,11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,5],[7,6],[7,6],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_265

private def s_17_266 : List Nat := [
  7,14,0,7,3,2,14,0,9,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,15,0,7,3,0,7,14,1,
  7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,16,1,15,14,9,4,1,3,0,15,14,1,15,
  14,7,3,1,4,2,16,0,11,5,1,15,14,9,4,10,6,2,16,1,15,14,9,4,10,6,1,15,14,9,4,10,6,15,0,7,3,0,7,14,
  1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,14,1,7,3,1,0,2,6,1,7,
  3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,2,14,15,0,7,3,2,16,1,14,15,9,4,1,3,0,14,15,1,14,15,
  7,3,1,4,2,16,0,11,5,1,14,15,9,4,10,6,2,16,1,14,15,9,4,10,6,1,14,15,9,4,10,6,1,7,3,1,0,2,6,1,
  7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,14,14]
private theorem hc_17_266 : checkStream 17 300 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,10,2],[14,3],[3],[4],[6,4],[5],[5],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,9,8,7,5,4,3],[13,12,11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,5],[7,6],[7,6],[7],[]] s_17_266 = some [] := by rfl
private lemma n_17_266 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,10,2],[14,3],[3],[4],[6,4],[5],[5],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,9,8,7,5,4,3],[13,12,11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,5],[7,6],[7,6],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_266

private lemma n_17_267 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,10,2],[3],[3],[4],[6,4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,9,8,7,5,4,3],[6,5,4],[6,5,4],[6,5],[5],[6],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [8,9,10,11,12,13]) rfl (
    StepProof.sub (fun hs' => n_17_260 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_261 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_262 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_263 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_264 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_265 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_266 hcard hdegr hdeg3 hno hs')
    )    )    )    )    )    ))

private lemma n_17_268 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[10,2],[3],[3],[4],[6,4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[9,8,7,5,4,3],[6,5,4],[6,5,4],[6,5],[5],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [11,12]) rfl (
    StepProof.c4 2 5 rfl (
    StepProof.c4 2 5 rfl (
    StepProof.nil (fun _ _ hs' => n_17_267 hcard hdegr hdeg3 hno hs')
    )    ))

private def s_17_269 : List Nat := [
  8,0,3,7,2,9,0,7,8,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,10,1,8,
  3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,0,4,9,15,1,9,4,1,0,2,5,1,9,4,
  1,0,2,5,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,3,8,10,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,
  7,3,1,0,2,6,1,7,3,1,0,2,6,9,2,10,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,0,2,6,1,9,4,
  1,0,2,6,1,9,4,1,3,7,8,15,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,
  1,8,3,1,4,9,10,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,8,16,0,
  9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,3,7,8]
private theorem hc_17_269 : checkStream 17 300 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[9,8,3],[7,3],[7,4],[4],[5],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[6,5,4],[6,5,4],[6,5],[6,5],[6],[6],[],[]] s_17_269 = some [] := by rfl
private lemma n_17_269 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[9,8,3],[7,3],[7,4],[4],[5],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[6,5,4],[6,5,4],[6,5],[6,5],[6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_269

private def s_17_270 : List Nat := [
  8,2,9,0,8,7,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,10,1,7,3,1,0,
  2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,4,9,15,1,9,4,1,0,2,5,1,9,4,1,0,2,
  5,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,3,7,10,0,3,7,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,
  7,3,1,0,2,6,1,7,3,1,0,2,6,10,2,9,1,10,4,1,0,2,5,1,10,4,1,0,2,5,1,10,4,1,0,2,6,1,10,4,
  1,0,2,6,1,10,4,1,3,7,8,15,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,
  1,8,3,1,4,10,9,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,8,16,0,
  10,4,1,10,4,1,0,2,5,1,10,4,1,0,2,5,1,10,4,1,0,2,6,1,10,4,1,0,2,6,1,10,4,1,3,7,8]
private theorem hc_17_270 : checkStream 17 300 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[10,8,3],[7,3],[4],[7,4],[5],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[9,6,5,4],[6,5,4],[7,6,5],[6,5],[6],[6],[],[]] s_17_270 = some [] := by rfl
private lemma n_17_270 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[10,8,3],[7,3],[4],[7,4],[5],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[9,6,5,4],[6,5,4],[7,6,5],[6,5],[6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_270

private def s_17_271 : List Nat := [
  8,2,9,2,10,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,3,8,7,
  15,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,4,9,10,1,8,3,1,
  0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,0,8,7,16,0,9,4,1,9,4,1,0,2,5,1,9,
  4,1,0,2,5,1,9,4,1,0,2,6,1,9,4,1,0,2,6,1,9,4,1,3,8,7,2,10,2,9,1,10,4,1,0,2,5,1,10,4,
  1,0,2,5,1,10,4,1,0,2,6,1,10,4,1,0,2,6,1,10,4,1,3,8,7,15,1,7,3,1,0,2,5,1,7,3,1,0,2,5,
  1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,4,10,9,1,8,3,1,0,2,5,1,8,3,1,0,2,5,1,8,3,1,0,
  2,6,1,8,3,1,0,2,6,0,8,7,16,0,10,4,1,10,4,1,0,2,5,1,10,4,1,0,2,5,1,10,4,1,0,2,6,1,10,4,
  1,0,2,6,1,10,4,1,3,8,7,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,
  3,7,15,2,15,0,9,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,8,2,
  15,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,8,1,7,3,1,0,2,5,1,
  7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,8]
private theorem hc_17_271 : checkStream 17 300 16 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[15,8,3],[7,3],[4],[4],[5],[5],[6],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[14,13,12,11,10,9,6,5,4],[6,5,4],[7,6,5],[7,6,5],[7,6],[7,6],[7],[7],[]] s_17_271 = some [] := by rfl
private lemma n_17_271 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 16 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[15,8,3],[7,3],[4],[4],[5],[5],[6],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[14,13,12,11,10,9,6,5,4],[6,5,4],[7,6,5],[7,6,5],[7,6],[7,6],[7],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_271

private lemma n_17_272 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[8,3],[7,3],[4],[4],[5],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[6,5,4],[6,5,4],[6,5],[6,5],[6],[6],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [9,10,11,12,13,14]) rfl (
    StepProof.sub (fun hs' => n_17_269 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_270 hcard hdegr hdeg3 hno hs') (
    StepProof.c8 8 3 1 0 2 5 rfl (
    StepProof.c8 8 3 1 0 2 5 rfl (
    StepProof.c8 8 3 1 0 2 6 rfl (
    StepProof.c8 8 3 1 0 2 6 rfl (
    StepProof.nil (fun _ _ hs' => n_17_271 hcard hdegr hdeg3 hno hs')
    )    )    )    )    )    ))

private def s_17_273 : List Nat := [
  7,0,9,4,1,9,4,1,0,2,5,1,9,4,1,0,2,5,1,9,4,1,0,2,6,1,9,4,1,0,2,6,9,0,7,3,2,15,0,7,
  3,0,7,9,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,15,1,7,3,1,0,2,5,
  1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,15,0,7,3,0,9,4,1,7,3,1,0,2,5,1,7,3,1,
  0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,16,1,15,7,9,4,1,3,1,15,9,7,3,1,4,2,16,0,11,5,2,8,2,
  8,1,3,1,4,9,15,16,1,3,7,15,16,11,5,1,3,1,4,9,15,16,1,3,7,15,16,13,6,1,3,1,4,9,15,16,1,3,7,15,
  16,11,5,1,3,1,4,9,15,16,1,3,7,15,16,13,6,2,8,2,8,1,3,1,4,9,15,16,1,3,7,15,16,11,5,1,3,7,15,16,
  14,6,1,3,1,4,9,15,16,1,3,1,4,9,15,16,1,3,7,15,16,11,5,1,3,7,15,16,14,6,1,3,1,4,9,15,16,2,16,2,
  8,2,8,1,3,7,15,16,12,5,1,3,1,4,9,15,16,1,3,1,4,9,15,16,1,3,7,15,16,13,6,1,3,7,15,16,12,5,1,3,
  1,4,9,15,16,1,3,1,4,9,15,16,1,3,7,15,16,13,6,2,8,2,8,1,3,7,15,16,12,5,1,3,1,4,9,15,16,1,3,7,
  15,16,14,6,1,3,1,4,9,15,16,1,3,7,15,16,12,5,1,3,1,4,9,15,16,1,3,7,15,16,14,6,1,3,1,4,9,15,16,2,
  16,0,13,6,2,16,15,0,7,3,2,15,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,
  0,7,9,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,9]
private theorem hc_17_273 : checkStream 17 300 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[9,3],[3],[7,4],[4],[5],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[8,6,5,4],[7,6,5,4],[6,5],[6,5],[6],[6],[],[]] s_17_273 = some [] := by rfl
private lemma n_17_273 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[9,3],[3],[7,4],[4],[5],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[8,6,5,4],[7,6,5,4],[6,5],[6,5],[6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_273

private def s_17_274 : List Nat := [
  7,1,10,4,1,0,2,5,1,10,4,1,0,2,5,1,10,4,1,0,2,6,1,10,4,1,0,2,6,10,0,7,3,2,15,0,7,3,0,7,
  10,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,15,1,7,3,1,0,2,5,1,7,3,
  1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,15,0,7,3,0,10,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,
  1,7,3,1,0,2,6,1,7,3,1,0,2,6,16,1,15,7,10,4,1,3,1,15,10,7,3,1,4,2,16,0,11,5,2,8,2,8,1,3,
  1,4,10,15,16,1,3,7,15,16,11,5,1,3,1,4,10,15,16,1,3,7,15,16,13,6,1,3,1,4,10,15,16,1,3,7,15,16,11,5,
  1,3,1,4,10,15,16,1,3,7,15,16,13,6,2,8,2,8,1,3,1,4,10,15,16,1,3,7,15,16,11,5,1,3,7,15,16,14,6,1,
  3,1,4,10,15,16,1,3,1,4,10,15,16,1,3,7,15,16,11,5,1,3,7,15,16,14,6,1,3,1,4,10,15,16,2,16,2,8,2,8,
  1,3,7,15,16,12,5,1,3,1,4,10,15,16,1,3,1,4,10,15,16,1,3,7,15,16,13,6,1,3,7,15,16,12,5,1,3,1,4,10,
  15,16,1,3,1,4,10,15,16,1,3,7,15,16,13,6,2,8,2,8,1,3,7,15,16,12,5,1,3,1,4,10,15,16,1,3,7,15,16,14,
  6,1,3,1,4,10,15,16,1,3,7,15,16,12,5,1,3,1,4,10,15,16,1,3,7,15,16,14,6,1,3,1,4,10,15,16,2,16,0,13,
  6,2,16,15,0,7,3,2,15,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,10,
  1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,10]
private theorem hc_17_274 : checkStream 17 300 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[10,3],[3],[4],[7,4],[5],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[9,8,6,5,4],[7,6,5,4],[7,6,5],[6,5],[6],[6],[],[]] s_17_274 = some [] := by rfl
private lemma n_17_274 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[10,3],[3],[4],[7,4],[5],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[9,8,6,5,4],[7,6,5,4],[7,6,5],[6,5],[6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_274

private def s_17_275 : List Nat := [
  7,0,11,5,2,12,1,5,2,6,13,7,3,1,5,11,7,3,1,4,1,5,11,7,3,1,4,1,5,2,0,1,3,7,1,5,2,0,1,3,
  7,2,12,14,1,6,2,5,11,7,3,1,6,13,7,3,1,4,1,6,13,7,3,1,4,0,12,5,1,6,2,0,1,3,7,1,6,13,7,11,
  5,12,15,1,12,5,2,0,1,3,1,12,5,2,0,1,4,1,12,5,2,0,1,4,0,12,5,2,15,0,12,14,0,12,14,12,14,1,6,2,
  5,11,7,3,1,6,13,7,3,1,4,1,6,13,7,3,1,4,1,6,2,0,1,3,7,1,6,2,0,1,3,7,1,6,13,7,11,5,12,1,
  6,13,7,11,5,12,2,12,1,5,2,6,14,7,3,1,5,11,7,3,1,4,1,5,11,7,3,1,4,1,5,2,0,1,3,7,2,12,0,13,
  6,13,1,6,2,5,11,7,3,1,6,14,7,3,1,4,1,6,14,7,3,1,4,0,12,5,1,6,2,0,1,3,7,1,6,14,7,11,5,12,
  15,1,12,5,2,0,1,3,1,12,5,2,0,1,4,1,12,5,2,0,1,4,0,12,5,2,15,0,12,13,0,12,13,1,5,2,0,1,3,7,
  12,13,1,6,2,5,11,7,3,1,6,14,7,3,1,4,1,6,14,7,3,1,4,1,6,2,0,1,3,7,1,6,2,0,1,3,7,1,6,14,
  7,11,5,12,1,6,14,7,11,5,12,11,0,7,3,2,8,1,3,1,0,2,5,11,2,8,1,3,1,4,9,11,5,1,3,7,11,5,2,6,
  1,3,7,11,5,2,6,0,3,7,10,1,4,1,0,2,5,11,1,4,1,3,7,11,5,1,4,9,11,5,2,6,1,4,9,11,5,2,6,2,
  15,0,7,11,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,10,8,1,4,9,11,7,3,8,1,3,1,4,9,
  11,5,1,3,7,11,5,2,6,1,3,7,11,5,2,6,0,3,7,8,2,8,2,8,0,9,4,1,3,1,4,10,11,5,1,3,7,11,5,2,
  6,1,3,7,11,5,2,6,0,3,7,9,1,4,1,0,2,5,11,1,4,1,3,7,11,5,1,4,10,11,5,2,6,1,4,10,11,5,2,6,
  2,15,0,7,11,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,9,8,1,4,10,11,7,3,8,1,3,1,0,
  2,5,11,1,3,1,4,10,11,5,1,3,7,11,5,2,6,1,3,7,11,5,2,6,0,3,7,8,1,7,3,1,0,2,5,1,7,3,1,0,
  2,6,1,7,3,1,0,2,6,1,5,2,0,1,3,7,15,0,7,3,2,15,0,9,4,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,
  7,3,1,0,2,6,0,7,11,2,15,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,11,1,7,3,1,0,
  2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,11]
private theorem hc_17_275 : checkStream 17 300 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[11,3],[3],[4],[4],[7,5],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,6,5],[6],[6],[],[]] s_17_275 = some [] := by rfl
private lemma n_17_275 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[11,3],[3],[4],[4],[7,5],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,6,5],[6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_275

private def s_17_276 : List Nat := [
  7,2,11,1,5,2,6,13,7,3,1,5,12,7,3,1,4,1,5,12,7,3,1,4,1,5,2,0,1,3,7,1,5,2,0,1,3,7,2,11,
  14,1,6,2,5,12,7,3,1,6,13,7,3,1,4,1,6,13,7,3,1,4,0,11,5,1,6,2,0,1,3,7,1,6,13,7,12,5,11,15,
  1,11,5,2,0,1,3,1,11,5,2,0,1,4,1,11,5,2,0,1,4,0,11,5,2,15,0,11,14,0,11,14,11,14,1,6,2,5,12,7,
  3,1,6,13,7,3,1,4,1,6,13,7,3,1,4,1,6,2,0,1,3,7,1,6,2,0,1,3,7,1,6,13,7,12,5,11,1,6,13,7,
  12,5,11,2,11,1,5,2,6,14,7,3,1,5,12,7,3,1,4,1,5,12,7,3,1,4,1,5,2,0,1,3,7,2,11,0,13,6,13,1,
  6,2,5,12,7,3,1,6,14,7,3,1,4,1,6,14,7,3,1,4,0,11,5,1,6,2,0,1,3,7,1,6,14,7,12,5,11,15,1,11,
  5,2,0,1,3,1,11,5,2,0,1,4,1,11,5,2,0,1,4,0,11,5,2,15,0,11,13,0,11,13,1,5,2,0,1,3,7,11,13,1,
  6,2,5,12,7,3,1,6,14,7,3,1,4,1,6,14,7,3,1,4,1,6,2,0,1,3,7,1,6,2,0,1,3,7,1,6,14,7,12,5,
  11,1,6,14,7,12,5,11,12,0,7,3,2,8,1,3,1,0,2,5,12,2,8,1,3,1,4,9,12,5,1,3,7,12,5,2,6,1,3,7,
  12,5,2,6,0,3,7,10,1,4,1,0,2,5,12,1,4,1,3,7,12,5,1,4,9,12,5,2,6,1,4,9,12,5,2,6,2,15,0,7,
  12,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,10,8,1,4,9,12,7,3,8,1,3,1,4,9,12,5,1,
  3,7,12,5,2,6,1,3,7,12,5,2,6,0,3,7,8,2,8,2,8,0,9,4,1,3,1,4,10,12,5,1,3,7,12,5,2,6,1,3,
  7,12,5,2,6,0,3,7,9,1,4,1,0,2,5,12,1,4,1,3,7,12,5,1,4,10,12,5,2,6,1,4,10,12,5,2,6,2,15,0,
  7,12,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,9,8,1,4,10,12,7,3,8,1,3,1,0,2,5,12,
  1,3,1,4,10,12,5,1,3,7,12,5,2,6,1,3,7,12,5,2,6,0,3,7,8,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,
  7,3,1,0,2,6,1,5,2,0,1,3,7,15,0,7,3,2,15,0,9,4,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,
  0,2,6,0,7,12,2,15,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,12,1,7,3,1,0,2,5,1,
  7,3,1,0,2,6,1,7,3,1,0,2,6,0,7,12]
private theorem hc_17_276 : checkStream 17 300 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[12,3],[3],[4],[4],[5],[7,5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,6,5],[7,6],[6],[],[]] s_17_276 = some [] := by rfl
private lemma n_17_276 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[12,3],[3],[4],[4],[5],[7,5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,6,5],[7,6],[6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_276

private def s_17_277 : List Nat := [
  7,0,13,6,13,0,7,3,2,8,1,3,1,0,2,6,13,2,8,1,3,7,13,6,2,5,1,3,7,13,6,2,5,1,3,1,4,9,13,6,
  0,3,7,10,1,4,1,0,2,6,13,1,4,9,13,6,2,5,1,4,9,13,6,2,5,1,4,1,3,7,13,6,2,15,0,7,13,1,7,3,
  1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,10,8,1,4,9,13,7,3,8,1,3,7,13,6,2,5,1,3,7,13,6,
  2,5,1,3,1,4,9,13,6,0,3,7,8,2,8,2,8,0,9,4,1,3,7,13,6,2,5,1,3,7,13,6,2,5,1,3,1,4,10,13,
  6,0,3,7,9,1,4,1,0,2,6,13,1,4,10,13,6,2,5,1,4,10,13,6,2,5,1,4,1,3,7,13,6,2,15,0,7,13,1,7,
  3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,9,8,1,4,10,13,7,3,8,1,3,1,0,2,6,13,1,3,7,13,
  6,2,5,1,3,7,13,6,2,5,1,3,1,4,10,13,6,0,3,7,8,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,
  2,6,1,6,2,0,1,3,7,15,0,7,3,2,15,0,9,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,
  7,13,2,15,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,13,1,7,3,1,0,2,5,1,7,3,1,0,
  2,5,1,7,3,1,0,2,6,0,7,13]
private theorem hc_17_277 : checkStream 17 300 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[13,3],[3],[4],[4],[5],[5],[7,6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[12,11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,6,5],[7,6],[7,6],[],[]] s_17_277 = some [] := by rfl
private lemma n_17_277 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[13,3],[3],[4],[4],[5],[5],[7,6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[12,11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,6,5],[7,6],[7,6],[],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_277

private def s_17_278 : List Nat := [
  7,14,0,7,3,2,8,1,3,1,0,2,6,14,2,8,1,3,7,14,6,2,5,1,3,7,14,6,2,5,1,3,1,4,9,14,6,0,3,7,
  10,1,4,1,0,2,6,14,1,4,9,14,6,2,5,1,4,9,14,6,2,5,1,4,1,3,7,14,6,2,15,0,7,14,1,7,3,1,0,2,
  5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,10,8,1,4,9,14,7,3,8,1,3,7,14,6,2,5,1,3,7,14,6,2,5,1,
  3,1,4,9,14,6,0,3,7,8,2,8,2,8,0,9,4,1,3,7,14,6,2,5,1,3,7,14,6,2,5,1,3,1,4,10,14,6,0,3,
  7,9,1,4,1,0,2,6,14,1,4,10,14,6,2,5,1,4,10,14,6,2,5,1,4,1,3,7,14,6,2,15,0,7,14,1,7,3,1,0,
  2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,9,8,1,4,10,14,7,3,8,1,3,1,0,2,6,14,1,3,7,14,6,2,5,
  1,3,7,14,6,2,5,1,3,1,4,10,14,6,0,3,7,8,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,
  6,2,0,1,3,7,15,0,7,3,2,15,0,9,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,14,2,
  15,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,0,7,14,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,
  7,3,1,0,2,6,0,7,14]
private theorem hc_17_278 : checkStream 17 300 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[14,3],[3],[4],[4],[5],[5],[6],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[13,12,11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,6,5],[7,6],[7,6],[7],[]] s_17_278 = some [] := by rfl
private lemma n_17_278 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[14,3],[3],[4],[4],[5],[5],[6],[7,6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[13,12,11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,6,5],[7,6],[7,6],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_278

private def s_17_279 : List Nat := [
  7,15,0,7,3,2,15,0,9,4,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,6,2,16,
  0,7,3,0,7,15,2,8,1,3,1,4,10,16,15,1,3,1,4,9,15,16,2,11,1,8,3,7,16,10,4,1,8,3,7,15,9,4,1,8,
  3,1,0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,2,12,1,8,3,7,16,10,4,1,8,3,7,15,9,4,1,8,3,1,0,
  2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,2,8,0,13,6,2,8,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,
  1,0,2,6,1,7,3,1,0,2,6,2,15,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,2,
  6,2,16,0,7,3,2,8,1,3,1,4,10,15,16,1,3,1,4,9,16,15,2,11,1,8,3,7,15,10,4,1,8,3,7,16,9,4,1,8,
  3,1,0,2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,2,12,1,8,3,7,15,10,4,1,8,3,7,16,9,4,1,8,3,1,0,
  2,5,1,8,3,1,0,2,6,1,8,3,1,0,2,6,2,8,0,13,6,2,8,0,7,15,1,7,3,1,0,2,5,1,7,3,1,0,2,5,
  1,7,3,1,0,2,6,1,7,3,1,0,2,6,1,7,3,1,0,2,5,1,7,3,1,0,2,5,1,7,3,1,0,2,6,1,7,3,1,0,
  2,6,2,15]
private theorem hc_17_279 : checkStream 17 300 16 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[15,3],[3],[4],[4],[5],[5],[6],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[14,13,12,11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,6,5],[7,6],[7,6],[7],[7],[]] s_17_279 = some [] := by rfl
private lemma n_17_279 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 16 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[15,3],[3],[4],[4],[5],[5],[6],[6],[7]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[14,13,12,11,10,9,8,6,5,4],[7,6,5,4],[7,6,5],[7,6,5],[7,6],[7,6],[7],[7],[]]) : False :=
  (sound_mutual hcard hdegr hdeg3 hno 300).1 _ _ _ _ _ f hs hc_17_279

private lemma n_17_280 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 15 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[14,13,2],[3],[3],[4],[4],[5],[5],[6],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[6,5,4],[6,5,4],[6,5],[6,5],[6],[6],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 7) (by omega) (by decide) (cs := [8,9,10,11,12,13,14]) rfl (
    StepProof.sub (fun hs' => n_17_272 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_273 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_274 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_275 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_276 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_277 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_278 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_279 hcard hdegr hdeg3 hno hs')
    )    )    )    )    )    )    ))

private lemma n_17_281 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 14 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[13,2],[3],[3],[4],[4],[5],[5],[6]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[12,11,10,9,8,7,5,4,3],[6,5,4],[6,5,4],[6,5],[6,5],[6],[6],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_280 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_282 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 13 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[12,11,2],[2],[3],[3],[4],[4],[5],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[5,4,3],[5,4],[5,4],[5],[5],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 6) (by omega) (by decide) (cs := [7,8,9,10,11,12]) rfl (
    StepProof.sub (fun hs' => n_17_239 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_250 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_259 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_268 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 2 5 rfl (
    StepProof.c4 2 5 rfl (
    StepProof.nil (fun _ _ hs' => n_17_281 hcard hdegr hdeg3 hno hs')
    )    )    )    )    )    ))

private lemma n_17_283 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 12 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[11,2],[2],[3],[3],[4],[4],[5]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[10,9,8,7,6,4,3],[5,4,3],[5,4],[5,4],[5],[5],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_282 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_284 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 11 [[2,1],[4,3,0],[6,5,0],[8,7,1],[10,9,1],[2],[2],[3],[3],[4],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[4,3],[4,3],[4],[4],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 5) (by omega) (by decide) (cs := [6,7,8,9,10]) rfl (
    StepProof.sub (fun hs' => n_17_136 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_170 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_192 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_204 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_216 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_283 hcard hdegr hdeg3 hno hs')
    )    )    )    )    ))

private lemma n_17_285 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 10 [[2,1],[4,3,0],[6,5,0],[8,7,1],[9,1],[2],[2],[3],[3],[4]] [[],[2],[4,3,1],[6,5,4,2],[8,7,6,5,3,2],[4,3],[4,3],[4],[4],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_284 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_286 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 9 [[2,1],[4,3,0],[6,5,0],[8,7,1],[1],[2],[2],[3],[3]] [[],[2],[4,3,1],[6,5,4,2],[3,2],[3],[3],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 4) (by omega) (by decide) (cs := [5,6,7,8]) rfl (
    StepProof.sub (fun hs' => n_17_105 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_118 hcard hdegr hdeg3 hno hs') (
    StepProof.c4 1 3 rfl (
    StepProof.c4 1 3 rfl (
    StepProof.nil (fun _ _ hs' => n_17_285 hcard hdegr hdeg3 hno hs')
    )    )    )    ))

private lemma n_17_287 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 8 [[2,1],[4,3,0],[6,5,0],[7,1],[1],[2],[2],[3]] [[],[2],[4,3,1],[6,5,4,2],[3,2],[3],[3],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_286 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_288 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 7 [[2,1],[4,3,0],[6,5,0],[1],[1],[2],[2]] [[],[2],[4,3,1],[2],[2],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 3) (by omega) (by decide) (cs := [4,5,6]) rfl (
    StepProof.sub (fun hs' => n_17_60 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_76 hcard hdegr hdeg3 hno hs') (
    StepProof.sub (fun hs' => n_17_92 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_287 hcard hdegr hdeg3 hno hs')
    )    )    ))

private lemma n_17_289 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 6 [[2,1],[4,3,0],[5,0],[1],[1],[2]] [[],[2],[4,3,1],[2],[2],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 2) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_288 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_290 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 5 [[2,1],[4,3,0],[0],[1],[1]] [[],[2],[1],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 2) (by omega) (by decide) (cs := [3,4]) rfl (
    StepProof.c4 0 1 rfl (
    StepProof.c4 0 1 rfl (
    StepProof.nil (fun _ _ hs' => n_17_289 hcard hdegr hdeg3 hno hs')
    )    ))

private lemma n_17_291 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 4 [[2,1],[3,0],[0],[1]] [[],[2],[1],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 1) (by omega) (by decide) (cs := []) rfl (
    StepProof.nil (fun _ _ hs' => n_17_290 hcard hdegr hdeg3 hno hs')
)

private lemma n_17_292 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 3 [[2,1],[0],[0]] [[],[],[]]) : False :=
  sound_branch hcard hdegr hdeg3 hno hs (u := 1) (by omega) (by decide) (cs := [2]) rfl (
    StepProof.sub (fun hs' => n_17_27 hcard hdegr hdeg3 hno hs') (
    StepProof.nil (fun _ _ hs' => n_17_291 hcard hdegr hdeg3 hno hs')
    ))

private lemma root_17 {V : Type} [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : V} {f : Nat → V}
    (hcard : Fintype.card V = 17) (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hs : ValidState G r 17 f 3 [[2,1],[0],[0]] [[],[],[]]) : False :=
  n_17_292 hcard hdegr hdeg3 hno hs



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

theorem solve_leaf1_n17 {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V)
    (h16 : 16 < Fintype.card V) (h18 : Fintype.card V ≤ 18)
    (hdegr : G.degree r = 2) (hdeg3 : ∀ x, x ≠ r → G.degree x = 3)
    (hodd : Odd (Fintype.card V)) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  by_contra hno
  have h17 : Fintype.card V = 17 := by
    rcases hodd with ⟨k, hk⟩; omega
  obtain ⟨f, hs⟩ := init_validState (N := 17) (G := G) (r := r) (by omega) hdegr
  exact root_17 h17 hdegr hdeg3 hno hs

end Leaf1Cert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V G _ _ r h16 h18 hdegr _ _ _ _ _ hdeg3 hodd
  exact Leaf1Cert.solve_leaf1_n17 G r h16 h18 hdegr hdeg3 hodd
