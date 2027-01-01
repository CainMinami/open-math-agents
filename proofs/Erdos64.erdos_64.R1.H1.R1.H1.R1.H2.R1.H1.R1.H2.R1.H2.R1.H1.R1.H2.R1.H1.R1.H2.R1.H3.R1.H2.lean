import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

namespace H2Proof

def HaarGoal (Q : Type) [Group Q] [Fintype Q] (a b : Q) : Prop :=
  ∃ (l : ℕ) (θ : Bool) (U : Bool → Bool × Q) (W : Fin 3 → ℕ → Bool × Q),
    1 ≤ l ∧ l ≤ 4 ∧ (θ = false → 2 ≤ l) ∧
    Function.Injective U ∧
    (∀ e, W e 0 = U (![false,false,!θ] e)) ∧
    (∀ e, W e (2 ^ l) = U (![true,θ,true] e)) ∧
    (∀ e i, i < 2 ^ l →
      (SimpleGraph.fromRel (fun u v : Bool × Q =>
        u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))).Adj
        (W e i) (W e (i+1))) ∧
    (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
    (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
      W e i = W d j → e = d ∧ i = j)

lemma haarGoal_to_exists {Q : Type} [Group Q] [Fintype Q] {a b : Q} (h : HaarGoal Q a b) :
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A)
        (l : ℕ) (θ : Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 1 ≤ l ∧ l ≤ 4 ∧ (θ = false → 2 ≤ l) ∧
      Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧
      (∀ e, W e (2 ^ l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = f a * u.2 ∨ v.2 = f b * u.2))).Adj
          (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j) := by
  rcases h with ⟨l, θ, U, W, hl1, hl4, hθ, hU, hW0, hW1, hWe, hWa, hWs⟩
  exact ⟨Q, inferInstance, inferInstance, MonoidHom.id Q, l, θ, U, W,
    Function.surjective_id, hl1, hl4, hθ, hU, hW0, hW1, hWe, hWa, hWs⟩

lemma haarGoal_swap {Q : Type} [Group Q] [Fintype Q] {a b : Q} (h : HaarGoal Q b a) :
    HaarGoal Q a b := by
  rcases h with ⟨l, θ, U, W, hl1, hl4, hθ, hU, hW0, hW1, hWe, hWa, hWs⟩
  refine ⟨l, θ, U, W, hl1, hl4, hθ, hU, hW0, hW1, ?_, hWa, hWs⟩
  intro e i hi
  have hadj := hWe e i hi
  rw [SimpleGraph.fromRel_adj] at hadj ⊢
  refine ⟨hadj.1, ?_⟩
  rcases hadj.2 with ⟨h1, h2, h3 | h3 | h3⟩ | ⟨h1, h2, h3 | h3 | h3⟩
  · exact Or.inl ⟨h1, h2, Or.inl h3⟩
  · exact Or.inl ⟨h1, h2, Or.inr (Or.inr h3)⟩
  · exact Or.inl ⟨h1, h2, Or.inr (Or.inl h3)⟩
  · exact Or.inr ⟨h1, h2, Or.inl h3⟩
  · exact Or.inr ⟨h1, h2, Or.inr (Or.inr h3)⟩
  · exact Or.inr ⟨h1, h2, Or.inr (Or.inl h3)⟩

lemma haarGoal_shift {Q : Type} [Group Q] [Fintype Q] {a b : Q}
    (h : HaarGoal Q (a⁻¹ * b) a⁻¹) : HaarGoal Q a b := by
  rcases h with ⟨l, θ, U, W, hl1, hl4, hθ, hU, hW0, hW1, hWe, hWa, hWs⟩
  let φ : Bool × Q → Bool × Q := fun p => (p.1, if p.1 then a * p.2 else p.2)
  have hφ : Function.Injective φ := by
    intro ⟨s1, g1⟩ ⟨s2, g2⟩ heq
    simp only [φ, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hg⟩
    cases s1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hg; subst hg; rfl
    · simp only [↓reduceIte, mul_right_inj] at hg; subst hg; rfl
  refine ⟨l, θ, φ ∘ U, fun e i => φ (W e i), hl1, hl4, hθ, hφ.comp hU,
    fun e => by simp [hW0], fun e => by simp [hW1], ?_,
    fun e i h0 hi c heq => hWa e i h0 hi c (hφ heq),
    fun e i h0 hi d j h0' hj heq => hWs e i h0 hi d j h0' hj (hφ heq)⟩
  intro e i hi
  have hadj := hWe e i hi
  rw [SimpleGraph.fromRel_adj] at hadj ⊢
  refine ⟨fun heq => hadj.1 (hφ heq), ?_⟩
  rcases hadj.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left
    refine ⟨h1, h2, ?_⟩
    simp only [φ, h1, h2, Bool.false_eq_true, ↓reduceIte]
    rcases h3 with h3 | h3 | h3
    · right; left; rw [h3]
    · right; right; rw [h3]; group
    · left; rw [h3]; group
  · right
    refine ⟨h1, h2, ?_⟩
    simp only [φ, h1, h2, Bool.false_eq_true, ↓reduceIte]
    rcases h3 with h3 | h3 | h3
    · right; left; rw [h3]
    · right; right; rw [h3]; group
    · left; rw [h3]; group

structure Witness (α : Type) where
  l : ℕ
  θ : Bool
  u0 : α
  u1 : α
  p0 : List α
  p1 : List α
  p2 : List α

def Witness.path {α : Type} (w : Witness α) (e : Fin 3) : List α :=
  match e with
  | ⟨0, _⟩ => w.p0
  | ⟨1, _⟩ => w.p1
  | ⟨2, _⟩ => w.p2

def Witness.U {α : Type} (w : Witness α) (c : Bool) : α :=
  if c then w.u1 else w.u0

def allAdj {α : Type} (edge : α → α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => edge x y && allAdj edge (y :: rest)

def checkWitnessStruct {α : Type} [DecidableEq α] (edge : α → α → Bool) (w : Witness α) : Bool :=
  let L := 2 ^ w.l
  (1 ≤ w.l) && (w.l ≤ 4) && (w.θ || 2 ≤ w.l) &&
  (w.p0.length == L + 1) && (w.p1.length == L + 1) && (w.p2.length == L + 1) &&
  (w.p0.head? == some w.u0) && (w.p0.getLast? == some w.u1) &&
  (w.p1.head? == some w.u0) && (w.p1.getLast? == some (w.U w.θ)) &&
  (w.p2.head? == some (w.U (!w.θ))) && (w.p2.getLast? == some w.u1) &&
  allAdj edge w.p0 && allAdj edge w.p1 && allAdj edge w.p2

def Witness.allVerts {α : Type} (w : Witness α) : List α :=
  [w.u0, w.u1] ++ w.p0.tail.dropLast ++ w.p1.tail.dropLast ++ w.p2.tail.dropLast

def listNodupBool {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNodupBool xs

lemma listNodupBool_iff {α : Type} [DecidableEq α] (l : List α) :
    listNodupBool l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [listNodupBool]
  | cons x xs ih =>
    simp [listNodupBool, ih, List.nodup_cons]

lemma allAdj_getElem {α : Type} (edge : α → α → Bool) (l : List α)
    (h : allAdj edge l = true) (i : ℕ) (hi : i + 1 < l.length) :
    edge l[i] l[i + 1] = true := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases xs with
    | nil => simp at hi
    | cons y ys =>
      simp only [allAdj, Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ j => exact ih h.2 j (by simpa using hi)

lemma getElem_mem_tail_dropLast {α : Type} (l : List α) (i : ℕ) (h0 : 0 < i) (hi : i + 1 < l.length) :
    l[i] = (l.tail.dropLast)[i - 1]'(by simp; omega) := by
  cases l with
  | nil => simp at hi
  | cons x xs =>
    cases i with
    | zero => omega
    | succ j =>
      simp only [List.tail_cons, Nat.add_sub_cancel]
      rw [List.getElem_dropLast]
      rfl

lemma lift_witness {Q : Type} [Group Q] [Fintype Q] {a b : Q} {α : Type} [DecidableEq α]
    (edge : α → α → Bool) (embed : α → Bool × Q) (w : Witness α)
    (hstruct : checkWitnessStruct edge w = true)
    (hnodup : (w.allVerts.map embed).Nodup)
    (hedge : ∀ u v, edge u v = true →
      (SimpleGraph.fromRel (fun p q : Bool × Q =>
        p.1 = false ∧ q.1 = true ∧ (q.2 = p.2 ∨ q.2 = a * p.2 ∨ q.2 = b * p.2))).Adj
        (embed u) (embed v)) :
    HaarGoal Q a b := by
  simp only [checkWitnessStruct, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hstruct
  rcases hstruct with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl1, hl4⟩, hθ⟩, hlen0⟩, hlen1⟩, hlen2⟩,
    hh0⟩, hl0⟩, hh1⟩, hl1'⟩, hh2⟩, hl2⟩, ha0⟩, ha1⟩, ha2⟩
  have hlen : ∀ e : Fin 3, (w.path e).length = 2 ^ w.l + 1 := by
    intro e; fin_cases e <;> assumption
  have hpos : ∀ e : Fin 3, 0 < (w.path e).length := fun e => by rw [hlen e]; exact Nat.succ_pos _
  let U : Bool → Bool × Q := fun c => embed (w.U c)
  let W : Fin 3 → ℕ → Bool × Q := fun e i =>
    embed ((w.path e).getD i w.u0)
  have hgetD : ∀ e i (hi : i < (w.path e).length), (w.path e).getD i w.u0 = (w.path e)[i] := by
    intro e i hi; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hflat : w.allVerts = [w.u0, w.u1] ++ w.p0.tail.dropLast ++ w.p1.tail.dropLast ++ w.p2.tail.dropLast := rfl
  rw [hflat] at hnodup
  have hnodup' : ([embed w.u0, embed w.u1] ++
      (w.p0.tail.dropLast.map embed ++ (w.p1.tail.dropLast.map embed ++ w.p2.tail.dropLast.map embed))).Nodup := by
    simpa [List.map_append, List.append_assoc] using hnodup
  rw [List.nodup_append] at hnodup'
  rcases hnodup' with ⟨hU_nd, hInt_nd, hDisj⟩
  have hU_ne : embed w.u0 ≠ embed w.u1 := by
    simpa [List.nodup_cons] using hU_nd
  have hInt_nd' := hInt_nd
  rw [List.nodup_append] at hInt_nd'
  rcases hInt_nd' with ⟨hP0_nd, hP12_nd, hD0_12⟩
  rw [List.nodup_append] at hP12_nd
  rcases hP12_nd with ⟨hP1_nd, hP2_nd, hD1_2⟩
  have hθ' : w.θ = false → 2 ≤ w.l := by
    intro h; rcases hθ with h1 | h2
    · rw [h] at h1; exact Bool.noConfusion h1
    · exact h2
  refine ⟨w.l, w.θ, U, W, hl1, hl4, hθ', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c1 c2 heq
    cases c1 <;> cases c2
    · rfl
    · exact absurd heq hU_ne
    · exact absurd heq.symm hU_ne
    · rfl
  · intro e
    simp only [W, U, hgetD e 0 (hpos e)]
    have hhead : some ((w.path e)[0]'(hpos e)) = (w.path e).head? := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (hpos e)]
    have heq : (w.path e)[0]'(hpos e) = w.U (![false, false, !w.θ] e) := by
      apply Option.some.inj
      rw [hhead]
      fin_cases e
      · simpa [Witness.path, Witness.U] using hh0
      · simpa [Witness.path, Witness.U] using hh1
      · simpa [Witness.path] using hh2
    rw [heq]
  · intro e
    have hlt : 2 ^ w.l < (w.path e).length := by rw [hlen e]; exact Nat.lt_succ_self _
    simp only [W, U, hgetD e (2 ^ w.l) hlt]
    have hlast : some ((w.path e)[2 ^ w.l]'hlt) = (w.path e).getLast? := by
      rw [List.getLast?_eq_getElem?]
      have hlen_sub : (w.path e).length - 1 = 2 ^ w.l := by rw [hlen e, Nat.add_sub_cancel]
      rw [hlen_sub, List.getElem?_eq_getElem hlt]
    have heq : (w.path e)[2 ^ w.l]'hlt = w.U (![true, w.θ, true] e) := by
      apply Option.some.inj
      rw [hlast]
      fin_cases e
      · simpa [Witness.path, Witness.U] using hl0
      · simpa [Witness.path] using hl1'
      · simpa [Witness.path, Witness.U] using hl2
    rw [heq]
  · intro e i hi
    have hi1 : i + 1 < (w.path e).length := by rw [hlen e]; omega
    have hi0 : i < (w.path e).length := by omega
    simp only [W, hgetD e i hi0, hgetD e (i + 1) hi1]
    apply hedge
    fin_cases e
    · exact allAdj_getElem edge w.p0 ha0 i hi1
    · exact allAdj_getElem edge w.p1 ha1 i hi1
    · exact allAdj_getElem edge w.p2 ha2 i hi1
  · intro e i h0 hi c heq
    have hi1 : i + 1 < (w.path e).length := by rw [hlen e]; omega
    have hi0 : i < (w.path e).length := by omega
    simp only [W, U, hgetD e i hi0] at heq
    have hmemU : embed (w.U c) ∈ [embed w.u0, embed w.u1] := by
      cases c <;> simp [Witness.U]
    have hmemI : embed ((w.path e)[i]'hi0) ∈
        (w.p0.tail.dropLast.map embed ++ (w.p1.tail.dropLast.map embed ++ w.p2.tail.dropLast.map embed)) := by
      rw [getElem_mem_tail_dropLast (w.path e) i h0 hi1]
      fin_cases e
      · exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem _))
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem _)))
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem _)))
    rw [heq] at hmemI
    exact hDisj _ hmemU _ hmemI rfl
  · intro e i h0 hi d j h0' hj heq
    have hi1 : i + 1 < (w.path e).length := by rw [hlen e]; omega
    have hi0 : i < (w.path e).length := by omega
    have hj1 : j + 1 < (w.path d).length := by rw [hlen d]; omega
    have hj0 : j < (w.path d).length := by omega
    simp only [W, hgetD e i hi0, hgetD d j hj0] at heq
    rw [getElem_mem_tail_dropLast (w.path e) i h0 hi1,
        getElem_mem_tail_dropLast (w.path d) j h0' hj1] at heq
    have hidx : ∀ (L : List α) (hnd : (L.map embed).Nodup) (x y : ℕ)
        (hx : x < L.length) (hy : y < L.length),
        embed L[x] = embed L[y] → x = y := by
      intro L hnd x y hx hy h
      have h' : (L.map embed)[x]'(by simpa using hx) = (L.map embed)[y]'(by simpa using hy) := by
        simpa using h
      exact (List.Nodup.getElem_inj_iff hnd).mp h'
    fin_cases e <;> fin_cases d
    · have := hidx _ hP0_nd (i - 1) (j - 1) (by simp [hlen0]; omega) (by simp [hlen0]; omega) heq
      exact ⟨rfl, by omega⟩
    · exfalso; exact hD0_12 _ (List.mem_map_of_mem (List.getElem_mem _)) _
        (List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem _))) heq
    · exfalso; exact hD0_12 _ (List.mem_map_of_mem (List.getElem_mem _)) _
        (List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem _))) heq
    · exfalso; exact hD0_12 _ (List.mem_map_of_mem (List.getElem_mem _)) _
        (List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem _))) heq.symm
    · have := hidx _ hP1_nd (i - 1) (j - 1) (by simp [hlen1]; omega) (by simp [hlen1]; omega) heq
      exact ⟨rfl, by omega⟩
    · exfalso; exact hD1_2 _ (List.mem_map_of_mem (List.getElem_mem _)) _
        (List.mem_map_of_mem (List.getElem_mem _)) heq
    · exfalso; exact hD0_12 _ (List.mem_map_of_mem (List.getElem_mem _)) _
        (List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem _))) heq.symm
    · exfalso; exact hD1_2 _ (List.mem_map_of_mem (List.getElem_mem _)) _
        (List.mem_map_of_mem (List.getElem_mem _)) heq.symm
    · have := hidx _ hP2_nd (i - 1) (j - 1) (by simp [hlen2]; omega) (by simp [hlen2]; omega) heq
      exact ⟨rfl, by omega⟩

/-! ### Part 1: Case B -/

abbrev V2N := Bool × ℕ × ℕ × ℕ

def strip2EdgeMod (m : ℕ) (u v : V2N) : Bool :=
  let dir (p q : V2N) : Bool :=
    (!p.1) && q.1 &&
    ((p.2.1 == q.2.1 && p.2.2.1 == q.2.2.1 && p.2.2.2 == q.2.2.2) ||
     (p.2.1 == 0 && q.2.1 == 0 && (p.2.2.1 + 1) % m == q.2.2.1 && p.2.2.2 == q.2.2.2) ||
     (p.2.1 == 1 && q.2.1 == 1 && p.2.2.1 == q.2.2.1 && (p.2.2.2 + 1) % m == q.2.2.2) ||
     (p.2.1 == 0 && q.2.1 == 1 && p.2.2.1 == q.2.2.1 && p.2.2.2 == q.2.2.2))
  dir u v || dir v u

def checkCaseB (m : ℕ) (tmax : ℕ) (w : Witness V2N) : Bool :=
  checkWitnessStruct (strip2EdgeMod m) w &&
  listNodupBool w.allVerts &&
  w.allVerts.all (fun v => v.2.1 < 2 && v.2.2.1 < m && v.2.2.2 < tmax)

lemma pow_mod_eq {Q : Type} [Group Q] (x : Q) (m : ℕ) (hm : orderOf x = m) (n : ℕ) :
    x ^ (n % m) = x ^ n := by
  have h := pow_mod_orderOf x n
  rw [hm] at h
  exact h

lemma pow_eq_pow_lt {Q : Type} [Group Q] {x : Q} {m r1 r2 : ℕ}
    (hm : orderOf x = m) (hr1 : r1 < m) (hr2 : r2 < m) (h : x ^ r1 = x ^ r2) : r1 = r2 := by
  have hmod : r1 ≡ r2 [MOD orderOf x] := pow_eq_pow_iff_modEq.mp h
  rw [hm] at hmod
  change r1 % m = r2 % m at hmod
  rw [Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hmod
  exact hmod

lemma strip2EdgeMod_adj {Q : Type} [Group Q] {a b : Q} {N : Subgroup Q}
    (hN_norm : N.Normal) (hN_comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v)
    (haN : a ∈ N) {m : ℕ} (hm : orderOf a = m)
    {u v : V2N} (h : strip2EdgeMod m u v = true) :
    let c := b⁻¹ * a * b
    let emb : V2N → Bool × Q := fun p => (p.1, b ^ p.2.1 * a ^ p.2.2.1 * c ^ p.2.2.2)
    (SimpleGraph.fromRel (fun p q : Bool × Q =>
      p.1 = false ∧ q.1 = true ∧ (q.2 = p.2 ∨ q.2 = a * p.2 ∨ q.2 = b * p.2))).Adj
      (emb u) (emb v) := by
  intro c emb
  have hcN : c ∈ N := by
    have h1 := hN_norm.conj_mem a haN b⁻¹
    simpa [c, mul_assoc] using h1
  have hac : Commute a c := hN_comm a haN c hcN
  have hord_c : orderOf c = m := by
    rw [← hm]; simpa [c, MulAut.conj_apply] using (MulAut.conj b⁻¹).orderOf_eq a
  have hdir : ∀ p q : V2N,
      ((!p.1) && q.1 &&
        ((p.2.1 == q.2.1 && p.2.2.1 == q.2.2.1 && p.2.2.2 == q.2.2.2) ||
         (p.2.1 == 0 && q.2.1 == 0 && (p.2.2.1 + 1) % m == q.2.2.1 && p.2.2.2 == q.2.2.2) ||
         (p.2.1 == 1 && q.2.1 == 1 && p.2.2.1 == q.2.2.1 && (p.2.2.2 + 1) % m == q.2.2.2) ||
         (p.2.1 == 0 && q.2.1 == 1 && p.2.2.1 == q.2.2.1 && p.2.2.2 == q.2.2.2))) = true →
      (emb p).1 = false ∧ (emb q).1 = true ∧
        ((emb q).2 = (emb p).2 ∨ (emb q).2 = a * (emb p).2 ∨ (emb q).2 = b * (emb p).2) := by
    intro ⟨sp, s1, r1, t1⟩ ⟨sq, s2, r2, t2⟩ hd
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hd
    rcases hd with ⟨⟨hsp, hsq⟩, ((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, hr⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, ht⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
    · exact ⟨hsp, hsq, Or.inl rfl⟩
    · refine ⟨hsp, hsq, Or.inr (Or.inl ?_)⟩
      simp only [emb, pow_zero, one_mul, ← hr, pow_mod_eq a m hm, pow_succ']
      rw [mul_assoc]
    · refine ⟨hsp, hsq, Or.inr (Or.inl ?_)⟩
      dsimp only [emb]
      rw [pow_one, ← ht, pow_mod_eq c m hord_c]
      have hab : a * b = b * c := by simp [c, mul_assoc]
      calc b * a ^ r1 * c ^ (t1 + 1)
          = b * a ^ r1 * (c * c ^ t1) := by rw [pow_succ']
        _ = b * (a ^ r1 * c) * c ^ t1 := by group
        _ = b * (c * a ^ r1) * c ^ t1 := by rw [(hac.pow_left r1).eq]
        _ = (b * c) * a ^ r1 * c ^ t1 := by group
        _ = (a * b) * a ^ r1 * c ^ t1 := by rw [hab]
        _ = a * (b * a ^ r1 * c ^ t1) := by group
    · refine ⟨hsp, hsq, Or.inr (Or.inr ?_)⟩
      simp only [emb, pow_zero, pow_one, one_mul, mul_assoc]
  simp only [strip2EdgeMod, Bool.or_eq_true] at h
  rw [SimpleGraph.fromRel_adj]
  rcases h with h1 | h2
  · have h' := hdir u v h1
    refine ⟨fun heq => by have := congrArg Prod.fst heq; simp [h'.1, h'.2.1] at this, Or.inl h'⟩
  · have h' := hdir v u h2
    refine ⟨fun heq => by have := congrArg Prod.fst heq; simp [h'.1, h'.2.1] at this, Or.inr h'⟩

lemma caseB_embed_inj {Q : Type} [Group Q] {a b : Q} {N : Subgroup Q}
    (hN_norm : N.Normal) (_hN_comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v)
    (haN : a ∈ N) (hbN : b ∉ N) {m tmax : ℕ} (hm : orderOf a = m)
    (hc_not : b⁻¹ * a * b ∉ Subgroup.zpowers a)
    (hbound : tmax = 2 ∨ (Nat.Prime m ∧ tmax = m)) :
    let c := b⁻¹ * a * b
    let emb : V2N → Bool × Q := fun p => (p.1, b ^ p.2.1 * a ^ p.2.2.1 * c ^ p.2.2.2)
    ∀ p q : V2N, p.2.1 < 2 → p.2.2.1 < m → p.2.2.2 < tmax →
      q.2.1 < 2 → q.2.2.1 < m → q.2.2.2 < tmax →
      emb p = emb q → p = q := by
  have : N.Normal := hN_norm
  intro c emb ⟨s1, k1, r1, t1⟩ ⟨s2, k2, r2, t2⟩ hk1 hr1 ht1 hk2 hr2 ht2 heq
  simp only [emb, Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, hg⟩
  have hcN : c ∈ N := by simpa [c, mul_assoc] using hN_norm.conj_mem a haN b⁻¹
  have hk_eq : k1 = k2 := by
    have hq := congrArg (QuotientGroup.mk' N) hg
    have ha1 : QuotientGroup.mk' N a = 1 := (QuotientGroup.eq_one_iff a).mpr haN
    have hc1 : QuotientGroup.mk' N c = 1 := (QuotientGroup.eq_one_iff c).mpr hcN
    have hb1 : QuotientGroup.mk' N b ≠ 1 := fun h => hbN ((QuotientGroup.eq_one_iff b).mp h)
    simp only [map_mul, map_pow, ha1, hc1, one_pow, mul_one] at hq
    interval_cases k1 <;> interval_cases k2
    · rfl
    · exfalso; simp only [pow_zero, pow_one] at hq; exact hb1 hq.symm
    · exfalso; simp only [pow_zero, pow_one] at hq; exact hb1 hq
    · rfl
  subst hk_eq
  rw [mul_assoc, mul_assoc, mul_right_inj] at hg
  have hct : c ^ ((t1 : ℤ) - t2) ∈ Subgroup.zpowers a := by
    refine ⟨(r2 : ℤ) - r1, ?_⟩
    have hg' : (a ^ (r1 : ℤ)) * (c ^ (t1 : ℤ)) = (a ^ (r2 : ℤ)) * (c ^ (t2 : ℤ)) := by
      simpa [zpow_natCast] using hg
    dsimp only
    rw [zpow_sub, zpow_sub]
    calc a ^ (r2 : ℤ) * (a ^ (r1 : ℤ))⁻¹
        = (a ^ (r1 : ℤ))⁻¹ * a ^ (r2 : ℤ) := (Commute.zpow_zpow_self a _ _).inv_left.symm.eq
      _ = c ^ (t1 : ℤ) * (c ^ (t2 : ℤ))⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc]
          have hmul := congrArg (fun x => x * (c ^ (t2 : ℤ))⁻¹) hg'
          simp only [mul_assoc, mul_inv_cancel, mul_one] at hmul
          rw [← mul_assoc] at hmul
          exact hmul.symm
  have ht_eq : t1 = t2 := by
    rcases hbound with rfl | ⟨hprime, htmax⟩
    · interval_cases t1 <;> interval_cases t2
      · rfl
      · exfalso
        have hct' : c⁻¹ ∈ Subgroup.zpowers a := by simpa using hct
        exact hc_not (by simpa using (Subgroup.zpowers a).inv_mem hct')
      · exfalso
        have hct' : c ∈ Subgroup.zpowers a := by simpa using hct
        exact hc_not hct'
      · rfl
    · by_contra hne
      have hord_c : orderOf c = m := by rw [← hm]; simpa [c, MulAut.conj_apply] using (MulAut.conj b⁻¹).orderOf_eq a
      have hdvd_not : ¬ ((m : ℤ) ∣ (t1 : ℤ) - t2) := by
        intro ⟨q, hq⟩
        have h1 : (t1 : ℤ) - t2 ≠ 0 := by omega
        have hlt1 : t1 < m := by simpa [htmax] using ht1
        have hlt2 : t2 < m := by simpa [htmax] using ht2
        have h2 : |(t1 : ℤ) - t2| < (m : ℤ) := by rw [abs_lt]; constructor <;> omega
        have hq0 : q ≠ 0 := fun h0 => h1 (by simp [h0] at hq; exact hq)
        have hqm : (m : ℤ) ≤ |(t1 : ℤ) - t2| := by
          rw [hq, abs_mul, abs_of_nonneg (Int.natCast_nonneg m)]
          have : (1 : ℤ) ≤ |q| := Int.one_le_abs hq0
          nlinarith
        omega
      have hcop : IsCoprime ((t1 : ℤ) - t2) (m : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        have hdvd := Nat.gcd_dvd_right ((t1 : ℤ) - t2).natAbs m
        rcases (Nat.dvd_prime hprime).mp hdvd with h1 | hm_dvd
        · exact h1
        · exfalso
          have := Nat.gcd_dvd_left ((t1 : ℤ) - t2).natAbs m
          rw [hm_dvd] at this
          exact hdvd_not (Int.natCast_dvd.mpr this)
      rcases hcop with ⟨u, v, huv⟩
      have hc_in : c ∈ Subgroup.zpowers a := by
        have h1 : (c ^ ((t1 : ℤ) - t2)) ^ u ∈ Subgroup.zpowers a := (Subgroup.zpowers a).zpow_mem hct u
        have h2 : c ^ ((m : ℤ) * v) = 1 := by
          rw [zpow_mul, zpow_natCast, ← hord_c, pow_orderOf_eq_one, one_zpow]
        have h3 : c = (c ^ ((t1 : ℤ) - t2)) ^ u * c ^ ((m : ℤ) * v) := by
          rw [← zpow_mul, ← zpow_add]
          have : ((t1 : ℤ) - t2) * u + (m : ℤ) * v = 1 := by linarith
          rw [this, zpow_one]
        rw [h3, h2, mul_one]; exact h1
      exact hc_not hc_in
  subst ht_eq
  rw [mul_left_inj] at hg
  have hr_eq : r1 = r2 := pow_eq_pow_lt hm hr1 hr2 hg
  subst hr_eq; rfl

lemma lift_caseB {Q : Type} [Group Q] [Fintype Q] {a b : Q} {N : Subgroup Q}
    (hN_norm : N.Normal) (hN_comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v)
    (haN : a ∈ N) (hbN : b ∉ N) {m tmax : ℕ} (hm : orderOf a = m)
    (hc_not : b⁻¹ * a * b ∉ Subgroup.zpowers a)
    (hbound : tmax = 2 ∨ (Nat.Prime m ∧ tmax = m))
    (w : Witness V2N) (hok : checkCaseB m tmax w = true) :
    HaarGoal Q a b := by
  simp only [checkCaseB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hstruct, hnd⟩, hall⟩
  rw [listNodupBool_iff] at hnd
  let c := b⁻¹ * a * b
  let emb : V2N → Bool × Q := fun p => (p.1, b ^ p.2.1 * a ^ p.2.2.1 * c ^ p.2.2.2)
  have hmap_nd : (w.allVerts.map emb).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    intro p hp q hq heq
    have hp' := hall p hp
    have hq' := hall q hq
    exact caseB_embed_inj hN_norm hN_comm haN hbN hm hc_not hbound p q
      hp'.1.1 hp'.1.2 hp'.2 hq'.1.1 hq'.1.2 hq'.2 heq
  exact lift_witness (strip2EdgeMod m) emb w hstruct hmap_nd
    (fun u v huv => strip2EdgeMod_adj hN_norm hN_comm haN hm huv)

def wCaseB_3 : Witness V2N := { l := 3, θ := true, u0 := (false, 0, 0, 0), u1 := (false, 0, 1, 1), p0 := [(false, 0, 0, 0), (true, 0, 0, 0), (false, 0, 2, 0), (true, 1, 2, 0), (false, 1, 2, 0), (true, 1, 2, 1), (false, 0, 2, 1), (true, 0, 2, 1), (false, 0, 1, 1)], p1 := [(false, 0, 0, 0), (true, 0, 1, 0), (false, 0, 1, 0), (true, 1, 1, 0), (false, 1, 1, 2), (true, 1, 1, 2), (false, 1, 1, 1), (true, 1, 1, 1), (false, 0, 1, 1)], p2 := [(false, 0, 0, 0), (true, 1, 0, 0), (false, 1, 0, 2), (true, 1, 0, 2), (false, 1, 0, 1), (true, 1, 0, 1), (false, 0, 0, 1), (true, 0, 1, 1), (false, 0, 1, 1)] }
lemma wCaseB_3_ok : checkCaseB 3 3 wCaseB_3 = true := by decide
def wCaseB_5 : Witness V2N := { l := 4, θ := true, u0 := (false, 0, 0, 0), u1 := (false, 0, 4, 1), p0 := [(false, 0, 0, 0), (true, 0, 0, 0), (false, 0, 4, 0), (true, 0, 4, 0), (false, 0, 3, 0), (true, 0, 3, 0), (false, 0, 2, 0), (true, 1, 2, 0), (false, 1, 2, 0), (true, 1, 2, 1), (false, 0, 2, 1), (true, 0, 2, 1), (false, 0, 1, 1), (true, 0, 1, 1), (false, 0, 0, 1), (true, 0, 0, 1), (false, 0, 4, 1)], p1 := [(false, 0, 0, 0), (true, 0, 1, 0), (false, 0, 1, 0), (true, 1, 1, 0), (false, 1, 1, 0), (true, 1, 1, 1), (false, 1, 1, 1), (true, 1, 1, 2), (false, 0, 1, 2), (true, 0, 1, 2), (false, 0, 0, 2), (true, 0, 0, 2), (false, 0, 4, 2), (true, 1, 4, 2), (false, 1, 4, 1), (true, 1, 4, 1), (false, 0, 4, 1)], p2 := [(false, 0, 0, 0), (true, 1, 0, 0), (false, 1, 0, 4), (true, 1, 0, 4), (false, 0, 0, 4), (true, 0, 0, 4), (false, 0, 4, 4), (true, 0, 4, 4), (false, 0, 3, 4), (true, 1, 3, 4), (false, 1, 3, 4), (true, 1, 3, 0), (false, 1, 3, 0), (true, 1, 3, 1), (false, 0, 3, 1), (true, 0, 4, 1), (false, 0, 4, 1)] }
lemma wCaseB_5_ok : checkCaseB 5 5 wCaseB_5 = true := by decide
def wCaseB_7 : Witness V2N := { l := 4, θ := true, u0 := (false, 0, 0, 0), u1 := (false, 0, 1, 1), p0 := [(false, 0, 0, 0), (true, 0, 0, 0), (false, 0, 6, 0), (true, 0, 6, 0), (false, 0, 5, 0), (true, 0, 5, 0), (false, 0, 4, 0), (true, 0, 4, 0), (false, 0, 3, 0), (true, 0, 3, 0), (false, 0, 2, 0), (true, 1, 2, 0), (false, 1, 2, 0), (true, 1, 2, 1), (false, 0, 2, 1), (true, 0, 2, 1), (false, 0, 1, 1)], p1 := [(false, 0, 0, 0), (true, 0, 1, 0), (false, 0, 1, 0), (true, 1, 1, 0), (false, 1, 1, 6), (true, 1, 1, 6), (false, 1, 1, 5), (true, 1, 1, 5), (false, 1, 1, 4), (true, 1, 1, 4), (false, 1, 1, 3), (true, 1, 1, 3), (false, 1, 1, 2), (true, 1, 1, 2), (false, 1, 1, 1), (true, 1, 1, 1), (false, 0, 1, 1)], p2 := [(false, 0, 0, 0), (true, 1, 0, 0), (false, 1, 0, 0), (true, 1, 0, 1), (false, 1, 0, 1), (true, 1, 0, 2), (false, 0, 0, 2), (true, 0, 0, 2), (false, 0, 6, 2), (true, 1, 6, 2), (false, 1, 6, 1), (true, 1, 6, 1), (false, 0, 6, 1), (true, 0, 0, 1), (false, 0, 0, 1), (true, 0, 1, 1), (false, 0, 1, 1)] }
lemma wCaseB_7_ok : checkCaseB 7 7 wCaseB_7 = true := by decide
def wCaseB_9 : Witness V2N := { l := 4, θ := false, u0 := (false, 0, 0, 0), u1 := (false, 0, 4, 0), p0 := [(false, 0, 0, 0), (true, 0, 1, 0), (false, 0, 1, 0), (true, 0, 2, 0), (false, 0, 2, 0), (true, 1, 2, 0), (false, 1, 2, 0), (true, 1, 2, 1), (false, 0, 2, 1), (true, 0, 3, 1), (false, 0, 3, 1), (true, 1, 3, 1), (false, 1, 3, 0), (true, 1, 3, 0), (false, 0, 3, 0), (true, 0, 4, 0), (false, 0, 4, 0)], p1 := [(false, 0, 0, 0), (true, 0, 0, 0), (false, 0, 8, 0), (true, 0, 8, 0), (false, 0, 7, 0), (true, 1, 7, 0), (false, 1, 7, 0), (true, 1, 7, 1), (false, 0, 7, 1), (true, 0, 8, 1), (false, 0, 8, 1), (true, 0, 0, 1), (false, 0, 0, 1), (true, 1, 0, 1), (false, 1, 0, 0), (true, 1, 0, 0), (false, 0, 0, 0)], p2 := [(false, 0, 4, 0), (true, 0, 5, 0), (false, 0, 5, 0), (true, 0, 6, 0), (false, 0, 6, 0), (true, 1, 6, 0), (false, 1, 6, 0), (true, 1, 6, 1), (false, 0, 6, 1), (true, 0, 6, 1), (false, 0, 5, 1), (true, 0, 5, 1), (false, 0, 4, 1), (true, 1, 4, 1), (false, 1, 4, 0), (true, 1, 4, 0), (false, 0, 4, 0)] }
lemma wCaseB_9_ok : checkCaseB 9 2 wCaseB_9 = true := by decide
def wCaseB_11 : Witness V2N := { l := 4, θ := false, u0 := (false, 0, 0, 0), u1 := (false, 0, 6, 1), p0 := [(false, 0, 0, 0), (true, 0, 1, 0), (false, 0, 1, 0), (true, 0, 2, 0), (false, 0, 2, 0), (true, 0, 3, 0), (false, 0, 3, 0), (true, 0, 4, 0), (false, 0, 4, 0), (true, 0, 5, 0), (false, 0, 5, 0), (true, 1, 5, 0), (false, 1, 5, 0), (true, 1, 5, 1), (false, 0, 5, 1), (true, 0, 6, 1), (false, 0, 6, 1)], p1 := [(false, 0, 0, 0), (true, 0, 0, 0), (false, 0, 10, 0), (true, 0, 10, 0), (false, 0, 9, 0), (true, 1, 9, 0), (false, 1, 9, 0), (true, 1, 9, 1), (false, 0, 9, 1), (true, 0, 10, 1), (false, 0, 10, 1), (true, 0, 0, 1), (false, 0, 0, 1), (true, 1, 0, 1), (false, 1, 0, 0), (true, 1, 0, 0), (false, 0, 0, 0)], p2 := [(false, 0, 6, 1), (true, 0, 7, 1), (false, 0, 7, 1), (true, 0, 8, 1), (false, 0, 8, 1), (true, 1, 8, 1), (false, 1, 8, 0), (true, 1, 8, 0), (false, 0, 8, 0), (true, 0, 8, 0), (false, 0, 7, 0), (true, 0, 7, 0), (false, 0, 6, 0), (true, 1, 6, 0), (false, 1, 6, 0), (true, 1, 6, 1), (false, 0, 6, 1)] }
lemma wCaseB_11_ok : checkCaseB 11 2 wCaseB_11 = true := by decide

lemma solve_caseB {Q : Type} [Group Q] [Fintype Q] {a b : Q} {N : Subgroup Q}
    (hodd : Odd (Nat.card Q)) (hnc : ¬ Commute a b)
    (hN_norm : N.Normal) (hN_comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v)
    (haN : a ∈ N) (hbN : b ∉ N) (hord_lt : orderOf a < 13)
    (hc_not : b⁻¹ * a * b ∉ Subgroup.zpowers a) :
    HaarGoal Q a b := by
  have ha1 : a ≠ 1 := fun h => hnc (by rw [h]; exact Commute.one_left b)
  have hord_ne1 : orderOf a ≠ 1 := fun h => ha1 (orderOf_eq_one_iff.mp h)
  have hord_odd : Odd (orderOf a) := by
    rw [Nat.card_eq_fintype_card] at hodd
    exact hodd.of_dvd_nat orderOf_dvd_card
  have hm_cases : orderOf a = 3 ∨ orderOf a = 5 ∨ orderOf a = 7 ∨ orderOf a = 9 ∨ orderOf a = 11 := by
    rcases hord_odd with ⟨k, hk⟩; omega
  rcases hm_cases with hm | hm | hm | hm | hm
  · exact lift_caseB hN_norm hN_comm haN hbN hm hc_not (Or.inr ⟨by decide, rfl⟩) wCaseB_3 wCaseB_3_ok
  · exact lift_caseB hN_norm hN_comm haN hbN hm hc_not (Or.inr ⟨by decide, rfl⟩) wCaseB_5 wCaseB_5_ok
  · exact lift_caseB hN_norm hN_comm haN hbN hm hc_not (Or.inr ⟨by decide, rfl⟩) wCaseB_7 wCaseB_7_ok
  · exact lift_caseB hN_norm hN_comm haN hbN hm hc_not (Or.inl rfl) wCaseB_9 wCaseB_9_ok
  · exact lift_caseB hN_norm hN_comm haN hbN hm hc_not (Or.inl rfl) wCaseB_11 wCaseB_11_ok

/-! ### Part 2: Case A (metacyclic) -/

abbrev V2I := Bool × ℕ × ℤ × ℤ

def strip2EdgeInt (u v : V2I) : Bool :=
  let dir (p q : V2I) : Bool :=
    (!p.1) && q.1 &&
    ((p.2.1 == q.2.1 && p.2.2.1 == q.2.2.1 && p.2.2.2 == q.2.2.2) ||
     (p.2.1 == 0 && q.2.1 == 0 && p.2.2.1 + 1 == q.2.2.1 && p.2.2.2 == q.2.2.2) ||
     (p.2.1 == 1 && q.2.1 == 1 && p.2.2.1 == q.2.2.1 && p.2.2.2 + 1 == q.2.2.2) ||
     (p.2.1 == 0 && q.2.1 == 1 && p.2.2.1 == q.2.2.1 && p.2.2.2 == q.2.2.2))
  dir u v || dir v u

lemma strip2EdgeInt_adj {Q : Type} [Group Q] {a b : Q} {k : ℕ}
    (hconj : b⁻¹ * a * b = a ^ k)
    {u v : V2I} (h : strip2EdgeInt u v = true) :
    let emb : V2I → Bool × Q := fun p => (p.1, b ^ p.2.1 * a ^ (p.2.2.1 + (k : ℤ) * p.2.2.2))
    (SimpleGraph.fromRel (fun p q : Bool × Q =>
      p.1 = false ∧ q.1 = true ∧ (q.2 = p.2 ∨ q.2 = a * p.2 ∨ q.2 = b * p.2))).Adj
      (emb u) (emb v) := by
  intro emb
  have hab : a * b = b * a ^ (k : ℤ) := by
    rw [zpow_natCast, ← hconj]; group
  have hdir : ∀ p q : V2I,
      ((!p.1) && q.1 &&
        ((p.2.1 == q.2.1 && p.2.2.1 == q.2.2.1 && p.2.2.2 == q.2.2.2) ||
         (p.2.1 == 0 && q.2.1 == 0 && p.2.2.1 + 1 == q.2.2.1 && p.2.2.2 == q.2.2.2) ||
         (p.2.1 == 1 && q.2.1 == 1 && p.2.2.1 == q.2.2.1 && p.2.2.2 + 1 == q.2.2.2) ||
         (p.2.1 == 0 && q.2.1 == 1 && p.2.2.1 == q.2.2.1 && p.2.2.2 == q.2.2.2))) = true →
      (emb p).1 = false ∧ (emb q).1 = true ∧
        ((emb q).2 = (emb p).2 ∨ (emb q).2 = a * (emb p).2 ∨ (emb q).2 = b * (emb p).2) := by
    intro ⟨sp, s1, r1, t1⟩ ⟨sq, s2, r2, t2⟩ hd
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hd
    rcases hd with ⟨⟨hsp, hsq⟩, ((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, hr⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, ht⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
    · exact ⟨hsp, hsq, Or.inl rfl⟩
    · refine ⟨hsp, hsq, Or.inr (Or.inl ?_)⟩
      simp only [emb, pow_zero, one_mul, ← hr]
      have : r1 + 1 + (k : ℤ) * t1 = 1 + (r1 + (k : ℤ) * t1) := by ring
      rw [this, zpow_add, zpow_one]
    · refine ⟨hsp, hsq, Or.inr (Or.inl ?_)⟩
      simp only [emb, pow_one, ← ht]
      have : r1 + (k : ℤ) * (t1 + 1) = (k : ℤ) + (r1 + (k : ℤ) * t1) := by ring
      rw [this, zpow_add, ← mul_assoc, ← hab, mul_assoc]
    · refine ⟨hsp, hsq, Or.inr (Or.inr ?_)⟩
      simp only [emb, pow_zero, pow_one, one_mul]
  simp only [strip2EdgeInt, Bool.or_eq_true] at h
  rw [SimpleGraph.fromRel_adj]
  rcases h with h1 | h2
  · have h' := hdir u v h1
    refine ⟨fun heq => by have := congrArg Prod.fst heq; simp [h'.1, h'.2.1] at this, Or.inl h'⟩
  · have h' := hdir v u h2
    refine ⟨fun heq => by have := congrArg Prod.fst heq; simp [h'.1, h'.2.1] at this, Or.inr h'⟩

def evalMeta (m k : ℕ) (p : V2I) : Bool × ℕ × ℤ :=
  (p.1, p.2.1, (p.2.2.1 + (k : ℤ) * p.2.2.2) % (m : ℤ))

def checkMetaW (m k : ℕ) (w : Witness V2I) : Bool :=
  listNodupBool (w.allVerts.map (evalMeta m k))

lemma lift_meta_W {Q : Type} [Group Q] [Fintype Q] {a b : Q} {N : Subgroup Q}
    [N.Normal] (haN : a ∈ N) (hbN : b ∉ N) {m k : ℕ} (hm : orderOf a = m)
    (hconj : b⁻¹ * a * b = a ^ k)
    (w : Witness V2I)
    (hstruct : checkWitnessStruct strip2EdgeInt w = true)
    (hcoset : w.allVerts.all (fun p => p.2.1 < 2) = true)
    (hnd : (w.allVerts.map (evalMeta m k)).Nodup) :
    HaarGoal Q a b := by
  let emb : V2I → Bool × Q := fun p => (p.1, b ^ p.2.1 * a ^ (p.2.2.1 + (k : ℤ) * p.2.2.2))
  have hall := List.all_eq_true.mp hcoset
  have hmap_nd : (w.allVerts.map emb).Nodup := by
    have hnd0 : w.allVerts.Nodup := List.Nodup.of_map (evalMeta m k) hnd
    rw [List.nodup_map_iff_inj_on hnd0]
    intro p hp q hq heq
    apply (List.nodup_map_iff_inj_on hnd0).mp hnd p hp q hq
    rcases p with ⟨s1, k1, r1, t1⟩
    rcases q with ⟨s2, k2, r2, t2⟩
    simp only [emb, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hg⟩
    have hk1 : k1 < 2 := by simpa using hall _ hp
    have hk2 : k2 < 2 := by simpa using hall _ hq
    have hk_eq : k1 = k2 := by
      have hq' := congrArg (QuotientGroup.mk' N) hg
      have ha1 : QuotientGroup.mk' N a = 1 := (QuotientGroup.eq_one_iff a).mpr haN
      have hb1 : QuotientGroup.mk' N b ≠ 1 := fun h => hbN ((QuotientGroup.eq_one_iff b).mp h)
      simp only [map_mul, map_pow, map_zpow, ha1, one_zpow, mul_one] at hq'
      interval_cases k1 <;> interval_cases k2
      · rfl
      · exfalso; simp only [pow_zero, pow_one] at hq'; exact hb1 hq'.symm
      · exfalso; simp only [pow_zero, pow_one] at hq'; exact hb1 hq'
      · rfl
    subst hk_eq
    rw [mul_right_inj] at hg
    have hmod : (r1 + (k : ℤ) * t1) % (m : ℤ) = (r2 + (k : ℤ) * t2) % (m : ℤ) := by
      have hdvd : ((orderOf a : ℕ) : ℤ) ∣ (r1 + (k : ℤ) * t1) - (r2 + (k : ℤ) * t2) := by
        rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, hg, mul_inv_cancel]
      rw [hm] at hdvd
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
    simp [evalMeta, hmod]
  exact lift_witness strip2EdgeInt emb w hstruct hmap_nd
    (fun u v huv => strip2EdgeInt_adj hconj huv)

def metaW1 : Witness V2I := { l := 4, θ := false, u0 := (false, 0, 0, 0), u1 := (false, 0, 8, 0), p0 := [(false, 0, 0, 0), (true, 0, 1, 0), (false, 0, 1, 0), (true, 0, 2, 0), (false, 0, 2, 0), (true, 0, 3, 0), (false, 0, 3, 0), (true, 0, 4, 0), (false, 0, 4, 0), (true, 0, 5, 0), (false, 0, 5, 0), (true, 0, 6, 0), (false, 0, 6, 0), (true, 0, 7, 0), (false, 0, 7, 0), (true, 0, 8, 0), (false, 0, 8, 0)], p1 := [(false, 0, 0, 0), (true, 0, 0, 0), (false, 0, (-1 : ℤ), 0), (true, 0, (-1 : ℤ), 0), (false, 0, (-2 : ℤ), 0), (true, 1, (-2 : ℤ), 0), (false, 1, (-2 : ℤ), 0), (true, 1, (-2 : ℤ), 1), (false, 0, (-2 : ℤ), 1), (true, 0, (-1 : ℤ), 1), (false, 0, (-1 : ℤ), 1), (true, 0, 0, 1), (false, 0, 0, 1), (true, 1, 0, 1), (false, 1, 0, 0), (true, 1, 0, 0), (false, 0, 0, 0)], p2 := [(false, 0, 8, 0), (true, 0, 9, 0), (false, 0, 9, 0), (true, 0, 10, 0), (false, 0, 10, 0), (true, 1, 10, 0), (false, 1, 10, 0), (true, 1, 10, 1), (false, 0, 10, 1), (true, 0, 10, 1), (false, 0, 9, 1), (true, 0, 9, 1), (false, 0, 8, 1), (true, 1, 8, 1), (false, 1, 8, 0), (true, 1, 8, 0), (false, 0, 8, 0)] }
lemma metaW1_struct : checkWitnessStruct strip2EdgeInt metaW1 = true := by decide
lemma metaW1_coset : metaW1.allVerts.all (fun p => p.2.1 < 2) = true := by decide
def metaW2 : Witness V2I := { l := 4, θ := false, u0 := (true, 1, 0, 0), u1 := (true, 1, 0, 8), p0 := [(true, 1, 0, 0), (false, 1, 0, 0), (true, 1, 0, 1), (false, 1, 0, 1), (true, 1, 0, 2), (false, 1, 0, 2), (true, 1, 0, 3), (false, 1, 0, 3), (true, 1, 0, 4), (false, 1, 0, 4), (true, 1, 0, 5), (false, 1, 0, 5), (true, 1, 0, 6), (false, 1, 0, 6), (true, 1, 0, 7), (false, 1, 0, 7), (true, 1, 0, 8)], p1 := [(true, 1, 0, 0), (false, 1, 0, (-1 : ℤ)), (true, 1, 0, (-1 : ℤ)), (false, 1, 0, (-2 : ℤ)), (true, 1, 0, (-2 : ℤ)), (false, 0, 0, (-2 : ℤ)), (true, 0, 1, (-2 : ℤ)), (false, 0, 1, (-2 : ℤ)), (true, 1, 1, (-2 : ℤ)), (false, 1, 1, (-2 : ℤ)), (true, 1, 1, (-1 : ℤ)), (false, 1, 1, (-1 : ℤ)), (true, 1, 1, 0), (false, 0, 1, 0), (true, 0, 1, 0), (false, 0, 0, 0), (true, 1, 0, 0)], p2 := [(true, 1, 0, 8), (false, 0, 0, 8), (true, 0, 1, 8), (false, 0, 1, 8), (true, 1, 1, 8), (false, 1, 1, 8), (true, 1, 1, 9), (false, 1, 1, 9), (true, 1, 1, 10), (false, 0, 1, 10), (true, 0, 1, 10), (false, 0, 0, 10), (true, 1, 0, 10), (false, 1, 0, 9), (true, 1, 0, 9), (false, 1, 0, 8), (true, 1, 0, 8)] }
lemma metaW2_struct : checkWitnessStruct strip2EdgeInt metaW2 = true := by decide
lemma metaW2_coset : metaW2.allVerts.all (fun p => p.2.1 < 2) = true := by decide
def metaW3 : Witness V2I := { l := 4, θ := false, u0 := (false, 0, 0, 0), u1 := (false, 0, 4, 3), p0 := [(false, 0, 0, 0), (true, 0, 1, 0), (false, 0, 1, 0), (true, 0, 2, 0), (false, 0, 2, 0), (true, 0, 3, 0), (false, 0, 3, 0), (true, 1, 3, 0), (false, 1, 3, 0), (true, 1, 3, 1), (false, 1, 3, 1), (true, 1, 3, 2), (false, 1, 3, 2), (true, 1, 3, 3), (false, 0, 3, 3), (true, 0, 4, 3), (false, 0, 4, 3)], p1 := [(false, 0, 0, 0), (true, 0, 0, 0), (false, 0, (-1 : ℤ), 0), (true, 0, (-1 : ℤ), 0), (false, 0, (-2 : ℤ), 0), (true, 1, (-2 : ℤ), 0), (false, 1, (-2 : ℤ), 0), (true, 1, (-2 : ℤ), 1), (false, 0, (-2 : ℤ), 1), (true, 0, (-1 : ℤ), 1), (false, 0, (-1 : ℤ), 1), (true, 0, 0, 1), (false, 0, 0, 1), (true, 1, 0, 1), (false, 1, 0, 0), (true, 1, 0, 0), (false, 0, 0, 0)], p2 := [(false, 0, 4, 3), (true, 0, 5, 3), (false, 0, 5, 3), (true, 0, 6, 3), (false, 0, 6, 3), (true, 1, 6, 3), (false, 1, 6, 3), (true, 1, 6, 4), (false, 0, 6, 4), (true, 0, 6, 4), (false, 0, 5, 4), (true, 0, 5, 4), (false, 0, 4, 4), (true, 1, 4, 4), (false, 1, 4, 3), (true, 1, 4, 3), (false, 0, 4, 3)] }
lemma metaW3_struct : checkWitnessStruct strip2EdgeInt metaW3 = true := by decide
lemma metaW3_coset : metaW3.allVerts.all (fun p => p.2.1 < 2) = true := by decide
def metaW4 : Witness V2I := { l := 4, θ := false, u0 := (false, 0, 4, 0), u1 := (false, 0, 0, 3), p0 := [(false, 0, 4, 0), (true, 0, 4, 0), (false, 0, 3, 0), (true, 0, 3, 0), (false, 0, 2, 0), (true, 0, 2, 0), (false, 0, 1, 0), (true, 1, 1, 0), (false, 1, 1, 0), (true, 1, 1, 1), (false, 1, 1, 1), (true, 1, 1, 2), (false, 1, 1, 2), (true, 1, 1, 3), (false, 0, 1, 3), (true, 0, 1, 3), (false, 0, 0, 3)], p1 := [(false, 0, 4, 0), (true, 0, 5, 0), (false, 0, 5, 0), (true, 0, 6, 0), (false, 0, 6, 0), (true, 1, 6, 0), (false, 1, 6, 0), (true, 1, 6, 1), (false, 0, 6, 1), (true, 0, 6, 1), (false, 0, 5, 1), (true, 0, 5, 1), (false, 0, 4, 1), (true, 1, 4, 1), (false, 1, 4, 0), (true, 1, 4, 0), (false, 0, 4, 0)], p2 := [(false, 0, 0, 3), (true, 0, 0, 3), (false, 0, (-1 : ℤ), 3), (true, 0, (-1 : ℤ), 3), (false, 0, (-2 : ℤ), 3), (true, 1, (-2 : ℤ), 3), (false, 1, (-2 : ℤ), 3), (true, 1, (-2 : ℤ), 4), (false, 0, (-2 : ℤ), 4), (true, 0, (-1 : ℤ), 4), (false, 0, (-1 : ℤ), 4), (true, 0, 0, 4), (false, 0, 0, 4), (true, 1, 0, 4), (false, 1, 0, 3), (true, 1, 0, 3), (false, 0, 0, 3)] }
lemma metaW4_struct : checkWitnessStruct strip2EdgeInt metaW4 = true := by decide
lemma metaW4_coset : metaW4.allVerts.all (fun p => p.2.1 < 2) = true := by decide
def metaW5 : Witness V2I := { l := 4, θ := false, u0 := (false, 0, 0, 0), u1 := (false, 0, 2, 5), p0 := [(false, 0, 0, 0), (true, 0, 1, 0), (false, 0, 1, 0), (true, 1, 1, 0), (false, 1, 1, 0), (true, 1, 1, 1), (false, 1, 1, 1), (true, 1, 1, 2), (false, 1, 1, 2), (true, 1, 1, 3), (false, 1, 1, 3), (true, 1, 1, 4), (false, 1, 1, 4), (true, 1, 1, 5), (false, 0, 1, 5), (true, 0, 2, 5), (false, 0, 2, 5)], p1 := [(false, 0, 0, 0), (true, 0, 0, 0), (false, 0, (-1 : ℤ), 0), (true, 0, (-1 : ℤ), 0), (false, 0, (-2 : ℤ), 0), (true, 1, (-2 : ℤ), 0), (false, 1, (-2 : ℤ), 0), (true, 1, (-2 : ℤ), 1), (false, 0, (-2 : ℤ), 1), (true, 0, (-1 : ℤ), 1), (false, 0, (-1 : ℤ), 1), (true, 0, 0, 1), (false, 0, 0, 1), (true, 1, 0, 1), (false, 1, 0, 0), (true, 1, 0, 0), (false, 0, 0, 0)], p2 := [(false, 0, 2, 5), (true, 0, 3, 5), (false, 0, 3, 5), (true, 0, 4, 5), (false, 0, 4, 5), (true, 1, 4, 5), (false, 1, 4, 5), (true, 1, 4, 6), (false, 0, 4, 6), (true, 0, 4, 6), (false, 0, 3, 6), (true, 0, 3, 6), (false, 0, 2, 6), (true, 1, 2, 6), (false, 1, 2, 5), (true, 1, 2, 5), (false, 0, 2, 5)] }
lemma metaW5_struct : checkWitnessStruct strip2EdgeInt metaW5 = true := by decide
lemma metaW5_coset : metaW5.allVerts.all (fun p => p.2.1 < 2) = true := by decide
def metaW6 : Witness V2I := { l := 4, θ := false, u0 := (false, 0, 2, 0), u1 := (false, 0, 0, 5), p0 := [(false, 0, 2, 0), (true, 0, 2, 0), (false, 0, 1, 0), (true, 1, 1, 0), (false, 1, 1, 0), (true, 1, 1, 1), (false, 1, 1, 1), (true, 1, 1, 2), (false, 1, 1, 2), (true, 1, 1, 3), (false, 1, 1, 3), (true, 1, 1, 4), (false, 1, 1, 4), (true, 1, 1, 5), (false, 0, 1, 5), (true, 0, 1, 5), (false, 0, 0, 5)], p1 := [(false, 0, 2, 0), (true, 0, 3, 0), (false, 0, 3, 0), (true, 0, 4, 0), (false, 0, 4, 0), (true, 1, 4, 0), (false, 1, 4, 0), (true, 1, 4, 1), (false, 0, 4, 1), (true, 0, 4, 1), (false, 0, 3, 1), (true, 0, 3, 1), (false, 0, 2, 1), (true, 1, 2, 1), (false, 1, 2, 0), (true, 1, 2, 0), (false, 0, 2, 0)], p2 := [(false, 0, 0, 5), (true, 0, 0, 5), (false, 0, (-1 : ℤ), 5), (true, 0, (-1 : ℤ), 5), (false, 0, (-2 : ℤ), 5), (true, 1, (-2 : ℤ), 5), (false, 1, (-2 : ℤ), 5), (true, 1, (-2 : ℤ), 6), (false, 0, (-2 : ℤ), 6), (true, 0, (-1 : ℤ), 6), (false, 0, (-1 : ℤ), 6), (true, 0, 0, 6), (false, 0, 0, 6), (true, 1, 0, 6), (false, 1, 0, 5), (true, 1, 0, 5), (false, 0, 0, 5)] }
lemma metaW6_struct : checkWitnessStruct strip2EdgeInt metaW6 = true := by decide
lemma metaW6_coset : metaW6.allVerts.all (fun p => p.2.1 < 2) = true := by decide

lemma metaW1_nodup : metaW1.allVerts.Nodup := by
  rw [← listNodupBool_iff]; decide

lemma metaW1_bounds :
    metaW1.allVerts.all (fun p => decide (-2 ≤ p.2.2.1 ∧ p.2.2.1 ≤ 10 ∧ 0 ≤ p.2.2.2 ∧ p.2.2.2 ≤ 1)) = true := by
  decide

lemma metaW2_nodup : metaW2.allVerts.Nodup := by
  rw [← listNodupBool_iff]; decide

lemma metaW2_bounds :
    metaW2.allVerts.all (fun p => decide (0 ≤ p.2.2.1 ∧ p.2.2.1 ≤ 1 ∧ -2 ≤ p.2.2.2 ∧ p.2.2.2 ≤ 10)) = true := by
  decide

lemma metaW1_eval_nodup {m k : ℕ} (hm : 26 ≤ m) (hk1 : 13 ≤ k) (hk2 : k + 13 ≤ m) :
    (metaW1.allVerts.map (evalMeta m k)).Nodup := by
  rw [List.nodup_map_iff_inj_on metaW1_nodup]
  intro ⟨s1, k1, r1, t1⟩ hp ⟨s2, k2, r2, t2⟩ hq heq
  have hp' := List.all_eq_true.mp metaW1_bounds _ hp
  have hq' := List.all_eq_true.mp metaW1_bounds _ hq
  simp only [decide_eq_true_eq] at hp' hq'
  simp only [evalMeta, Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl, hmod⟩
  have hdvd : (m : ℤ) ∣ (r1 + (k : ℤ) * t1) - (r2 + (k : ℤ) * t2) :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
  rcases hdvd with ⟨q, hq_eq⟩
  have hmZ : (26 : ℤ) ≤ (m : ℤ) := by omega
  have hk1Z : (13 : ℤ) ≤ (k : ℤ) := by omega
  have hk2Z : (k : ℤ) + 13 ≤ (m : ℤ) := by omega
  have ht_cases : t1 - t2 = 0 ∨ t1 - t2 = 1 ∨ t1 - t2 = -1 := by omega
  have ht : t1 = t2 ∧ r1 = r2 := by
    rcases ht_cases with ht0 | ht1 | ht2
    · have h1 : (m : ℤ) * q = r1 - r2 := by nlinarith
      have hq0 : q = 0 := by nlinarith
      constructor <;> nlinarith
    · exfalso
      have h1 : (m : ℤ) * q = r1 - r2 + (k : ℤ) := by nlinarith
      have hlo : (1 : ℤ) ≤ r1 - r2 + (k : ℤ) := by omega
      have hhi : r1 - r2 + (k : ℤ) < (m : ℤ) := by omega
      have : q ≤ 0 ∨ 1 ≤ q := by omega
      rcases this with hle | hge <;> nlinarith
    · exfalso
      have h1 : (m : ℤ) * q = r1 - r2 - (k : ℤ) := by nlinarith
      have hlo : -(m : ℤ) < r1 - r2 - (k : ℤ) := by omega
      have hhi : r1 - r2 - (k : ℤ) ≤ -1 := by omega
      have : q ≤ -1 ∨ 0 ≤ q := by omega
      rcases this with hle | hge <;> nlinarith
  rw [ht.1, ht.2]

lemma metaW2_eval_nodup {m k : ℕ} (hm : 147 ≤ m)
    (hk : (2 ≤ k ∧ k ≤ 12) ∨ (m ≤ k + 12 ∧ k + 2 ≤ m)) :
    (metaW2.allVerts.map (evalMeta m k)).Nodup := by
  rw [List.nodup_map_iff_inj_on metaW2_nodup]
  intro ⟨s1, k1, r1, t1⟩ hp ⟨s2, k2, r2, t2⟩ hq heq
  have hp' := List.all_eq_true.mp metaW2_bounds _ hp
  have hq' := List.all_eq_true.mp metaW2_bounds _ hq
  simp only [decide_eq_true_eq] at hp' hq'
  simp only [evalMeta, Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl, hmod⟩
  have hdvd : (m : ℤ) ∣ (r1 + (k : ℤ) * t1) - (r2 + (k : ℤ) * t2) :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
  have hmZ : (147 : ℤ) ≤ (m : ℤ) := by omega
  rcases hk with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
  · have hk1Z : (2 : ℤ) ≤ (k : ℤ) := by omega
    have hk2Z : (k : ℤ) ≤ 12 := by omega
    have hbd : -145 ≤ (r1 - r2) + (k : ℤ) * (t1 - t2) ∧ (r1 - r2) + (k : ℤ) * (t1 - t2) ≤ 145 := by
      constructor <;> nlinarith
    have hzero : (r1 - r2) + (k : ℤ) * (t1 - t2) = 0 := by
      have hdvd' : (m : ℤ) ∣ (r1 - r2) + (k : ℤ) * (t1 - t2) := by
        convert hdvd using 1; ring
      rcases hdvd' with ⟨q, hq_eq⟩
      have hq0 : q = 0 := by
        have : q ≤ -1 ∨ q = 0 ∨ 1 ≤ q := by omega
        rcases this with h1 | h2 | h3
        · exfalso; nlinarith
        · exact h2
        · exfalso; nlinarith
      rw [hq0, mul_zero] at hq_eq; exact hq_eq
    have ht : t1 = t2 := by
      have : t1 - t2 ≤ -1 ∨ t1 - t2 = 0 ∨ 1 ≤ t1 - t2 := by omega
      rcases this with h1 | h2 | h3
      · exfalso; nlinarith
      · omega
      · exfalso; nlinarith
    have hr : r1 = r2 := by nlinarith
    rw [ht, hr]
  · let c : ℤ := (m : ℤ) - (k : ℤ)
    have hc : 2 ≤ c ∧ c ≤ 12 := by omega
    have hdvd' : (m : ℤ) ∣ (r1 - r2) - c * (t1 - t2) := by
      have : (r1 - r2) - c * (t1 - t2) = ((r1 + (k : ℤ) * t1) - (r2 + (k : ℤ) * t2)) - (m : ℤ) * (t1 - t2) := by
        simp only [c]; ring
      rw [this]; exact dvd_sub hdvd (dvd_mul_right _ _)
    have hbd : -145 ≤ (r1 - r2) - c * (t1 - t2) ∧ (r1 - r2) - c * (t1 - t2) ≤ 145 := by
      constructor <;> nlinarith
    have hzero : (r1 - r2) - c * (t1 - t2) = 0 := by
      rcases hdvd' with ⟨q, hq_eq⟩
      have hq0 : q = 0 := by
        have : q ≤ -1 ∨ q = 0 ∨ 1 ≤ q := by omega
        rcases this with h1 | h2 | h3
        · exfalso; nlinarith
        · exact h2
        · exfalso; nlinarith
      rw [hq0, mul_zero] at hq_eq; exact hq_eq
    have ht : t1 = t2 := by
      have : t1 - t2 ≤ -1 ∨ t1 - t2 = 0 ∨ 1 ≤ t1 - t2 := by omega
      rcases this with h1 | h2 | h3
      · exfalso; nlinarith
      · omega
      · exfalso; nlinarith
    have hr : r1 = r2 := by nlinarith
    rw [ht, hr]

def checkMetaAny (m k : ℕ) : Bool :=
  checkMetaW m k metaW1 || checkMetaW m k metaW2 || checkMetaW m k metaW3 ||
  checkMetaW m k metaW4 || checkMetaW m k metaW5 || checkMetaW m k metaW6

lemma solve_metaAny {Q : Type} [Group Q] [Fintype Q] {a b : Q} {N : Subgroup Q}
    [N.Normal] (haN : a ∈ N) (hbN : b ∉ N) {m k : ℕ} (hm : orderOf a = m)
    (hconj : b⁻¹ * a * b = a ^ k) (h : checkMetaAny m k = true) :
    HaarGoal Q a b := by
  simp only [checkMetaAny, checkMetaW, Bool.or_eq_true, listNodupBool_iff] at h
  rcases h with ((((h1 | h2) | h3) | h4) | h5) | h6
  · exact lift_meta_W haN hbN hm hconj metaW1 metaW1_struct metaW1_coset h1
  · exact lift_meta_W haN hbN hm hconj metaW2 metaW2_struct metaW2_coset h2
  · exact lift_meta_W haN hbN hm hconj metaW3 metaW3_struct metaW3_coset h3
  · exact lift_meta_W haN hbN hm hconj metaW4 metaW4_struct metaW4_coset h4
  · exact lift_meta_W haN hbN hm hconj metaW5 metaW5_struct metaW5_coset h5
  · exact lift_meta_W haN hbN hm hconj metaW6 metaW6_struct metaW6_coset h6

/-! ### Part 3: Small 3-coset witnesses for m <= 37 -/

abbrev V3N := Bool × ℕ × ℕ

def ksVal (m k s : ℕ) : ℕ :=
  match s with
  | 0 => 1
  | 1 => k % m
  | _ => (k * k) % m

def strip3EdgeMod (m k : ℕ) (u v : V3N) : Bool :=
  let dir (p q : V3N) : Bool :=
    (!p.1) && q.1 && p.2.1 < 3 &&
    ((p.2.1 == q.2.1 && p.2.2 == q.2.2) ||
     (p.2.1 == q.2.1 && (p.2.2 + ksVal m k p.2.1) % m == q.2.2) ||
     (p.2.1 < 2 && q.2.1 == p.2.1 + 1 && p.2.2 == q.2.2))
  dir u v || dir v u

def checkSmall3 (m k : ℕ) (w : Witness V3N) : Bool :=
  checkWitnessStruct (strip3EdgeMod m k) w &&
  listNodupBool w.allVerts &&
  w.allVerts.all (fun v => v.2.1 < 3 && v.2.2 < m)

lemma inv_conj_pow {Q : Type} [Group Q] (a b : Q) (n : ℕ) :
    (b⁻¹ * a * b) ^ n = b⁻¹ * a ^ n * b := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, pow_succ]; group

lemma strip3EdgeMod_adj {Q : Type} [Group Q] {a b : Q} {m k : ℕ}
    (hm : orderOf a = m) (hconj : b⁻¹ * a * b = a ^ k)
    {u v : V3N} (h : strip3EdgeMod m k u v = true) :
    let emb : V3N → Bool × Q := fun p => (p.1, b ^ p.2.1 * a ^ p.2.2)
    (SimpleGraph.fromRel (fun p q : Bool × Q =>
      p.1 = false ∧ q.1 = true ∧ (q.2 = p.2 ∨ q.2 = a * p.2 ∨ q.2 = b * p.2))).Adj
      (emb u) (emb v) := by
  intro emb
  have hab1 : a * b = b * a ^ k := by rw [← hconj]; group
  have hab2 : a * b ^ 2 = b ^ 2 * a ^ (k * k) := by
    have hconj_k : b⁻¹ * a ^ k * b = a ^ (k * k) := by
      have h1 : (b⁻¹ * a * b) ^ k = b⁻¹ * a ^ k * b := inv_conj_pow a b k
      rw [← h1, hconj, ← pow_mul]
    calc a * b ^ 2 = (a * b) * b := by rw [sq, mul_assoc]
      _ = b * (a ^ k * b) := by rw [hab1, mul_assoc]
      _ = b * (b * (b⁻¹ * a ^ k * b)) := by group
      _ = b ^ 2 * a ^ (k * k) := by rw [hconj_k, ← mul_assoc, ← sq]
  have hdir : ∀ p q : V3N,
      ((!p.1) && q.1 && p.2.1 < 3 &&
        ((p.2.1 == q.2.1 && p.2.2 == q.2.2) ||
         (p.2.1 == q.2.1 && (p.2.2 + ksVal m k p.2.1) % m == q.2.2) ||
         (p.2.1 < 2 && q.2.1 == p.2.1 + 1 && p.2.2 == q.2.2))) = true →
      (emb p).1 = false ∧ (emb q).1 = true ∧
        ((emb q).2 = (emb p).2 ∨ (emb q).2 = a * (emb p).2 ∨ (emb q).2 = b * (emb p).2) := by
    intro ⟨sp, s1, r1⟩ ⟨sq, s2, r2⟩ hd
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hd
    rcases hd with ⟨⟨⟨hsp, hsq⟩, hs3⟩, (⟨rfl, rfl⟩ | ⟨rfl, hr⟩) | ⟨⟨hs1, rfl⟩, rfl⟩⟩
    · exact ⟨hsp, hsq, Or.inl rfl⟩
    · refine ⟨hsp, hsq, Or.inr (Or.inl ?_)⟩
      simp only [emb, ← hr, pow_mod_eq a m hm]
      interval_cases s1
      · simp [ksVal, pow_succ']
      · simp only [ksVal, pow_one, pow_add, pow_mod_eq a m hm]
        calc b * (a ^ r1 * a ^ k) = b * (a ^ k * a ^ r1) := by rw [(Commute.pow_pow_self a r1 k).eq]
          _ = (b * a ^ k) * a ^ r1 := by rw [mul_assoc]
          _ = (a * b) * a ^ r1 := by rw [hab1]
          _ = a * (b * a ^ r1) := by rw [mul_assoc]
      · simp only [ksVal, pow_add, pow_mod_eq a m hm]
        calc b ^ 2 * (a ^ r1 * a ^ (k * k))
            = b ^ 2 * (a ^ (k * k) * a ^ r1) := by rw [(Commute.pow_pow_self a r1 (k * k)).eq]
          _ = (b ^ 2 * a ^ (k * k)) * a ^ r1 := by rw [mul_assoc]
          _ = (a * b ^ 2) * a ^ r1 := by rw [hab2]
          _ = a * (b ^ 2 * a ^ r1) := by rw [mul_assoc]
    · refine ⟨hsp, hsq, Or.inr (Or.inr ?_)⟩
      simp only [emb, pow_succ', mul_assoc]
  simp only [strip3EdgeMod, Bool.or_eq_true] at h
  rw [SimpleGraph.fromRel_adj]
  rcases h with h1 | h2
  · have h' := hdir u v h1
    refine ⟨fun heq => by have := congrArg Prod.fst heq; simp [h'.1, h'.2.1] at this, Or.inl h'⟩
  · have h' := hdir v u h2
    refine ⟨fun heq => by have := congrArg Prod.fst heq; simp [h'.1, h'.2.1] at this, Or.inr h'⟩

lemma lift_small3 {Q : Type} [Group Q] [Fintype Q] {a b : Q} {N : Subgroup Q}
    [N.Normal] (hodd : Odd (Nat.card Q)) (haN : a ∈ N) (hbN : b ∉ N)
    {m k : ℕ} (hm : orderOf a = m) (hconj : b⁻¹ * a * b = a ^ k)
    (w : Witness V3N) (hok : checkSmall3 m k w = true) :
    HaarGoal Q a b := by
  classical
  simp only [checkSmall3, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hstruct, hnd⟩, hall⟩
  rw [listNodupBool_iff] at hnd
  let emb : V3N → Bool × Q := fun p => (p.1, b ^ p.2.1 * a ^ p.2.2)
  have hb_ord : 3 ≤ orderOf (QuotientGroup.mk' N b) := by
    have h1 : QuotientGroup.mk' N b ≠ 1 := fun h => hbN ((QuotientGroup.eq_one_iff b).mp h)
    have hne1 : orderOf (QuotientGroup.mk' N b) ≠ 1 := fun h => h1 (orderOf_eq_one_iff.mp h)
    have hoddQ : Odd (Nat.card (Q ⧸ N)) :=
      hodd.of_dvd_nat (Subgroup.card_dvd_of_surjective (QuotientGroup.mk' N)
        (QuotientGroup.mk'_surjective N))
    rw [Nat.card_eq_fintype_card] at hoddQ
    have hoddB : Odd (orderOf (QuotientGroup.mk' N b)) := hoddQ.of_dvd_nat orderOf_dvd_card
    rcases hoddB with ⟨t, ht⟩; omega
  have hmap_nd : (w.allVerts.map emb).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    intro ⟨s1, k1, r1⟩ hp ⟨s2, k2, r2⟩ hq heq
    have hp' := hall _ hp
    have hq' := hall _ hq
    simp only [emb, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hg⟩
    have hk_eq : k1 = k2 := by
      have hq_quot := congrArg (QuotientGroup.mk' N) hg
      have ha1 : QuotientGroup.mk' N a = 1 := (QuotientGroup.eq_one_iff a).mpr haN
      simp only [map_mul, map_pow, ha1, one_pow, mul_one] at hq_quot
      have hk1 : k1 < 3 := hp'.1
      have hk2 : k2 < 3 := hq'.1
      exact pow_eq_pow_lt rfl (by omega) (by omega) hq_quot
    subst hk_eq
    rw [mul_right_inj] at hg
    have hr_eq : r1 = r2 := pow_eq_pow_lt hm hp'.2 hq'.2 hg
    subst hr_eq; rfl
  exact lift_witness (strip3EdgeMod m k) emb w hstruct hmap_nd
    (fun u v huv => strip3EdgeMod_adj hm hconj huv)

def wSmall_7_2 : Witness V3N := { l := 3, θ := false, u0 := (false, 0, 0), u1 := (false, 1, 2), p0 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 6), (true, 2, 6), (false, 2, 2), (true, 2, 2), (false, 1, 2)], p1 := [(false, 0, 0), (true, 0, 0), (false, 0, 6), (true, 0, 6), (false, 0, 5), (true, 1, 5), (false, 1, 5), (true, 1, 0), (false, 0, 0)], p2 := [(false, 1, 2), (true, 1, 2), (false, 0, 2), (true, 0, 3), (false, 0, 3), (true, 0, 4), (false, 0, 4), (true, 1, 4), (false, 1, 2)] }
lemma wSmall_7_2_ok : checkSmall3 7 2 wSmall_7_2 = true := by decide
def wSmall_7_4 : Witness V3N := { l := 3, θ := false, u0 := (false, 0, 0), u1 := (false, 1, 1), p0 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 0, 2), (false, 0, 2), (true, 1, 2), (false, 1, 5), (true, 1, 5), (false, 1, 1)], p1 := [(false, 0, 0), (true, 0, 0), (false, 0, 6), (true, 1, 6), (false, 1, 6), (true, 1, 3), (false, 1, 3), (true, 1, 0), (false, 0, 0)], p2 := [(false, 1, 1), (true, 1, 1), (false, 1, 4), (true, 2, 4), (false, 2, 4), (true, 2, 6), (false, 2, 6), (true, 2, 1), (false, 1, 1)] }
lemma wSmall_7_4_ok : checkSmall3 7 4 wSmall_7_4 = true := by decide
def wSmall_9_4 : Witness V3N := { l := 3, θ := false, u0 := (false, 0, 0), u1 := (false, 1, 6), p0 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 0, 2), (false, 0, 2), (true, 1, 2), (false, 1, 2), (true, 1, 6), (false, 1, 6)], p1 := [(false, 0, 0), (true, 0, 0), (false, 0, 8), (true, 1, 8), (false, 1, 4), (true, 1, 4), (false, 1, 0), (true, 1, 0), (false, 0, 0)], p2 := [(false, 1, 6), (true, 1, 1), (false, 1, 1), (true, 2, 1), (false, 2, 1), (true, 2, 8), (false, 2, 8), (true, 2, 6), (false, 1, 6)] }
lemma wSmall_9_4_ok : checkSmall3 9 4 wSmall_9_4 = true := by decide
def wSmall_9_7 : Witness V3N := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 0, 5), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, 8), (true, 0, 8), (false, 0, 7), (true, 0, 7), (false, 0, 6), (true, 0, 6), (false, 0, 5)], p1 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 3), (true, 1, 3), (false, 1, 5), (true, 1, 5), (false, 0, 5)], p2 := [(false, 0, 0), (true, 1, 0), (false, 1, 2), (true, 1, 2), (false, 1, 4), (true, 1, 4), (false, 0, 4), (true, 0, 5), (false, 0, 5)] }
lemma wSmall_9_7_ok : checkSmall3 9 7 wSmall_9_7 = true := by decide
def wSmall_11_3 : Witness V3N := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 0, 7), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, 10), (true, 0, 10), (false, 0, 9), (true, 0, 9), (false, 0, 8), (true, 0, 8), (false, 0, 7)], p1 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 1), (true, 1, 4), (false, 1, 4), (true, 1, 7), (false, 0, 7)], p2 := [(false, 0, 0), (true, 1, 0), (false, 1, 0), (true, 1, 3), (false, 1, 3), (true, 1, 6), (false, 0, 6), (true, 0, 7), (false, 0, 7)] }
lemma wSmall_11_3_ok : checkSmall3 11 3 wSmall_11_3 = true := by decide
def wSmall_11_4 : Witness V3N := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 1, 2), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, 10), (true, 0, 10), (false, 0, 9), (true, 1, 9), (false, 1, 9), (true, 1, 2), (false, 1, 2)], p1 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 8), (true, 2, 8), (false, 2, 8), (true, 2, 2), (false, 1, 2)], p2 := [(false, 0, 0), (true, 1, 0), (false, 1, 0), (true, 2, 0), (false, 2, 6), (true, 2, 6), (false, 1, 6), (true, 1, 6), (false, 1, 2)] }
lemma wSmall_11_4_ok : checkSmall3 11 4 wSmall_11_4 = true := by decide
def wSmall_11_5 : Witness V3N := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 0, 7), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, 10), (true, 0, 10), (false, 0, 9), (true, 0, 9), (false, 0, 8), (true, 0, 8), (false, 0, 7)], p1 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 0, 2), (false, 0, 2), (true, 1, 2), (false, 1, 2), (true, 1, 7), (false, 0, 7)], p2 := [(false, 0, 0), (true, 1, 0), (false, 1, 0), (true, 1, 5), (false, 0, 5), (true, 0, 6), (false, 0, 6), (true, 0, 7), (false, 0, 7)] }
lemma wSmall_11_5_ok : checkSmall3 11 5 wSmall_11_5 = true := by decide
def wSmall_11_9 : Witness V3N := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 1, 8), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, 10), (true, 0, 10), (false, 0, 9), (true, 0, 9), (false, 0, 8), (true, 1, 8), (false, 1, 8)], p1 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 1), (true, 2, 1), (false, 2, 8), (true, 2, 8), (false, 1, 8)], p2 := [(false, 0, 0), (true, 1, 0), (false, 1, 2), (true, 1, 2), (false, 1, 4), (true, 1, 4), (false, 1, 6), (true, 1, 6), (false, 1, 8)] }
lemma wSmall_11_9_ok : checkSmall3 11 9 wSmall_11_9 = true := by decide
def wSmall_13_3 : Witness V3N := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 1, 7), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, 12), (true, 0, 12), (false, 0, 11), (true, 0, 11), (false, 0, 10), (true, 1, 10), (false, 1, 7)], p1 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 1), (true, 1, 4), (false, 1, 4), (true, 1, 7), (false, 1, 7)], p2 := [(false, 0, 0), (true, 1, 0), (false, 1, 0), (true, 1, 3), (false, 1, 3), (true, 2, 3), (false, 2, 7), (true, 2, 7), (false, 1, 7)] }
lemma wSmall_13_3_ok : checkSmall3 13 3 wSmall_13_3 = true := by decide
def wSmall_13_9 : Witness V3N := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 0, 9), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, 12), (true, 0, 12), (false, 0, 11), (true, 0, 11), (false, 0, 10), (true, 0, 10), (false, 0, 9)], p1 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 5), (true, 1, 5), (false, 1, 9), (true, 1, 9), (false, 0, 9)], p2 := [(false, 0, 0), (true, 1, 0), (false, 1, 4), (true, 1, 4), (false, 1, 8), (true, 1, 8), (false, 0, 8), (true, 0, 9), (false, 0, 9)] }
lemma wSmall_13_9_ok : checkSmall3 13 9 wSmall_13_9 = true := by decide
def wSmall_19_4 : Witness V3N := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 1, 9), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, 18), (true, 0, 18), (false, 0, 17), (true, 1, 17), (false, 1, 13), (true, 1, 13), (false, 1, 9)], p1 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 1), (true, 1, 5), (false, 1, 5), (true, 1, 9), (false, 1, 9)], p2 := [(false, 0, 0), (true, 1, 0), (false, 1, 15), (true, 2, 15), (false, 2, 15), (true, 2, 12), (false, 2, 12), (true, 2, 9), (false, 1, 9)] }
lemma wSmall_19_4_ok : checkSmall3 19 4 wSmall_19_4 = true := by decide
def wSmall_19_6 : Witness V3N := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 0, 15), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, 18), (true, 0, 18), (false, 0, 17), (true, 0, 17), (false, 0, 16), (true, 0, 16), (false, 0, 15)], p1 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 0, 2), (false, 0, 2), (true, 1, 2), (false, 1, 15), (true, 1, 15), (false, 0, 15)], p2 := [(false, 0, 0), (true, 1, 0), (false, 1, 13), (true, 1, 13), (false, 0, 13), (true, 0, 14), (false, 0, 14), (true, 0, 15), (false, 0, 15)] }
lemma wSmall_19_6_ok : checkSmall3 19 6 wSmall_19_6 = true := by decide
def wSmall_19_7 : Witness V3N := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 0, 15), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, 18), (true, 0, 18), (false, 0, 17), (true, 0, 17), (false, 0, 16), (true, 0, 16), (false, 0, 15)], p1 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 1), (true, 1, 8), (false, 1, 8), (true, 1, 15), (false, 0, 15)], p2 := [(false, 0, 0), (true, 1, 0), (false, 1, 0), (true, 1, 7), (false, 1, 7), (true, 1, 14), (false, 0, 14), (true, 0, 15), (false, 0, 15)] }
lemma wSmall_19_7_ok : checkSmall3 19 7 wSmall_19_7 = true := by decide
def wSmall_19_11 : Witness V3N := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 1, 4), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, 18), (true, 1, 18), (false, 1, 7), (true, 1, 7), (false, 1, 15), (true, 1, 15), (false, 1, 4)], p1 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 1), (true, 1, 12), (false, 1, 12), (true, 1, 4), (false, 1, 4)], p2 := [(false, 0, 0), (true, 1, 0), (false, 1, 0), (true, 1, 11), (false, 1, 11), (true, 2, 11), (false, 2, 4), (true, 2, 4), (false, 1, 4)] }
lemma wSmall_19_11_ok : checkSmall3 19 11 wSmall_19_11 = true := by decide
def wSmall_19_16 : Witness V3N := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 0, 14), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, 18), (true, 1, 18), (false, 1, 18), (true, 1, 15), (false, 0, 15), (true, 0, 15), (false, 0, 14)], p1 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 1), (true, 1, 17), (false, 1, 17), (true, 1, 14), (false, 0, 14)], p2 := [(false, 0, 0), (true, 1, 0), (false, 1, 0), (true, 1, 16), (false, 1, 16), (true, 1, 13), (false, 0, 13), (true, 0, 14), (false, 0, 14)] }
lemma wSmall_19_16_ok : checkSmall3 19 16 wSmall_19_16 = true := by decide
def wSmall_19_17 : Witness V3N := { l := 3, θ := false, u0 := (false, 0, 0), u1 := (false, 1, 16), p0 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 1), (true, 1, 18), (false, 1, 18), (true, 1, 16), (false, 1, 16)], p1 := [(false, 0, 0), (true, 0, 0), (false, 0, 18), (true, 0, 18), (false, 0, 17), (true, 1, 17), (false, 1, 0), (true, 1, 0), (false, 0, 0)], p2 := [(false, 1, 16), (true, 1, 14), (false, 1, 14), (true, 1, 12), (false, 1, 12), (true, 2, 12), (false, 2, 12), (true, 2, 16), (false, 1, 16)] }
lemma wSmall_19_17_ok : checkSmall3 19 17 wSmall_19_17 = true := by decide
def wSmall_21_4 : Witness V3N := { l := 3, θ := true, u0 := (false, 1, 0), u1 := (false, 1, 15), p0 := [(false, 1, 0), (true, 1, 0), (false, 0, 0), (true, 0, 0), (false, 0, 20), (true, 0, 20), (false, 0, 19), (true, 1, 19), (false, 1, 15)], p1 := [(false, 1, 0), (true, 1, 4), (false, 1, 4), (true, 2, 4), (false, 2, 4), (true, 2, 20), (false, 2, 20), (true, 2, 15), (false, 1, 15)], p2 := [(false, 1, 0), (true, 2, 0), (false, 2, 0), (true, 2, 16), (false, 2, 16), (true, 2, 11), (false, 1, 11), (true, 1, 15), (false, 1, 15)] }
lemma wSmall_21_4_ok : checkSmall3 21 4 wSmall_21_4 = true := by decide
def wSmall_21_16 : Witness V3N := { l := 3, θ := true, u0 := (false, 1, 0), u1 := (false, 1, 3), p0 := [(false, 1, 0), (true, 1, 0), (false, 0, 0), (true, 0, 0), (false, 0, 20), (true, 0, 20), (false, 0, 19), (true, 1, 19), (false, 1, 3)], p1 := [(false, 1, 0), (true, 1, 16), (false, 1, 16), (true, 2, 16), (false, 2, 16), (true, 2, 20), (false, 2, 20), (true, 2, 3), (false, 1, 3)], p2 := [(false, 1, 0), (true, 2, 0), (false, 2, 0), (true, 2, 4), (false, 2, 4), (true, 2, 8), (false, 1, 8), (true, 1, 3), (false, 1, 3)] }
lemma wSmall_21_16_ok : checkSmall3 21 16 wSmall_21_16 = true := by decide
def wSmall_23_2 : Witness V3N := { l := 3, θ := false, u0 := (false, 0, 0), u1 := (false, 1, 18), p0 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 22), (true, 1, 22), (false, 1, 20), (true, 1, 20), (false, 1, 18)], p1 := [(false, 0, 0), (true, 0, 0), (false, 0, 22), (true, 0, 22), (false, 0, 21), (true, 1, 21), (false, 1, 21), (true, 1, 0), (false, 0, 0)], p2 := [(false, 1, 18), (true, 1, 18), (false, 1, 16), (true, 1, 16), (false, 1, 14), (true, 2, 14), (false, 2, 14), (true, 2, 18), (false, 1, 18)] }
lemma wSmall_23_2_ok : checkSmall3 23 2 wSmall_23_2 = true := by decide
def wSmall_23_3 : Witness V3N := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 0, 18), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, 22), (true, 1, 22), (false, 1, 19), (true, 1, 19), (false, 0, 19), (true, 0, 19), (false, 0, 18)], p1 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 21), (true, 1, 21), (false, 1, 18), (true, 1, 18), (false, 0, 18)], p2 := [(false, 0, 0), (true, 1, 0), (false, 1, 20), (true, 1, 20), (false, 1, 17), (true, 1, 17), (false, 0, 17), (true, 0, 18), (false, 0, 18)] }
lemma wSmall_23_3_ok : checkSmall3 23 3 wSmall_23_3 = true := by decide
def wSmall_23_4 : Witness V3N := { l := 3, θ := true, u0 := (false, 1, 0), u1 := (false, 1, 21), p0 := [(false, 1, 0), (true, 1, 0), (false, 0, 0), (true, 0, 0), (false, 0, 22), (true, 0, 22), (false, 0, 21), (true, 1, 21), (false, 1, 21)], p1 := [(false, 1, 0), (true, 1, 4), (false, 0, 4), (true, 0, 4), (false, 0, 3), (true, 0, 3), (false, 0, 2), (true, 1, 2), (false, 1, 21)], p2 := [(false, 1, 0), (true, 2, 0), (false, 2, 7), (true, 2, 7), (false, 2, 14), (true, 2, 14), (false, 2, 21), (true, 2, 21), (false, 1, 21)] }
lemma wSmall_23_4_ok : checkSmall3 23 4 wSmall_23_4 = true := by decide
def wSmall_23_8 : Witness V3N := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 1, 6), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, 22), (true, 0, 22), (false, 0, 21), (true, 1, 21), (false, 1, 21), (true, 1, 6), (false, 1, 6)], p1 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 1), (true, 2, 1), (false, 2, 6), (true, 2, 6), (false, 1, 6)], p2 := [(false, 0, 0), (true, 1, 0), (false, 1, 15), (true, 1, 15), (false, 0, 15), (true, 0, 15), (false, 0, 14), (true, 1, 14), (false, 1, 6)] }
lemma wSmall_23_8_ok : checkSmall3 23 8 wSmall_23_8 = true := by decide
def wSmall_23_13 : Witness V3N := { l := 4, θ := false, u0 := (false, 0, 0), u1 := (false, 1, 14), p0 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 0, 2), (false, 0, 2), (true, 0, 3), (false, 0, 3), (true, 1, 3), (false, 1, 3), (true, 1, 16), (false, 0, 16), (true, 0, 16), (false, 0, 15), (true, 0, 15), (false, 0, 14), (true, 1, 14), (false, 1, 14)], p1 := [(false, 0, 0), (true, 0, 0), (false, 0, 22), (true, 0, 22), (false, 0, 21), (true, 0, 21), (false, 0, 20), (true, 1, 20), (false, 1, 7), (true, 2, 7), (false, 2, 7), (true, 2, 15), (false, 2, 15), (true, 2, 0), (false, 1, 0), (true, 1, 0), (false, 0, 0)], p2 := [(false, 1, 14), (true, 1, 4), (false, 0, 4), (true, 0, 5), (false, 0, 5), (true, 1, 5), (false, 1, 5), (true, 1, 18), (false, 0, 18), (true, 0, 19), (false, 0, 19), (true, 1, 19), (false, 1, 6), (true, 2, 6), (false, 2, 6), (true, 2, 14), (false, 1, 14)] }
lemma wSmall_23_13_ok : checkSmall3 23 13 wSmall_23_13 = true := by decide
def wSmall_23_16 : Witness V3N := { l := 4, θ := false, u0 := (false, 0, 0), u1 := (false, 1, 5), p0 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 0, 2), (false, 0, 2), (true, 0, 3), (false, 0, 3), (true, 0, 4), (false, 0, 4), (true, 1, 4), (false, 1, 11), (true, 2, 11), (false, 2, 8), (true, 2, 8), (false, 2, 5), (true, 2, 5), (false, 1, 5)], p1 := [(false, 0, 0), (true, 0, 0), (false, 0, 22), (true, 0, 22), (false, 0, 21), (true, 0, 21), (false, 0, 20), (true, 0, 20), (false, 0, 19), (true, 1, 19), (false, 1, 3), (true, 2, 3), (false, 2, 0), (true, 2, 0), (false, 1, 0), (true, 1, 0), (false, 0, 0)], p2 := [(false, 1, 5), (true, 1, 5), (false, 0, 5), (true, 0, 6), (false, 0, 6), (true, 1, 6), (false, 1, 6), (true, 1, 22), (false, 1, 22), (true, 1, 15), (false, 0, 15), (true, 0, 15), (false, 0, 14), (true, 1, 14), (false, 1, 21), (true, 1, 21), (false, 1, 5)] }
lemma wSmall_23_16_ok : checkSmall3 23 16 wSmall_23_16 = true := by decide
def wSmall_23_18 : Witness V3N := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 1, 20), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, 22), (true, 1, 22), (false, 1, 22), (true, 2, 22), (false, 2, 20), (true, 2, 20), (false, 1, 20)], p1 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 0, 2), (false, 0, 2), (true, 1, 2), (false, 1, 2), (true, 1, 20), (false, 1, 20)], p2 := [(false, 0, 0), (true, 1, 0), (false, 1, 5), (true, 1, 5), (false, 1, 10), (true, 1, 10), (false, 1, 15), (true, 1, 15), (false, 1, 20)] }
lemma wSmall_23_18_ok : checkSmall3 23 18 wSmall_23_18 = true := by decide
def wSmall_25_11 : Witness V3N := { l := 3, θ := true, u0 := (false, 1, 0), u1 := (false, 1, 12), p0 := [(false, 1, 0), (true, 1, 0), (false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 1), (true, 1, 12), (false, 1, 12)], p1 := [(false, 1, 0), (true, 1, 11), (false, 1, 11), (true, 1, 22), (false, 0, 22), (true, 0, 23), (false, 0, 23), (true, 1, 23), (false, 1, 12)], p2 := [(false, 1, 0), (true, 2, 0), (false, 2, 4), (true, 2, 4), (false, 2, 8), (true, 2, 8), (false, 2, 12), (true, 2, 12), (false, 1, 12)] }
lemma wSmall_25_11_ok : checkSmall3 25 11 wSmall_25_11 = true := by decide
def wSmall_25_16 : Witness V3N := { l := 4, θ := false, u0 := (false, 0, 0), u1 := (false, 0, 17), p0 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 0, 2), (false, 0, 2), (true, 0, 3), (false, 0, 3), (true, 1, 3), (false, 1, 3), (true, 1, 19), (false, 1, 19), (true, 1, 10), (false, 1, 10), (true, 1, 1), (false, 1, 1), (true, 1, 17), (false, 0, 17)], p1 := [(false, 0, 0), (true, 0, 0), (false, 0, 24), (true, 0, 24), (false, 0, 23), (true, 0, 23), (false, 0, 22), (true, 1, 22), (false, 1, 6), (true, 1, 6), (false, 1, 15), (true, 2, 15), (false, 2, 9), (true, 2, 9), (false, 1, 9), (true, 1, 0), (false, 0, 0)], p2 := [(false, 0, 17), (true, 0, 17), (false, 0, 16), (true, 0, 16), (false, 0, 15), (true, 1, 15), (false, 1, 24), (true, 1, 24), (false, 1, 8), (true, 2, 8), (false, 2, 2), (true, 2, 2), (false, 1, 2), (true, 1, 18), (false, 0, 18), (true, 0, 18), (false, 0, 17)] }
lemma wSmall_25_16_ok : checkSmall3 25 16 wSmall_25_16 = true := by decide
def wSmall_27_10 : Witness V3N := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 0, 8), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, 26), (true, 1, 26), (false, 1, 26), (true, 1, 9), (false, 0, 9), (true, 0, 9), (false, 0, 8)], p1 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 18), (true, 1, 18), (false, 1, 8), (true, 1, 8), (false, 0, 8)], p2 := [(false, 0, 0), (true, 1, 0), (false, 1, 17), (true, 1, 17), (false, 1, 7), (true, 1, 7), (false, 0, 7), (true, 0, 8), (false, 0, 8)] }
lemma wSmall_27_10_ok : checkSmall3 27 10 wSmall_27_10 = true := by decide
def wSmall_27_19 : Witness V3N := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 0, 17), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, 26), (true, 1, 26), (false, 1, 26), (true, 1, 18), (false, 0, 18), (true, 0, 18), (false, 0, 17)], p1 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 9), (true, 1, 9), (false, 1, 17), (true, 1, 17), (false, 0, 17)], p2 := [(false, 0, 0), (true, 1, 0), (false, 1, 8), (true, 1, 8), (false, 1, 16), (true, 1, 16), (false, 0, 16), (true, 0, 17), (false, 0, 17)] }
lemma wSmall_27_19_ok : checkSmall3 27 19 wSmall_27_19 = true := by decide
def wSmall_27_22 : Witness V3N := { l := 3, θ := true, u0 := (false, 1, 0), u1 := (false, 1, 21), p0 := [(false, 1, 0), (true, 1, 0), (false, 0, 0), (true, 0, 0), (false, 0, 26), (true, 1, 26), (false, 1, 26), (true, 1, 21), (false, 1, 21)], p1 := [(false, 1, 0), (true, 1, 22), (false, 1, 22), (true, 1, 17), (false, 0, 17), (true, 0, 17), (false, 0, 16), (true, 1, 16), (false, 1, 21)], p2 := [(false, 1, 0), (true, 2, 0), (false, 2, 0), (true, 2, 25), (false, 2, 25), (true, 2, 23), (false, 2, 23), (true, 2, 21), (false, 1, 21)] }
lemma wSmall_27_22_ok : checkSmall3 27 22 wSmall_27_22 = true := by decide
def wSmall_29_24 : Witness V3N := { l := 3, θ := true, u0 := (false, 1, 0), u1 := (false, 1, 3), p0 := [(false, 1, 0), (true, 1, 0), (false, 0, 0), (true, 0, 0), (false, 0, 28), (true, 0, 28), (false, 0, 27), (true, 1, 27), (false, 1, 3)], p1 := [(false, 1, 0), (true, 1, 24), (false, 1, 24), (true, 2, 24), (false, 2, 28), (true, 2, 28), (false, 2, 3), (true, 2, 3), (false, 1, 3)], p2 := [(false, 1, 0), (true, 2, 0), (false, 2, 4), (true, 2, 4), (false, 2, 8), (true, 2, 8), (false, 1, 8), (true, 1, 3), (false, 1, 3)] }
lemma wSmall_29_24_ok : checkSmall3 29 24 wSmall_29_24 = true := by decide
def wSmall_31_28 : Witness V3N := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 0, 26), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, 30), (true, 1, 30), (false, 1, 30), (true, 1, 27), (false, 0, 27), (true, 0, 27), (false, 0, 26)], p1 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 1), (true, 1, 29), (false, 1, 29), (true, 1, 26), (false, 0, 26)], p2 := [(false, 0, 0), (true, 1, 0), (false, 1, 0), (true, 1, 28), (false, 1, 28), (true, 1, 25), (false, 0, 25), (true, 0, 26), (false, 0, 26)] }
lemma wSmall_31_28_ok : checkSmall3 31 28 wSmall_31_28 = true := by decide
def wSmall_37_34 : Witness V3N := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 0, 32), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, 36), (true, 1, 36), (false, 1, 36), (true, 1, 33), (false, 0, 33), (true, 0, 33), (false, 0, 32)], p1 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 1), (true, 1, 35), (false, 1, 35), (true, 1, 32), (false, 0, 32)], p2 := [(false, 0, 0), (true, 1, 0), (false, 1, 0), (true, 1, 34), (false, 1, 34), (true, 1, 31), (false, 0, 31), (true, 0, 32), (false, 0, 32)] }
lemma wSmall_37_34_ok : checkSmall3 37 34 wSmall_37_34 = true := by decide

def smallTable : List (ℕ × ℕ × Witness V3N) := [
  (7, 2, wSmall_7_2),
  (7, 4, wSmall_7_4),
  (9, 4, wSmall_9_4),
  (9, 7, wSmall_9_7),
  (11, 3, wSmall_11_3),
  (11, 4, wSmall_11_4),
  (11, 5, wSmall_11_5),
  (11, 9, wSmall_11_9),
  (13, 3, wSmall_13_3),
  (13, 9, wSmall_13_9),
  (19, 4, wSmall_19_4),
  (19, 6, wSmall_19_6),
  (19, 7, wSmall_19_7),
  (19, 11, wSmall_19_11),
  (19, 16, wSmall_19_16),
  (19, 17, wSmall_19_17),
  (21, 4, wSmall_21_4),
  (21, 16, wSmall_21_16),
  (23, 2, wSmall_23_2),
  (23, 3, wSmall_23_3),
  (23, 4, wSmall_23_4),
  (23, 8, wSmall_23_8),
  (23, 13, wSmall_23_13),
  (23, 16, wSmall_23_16),
  (23, 18, wSmall_23_18),
  (25, 11, wSmall_25_11),
  (25, 16, wSmall_25_16),
  (27, 10, wSmall_27_10),
  (27, 19, wSmall_27_19),
  (27, 22, wSmall_27_22),
  (29, 24, wSmall_29_24),
  (31, 28, wSmall_31_28),
  (37, 34, wSmall_37_34)
]

lemma smallTable_all_ok : smallTable.all (fun e => checkSmall3 e.1 e.2.1 e.2.2) = true := by
  simp [smallTable, wSmall_7_2_ok, wSmall_7_4_ok, wSmall_9_4_ok, wSmall_9_7_ok, wSmall_11_3_ok, wSmall_11_4_ok, wSmall_11_5_ok, wSmall_11_9_ok, wSmall_13_3_ok, wSmall_13_9_ok, wSmall_19_4_ok, wSmall_19_6_ok, wSmall_19_7_ok, wSmall_19_11_ok, wSmall_19_16_ok, wSmall_19_17_ok, wSmall_21_4_ok, wSmall_21_16_ok, wSmall_23_2_ok, wSmall_23_3_ok, wSmall_23_4_ok, wSmall_23_8_ok, wSmall_23_13_ok, wSmall_23_16_ok, wSmall_23_18_ok, wSmall_25_11_ok, wSmall_25_16_ok, wSmall_27_10_ok, wSmall_27_19_ok, wSmall_27_22_ok, wSmall_29_24_ok, wSmall_31_28_ok, wSmall_37_34_ok]

def lookupSmall (m k : ℕ) : Option (Witness V3N) :=
  (smallTable.find? (fun e => e.1 == m && e.2.1 == k)).map (fun e => e.2.2)

lemma lookupSmall_ok {m k : ℕ} {w : Witness V3N} (h : lookupSmall m k = some w) :
    checkSmall3 m k w = true := by
  unfold lookupSmall at h
  rcases Option.map_eq_some_iff.mp h with ⟨e, hfind, rfl⟩
  have hmem : e ∈ smallTable := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  have hall := List.all_eq_true.mp smallTable_all_ok e hmem
  rw [hpred.1, hpred.2] at hall
  exact hall

def oddPartAux : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 == 0 then oddPartAux fuel (n / 2) else n

def oddPart (n : ℕ) : ℕ := oddPartAux n n

def compTotient (m : ℕ) : ℕ :=
  ((List.range m).filter (fun x => Nat.gcd m x == 1)).length

lemma compTotient_eq (m : ℕ) : compTotient m = Nat.totient m := by
  unfold compTotient
  rw [Nat.totient, ← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  congr 1
  ext x
  simp [Nat.Coprime]

def powMod (k : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m => (k * powMod k e m) % m

lemma powMod_eq (k e m : ℕ) : powMod k e m = k ^ e % m := by
  induction e with
  | zero => simp [powMod]
  | succ e ih =>
    simp only [powMod, ih, pow_succ', Nat.mul_mod, Nat.mod_mod_of_dvd _ (dvd_refl m)]

def isValidMKWith (m ot k : ℕ) : Bool :=
  (2 ≤ k) && (k < m) && (Nat.gcd k m == 1) && (powMod k ot m == 1)

def checkOneM (m : ℕ) : Bool :=
  let ot := oddPart (compTotient m)
  (List.range m).all (fun k =>
    (26 ≤ m && 13 ≤ k && k + 13 ≤ m) ||
    !isValidMKWith m ot k ||
    checkMetaAny m k ||
    (lookupSmall m k).isSome)


def coversDiffs (verts : List V2I) (diffs : List (ℤ × ℤ)) : Bool :=
  verts.all (fun p => verts.all (fun q =>
    p == q || p.1 != q.1 || p.2.1 != q.2.1 ||
    diffs.contains (p.2.2.1 - q.2.2.1, p.2.2.2 - q.2.2.2) ||
    diffs.contains (q.2.2.1 - p.2.2.1, q.2.2.2 - p.2.2.2)))

def checkDiffs (diffs : List (ℤ × ℤ)) (m k : ℕ) : Bool :=
  diffs.all (fun d => (d.1 + (k : ℤ) * d.2) % (m : ℤ) != 0)

lemma nodup_of_checkDiffs (w : Witness V2I) (diffs : List (ℤ × ℤ)) (m k : ℕ)
    (hnd0 : w.allVerts.Nodup)
    (hcov : coversDiffs w.allVerts diffs = true)
    (hchk : checkDiffs diffs m k = true) :
    (w.allVerts.map (evalMeta m k)).Nodup := by
  rw [List.nodup_map_iff_inj_on hnd0]
  intro p hp q hq heq
  by_contra hne
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcov p hp) q hq
  simp only [evalMeta, Prod.mk.injEq] at heq
  rcases heq with ⟨hs, hk, hmod⟩
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_true_eq] at h1
  have hmem : (p.2.2.1 - q.2.2.1, p.2.2.2 - q.2.2.2) ∈ diffs ∨
      (q.2.2.1 - p.2.2.1, q.2.2.2 - p.2.2.2) ∈ diffs := by
    rcases h1 with (((h | h) | h) | h) | h
    · exact absurd h hne
    · exact absurd hs h
    · exact absurd hk h
    · exact Or.inl h
    · exact Or.inr h
  have hdvd : (m : ℤ) ∣ (p.2.2.1 - q.2.2.1) + (k : ℤ) * (p.2.2.2 - q.2.2.2) := by
    have h0 := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
    convert h0 using 1; ring
  rcases hmem with hm1 | hm2
  · have hnz := List.all_eq_true.mp hchk _ hm1
    simp only [bne_iff_ne, ne_eq] at hnz
    exact hnz (Int.emod_eq_zero_of_dvd hdvd)
  · have hnz := List.all_eq_true.mp hchk _ hm2
    simp only [bne_iff_ne, ne_eq] at hnz
    have hdvd2 : (m : ℤ) ∣ (q.2.2.1 - p.2.2.1) + (k : ℤ) * (q.2.2.2 - p.2.2.2) := by
      have : (q.2.2.1 - p.2.2.1) + (k : ℤ) * (q.2.2.2 - p.2.2.2) =
          -((p.2.2.1 - q.2.2.1) + (k : ℤ) * (p.2.2.2 - q.2.2.2)) := by ring
      rw [this]; exact dvd_neg.mpr hdvd
    exact hnz (Int.emod_eq_zero_of_dvd hdvd2)

def diffsW2 : List (ℤ × ℤ) := [(0, 8), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), ((-1 : ℤ), 2), ((-1 : ℤ), 1), (1, 0), (1, 8), (1, 9), (1, 10), (0, 10), (0, 9), ((-1 : ℤ), 10), ((-1 : ℤ), 9), ((-1 : ℤ), 8), (1, 1), (1, 2), ((-1 : ℤ), 3), (1, 7), ((-1 : ℤ), 4), (1, 6), ((-1 : ℤ), 5), (1, 5), ((-1 : ℤ), 6), (1, 4), ((-1 : ℤ), 7), (1, 3), (1, 11), (0, 11), (1, 12), (0, 12), ((-1 : ℤ), 12), ((-1 : ℤ), 11)]
lemma metaW2_nodup_base : metaW2.allVerts.Nodup := by rw [← listNodupBool_iff]; decide
lemma metaW2_diffs_cover : coversDiffs metaW2.allVerts diffsW2 = true := by decide
def diffsW3 : List (ℤ × ℤ) := [(4, 3), (1, 0), (2, 0), (3, 0), (3, 3), ((-2 : ℤ), 1), ((-1 : ℤ), 1), (0, 1), (5, 3), (6, 3), (6, 4), (5, 4), (4, 4), (2, 3), (1, 3), (6, 2), (5, 2), (4, 2), (2, 1), (1, 1), ((-3 : ℤ), 1), (3, 4), (4, 0), ((-4 : ℤ), 1), (2, 4), (0, 3), (5, 0), ((-5 : ℤ), 1), (1, 4), (3, 2), (3, 1), (7, 3), (7, 4), (8, 3), (8, 4), (7, 2), (8, 2), (0, 2), (5, 1), (1, 2)]
lemma metaW3_nodup_base : metaW3.allVerts.Nodup := by rw [← listNodupBool_iff]; decide
lemma metaW3_diffs_cover : coversDiffs metaW3.allVerts diffsW3 = true := by decide
def diffsW4 : List (ℤ × ℤ) := [((-4 : ℤ), 3), (1, 0), (2, 0), (3, 0), ((-3 : ℤ), 3), (2, 1), (1, 1), (0, 1), ((-5 : ℤ), 3), ((-6 : ℤ), 3), ((-6 : ℤ), 4), ((-5 : ℤ), 4), ((-4 : ℤ), 4), ((-2 : ℤ), 3), ((-1 : ℤ), 3), ((-6 : ℤ), 2), ((-5 : ℤ), 2), ((-4 : ℤ), 2), ((-2 : ℤ), 1), ((-1 : ℤ), 1), (3, 1), ((-3 : ℤ), 4), (4, 0), (4, 1), ((-2 : ℤ), 4), (0, 3), (5, 0), (5, 1), ((-1 : ℤ), 4), ((-3 : ℤ), 2), ((-3 : ℤ), 1), ((-7 : ℤ), 3), ((-7 : ℤ), 4), ((-8 : ℤ), 3), ((-8 : ℤ), 4), ((-7 : ℤ), 2), ((-8 : ℤ), 2), (0, 2), ((-5 : ℤ), 1), ((-1 : ℤ), 2)]
lemma metaW4_nodup_base : metaW4.allVerts.Nodup := by rw [← listNodupBool_iff]; decide
lemma metaW4_diffs_cover : coversDiffs metaW4.allVerts diffsW4 = true := by decide
def diffsW5 : List (ℤ × ℤ) := [(2, 5), (1, 0), (1, 5), (2, 0), ((-2 : ℤ), 1), ((-1 : ℤ), 1), (0, 1), (3, 5), (4, 5), (4, 6), (3, 6), (2, 6), (4, 4), (3, 4), (2, 4), (2, 1), (1, 1), (0, 5), (3, 0), ((-3 : ℤ), 1), (1, 6), (1, 4), (3, 1), (5, 5), (5, 6), (6, 5), (6, 6), (5, 4), (6, 4), (0, 2), (0, 3), (0, 4), (3, 2), (1, 2), (3, 3), (1, 3)]
lemma metaW5_nodup_base : metaW5.allVerts.Nodup := by rw [← listNodupBool_iff]; decide
lemma metaW5_diffs_cover : coversDiffs metaW5.allVerts diffsW5 = true := by decide
def diffsW6 : List (ℤ × ℤ) := [((-2 : ℤ), 5), (1, 0), ((-1 : ℤ), 5), (2, 0), (2, 1), (1, 1), (0, 1), ((-3 : ℤ), 5), ((-4 : ℤ), 5), ((-4 : ℤ), 6), ((-3 : ℤ), 6), ((-2 : ℤ), 6), ((-4 : ℤ), 4), ((-3 : ℤ), 4), ((-2 : ℤ), 4), ((-2 : ℤ), 1), ((-1 : ℤ), 1), (0, 5), (3, 0), (3, 1), ((-1 : ℤ), 6), ((-1 : ℤ), 4), ((-3 : ℤ), 1), ((-5 : ℤ), 5), ((-5 : ℤ), 6), ((-6 : ℤ), 5), ((-6 : ℤ), 6), ((-5 : ℤ), 4), ((-6 : ℤ), 4), (0, 2), (0, 3), (0, 4), ((-3 : ℤ), 2), ((-1 : ℤ), 2), ((-3 : ℤ), 3), ((-1 : ℤ), 3)]
lemma metaW6_nodup_base : metaW6.allVerts.Nodup := by rw [← listNodupBool_iff]; decide
lemma metaW6_diffs_cover : coversDiffs metaW6.allVerts diffsW6 = true := by decide

def checkDiffsAny (m k : ℕ) : Bool :=
  checkDiffs diffsW2 m k || checkDiffs diffsW3 m k || checkDiffs diffsW4 m k ||
  checkDiffs diffsW5 m k || checkDiffs diffsW6 m k

lemma solve_diffsAny {Q : Type} [Group Q] [Fintype Q] {a b : Q} {N : Subgroup Q}
    [N.Normal] (haN : a ∈ N) (hbN : b ∉ N) {m k : ℕ} (hm : orderOf a = m)
    (hconj : b⁻¹ * a * b = a ^ k) (h : checkDiffsAny m k = true) :
    HaarGoal Q a b := by
  simp only [checkDiffsAny, Bool.or_eq_true] at h
  rcases h with (((h2 | h3) | h4) | h5) | h6
  · exact lift_meta_W haN hbN hm hconj metaW2 metaW2_struct metaW2_coset
      (nodup_of_checkDiffs metaW2 diffsW2 m k metaW2_nodup_base metaW2_diffs_cover h2)
  · exact lift_meta_W haN hbN hm hconj metaW3 metaW3_struct metaW3_coset
      (nodup_of_checkDiffs metaW3 diffsW3 m k metaW3_nodup_base metaW3_diffs_cover h3)
  · exact lift_meta_W haN hbN hm hconj metaW4 metaW4_struct metaW4_coset
      (nodup_of_checkDiffs metaW4 diffsW4 m k metaW4_nodup_base metaW4_diffs_cover h4)
  · exact lift_meta_W haN hbN hm hconj metaW5 metaW5_struct metaW5_coset
      (nodup_of_checkDiffs metaW5 diffsW5 m k metaW5_nodup_base metaW5_diffs_cover h5)
  · exact lift_meta_W haN hbN hm hconj metaW6 metaW6_struct metaW6_coset
      (nodup_of_checkDiffs metaW6 diffsW6 m k metaW6_nodup_base metaW6_diffs_cover h6)

def checkMidM (m : ℕ) : Bool :=
  (List.range 11).all (fun j =>
    let c := j + 2
    (Nat.gcd c m != 1 || checkDiffsAny m c) &&
    (Nat.gcd (m - c) m != 1 || checkDiffsAny m (m - c)))

lemma check_mid_0 : (List.range 18).all (fun i => checkMidM (2 * i + 39)) = true := by decide
lemma check_mid_1 : (List.range 18).all (fun i => checkMidM (2 * (i + 18) + 39)) = true := by decide
lemma check_mid_2 : (List.range 18).all (fun i => checkMidM (2 * (i + 36) + 39)) = true := by decide

lemma check_mid_all : ∀ i < 54, checkMidM (2 * i + 39) = true := by
  intro i hi
  by_cases h0 : i < 18
  · exact List.all_eq_true.mp check_mid_0 i (List.mem_range.mpr h0)
  · by_cases h1 : i < 36
    · have := List.all_eq_true.mp check_mid_1 (i - 18) (List.mem_range.mpr (by omega))
      simpa [show i - 18 + 18 = i by omega] using this
    · have := List.all_eq_true.mp check_mid_2 (i - 36) (List.mem_range.mpr (by omega))
      simpa [show i - 36 + 36 = i by omega] using this

lemma check_small_0 : (List.range 12).all (fun i => checkOneM (2 * i + 3)) = true := by decide
lemma check_small_1 : (List.range 6).all (fun i => checkOneM (2 * (i + 12) + 3)) = true := by decide

lemma check_range_3_to_37 : ∀ i < 18, checkOneM (2 * i + 3) = true := by
  intro i hi
  by_cases h0 : i < 12
  · exact List.all_eq_true.mp check_small_0 i (List.mem_range.mpr h0)
  · have := List.all_eq_true.mp check_small_1 (i - 12) (List.mem_range.mpr (by omega))
    simpa [show i - 12 + 12 = i by omega] using this

lemma dvd_oddPartAux_of_odd {d : ℕ} (hodd : Odd d) :
    ∀ fuel n : ℕ, d ∣ n → d ∣ oddPartAux fuel n := by
  intro fuel
  induction fuel with
  | zero => intro n h; exact h
  | succ f ih =>
    intro n hdvd
    unfold oddPartAux
    split_ifs with h
    · have hmod : n % 2 = 0 := by simpa using h
      have h2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hcop : Nat.Coprime d 2 := Nat.coprime_two_right.mpr hodd
      have hdiv : d ∣ n / 2 := by
        rcases h2 with ⟨q, hq⟩
        have hq' : n / 2 = q := by omega
        rw [hq']
        rw [hq] at hdvd
        exact hcop.dvd_of_dvd_mul_left hdvd
      exact ih (n / 2) hdiv
    · exact hdvd

lemma dvd_oddPart_of_odd {d n : ℕ} (hodd : Odd d) (hdvd : d ∣ n) : d ∣ oddPart n :=
  dvd_oddPartAux_of_odd hodd n n hdvd

lemma conj_pow_iter {Q : Type} [Group Q] {a b : Q} {k : ℕ} (hconj : b⁻¹ * a * b = a ^ k) :
    ∀ n : ℕ, (b ^ n)⁻¹ * a * b ^ n = a ^ (k ^ n) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc (b ^ (n + 1))⁻¹ * a * b ^ (n + 1)
        = b⁻¹ * ((b ^ n)⁻¹ * a * b ^ n) * b := by rw [pow_succ]; group
      _ = b⁻¹ * a ^ (k ^ n) * b := by rw [ih]
      _ = (b⁻¹ * a * b) ^ (k ^ n) := (inv_conj_pow a b (k ^ n)).symm
      _ = (a ^ k) ^ (k ^ n) := by rw [hconj]
      _ = a ^ (k ^ (n + 1)) := by rw [← pow_mul, ← pow_succ']

lemma solve_caseA {Q : Type} [Group Q] [Fintype Q] {a b : Q} {N : Subgroup Q}
    [N.Normal] (hodd : Odd (Nat.card Q)) (hnc : ¬ Commute a b)
    (haN : a ∈ N) (hbN : b ∉ N)
    (hc_in : b⁻¹ * a * b ∈ Subgroup.zpowers a) :
    HaarGoal Q a b := by
  let m := orderOf a
  have hoddF : Odd (Fintype.card Q) := by rwa [← Nat.card_eq_fintype_card]
  have hm_pos : 0 < m := orderOf_pos a
  have hm_odd : Odd m := hoddF.of_dvd_nat orderOf_dvd_card
  have ha1 : a ≠ 1 := fun h => hnc (by rw [h]; exact Commute.one_left b)
  have hm_ge3 : 3 ≤ m := by
    have hne1 : m ≠ 1 := fun h => ha1 (orderOf_eq_one_iff.mp h)
    rcases hm_odd with ⟨t, ht⟩; omega
  rcases hc_in with ⟨z, hz⟩
  let k : ℕ := (z % (m : ℤ)).toNat
  have hk_lt : k < m := by
    have h1 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (by omega)
    have h2 : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos z (by omega)
    omega
  have hconj : b⁻¹ * a * b = a ^ k := by
    rw [← hz, ← zpow_natCast]
    have hkz : (k : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))
    rw [hkz]
    have hdvd : ((orderOf a : ℕ) : ℤ) ∣ z - z % (m : ℤ) := by
      show (m : ℤ) ∣ z - z % (m : ℤ)
      exact ⟨z / (m : ℤ), by linarith [Int.emod_add_mul_ediv z (m : ℤ)]⟩
    have h1 : a ^ (z - z % (m : ℤ)) = 1 := orderOf_dvd_iff_zpow_eq_one.mp hdvd
    rw [zpow_sub, mul_inv_eq_one] at h1
    exact h1
  have hk_ne0 : k ≠ 0 := by
    intro h0; rw [h0, pow_zero] at hconj
    have : a = 1 := by
      have := congrArg (fun x => b * x * b⁻¹) hconj
      simpa [mul_assoc] using this
    exact ha1 this
  have hk_ne1 : k ≠ 1 := by
    intro h1; rw [h1, pow_one] at hconj
    exact hnc (by rw [Commute, SemiconjBy]; calc a * b = b * (b⁻¹ * a * b) := by group
      _ = b * a := by rw [hconj])
  have hk_ge2 : 2 ≤ k := by omega
  have hordb_odd : Odd (orderOf b) := hoddF.of_dvd_nat orderOf_dvd_card
  have hpow_b : a ^ (k ^ orderOf b) = a := by
    have h := conj_pow_iter hconj (orderOf b)
    rw [pow_orderOf_eq_one, inv_one, one_mul, mul_one] at h
    exact h.symm
  have hdvd_pow : m ∣ k ^ orderOf b - 1 := by
    have h1 : a ^ (k ^ orderOf b) = a ^ 1 := by simpa using hpow_b
    have h2 : k ^ orderOf b ≡ 1 [MOD orderOf a] := pow_eq_pow_iff_modEq.mp h1
    change k ^ orderOf b % m = 1 % m at h2
    rw [Nat.mod_eq_of_lt (by omega : 1 < m)] at h2
    have hpos : 1 ≤ k ^ orderOf b := Nat.one_le_pow _ _ (by omega)
    have hmeq : 1 ≡ k ^ orderOf b [MOD m] := by
      change 1 % m = k ^ orderOf b % m
      rw [h2, Nat.mod_eq_of_lt (by omega : 1 < m)]
    exact (Nat.modEq_iff_dvd' hpos).mp hmeq
  have hcop : Nat.Coprime k m := by
    refine Nat.coprime_of_dvd' (fun p hp hpk hpm => ?_)
    have hpdvd : p ∣ k ^ orderOf b := dvd_pow hpk (Nat.ne_of_gt (orderOf_pos b))
    have hp1 : p ∣ k ^ orderOf b - 1 := dvd_trans hpm hdvd_pow
    have hpos : 1 ≤ k ^ orderOf b := Nat.one_le_pow _ _ (by omega)
    have hp_one : p ∣ 1 := by
      have hsub := Nat.dvd_sub hpdvd hp1
      have h1 : k ^ orderOf b - (k ^ orderOf b - 1) = 1 := by omega
      rwa [h1] at hsub
    exact hp_one
  have hk_ne_sub1 : k + 1 ≠ m := by
    intro hkm
    have : NeZero m := ⟨by omega⟩
    have hmod1 : (k : ZMod m) ^ orderOf b = 1 := by
      have h1 : ((k ^ orderOf b : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
        rw [ZMod.natCast_eq_natCast_iff']
        have hpos : 1 ≤ k ^ orderOf b := Nat.one_le_pow _ _ (by omega)
        rcases hdvd_pow with ⟨q, hq⟩
        have hkq : k ^ orderOf b = 1 + m * q := by omega
        rw [hkq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simpa using h1
    have hkeq : (k : ZMod m) = -1 := by
      have : ((k + 1 : ℕ) : ZMod m) = 0 := by rw [hkm, ZMod.natCast_self]
      push_cast at this
      exact eq_neg_of_add_eq_zero_left this
    rw [hkeq, Odd.neg_one_pow hordb_odd] at hmod1
    have h2 : (2 : ZMod m) = 0 := by
      have := congrArg (fun x : ZMod m => x + 1) hmod1
      norm_num at this
      exact this.symm
    have hdvd2 : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2
    have := Nat.le_of_dvd (by decide) hdvd2
    omega
  by_cases hm147 : 147 ≤ m
  · by_cases hkmid : 13 ≤ k ∧ k + 13 ≤ m
    · exact lift_meta_W haN hbN rfl hconj metaW1 metaW1_struct metaW1_coset
        (metaW1_eval_nodup (by omega) hkmid.1 hkmid.2)
    · have hksmall : (2 ≤ k ∧ k ≤ 12) ∨ (m ≤ k + 12 ∧ k + 2 ≤ m) := by omega
      exact lift_meta_W haN hbN rfl hconj metaW2 metaW2_struct metaW2_coset
        (metaW2_eval_nodup hm147 hksmall)
  · by_cases hm39 : 39 ≤ m
    · by_cases hkmid : 13 ≤ k ∧ k + 13 ≤ m
      · exact lift_meta_W haN hbN rfl hconj metaW1 metaW1_struct metaW1_coset
          (metaW1_eval_nodup (by omega) hkmid.1 hkmid.2)
      · rcases hm_odd with ⟨i, hi⟩
        have hi_lt : i - 19 < 54 := by omega
        have hm_eq : 2 * (i - 19) + 39 = m := by omega
        have hmid := check_mid_all (i - 19) hi_lt
        rw [hm_eq] at hmid
        unfold checkMidM at hmid
        have hcop_eq : Nat.gcd k m = 1 := hcop
        by_cases hklo : k ≤ 12
        · have hj_lt : k - 2 < 11 := by omega
          have hstep := List.all_eq_true.mp hmid (k - 2) (List.mem_range.mpr hj_lt)
          have hck : k - 2 + 2 = k := by omega
          simp only [hck, hcop_eq, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hstep
          exact solve_diffsAny haN hbN rfl hconj hstep.1
        · have hj_lt : m - k - 2 < 11 := by omega
          have hstep := List.all_eq_true.mp hmid (m - k - 2) (List.mem_range.mpr hj_lt)
          have hck : m - (m - k - 2 + 2) = k := by omega
          simp only [hck, hcop_eq, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hstep
          exact solve_diffsAny haN hbN rfl hconj hstep.2
    · have hvalid : isValidMKWith m (oddPart (compTotient m)) k = true := by
        have : NeZero m := ⟨by omega⟩
        let ku : (ZMod m)ˣ := ZMod.unitOfCoprime k hcop
        have hku_pow : ku ^ orderOf b = 1 := by
          ext
          simp only [Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime, ku]
          have hpos : 1 ≤ k ^ orderOf b := Nat.one_le_pow _ _ (by omega)
          rcases hdvd_pow with ⟨q, hq⟩
          have hkq : k ^ orderOf b = 1 + m * q := by omega
          have : ((k ^ orderOf b : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
            rw [ZMod.natCast_eq_natCast_iff', hkq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          simpa using this
        have hord_dvd_b : orderOf ku ∣ orderOf b := orderOf_dvd_of_pow_eq_one hku_pow
        have hord_odd : Odd (orderOf ku) := hordb_odd.of_dvd_nat hord_dvd_b
        have hord_dvd_phi : orderOf ku ∣ Nat.totient m := by
          rw [← ZMod.card_units_eq_totient]
          exact orderOf_dvd_card
        have hord_dvd_odd : orderOf ku ∣ oddPart (compTotient m) := by
          rw [compTotient_eq]
          exact dvd_oddPart_of_odd hord_odd hord_dvd_phi
        have hku_odd : ku ^ oddPart (compTotient m) = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp hord_dvd_odd
        have hmod1 : k ^ oddPart (compTotient m) % m = 1 := by
          have hv := congrArg Units.val hku_odd
          simp only [Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime, ku] at hv
          have hv' : ((k ^ oddPart (compTotient m) : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
            simpa using hv
          have hEq := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hv'
          rwa [Nat.mod_eq_of_lt (by omega : 1 < m)] at hEq
        simp only [isValidMKWith, powMod_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨⟨⟨hk_ge2, hk_lt⟩, hcop⟩, hmod1⟩
      rcases hm_odd with ⟨i, hi⟩
      have hi_lt : i - 1 < 18 := by omega
      have hm_eq : 2 * (i - 1) + 3 = m := by omega
      have hchk := check_range_3_to_37 (i - 1) hi_lt
      rw [hm_eq] at hchk
      unfold checkOneM at hchk
      have hchk2 := List.all_eq_true.mp hchk k (List.mem_range.mpr hk_lt)
      simp only [hvalid, Bool.not_true, Bool.or_false, Bool.or_eq_true] at hchk2
      rcases hchk2 with (hmid | hany) | hsome
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hmid
        exact lift_meta_W haN hbN rfl hconj metaW1 metaW1_struct metaW1_coset
          (metaW1_eval_nodup hmid.1.1 hmid.1.2 hmid.2)
      · exact solve_metaAny haN hbN rfl hconj hany
      · rcases Option.isSome_iff_exists.mp hsome with ⟨w, hw⟩
        exact lift_small3 hodd haN hbN rfl hconj w (lookupSmall_ok hw)

/-! ### Part 4: Canonical Case & Main Theorem -/

lemma solve_canonical {Q : Type} [Group Q] [Fintype Q] {a b : Q} {N : Subgroup Q}
    (hodd : Odd (Nat.card Q)) (hnc : ¬ Commute a b)
    (hN_norm : N.Normal) (hN_comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v)
    (haN : a ∈ N) (hbN : b ∉ N)
    (hnot : ¬ (13 ≤ orderOf a ∧ b⁻¹ * a * b ∉ Subgroup.zpowers a)) :
    HaarGoal Q a b := by
  have : N.Normal := hN_norm
  by_cases hcin : b⁻¹ * a * b ∈ Subgroup.zpowers a
  · exact solve_caseA hodd hnc haN hbN hcin
  · have hlt : orderOf a < 13 := by
      by_contra hge
      exact hnot ⟨by omega, hcin⟩
    exact solve_caseB hodd hnc hN_norm hN_comm haN hbN hlt hcin

theorem main : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro Q _ _ a b _ hodd hnc hexN _ _ _
  obtain ⟨N, hN_norm, _, hN_comm, _, hcol, hnot⟩ := hexN
  apply haarGoal_to_exists
  rcases hcol with haN | hbN | habN
  · have hbN : b ∉ N := fun hb => hnc (hN_comm a haN b hb)
    have hnot' : ¬ (13 ≤ orderOf a ∧ b⁻¹ * a * b ∉ Subgroup.zpowers a) :=
      fun h => hnot (Or.inl ⟨haN, hbN, h.1, h.2⟩)
    exact solve_canonical hodd hnc hN_norm hN_comm haN hbN hnot'
  · have haN : a ∉ N := fun ha => hnc (hN_comm a ha b hbN)
    have hnc' : ¬ Commute b a := fun h => hnc h.symm
    have hnot' : ¬ (13 ≤ orderOf b ∧ a⁻¹ * b * a ∉ Subgroup.zpowers b) :=
      fun h => hnot (Or.inr (Or.inl ⟨hbN, haN, h.1, h.2⟩))
    exact haarGoal_swap (solve_canonical hodd hnc' hN_norm hN_comm hbN haN hnot')
  · have haN : a ∉ N := fun ha => by
      have hb : b ∈ N := by
        have := N.mul_mem ha habN
        simpa [mul_assoc] using this
      exact hnc (hN_comm a ha b hb)
    have ha'N : a⁻¹ ∉ N := fun h => haN (by simpa using N.inv_mem h)
    have hnc' : ¬ Commute (a⁻¹ * b) a⁻¹ := by
      intro hc
      apply hnc
      rw [Commute, SemiconjBy] at hc ⊢
      calc a * b = a * a * ((a⁻¹ * b) * a⁻¹) * a := by group
        _ = a * a * (a⁻¹ * (a⁻¹ * b)) * a := by rw [hc]
        _ = b * a := by group
    have hnot' : ¬ (13 ≤ orderOf (a⁻¹ * b) ∧ (a⁻¹)⁻¹ * (a⁻¹ * b) * a⁻¹ ∉ Subgroup.zpowers (a⁻¹ * b)) := by
      rw [inv_inv]
      exact fun h => hnot (Or.inr (Or.inr ⟨habN, haN, h.1, h.2⟩))
    exact haarGoal_shift (solve_canonical hodd hnc' hN_norm hN_comm habN ha'N hnot')

end H2Proof


theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := H2Proof.main
