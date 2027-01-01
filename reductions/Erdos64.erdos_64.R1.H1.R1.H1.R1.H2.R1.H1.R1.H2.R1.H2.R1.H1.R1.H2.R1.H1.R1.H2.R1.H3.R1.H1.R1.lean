import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1

/-!
# Structural reduction of `R1.H3.R1.H1` for cyclic quotients `Q ⧸ N` with distinct marks

Given a finite odd-order 2-generated non-abelian group `Q = ⟨a, b⟩` with a nontrivial
abelian normal subgroup `N` such that `Q ⧸ N` is cyclic of order `d ≥ 5` and the three
marks `1, aN, bN ∈ Q ⧸ N` are pairwise distinct, we pull back `Haar(ZMod d; {0, α, β})`
configurations along `Q ↠ Q ⧸ N ≅ Multiplicative (ZMod d)`.

This reduction completely discharges:
1. **All infinitely many odd `d ≥ 21`**: via a universal 45-difference `ℤ²` `l = 4`
   `θ = true` witness `wRawZ`, 8 universal 1D `l ≤ 3` witnesses covering all primitive
   linear relations of `diffsRawZ` under `S₃` Haar symmetry (all width `≤ 20 < d`), and
   3 universal `l = 3` prism witnesses (`3α = 0`, `5α = 0`, `3(α + β) = 0`).
2. **All five small orders `d ∈ {9, 13, 15, 17, 19}`**: via `Aut(ZMod d) × S₃` orbit
   reduction and 17 explicit `l ≤ 3` `θ = true` witnesses verified by kernel `decide`.

The only residual cases are the three finite prime cyclic quotient orders where
`Haar(ZMod d; {0, α, β})` has quotient-level obstructions:
- `H1`: `|Q ⧸ N| = 5`
- `H2`: `|Q ⧸ N| = 7`
- `H3`: `|Q ⧸ N| = 11`
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1


/-- Additive Haar goal on `ZMod d`. -/
private def HaarZMod (d : ℕ) (α β : ZMod d) : Prop :=
  ∃ (l : ℕ) (θ : Bool) (U : Bool → Bool × ZMod d) (W : Fin 3 → ℕ → Bool × ZMod d),
    1 ≤ l ∧ l ≤ 4 ∧ (θ = false → 2 ≤ l) ∧
    Function.Injective U ∧
    (∀ e, W e 0 = U (![false,false,!θ] e)) ∧
    (∀ e, W e (2 ^ l) = U (![true,θ,true] e)) ∧
    (∀ e i, i < 2 ^ l →
      (SimpleGraph.fromRel (fun u v : Bool × ZMod d =>
        u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = α + u.2 ∨ v.2 = β + u.2))).Adj
        (W e i) (W e (i+1))) ∧
    (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
    (∀ e i, 0 < i → i < 2 ^ l → ∀ e' j, 0 < j → j < 2 ^ l →
      W e i = W e' j → e = e' ∧ i = j)

private lemma haarZMod_swap {d : ℕ} {α β : ZMod d} (h : HaarZMod d β α) : HaarZMod d α β := by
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

private lemma haarZMod_shift {d : ℕ} {α β : ZMod d} (h : HaarZMod d (-α) (β - α)) : HaarZMod d α β := by
  rcases h with ⟨l, θ, U, W, hl1, hl4, hθ, hU, hW0, hW1, hWe, hWa, hWs⟩
  let φ : Bool × ZMod d → Bool × ZMod d := fun p => (p.1, if p.1 then α + p.2 else p.2)
  have hφ : Function.Injective φ := by
    intro ⟨s1, g1⟩ ⟨s2, g2⟩ heq
    simp only [φ, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hg⟩
    cases s1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hg; subst hg; rfl
    · simp only [↓reduceIte, add_right_inj] at hg; subst hg; rfl
  refine ⟨l, θ, φ ∘ U, fun e i => φ (W e i), hl1, hl4, hθ, hφ.comp hU,
    fun e => by simp [hW0], fun e => by simp [hW1], ?_,
    fun e i h0 hi c heq => hWa e i h0 hi c (hφ heq),
    fun e i h0 hi e' j h0' hj heq => hWs e i h0 hi e' j h0' hj (hφ heq)⟩
  intro e i hi
  have hadj := hWe e i hi
  rw [SimpleGraph.fromRel_adj] at hadj ⊢
  refine ⟨fun heq => hadj.1 (hφ heq), ?_⟩
  rcases hadj.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; refine ⟨h1, h2, ?_⟩
    simp only [φ, h1, h2, Bool.false_eq_true, ↓reduceIte]
    rcases h3 with h3 | h3 | h3
    · right; left; rw [h3]
    · left; rw [h3]; ring
    · right; right; rw [h3]; ring
  · right; refine ⟨h1, h2, ?_⟩
    simp only [φ, h1, h2, Bool.false_eq_true, ↓reduceIte]
    rcases h3 with h3 | h3 | h3
    · right; left; rw [h3]
    · left; rw [h3]; ring
    · right; right; rw [h3]; ring

private lemma haarZMod_scale {d : ℕ} {α β : ZMod d} (u : (ZMod d)ˣ)
    (h : HaarZMod d ((u : ZMod d) * α) ((u : ZMod d) * β)) : HaarZMod d α β := by
  rcases h with ⟨l, θ, U, W, hl1, hl4, hθ, hU, hW0, hW1, hWe, hWa, hWs⟩
  let φ : Bool × ZMod d → Bool × ZMod d := fun p => (p.1, (u⁻¹ : (ZMod d)ˣ) * p.2)
  have hφ : Function.Injective φ := by
    intro ⟨s1, g1⟩ ⟨s2, g2⟩ heq
    simp only [φ, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hg⟩
    have hg' := congrArg (fun x => (u : ZMod d) * x) hg
    simp only [← mul_assoc, Units.mul_inv, one_mul] at hg'
    subst hg'; rfl
  refine ⟨l, θ, φ ∘ U, fun e i => φ (W e i), hl1, hl4, hθ, hφ.comp hU,
    fun e => by simp [hW0], fun e => by simp [hW1], ?_,
    fun e i h0 hi c heq => hWa e i h0 hi c (hφ heq),
    fun e i h0 hi e' j h0' hj heq => hWs e i h0 hi e' j h0' hj (hφ heq)⟩
  intro e i hi
  have hadj := hWe e i hi
  rw [SimpleGraph.fromRel_adj] at hadj ⊢
  refine ⟨fun heq => hadj.1 (hφ heq), ?_⟩
  rcases hadj.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; refine ⟨h1, h2, ?_⟩
    simp only [φ]
    rcases h3 with h3 | h3 | h3
    · left; rw [h3]
    · right; left; rw [h3, mul_add, ← mul_assoc, Units.inv_mul, one_mul]
    · right; right; rw [h3, mul_add, ← mul_assoc, Units.inv_mul, one_mul]
  · right; refine ⟨h1, h2, ?_⟩
    simp only [φ]
    rcases h3 with h3 | h3 | h3
    · left; rw [h3]
    · right; left; rw [h3, mul_add, ← mul_assoc, Units.inv_mul, one_mul]
    · right; right; rw [h3, mul_add, ← mul_assoc, Units.inv_mul, one_mul]

/-! ### Generic Witness Lifter for `ZMod d` -/

private structure Witness (α : Type) where
  l : ℕ
  θ : Bool
  u0 : α
  u1 : α
  p0 : List α
  p1 : List α
  p2 : List α

private def Witness.path {α : Type} (w : Witness α) (e : Fin 3) : List α :=
  match e with
  | ⟨0, _⟩ => w.p0
  | ⟨1, _⟩ => w.p1
  | ⟨2, _⟩ => w.p2

private def Witness.U {α : Type} (w : Witness α) (c : Bool) : α :=
  if c then w.u1 else w.u0

private def allAdj {α : Type} (edge : α → α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => edge x y && allAdj edge (y :: rest)

private def checkWitnessStruct {α : Type} [DecidableEq α] (edge : α → α → Bool) (w : Witness α) : Bool :=
  let L := 2 ^ w.l
  (1 ≤ w.l) && (w.l ≤ 4) && (w.θ || 2 ≤ w.l) &&
  (w.p0.length == L + 1) && (w.p1.length == L + 1) && (w.p2.length == L + 1) &&
  (w.p0.head? == some w.u0) && (w.p0.getLast? == some w.u1) &&
  (w.p1.head? == some w.u0) && (w.p1.getLast? == some (w.U w.θ)) &&
  (w.p2.head? == some (w.U (!w.θ))) && (w.p2.getLast? == some w.u1) &&
  allAdj edge w.p0 && allAdj edge w.p1 && allAdj edge w.p2

private def Witness.allVerts {α : Type} (w : Witness α) : List α :=
  [w.u0, w.u1] ++ w.p0.tail.dropLast ++ w.p1.tail.dropLast ++ w.p2.tail.dropLast

private def listNodupBool {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNodupBool xs

private lemma listNodupBool_iff {α : Type} [DecidableEq α] (l : List α) :
    listNodupBool l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [listNodupBool]
  | cons x xs ih => simp [listNodupBool, ih, List.nodup_cons]

private lemma allAdj_getElem {α : Type} (edge : α → α → Bool) (l : List α)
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

private lemma getElem_mem_tail_dropLast {α : Type} (l : List α) (i : ℕ) (h0 : 0 < i) (hi : i + 1 < l.length) :
    l[i] = (l.tail.dropLast)[i - 1]'(by simp; omega) := by
  cases l with
  | nil => simp at hi
  | cons x xs =>
    cases i with
    | zero => omega
    | succ j =>
      simp only [List.tail_cons, Nat.add_sub_cancel]
      rw [List.getElem_dropLast]; rfl

private lemma lift_witness_zmod {d : ℕ} {α β : ZMod d} {γ : Type} [DecidableEq γ]
    (edge : γ → γ → Bool) (embed : γ → Bool × ZMod d) (w : Witness γ)
    (hstruct : checkWitnessStruct edge w = true)
    (hnodup : (w.allVerts.map embed).Nodup)
    (hedge : ∀ u v, edge u v = true →
      (SimpleGraph.fromRel (fun p q : Bool × ZMod d =>
        p.1 = false ∧ q.1 = true ∧ (q.2 = p.2 ∨ q.2 = α + p.2 ∨ q.2 = β + p.2))).Adj
        (embed u) (embed v)) :
    HaarZMod d α β := by
  simp only [checkWitnessStruct, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hstruct
  rcases hstruct with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl1, hl4⟩, hθ⟩, hlen0⟩, hlen1⟩, hlen2⟩,
    hh0⟩, hl0⟩, hh1⟩, hl1'⟩, hh2⟩, hl2⟩, ha0⟩, ha1⟩, ha2⟩
  have hlen : ∀ e : Fin 3, (w.path e).length = 2 ^ w.l + 1 := by
    intro e; fin_cases e <;> assumption
  have hpos : ∀ e : Fin 3, 0 < (w.path e).length := fun e => by rw [hlen e]; exact Nat.succ_pos _
  let U : Bool → Bool × ZMod d := fun c => embed (w.U c)
  let W : Fin 3 → ℕ → Bool × ZMod d := fun e i => embed ((w.path e).getD i w.u0)
  have hgetD : ∀ e i (hi : i < (w.path e).length), (w.path e).getD i w.u0 = (w.path e)[i] := by
    intro e i hi; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hflat : w.allVerts = [w.u0, w.u1] ++ w.p0.tail.dropLast ++ w.p1.tail.dropLast ++ w.p2.tail.dropLast := rfl
  rw [hflat] at hnodup
  have hnodup' : ([embed w.u0, embed w.u1] ++
      (w.p0.tail.dropLast.map embed ++ (w.p1.tail.dropLast.map embed ++ w.p2.tail.dropLast.map embed))).Nodup := by
    simpa [List.map_append, List.append_assoc] using hnodup
  rw [List.nodup_append] at hnodup'
  rcases hnodup' with ⟨hU_nd, hInt_nd, hDisj⟩
  have hU_ne : embed w.u0 ≠ embed w.u1 := by simpa [List.nodup_cons] using hU_nd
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
      apply Option.some.inj; rw [hhead]
      fin_cases e
      · simpa [Witness.path, Witness.U] using hh0
      · simpa [Witness.path, Witness.U] using hh1
      · simpa [Witness.path] using hh2
    rw [heq]
  · intro e
    have hlt : 2 ^ w.l < (w.path e).length := by rw [hlen e]; exact Nat.lt_succ_self _
    simp only [W, U, hgetD e (2 ^ w.l) hlt]
    have hlast : some ((w.path e)[2 ^ w.l]'hlt) = (w.path e).getLast? := by
      rw [List.getLast?_eq_getElem?, show (w.path e).length - 1 = 2 ^ w.l by rw [hlen e, Nat.add_sub_cancel],
        List.getElem?_eq_getElem hlt]
    have heq : (w.path e)[2 ^ w.l]'hlt = w.U (![true, w.θ, true] e) := by
      apply Option.some.inj; rw [hlast]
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
    have hmemU : embed (w.U c) ∈ [embed w.u0, embed w.u1] := by cases c <;> simp [Witness.U]
    have hmemI : embed ((w.path e)[i]'hi0) ∈
        (w.p0.tail.dropLast.map embed ++ (w.p1.tail.dropLast.map embed ++ w.p2.tail.dropLast.map embed)) := by
      rw [getElem_mem_tail_dropLast (w.path e) i h0 hi1]
      fin_cases e
      · exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem _))
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem _)))
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem _)))
    rw [heq] at hmemI
    exact hDisj _ hmemU _ hmemI rfl
  · intro e i h0 hi e' j h0' hj heq
    have hi1 : i + 1 < (w.path e).length := by rw [hlen e]; omega
    have hi0 : i < (w.path e).length := by omega
    have hj1 : j + 1 < (w.path e').length := by rw [hlen e']; omega
    have hj0 : j < (w.path e').length := by omega
    simp only [W, hgetD e i hi0, hgetD e' j hj0] at heq
    rw [getElem_mem_tail_dropLast (w.path e) i h0 hi1,
        getElem_mem_tail_dropLast (w.path e') j h0' hj1] at heq
    have hidx : ∀ (L : List γ) (hnd : (L.map embed).Nodup) (x y : ℕ)
        (hx : x < L.length) (hy : y < L.length), embed L[x] = embed L[y] → x = y := by
      intro L hnd x y hx hy h
      have h' : (L.map embed)[x]'(by simpa using hx) = (L.map embed)[y]'(by simpa using hy) := by simpa using h
      exact (List.Nodup.getElem_inj_iff hnd).mp h'
    fin_cases e <;> fin_cases e'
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

/-! ### Part 1: 1D Universal Witnesses on `ZMod d` (for `d ≥ 21`) -/

private abbrev V1I := Bool × ℤ

private def edge1D (s1 s2 : ℤ) (u v : V1I) : Bool :=
  let dir (p q : V1I) : Bool :=
    (!p.1) && q.1 && (q.2 == p.2 || q.2 == s1 + p.2 || q.2 == s2 + p.2)
  dir u v || dir v u

private def check1D (s1 s2 lo hi : ℤ) (w : Witness V1I) : Bool :=
  checkWitnessStruct (edge1D s1 s2) w &&
  listNodupBool w.allVerts &&
  w.allVerts.all (fun p => decide (lo ≤ p.2 ∧ p.2 ≤ hi))

private lemma lift_1D {d : ℕ} (s1 s2 lo hi : ℤ) (hd : (hi - lo : ℤ) < (d : ℤ))
    (w : Witness V1I) (hok : check1D s1 s2 lo hi w = true) :
    HaarZMod d (s1 : ZMod d) (s2 : ZMod d) := by
  simp only [check1D, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hstruct, hnd⟩, hall⟩
  rw [listNodupBool_iff] at hnd
  let emb : V1I → Bool × ZMod d := fun p => (p.1, (p.2 : ZMod d))
  have hmap_nd : (w.allVerts.map emb).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    intro ⟨b1, x1⟩ hp ⟨b2, x2⟩ hq heq
    have hp' := hall _ hp; have hq' := hall _ hq
    simp only [emb, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hx⟩
    have hdvd : (d : ℤ) ∣ x1 - x2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa [sub_eq_zero] using hx
    rcases hdvd with ⟨q, hq_eq⟩
    have hq0 : q = 0 := by
      have : q ≤ -1 ∨ q = 0 ∨ 1 ≤ q := by omega
      rcases this with h1 | h2 | h3
      · exfalso; nlinarith
      · exact h2
      · exfalso; nlinarith
    have hx_eq : x1 = x2 := by nlinarith
    rw [hx_eq]
  refine lift_witness_zmod (edge1D s1 s2) emb w hstruct hmap_nd ?_
  intro u v huv
  simp only [edge1D, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at huv
  rw [SimpleGraph.fromRel_adj]
  rcases huv with ⟨⟨hu, hv⟩, hstep⟩ | ⟨⟨hv, hu⟩, hstep⟩
  · refine ⟨fun heq => by have := congrArg Prod.fst heq; simp [emb, hu, hv] at this, Or.inl ⟨hu, hv, ?_⟩⟩
    rcases hstep with (h | h) | h
    · left; simp [emb, h]
    · right; left; simp [emb, h]
    · right; right; simp [emb, h]
  · refine ⟨fun heq => by have := congrArg Prod.fst heq; simp [emb, hu, hv] at this, Or.inr ⟨hv, hu, ?_⟩⟩
    rcases hstep with (h | h) | h
    · left; simp [emb, h]
    · right; left; simp [emb, h]
    · right; right; simp [emb, h]

private def w1D_1_2 : Witness V1I := { l := 2, θ := false, u0 := (false, 0), u1 := (false, 3), p0 := [(false, 0), (true, 2), (false, 1), (true, 3), (false, 3)], p1 := [(false, 0), (true, 0), (false, (-1 : ℤ)), (true, 1), (false, 0)], p2 := [(false, 3), (true, 4), (false, 4), (true, 5), (false, 3)] }
private lemma w1D_1_2_ok : check1D 1 2 (-1 : ℤ) 5 w1D_1_2 = true := by decide
private def w1D_1_3 : Witness V1I := { l := 3, θ := false, u0 := (false, 0), u1 := (false, 5), p0 := [(false, 0), (true, 3), (false, 2), (true, 2), (false, 1), (true, 4), (false, 3), (true, 6), (false, 5)], p1 := [(false, 0), (true, 0), (false, (-3 : ℤ)), (true, (-3 : ℤ)), (false, (-4 : ℤ)), (true, (-1 : ℤ)), (false, (-2 : ℤ)), (true, 1), (false, 0)], p2 := [(false, 5), (true, 5), (false, 4), (true, 7), (false, 6), (true, 9), (false, 8), (true, 8), (false, 5)] }
private lemma w1D_1_3_ok : check1D 1 3 (-4 : ℤ) 9 w1D_1_3 = true := by decide
private def w1D_1_4 : Witness V1I := { l := 3, θ := true, u0 := (false, 0), u1 := (false, (-9 : ℤ)), p0 := [(false, 0), (true, 0), (false, (-4 : ℤ)), (true, (-3 : ℤ)), (false, (-7 : ℤ)), (true, (-7 : ℤ)), (false, (-8 : ℤ)), (true, (-8 : ℤ)), (false, (-9 : ℤ))], p1 := [(false, 0), (true, 1), (false, (-3 : ℤ)), (true, (-2 : ℤ)), (false, (-6 : ℤ)), (true, (-6 : ℤ)), (false, (-10 : ℤ)), (true, (-9 : ℤ)), (false, (-9 : ℤ))], p2 := [(false, 0), (true, 4), (false, 3), (true, 3), (false, (-1 : ℤ)), (true, (-1 : ℤ)), (false, (-5 : ℤ)), (true, (-5 : ℤ)), (false, (-9 : ℤ))] }
private lemma w1D_1_4_ok : check1D 1 4 (-10 : ℤ) 4 w1D_1_4 = true := by decide
private def w1D_1_5 : Witness V1I := { l := 3, θ := true, u0 := (false, 0), u1 := (false, (-7 : ℤ)), p0 := [(false, 0), (true, 0), (false, (-5 : ℤ)), (true, (-5 : ℤ)), (false, (-10 : ℤ)), (true, (-10 : ℤ)), (false, (-11 : ℤ)), (true, (-6 : ℤ)), (false, (-7 : ℤ))], p1 := [(false, 0), (true, 1), (false, (-4 : ℤ)), (true, (-4 : ℤ)), (false, (-9 : ℤ)), (true, (-8 : ℤ)), (false, (-8 : ℤ)), (true, (-7 : ℤ)), (false, (-7 : ℤ))], p2 := [(false, 0), (true, 5), (false, 4), (true, 4), (false, (-1 : ℤ)), (true, (-1 : ℤ)), (false, (-2 : ℤ)), (true, (-2 : ℤ)), (false, (-7 : ℤ))] }
private lemma w1D_1_5_ok : check1D 1 5 (-11 : ℤ) 5 w1D_1_5 = true := by decide
private def w1D_2_5 : Witness V1I := { l := 3, θ := true, u0 := (false, 0), u1 := (false, (-9 : ℤ)), p0 := [(false, 0), (true, 0), (false, (-5 : ℤ)), (true, (-5 : ℤ)), (false, (-10 : ℤ)), (true, (-10 : ℤ)), (false, (-12 : ℤ)), (true, (-7 : ℤ)), (false, (-9 : ℤ))], p1 := [(false, 0), (true, 2), (false, (-3 : ℤ)), (true, (-3 : ℤ)), (false, (-8 : ℤ)), (true, (-6 : ℤ)), (false, (-11 : ℤ)), (true, (-9 : ℤ)), (false, (-9 : ℤ))], p2 := [(false, 0), (true, 5), (false, 3), (true, 3), (false, (-2 : ℤ)), (true, (-2 : ℤ)), (false, (-4 : ℤ)), (true, (-4 : ℤ)), (false, (-9 : ℤ))] }
private lemma w1D_2_5_ok : check1D 2 5 (-12 : ℤ) 5 w1D_2_5 = true := by decide
private def w1D_1_6 : Witness V1I := { l := 3, θ := true, u0 := (false, 0), u1 := (false, (-8 : ℤ)), p0 := [(false, 0), (true, 0), (false, (-6 : ℤ)), (true, (-6 : ℤ)), (false, (-12 : ℤ)), (true, (-12 : ℤ)), (false, (-13 : ℤ)), (true, (-7 : ℤ)), (false, (-8 : ℤ))], p1 := [(false, 0), (true, 1), (false, (-5 : ℤ)), (true, (-4 : ℤ)), (false, (-10 : ℤ)), (true, (-9 : ℤ)), (false, (-9 : ℤ)), (true, (-8 : ℤ)), (false, (-8 : ℤ))], p2 := [(false, 0), (true, 6), (false, 5), (true, 5), (false, (-1 : ℤ)), (true, (-1 : ℤ)), (false, (-2 : ℤ)), (true, (-2 : ℤ)), (false, (-8 : ℤ))] }
private lemma w1D_1_6_ok : check1D 1 6 (-13 : ℤ) 6 w1D_1_6 = true := by decide
private def w1D_2_7 : Witness V1I := { l := 3, θ := true, u0 := (false, 0), u1 := (false, (-6 : ℤ)), p0 := [(false, 0), (true, 0), (false, (-7 : ℤ)), (true, (-7 : ℤ)), (false, (-9 : ℤ)), (true, (-9 : ℤ)), (false, (-11 : ℤ)), (true, (-4 : ℤ)), (false, (-6 : ℤ))], p1 := [(false, 0), (true, 2), (false, (-5 : ℤ)), (true, (-3 : ℤ)), (false, (-10 : ℤ)), (true, (-8 : ℤ)), (false, (-8 : ℤ)), (true, (-6 : ℤ)), (false, (-6 : ℤ))], p2 := [(false, 0), (true, 7), (false, 5), (true, 5), (false, 3), (true, 3), (false, 1), (true, 1), (false, (-6 : ℤ))] }
private lemma w1D_2_7_ok : check1D 2 7 (-11 : ℤ) 7 w1D_2_7 = true := by decide
private def w1D_3_7 : Witness V1I := { l := 3, θ := true, u0 := (false, 0), u1 := (false, (-9 : ℤ)), p0 := [(false, 0), (true, 0), (false, (-7 : ℤ)), (true, (-7 : ℤ)), (false, (-10 : ℤ)), (true, (-10 : ℤ)), (false, (-13 : ℤ)), (true, (-6 : ℤ)), (false, (-9 : ℤ))], p1 := [(false, 0), (true, 3), (false, (-4 : ℤ)), (true, (-1 : ℤ)), (false, (-8 : ℤ)), (true, (-5 : ℤ)), (false, (-12 : ℤ)), (true, (-9 : ℤ)), (false, (-9 : ℤ))], p2 := [(false, 0), (true, 7), (false, 4), (true, 4), (false, 1), (true, 1), (false, (-2 : ℤ)), (true, (-2 : ℤ)), (false, (-9 : ℤ))] }
private lemma w1D_3_7_ok : check1D 3 7 (-13 : ℤ) 7 w1D_3_7 = true := by decide

/-- Bezout reduction: if `s2 * α - s1 * β = 0` with `gcd(s1, s2) = 1` and `⟨α, β⟩ = ZMod d`,
then `(α, β) = (s1 * γ, s2 * γ)` for a unit `γ : (ZMod d)ˣ`. -/
private lemma solve_prim_rel {d : ℕ} {α β : ZMod d} (hgen : AddSubgroup.closure ({α, β} : Set (ZMod d)) = ⊤)
    (s1 s2 p q : ℤ) (hbez : p * s1 + q * s2 = 1)
    (hrel : (s2 : ZMod d) * α = (s1 : ZMod d) * β)
    (h1d : HaarZMod d (s1 : ZMod d) (s2 : ZMod d)) :
    HaarZMod d α β := by
  let γ : ZMod d := (p : ZMod d) * α + (q : ZMod d) * β
  have hα : (s1 : ZMod d) * γ = α := by
    dsimp only [γ]
    calc (s1 : ZMod d) * ((p : ZMod d) * α + (q : ZMod d) * β)
        = ((p : ZMod d) * (s1 : ZMod d)) * α + (q : ZMod d) * ((s1 : ZMod d) * β) := by ring
      _ = ((p : ZMod d) * (s1 : ZMod d)) * α + (q : ZMod d) * ((s2 : ZMod d) * α) := by rw [← hrel]
      _ = (((p * s1 + q * s2 : ℤ) : ZMod d)) * α := by push_cast; ring
      _ = α := by rw [hbez]; simp
  have hβ : (s2 : ZMod d) * γ = β := by
    dsimp only [γ]
    calc (s2 : ZMod d) * ((p : ZMod d) * α + (q : ZMod d) * β)
        = (p : ZMod d) * ((s2 : ZMod d) * α) + ((q : ZMod d) * (s2 : ZMod d)) * β := by ring
      _ = (p : ZMod d) * ((s1 : ZMod d) * β) + ((q : ZMod d) * (s2 : ZMod d)) * β := by rw [hrel]
      _ = (((p * s1 + q * s2 : ℤ) : ZMod d)) * β := by push_cast; ring
      _ = β := by rw [hbez]; simp
  have hγ_unit : IsUnit γ := by
    have hmem : (1 : ZMod d) ∈ AddSubgroup.zmultiples γ := by
      have hsub : AddSubgroup.closure ({α, β} : Set (ZMod d)) ≤ AddSubgroup.zmultiples γ := by
        rw [AddSubgroup.closure_le]
        intro x hx
        rcases hx with rfl | rfl
        · exact ⟨s1, by simpa [zsmul_eq_mul] using hα⟩
        · exact ⟨s2, by simpa [zsmul_eq_mul] using hβ⟩
      rw [hgen] at hsub
      exact hsub (AddSubgroup.mem_top 1)
    rcases hmem with ⟨k, hk⟩
    dsimp only at hk
    rw [zsmul_eq_mul] at hk
    exact ⟨⟨γ, (k : ZMod d), by rw [mul_comm]; exact hk, hk⟩, rfl⟩
  rcases hγ_unit with ⟨u, hu⟩
  apply haarZMod_scale u⁻¹
  have h1 : ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * α = (s1 : ZMod d) := by
    rw [← hα, ← hu]; simp [mul_left_comm]
  have h2 : ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * β = (s2 : ZMod d) := by
    rw [← hβ, ← hu]; simp [mul_left_comm]
  rw [h1, h2]
  exact h1d

/-! ### Part 2: Prism Witnesses (`3*α=0`, `5*α=0`, `3*(α+β)=0`) -/

private abbrev VPr := Bool × ℕ × ℤ

private def edgePrism (m : ℕ) (s1 s2 : ℕ × ℤ) (u v : VPr) : Bool :=
  let dir (p q : VPr) : Bool :=
    (!p.1) && q.1 &&
    ((q.2.1 == p.2.1 && q.2.2 == p.2.2) ||
     (q.2.1 == (p.2.1 + s1.1) % m && q.2.2 == p.2.2 + s1.2) ||
     (q.2.1 == (p.2.1 + s2.1) % m && q.2.2 == p.2.2 + s2.2))
  dir u v || dir v u

private def checkPrism (m : ℕ) (s1 s2 : ℕ × ℤ) (lo hi : ℤ) (w : Witness VPr) : Bool :=
  checkWitnessStruct (edgePrism m s1 s2) w &&
  listNodupBool w.allVerts &&
  w.allVerts.all (fun p => p.2.1 < m && decide (lo ≤ p.2.2 ∧ p.2.2 ≤ hi))

private def wPr_p3 : Witness VPr := { l := 3, θ := false, u0 := (false, 0, 0), u1 := (false, 0, 2), p0 := [(false, 0, 0), (true, 0, 1), (false, 2, 1), (true, 2, 1), (false, 1, 1), (true, 1, 1), (false, 0, 1), (true, 0, 2), (false, 0, 2)], p1 := [(false, 0, 0), (true, 0, 0), (false, 0, (-1 : ℤ)), (true, 0, (-1 : ℤ)), (false, 2, (-1 : ℤ)), (true, 2, (-1 : ℤ)), (false, 1, (-1 : ℤ)), (true, 1, 0), (false, 0, 0)], p2 := [(false, 0, 2), (true, 1, 2), (false, 1, 2), (true, 2, 2), (false, 2, 2), (true, 2, 3), (false, 2, 3), (true, 0, 3), (false, 0, 2)] }
private lemma wPr_p3_ok : checkPrism 3 (1, 0) (0, 1) (-1) 3 wPr_p3 = true := by decide

private def wPr_p5 : Witness VPr := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 3, (-2 : ℤ)), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, (-1 : ℤ)), (true, 0, (-1 : ℤ)), (false, 0, (-2 : ℤ)), (true, 0, (-2 : ℤ)), (false, 4, (-2 : ℤ)), (true, 4, (-2 : ℤ)), (false, 3, (-2 : ℤ))], p1 := [(false, 0, 0), (true, 1, 0), (false, 1, (-1 : ℤ)), (true, 1, (-1 : ℤ)), (false, 1, (-2 : ℤ)), (true, 2, (-2 : ℤ)), (false, 2, (-2 : ℤ)), (true, 3, (-2 : ℤ)), (false, 3, (-2 : ℤ))], p2 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 0), (true, 2, 0), (false, 2, (-1 : ℤ)), (true, 3, (-1 : ℤ)), (false, 3, (-2 : ℤ))] }
private lemma wPr_p5_ok : checkPrism 5 (1, 0) (0, 1) (-2) 1 wPr_p5 = true := by decide

private def wPr_t3 : Witness VPr := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 1, 0), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, (-1 : ℤ)), (true, 0, (-1 : ℤ)), (false, 0, (-2 : ℤ)), (true, 0, (-2 : ℤ)), (false, 2, (-1 : ℤ)), (true, 2, (-1 : ℤ)), (false, 1, 0)], p1 := [(false, 0, 0), (true, 0, 1), (false, 2, 2), (true, 2, 3), (false, 2, 3), (true, 0, 2), (false, 0, 2), (true, 1, 1), (false, 1, 0)], p2 := [(false, 0, 0), (true, 1, (-1 : ℤ)), (false, 1, (-2 : ℤ)), (true, 2, (-3 : ℤ)), (false, 2, (-3 : ℤ)), (true, 2, (-2 : ℤ)), (false, 1, (-1 : ℤ)), (true, 1, 0), (false, 1, 0)] }
private lemma wPr_t3_ok : checkPrism 3 (0, 1) (1, -1) (-3) 3 wPr_t3 = true := by decide

private lemma lift_prism {d m : ℕ} [NeZero d] {α β g1 g2 : ZMod d}
    (hm_prime : Nat.Prime m)
    (hg1_ne : g1 ≠ 0) (hg1_m : (m : ZMod d) * g1 = 0)
    (hgen : AddSubgroup.closure ({g1, g2} : Set (ZMod d)) = ⊤)
    (s1 s2 : ℕ × ℤ)
    (hα : α = (s1.1 : ZMod d) * g1 + (s1.2 : ZMod d) * g2)
    (hβ : β = (s2.1 : ZMod d) * g1 + (s2.2 : ZMod d) * g2)
    (lo hi : ℤ) (hwidth : (m : ℤ) * (hi - lo) < (d : ℤ))
    (w : Witness VPr) (hok : checkPrism m s1 s2 lo hi w = true) :
    HaarZMod d α β := by
  simp only [checkPrism, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hstruct, hnd⟩, hall⟩
  rw [listNodupBool_iff] at hnd
  have hord1 : addOrderOf g1 = m := by
    have hdvd : addOrderOf g1 ∣ m := addOrderOf_dvd_of_nsmul_eq_zero (by simpa [nsmul_eq_mul] using hg1_m)
    rcases (Nat.dvd_prime hm_prime).mp hdvd with h1 | hm
    · exfalso; have h0 := addOrderOf_nsmul_eq_zero g1; rw [h1, one_nsmul] at h0; exact hg1_ne h0
    · exact hm
  -- Every element of ZMod d is in ⟨g1⟩ + ⟨g2⟩, so |ZMod d / ⟨g1⟩| = d / m divides the order of g2 mod ⟨g1⟩
  let S : AddSubgroup (ZMod d) := AddSubgroup.zmultiples g1
  have hScard : Nat.card S = m := by
    rw [Nat.card_zmultiples, hord1]
  have hqcard : m * Nat.card (ZMod d ⧸ S) = d := by
    have hlag := S.card_mul_index
    rw [hScard, Nat.card_zmod] at hlag
    simpa [AddSubgroup.index] using hlag
  let emb : VPr → Bool × ZMod d := fun p => (p.1, (p.2.1 : ZMod d) * g1 + (p.2.2 : ZMod d) * g2)
  have hmap_nd : (w.allVerts.map emb).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    intro ⟨b1, r1, t1⟩ hp ⟨b2, r2, t2⟩ hq heq
    have hp' := hall _ hp; have hq' := hall _ hq
    simp only [emb, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hg⟩
    have ht_mem : ((t1 - t2 : ℤ) : ZMod d) * g2 ∈ S := by
      refine ⟨(r2 : ℤ) - (r1 : ℤ), ?_⟩
      dsimp only
      rw [zsmul_eq_mul]
      have hg' : (r1 : ZMod d) * g1 + (t1 : ZMod d) * g2 =
          (r2 : ZMod d) * g1 + (t2 : ZMod d) * g2 := hg
      simp only [Int.cast_sub, Int.cast_natCast]
      linear_combination -hg'
    have hq_gen : AddSubgroup.zmultiples (QuotientAddGroup.mk' S g2) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rcases QuotientAddGroup.mk'_surjective S x with ⟨y, rfl⟩
      have hsub : AddSubgroup.closure ({g1, g2} : Set (ZMod d)) ≤
          (AddSubgroup.zmultiples (QuotientAddGroup.mk' S g2)).comap (QuotientAddGroup.mk' S) := by
        rw [AddSubgroup.closure_le]
        intro z hz
        rcases hz with hz | hz
        · rw [hz]
          change QuotientAddGroup.mk' S g1 ∈ AddSubgroup.zmultiples (QuotientAddGroup.mk' S g2)
          refine ⟨0, ?_⟩
          simp only [zero_zsmul]
          symm
          exact (QuotientAddGroup.eq_zero_iff g1).mpr ⟨1, by simp⟩
        · rw [hz]; exact ⟨1, by simp⟩
      rw [hgen] at hsub
      exact hsub (AddSubgroup.mem_top y)
    have hord2 : addOrderOf (QuotientAddGroup.mk' S g2) = Nat.card (ZMod d ⧸ S) := by
      rw [← Nat.card_zmultiples, hq_gen]
      exact Nat.card_congr (Equiv.Set.univ (ZMod d ⧸ S))
    have ht_zero : (t1 - t2) • (QuotientAddGroup.mk' S g2) = 0 := by
      rw [← map_zsmul]
      exact (QuotientAddGroup.eq_zero_iff ((t1 - t2) • g2)).mpr (by simpa [zsmul_eq_mul] using ht_mem)
    have hdvd_t : ((Nat.card (ZMod d ⧸ S) : ℕ) : ℤ) ∣ t1 - t2 := by
      rw [← hord2]
      exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr ht_zero
    have ht_eq : t1 = t2 := by
      rcases hdvd_t with ⟨q, hq_eq⟩
      have hqZ : (m : ℤ) * (Nat.card (ZMod d ⧸ S) : ℤ) = (d : ℤ) := by exact_mod_cast hqcard
      have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_prime.pos
      have hlt : |t1 - t2| < (Nat.card (ZMod d ⧸ S) : ℤ) := by
        rw [abs_lt]; constructor <;> nlinarith
      have hq0 : q = 0 := by
        have : q ≤ -1 ∨ q = 0 ∨ 1 ≤ q := by omega
        rcases this with h1 | h2 | h3
        · exfalso; rw [abs_lt] at hlt; nlinarith
        · exact h2
        · exfalso; rw [abs_lt] at hlt; nlinarith
      nlinarith
    subst ht_eq
    have hr_eq_g : (r1 : ZMod d) * g1 = (r2 : ZMod d) * g1 := by linear_combination hg
    have hr_eq : r1 = r2 := by
      have hns : r1 • g1 = r2 • g1 := by simpa [nsmul_eq_mul] using hr_eq_g
      have hmod : r1 ≡ r2 [MOD addOrderOf g1] := nsmul_eq_nsmul_iff_modEq.mp hns
      rw [hord1] at hmod
      change r1 % m = r2 % m at hmod
      rw [Nat.mod_eq_of_lt hp'.1, Nat.mod_eq_of_lt hq'.1] at hmod
      exact hmod
    subst hr_eq; rfl
  refine lift_witness_zmod (edgePrism m s1 s2) emb w hstruct hmap_nd ?_
  intro u v huv
  have hmod_g1 : ∀ n : ℕ, ((n % m : ℕ) : ZMod d) * g1 = (n : ZMod d) * g1 := by
    intro n
    have hdiv : (n : ZMod d) = ((m : ZMod d) * ((n / m : ℕ) : ZMod d)) + ((n % m : ℕ) : ZMod d) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
    calc ((n % m : ℕ) : ZMod d) * g1
        = ((n / m : ℕ) : ZMod d) * ((m : ZMod d) * g1) + ((n % m : ℕ) : ZMod d) * g1 := by rw [hg1_m, mul_zero, zero_add]
      _ = ((m : ZMod d) * ((n / m : ℕ) : ZMod d) + ((n % m : ℕ) : ZMod d)) * g1 := by ring
      _ = (n : ZMod d) * g1 := by rw [← hdiv]
  simp only [edgePrism, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at huv
  rw [SimpleGraph.fromRel_adj]
  rcases huv with ⟨⟨hu, hv⟩, hstep⟩ | ⟨⟨hv, hu⟩, hstep⟩
  · refine ⟨fun heq => by have := congrArg Prod.fst heq; simp [emb, hu, hv] at this, Or.inl ⟨hu, hv, ?_⟩⟩
    rcases hstep with (⟨hr, ht⟩ | ⟨hr, ht⟩) | ⟨hr, ht⟩
    · left; simp [emb, hr, ht]
    · right; left; simp only [emb, hr, ht, hmod_g1, hα]; push_cast; ring
    · right; right; simp only [emb, hr, ht, hmod_g1, hβ]; push_cast; ring
  · refine ⟨fun heq => by have := congrArg Prod.fst heq; simp [emb, hu, hv] at this, Or.inr ⟨hv, hu, ?_⟩⟩
    rcases hstep with (⟨hr, ht⟩ | ⟨hr, ht⟩) | ⟨hr, ht⟩
    · left; simp [emb, hr, ht]
    · right; left; simp only [emb, hr, ht, hmod_g1, hα]; push_cast; ring
    · right; right; simp only [emb, hr, ht, hmod_g1, hβ]; push_cast; ring

/-! ### Part 3: Universal `rawZ` on `ZMod d` + Dichotomy for `d ≥ 21` -/

private abbrev V2I := Bool × ℤ × ℤ

private def edgeZ2 (u v : V2I) : Bool :=
  let dir (p q : V2I) : Bool :=
    (!p.1) && q.1 &&
    ((q.2.1 == p.2.1 && q.2.2 == p.2.2) ||
     (q.2.1 == p.2.1 + 1 && q.2.2 == p.2.2) ||
     (q.2.1 == p.2.1 && q.2.2 == p.2.2 + 1))
  dir u v || dir v u

private def wRawZ : Witness V2I := { l := 4, θ := true, u0 := (false, 0, 0), u1 := (false, 3, 2), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, (-1 : ℤ)), (true, 1, (-1 : ℤ)), (false, 1, (-1 : ℤ)), (true, 2, (-1 : ℤ)), (false, 2, (-1 : ℤ)), (true, 3, (-1 : ℤ)), (false, 3, (-1 : ℤ)), (true, 4, (-1 : ℤ)), (false, 4, (-1 : ℤ)), (true, 4, 0), (false, 4, 0), (true, 4, 1), (false, 4, 1), (true, 4, 2), (false, 3, 2)], p1 := [(false, 0, 0), (true, 1, 0), (false, 1, 0), (true, 1, 1), (false, 1, 1), (true, 1, 2), (false, 1, 2), (true, 2, 2), (false, 2, 1), (true, 2, 1), (false, 2, 0), (true, 3, 0), (false, 3, 0), (true, 3, 1), (false, 3, 1), (true, 3, 2), (false, 3, 2)], p2 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 0, 2), (false, 0, 2), (true, 0, 3), (false, 0, 3), (true, 0, 4), (false, 0, 4), (true, 1, 4), (false, 1, 4), (true, 2, 4), (false, 2, 4), (true, 3, 4), (false, 3, 3), (true, 3, 3), (false, 3, 2)] }
private lemma wRawZ_struct : checkWitnessStruct edgeZ2 wRawZ = true := by decide
private lemma wRawZ_nodup : wRawZ.allVerts.Nodup := by rw [← listNodupBool_iff]; decide

private def diffsRawZ : List (ℤ × ℤ) := [(3, 2), (0, 1), ((-1 : ℤ), 1), ((-2 : ℤ), 1), ((-3 : ℤ), 1), ((-4 : ℤ), 1), (4, 0), (4, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 0), (3, 0), (3, 1), (0, 2), (0, 3), (0, 4), (1, 4), (2, 4), (3, 3), (2, 3), (1, 3), ((-1 : ℤ), 3), ((-1 : ℤ), 2), (2, 2), ((-3 : ℤ), 2), ((-2 : ℤ), 2), (4, 2), (0, 5), (1, 5), (2, 5), (3, 4), ((-1 : ℤ), 4), ((-1 : ℤ), 5), ((-2 : ℤ), 3), ((-2 : ℤ), 4), ((-2 : ℤ), 5), ((-3 : ℤ), 3), ((-3 : ℤ), 4), ((-3 : ℤ), 5), ((-4 : ℤ), 2), ((-4 : ℤ), 3), ((-4 : ℤ), 4), ((-4 : ℤ), 5)]

private def coversDiffsZ2 (verts : List V2I) (diffs : List (ℤ × ℤ)) : Bool :=
  verts.all (fun p => verts.all (fun q =>
    p == q || p.1 != q.1 ||
    diffs.contains (p.2.1 - q.2.1, p.2.2 - q.2.2) ||
    diffs.contains (q.2.1 - p.2.1, q.2.2 - p.2.2)))

private lemma wRawZ_covers : coversDiffsZ2 wRawZ.allVerts diffsRawZ = true := by decide

private lemma lift_rawZ {d : ℕ} {α β : ZMod d}
    (hno : ∀ p ∈ diffsRawZ, (p.1 : ZMod d) * α + (p.2 : ZMod d) * β ≠ 0) :
    HaarZMod d α β := by
  let emb : V2I → Bool × ZMod d := fun p => (p.1, (p.2.1 : ZMod d) * α + (p.2.2 : ZMod d) * β)
  have hmap_nd : (wRawZ.allVerts.map emb).Nodup := by
    rw [List.nodup_map_iff_inj_on wRawZ_nodup]
    intro p hp q hq heq
    by_contra hne
    have hcov := List.all_eq_true.mp (List.all_eq_true.mp wRawZ_covers p hp) q hq
    simp only [emb, Prod.mk.injEq] at heq
    rcases heq with ⟨hs, hv⟩
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.contains_eq_mem] at hcov
    have hmem : (p.2.1 - q.2.1, p.2.2 - q.2.2) ∈ diffsRawZ ∨ (q.2.1 - p.2.1, q.2.2 - p.2.2) ∈ diffsRawZ := by
      rcases hcov with ((h | h) | h) | h
      · exact absurd h hne
      · exact absurd hs h
      · exact Or.inl (of_decide_eq_true h)
      · exact Or.inr (of_decide_eq_true h)
    rcases hmem with hm | hm
    · exact hno _ hm (by dsimp only; push_cast; linear_combination hv)
    · exact hno _ hm (by dsimp only; push_cast; linear_combination -hv)
  refine lift_witness_zmod edgeZ2 emb wRawZ wRawZ_struct hmap_nd ?_
  intro u v huv
  simp only [edgeZ2, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at huv
  rw [SimpleGraph.fromRel_adj]
  rcases huv with ⟨⟨hu, hv⟩, hstep⟩ | ⟨⟨hv, hu⟩, hstep⟩
  · refine ⟨fun heq => by have := congrArg Prod.fst heq; simp [emb, hu, hv] at this, Or.inl ⟨hu, hv, ?_⟩⟩
    rcases hstep with (⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨hx, hy⟩
    · left; simp [emb, hx, hy]
    · right; left; simp only [emb, hx, hy]; push_cast; ring
    · right; right; simp only [emb, hx, hy]; push_cast; ring
  · refine ⟨fun heq => by have := congrArg Prod.fst heq; simp [emb, hu, hv] at this, Or.inr ⟨hv, hu, ?_⟩⟩
    rcases hstep with (⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨hx, hy⟩
    · left; simp [emb, hx, hy]
    · right; left; simp only [emb, hx, hy]; push_cast; ring
    · right; right; simp only [emb, hx, hy]; push_cast; ring

/-- Helper: cancel factor 2 in `ZMod d` for odd `d`. -/
private lemma cancel_two_zmod {d : ℕ} (hodd : Odd d) {x : ZMod d} (h : (2 : ZMod d) * x = 0) : x = 0 := by
  have hcop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hodd
  have hu : IsUnit (2 : ZMod d) := (ZMod.isUnit_iff_coprime 2 d).mpr hcop
  rcases hu with ⟨u, hu⟩
  have h' : (u : ZMod d) * x = 0 := by rwa [hu]
  have h'' := congrArg (fun y => ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * y) h'
  simpa [← mul_assoc] using h''

/-- Closure preservation under S_3 symmetries. -/
private lemma closure_swap {d : ℕ} {α β : ZMod d} (h : AddSubgroup.closure ({α, β} : Set (ZMod d)) = ⊤) :
    AddSubgroup.closure ({β, α} : Set (ZMod d)) = ⊤ := by
  rwa [Set.pair_comm]

private lemma closure_shift {d : ℕ} {α β : ZMod d} (h : AddSubgroup.closure ({α, β} : Set (ZMod d)) = ⊤) :
    AddSubgroup.closure ({-α, β - α} : Set (ZMod d)) = ⊤ := by
  rw [eq_top_iff, ← h, AddSubgroup.closure_le]
  intro x hx
  rcases hx with hx | hx
  · rw [hx]
    have h1 : -α ∈ AddSubgroup.closure ({-α, β - α} : Set (ZMod d)) := AddSubgroup.subset_closure (Or.inl rfl)
    simpa using AddSubgroup.neg_mem _ h1
  · rw [hx]
    have h1 : -α ∈ AddSubgroup.closure ({-α, β - α} : Set (ZMod d)) := AddSubgroup.subset_closure (Or.inl rfl)
    have h2 : β - α ∈ AddSubgroup.closure ({-α, β - α} : Set (ZMod d)) := AddSubgroup.subset_closure (Or.inr rfl)
    have h3 := AddSubgroup.sub_mem _ h2 h1
    simpa [sub_neg_eq_add, sub_add_cancel] using h3

/-- Handle any primitive relation `s2 * α = s1 * β` for our 8 orbits when `d ≥ 21`. -/
private lemma solve_ge21_1D {d : ℕ} (hd : 21 ≤ d) {α β : ZMod d}
    (hgen : AddSubgroup.closure ({α, β} : Set (ZMod d)) = ⊤)
    (h : ((2 : ZMod d) * α = (1 : ZMod d) * β) ∨
         ((3 : ZMod d) * α = (1 : ZMod d) * β) ∨
         ((4 : ZMod d) * α = (1 : ZMod d) * β) ∨
         ((5 : ZMod d) * α = (1 : ZMod d) * β) ∨
         ((5 : ZMod d) * α = (2 : ZMod d) * β) ∨
         ((6 : ZMod d) * α = (1 : ZMod d) * β) ∨
         ((7 : ZMod d) * α = (2 : ZMod d) * β) ∨
         ((7 : ZMod d) * α = (3 : ZMod d) * β)) :
    HaarZMod d α β := by
  rcases h with h | h | h | h | h | h | h | h
  · exact solve_prim_rel hgen 1 2 1 0 (by norm_num) (by simpa using h) (lift_1D 1 2 (-1) 5 (by omega) w1D_1_2 w1D_1_2_ok)
  · exact solve_prim_rel hgen 1 3 1 0 (by norm_num) (by simpa using h) (lift_1D 1 3 (-4) 9 (by omega) w1D_1_3 w1D_1_3_ok)
  · exact solve_prim_rel hgen 1 4 1 0 (by norm_num) (by simpa using h) (lift_1D 1 4 (-10) 4 (by omega) w1D_1_4 w1D_1_4_ok)
  · exact solve_prim_rel hgen 1 5 1 0 (by norm_num) (by simpa using h) (lift_1D 1 5 (-11) 5 (by omega) w1D_1_5 w1D_1_5_ok)
  · exact solve_prim_rel hgen 2 5 (-2) 1 (by norm_num) (by simpa using h) (lift_1D 2 5 (-12) 5 (by omega) w1D_2_5 w1D_2_5_ok)
  · exact solve_prim_rel hgen 1 6 1 0 (by norm_num) (by simpa using h) (lift_1D 1 6 (-13) 6 (by omega) w1D_1_6 w1D_1_6_ok)
  · exact solve_prim_rel hgen 2 7 (-3) 1 (by norm_num) (by simpa using h) (lift_1D 2 7 (-11) 7 (by omega) w1D_2_7 w1D_2_7_ok)
  · exact solve_prim_rel hgen 3 7 (-2) 1 (by norm_num) (by simpa using h) (lift_1D 3 7 (-13) 7 (by omega) w1D_3_7 w1D_3_7_ok)


private lemma solve_ge21 {d : ℕ} [NeZero d] (hd : 21 ≤ d) (hodd : Odd d) {α β : ZMod d}
    (hgen : AddSubgroup.closure ({α, β} : Set (ZMod d)) = ⊤)
    (hα0 : α ≠ 0) (hβ0 : β ≠ 0) (hαβ : α ≠ β) :
    HaarZMod d α β := by
  by_cases hno : ∀ p ∈ diffsRawZ, (p.1 : ZMod d) * α + (p.2 : ZMod d) * β ≠ 0
  · exact lift_rawZ hno
  · push Not at hno
    rcases hno with ⟨p, hpmem, hrel⟩
    simp only [diffsRawZ, List.mem_cons, List.not_mem_nil, or_false] at hpmem
    rcases hpmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (dsimp only at hrel; try push_cast at hrel)
    ·

      exact haarZMod_shift (solve_ge21_1D hd (closure_shift hgen) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination -hrel)))))))
    ·

      exact absurd (by linear_combination hrel) hβ0
    ·

      exact absurd (by linear_combination -hrel) hαβ
    ·

      exact solve_ge21_1D hd hgen (Or.inl (by linear_combination -hrel))
    ·

      exact solve_ge21_1D hd hgen (Or.inr (Or.inl (by linear_combination -hrel)))
    ·

      exact solve_ge21_1D hd hgen (Or.inr (Or.inr (Or.inl (by linear_combination -hrel))))
    ·
      have hrel : (2 : ZMod d) * α + (0 : ZMod d) * β = 0 := cancel_two_zmod hodd (by linear_combination hrel)
      have hrel : (1 : ZMod d) * α + (0 : ZMod d) * β = 0 := cancel_two_zmod hodd (by linear_combination hrel)
      exact absurd (by linear_combination hrel) hα0
    ·

      exact haarZMod_shift (solve_ge21_1D hd (closure_shift hgen) (Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination -hrel))))))
    ·

      exact absurd (by linear_combination hrel) hα0
    ·

      exact haarZMod_shift (solve_ge21_1D hd (closure_shift hgen) (Or.inl (by linear_combination -hrel)))
    ·

      exact haarZMod_swap (haarZMod_shift (solve_ge21_1D hd (closure_shift (closure_swap hgen)) (Or.inr (Or.inl (by linear_combination -hrel)))))
    ·

      exact haarZMod_shift (solve_ge21_1D hd (closure_shift hgen) (Or.inr (Or.inl (by linear_combination -hrel))))
    ·
      have hrel : (1 : ZMod d) * α + (0 : ZMod d) * β = 0 := cancel_two_zmod hodd (by linear_combination hrel)
      exact absurd (by linear_combination hrel) hα0
    ·

      exact lift_prism (by decide) hα0 (by linear_combination hrel) hgen (1, 0) (0, 1) (by simp) (by simp) (-1) 3 (by omega) wPr_p3 wPr_p3_ok
    ·

      exact haarZMod_shift (solve_ge21_1D hd (closure_shift hgen) (Or.inr (Or.inr (Or.inl (by linear_combination -hrel)))))
    ·
      have hrel : (0 : ZMod d) * α + (1 : ZMod d) * β = 0 := cancel_two_zmod hodd (by linear_combination hrel)
      exact absurd (by linear_combination hrel) hβ0
    ·

      exact haarZMod_swap (lift_prism (by decide) hβ0 (by linear_combination hrel) (closure_swap hgen) (1, 0) (0, 1) (by simp) (by simp) (-1) 3 (by omega) wPr_p3 wPr_p3_ok)
    ·
      have hrel : (0 : ZMod d) * α + (2 : ZMod d) * β = 0 := cancel_two_zmod hodd (by linear_combination hrel)
      have hrel : (0 : ZMod d) * α + (1 : ZMod d) * β = 0 := cancel_two_zmod hodd (by linear_combination hrel)
      exact absurd (by linear_combination hrel) hβ0
    ·

      exact haarZMod_swap (haarZMod_shift (solve_ge21_1D hd (closure_shift (closure_swap hgen)) (Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination -hrel)))))))
    ·
      have hrel : (1 : ZMod d) * α + (2 : ZMod d) * β = 0 := cancel_two_zmod hodd (by linear_combination hrel)
      exact haarZMod_swap (haarZMod_shift (solve_ge21_1D hd (closure_shift (closure_swap hgen)) (Or.inr (Or.inl (by linear_combination -hrel)))))
    ·

      by_cases hab0 : α + β = 0
      · exact haarZMod_shift (solve_ge21_1D hd (closure_shift hgen) (Or.inl (by linear_combination -hab0)))
      · have hgen_t : AddSubgroup.closure ({α + β, α} : Set (ZMod d)) = ⊤ := by
          rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
          intro x hx; rcases hx with hx | hx
          · rw [hx]; exact AddSubgroup.subset_closure (Or.inr rfl)
          · rw [hx]
            have h1 : α + β ∈ AddSubgroup.closure ({α + β, α} : Set (ZMod d)) := AddSubgroup.subset_closure (Or.inl rfl)
            have h2 : α ∈ AddSubgroup.closure ({α + β, α} : Set (ZMod d)) := AddSubgroup.subset_closure (Or.inr rfl)
            simpa using AddSubgroup.sub_mem _ h1 h2
        exact lift_prism (by decide) hab0 (by linear_combination hrel) hgen_t (0, 1) (1, -1) (by simp) (by push_cast; ring) (-3) 3 (by omega) wPr_t3 wPr_t3_ok
    ·

      exact haarZMod_swap (haarZMod_shift (solve_ge21_1D hd (closure_shift (closure_swap hgen)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination -hrel))))))))
    ·

      exact haarZMod_swap (haarZMod_shift (solve_ge21_1D hd (closure_shift (closure_swap hgen)) (Or.inr (Or.inr (Or.inl (by linear_combination -hrel))))))
    ·

      exact haarZMod_swap (solve_ge21_1D hd (closure_swap hgen) (Or.inr (Or.inl (by linear_combination hrel))))
    ·

      exact haarZMod_swap (solve_ge21_1D hd (closure_swap hgen) (Or.inl (by linear_combination hrel)))
    ·
      have hrel : (1 : ZMod d) * α + (1 : ZMod d) * β = 0 := cancel_two_zmod hodd (by linear_combination hrel)
      exact haarZMod_shift (solve_ge21_1D hd (closure_shift hgen) (Or.inl (by linear_combination -hrel)))
    ·

      exact haarZMod_swap (haarZMod_shift (haarZMod_swap (solve_ge21_1D hd (closure_swap (closure_shift (closure_swap hgen))) (Or.inr (Or.inl (by linear_combination -hrel))))))
    ·
      have hrel : ((-1 : ℤ) : ZMod d) * α + (1 : ZMod d) * β = 0 := cancel_two_zmod hodd (by linear_combination hrel)
      exact absurd (by linear_combination -hrel) hαβ
    ·
      have hrel : (2 : ZMod d) * α + (1 : ZMod d) * β = 0 := cancel_two_zmod hodd (by linear_combination hrel)
      exact haarZMod_shift (solve_ge21_1D hd (closure_shift hgen) (Or.inr (Or.inl (by linear_combination -hrel))))
    ·

      have hd25 : 25 ≤ d := by
        have hdvd5 : 5 ∣ d := by
          have hord : addOrderOf β = 5 := by
            have h5β : (5 : ℕ) • β = 0 := by rw [nsmul_eq_mul]; push_cast; linear_combination hrel
            have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h5β
            rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h1 | h5
            · have h0 := addOrderOf_nsmul_eq_zero β; rw [h1, one_nsmul] at h0; exact absurd h0 hβ0
            · exact h5
          have := addOrderOf_dvd_card (x := β)
          rwa [hord, ZMod.card] at this
        rcases hdvd5 with ⟨q, hq⟩
        rcases hodd with ⟨t, ht⟩
        omega
      exact haarZMod_swap (lift_prism (by decide) hβ0 (by linear_combination hrel) (closure_swap hgen) (1, 0) (0, 1) (by simp) (by simp) (-2) 1 (by omega) wPr_p5 wPr_p5_ok)
    ·

      exact haarZMod_swap (haarZMod_shift (solve_ge21_1D hd (closure_shift (closure_swap hgen)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination -hrel)))))))))
    ·

      exact haarZMod_swap (haarZMod_shift (solve_ge21_1D hd (closure_shift (closure_swap hgen)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination -hrel))))))))))
    ·

      exact haarZMod_swap (haarZMod_shift (solve_ge21_1D hd (closure_shift (closure_swap hgen)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by linear_combination -hrel)))))))))))
    ·

      exact haarZMod_swap (solve_ge21_1D hd (closure_swap hgen) (Or.inr (Or.inr (Or.inl (by linear_combination hrel)))))
    ·

      exact haarZMod_swap (solve_ge21_1D hd (closure_swap hgen) (Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination hrel))))))
    ·

      exact haarZMod_shift (haarZMod_swap (solve_ge21_1D hd (closure_swap (closure_shift hgen)) (Or.inr (Or.inl (by linear_combination hrel)))))
    ·
      have hrel : ((-1 : ℤ) : ZMod d) * α + (2 : ZMod d) * β = 0 := cancel_two_zmod hodd (by linear_combination hrel)
      exact haarZMod_swap (solve_ge21_1D hd (closure_swap hgen) (Or.inl (by linear_combination hrel)))
    ·

      exact haarZMod_swap (solve_ge21_1D hd (closure_swap hgen) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination hrel)))))))
    ·

      exact haarZMod_shift (haarZMod_swap (lift_prism (by decide) (sub_ne_zero.mpr hαβ.symm) (by linear_combination hrel) (closure_swap (closure_shift hgen)) (1, 0) (0, 1) (by simp) (by simp) (-1) 3 (by omega) wPr_p3 wPr_p3_ok))
    ·

      exact haarZMod_shift (haarZMod_swap (solve_ge21_1D hd (closure_swap (closure_shift hgen)) (Or.inr (Or.inr (Or.inl (by linear_combination hrel))))))
    ·

      exact haarZMod_shift (haarZMod_swap (solve_ge21_1D hd (closure_swap (closure_shift hgen)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination hrel))))))))
    ·
      have hrel : ((-2 : ℤ) : ZMod d) * α + (1 : ZMod d) * β = 0 := cancel_two_zmod hodd (by linear_combination hrel)
      exact solve_ge21_1D hd hgen (Or.inl (by linear_combination -hrel))
    ·

      exact haarZMod_swap (haarZMod_shift (haarZMod_swap (solve_ge21_1D hd (closure_swap (closure_shift (closure_swap hgen))) (Or.inr (Or.inr (Or.inl (by linear_combination -hrel)))))))
    ·
      have hrel : ((-2 : ℤ) : ZMod d) * α + (2 : ZMod d) * β = 0 := cancel_two_zmod hodd (by linear_combination hrel)
      have hrel : ((-1 : ℤ) : ZMod d) * α + (1 : ZMod d) * β = 0 := cancel_two_zmod hodd (by linear_combination hrel)
      exact absurd (by linear_combination -hrel) hαβ
    ·

      exact haarZMod_shift (haarZMod_swap (solve_ge21_1D hd (closure_swap (closure_shift hgen)) (Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination hrel)))))))


  /-! ### Part 4: Small Finite `d ∈ {9, 13, 15, 17, 19}` -/

private abbrev V1N := Bool × ℕ

private def edgeZMod (d a b : ℕ) (u v : V1N) : Bool :=
  let dir (p q : V1N) : Bool :=
    (!p.1) && q.1 && (q.2 == p.2 || q.2 == (p.2 + a) % d || q.2 == (p.2 + b) % d)
  dir u v || dir v u

private def checkSmallZMod (d a b : ℕ) (w : Witness V1N) : Bool :=
  checkWitnessStruct (edgeZMod d a b) w &&
  listNodupBool w.allVerts &&
  w.allVerts.all (fun p => p.2 < d)

private lemma lift_small_zmod (d a b : ℕ) [NeZero d] (w : Witness V1N) (hok : checkSmallZMod d a b w = true) :
    HaarZMod d (a : ZMod d) (b : ZMod d) := by
  simp only [checkSmallZMod, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hstruct, hnd⟩, hall⟩
  rw [listNodupBool_iff] at hnd
  let emb : V1N → Bool × ZMod d := fun p => (p.1, (p.2 : ZMod d))
  have hmap_nd : (w.allVerts.map emb).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    intro ⟨b1, x1⟩ hp ⟨b2, x2⟩ hq heq
    have hp' := hall _ hp; have hq' := hall _ hq
    simp only [emb, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hx⟩
    have hEq := (ZMod.natCast_eq_natCast_iff' x1 x2 d).mp hx
    rw [Nat.mod_eq_of_lt hp', Nat.mod_eq_of_lt hq'] at hEq
    subst hEq; rfl
  refine lift_witness_zmod (edgeZMod d a b) emb w hstruct hmap_nd ?_
  intro u v huv
  simp only [edgeZMod, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at huv
  rw [SimpleGraph.fromRel_adj]
  rcases huv with ⟨⟨hu, hv⟩, hstep⟩ | ⟨⟨hv, hu⟩, hstep⟩
  · refine ⟨fun heq => by have := congrArg Prod.fst heq; simp [emb, hu, hv] at this, Or.inl ⟨hu, hv, ?_⟩⟩
    rcases hstep with (h | h) | h
    · left; simp [emb, h]
    · right; left; simp [emb, h, ZMod.natCast_mod, add_comm]
    · right; right; simp [emb, h, ZMod.natCast_mod, add_comm]
  · refine ⟨fun heq => by have := congrArg Prod.fst heq; simp [emb, hu, hv] at this, Or.inr ⟨hv, hu, ?_⟩⟩
    rcases hstep with (h | h) | h
    · left; simp [emb, h]
    · right; left; simp [emb, h, ZMod.natCast_mod, add_comm]
    · right; right; simp [emb, h, ZMod.natCast_mod, add_comm]

private def wZD_9_1_2 : Witness V1N := { l := 2, θ := false, u0 := (false, 0), u1 := (false, 3), p0 := [(false, 0), (true, 2), (false, 1), (true, 3), (false, 3)], p1 := [(false, 0), (true, 0), (false, 8), (true, 1), (false, 0)], p2 := [(false, 3), (true, 4), (false, 4), (true, 5), (false, 3)] }
private lemma wZD_9_1_2_ok : checkSmallZMod 9 1 2 wZD_9_1_2 = true := by decide
private def wZD_9_1_3 : Witness V1N := { l := 2, θ := true, u0 := (false, 0), u1 := (false, 5), p0 := [(false, 0), (true, 0), (false, 6), (true, 6), (false, 5)], p1 := [(false, 0), (true, 1), (false, 7), (true, 8), (false, 5)], p2 := [(false, 0), (true, 3), (false, 2), (true, 5), (false, 5)] }
private lemma wZD_9_1_3_ok : checkSmallZMod 9 1 3 wZD_9_1_3 = true := by decide
private def wZD_13_1_2 : Witness V1N := { l := 2, θ := false, u0 := (false, 0), u1 := (false, 3), p0 := [(false, 0), (true, 2), (false, 1), (true, 3), (false, 3)], p1 := [(false, 0), (true, 0), (false, 12), (true, 1), (false, 0)], p2 := [(false, 3), (true, 4), (false, 4), (true, 5), (false, 3)] }
private lemma wZD_13_1_2_ok : checkSmallZMod 13 1 2 wZD_13_1_2 = true := by decide
private def wZD_13_1_3 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 5), p0 := [(false, 0), (true, 0), (false, 10), (true, 10), (false, 7), (true, 7), (false, 4), (true, 5), (false, 5)], p1 := [(false, 0), (true, 1), (false, 11), (true, 12), (false, 9), (true, 9), (false, 8), (true, 8), (false, 5)], p2 := [(false, 0), (true, 3), (false, 2), (true, 2), (false, 1), (true, 4), (false, 3), (true, 6), (false, 5)] }
private lemma wZD_13_1_3_ok : checkSmallZMod 13 1 3 wZD_13_1_3 = true := by decide
private def wZD_13_1_4 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 2), p0 := [(false, 0), (true, 0), (false, 9), (true, 9), (false, 5), (true, 5), (false, 1), (true, 2), (false, 2)], p1 := [(false, 0), (true, 1), (false, 10), (true, 11), (false, 7), (true, 7), (false, 6), (true, 6), (false, 2)], p2 := [(false, 0), (true, 4), (false, 4), (true, 8), (false, 8), (true, 12), (false, 12), (true, 3), (false, 2)] }
private lemma wZD_13_1_4_ok : checkSmallZMod 13 1 4 wZD_13_1_4 = true := by decide
private def wZD_15_1_2 : Witness V1N := { l := 2, θ := false, u0 := (false, 0), u1 := (false, 3), p0 := [(false, 0), (true, 2), (false, 1), (true, 3), (false, 3)], p1 := [(false, 0), (true, 0), (false, 14), (true, 1), (false, 0)], p2 := [(false, 3), (true, 4), (false, 4), (true, 5), (false, 3)] }
private lemma wZD_15_1_2_ok : checkSmallZMod 15 1 2 wZD_15_1_2 = true := by decide
private def wZD_15_1_3 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 5), p0 := [(false, 0), (true, 0), (false, 12), (true, 12), (false, 9), (true, 9), (false, 6), (true, 6), (false, 5)], p1 := [(false, 0), (true, 1), (false, 13), (true, 13), (false, 10), (true, 10), (false, 7), (true, 8), (false, 5)], p2 := [(false, 0), (true, 3), (false, 2), (true, 2), (false, 1), (true, 4), (false, 4), (true, 5), (false, 5)] }
private lemma wZD_15_1_3_ok : checkSmallZMod 15 1 3 wZD_15_1_3 = true := by decide
private def wZD_15_1_4 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 2), p0 := [(false, 0), (true, 0), (false, 11), (true, 11), (false, 10), (true, 14), (false, 13), (true, 2), (false, 2)], p1 := [(false, 0), (true, 1), (false, 12), (true, 12), (false, 8), (true, 9), (false, 5), (true, 6), (false, 2)], p2 := [(false, 0), (true, 4), (false, 4), (true, 8), (false, 7), (true, 7), (false, 3), (true, 3), (false, 2)] }
private lemma wZD_15_1_4_ok : checkSmallZMod 15 1 4 wZD_15_1_4 = true := by decide
private def wZD_15_1_5 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 8), p0 := [(false, 0), (true, 0), (false, 10), (true, 11), (false, 6), (true, 7), (false, 7), (true, 8), (false, 8)], p1 := [(false, 0), (true, 1), (false, 1), (true, 2), (false, 2), (true, 3), (false, 13), (true, 13), (false, 8)], p2 := [(false, 0), (true, 5), (false, 4), (true, 4), (false, 14), (true, 14), (false, 9), (true, 9), (false, 8)] }
private lemma wZD_15_1_5_ok : checkSmallZMod 15 1 5 wZD_15_1_5 = true := by decide
private def wZD_15_1_6 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 11), p0 := [(false, 0), (true, 0), (false, 9), (true, 9), (false, 3), (true, 3), (false, 2), (true, 2), (false, 11)], p1 := [(false, 0), (true, 1), (false, 1), (true, 7), (false, 7), (true, 13), (false, 12), (true, 12), (false, 11)], p2 := [(false, 0), (true, 6), (false, 5), (true, 5), (false, 4), (true, 10), (false, 10), (true, 11), (false, 11)] }
private lemma wZD_15_1_6_ok : checkSmallZMod 15 1 6 wZD_15_1_6 = true := by decide
private def wZD_17_1_2 : Witness V1N := { l := 2, θ := false, u0 := (false, 0), u1 := (false, 3), p0 := [(false, 0), (true, 2), (false, 1), (true, 3), (false, 3)], p1 := [(false, 0), (true, 0), (false, 16), (true, 1), (false, 0)], p2 := [(false, 3), (true, 4), (false, 4), (true, 5), (false, 3)] }
private lemma wZD_17_1_2_ok : checkSmallZMod 17 1 2 wZD_17_1_2 = true := by decide
private def wZD_17_1_3 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 5), p0 := [(false, 0), (true, 0), (false, 14), (true, 14), (false, 11), (true, 11), (false, 8), (true, 8), (false, 5)], p1 := [(false, 0), (true, 1), (false, 15), (true, 16), (false, 16), (true, 2), (false, 2), (true, 5), (false, 5)], p2 := [(false, 0), (true, 3), (false, 3), (true, 4), (false, 4), (true, 7), (false, 6), (true, 6), (false, 5)] }
private lemma wZD_17_1_3_ok : checkSmallZMod 17 1 3 wZD_17_1_3 = true := by decide
private def wZD_17_1_4 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 2), p0 := [(false, 0), (true, 0), (false, 13), (true, 13), (false, 12), (true, 16), (false, 15), (true, 2), (false, 2)], p1 := [(false, 0), (true, 1), (false, 14), (true, 14), (false, 10), (true, 10), (false, 6), (true, 6), (false, 2)], p2 := [(false, 0), (true, 4), (false, 4), (true, 8), (false, 7), (true, 7), (false, 3), (true, 3), (false, 2)] }
private lemma wZD_17_1_4_ok : checkSmallZMod 17 1 4 wZD_17_1_4 = true := by decide
private def wZD_19_1_2 : Witness V1N := { l := 2, θ := false, u0 := (false, 0), u1 := (false, 3), p0 := [(false, 0), (true, 2), (false, 1), (true, 3), (false, 3)], p1 := [(false, 0), (true, 0), (false, 18), (true, 1), (false, 0)], p2 := [(false, 3), (true, 4), (false, 4), (true, 5), (false, 3)] }
private lemma wZD_19_1_2_ok : checkSmallZMod 19 1 2 wZD_19_1_2 = true := by decide
private def wZD_19_1_3 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 7), p0 := [(false, 0), (true, 0), (false, 16), (true, 16), (false, 13), (true, 13), (false, 10), (true, 10), (false, 7)], p1 := [(false, 0), (true, 1), (false, 1), (true, 2), (false, 2), (true, 5), (false, 4), (true, 7), (false, 7)], p2 := [(false, 0), (true, 3), (false, 3), (true, 6), (false, 6), (true, 9), (false, 8), (true, 8), (false, 7)] }
private lemma wZD_19_1_3_ok : checkSmallZMod 19 1 3 wZD_19_1_3 = true := by decide
private def wZD_19_1_4 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 6), p0 := [(false, 0), (true, 0), (false, 15), (true, 15), (false, 11), (true, 11), (false, 7), (true, 7), (false, 6)], p1 := [(false, 0), (true, 1), (false, 16), (true, 16), (false, 12), (true, 13), (false, 9), (true, 10), (false, 6)], p2 := [(false, 0), (true, 4), (false, 4), (true, 5), (false, 1), (true, 2), (false, 2), (true, 6), (false, 6)] }
private lemma wZD_19_1_4_ok : checkSmallZMod 19 1 4 wZD_19_1_4 = true := by decide
private def wZD_19_1_8 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 13), p0 := [(false, 0), (true, 0), (false, 11), (true, 11), (false, 3), (true, 3), (false, 2), (true, 2), (false, 13)], p1 := [(false, 0), (true, 1), (false, 12), (true, 12), (false, 4), (true, 5), (false, 5), (true, 13), (false, 13)], p2 := [(false, 0), (true, 8), (false, 8), (true, 16), (false, 15), (true, 15), (false, 14), (true, 14), (false, 13)] }
private lemma wZD_19_1_8_ok : checkSmallZMod 19 1 8 wZD_19_1_8 = true := by decide

private def s3Pair {d : ℕ} (t : Fin 6) (α β : ZMod d) : ZMod d × ZMod d :=
  match t with
  | 0 => (α, β)
  | 1 => (β, α)
  | 2 => (-α, β - α)
  | 3 => (β - α, -α)
  | 4 => (-β, α - β)
  | 5 => (α - β, -β)

private lemma haarZMod_of_s3 {d : ℕ} (t : Fin 6) {α β : ZMod d}
    (h : HaarZMod d (s3Pair t α β).1 (s3Pair t α β).2) : HaarZMod d α β := by
  fin_cases t
  · exact h
  · exact haarZMod_swap h
  · exact haarZMod_shift h
  · exact haarZMod_shift (haarZMod_swap h)
  · exact haarZMod_swap (haarZMod_shift h)
  · exact haarZMod_swap (haarZMod_shift (haarZMod_swap h))

private lemma gcd_eq_one_of_closure_top {d : ℕ} [NeZero d] {α β : ZMod d}
    (hgen : AddSubgroup.closure ({α, β} : Set (ZMod d)) = ⊤) :
    Nat.gcd (Nat.gcd α.val β.val) d = 1 := by
  let g := Nat.gcd (Nat.gcd α.val β.val) d
  have hgd : g ∣ d := Nat.gcd_dvd_right _ _
  have hga : g ∣ α.val := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hgb : g ∣ β.val := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  let S : AddSubgroup (ZMod d) :=
    { carrier := {x | g ∣ x.val}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        show g ∣ (x + y).val
        rw [ZMod.val_add]
        exact (Nat.dvd_mod_iff hgd).mpr (dvd_add hx hy)
      neg_mem' := fun {x} hx => by
        show g ∣ (-x).val
        by_cases hx0 : x = 0
        · simp [hx0]
        · have : NeZero x := ⟨hx0⟩; rw [ZMod.val_neg_of_ne_zero x]
          exact Nat.dvd_sub hgd hx }
  have hsub : AddSubgroup.closure ({α, β} : Set (ZMod d)) ≤ S := by
    rw [AddSubgroup.closure_le]
    intro x hx; rcases hx with rfl | rfl <;> assumption
  rw [hgen] at hsub
  have h1 : (1 : ZMod d) ∈ S := hsub (AddSubgroup.mem_top 1)
  have h1val : (1 : ZMod d).val = 1 ∨ d = 1 := by
    by_cases hd1 : d = 1
    · exact Or.inr hd1
    · left; have : Fact (1 < d) := ⟨by have := NeZero.pos d; omega⟩; exact ZMod.val_one d
  rcases h1val with hv | rfl
  · exact Nat.dvd_one.mp (by simpa [S, hv] using h1)
  · exact Nat.gcd_one_right _


private lemma orbit_cover_9 : ∀ (α β : ZMod 9), α ≠ 0 → β ≠ 0 → α ≠ β →
    Nat.gcd (Nat.gcd α.val β.val) 9 = 1 →
    ∃ (t : Fin 6) (u : ZMod 9), Nat.Coprime u.val 9 ∧
      u * (s3Pair t α β).1 = 1 ∧ (u * (s3Pair t α β).2 = 2 ∨ u * (s3Pair t α β).2 = 3) := by
  decide

private lemma solve_d9 {α β : ZMod 9}
    (hgen : AddSubgroup.closure ({α, β} : Set (ZMod 9)) = ⊤)
    (hα0 : α ≠ 0) (hβ0 : β ≠ 0) (hαβ : α ≠ β) : HaarZMod 9 α β := by
  obtain ⟨t, u, hcop, hu1, hu2⟩ := orbit_cover_9 α β hα0 hβ0 hαβ (gcd_eq_one_of_closure_top hgen)
  apply haarZMod_of_s3 t
  let uu : (ZMod 9)ˣ := ZMod.unitOfCoprime u.val hcop
  have huu : (uu : ZMod 9) = u := by simp [uu, ZMod.coe_unitOfCoprime]
  apply haarZMod_scale uu
  rw [huu, hu1]
  rcases hu2 with hb | hb
  · rw [hb]; exact lift_small_zmod 9 1 2 wZD_9_1_2 wZD_9_1_2_ok
  · rw [hb]; exact lift_small_zmod 9 1 3 wZD_9_1_3 wZD_9_1_3_ok


private lemma orbit_cover_13 : ∀ (α β : ZMod 13), α ≠ 0 → β ≠ 0 → α ≠ β →
    Nat.gcd (Nat.gcd α.val β.val) 13 = 1 →
    ∃ (t : Fin 6) (u : ZMod 13), Nat.Coprime u.val 13 ∧
      u * (s3Pair t α β).1 = 1 ∧ (u * (s3Pair t α β).2 = 2 ∨ u * (s3Pair t α β).2 = 3 ∨ u * (s3Pair t α β).2 = 4) := by
  decide

private lemma solve_d13 {α β : ZMod 13}
    (hgen : AddSubgroup.closure ({α, β} : Set (ZMod 13)) = ⊤)
    (hα0 : α ≠ 0) (hβ0 : β ≠ 0) (hαβ : α ≠ β) : HaarZMod 13 α β := by
  obtain ⟨t, u, hcop, hu1, hu2⟩ := orbit_cover_13 α β hα0 hβ0 hαβ (gcd_eq_one_of_closure_top hgen)
  apply haarZMod_of_s3 t
  let uu : (ZMod 13)ˣ := ZMod.unitOfCoprime u.val hcop
  have huu : (uu : ZMod 13) = u := by simp [uu, ZMod.coe_unitOfCoprime]
  apply haarZMod_scale uu
  rw [huu, hu1]
  rcases hu2 with hb | hb | hb
  · rw [hb]; exact lift_small_zmod 13 1 2 wZD_13_1_2 wZD_13_1_2_ok
  · rw [hb]; exact lift_small_zmod 13 1 3 wZD_13_1_3 wZD_13_1_3_ok
  · rw [hb]; exact lift_small_zmod 13 1 4 wZD_13_1_4 wZD_13_1_4_ok


private lemma orbit_cover_15 : ∀ (α β : ZMod 15), α ≠ 0 → β ≠ 0 → α ≠ β →
    Nat.gcd (Nat.gcd α.val β.val) 15 = 1 →
    ∃ (t : Fin 6) (u : ZMod 15), Nat.Coprime u.val 15 ∧
      u * (s3Pair t α β).1 = 1 ∧ (u * (s3Pair t α β).2 = 2 ∨ u * (s3Pair t α β).2 = 3 ∨ u * (s3Pair t α β).2 = 4 ∨ u * (s3Pair t α β).2 = 5 ∨ u * (s3Pair t α β).2 = 6) := by
  decide

private lemma solve_d15 {α β : ZMod 15}
    (hgen : AddSubgroup.closure ({α, β} : Set (ZMod 15)) = ⊤)
    (hα0 : α ≠ 0) (hβ0 : β ≠ 0) (hαβ : α ≠ β) : HaarZMod 15 α β := by
  obtain ⟨t, u, hcop, hu1, hu2⟩ := orbit_cover_15 α β hα0 hβ0 hαβ (gcd_eq_one_of_closure_top hgen)
  apply haarZMod_of_s3 t
  let uu : (ZMod 15)ˣ := ZMod.unitOfCoprime u.val hcop
  have huu : (uu : ZMod 15) = u := by simp [uu, ZMod.coe_unitOfCoprime]
  apply haarZMod_scale uu
  rw [huu, hu1]
  rcases hu2 with hb | hb | hb | hb | hb
  · rw [hb]; exact lift_small_zmod 15 1 2 wZD_15_1_2 wZD_15_1_2_ok
  · rw [hb]; exact lift_small_zmod 15 1 3 wZD_15_1_3 wZD_15_1_3_ok
  · rw [hb]; exact lift_small_zmod 15 1 4 wZD_15_1_4 wZD_15_1_4_ok
  · rw [hb]; exact lift_small_zmod 15 1 5 wZD_15_1_5 wZD_15_1_5_ok
  · rw [hb]; exact lift_small_zmod 15 1 6 wZD_15_1_6 wZD_15_1_6_ok


private lemma orbit_cover_17 : ∀ (α β : ZMod 17), α ≠ 0 → β ≠ 0 → α ≠ β →
    Nat.gcd (Nat.gcd α.val β.val) 17 = 1 →
    ∃ (t : Fin 6) (u : ZMod 17), Nat.Coprime u.val 17 ∧
      u * (s3Pair t α β).1 = 1 ∧ (u * (s3Pair t α β).2 = 2 ∨ u * (s3Pair t α β).2 = 3 ∨ u * (s3Pair t α β).2 = 4) := by
  decide

private lemma solve_d17 {α β : ZMod 17}
    (hgen : AddSubgroup.closure ({α, β} : Set (ZMod 17)) = ⊤)
    (hα0 : α ≠ 0) (hβ0 : β ≠ 0) (hαβ : α ≠ β) : HaarZMod 17 α β := by
  obtain ⟨t, u, hcop, hu1, hu2⟩ := orbit_cover_17 α β hα0 hβ0 hαβ (gcd_eq_one_of_closure_top hgen)
  apply haarZMod_of_s3 t
  let uu : (ZMod 17)ˣ := ZMod.unitOfCoprime u.val hcop
  have huu : (uu : ZMod 17) = u := by simp [uu, ZMod.coe_unitOfCoprime]
  apply haarZMod_scale uu
  rw [huu, hu1]
  rcases hu2 with hb | hb | hb
  · rw [hb]; exact lift_small_zmod 17 1 2 wZD_17_1_2 wZD_17_1_2_ok
  · rw [hb]; exact lift_small_zmod 17 1 3 wZD_17_1_3 wZD_17_1_3_ok
  · rw [hb]; exact lift_small_zmod 17 1 4 wZD_17_1_4 wZD_17_1_4_ok


private lemma orbit_cover_19 : ∀ (α β : ZMod 19), α ≠ 0 → β ≠ 0 → α ≠ β →
    Nat.gcd (Nat.gcd α.val β.val) 19 = 1 →
    ∃ (t : Fin 6) (u : ZMod 19), Nat.Coprime u.val 19 ∧
      u * (s3Pair t α β).1 = 1 ∧ (u * (s3Pair t α β).2 = 2 ∨ u * (s3Pair t α β).2 = 3 ∨ u * (s3Pair t α β).2 = 4 ∨ u * (s3Pair t α β).2 = 8) := by
  decide

private lemma solve_d19 {α β : ZMod 19}
    (hgen : AddSubgroup.closure ({α, β} : Set (ZMod 19)) = ⊤)
    (hα0 : α ≠ 0) (hβ0 : β ≠ 0) (hαβ : α ≠ β) : HaarZMod 19 α β := by
  obtain ⟨t, u, hcop, hu1, hu2⟩ := orbit_cover_19 α β hα0 hβ0 hαβ (gcd_eq_one_of_closure_top hgen)
  apply haarZMod_of_s3 t
  let uu : (ZMod 19)ˣ := ZMod.unitOfCoprime u.val hcop
  have huu : (uu : ZMod 19) = u := by simp [uu, ZMod.coe_unitOfCoprime]
  apply haarZMod_scale uu
  rw [huu, hu1]
  rcases hu2 with hb | hb | hb | hb
  · rw [hb]; exact lift_small_zmod 19 1 2 wZD_19_1_2 wZD_19_1_2_ok
  · rw [hb]; exact lift_small_zmod 19 1 3 wZD_19_1_3 wZD_19_1_3_ok
  · rw [hb]; exact lift_small_zmod 19 1 4 wZD_19_1_4 wZD_19_1_4_ok
  · rw [hb]; exact lift_small_zmod 19 1 8 wZD_19_1_8 wZD_19_1_8_ok


/-! ### Part 5: Lift `HaarZMod` to `Q` & Main Reduction -/

private lemma haarZMod_to_exists {Q : Type} [Group Q] [Fintype Q] {a b : Q} {d : ℕ}
    (f : Q →* Multiplicative (ZMod d)) (hf : Function.Surjective f)
    (h : HaarZMod d (Multiplicative.toAdd (f a)) (Multiplicative.toAdd (f b))) :
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (g : Q →* A)
        (l : ℕ) (θ : Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective g ∧ 1 ≤ l ∧ l ≤ 4 ∧ (θ = false → 2 ≤ l) ∧
      Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧
      (∀ e, W e (2 ^ l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = g a * u.2 ∨ v.2 = g b * u.2))).Adj
          (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ e' j, 0 < j → j < 2 ^ l →
        W e i = W e' j → e = e' ∧ i = j) := by
  have : NeZero d := ⟨by
    intro hd0; subst hd0
    have _ : Finite (Multiplicative (ZMod 0)) := Finite.of_surjective f hf
    exact not_finite (Multiplicative (ZMod 0))⟩
  rcases h with ⟨l, θ, U, W, hl1, hl4, hθ, hU, hW0, hW1, hWe, hWa, hWs⟩
  let φ : Bool × ZMod d → Bool × Multiplicative (ZMod d) := fun p => (p.1, Multiplicative.ofAdd p.2)
  have hφ : Function.Injective φ := fun ⟨s1, x1⟩ ⟨s2, x2⟩ heq => by
    simp only [φ, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at heq
    exact Prod.ext heq.1 heq.2
  refine ⟨Multiplicative (ZMod d), inferInstance, inferInstance, f, l, θ,
    φ ∘ U, fun e i => φ (W e i), hf, hl1, hl4, hθ, hφ.comp hU,
    fun e => by simp [hW0], fun e => by simp [hW1], ?_,
    fun e i h0 hi c heq => hWa e i h0 hi c (hφ heq),
    fun e i h0 hi e' j h0' hj heq => hWs e i h0 hi e' j h0' hj (hφ heq)⟩
  intro e i hi
  have hadj := hWe e i hi
  rw [SimpleGraph.fromRel_adj] at hadj ⊢
  refine ⟨fun heq => hadj.1 (hφ heq), ?_⟩
  rcases hadj.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; refine ⟨h1, h2, ?_⟩
    rcases h3 with h3 | h3 | h3
    · left; exact congrArg Multiplicative.ofAdd h3
    · right; left; simpa [φ, ofAdd_add] using congrArg Multiplicative.ofAdd h3
    · right; right; simpa [φ, ofAdd_add] using congrArg Multiplicative.ofAdd h3
  · right; refine ⟨h1, h2, ?_⟩
    rcases h3 with h3 | h3 | h3
    · left; exact congrArg Multiplicative.ofAdd h3
    · right; left; simpa [φ, ofAdd_add] using congrArg Multiplicative.ofAdd h3
    · right; right; simpa [φ, ofAdd_add] using congrArg Multiplicative.ofAdd h3

/-- Build surjective hom `Q →* Multiplicative (ZMod d)` from cyclic `Q ⧸ N` of card `d`. -/
private lemma cyclic_quot_iso_zmod {Q : Type} [Group Q] [Fintype Q] (N : Subgroup Q) [N.Normal]
    (hcyc : IsCyclic (Q ⧸ N)) :
    ∃ (_e : (Q ⧸ N) ≃* Multiplicative (ZMod (Nat.card (Q ⧸ N)))), True := by
  classical
  let d := Nat.card (Q ⧸ N)
  have : NeZero d := ⟨Nat.ne_of_gt Nat.card_pos⟩
  obtain ⟨g, hg⟩ := hcyc
  have hord : orderOf g = d := by
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  let φ : Multiplicative (ZMod d) →* (Q ⧸ N) :=
    { toFun := fun x => g ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, ZMod.val_add, ← pow_add]
        have h := pow_mod_orderOf g ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val)
        rw [hord] at h
        exact h }
  have hsurj : Function.Surjective φ := by
    intro y
    rcases hg y with ⟨k, rfl⟩
    refine ⟨Multiplicative.ofAdd (k : ZMod d), ?_⟩
    simp only [φ]
    have hdvd : ((orderOf g : ℕ) : ℤ) ∣ ((k : ZMod d).val : ℤ) - k := by
      rw [hord, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    have h1 : g ^ (((k : ZMod d).val : ℤ) - k) = 1 := orderOf_dvd_iff_zpow_eq_one.mp hdvd
    rw [zpow_sub, mul_inv_eq_one, zpow_natCast] at h1
    exact h1
  have hbij : Function.Bijective φ := by
    have hcard : Fintype.card (Multiplicative (ZMod d)) = Fintype.card (Q ⧸ N) := by
      rw [Fintype.card_multiplicative, ZMod.card, ← Nat.card_eq_fintype_card]
    exact (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hcard⟩
  exact ⟨(MulEquiv.ofBijective φ hbij).symm, trivial⟩

/-- Residual cyclic-quotient regime with distinct marks and `|Q ⧸ N| = 5`. -/
def H1 : Prop :=
  ∀ (Q : Type) [Group Q] [Fintype Q] (a b : Q),
    Subgroup.closure ({a,b} : Set Q) = ⊤ → Odd (Nat.card Q) → ¬ Commute a b →
    (∃ (N : Subgroup Q) (_ : N.Normal), N ≠ ⊥ ∧ (∀ u ∈ N, ∀ v ∈ N, Commute u v) ∧
      IsCyclic (Q ⧸ N) ∧ Nat.card (Q ⧸ N) = 5 ∧ a ∉ N ∧ b ∉ N ∧ a⁻¹ * b ∉ N) →
    (∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → a*b*a⁻¹*b⁻¹ ∈ N) →
    ¬ ((10 ≤ orderOf (QuotientGroup.mk' (commutator Q) a) ∧
      QuotientGroup.mk' (commutator Q) b ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) a)) ∨
     (10 ≤ orderOf (QuotientGroup.mk' (commutator Q) b) ∧
      QuotientGroup.mk' (commutator Q) a ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) b))) →
    ¬ ((QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a)⁻¹ ∨
        QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a) ^ 2) ∧
      6 ≤ orderOf (QuotientGroup.mk' (commutator Q) a)) →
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
        W e i = W d j → e = d ∧ i = j)

/-- Residual cyclic-quotient regime with distinct marks and `|Q ⧸ N| = 7`. -/
def H2 : Prop :=
  ∀ (Q : Type) [Group Q] [Fintype Q] (a b : Q),
    Subgroup.closure ({a,b} : Set Q) = ⊤ → Odd (Nat.card Q) → ¬ Commute a b →
    (∃ (N : Subgroup Q) (_ : N.Normal), N ≠ ⊥ ∧ (∀ u ∈ N, ∀ v ∈ N, Commute u v) ∧
      IsCyclic (Q ⧸ N) ∧ Nat.card (Q ⧸ N) = 7 ∧ a ∉ N ∧ b ∉ N ∧ a⁻¹ * b ∉ N) →
    (∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → a*b*a⁻¹*b⁻¹ ∈ N) →
    ¬ ((10 ≤ orderOf (QuotientGroup.mk' (commutator Q) a) ∧
      QuotientGroup.mk' (commutator Q) b ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) a)) ∨
     (10 ≤ orderOf (QuotientGroup.mk' (commutator Q) b) ∧
      QuotientGroup.mk' (commutator Q) a ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) b))) →
    ¬ ((QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a)⁻¹ ∨
        QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a) ^ 2) ∧
      6 ≤ orderOf (QuotientGroup.mk' (commutator Q) a)) →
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
        W e i = W d j → e = d ∧ i = j)

/-- Residual cyclic-quotient regime with distinct marks and `|Q ⧸ N| = 11`. -/
def H3 : Prop :=
  ∀ (Q : Type) [Group Q] [Fintype Q] (a b : Q),
    Subgroup.closure ({a,b} : Set Q) = ⊤ → Odd (Nat.card Q) → ¬ Commute a b →
    (∃ (N : Subgroup Q) (_ : N.Normal), N ≠ ⊥ ∧ (∀ u ∈ N, ∀ v ∈ N, Commute u v) ∧
      IsCyclic (Q ⧸ N) ∧ Nat.card (Q ⧸ N) = 11 ∧ a ∉ N ∧ b ∉ N ∧ a⁻¹ * b ∉ N) →
    (∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → a*b*a⁻¹*b⁻¹ ∈ N) →
    ¬ ((10 ≤ orderOf (QuotientGroup.mk' (commutator Q) a) ∧
      QuotientGroup.mk' (commutator Q) b ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) a)) ∨
     (10 ≤ orderOf (QuotientGroup.mk' (commutator Q) b) ∧
      QuotientGroup.mk' (commutator Q) a ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) b))) →
    ¬ ((QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a)⁻¹ ∨
        QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a) ^ 2) ∧
      6 ≤ orderOf (QuotientGroup.mk' (commutator Q) a)) →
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
        W e i = W d j → e = d ∧ i = j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  classical
  intro h1 h2 h3 Q _ _ a b hgen hodd hnc hexN hmin hR1 hR2
  obtain ⟨N, hN_norm, hN_ne, hN_comm, hcyc, hd5, haN, hbN, habN⟩ := hexN
  have : N.Normal := hN_norm
  set d := Nat.card (Q ⧸ N) with hd_def
  have hd_odd : Odd d :=
    hodd.of_dvd_nat (Subgroup.card_dvd_of_surjective (QuotientGroup.mk' N)
      (QuotientGroup.mk'_surjective N))
  by_cases h5 : d = 5
  · exact h1 Q a b hgen hodd hnc ⟨N, hN_norm, hN_ne, hN_comm, hcyc, h5, haN, hbN, habN⟩ hmin hR1 hR2
  · by_cases h7 : d = 7
    · exact h2 Q a b hgen hodd hnc ⟨N, hN_norm, hN_ne, hN_comm, hcyc, h7, haN, hbN, habN⟩ hmin hR1 hR2
    · by_cases h11 : d = 11
      · exact h3 Q a b hgen hodd hnc ⟨N, hN_norm, hN_ne, hN_comm, hcyc, h11, haN, hbN, habN⟩ hmin hR1 hR2
      · obtain ⟨e, _⟩ := cyclic_quot_iso_zmod N hcyc
        let f : Q →* Multiplicative (ZMod d) := e.toMonoidHom.comp (QuotientGroup.mk' N)
        have hf_surj : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective N)
        apply haarZMod_to_exists f hf_surj
        let α : ZMod d := Multiplicative.toAdd (f a)
        let β : ZMod d := Multiplicative.toAdd (f b)
        have hα0 : α ≠ 0 := by
          intro h0
          have h1 : f a = 1 := by simpa [α] using congrArg Multiplicative.ofAdd h0
          have h2 : QuotientGroup.mk' N a = 1 := e.injective (by simpa [f] using h1)
          exact haN ((QuotientGroup.eq_one_iff a).mp h2)
        have hβ0 : β ≠ 0 := by
          intro h0
          have h1 : f b = 1 := by simpa [β] using congrArg Multiplicative.ofAdd h0
          have h2 : QuotientGroup.mk' N b = 1 := e.injective (by simpa [f] using h1)
          exact hbN ((QuotientGroup.eq_one_iff b).mp h2)
        have hαβ : α ≠ β := by
          intro heq
          have h1 : f a = f b := by simpa [α, β] using congrArg Multiplicative.ofAdd heq
          have h2 : f (a⁻¹ * b) = 1 := by simp [map_mul, map_inv, h1]
          have h3 : QuotientGroup.mk' N (a⁻¹ * b) = 1 := e.injective (by simpa [f] using h2)
          exact habN ((QuotientGroup.eq_one_iff (a⁻¹ * b)).mp h3)
        have hgen_ab : AddSubgroup.closure ({α, β} : Set (ZMod d)) = ⊤ := by
          rw [eq_top_iff]
          intro x _
          rcases hf_surj (Multiplicative.ofAdd x) with ⟨q, hq⟩
          have hq_mem : q ∈ Subgroup.closure ({a, b} : Set Q) := by rw [hgen]; trivial
          have hfx : Multiplicative.toAdd (f q) = x := by rw [hq]; rfl
          rw [← hfx]
          have hsub : Subgroup.closure ({a, b} : Set Q) ≤
              ((AddSubgroup.closure ({α, β} : Set (ZMod d))).toSubgroup).comap f := by
            rw [Subgroup.closure_le]
            intro z hz
            rcases hz with hz | hz
            · rw [hz]; exact AddSubgroup.subset_closure (Or.inl rfl)
            · rw [hz]; exact AddSubgroup.subset_closure (Or.inr rfl)
          exact hsub hq_mem
        have : NeZero d := ⟨by omega⟩
        by_cases hd21 : 21 ≤ d
        · exact solve_ge21 hd21 hd_odd hgen_ab hα0 hβ0 hαβ
        · have hcases : d = 9 ∨ d = 13 ∨ d = 15 ∨ d = 17 ∨ d = 19 := by
            rcases hd_odd with ⟨t, ht⟩; omega
          have solve_small : ∀ (d' : ℕ) [NeZero d'],
              (d' = 9 ∨ d' = 13 ∨ d' = 15 ∨ d' = 17 ∨ d' = 19) →
              ∀ (u v : ZMod d'), AddSubgroup.closure ({u, v} : Set (ZMod d')) = ⊤ →
              u ≠ 0 → v ≠ 0 → u ≠ v → HaarZMod d' u v := by
            rintro d' _ (rfl | rfl | rfl | rfl | rfl) u v hg hu hv huv
            · exact solve_d9 hg hu hv huv
            · exact solve_d13 hg hu hv huv
            · exact solve_d15 hg hu hv huv
            · exact solve_d17 hg hu hv huv
            · exact solve_d19 hg hu hv huv
          exact solve_small d hcases α β hgen_ab hα0 hβ0 hαβ


end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
