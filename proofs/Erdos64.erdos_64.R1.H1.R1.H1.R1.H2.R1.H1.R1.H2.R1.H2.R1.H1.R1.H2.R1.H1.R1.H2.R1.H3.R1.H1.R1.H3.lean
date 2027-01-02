import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

namespace D11Proof

open SimpleGraph

namespace ZModBlock
/-- Additive Haar goal on `ZMod d`. -/
def HaarZMod (d : ℕ) (α β : ZMod d) : Prop :=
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

lemma haarZMod_swap {d : ℕ} {α β : ZMod d} (h : HaarZMod d β α) : HaarZMod d α β := by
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

lemma haarZMod_shift {d : ℕ} {α β : ZMod d} (h : HaarZMod d (-α) (β - α)) : HaarZMod d α β := by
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

lemma haarZMod_scale {d : ℕ} {α β : ZMod d} (u : (ZMod d)ˣ)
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
  | cons x xs ih => simp [listNodupBool, ih, List.nodup_cons]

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
      rw [List.getElem_dropLast]; rfl

lemma lift_witness_zmod {d : ℕ} {α β : ZMod d} {γ : Type} [DecidableEq γ]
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

abbrev V1I := Bool × ℤ

def edge1D (s1 s2 : ℤ) (u v : V1I) : Bool :=
  let dir (p q : V1I) : Bool :=
    (!p.1) && q.1 && (q.2 == p.2 || q.2 == s1 + p.2 || q.2 == s2 + p.2)
  dir u v || dir v u

def check1D (s1 s2 lo hi : ℤ) (w : Witness V1I) : Bool :=
  checkWitnessStruct (edge1D s1 s2) w &&
  listNodupBool w.allVerts &&
  w.allVerts.all (fun p => decide (lo ≤ p.2 ∧ p.2 ≤ hi))

lemma lift_1D {d : ℕ} (s1 s2 lo hi : ℤ) (hd : (hi - lo : ℤ) < (d : ℤ))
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

def w1D_1_2 : Witness V1I := { l := 2, θ := false, u0 := (false, 0), u1 := (false, 3), p0 := [(false, 0), (true, 2), (false, 1), (true, 3), (false, 3)], p1 := [(false, 0), (true, 0), (false, (-1 : ℤ)), (true, 1), (false, 0)], p2 := [(false, 3), (true, 4), (false, 4), (true, 5), (false, 3)] }
lemma w1D_1_2_ok : check1D 1 2 (-1 : ℤ) 5 w1D_1_2 = true := by decide
def w1D_1_3 : Witness V1I := { l := 3, θ := false, u0 := (false, 0), u1 := (false, 5), p0 := [(false, 0), (true, 3), (false, 2), (true, 2), (false, 1), (true, 4), (false, 3), (true, 6), (false, 5)], p1 := [(false, 0), (true, 0), (false, (-3 : ℤ)), (true, (-3 : ℤ)), (false, (-4 : ℤ)), (true, (-1 : ℤ)), (false, (-2 : ℤ)), (true, 1), (false, 0)], p2 := [(false, 5), (true, 5), (false, 4), (true, 7), (false, 6), (true, 9), (false, 8), (true, 8), (false, 5)] }
lemma w1D_1_3_ok : check1D 1 3 (-4 : ℤ) 9 w1D_1_3 = true := by decide
def w1D_1_4 : Witness V1I := { l := 3, θ := true, u0 := (false, 0), u1 := (false, (-9 : ℤ)), p0 := [(false, 0), (true, 0), (false, (-4 : ℤ)), (true, (-3 : ℤ)), (false, (-7 : ℤ)), (true, (-7 : ℤ)), (false, (-8 : ℤ)), (true, (-8 : ℤ)), (false, (-9 : ℤ))], p1 := [(false, 0), (true, 1), (false, (-3 : ℤ)), (true, (-2 : ℤ)), (false, (-6 : ℤ)), (true, (-6 : ℤ)), (false, (-10 : ℤ)), (true, (-9 : ℤ)), (false, (-9 : ℤ))], p2 := [(false, 0), (true, 4), (false, 3), (true, 3), (false, (-1 : ℤ)), (true, (-1 : ℤ)), (false, (-5 : ℤ)), (true, (-5 : ℤ)), (false, (-9 : ℤ))] }
lemma w1D_1_4_ok : check1D 1 4 (-10 : ℤ) 4 w1D_1_4 = true := by decide
def w1D_1_5 : Witness V1I := { l := 3, θ := true, u0 := (false, 0), u1 := (false, (-7 : ℤ)), p0 := [(false, 0), (true, 0), (false, (-5 : ℤ)), (true, (-5 : ℤ)), (false, (-10 : ℤ)), (true, (-10 : ℤ)), (false, (-11 : ℤ)), (true, (-6 : ℤ)), (false, (-7 : ℤ))], p1 := [(false, 0), (true, 1), (false, (-4 : ℤ)), (true, (-4 : ℤ)), (false, (-9 : ℤ)), (true, (-8 : ℤ)), (false, (-8 : ℤ)), (true, (-7 : ℤ)), (false, (-7 : ℤ))], p2 := [(false, 0), (true, 5), (false, 4), (true, 4), (false, (-1 : ℤ)), (true, (-1 : ℤ)), (false, (-2 : ℤ)), (true, (-2 : ℤ)), (false, (-7 : ℤ))] }
lemma w1D_1_5_ok : check1D 1 5 (-11 : ℤ) 5 w1D_1_5 = true := by decide
def w1D_2_5 : Witness V1I := { l := 3, θ := true, u0 := (false, 0), u1 := (false, (-9 : ℤ)), p0 := [(false, 0), (true, 0), (false, (-5 : ℤ)), (true, (-5 : ℤ)), (false, (-10 : ℤ)), (true, (-10 : ℤ)), (false, (-12 : ℤ)), (true, (-7 : ℤ)), (false, (-9 : ℤ))], p1 := [(false, 0), (true, 2), (false, (-3 : ℤ)), (true, (-3 : ℤ)), (false, (-8 : ℤ)), (true, (-6 : ℤ)), (false, (-11 : ℤ)), (true, (-9 : ℤ)), (false, (-9 : ℤ))], p2 := [(false, 0), (true, 5), (false, 3), (true, 3), (false, (-2 : ℤ)), (true, (-2 : ℤ)), (false, (-4 : ℤ)), (true, (-4 : ℤ)), (false, (-9 : ℤ))] }
lemma w1D_2_5_ok : check1D 2 5 (-12 : ℤ) 5 w1D_2_5 = true := by decide
def w1D_1_6 : Witness V1I := { l := 3, θ := true, u0 := (false, 0), u1 := (false, (-8 : ℤ)), p0 := [(false, 0), (true, 0), (false, (-6 : ℤ)), (true, (-6 : ℤ)), (false, (-12 : ℤ)), (true, (-12 : ℤ)), (false, (-13 : ℤ)), (true, (-7 : ℤ)), (false, (-8 : ℤ))], p1 := [(false, 0), (true, 1), (false, (-5 : ℤ)), (true, (-4 : ℤ)), (false, (-10 : ℤ)), (true, (-9 : ℤ)), (false, (-9 : ℤ)), (true, (-8 : ℤ)), (false, (-8 : ℤ))], p2 := [(false, 0), (true, 6), (false, 5), (true, 5), (false, (-1 : ℤ)), (true, (-1 : ℤ)), (false, (-2 : ℤ)), (true, (-2 : ℤ)), (false, (-8 : ℤ))] }
lemma w1D_1_6_ok : check1D 1 6 (-13 : ℤ) 6 w1D_1_6 = true := by decide
def w1D_2_7 : Witness V1I := { l := 3, θ := true, u0 := (false, 0), u1 := (false, (-6 : ℤ)), p0 := [(false, 0), (true, 0), (false, (-7 : ℤ)), (true, (-7 : ℤ)), (false, (-9 : ℤ)), (true, (-9 : ℤ)), (false, (-11 : ℤ)), (true, (-4 : ℤ)), (false, (-6 : ℤ))], p1 := [(false, 0), (true, 2), (false, (-5 : ℤ)), (true, (-3 : ℤ)), (false, (-10 : ℤ)), (true, (-8 : ℤ)), (false, (-8 : ℤ)), (true, (-6 : ℤ)), (false, (-6 : ℤ))], p2 := [(false, 0), (true, 7), (false, 5), (true, 5), (false, 3), (true, 3), (false, 1), (true, 1), (false, (-6 : ℤ))] }
lemma w1D_2_7_ok : check1D 2 7 (-11 : ℤ) 7 w1D_2_7 = true := by decide
def w1D_3_7 : Witness V1I := { l := 3, θ := true, u0 := (false, 0), u1 := (false, (-9 : ℤ)), p0 := [(false, 0), (true, 0), (false, (-7 : ℤ)), (true, (-7 : ℤ)), (false, (-10 : ℤ)), (true, (-10 : ℤ)), (false, (-13 : ℤ)), (true, (-6 : ℤ)), (false, (-9 : ℤ))], p1 := [(false, 0), (true, 3), (false, (-4 : ℤ)), (true, (-1 : ℤ)), (false, (-8 : ℤ)), (true, (-5 : ℤ)), (false, (-12 : ℤ)), (true, (-9 : ℤ)), (false, (-9 : ℤ))], p2 := [(false, 0), (true, 7), (false, 4), (true, 4), (false, 1), (true, 1), (false, (-2 : ℤ)), (true, (-2 : ℤ)), (false, (-9 : ℤ))] }
lemma w1D_3_7_ok : check1D 3 7 (-13 : ℤ) 7 w1D_3_7 = true := by decide

/-- Bezout reduction: if `s2 * α - s1 * β = 0` with `gcd(s1, s2) = 1` and `⟨α, β⟩ = ZMod d`,
then `(α, β) = (s1 * γ, s2 * γ)` for a unit `γ : (ZMod d)ˣ`. -/
lemma solve_prim_rel {d : ℕ} {α β : ZMod d} (hgen : AddSubgroup.closure ({α, β} : Set (ZMod d)) = ⊤)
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

abbrev VPr := Bool × ℕ × ℤ

def edgePrism (m : ℕ) (s1 s2 : ℕ × ℤ) (u v : VPr) : Bool :=
  let dir (p q : VPr) : Bool :=
    (!p.1) && q.1 &&
    ((q.2.1 == p.2.1 && q.2.2 == p.2.2) ||
     (q.2.1 == (p.2.1 + s1.1) % m && q.2.2 == p.2.2 + s1.2) ||
     (q.2.1 == (p.2.1 + s2.1) % m && q.2.2 == p.2.2 + s2.2))
  dir u v || dir v u

def checkPrism (m : ℕ) (s1 s2 : ℕ × ℤ) (lo hi : ℤ) (w : Witness VPr) : Bool :=
  checkWitnessStruct (edgePrism m s1 s2) w &&
  listNodupBool w.allVerts &&
  w.allVerts.all (fun p => p.2.1 < m && decide (lo ≤ p.2.2 ∧ p.2.2 ≤ hi))

def wPr_p3 : Witness VPr := { l := 3, θ := false, u0 := (false, 0, 0), u1 := (false, 0, 2), p0 := [(false, 0, 0), (true, 0, 1), (false, 2, 1), (true, 2, 1), (false, 1, 1), (true, 1, 1), (false, 0, 1), (true, 0, 2), (false, 0, 2)], p1 := [(false, 0, 0), (true, 0, 0), (false, 0, (-1 : ℤ)), (true, 0, (-1 : ℤ)), (false, 2, (-1 : ℤ)), (true, 2, (-1 : ℤ)), (false, 1, (-1 : ℤ)), (true, 1, 0), (false, 0, 0)], p2 := [(false, 0, 2), (true, 1, 2), (false, 1, 2), (true, 2, 2), (false, 2, 2), (true, 2, 3), (false, 2, 3), (true, 0, 3), (false, 0, 2)] }
lemma wPr_p3_ok : checkPrism 3 (1, 0) (0, 1) (-1) 3 wPr_p3 = true := by decide

def wPr_p5 : Witness VPr := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 3, (-2 : ℤ)), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, (-1 : ℤ)), (true, 0, (-1 : ℤ)), (false, 0, (-2 : ℤ)), (true, 0, (-2 : ℤ)), (false, 4, (-2 : ℤ)), (true, 4, (-2 : ℤ)), (false, 3, (-2 : ℤ))], p1 := [(false, 0, 0), (true, 1, 0), (false, 1, (-1 : ℤ)), (true, 1, (-1 : ℤ)), (false, 1, (-2 : ℤ)), (true, 2, (-2 : ℤ)), (false, 2, (-2 : ℤ)), (true, 3, (-2 : ℤ)), (false, 3, (-2 : ℤ))], p2 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 1, 1), (false, 1, 0), (true, 2, 0), (false, 2, (-1 : ℤ)), (true, 3, (-1 : ℤ)), (false, 3, (-2 : ℤ))] }
lemma wPr_p5_ok : checkPrism 5 (1, 0) (0, 1) (-2) 1 wPr_p5 = true := by decide

def wPr_t3 : Witness VPr := { l := 3, θ := true, u0 := (false, 0, 0), u1 := (false, 1, 0), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, (-1 : ℤ)), (true, 0, (-1 : ℤ)), (false, 0, (-2 : ℤ)), (true, 0, (-2 : ℤ)), (false, 2, (-1 : ℤ)), (true, 2, (-1 : ℤ)), (false, 1, 0)], p1 := [(false, 0, 0), (true, 0, 1), (false, 2, 2), (true, 2, 3), (false, 2, 3), (true, 0, 2), (false, 0, 2), (true, 1, 1), (false, 1, 0)], p2 := [(false, 0, 0), (true, 1, (-1 : ℤ)), (false, 1, (-2 : ℤ)), (true, 2, (-3 : ℤ)), (false, 2, (-3 : ℤ)), (true, 2, (-2 : ℤ)), (false, 1, (-1 : ℤ)), (true, 1, 0), (false, 1, 0)] }
lemma wPr_t3_ok : checkPrism 3 (0, 1) (1, -1) (-3) 3 wPr_t3 = true := by decide

lemma lift_prism {d m : ℕ} [NeZero d] {α β g1 g2 : ZMod d}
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

abbrev V2I := Bool × ℤ × ℤ

def edgeZ2 (u v : V2I) : Bool :=
  let dir (p q : V2I) : Bool :=
    (!p.1) && q.1 &&
    ((q.2.1 == p.2.1 && q.2.2 == p.2.2) ||
     (q.2.1 == p.2.1 + 1 && q.2.2 == p.2.2) ||
     (q.2.1 == p.2.1 && q.2.2 == p.2.2 + 1))
  dir u v || dir v u

def wRawZ : Witness V2I := { l := 4, θ := true, u0 := (false, 0, 0), u1 := (false, 3, 2), p0 := [(false, 0, 0), (true, 0, 0), (false, 0, (-1 : ℤ)), (true, 1, (-1 : ℤ)), (false, 1, (-1 : ℤ)), (true, 2, (-1 : ℤ)), (false, 2, (-1 : ℤ)), (true, 3, (-1 : ℤ)), (false, 3, (-1 : ℤ)), (true, 4, (-1 : ℤ)), (false, 4, (-1 : ℤ)), (true, 4, 0), (false, 4, 0), (true, 4, 1), (false, 4, 1), (true, 4, 2), (false, 3, 2)], p1 := [(false, 0, 0), (true, 1, 0), (false, 1, 0), (true, 1, 1), (false, 1, 1), (true, 1, 2), (false, 1, 2), (true, 2, 2), (false, 2, 1), (true, 2, 1), (false, 2, 0), (true, 3, 0), (false, 3, 0), (true, 3, 1), (false, 3, 1), (true, 3, 2), (false, 3, 2)], p2 := [(false, 0, 0), (true, 0, 1), (false, 0, 1), (true, 0, 2), (false, 0, 2), (true, 0, 3), (false, 0, 3), (true, 0, 4), (false, 0, 4), (true, 1, 4), (false, 1, 4), (true, 2, 4), (false, 2, 4), (true, 3, 4), (false, 3, 3), (true, 3, 3), (false, 3, 2)] }
lemma wRawZ_struct : checkWitnessStruct edgeZ2 wRawZ = true := by decide
lemma wRawZ_nodup : wRawZ.allVerts.Nodup := by rw [← listNodupBool_iff]; decide

def diffsRawZ : List (ℤ × ℤ) := [(3, 2), (0, 1), ((-1 : ℤ), 1), ((-2 : ℤ), 1), ((-3 : ℤ), 1), ((-4 : ℤ), 1), (4, 0), (4, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 0), (3, 0), (3, 1), (0, 2), (0, 3), (0, 4), (1, 4), (2, 4), (3, 3), (2, 3), (1, 3), ((-1 : ℤ), 3), ((-1 : ℤ), 2), (2, 2), ((-3 : ℤ), 2), ((-2 : ℤ), 2), (4, 2), (0, 5), (1, 5), (2, 5), (3, 4), ((-1 : ℤ), 4), ((-1 : ℤ), 5), ((-2 : ℤ), 3), ((-2 : ℤ), 4), ((-2 : ℤ), 5), ((-3 : ℤ), 3), ((-3 : ℤ), 4), ((-3 : ℤ), 5), ((-4 : ℤ), 2), ((-4 : ℤ), 3), ((-4 : ℤ), 4), ((-4 : ℤ), 5)]

def coversDiffsZ2 (verts : List V2I) (diffs : List (ℤ × ℤ)) : Bool :=
  verts.all (fun p => verts.all (fun q =>
    p == q || p.1 != q.1 ||
    diffs.contains (p.2.1 - q.2.1, p.2.2 - q.2.2) ||
    diffs.contains (q.2.1 - p.2.1, q.2.2 - p.2.2)))

lemma wRawZ_covers : coversDiffsZ2 wRawZ.allVerts diffsRawZ = true := by decide

lemma lift_rawZ {d : ℕ} {α β : ZMod d}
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
lemma cancel_two_zmod {d : ℕ} (hodd : Odd d) {x : ZMod d} (h : (2 : ZMod d) * x = 0) : x = 0 := by
  have hcop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hodd
  have hu : IsUnit (2 : ZMod d) := (ZMod.isUnit_iff_coprime 2 d).mpr hcop
  rcases hu with ⟨u, hu⟩
  have h' : (u : ZMod d) * x = 0 := by rwa [hu]
  have h'' := congrArg (fun y => ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * y) h'
  simpa [← mul_assoc] using h''

/-- Closure preservation under S_3 symmetries. -/
lemma closure_swap {d : ℕ} {α β : ZMod d} (h : AddSubgroup.closure ({α, β} : Set (ZMod d)) = ⊤) :
    AddSubgroup.closure ({β, α} : Set (ZMod d)) = ⊤ := by
  rwa [Set.pair_comm]

lemma closure_shift {d : ℕ} {α β : ZMod d} (h : AddSubgroup.closure ({α, β} : Set (ZMod d)) = ⊤) :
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
lemma solve_ge21_1D {d : ℕ} (hd : 21 ≤ d) {α β : ZMod d}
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


lemma solve_ge21 {d : ℕ} [NeZero d] (hd : 21 ≤ d) (hodd : Odd d) {α β : ZMod d}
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

  abbrev V1N := Bool × ℕ

  def edgeZMod (d a b : ℕ) (u v : V1N) : Bool :=
    let dir (p q : V1N) : Bool :=
      (!p.1) && q.1 && (q.2 == p.2 || q.2 == (p.2 + a) % d || q.2 == (p.2 + b) % d)
    dir u v || dir v u

  def checkSmallZMod (d a b : ℕ) (w : Witness V1N) : Bool :=
    checkWitnessStruct (edgeZMod d a b) w &&
    listNodupBool w.allVerts &&
    w.allVerts.all (fun p => p.2 < d)

  lemma lift_small_zmod (d a b : ℕ) [NeZero d] (w : Witness V1N) (hok : checkSmallZMod d a b w = true) :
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

  def wZD_9_1_2 : Witness V1N := { l := 2, θ := false, u0 := (false, 0), u1 := (false, 3), p0 := [(false, 0), (true, 2), (false, 1), (true, 3), (false, 3)], p1 := [(false, 0), (true, 0), (false, 8), (true, 1), (false, 0)], p2 := [(false, 3), (true, 4), (false, 4), (true, 5), (false, 3)] }
  lemma wZD_9_1_2_ok : checkSmallZMod 9 1 2 wZD_9_1_2 = true := by decide
  def wZD_9_1_3 : Witness V1N := { l := 2, θ := true, u0 := (false, 0), u1 := (false, 5), p0 := [(false, 0), (true, 0), (false, 6), (true, 6), (false, 5)], p1 := [(false, 0), (true, 1), (false, 7), (true, 8), (false, 5)], p2 := [(false, 0), (true, 3), (false, 2), (true, 5), (false, 5)] }
  lemma wZD_9_1_3_ok : checkSmallZMod 9 1 3 wZD_9_1_3 = true := by decide
  def wZD_13_1_2 : Witness V1N := { l := 2, θ := false, u0 := (false, 0), u1 := (false, 3), p0 := [(false, 0), (true, 2), (false, 1), (true, 3), (false, 3)], p1 := [(false, 0), (true, 0), (false, 12), (true, 1), (false, 0)], p2 := [(false, 3), (true, 4), (false, 4), (true, 5), (false, 3)] }
  lemma wZD_13_1_2_ok : checkSmallZMod 13 1 2 wZD_13_1_2 = true := by decide
  def wZD_13_1_3 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 5), p0 := [(false, 0), (true, 0), (false, 10), (true, 10), (false, 7), (true, 7), (false, 4), (true, 5), (false, 5)], p1 := [(false, 0), (true, 1), (false, 11), (true, 12), (false, 9), (true, 9), (false, 8), (true, 8), (false, 5)], p2 := [(false, 0), (true, 3), (false, 2), (true, 2), (false, 1), (true, 4), (false, 3), (true, 6), (false, 5)] }
  lemma wZD_13_1_3_ok : checkSmallZMod 13 1 3 wZD_13_1_3 = true := by decide
  def wZD_13_1_4 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 2), p0 := [(false, 0), (true, 0), (false, 9), (true, 9), (false, 5), (true, 5), (false, 1), (true, 2), (false, 2)], p1 := [(false, 0), (true, 1), (false, 10), (true, 11), (false, 7), (true, 7), (false, 6), (true, 6), (false, 2)], p2 := [(false, 0), (true, 4), (false, 4), (true, 8), (false, 8), (true, 12), (false, 12), (true, 3), (false, 2)] }
  lemma wZD_13_1_4_ok : checkSmallZMod 13 1 4 wZD_13_1_4 = true := by decide
  def wZD_15_1_2 : Witness V1N := { l := 2, θ := false, u0 := (false, 0), u1 := (false, 3), p0 := [(false, 0), (true, 2), (false, 1), (true, 3), (false, 3)], p1 := [(false, 0), (true, 0), (false, 14), (true, 1), (false, 0)], p2 := [(false, 3), (true, 4), (false, 4), (true, 5), (false, 3)] }
  lemma wZD_15_1_2_ok : checkSmallZMod 15 1 2 wZD_15_1_2 = true := by decide
  def wZD_15_1_3 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 5), p0 := [(false, 0), (true, 0), (false, 12), (true, 12), (false, 9), (true, 9), (false, 6), (true, 6), (false, 5)], p1 := [(false, 0), (true, 1), (false, 13), (true, 13), (false, 10), (true, 10), (false, 7), (true, 8), (false, 5)], p2 := [(false, 0), (true, 3), (false, 2), (true, 2), (false, 1), (true, 4), (false, 4), (true, 5), (false, 5)] }
  lemma wZD_15_1_3_ok : checkSmallZMod 15 1 3 wZD_15_1_3 = true := by decide
  def wZD_15_1_4 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 2), p0 := [(false, 0), (true, 0), (false, 11), (true, 11), (false, 10), (true, 14), (false, 13), (true, 2), (false, 2)], p1 := [(false, 0), (true, 1), (false, 12), (true, 12), (false, 8), (true, 9), (false, 5), (true, 6), (false, 2)], p2 := [(false, 0), (true, 4), (false, 4), (true, 8), (false, 7), (true, 7), (false, 3), (true, 3), (false, 2)] }
  lemma wZD_15_1_4_ok : checkSmallZMod 15 1 4 wZD_15_1_4 = true := by decide
  def wZD_15_1_5 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 8), p0 := [(false, 0), (true, 0), (false, 10), (true, 11), (false, 6), (true, 7), (false, 7), (true, 8), (false, 8)], p1 := [(false, 0), (true, 1), (false, 1), (true, 2), (false, 2), (true, 3), (false, 13), (true, 13), (false, 8)], p2 := [(false, 0), (true, 5), (false, 4), (true, 4), (false, 14), (true, 14), (false, 9), (true, 9), (false, 8)] }
  lemma wZD_15_1_5_ok : checkSmallZMod 15 1 5 wZD_15_1_5 = true := by decide
  def wZD_15_1_6 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 11), p0 := [(false, 0), (true, 0), (false, 9), (true, 9), (false, 3), (true, 3), (false, 2), (true, 2), (false, 11)], p1 := [(false, 0), (true, 1), (false, 1), (true, 7), (false, 7), (true, 13), (false, 12), (true, 12), (false, 11)], p2 := [(false, 0), (true, 6), (false, 5), (true, 5), (false, 4), (true, 10), (false, 10), (true, 11), (false, 11)] }
  lemma wZD_15_1_6_ok : checkSmallZMod 15 1 6 wZD_15_1_6 = true := by decide
  def wZD_17_1_2 : Witness V1N := { l := 2, θ := false, u0 := (false, 0), u1 := (false, 3), p0 := [(false, 0), (true, 2), (false, 1), (true, 3), (false, 3)], p1 := [(false, 0), (true, 0), (false, 16), (true, 1), (false, 0)], p2 := [(false, 3), (true, 4), (false, 4), (true, 5), (false, 3)] }
  lemma wZD_17_1_2_ok : checkSmallZMod 17 1 2 wZD_17_1_2 = true := by decide
  def wZD_17_1_3 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 5), p0 := [(false, 0), (true, 0), (false, 14), (true, 14), (false, 11), (true, 11), (false, 8), (true, 8), (false, 5)], p1 := [(false, 0), (true, 1), (false, 15), (true, 16), (false, 16), (true, 2), (false, 2), (true, 5), (false, 5)], p2 := [(false, 0), (true, 3), (false, 3), (true, 4), (false, 4), (true, 7), (false, 6), (true, 6), (false, 5)] }
  lemma wZD_17_1_3_ok : checkSmallZMod 17 1 3 wZD_17_1_3 = true := by decide
  def wZD_17_1_4 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 2), p0 := [(false, 0), (true, 0), (false, 13), (true, 13), (false, 12), (true, 16), (false, 15), (true, 2), (false, 2)], p1 := [(false, 0), (true, 1), (false, 14), (true, 14), (false, 10), (true, 10), (false, 6), (true, 6), (false, 2)], p2 := [(false, 0), (true, 4), (false, 4), (true, 8), (false, 7), (true, 7), (false, 3), (true, 3), (false, 2)] }
  lemma wZD_17_1_4_ok : checkSmallZMod 17 1 4 wZD_17_1_4 = true := by decide
  def wZD_19_1_2 : Witness V1N := { l := 2, θ := false, u0 := (false, 0), u1 := (false, 3), p0 := [(false, 0), (true, 2), (false, 1), (true, 3), (false, 3)], p1 := [(false, 0), (true, 0), (false, 18), (true, 1), (false, 0)], p2 := [(false, 3), (true, 4), (false, 4), (true, 5), (false, 3)] }
  lemma wZD_19_1_2_ok : checkSmallZMod 19 1 2 wZD_19_1_2 = true := by decide
  def wZD_19_1_3 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 7), p0 := [(false, 0), (true, 0), (false, 16), (true, 16), (false, 13), (true, 13), (false, 10), (true, 10), (false, 7)], p1 := [(false, 0), (true, 1), (false, 1), (true, 2), (false, 2), (true, 5), (false, 4), (true, 7), (false, 7)], p2 := [(false, 0), (true, 3), (false, 3), (true, 6), (false, 6), (true, 9), (false, 8), (true, 8), (false, 7)] }
  lemma wZD_19_1_3_ok : checkSmallZMod 19 1 3 wZD_19_1_3 = true := by decide
  def wZD_19_1_4 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 6), p0 := [(false, 0), (true, 0), (false, 15), (true, 15), (false, 11), (true, 11), (false, 7), (true, 7), (false, 6)], p1 := [(false, 0), (true, 1), (false, 16), (true, 16), (false, 12), (true, 13), (false, 9), (true, 10), (false, 6)], p2 := [(false, 0), (true, 4), (false, 4), (true, 5), (false, 1), (true, 2), (false, 2), (true, 6), (false, 6)] }
  lemma wZD_19_1_4_ok : checkSmallZMod 19 1 4 wZD_19_1_4 = true := by decide
  def wZD_19_1_8 : Witness V1N := { l := 3, θ := true, u0 := (false, 0), u1 := (false, 13), p0 := [(false, 0), (true, 0), (false, 11), (true, 11), (false, 3), (true, 3), (false, 2), (true, 2), (false, 13)], p1 := [(false, 0), (true, 1), (false, 12), (true, 12), (false, 4), (true, 5), (false, 5), (true, 13), (false, 13)], p2 := [(false, 0), (true, 8), (false, 8), (true, 16), (false, 15), (true, 15), (false, 14), (true, 14), (false, 13)] }
  lemma wZD_19_1_8_ok : checkSmallZMod 19 1 8 wZD_19_1_8 = true := by decide

  def s3Pair {d : ℕ} (t : Fin 6) (α β : ZMod d) : ZMod d × ZMod d :=
    match t with
    | 0 => (α, β)
    | 1 => (β, α)
    | 2 => (-α, β - α)
    | 3 => (β - α, -α)
    | 4 => (-β, α - β)
    | 5 => (α - β, -β)

  lemma haarZMod_of_s3 {d : ℕ} (t : Fin 6) {α β : ZMod d}
      (h : HaarZMod d (s3Pair t α β).1 (s3Pair t α β).2) : HaarZMod d α β := by
    fin_cases t
    · exact h
    · exact haarZMod_swap h
    · exact haarZMod_shift h
    · exact haarZMod_shift (haarZMod_swap h)
    · exact haarZMod_swap (haarZMod_shift h)
    · exact haarZMod_swap (haarZMod_shift (haarZMod_swap h))

  lemma gcd_eq_one_of_closure_top {d : ℕ} [NeZero d] {α β : ZMod d}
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


  lemma orbit_cover_9 : ∀ (α β : ZMod 9), α ≠ 0 → β ≠ 0 → α ≠ β →
      Nat.gcd (Nat.gcd α.val β.val) 9 = 1 →
      ∃ (t : Fin 6) (u : ZMod 9), Nat.Coprime u.val 9 ∧
        u * (s3Pair t α β).1 = 1 ∧ (u * (s3Pair t α β).2 = 2 ∨ u * (s3Pair t α β).2 = 3) := by
    decide

  lemma solve_d9 {α β : ZMod 9}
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


  lemma orbit_cover_13 : ∀ (α β : ZMod 13), α ≠ 0 → β ≠ 0 → α ≠ β →
      Nat.gcd (Nat.gcd α.val β.val) 13 = 1 →
      ∃ (t : Fin 6) (u : ZMod 13), Nat.Coprime u.val 13 ∧
        u * (s3Pair t α β).1 = 1 ∧ (u * (s3Pair t α β).2 = 2 ∨ u * (s3Pair t α β).2 = 3 ∨ u * (s3Pair t α β).2 = 4) := by
    decide

  lemma solve_d13 {α β : ZMod 13}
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


  lemma orbit_cover_15 : ∀ (α β : ZMod 15), α ≠ 0 → β ≠ 0 → α ≠ β →
      Nat.gcd (Nat.gcd α.val β.val) 15 = 1 →
      ∃ (t : Fin 6) (u : ZMod 15), Nat.Coprime u.val 15 ∧
        u * (s3Pair t α β).1 = 1 ∧ (u * (s3Pair t α β).2 = 2 ∨ u * (s3Pair t α β).2 = 3 ∨ u * (s3Pair t α β).2 = 4 ∨ u * (s3Pair t α β).2 = 5 ∨ u * (s3Pair t α β).2 = 6) := by
    decide

  lemma solve_d15 {α β : ZMod 15}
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


  lemma orbit_cover_17 : ∀ (α β : ZMod 17), α ≠ 0 → β ≠ 0 → α ≠ β →
      Nat.gcd (Nat.gcd α.val β.val) 17 = 1 →
      ∃ (t : Fin 6) (u : ZMod 17), Nat.Coprime u.val 17 ∧
        u * (s3Pair t α β).1 = 1 ∧ (u * (s3Pair t α β).2 = 2 ∨ u * (s3Pair t α β).2 = 3 ∨ u * (s3Pair t α β).2 = 4) := by
    decide

  lemma solve_d17 {α β : ZMod 17}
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


  lemma orbit_cover_19 : ∀ (α β : ZMod 19), α ≠ 0 → β ≠ 0 → α ≠ β →
      Nat.gcd (Nat.gcd α.val β.val) 19 = 1 →
      ∃ (t : Fin 6) (u : ZMod 19), Nat.Coprime u.val 19 ∧
        u * (s3Pair t α β).1 = 1 ∧ (u * (s3Pair t α β).2 = 2 ∨ u * (s3Pair t α β).2 = 3 ∨ u * (s3Pair t α β).2 = 4 ∨ u * (s3Pair t α β).2 = 8) := by
    decide

  lemma solve_d19 {α β : ZMod 19}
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

  lemma haarZMod_to_exists {Q : Type} [Group Q] [Fintype Q] {a b : Q} {d : ℕ}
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
  lemma cyclic_quot_iso_zmod {Q : Type} [Group Q] [Fintype Q] (N : Subgroup Q) [N.Normal]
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

  /-- Residual child H1: cyclic quotient `|Q ⧸ N| = 5`. -/
  def H1 : Prop :=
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

  /-- Residual child H2: cyclic quotient `|Q ⧸ N| = 7`. -/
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

  /-- Residual child H3: cyclic quotient `|Q ⧸ N| = 11`. -/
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

end ZModBlock

private lemma isCyclic_of_commGroup_sylow_cyclic {M : Type*} [CommGroup M] [Fintype M]
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card M → ∀ P : Sylow p M, IsCyclic P) :
    IsCyclic M := by
  classical
  have hcard : Nat.card M = ∏ p ∈ (Nat.card M).primeFactors,
      p ^ (Nat.card M).factorization p :=
    (Nat.factorization_prod_pow_eq_self (Nat.card_pos (α := M)).ne').symm
  have hex : ∀ p : ℕ, ∃ g : M, p ∈ (Nat.card M).primeFactors →
      orderOf g = p ^ (Nat.card M).factorization p := by
    intro p
    by_cases hp : p ∈ (Nat.card M).primeFactors
    · have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ Nat.card M := Nat.dvd_of_mem_primeFactors hp
      haveI : Fact p.Prime := ⟨hprime⟩
      let P : Sylow p M := default
      haveI : IsCyclic P := h p hprime hdvd P
      obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := P)
      refine ⟨x.1, fun _ => ?_⟩
      have hordP : orderOf x = Nat.card P := orderOf_eq_card_of_forall_mem_zpowers hx
      have hcardP : Nat.card P = p ^ (Nat.card M).factorization p := P.card_eq_multiplicity
      rw [Subgroup.orderOf_coe, hordP, hcardP]
    · exact ⟨1, fun hp' => (hp hp').elim⟩
  choose g hg using hex
  let S := (Nat.card M).primeFactors
  have hprod : ∀ T : Finset ℕ, T ⊆ S →
      orderOf (∏ p ∈ T, g p) = ∏ p ∈ T, p ^ (Nat.card M).factorization p := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert a T ha ih =>
      intro hsub
      have haS : a ∈ S := hsub (Finset.mem_insert_self a T)
      have hTsub : T ⊆ S := Finset.Subset.trans (Finset.subset_insert a T) hsub
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hcop : Nat.Coprime (orderOf (g a)) (orderOf (∏ p ∈ T, g p)) := by
        rw [hg a haS, ih hTsub]
        apply Nat.Coprime.prod_right
        intro q hq
        have hqS : q ∈ S := hTsub hq
        have hne : a ≠ q := fun e => ha (e ▸ hq)
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors haS)
          (Nat.prime_of_mem_primeFactors hqS)).mpr hne).pow _ _
      rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime hcop, hg a haS, ih hTsub]
  refine isCyclic_of_orderOf_eq_card (∏ p ∈ S, g p) ?_
  rw [hprod S (Finset.Subset.refl S), ← hcard]

private lemma isCyclic_of_pGroup_quot_le {P : Type*} [CommGroup P] [Fintype P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P)
    (hle : Nat.card (P ⧸ (powMonoidHom p : P →* P).range) ≤ p) :
    IsCyclic P := by
  classical
  let φ : P →* P := powMonoidHom p
  let Q := P ⧸ φ.range
  have hQcyc : IsCyclic Q := by
    rcases (Nat.le_iff_lt_or_eq.mp hle) with hlt | heq
    · have hcardQ_dvd : Nat.card Q ∣ Nat.card P := Subgroup.card_quotient_dvd_card φ.range
      obtain ⟨k, hk⟩ := hP.exists_card_eq
      have hQ_eq1 : Nat.card Q = 1 := by
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Fact.out).mp (hk ▸ hcardQ_dvd)
        cases j with
        | zero => simpa using hj
        | succ j' =>
          have hp_le : p ≤ p ^ (j' + 1) := Nat.le_self_pow (Nat.succ_ne_zero j') p
          rw [hj] at hlt
          omega
      haveI : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact isCyclic_of_subsingleton
    · exact isCyclic_of_prime_card heq
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := Q)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective φ.range q
  refine ⟨⟨x, fun y => ?_⟩⟩
  have hstep : ∀ k : ℕ, ∀ z : P, ∃ m : ℤ, ∃ w : P, z = x ^ m * w ^ (p ^ k) := by
    intro k
    induction k with
    | zero =>
      intro z
      exact ⟨0, z, by simp⟩
    | succ k ih =>
      intro z
      obtain ⟨m, w, hzw⟩ := ih z
      obtain ⟨r, hr⟩ := hq (QuotientGroup.mk' φ.range w)
      have hquot : QuotientGroup.mk' φ.range (x ^ r) = QuotientGroup.mk' φ.range w := by
        simpa [map_zpow] using hr
      rw [QuotientGroup.mk'_eq_mk'] at hquot
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hquot
      have hw : w = x ^ r * v ^ p := hv.symm
      refine ⟨m + r * (p ^ k : ℕ), v, ?_⟩
      rw [hzw, hw, mul_pow, ← pow_mul, ← zpow_natCast (x ^ r), ← zpow_mul, ← mul_assoc,
        ← zpow_add, pow_succ']
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  obtain ⟨m, w, hmw⟩ := hstep k y
  have hw1 : w ^ (p ^ k) = 1 := by
    rw [← hk, Nat.card_eq_fintype_card]
    exact pow_card_eq_one (x := w)
  rw [hw1, mul_one] at hmw
  exact ⟨m, hmw.symm⟩


private lemma noncyclic_quotient_surj_zmod_prod {Q : Type} [Group Q] [Fintype Q] {a b : Q}
    (hgen : Subgroup.closure ({a, b} : Set Q) = ⊤)
    (hodd : Odd (Nat.card Q))
    (N : Subgroup Q) [N.Normal]
    (hcomm_mem : a * b * a⁻¹ * b⁻¹ ∈ N)
    (hM_not_cyc : ¬ IsCyclic (Q ⧸ N)) :
    ∃ (p : ℕ), p.Prime ∧ Odd p ∧
      ∃ f : Q →* Multiplicative (ZMod p × ZMod p),
        Function.Surjective f ∧
        f a = Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p)) ∧
        f b = Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p)) := by
  classical
  let M := Q ⧸ N
  let πM : Q →* M := QuotientGroup.mk' N
  have hπM_surj : Function.Surjective πM := QuotientGroup.mk'_surjective N
  have hgenM : Subgroup.closure ({πM a, πM b} : Set M) = ⊤ := by
    have e := MonoidHom.map_closure πM ({a, b} : Set Q)
    rw [hgen, Subgroup.map_top_of_surjective πM hπM_surj, Set.image_insert_eq,
      Set.image_singleton] at e
    exact e.symm
  have hM_comm : ∀ x y : M, x * y = y * x := by
    have hab_comm : Commute (πM a) (πM b) := by
      change (QuotientGroup.mk' N) a * (QuotientGroup.mk' N) b =
        (QuotientGroup.mk' N) b * (QuotientGroup.mk' N) a
      rw [← map_mul (QuotientGroup.mk' N), ← map_mul (QuotientGroup.mk' N)]
      change (↑(a * b) : Q ⧸ N) = ↑(b * a)
      apply QuotientGroup.eq.mpr
      have hconj : (a * b)⁻¹ * (b * a) = (a * b)⁻¹ * (a * b * a⁻¹ * b⁻¹)⁻¹ * (a * b) := by group
      rw [hconj]
      have hinv : (a * b * a⁻¹ * b⁻¹)⁻¹ ∈ N := N.inv_mem hcomm_mem
      have hnorm := (inferInstance : N.Normal).conj_mem _ hinv (a * b)⁻¹
      simpa [inv_inv] using hnorm
    intro x y
    have hx : x ∈ Subgroup.closure ({πM a, πM b} : Set M) := by rw [hgenM]; trivial
    have hy : y ∈ Subgroup.closure ({πM a, πM b} : Set M) := by rw [hgenM]; trivial
    have hcomm_sub : ∀ u ∈ Subgroup.closure ({πM a, πM b} : Set M),
        ∀ v ∈ Subgroup.closure ({πM a, πM b} : Set M), Commute u v := by
      intro u hu
      refine Subgroup.closure_induction (p := fun u _ =>
          ∀ v ∈ Subgroup.closure ({πM a, πM b} : Set M), Commute u v) ?_ ?_ ?_ ?_ hu
      · intro s hs v hv
        refine Subgroup.closure_induction (p := fun v _ => Commute s v) ?_ ?_ ?_ ?_ hv
        · intro t ht
          rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
          · exact Commute.refl _
          · exact hab_comm
          · exact hab_comm.symm
          · exact Commute.refl _
        · exact Commute.one_right _
        · intro v1 v2 _ _ h1 h2; exact h1.mul_right h2
        · intro v1 _ h1; exact h1.inv_right
      · intro v _; exact Commute.one_left _
      · intro u1 u2 _ _ h1 h2 v hv; exact (h1 v hv).mul_left (h2 v hv)
      · intro u1 _ h1 v hv; exact (h1 v hv).inv_left
    exact (hcomm_sub x hx y hy).eq
  letI : CommGroup M := { (inferInstance : Group M) with mul_comm := hM_comm }
  have hoddM : Odd (Nat.card M) := hodd.of_dvd_nat (Subgroup.card_dvd_of_surjective πM hπM_surj)
  have hex_p : ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card M ∧ ∃ P : Sylow p M, ¬ IsCyclic P := by
    by_contra hall
    push_neg at hall
    exact hM_not_cyc (isCyclic_of_commGroup_sylow_cyclic hall)
  obtain ⟨p, hp_prime, hp_dvd, P, hP_nc⟩ := hex_p
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : Odd p := hoddM.of_dvd_nat hp_dvd
  let φM : M →* M := powMonoidHom p
  let φP : P →* P := powMonoidHom p
  have hcardP_gt : p < Nat.card (P ⧸ φP.range) := by
    by_contra hle
    exact hP_nc (isCyclic_of_pGroup_quot_le P.isPGroup' (not_lt.mp hle))
  have hker_eq : ∀ (H : Type) [CommGroup H] [Fintype H],
      Nat.card (H ⧸ (powMonoidHom p : H →* H).range) =
      Nat.card (powMonoidHom p : H →* H).ker := fun H _ _ => by
    let ψ : H →* H := powMonoidHom p
    have h1 : Nat.card (H ⧸ ψ.range) * Nat.card ψ.range = Nat.card H :=
      (Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.range).symm
    have h2 : Nat.card ψ.range * Nat.card ψ.ker = Nat.card H := by
      have iso := QuotientGroup.quotientKerEquivRange ψ
      have hsub := (Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker).symm
      rw [Nat.card_congr iso.toEquiv] at hsub
      exact hsub
    have hpos : 0 < Nat.card ψ.range := Nat.card_pos
    nlinarith
  have hker_le : Nat.card φP.ker ≤ Nat.card φM.ker := by
    simp only [Nat.card_eq_fintype_card]
    refine Fintype.card_le_of_injective
      (fun x : φP.ker => (⟨x.1.1, by
        change (x.1.1 : M) ^ p = 1
        have hx : x.1 ^ p = 1 := x.2
        exact_mod_cast congrArg Subtype.val hx⟩ : φM.ker)) ?_
    intro x y h
    have hv : (x.1.1 : M) = (y.1.1 : M) := congrArg (fun z : φM.ker => (z : M)) h
    exact Subtype.ext (Subtype.ext hv)
  have hcardQ_gt : p < Nat.card (M ⧸ φM.range) := by
    rw [hker_eq M]
    rw [hker_eq P] at hcardP_gt
    exact lt_of_lt_of_le hcardP_gt hker_le
  let E := M ⧸ φM.range
  let qE : M →* E := QuotientGroup.mk' φM.range
  let e1 : E := qE (πM a)
  let e2 : E := qE (πM b)
  have hpow_p : ∀ x : E, x ^ p = 1 := by
    intro x
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective φM.range x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨m, rfl⟩
  have hgenE : Subgroup.closure ({e1, e2} : Set E) = ⊤ := by
    have e := MonoidHom.map_closure qE ({πM a, πM b} : Set M)
    rw [hgenM, Subgroup.map_top_of_surjective qE (QuotientGroup.mk'_surjective _),
      Set.image_insert_eq, Set.image_singleton] at e
    exact e.symm
  let ψ : Multiplicative (ZMod p × ZMod p) →* E :=
    { toFun := fun z => e1 ^ (Multiplicative.toAdd z).1.val * e2 ^ (Multiplicative.toAdd z).2.val
      map_one' := by simp
      map_mul' := fun z1 z2 => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
        have hpow_mod : ∀ (u : E) (n : ℕ), u ^ (n % p) = u ^ n := fun u n => by
          conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hpow_p u, one_pow, one_mul]
        have h1 : e1 ^ ((Multiplicative.toAdd z1).1 + (Multiplicative.toAdd z2).1).val =
            e1 ^ (Multiplicative.toAdd z1).1.val * e1 ^ (Multiplicative.toAdd z2).1.val := by
          rw [ZMod.val_add, hpow_mod, pow_add]
        have h2 : e2 ^ ((Multiplicative.toAdd z1).2 + (Multiplicative.toAdd z2).2).val =
            e2 ^ (Multiplicative.toAdd z1).2.val * e2 ^ (Multiplicative.toAdd z2).2.val := by
          rw [ZMod.val_add, hpow_mod, pow_add]
        rw [h1, h2]
        exact mul_mul_mul_comm _ _ _ _ }
  have hψ_surj : Function.Surjective ψ := by
    intro y
    have hy : y ∈ Subgroup.closure ({e1, e2} : Set E) := by rw [hgenE]; trivial
    have hmem : y ∈ ψ.range := by
      refine Subgroup.closure_induction (p := fun w _ => w ∈ ψ.range) ?_ (ψ.range.one_mem)
        (fun _ _ _ _ h1 h2 => ψ.range.mul_mem h1 h2) (fun _ _ h1 => ψ.range.inv_mem h1) hy
      intro s hs
      rcases hs with rfl | rfl
      · refine ⟨Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p)), ?_⟩
        simp [ψ, ZMod.val_one]
      · refine ⟨Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p)), ?_⟩
        simp [ψ, ZMod.val_one]
    exact hmem
  have hcard_dom : Nat.card (Multiplicative (ZMod p × ZMod p)) = p * p := by
    simp [Nat.card_eq_fintype_card, ZMod.card]
  have hcardE_dvd : Nat.card E ∣ p * p := by
    rw [← hcard_dom]
    exact Subgroup.card_dvd_of_surjective ψ hψ_surj
  have hcardE_eq : Nat.card E = p * p := by
    have hpow : ∃ j ≤ 2, Nat.card E = p ^ j := by
      rw [← sq] at hcardE_dvd
      exact (Nat.dvd_prime_pow hp_prime).mp hcardE_dvd
    obtain ⟨j, hj_le, hj⟩ := hpow
    interval_cases j
    · simp only [pow_zero] at hj
      have : 2 ≤ p := hp_prime.two_le
      have : p < Nat.card E := hcardQ_gt
      omega
    · simp only [pow_one] at hj
      have : p < Nat.card E := hcardQ_gt
      omega
    · simpa [sq] using hj
  have hψ_bij : Function.Bijective ψ :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by
      simpa [Nat.card_eq_fintype_card] using hcard_dom.trans hcardE_eq.symm))).mpr hψ_surj
      |> fun hinj => ⟨hinj, hψ_surj⟩
  let iso : E ≃* Multiplicative (ZMod p × ZMod p) := (MulEquiv.ofBijective ψ hψ_bij).symm
  let f : Q →* Multiplicative (ZMod p × ZMod p) := iso.toMonoidHom.comp (qE.comp πM)
  refine ⟨p, hp_prime, hp_odd, f, iso.surjective.comp ((QuotientGroup.mk'_surjective _).comp hπM_surj), ?_, ?_⟩
  · change iso e1 = Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))
    apply hψ_bij.1
    simp [iso, ψ, ZMod.val_one]
  · change iso e2 = Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))
    apply hψ_bij.1
    simp [iso, ψ, ZMod.val_one]

/- ### Explicit theta graphs for `p = 3`, `p = 5`, and all `p ≥ 7` -/


private lemma theta_p3 :
    ∃ (A : Type) (_ : Group A) (_ : Fintype A)
      (g : Multiplicative (ZMod 3 × ZMod 3) →* A)
      (l : ℕ) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective g ∧ 1 ≤ l ∧ l ≤ 4 ∧ 1 < Nat.card A ∧ Function.Injective U ∧
      (∀ e, W e 0 = U false) ∧ (∀ e, W e (2 ^ l) = U true) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          u.1 = false ∧ v.1 = true ∧
            (v.2 = u.2 ∨
             v.2 = g (Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3))) * u.2 ∨
             v.2 = g (Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3))) * u.2))).Adj
          (W e i) (W e (i + 1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j) := by
  let g : Multiplicative (ZMod 3 × ZMod 3) →* Multiplicative (ZMod 3) :=
    { toFun := fun z => Multiplicative.ofAdd ((Multiplicative.toAdd z).1 + 2 * (Multiplicative.toAdd z).2)
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ← ofAdd_add]
        congr 1; ring }
  let U : Bool → Bool × Multiplicative (ZMod 3) :=
    fun c => if c then (false, Multiplicative.ofAdd (1 : ZMod 3))
             else (false, Multiplicative.ofAdd (0 : ZMod 3))
  let W : Fin 3 → ℕ → Bool × Multiplicative (ZMod 3) := fun e i =>
    if i = 0 then (false, Multiplicative.ofAdd (0 : ZMod 3))
    else if i = 1 then (true, Multiplicative.ofAdd (e.val : ZMod 3))
    else (false, Multiplicative.ofAdd (1 : ZMod 3))
  refine ⟨Multiplicative (ZMod 3), inferInstance, inferInstance, g, 1, U, W, ?_, le_rfl, by decide,
    by simp [Nat.card_eq_fintype_card], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    refine ⟨Multiplicative.ofAdd (Multiplicative.toAdd y, (0 : ZMod 3)), ?_⟩
    simp [g]
  · intro a b h
    cases a <;> cases b <;> simp [U] at h ⊢ <;> exact absurd h (by decide)
  · intro e; simp [W, U]
  · intro e; simp [W, U]
  · intro e i hi
    have : i = 0 ∨ i = 1 := by omega
    fin_cases e <;> rcases this with rfl | rfl <;>
      simp only [W, g, fromRel_adj, ne_eq, Prod.mk.injEq] <;> decide
  · intro e i h0 hi c
    have : i = 1 := by omega
    subst this
    cases c <;> simp [W, U]
  · intro e i h0 hi d j hj0 hj h
    have hi1 : i = 1 := by omega
    have hj1 : j = 1 := by omega
    subst hi1 hj1
    fin_cases e <;> fin_cases d <;> simp [W] at h ⊢ <;> contradiction

private def rawP5 : Fin 3 → Fin 9 → Bool × ZMod 5 × ZMod 5
  | 0 => ![(false, (0, 0)), (true, (0, 0)), (false, (4, 0)), (true, (4, 0)), (false, (3, 0)),
           (true, (3, 0)), (false, (2, 0)), (true, (2, 0)), (false, (2, 4))]
  | 1 => ![(false, (0, 0)), (true, (1, 0)), (false, (1, 4)), (true, (1, 4)), (false, (1, 3)),
           (true, (2, 3)), (false, (2, 3)), (true, (2, 4)), (false, (2, 4))]
  | 2 => ![(false, (0, 0)), (true, (0, 1)), (false, (0, 1)), (true, (0, 2)), (false, (4, 2)),
           (true, (4, 3)), (false, (3, 3)), (true, (3, 4)), (false, (2, 4))]

private lemma rawP5_step_dec : ∀ (e : Fin 3) (i : Fin 8),
    let u := rawP5 e ⟨i.val, by omega⟩
    let v := rawP5 e ⟨i.val + 1, by omega⟩
    (u.1 = false ∧ v.1 = true ∧
      (v.2 = u.2 ∨ v.2 = ((1 : ZMod 5), (0 : ZMod 5)) + u.2 ∨ v.2 = ((0 : ZMod 5), (1 : ZMod 5)) + u.2)) ∨
    (v.1 = false ∧ u.1 = true ∧
      (u.2 = v.2 ∨ u.2 = ((1 : ZMod 5), (0 : ZMod 5)) + v.2 ∨ u.2 = ((0 : ZMod 5), (1 : ZMod 5)) + v.2)) := by
  decide

private lemma rawP5_away_dec : ∀ (e : Fin 3) (i : Fin 9), 0 < i.val → i.val < 8 →
    rawP5 e i ≠ (false, ((0 : ZMod 5), (0 : ZMod 5))) ∧
    rawP5 e i ≠ (false, ((2 : ZMod 5), (4 : ZMod 5))) := by decide

private lemma rawP5_sep_dec : ∀ (e d : Fin 3) (i j : Fin 9),
    0 < i.val → i.val < 8 → 0 < j.val → j.val < 8 →
    rawP5 e i = rawP5 d j → e = d ∧ i = j := by decide

private lemma theta_p5 :
    ∃ (l : ℕ) (U : Bool → Bool × Multiplicative (ZMod 5 × ZMod 5))
      (W : Fin 3 → ℕ → Bool × Multiplicative (ZMod 5 × ZMod 5)),
      1 ≤ l ∧ l ≤ 4 ∧ Function.Injective U ∧
      (∀ e, W e 0 = U false) ∧ (∀ e, W e (2 ^ l) = U true) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × Multiplicative (ZMod 5 × ZMod 5) =>
          u.1 = false ∧ v.1 = true ∧
            (v.2 = u.2 ∨
             v.2 = Multiplicative.ofAdd ((1 : ZMod 5), (0 : ZMod 5)) * u.2 ∨
             v.2 = Multiplicative.ofAdd ((0 : ZMod 5), (1 : ZMod 5)) * u.2))).Adj
          (W e i) (W e (i + 1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j) := by
  let enc : Bool × ZMod 5 × ZMod 5 → Bool × Multiplicative (ZMod 5 × ZMod 5) :=
    fun p => (p.1, Multiplicative.ofAdd p.2)
  have henc : Function.Injective enc := fun a b h => by
    cases a; cases b; simp [enc] at h; exact Prod.ext h.1 h.2
  let U : Bool → Bool × Multiplicative (ZMod 5 × ZMod 5) :=
    fun c => enc (if c then (false, ((2 : ZMod 5), (4 : ZMod 5))) else (false, ((0 : ZMod 5), (0 : ZMod 5))))
  let W : Fin 3 → ℕ → Bool × Multiplicative (ZMod 5 × ZMod 5) :=
    fun e i => enc (if h : i < 9 then rawP5 e ⟨i, h⟩ else (false, (0, 0)))
  refine ⟨3, U, W, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h; cases a <;> cases b <;> simp [U, enc] at h ⊢
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  · intro e; fin_cases e <;> rfl
  · intro e; fin_cases e <;> rfl
  · intro e i hi
    have hi8 : i < 8 := hi
    have hd := rawP5_step_dec e ⟨i, hi8⟩
    simp only [W, show i < 9 by omega, show i + 1 < 9 by omega, dite_true, enc, fromRel_adj]
    refine ⟨?_, ?_⟩
    · intro heq
      have h1 : (rawP5 e ⟨i, by omega⟩).1 = (rawP5 e ⟨i + 1, by omega⟩).1 := congrArg Prod.fst heq
      rcases hd with ⟨h0, h2, _⟩ | ⟨h0, h2, _⟩
      · rw [h0, h2] at h1; exact Bool.noConfusion h1
      · rw [h0, h2] at h1; exact Bool.noConfusion h1
    · rcases hd with ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩
      · left; refine ⟨h0, h2, ?_⟩
        rcases h3 with h3 | h3 | h3
        · left; exact congrArg Multiplicative.ofAdd h3
        · right; left; exact (congrArg Multiplicative.ofAdd h3).trans (ofAdd_add _ _)
        · right; right; exact (congrArg Multiplicative.ofAdd h3).trans (ofAdd_add _ _)
      · right; refine ⟨h0, h2, ?_⟩
        rcases h3 with h3 | h3 | h3
        · left; exact congrArg Multiplicative.ofAdd h3
        · right; left; exact (congrArg Multiplicative.ofAdd h3).trans (ofAdd_add _ _)
        · right; right; exact (congrArg Multiplicative.ofAdd h3).trans (ofAdd_add _ _)
  · intro e i h0 hi c heq
    have hraw := henc (by simpa [W, U, show i < 9 by omega] using heq)
    have ha := rawP5_away_dec e ⟨i, by omega⟩ h0 hi
    cases c
    · exact ha.1 hraw
    · exact ha.2 hraw
  · intro e i h0 hi d j hj0 hj heq
    have hraw := henc (by simpa [W, show i < 9 by omega, show j < 9 by omega] using heq)
    obtain ⟨hed, hij⟩ := rawP5_sep_dec e d ⟨i, by omega⟩ ⟨j, by omega⟩ h0 hi hj0 hj hraw
    exact ⟨hed, congrArg Fin.val hij⟩

private def rawZ : Fin 3 → Fin 17 → Bool × ℤ × ℤ
  | 0 => ![(false, (0, 0)), (true, (0, 0)), (false, (0, -1)), (true, (1, -1)), (false, (1, -1)),
           (true, (2, -1)), (false, (2, -1)), (true, (3, -1)), (false, (3, -1)), (true, (4, -1)),
           (false, (4, -1)), (true, (4, 0)), (false, (4, 0)), (true, (4, 1)), (false, (4, 1)),
           (true, (4, 2)), (false, (3, 2))]
  | 1 => ![(false, (0, 0)), (true, (1, 0)), (false, (1, 0)), (true, (1, 1)), (false, (1, 1)),
           (true, (1, 2)), (false, (1, 2)), (true, (2, 2)), (false, (2, 1)), (true, (2, 1)),
           (false, (2, 0)), (true, (3, 0)), (false, (3, 0)), (true, (3, 1)), (false, (3, 1)),
           (true, (3, 2)), (false, (3, 2))]
  | 2 => ![(false, (0, 0)), (true, (0, 1)), (false, (0, 1)), (true, (0, 2)), (false, (0, 2)),
           (true, (0, 3)), (false, (0, 3)), (true, (0, 4)), (false, (0, 4)), (true, (1, 4)),
           (false, (1, 4)), (true, (2, 4)), (false, (2, 4)), (true, (3, 4)), (false, (3, 3)),
           (true, (3, 3)), (false, (3, 2))]

private lemma rawZ_box : ∀ (e : Fin 3) (i : Fin 17),
    -1 ≤ (rawZ e i).2.1 ∧ (rawZ e i).2.1 ≤ 4 ∧
    -1 ≤ (rawZ e i).2.2 ∧ (rawZ e i).2.2 ≤ 4 := by decide

private lemma rawZ_step_dec : ∀ (e : Fin 3) (i : Fin 16),
    let u := rawZ e ⟨i.val, by omega⟩
    let v := rawZ e ⟨i.val + 1, by omega⟩
    (u.1 = false ∧ v.1 = true ∧
      (v.2 = u.2 ∨ v.2 = (1, 0) + u.2 ∨ v.2 = (0, 1) + u.2)) ∨
    (v.1 = false ∧ u.1 = true ∧
      (u.2 = v.2 ∨ u.2 = (1, 0) + v.2 ∨ u.2 = (0, 1) + v.2)) := by decide

private lemma rawZ_away_dec : ∀ (e : Fin 3) (i : Fin 17), 0 < i.val → i.val < 16 →
    rawZ e i ≠ (false, (0, 0)) ∧ rawZ e i ≠ (false, (3, 2)) := by decide

private lemma rawZ_sep_dec : ∀ (e d : Fin 3) (i j : Fin 17),
    0 < i.val → i.val < 16 → 0 < j.val → j.val < 16 →
    rawZ e i = rawZ d j → e = d ∧ i = j := by decide

private lemma int_cast_zmod_eq {p : ℕ} (hp : 7 ≤ p) {a b : ℤ}
    (ha : -1 ≤ a ∧ a ≤ 4) (hb : -1 ≤ b ∧ b ≤ 4) (h : (a : ZMod p) = (b : ZMod p)) :
    a = b := by
  have hdvd : (p : ℤ) ∣ (a - b) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [sub_eq_zero] using h
  obtain ⟨k, hk⟩ := hdvd
  have hpZ : (7 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  omega

private lemma theta_ge7 {p : ℕ} (hp : 7 ≤ p) :
    ∃ (l : ℕ) (U : Bool → Bool × Multiplicative (ZMod p × ZMod p))
      (W : Fin 3 → ℕ → Bool × Multiplicative (ZMod p × ZMod p)),
      1 ≤ l ∧ l ≤ 4 ∧ Function.Injective U ∧
      (∀ e, W e 0 = U false) ∧ (∀ e, W e (2 ^ l) = U true) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × Multiplicative (ZMod p × ZMod p) =>
          u.1 = false ∧ v.1 = true ∧
            (v.2 = u.2 ∨
             v.2 = Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p)) * u.2 ∨
             v.2 = Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p)) * u.2))).Adj
          (W e i) (W e (i + 1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j) := by
  let proj : Bool × ℤ × ℤ → Bool × Multiplicative (ZMod p × ZMod p) :=
    fun q => (q.1, Multiplicative.ofAdd ((q.2.1 : ZMod p), (q.2.2 : ZMod p)))
  have hproj_inj : ∀ (q1 q2 : Bool × ℤ × ℤ),
      (-1 ≤ q1.2.1 ∧ q1.2.1 ≤ 4) → (-1 ≤ q1.2.2 ∧ q1.2.2 ≤ 4) →
      (-1 ≤ q2.2.1 ∧ q2.2.1 ≤ 4) → (-1 ≤ q2.2.2 ∧ q2.2.2 ≤ 4) →
      proj q1 = proj q2 → q1 = q2 := by
    rintro ⟨b1, x1, y1⟩ ⟨b2, x2, y2⟩ hx1 hy1 hx2 hy2 h
    simp only [proj, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 (Prod.ext (int_cast_zmod_eq hp hx1 hx2 h.2.1)
      (int_cast_zmod_eq hp hy1 hy2 h.2.2))
  let U : Bool → Bool × Multiplicative (ZMod p × ZMod p) :=
    fun c => proj (if c then (false, (3, 2)) else (false, (0, 0)))
  let W : Fin 3 → ℕ → Bool × Multiplicative (ZMod p × ZMod p) :=
    fun e i => proj (if h : i < 17 then rawZ e ⟨i, h⟩ else (false, (0, 0)))
  refine ⟨4, U, W, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    cases a <;> cases b
    · rfl
    · exfalso
      have := hproj_inj (false, (0, 0)) (false, (3, 2))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h
      simp at this
    · exfalso
      have := hproj_inj (false, (3, 2)) (false, (0, 0))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h
      simp at this
    · rfl
  · intro e; fin_cases e <;> rfl
  · intro e; fin_cases e <;> rfl
  · intro e i hi
    have hi16 : i < 16 := hi
    have hi17 : i < 17 := by omega
    have hi17' : i + 1 < 17 := by omega
    have hW1 : W e i = proj (rawZ e ⟨i, hi17⟩) := by dsimp only [W]; rw [dif_pos hi17]
    have hW2 : W e (i + 1) = proj (rawZ e ⟨i + 1, hi17'⟩) := by dsimp only [W]; rw [dif_pos hi17']
    rw [hW1, hW2, fromRel_adj]
    have hd := rawZ_step_dec e ⟨i, hi16⟩
    have hcast : ∀ (x y : ℤ × ℤ),
        (y = x ∨ y = (1, 0) + x ∨ y = (0, 1) + x) →
        Multiplicative.ofAdd ((y.1 : ZMod p), (y.2 : ZMod p)) =
          Multiplicative.ofAdd ((x.1 : ZMod p), (x.2 : ZMod p)) ∨
        Multiplicative.ofAdd ((y.1 : ZMod p), (y.2 : ZMod p)) =
          Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p)) *
            Multiplicative.ofAdd ((x.1 : ZMod p), (x.2 : ZMod p)) ∨
        Multiplicative.ofAdd ((y.1 : ZMod p), (y.2 : ZMod p)) =
          Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p)) *
            Multiplicative.ofAdd ((x.1 : ZMod p), (x.2 : ZMod p)) := by
      rintro ⟨x1, x2⟩ ⟨y1, y2⟩ (h | h | h)
      · left; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      · right; left; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        rw [← ofAdd_add]; congr 1
        exact Prod.ext (by simp) (by simp)
      · right; right; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        rw [← ofAdd_add]; congr 1
        exact Prod.ext (by simp) (by simp)
    refine ⟨?_, ?_⟩
    · intro heq
      have h1 : (proj (rawZ e ⟨i, hi17⟩)).1 = (proj (rawZ e ⟨i + 1, hi17'⟩)).1 := congrArg Prod.fst heq
      dsimp only [proj] at h1
      rcases hd with ⟨h0, h2, _⟩ | ⟨h0, h2, _⟩
      · rw [h0, h2] at h1; exact Bool.noConfusion h1
      · rw [h0, h2] at h1; exact Bool.noConfusion h1
    · rcases hd with ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩
      · exact Or.inl ⟨h0, h2, hcast _ _ h3⟩
      · exact Or.inr ⟨h0, h2, hcast _ _ h3⟩
  · intro e i h0 hi c heq
    have hi17 : i < 17 := by omega
    have hb := rawZ_box e ⟨i, hi17⟩
    have ha := rawZ_away_dec e ⟨i, hi17⟩ h0 hi
    simp only [W, hi17, dite_true, U] at heq
    cases c
    · exact ha.1 (hproj_inj _ _ ⟨hb.1, hb.2.1⟩ ⟨hb.2.2.1, hb.2.2.2⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ heq)
    · exact ha.2 (hproj_inj _ _ ⟨hb.1, hb.2.1⟩ ⟨hb.2.2.1, hb.2.2.2⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ heq)
  · intro e i h0 hi d j hj0 hj heq
    have hi17 : i < 17 := by omega
    have hj17 : j < 17 := by omega
    have hbi := rawZ_box e ⟨i, hi17⟩
    have hbj := rawZ_box d ⟨j, hj17⟩
    have hWe : W e i = proj (rawZ e ⟨i, hi17⟩) := by dsimp only [W]; rw [dif_pos hi17]
    have hWd : W d j = proj (rawZ d ⟨j, hj17⟩) := by dsimp only [W]; rw [dif_pos hj17]
    have heq' : proj (rawZ e ⟨i, hi17⟩) = proj (rawZ d ⟨j, hj17⟩) := by
      rwa [hWe, hWd] at heq
    have hraw := hproj_inj (rawZ e ⟨i, hi17⟩) (rawZ d ⟨j, hj17⟩)
      ⟨hbi.1, hbi.2.1⟩ ⟨hbi.2.2.1, hbi.2.2.2⟩
      ⟨hbj.1, hbj.2.1⟩ ⟨hbj.2.2.1, hbj.2.2.2⟩ heq'
    obtain ⟨hed, hij⟩ := rawZ_sep_dec e d ⟨i, hi17⟩ ⟨j, hj17⟩ h0 hi hj0 hj hraw
    exact ⟨hed, congrArg Fin.val hij⟩

private lemma theta_for_odd_prime (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ∃ (A : Type) (_ : Group A) (_ : Fintype A)
      (g : Multiplicative (ZMod p × ZMod p) →* A)
      (l : ℕ) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective g ∧ 1 ≤ l ∧ l ≤ 4 ∧ 1 < Nat.card A ∧ Function.Injective U ∧
      (∀ e, W e 0 = U false) ∧ (∀ e, W e (2 ^ l) = U true) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          u.1 = false ∧ v.1 = true ∧
            (v.2 = u.2 ∨
             v.2 = g (Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))) * u.2 ∨
             v.2 = g (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))) * u.2))).Adj
          (W e i) (W e (i + 1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j) := by
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hodd with ⟨k, rfl⟩
    omega
  by_cases h3 : p = 3
  · subst h3; exact theta_p3
  by_cases h5 : p = 5
  · subst h5
    obtain ⟨l, U, W, hl, hl4, hU, h0, h1, hedge, haway, hsep⟩ := theta_p5
    exact ⟨Multiplicative (ZMod 5 × ZMod 5), inferInstance, inferInstance, MonoidHom.id _,
      l, U, W, Function.surjective_id, hl, hl4, by simp [Nat.card_eq_fintype_card],
      hU, h0, h1, hedge, haway, hsep⟩
  have hp7 : 7 ≤ p := by
    rcases hodd with ⟨k, rfl⟩
    omega
  obtain ⟨l, U, W, hl, hl4, hU, h0, h1, hedge, haway, hsep⟩ := theta_ge7 hp7
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hcardA : 1 < Nat.card (Multiplicative (ZMod p × ZMod p)) := by
    simp [Nat.card_eq_fintype_card, ZMod.card]
    nlinarith
  exact ⟨Multiplicative (ZMod p × ZMod p), inferInstance, inferInstance, MonoidHom.id _,
    l, U, W, Function.surjective_id, hl, hl4, hcardA, hU, h0, h1, hedge, haway, hsep⟩



/- ### Cyclic quotient of order 3 with distinct marks -/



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

lemma abelian_of_cyclic_center_quotient {Q : Type} [Group Q]
    (hcyc : IsCyclic (Q ⧸ Subgroup.center Q)) : ∀ x y : Q, Commute x y := by
  obtain ⟨g0, hg0⟩ := hcyc
  rcases QuotientGroup.mk'_surjective (Subgroup.center Q) g0 with ⟨g, rfl⟩
  have hrep : ∀ x : Q, ∃ (k : ℤ) (z : Q), z ∈ Subgroup.center Q ∧ x = g ^ k * z := by
    intro x
    rcases hg0 (QuotientGroup.mk' (Subgroup.center Q) x) with ⟨k, hk⟩
    have hmem : (g ^ k)⁻¹ * x ∈ Subgroup.center Q := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' (Subgroup.center Q) ((g ^ k)⁻¹ * x) = 1
      dsimp only at hk; rw [map_mul, map_inv, map_zpow, hk, inv_mul_cancel]
    exact ⟨k, (g ^ k)⁻¹ * x, hmem, by group⟩
  intro x y
  rcases hrep x with ⟨kx, zx, hzx, rfl⟩
  rcases hrep y with ⟨ky, zy, hzy, rfl⟩
  have hzx' : ∀ u, zx * u = u * zx := fun u => (Subgroup.mem_center_iff.mp hzx u).symm
  have hzy' : ∀ u, zy * u = u * zy := fun u => (Subgroup.mem_center_iff.mp hzy u).symm
  change (g ^ kx * zx) * (g ^ ky * zy) = (g ^ ky * zy) * (g ^ kx * zx)
  calc (g ^ kx * zx) * (g ^ ky * zy)
      = g ^ kx * (zx * g ^ ky) * zy := by group
    _ = g ^ kx * (g ^ ky * zx) * zy := by rw [hzx']
    _ = (g ^ kx * g ^ ky) * (zx * zy) := by group
    _ = (g ^ ky * g ^ kx) * (zy * zx) := by rw [← zpow_add, add_comm kx ky, zpow_add, hzx' zy]
    _ = g ^ ky * (g ^ kx * zy) * zx := by group
    _ = g ^ ky * (zy * g ^ kx) * zx := by rw [hzy']
    _ = (g ^ ky * zy) * (g ^ kx * zx) := by group

lemma commutator_le_of_comm_gens {Q : Type} [Group Q] {a b : Q}
    (hgen : Subgroup.closure ({a, b} : Set Q) = ⊤)
    (M : Subgroup Q) [M.Normal]
    (hcab : a * b * a⁻¹ * b⁻¹ ∈ M) : commutator Q ≤ M := by
  have hcomm_ab : Commute (QuotientGroup.mk' M a) (QuotientGroup.mk' M b) := by
    have h1 : QuotientGroup.mk' M (a * b * a⁻¹ * b⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hcab
    simp only [map_mul, map_inv] at h1
    change QuotientGroup.mk' M a * QuotientGroup.mk' M b =
      QuotientGroup.mk' M b * QuotientGroup.mk' M a
    calc QuotientGroup.mk' M a * QuotientGroup.mk' M b
        = (QuotientGroup.mk' M a * QuotientGroup.mk' M b *
            (QuotientGroup.mk' M a)⁻¹ * (QuotientGroup.mk' M b)⁻¹) *
            (QuotientGroup.mk' M b * QuotientGroup.mk' M a) := by group
      _ = 1 * (QuotientGroup.mk' M b * QuotientGroup.mk' M a) := by rw [h1]
      _ = QuotientGroup.mk' M b * QuotientGroup.mk' M a := one_mul _
  have hQ_ab : ∀ x y : Q ⧸ M, Commute x y := by
    have hgenQ : Subgroup.closure ({QuotientGroup.mk' M a, QuotientGroup.mk' M b} : Set (Q ⧸ M)) = ⊤ := by
      rw [eq_top_iff]; intro x _
      rcases QuotientGroup.mk'_surjective M x with ⟨q, rfl⟩
      have hsub : Subgroup.closure ({a, b} : Set Q) ≤
          (Subgroup.closure ({QuotientGroup.mk' M a, QuotientGroup.mk' M b} : Set (Q ⧸ M))).comap (QuotientGroup.mk' M) := by
        rw [Subgroup.closure_le]
        intro z hz; rcases hz with hz | hz
        · rw [hz]; exact Subgroup.subset_closure (Or.inl rfl)
        · rw [hz]; exact Subgroup.subset_closure (Or.inr rfl)
      rw [hgen] at hsub
      exact hsub (Subgroup.mem_top q)
    intro x y
    have hx : x ∈ Subgroup.closure ({QuotientGroup.mk' M a, QuotientGroup.mk' M b} : Set (Q ⧸ M)) := by
      rw [hgenQ]; trivial
    have hy : y ∈ Subgroup.closure ({QuotientGroup.mk' M a, QuotientGroup.mk' M b} : Set (Q ⧸ M)) := by
      rw [hgenQ]; trivial
    have hcomm_left : ∀ u, Commute u (QuotientGroup.mk' M a) → Commute u (QuotientGroup.mk' M b) →
        ∀ v ∈ Subgroup.closure ({QuotientGroup.mk' M a, QuotientGroup.mk' M b} : Set (Q ⧸ M)), Commute u v := by
      intro u hua hub v hv
      have hsub : Subgroup.closure ({QuotientGroup.mk' M a, QuotientGroup.mk' M b} : Set (Q ⧸ M)) ≤
          Subgroup.centralizer {u} := by
        rw [Subgroup.closure_le]
        intro z hz; rcases hz with hz | hz
        · rw [hz]; intro w hw; rw [Set.mem_singleton_iff.mp hw]; exact hua
        · rw [hz]; intro w hw; rw [Set.mem_singleton_iff.mp hw]; exact hub
      exact (hsub hv u (Set.mem_singleton u))
    have hxa : Commute (QuotientGroup.mk' M a) x :=
      hcomm_left _ (Commute.refl _) hcomm_ab x hx
    have hxb : Commute (QuotientGroup.mk' M b) x :=
      hcomm_left _ hcomm_ab.symm (Commute.refl _) x hx
    exact hcomm_left x hxa.symm hxb.symm y hy
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨x, y, rfl⟩
  change x * y * x⁻¹ * y⁻¹ ∈ M
  rw [← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' M (x * y * x⁻¹ * y⁻¹) = 1
  simp only [map_mul, map_inv]
  have hxy : QuotientGroup.mk' M x * QuotientGroup.mk' M y =
      QuotientGroup.mk' M y * QuotientGroup.mk' M x := hQ_ab _ _
  calc QuotientGroup.mk' M x * QuotientGroup.mk' M y *
        (QuotientGroup.mk' M x)⁻¹ * (QuotientGroup.mk' M y)⁻¹
      = (QuotientGroup.mk' M y * QuotientGroup.mk' M x) *
        (QuotientGroup.mk' M x)⁻¹ * (QuotientGroup.mk' M y)⁻¹ := by rw [hxy]
    _ = 1 := by group

lemma center_eq_bot_of_minimal {Q : Type} [Group Q] [Fintype Q] {a b : Q}
    (hgen : Subgroup.closure ({a, b} : Set Q) = ⊤)
    (hnc : ¬ Commute a b)
    {N : Subgroup Q} [N.Normal]
    (hN_eq : N = commutator Q)
    (hcyc : IsCyclic (Q ⧸ N))
    (hmin : ∀ M : Subgroup Q, M.Normal → M ≠ ⊥ → a * b * a⁻¹ * b⁻¹ ∈ M) :
    Subgroup.center Q = ⊥ := by
  by_contra hZ_ne
  have hcZ : a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center Q := hmin (Subgroup.center Q) inferInstance hZ_ne
  have hNZ : N ≤ Subgroup.center Q := by
    rw [hN_eq]
    exact commutator_le_of_comm_gens hgen (Subgroup.center Q) hcZ
  have hcycZ : IsCyclic (Q ⧸ Subgroup.center Q) := by
    obtain ⟨g0, hg0⟩ := hcyc
    rcases QuotientGroup.mk'_surjective N g0 with ⟨g, rfl⟩
    refine ⟨QuotientGroup.mk' (Subgroup.center Q) g, fun x => ?_⟩
    rcases QuotientGroup.mk'_surjective (Subgroup.center Q) x with ⟨q, rfl⟩
    rcases hg0 (QuotientGroup.mk' N q) with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmem : (g ^ k)⁻¹ * q ∈ N := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' N ((g ^ k)⁻¹ * q) = 1
      dsimp only at hk; rw [map_mul, map_inv, map_zpow, hk, inv_mul_cancel]
    have hmemZ : (g ^ k)⁻¹ * q ∈ Subgroup.center Q := hNZ hmem
    have h1 : QuotientGroup.mk' (Subgroup.center Q) ((g ^ k)⁻¹ * q) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hmemZ
    rw [map_mul, map_inv, map_zpow] at h1
    calc (QuotientGroup.mk' (Subgroup.center Q) g) ^ k
        = (QuotientGroup.mk' (Subgroup.center Q) g) ^ k * 1 := (mul_one _).symm
      _ = (QuotientGroup.mk' (Subgroup.center Q) g) ^ k *
          (((QuotientGroup.mk' (Subgroup.center Q) g) ^ k)⁻¹ *
            QuotientGroup.mk' (Subgroup.center Q) q) := by rw [← h1]
      _ = QuotientGroup.mk' (Subgroup.center Q) q := by group
  exact hnc (abelian_of_cyclic_center_quotient hcycZ a b)

lemma structure_of_minimal_cyclic {Q : Type} [Group Q] [Fintype Q] {a b : Q} {d : ℕ}
    (hd_prime : Nat.Prime d)
    (hgen : Subgroup.closure ({a, b} : Set Q) = ⊤)
    (hodd : Odd (Nat.card Q))
    (hnc : ¬ Commute a b)
    {N : Subgroup Q} [N.Normal]
    (hN_ne : N ≠ ⊥)
    (hN_comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v)
    (hN_eq : N = commutator Q)
    (hcyc : IsCyclic (Q ⧸ N))
    (hd : Nat.card (Q ⧸ N) = d)
    (haN : a ∉ N)
    (hmin : ∀ M : Subgroup Q, M.Normal → M ≠ ⊥ → a * b * a⁻¹ * b⁻¹ ∈ M) :
    (∃ p : ℕ, p.Prime ∧ Odd p ∧ p ≠ d ∧ ∀ x ∈ N, x ^ p = 1) ∧
    a ^ d = 1 ∧
    (∀ x ∈ N, (List.range d).foldl (fun acc i => acc * (a ^ i * x * (a ^ i)⁻¹)) 1 = 1) := by
  classical
  have hZbot : Subgroup.center Q = ⊥ := center_eq_bot_of_minimal hgen hnc hN_eq hcyc hmin
  -- Helper: any y ∈ N fixed by conjugation by a lies in center Q = ⊥, hence y = 1!
  have hQ_eq_aN : ∀ q : Q, ∃ (k : ℤ) (n : Q), n ∈ N ∧ q = a ^ k * n := by
    have ha_ord : orderOf (QuotientGroup.mk' N a) = d := by
      have hdvd : orderOf (QuotientGroup.mk' N a) ∣ d := by
        rw [← hd]; exact orderOf_dvd_natCard _
      rcases (Nat.dvd_prime hd_prime).mp hdvd with h1 | hd'
      · exfalso; exact haN ((QuotientGroup.eq_one_iff a).mp (orderOf_eq_one_iff.mp h1))
      · exact hd'
    have hgen_q : ∀ x : Q ⧸ N, x ∈ Subgroup.zpowers (QuotientGroup.mk' N a) := by
      have hcard : Nat.card (Subgroup.zpowers (QuotientGroup.mk' N a)) = Nat.card (Q ⧸ N) := by
        rw [Nat.card_zpowers, ha_ord, hd]
      have htop : Subgroup.zpowers (QuotientGroup.mk' N a) = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by simpa [Nat.card_eq_fintype_card] using hcard)
      intro x; rw [htop]; trivial
    intro q
    rcases hgen_q (QuotientGroup.mk' N q) with ⟨k, hk⟩
    have hmem : (a ^ k)⁻¹ * q ∈ N := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' N ((a ^ k)⁻¹ * q) = 1
      dsimp only at hk; rw [map_mul, map_inv, map_zpow, hk, inv_mul_cancel]
    exact ⟨k, (a ^ k)⁻¹ * q, hmem, by group⟩
  have hfixed_eq_one : ∀ y ∈ N, a * y * a⁻¹ = y → y = 1 := by
    intro y hy hfix
    have hya : Commute a y := by
      change a * y = y * a
      calc a * y = (a * y * a⁻¹) * a := by group
        _ = y * a := by rw [hfix]
    have hyZ : y ∈ Subgroup.center Q := by
      rw [Subgroup.mem_center_iff]
      intro q
      rcases hQ_eq_aN q with ⟨k, n, hn, rfl⟩
      have hyak : Commute (a ^ k) y := hya.zpow_left k
      have hyn : Commute n y := hN_comm n hn y hy
      exact (hyak.mul_left hyn).eq
    rw [hZbot] at hyZ
    exact Subgroup.mem_bot.mp hyZ
  -- 1. a ^ d = 1
  have had_mem : a ^ d ∈ N := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' N (a ^ d) = 1
    rw [map_pow, ← hd, Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have had : a ^ d = 1 := hfixed_eq_one (a ^ d) had_mem (by group)
  -- 2. Product of conjugates of x ∈ N by a^0 .. a^{d-1} is 1
  have hprod_one : ∀ x ∈ N, (List.range d).foldl (fun acc i => acc * (a ^ i * x * (a ^ i)⁻¹)) 1 = 1 := by
    intro x hx
    -- Helper: foldl of elements in N stays in N and conjugation distributes
    have hfold_mem : ∀ (L : List ℕ) (acc : Q), acc ∈ N →
        L.foldl (fun acc i => acc * (a ^ i * x * (a ^ i)⁻¹)) acc ∈ N := by
      intro L
      induction L with
      | nil => intro acc hacc; exact hacc
      | cons j js ih =>
        intro acc hacc
        exact ih _ (N.mul_mem hacc (Subgroup.Normal.conj_mem inferInstance x hx (a ^ j)))
    have hfold_conj : ∀ (L : List ℕ) (acc : Q),
        a * L.foldl (fun acc i => acc * (a ^ i * x * (a ^ i)⁻¹)) acc * a⁻¹ =
        L.foldl (fun acc i => acc * (a ^ (i + 1) * x * (a ^ (i + 1))⁻¹)) (a * acc * a⁻¹) := by
      intro L
      induction L with
      | nil => intro acc; rfl
      | cons j js ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih]
        congr 1
        have hstep : a * (a ^ j * x * (a ^ j)⁻¹) * a⁻¹ = a ^ (j + 1) * x * (a ^ (j + 1))⁻¹ := by
          rw [pow_succ', mul_inv_rev]; group
        calc a * (acc * (a ^ j * x * (a ^ j)⁻¹)) * a⁻¹
            = (a * acc * a⁻¹) * (a * (a ^ j * x * (a ^ j)⁻¹) * a⁻¹) := by group
          _ = (a * acc * a⁻¹) * (a ^ (j + 1) * x * (a ^ (j + 1))⁻¹) := by rw [hstep]
    have hfold_shift : ∀ (n : ℕ) (acc : Q),
        (List.range n).foldl (fun acc i => acc * (a ^ (i + 1) * x * (a ^ (i + 1))⁻¹)) acc =
        (List.range n).foldl (fun acc i => acc * (a ^ i * (a * x * a⁻¹) * (a ^ i)⁻¹)) acc := by
      intro n acc
      congr 1; funext u i
      rw [pow_succ, mul_inv_rev]; group
    have hfold_init : ∀ (L : List ℕ) (u v : Q),
        L.foldl (fun acc i => acc * (a ^ i * x * (a ^ i)⁻¹)) (u * v) =
        u * L.foldl (fun acc i => acc * (a ^ i * x * (a ^ i)⁻¹)) v := by
      intro L
      induction L with
      | nil => intro u v; rfl
      | cons j js ih =>
        intro u v
        simp only [List.foldl_cons]
        rw [mul_assoc]
        exact ih u _
    let y := (List.range d).foldl (fun acc i => acc * (a ^ i * x * (a ^ i)⁻¹)) 1
    have hyN : y ∈ N := hfold_mem (List.range d) 1 N.one_mem
    have hy_fix : a * y * a⁻¹ = y := by
      dsimp only [y]
      rw [hfold_conj]
      simp only [mul_one, mul_inv_cancel]
      have hdpos : 0 < d := hd_prime.pos
      have hsplit : List.range d = List.range (d - 1) ++ [d - 1] := by
        have := List.range_succ (n := d - 1)
        rwa [Nat.succ_eq_add_one, Nat.sub_add_cancel hdpos] at this
      have hsplit0 : List.range d = 0 :: (List.range (d - 1)).map (· + 1) := by
        have := List.range_succ_eq_map (n := d - 1)
        simpa [Nat.sub_add_cancel hdpos] using this
      have hL : (List.range d).foldl (fun acc i => acc * (a ^ (i + 1) * x * (a ^ (i + 1))⁻¹)) 1 =
          ((List.range (d - 1)).map (· + 1)).foldl (fun acc i => acc * (a ^ i * x * (a ^ i)⁻¹)) 1 * x := by
        rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hlast : a ^ (d - 1 + 1) * x * (a ^ (d - 1 + 1))⁻¹ = x := by
          rw [Nat.sub_add_cancel hdpos, had]; group
        rw [hlast, List.foldl_map]
      have hR : (List.range d).foldl (fun acc i => acc * (a ^ i * x * (a ^ i)⁻¹)) 1 =
          x * ((List.range (d - 1)).map (· + 1)).foldl (fun acc i => acc * (a ^ i * x * (a ^ i)⁻¹)) 1 := by
        rw [hsplit0, List.foldl_cons]
        simp only [pow_zero, one_mul, inv_one, mul_one]
        simpa [mul_one] using hfold_init ((List.range (d - 1)).map (· + 1)) x 1
      rw [hL, hR]
      have hmid_mem : ((List.range (d - 1)).map (· + 1)).foldl (fun acc i => acc * (a ^ i * x * (a ^ i)⁻¹)) 1 ∈ N :=
        hfold_mem _ 1 N.one_mem
      exact (hN_comm _ hmid_mem x hx).eq
    exact hfixed_eq_one y hyN hy_fix
  -- 3. N has prime exponent p, p odd, p ≠ d
  have hN_gt1 : 1 < Nat.card N := by
    by_contra hle
    have hpos : 0 < Nat.card N := Nat.card_pos
    have h1 : Nat.card N = 1 := by omega
    apply hN_ne
    rw [eq_bot_iff]
    intro x hx
    have hsub : Subsingleton N := Finite.card_le_one_iff_subsingleton.mp (by omega)
    have : (⟨x, hx⟩ : N) = 1 := Subsingleton.elim _ _
    exact congrArg Subtype.val this
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card N ≠ 1)
  have hp_odd : Odd p := hodd.of_dvd_nat (dvd_trans hp_dvd (Subgroup.card_subgroup_dvd_card N))
  have hexp : ∀ x ∈ N, x ^ p = 1 := by
    -- Build the normal subgroup N^p = {x ^ p | x ∈ N}
    let Np : Subgroup Q :=
      { carrier := {y | ∃ x ∈ N, x ^ p = y}
        one_mem' := ⟨1, N.one_mem, one_pow p⟩
        mul_mem' := by
          rintro _ _ ⟨x1, hx1, rfl⟩ ⟨x2, hx2, rfl⟩
          exact ⟨x1 * x2, N.mul_mem hx1 hx2, (hN_comm x1 hx1 x2 hx2).mul_pow p⟩
        inv_mem' := by
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨x⁻¹, N.inv_mem hx, by rw [inv_pow]⟩ }
    have hNp_norm : Np.Normal := by
      constructor
      rintro _ ⟨x, hx, rfl⟩ g
      exact ⟨g * x * g⁻¹, Subgroup.Normal.conj_mem inferInstance x hx g, by rw [conj_pow]⟩
    have hNp_le : Np ≤ N := by
      rintro _ ⟨x, hx, rfl⟩; exact N.pow_mem hx p
    by_cases hNp_bot : Np = ⊥
    · intro x hx
      have hmem : x ^ p ∈ Np := ⟨x, hx, rfl⟩
      rw [hNp_bot] at hmem
      exact Subgroup.mem_bot.mp hmem
    · exfalso
      have hcNp : a * b * a⁻¹ * b⁻¹ ∈ Np := hmin Np hNp_norm hNp_bot
      have hN_le_Np : N ≤ Np := by
        rw [hN_eq]; exact commutator_le_of_comm_gens hgen Np hcNp
      -- But x ↦ x ^ p on N is NOT injective (Cauchy gives x ∈ N of order p), so |Np| < |N|!
      have : Fact p.Prime := ⟨hp_prime⟩
      obtain ⟨⟨x0, hx0⟩, hx0_ord⟩ := exists_prime_orderOf_dvd_card p (by simpa [Nat.card_eq_fintype_card] using hp_dvd)
      have hx0_ne1 : (⟨x0, hx0⟩ : N) ≠ 1 := by
        intro h; rw [h, orderOf_one] at hx0_ord; exact hp_prime.ne_one hx0_ord.symm
      let φ : N → N := fun u => ⟨u.1 ^ p, N.pow_mem u.2 p⟩
      have hφ_surj : Function.Surjective φ := by
        rintro ⟨y, hy⟩
        rcases hN_le_Np hy with ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      have hφ_inj : Function.Injective φ := Finite.injective_iff_surjective.mpr hφ_surj
      have hpow0 : φ ⟨x0, hx0⟩ = φ 1 := by
        apply Subtype.ext
        change x0 ^ p = 1 ^ p
        rw [one_pow]
        have h1 : (⟨x0, hx0⟩ : N) ^ p = 1 := by rw [← hx0_ord]; exact pow_orderOf_eq_one _
        exact congrArg Subtype.val h1
      exact hx0_ne1 (hφ_inj hpow0)
  have hp_ne_d : p ≠ d := by
    intro hpd; subst hpd
    have : Fact p.Prime := ⟨hp_prime⟩
    have hN_pgroup : IsPGroup p N := by
      rw [IsPGroup.iff_card]
      -- Every element of N has order dividing p, so Nat.card N is a power of p!
      have hord : ∀ x : N, ∃ k : ℕ, orderOf x = p ^ k := by
        intro x
        have hxp : x ^ p = 1 := Subtype.ext (hexp x.1 x.2)
        have hdvd : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one hxp
        rcases (Nat.dvd_prime hp_prime).mp hdvd with h1 | hp'
        · exact ⟨0, by simpa using h1⟩
        · exact ⟨1, by simpa using hp'⟩
      have hpg : IsPGroup p N := fun x => by
        rcases hord x with ⟨k, hk⟩
        exact ⟨k, by rw [← hk]; exact pow_orderOf_eq_one x⟩
      exact (IsPGroup.iff_card.mp hpg)
    rcases (IsPGroup.iff_card.mp hN_pgroup) with ⟨s, hs⟩
    have hQ_card : Nat.card Q = p ^ (s + 1) := by
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup N
      rw [hd, hs, ← pow_succ'] at hlag
      exact hlag
    have hQ_pgroup : IsPGroup p Q := IsPGroup.iff_card.mpr ⟨s + 1, hQ_card⟩
    have : Nontrivial Q := ⟨⟨a, 1, fun h => haN (h ▸ N.one_mem)⟩⟩
    have hZ_nontriv : Nontrivial (Subgroup.center Q) := hQ_pgroup.center_nontrivial
    obtain ⟨⟨z, hz⟩, hz_ne⟩ := exists_ne (1 : Subgroup.center Q)
    rw [hZbot] at hz
    exact hz_ne (Subtype.ext (Subgroup.mem_bot.mp hz))
  exact ⟨⟨p, hp_prime, hp_odd, hp_ne_d, hexp⟩, had, hprod_one⟩

-- ============================================================================
-- PART 2: Cyclotomic ring Z[zeta_d] evaluation & norm-certificate lifting
-- ============================================================================

def addV : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addV xs ys

def subV : List ℤ → List ℤ → List ℤ
  | [], ys => ys.map (- ·)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: subV xs ys

def scaleV (c : ℤ) (v : List ℤ) : List ℤ := v.map (c * ·)

def zeroV (len : ℕ) : List ℤ := List.replicate len 0

def oneV (len : ℕ) : List ℤ :=
  match len with
  | 0 => []
  | n + 1 => 1 :: List.replicate n 0

def mulZeta1 (v : List ℤ) : List ℤ :=
  match v.getLast? with
  | none => []
  | some last => (-last) :: (v.dropLast.map (· - last))

def mulZetaK : ℕ → List ℤ → List ℤ
  | 0, v => v
  | k + 1, v => mulZetaK k (mulZeta1 v)

def mulPolyAux (v : List ℤ) : List ℤ → List ℤ → List ℤ
  | [], _ => zeroV v.length
  | c :: cs, cur => addV (scaleV c cur) (mulPolyAux v cs (mulZeta1 cur))

def mulPoly (w v : List ℤ) : List ℤ := mulPolyAux v w v

def evalPolyFrom {Q : Type} [Group Q] (a : Q) : Q → List ℤ → Q
  | _, [] => 1
  | x, c :: cs => x ^ c * evalPolyFrom a (a * x * a⁻¹) cs

lemma evalPolyFrom_mem {Q : Type} [Group Q] {a : Q} {N : Subgroup Q} [N.Normal]
    (v : List ℤ) : ∀ x ∈ N, evalPolyFrom a x v ∈ N := by
  induction v with
  | nil => intro _ _; exact N.one_mem
  | cons c cs ih =>
    intro x hx
    exact N.mul_mem (N.zpow_mem hx c) (ih _ (Subgroup.Normal.conj_mem inferInstance x hx a))

lemma evalPolyFrom_one {Q : Type} [Group Q] (a : Q) (v : List ℤ) :
    evalPolyFrom a 1 v = 1 := by
  induction v with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalPolyFrom, one_zpow, one_mul, mul_one, mul_inv_cancel]
    exact ih

lemma evalPolyFrom_conj {Q : Type} [Group Q] (a : Q) (v : List ℤ) :
    ∀ x : Q, a * evalPolyFrom a x v * a⁻¹ = evalPolyFrom a (a * x * a⁻¹) v := by
  induction v with
  | nil => intro x; simp [evalPolyFrom]
  | cons c cs ih =>
    intro x
    simp only [evalPolyFrom]
    calc a * (x ^ c * evalPolyFrom a (a * x * a⁻¹) cs) * a⁻¹
        = (a * x ^ c * a⁻¹) * (a * evalPolyFrom a (a * x * a⁻¹) cs * a⁻¹) := by group
      _ = (a * x * a⁻¹) ^ c * evalPolyFrom a (a * (a * x * a⁻¹) * a⁻¹) cs := by
          rw [conj_zpow, ih]

lemma evalPolyFrom_addV {Q : Type} [Group Q] {a : Q} {N : Subgroup Q} [N.Normal]
    (hN_comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v) :
    ∀ (u v : List ℤ) (x : Q), x ∈ N →
      evalPolyFrom a x (addV u v) = evalPolyFrom a x u * evalPolyFrom a x v := by
  intro u
  induction u with
  | nil => intro v x _; simp [addV, evalPolyFrom]
  | cons c cs ih =>
    intro v x hx
    cases v with
    | nil => simp [addV, evalPolyFrom]
    | cons d ds =>
      simp only [addV, evalPolyFrom]
      rw [ih ds (a * x * a⁻¹) (Subgroup.Normal.conj_mem inferInstance x hx a), zpow_add]
      have h1 : x ^ d ∈ N := N.zpow_mem hx d
      have h2 : evalPolyFrom a (a * x * a⁻¹) cs ∈ N :=
        evalPolyFrom_mem cs _ (Subgroup.Normal.conj_mem inferInstance x hx a)
      have hc : evalPolyFrom a (a * x * a⁻¹) cs * x ^ d = x ^ d * evalPolyFrom a (a * x * a⁻¹) cs :=
        (hN_comm _ h2 _ h1).eq
      calc x ^ c * x ^ d * (evalPolyFrom a (a * x * a⁻¹) cs * evalPolyFrom a (a * x * a⁻¹) ds)
          = x ^ c * (x ^ d * evalPolyFrom a (a * x * a⁻¹) cs) * evalPolyFrom a (a * x * a⁻¹) ds := by group
        _ = x ^ c * (evalPolyFrom a (a * x * a⁻¹) cs * x ^ d) * evalPolyFrom a (a * x * a⁻¹) ds := by rw [← hc]
        _ = x ^ c * evalPolyFrom a (a * x * a⁻¹) cs * (x ^ d * evalPolyFrom a (a * x * a⁻¹) ds) := by group

lemma evalPolyFrom_subV {Q : Type} [Group Q] {a : Q} {N : Subgroup Q} [N.Normal]
    (hN_comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v) :
    ∀ (u v : List ℤ) (x : Q), x ∈ N →
      evalPolyFrom a x (subV u v) = evalPolyFrom a x u * (evalPolyFrom a x v)⁻¹ := by
  intro u
  induction u with
  | nil =>
    intro v x hx
    simp only [subV, evalPolyFrom, one_mul]
    induction v generalizing x with
    | nil => simp [evalPolyFrom]
    | cons d ds ihv =>
      simp only [List.map_cons, evalPolyFrom, mul_inv_rev, zpow_neg]
      rw [ihv (a * x * a⁻¹) (Subgroup.Normal.conj_mem inferInstance x hx a)]
      have h1 : (x ^ d)⁻¹ ∈ N := N.inv_mem (N.zpow_mem hx d)
      have h2 : (evalPolyFrom a (a * x * a⁻¹) ds)⁻¹ ∈ N :=
        N.inv_mem (evalPolyFrom_mem ds _ (Subgroup.Normal.conj_mem inferInstance x hx a))
      exact (hN_comm _ h1 _ h2).eq
  | cons c cs ih =>
    intro v x hx
    cases v with
    | nil => simp [subV, evalPolyFrom]
    | cons d ds =>
      simp only [subV, evalPolyFrom, mul_inv_rev, zpow_sub]
      rw [ih ds (a * x * a⁻¹) (Subgroup.Normal.conj_mem inferInstance x hx a)]
      have h1 : (x ^ d)⁻¹ ∈ N := N.inv_mem (N.zpow_mem hx d)
      have h2 : evalPolyFrom a (a * x * a⁻¹) cs ∈ N :=
        evalPolyFrom_mem cs _ (Subgroup.Normal.conj_mem inferInstance x hx a)
      have h3 : (evalPolyFrom a (a * x * a⁻¹) ds)⁻¹ ∈ N :=
        N.inv_mem (evalPolyFrom_mem ds _ (Subgroup.Normal.conj_mem inferInstance x hx a))
      have h12 : (x ^ d)⁻¹ * evalPolyFrom a (a * x * a⁻¹) cs =
          evalPolyFrom a (a * x * a⁻¹) cs * (x ^ d)⁻¹ := (hN_comm _ h1 _ h2).eq
      have h13 : (x ^ d)⁻¹ * (evalPolyFrom a (a * x * a⁻¹) ds)⁻¹ =
          (evalPolyFrom a (a * x * a⁻¹) ds)⁻¹ * (x ^ d)⁻¹ := (hN_comm _ h1 _ h3).eq
      calc x ^ c * (x ^ d)⁻¹ * (evalPolyFrom a (a * x * a⁻¹) cs * (evalPolyFrom a (a * x * a⁻¹) ds)⁻¹)
          = x ^ c * ((x ^ d)⁻¹ * evalPolyFrom a (a * x * a⁻¹) cs) * (evalPolyFrom a (a * x * a⁻¹) ds)⁻¹ := by group
        _ = x ^ c * (evalPolyFrom a (a * x * a⁻¹) cs * (x ^ d)⁻¹) * (evalPolyFrom a (a * x * a⁻¹) ds)⁻¹ := by rw [h12]
        _ = x ^ c * evalPolyFrom a (a * x * a⁻¹) cs * ((x ^ d)⁻¹ * (evalPolyFrom a (a * x * a⁻¹) ds)⁻¹) := by group
        _ = x ^ c * evalPolyFrom a (a * x * a⁻¹) cs * ((evalPolyFrom a (a * x * a⁻¹) ds)⁻¹ * (x ^ d)⁻¹) := by rw [h13]

lemma evalPolyFrom_scaleV {Q : Type} [Group Q] {a : Q} {N : Subgroup Q} [N.Normal]
    (hN_comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v) (c : ℤ) :
    ∀ (v : List ℤ) (x : Q), x ∈ N →
      evalPolyFrom a x (scaleV c v) = (evalPolyFrom a x v) ^ c := by
  intro v
  induction v with
  | nil => intro x _; simp [scaleV, evalPolyFrom]
  | cons d ds ih =>
    intro x hx
    change x ^ (c * d) * evalPolyFrom a (a * x * a⁻¹) (scaleV c ds) = (x ^ d * evalPolyFrom a (a * x * a⁻¹) ds) ^ c
    rw [ih (a * x * a⁻¹) (Subgroup.Normal.conj_mem inferInstance x hx a)]
    have h1 : x ^ d ∈ N := N.zpow_mem hx d
    have h2 : evalPolyFrom a (a * x * a⁻¹) ds ∈ N :=
      evalPolyFrom_mem ds _ (Subgroup.Normal.conj_mem inferInstance x hx a)
    rw [(hN_comm _ h1 _ h2).mul_zpow, ← zpow_mul, mul_comm d c]

lemma evalPolyFrom_zeroV {Q : Type} [Group Q] (a : Q) (len : ℕ) :
    ∀ x : Q, evalPolyFrom a x (zeroV len) = 1 := by
  induction len with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    simp only [zeroV, List.replicate_succ, evalPolyFrom, zpow_zero, one_mul]
    exact ih (a * x * a⁻¹)

lemma evalPolyFrom_oneV {Q : Type} [Group Q] (a : Q) (len : ℕ) (hlen : 0 < len) (x : Q) :
    evalPolyFrom a x (oneV len) = x := by
  cases len with
  | zero => omega
  | succ n =>
    simp only [oneV, evalPolyFrom, zpow_one]
    rw [show List.replicate n (0 : ℤ) = zeroV n from rfl, evalPolyFrom_zeroV, mul_one]

lemma evalPolyFrom_const_tail_zero {Q : Type} [Group Q] (a : Q) (m : ℤ) (n : ℕ) (x : Q) :
    evalPolyFrom a x (m :: List.replicate n 0) = x ^ m := by
  simp only [evalPolyFrom]
  rw [show List.replicate n (0 : ℤ) = zeroV n from rfl, evalPolyFrom_zeroV, mul_one]

lemma evalPolyFrom_append {Q : Type} [Group Q] (a : Q) :
    ∀ (u v : List ℤ) (x : Q),
      evalPolyFrom a x (u ++ v) =
        evalPolyFrom a x u * evalPolyFrom a (a ^ u.length * x * (a ^ u.length)⁻¹) v := by
  intro u
  induction u with
  | nil => intro v x; simp [evalPolyFrom]
  | cons c cs ih =>
    intro v x
    simp only [List.cons_append, evalPolyFrom, List.length_cons]
    rw [ih v (a * x * a⁻¹)]
    have hconj : a ^ cs.length * (a * x * a⁻¹) * (a ^ cs.length)⁻¹ =
        a ^ (cs.length + 1) * x * (a ^ (cs.length + 1))⁻¹ := by
      rw [pow_add, pow_one, mul_inv_rev]; group
    rw [hconj, ← mul_assoc]

lemma evalPolyFrom_map_sub {Q : Type} [Group Q] {a : Q} {N : Subgroup Q} [N.Normal]
    (hN_comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v) (last : ℤ) :
    ∀ (u : List ℤ) (x : Q), x ∈ N →
      evalPolyFrom a x (u.map (· - last)) =
        evalPolyFrom a x u * evalPolyFrom a x (List.replicate u.length (-last)) := by
  intro u
  induction u with
  | nil => intro x _; simp [evalPolyFrom]
  | cons c cs ih =>
    intro x hx
    simp only [List.map_cons, List.length_cons, List.replicate_succ, evalPolyFrom]
    rw [ih (a * x * a⁻¹) (Subgroup.Normal.conj_mem inferInstance x hx a), sub_eq_add_neg, zpow_add]
    have h1 : x ^ (-last) ∈ N := N.zpow_mem hx (-last)
    have h2 : evalPolyFrom a (a * x * a⁻¹) cs ∈ N :=
      evalPolyFrom_mem cs _ (Subgroup.Normal.conj_mem inferInstance x hx a)
    have hc : x ^ (-last) * evalPolyFrom a (a * x * a⁻¹) cs =
        evalPolyFrom a (a * x * a⁻¹) cs * x ^ (-last) := (hN_comm _ h1 _ h2).eq
    calc x ^ c * x ^ (-last) * (evalPolyFrom a (a * x * a⁻¹) cs * evalPolyFrom a (a * x * a⁻¹) (List.replicate cs.length (-last)))
        = x ^ c * (x ^ (-last) * evalPolyFrom a (a * x * a⁻¹) cs) * evalPolyFrom a (a * x * a⁻¹) (List.replicate cs.length (-last)) := by group
      _ = x ^ c * (evalPolyFrom a (a * x * a⁻¹) cs * x ^ (-last)) * evalPolyFrom a (a * x * a⁻¹) (List.replicate cs.length (-last)) := by rw [hc]
      _ = x ^ c * evalPolyFrom a (a * x * a⁻¹) cs * (x ^ (-last) * evalPolyFrom a (a * x * a⁻¹) (List.replicate cs.length (-last))) := by group

lemma evalPolyFrom_replicate_eq_foldl {Q : Type} [Group Q] {a : Q} {N : Subgroup Q} [N.Normal]
    (hN_comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v) (c : ℤ) :
    ∀ (n : ℕ) (x : Q), x ∈ N →
      evalPolyFrom a x (List.replicate n c) =
        ((List.range n).foldl (fun acc i => acc * (a ^ i * x * (a ^ i)⁻¹)) 1) ^ c := by
  intro n
  induction n with
  | zero => intro x _; simp [evalPolyFrom]
  | succ k ih =>
    intro x hx
    simp only [List.replicate_succ, evalPolyFrom]
    rw [ih (a * x * a⁻¹) (Subgroup.Normal.conj_mem inferInstance x hx a)]
    have hstep : (List.range (k + 1)).foldl (fun acc i => acc * (a ^ i * x * (a ^ i)⁻¹)) 1 =
        x * (List.range k).foldl (fun acc i => acc * (a ^ i * (a * x * a⁻¹) * (a ^ i)⁻¹)) 1 := by
      rw [List.range_succ_eq_map, List.foldl_cons]
      simp only [pow_zero, one_mul, inv_one, mul_one, List.foldl_map, Nat.succ_eq_add_one]
      have hinit : ∀ (L : List ℕ) (u v : Q),
          L.foldl (fun acc i => acc * (a ^ (i + 1) * x * (a ^ (i + 1))⁻¹)) (u * v) =
          u * L.foldl (fun acc i => acc * (a ^ (i + 1) * x * (a ^ (i + 1))⁻¹)) v := by
        intro L; induction L with
        | nil => intro u v; rfl
        | cons j js ihL => intro u v; simp only [List.foldl_cons]; rw [mul_assoc]; exact ihL u _
      have hx1 := hinit (List.range k) x 1
      rw [mul_one] at hx1
      rw [hx1]
      congr 2; funext acc i
      rw [pow_succ, mul_inv_rev]; group
    rw [hstep]
    have hmem2 : (List.range k).foldl (fun acc i => acc * (a ^ i * (a * x * a⁻¹) * (a ^ i)⁻¹)) 1 ∈ N := by
      have hfold_mem : ∀ (L : List ℕ) (acc : Q), acc ∈ N →
          L.foldl (fun acc i => acc * (a ^ i * (a * x * a⁻¹) * (a ^ i)⁻¹)) acc ∈ N := by
        intro L; induction L with
        | nil => intro acc hacc; exact hacc
        | cons j js ihL =>
          intro acc hacc
          exact ihL _ (N.mul_mem hacc (Subgroup.Normal.conj_mem inferInstance _
            (Subgroup.Normal.conj_mem inferInstance x hx a) (a ^ j)))
      exact hfold_mem (List.range k) 1 N.one_mem
    rw [(hN_comm x hx _ hmem2).mul_zpow]

lemma evalPolyFrom_mulZeta1 {Q : Type} [Group Q] {a : Q} {N : Subgroup Q} [N.Normal]
    (hN_comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v)
    {d : ℕ} (hd : 2 ≤ d)
    (hprod : ∀ x ∈ N, (List.range d).foldl (fun acc i => acc * (a ^ i * x * (a ^ i)⁻¹)) 1 = 1)
    {v : List ℤ} (hv : v.length = d - 1) {x : Q} (hx : x ∈ N) :
    evalPolyFrom a x (mulZeta1 v) = a * evalPolyFrom a x v * a⁻¹ := by
  have hv_ne : v ≠ [] := by intro h; rw [h] at hv; simp at hv; omega
  have hlast_eq : v = v.dropLast ++ [v.getLast hv_ne] := (List.dropLast_append_getLast hv_ne).symm
  have hlen_dl : v.dropLast.length = d - 2 := by rw [List.length_dropLast, hv]; omega
  simp only [mulZeta1, List.getLast?_eq_some_getLast hv_ne, evalPolyFrom]
  rw [evalPolyFrom_map_sub hN_comm (v.getLast hv_ne) v.dropLast (a * x * a⁻¹)
    (Subgroup.Normal.conj_mem inferInstance x hx a)]
  -- Rearrange x^(-last) * eval(dropLast, axa⁻¹) * eval(rep (-last), axa⁻¹)
  have hcyc_prod : x ^ (-v.getLast hv_ne) *
      evalPolyFrom a (a * x * a⁻¹) (List.replicate v.dropLast.length (-v.getLast hv_ne)) =
      (a ^ (d - 1) * x * (a ^ (d - 1))⁻¹) ^ (v.getLast hv_ne) := by
    have hfull : evalPolyFrom a x (List.replicate d (-v.getLast hv_ne)) = 1 := by
      rw [evalPolyFrom_replicate_eq_foldl hN_comm (-v.getLast hv_ne) d x hx, hprod x hx, one_zpow]
    have hrep_split : List.replicate d (-v.getLast hv_ne) =
        (-v.getLast hv_ne) :: (List.replicate v.dropLast.length (-v.getLast hv_ne) ++ [-v.getLast hv_ne]) := by
      rw [hlen_dl]
      have : d = 1 + ((d - 2) + 1) := by omega
      conv_lhs => rw [this, List.replicate_add, List.replicate_add]
      rfl
    rw [hrep_split, evalPolyFrom, evalPolyFrom_append] at hfull
    simp only [List.length_replicate, hlen_dl, evalPolyFrom, mul_one] at hfull
    have hconj : a ^ (d - 2) * (a * x * a⁻¹) * (a ^ (d - 2))⁻¹ = a ^ (d - 1) * x * (a ^ (d - 1))⁻¹ := by
      have : d - 2 + 1 = d - 1 := by omega
      rw [← this, pow_succ, mul_inv_rev]; group
    rw [hconj, ← hlen_dl] at hfull
    simp only [zpow_neg] at hfull
    calc x ^ (-v.getLast hv_ne) *
          evalPolyFrom a (a * x * a⁻¹) (List.replicate v.dropLast.length (-v.getLast hv_ne))
        = ((x ^ v.getLast hv_ne)⁻¹ *
            (evalPolyFrom a (a * x * a⁻¹) (List.replicate v.dropLast.length (-v.getLast hv_ne)) *
              ((a ^ (d - 1) * x * (a ^ (d - 1))⁻¹) ^ v.getLast hv_ne)⁻¹)) *
            (a ^ (d - 1) * x * (a ^ (d - 1))⁻¹) ^ v.getLast hv_ne := by rw [zpow_neg]; group
      _ = 1 * (a ^ (d - 1) * x * (a ^ (d - 1))⁻¹) ^ v.getLast hv_ne := by rw [hfull]
      _ = (a ^ (d - 1) * x * (a ^ (d - 1))⁻¹) ^ v.getLast hv_ne := one_mul _
  have h1 : evalPolyFrom a (a * x * a⁻¹) v.dropLast ∈ N :=
    evalPolyFrom_mem _ _ (Subgroup.Normal.conj_mem inferInstance x hx a)
  have h2 : evalPolyFrom a (a * x * a⁻¹) (List.replicate v.dropLast.length (-v.getLast hv_ne)) ∈ N :=
    evalPolyFrom_mem _ _ (Subgroup.Normal.conj_mem inferInstance x hx a)
  have h3 : x ^ (-v.getLast hv_ne) ∈ N := N.zpow_mem hx _
  rw [evalPolyFrom_conj]
  conv_rhs => rw [hlast_eq, evalPolyFrom_append]
  simp only [evalPolyFrom, mul_one, hlen_dl]
  have hconj2 : a ^ (d - 2) * (a * x * a⁻¹) * (a ^ (d - 2))⁻¹ = a ^ (d - 1) * x * (a ^ (d - 1))⁻¹ := by
    have : d - 2 + 1 = d - 1 := by omega
    rw [← this, pow_succ, mul_inv_rev]; group
  rw [hconj2, ← hcyc_prod, ← hlen_dl]
  have h13 : x ^ (-v.getLast hv_ne) * evalPolyFrom a (a * x * a⁻¹) v.dropLast =
      evalPolyFrom a (a * x * a⁻¹) v.dropLast * x ^ (-v.getLast hv_ne) := (hN_comm _ h3 _ h1).eq
  calc x ^ (-v.getLast hv_ne) *
        (evalPolyFrom a (a * x * a⁻¹) v.dropLast *
          evalPolyFrom a (a * x * a⁻¹) (List.replicate v.dropLast.length (-v.getLast hv_ne)))
      = (x ^ (-v.getLast hv_ne) * evalPolyFrom a (a * x * a⁻¹) v.dropLast) *
          evalPolyFrom a (a * x * a⁻¹) (List.replicate v.dropLast.length (-v.getLast hv_ne)) := by group
    _ = (evalPolyFrom a (a * x * a⁻¹) v.dropLast * x ^ (-v.getLast hv_ne)) *
          evalPolyFrom a (a * x * a⁻¹) (List.replicate v.dropLast.length (-v.getLast hv_ne)) := by rw [h13]
    _ = evalPolyFrom a (a * x * a⁻¹) v.dropLast *
          (x ^ (-v.getLast hv_ne) *
            evalPolyFrom a (a * x * a⁻¹) (List.replicate v.dropLast.length (-v.getLast hv_ne))) := by group

lemma length_mulZeta1 (v : List ℤ) : (mulZeta1 v).length = v.length := by
  cases h : v.getLast? with
  | none =>
    have : v = [] := List.getLast?_eq_none_iff.mp h
    simp [mulZeta1, this]
  | some last =>
    have hv_ne : v ≠ [] := by intro he; rw [he] at h; simp at h
    simp only [mulZeta1, h, List.length_cons, List.length_map, List.length_dropLast]
    have : 0 < v.length := List.length_pos_of_ne_nil hv_ne
    omega

lemma evalPolyFrom_mulZetaK {Q : Type} [Group Q] {a : Q} {N : Subgroup Q} [N.Normal]
    (hN_comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v)
    {d : ℕ} (hd : 2 ≤ d)
    (hprod : ∀ x ∈ N, (List.range d).foldl (fun acc i => acc * (a ^ i * x * (a ^ i)⁻¹)) 1 = 1) :
    ∀ (k : ℕ) (v : List ℤ), v.length = d - 1 → ∀ x ∈ N,
      evalPolyFrom a x (mulZetaK k v) = a ^ k * evalPolyFrom a x v * (a ^ k)⁻¹ := by
  intro k
  induction k with
  | zero => intro v _ x _; simp [mulZetaK]
  | succ k ih =>
    intro v hv x hx
    simp only [mulZetaK]
    rw [ih (mulZeta1 v) (by rw [length_mulZeta1, hv]) x hx,
      evalPolyFrom_mulZeta1 hN_comm hd hprod hv hx]
    rw [pow_succ, mul_inv_rev]; group

lemma evalPolyFrom_mulPolyAux {Q : Type} [Group Q] {a : Q} {N : Subgroup Q} [N.Normal]
    (hN_comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v)
    {d : ℕ} (hd : 2 ≤ d)
    (hprod : ∀ x ∈ N, (List.range d).foldl (fun acc i => acc * (a ^ i * x * (a ^ i)⁻¹)) 1 = 1)
    (v : List ℤ) :
    ∀ (w cur : List ℤ), cur.length = d - 1 → ∀ x ∈ N,
      evalPolyFrom a x (mulPolyAux v w cur) = evalPolyFrom a (evalPolyFrom a x cur) w := by
  intro w
  induction w with
  | nil => intro cur _ x _; simp [mulPolyAux, evalPolyFrom, evalPolyFrom_zeroV]
  | cons c cs ih =>
    intro cur hcur x hx
    simp only [mulPolyAux, evalPolyFrom]
    rw [evalPolyFrom_addV hN_comm _ _ x hx, evalPolyFrom_scaleV hN_comm c cur x hx,
      ih (mulZeta1 cur) (by rw [length_mulZeta1, hcur]) x hx,
      evalPolyFrom_mulZeta1 hN_comm hd hprod hcur hx]

lemma evalPolyFrom_mulPoly {Q : Type} [Group Q] {a : Q} {N : Subgroup Q} [N.Normal]
    (hN_comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v)
    {d : ℕ} (hd : 2 ≤ d)
    (hprod : ∀ x ∈ N, (List.range d).foldl (fun acc i => acc * (a ^ i * x * (a ^ i)⁻¹)) 1 = 1)
    {w v : List ℤ} (hv : v.length = d - 1) {x : Q} (hx : x ∈ N) :
    evalPolyFrom a x (mulPoly w v) = evalPolyFrom a (evalPolyFrom a x v) w :=
  evalPolyFrom_mulPolyAux hN_comm hd hprod v w v hv x hx

-- ============================================================================
-- PART 3: Generic Cyclotomic Witness Checker & Lift (works for d = 5, 7, 11!)
-- ============================================================================

abbrev VCyc := Bool × ℕ × List ℤ

structure Witness (V : Type) where
  l : ℕ
  θ : Bool
  u0 : V
  u1 : V
  w0 : List V
  w1 : List V
  w2 : List V

def Witness.allVerts {V : Type} (w : Witness V) : List V :=
  [w.u0, w.u1] ++ w.w0.tail.dropLast ++ w.w1.tail.dropLast ++ w.w2.tail.dropLast

def checkPathAdj {V : Type} (adj : V → V → Bool) : List V → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => adj x y && checkPathAdj adj (y :: rest)

def checkWitnessStruct {V : Type} [BEq V] (adj : V → V → Bool) (w : Witness V) : Bool :=
  let L := 2 ^ w.l
  (1 ≤ w.l) && (w.l ≤ 4) && (w.θ || (2 ≤ w.l)) &&
  (w.w0.length == L + 1) && (w.w1.length == L + 1) && (w.w2.length == L + 1) &&
  (w.w0.head? == some w.u0) && (w.w0.getLast? == some w.u1) &&
  (w.w1.head? == some w.u0) && (w.w1.getLast? == some (if w.θ then w.u1 else w.u0)) &&
  (w.w2.head? == some (if w.θ then w.u0 else w.u1)) && (w.w2.getLast? == some w.u1) &&
  checkPathAdj adj w.w0 && checkPathAdj adj w.w1 && checkPathAdj adj w.w2

def edgeCyc (d rMod : ℕ) (u v : VCyc) : Bool :=
  let dir (p q : VCyc) : Bool :=
    (!p.1) && q.1 && (p.2.2.length == d - 1) &&
    ( (q.2.1 == p.2.1 && q.2.2 == p.2.2) ||
      (q.2.1 == (p.2.1 + 1) % d && q.2.2 == mulZeta1 p.2.2) ||
      (q.2.1 == (p.2.1 + rMod) % d && q.2.2 == addV (oneV (d - 1)) (mulZetaK rMod p.2.2)) )
  dir u v || dir v u

def only2AndD (d : ℕ) (m : ℤ) : Bool :=
  let rec strip (fuel : ℕ) (x : ℕ) : Bool :=
    match fuel with
    | 0 => x == 1
    | f + 1 =>
      if x == 1 then true
      else if x % 2 == 0 then strip f (x / 2)
      else if x % d == 0 then strip f (x / d)
      else false
  m != 0 && strip 64 m.natAbs

def checkCerts (d : ℕ) (verts : List VCyc) (certs : List (List ℤ × List ℤ × ℤ)) : Bool :=
  verts.all (fun p => p.2.1 < d && p.2.2.length == d - 1) &&
  certs.all (fun c =>
    c.1.length == d - 1 &&
    mulPoly c.2.1 c.1 == (c.2.2 :: List.replicate (d - 2) 0) &&
    only2AndD d c.2.2) &&
  verts.all (fun p => verts.all (fun q =>
    p == q || p.1 != q.1 || p.2.1 != q.2.1 ||
    certs.any (fun c => c.1 == subV p.2.2 q.2.2 || c.1 == subV q.2.2 p.2.2)))

lemma only2AndD_coprime {d p : ℕ} (hd_prime : d.Prime) (hp : p.Prime) (hp_odd : Odd p) (hp_ne_d : p ≠ d)
    {m : ℤ} (hm : only2AndD d m = true) : Nat.Coprime m.natAbs p := by
  have hstrip : ∀ (fuel x : ℕ), only2AndD.strip d fuel x = true → x ≠ 0 → Nat.Coprime x p := by
    intro fuel
    induction fuel with
    | zero =>
      intro x hx _
      simp only [only2AndD.strip, beq_iff_eq] at hx
      rw [hx]; exact Nat.coprime_one_left p
    | succ f ih =>
      intro x hx hx0
      simp only [only2AndD.strip] at hx
      split at hx
      · rename_i h1; rw [beq_iff_eq.mp h1]; exact Nat.coprime_one_left p
      · split at hx
        · rename_i h2
          have h2dvd : 2 ∣ x := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
          have hdiv0 : x / 2 ≠ 0 := by
            intro h0; rcases h2dvd with ⟨k, rfl⟩; simp at h0; exact hx0 (by simp [h0])
          have hcop : Nat.Coprime (x / 2) p := ih (x / 2) hx hdiv0
          have hp2 : Nat.Coprime 2 p := by
            rcases hp_odd with ⟨t, rfl⟩
            exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
          have : 2 * (x / 2) = x := Nat.mul_div_cancel' h2dvd
          rw [← this]; exact hp2.mul_left hcop
        · split at hx
          · rename_i hd_mod
            have hddvd : d ∣ x := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd_mod)
            have hd0 : d ≠ 0 := by intro h0; rw [h0, Nat.mod_zero] at hd_mod; exact hx0 (beq_iff_eq.mp hd_mod)
            have hdiv0 : x / d ≠ 0 := by
              intro h0; rcases hddvd with ⟨k, rfl⟩; rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)] at h0; exact hx0 (by simp [h0])
            have hcop : Nat.Coprime (x / d) p := ih (x / d) hx hdiv0
            have hpd : Nat.Coprime d p := by
              rw [Nat.coprime_comm]
              exact (hp.coprime_iff_not_dvd).mpr (fun hdvd => by
                rcases (Nat.dvd_prime hd_prime).mp hdvd with h1 | hpeq
                · exact hp.ne_one h1
                · exact hp_ne_d hpeq)
            have : d * (x / d) = x := Nat.mul_div_cancel' hddvd
            rw [← this]; exact hpd.mul_left hcop
          · contradiction
  simp only [only2AndD, Bool.and_eq_true, bne_iff_ne, ne_eq] at hm
  exact hstrip 64 m.natAbs hm.2 (Int.natAbs_ne_zero.mpr hm.1)


lemma lift_witness_generic {V Q : Type} [BEq V] [LawfulBEq V] [Group Q] [Fintype Q] {a b : Q}
    (adj : V → V → Bool) (emb : V → Bool × Q) (w : Witness V)
    (hstruct : checkWitnessStruct adj w = true)
    (hmap_nd : (w.allVerts.map emb).Nodup)
    (hedge : ∀ u v, adj u v = true →
      (SimpleGraph.fromRel (fun p q : Bool × Q =>
        p.1 = false ∧ q.1 = true ∧ (q.2 = p.2 ∨ q.2 = a * p.2 ∨ q.2 = b * p.2))).Adj (emb u) (emb v)) :
    HaarGoal Q a b := by
  simp only [checkWitnessStruct, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hstruct
  rcases hstruct with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl1, hl4⟩, hθ⟩, hlen0⟩, hlen1⟩, hlen2⟩, hh0⟩, hl0⟩, hh1⟩, hl1'⟩, hh2⟩, hl2'⟩, ha0⟩, ha1⟩, ha2⟩
  let L := 2 ^ w.l
  have hL2 : 2 ≤ L := by
    have : 2 ^ 1 ≤ 2 ^ w.l := Nat.pow_le_pow_right (by omega) hl1
    simpa [L] using this
  let U : Bool → Bool × Q := fun c => if c then emb w.u1 else emb w.u0
  let W : Fin 3 → ℕ → Bool × Q := fun e i =>
    match e with
    | ⟨0, _⟩ => emb (w.w0.getD i w.u0)
    | ⟨1, _⟩ => emb (w.w1.getD i w.u0)
    | ⟨2, _⟩ => emb (w.w2.getD i w.u0)
  have hall_inj : ∀ {i j : ℕ} (hi : i < (w.allVerts.map emb).length) (hj : j < (w.allVerts.map emb).length),
      (w.allVerts.map emb)[i]'hi = (w.allVerts.map emb)[j]'hj → i = j := by
    intro i j hi hj heq
    have := List.nodup_iff_injective_getElem.mp hmap_nd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    exact congrArg Fin.val this
  have hL_len0 : w.w0.tail.dropLast.length = L - 1 := by
    rw [List.length_dropLast, List.length_tail, hlen0]; omega
  have hL_len1 : w.w1.tail.dropLast.length = L - 1 := by
    rw [List.length_dropLast, List.length_tail, hlen1]; omega
  have hL_len2 : w.w2.tail.dropLast.length = L - 1 := by
    rw [List.length_dropLast, List.length_tail, hlen2]; omega
  have hlen_all : (w.allVerts.map emb).length = 2 + 3 * (L - 1) := by
    simp only [List.length_map, Witness.allVerts, List.length_append, List.length_cons, List.length_nil,
      hL_len0, hL_len1, hL_len2]
    omega
  have hpath_adj : ∀ (xs : List V), checkPathAdj adj xs = true → ∀ i, i + 1 < xs.length →
      adj (xs.getD i w.u0) (xs.getD (i + 1) w.u0) = true := by
    intro xs
    induction xs with
    | nil => intro _ i hi; simp at hi
    | cons x rest ih =>
      cases rest with
      | nil => intro _ i hi; simp at hi
      | cons y ys =>
        intro hc i hi
        simp only [checkPathAdj, Bool.and_eq_true] at hc
        cases i with
        | zero => simpa using hc.1
        | succ k => exact ih hc.2 k (by simp at hi ⊢; omega)
  have hgetD_head : ∀ (xs : List V) (u : V), xs.head? = some u → xs.getD 0 w.u0 = u := by
    intro xs u hh; cases xs with | nil => simp at hh | cons x rest => simp at hh ⊢; exact hh
  have hgetD_last : ∀ (xs : List V) (u : V) (n : ℕ), xs.length = n + 1 → xs.getLast? = some u → xs.getD n w.u0 = u := by
    intro xs u n hlen hl
    have hne : xs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    rw [List.getLast?_eq_some_getLast hne] at hl
    have hu : xs.getLast hne = u := Option.some.inj hl
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, ← hu]
    rw [List.getLast_eq_getElem]; congr 1; omega
  have hgetD_int : ∀ (xs : List V) (i : ℕ) (hlen : xs.length = L + 1) (h0 : 0 < i) (hi : i < L),
      xs.tail.dropLast[i - 1]'(by rw [List.length_dropLast, List.length_tail, hlen]; omega) = xs.getD i w.u0 := by
    intro xs i hlen h0 hi
    rw [List.getElem_dropLast, List.getElem_tail, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    congr 1; omega
  have h_pos_map : ∀ (e : Fin 3) (i : ℕ), 0 < i → i < L →
      ∃ (idx : ℕ) (hlt : idx < (w.allVerts.map emb).length),
        idx = 2 + e.val * (L - 1) + (i - 1) ∧ (w.allVerts.map emb)[idx]'hlt = W e i := by
    intro e i h0 hi
    have hmul_le : e.val * (L - 1) ≤ 2 * (L - 1) := Nat.mul_le_mul_right (L - 1) (by have := e.isLt; omega)
    have hlt : 2 + e.val * (L - 1) + (i - 1) < (w.allVerts.map emb).length := by
      rw [hlen_all]; omega
    refine ⟨2 + e.val * (L - 1) + (i - 1), hlt, rfl, ?_⟩
    rw [List.getElem_map]
    fin_cases e
    · simp only [Fin.zero_eta, zero_mul, add_zero, Witness.allVerts, W]
      congr 1
      have h1 : 2 + (i - 1) < ([w.u0, w.u1] ++ w.w0.tail.dropLast ++ w.w1.tail.dropLast).length := by
        simp [hL_len0, hL_len1]; omega
      have h2 : 2 + (i - 1) < ([w.u0, w.u1] ++ w.w0.tail.dropLast).length := by
        simp [hL_len0]; omega
      rw [List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_append_right (by simp)]
      have hsub : 2 + (i - 1) - [w.u0, w.u1].length = i - 1 := by simp
      simp only [hsub]
      exact hgetD_int w.w0 i hlen0 h0 hi
    · simp only [Fin.mk_one, one_mul, Witness.allVerts, W]
      congr 1
      have h1 : 2 + (L - 1) + (i - 1) < ([w.u0, w.u1] ++ w.w0.tail.dropLast ++ w.w1.tail.dropLast).length := by
        simp [hL_len0, hL_len1]; omega
      have h2 : ([w.u0, w.u1] ++ w.w0.tail.dropLast).length ≤ 2 + (L - 1) + (i - 1) := by
        simp [hL_len0]; omega
      rw [List.getElem_append_left h1, List.getElem_append_right h2]
      have hsub : 2 + (L - 1) + (i - 1) - ([w.u0, w.u1] ++ w.w0.tail.dropLast).length = i - 1 := by
        simp [hL_len0]; omega
      simp only [hsub]
      exact hgetD_int w.w1 i hlen1 h0 hi
    · simp only [Fin.reduceFinMk, Witness.allVerts, W]
      congr 1
      have h1 : ([w.u0, w.u1] ++ w.w0.tail.dropLast ++ w.w1.tail.dropLast).length ≤ 2 + 2 * (L - 1) + (i - 1) := by
        simp [hL_len0, hL_len1]; omega
      rw [List.getElem_append_right h1]
      have hsub : 2 + 2 * (L - 1) + (i - 1) - ([w.u0, w.u1] ++ w.w0.tail.dropLast ++ w.w1.tail.dropLast).length = i - 1 := by
        simp [hL_len0, hL_len1]; omega
      simp only [hsub]
      exact hgetD_int w.w2 i hlen2 h0 hi
  have hU_lt : ∀ c : Bool, (if c then 1 else 0) < (w.allVerts.map emb).length := by
    intro c; rw [hlen_all]; cases c <;> (simp; try omega)
  have hU_idx : ∀ c : Bool, (w.allVerts.map emb)[if c then 1 else 0]'(hU_lt c) = U c := by
    intro c; cases c <;> simp [Witness.allVerts, U]
  refine ⟨w.l, w.θ, U, W, hl1, hl4, fun h => by simp [h] at hθ; exact hθ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c1 c2 heq
    have hidx := hall_inj (hU_lt c1) (hU_lt c2) (by rw [hU_idx c1, hU_idx c2]; exact heq)
    cases c1 <;> cases c2 <;> simp at hidx ⊢
  · intro e; fin_cases e
    · change emb (w.w0.getD 0 w.u0) = U false; rw [hgetD_head w.w0 w.u0 hh0]; rfl
    · change emb (w.w1.getD 0 w.u0) = U false; rw [hgetD_head w.w1 w.u0 hh1]; rfl
    · change emb (w.w2.getD 0 w.u0) = U (!w.θ); rw [hgetD_head w.w2 _ hh2]; cases w.θ <;> rfl
  · intro e; fin_cases e
    · change emb (w.w0.getD L w.u0) = U true; rw [hgetD_last w.w0 w.u1 L hlen0 hl0]; rfl
    · change emb (w.w1.getD L w.u0) = U w.θ; rw [hgetD_last w.w1 _ L hlen1 hl1']; cases w.θ <;> rfl
    · change emb (w.w2.getD L w.u0) = U true; rw [hgetD_last w.w2 w.u1 L hlen2 hl2']; rfl
  · intro e i hi
    fin_cases e
    · exact hedge _ _ (hpath_adj w.w0 ha0 i (by omega))
    · exact hedge _ _ (hpath_adj w.w1 ha1 i (by omega))
    · exact hedge _ _ (hpath_adj w.w2 ha2 i (by omega))
  · intro e i h0 hi c heq
    rcases h_pos_map e i h0 hi with ⟨idx, hlt, hidx_eq, hidx_val⟩
    have hidx := hall_inj hlt (hU_lt c) (by rw [hidx_val, hU_idx c]; exact heq)
    cases c <;> simp at hidx <;> omega
  · intro e i h0 hi d' j h0' hj heq
    rcases h_pos_map e i h0 hi with ⟨idx1, h1_lt, h1_eq, h1_val⟩
    rcases h_pos_map d' j h0' hj with ⟨idx2, h2_lt, h2_eq, h2_val⟩
    have hidx := hall_inj h1_lt h2_lt (by rw [h1_val, h2_val]; exact heq)
    have h1' : e.val * (L - 1) + (i - 1) = d'.val * (L - 1) + (j - 1) := by omega
    have hmod1 : (e.val * (L - 1) + (i - 1)) % (L - 1) = i - 1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : (d'.val * (L - 1) + (j - 1)) % (L - 1) = j - 1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hij : i - 1 = j - 1 := by rw [← hmod1, h1', hmod2]
    have hed : e.val * (L - 1) = d'.val * (L - 1) := by omega
    exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hed), by omega⟩

lemma lift_cyclotomic {Q : Type} [Group Q] [Fintype Q] {a b : Q} {d rMod p : ℕ}
    (hd_prime : d.Prime) (hp_prime : p.Prime) (hp_odd : Odd p) (hp_ne_d : p ≠ d)
    (hnc : ¬ Commute a b)
    {N : Subgroup Q} [N.Normal]
    (hN_comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v)
    (hd : Nat.card (Q ⧸ N) = d)
    (haN : a ∉ N)
    (had : a ^ d = 1)
    (hexp : ∀ x ∈ N, x ^ p = 1)
    (hprod : ∀ x ∈ N, (List.range d).foldl (fun acc i => acc * (a ^ i * x * (a ^ i)⁻¹)) 1 = 1)
    (hb_rel : b * (a ^ rMod)⁻¹ ∈ N)
    (w : Witness VCyc) (certs : List (List ℤ × List ℤ × ℤ))
    (hstruct : checkWitnessStruct (edgeCyc d rMod) w = true)
    (hnd : w.allVerts.Nodup)
    (hcerts : checkCerts d w.allVerts certs = true) :
    HaarGoal Q a b := by
  let n0 : Q := b * (a ^ rMod)⁻¹
  have hn0_mem : n0 ∈ N := hb_rel
  have hn0_ne1 : n0 ≠ 1 := by
    intro h1
    have hb_eq : b = a ^ rMod := eq_of_mul_inv_eq_one h1
    apply hnc; rw [hb_eq]; exact Commute.pow_right (Commute.refl a) rMod
  have hb_eq : b = n0 * a ^ rMod := by dsimp only [n0]; group
  have ha_ord : orderOf (QuotientGroup.mk' N a) = d := by
    have hdvd : orderOf (QuotientGroup.mk' N a) ∣ d := by
      rw [← hd]; exact orderOf_dvd_natCard _
    rcases (Nat.dvd_prime hd_prime).mp hdvd with h1 | hd'
    · exfalso; exact haN ((QuotientGroup.eq_one_iff a).mp (orderOf_eq_one_iff.mp h1))
    · exact hd'
  have hpow_mod : ∀ k : ℕ, a ^ (k % d) = a ^ k := by
    intro k
    conv_rhs => rw [← Nat.div_add_mod k d, pow_add, pow_mul, had, one_pow, one_mul]
  let emb : VCyc → Bool × Q := fun v => (v.1, evalPolyFrom a n0 v.2.2 * a ^ v.2.1)
  simp only [checkCerts, Bool.and_eq_true] at hcerts
  rcases hcerts with ⟨⟨hvert_ok, hcert_ok⟩, hpair_ok⟩
  have hmap_nd : (w.allVerts.map emb).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    intro u hu v hv heq
    by_contra hne
    have hpu := List.all_eq_true.mp hvert_ok u hu
    have hpv := List.all_eq_true.mp hvert_ok v hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpu hpv
    simp only [emb, Prod.mk.injEq] at heq
    rcases heq with ⟨hs, hg⟩
    have hk_eq : u.2.1 = v.2.1 := by
      have hq : QuotientGroup.mk' N (evalPolyFrom a n0 u.2.2 * a ^ u.2.1) =
          QuotientGroup.mk' N (evalPolyFrom a n0 v.2.2 * a ^ v.2.1) := congrArg (QuotientGroup.mk' N) hg
      have heu : QuotientGroup.mk' N (evalPolyFrom a n0 u.2.2) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (evalPolyFrom_mem u.2.2 n0 hn0_mem)
      have hev : QuotientGroup.mk' N (evalPolyFrom a n0 v.2.2) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (evalPolyFrom_mem v.2.2 n0 hn0_mem)
      simp only [map_mul, heu, hev, one_mul, map_pow] at hq
      have hmod : u.2.1 % orderOf (QuotientGroup.mk' N a) = v.2.1 % orderOf (QuotientGroup.mk' N a) :=
        pow_eq_pow_iff_modEq.mp hq
      rw [ha_ord, Nat.mod_eq_of_lt hpu.1, Nat.mod_eq_of_lt hpv.1] at hmod
      exact hmod
    have heval_eq : evalPolyFrom a n0 u.2.2 = evalPolyFrom a n0 v.2.2 := by
      rw [hk_eq] at hg; exact mul_right_cancel hg
    have hpair := List.all_eq_true.mp (List.all_eq_true.mp hpair_ok u hu) v hv
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.any_eq_true] at hpair
    have hcert_hit : ∃ c ∈ certs, c.1 = subV u.2.2 v.2.2 ∨ c.1 = subV v.2.2 u.2.2 := by
      rcases hpair with ((h | h) | h) | h
      · exact absurd h hne
      · exact absurd hs h
      · exact absurd hk_eq h
      · exact h
    rcases hcert_hit with ⟨c, hc_mem, hc_eq⟩
    have hc_ok := List.all_eq_true.mp hcert_ok c hc_mem
    simp only [Bool.and_eq_true, beq_iff_eq] at hc_ok
    rcases hc_ok with ⟨⟨hc_len, hc_mul⟩, hc_only⟩
    have heval_c1 : evalPolyFrom a n0 c.1 = 1 := by
      rcases hc_eq with h | h <;> rw [h, evalPolyFrom_subV hN_comm _ _ n0 hn0_mem, heval_eq, mul_inv_cancel]
    have hnm : n0 ^ c.2.2 = 1 := by
      have h1 : evalPolyFrom a n0 (mulPoly c.2.1 c.1) = 1 := by
        rw [evalPolyFrom_mulPoly hN_comm hd_prime.two_le hprod hc_len hn0_mem, heval_c1, evalPolyFrom_one]
      rw [hc_mul, evalPolyFrom_const_tail_zero] at h1
      exact h1
    have hcop : Nat.Coprime c.2.2.natAbs p := only2AndD_coprime hd_prime hp_prime hp_odd hp_ne_d hc_only
    have hnm_nat : n0 ^ c.2.2.natAbs = 1 := by
      rcases Int.natAbs_eq c.2.2 with h | h
      · have : n0 ^ (c.2.2.natAbs : ℤ) = 1 := by rw [← h]; exact hnm
        exact_mod_cast this
      · have : (n0 ^ (c.2.2.natAbs : ℤ))⁻¹ = 1 := by
          rw [← zpow_neg, ← h]; exact hnm
        have : n0 ^ (c.2.2.natAbs : ℤ) = 1 := inv_eq_one.mp this
        exact_mod_cast this
    have hord_dvd1 : orderOf n0 ∣ c.2.2.natAbs := orderOf_dvd_of_pow_eq_one hnm_nat
    have hord_dvd2 : orderOf n0 ∣ p := orderOf_dvd_of_pow_eq_one (hexp n0 hn0_mem)
    have hord1 : orderOf n0 = 1 := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord_dvd1 hord_dvd2)
    exact hn0_ne1 (orderOf_eq_one_iff.mp hord1)
  refine lift_witness_generic (edgeCyc d rMod) emb w hstruct hmap_nd ?_
  intro u v huv
  have hdir : ∀ p q : VCyc, p.1 = false → q.1 = true → p.2.2.length = d - 1 →
      ((q.2.1 = p.2.1 ∧ q.2.2 = p.2.2) ∨
       (q.2.1 = (p.2.1 + 1) % d ∧ q.2.2 = mulZeta1 p.2.2) ∨
       (q.2.1 = (p.2.1 + rMod) % d ∧ q.2.2 = addV (oneV (d - 1)) (mulZetaK rMod p.2.2))) →
      (emb p).1 = false ∧ (emb q).1 = true ∧
        ((emb q).2 = (emb p).2 ∨ (emb q).2 = a * (emb p).2 ∨ (emb q).2 = b * (emb p).2) := by
    intro p q hp hq hlen hstep
    refine ⟨hp, hq, ?_⟩
    simp only [emb]
    rcases hstep with ⟨hk, hv⟩ | ⟨hk, hv⟩ | ⟨hk, hv⟩
    · left; rw [hk, hv]
    · right; left
      rw [hk, hv, hpow_mod, evalPolyFrom_mulZeta1 hN_comm hd_prime.two_le hprod hlen hn0_mem, pow_succ']
      group
    · right; right
      rw [hk, hv, hpow_mod, evalPolyFrom_addV hN_comm _ _ n0 hn0_mem,
        evalPolyFrom_oneV a (d - 1) (by have := hd_prime.two_le; omega) n0,
        evalPolyFrom_mulZetaK hN_comm hd_prime.two_le hprod rMod p.2.2 hlen n0 hn0_mem,
        hb_eq, add_comm p.2.1 rMod, pow_add]
      group
  simp only [edgeCyc, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at huv
  rw [SimpleGraph.fromRel_adj]
  rcases huv with ⟨⟨⟨hu, hv⟩, hlen⟩, hstep⟩ | ⟨⟨⟨hv, hu⟩, hlen⟩, hstep⟩
  · refine ⟨fun heq => by have := congrArg Prod.fst heq; simp [emb, hu, hv] at this,
      Or.inl (hdir u v hu hv hlen (by tauto))⟩
  · refine ⟨fun heq => by have := congrArg Prod.fst heq; simp [emb, hu, hv] at this,
      Or.inr (hdir v u hv hu hlen (by tauto))⟩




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

lemma haarGoal_swap {Q : Type} [Group Q] [Fintype Q] {a b : Q}
    (h : HaarGoal Q b a) : HaarGoal Q a b := by
  rcases h with ⟨l, θ, U, W, hl1, hl4, hθ, hU, hW0, hW1, hWe, hWa, hWs⟩
  refine ⟨l, θ, U, W, hl1, hl4, hθ, hU, hW0, hW1, ?_, hWa, hWs⟩
  intro e i hi
  have h' := hWe e i hi
  rw [SimpleGraph.fromRel_adj] at h' ⊢
  refine ⟨h'.1, ?_⟩
  rcases h'.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; refine ⟨h1, h2, ?_⟩; rcases h3 with h3 | h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inr h3)
    · exact Or.inr (Or.inl h3)
  · right; refine ⟨h1, h2, ?_⟩; rcases h3 with h3 | h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inr h3)
    · exact Or.inr (Or.inl h3)

lemma haarGoal_shift {Q : Type} [Group Q] [Fintype Q] {a b : Q}
    (h : HaarGoal Q a⁻¹ (a⁻¹ * b)) : HaarGoal Q a b := by
  rcases h with ⟨l, θ, U, W, hl1, hl4, hθ, hU, hW0, hW1, hWe, hWa, hWs⟩
  let φ : Bool × Q → Bool × Q := fun p => (p.1, if p.1 then a * p.2 else p.2)
  have hφ : Function.Injective φ := by
    rintro ⟨s1, x1⟩ ⟨s2, x2⟩ heq
    simp only [φ, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hx⟩
    cases s1 <;> simp at hx <;> simp [hx]
  refine ⟨l, θ, φ ∘ U, fun e i => φ (W e i), hl1, hl4, hθ, hφ.comp hU,
    fun e => by simp [hW0], fun e => by simp [hW1], ?_,
    fun e i h0 hi c heq => hWa e i h0 hi c (hφ heq),
    fun e i h0 hi d j h0' hj heq => hWs e i h0 hi d j h0' hj (hφ heq)⟩
  intro e i hi
  have hadj := hWe e i hi
  rw [SimpleGraph.fromRel_adj] at hadj ⊢
  refine ⟨fun heq => hadj.1 (hφ heq), ?_⟩
  have hdir : ∀ u v : Bool × Q, u.1 = false → v.1 = true →
      (v.2 = u.2 ∨ v.2 = a⁻¹ * u.2 ∨ v.2 = (a⁻¹ * b) * u.2) →
      (φ u).1 = false ∧ (φ v).1 = true ∧ ((φ v).2 = (φ u).2 ∨ (φ v).2 = a * (φ u).2 ∨ (φ v).2 = b * (φ u).2) := by
    intro u v hu hv hr
    refine ⟨hu, hv, ?_⟩
    simp only [φ, hu, hv, ↓reduceIte, Bool.false_eq_true]
    rcases hr with hr | hr | hr
    · right; left; rw [hr]
    · left; rw [hr]; group
    · right; right; rw [hr]; group
  rcases hadj.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl (hdir _ _ h1 h2 h3)
  · exact Or.inr (hdir _ _ h1 h2 h3)


lemma reduce_to_comm_d5 {Q : Type} [Group Q] [Fintype Q] {a b : Q}
    (hgen : Subgroup.closure ({a, b} : Set Q) = ⊤)
    (hodd : Odd (Nat.card Q))
    {N : Subgroup Q} [N.Normal]
    (hcyc : IsCyclic (Q ⧸ N))
    (hd : Nat.card (Q ⧸ N) = 11)
    (haN : a ∉ N) (hbN : b ∉ N) (habN : a⁻¹ * b ∉ N)
    (hsolve_eq : N = commutator Q →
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
          W e i = W d j → e = d ∧ i = j)) :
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
  classical
  let K := commutator Q
  have hK_le_N : K ≤ N := by
    show commutator Q ≤ N
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    change x * y * x⁻¹ * y⁻¹ ∈ N
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' N (x * y * x⁻¹ * y⁻¹) = 1
    simp only [map_mul, map_inv]
    have hcomm_qn : (QuotientGroup.mk' N x) * (QuotientGroup.mk' N y) = (QuotientGroup.mk' N y) * (QuotientGroup.mk' N x) := (@IsCyclic.commGroup (Q ⧸ N) _ hcyc).mul_comm _ _
    rw [hcomm_qn]; group
  by_cases hKcyc : IsCyclic (Q ⧸ K)
  · have hsurj_KN : Function.Surjective (QuotientGroup.map K N (MonoidHom.id Q) (by simpa using hK_le_N)) := by
      intro x
      rcases QuotientGroup.mk'_surjective N x with ⟨q, rfl⟩
      exact ⟨QuotientGroup.mk' K q, rfl⟩
    have hd_dvd_m : 11 ∣ Nat.card (Q ⧸ K) := by
      rw [← hd]
      exact Subgroup.card_dvd_of_surjective _ hsurj_KN
    have hm_odd : Odd (Nat.card (Q ⧸ K)) :=
      hodd.of_dvd_nat (Subgroup.card_dvd_of_surjective (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K))
    by_cases hm5 : Nat.card (Q ⧸ K) = 11
    · apply hsolve_eq
      have hcard_eq : Nat.card N = Nat.card K := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup N
        have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup K
        rw [hd] at h1; rw [hm5] at h2
        omega
      have hN_le_K : N ≤ K := by
        have hsub : (K.subgroupOf N) = ⊤ :=
          Subgroup.eq_top_of_card_eq _ (by
            have hbi : Nat.card (K.subgroupOf N) = Nat.card K := by
              refine Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun y => ⟨⟨y.1, hK_le_N y.2⟩, y.2⟩, ?_, ?_⟩
              · intro x; rfl
              · intro y; rfl
            exact hbi.trans hcard_eq.symm)
        intro x hx
        have : (⟨x, hx⟩ : N) ∈ K.subgroupOf N := by rw [hsub]; trivial
        exact this
      exact le_antisymm hN_le_K hK_le_N
    · obtain ⟨e, _⟩ := ZModBlock.cyclic_quot_iso_zmod K hKcyc
      set m := Nat.card (Q ⧸ K)
      let f : Q →* Multiplicative (ZMod m) := e.toMonoidHom.comp (QuotientGroup.mk' K)
      have hf_surj : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective K)
      apply ZModBlock.haarZMod_to_exists f hf_surj
      let α : ZMod m := Multiplicative.toAdd (f a)
      let β : ZMod m := Multiplicative.toAdd (f b)
      have hα0 : α ≠ 0 := by
        intro h0
        have h1 : f a = 1 := by simpa [α] using congrArg Multiplicative.ofAdd h0
        have h2 : QuotientGroup.mk' K a = 1 := e.injective (by simpa [f] using h1)
        exact haN (hK_le_N ((QuotientGroup.eq_one_iff a).mp h2))
      have hβ0 : β ≠ 0 := by
        intro h0
        have h1 : f b = 1 := by simpa [β] using congrArg Multiplicative.ofAdd h0
        have h2 : QuotientGroup.mk' K b = 1 := e.injective (by simpa [f] using h1)
        exact hbN (hK_le_N ((QuotientGroup.eq_one_iff b).mp h2))
      have hαβ : α ≠ β := by
        intro heq
        have h1 : f a = f b := by simpa [α, β] using congrArg Multiplicative.ofAdd heq
        have h2 : f (a⁻¹ * b) = 1 := by simp [map_mul, map_inv, h1]
        have h3 : QuotientGroup.mk' K (a⁻¹ * b) = 1 := e.injective (by simpa [f] using h2)
        exact habN (hK_le_N ((QuotientGroup.eq_one_iff (a⁻¹ * b)).mp h3))
      have hgen_ab : AddSubgroup.closure ({α, β} : Set (ZMod m)) = ⊤ := by
        rw [eq_top_iff]; intro x _
        rcases hf_surj (Multiplicative.ofAdd x) with ⟨q, hq⟩
        have hq_mem : q ∈ Subgroup.closure ({a, b} : Set Q) := by rw [hgen]; trivial
        have hfx : Multiplicative.toAdd (f q) = x := by rw [hq]; rfl
        rw [← hfx]
        have hsub : Subgroup.closure ({a, b} : Set Q) ≤
            ((AddSubgroup.closure ({α, β} : Set (ZMod m))).toSubgroup).comap f := by
          rw [Subgroup.closure_le]
          intro z hz; rcases hz with hz | hz
          · rw [hz]; exact AddSubgroup.subset_closure (Or.inl rfl)
          · rw [hz]; exact AddSubgroup.subset_closure (Or.inr rfl)
        exact hsub hq_mem
      have hm_pos : 0 < m := Nat.card_pos
      have : NeZero m := ⟨by omega⟩
      have hm21 : 21 ≤ m := by
        rcases hd_dvd_m with ⟨t, ht⟩
        rcases hm_odd with ⟨u, hu⟩
        omega
      exact ZModBlock.solve_ge21 hm21 hm_odd hgen_ab hα0 hβ0 hαβ
  · have hcomm_mem : a * b * a⁻¹ * b⁻¹ ∈ K := by
      show a * b * a⁻¹ * b⁻¹ ∈ commutator Q; rw [commutator_eq_closure]; exact Subgroup.subset_closure ⟨a, b, rfl⟩
    obtain ⟨p, hp, hodd_p, f0, hf0_surj, hfa0, hfb0⟩ :=
      noncyclic_quotient_surj_zmod_prod hgen hodd K hcomm_mem hKcyc
    obtain ⟨A, gA, fA, g, l, U, W, hg_surj, hl1, hl4, _, hU_inj, hW0, hW1, hW_edge, hW_away, hW_sep⟩ :=
      theta_for_odd_prime p hp hodd_p
    let f : Q →* A := g.comp f0
    have hf_surj : Function.Surjective f := hg_surj.comp hf0_surj
    refine ⟨A, gA, fA, f, l, true, U, W, hf_surj, hl1, hl4, fun h => Bool.noConfusion h, hU_inj,
      ?_, ?_, ?_, hW_away, hW_sep⟩
    · intro e; fin_cases e <;> exact hW0 _
    · intro e; fin_cases e <;> exact hW1 _
    · intro e i hi
      have h' := hW_edge e i hi
      simpa only [f, MonoidHom.comp_apply, hfa0, hfb0] using h'


def wZD_11_1_2 : ZModBlock.Witness ZModBlock.V1N := { l := 2, θ := false, u0 := (false, 0), u1 := (false, 3), p0 := [(false, 0), (true, 2), (false, 2), (true, 3), (false, 3)], p1 := [(false, 0), (true, 0), (false, 10), (true, 1), (false, 0)], p2 := [(false, 3), (true, 4), (false, 4), (true, 5), (false, 3)] }
lemma wZD_11_1_2_ok : ZModBlock.checkSmallZMod 11 1 2 wZD_11_1_2 = true := by decide

def wCyc11 : Witness VCyc := {
  l := 4
  θ := true
  u0 := (false, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  u1 := (false, 0, [0, 1, 0, 1, 0, 1, 0, 1, 0, 1])
  w0 := [
    (false, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (true, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (false, 2, [0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
    (true, 2, [0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
    (false, 1, [0, -1, 0, 0, 0, 0, 0, 0, 0, 0]),
    (true, 10, [2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
    (false, 10, [2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
    (true, 8, [1, 0, 0, 0, 0, 0, 0, 0, -1, 1]),
    (false, 8, [1, 0, 0, 0, 0, 0, 0, 0, -1, 1]),
    (true, 6, [1, 0, 0, 0, 0, 0, -1, 1, 0, 1]),
    (false, 6, [1, 0, 0, 0, 0, 0, -1, 1, 0, 1]),
    (true, 4, [1, 0, 0, 0, -1, 1, 0, 1, 0, 1]),
    (false, 4, [1, 0, 0, 0, -1, 1, 0, 1, 0, 1]),
    (true, 2, [1, 0, -1, 1, 0, 1, 0, 1, 0, 1]),
    (false, 2, [1, 0, -1, 1, 0, 1, 0, 1, 0, 1]),
    (true, 0, [0, 1, 0, 1, 0, 1, 0, 1, 0, 1]),
    (false, 0, [0, 1, 0, 1, 0, 1, 0, 1, 0, 1])
  ]
  w1 := [
    (false, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (true, 1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (false, 3, [0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
    (true, 3, [0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
    (false, 5, [0, 0, -1, 0, -1, 0, 0, 0, 0, 0]),
    (true, 5, [0, 0, -1, 0, -1, 0, 0, 0, 0, 0]),
    (false, 7, [0, 0, -1, 0, -1, 0, -1, 0, 0, 0]),
    (true, 7, [0, 0, -1, 0, -1, 0, -1, 0, 0, 0]),
    (false, 9, [0, 0, -1, 0, -1, 0, -1, 0, -1, 0]),
    (true, 9, [0, 0, -1, 0, -1, 0, -1, 0, -1, 0]),
    (false, 0, [1, 1, 0, 1, 0, 1, 0, 1, 0, 1]),
    (true, 0, [1, 1, 0, 1, 0, 1, 0, 1, 0, 1]),
    (false, 2, [1, 0, 0, 1, 0, 1, 0, 1, 0, 1]),
    (true, 2, [1, 0, 0, 1, 0, 1, 0, 1, 0, 1]),
    (false, 1, [-1, -1, 0, -1, 0, -1, 0, -1, 0, -1]),
    (true, 1, [-1, -1, 0, -1, 0, -1, 0, -1, 0, -1]),
    (false, 0, [0, 1, 0, 1, 0, 1, 0, 1, 0, 1])
  ]
  w2 := [
    (false, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (true, 9, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (false, 9, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (true, 10, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
    (false, 10, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
    (true, 8, [0, -1, -1, -1, -1, -1, -1, -1, -1, -1]),
    (false, 8, [0, -1, -1, -1, -1, -1, -1, -1, -1, -1]),
    (true, 6, [1, 0, 0, 0, 0, 0, 0, 0, 1, 1]),
    (false, 6, [1, 0, 0, 0, 0, 0, 0, 0, 1, 1]),
    (true, 4, [1, 0, 0, 0, 0, 0, 1, 1, 0, 1]),
    (false, 4, [1, 0, 0, 0, 0, 0, 1, 1, 0, 1]),
    (true, 2, [1, 0, 0, 0, 1, 1, 0, 1, 0, 1]),
    (false, 1, [-1, -1, -1, 0, 0, -1, 0, -1, 0, -1]),
    (true, 10, [1, 1, 1, 0, 1, 0, 1, 0, 1, 0]),
    (false, 9, [0, 0, -1, 0, -1, 0, -1, 0, -1, -1]),
    (true, 9, [0, 0, -1, 0, -1, 0, -1, 0, -1, -1]),
    (false, 0, [0, 1, 0, 1, 0, 1, 0, 1, 0, 1])
  ]
}
def certs11 : List (List ℤ × List ℤ × ℤ) := [
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], 1),
  ([0, 0, 0, 0, 0, 0, 1, -1, 1, 0], [1, 2, 2, 1, 0, 1, 2, 2, 1, 0], 1),
  ([0, 0, 0, 0, 1, -1, 1, 0, 0, 0], [-1, -1, 0, 1, 1, 0, -1, 0, 1, 1], 1),
  ([0, 0, 0, 1, -1, 0, 0, 0, 0, 0], [-1, -2, -3, -4, -5, -6, -7, -8, 2, 1], 11),
  ([0, 0, 1, -1, 0, 0, 0, 0, 0, 0], [-1, -2, -3, -4, -5, -6, -7, -8, -9, 1], 11),
  ([0, 0, 1, -1, 1, 0, 0, 0, 0, 0], [0, -1, -2, -2, -1, 0, 0, -1, -2, -1], 1),
  ([0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1),
  ([0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [-1, -1, 0, 0, 0, 0, 0, 0, 0, 0], 1),
  ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], 1),
  ([1, 0, 0, 1, 0, 1, 0, 1, 0, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 0], 1),
  ([1, 0, 1, 0, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, -1, -1, 0], 1),
  ([1, 0, 1, 0, 1, 0, 1, 0, 1, 0], [0, -1, -1, 0, 0, 0, 0, 0, 0, 0], 1),
  ([1, 0, 1, 0, 1, 0, 1, 0, 1, 1], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0], 1),
  ([1, 0, 1, 0, 1, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0], 1),
  ([1, 0, 1, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1], 1),
  ([1, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, -1, -1, -1, -1, -1, -1, -1, -1, -1], 1),
  ([1, 1, 1, 1, 1, 1, 1, 1, 0, 2], [0, 1, 2, 1, 0, 0, 1, 2, 2, 1], 1),
  ([2, 0, 1, 1, 1, 1, 1, 1, 1, 1], [1, 0, -1, -1, 0, 1, 1, 0, -1, -1], 1)
]

lemma wCyc11_struct : checkWitnessStruct (edgeCyc 11 9) wCyc11 = true := by decide
lemma wCyc11_nodup : wCyc11.allVerts.Nodup := by decide
lemma wCyc11_certs : checkCerts 11 wCyc11.allVerts certs11 = true := by decide


private lemma cases_zmod11 : ∀ x y : ZMod 11, x ≠ 0 → y ≠ 0 → x ≠ y →
    (y = 2 * x ∨ x = 2 * y ∨ y - x = 2 * (-x)) ∨
    (y = 9 * x ∨ x = 9 * y) ∨
    (y - x = 9 * (-x) ∨ -x = 9 * (y - x)) ∨
    (x - y = 9 * (-y) ∨ -y = 9 * (x - y)) := by decide

lemma solve_d11_core {Q : Type} [Group Q] [Fintype Q] (a b : Q)
    (hgen : Subgroup.closure ({a, b} : Set Q) = ⊤)
    (hodd : Odd (Nat.card Q))
    (hnc : ¬ Commute a b)
    {N : Subgroup Q} [N.Normal]
    (hN_ne : N ≠ ⊥)
    (hN_comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v)
    (hN_eq : N = commutator Q)
    (hcyc : IsCyclic (Q ⧸ N))
    (hd : Nat.card (Q ⧸ N) = 11)
    (haN : a ∉ N) (hbN : b ∉ N) (habN : a⁻¹ * b ∉ N)
    (hmin : ∀ M : Subgroup Q, M.Normal → M ≠ ⊥ → a * b * a⁻¹ * b⁻¹ ∈ M) :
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
  classical
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨e, _⟩ := ZModBlock.cyclic_quot_iso_zmod N hcyc
  let e11 : Q ⧸ N ≃* Multiplicative (ZMod 11) :=
    e.trans (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hd).toAddEquiv)
  let f : Q →* Multiplicative (ZMod 11) := e11.toMonoidHom.comp (QuotientGroup.mk' N)
  have hf_surj : Function.Surjective f := e11.surjective.comp (QuotientGroup.mk'_surjective N)
  have hf_ker : ∀ q : Q, f q = 1 ↔ q ∈ N := by
    intro q
    change e11 (QuotientGroup.mk' N q) = 1 ↔ q ∈ N
    rw [map_eq_one_iff _ e11.injective, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  have hzmod12 : ∀ (x y : ZMod 11), x ≠ 0 → y = 2 * x → ZModBlock.HaarZMod 11 x y := by
    intro x y hx0 h2
    let u : (ZMod 11)ˣ := Units.mk0 x⁻¹ (inv_ne_zero hx0)
    apply ZModBlock.haarZMod_scale u
    have hu1 : (u : ZMod 11) * x = 1 := inv_mul_cancel₀ hx0
    have hu2 : (u : ZMod 11) * y = 2 := by
      rw [h2]; calc (u : ZMod 11) * (2 * x) = 2 * ((u : ZMod 11) * x) := by ring
        _ = 2 := by rw [hu1, mul_one]
    rw [hu1, hu2]
    exact ZModBlock.lift_small_zmod 11 1 2 wZD_11_1_2 wZD_11_1_2_ok
  have hsolve_r9 : ∀ (x y : Q),
      Subgroup.closure ({x, y} : Set Q) = ⊤ → ¬ Commute x y → x ∉ N →
      (∀ M : Subgroup Q, M.Normal → M ≠ ⊥ → x * y * x⁻¹ * y⁻¹ ∈ M) →
      y * (x ^ 9)⁻¹ ∈ N → HaarGoal Q x y := by
    intro x y hgen_xy hnc_xy hxN hmin_xy hrel
    obtain ⟨⟨p, hp_prime, hp_odd, hp_ne11, hexp⟩, hxd, hprod⟩ :=
      structure_of_minimal_cyclic (by decide : Nat.Prime 11) hgen_xy hodd hnc_xy
        hN_ne hN_comm hN_eq hcyc hd hxN hmin_xy
    exact lift_cyclotomic (by decide : Nat.Prime 11) hp_prime hp_odd hp_ne11 hnc_xy
      hN_comm hd hxN hxd hexp hprod hrel wCyc11 certs11 wCyc11_struct wCyc11_nodup wCyc11_certs
  have hsolve_pair9 : ∀ (x y : Q),
      Subgroup.closure ({x, y} : Set Q) = ⊤ → ¬ Commute x y → x ∉ N → y ∉ N →
      (∀ M : Subgroup Q, M.Normal → M ≠ ⊥ → x * y * x⁻¹ * y⁻¹ ∈ M) →
      (Multiplicative.toAdd (f y) = 9 * Multiplicative.toAdd (f x) ∨
       Multiplicative.toAdd (f x) = 9 * Multiplicative.toAdd (f y)) →
      HaarGoal Q x y := by
    intro x y hgen_xy hnc_xy hxN hyN hmin_xy hrel_or
    rcases hrel_or with h3 | h4
    · have hrel : y * (x ^ 9)⁻¹ ∈ N := (hf_ker _).mp (by
        apply Multiplicative.toAdd.injective
        simp only [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_one, nsmul_eq_mul]
        linear_combination h3)
      exact hsolve_r9 x y hgen_xy hnc_xy hxN hmin_xy hrel
    · apply haarGoal_swap
      have hgen_sw : Subgroup.closure ({y, x} : Set Q) = ⊤ := by rwa [Set.pair_comm]
      have hnc_sw : ¬ Commute y x := fun h => hnc_xy h.symm
      have hmin_sw : ∀ M : Subgroup Q, M.Normal → M ≠ ⊥ → y * x * y⁻¹ * x⁻¹ ∈ M := by
        intro M hMn hMne
        have hc : x * y * x⁻¹ * y⁻¹ ∈ M := hmin_xy M hMn hMne
        have hinv : (x * y * x⁻¹ * y⁻¹)⁻¹ = y * x * y⁻¹ * x⁻¹ := by group
        rw [← hinv]; exact M.inv_mem hc
      have hrel : x * (y ^ 9)⁻¹ ∈ N := (hf_ker _).mp (by
        apply Multiplicative.toAdd.injective
        simp only [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_one, nsmul_eq_mul]
        linear_combination h4)
      exact hsolve_r9 y x hgen_sw hnc_sw hyN hmin_sw hrel
  let α : ZMod 11 := Multiplicative.toAdd (f a)
  let β : ZMod 11 := Multiplicative.toAdd (f b)
  have hα0 : α ≠ 0 := fun h => haN ((hf_ker a).mp (by simpa [α] using congrArg Multiplicative.ofAdd h))
  have hβ0 : β ≠ 0 := fun h => hbN ((hf_ker b).mp (by simpa [β] using congrArg Multiplicative.ofAdd h))
  have hαβ : α ≠ β := fun h => habN ((hf_ker (a⁻¹ * b)).mp (by
    have h1 : f a = f b := by simpa [α, β] using congrArg Multiplicative.ofAdd h
    simp [map_mul, map_inv, h1]))
  rcases cases_zmod11 α β hα0 hβ0 hαβ with hZ | hA | hB | hC
  · rcases hZ with h1 | h2 | h3
    · exact ZModBlock.haarZMod_to_exists f hf_surj (hzmod12 α β hα0 h1)
    · exact ZModBlock.haarZMod_to_exists f hf_surj
        (ZModBlock.haarZMod_of_s3 1 (by simpa [ZModBlock.s3Pair] using hzmod12 β α hβ0 h2))
    · exact ZModBlock.haarZMod_to_exists f hf_surj
        (ZModBlock.haarZMod_of_s3 2 (by simpa [ZModBlock.s3Pair] using hzmod12 (-α) (β - α) (neg_ne_zero.mpr hα0) h3))
  · exact haarGoal_to_exists (hsolve_pair9 a b hgen hnc haN hbN hmin hA)
  · apply haarGoal_to_exists
    apply haarGoal_shift

    have hgen_sh1 : Subgroup.closure ({a⁻¹, a⁻¹ * b} : Set Q) = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      intro z hz; rcases hz with hz | hz
      · rw [hz]
        have h1 : a⁻¹ ∈ Subgroup.closure ({a⁻¹, a⁻¹ * b} : Set Q) := Subgroup.subset_closure (Or.inl rfl)
        simpa using Subgroup.inv_mem _ h1
      · rw [hz]
        have h1 : a⁻¹ ∈ Subgroup.closure ({a⁻¹, a⁻¹ * b} : Set Q) := Subgroup.subset_closure (Or.inl rfl)
        have h2 : a⁻¹ * b ∈ Subgroup.closure ({a⁻¹, a⁻¹ * b} : Set Q) := Subgroup.subset_closure (Or.inr rfl)
        have h3 := Subgroup.mul_mem _ (Subgroup.inv_mem _ h1) h2
        simpa using h3
    have hnc_sh1 : ¬ Commute a⁻¹ (a⁻¹ * b) := by
      intro h; apply hnc
      have h1 : a⁻¹ * (a⁻¹ * b) = (a⁻¹ * b) * a⁻¹ := h.eq
      have h2 : a⁻¹ * b = b * a⁻¹ := by simpa [mul_assoc] using h1
      change a * b = b * a
      calc a * b = a * (b * a⁻¹) * a := by group
        _ = a * (a⁻¹ * b) * a := by rw [← h2]
        _ = b * a := by group
    have hx'N_sh1 : a⁻¹ ∉ N := fun h => haN (by simpa using N.inv_mem h)
    have hy'N_sh1 : a⁻¹ * b ∉ N := habN
    have hmin_sh1 : ∀ M : Subgroup Q, M.Normal → M ≠ ⊥ → a⁻¹ * (a⁻¹ * b) * (a⁻¹)⁻¹ * (a⁻¹ * b)⁻¹ ∈ M := by
      intro M hMn hMne
      have hc : a * b * a⁻¹ * b⁻¹ ∈ M := hmin M hMn hMne
      have heq : a⁻¹ * (a⁻¹ * b) * (a⁻¹)⁻¹ * (a⁻¹ * b)⁻¹ = (a⁻¹ * a⁻¹) * (a * b * a⁻¹ * b⁻¹)⁻¹ * (a⁻¹ * a⁻¹)⁻¹ := by group
      rw [heq]
      exact Subgroup.Normal.conj_mem hMn _ (M.inv_mem hc) (a⁻¹ * a⁻¹)

    refine hsolve_pair9 a⁻¹ (a⁻¹ * b) hgen_sh1 hnc_sh1 hx'N_sh1 hy'N_sh1 hmin_sh1 ?_
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]
    change (-α + β = 9 * -α ∨ -α = 9 * (-α + β))
    rcases hB with h1 | h2
    · left; linear_combination h1
    · right; linear_combination h2
  · apply haarGoal_to_exists
    apply haarGoal_swap
    have hgen_sw : Subgroup.closure ({b, a} : Set Q) = ⊤ := by rwa [Set.pair_comm]
    have hnc_sw : ¬ Commute b a := fun h => hnc h.symm
    have hbaN : b⁻¹ * a ∉ N := fun h => habN (by
      have hinv : (b⁻¹ * a)⁻¹ = a⁻¹ * b := by group
      rw [← hinv]; exact N.inv_mem h)
    have hmin_sw : ∀ M : Subgroup Q, M.Normal → M ≠ ⊥ → b * a * b⁻¹ * a⁻¹ ∈ M := by
      intro M hMn hMne
      have hc : a * b * a⁻¹ * b⁻¹ ∈ M := hmin M hMn hMne
      have hinv : (a * b * a⁻¹ * b⁻¹)⁻¹ = b * a * b⁻¹ * a⁻¹ := by group
      rw [← hinv]; exact M.inv_mem hc
    apply haarGoal_shift

    have hgen_sh2 : Subgroup.closure ({b⁻¹, b⁻¹ * a} : Set Q) = ⊤ := by
      rw [eq_top_iff, ← hgen_sw, Subgroup.closure_le]
      intro z hz; rcases hz with hz | hz
      · rw [hz]
        have h1 : b⁻¹ ∈ Subgroup.closure ({b⁻¹, b⁻¹ * a} : Set Q) := Subgroup.subset_closure (Or.inl rfl)
        simpa using Subgroup.inv_mem _ h1
      · rw [hz]
        have h1 : b⁻¹ ∈ Subgroup.closure ({b⁻¹, b⁻¹ * a} : Set Q) := Subgroup.subset_closure (Or.inl rfl)
        have h2 : b⁻¹ * a ∈ Subgroup.closure ({b⁻¹, b⁻¹ * a} : Set Q) := Subgroup.subset_closure (Or.inr rfl)
        have h3 := Subgroup.mul_mem _ (Subgroup.inv_mem _ h1) h2
        simpa using h3
    have hnc_sh2 : ¬ Commute b⁻¹ (b⁻¹ * a) := by
      intro h; apply hnc_sw
      have h1 : b⁻¹ * (b⁻¹ * a) = (b⁻¹ * a) * b⁻¹ := h.eq
      have h2 : b⁻¹ * a = a * b⁻¹ := by simpa [mul_assoc] using h1
      change b * a = a * b
      calc b * a = b * (a * b⁻¹) * b := by group
        _ = b * (b⁻¹ * a) * b := by rw [← h2]
        _ = a * b := by group
    have hx'N_sh2 : b⁻¹ ∉ N := fun h => hbN (by simpa using N.inv_mem h)
    have hy'N_sh2 : b⁻¹ * a ∉ N := hbaN
    have hmin_sh2 : ∀ M : Subgroup Q, M.Normal → M ≠ ⊥ → b⁻¹ * (b⁻¹ * a) * (b⁻¹)⁻¹ * (b⁻¹ * a)⁻¹ ∈ M := by
      intro M hMn hMne
      have hc : b * a * b⁻¹ * a⁻¹ ∈ M := hmin_sw M hMn hMne
      have heq : b⁻¹ * (b⁻¹ * a) * (b⁻¹)⁻¹ * (b⁻¹ * a)⁻¹ = (b⁻¹ * b⁻¹) * (b * a * b⁻¹ * a⁻¹)⁻¹ * (b⁻¹ * b⁻¹)⁻¹ := by group
      rw [heq]
      exact Subgroup.Normal.conj_mem hMn _ (M.inv_mem hc) (b⁻¹ * b⁻¹)

    refine hsolve_pair9 b⁻¹ (b⁻¹ * a) hgen_sh2 hnc_sh2 hx'N_sh2 hy'N_sh2 hmin_sh2 ?_
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]
    change (-β + α = 9 * -β ∨ -β = 9 * (-β + α))
    rcases hC with h1 | h2
    · left; linear_combination h1
    · right; linear_combination h2


theorem main :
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
        W e i = W d j → e = d ∧ i = j) := by
  intro Q _ _ a b hgen hodd hnc hexN hmin _ _
  obtain ⟨N, hN_norm, hN_ne, hN_comm, hcyc, hd, haN, hbN, habN⟩ := hexN
  have : N.Normal := hN_norm
  exact reduce_to_comm_d5 hgen hodd hcyc hd haN hbN habN (fun hN_eq =>
    solve_d11_core a b hgen hodd hnc hN_ne hN_comm hN_eq hcyc hd haN hbN habN hmin)

end D11Proof

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := D11Proof.main
