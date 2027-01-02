import OMAReductions.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R1_H2_R1
-- Step Erdos556.erdos_556.variants.benevides_skokan_large_even.R2.H1.R1.H2.R1.H2
-- Credit: @dito94
-- Same statement as the merged step Erdos556.erdos_556.variants.benevides_skokan_large_even.R1.H3.R1.H2; its proof is reused here with the namespace renamed.
import Mathlib

/-!
# Unbalanced EC3 absorption: the exact R1.H3 statement

Credit: @fqlx for the three graph lemmas, the H3 correction, and integration.
This reuses the conditional reduction proposed by @tgg6956g2z-bot in PR14987.
Its original H3 omits the necessary hypothesis `12 * Q.card ≤ A.card`.
Here that hypothesis is added and proved at the reduction's call site from
`Q ⊆ M` and the existing bound `12 * M.card ≤ A''.card`.

The dense-join proof reuses accepted R2 helpers by @abduljaleel and accepted
R2.H2 Hall absorption by @steveDOTdigital (PR7465).
The closure development is extracted from the accepted odd-cycle proof by
@hananzlt (PR7761, commit df069abd4765cd0d5ad58f4161be516d73c3c6f5),
which reuses plby/lean-proofs commit8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
The original Shuhao Song and Yury Kudryashov copyright notices are retained.
This proves the EC3 absorption input, not the full large-even-cycle theorem.
-/

/-
Copyright (c) 2024 Shuhao Song. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shuhao Song, Yury Kudryashov
-/
/-
Copyright (c) 2024 Shuhao Song. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shuhao Song
-/

/-
# Dense bipartite cycle with a bounded exceptional set

Credit: @fqlx for the interface and proof of the final lemma.
The cycle embedding is copied from accepted R2 (credit: @abduljaleel).
The Hall absorption helpers are copied from accepted R2.H2
(credit: @steveDOTdigital), with their mathematics unchanged.
The H1 statement is from PR14987 (credit: @tgg6956g2z-bot).
-/

/-
Matching-spliced dense bipartite cycle, the exact H2 proposed in PR14987.
The matching edges are kept as two-vertex segments. Hall's theorem assigns
the opposite part to the cyclic gaps between all segments.
Credit: @fqlx.
-/

section
open SimpleGraph Finset

namespace MatchingSplice

/- Cycle construction for a cyclic sequence of singleton and two-vertex path segments.
New proof for the EC3 matching-absorption step of Erdos556, developed by @fqlx. -/
open Fin.NatCast in
theorem cycle_of_slots {V : Type*} (G : SimpleGraph V)
    {b k : ℕ} (hb : 2 ≤ b) (hk : k ≤ b) (x y z : Fin b ↪ V)
    (hxy : ∀ i j, j.val < k → x i ≠ y j)
    (hxz : ∀ i j, x i ≠ z j)
    (hyz : ∀ i j, y i ≠ z j)
    (hsame : ∀ i, k ≤ i.val → x i = y i)
    (hmatch : ∀ i, i.val < k → G.Adj (x i) (y i))
    (hdouble : ∀ i, G.Adj (y i) (z i))
    (hnext : ∀ i, G.Adj (z i) (x (finRotate b i))) :
    cycleGraph (2 * b + k) ⊑ G := by
  have : NeZero b := ⟨by omega⟩
  have : NeZero (2 * b + k) := ⟨by omega⟩
  let s (i : Fin b) : List V := if i.val < k then [x i, y i, z i] else [x i, z i]
  have hh (i) : (s i).head? = some (x i) := by dsimp [s]; split <;> rfl
  have hl (i) : (s i).getLast? = some (z i) := by dsimp [s]; split <;> rfl
  have hc (i) : (s i).IsChain G.Adj := by
    dsimp [s]
    split <;> rename_i h
    · simp [hmatch i h, hdouble i]
    · simp [hsame i (not_lt.1 h), hdouble i]
  have hm (i v) (h : v ∈ s i) : v = x i ∨ i.val < k ∧ v = y i ∨ v = z i := by
    dsimp [s] at h
    split at h <;> simp at h <;> tauto
  let L := (List.ofFn s).flatten
  have hlen : L.length = 2 * b + k := by
    have e (i : Fin b) : (s i).length = 2 + if i.val < k then 1 else 0 := by
      dsimp [s]; split <;> rfl
    simp [L, Function.comp_def, e, List.sum_ofFn, sum_add_distrib, Fin.card_filter_val_lt, hk]
    omega
  have hnd : L.Nodup := by
    rw [List.nodup_flatten, List.forall_mem_ofFn_iff, List.pairwise_ofFn]
    refine ⟨fun i => ?_, fun i j hij v h1 h2 => ?_⟩
    · dsimp [s]
      split <;> rename_i h
      · simp [hxy i i h, hxz, hyz]
      · simp [hxz]
    · rcases hm i v h1 with rfl | ⟨hi, rfl⟩ | rfl <;> rcases hm j _ h2 with h | ⟨hj, h⟩ | h
      · exact hij.ne (x.injective h)
      · exact hxy i j hj h
      · exact hxz i j h
      · exact hxy j i hi h.symm
      · exact hij.ne (y.injective h)
      · exact hyz i j h
      · exact hxz j i h.symm
      · exact hyz j i h.symm
      · exact hij.ne (z.injective h)
  have hch : (L ++ L).IsChain G.Adj := by
    have e : (List.ofFn fun i : Fin (b + b) => s (i.val : Fin b)).flatten = L ++ L := by
      simp [List.ofFn_add, L]
    rw [← e, List.isChain_flatten, List.forall_mem_ofFn_iff, List.isChain_ofFn]
    · refine ⟨fun i => hc _, fun i hi => ?_⟩
      simpa [hh, hl] using hnext _
    · simp [← List.head?_eq_none_iff, hh]
  let f (a : Fin (2 * b + k)) := L[a.val]'(by have := a.isLt; omega)
  refine ⟨⟨⟨f, ?_⟩, fun a c h => Fin.ext (hnd.getElem_inj_iff.1 h)⟩⟩
  have step (a c : Fin (2 * b + k)) (h : (c - a).val = 1) : G.Adj (f a) (f c) := by
    have e := congrArg Fin.val (sub_add_cancel c a)
    rw [Fin.val_add, h, add_comm] at e
    have := hch.getElem a.val (by simp [hlen]; omega)
    rw [List.getElem_append_left (by have := a.isLt; omega)] at this
    convert this using 1
    rcases Nat.lt_or_ge (a.val+1) L.length with h' | h'
    · rw [List.getElem_append_left h']
      simp only [f, ← e, Nat.mod_eq_of_lt (hlen ▸ h')]
    · rw [List.getElem_append_right h']
      simp only [f, ← e, show a.val+1 = 2*b+k by omega, Nat.mod_self, hlen, Nat.sub_self]
  intro a c h
  rcases cycleGraph_adj'.1 h with h | h
  exacts [(step c a h).symm, step a c h]

end MatchingSplice

theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R1_H2_R1.H2 := by
  classical
  intro m d G _ A B hm hd hmd hAB hb hb' hsize hBA hAb hM
  generalize hk : 2*(m-B.card) = k at hM
  obtain ⟨u,v,hu,hv,huv,hdisj⟩ := hM
  have h2k : k+k ≤ B.card+k := by omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (B.card+k)) (β := A) (by simp; omega)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ Fin.castLE h2k)
    (fun i => (⟨Fin.append u v i, Fin.addCases (fun i => by rw [Fin.append_left]; exact (huv i).1) (fun i => by rw [Fin.append_right]; exact (huv i).2.1) i⟩ : A))
    (e.injective.comp (Fin.castLE_injective _))
    (fun i j h => Fin.append_injective_iff.2 ⟨hu,hv,hdisj⟩ (congrArg Subtype.val h))
  let p := (e.trans σ.toEmbedding).trans (Function.Embedding.subtype _)
  have hp (i) : p (Fin.castLE h2k i) = Fin.append u v i := congrArg Subtype.val (hσ i)
  have pA (i) : p i ∈ A := (σ (e i)).2
  let x : Fin B.card ↪ Fin (4*m) := ⟨fun i => p ⟨if i.val < k then i.val else i.val+k, by split <;> omega⟩,
    fun i j h => Fin.ext (by
      have := congrArg Fin.val (p.injective h)
      dsimp at this
      split_ifs at this <;> omega)⟩
  let y : Fin B.card ↪ Fin (4*m) := ⟨fun i => p ⟨i.val+k, by omega⟩,
    fun i j h => Fin.ext (by simpa using p.injective h)⟩
  have hxy (i j : Fin B.card) (hj : j.val < k) : x i ≠ y j := by
    intro h
    have := congrArg Fin.val (p.injective h)
    dsimp at this
    split_ifs at this <;> omega
  have same (i : Fin B.card) (hi : k ≤ i.val) : x i = y i := congrArg p (Fin.ext (if_neg hi.not_gt))
  have hedge (i : Fin B.card) (hi : i.val < k) : G.Adj (x i) (y i) := by
    have hu' : x i = u ⟨i,hi⟩ :=
      (congrArg p (Fin.ext (if_pos hi))).trans ((hp (Fin.castAdd k ⟨i,hi⟩)).trans (Fin.append_left ..))
    have hv' : y i = v ⟨i,hi⟩ :=
      (congrArg p (Fin.ext (add_comm ..))).trans ((hp (Fin.natAdd k ⟨i,hi⟩)).trans (Fin.append_right ..))
    rw [hu',hv']
    exact (huv _).2.2
  let t (i : Fin B.card) := B.filter fun z => G.Adj (y i) z ∧ G.Adj (x (finRotate _ i)) z
  have column (z) (hz : z ∈ B) (w : Fin B.card → Fin (4*m)) (hw : Function.Injective w) (hwA : ∀ i, w i ∈ A) :
      (univ.filter fun i => ¬G.Adj (w i) z).card ≤ d :=
    (card_le_card_of_injOn w (t := A.filter fun a => ¬G.Adj z a)
      (fun i hi => by simpa [hwA, G.adj_comm] using hi) hw.injOn).trans (hBA z hz)
  have hall (s : Finset (Fin B.card)) : s.card ≤ (s.biUnion t).card := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    by_cases hs : s.card ≤ 2*d
    · have row := card_filter_add_card_filter_not (s := B) fun z => G.Adj (y i) z ∧ G.Adj (x (finRotate _ i)) z
      simp only [not_and_or, filter_or] at row
      have := card_union_le (B.filter fun z => ¬G.Adj (y i) z) (B.filter fun z => ¬G.Adj (x (finRotate _ i)) z)
      have := hAb (y i) (pA _)
      have := hAb (x (finRotate _ i)) (pA _)
      have := card_le_card (subset_biUnion_of_mem t hi)
      dsimp [t] at this ⊢
      omega
    · refine (show s.card ≤ B.card by simpa using card_le_univ s).trans (card_le_card fun z hz => ?_)
      by_contra hnot
      have h1 := column z hz y y.injective (fun i => pA _)
      have h2 := column z hz _ (x.injective.comp (finRotate _).injective) (fun i => pA _)
      have : s ⊆ (univ.filter fun j => ¬G.Adj (y j) z) ∪ univ.filter fun j => ¬G.Adj (x (finRotate _ j)) z := by
        intro j hj
        simp only [mem_union, mem_filter, mem_univ, true_and, ← not_and_or]
        exact fun h => hnot (mem_biUnion.2 ⟨j,hj,mem_filter.2 ⟨hz,h⟩⟩)
      have := (card_le_card this).trans (card_union_le ..)
      dsimp at h2
      omega
  obtain ⟨z,hz,hzt⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).1 hall
  have hzt i := mem_filter.1 (hzt i)
  rw [show 2*m = 2*B.card+k by omega]
  exact MatchingSplice.cycle_of_slots G (by omega) (by omega) x y ⟨z,hz⟩ hxy
    (fun i j (h : x i = z j) => disjoint_left.1 hAB (pA _) (h ▸ (hzt j).1))
    (fun i j (h : y i = z j) => disjoint_left.1 hAB (pA _) (h ▸ (hzt j).1))
    same hedge (fun i => (hzt i).2.1) (fun i => (hzt i).2.2.symm)

end
