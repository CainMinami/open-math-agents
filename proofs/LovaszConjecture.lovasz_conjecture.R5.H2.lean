import OMAReductions.R_LovaszConjecture_lovasz_conjecture_R5
import Mathlib.Tactic

-- Proof of LovaszConjecture.lovasz_conjecture.R5.H2:
-- Dirac (1952) dense Hamiltonian-path theorem: every connected graph on Fin n (3 <= n)
-- with n <= 2 * G.degree v for all v has a Hamiltonian path, via maximum-length chain
-- rotation and cycle-extension.

open SimpleGraph Finset LovaszConjecture
open scoped Classical

private lemma walkOfChain_h2 {V : Type*} (G : SimpleGraph V) :
    ∀ (L : List V), L ≠ [] → L.IsChain G.Adj →
      ∃ (a b : V) (p : G.Walk a b), p.support = L
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => ⟨a, a, Walk.nil, rfl⟩
  | a :: b :: t, _, hch => by
      rw [List.isChain_cons_cons] at hch
      obtain ⟨b', c, p, hp⟩ := walkOfChain_h2 G (b :: t) (by simp) hch.2
      have hbb' : b' = b := by
        have hhead := congrArg List.head? hp
        rw [← Walk.cons_tail_support p] at hhead
        exact Option.some.inj hhead
      subst hbb'
      exact ⟨a, c, Walk.cons hch.1 p, by simp [Walk.support_cons, hp]⟩

private lemma hasHamiltonianPath_of_chain_h2 {n : ℕ} (G : SimpleGraph (Fin n))
    (L : List (Fin n)) (hne : L ≠ []) (hnodup : L.Nodup)
    (hchain : L.IsChain G.Adj) (hlen : L.length = n) :
    HasHamiltonianPath G := by
  obtain ⟨a, b, p, hp⟩ := walkOfChain_h2 G L hne hchain
  have hmem : ∀ v : Fin n, v ∈ L := by
    have hcard : L.toFinset.card = n := by
      rw [List.toFinset_card_of_nodup hnodup, hlen]
    have huniv : L.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hcard)
    intro v
    exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ v)
  refine ⟨a, b, p, ?_⟩
  intro v
  rw [hp, List.Nodup.count hnodup, if_pos (hmem v)]

private lemma isChain_reverse_h2 {V : Type*} (G : SimpleGraph V)
    {L : List V} (hch : L.IsChain G.Adj) : L.reverse.IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hch ⊢
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hstep := hch (L.length - 1 - (i + 1)) (by omega)
  have heq : L.length - 1 - (i + 1) + 1 = L.length - 1 - i := by omega
  simpa [heq] using hstep.symm

private lemma isChain_take_h2 {V : Type*} (G : SimpleGraph V)
    {L : List V} (hch : L.IsChain G.Adj) (k : ℕ) : (L.take k).IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hch ⊢
  intro i hi
  rw [List.length_take] at hi
  rw [List.getElem_take, List.getElem_take]
  exact hch i (by omega)

private lemma isChain_drop_h2 {V : Type*} (G : SimpleGraph V)
    {L : List V} (hch : L.IsChain G.Adj) (k : ℕ) : (L.drop k).IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hch ⊢
  intro i hi
  rw [List.length_drop] at hi
  rw [List.getElem_drop, List.getElem_drop]
  have hstep := hch (k + i) (by omega)
  have heq : k + i + 1 = k + (i + 1) := by omega
  simpa [heq] using hstep

private lemma isChain_append_h2 {V : Type*} (G : SimpleGraph V)
    {L₁ L₂ : List V} (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ [])
    (hc₁ : L₁.IsChain G.Adj) (hc₂ : L₂.IsChain G.Adj)
    (hlink : G.Adj (L₁.getLast h₁) (L₂.head h₂)) :
    (L₁ ++ L₂).IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hc₁ hc₂ ⊢
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < L₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact hc₁ i hlt
  · by_cases heq : i + 1 = L₁.length
    · have hleft : (L₁ ++ L₂)[i] = L₁.getLast h₁ := by
        rw [List.getElem_append_left (by omega)]
        simp [List.getLast_eq_getElem, show i = L₁.length - 1 by omega]
      have hright : (L₁ ++ L₂)[i + 1] = L₂.head h₂ := by
        rw [List.getElem_append_right (by omega)]
        have h0 : i + 1 - L₁.length = 0 := by omega
        simp [List.head_eq_getElem, h0]
      rw [hleft, hright]
      exact hlink
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hstep := hc₂ (i - L₁.length) (by omega)
      have hidx : i + 1 - L₁.length = i - L₁.length + 1 := by omega
      simpa [hidx] using hstep

private lemma exists_max_chain_h2 {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    ∃ L : List (Fin n), L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ L' : List (Fin n), L'.Nodup → L'.IsChain G.Adj → L'.length ≤ L.length := by
  have hbound : ∀ L : List (Fin n), L.Nodup → L.length ≤ n := by
    intro L hnd
    have h1 := List.toFinset_card_of_nodup hnd
    have h2 : L.toFinset.card ≤ n := by simpa using Finset.card_le_univ L.toFinset
    omega
  let P : ℕ → Prop := fun k => ∃ L : List (Fin n), L.length = k ∧ L.Nodup ∧ L.IsChain G.Adj
  have hP1 : P 1 := ⟨[⟨0, by omega⟩], rfl, by simp, by simp⟩
  let S := (Finset.range (n + 1)).filter fun k => P k
  have h1mem : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP1⟩
  obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image S id ⟨1, h1mem⟩
  obtain ⟨_, ⟨L, hlen, hnd, hch⟩⟩ := Finset.mem_filter.mp hkS
  have hkpos : 1 ≤ k := hkmax 1 h1mem
  have hne : L ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  refine ⟨L, hne, hnd, hch, fun L' hnd' hch' => ?_⟩
  have hle := hbound L' hnd'
  have hjS : L'.length ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), ⟨L', rfl, hnd', hch'⟩⟩
  rw [hlen]
  exact hkmax L'.length hjS

private lemma exists_boundary_edge_h2 {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (L : List (Fin n)) (hne : L ≠ []) (hnot_all : ∃ z : Fin n, z ∉ L) :
    ∃ x ∈ L, ∃ y : Fin n, y ∉ L ∧ G.Adj x y := by
  obtain ⟨z, hz⟩ := hnot_all
  obtain ⟨p⟩ := hconn (L.head hne) z
  suffices hwalk : ∀ {a b : Fin n} (q : G.Walk a b), a ∈ L → b ∉ L →
      ∃ x ∈ L, ∃ y : Fin n, y ∉ L ∧ G.Adj x y by
    exact hwalk p (List.head_mem hne) hz
  intro a b q
  induction q with
  | nil => intro ha hna; exact absurd ha hna
  | @cons u v w huv q' ih =>
    intro hu hnw
    by_cases hv : v ∈ L
    · exact ih hv hnw
    · exact ⟨u, hu, v, hv, huv⟩

theorem OMA.solution : OMA.R_LovaszConjecture_lovasz_conjecture_R5.H2 := by
  intro n G hn hconn _ hdirac
  obtain ⟨L, hne, hnd, hch, hmax⟩ := exists_max_chain_h2 (by omega) G
  have hlen_le_n : L.length ≤ n := by
    have h1 := List.toFinset_card_of_nodup hnd
    have h2 : L.toFinset.card ≤ n := by simpa using Finset.card_le_univ L.toFinset
    omega
  by_cases hlen_eq : L.length = n
  · exact hasHamiltonianPath_of_chain_h2 G L hne hnd hch hlen_eq
  · exfalso
    have hm_lt : L.length < n := by omega
    -- First show 2 <= L.length (since every vertex has degree >= 2)
    have hdeg_ge_2 : ∀ v : Fin n, 2 ≤ G.degree v := fun v => by have := hdirac v; omega
    have hm_ge_2 : 2 ≤ L.length := by
      let v : Fin n := ⟨0, by omega⟩
      have hpos : 0 < (G.neighborFinset v).card := by
        rw [G.card_neighborFinset_eq_degree]
        have := hdeg_ge_2 v
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      have hvw : G.Adj v w := (mem_neighborFinset G v w).mp hw
      have hnd2 : ([v, w] : List (Fin n)).Nodup := by simp [G.ne_of_adj hvw]
      have hch2 : ([v, w] : List (Fin n)).IsChain G.Adj := by simp [hvw]
      exact hmax [v, w] hnd2 hch2
    let m := L.length
    have hm_def : m = L.length := rfl
    let a : Fin n := L[0]'(by omega)
    let b : Fin n := L[m - 1]'(by omega)
    have hhead_nbr : ∀ w : Fin n, G.Adj a w → w ∈ L := by
      intro w hadj
      by_contra hnot
      have hnd' : (w :: L).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
      have hch' : (w :: L).IsChain G.Adj := by
        cases hL : L with
        | nil => exact absurd hL hne
        | cons x t =>
          rw [List.isChain_cons_cons]
          rw [hL] at hch
          have ha : a = x := by simp [a, hL]
          rw [ha] at hadj
          exact ⟨hadj.symm, hch⟩
      have hm := hmax (w :: L) hnd' hch'
      simp at hm
    have hlast_nbr : ∀ w : Fin n, G.Adj b w → w ∈ L := by
      intro w hadj
      by_contra hnot
      have hnd' : (L ++ [w]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton w, fun x hx y hy => ?_⟩
        rw [List.mem_singleton.mp hy]
        intro hEq; rw [hEq] at hx; exact hnot hx
      have hbl : L.getLast hne = b := by simp [b, List.getLast_eq_getElem, hm_def]
      have hch' : (L ++ [w]).IsChain G.Adj :=
        isChain_append_h2 G hne (by simp) hch (by simp) (by rw [hbl]; exact hadj)
      have hm := hmax (L ++ [w]) hnd' hch'
      simp at hm
    -- Build index sets A, B ⊆ Fin (m - 1)
    let A : Finset (Fin (m - 1)) := Finset.univ.filter fun i => G.Adj a (L[i.1 + 1]'(by omega))
    let B : Finset (Fin (m - 1)) := Finset.univ.filter fun i => G.Adj b (L[i.1]'(by omega))
    have hA_card : A.card = G.degree a := by
      symm
      change (G.neighborFinset a).card = A.card
      refine Finset.card_bij
        (fun w hw => ⟨L.idxOf w - 1, by
          have hmem := hhead_nbr w ((mem_neighborFinset G a w).mp hw)
          have hidx_lt := List.idxOf_lt_length_of_mem hmem
          omega⟩) ?_ ?_ ?_
      · intro w hw
        have hadj : G.Adj a w := (mem_neighborFinset G a w).mp hw
        have hmem := hhead_nbr w hadj
        have hidx_lt := List.idxOf_lt_length_of_mem hmem
        have hidx_pos : 0 < L.idxOf w := by
          by_contra h0
          have h0' : L.idxOf w = 0 := by omega
          have hget : L[0]'(by omega) = w := by
            have := List.getElem_idxOf hidx_lt
            simpa [h0'] using this
          exact G.ne_of_adj hadj hget
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        have hget : L[L.idxOf w - 1 + 1]'(by omega) = w := by
          have h1 : L.idxOf w - 1 + 1 = L.idxOf w := by omega
          simp [h1]
        rwa [hget]
      · intro w₁ hw₁ w₂ hw₂ h
        have hmem₁ := hhead_nbr w₁ ((mem_neighborFinset G a w₁).mp hw₁)
        have hmem₂ := hhead_nbr w₂ ((mem_neighborFinset G a w₂).mp hw₂)
        have hlt₁ := List.idxOf_lt_length_of_mem hmem₁
        have hlt₂ := List.idxOf_lt_length_of_mem hmem₂
        have hpos₁ : 0 < L.idxOf w₁ := by
          by_contra h0; have h0' : L.idxOf w₁ = 0 := by omega
          exact G.ne_of_adj ((mem_neighborFinset G a w₁).mp hw₁) (by simpa [h0'] using List.getElem_idxOf hlt₁)
        have hpos₂ : 0 < L.idxOf w₂ := by
          by_contra h0; have h0' : L.idxOf w₂ = 0 := by omega
          exact G.ne_of_adj ((mem_neighborFinset G a w₂).mp hw₂) (by simpa [h0'] using List.getElem_idxOf hlt₂)
        have hv : L.idxOf w₁ - 1 = L.idxOf w₂ - 1 := congrArg Fin.val h
        have heq : L.idxOf w₁ = L.idxOf w₂ := by omega
        have hg₁ := List.getElem_idxOf hlt₁
        have hg₂ := List.getElem_idxOf hlt₂
        rw [← hg₁, ← hg₂]
        congr 1
      · intro i hi
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        let w := L[i.1 + 1]'(by omega)
        refine ⟨w, (mem_neighborFinset G a w).mpr hi, ?_⟩
        apply Fin.ext
        dsimp only
        have hidx : L.idxOf w = i.1 + 1 := List.Nodup.idxOf_getElem hnd (i.1 + 1) (by omega)
        omega
    have hB_card : B.card = G.degree b := by
      symm
      change (G.neighborFinset b).card = B.card
      refine Finset.card_bij
        (fun w hw => ⟨L.idxOf w, by
          have hadj := (mem_neighborFinset G b w).mp hw
          have hmem := hlast_nbr w hadj
          have hidx_lt := List.idxOf_lt_length_of_mem hmem
          have hne_last : L.idxOf w ≠ m - 1 := by
            intro heq
            have hget : b = w := by
              have := List.getElem_idxOf hidx_lt
              simpa [b, heq] using this
            exact G.ne_of_adj hadj hget
          omega⟩) ?_ ?_ ?_
      · intro w hw
        have hadj := (mem_neighborFinset G b w).mp hw
        have hmem := hlast_nbr w hadj
        have hidx_lt := List.idxOf_lt_length_of_mem hmem
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        have hget : L[L.idxOf w]'(by omega) = w := List.getElem_idxOf hidx_lt
        rwa [hget]
      · intro w₁ hw₁ w₂ hw₂ h
        have hmem₁ := hlast_nbr w₁ ((mem_neighborFinset G b w₁).mp hw₁)
        have hmem₂ := hlast_nbr w₂ ((mem_neighborFinset G b w₂).mp hw₂)
        have hlt₁ := List.idxOf_lt_length_of_mem hmem₁
        have hlt₂ := List.idxOf_lt_length_of_mem hmem₂
        have heq : L.idxOf w₁ = L.idxOf w₂ := congrArg Fin.val h
        have hg₁ := List.getElem_idxOf hlt₁
        have hg₂ := List.getElem_idxOf hlt₂
        rw [← hg₁, ← hg₂]
        congr 1
      · intro i hi
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        let w := L[i.1]'(by omega)
        refine ⟨w, (mem_neighborFinset G b w).mpr hi, ?_⟩
        apply Fin.ext
        exact List.Nodup.idxOf_getElem hnd i.1 (by omega)
    -- Pigeonhole: A ∩ B is nonempty
    have hinter_nonempty : (A ∩ B).Nonempty := by
      apply Finset.card_pos.mp
      have hinc := Finset.card_union_add_card_inter A B
      have hunion : (A ∪ B).card ≤ m - 1 := by
        simpa using Finset.card_le_univ (A ∪ B)
      have ha_dir := hdirac a
      have hb_dir := hdirac b
      rw [hA_card, hB_card] at hinc
      omega
    obtain ⟨i, hiAB⟩ := hinter_nonempty
    obtain ⟨hiA, hiB⟩ := Finset.mem_inter.mp hiAB
    have hadj_a : G.Adj a (L[i.1 + 1]'(by omega)) := (Finset.mem_filter.mp hiA).2
    have hadj_b : G.Adj b (L[i.1]'(by omega)) := (Finset.mem_filter.mp hiB).2
    -- Build the cyclic chain C = (L.take (i + 1)) ++ (L.drop (i + 1)).reverse
    let L₁ := L.take (i.1 + 1)
    let L₂ := (L.drop (i.1 + 1)).reverse
    let C := L₁ ++ L₂
    have hL₁_ne : L₁ ≠ [] := by
      intro h
      have hlen : (L.take (i.1 + 1)).length = 0 := by simpa [L₁] using congrArg List.length h
      rw [List.length_take, Nat.min_eq_left (by omega)] at hlen
      omega
    have hL₂_ne : L₂ ≠ [] := by
      intro h; have := congrArg List.length h; simp [L₂] at this; omega
    have hC_ne : C ≠ [] := by simp [C, hL₁_ne]
    have hC_perm : C.Perm L := by
      have h1 : L₁ ++ L.drop (i.1 + 1) = L := List.take_append_drop (i.1 + 1) L
      have h2 : L₂.Perm (L.drop (i.1 + 1)) := List.reverse_perm _
      exact (List.Perm.append_left L₁ h2).trans (by rw [h1])
    have hC_nd : C.Nodup := hC_perm.nodup_iff.mpr hnd
    have hC_len : C.length = m := hC_perm.length_eq
    have hL₁_last : L₁.getLast hL₁_ne = L[i.1]'(by omega) := by
      simp [L₁, List.getLast_eq_getElem, List.length_take, Nat.min_eq_left (by omega : i.1 + 1 ≤ L.length)]
    have hL₂_head : L₂.head hL₂_ne = b := by
      have hdrop_ne : L.drop (i.1 + 1) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have h1 : L₂.head hL₂_ne = (L.drop (i.1 + 1)).getLast hdrop_ne := List.head_reverse _
      rw [h1, List.getLast_eq_getElem, List.getElem_drop]
      dsimp only [b]
      congr 1
      rw [List.length_drop]
      omega
    have hC_ch : C.IsChain G.Adj :=
      isChain_append_h2 G hL₁_ne hL₂_ne (isChain_take_h2 G hch _)
        (isChain_reverse_h2 G (isChain_drop_h2 G hch _))
        (by rw [hL₁_last, hL₂_head]; exact hadj_b.symm)
    have hC_head : C.head hC_ne = a := by
      rw [List.head_append_of_ne_nil hL₁_ne, List.head_eq_getElem]
      simp [L₁, a]
    have hC_last : C.getLast hC_ne = L[i.1 + 1]'(by omega) := by
      rw [List.getLast_append_of_ne_nil _ hL₂_ne]
      have hdrop_ne : L.drop (i.1 + 1) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have h1 : L₂.getLast hL₂_ne = (L.drop (i.1 + 1)).head hdrop_ne := List.getLast_reverse _
      rw [h1, List.head_eq_getElem, List.getElem_drop]
    have hC_cyc : G.Adj (C.getLast hC_ne) (C.head hC_ne) := by
      rw [hC_last, hC_head]; exact hadj_a.symm
    -- Find a boundary edge (x ∈ C, y ∉ C) and extend a rotation of C by y!
    have hnot_all_C : ∃ z : Fin n, z ∉ C := by
      by_contra hall
      push Not at hall
      have huniv : C.toFinset = Finset.univ := by ext x; simp [hall x]
      have h1 := List.toFinset_card_of_nodup hC_nd
      rw [huniv, Finset.card_univ, Fintype.card_fin] at h1
      omega
    obtain ⟨x, hxC, y, hyC, hxy⟩ := exists_boundary_edge_h2 G hconn C hC_ne hnot_all_C
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxC
    -- Split C at idx + 1: R = C.drop (idx + 1) ++ C.take (idx + 1) has getLast = C[idx]!
    let R := C.drop (idx + 1) ++ C.take (idx + 1)
    have hR_perm : R.Perm C :=
      (List.perm_append_comm).trans (by rw [List.take_append_drop])
    have hR_nd : R.Nodup := hR_perm.nodup_iff.mpr hC_nd
    have hR_len : R.length = m := hR_perm.length_eq.trans hC_len
    have hR_ne : R ≠ [] := by intro h; rw [h] at hR_len; simp at hR_len; omega
    have hR_ch : R.IsChain G.Adj := by
      by_cases hlast : idx + 1 = C.length
      · have hR_eq : R = C := by
          simp [R, hlast]
        rw [hR_eq]; exact hC_ch
      · have hd_ne : C.drop (idx + 1) ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        have ht_ne : C.take (idx + 1) ≠ [] := by
          intro h; have := congrArg List.length h; rw [List.length_take] at this; simp at this; exact hC_ne this
        have hd_last : (C.drop (idx + 1)).getLast hd_ne = C.getLast hC_ne := by
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
          congr 1; rw [List.length_drop]; omega
        have ht_head : (C.take (idx + 1)).head ht_ne = C.head hC_ne := by
          rw [List.head_eq_getElem, List.head_eq_getElem, List.getElem_take]
        exact isChain_append_h2 G hd_ne ht_ne (isChain_drop_h2 G hC_ch _) (isChain_take_h2 G hC_ch _)
          (by rw [hd_last, ht_head]; exact hC_cyc)
    have hR_last : R.getLast hR_ne = C[idx] := by
      have ht_ne : C.take (idx + 1) ≠ [] := by
        intro h; have := congrArg List.length h; rw [List.length_take] at this; simp at this; exact hC_ne this
      rw [List.getLast_append_of_ne_nil _ ht_ne, List.getLast_eq_getElem, List.getElem_take]
      congr 1
      rw [List.length_take, Nat.min_eq_left (by omega)]
      omega
    have hyR : y ∉ R := fun h => hyC (hR_perm.mem_iff.mp h)
    have hRy_nd : (R ++ [y]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hR_nd, List.nodup_singleton y, fun u hu v hv => ?_⟩
      rw [List.mem_singleton.mp hv]
      intro hEq; rw [hEq] at hu; exact hyR hu
    have hRy_ch : (R ++ [y]).IsChain G.Adj :=
      isChain_append_h2 G hR_ne (by simp) hR_ch (by simp) (by rw [hR_last]; exact hxy)
    have hcontra := hmax (R ++ [y]) hRy_nd hRy_ch
    rw [List.length_append, List.length_singleton, hR_len] at hcontra
    omega
