import FormalConjectures.Wikipedia.LovaszConjecture
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

-- Reduction LovaszConjecture.lovasz_conjecture.R5 of Lovasz's conjecture (1970)
-- Concrete Fin n reduction with unconditional regularity, unconditional elimination of
-- n <= 2 and d <= 2 (all cycles), Abelian-transitive / Abelian Cayley subgoal (H1),
-- Dirac dense subgoal n <= 2 * d (H2), and sparse non-abelian open core n >= 8 (H3).

namespace OMA.R_LovaszConjecture_lovasz_conjecture_R5

open SimpleGraph Finset LovaszConjecture
open scoped Classical

private lemma iso_degree_lc {A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph A) (H : SimpleGraph B) (f : G ≃g H) (v : A) :
    G.degree v = H.degree (f v) := by
  simp only [SimpleGraph.degree]
  refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
  · intro x hx
    rw [mem_neighborFinset] at hx ⊢
    exact f.map_rel_iff.mpr hx
  · intro x _ y _ hxy
    exact f.injective hxy
  · intro y hy
    rw [mem_neighborFinset] at hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    rw [mem_neighborFinset]
    have h1 : H.Adj (f v) (f (f.symm y)) := by simpa using hy
    exact f.map_rel_iff.mp h1

private lemma regular_of_vertexTransitive {n : ℕ} (G : SimpleGraph (Fin n))
    (htrans : IsVertexTransitive G) (u v : Fin n) :
    G.degree u = G.degree v := by
  obtain ⟨φ, hφ⟩ := htrans u v
  rw [← hφ]
  exact iso_degree_lc G G φ u

private lemma walkOfChain_exists {V : Type*} (G : SimpleGraph V) :
    ∀ (L : List V) (hne : L ≠ []), L.IsChain G.Adj →
      ∃ (a b : V) (p : G.Walk a b), p.support = L
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => ⟨a, a, Walk.nil, rfl⟩
  | a :: b :: t, _, hch => by
      rw [List.isChain_cons_cons] at hch
      obtain ⟨b', c, p, hp⟩ := walkOfChain_exists G (b :: t) (by simp) hch.2
      have hbb' : b' = b := by
        have hhead := congrArg List.head? hp
        rw [← Walk.cons_tail_support p] at hhead
        exact Option.some.inj hhead
      subst hbb'
      exact ⟨a, c, Walk.cons hch.1 p, by simp [Walk.support_cons, hp]⟩

private lemma hasHamiltonianPath_of_chain {n : ℕ} (G : SimpleGraph (Fin n))
    (L : List (Fin n)) (hne : L ≠ []) (hnodup : L.Nodup)
    (hchain : L.IsChain G.Adj) (hlen : L.length = n) :
    HasHamiltonianPath G := by
  obtain ⟨a, b, p, hp⟩ := walkOfChain_exists G L hne hchain
  have hmem : ∀ v : Fin n, v ∈ L := by
    have hcard : L.toFinset.card = (Finset.univ : Finset (Fin n)).card := by
      rw [List.toFinset_card_of_nodup hnodup, Finset.card_univ, Fintype.card_fin, hlen]
    have huniv : L.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hcard.trans (by simp))
    intro v
    exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ v)
  refine ⟨a, b, p, ?_⟩
  intro v
  rw [hp, List.Nodup.count hnodup, if_pos (hmem v)]

private lemma isChain_reverse_of_symm {V : Type*} (G : SimpleGraph V) :
    ∀ {L : List V}, L.IsChain G.Adj → L.reverse.IsChain G.Adj := by
  intro L hch
  rw [List.isChain_iff_getElem] at hch ⊢
  intro i hi
  have hlen : L.reverse.length = L.length := List.length_reverse
  rw [hlen] at hi
  have h1 : i < L.reverse.length := by omega
  have h2 : i + 1 < L.reverse.length := by omega
  rw [List.getElem_reverse, List.getElem_reverse]
  have idx_lt : L.length - 1 - (i + 1) + 1 < L.length := by omega
  have hstep := hch (L.length - 1 - (i + 1)) idx_lt
  have heq : L.length - 1 - (i + 1) + 1 = L.length - 1 - i := by omega
  simpa [heq] using hstep.symm

private lemma isChain_append_singleton {V : Type*} {G : SimpleGraph V}
    {L : List V} (hne : L ≠ []) (hch : L.IsChain G.Adj) {w : V}
    (hadj : G.Adj (L.getLast hne) w) :
    (L ++ [w]).IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hch ⊢
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i + 1 < L.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact hch i hlt
  · have hi_eq : i = L.length - 1 := by omega
    have h1 : (L ++ [w])[i] = L.getLast hne := by
      rw [List.getElem_append_left (by omega)]
      simp [List.getLast_eq_getElem, hi_eq]
    have h2 : (L ++ [w])[i + 1] = w := by
      rw [List.getElem_append_right (by omega)]
      have h0 : i + 1 - L.length = 0 := by omega
      simp [h0]
    rw [h1, h2]
    exact hadj

private lemma exists_max_chain {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    ∃ L : List (Fin n), L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ L' : List (Fin n), L'.Nodup → L'.IsChain G.Adj → L'.length ≤ L.length := by
  have hbound : ∀ L : List (Fin n), L.Nodup → L.length ≤ n := by
    intro L hnd
    have h1 := List.toFinset_card_of_nodup hnd
    have h2 : L.toFinset.card ≤ n := by
      simpa using Finset.card_le_univ L.toFinset
    omega
  let P : ℕ → Prop := fun k => ∃ L : List (Fin n), L.length = k ∧ L.Nodup ∧ L.IsChain G.Adj
  have hP1 : P 1 := ⟨[⟨0, by omega⟩], rfl, by simp, by simp⟩
  have hPmax : ∃ k ≤ n, P k ∧ ∀ j, P j → j ≤ k := by
    let S := (Finset.range (n + 1)).filter fun k => P k
    have h1mem : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP1⟩
    obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image S id ⟨1, h1mem⟩
    obtain ⟨hkr, hPk⟩ := Finset.mem_filter.mp hkS
    refine ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr), hPk, fun j hPj => ?_⟩
    obtain ⟨L', rfl, hnd', hch'⟩ := hPj
    have hle := hbound L' hnd'
    have hjS : L'.length ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ⟨L', rfl, hnd', hch'⟩⟩
    exact hkmax L'.length hjS
  obtain ⟨k, _, ⟨L, hlen, hnd, hch⟩, hkmax⟩ := hPmax
  have hkpos : 1 ≤ k := hkmax 1 hP1
  have hne : L ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  exact ⟨L, hne, hnd, hch, fun L' hnd' hch' => by rw [hlen]; exact hkmax L'.length ⟨L', rfl, hnd', hch'⟩⟩

private lemma exists_boundary_edge {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (L : List (Fin n)) (hne : L ≠ []) (hnot_all : ∃ z : Fin n, z ∉ L) :
    ∃ x ∈ L, ∃ y : Fin n, y ∉ L ∧ G.Adj x y := by
  obtain ⟨z, hz⟩ := hnot_all
  have hhead_mem : L.head hne ∈ L := List.head_mem hne
  obtain ⟨p⟩ := hconn (L.head hne) z
  suffices hwalk : ∀ {a b : Fin n} (q : G.Walk a b), a ∈ L → b ∉ L →
      ∃ x ∈ L, ∃ y : Fin n, y ∉ L ∧ G.Adj x y by
    exact hwalk p hhead_mem hz
  intro a b q
  induction q with
  | nil => intro ha hna; exact absurd ha hna
  | @cons u v w huv q' ih =>
    intro hu hnw
    by_cases hv : v ∈ L
    · exact ih hv hnw
    · exact ⟨u, hu, v, hv, huv⟩

private lemma hamPath_of_two_regular {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (hdeg2 : ∀ v : Fin n, G.degree v = 2) :
    HasHamiltonianPath G := by
  obtain ⟨L, hne, hnd, hch, hmax⟩ := exists_max_chain (by omega) G
  have hlen_ge_3 : 3 ≤ L.length := by
    -- Pick any vertex v, its 2 distinct neighbors form a 3-vertex chain u - v - w
    let v : Fin n := ⟨0, by omega⟩
    obtain ⟨u, w, huw, hN⟩ := Finset.card_eq_two.mp (hdeg2 v)
    have huv : G.Adj u v := ((mem_neighborFinset G v u).mp (by rw [hN]; simp)).symm
    have hvw : G.Adj v w := (mem_neighborFinset G v w).mp (by rw [hN]; simp)
    have huv_ne : u ≠ v := G.ne_of_adj huv
    have hvw_ne : v ≠ w := G.ne_of_adj hvw
    have hnd3 : ([u, v, w] : List (Fin n)).Nodup := by
      simp [huv_ne, huw, hvw_ne]
    have hch3 : ([u, v, w] : List (Fin n)).IsChain G.Adj := by
      simp [huv, hvw]
    exact hmax [u, v, w] hnd3 hch3
  have hlen_eq : L.length = n := by
    by_contra hlt_ne
    have hle_n : L.length ≤ n := by
      have h1 := List.toFinset_card_of_nodup hnd
      have h2 : L.toFinset.card ≤ n := by simpa using Finset.card_le_univ L.toFinset
      omega
    have hlt : L.length < n := by omega
    have hnot_all : ∃ z : Fin n, z ∉ L := by
      by_contra hall
      push Not at hall
      have huniv : L.toFinset = Finset.univ := by
        ext x; simp [hall x]
      have h1 := List.toFinset_card_of_nodup hnd
      rw [huniv, Finset.card_univ, Fintype.card_fin] at h1
      omega
    -- Every neighbor of L[0] and L[L.length - 1] must lie in L
    have hhead_nbr : ∀ w : Fin n, G.Adj L[0] w → w ∈ L := by
      intro w hadj
      by_contra hnot
      have hnd' : (w :: L).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
      have hch' : (w :: L).IsChain G.Adj := by
        cases hL : L with
        | nil => exact absurd hL hne
        | cons a t =>
          rw [List.isChain_cons_cons]
          rw [hL] at hch
          have ha : L[0] = a := by simp [hL]
          rw [ha] at hadj
          exact ⟨hadj.symm, hch⟩
      have hm := hmax (w :: L) hnd' hch'
      simp at hm
    have hlast_nbr : ∀ w : Fin n, G.Adj (L.getLast hne) w → w ∈ L := by
      intro w hadj
      by_contra hnot
      have hnd' : (L ++ [w]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton w, fun x hx y hy => ?_⟩
        rw [List.mem_singleton.mp hy]
        intro hEq; rw [hEq] at hx; exact hnot hx
      have hch' := isChain_append_singleton hne hch hadj
      have hm := hmax (L ++ [w]) hnd' hch'
      simp at hm
    -- Every interior vertex L[i] (0 < i < L.length - 1) has both its neighbors L[i-1], L[i+1] in L
    have hint_nbr : ∀ (i : ℕ) (hi1 : 0 < i) (hi2 : i + 1 < L.length) (w : Fin n),
        G.Adj L[i] w → w ∈ L := by
      intro i hi1 hi2 w hadj
      have hch_idx := List.isChain_iff_getElem.mp hch
      have hprev : G.Adj L[i - 1] L[i] := by
        have h := hch_idx (i - 1) (by omega)
        have heq : i - 1 + 1 = i := by omega
        simpa [heq] using h
      have hnext : G.Adj L[i] L[i + 1] := hch_idx i hi2
      have hne_pn : L[i - 1] ≠ L[i + 1] := by
        intro heq
        have hidx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨i + 1, by omega⟩) heq)
        dsimp only at hidx
        omega
      have hsub : ({L[i - 1], L[i + 1]} : Finset (Fin n)) ⊆ G.neighborFinset L[i] := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact hprev.symm
        · exact hnext
      have heqN : G.neighborFinset L[i] = {L[i - 1], L[i + 1]} :=
        (Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_pair hne_pn]
          have h2 : (G.neighborFinset L[i]).card = 2 := hdeg2 L[i]
          omega)).symm
      have hwmem : w ∈ ({L[i - 1], L[i + 1]} : Finset (Fin n)) := by
        rw [← heqN, mem_neighborFinset]; exact hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
      rcases hwmem with rfl | rfl <;> exact List.getElem_mem _
    obtain ⟨x, hxL, y, hyL, hxy⟩ := exists_boundary_edge G hconn L hne hnot_all
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxL
    by_cases hi0 : i = 0
    · subst hi0; exact hyL (hhead_nbr y hxy)
    · by_cases hilast : i + 1 = L.length
      · have hgl : L[i] = L.getLast hne := by simp [List.getLast_eq_getElem, show i = L.length - 1 by omega]
        rw [hgl] at hxy
        exact hyL (hlast_nbr y hxy)
      · exact hyL (hint_nbr i (by omega) (by omega) y hxy)
  exact hasHamiltonianPath_of_chain G L hne hnd hch hlen_eq

private lemma hasHamiltonianPath_congr {A B : Type*} [DecidableEq A] [DecidableEq B]
    {G : SimpleGraph A} {H : SimpleGraph B} (f : G ≃g H)
    (hG : HasHamiltonianPath G) : HasHamiltonianPath H := by
  obtain ⟨a, b, p, hp⟩ := hG
  refine ⟨f a, f b, p.map f.toHom, ?_⟩
  intro w
  rw [Walk.support_map]
  have hw : w = f.toHom (f.symm w) := (f.apply_symm_apply w).symm
  have hinj : Function.Injective f.toHom := f.injective
  rw [hw, List.count_map_of_injective _ _ hinj]
  exact hp (f.symm w)

private lemma exists_adj_of_reachable_ne {V : Type*} {G : SimpleGraph V} {a b : V}
    (h : G.Reachable a b) (hne : a ≠ b) : ∃ w, G.Adj a w := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ => exact ⟨_, hadj⟩

private lemma isVertexTransitive_congr {A B : Type*}
    {G : SimpleGraph A} {H : SimpleGraph B} (f : G ≃g H)
    (hG : IsVertexTransitive G) : IsVertexTransitive H := by
  intro u v
  obtain ⟨φ, hφ⟩ := hG (f.symm u) (f.symm v)
  refine ⟨(f.symm.trans φ).trans f, ?_⟩
  simp [hφ]

/-- Abelian-transitive / Abelian Cayley theorem: every finite connected graph on `Fin n`
(`3 <= n`) invariant under translation by a finite abelian group `A ≃ Fin n` (covering
all finite abelian Cayley graphs, circulant graphs, hypercubes, tori, and prime-order
vertex-transitive graphs) has a Hamiltonian path. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    3 ≤ n →
    G.Connected →
    (∃ (A : Type) (_ : AddCommGroup A) (e : A ≃ Fin n),
      ∀ a b c : A, G.Adj (e b) (e c) → G.Adj (e (a + b)) (e (a + c))) →
    HasHamiltonianPath G

/-- Dirac (1952) dense vertex-transitive theorem: every connected vertex-transitive graph
on `Fin n` (`3 <= n`) with `n <= 2 * G.degree v` for all `v` has a Hamiltonian path. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    3 ≤ n →
    G.Connected →
    IsVertexTransitive G →
    (∀ v : Fin n, n ≤ 2 * G.degree v) →
    HasHamiltonianPath G

/-- Open core of Lovasz's conjecture: connected vertex-transitive graphs on `Fin n`
(`8 <= n`) with degree `3 <= d` and `2 * d < n`, admitting no transitive abelian group
translation action. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    8 ≤ n →
    G.Connected →
    IsVertexTransitive G →
    (∀ v : Fin n, 3 ≤ G.degree v ∧ 2 * G.degree v < n) →
    ¬ (∃ (A : Type) (_ : AddCommGroup A) (e : A ≃ Fin n),
      ∀ a b c : A, G.Adj (e b) (e c) → G.Adj (e (a + b)) (e (a + c))) →
    HasHamiltonianPath G

theorem main : H1 → H2 → H3 → type_of% @LovaszConjecture.lovasz_conjecture := by
  intro h1 h2 h3 V _ _ G _ hconn htrans
  have solve_fin : ∀ (n : ℕ) (G' : SimpleGraph (Fin n)),
      G'.Connected → IsVertexTransitive G' → HasHamiltonianPath G' := by
    intro n G' hconn' htrans'
    have hnpos : 1 ≤ n := by
      have hne := hconn'.nonempty
      have hpos : 0 < n := by simpa using Fintype.card_pos_iff.mpr hne
      omega
    by_cases hn1 : n = 1
    · subst hn1
      exact lovasz_conjecture.variants.subsingleton G'
    · by_cases hn2 : n = 2
      · subst hn2
        have h01 : G'.Adj 0 1 := by
          obtain ⟨w, h0w⟩ := exists_adj_of_reachable_ne (hconn' (0 : Fin 2) 1) (by decide)
          have hw1 : w = 1 := by
            have hne := G'.ne_of_adj h0w
            fin_cases w <;> simp_all
          rwa [hw1] at h0w
        exact hasHamiltonianPath_of_chain G' [0, 1] (by simp) (by decide) (by simp [h01]) rfl
      · have hn3 : 3 ≤ n := by omega
        let v0 : Fin n := ⟨0, by omega⟩
        let d := G'.degree v0
        have hreg : ∀ v : Fin n, G'.degree v = d := fun v => regular_of_vertexTransitive G' htrans' v v0
        have hd_pos : 1 ≤ d := by
          let v1 : Fin n := ⟨1, by omega⟩
          have h01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega
          obtain ⟨w, h0w⟩ := exists_adj_of_reachable_ne (hconn' v0 v1) h01
          have hmem : w ∈ G'.neighborFinset v0 := (mem_neighborFinset G' v0 w).mpr h0w
          exact Finset.card_pos.mpr ⟨w, hmem⟩
        have hd2 : 2 ≤ d := by
          by_contra hdlt
          have hd1 : d = 1 := by omega
          have hdeg1 : ∀ v : Fin n, G'.degree v = 1 := fun v => (hreg v).trans hd1
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by change 0 < G'.degree v0; omega : 0 < (G'.neighborFinset v0).card)
          have h0w : G'.Adj v0 w := (mem_neighborFinset G' v0 w).mp hw
          have hz_ex : ∃ z : Fin n, z ≠ v0 ∧ z ≠ w := by
            have hcard_lt : ({v0, w} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
              rw [Finset.card_univ, Fintype.card_fin]
              exact (Finset.card_le_two).trans_lt (by omega)
            obtain ⟨z, _, hznot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hznot
            exact ⟨z, hznot.1, hznot.2⟩
          obtain ⟨z, hzv0, hzw⟩ := hz_ex
          obtain ⟨p, hp_path⟩ := (hconn' v0 z).exists_isPath
          cases p with
          | nil => exact hzv0 rfl
          | @cons _ x _ h0x p' =>
            have hxw : x = w := by
              have hN0 : G'.neighborFinset v0 = {w} :=
                (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hw)
                  (by rw [Finset.card_singleton]; change G'.degree v0 ≤ 1; omega)).symm
              have hxmem : x ∈ ({w} : Finset (Fin n)) := by
                rw [← hN0, mem_neighborFinset]; exact h0x
              exact Finset.mem_singleton.mp hxmem
            subst hxw
            cases p' with
            | nil => exact hzw rfl
            | @cons _ y _ hxy p'' =>
              have hyv0 : y ≠ v0 := by
                have hnd := hp_path.support_nodup
                rw [Walk.support_cons, List.nodup_cons] at hnd
                intro hy; subst hy
                exact hnd.1 (by simp [Walk.support_cons])
              have hsub : ({v0, y} : Finset (Fin n)) ⊆ G'.neighborFinset x := by
                intro t ht
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rw [mem_neighborFinset]
                rcases ht with rfl | rfl
                · exact h0x.symm
                · exact hxy
              have hle := Finset.card_le_card hsub
              rw [Finset.card_pair hyv0.symm] at hle
              have hx1 := hdeg1 x
              change 2 ≤ G'.degree x at hle
              omega
        by_cases hdeq2 : d = 2
        · exact hamPath_of_two_regular hn3 G' hconn' (fun v => (hreg v).trans hdeq2)
        · have hd3 : 3 ≤ d := by omega
          by_cases hdense : n ≤ 2 * d
          · exact h2 n G' hn3 hconn' htrans' (fun v => by rw [hreg v]; exact hdense)
          · by_cases hab : ∃ (A : Type) (_ : AddCommGroup A) (e : A ≃ Fin n),
                ∀ a b c : A, G'.Adj (e b) (e c) → G'.Adj (e (a + b)) (e (a + c))
            · exact h1 n G' hn3 hconn' hab
            · have hn7 : 7 ≤ n := by omega
              have hn8 : 8 ≤ n := by
                by_contra hlt8
                have hn7eq : n = 7 := by omega
                have hd3eq : d = 3 := by omega
                have hsum : ∑ v : Fin n, G'.degree v = n * d := by
                  rw [Finset.sum_congr rfl (fun v _ => hreg v), Finset.sum_const,
                    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
                have h2e := G'.sum_degrees_eq_twice_card_edges
                rw [hsum] at h2e
                have hnd21 : n * d = 21 := by rw [hn7eq, hd3eq]
                omega
              exact h3 n G' hn8 hconn' htrans' (fun v => by rw [hreg v]; omega) hab
  let n := Fintype.card V
  let eV : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := SimpleGraph.comap eV.symm G
  let hGG' : G ≃g G' := { toEquiv := eV, map_rel_iff' := by intro a b; simp [G'] }
  have hconn' : G'.Connected := by
    have : Nonempty V := hconn.nonempty
    have hne : Nonempty (Fin n) := ⟨eV (Classical.arbitrary V)⟩
    exact {
      preconnected := fun x y => by
        have hr := (hconn (eV.symm x) (eV.symm y)).map hGG'.toHom
        have hx : hGG'.toHom (eV.symm x) = x := eV.apply_symm_apply x
        have hy : hGG'.toHom (eV.symm y) = y := eV.apply_symm_apply y
        rwa [hx, hy] at hr
      nonempty := hne
    }
  have htrans' : IsVertexTransitive G' := isVertexTransitive_congr hGG' htrans
  exact hasHamiltonianPath_congr hGG'.symm (solve_fin n G' hconn' htrans')

end OMA.R_LovaszConjecture_lovasz_conjecture_R5
