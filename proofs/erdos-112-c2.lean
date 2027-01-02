import OMAStatements.S_erdos_112_c2
import Mathlib

/-!
Proof of erdos-112-c2. Source of the argument: F. Ihringer, D. Rajendraprasad, T. Weinert, New bounds on the
Ramsey number r(I_m, L_n), Discrete Math. 344 (2021), 112268, https://arxiv.org/abs/1707.09556
(induction for the bound n ^ 2 - n + 3, and the extremal graphs on 14 and 22 vertices); the extremal graph on
8 vertices is Bermond's.

Let R be the adjacency relation (in either direction) of a digraph without a transitive triangle. The out-neighbours
of a vertex are pairwise non-adjacent, and so are its in-neighbours. Let S be a set of vertices without an
independent set of m + 1 elements. For v in S the set S consists of v, two independent sets A, B of at most m
elements each (the neighbours of v), and the set J of non-neighbours, which has no independent set of m elements.
With M the maximal size for m, this gives card S ≤ 1 + 2 m + M. If equality holds, all degrees are 2 m and
card J = M. Every vertex of J has a neighbour in A, and every u in A has at most two private neighbours in J; so at
least 2 (M - m) edges join A and J, and the same holds for B. If e is a lower bound for the degree sum of a set of M
vertices without independent m-set, then 4 (M - m) + e ≤ 2 m M, which is false for M = m ^ 2 - m + 2 and the values
e = 32 (m = 3), e = 75 (m = 4), e = (2 m - 3) M (m ≥ 5).
-/

namespace OMA.E112c2

open Finset

variable {V : Type} [DecidableEq V] {R : V → V → Prop} [DecidableRel R]

/-- No two members of `T` are related. -/
def Indep (R : V → V → Prop) (T : Finset V) : Prop := ∀ u ∈ T, ∀ v ∈ T, ¬ R u v

/-- Every independent subset of `S` has fewer than `m` elements. -/
def Free (R : V → V → Prop) (m : ℕ) (S : Finset V) : Prop :=
  ∀ T : Finset V, T ⊆ S → Indep R T → T.card < m

/-- The neighbours of `v` in `S`. -/
def N (R : V → V → Prop) [DecidableRel R] (S : Finset V) (v : V) : Finset V := S.filter (fun w => R v w)

/-- The non-neighbours of `v` in `S`. -/
def J (R : V → V → Prop) [DecidableRel R] (S : Finset V) (v : V) : Finset V :=
  S.filter (fun w => w ≠ v ∧ ¬ R v w)

/-- The neighbourhoods are unions of two independent sets. -/
def Loc (R : V → V → Prop) : Prop :=
  ∀ v, ∃ p : V → Prop, ∀ x y, R v x → R v y → (p x ↔ p y) → ¬ R x y

/-- The relation is symmetric and irreflexive. -/
structure Graph (R : V → V → Prop) : Prop where
  symm : ∀ x y, R x y → R y x
  irr : ∀ x, ¬ R x x

theorem card_split (hG : Graph R) {S : Finset V} {v : V} (hv : v ∈ S) :
    S.card = 1 + (N R S v).card + (J R S v).card := by
  have h1 : S = insert v (N R S v ∪ J R S v) := by
    ext w
    simp only [N, J, mem_insert, mem_union, mem_filter]
    by_cases hw : w = v
    · subst hw; simp [hv]
    · by_cases hr : R v w <;> simp [hw, hr]
  have h2 : v ∉ N R S v ∪ J R S v := by
    simp [N, J, hG.irr]
  have h3 : Disjoint (N R S v) (J R S v) := by
    rw [Finset.disjoint_left]
    intro w h h'
    simp only [N, J, mem_filter] at h h'
    exact h'.2.2 h.2
  have h4 := congrArg Finset.card h1
  rw [card_insert_of_notMem h2, card_union_of_disjoint h3] at h4
  omega

theorem nbr (hL : Loc R) (S : Finset V) (v : V) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = N R S v ∧ Indep R A ∧ Indep R B := by
  classical
  obtain ⟨p, hp⟩ := hL v
  refine ⟨(N R S v).filter p, (N R S v).filter (fun x => ¬ p x), disjoint_filter_filter_not _ _ _,
    filter_union_filter_not_eq _ _, ?_, ?_⟩
  · intro x hx y hy
    simp only [N, mem_filter] at hx hy
    exact hp x y hx.1.2 hy.1.2 (by simp [hx.2, hy.2])
  · intro x hx y hy
    simp only [N, mem_filter] at hx hy
    exact hp x y hx.1.2 hy.1.2 (by simp [hx.2, hy.2])

theorem J_free (hG : Graph R) {m : ℕ} {S : Finset V} (hS : Free R (m + 1) S) {v : V} (hv : v ∈ S) :
    Free R m (J R S v) := by
  intro T hT hI
  have hvT : v ∉ T := fun h => by
    have := hT h
    simp [J] at this
  have h := hS (insert v T) ?_ ?_
  · rw [card_insert_of_notMem hvT] at h
    omega
  · intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact hv
    · exact (mem_filter.mp (hT hw)).1
  · intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact hG.irr _ hxy
    · exact (mem_filter.mp (hT hy')).2.2 hxy
    · exact (mem_filter.mp (hT hx')).2.2 (hG.symm _ _ hxy)
    · exact hI x hx' y hy' hxy

theorem nbr_card (hL : Loc R) {m : ℕ} {S : Finset V} (hS : Free R (m + 1) S) (v : V) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = N R S v ∧ Indep R A ∧ Indep R B ∧ A ⊆ S ∧ B ⊆ S ∧
      A.card + B.card = (N R S v).card ∧ A.card ≤ m ∧ B.card ≤ m := by
  obtain ⟨A, B, hd, hu, hA, hB⟩ := nbr hL S v
  have hAS : A ⊆ S := fun x hx => by
    have : x ∈ N R S v := hu ▸ mem_union_left _ hx
    exact (mem_filter.mp this).1
  have hBS : B ⊆ S := fun x hx => by
    have : x ∈ N R S v := hu ▸ mem_union_right _ hx
    exact (mem_filter.mp this).1
  refine ⟨A, B, hd, hu, hA, hB, hAS, hBS, ?_, ?_, ?_⟩
  · rw [← hu, card_union_of_disjoint hd]
  · have := hS A hAS hA; omega
  · have := hS B hBS hB; omega

theorem N_le (hL : Loc R) {m : ℕ} {S : Finset V} (hS : Free R (m + 1) S) (v : V) :
    (N R S v).card ≤ 2 * m := by
  obtain ⟨A, B, -, -, -, -, -, -, h, hA, hB⟩ := nbr_card hL hS v
  omega

theorem basic_step (hG : Graph R) (hL : Loc R) {m M : ℕ}
    (hU : ∀ S : Finset V, Free R m S → S.card ≤ M) {S : Finset V} (hS : Free R (m + 1) S) :
    S.card ≤ 1 + 2 * m + M := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp
  have h1 := card_split hG hv
  have h2 := N_le hL hS v
  have h3 := hU _ (J_free hG hS hv)
  omega

theorem U1 (hG : Graph R) (S : Finset V) (hS : Free R 1 S) : S.card ≤ 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp
  have := hS {v} (by simpa using hv) (by
    intro x hx y hy
    rw [mem_singleton] at hx hy
    subst hx; subst hy
    exact hG.irr _)
  simp at this

theorem U2 (hG : Graph R) (hL : Loc R) (S : Finset V) (hS : Free R 2 S) : S.card ≤ 3 :=
  basic_step hG hL (U1 hG) hS

theorem U3 (hG : Graph R) (hL : Loc R) (S : Finset V) (hS : Free R 3 S) : S.card ≤ 8 :=
  basic_step hG hL (U2 hG hL) hS

/-- Degree sums: if all degrees are at least `d`. -/
theorem sum_ge {S T : Finset V} {d : ℕ} (h : ∀ x ∈ T, d ≤ (N R S x).card) :
    d * T.card ≤ ∑ x ∈ T, (N R S x).card := by
  have := Finset.card_nsmul_le_sum T (fun x => (N R S x).card) d h
  simpa [mul_comm] using this

theorem deg_ge (hG : Graph R) {m M : ℕ}
    (hU : ∀ S : Finset V, Free R m S → S.card ≤ M) {S : Finset V} (hS : Free R (m + 1) S) :
    ∀ x ∈ S, S.card - 1 - M ≤ (N R S x).card := by
  intro x hx
  have h1 := card_split hG hx
  have h3 := hU _ (J_free hG hS hx)
  omega

/-- The union of an independent set `B` and an independent set `T` without edges between them. -/
theorem indep_union (hG : Graph R) {B T : Finset V} (hB : Indep R B) (hT : Indep R T)
    (h : ∀ x ∈ T, ∀ b ∈ B, ¬ R x b) : Indep R (B ∪ T) := by
  intro x hx y hy hxy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact hB x hx y hy hxy
  · exact h y hy x hx (hG.symm _ _ hxy)
  · exact h x hx y hy hxy
  · exact hT x hx y hy hxy

/-- The private neighbour lemma. -/
theorem priv (hG : Graph R) (hL : Loc R) {m : ℕ} {S A I : Finset V} (hS : Free R (m + 1) S)
    (hAS : A ⊆ S) (hIS : I ⊆ S) (hd : Disjoint A I) (hA : Indep R A) (hAm : A.card = m) :
    2 * I.card ≤ ∑ x ∈ I, (N R A x).card + 2 * m := by
  have hdis : ∀ x ∈ I, x ∉ A := fun x hx hx' => (Finset.disjoint_left.mp hd) hx' hx
  -- every vertex of I has a neighbour in A
  have hne : ∀ x ∈ I, 1 ≤ (N R A x).card := by
    intro x hx
    by_contra hcon
    have h0 : N R A x = ∅ := by
      rw [← Finset.card_eq_zero]; omega
    have hno : ∀ b ∈ A, ¬ R x b := fun b hb hr => by
      have : b ∈ N R A x := mem_filter.mpr ⟨hb, hr⟩
      rw [h0] at this
      simp at this
    have h1 := hS (A ∪ {x}) (union_subset hAS (by simpa using hIS hx))
      (indep_union hG hA (by
        intro a ha b hb
        rw [mem_singleton] at ha hb
        subst ha; subst hb
        exact hG.irr _) (by
        intro a ha b hb
        rw [mem_singleton] at ha
        subst ha
        exact hno b hb))
    rw [card_union_of_disjoint (by simpa using hdis x hx), card_singleton] at h1
    omega
  -- private neighbours
  have hP : ∀ u ∈ A, (I.filter (fun x => N R A x = {u})).card ≤ 2 := by
    intro u hu
    have hadj : ∀ x ∈ I.filter (fun x => N R A x = {u}), R x u := by
      intro x hx
      have : u ∈ N R A x := by rw [(mem_filter.mp hx).2]; simp
      exact (mem_filter.mp this).2
    have huP : u ∉ I.filter (fun x => N R A x = {u}) := fun h => hG.irr _ (hadj u h)
    have hF : Free R 2 (insert u (I.filter (fun x => N R A x = {u}))) := by
      intro T hT hTI
      by_contra hcon
      by_cases huT : u ∈ T
      · have hsub : T ⊆ {u} := by
          intro y hy
          rcases mem_insert.mp (hT hy) with rfl | hy'
          · simp
          · exact absurd (hadj y hy') (hTI y hy u huT)
        have := card_le_card hsub
        rw [card_singleton] at this
        omega
      · have hTP : ∀ y ∈ T, y ∈ I ∧ N R A y = {u} := by
          intro y hy
          rcases mem_insert.mp (hT hy) with rfl | hy'
          · exact absurd hy huT
          · exact mem_filter.mp hy'
        have h1 := hS (A.erase u ∪ T)
          (union_subset ((erase_subset _ _).trans hAS) (fun y hy => hIS (hTP y hy).1))
          (indep_union hG (fun x hx y hy => hA x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)) hTI (by
            intro x hx b hb hr
            have : b ∈ N R A x := mem_filter.mpr ⟨mem_of_mem_erase hb, hr⟩
            rw [(hTP x hx).2, mem_singleton] at this
            exact (ne_of_mem_erase hb) this))
        have hdj : Disjoint (A.erase u) T := by
          rw [Finset.disjoint_left]
          intro y hy hy'
          exact hdis y (hTP y hy').1 (mem_of_mem_erase hy)
        rw [card_union_of_disjoint hdj, card_erase_of_mem hu] at h1
        have : 1 ≤ A.card := card_pos.mpr ⟨u, hu⟩
        omega
    have h2 := U2 hG hL _ hF
    rw [card_insert_of_notMem huP] at h2
    omega
  have hpt : ∀ x ∈ I, 2 ≤ (N R A x).card + (A.filter (fun u => N R A x = {u})).card := by
    intro x hx
    have h1 := hne x hx
    by_cases h2 : (N R A x).card = 1
    · obtain ⟨u, hu⟩ := card_eq_one.mp h2
      have huA : u ∈ A := by
        have : u ∈ N R A x := by rw [hu]; simp
        exact (mem_filter.mp this).1
      have : 1 ≤ (A.filter (fun u => N R A x = {u})).card :=
        card_pos.mpr ⟨u, mem_filter.mpr ⟨huA, hu⟩⟩
      omega
    · omega
  have hswap : ∑ x ∈ I, (A.filter (fun u => N R A x = {u})).card =
      ∑ u ∈ A, (I.filter (fun x => N R A x = {u})).card := by
    simp only [card_filter]
    exact sum_comm
  have h3 : ∑ u ∈ A, (I.filter (fun x => N R A x = {u})).card ≤ A.card * 2 := by
    simpa using Finset.sum_le_card_nsmul A _ 2 hP
  have h4 : I.card * 2 ≤ ∑ x ∈ I, ((N R A x).card + (A.filter (fun u => N R A x = {u})).card) := by
    simpa using Finset.card_nsmul_le_sum I _ 2 hpt
  rw [sum_add_distrib, hswap] at h4
  rw [hAm] at h3
  omega

/-- Degrees of non-neighbours of `v` split along `A`, `B` and `J`. -/
theorem deg_split (hG : Graph R) {S A B : Finset V} {v : V} (hd : Disjoint A B)
    (hu : A ∪ B = N R S v) :
    ∑ x ∈ J R S v, (N R S x).card = ∑ x ∈ J R S v, (N R A x).card + ∑ x ∈ J R S v, (N R B x).card
      + ∑ x ∈ J R S v, (N R (J R S v) x).card := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun x hx => ?_)
  have hx' := (mem_filter.mp hx).2
  have hAB : ∀ w, (w ∈ A ∨ w ∈ B) ↔ (w ∈ S ∧ R v w) := by
    intro w
    rw [← mem_union, hu, N, mem_filter]
  have h1 : N R S x = (N R A x ∪ N R B x) ∪ N R (J R S v) x := by
    ext w
    have h := hAB w
    simp only [N, J, mem_union, mem_filter]
    have hvx : R x w → w ≠ v := fun hr he => hx'.2 (hG.symm _ _ (he ▸ hr))
    tauto
  have h2 : Disjoint (N R A x) (N R B x) :=
    disjoint_filter_filter hd
  have h3 : Disjoint (N R A x ∪ N R B x) (N R (J R S v) x) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    have h := hAB w
    simp only [N, J, mem_union, mem_filter] at hw hw'
    tauto
  rw [h1, card_union_of_disjoint h3, card_union_of_disjoint h2]

theorem disj_J {S A B : Finset V} {v : V} (hu : A ∪ B = N R S v) :
    Disjoint A (J R S v) ∧ Disjoint B (J R S v) := by
  constructor <;>
  · rw [Finset.disjoint_left]
    intro w hw hw'
    have h : w ∈ N R S v := by rw [← hu]; simp [hw]
    exact (mem_filter.mp hw').2.2 (mem_filter.mp h).2

/-- The improved induction step for the size. -/
theorem stepU (hG : Graph R) (hL : Loc R) {m M e : ℕ}
    (hU : ∀ S : Finset V, Free R m S → S.card ≤ M)
    (hE : ∀ S : Finset V, Free R m S → S.card = M → e ≤ ∑ x ∈ S, (N R S x).card)
    (har : 2 * m * M + 4 * m < 4 * M + e) :
    ∀ S : Finset V, Free R (m + 1) S → S.card ≤ 2 * m + M := by
  intro S hS
  by_contra hcon
  have hb := basic_step hG hL hU hS
  obtain ⟨v, hv⟩ : S.Nonempty := by
    rw [← card_pos]; omega
  have hdeg : ∀ x ∈ S, (N R S x).card = 2 * m ∧ (J R S x).card = M := by
    intro x hx
    have h1 := card_split hG hx
    have h2 := N_le hL hS x
    have h3 := hU _ (J_free hG hS hx)
    omega
  obtain ⟨A, B, hd, hu, hA, hB, hAS, hBS, hc, hAm, hBm⟩ := nbr_card hL hS v
  have hv' := hdeg v hv
  have hJS : J R S v ⊆ S := filter_subset _ _
  have hdj := disj_J hu
  have p1 := priv hG hL hS hAS hJS hdj.1 hA (by omega)
  have p2 := priv hG hL hS hBS hJS hdj.2 hB (by omega)
  have p3 := hE _ (J_free hG hS hv) hv'.2
  have p4 := deg_split hG hd hu
  have p5 : ∑ x ∈ J R S v, (N R S x).card = 2 * m * M := by
    rw [sum_congr rfl (fun x hx => (hdeg x (hJS hx)).1), sum_const, smul_eq_mul, hv'.2, mul_comm]
  rw [hv'.2] at p1 p2
  omega

theorem E3 (hG : Graph R) (hL : Loc R) (S : Finset V) (hS : Free R 3 S) (hc : S.card = 8) :
    32 ≤ ∑ x ∈ S, (N R S x).card := by
  have h := sum_ge (deg_ge hG (U2 hG hL) hS)
  rw [hc] at h
  exact h

theorem U4 (hG : Graph R) (hL : Loc R) (S : Finset V) (hS : Free R 4 S) : S.card ≤ 14 :=
  stepU hG hL (U3 hG hL) (E3 hG hL) (by norm_num) S hS

theorem E4_aux (hG : Graph R) (hL : Loc R) {S A B : Finset V} (hS : Free R 4 S) (hc : S.card = 14)
    {v : V} (hd : Disjoint A B) (hu : A ∪ B = N R S v) (hJ : (J R S v).card = 8)
    (hJF : Free R 3 (J R S v)) (hdeg : ∀ x ∈ S, 5 ≤ (N R S x).card)
    (hA : Indep R A) (hB : Indep R B) (hAS : A ⊆ S) (hBS : B ⊆ S) (hA3 : A.card = 3) (hB2 : B.card = 2) :
    75 ≤ ∑ x ∈ S, (N R S x).card := by
  have hJS : J R S v ⊆ S := filter_subset _ _
  have hdj := disj_J hu
  -- general count of the vertices of J without neighbour in an independent set
  have key : ∀ (C : Finset V) (r : ℕ), Indep R C → C ⊆ S → Disjoint C (J R S v) → C.card + r = 4 →
      Free R r ((J R S v).filter (fun x => N R C x = ∅)) := by
    intro C r hC hCS hCJ hCr T hT hTI
    have hT' : ∀ x ∈ T, x ∈ J R S v ∧ N R C x = ∅ := fun x hx => mem_filter.mp (hT hx)
    have h1 := hS (C ∪ T) (union_subset hCS (fun x hx => hJS (hT' x hx).1))
      (indep_union hG hC hTI (by
        intro x hx b hb hr
        have : b ∈ N R C x := mem_filter.mpr ⟨hb, hr⟩
        rw [(hT' x hx).2] at this
        simp at this))
    rw [card_union_of_disjoint (by
      rw [Finset.disjoint_left]
      intro y hy hy'
      exact (Finset.disjoint_left.mp hCJ) hy (hT' y hy').1)] at h1
    omega
  have cnt : ∀ C : Finset V, (J R S v).card ≤ ∑ x ∈ J R S v, (N R C x).card +
      ((J R S v).filter (fun x => N R C x = ∅)).card := by
    intro C
    rw [card_filter, ← sum_add_distrib, card_eq_sum_ones]
    refine sum_le_sum (fun x _ => ?_)
    by_cases h : N R C x = ∅
    · simp [h]
    · have : 1 ≤ (N R C x).card := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      omega
  have a1 := U1 hG _ (key A 1 hA hAS hdj.1 (by omega))
  have a2 := U2 hG hL _ (key B 2 hB hBS hdj.2 (by omega))
  have a3 := cnt A
  have a4 := cnt B
  have a5 := E3 hG hL _ hJF hJ
  have a6 := deg_split hG hd hu
  have a7 : 5 * (S \ J R S v).card ≤ ∑ x ∈ S \ J R S v, (N R S x).card :=
    sum_ge (fun x hx => hdeg x (mem_sdiff.mp hx).1)
  have a8 := sum_sdiff (f := fun x => (N R S x).card) hJS
  have a9 := card_sdiff_add_card_eq_card hJS
  omega

theorem E4 (hG : Graph R) (hL : Loc R) (S : Finset V) (hS : Free R 4 S) (hc : S.card = 14) :
    75 ≤ ∑ x ∈ S, (N R S x).card := by
  have hdeg : ∀ x ∈ S, 5 ≤ (N R S x).card := by
    have := deg_ge hG (U3 hG hL) hS
    rw [hc] at this
    exact this
  by_cases hall : ∀ x ∈ S, 6 ≤ (N R S x).card
  · have := sum_ge hall
    omega
  push Not at hall
  obtain ⟨v, hv, hv5⟩ := hall
  have h5 := hdeg v hv
  have h1 := card_split hG hv
  obtain ⟨A, B, hd, hu, hA, hB, hAS, hBS, hcc, hAm, hBm⟩ := nbr_card hL hS v
  have hJF := J_free hG hS hv
  rcases (by omega : A.card = 3 ∧ B.card = 2 ∨ B.card = 3 ∧ A.card = 2) with h | h
  · exact E4_aux hG hL hS hc hd hu (by omega) hJF hdeg hA hB hAS hBS h.1 h.2
  · exact E4_aux hG hL hS hc hd.symm (by rw [union_comm]; exact hu) (by omega) hJF hdeg hB hA hBS hAS
      h.1 h.2

theorem U5 (hG : Graph R) (hL : Loc R) (S : Finset V) (hS : Free R 5 S) : S.card ≤ 22 :=
  stepU hG hL (U4 hG hL) (E4 hG hL) (by norm_num) S hS

/-- The general bound, with `m = j + 5`: at most `m ^ 2 - m + 2` vertices. -/
theorem Ubig (hG : Graph R) (hL : Loc R) (j : ℕ) :
    ∀ S : Finset V, Free R (j + 5) S → S.card ≤ (j + 5) * (j + 4) + 2 := by
  have main : ∀ j : ℕ, (∀ S : Finset V, Free R (j + 5) S → S.card ≤ (j + 5) * (j + 4) + 2) ∧
      (∀ S : Finset V, Free R (j + 5) S → S.card = (j + 5) * (j + 4) + 2 →
        (2 * j + 7) * ((j + 5) * (j + 4) + 2) ≤ ∑ x ∈ S, (N R S x).card) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun S hS => U5 hG hL S hS, fun S hS hc => ?_⟩
      have h := sum_ge (deg_ge hG (U4 hG hL) hS)
      rw [hc] at h
      exact h
    | succ j ih =>
      obtain ⟨hU, hE⟩ := ih
      constructor
      · intro S hS
        have h := stepU hG hL hU hE (by nlinarith) S hS
        have e : (j + 1 + 5) * (j + 1 + 4) + 2 = 2 * (j + 5) + ((j + 5) * (j + 4) + 2) := by ring
        rw [e]
        exact h
      · intro S hS hc
        have e : (j + 1 + 5) * (j + 1 + 4) + 2 = 2 * (j + 5) + ((j + 5) * (j + 4) + 2) := by ring
        have h := sum_ge (R := R) (d := 2 * (j + 1) + 7) (S := S) (T := S) (fun x hx => by
          have := deg_ge hG hU hS x hx
          rw [hc, e] at this
          omega)
        rw [hc] at h
        exact h
  exact (main j).1

end OMA.E112c2

namespace OMA.E112c2

open OMA.S_erdos_112_c2

/-- Adjacency of two distinct vertices, in either direction. -/
def Und {V : Type} (G : Digraph V) (x y : V) : Prop := x ≠ y ∧ (G.Adj x y ∨ G.Adj y x)

theorem und_graph {V : Type} (G : Digraph V) : Graph (Und G) :=
  ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩, fun _ h => h.1 rfl⟩

theorem tt3 {V : Type} (G : Digraph V) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : G.Adj a b) (h2 : G.Adj a c) (h3 : G.Adj b c) : HasTransitiveTournament G 3 := by
  refine ⟨⟨![a, b, c], ?_⟩, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j h
    change G.Adj (![a, b, c] i) (![a, b, c] j)
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact h1 | exact h2 | exact h3

theorem und_loc {V : Type} (G : Digraph V) (h : ¬ HasTransitiveTournament G 3) : Loc (Und G) := by
  intro v
  refine ⟨fun x => G.Adj v x, ?_⟩
  intro x y hx hy hp hxy
  apply h
  by_cases hvx : G.Adj v x
  · have hvy := hp.mp hvx
    rcases hxy.2 with h3 | h3
    · exact tt3 G hx.1 hy.1 hxy.1 hvx hvy h3
    · exact tt3 G hy.1 hx.1 hxy.1.symm hvy hvx h3
  · have hvy : ¬ G.Adj v y := fun h' => hvx (hp.mpr h')
    have hx' := hx.2.resolve_left hvx
    have hy' := hy.2.resolve_left hvy
    rcases hxy.2 with h3 | h3
    · exact tt3 G hxy.1 hx.1.symm hy.1.symm h3 hx' hy'
    · exact tt3 G hxy.1.symm hy.1.symm hx.1.symm h3 hy' hx'

theorem forces_of_bound {n M : ℕ}
    (h : ∀ (V : Type) (_ : DecidableEq V) (R : V → V → Prop) (_ : DecidableRel R), Graph R → Loc R →
      ∀ S : Finset V, Free R n S → S.card ≤ M) : Forces n 3 (M + 1) := by
  classical
  intro G
  by_contra hcon
  rw [not_or] at hcon
  have h1 := h (Fin (M + 1)) inferInstance (Und G) (Classical.decRel _) (und_graph G) (und_loc G hcon.2)
    Finset.univ (by
      intro T _ hT
      by_contra hlt
      obtain ⟨T', hT', hc⟩ := Finset.exists_subset_card_eq (not_lt.mp hlt)
      exact hcon.1 ⟨T', hc, fun u hu v hv huv hadj => hT u (hT' hu) v (hT' hv) ⟨huv, Or.inl hadj⟩⟩)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem forces_mono {n m K K' : ℕ} (hK : K ≤ K') (h : Forces n m K) : Forces n m K' := by
  intro G
  rcases h ⟨fun a b => G.Adj (Fin.castLE hK a) (Fin.castLE hK b)⟩ with ⟨S, hS, hI⟩ | ⟨f, hf⟩
  · refine Or.inl ⟨S.map (Fin.castLEEmb hK), by rw [Finset.card_map, hS], ?_⟩
    intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    exact hI a ha b hb (fun e => huv (by rw [e]))
  · exact Or.inr ⟨f.trans (Fin.castLEEmb hK), fun i j hij => hf i j hij⟩

theorem bound_forces (n : ℕ) : Forces n 3 (n ^ 2 - n + 3) := by
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n
    · intro G
      exact Or.inl ⟨∅, rfl, by simp⟩
    · exact forces_mono (by norm_num) (forces_of_bound (n := 1) (M := 0) (fun V _ R _ hG _ => U1 hG))
    · exact forces_mono (by norm_num) (forces_of_bound (n := 2) (M := 3) (fun V _ R _ hG hL => U2 hG hL))
    · exact forces_mono (by norm_num) (forces_of_bound (n := 3) (M := 8) (fun V _ R _ hG hL => U3 hG hL))
    · exact forces_mono (by norm_num) (forces_of_bound (n := 4) (M := 14) (fun V _ R _ hG hL => U4 hG hL))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    have h1 := forces_of_bound (n := j + 5) (M := (j + 5) * (j + 4) + 2)
      (fun V _ R _ hG hL => Ubig hG hL j)
    have e : (j + 5) ^ 2 - (j + 5) + 3 = (j + 5) * (j + 4) + 2 + 1 := by
      have : (j + 5) ^ 2 = (j + 5) * (j + 4) + (j + 5) := by ring
      omega
    rw [e]
    exact h1

theorem forces_iff (n K : ℕ) : Forces n 3 K ↔ k n 3 ≤ K := by
  constructor
  · intro h
    exact Nat.sInf_le h
  · intro h
    have hne : {K : ℕ | Forces n 3 K}.Nonempty := ⟨_, bound_forces n⟩
    exact forces_mono h (Nat.sInf_mem hne)

theorem k_eq {n M : ℕ} (h1 : Forces n 3 (M + 1)) (h2 : ¬ Forces n 3 M) : k n 3 = M + 1 := by
  have a := (forces_iff n (M + 1)).mp h1
  have b := (forces_iff n M).not.mp h2
  omega

/-- The digraph with arcs given by a Boolean function. -/
def toG {K : ℕ} (f : Fin K → Fin K → Bool) : Digraph (Fin K) := ⟨fun a b => f a b = true⟩

/-- No arc between the two vertices. -/
def sep {K : ℕ} (f : Fin K → Fin K → Bool) (a b : Fin K) : Bool := !f a b && !f b a

theorem no_tt {K : ℕ} (f : Fin K → Fin K → Bool)
    (h : ∀ a b : Fin K, f a b = true → ∀ c, f b c = true → f a c = false) :
    ¬ HasTransitiveTournament (toG f) 3 := by
  rintro ⟨g, hg⟩
  have h1 : f (g 0) (g 1) = true := hg 0 1 (by decide)
  have h2 : f (g 1) (g 2) = true := hg 1 2 (by decide)
  have h3 : f (g 0) (g 2) = true := hg 0 2 (by decide)
  rw [h _ _ h1 _ h2] at h3
  exact Bool.false_ne_true h3

theorem indep_seq {K n : ℕ} (f : Fin K → Fin K → Bool) (h : HasIndependentSet (toG f) n) :
    ∃ g : Fin n → Fin K, ∀ i j, i < j → g i < g j ∧ sep f (g i) (g j) = true := by
  obtain ⟨S, hS, hI⟩ := h
  refine ⟨S.orderEmbOfFin hS, fun i j hij => ?_⟩
  have hlt : S.orderEmbOfFin hS i < S.orderEmbOfFin hS j := (S.orderEmbOfFin hS).strictMono hij
  refine ⟨hlt, ?_⟩
  have a := hI _ (S.orderEmbOfFin_mem hS i) _ (S.orderEmbOfFin_mem hS j) hlt.ne
  have b := hI _ (S.orderEmbOfFin_mem hS j) _ (S.orderEmbOfFin_mem hS i) hlt.ne'
  simp only [toG, Bool.not_eq_true] at a b
  simp [sep, a, b]

/-- The cyclic triangle. -/
def f3 (a b : Fin 3) : Bool := (b.val + 3 - a.val) % 3 == 1

/-- Bermond's graph on 8 vertices. -/
def f8 (a b : Fin 8) : Bool := let d := (b.val + 8 - a.val) % 8; d == 1 || d == 6

/-- The graph of Ihringer, Rajendraprasad and Weinert on 14 vertices. -/
def f14 (a b : Fin 14) : Bool :=
  let d := (b.val + 14 - a.val) % 14; d == 1 || d == 12 || d == (if a.val % 2 == 0 then 4 else 8)

/-- The graph of Ihringer, Rajendraprasad and Weinert on 22 vertices. -/
def f22 (a b : Fin 22) : Bool :=
  let d := (b.val + 22 - a.val) % 22; d == 1 || d == 4 || d == 17 || d == 10

theorem low1 : ¬ Forces 1 3 0 := by
  intro h
  rcases h ⟨fun _ _ => False⟩ with ⟨S, hS, -⟩ | ⟨g, -⟩
  · obtain ⟨x, -⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact x.elim0
  · exact (g 0).elim0

theorem low2 : ¬ Forces 2 3 3 := by
  intro h
  rcases h (toG f3) with h | h
  · obtain ⟨g, hg⟩ := indep_seq _ h
    have key : ∀ a b : Fin 3, a < b → sep f3 a b = true → False := by decide
    have h1 := hg 0 1 (by decide)
    exact key _ _ h1.1 h1.2
  · exact no_tt f3 (by decide) h

theorem low3 : ¬ Forces 3 3 8 := by
  intro h
  rcases h (toG f8) with h | h
  · obtain ⟨g, hg⟩ := indep_seq _ h
    have key : ∀ a b : Fin 8, a < b → sep f8 a b = true → ∀ c, b < c → sep f8 b c = true →
        sep f8 a c = true → False := by decide +kernel
    have h1 := hg 0 1 (by decide)
    have h2 := hg 1 2 (by decide)
    exact key _ _ h1.1 h1.2 _ h2.1 h2.2 (hg 0 2 (by decide)).2
  · exact no_tt f8 (by decide +kernel) h

theorem low4 : ¬ Forces 4 3 14 := by
  intro h
  rcases h (toG f14) with h | h
  · obtain ⟨g, hg⟩ := indep_seq _ h
    have key : ∀ a b : Fin 14, a < b → sep f14 a b = true → ∀ c, b < c → sep f14 b c = true →
        sep f14 a c = true → ∀ d, c < d → sep f14 c d = true → sep f14 b d = true →
        sep f14 a d = true → False := by decide +kernel
    have h1 := hg 0 1 (by decide)
    have h2 := hg 1 2 (by decide)
    have h3 := hg 2 3 (by decide)
    exact key _ _ h1.1 h1.2 _ h2.1 h2.2 (hg 0 2 (by decide)).2 _ h3.1 h3.2 (hg 1 3 (by decide)).2
      (hg 0 3 (by decide)).2
  · exact no_tt f14 (by decide +kernel) h

theorem low5 : ¬ Forces 5 3 22 := by
  intro h
  rcases h (toG f22) with h | h
  · obtain ⟨g, hg⟩ := indep_seq _ h
    have key : ∀ a b : Fin 22, a < b → sep f22 a b = true → ∀ c, b < c → sep f22 b c = true →
        sep f22 a c = true → ∀ d, c < d → sep f22 c d = true → sep f22 b d = true →
        sep f22 a d = true → ∀ e, d < e → sep f22 d e = true → sep f22 c e = true →
        sep f22 b e = true → sep f22 a e = true → False := by decide +kernel
    have h1 := hg 0 1 (by decide)
    have h2 := hg 1 2 (by decide)
    have h3 := hg 2 3 (by decide)
    have h4 := hg 3 4 (by decide)
    exact key _ _ h1.1 h1.2 _ h2.1 h2.2 (hg 0 2 (by decide)).2 _ h3.1 h3.2 (hg 1 3 (by decide)).2
      (hg 0 3 (by decide)).2 _ h4.1 h4.2 (hg 2 4 (by decide)).2 (hg 1 4 (by decide)).2
      (hg 0 4 (by decide)).2
  · exact no_tt f22 (by decide +kernel) h

end OMA.E112c2

open OMA.E112c2 in
theorem OMA.solution : type_of% @OMA.S_erdos_112_c2.main := by
  refine ⟨forces_iff, ?_, ?_, ?_, ?_, ?_, fun n => (forces_iff n _).mp (bound_forces n)⟩
  · exact k_eq (forces_of_bound (fun V _ R _ hG _ => U1 hG)) low1
  · exact k_eq (forces_of_bound (fun V _ R _ hG hL => U2 hG hL)) low2
  · exact k_eq (forces_of_bound (fun V _ R _ hG hL => U3 hG hL)) low3
  · exact k_eq (forces_of_bound (fun V _ R _ hG hL => U4 hG hL)) low4
  · exact k_eq (forces_of_bound (fun V _ R _ hG hL => U5 hG hL)) low5
