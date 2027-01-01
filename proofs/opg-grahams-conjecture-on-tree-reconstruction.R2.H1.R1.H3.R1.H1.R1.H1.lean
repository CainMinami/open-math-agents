import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1

-- Credit: @JasonZhu314
-- Credit: Xavier Butler for the weighted mass and Laplacian argument adapted below.
-- Credit: @sashaMSU for the zero-mass argument and simplified propagation.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16969bd9d0c49b59f8c00bb5aad3d7e064903f23/proofs/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H2.lean
-- Source: Xavier Butler, original proof in this file, blob 12cf3b7c1339cb920262b6d1bbed86a6c7d5f7d5.

/-
Start one line graph in. Both sides have maximum degree D j = 2 + 3 * 2^j
at stage j. The sets attaining this degree initially induce K4 and K3.
Their internal regularities propagate by d ↦ 2d - 2. Normalize orders by
P, the successive product of D j / 2.

On the K4 side we adapt the mass argument of R2.H1.R1.H2 to put unit
weight on every maximizing vertex at stage s. The mean normalized excess
stays close enough to 3 that at least half of the normalized mass survives
to N if 4C(N+1) ≤ 2^s. This gives a lower bound of 2 / 3^s.

On the triangle side convexity bounds the normalized order by a high
moment at stage t. Exactly three vertices maximize degree there. The
other terms have bases at most 1 - 1/(5 * 2^t). For sufficiently large t,
taking s = 3t and N = t + (5 * 2^t) * (6t) makes the upper bound strictly
smaller than 2 / 3^s.
-/

namespace GrahamClique

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction SimpleGraph Finset
open scoped Classical

private def iterStep (X : Σ V : Type, SimpleGraph V) : ℕ → Σ V : Type, SimpleGraph V
  | 0 => X
  | k + 1 => lineStep (iterStep X k)

private lemma iterStep_eq_iterate (X : Σ V : Type, SimpleGraph V) :
    ∀ k : ℕ, iterStep X k = lineStep^[k] X
  | 0 => rfl
  | k + 1 => by
    rw [iterStep, iterStep_eq_iterate X k, Function.iterate_succ_apply']

private instance iterStep_finite (X : Σ V : Type, SimpleGraph V) [Finite X.1] :
    ∀ k : ℕ, Finite (iterStep X k).1
  | 0 => ‹Finite X.1›
  | k + 1 => by
    have : Finite (iterStep X k).1 := iterStep_finite X k
    change Finite (iterStep X k).2.edgeSet
    infer_instance

private noncomputable instance iterStep_fintype (X : Σ V : Type, SimpleGraph V) [Finite X.1] (k : ℕ) :
    Fintype (iterStep X k).1 :=
  Fintype.ofFinite _

private lemma toFinset_eq_of_fintype {α : Type} (s : Set α) (i1 i2 : Fintype s) :
    @Set.toFinset α s i1 = @Set.toFinset α s i2 := by
  cases Subsingleton.elim i1 i2
  rfl

private lemma natCard_neighborSet_eq_degree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    Nat.card (G.neighborSet v) = G.degree v := by
  rw [Nat.card_eq_fintype_card, ← G.card_neighborSet_eq_degree]

private lemma edgeSum_real {V : Type} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet]
    (g : G.edgeSet → ℝ) (f : V → V → ℝ)
    (h : ∀ u v (a : G.Adj u v), g ⟨s(u, v), a⟩ = f u v + f v u) :
    ∑ e : G.edgeSet, g e = ∑ u : V, ∑ v ∈ G.neighborFinset u, f u v := by
  let p : G.Dart → ℝ := fun d => f d.fst d.snd
  let q : G.Dart → G.edgeSet := fun d => ⟨d.edge, d.edge_mem⟩
  have h1 : ∑ e : G.edgeSet, g e = ∑ d : G.Dart, p d := by
    rw [← Finset.sum_fiberwise univ q p]
    refine Finset.sum_congr rfl ?_
    rintro ⟨e, he⟩ _
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := he
      let d1 : G.Dart := ⟨(u, v), huv⟩
      let d2 : G.Dart := ⟨(v, u), huv.symm⟩
      have hd12 : d1 ≠ d2 := by
        intro heq
        have := congrArg (fun d : G.Dart => d.fst) heq
        exact huv.ne this
      have hfib : univ.filter (fun d : G.Dart => q d = ⟨s(u, v), huv⟩) = {d1, d2} := by
        ext d
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, q]
        constructor
        · intro hed
          have hval : s(d.fst, d.snd) = s(u, v) := congrArg Subtype.val hed
          rcases Sym2.eq_iff.mp hval with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · left
            exact Dart.ext _ _ (Prod.ext h1' h2')
          · right
            exact Dart.ext _ _ (Prod.ext h1' h2')
        · rintro (rfl | rfl)
          · rfl
          · exact Subtype.ext Sym2.eq_swap
      rw [hfib, sum_pair hd12]
      exact h u v huv
  have h2 : ∑ d : G.Dart, p d = ∑ u : V, ∑ v ∈ G.neighborFinset u, f u v := by
    rw [← Finset.sum_fiberwise univ (fun d : G.Dart => d.fst) p]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_bij (fun d _ => d.snd) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [mem_filter, mem_univ, true_and] at hd
      rw [G.mem_neighborFinset, ← hd]
      exact d.adj
    · intro d1 hd1 d2 hd2 hsnd
      simp only [mem_filter, mem_univ, true_and] at hd1 hd2
      exact Dart.ext _ _ (Prod.ext (hd1.trans hd2.symm) hsnd)
    · intro v hv
      have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
      exact ⟨⟨(u, v), huv⟩, by simp, rfl⟩
    · intro d hd
      simp only [mem_filter, mem_univ, true_and] at hd
      simp [p, hd]
  exact h1.trans h2

private lemma lineGraph_neighborFinset_sum {V : Type} [Fintype V] (G : SimpleGraph V)
    {u v : V} (huv : G.Adj u v) (f : G.edgeSet → ℝ) :
    ∑ e' ∈ G.lineGraph.neighborFinset ⟨s(u, v), huv⟩, f e' =
      (∑ w ∈ (G.neighborFinset u).erase v,
        if hw : G.Adj u w then f ⟨s(u, w), hw⟩ else 0) +
      (∑ z ∈ (G.neighborFinset v).erase u,
        if hz : G.Adj v z then f ⟨s(v, z), hz⟩ else 0) := by
  let e : G.edgeSet := ⟨s(u, v), huv⟩
  let A : Finset G.edgeSet :=
    ((G.neighborFinset u).erase v).attach.image fun w =>
      ⟨s(u, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset u w.1).mp (mem_of_mem_erase w.2))⟩
  let B : Finset G.edgeSet :=
    ((G.neighborFinset v).erase u).attach.image fun z =>
      ⟨s(v, z.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v z.1).mp (mem_of_mem_erase z.2))⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, mem_image, mem_attach, true_and, Subtype.exists] at hxA hxB
    rcases hxA with ⟨w, hw, rfl⟩
    rcases hxB with ⟨z, hz, heq⟩
    have hse : s(v, z) = s(u, w) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hse with ⟨hvu, _⟩ | ⟨hv, _⟩
    · exact huv.ne hvu.symm
    · exact (mem_erase.mp hw).1 hv.symm
  have hunion : G.lineGraph.neighborFinset e = A ∪ B := by
    ext x
    rw [mem_union, G.lineGraph.mem_neighborFinset, lineGraph_adj_iff_exists]
    constructor
    · rintro ⟨hne, t, ht1, ht2⟩
      rcases Sym2.mem_iff.mp ht1 with htu | htv
      · left
        rw [htu] at ht2
        rcases x with ⟨xe, hxe⟩
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp ht2
        have huw : G.Adj u w := hxe
        have hwv : w ≠ v := by
          intro hEq
          subst hEq
          exact hne rfl
        have hwmem : w ∈ (G.neighborFinset u).erase v :=
          mem_erase.mpr ⟨hwv, (G.mem_neighborFinset u w).mpr huw⟩
        exact mem_image.mpr ⟨⟨w, hwmem⟩, mem_attach _ _, rfl⟩
      · right
        rw [htv] at ht2
        rcases x with ⟨xe, hxe⟩
        obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp ht2
        have hvz : G.Adj v z := hxe
        have hzu : z ≠ u := by
          intro hEq
          subst hEq
          apply hne
          exact Subtype.ext Sym2.eq_swap
        have hzmem : z ∈ (G.neighborFinset v).erase u :=
          mem_erase.mpr ⟨hzu, (G.mem_neighborFinset v z).mpr hvz⟩
        exact mem_image.mpr ⟨⟨z, hzmem⟩, mem_attach _ _, rfl⟩
    · intro hx
      rcases hx with hxA | hxB
      · simp only [A, mem_image, mem_attach, true_and, Subtype.exists] at hxA
        rcases hxA with ⟨w, hw, rfl⟩
        refine ⟨?_, u, Sym2.mem_iff.mpr (Or.inl rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩
        intro heq
        have hse : s(u, v) = s(u, w) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hse with ⟨_, hvw⟩ | ⟨_, hvu⟩
        · exact (mem_erase.mp hw).1 hvw.symm
        · exact huv.ne hvu.symm
      · simp only [B, mem_image, mem_attach, true_and, Subtype.exists] at hxB
        rcases hxB with ⟨z, hz, rfl⟩
        refine ⟨?_, v, Sym2.mem_iff.mpr (Or.inr rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩
        intro heq
        have hse : s(u, v) = s(v, z) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hse with ⟨huv', _⟩ | ⟨huz, _⟩
        · exact huv.ne huv'
        · exact (mem_erase.mp hz).1 huz.symm
  have hsumA : ∑ x ∈ A, f x =
      ∑ w ∈ (G.neighborFinset u).erase v, if hw : G.Adj u w then f ⟨s(u, w), hw⟩ else 0 := by
    rw [Finset.sum_image]
    · rw [← Finset.sum_attach ((G.neighborFinset u).erase v)]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hw : G.Adj u w.1 := (G.mem_neighborFinset u w.1).mp (mem_of_mem_erase w.2)
      simp [hw]
    · intro w1 _ w2 _ heq
      have hse : s(u, w1.1) = s(u, w2.1) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hse with ⟨_, h12⟩ | ⟨_, hw1u⟩
      · exact Subtype.ext h12
      · exfalso
        have huw1 : G.Adj u w1.1 := (G.mem_neighborFinset u w1.1).mp (mem_of_mem_erase w1.2)
        exact huw1.ne hw1u.symm
  have hsumB : ∑ x ∈ B, f x =
      ∑ z ∈ (G.neighborFinset v).erase u, if hz : G.Adj v z then f ⟨s(v, z), hz⟩ else 0 := by
    rw [Finset.sum_image]
    · rw [← Finset.sum_attach ((G.neighborFinset v).erase u)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hz : G.Adj v z.1 := (G.mem_neighborFinset v z.1).mp (mem_of_mem_erase z.2)
      simp [hz]
    · intro z1 _ z2 _ heq
      have hse : s(v, z1.1) = s(v, z2.1) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hse with ⟨_, h12⟩ | ⟨_, hz1v⟩
      · exact Subtype.ext h12
      · exfalso
        have hvz1 : G.Adj v z1.1 := (G.mem_neighborFinset v z1.1).mp (mem_of_mem_erase z1.2)
        exact hvz1.ne hz1v.symm
  rw [hunion, Finset.sum_union hdisj, hsumA, hsumB]

private lemma lineGraph_degree_real {V : Type} [Fintype V] (G : SimpleGraph V)
    {u v : V} (huv : G.Adj u v) :
    (G.lineGraph.degree ⟨s(u, v), huv⟩ : ℝ) = (G.degree u : ℝ) + (G.degree v : ℝ) - 2 := by
  have hsum := lineGraph_neighborFinset_sum G huv (fun _ => (1 : ℝ))
  simp only [dite_eq_ite] at hsum
  have hL : ∑ _e' ∈ G.lineGraph.neighborFinset ⟨s(u, v), huv⟩, (1 : ℝ) =
      (G.lineGraph.degree ⟨s(u, v), huv⟩ : ℝ) := by
    simp [SimpleGraph.card_neighborFinset_eq_degree]
  have hA : (∑ w ∈ (G.neighborFinset u).erase v, if G.Adj u w then (1 : ℝ) else 0) =
      (G.degree u : ℝ) - 1 := by
    have hcongr : (∑ w ∈ (G.neighborFinset u).erase v, if G.Adj u w then (1 : ℝ) else 0) =
        ∑ _w ∈ (G.neighborFinset u).erase v, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [if_pos ((G.mem_neighborFinset u w).mp (mem_of_mem_erase hw))]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
    have hpos : 1 ≤ (G.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hv⟩
    rw [Finset.card_erase_of_mem hv, G.card_neighborFinset_eq_degree]
    rw [Nat.cast_sub (by simpa [G.card_neighborFinset_eq_degree] using hpos), Nat.cast_one]
  have hB : (∑ z ∈ (G.neighborFinset v).erase u, if G.Adj v z then (1 : ℝ) else 0) =
      (G.degree v : ℝ) - 1 := by
    have hcongr : (∑ z ∈ (G.neighborFinset v).erase u, if G.Adj v z then (1 : ℝ) else 0) =
        ∑ _z ∈ (G.neighborFinset v).erase u, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [if_pos ((G.mem_neighborFinset v z).mp (mem_of_mem_erase hz))]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hu : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
    have hpos : 1 ≤ (G.neighborFinset v).card := Finset.card_pos.mpr ⟨u, hu⟩
    rw [Finset.card_erase_of_mem hu, G.card_neighborFinset_eq_degree]
    rw [Nat.cast_sub (by simpa [G.card_neighborFinset_eq_degree] using hpos), Nat.cast_one]
  linarith

private noncomputable def degAt (X : Σ V : Type, SimpleGraph V) (j : ℕ)
    (u : (iterStep X j).1) : ℝ :=
  (Nat.card ((iterStep X j).2.neighborSet u) : ℝ)

private noncomputable def exAt (X : Σ V : Type, SimpleGraph V) (j : ℕ)
    (u : (iterStep X j).1) : ℝ :=
  (degAt X j u - 2) / (2 : ℝ) ^ j

private noncomputable def lapAt (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ)
    (u : (iterStep X j).1) : ℝ :=
  ∑ v ∈ (iterStep X j).2.neighborFinset u, (exAt X j u - exAt X j v)

private lemma degAt_eq_ex (X : Σ V : Type, SimpleGraph V) (j : ℕ) (u : (iterStep X j).1) :
    degAt X j u = 2 + (2 : ℝ) ^ j * exAt X j u := by
  unfold exAt
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [h2]
  ring

private lemma exAt_succ (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ)
    {u v : (iterStep X j).1} (huv : (iterStep X j).2.Adj u v) :
    exAt X (j + 1) ⟨s(u, v), huv⟩ = (exAt X j u + exAt X j v) / 2 := by
  have hdeg : degAt X (j + 1) ⟨s(u, v), huv⟩ = degAt X j u + degAt X j v - 2 := by
    unfold degAt
    change (Nat.card ((iterStep X j).2.lineGraph.neighborSet ⟨s(u, v), huv⟩) : ℝ) = _
    rw [natCard_neighborSet_eq_degree, natCard_neighborSet_eq_degree,
      natCard_neighborSet_eq_degree]
    exact lineGraph_degree_real (iterStep X j).2 huv
  unfold exAt
  rw [hdeg, pow_succ]
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [h2]
  ring

private noncomputable def D (j : ℕ) : ℝ := 2 + 2 ^ j * 3

private noncomputable def P : ℕ → ℝ
  | 0 => 1
  | j + 1 => P j * (D j / 2)

private lemma Dpos (j : ℕ) : 0 < D j := by unfold D; positivity

private lemma Ppos (j : ℕ) : 0 < P j := by
  induction j with
  | zero => simp [P]
  | succ j ih => rw [P]; exact mul_pos ih (half_pos (Dpos _))

private noncomputable def peak (X : Σ V : Type, SimpleGraph V) (j : ℕ)
    (u : (iterStep X j).1) : ℝ := if exAt X j u = 3 then 1 else 0

private noncomputable def countAt (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ) : ℝ :=
  ∑ u, peak X j u

private noncomputable def numAt (X : Σ V : Type, SimpleGraph V) (j : ℕ) : ℝ :=
  (Nat.card (iterStep X j).1 : ℝ)

private def RangeOk (X : Σ V : Type, SimpleGraph V) : Prop :=
  ∀ j (v : (iterStep X j).1), 0 ≤ exAt X j v ∧ exAt X j v ≤ 3

private lemma lapAt_succ_le (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ)
    {u v : (iterStep X j).1} (huv : (iterStep X j).2.Adj u v) :
    lapAt X (j + 1) ⟨s(u, v), huv⟩ ≤ (lapAt X j u + lapAt X j v) / 2 := by
  let G := (iterStep X j).2
  let e : G.edgeSet := ⟨s(u, v), huv⟩
  have hlap : lapAt X (j + 1) e =
      ∑ e' ∈ G.lineGraph.neighborFinset e, (exAt X (j + 1) e - exAt X (j + 1) e') := by
    unfold lapAt
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    exact toFinset_eq_of_fintype _ _ _
  rw [hlap, lineGraph_neighborFinset_sum G huv]
  have hA :
      (∑ w ∈ (G.neighborFinset u).erase v,
        if hw : G.Adj u w then exAt X (j + 1) e - exAt X (j + 1) ⟨s(u, w), hw⟩ else 0) =
      (degAt X j u * (exAt X j v - exAt X j u) + lapAt X j u) / 2 := by
    have hterm :
        (∑ w ∈ (G.neighborFinset u).erase v,
          if hw : G.Adj u w then exAt X (j + 1) e - exAt X (j + 1) ⟨s(u, w), hw⟩ else 0) =
        ∑ w ∈ (G.neighborFinset u).erase v, (exAt X j v - exAt X j w) / 2 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (mem_of_mem_erase hw)
      rw [dif_pos huw, exAt_succ X j huv, exAt_succ X j huw]
      ring
    rw [hterm]
    have hvmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
    have hadd :
        (∑ w ∈ (G.neighborFinset u).erase v, (exAt X j v - exAt X j w) / 2) =
        ∑ w ∈ G.neighborFinset u, (exAt X j v - exAt X j w) / 2 := by
      rw [← Finset.add_sum_erase _ _ hvmem]
      simp
    rw [hadd, ← Finset.sum_div]
    congr 1
    have hsplit :
        (∑ w ∈ G.neighborFinset u, (exAt X j v - exAt X j w)) =
        (∑ _w ∈ G.neighborFinset u, (exAt X j v - exAt X j u)) +
        ∑ w ∈ G.neighborFinset u, (exAt X j u - exAt X j w) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [hsplit, Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
    have hdeg_u : (G.degree u : ℝ) = degAt X j u := by
      unfold degAt
      rw [natCard_neighborSet_eq_degree]
    have hlap_u : (∑ w ∈ G.neighborFinset u, (exAt X j u - exAt X j w)) = lapAt X j u := rfl
    rw [hdeg_u, hlap_u]
  have hB :
      (∑ z ∈ (G.neighborFinset v).erase u,
        if hz : G.Adj v z then exAt X (j + 1) e - exAt X (j + 1) ⟨s(v, z), hz⟩ else 0) =
      (degAt X j v * (exAt X j u - exAt X j v) + lapAt X j v) / 2 := by
    have hterm :
        (∑ z ∈ (G.neighborFinset v).erase u,
          if hz : G.Adj v z then exAt X (j + 1) e - exAt X (j + 1) ⟨s(v, z), hz⟩ else 0) =
        ∑ z ∈ (G.neighborFinset v).erase u, (exAt X j u - exAt X j z) / 2 := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp (mem_of_mem_erase hz)
      rw [dif_pos hvz, exAt_succ X j huv, exAt_succ X j hvz]
      ring
    rw [hterm]
    have humem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
    have hadd :
        (∑ z ∈ (G.neighborFinset v).erase u, (exAt X j u - exAt X j z) / 2) =
        ∑ z ∈ G.neighborFinset v, (exAt X j u - exAt X j z) / 2 := by
      rw [← Finset.add_sum_erase _ _ humem]
      simp
    rw [hadd, ← Finset.sum_div]
    congr 1
    have hsplit :
        (∑ z ∈ G.neighborFinset v, (exAt X j u - exAt X j z)) =
        (∑ _z ∈ G.neighborFinset v, (exAt X j u - exAt X j v)) +
        ∑ z ∈ G.neighborFinset v, (exAt X j v - exAt X j z) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [hsplit, Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
    have hdeg_v : (G.degree v : ℝ) = degAt X j v := by
      unfold degAt
      rw [natCard_neighborSet_eq_degree]
    have hlap_v : (∑ z ∈ G.neighborFinset v, (exAt X j v - exAt X j z)) = lapAt X j v := rfl
    rw [hdeg_v, hlap_v]
  rw [hA, hB, degAt_eq_ex X j u, degAt_eq_ex X j v]
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
  have hsq : (0 : ℝ) ≤ (2 : ℝ) ^ j * (exAt X j u - exAt X j v) ^ 2 :=
    mul_nonneg hpow (sq_nonneg _)
  linarith

private lemma lapAt_le_bound {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∀ j : ℕ, ∀ u : (iterStep ⟨V, G⟩ j).1, lapAt ⟨V, G⟩ j u ≤ (Fintype.card V : ℝ) ^ 2 := by
  intro j
  induction j with
  | zero =>
    change ∀ u : V, lapAt ⟨V, G⟩ 0 u ≤ (Fintype.card V : ℝ) ^ 2
    intro u
    have hlap : lapAt ⟨V, G⟩ 0 u =
        ∑ v ∈ G.neighborFinset u, ((G.degree u : ℝ) - (G.degree v : ℝ)) := by
      unfold lapAt exAt degAt
      refine Finset.sum_congr ?_ fun v _ => ?_
      · exact toFinset_eq_of_fintype _ _ _
      · change ((Nat.card (G.neighborSet u) : ℝ) - 2) / 2 ^ 0 -
          ((Nat.card (G.neighborSet (v : V)) : ℝ) - 2) / 2 ^ 0 = _
        rw [natCard_neighborSet_eq_degree G u, natCard_neighborSet_eq_degree G (v : V)]
        ring
    rw [hlap]
    have hle1 : (∑ v ∈ G.neighborFinset u, ((G.degree u : ℝ) - (G.degree v : ℝ))) ≤
        ∑ _v ∈ G.neighborFinset u, (G.degree u : ℝ) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hv : (0 : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_nonneg _
      linarith
    have hdeg_le : (G.degree u : ℝ) ≤ (Fintype.card V : ℝ) := by
      have h1 : G.degree u ≤ Fintype.card V := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_le_univ _
      exact_mod_cast h1
    have hdeg0 : (0 : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_nonneg _
    rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree] at hle1
    nlinarith
  | succ j ih =>
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have h1 := lapAt_succ_le ⟨V, G⟩ j (u := u) (v := v) he
      linarith [ih u, ih v]

private noncomputable def wt (X : Σ V : Type, SimpleGraph V) (t : ℕ)
    : (d : ℕ) → (iterStep X (t + d)).1 → ℝ
  | 0 => fun u => peak X t u
  | d + 1 => fun e =>
      Sym2.lift ⟨fun u v => (wt X t d u + wt X t d v) / 2, fun _ _ => by ring⟩ e.1

private lemma wt_bounds (X : Σ V : Type, SimpleGraph V) (t : ℕ) :
    ∀ d : ℕ, ∀ u : (iterStep X (t + d)).1, 0 ≤ wt X t d u ∧ wt X t d u ≤ 1 := by
  intro d
  induction d with
  | zero =>
    intro u
    unfold wt peak
    split_ifs <;> constructor <;> norm_num
  | succ d ih =>
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      change 0 ≤ (wt X t d u + wt X t d v) / 2 ∧
        (wt X t d u + wt X t d v) / 2 ≤ 1
      have hu := ih u
      have hv := ih v
      constructor <;> linarith

private noncomputable def massAt (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (d : ℕ) : ℝ :=
  ∑ u : (iterStep X (t + d)).1, wt X t d u

private noncomputable def meanExAt (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (d : ℕ) : ℝ :=
  (∑ u : (iterStep X (t + d)).1, wt X t d u * exAt X (t + d) u) / massAt X t d

-- Cross multiplication also holds at zero mass, since every summand vanishes.
private lemma mass_mean (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (d : ℕ) :
    massAt X t d * meanExAt X t d =
      ∑ u, wt X t d u * exAt X (t + d) u := by
  by_cases h : massAt X t d = 0
  · have zero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ => (wt_bounds X t d u).1)).mp (show ∑ u, wt X t d u = 0 from h)
    rw [h,zero_mul]
    exact (sum_eq_zero fun u hu => by rw [zero u hu,zero_mul]).symm
  exact mul_div_cancel₀ _ h

private lemma massAt_le_card (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (d : ℕ) :
    massAt X t d ≤ (Nat.card (iterStep X (t + d)).1 : ℝ) := by
  unfold massAt
  calc
    ∑ u : (iterStep X (t + d)).1, wt X t d u
        ≤ ∑ _u : (iterStep X (t + d)).1, (1 : ℝ) :=
      Finset.sum_le_sum fun u _ => (wt_bounds X t d u).2
    _ = (Fintype.card (iterStep X (t + d)).1 : ℝ) := by simp
    _ = (Nat.card (iterStep X (t + d)).1 : ℝ) := by rw [Nat.card_eq_fintype_card]

private lemma two_mul_massAt_succ (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (d : ℕ) :
    2 * massAt X t (d + 1) =
      (2 + (2 : ℝ) ^ (t + d) * meanExAt X t d) * massAt X t d := by
  let G := (iterStep X (t + d)).2
  have hsum : 2 * massAt X t (d + 1) =
      ∑ u : (iterStep X (t + d)).1, degAt X (t + d) u * wt X t d u := by
    unfold massAt
    rw [Finset.mul_sum]
    have hedge := @edgeSum_real _ _ G (iterStep_fintype X (t + (d + 1)))
      (fun e => 2 * wt X t (d + 1) e)
      (fun u _ => wt X t d u) (fun u v huv => by
        change 2 * ((wt X t d u + wt X t d v) / 2) = wt X t d u + wt X t d v
        ring)
    refine hedge.trans (Finset.sum_congr rfl fun u _ => ?_)
    rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
    congr 1
    unfold degAt
    rw [natCard_neighborSet_eq_degree]
  rw [hsum]
  have hmean : (∑ u : (iterStep X (t + d)).1, wt X t d u * exAt X (t + d) u) =
      meanExAt X t d * massAt X t d := by
    rw [mul_comm, mass_mean]
  have hexp :
      (∑ u : (iterStep X (t + d)).1, degAt X (t + d) u * wt X t d u) =
      2 * massAt X t d + (2 : ℝ) ^ (t + d) *
        (∑ u : (iterStep X (t + d)).1, wt X t d u * exAt X (t + d) u) := by
    unfold massAt
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [degAt_eq_ex X (t + d) u]
    ring
  rw [hexp, hmean]
  ring

private lemma drop_step_bound {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (d : ℕ) :
    (meanExAt ⟨V, G⟩ t d - meanExAt ⟨V, G⟩ t (d + 1)) *
      (2 + (2 : ℝ) ^ (t + d) * meanExAt ⟨V, G⟩ t d) ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
  let X : Σ W : Type, SimpleGraph W := ⟨V, G⟩
  let H := (iterStep X (t + d)).2
  let M0 := massAt X t d
  let M1 := massAt X t (d + 1)
  let h0 := meanExAt X t d
  let h1 := meanExAt X t (d + 1)
  have h2M1 : 2 * M1 = (2 + (2 : ℝ) ^ (t + d) * h0) * M0 :=
    two_mul_massAt_succ X t d
  by_cases hM0pos : 0 < M0
  case neg =>
    have h := le_of_not_gt hM0pos
    have hz : M0 = 0 := le_antisymm h (sum_nonneg fun u _ => (wt_bounds X t d u).1)
    have hz' : M1 = 0 := by rw [hz,mul_zero] at h2M1; linarith
    have e0 : h0 = 0 := by simp [h0,meanExAt,show massAt X t d = 0 from hz]
    have e1 : h1 = 0 := by simp [h1,meanExAt,show massAt X t (d+1) = 0 from hz']
    change (h0 - h1) * (2 + (2 : ℝ) ^ (t + d) * h0) ≤ _
    rw [e0,e1,sub_self,zero_mul]
    positivity
  have hM1h1 : 2 * M1 * h1 =
      2 * ∑ e : (iterStep X (t + (d + 1))).1, wt X t (d + 1) e * exAt X (t + (d + 1)) e := by
    rw [mul_assoc]
    exact congrArg (2 * ·) (mass_mean X t (d+1))
  have hnext :
      2 * M1 * h1 =
      (∑ u : (iterStep X (t + d)).1, degAt X (t + d) u * wt X t d u * exAt X (t + d) u) -
      (1 / 2 : ℝ) * ∑ u : (iterStep X (t + d)).1, wt X t d u * lapAt X (t + d) u := by
    rw [hM1h1, Finset.mul_sum]
    have hedge := @edgeSum_real _ _ H (iterStep_fintype X (t + (d + 1)))
      (fun e => 2 * (wt X t (d + 1) e * exAt X (t + (d + 1)) e))
      (fun u v => wt X t d u * (exAt X (t + d) u + exAt X (t + d) v) / 2)
      (fun u v huv => by
        have hstep : exAt X (t + (d + 1)) ⟨s(u, v), huv⟩ =
            (exAt X (t + d) u + exAt X (t + d) v) / 2 :=
          exAt_succ X (t + d) huv
        change 2 * (((wt X t d u + wt X t d v) / 2) *
          exAt X (t + (d + 1)) ⟨s(u, v), huv⟩) = _
        rw [hstep]
        ring)
    refine hedge.trans ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hinner :
        (∑ v ∈ H.neighborFinset u,
          wt X t d u * (exAt X (t + d) u + exAt X (t + d) v) / 2) =
        (∑ _v ∈ H.neighborFinset u, wt X t d u * exAt X (t + d) u) -
        (1 / 2 : ℝ) * (wt X t d u *
          ∑ v ∈ H.neighborFinset u, (exAt X (t + d) u - exAt X (t + d) v)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [hinner, Finset.sum_const, nsmul_eq_mul, H.card_neighborFinset_eq_degree]
    have hdu : (H.degree u : ℝ) = degAt X (t + d) u := by
      unfold degAt
      rw [natCard_neighborSet_eq_degree]
    have hlu : (∑ v ∈ H.neighborFinset u, (exAt X (t + d) u - exAt X (t + d) v)) =
        lapAt X (t + d) u := rfl
    rw [hdu, hlu]
    ring
  have hM0_sum : (∑ u : (iterStep X (t + d)).1, wt X t d u) = M0 := rfl
  have hM0h0 : (∑ u : (iterStep X (t + d)).1, wt X t d u * exAt X (t + d) u) = M0 * h0 := by
    exact (mass_mean X t d).symm
  have hvar :
      0 ≤ ∑ u : (iterStep X (t + d)).1, wt X t d u * (exAt X (t + d) u - h0) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (wt_bounds X t d u).1 (sq_nonneg _)
  have hvar_eq :
      (∑ u : (iterStep X (t + d)).1, wt X t d u * (exAt X (t + d) u - h0) ^ 2) =
      (∑ u : (iterStep X (t + d)).1, wt X t d u * (exAt X (t + d) u) ^ 2) - M0 * h0 ^ 2 := by
    have hexp :
        (∑ u : (iterStep X (t + d)).1, wt X t d u * (exAt X (t + d) u - h0) ^ 2) =
        (∑ u : (iterStep X (t + d)).1, wt X t d u * (exAt X (t + d) u) ^ 2) -
        2 * h0 * (∑ u : (iterStep X (t + d)).1, wt X t d u * exAt X (t + d) u) +
        h0 ^ 2 * (∑ u : (iterStep X (t + d)).1, wt X t d u) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    rw [hexp, hM0h0, hM0_sum]
    ring
  have hdeg_ex :
      (∑ u : (iterStep X (t + d)).1, degAt X (t + d) u * wt X t d u * exAt X (t + d) u) =
      2 * (M0 * h0) + (2 : ℝ) ^ (t + d) *
        (∑ u : (iterStep X (t + d)).1, wt X t d u * (exAt X (t + d) u) ^ 2) := by
    rw [← hM0h0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [degAt_eq_ex X (t + d) u]
    ring
  have hlap_sum :
      (∑ u : (iterStep X (t + d)).1, wt X t d u * lapAt X (t + d) u) ≤
      (Fintype.card V : ℝ) ^ 2 * M0 := by
    rw [← hM0_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [mul_comm ((Fintype.card V : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left (lapAt_le_bound G (t + d) u) (wt_bounds X t d u).1
  have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ (t + d) := by positivity
  have hmul :
      (h0 - h1) * (2 + (2 : ℝ) ^ (t + d) * h0) * M0 ≤ ((Fintype.card V : ℝ) ^ 2 / 2) * M0 := by
    have hdiff : (h0 - h1) * (2 + (2 : ℝ) ^ (t + d) * h0) * M0 = 2 * M1 * h0 - 2 * M1 * h1 := by
      rw [h2M1]
      ring
    rw [hdiff, hnext, hdeg_ex]
    have h2M1h0 : 2 * M1 * h0 = 2 * (M0 * h0) + (2 : ℝ) ^ (t + d) * (M0 * h0 ^ 2) := by
      rw [h2M1]
      ring
    rw [h2M1h0]
    have hvar_mul : 0 ≤ (2 : ℝ) ^ (t + d) *
        ((∑ u : (iterStep X (t + d)).1, wt X t d u * (exAt X (t + d) u) ^ 2) - M0 * h0 ^ 2) :=
      mul_nonneg hpow0 (hvar_eq ▸ hvar)
    linarith
  exact le_of_mul_le_mul_right hmul hM0pos

-- Once the averaging starts at level s, the cumulative loss in mean
-- normalized excess is at most twice C / 2^s.
private lemma mean_lower (C : ℝ) (s : ℕ) (h : ℕ → ℝ) (hc : 0 ≤ C)
    (he : C / 2^s ≤ 1/4) (h0 : h 0 = 3)
    (hd : ∀ d, (h d - h (d+1)) * (2 + (2:ℝ)^(s+d) * h d) ≤ C) (d : ℕ) :
    3 - 2*(C / 2^s) + 2*(C / 2^(s+d)) ≤ h d := by
  induction d with
  | zero => rw [h0, Nat.add_zero]; linarith
  | succ d ih =>
    have hp : (0:ℝ) < 2^(s+d) := by positivity
    have h₁ : 1 ≤ h d := by linarith [div_nonneg hc hp.le]
    have diff : h d - h (d+1) ≤ C / 2^(s+d) := by
      by_cases ha : 0 ≤ h d - h (d+1)
      · apply (le_div_iff₀ hp).2
        apply le_trans _ (hd d)
        exact mul_le_mul_of_nonneg_left (by nlinarith only [h₁,hp]) ha
      · exact le_trans (le_of_not_ge ha) (div_nonneg hc hp.le)
    rw [← Nat.add_assoc, pow_succ, show C / (2^(s+d) * 2) = C / 2^(s+d) / 2 by ring]
    linarith

private lemma ratio_lower (s : ℕ) (M h : ℕ → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (he : ε ≤ 1/2)
    (hM : ∀ d, 0 ≤ M d)
    (hrec : ∀ d, 2 * M (d+1) = (2 + (2 : ℝ)^(s+d) * h d) * M d)
    (hm : ∀ d, 3 - ε ≤ h d) (d : ℕ) :
    (1 - d * ε) * (M 0 / P s) ≤ M d / P (s+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h₁ : (1 - ε) * D (s+d) ≤ 2 + (2:ℝ)^(s+d) * h d := by
      unfold D
      have hp : (0:ℝ) < 2^(s+d) := by positivity
      nlinarith only [hε, mul_le_mul_of_nonneg_left (hm d) hp.le, mul_nonneg hp.le hε]
    have h₂ : (1 - ε) * (M d / P (s+d)) ≤ M (d+1) / P (s+(d+1)) := by
      rw [← Nat.add_assoc, P, ← mul_div_assoc]
      apply (div_le_div_iff₀ (Ppos _) (mul_pos (Ppos _) (half_pos (Dpos _)))).2
      have H : (1 - ε) * M d * (D (s+d) / 2) ≤ M (d+1) := by
        linarith only [mul_le_mul_of_nonneg_right h₁ (hM d), hrec d]
      convert mul_le_mul_of_nonneg_right H (Ppos (s+d)).le using 1
      ring
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - ε by linarith)).trans h₂)
    rw [← mul_assoc, Nat.cast_succ]
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (hM 0) (Ppos _).le)
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg ε)]

private lemma lower {V : Type} [Fintype V] (G : SimpleGraph V) (s N : ℕ)
    (hs : s ≤ N) (hC : 4 * ((Fintype.card V : ℝ)^2 / 2) * (N + 1 : ℝ) ≤ (2:ℝ)^s)
    (hc : 4 / (3:ℝ)^s ≤ countAt ⟨V,G⟩ s / P s) :
    2 / (3:ℝ)^s ≤ numAt ⟨V,G⟩ N / P N := by
  let X : Σ W : Type, SimpleGraph W := ⟨V,G⟩
  let C := (Fintype.card V : ℝ)^2 / 2
  have c0 : 0 ≤ C := by unfold C; positivity
  have p2 : (0:ℝ) < 2^s := by positivity
  have c : C / 2^s ≤ 1/4 := by
    apply (div_le_iff₀ p2).2
    change 4 * C * _ ≤ _ at hC
    linarith [mul_nonneg c0 (Nat.cast_nonneg (α := ℝ) N)]
  have m0 : massAt X s 0 = countAt X s := rfl
  have mp : 0 < massAt X s 0 := by
    rw [m0]
    have hpos : 0 < countAt X s / P s := lt_of_lt_of_le (by positivity) hc
    have h := (lt_div_iff₀ (Ppos s)).mp hpos
    rwa [zero_mul] at h
  have mean : meanExAt X s 0 = 3 := by
    unfold meanExAt
    apply (div_eq_iff mp.ne').2
    rw [m0]
    unfold countAt
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    change peak X s u * exAt X s u = 3 * peak X s u
    unfold peak
    split
    · rename_i hu
      rw [hu, one_mul, mul_one]
    · rw [zero_mul, mul_zero]
  have hm : ∀ d, 3 - 2*(C / 2^s) ≤ meanExAt X s d := by
    intro d
    have h := mean_lower C s (meanExAt X s) c0 c mean (drop_step_bound G s) d
    exact le_trans (le_add_of_nonneg_right (by positivity)) h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hs
  have hd : (d : ℝ) * (2 * (C / 2^s)) ≤ 1/2 := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ p2]
    change 4 * C * _ ≤ _ at hC
    rw [Nat.cast_add] at hC
    linarith [mul_nonneg c0 (Nat.cast_nonneg (α := ℝ) s)]
  have hratio := ratio_lower s (massAt X s) (meanExAt X s) (2 * (C / 2^s))
    (by positivity) (by linarith) (fun i => sum_nonneg fun u _ => (wt_bounds X s i u).1)
    (two_mul_massAt_succ X s) hm d
  rw [m0] at hratio
  calc
    2 / (3:ℝ)^s = 1/2 * (4 / (3:ℝ)^s) := by ring
    _ ≤ (1 - d * (2 * (C / 2^s))) * (countAt X s / P s) :=
      mul_le_mul (by linarith) hc (by positivity) (by linarith)
    _ ≤ _ := hratio.trans (div_le_div_of_nonneg_right (massAt_le_card X s d) (Ppos _).le)

private def RegularPeak (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ) (d : ℝ) : Prop :=
  ∀ u, exAt X j u = 3 → ∑ v ∈ (iterStep X j).2.neighborFinset u, peak X j v = d

private lemma regstep (X : Σ V : Type, SimpleGraph V) [Finite X.1] (hx : RangeOk X)
    (j : ℕ) (d : ℝ) (hr : RegularPeak X j d) :
    RegularPeak X (j+1) (2*d-2) ∧ 2*countAt X (j+1) = d*countAt X j := by
  have hiff {u v : (iterStep X j).1} (h : (iterStep X j).2.Adj u v) :
      exAt X (j+1) ⟨s(u,v),h⟩ = 3 ↔ exAt X j u = 3 ∧ exAt X j v = 3 := by
    rw [exAt_succ X j h]
    constructor
    · intro he
      constructor <;> linarith [(hx j u).2, (hx j v).2]
    · rintro ⟨hu,hv⟩
      rw [hu,hv]
      norm_num
  have hmul {u v : (iterStep X j).1} (h : (iterStep X j).2.Adj u v) :
      peak X (j+1) ⟨s(u,v),h⟩ = peak X j u * peak X j v := by
    unfold peak
    simp only [hiff h]
    by_cases hu : exAt X j u = 3 <;> simp [hu]
  constructor
  · have side {u v : (iterStep X j).1} (h : (iterStep X j).2.Adj u v)
        (hu : exAt X j u = 3) (hv : exAt X j v = 3) :
        (∑ w ∈ ((iterStep X j).2.neighborFinset u).erase v,
          if hw : (iterStep X j).2.Adj u w then peak X (j+1) ⟨s(u,w),hw⟩ else 0) = d-1 := by
      have hcongr : (∑ w ∈ ((iterStep X j).2.neighborFinset u).erase v,
          if hw : (iterStep X j).2.Adj u w then peak X (j+1) ⟨s(u,w),hw⟩ else 0) =
          ∑ w ∈ ((iterStep X j).2.neighborFinset u).erase v, peak X j w := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have huw := ((iterStep X j).2.mem_neighborFinset u w).mp (mem_of_mem_erase hw)
        rw [dif_pos huw, hmul huw, show peak X j u = 1 from if_pos hu, one_mul]
      rw [hcongr, eq_sub_iff_add_eq, ← hr u hu]
      have hmem := ((iterStep X j).2.mem_neighborFinset u v).mpr h
      simpa only [show peak X j v = 1 from if_pos hv] using
        Finset.sum_erase_add _ (peak X j) hmem
    rintro ⟨⟨u,v⟩,h⟩ he
    change (iterStep X j).2.Adj u v at h
    obtain ⟨hu,hv⟩ := (hiff h).mp he
    have hs : (∑ t ∈ (iterStep X (j+1)).2.neighborFinset ⟨s(u,v),h⟩, peak X (j+1) t) =
        ∑ t ∈ (iterStep X j).2.lineGraph.neighborFinset ⟨s(u,v),h⟩, peak X (j+1) t := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      exact toFinset_eq_of_fintype _ _ _
    refine hs.trans ?_
    refine (lineGraph_neighborFinset_sum (iterStep X j).2 h (peak X (j+1))).trans ?_
    rw [side h hu hv, side h.symm hv hu]
    ring
  · unfold countAt
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (@edgeSum_real (iterStep X j).1 (iterStep_fintype X j) (iterStep X j).2
      (iterStep_fintype X (j+1)) (fun e => 2 * peak X (j+1) e)
      (fun u v => peak X j u * peak X j v) ?_).trans ?_
    · intro u v h
      rw [hmul h]
      ring
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum]
      by_cases hu : exAt X j u = 3
      · rw [hr u hu, mul_comm]
      · rw [show peak X j u = 0 from if_neg hu, zero_mul, mul_zero]

private lemma regprop (X : Σ V : Type, SimpleGraph V) [Finite X.1] (hx : RangeOk X)
    (a : ℝ) (hr : RegularPeak X 0 (2+a)) :
    ∀ j, 2*countAt X (j+1) = (2 + (2:ℝ)^j*a)*countAt X j := by
  have hall (j : ℕ) : RegularPeak X j (2 + (2:ℝ)^j*a) := by
    induction j with
    | zero => simpa only [pow_zero, one_mul] using hr
    | succ j ih =>
      rw [show (2:ℝ) + 2^(j+1)*a = 2*(2 + 2^j*a)-2 by rw [pow_succ]; ring]
      exact (regstep X hx j _ ih).1
  exact fun j => (regstep X hx j _ (hall j)).2

private lemma range_induct (X : Σ V : Type, SimpleGraph V) [Finite X.1]
    (h : ∀ v, 0 ≤ exAt X 0 v ∧ exAt X 0 v ≤ 3) : RangeOk X := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih =>
    rintro ⟨p,hp⟩
    induction p using Sym2.ind with
    | _ u v =>
      rw [exAt_succ X j (u := u) (v := v) hp]
      constructor <;> linarith [(ih u).1, (ih v).1, (ih u).2, (ih v).2]

private lemma clique_regular (X : Σ V : Type, SimpleGraph V) [Finite X.1]
    (hq : ∀ u v, exAt X 0 u = 3 → exAt X 0 v = 3 → u ≠ v → (iterStep X 0).2.Adj u v) :
    RegularPeak X 0 (countAt X 0 - 1) := by
  intro u hu
  let H := (iterStep X 0).2
  have sub : H.neighborFinset u ⊆ univ.erase u := by
    intro v hv
    exact mem_erase.mpr ⟨((H.mem_neighborFinset u v).mp hv).ne',mem_univ _⟩
  have eq : ∑ v ∈ H.neighborFinset u, peak X 0 v = ∑ v ∈ univ.erase u, peak X 0 v := by
    refine sum_subset sub fun v hv hne => ?_
    exact if_neg fun h => hne ((H.mem_neighborFinset u v).mpr
      (hq u v hu h (mem_erase.mp hv).1.symm))
  rw [eq, eq_sub_iff_add_eq]
  have he : peak X 0 u = 1 := if_pos hu
  rw [← he]
  exact sum_erase_add _ _ (mem_univ _)

private lemma seed_data {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V) (he : G.degree e = 4) (ho : ∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3) :
    let X : Σ W : Type, SimpleGraph W := ⟨G.edgeSet,G.lineGraph⟩
    RangeOk X ∧ countAt X 0 = (((G.neighborFinset e).filter (fun v => G.degree v = 3)).card : ℝ) ∧
    RegularPeak X 0 (countAt X 0 - 1) := by
  let X : Σ W : Type, SimpleGraph W := ⟨G.edgeSet,G.lineGraph⟩
  let B := (G.neighborFinset e).filter (fun v => G.degree v = 3)
  have deg : ∀ u v (a : G.Adj u v),
      exAt X 0 ⟨s(u,v),a⟩ = (G.degree u : ℝ) + (G.degree v : ℝ) - 4 := by
    intro u v a
    have h := exAt_succ ⟨V,G⟩ 0 (u := u) (v := v) a
    have hx (w : V) : exAt ⟨V,G⟩ 0 w = (G.degree w : ℝ) - 2 := by
      change ((Nat.card (G.neighborSet w) : ℝ) - 2) / 2^0 = _
      rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree, pow_zero, div_one]
    rw [hx u, hx v] at h
    change ((degAt X 0 ⟨s(u,v),a⟩ - 2) / 2^1) = _ at h
    change ((degAt X 0 ⟨s(u,v),a⟩ - 2) / 2^0) = _
    linarith
  have center : ∀ p : G.edgeSet, exAt X 0 p = 3 → ∃ v ∈ B, p.val = s(e,v) := by
    rintro ⟨p,a⟩
    induction p using Sym2.ind with
    | _ u v =>
      intro hp
      rw [deg u v a] at hp
      change G.Adj u v at a
      by_cases hu : u = e
      · subst u
        refine ⟨v,mem_filter.mpr ⟨(G.mem_neighborFinset e v).mpr a,?_⟩,rfl⟩
        norm_num [he] at hp
        exact_mod_cast (show (G.degree v : ℝ) = 3 by linarith)
      by_cases hv : v = e
      · subst v
        refine ⟨u,mem_filter.mpr ⟨(G.mem_neighborFinset e u).mpr a.symm,?_⟩,Sym2.eq_swap⟩
        norm_num [he] at hp
        exact_mod_cast (show (G.degree u : ℝ) = 3 by linarith)
      rcases ho u hu with h|h <;> rcases ho v hv with g|g <;> norm_num [h,g] at hp
  refine ⟨range_induct X ?_, ?_, clique_regular X ?_⟩
  · rintro ⟨p,a⟩
    induction p using Sym2.ind with
    | _ u v =>
      rw [deg u v a]
      change G.Adj u v at a
      by_cases hu : u = e
      · subst u
        rcases ho v a.ne' with h|h <;> norm_num [he,h]
      by_cases hv : v = e
      · subst v
        rcases ho u a.ne with h|h <;> norm_num [he,h]
      rcases ho u hu with h|h <;> rcases ho v hv with g|g <;> norm_num [h,g]
  · change countAt X 0 = (B.card : ℝ)
    unfold countAt peak
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 1
    symm
    let f : ∀ v, v ∈ B → G.edgeSet := fun v hv =>
      ⟨s(e,v),(G.mem_neighborFinset e v).mp (mem_filter.mp hv).1⟩
    refine Finset.card_bij f ?_ ?_ ?_
    · intro v hv
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have h := (G.mem_neighborFinset e v).mp (mem_filter.mp hv).1
      change exAt X 0 ⟨s(e,v),h⟩ = 3
      rw [deg e v h, he, (mem_filter.mp hv).2]
      norm_num
    · intro u hu v hv huv
      have h : s(e,u) = s(e,v) := congrArg Subtype.val huv
      rcases Sym2.eq_iff.mp h with ⟨_,g⟩ | ⟨g,h'⟩
      · exact g
      · exact h'.trans g
    · intro p hp
      obtain ⟨v,hv,eq⟩ := center p (mem_filter.mp hp).2
      exact ⟨v,hv,Subtype.ext eq.symm⟩
  · intro u v hu hv ne
    obtain ⟨x,_,hx⟩ := center u hu
    obtain ⟨y,_,hy⟩ := center v hv
    change G.lineGraph.Adj u v
    refine lineGraph_adj_iff_exists.mpr ⟨ne,e,?_,?_⟩
    · rw [hx]; exact Sym2.mem_iff.mpr (.inl rfl)
    · rw [hy]; exact Sym2.mem_iff.mpr (.inl rfl)

private lemma midpoint_power {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    ((x + y) / 2) ^ k ≤ x ^ k / 2 + y ^ k / 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    rcases le_total x y with h | h
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr (pow_le_pow_left₀ hx h k))]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr (pow_le_pow_left₀ hy h k))]

private lemma edgeSum_le_real {V : Type} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (g : G.edgeSet → ℝ) (f : V → ℝ)
    (h : ∀ u v (a : G.Adj u v), g ⟨s(u, v), a⟩ ≤ f u + f v) :
    ∑ e, g e ≤ ∑ u, (G.degree u : ℝ) * f u := by
  let l : G.edgeSet → ℝ := fun e =>
    Sym2.lift ⟨fun u v => f u + f v, fun _ _ => add_comm _ _⟩ e.1
  have hle : ∑ e, g e ≤ ∑ e, l e := by
    refine Finset.sum_le_sum ?_
    rintro ⟨⟨u, v⟩, huv⟩ _
    exact h u v huv
  rw [edgeSum_real G l (fun u _ => f u) (fun _ _ _ => rfl)] at hle
  simpa only [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree] using hle

private lemma contract_upper (X : Σ V : Type, SimpleGraph V) [Finite X.1]
    (hx : RangeOk X) (j k : ℕ) :
    (∑ e, ((2 + exAt X (j+1) e) / 5) ^ k) / P (j+1) ≤
      (∑ u, ((2 + exAt X j u) / 5) ^ (k+1)) / P j := by
  have step : (∑ e, ((2 + exAt X (j+1) e) / 5) ^ k) ≤
      ∑ u, D j / 2 * ((2 + exAt X j u) / 5) ^ (k+1) := by
    refine le_trans (@edgeSum_le_real _ (iterStep_fintype X j) (iterStep X j).2
      (iterStep_fintype X (j+1)) (fun e => ((2 + exAt X (j+1) e) / 5) ^ k)
      (fun u => ((2 + exAt X j u) / 5) ^ k / 2) ?_) ?_
    · intro u v huv
      have hu := (hx j u).1
      have hv := (hx j v).1
      rw [exAt_succ X j huv]
      convert midpoint_power (x := (2 + exAt X j u) / 5)
        (y := (2 + exAt X j v) / 5) (by positivity) (by positivity) k using 2
      ring
    · refine Finset.sum_le_sum fun u _ => ?_
      have hu := (hx j u).1
      have hu' := (hx j u).2
      have hd : ((iterStep X j).2.degree u : ℝ) ≤ D j * ((2 + exAt X j u) / 5) := by
        rw [← natCard_neighborSet_eq_degree]
        change degAt X j u ≤ _
        rw [degAt_eq_ex]
        unfold D
        have hp : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
        nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hu')]
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq (by ring)
  rw [← Finset.mul_sum] at step
  rw [P, div_le_div_iff₀ (mul_pos (Ppos _) (half_pos (Dpos _))) (Ppos _)]
  exact (mul_le_mul_of_nonneg_right step (Ppos j).le).trans_eq (by ring)

private lemma majorant_upper (X : Σ V : Type, SimpleGraph V) [Finite X.1]
    (hx : RangeOk X) (t k : ℕ) :
    numAt X (t+k) / P (t+k) ≤ (∑ u, ((2 + exAt X t u) / 5) ^ k) / P t := by
  induction k generalizing t with
  | zero => simp [numAt, Nat.card_eq_fintype_card]
  | succ k ih =>
    rw [Nat.add_succ, ← Nat.succ_add]
    exact (ih (t+1)).trans (contract_upper X hx t k)

private lemma numAt_upper (X : Σ V : Type, SimpleGraph V) [Finite X.1]
    (hx : RangeOk X) (t : ℕ) : numAt X t / P t ≤ numAt X 0 := by
  have h := majorant_upper X hx 0 t
  rw [Nat.zero_add, P, div_one] at h
  refine h.trans ?_
  have m : ∑ _ : (iterStep X 0).1, (1 : ℝ) = numAt X 0 := by
    simp [numAt, Nat.card_eq_fintype_card]
  rw [← m]
  refine Finset.sum_le_sum fun u _ => ?_
  obtain ⟨hu, hu'⟩ := hx 0 u
  exact pow_le_one₀ (by positivity) (by linarith)

private lemma gap_upper (X : Σ V : Type, SimpleGraph V) (hx : RangeOk X) (t : ℕ)
    (u : (iterStep X t).1) (hne : exAt X t u ≠ 3) :
    (2 + exAt X t u) / 5 ≤ 1 - 1 / (5 * (2 : ℝ)^t) := by
  have hp : 0 < (2 : ℝ) ^ t := by positivity
  have hlt : degAt X t u < 2 + (2 : ℝ)^t * 3 := by
    rw [degAt_eq_ex]
    linarith only [mul_lt_mul_of_pos_left (lt_of_le_of_ne (hx t u).2 hne) hp]
  have hn : Nat.card ((iterStep X t).2.neighborSet u) < 2 + 2^t * 3 := by
    unfold degAt at hlt
    exact_mod_cast hlt
  have hd : degAt X t u + 1 ≤ 2 + (2 : ℝ)^t * 3 := by
    unfold degAt
    exact_mod_cast (Nat.succ_le_of_lt hn)
  rw [degAt_eq_ex] at hd
  field_simp
  linarith

private lemma upper (X : Σ V : Type, SimpleGraph V) [Finite X.1] (hx : RangeOk X)
    (hc : ∀ j, countAt X j = 3) (t N : ℕ) (ht : t ≤ N) :
    numAt X N / P N ≤ 3 / P t + numAt X 0 * (1 - 1 / (5 * (2 : ℝ)^t))^(N-t) := by
  let r := 1 - 1 / (5 * (2 : ℝ)^t)
  have hr : 0 ≤ r := by
    have h : (1 : ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hsum : (∑ u, ((2 + exAt X t u) / 5) ^ (N-t)) ≤ 3 + numAt X t * r^(N-t) := by
    have h : (∑ u, (peak X t u + r^(N-t))) = 3 + numAt X t * r^(N-t) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        ← Nat.card_eq_fintype_card]
      exact congrArg (fun z => z + numAt X t * r^(N-t)) (hc t)
    rw [← h]
    refine Finset.sum_le_sum fun u _ => ?_
    unfold peak
    by_cases he : exAt X t u = 3
    · rw [if_pos he, he, show ((2 + 3) / 5 : ℝ) = 1 by norm_num, one_pow]
      exact le_add_of_nonneg_right (pow_nonneg hr _)
    · rw [if_neg he, zero_add]
      have hu := (hx t u).1
      exact pow_le_pow_left₀ (by positivity) (gap_upper X hx t u he) _
  have h := majorant_upper X hx t (N-t)
  rw [Nat.add_sub_of_le ht] at h
  refine h.trans ((div_le_div_of_nonneg_right hsum (Ppos _).le).trans ?_)
  rw [add_div, mul_div_right_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (numAt_upper X hx t) (pow_nonneg hr _))

private lemma scalar_growth (t : ℕ) (ht : 12 ≤ t) :
    3 * (3 : ℝ) ^ (3 * t) ≤ P t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num [P, D]
  | succ t ht ih =>
    have hp : (2 : ℝ) ^ 6 ≤ 2 ^ t :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hD : (3 : ℝ) ^ 3 ≤ D t / 2 := by
      unfold D
      linarith
    rw [P, Nat.mul_succ, pow_add, ← mul_assoc]
    exact mul_le_mul ih hD (by positivity) (Ppos _).le

private lemma scalar_half (m : ℕ) (hm : 1 ≤ (m : ℝ)) :
    (1 - 1 / (m : ℝ)) ^ m ≤ 1 / 2 := by
  have hm' : 0 < (m : ℝ) := by linarith
  let x := 1 / (m : ℝ)
  have hx : 0 ≤ 1 - x := sub_nonneg.mpr ((div_le_one hm').mpr hm)
  have bound (k : ℕ) : (1 - x) ^ k * (1 + k * x) ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, Nat.cast_succ]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx k)) ih
      nlinarith only [show 0 ≤ ((k : ℝ) + 1) * x ^ 2 by positivity]
  have h := bound m
  have hmx : (m : ℝ) * x = 1 := by unfold x; field_simp
  rw [hmx] at h
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)

private lemma separate (C n : ℝ) (hC : 0 ≤ C) (hn : 0 ≤ n) :
    ∃ t s N : ℕ, t ≤ N ∧ s ≤ N ∧ 4 * C * (N+1 : ℝ) ≤ (2 : ℝ)^s ∧
      3 / P t + n * (1 - 1 / (5 * (2 : ℝ)^t))^(N-t) < 2 / (3 : ℝ)^s := by
  obtain ⟨t, ht⟩ := exists_nat_gt (4 * C + n + 12)
  have ht' : 12 ≤ t := by exact_mod_cast (show (12 : ℝ) ≤ t by linarith)
  have hpow : (t : ℝ) < 2 ^ t := by exact_mod_cast Nat.lt_two_pow_self
  have hn' : n < 2 ^ t := by linarith
  have hC' : 4 * C ≤ 2 ^ t := by linarith
  let m := 5 * 2 ^ t
  let N := t + m * (6 * t)
  have hbig : 31 * (t + 1) ≤ 2 ^ t := by
    clear ht hpow hn' hC'
    induction t, ht' using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [pow_succ]
      omega
  have hN : N + 1 ≤ 2 ^ (2 * t) := by
    have h1 : 1 ≤ (2 : ℕ) ^ t := by omega
    calc
      N + 1 ≤ 2 ^ t * (31 * (t + 1)) := by
        unfold N m
        nlinarith [Nat.mul_le_mul_right t h1]
      _ ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul_left _ hbig
      _ = _ := by rw [two_mul, pow_add]
  refine ⟨t, 3 * t, N, Nat.le_add_right _ _, ?_, ?_, ?_⟩
  · have hm : 1 ≤ m := by unfold m; omega
    unfold N
    have := Nat.mul_le_mul_right (6 * t) hm
    omega
  · have hN' : (N : ℝ) + 1 ≤ 2 ^ (2 * t) := by exact_mod_cast hN
    calc
      _ ≤ (2 : ℝ)^t * 2^(2*t) := mul_le_mul hC' hN' (by positivity) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hP : 3 / P t ≤ 1 / (3 : ℝ)^(3*t) := by
    rw [div_le_div_iff₀ (Ppos _) (by positivity), one_mul]
    exact scalar_growth t ht'
  have hm : 1 ≤ (m : ℝ) := by
    exact_mod_cast (show 1 ≤ m by unfold m; omega)
  have hhalf := scalar_half m hm
  have hhalf0 : 0 ≤ (1 - 1 / (m : ℝ)) ^ m :=
    pow_nonneg (sub_nonneg.mpr ((div_le_one (by linarith : 0 < (m : ℝ))).mpr hm)) _
  have htail : n * (1 - 1 / (5 * (2 : ℝ)^t))^(N-t) < 1 / (3 : ℝ)^(3*t) := by
    have hm' : (m : ℝ) = 5 * 2 ^ t := by simp [m]
    rw [← hm', show N - t = m * (6 * t) by unfold N; omega, pow_mul]
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 ^ (3 * t))).mpr
    calc
      _ ≤ n * (1 / 2 : ℝ)^(6*t) * 3^(3*t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hhalf0 hhalf _) hn) (by positivity)
      _ < 2^t * (1 / 2 : ℝ)^(6*t) * 3^(3*t) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hn' (by positivity)) (by positivity)
      _ = ((2 : ℝ) * (1 / 2)^6 * 3^3)^t := by rw [pow_mul, pow_mul, mul_pow, mul_pow]
      _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact (add_lt_add_of_le_of_lt hP htail).trans_eq (by rw [← add_div]; norm_num)

-- The K4 side retains at least a third of its normalized peak count at every step.
private lemma four_peaks (X : Σ V : Type, SimpleGraph V) [Finite X.1]
    (hx : RangeOk X) (hc : countAt X 0 = 4) (hr : RegularPeak X 0 (countAt X 0 - 1)) (j : ℕ) :
    4 / (3:ℝ)^j ≤ countAt X j / P j := by
  have recu := regprop X hx 1 (by rw [hc] at hr; norm_num at hr ⊢; exact hr)
  induction j with
  | zero => simp [P, hc]
  | succ j ih =>
    have h0 : 0 ≤ countAt X j := by
      unfold countAt peak
      exact sum_nonneg fun u _ => by split <;> norm_num
    have h1 : countAt X j * D j ≤ 6 * countAt X (j+1) := by
      unfold D
      linarith only [recu j,h0]
    rw [pow_succ, show 4 / ((3:ℝ)^j * 3) = 4 / (3:ℝ)^j / 3 by ring]
    refine le_trans (div_le_div_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 3)) ?_
    rw [show countAt X j / P j / 3 = countAt X j / (P j * 3) by ring, P]
    apply (div_le_div_iff₀ (by have := Ppos j; positivity)
      (mul_pos (Ppos _) (half_pos (Dpos _)))).2
    linarith only [mul_le_mul_of_nonneg_left h1 (Ppos j).le]

private lemma three_neighbors {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V) (he : G.degree e = 4)
    (ht : ∃ x y z, G.Adj e x ∧ G.Adj e y ∧ G.Adj e z ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.degree x = 3 ∧ G.degree y = 3 ∧ G.degree z = 3)
    (ha : ¬ (∀ x, G.Adj e x → G.degree x = 3)) :
    ((G.neighborFinset e).filter (fun v => G.degree v = 3)).card = 3 := by
  let B := (G.neighborFinset e).filter (fun v => G.degree v = 3)
  have lt : B.card < 4 := by
    rw [← he, ← G.card_neighborFinset_eq_degree]
    apply card_lt_card
    refine ⟨filter_subset _ _, fun h => ha fun x a => ?_⟩
    exact (mem_filter.mp (h ((G.mem_neighborFinset e x).mpr a))).2
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz,dx,dy,dz⟩ := ht
  have sub : ({x,y,z} : Finset V) ⊆ B := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [B,hx,hy,hz,dx,dy,dz]
  have h := card_le_card sub
  rw [show ({x,y,z} : Finset V).card = 3 by simp [hxy,hxz,hyz]] at h
  exact le_antisymm (Nat.le_of_lt_succ lt) h

private theorem comparison : OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1.H1 := by
  intro V W iV iW G J iG iJ e f he ho ha hf hp ht hn
  let X : Σ T : Type, SimpleGraph T := ⟨G.edgeSet,G.lineGraph⟩
  let Y : Σ T : Type, SimpleGraph T := ⟨J.edgeSet,J.lineGraph⟩
  obtain ⟨hx,cx,rx⟩ := seed_data G e he ho
  obtain ⟨hy,cy,ry⟩ := seed_data J f hf hp
  have cx' : countAt X 0 = 4 := by
    have hfilter : (G.neighborFinset e).filter (fun v => G.degree v = 3) = G.neighborFinset e :=
      filter_eq_self.mpr fun v hv => ha v ((G.mem_neighborFinset e v).mp hv)
    rw [hfilter, G.card_neighborFinset_eq_degree, he, Nat.cast_ofNat] at cx
    exact cx
  have cy' : countAt Y 0 = 3 := by
    rw [three_neighbors J f hf ht hn, Nat.cast_ofNat] at cy
    exact cy
  have regY : RegularPeak Y 0 (2 + 0) := by
    rw [cy'] at ry
    norm_num at ry ⊢
    exact ry
  have tri : ∀ j, countAt Y j = 3 := by
    intro j
    induction j with
    | zero => exact cy'
    | succ j ih =>
      have h := regprop Y hy 0 regY j
      rw [ih] at h
      linarith
  obtain ⟨t,s,N,htN,hsN,hC,sep⟩ :=
    separate ((Fintype.card G.edgeSet : ℝ)^2 / 2) (numAt Y 0)
      (by positivity) (by unfold numAt; positivity)
  have high := lower G.lineGraph s N hsN hC (four_peaks X hx cx' rx s)
  have low := upper Y hy tri t N htN
  have lt : numAt Y N / P N < numAt X N / P N := lt_of_le_of_lt low (lt_of_lt_of_le sep high)
  refine ⟨N+1,fun eq => ?_⟩
  have eq' : numAt X N = numAt Y N := by
    unfold numAt
    rw [iterStep_eq_iterate,iterStep_eq_iterate]
    exact congrArg (Nat.cast : ℕ → ℝ) eq
  rw [eq'] at lt
  exact (lt_irrefl _ lt)

end GrahamClique

theorem OMA.solution : OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1.H1 :=
  GrahamClique.comparison

