import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d8d8c562b1efac50d419b18b1fd8b24ad867ebfb/proofs/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H1.lean
-- Credit: @JasonZhu314
-- Credit: Xavier Butler for the weighted mass and Laplacian argument adapted below.
-- Credit: @sashaMSU for the zero-mass argument and simplified propagation.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16969bd9d0c49b59f8c00bb5aad3d7e064903f23/proofs/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H2.lean
-- Source: Xavier Butler, original proof in this file, blob 12cf3b7c1339cb920262b6d1bbed86a6c7d5f7d5.

/-
Write D j = 2 + 12 · 2^j and normalize the order by the product P
of the D j / 2 factors. The desired lower bound at N = 24 t 2^t
has scale exp(-t) / (t P t).

At stage t the original triangle still gives three vertices of degree
D t whose neighbors have degree at least D t - 1. The edges at just
one of these vertices give a clique at t+1. Each has normalized excess
(degree - 2) / 2^(t+1) at least L = 12 - 1/2^(t+1). This lower bound
is preserved on all iterates of the clique, by averaging.

Follow that clique internally for l steps, with t ≤ 2^l ≤ 2t. The
normalized order it supplies at s = t+1+l is at least 1/(2^l P t).
Now put weight one on every vertex above or at the threshold L at s
and average weights along all edges. The weighted mean of normalized
excess loses at most 2C/2^s in total, where C depends only on the
initial graph. This contributes only a constant to the exponent,
whereas the loss from the starting threshold contributes exactly
N / (12 · 2^(t+1)) = t. The quadratic correction in the exponential
bound stays bounded as well.
-/

namespace GrahamTriangle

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

private noncomputable def D (j : ℕ) : ℝ := 2 + 2 ^ j * 12

private noncomputable def P : ℕ → ℝ
  | 0 => 1
  | j + 1 => P j * (D j / 2)

private lemma Dpos (j : ℕ) : 0 < D j := by unfold D; positivity

private lemma Ppos (j : ℕ) : 0 < P j := by
  induction j with
  | zero => simp [P]
  | succ j ih => rw [P]; exact mul_pos ih (half_pos (Dpos _))

private noncomputable def peak (L : ℝ) (X : Σ V : Type, SimpleGraph V) (j : ℕ)
    (u : (iterStep X j).1) : ℝ := if L ≤ exAt X j u then 1 else 0

private noncomputable def countAt (L : ℝ) (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ) : ℝ :=
  ∑ u, peak L X j u

private noncomputable def numAt (X : Σ V : Type, SimpleGraph V) (j : ℕ) : ℝ :=
  (Nat.card (iterStep X j).1 : ℝ)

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
    rw [hadd]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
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
    rw [hadd]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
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

private noncomputable def wt (L : ℝ) (X : Σ V : Type, SimpleGraph V) (t : ℕ)
    : (d : ℕ) → (iterStep X (t + d)).1 → ℝ
  | 0 => fun u => peak L X t u
  | d + 1 => fun e =>
      Sym2.lift ⟨fun u v => (wt L X t d u + wt L X t d v) / 2, fun _ _ => by ring⟩ e.1

private lemma wt_bounds (L : ℝ) (X : Σ V : Type, SimpleGraph V) (t : ℕ) :
    ∀ d : ℕ, ∀ u : (iterStep X (t + d)).1, 0 ≤ wt L X t d u ∧ wt L X t d u ≤ 1 := by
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
      change 0 ≤ (wt L X t d u + wt L X t d v) / 2 ∧
        (wt L X t d u + wt L X t d v) / 2 ≤ 1
      have hu := ih u
      have hv := ih v
      constructor <;> linarith

private noncomputable def massAt (L : ℝ) (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (d : ℕ) : ℝ :=
  ∑ u : (iterStep X (t + d)).1, wt L X t d u

private noncomputable def meanExAt (L : ℝ) (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (d : ℕ) : ℝ :=
  (∑ u : (iterStep X (t + d)).1, wt L X t d u * exAt X (t + d) u) / massAt L X t d

-- Cross multiplication also holds at zero mass, since every summand vanishes.
private lemma mass_mean (L : ℝ) (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (d : ℕ) :
    massAt L X t d * meanExAt L X t d =
      ∑ u, wt L X t d u * exAt X (t + d) u := by
  by_cases h : massAt L X t d = 0
  · have zero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ => (wt_bounds L X t d u).1)).mp (show ∑ u, wt L X t d u = 0 from h)
    rw [h,zero_mul]
    exact (sum_eq_zero fun u hu => by rw [zero u hu,zero_mul]).symm
  exact mul_div_cancel₀ _ h

private lemma massAt_le_card (L : ℝ) (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (d : ℕ) :
    massAt L X t d ≤ (Nat.card (iterStep X (t + d)).1 : ℝ) := by
  unfold massAt
  calc
    ∑ u : (iterStep X (t + d)).1, wt L X t d u
        ≤ ∑ _u : (iterStep X (t + d)).1, (1 : ℝ) :=
      Finset.sum_le_sum fun u _ => (wt_bounds L X t d u).2
    _ = (Fintype.card (iterStep X (t + d)).1 : ℝ) := by simp
    _ = (Nat.card (iterStep X (t + d)).1 : ℝ) := by rw [Nat.card_eq_fintype_card]

private lemma two_mul_massAt_succ (L : ℝ) (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (d : ℕ) :
    2 * massAt L X t (d + 1) =
      (2 + (2 : ℝ) ^ (t + d) * meanExAt L X t d) * massAt L X t d := by
  let G := (iterStep X (t + d)).2
  have hsum : 2 * massAt L X t (d + 1) =
      ∑ u : (iterStep X (t + d)).1, degAt X (t + d) u * wt L X t d u := by
    unfold massAt
    rw [Finset.mul_sum]
    have hedge := @edgeSum_real _ _ G (iterStep_fintype X (t + (d + 1)))
      (fun e => 2 * wt L X t (d + 1) e)
      (fun u _ => wt L X t d u) (fun u v huv => by
        change 2 * ((wt L X t d u + wt L X t d v) / 2) = wt L X t d u + wt L X t d v
        ring)
    refine hedge.trans (Finset.sum_congr rfl fun u _ => ?_)
    rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
    congr 1
    unfold degAt
    rw [natCard_neighborSet_eq_degree]
  rw [hsum]
  have hmean : (∑ u : (iterStep X (t + d)).1, wt L X t d u * exAt X (t + d) u) =
      meanExAt L X t d * massAt L X t d := by
    rw [mul_comm, mass_mean]
  have hexp :
      (∑ u : (iterStep X (t + d)).1, degAt X (t + d) u * wt L X t d u) =
      2 * massAt L X t d + (2 : ℝ) ^ (t + d) *
        (∑ u : (iterStep X (t + d)).1, wt L X t d u * exAt X (t + d) u) := by
    unfold massAt
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [degAt_eq_ex X (t + d) u]
    ring
  rw [hexp, hmean]
  ring

private lemma drop_step_bound (L : ℝ) {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (d : ℕ) :
    (meanExAt L ⟨V, G⟩ t d - meanExAt L ⟨V, G⟩ t (d + 1)) *
      (2 + (2 : ℝ) ^ (t + d) * meanExAt L ⟨V, G⟩ t d) ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
  let X : Σ W : Type, SimpleGraph W := ⟨V, G⟩
  let H := (iterStep X (t + d)).2
  let M0 := massAt L X t d
  let M1 := massAt L X t (d + 1)
  let h0 := meanExAt L X t d
  let h1 := meanExAt L X t (d + 1)
  have h2M1 : 2 * M1 = (2 + (2 : ℝ) ^ (t + d) * h0) * M0 :=
    two_mul_massAt_succ L X t d
  by_cases hM0pos : 0 < M0
  case neg =>
    have h := le_of_not_gt hM0pos
    have hz : M0 = 0 := le_antisymm h (sum_nonneg fun u _ => (wt_bounds L X t d u).1)
    have hz' : M1 = 0 := by rw [hz,mul_zero] at h2M1; linarith
    have e0 : h0 = 0 := by simp [h0,meanExAt,show massAt L X t d = 0 from hz]
    have e1 : h1 = 0 := by simp [h1,meanExAt,show massAt L X t (d+1) = 0 from hz']
    change (h0 - h1) * (2 + (2 : ℝ) ^ (t + d) * h0) ≤ _
    rw [e0,e1,sub_self,zero_mul]
    positivity
  have hM1h1 : 2 * M1 * h1 =
      2 * ∑ e : (iterStep X (t + (d + 1))).1, wt L X t (d + 1) e * exAt X (t + (d + 1)) e := by
    rw [mul_assoc]
    exact congrArg (2 * ·) (mass_mean L X t (d+1))
  have hnext :
      2 * M1 * h1 =
      (∑ u : (iterStep X (t + d)).1, degAt X (t + d) u * wt L X t d u * exAt X (t + d) u) -
      (1 / 2 : ℝ) * ∑ u : (iterStep X (t + d)).1, wt L X t d u * lapAt X (t + d) u := by
    rw [hM1h1, Finset.mul_sum]
    have hedge := @edgeSum_real _ _ H (iterStep_fintype X (t + (d + 1)))
      (fun e => 2 * (wt L X t (d + 1) e * exAt X (t + (d + 1)) e))
      (fun u v => wt L X t d u * (exAt X (t + d) u + exAt X (t + d) v) / 2)
      (fun u v huv => by
        have hstep : exAt X (t + (d + 1)) ⟨s(u, v), huv⟩ =
            (exAt X (t + d) u + exAt X (t + d) v) / 2 :=
          exAt_succ X (t + d) huv
        change 2 * (((wt L X t d u + wt L X t d v) / 2) *
          exAt X (t + (d + 1)) ⟨s(u, v), huv⟩) = _
        rw [hstep]
        ring)
    refine hedge.trans ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hinner :
        (∑ v ∈ H.neighborFinset u,
          wt L X t d u * (exAt X (t + d) u + exAt X (t + d) v) / 2) =
        (∑ _v ∈ H.neighborFinset u, wt L X t d u * exAt X (t + d) u) -
        (1 / 2 : ℝ) * (wt L X t d u *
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
  have hM0_sum : (∑ u : (iterStep X (t + d)).1, wt L X t d u) = M0 := rfl
  have hM0h0 : (∑ u : (iterStep X (t + d)).1, wt L X t d u * exAt X (t + d) u) = M0 * h0 := by
    exact (mass_mean L X t d).symm
  have hvar :
      0 ≤ ∑ u : (iterStep X (t + d)).1, wt L X t d u * (exAt X (t + d) u - h0) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (wt_bounds L X t d u).1 (sq_nonneg _)
  have hvar_eq :
      (∑ u : (iterStep X (t + d)).1, wt L X t d u * (exAt X (t + d) u - h0) ^ 2) =
      (∑ u : (iterStep X (t + d)).1, wt L X t d u * (exAt X (t + d) u) ^ 2) - M0 * h0 ^ 2 := by
    have hexp :
        (∑ u : (iterStep X (t + d)).1, wt L X t d u * (exAt X (t + d) u - h0) ^ 2) =
        (∑ u : (iterStep X (t + d)).1, wt L X t d u * (exAt X (t + d) u) ^ 2) -
        2 * h0 * (∑ u : (iterStep X (t + d)).1, wt L X t d u * exAt X (t + d) u) +
        h0 ^ 2 * (∑ u : (iterStep X (t + d)).1, wt L X t d u) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    rw [hexp, hM0h0, hM0_sum]
    ring
  have hdeg_ex :
      (∑ u : (iterStep X (t + d)).1, degAt X (t + d) u * wt L X t d u * exAt X (t + d) u) =
      2 * (M0 * h0) + (2 : ℝ) ^ (t + d) *
        (∑ u : (iterStep X (t + d)).1, wt L X t d u * (exAt X (t + d) u) ^ 2) := by
    rw [← hM0h0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [degAt_eq_ex X (t + d) u]
    ring
  have hlap_sum :
      (∑ u : (iterStep X (t + d)).1, wt L X t d u * lapAt X (t + d) u) ≤
      (Fintype.card V : ℝ) ^ 2 * M0 := by
    rw [← hM0_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [mul_comm ((Fintype.card V : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left (lapAt_le_bound G (t + d) u) (wt_bounds L X t d u).1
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
        ((∑ u : (iterStep X (t + d)).1, wt L X t d u * (exAt X (t + d) u) ^ 2) - M0 * h0 ^ 2) :=
      mul_nonneg hpow0 (hvar_eq ▸ hvar)
    linarith
  exact le_of_mul_le_mul_right hmul hM0pos

-- Once the averaging starts at level s, the cumulative loss in mean
-- normalized excess is at most twice C / 2^s.
private lemma mean_lower (L : ℝ) (hL : 2 ≤ L) (C : ℝ) (s : ℕ) (h : ℕ → ℝ) (hc : 0 ≤ C)
    (he : C / 2^s ≤ 1/4) (h0 : L ≤ h 0)
    (hd : ∀ d, (h d - h (d+1)) * (2 + (2:ℝ)^(s+d) * h d) ≤ C) (d : ℕ) :
    L - 2*(C / 2^s) + 2*(C / 2^(s+d)) ≤ h d := by
  induction d with
  | zero => rw [Nat.add_zero]; linarith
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
    (hε : 0 ≤ ε) (he : ε ≤ 12)
    (hM : ∀ d, 0 ≤ M d)
    (hrec : ∀ d, 2 * M (d+1) = (2 + (2 : ℝ)^(s+d) * h d) * M d)
    (hm : ∀ d, 12 - ε ≤ h d) (d : ℕ) :
    (1 - ε/12)^d * (M 0 / P s) ≤ M d / P (s+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - ε / 12))
    rw [← Nat.add_assoc,P,← mul_div_assoc,div_le_div_iff₀ (Ppos _) (mul_pos (Ppos _) (half_pos (Dpos _)))]
    have step : (1 - ε/12) * D (s+d) ≤ 2 + (2:ℝ)^(s+d) * h d := by
      unfold D
      linarith only [hε,mul_le_mul_of_nonneg_left (hm d) (by positivity : (0:ℝ) ≤ 2^(s+d))]
    have bound := mul_le_mul_of_nonneg_right step (hM d)
    rw [← hrec] at bound
    linarith only [mul_le_mul_of_nonneg_right bound (Ppos (s+d)).le]

private lemma from_threshold {V : Type} [Fintype V] (G : SimpleGraph V) (s d : ℕ)
    (L C : ℝ) (hL : 2 ≤ L) (hl : L ≤ 12) (c : C = (Fintype.card V : ℝ)^2 / 2)
    (hC : C / 2^s ≤ 1/4) (hc : 0 < countAt L ⟨V,G⟩ s) :
    (1 - ((12-L) + 2*(C/2^s))/12)^d * (countAt L ⟨V,G⟩ s / P s) ≤
    numAt ⟨V,G⟩ (s+d) / P (s+d) := by
  let X : Σ W : Type, SimpleGraph W := ⟨V,G⟩
  have c0 : 0 ≤ C := by rw [c]; positivity
  have m0 : massAt L X s 0 = countAt L X s := rfl
  have mean : L ≤ meanExAt L X s 0 := by
    unfold meanExAt
    apply (le_div_iff₀ (m0.symm ▸ hc : 0 < massAt L X s 0)).2
    unfold massAt
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    change L * peak L X s u ≤ peak L X s u * exAt X s u
    unfold peak
    split
    · rename_i hu
      simpa using hu
    · simp
  have hm : ∀ i, 12 - ((12-L) + 2*(C/2^s)) ≤ meanExAt L X s i := by
    intro i
    have hh := mean_lower L hL C s (meanExAt L X s) c0 hC mean
      (fun j => c.symm ▸ drop_step_bound L G s j) i
    linarith only [hh, show (0:ℝ) ≤ 2 * (C/2^(s+i)) by positivity]
  have hratio := ratio_lower s (massAt L X s) (meanExAt L X s) ((12-L) + 2*(C/2^s))
    (by have := sub_nonneg.mpr hl; positivity) (by linarith)
    (fun i => sum_nonneg fun u _ => (wt_bounds L X s i u).1)
    (two_mul_massAt_succ L X s) hm d
  rw [m0] at hratio
  exact hratio.trans (div_le_div_of_nonneg_right (massAt_le_card L X s d) (Ppos _).le)

private lemma star {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cap : ∀ x, G.degree x ≤ 14)
    (tri : ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      ∀ x, G.degree x = 14 ↔ x = a ∨ x = b ∨ x = c)
    (full : ∀ x, G.degree x = 14 → ∀ y, G.Adj x y → 14 ≤ G.degree y + 1)
    (t : ℕ) :
    ∃ S : Finset (iterStep ⟨V,G⟩ (t+1)).1, (S.card : ℝ) = D t ∧
      (∀ x ∈ S, 12 - 1/(2:ℝ)^(t+1) ≤ exAt ⟨V,G⟩ (t+1) x) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (iterStep ⟨V,G⟩ (t+1)).2.Adj x y) := by
  let X : Σ W : Type, SimpleGraph W := ⟨V,G⟩
  let Good (j : ℕ) (u : (iterStep X j).1) : Prop :=
    exAt X j u = 12 ∧ ∀ v, (iterStep X j).2.Adj u v → 12 - 1/(2:ℝ)^j ≤ exAt X j v
  have incident {j : ℕ} {u : (iterStep X j).1} (hu : Good j u)
      (x : (iterStep X j).2.edgeSet) (hm : u ∈ x.val) :
      12 - 1/(2:ℝ)^(j+1) ≤ exAt X (j+1) x := by
    rcases x with ⟨x,hx⟩
    obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp hm
    have h : (iterStep X j).2.Adj u v := hx
    rw [exAt_succ X j h, hu.1, pow_succ, ← div_div]
    linarith [hu.2 v h]
  have edge {j : ℕ} {u v : (iterStep X j).1} (h : (iterStep X j).2.Adj u v)
      (hu : Good j u) (hv : Good j v) : Good (j+1) ⟨s(u,v),h⟩ := by
    constructor
    · rw [exAt_succ X j h, hu.1, hv.1]
      norm_num
    · intro x hx
      obtain ⟨_,w,hw,hm⟩ := lineGraph_adj_iff_exists.mp hx
      rcases Sym2.mem_iff.mp hw with rfl|rfl
      · exact incident hu x hm
      · exact incident hv x hm
  have link {W : Type} {H : SimpleGraph W} {a b c : W}
      (hab : H.Adj a b) (hbc : H.Adj b c) (hne : a ≠ c) :
      H.lineGraph.Adj ⟨s(a,b),hab⟩ ⟨s(b,c),hbc⟩ := by
    refine lineGraph_adj_iff_exists.mpr ⟨?_,b,Sym2.mem_iff.mpr (.inr rfl),
      Sym2.mem_iff.mpr (.inl rfl)⟩
    intro he
    have he' : s(a,b) = s(b,c) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp he' with h|h
    · exact hab.ne h.1
    · exact hne h.1
  have triangle (j : ℕ) : ∃ a b c : (iterStep X j).1,
      (iterStep X j).2.Adj a b ∧ (iterStep X j).2.Adj a c ∧ (iterStep X j).2.Adj b c ∧
      Good j a ∧ Good j b ∧ Good j c := by
    induction j with
    | zero =>
      obtain ⟨a,b,c,hab,hac,hbc,hd⟩ := tri
      have count (u : V) : Nat.card (G.neighborSet u) = G.degree u := by
        rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
      have base (u : V) (hu : 14 ≤ G.degree u) : Good 0 u := by
        have du := le_antisymm (cap u) hu
        constructor
        · change ((Nat.card (G.neighborSet u) : ℝ) - 2) / 2^0 = 12
          rw [count u, du]
          norm_num
        · change ∀ v : V, G.Adj u v →
            12 - 1/(2:ℝ)^0 ≤ ((Nat.card (G.neighborSet v) : ℝ) - 2) / 2^0
          intro v h
          have hv : (13:ℝ) ≤ (G.degree v : ℝ) := by
            have hh := full u du v h
            exact_mod_cast (show 13 ≤ G.degree v by omega)
          rw [count v, pow_zero]
          linarith
      exact ⟨a,b,c,hab,hac,hbc,base a ((hd a).mpr (.inl rfl)).ge,
        base b ((hd b).mpr (.inr (.inl rfl))).ge,base c ((hd c).mpr (.inr (.inr rfl))).ge⟩
    | succ j ih =>
      obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := ih
      exact ⟨⟨s(a,b),hab⟩,⟨s(b,c),hbc⟩,⟨s(c,a),hac.symm⟩,
        link hab hbc hac.ne,(link hac.symm hab hbc.ne.symm).symm,link hbc hac.symm hab.ne.symm,
        edge hab ha hb,edge hbc hb hc,edge hac.symm hc ha⟩
  obtain ⟨a,_,_,_,_,_,ha,_,_⟩ := triangle t
  let H := (iterStep X t).2
  let S : Finset H.edgeSet := univ.filter fun x => a ∈ x.val
  have hs : S.image Subtype.val = H.incidenceFinset a := by
    ext w
    rw [mem_image,H.incidenceFinset_eq_filter,mem_filter,mem_edgeFinset]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,(mem_filter.mp hx).2⟩
    · rintro ⟨hw,ha⟩
      exact ⟨⟨w,hw⟩,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  refine ⟨S,?_,fun x hx => incident ha x (mem_filter.mp hx).2,?_⟩
  · change (S.card : ℝ) = D t
    rw [← card_image_of_injective S Subtype.val_injective, hs, H.card_incidenceFinset_eq_degree]
    have hd := degAt_eq_ex X t a
    unfold degAt at hd
    rw [natCard_neighborSet_eq_degree, ha.1] at hd
    exact hd
  · intro x hx y hy hne
    exact lineGraph_adj_iff_exists.mpr ⟨hne,a,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩

private lemma inner_step (X : Σ V : Type, SimpleGraph V) [Finite X.1] (L : ℝ) (j : ℕ)
    (d : ℝ) (f : (iterStep X j).1 → ℝ) (hf : ∀ u, f u = 0 ∨ f u = 1)
    (hg : ∀ u, f u = 1 → L ≤ exAt X j u)
    (hr : ∀ u, f u = 1 → ∑ v ∈ (iterStep X j).2.neighborFinset u, f v = d) :
    ∃ g : (iterStep X (j+1)).1 → ℝ, (∀ u, g u = 0 ∨ g u = 1) ∧
      (∀ u, g u = 1 → L ≤ exAt X (j+1) u) ∧
      (∀ u, g u = 1 → ∑ v ∈ (iterStep X (j+1)).2.neighborFinset u, g v = 2*d-2) ∧
      2 * ∑ u, g u = d * ∑ u, f u := by
  let g : (iterStep X j).2.edgeSet → ℝ := fun e =>
    Sym2.lift ⟨fun u v => f u * f v, fun _ _ => mul_comm _ _⟩ e.1
  have hmul {u v : (iterStep X j).1} (h : (iterStep X j).2.Adj u v) :
      g ⟨s(u,v),h⟩ = f u * f v := rfl
  have ends {u v : (iterStep X j).1} (h : (iterStep X j).2.Adj u v)
      (he : g ⟨s(u,v),h⟩ = 1) : f u = 1 ∧ f v = 1 := by
    rw [hmul h] at he
    rcases hf u with h0 | h1
    · simp [h0] at he
    · exact ⟨h1,by simpa [h1] using he⟩
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨u,v⟩,h⟩
    change f u * f v = 0 ∨ f u * f v = 1
    rcases hf u with h0 | h1
    · exact Or.inl (by rw [h0,zero_mul])
    · rw [h1,one_mul]
      exact hf v
  · rintro ⟨⟨u,v⟩,h⟩ he
    change (iterStep X j).2.Adj u v at h
    obtain ⟨hu,hv⟩ := ends h he
    change L ≤ exAt X (j+1) ⟨s(u,v),h⟩
    rw [exAt_succ X j h]
    linarith only [hg u hu,hg v hv]
  · have side {u v : (iterStep X j).1} (h : (iterStep X j).2.Adj u v)
        (hu : f u = 1) (hv : f v = 1) :
        (∑ w ∈ ((iterStep X j).2.neighborFinset u).erase v,
          if hw : (iterStep X j).2.Adj u w then g ⟨s(u,w),hw⟩ else 0) = d-1 := by
      have hcongr : (∑ w ∈ ((iterStep X j).2.neighborFinset u).erase v,
          if hw : (iterStep X j).2.Adj u w then g ⟨s(u,w),hw⟩ else 0) =
          ∑ w ∈ ((iterStep X j).2.neighborFinset u).erase v, f w := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have huw := ((iterStep X j).2.mem_neighborFinset u w).mp (mem_of_mem_erase hw)
        rw [dif_pos huw, hmul huw, hu, one_mul]
      rw [hcongr, eq_sub_iff_add_eq, ← hr u hu]
      have hmem := ((iterStep X j).2.mem_neighborFinset u v).mpr h
      simpa only [hv] using Finset.sum_erase_add _ f hmem
    rintro ⟨⟨u,v⟩,h⟩ he
    change (iterStep X j).2.Adj u v at h
    obtain ⟨hu,hv⟩ := ends h he
    have hs : (∑ t ∈ (iterStep X (j+1)).2.neighborFinset ⟨s(u,v),h⟩, g t) =
        ∑ t ∈ (iterStep X j).2.lineGraph.neighborFinset ⟨s(u,v),h⟩, g t := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      exact toFinset_eq_of_fintype _ _ _
    refine hs.trans ((lineGraph_neighborFinset_sum (iterStep X j).2 h g).trans ?_)
    rw [side h hu hv, side h.symm hv hu]
    ring
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine (@edgeSum_real (iterStep X j).1 (iterStep_fintype X j) (iterStep X j).2
      (iterStep_fintype X (j+1)) (fun e => 2 * g e)
      (fun u v => f u * f v) ?_).trans ?_
    · intro u v h
      rw [hmul h]
      ring
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum]
      rcases hf u with hu | hu
      · rw [hu, zero_mul, mul_zero]
      · rw [hr u hu,mul_comm]

private lemma inner_size (t i : ℕ) (m n : ℝ)
    (ih : (2 * (12 * (2:ℝ)^t) - 2 * i) * P (t+1+i) ≤
      (12 * (2:ℝ)^t) * (2^i * P t) * m)
    (hn : 2 * n = (2 + (12 * (2:ℝ)^t - 1) * 2^i) * m) :
    (2 * (12 * (2:ℝ)^t) - 2 * ((i+1 : ℕ) : ℝ)) * P (t+1+(i+1)) ≤
      (12 * (2:ℝ)^t) * (2^(i+1) * P t) * n := by
  let a : ℝ := 12 * (2:ℝ)^t
  let d : ℝ := 2 + (a-1)*2^i
  have ha : 1 ≤ a := by
    unfold a
    linarith only [show (1:ℝ) ≤ 2^t from one_le_pow₀ (by norm_num)]
  have hd : 0 ≤ d := by
    unfold d
    exact add_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr ha) (by positivity))
  have hD : D (t+1+i) = 2 + 2*a*2^i := by
    unfold D a
    rw [pow_add,pow_succ]
    ring
  have hstep : (2*a - 2*((i:ℝ)+1)) * D (t+1+i) ≤
      (2*a - 2*i) * (2*d) := by
    rw [hD]
    unfold d
    have hi : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
    nlinarith only [ha,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr hi)]
  calc
    _ = (2*a - 2*((i:ℝ)+1)) * D (t+1+i) * (P (t+1+i)/2) := by
      rw [← Nat.add_assoc (t+1) i 1, P, Nat.cast_add, Nat.cast_one]
      unfold a
      ring
    _ ≤ (2*a - 2*i) * (2*d) * (P (t+1+i)/2) :=
      mul_le_mul_of_nonneg_right hstep (half_pos (Ppos _)).le
    _ = (2*a - 2*i) * P (t+1+i) * d := by ring
    _ ≤ a * (2^i * P t) * m * d := mul_le_mul_of_nonneg_right ih hd
    _ = a * (2^i * P t) * (2*n) := by
      change 2*n = d*m at hn
      rw [hn]
      ring
    _ = _ := by rw [pow_succ]; unfold a; ring

private lemma inner (X : Σ V : Type, SimpleGraph V) [Finite X.1] (L : ℝ)
    (t l : ℕ) (hl : l ≤ t) (S : Finset (iterStep X (t+1)).1)
    (hs : (S.card : ℝ) = D t) (hg : ∀ x ∈ S, L ≤ exAt X (t+1) x)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (iterStep X (t+1)).2.Adj x y) :
    1 ≤ (2:ℝ)^l * P t * (countAt L X (t+1+l) / P (t+1+l)) := by
  let a : ℝ := 12 * (2:ℝ)^t
  have hall (i : ℕ) :
      ∃ f : (iterStep X (t+1+i)).1 → ℝ, (∀ u, f u = 0 ∨ f u = 1) ∧
        (∀ u, f u = 1 → L ≤ exAt X (t+1+i) u) ∧
        (∀ u, f u = 1 →
          ∑ v ∈ (iterStep X (t+1+i)).2.neighborFinset u, f v = 2 + (a-1)*2^i) ∧
        (2*a - 2*i) * P (t+1+i) ≤ a * (2^i * P t) * ∑ u, f u := by
    induction i with
    | zero =>
      simp only [Nat.add_zero, Nat.cast_zero, pow_zero]
      refine ⟨fun u => if u ∈ S then 1 else 0, ?_, ?_, ?_, ?_⟩
      · intro u
        by_cases h : u ∈ S <;> simp [h]
      · intro u hu
        exact hg u (by simpa using hu)
      · intro u hu
        have hm : u ∈ S := by simpa using hu
        have he : ((iterStep X (t+1)).2.neighborFinset u).filter (fun v => v ∈ S) =
            S.erase u := by
          ext v
          rw [mem_filter,mem_erase,SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => ⟨h.1.ne',h.2⟩, fun h => ⟨hc u hm v h.2 h.1.symm,h.2⟩⟩
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,he,card_erase_of_mem hm,
          Nat.cast_sub (card_pos.mpr ⟨u,hm⟩),Nat.cast_one,hs]
        unfold D a
        ring
      · have he : (univ.filter (fun v => v ∈ S)) = S := by ext; simp
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,he,hs,P]
        exact le_of_eq (by ring)
    | succ i ih =>
      obtain ⟨f,hf,hg',hr,hm⟩ := ih
      obtain ⟨g,hg0,hg1,hg2,hn⟩ :=
        inner_step X L (t+1+i) (2+(a-1)*2^i) f hf hg' hr
      refine ⟨g,hg0,hg1,?_,inner_size t i _ _ hm hn⟩
      intro u hu
      refine (hg2 u hu).trans ?_
      rw [pow_succ]
      ring
  obtain ⟨f,hf,hg',_,hm⟩ := hall l
  have upper : (∑ u, f u) ≤ countAt L X (t+1+l) := by
    refine Finset.sum_le_sum fun u _ => ?_
    unfold peak
    rcases hf u with hu | hu
    · rw [hu]
      split <;> norm_num
    · rw [if_pos (hg' u hu),hu]
  have hp : ∀ n : ℕ, (n:ℝ)+1 ≤ 2^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith only [ih,Nat.cast_nonneg (α := ℝ) n]
  have ha : a ≤ 2*a - 2*l := by
    unfold a
    linarith only [hp t,show (l:ℝ) ≤ t by exact_mod_cast hl, Nat.cast_nonneg (α := ℝ) t]
  have ha0 : 0 < a := by unfold a; positivity
  have hP := Ppos t
  rw [← mul_div_assoc, le_div_iff₀ (Ppos _),one_mul]
  apply le_of_mul_le_mul_left _ ha0
  calc
    _ ≤ (2*a - 2*l) * P (t+1+l) := mul_le_mul_of_nonneg_right ha (Ppos _).le
    _ ≤ a * (2^l * P t) * ∑ u, f u := hm
    _ ≤ a * (2^l * P t) * countAt L X (t+1+l) :=
      mul_le_mul_of_nonneg_left upper (by positivity)
    _ = _ := by ring

private lemma survival (C : ℝ) (t l d : ℕ) (hc : 0 ≤ C) (ht : 12 ≤ t) (hC : 4*C ≤ t)
    (hl : (t:ℝ) ≤ 2^l) (hd : (d:ℝ) ≤ 24*t*2^t) :
    Real.exp (-((t:ℝ) + 2*C + 2)) ≤ (1 - (1/(2:ℝ)^(t+1) + 2*(C/2^(t+1+l)))/12)^d := by
  let x := (1/(2:ℝ)^(t+1) + 2*(C/2^(t+1+l)))/12
  have hx : 0 ≤ x := by unfold x; positivity
  have ht' : (12 : ℝ) ≤ t := by exact_mod_cast ht
  have ht2 : (t : ℝ) ≤ 2^t := by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
  have heq : 24 * 2^t * x = 1 + 2*C/2^l := by
    unfold x
    rw [pow_add (2 : ℝ) (t+1) l, pow_succ]
    field_simp
    ring
  have hsmall : 12 * (t:ℝ) * x ≤ 1 := by
    have hr : 2*C/2^l ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hl, hC, hc])
    have h := mul_le_mul_of_nonneg_right ht2 hx
    linarith only [heq, hr, h]
  have hhalf : x ≤ 1/2 := by
    linarith only [hsmall, mul_le_mul_of_nonneg_right ht' hx]
  have hdx : (d:ℝ)*x ≤ t + 2*C := by
    calc
      _ ≤ (24*(t:ℝ)*2^t)*x := mul_le_mul_of_nonneg_right hd hx
      _ = (t:ℝ) * (24*2^t*x) := by ring
      _ = (t:ℝ) + t * (2*C/2^l) := by rw [heq, mul_add, mul_one]
      _ ≤ _ := by
        apply add_le_add_right
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have htotal : (d:ℝ)*(x+2*x^2) ≤ t+2*C+2 := by
    have hdx' : (d:ℝ)*x ≤ 2*t := by linarith only [hdx, hC, hc]
    linarith only [hdx, hsmall, mul_le_mul_of_nonneg_right hdx' hx]
  have block : Real.exp (-(x+2*x^2)) ≤ 1-x := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    calc
      (1:ℝ) ≤ (1-x)*(x+2*x^2+1) := by
        linarith only [mul_nonneg (sub_nonneg.mpr hhalf) (sq_nonneg x)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith only [hhalf])
  calc
    _ ≤ Real.exp ((d:ℝ) * (-(x+2*x^2))) :=
      Real.exp_le_exp.mpr (by linarith only [htotal])
    _ = Real.exp (-(x+2*x^2))^d := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le block d

private lemma scale (t : ℕ) (ht : 1 ≤ t) :
    ∃ l : ℕ, l ≤ t ∧ t ≤ 2^l ∧ 2^l ≤ 2*t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 0
    · subst t; exact ⟨0,by decide,by decide,by decide⟩
    obtain ⟨l,hl,h₁,h₂⟩ := ih (by omega)
    by_cases k : t+1 ≤ 2^l
    · exact ⟨l,by omega,k,by omega⟩
    · exact ⟨l+1,by omega,by rw [pow_succ]; omega,by rw [pow_succ]; omega⟩

private lemma product_formula (k : ℕ) :
    P k = ∏ i ∈ Finset.range k, (1 + 6 * (2:ℝ)^i) := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [P, prod_range_succ, ih]
    unfold D
    ring

private lemma finish_scale (t l : ℕ) (C R Z : ℝ) (hR : 0 < R) (hZ : 0 ≤ Z)
    (hl : (2:ℝ)^l ≤ 2*t) (seed : 1 ≤ (2:ℝ)^l * R * Z)
    (W : ℝ) (hw : Real.exp (-((t:ℝ) + 2*C + 2)) * Z ≤ W) :
    Real.exp (-(2*C+2)) / 2 ≤ (t:ℝ) * Real.exp t * W * R := by
  have z : 1 ≤ (2*(t:ℝ))*R*Z :=
    seed.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hR.le) hZ)
  calc
    _ ≤ Real.exp (-(2*C+2)) / 2 * (2*t*R*Z) := le_mul_of_one_le_right (by positivity) z
    _ = (t:ℝ) * Real.exp t * (Real.exp (-((t:ℝ) + 2*C + 2)) * Z) * R := by
      rw [show -(2*C+2) = (t:ℝ) + (-((t:ℝ) + 2*C + 2)) by ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) hR.le

private theorem lower : OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro V _ G _ cap tri full
  let X : Σ W : Type, SimpleGraph W := ⟨V,G⟩
  let C := (Fintype.card V : ℝ)^2 / 2
  have c0 : 0 ≤ C := by unfold C; positivity
  obtain ⟨T,hT⟩ := exists_nat_gt (4*C)
  refine ⟨Real.exp (-(2*C+2)) / 2, by positivity, T+12, ?_⟩
  intro t ht
  let N := 24*t*2^t
  have ht' : 1 ≤ t := by omega
  have ct : 4*C ≤ (t:ℝ) := hT.le.trans (Nat.cast_le.mpr (by omega))
  obtain ⟨l,hl,tl,lt2⟩ := scale t ht'
  let s := t+1+l
  let L := 12 - 1 / (2:ℝ)^(t+1)
  have hL : 2 ≤ L := by
    have h : (1:ℝ)/2^(t+1) ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) |>.trans (by norm_num)
    unfold L
    linarith
  have ls : l ≤ s := by unfold s; omega
  have hC : C / 2^s ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^s)).2
    have a : (t:ℝ) ≤ 2^s := by
      exact_mod_cast tl.trans (Nat.pow_le_pow_right (by decide : 0 < 2) ls)
    linarith
  have sN : s ≤ N := by
    have b : 24*t ≤ 24*t*2^t := Nat.le_mul_of_pos_right _ (by positivity)
    unfold s N
    omega
  obtain ⟨S,hs,hg,ha⟩ := star G cap tri full t
  have seed : 1 ≤ (2:ℝ)^l * P t * (countAt L X s / P s) :=
    inner X L t l hl S hs hg ha
  have cp : 0 < countAt L X s := by
    by_contra! h
    have b := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (2:ℝ)^l * P t from
      mul_nonneg (by positivity) (Ppos _).le) (div_nonpos_of_nonpos_of_nonneg h (Ppos s).le)
    linarith
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le sN
  have dn : d ≤ 24*t*2^t := by change d ≤ N; omega
  have factor := survival C t l d c0 (by omega) ct (by exact_mod_cast tl) (by exact_mod_cast dn)
  have mass := from_threshold G s d L C hL (sub_le_self _ (by positivity)) rfl hC cp
  rw [show 12-L = 1/(2:ℝ)^(t+1) by unfold L; ring, ← hd] at mass
  have hw : Real.exp (-((t:ℝ) + 2*C + 2)) * (countAt L X s / P s) ≤ numAt X N / P N :=
    le_trans (mul_le_mul_of_nonneg_right factor (div_nonneg cp.le (Ppos s).le)) mass
  have z := finish_scale t l C (P t) (countAt L X s / P s) (Ppos _) (div_nonneg cp.le (Ppos s).le)
    (by exact_mod_cast lt2) seed (numAt X N / P N) hw
  have orders : (lineSeq ⟨V,G⟩ N : ℝ) = numAt X N := by
    unfold numAt
    rw [iterStep_eq_iterate]
    rfl
  change Real.exp (-(2*C+2)) / 2 ≤ (t:ℝ) * Real.exp t * (lineSeq ⟨V,G⟩ N : ℝ) *
    (∏ i ∈ range t, (1 + 6 * (2:ℝ)^i)) / (∏ i ∈ range N, (1 + 6 * (2:ℝ)^i))
  rw [orders,← product_formula,← product_formula]
  convert z using 1
  ring

end GrahamTriangle

theorem OMA.solution : OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H2_R1.H1 :=
  GrahamTriangle.lower
