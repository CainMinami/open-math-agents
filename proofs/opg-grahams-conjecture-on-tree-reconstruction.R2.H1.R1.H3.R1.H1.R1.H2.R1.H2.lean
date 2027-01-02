import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fce6561183ff60ea254562c824845882d0042e20/proofs/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d8d8c562b1efac50d419b18b1fd8b24ad867ebfb/proofs/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H1.lean
-- Credit: @JasonZhu314
-- Credit: Xavier Butler for the weighted mass and Laplacian argument adapted below.
-- Credit: @sashaMSU for the zero-mass argument and simplified propagation.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16969bd9d0c49b59f8c00bb5aad3d7e064903f23/proofs/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H2.lean
-- Source: Xavier Butler, original proof in this file, blob 12cf3b7c1339cb920262b6d1bbed86a6c7d5f7d5.

/-
The source credits above are for the common line-graph identities.
This proof uses a single observation time for the upper estimate.

Write q for the difference from the degree bound D. Gaps add along
edges. At j = t+1+r, with (51/25)^r ≤ t < (51/25)^(r+1), convexity
bounds the normalized order at N by the exponential sum of weights
exp(-(t-1) q / 2^r) divided by P j.

Small gaps have an ancestor of gap zero at t+1. Those below 2^(r-1)
even have one at t+2. The principal contribution near gap 2^r comes
from the r-fold iterate of the subgraph of gap-one vertices at t+1.
Its normalized size shrinks by a factor at most 12/25 per iteration,
using the deficit at each of the three maxima. The strict inequality
(51/25)(12/25) < 1 makes this beat the factor t in the target.

For larger gaps we use a second weight exp(-b max(0,q/2^i-1)) at
level t+1+i, where b = 4t/5. Charging to the smaller endpoint costs
at most 2 per iteration in normalized mass. The exponential sum at
level t is bounded independently of t. Even one unit above gap 2^r
now supplies a further factor exp(-t/(10·2^r)), absorbing these costs.
-/

namespace GrahamDeficit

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

private noncomputable def D (j : ℕ) : ℝ := 2 + 2 ^ j * 12

private noncomputable def P : ℕ → ℝ
  | 0 => 1
  | j + 1 => P j * (D j / 2)

private lemma Dpos (j : ℕ) : 0 < D j := by unfold D; positivity

private lemma Ppos (j : ℕ) : 0 < P j := by
  induction j with
  | zero => simp [P]
  | succ j ih => rw [P]; exact mul_pos ih (half_pos (Dpos _))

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

private noncomputable def q (X : Σ V : Type, SimpleGraph V) (j : ℕ)
    (u : (iterStep X j).1) : ℝ := D j - degAt X j u

private lemma q_step (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ)
    {u v : (iterStep X j).1} (a : (iterStep X j).2.Adj u v) :
    q X (j+1) ⟨s(u,v),a⟩ = q X j u + q X j v := by
  unfold q degAt
  change D (j+1) - (Nat.card ((iterStep X j).2.lineGraph.neighborSet ⟨s(u,v),a⟩) : ℝ) = _
  rw [natCard_neighborSet_eq_degree,natCard_neighborSet_eq_degree,natCard_neighborSet_eq_degree,
    lineGraph_degree_real (iterStep X j).2 a]
  unfold D
  rw [pow_succ]
  ring

private noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

private structure Profile (X : Σ V : Type, SimpleGraph V) [Finite X.1] : Prop where
  nonneg : ∀ j u, 0 ≤ q X j u
  integral : ∀ j u, ∃ n : ℕ, q X j u = (n:ℝ)
  zeros : ∀ j, (∑ u, ind (q X j u = 0)) = 3
  ones : ∀ t, (∑ u, ind (q X (t+1) u = 1)) ≤ 3 * D t
  internal : ∀ t u, q X (t+1) u = 1 →
    (∑ v ∈ (iterStep X (t+1)).2.neighborFinset u, ind (q X (t+1) v = 1)) ≤ 11 * (2:ℝ)^t + 3

private lemma edge_bound (X : Σ V : Type, SimpleGraph V) [Finite X.1] (hX : Profile X)
    (j : ℕ) (g : (iterStep X (j+1)).1 → ℝ) (f : (iterStep X j).1 → ℝ)
    (hf : ∀ u, 0 ≤ f u) (h : ∀ u v (a : (iterStep X j).2.Adj u v), g ⟨s(u,v),a⟩ ≤ f u + f v) :
    (∑ e, g e) ≤ D j * ∑ u, f u := by
  refine (@edgeSum_le_real _ (iterStep_fintype X j) (iterStep X j).2 (iterStep_fintype X (j+1)) g f h).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_ (hf u)
  have hq := hX.nonneg j u
  unfold q degAt at hq
  rw [natCard_neighborSet_eq_degree] at hq
  linarith

private lemma exp_bound : Real.exp 1 ≤ 3 ∧ Real.exp (1/2) ≤ 7/4 ∧ 21/10 ≤ Real.exp (4/5) := by
  have h : Real.exp (1/8) ≤ 8/7 := by
    have a := Real.add_one_le_exp (-(1/8))
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at a
    linarith
  have lo : (11:ℝ)/10 ≤ Real.exp (1/10) := by linarith [Real.add_one_le_exp (1/10)]
  refine ⟨?_,?_,?_⟩
  · calc
      Real.exp 1 = Real.exp (1/8)^8 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ ((8:ℝ)/7)^8 := pow_le_pow_left₀ (Real.exp_pos _).le h _
      _ ≤ 3 := by norm_num
  · calc
      Real.exp (1/2) = Real.exp (1/8)^4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ ((8:ℝ)/7)^4 := pow_le_pow_left₀ (Real.exp_pos _).le h _
      _ ≤ 7/4 := by norm_num
  · calc
      (21:ℝ)/10 ≤ ((11:ℝ)/10)^8 := by norm_num
      _ ≤ Real.exp (1/10)^8 := pow_le_pow_left₀ (by norm_num) lo _
      _ = Real.exp (4/5) := by rw [← Real.exp_nat_mul]; norm_num

private lemma exp_mid (x y : ℝ) :
    Real.exp ((x+y)/2) ≤ Real.exp x / 2 + Real.exp y / 2 := by
  have h := sq_nonneg (Real.exp (x/2) - Real.exp (y/2))
  rw [sub_sq, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add] at h
  norm_num at h
  rw [show 2*(x/2) = x by ring, show 2*(y/2) = y by ring] at h
  rw [add_div]
  linarith

private noncomputable def W (X : Σ V : Type, SimpleGraph V) [Finite X.1] (k : ℕ) (b : ℝ) :=
  ∑ u, Real.exp (-(b * q X k u))

private lemma step_weight (X : Σ V : Type, SimpleGraph V) [Finite X.1] (hX : Profile X)
    (k : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    W X (k+1) (b / D (k+1)) / P (k+1) ≤ W X k ((b+1) / D k) / P k := by
  let f := fun u => Real.exp (-(b / D k * q X k u)) / 2
  let g := fun w => Real.exp (-(b / D (k+1) * q X (k+1) w))
  have one : ∀ u v (a : (iterStep X k).2.Adj u v), g ⟨s(u,v),a⟩ ≤ f u + f v := by
    intro u v a
    unfold f g
    rw [q_step X k a]
    refine le_trans (Real.exp_le_exp.mpr ?_) (exp_mid _ _)
    have h : b / (2*D k) ≤ b / D (k+1) := by
      apply div_le_div_of_nonneg_left hb (Dpos _)
      unfold D
      rw [pow_succ]
      linarith
    have a' := mul_le_mul_of_nonneg_right h (add_nonneg (hX.nonneg k u) (hX.nonneg k v))
    rw [mul_comm 2, ← div_div] at a'
    linarith only [a']
  have aux : W X (k+1) (b/D (k+1)) ≤ D k / 2 * W X k ((b+1)/D k) := by
    refine (@edgeSum_le_real _ (iterStep_fintype X k) (iterStep X k).2 (iterStep_fintype X (k+1)) g f one).trans ?_
    unfold W
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    have d := Dpos k
    have bound := Real.add_one_le_exp (-(q X k u / D k))
    have B : ((iterStep X k).2.degree u : ℝ) ≤ D k * Real.exp (-(q X k u / D k)) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left bound d.le)
      rw [mul_add, mul_neg, mul_div_cancel₀ _ d.ne']
      unfold q degAt
      rw [natCard_neighborSet_eq_degree]
      linarith
    unfold f
    refine le_trans (mul_le_mul_of_nonneg_right B (by positivity)) ?_
    rw [show -((b+1)/D k * q X k u) = -(q X k u / D k) + -(b / D k * q X k u) by ring,
      Real.exp_add]
    exact le_of_eq (by ring)
  rw [P, div_le_div_iff₀ (mul_pos (Ppos _) (half_pos (Dpos _))) (Ppos _)]
  linarith only [mul_le_mul_of_nonneg_right aux (Ppos k).le]

private lemma compare_at (X : Σ V : Type, SimpleGraph V) [Finite X.1] (hX : Profile X)
    (k d : ℕ) :
    (Nat.card (iterStep X (k+d)).1 : ℝ) / P (k+d) ≤ W X k (d / D k) / P k := by
  induction d generalizing k with
  | zero =>
    simp [W, Nat.card_eq_fintype_card]
  | succ d ih =>
    rw [show k+d.succ = k+1+d by omega,Nat.cast_succ]
    exact (ih (k+1)).trans (step_weight X hX k d (Nat.cast_nonneg _))

private lemma early (X : Σ V : Type, SimpleGraph V) [Finite X.1] (hX : Profile X)
    (t : ℕ) (hb : D t * Real.exp (-(4*(t:ℝ)/5)) ≤ 1/2) :
    W X t (4*(t:ℝ)/5) ≤ (Nat.card X.1 : ℝ)+6 := by
  let b := 4*(t:ℝ)/5
  have b0 : 0 ≤ b := by unfold b; positivity
  suffices ∀ k : ℕ, k ≤ t → W X k b ≤ (Nat.card X.1 : ℝ)+6 from this t le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    calc
      _ ≤ ∑ _u : (iterStep X 0).1, (1:ℝ) := by
        apply sum_le_sum
        intro u _
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg b0 (hX.nonneg 0 u)))
      _ = (Nat.card X.1 : ℝ) := by
        change _ = (Nat.card (iterStep X 0).1 : ℝ)
        simp [Nat.card_eq_fintype_card]
      _ ≤ _ := by linarith
  | succ k ih =>
    intro h
    let g := fun u => Real.exp (-(b*q X (k+1) u)) - ind (q X (k+1) u = 0)
    let f := fun u => Real.exp (-b) * Real.exp (-(b*q X k u))
    have step : (∑ e, g e) ≤ D k * ∑ u, f u := by
      refine edge_bound X hX k g f (fun u => by unfold f; positivity) ?_
      intro u v a
      unfold g f ind
      rw [q_step X k a]
      obtain ⟨m,hm⟩ := hX.integral k u
      obtain ⟨n,hn⟩ := hX.integral k v
      rw [hm,hn]
      split
      · rename_i eq
        rw [eq]
        simp only [mul_zero,neg_zero,Real.exp_zero,sub_self]
        positivity
      · rename_i ne
        rw [sub_zero,← Real.exp_add,← Real.exp_add]
        by_cases one : (1:ℝ) ≤ n
        · apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
          exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left one b0])
        · have h0 : n = 0 := by
            have : ¬ 1 ≤ n := fun w => one (by exact_mod_cast w)
            omega
          have h1 : (1:ℝ) ≤ m := by
            have nz : m ≠ 0 := by intro e; simp [h0,e] at ne
            exact_mod_cast (show 1 ≤ m by omega)
          apply le_add_of_nonneg_of_le (Real.exp_pos _).le
          exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h1 b0])
    change (∑ u, (Real.exp (-(b*q X (k+1) u)) - ind (q X (k+1) u = 0))) ≤
      D k * ∑ u, Real.exp (-b) * Real.exp (-(b*q X k u)) at step
    rw [sum_sub_distrib,hX.zeros,← mul_sum,← mul_assoc] at step
    have bound : D k * Real.exp (-b) ≤ 1/2 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hb
      unfold D
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : k ≤ t)) (by norm_num))
    have hh := mul_le_mul bound (ih (by omega)) (show 0 ≤ W X k b by
      exact sum_nonneg fun u _ => (Real.exp_pos _).le) (by norm_num)
    unfold W at hh ⊢
    linarith only [step,hh,Nat.cast_nonneg (α := ℝ) (Nat.card X.1)]

private noncomputable def tail (X : Σ V : Type, SimpleGraph V) (t i : ℕ)
    (u : (iterStep X (t+1+i)).1) : ℝ :=
  Real.exp (-(4*(t:ℝ)/5 * max 0 (q X (t+1+i) u / 2^i - 1)))

private lemma tail_bound (X : Σ V : Type, SimpleGraph V) [Finite X.1] (hX : Profile X)
    (t r : ℕ) (hb : D t * Real.exp (-(4*(t:ℝ)/5)) ≤ 1/2) :
    (∑ u, tail X t r u) / P (t+1+r) ≤ (2*((Nat.card X.1 : ℝ)+6))*2^r / P t := by
  let b : ℝ := 4*(t:ℝ)/5
  have b0 : 0 ≤ b := by unfold b; positivity
  induction r with
  | zero =>
    have step : (∑ e, tail X t 0 e) ≤ D t * W X t b := by
      refine edge_bound X hX t (tail X t 0) (fun u => Real.exp (-(b * q X t u)))
        (fun _ => (Real.exp_pos _).le) ?_
      intro u v a
      unfold tail
      change Real.exp (-(b * max 0 (q X (t+1) ⟨s(u,v),a⟩ / 2^0 - 1))) ≤ _
      rw [q_step X t a, pow_zero, div_one]
      obtain ⟨n,hn⟩ := hX.integral t v
      by_cases k : n = 0
      · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
        apply Real.exp_le_exp.mpr
        apply neg_le_neg
        exact mul_le_mul_of_nonneg_left (by simp [hn,k]) b0
      · apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
        apply Real.exp_le_exp.mpr
        apply neg_le_neg
        have p : (1:ℝ) ≤ q X t v := by rw [hn]; exact_mod_cast (show 1 ≤ n by omega)
        exact mul_le_mul_of_nonneg_left (le_max_of_le_right (by linarith)) b0
    rw [pow_zero,show P (t+1+0) = P t * (D t/2) by rw [Nat.add_zero,P], div_le_div_iff₀ (mul_pos (Ppos _) (half_pos (Dpos _))) (Ppos _)]
    have bound := step.trans (mul_le_mul_of_nonneg_left (early X hX t hb) (Dpos _).le)
    linarith only [mul_le_mul_of_nonneg_right bound (Ppos t).le]
  | succ i ih =>
    let k := t+1+i
    have step : (∑ e, tail X t (i+1) e) ≤ D k * ∑ u, tail X t i u := by
      refine edge_bound X hX k (tail X t (i+1)) (tail X t i)
        (fun _ => (Real.exp_pos _).le) ?_
      intro u v a
      unfold tail
      change Real.exp (-(b * max 0 (q X (k+1) ⟨s(u,v),a⟩ / 2^(i+1) - 1))) ≤ _
      rw [q_step X k a, pow_succ, ← div_div,add_div]
      rcases le_total (q X k u / 2^i) (q X k v / 2^i) with h|h
      · apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
          (max_le_max le_rfl (by change q X k u / 2^i - 1 ≤ _; linarith)) b0))
      · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
          (max_le_max le_rfl (by change q X k v / 2^i - 1 ≤ _; linarith)) b0))
    have pi := Ppos k
    calc
      _ ≤ (D k * ∑ u, tail X t i u) / P (k+1) :=
        div_le_div_of_nonneg_right step (Ppos _).le
      _ = 2 * ((∑ u, tail X t i u) / P k) := by
        rw [P]
        have := Dpos k
        field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 2)).trans
        (le_of_eq (by rw [pow_succ]; ring))

private lemma four_bounds (t r : ℕ) (ht : 10 ≤ t) (q₀ : ℝ)
    (hq : 0 ≤ q₀) (hi : ∃ n : ℕ, q₀ = (n:ℝ)) :
    Real.exp (-(((t:ℝ)-1)/2^r * q₀)) ≤
      ind (q₀ < (2:ℝ)^r/2) +
      Real.exp (-((t:ℝ)-1)/2) * ind (q₀ < 2^r) +
      Real.exp (1-(t:ℝ)) * ind (q₀ ≤ 2^r) +
      Real.exp (1-(t:ℝ) - t/(10*2^r)) *
        Real.exp (-(4*(t:ℝ)/5 * max 0 (q₀ / 2^r - 1))) := by
  have a : (10:ℝ) ≤ t := by exact_mod_cast ht
  have b : 0 ≤ (t:ℝ)-1 := by linarith
  have p : (0:ℝ) < 2^r := by positivity
  have d : 0 ≤ ((t:ℝ)-1)/2^r := div_nonneg b p.le
  by_cases h : q₀ ≤ 2^r
  · apply le_add_of_le_of_nonneg _ (by positivity)
    unfold ind
    rw [if_pos h]
    by_cases l : q₀ < 2^r/2
    · rw [if_pos l, if_pos (by linarith : q₀ < 2^r)]
      have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg d hq))
      linarith only [this, Real.exp_pos (-((t:ℝ)-1)/2), Real.exp_pos (1-(t:ℝ))]
    rw [if_neg l, zero_add]
    by_cases m : q₀ < 2^r
    · rw [if_pos m, mul_one]
      apply le_add_of_le_of_nonneg _ (by positivity)
      apply Real.exp_le_exp.mpr
      have z := mul_le_mul_of_nonneg_left (le_of_not_gt l) d
      rw [← mul_div_assoc, div_mul_cancel₀ _ p.ne'] at z
      linarith
    · have e := le_antisymm h (le_of_not_gt m)
      rw [if_neg m, mul_zero, zero_add, mul_one, e, div_mul_cancel₀ _ p.ne']
      exact le_of_eq (by congr 1; ring)
  · apply le_add_of_nonneg_of_le
    · unfold ind
      split_ifs <;> positivity
    rw [← Real.exp_add, max_eq_right (sub_nonneg.mpr ((one_le_div p).mpr (le_of_not_ge h)))]
    apply Real.exp_le_exp.mpr
    have extra : (2:ℝ)^r + 1 ≤ q₀ := by
      obtain ⟨n,rfl⟩ := hi
      have z : (2:ℕ)^r < n := by exact_mod_cast lt_of_not_ge h
      exact_mod_cast (show (2:ℕ)^r + 1 ≤ n from z)
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr extra), extra, a]

private lemma depth (t r : ℕ) (ht : 10 ≤ t) (hr : r ≤ t) :
    ∃ d : ℕ, 24*t*2^t = (t+1+r)+d ∧
      ((t:ℝ)-1)/2^r ≤ (d:ℝ)/D (t+1+r) := by
  have p := Nat.lt_two_pow_self (n := t)
  have h : t+1+r ≤ 24*t*2^t := by
    have := Nat.le_mul_of_pos_right (24*t) (show 0 < 2^t by positivity)
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  refine ⟨d,hd,?_⟩
  have he : 24*(t:ℝ)*2^t = ((t:ℝ)+1+r)+d := by exact_mod_cast hd
  have tr : (r:ℝ) ≤ t := by exact_mod_cast hr
  have tp : (t:ℝ) < 2^t := by exact_mod_cast p
  have hi : 1 ≤ (2:ℝ)^r := one_le_pow₀ (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (Dpos _)]
  unfold D
  rw [pow_add (2:ℝ) (t+1) r, pow_succ]
  linarith only [congrArg (· * (2:ℝ)^r) he,
    mul_le_mul_of_nonneg_right tr (by positivity : (0:ℝ) ≤ 2^r),
    mul_le_mul_of_nonneg_right tp.le (by positivity : (0:ℝ) ≤ 2^r),
    mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) t),
    hi,
    mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2^t by exact one_le_pow₀ (by norm_num))
      (by positivity : (0:ℝ) ≤ 2^r)]

private noncomputable def gapNbr (X : Σ V : Type, SimpleGraph V) [Finite X.1]
    (j : ℕ) (u : (iterStep X j).1) (r : ℝ) : ℝ :=
  ∑ v ∈ (iterStep X j).2.neighborFinset u, ind (q X j v = r)

private lemma gapNbr_step (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ)
    {u v : (iterStep X j).1} (h : (iterStep X j).2.Adj u v) (r : ℝ) :
    gapNbr X (j+1) ⟨s(u,v),h⟩ r + 2 * ind (q X j u + q X j v = r) =
      gapNbr X j u (r - q X j u) + gapNbr X j v (r - q X j v) := by
  let f (e : (iterStep X j).2.edgeSet) := ind (q X (j+1) e = r)
  have side {a b : (iterStep X j).1} (hab : (iterStep X j).2.Adj a b) :
      (∑ w ∈ ((iterStep X j).2.neighborFinset a).erase b,
        if hw : (iterStep X j).2.Adj a w then f ⟨s(a,w),hw⟩ else 0) +
        ind (q X j a + q X j b = r) = gapNbr X j a (r - q X j a) := by
    have hm := ((iterStep X j).2.mem_neighborFinset a b).mpr hab
    have eq (w : (iterStep X j).1) : ind (q X j a + q X j w = r) =
        ind (q X j w = r - q X j a) := by
      apply congrArg ind
      exact propext (by constructor <;> intro hh <;> linarith)
    unfold gapNbr
    rw [← Finset.sum_erase_add _ (fun w => ind (q X j w = r - q X j a)) hm, eq b]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    have haw := ((iterStep X j).2.mem_neighborFinset a w).mp (mem_of_mem_erase hw)
    rw [dif_pos haw]
    unfold f
    rw [q_step X j haw, eq w]
  have hs : gapNbr X (j+1) ⟨s(u,v),h⟩ r =
      ∑ t ∈ (iterStep X j).2.lineGraph.neighborFinset ⟨s(u,v),h⟩, f t := by
    unfold gapNbr
    refine Finset.sum_congr ?_ fun _ _ => rfl
    exact toFinset_eq_of_fintype _ _ _
  rw [hs, lineGraph_neighborFinset_sum (iterStep X j).2 h f, two_mul,
    add_add_add_comm, side h, add_comm (q X j u) (q X j v), side h.symm]

private lemma gapNbr_deficit (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ)
    {u w : (iterStep X j).1} (h : (iterStep X j).2.Adj u w) (hw : 2 ≤ q X j w) :
    gapNbr X j u 0 + gapNbr X j u 1 + 1 ≤ degAt X j u := by
  let S := (iterStep X j).2.neighborFinset u
  have hm : w ∈ S := ((iterStep X j).2.mem_neighborFinset u w).mpr h
  have hw' : (∑ v ∈ S, ind (v = w)) = 1 := by
    rw [Finset.sum_eq_single_of_mem w hm]
    · simp [ind]
    · exact fun v _ hv => if_neg hv
  have bound : (∑ v ∈ S, (ind (q X j v = 0) + ind (q X j v = 1) + ind (v = w))) ≤
      ∑ _v ∈ S, (1:ℝ) := by
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : v = w
    · subst v
      simp [ind, show q X j w ≠ 0 by linarith, show q X j w ≠ 1 by linarith]
    · by_cases hz : q X j v = 0
      · simp [ind,hv,hz]
      · by_cases ho : q X j v = 1 <;> simp [ind,hv,hz,ho]
  rw [sum_add_distrib, sum_add_distrib, hw', sum_const, nsmul_eq_mul, mul_one] at bound
  unfold degAt
  rw [natCard_neighborSet_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact bound

private lemma gap_triangle {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (p : W → ℝ) {a b c : W} (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c)
    (hz : ∀ u, p u = 0 ↔ u = a ∨ u = b ∨ u = c) :
    (∑ u, ind (p u = 0)) = 3 ∧
    ∀ u, p u = 0 → (∑ v ∈ H.neighborFinset u, ind (p v = 0)) = 2 := by
  let T := univ.filter fun u => p u = 0
  have mem (u : W) : u ∈ T ↔ p u = 0 := by simp [T]
  have ht : T = {a,b,c} := by
    ext u
    simp only [mem, hz, mem_insert, mem_singleton]
  have hc : T.card = 3 := by
    rw [ht, card_insert_of_notMem (by simp [hab.ne,hac.ne]), card_pair hbc.ne]
  have sum (S : Finset W) : (∑ u ∈ S, ind (p u = 0)) =
      ((S.filter fun u => p u = 0).card : ℝ) := by
    unfold ind
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  constructor
  · rw [sum]
    change (T.card : ℝ) = 3
    rw [hc]
    norm_num
  intro u hu
  have he : ((H.neighborFinset u).filter fun v => p v = 0) = T.erase u := by
    ext v
    rw [mem_filter,H.mem_neighborFinset,mem_erase,mem]
    refine ⟨fun hv => ⟨hv.1.ne.symm,hv.2⟩,?_⟩
    rintro ⟨hne,hv⟩
    refine ⟨?_,hv⟩
    rcases (hz u).mp hu with rfl|rfl|rfl <;> rcases (hz v).mp hv with rfl|rfl|rfl <;>
      first | exact (hne rfl).elim | exact hab | exact hac | exact hbc |
        exact hab.symm | exact hac.symm | exact hbc.symm
  rw [sum, he, card_erase_of_mem ((mem u).mpr hu), hc]
  norm_num

private lemma gap_total_step (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ) (r k : ℝ)
    (hk : ∀ u v, k * ind (q X j u + q X j v = r) =
      ind (q X j u = 0) * ind (q X j v = r) + ind (q X j v = 0) * ind (q X j u = r)) :
    k * (∑ e, ind (q X (j+1) e = r)) = ∑ u, ind (q X j u = 0) * gapNbr X j u r := by
  rw [Finset.mul_sum]
  refine (@edgeSum_real (iterStep X j).1 (iterStep_fintype X j) (iterStep X j).2
    (iterStep_fintype X (j+1)) (fun e => k * ind (q X (j+1) e = r))
    (fun u v => ind (q X j u = 0) * ind (q X j v = r)) ?_).trans ?_
  · intro u v h
    rw [q_step X j h, hk u v]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum]
    rfl

private lemma gap_one_iff {x y : ℝ} (hx : ∃ m : ℕ, x = m) (hy : ∃ n : ℕ, y = n) :
    x+y = 1 ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  norm_cast
  omega

private lemma profile {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cap : ∀ x, G.degree x ≤ 14)
    (tri : ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      ∀ x, G.degree x = 14 ↔ x = a ∨ x = b ∨ x = c)
    (deficit : ∀ x, G.degree x = 14 → ∃ y, G.Adj x y ∧ G.degree y + 2 ≤ 14) :
    Profile ⟨V,G⟩ := by
  let X : Σ W : Type, SimpleGraph W := ⟨V,G⟩
  have q0 (u : V) : q X 0 u = 14 - (G.degree u : ℝ) := by
    change D 0 - (Nat.card (G.neighborSet u) : ℝ) = _
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    norm_num [D]
  have z0 (u : V) : q X 0 u = 0 ↔ G.degree u = 14 := by
    rw [q0 u, sub_eq_zero, eq_comm]
    norm_cast
  have hn (j : ℕ) : ∀ u, ∃ n : ℕ, q X j u = (n:ℝ) := by
    induction j with
    | zero =>
      change ∀ u : V, ∃ n : ℕ, q X 0 u = (n:ℝ)
      intro u
      refine ⟨14 - G.degree u,?_⟩
      rw [q0 u, Nat.cast_sub (cap u)]
      norm_num
    | succ j ih =>
      rintro ⟨⟨u,v⟩,h⟩
      change (iterStep X j).2.Adj u v at h
      obtain ⟨a,ha⟩ := ih u
      obtain ⟨b,hb⟩ := ih v
      refine ⟨a+b,(q_step X j h).trans ?_⟩
      rw [ha,hb,Nat.cast_add]
  have hpos (j : ℕ) (u : (iterStep X j).1) : 0 ≤ q X j u := by
    obtain ⟨m,hm⟩ := hn j u
    rw [hm]
    positivity
  obtain ⟨a,b,c,hab,hac,hbc,hd⟩ := tri
  have base := gap_triangle (iterStep X 0).2 (q X 0) (a := a) (b := b) (c := c)
    hab hac hbc (fun u => (z0 u).trans (hd u))
  have localBounds (j : ℕ) : ∀ u, q X j u = 0 →
      gapNbr X j u 0 = 2 ∧ gapNbr X j u 1 ≤ 11 * (2:ℝ)^j := by
    induction j with
    | zero =>
      change ∀ u : V, q X 0 u = 0 → gapNbr X 0 u 0 = 2 ∧ gapNbr X 0 u 1 ≤ 11 * (2:ℝ)^0
      intro u hu
      have hz : gapNbr X 0 u 0 = 2 := base.2 u hu
      refine ⟨hz,?_⟩
      obtain ⟨w,hw,hdeg⟩ := deficit u ((z0 u).mp hu)
      have hw2 : 2 ≤ q X 0 w := by
        rw [q0 w]
        have h12 : (G.degree w : ℝ) ≤ 12 := by
          exact_mod_cast (show G.degree w ≤ 12 by omega)
        linarith
      have bound := gapNbr_deficit X 0 (u := u) (w := w) hw hw2
      have hd0 : degAt X 0 u = 14 := by
        unfold q D at hu
        norm_num at hu
        linarith
      rw [hz,hd0] at bound
      rw [pow_zero]
      linarith
    | succ j ih =>
      rintro ⟨⟨u,v⟩,h⟩ he
      change (iterStep X j).2.Adj u v at h
      have he' := (q_step X j h).symm.trans he
      have hu : q X j u = 0 := by linarith [hpos j u,hpos j v]
      have hv : q X j v = 0 := by linarith [hpos j u,hpos j v]
      obtain ⟨hu0,hu1⟩ := ih u hu
      obtain ⟨hv0,hv1⟩ := ih v hv
      change gapNbr X (j+1) ⟨s(u,v),h⟩ 0 = 2 ∧
        gapNbr X (j+1) ⟨s(u,v),h⟩ 1 ≤ 11 * (2:ℝ)^(j+1)
      constructor
      · have hh := gapNbr_step X j h 0
        norm_num [hu,hv,ind,hu0,hv0] at hh
        linarith
      · have hh := gapNbr_step X j h 1
        norm_num [hu,hv,ind] at hh
        rw [pow_succ]
        linarith
  have zeros (j : ℕ) : (∑ u, ind (q X j u = 0)) = 3 := by
    induction j with
    | zero => exact base.1
    | succ j ih =>
      have prod (u v : (iterStep X j).1) : 2 * ind (q X j u + q X j v = 0) =
          ind (q X j u = 0) * ind (q X j v = 0) + ind (q X j v = 0) * ind (q X j u = 0) := by
        have iff0 : q X j u + q X j v = 0 ↔ q X j u = 0 ∧ q X j v = 0 := by
          constructor
          · intro he
            constructor <;> linarith [hpos j u,hpos j v]
          · rintro ⟨hu,hv⟩
            rw [hu,hv,add_zero]
        rw [iff0]
        by_cases hu : q X j u = 0 <;> by_cases hv : q X j v = 0 <;> norm_num [ind,hu,hv]
      have hstep := gap_total_step X j 0 2 prod
      have rhs : (∑ u, ind (q X j u = 0) * gapNbr X j u 0) = 2 * ∑ u, ind (q X j u = 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : q X j u = 0
        · rw [(localBounds j u hu).1,mul_comm]
        · simp [ind,hu]
      rw [rhs,ih] at hstep
      linarith
  refine ⟨hpos,hn,zeros,?_,?_⟩
  · intro t
    have prod (u v : (iterStep X t).1) : 1 * ind (q X t u + q X t v = 1) =
        ind (q X t u = 0) * ind (q X t v = 1) + ind (q X t v = 0) * ind (q X t u = 1) := by
      rw [gap_one_iff (hn t u) (hn t v)]
      by_cases hu : q X t u = 0 <;> by_cases hv : q X t v = 0 <;> simp [ind,hu,hv]
    have hstep := gap_total_step X t 1 1 prod
    rw [one_mul] at hstep
    change (∑ u, ind (q X (t+1) u = 1)) ≤ 3 * D t
    rw [hstep, ← zeros t, Finset.sum_mul]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : q X t u = 0
    · have hle : 11 * (2:ℝ)^t ≤ D t := by
        unfold D
        linarith [show 0 < (2:ℝ)^t by positivity]
      exact mul_le_mul_of_nonneg_left ((localBounds t u hu).2.trans hle) (by simp [ind,hu])
    · simp [ind,hu]
  · rintro t ⟨⟨u,v⟩,h⟩ he
    change (iterStep X t).2.Adj u v at h
    have he' := (q_step X t h).symm.trans he
    have bound (w : (iterStep X t).1) : gapNbr X t w 0 ≤ 3 := by
      rw [← zeros t]
      unfold gapNbr
      refine Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_
      intro x _ _
      unfold ind
      split <;> norm_num
    change gapNbr X (t+1) ⟨s(u,v),h⟩ 1 ≤ 11 * (2:ℝ)^t + 3
    have step := gapNbr_step X t h 1
    rcases (gap_one_iff (hn t u) (hn t v)).mp he' with ⟨hu,hv⟩|⟨hu,hv⟩
    · norm_num [hu,hv,ind] at step
      linarith [(localBounds t u hu).2,bound v]
    · norm_num [hu,hv,ind] at step
      linarith [(localBounds t v hv).2,bound u]

private lemma charge_nonneg (A : Prop) : 0 ≤ ind A := by
  unfold ind
  split <;> norm_num

private lemma charge_le {A B : Prop} (h : A → B) : ind A ≤ ind B := by
  by_cases ha : A
  · simp [ind,ha,h ha]
  · rw [show ind A = 0 from if_neg ha]
    exact charge_nonneg _

private lemma charge_pair {A B C : Prop} (h : A → B ∨ C) : ind A ≤ ind B + ind C := by
  by_cases hb : B
  · exact (charge_le (fun _ => hb)).trans (le_add_of_nonneg_right (charge_nonneg _))
  · exact (charge_le (fun ha => (h ha).resolve_left hb)).trans
      (le_add_of_nonneg_left (charge_nonneg _))

private lemma charge_edge (X : Σ V : Type, SimpleGraph V) [Finite X.1] (hX : Profile X)
    (j : ℕ) (f : (iterStep X j).1 → Prop) (g : (iterStep X (j+1)).1 → Prop)
    (h : ∀ u v (a : (iterStep X j).2.Adj u v), g ⟨s(u,v),a⟩ → f u ∨ f v) :
    (∑ u, ind (g u)) / P (j+1) ≤ 2 * ((∑ u, ind (f u)) / P j) := by
  have bound := edge_bound X hX j (fun u => ind (g u)) (fun u => ind (f u))
    (fun u => charge_nonneg _) (fun u v a => charge_pair (h u v a))
  refine (div_le_div_of_nonneg_right bound (Ppos _).le).trans_eq ?_
  rw [P]
  have hp := Ppos j
  have hd := Dpos j
  field_simp

private lemma q_lt_one (X : Σ V : Type, SimpleGraph V) [Finite X.1] (hX : Profile X)
    (j : ℕ) (u : (iterStep X j).1) (hu : q X j u < 1) : q X j u = 0 := by
  obtain ⟨n,hn⟩ := hX.integral j u
  rw [hn] at hu ⊢
  have h : n < 1 := by exact_mod_cast hu
  rw [show n = 0 by omega,Nat.cast_zero]

private lemma strict (X : Σ V : Type, SimpleGraph V) [Finite X.1] (hX : Profile X)
    (s r : ℕ) : (∑ u, ind (q X (s+r) u < 2^r)) / P (s+r) ≤ 3 * (2:ℝ)^r / P s := by
  induction r with
  | zero =>
    simp only [Nat.add_zero,pow_zero,mul_one]
    apply div_le_div_of_nonneg_right _ (Ppos s).le
    rw [← hX.zeros s]
    exact sum_le_sum fun u _ => charge_le (q_lt_one X hX s u)
  | succ r ih =>
    rw [pow_succ]
    refine (charge_edge X hX (s+r) (fun u => q X (s+r) u < 2^r)
      (fun u => q X (s+r+1) u < 2^r * 2) ?_).trans ?_
    · intro u v a h
      rw [q_step X (s+r) a] at h
      by_cases hu : q X (s+r) u < 2^r
      · exact Or.inl hu
      · exact Or.inr (by linarith only [h,le_of_not_gt hu])
    · exact (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

private lemma pure_edges (X : Σ V : Type, SimpleGraph V) [Finite X.1]
    (j : ℕ) (d : ℝ) (f : (iterStep X j).1 → Prop)
    (hr : ∀ u, f u → (∑ v ∈ (iterStep X j).2.neighborFinset u, ind (f v)) ≤ d) :
    ∃ g : (iterStep X (j+1)).1 → Prop,
      (∀ u v (h : (iterStep X j).2.Adj u v), g ⟨s(u,v),h⟩ ↔ f u ∧ f v) ∧
      (∀ u, g u → (∑ v ∈ (iterStep X (j+1)).2.neighborFinset u, ind (g v)) ≤ 2*d) ∧
      2 * (∑ u, ind (g u)) ≤ d * ∑ u, ind (f u) := by
  let g : (iterStep X j).2.edgeSet → Prop := fun e =>
    Sym2.lift ⟨fun u v => f u ∧ f v, fun _ _ => propext and_comm⟩ e.1
  have hmul {u v : (iterStep X j).1} (h : (iterStep X j).2.Adj u v) :
      ind (g ⟨s(u,v),h⟩) = ind (f u) * ind (f v) := by
    change ind (f u ∧ f v) = _
    by_cases hu : f u <;> simp [ind,hu]
  refine ⟨g, fun _ _ _ => Iff.rfl, ?_, ?_⟩
  · have side {u v : (iterStep X j).1} (h : (iterStep X j).2.Adj u v) (hu : f u) :
        (∑ w ∈ ((iterStep X j).2.neighborFinset u).erase v,
          if hw : (iterStep X j).2.Adj u w then ind (g ⟨s(u,w),hw⟩) else 0) ≤ d := by
      have hcongr : (∑ w ∈ ((iterStep X j).2.neighborFinset u).erase v,
          if hw : (iterStep X j).2.Adj u w then ind (g ⟨s(u,w),hw⟩) else 0) =
          ∑ w ∈ ((iterStep X j).2.neighborFinset u).erase v, ind (f w) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have huw := ((iterStep X j).2.mem_neighborFinset u w).mp (mem_of_mem_erase hw)
        rw [dif_pos huw, hmul huw, show ind (f u) = 1 from if_pos hu, one_mul]
      rw [hcongr]
      refine le_trans ?_ (hr u hu)
      have hmem := ((iterStep X j).2.mem_neighborFinset u v).mpr h
      exact (le_add_of_nonneg_right (charge_nonneg (f v))).trans_eq
        (Finset.sum_erase_add _ (fun w => ind (f w)) hmem)
    rintro ⟨⟨u,v⟩,h⟩ he
    change (iterStep X j).2.Adj u v at h
    change f u ∧ f v at he
    have hs : (∑ w ∈ (iterStep X (j+1)).2.neighborFinset ⟨s(u,v),h⟩, ind (g w)) =
        ∑ w ∈ (iterStep X j).2.lineGraph.neighborFinset ⟨s(u,v),h⟩, ind (g w) := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      exact toFinset_eq_of_fintype _ _ _
    refine hs.trans_le ((lineGraph_neighborFinset_sum (iterStep X j).2 h
      (fun w => ind (g w))).trans_le ?_)
    rw [two_mul]
    exact add_le_add (side h he.1) (side h.symm he.2)
  · rw [Finset.mul_sum,Finset.mul_sum]
    refine (@edgeSum_real (iterStep X j).1 (iterStep_fintype X j) (iterStep X j).2
      (iterStep_fintype X (j+1)) (fun e => 2 * ind (g e))
      (fun u v => ind (f u) * ind (f v)) ?_).trans_le ?_
    · intro u v h
      rw [hmul h]
      ring
    · refine Finset.sum_le_sum fun u _ => ?_
      rw [← Finset.mul_sum]
      by_cases hu : f u
      · rw [show ind (f u) = 1 from if_pos hu,one_mul,mul_one]
        exact hr u hu
      · rw [show ind (f u) = 0 from if_neg hu,zero_mul,mul_zero]

private lemma pure_ratio (t i : ℕ) (ht : 4 ≤ t) (U V : ℝ) (hu : 0 ≤ U)
    (h : 2*V ≤ (2:ℝ)^i * (11 * 2^t + 3) * U) :
    V / P (t+1+i+1) ≤ (12/25:ℝ) * (U / P (t+1+i)) := by
  have hD : (2:ℝ)^i * (11 * 2^t + 3) ≤ (12/25:ℝ) * D (t+1+i) := by
    have ht' : (16:ℝ) ≤ 2^t := by
      rw [show (16:ℝ) = 2^4 by norm_num]
      exact pow_le_pow_right₀ (by norm_num) ht
    unfold D
    rw [pow_add,pow_succ]
    have hi : 0 ≤ (2:ℝ)^i := by positivity
    nlinarith only [hi,mul_nonneg hi (sub_nonneg.mpr ht')]
  have hV : V ≤ (12/25:ℝ) * D (t+1+i) * U / 2 :=
    (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      (by rw [mul_comm V]; exact h.trans (mul_le_mul_of_nonneg_right hD hu))
  refine (div_le_div_of_nonneg_right hV (Ppos _).le).trans_eq ?_
  rw [P]
  have hp := Ppos (t+1+i)
  have hd := Dpos (t+1+i)
  field_simp

private lemma charge_rest (X : Σ V : Type, SimpleGraph V) [Finite X.1] (hX : Profile X)
    (j : ℕ) (a : ℝ) (f : (iterStep X j).1 → Prop) (g : (iterStep X (j+1)).1 → Prop)
    (hf : ∀ u, f u → q X j u = a)
    (hg : ∀ u v (h : (iterStep X j).2.Adj u v), g ⟨s(u,v),h⟩ ↔ f u ∧ f v) :
    (∑ u, ind (q X (j+1) u ≤ a*2 ∧ ¬g u)) / P (j+1) ≤
      2 * ((∑ u, ind (q X j u ≤ a ∧ ¬f u)) / P j) := by
  refine charge_edge X hX j (fun u => q X j u ≤ a ∧ ¬f u)
    (fun u => q X (j+1) u ≤ a*2 ∧ ¬g u) ?_
  rintro u v h ⟨hsmall,hout⟩
  rw [q_step X j h] at hsmall
  by_cases hu : q X j u < a
  · exact Or.inl ⟨hu.le,fun H => hu.ne (hf u H)⟩
  by_cases hv : q X j v < a
  · exact Or.inr ⟨hv.le,fun H => hv.ne (hf v H)⟩
  by_cases hfu : f u
  · exact Or.inr ⟨by linarith only [hsmall,le_of_not_gt hu],
      fun hfv => hout ((hg u v h).mpr ⟨hfu,hfv⟩)⟩
  · exact Or.inl ⟨by linarith only [hsmall,le_of_not_gt hv],hfu⟩

private lemma layer (X : Σ V : Type, SimpleGraph V) [Finite X.1] (hX : Profile X)
    (t r : ℕ) (ht : 4 ≤ t) :
    (∑ u, ind (q X (t+1+r) u ≤ 2^r)) / P (t+1+r) ≤
      3 * (2:ℝ)^r / P (t+1) + 6 * (12/25:ℝ)^r / P t := by
  -- Pure vertices descend entirely from vertices of gap one.
  have hall (i : ℕ) :
      ∃ f : (iterStep X (t+1+i)).1 → Prop,
        (∀ u, f u → q X (t+1+i) u = 2^i) ∧
        (∀ u, f u → (∑ v ∈ (iterStep X (t+1+i)).2.neighborFinset u, ind (f v)) ≤
          (2:ℝ)^i * (11 * 2^t + 3)) ∧
        (∑ u, ind (q X (t+1+i) u ≤ 2^i ∧ ¬f u)) / P (t+1+i) ≤ 3 * (2:ℝ)^i / P (t+1) ∧
        (∑ u, ind (f u)) / P (t+1+i) ≤ 6 * (12/25:ℝ)^i / P t := by
    induction i with
    | zero =>
      simp only [Nat.add_zero,pow_zero,one_mul,mul_one]
      refine ⟨fun u => q X (t+1) u = 1,fun _ h => h,hX.internal t,?_,?_⟩
      · apply div_le_div_of_nonneg_right _ (Ppos (t+1)).le
        rw [← hX.zeros (t+1)]
        refine sum_le_sum fun u _ => charge_le fun h => ?_
        exact q_lt_one X hX (t+1) u (lt_of_le_of_ne h.1 h.2)
      · refine (div_le_div_of_nonneg_right (hX.ones t) (Ppos _).le).trans_eq ?_
        rw [P]
        have hp := Ppos t
        have hd := Dpos t
        field_simp
        ring
    | succ i ih =>
      obtain ⟨f,hf,hr,hm,hc⟩ := ih
      obtain ⟨g,hg,hr',hc'⟩ := pure_edges X (t+1+i) _ f hr
      refine ⟨g,?_,?_,?_,?_⟩
      · rintro ⟨⟨u,v⟩,h⟩ he
        change (iterStep X (t+1+i)).2.Adj u v at h
        obtain ⟨hu,hv⟩ := (hg u v h).mp he
        change q X (t+1+i+1) ⟨s(u,v),h⟩ = (2:ℝ)^(i+1)
        rw [q_step X (t+1+i) h,hf u hu,hf v hv,pow_succ]
        ring
      · intro u hu
        exact (hr' u hu).trans_eq (by rw [pow_succ]; ring)
      · rw [pow_succ]
        refine (charge_rest X hX (t+1+i) (2^i) f g hf hg).trans ?_
        exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
      · have hf0 : 0 ≤ ∑ u, ind (f u) := sum_nonneg fun u _ => charge_nonneg _
        refine (pure_ratio t i ht _ _ hf0 hc').trans ?_
        exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 12/25)).trans_eq
          (by rw [pow_succ]; ring)
  obtain ⟨f,_,_,hm,hc⟩ := hall r
  refine le_trans ?_ (add_le_add hm hc)
  rw [← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Ppos _).le
  refine sum_le_sum fun u _ => charge_pair fun h => ?_
  by_cases hu : f u
  · exact Or.inr hu
  · exact Or.inl ⟨h,hu⟩

private lemma estimate (X : Σ V : Type, SimpleGraph V) [Finite X.1] (hX : Profile X)
    (t r : ℕ) (ht : 10 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t)
    (hb : D t * Real.exp (-(4*(t:ℝ)/5)) ≤ 1/2) :
    (Nat.card (iterStep X (24*t*2^t)).1 : ℝ) / P (24*t*2^t) ≤
      3*2^r / P (t+2) + Real.exp (-((t:ℝ)-1)/2) * (3*2^r / P (t+1)) +
      Real.exp (1-(t:ℝ)) * (3*2^r / P (t+1) + 6*(12/25:ℝ)^r / P t) +
      Real.exp (1-(t:ℝ) - t/(10*2^r)) * ((2*((Nat.card X.1 : ℝ)+6))*2^r / P t) := by
  have small : (∑ u, ind (q X (t+1+r) u < (2:ℝ)^r/2)) / P (t+1+r) ≤
      3 * (2:ℝ)^r / P (t+2) := by
    obtain ⟨i,ei⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    subst r
    rw [show t+1+i.succ = t+2+i by omega, pow_succ, mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    refine le_trans (strict X hX (t+2) i) (div_le_div_of_nonneg_right ?_ (Ppos _).le)
    linarith only [show (0:ℝ) < 2^i by positivity]
  let j := t+1+r
  obtain ⟨d,hd,hcoef⟩ := depth t r ht hrt
  rw [hd]
  apply (compare_at X hX j d).trans
  let A := Real.exp (-((t:ℝ)-1)/2)
  let B := Real.exp (1-(t:ℝ))
  let E := Real.exp (1-(t:ℝ) - t/(10*2^r))
  have wle : W X j (d / D j) ≤
      ∑ u, (ind (q X j u < (2:ℝ)^r/2) + A * ind (q X j u < 2^r) +
        B * ind (q X j u ≤ 2^r) + E * tail X t r u) := by
    refine sum_le_sum fun u _ => ?_
    have h := four_bounds t r ht (q X j u) (hX.nonneg _ _) (hX.integral _ _)
    exact le_trans (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right hcoef (hX.nonneg j u)))) h
  simp only [sum_add_distrib, ← Finset.mul_sum] at wle
  refine (div_le_div_of_nonneg_right wle (Ppos j).le).trans ?_
  rw [add_div,add_div,add_div, mul_div_assoc A, mul_div_assoc B, mul_div_assoc E]
  exact add_le_add (add_le_add (add_le_add small
    (mul_le_mul_of_nonneg_left (strict X hX (t+1) r) (Real.exp_pos _).le))
    (mul_le_mul_of_nonneg_left (layer X hX t r (by omega)) (Real.exp_pos _).le))
    (mul_le_mul_of_nonneg_left (tail_bound X hX t r hb) (Real.exp_pos _).le)

open Filter

private lemma scale_indices (K C : ℝ) (hk : 0 < K) (hc : 0 < C) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∃ r : ℕ, 1 ≤ r ∧ r ≤ t ∧
      (2 : ℝ)^r ≤ t ∧ (t : ℝ) ≤ 3 * (51/25:ℝ)^r ∧
      11*(r:ℝ) ≤ t/(10 * (2:ℝ)^r) ∧
      14 * (20/21:ℝ)^t ≤ 1/2 ∧
      18 * (t:ℝ)^2 * (7/8:ℝ)^t + (54 + 9*K) * (49/50:ℝ)^r < C := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ t ≥ A, (t:ℝ)^2 * (7/8:ℝ)^t < C/36 :=
    eventually_atTop.1 ((tendsto_pow_const_mul_const_pow_of_lt_one 2
      (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num)).eventually (gt_mem_nhds (by positivity)))
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ r ≥ B, (49/50:ℝ)^r < C/(2*(54+9*K)) :=
    eventually_atTop.1 ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 49/50) (by norm_num)).eventually (gt_mem_nhds (by positivity)))
  obtain ⟨E, hE⟩ : ∃ E : ℕ, ∀ t ≥ E, (20/21:ℝ)^t < 1/28 :=
    eventually_atTop.1 ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 20/21) (by norm_num)).eventually (gt_mem_nhds (by positivity)))
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ r ≥ L, (r:ℝ)^1 / (51/50:ℝ)^r < 1/110 :=
    eventually_atTop.1 ((tendsto_pow_const_div_const_pow_of_one_lt 1
      (by norm_num : (1:ℝ) < 51/50)).eventually (gt_mem_nhds (by positivity)))
  obtain ⟨U, hU⟩ := exists_nat_gt ((51/25:ℝ)^(B+L+1))
  refine ⟨A+E+U+1, ?_⟩
  intro t ht
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  obtain ⟨r, hrt, htr⟩ := exists_nat_pow_near ht1 (by norm_num : (1:ℝ) < 51/25)
  have hr : B + L + 1 ≤ r := by
    by_contra! h
    have hle := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 51/25)
      (show r+1 ≤ B+L+1 by omega)
    have hut : (U:ℝ) ≤ t := by exact_mod_cast (show U ≤ t by omega)
    linarith only [htr, hle, hU, hut]
  have h2 := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) ≤ 51/25) r).trans hrt
  have hrt' : r ≤ t := by
    have h : (r:ℝ) < 2^r := by exact_mod_cast Nat.lt_two_pow_self
    exact_mod_cast (h.trans_le h2).le
  refine ⟨r, by omega, hrt', h2, ?_, ?_, ?_, ?_⟩
  · rw [pow_succ] at htr
    linarith only [htr, pow_pos (by norm_num : (0:ℝ) < 51/25) r]
  · have h := hL r (by omega)
    rw [pow_one, div_lt_iff₀ (by positivity)] at h
    have h' : 110*(r:ℝ) ≤ (51/50:ℝ)^r := by linarith only [h]
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (110*(r:ℝ)) * 2^r := by ring
      _ ≤ (51/50:ℝ)^r * 2^r := mul_le_mul_of_nonneg_right h' (by positivity)
      _ = (51/25:ℝ)^r := by rw [← mul_pow]; norm_num
      _ ≤ _ := hrt
  · linarith only [hE t (by omega)]
  · have h := (lt_div_iff₀ (by positivity : (0:ℝ) < 2*(54+9*K))).mp (hB r (by omega))
    linarith only [hA t (by omega), h]

private lemma scale_degree (t : ℕ) (he : 21/10 ≤ Real.exp (4/5)) :
    D t * Real.exp (-(4*(t:ℝ)/5)) ≤ 14 * (20/21:ℝ)^t := by
  have hD : D t ≤ 14 * 2^t := by
    unfold D
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := t)]
  rw [show 4*(t:ℝ)/5 = (t:ℝ)*(4/5) by ring, Real.exp_neg, Real.exp_nat_mul, ← div_eq_mul_inv]
  calc
    _ ≤ 14 * 2^t / (21/10:ℝ)^t := by
      exact div_le_div₀ (by positivity) hD (by positivity) (pow_le_pow_left₀ (by norm_num) he _)
    _ = _ := by rw [mul_div_assoc, ← div_pow]; norm_num

private lemma scale_P (t : ℕ) : (2:ℝ)^t * P t ≤ P (t+1) ∧ (4:ℝ)^t * P t ≤ P (t+2) := by
  have step (j : ℕ) : (2:ℝ)^j * P j ≤ P (j+1) := by
    rw [P, mul_comm]
    exact mul_le_mul_of_nonneg_left (by unfold D; linarith only [pow_pos (by norm_num : (0:ℝ)<2) j])
      (Ppos j).le
  refine ⟨step t, ?_⟩
  calc
    _ = 2^t * ((2:ℝ)^t * P t) := by rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ (2:ℝ)^(t+1) * P (t+1) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (step t)
        (mul_nonneg (by positivity) (Ppos t).le) (by positivity)
    _ ≤ _ := step _

private lemma scale_front (t r : ℕ) (h2 : (2:ℝ)^r ≤ t)
    (h1 : Real.exp 1 ≤ 3) (hh : Real.exp (1/2) ≤ 7/4) :
    3 * (t:ℝ) * 2^r * (Real.exp t * P t / P (t+2) +
      Real.exp (((t:ℝ)+1)/2) * P t / P (t+1) + Real.exp 1 * P t / P (t+1)) ≤
      18 * (t:ℝ)^2 * (7/8:ℝ)^t := by
  have ratio (j : ℕ) (x y z : ℝ) (hp : z * P t ≤ P j) (hn : 0 ≤ y) (hx : x ≤ y*z) :
      x * P t / P j ≤ y := by
    rw [div_le_iff₀ (Ppos _)]
    exact (mul_le_mul_of_nonneg_right hx (Ppos _).le).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hp hn))
  have hA : Real.exp t * P t / P (t+2) ≤ (7/8:ℝ)^t := by
    refine ratio _ _ _ _ (scale_P t).2 (by positivity) ?_
    rw [← mul_pow]
    have he : Real.exp t = (Real.exp 1)^t := by rw [← Real.exp_nat_mul, mul_one]
    rw [he]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [h1]) _
  have hB : Real.exp (((t:ℝ)+1)/2) * P t / P (t+1) ≤ 2*(7/8:ℝ)^t := by
    refine ratio _ _ _ _ (scale_P t).1 (by positivity) ?_
    rw [show ((t:ℝ)+1)/2 = 1/2 + t*(1/2:ℝ) by ring, Real.exp_add,
      Real.exp_nat_mul, mul_assoc, ← mul_pow]
    exact mul_le_mul (by linarith only [hh])
      (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [hh]) _)
      (by positivity) (by norm_num)
  have hE : Real.exp 1 * P t / P (t+1) ≤ 3*(7/8:ℝ)^t := by
    refine ratio _ _ _ _ (scale_P t).1 (by positivity) ?_
    rw [mul_assoc, ← mul_pow]
    exact h1.trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num)))
  have hpos : 0 ≤ 3 * (t:ℝ) * 2^r := by positivity
  calc
    _ ≤ 3 * (t:ℝ) * 2^r * (6 * (7/8:ℝ)^t) :=
      mul_le_mul_of_nonneg_left (by linarith only [hA, hB, hE]) hpos
    _ ≤ 3 * (t:ℝ) * t * (6 * (7/8:ℝ)^t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    _ = _ := by ring

private lemma scale_tail (K : ℝ) (t r : ℕ) (hk : 0 < K) (h1 : Real.exp 1 ≤ 3)
    (ht : (t : ℝ) ≤ 3 * (51/25:ℝ)^r) (hr : 11*(r:ℝ) ≤ t/(10 * (2:ℝ)^r)) :
    6 * Real.exp 1 * ((t:ℝ) * (12/25:ℝ)^r) +
      Real.exp 1 * K * ((t:ℝ) * 2^r * Real.exp (-(t/(10 * (2:ℝ)^r)))) ≤
      (54 + 9*K) * (49/50:ℝ)^r := by
  have ha : (t:ℝ) * (12/25:ℝ)^r ≤ 3 * (49/50:ℝ)^r := by
    refine (mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ (12/25:ℝ)^r)).trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
  have hex : Real.exp (-(t/(10 * (2:ℝ)^r))) ≤ (1/12:ℝ)^r := by
    calc
      _ ≤ Real.exp ((r:ℝ)*(-11)) := Real.exp_le_exp.mpr (by linarith only [hr])
      _ = (Real.exp (-11))^r := Real.exp_nat_mul _ _
      _ ≤ _ := by
        refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 11])
  have hb : (t:ℝ) * 2^r * Real.exp (-(t/(10 * (2:ℝ)^r))) ≤ 3 * (49/50:ℝ)^r := by
    calc
      _ ≤ 3 * (51/25:ℝ)^r * 2^r * (1/12:ℝ)^r :=
        mul_le_mul (mul_le_mul_of_nonneg_right ht (by positivity)) hex (by positivity) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc, ← mul_pow, mul_assoc, ← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
  calc
    _ ≤ 6 * 3 * (3 * (49/50:ℝ)^r) + 3 * K * (3 * (49/50:ℝ)^r) :=
      add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) ha (by positivity) (by norm_num))
        (mul_le_mul (mul_le_mul_of_nonneg_right h1 hk.le) hb (by positivity) (by positivity))
    _ = _ := by ring

private lemma choose_scale (K C : ℝ) (hk : 0 < K) (hc : 0 < C)
    (eb : Real.exp 1 ≤ 3 ∧ Real.exp (1/2) ≤ 7/4 ∧ 21/10 ≤ Real.exp (4/5)) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∃ r : ℕ, 1 ≤ r ∧ r ≤ t ∧
      D t * Real.exp (-(4*(t:ℝ)/5)) ≤ 1/2 ∧
      (t:ℝ) * Real.exp t * (3*2^r / P (t+2) +
        Real.exp (-((t:ℝ)-1)/2) * (3*2^r / P (t+1)) +
        Real.exp (1-(t:ℝ)) * (3*2^r / P (t+1) + 6*(12/25:ℝ)^r / P t) +
        Real.exp (1-(t:ℝ) - t/(10*2^r)) * (K*2^r / P t)) * P t < C := by
  obtain ⟨T, hT⟩ := scale_indices K C hk hc
  refine ⟨T, ?_⟩
  intro t ht
  obtain ⟨r, hr, hrt, h2, htr, hL, hD, hsmall⟩ := hT t ht
  refine ⟨r, hr, hrt, (scale_degree t eb.2.2).trans hD, ?_⟩
  have hf := scale_front t r h2 eb.1 eb.2.1
  have hg := scale_tail K t r hk eb.1 htr hL
  refine lt_of_eq_of_lt ?_ ((add_le_add hf hg).trans_lt hsmall)
  have hA : Real.exp (-((t:ℝ)-1)/2) = Real.exp (((t:ℝ)+1)/2) / Real.exp t := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have hB : Real.exp (1-(t:ℝ) - t/(10*2^r)) =
      Real.exp 1 * Real.exp (-(t/(10 * (2:ℝ)^r))) / Real.exp t := by
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  rw [hA, hB, Real.exp_sub 1 (t:ℝ)]
  have hp := Ppos t
  have hp1 := Ppos (t+1)
  have hp2 := Ppos (t+2)
  field_simp
  ring

private lemma product_formula (k : ℕ) :
    P k = ∏ i ∈ Finset.range k, (1 + 6 * (2:ℝ)^i) := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [P, prod_range_succ, ih]
    unfold D
    ring

private theorem upper : OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro V _ G _ cap tri deficit C hc
  let X : Σ W : Type, SimpleGraph W := ⟨V,G⟩
  have hx : Profile X := profile G cap tri deficit
  let K := 2*((Nat.card X.1 : ℝ)+6)
  obtain ⟨T,hT⟩ := choose_scale K C (by unfold K; positivity) hc exp_bound
  refine ⟨T+10,?_⟩
  intro t ht
  obtain ⟨r,hr,hrt,hb,h⟩ := hT t (by omega)
  let N := 24*t*2^t
  have z := estimate X hx t r (by omega) hr hrt hb
  have l : (t:ℝ) * Real.exp t * ((Nat.card (iterStep X N).1 : ℝ) / P N) * P t < C :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left z (by positivity)) (Ppos t).le) h
  have orders : (lineSeq ⟨V,G⟩ N : ℝ) = (Nat.card (iterStep X N).1 : ℝ) := by
    rw [iterStep_eq_iterate]
    rfl
  change (t:ℝ) * Real.exp t * (lineSeq ⟨V,G⟩ N : ℝ) *
    (∏ i ∈ range t, (1 + 6 * (2:ℝ)^i)) / (∏ i ∈ range N, (1 + 6 * (2:ℝ)^i)) < C
  rw [orders,← product_formula,← product_formula]
  convert l using 1
  ring

end GrahamDeficit

theorem OMA.solution : OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H2_R1.H2 :=
  GrahamDeficit.upper
