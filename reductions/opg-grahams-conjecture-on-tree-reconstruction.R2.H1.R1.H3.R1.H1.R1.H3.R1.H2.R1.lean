import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1

-- Reduction opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H3.R1.H2.R1 of step opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H3.R1.H2
-- Credit: @JasonZhu314

namespace OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction SimpleGraph Finset
open scoped Classical

/- Transfer a comparison at an early iterate to a comparison of orders.
For T_p(X) = ∑ d(v)^p, a single line step gives
  2 T_p(L X) ≤ 2^p T_{p+1}(X).
For a lower bound shift each degree down by R and use its positive part.
If R ≥ 8 and ∑_{w~v} (d(v)-d(w)) ≤ R²/4 at every vertex, the reverse
inequality holds with shifts R on X and 3R/2 on L X. The Laplacian
bound at most doubles under L, so this comparison can be iterated.

At j = 8 floor(log₂ n) we can start with R = 8 * 2^(j/2). The shift
costs at most a fraction 1/n² of the (p+1)-st moment, where p+1 = n-j.
The two remaining signed moment comparisons concern only level j.
H1 is the symmetric case where all eight external incidences from
the first maximizing clique have gap one. H2 allows a gap-two spoke.
The asymmetry changes which incidences contribute to the difference. -/

def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (e : V) (f : W),
    G.degree e = 4 → (∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3) →
    (∀ x, G.Adj e x → G.degree x = 3) →
    J.degree f = 4 → (∀ x, x ≠ f → J.degree x = 2 ∨ J.degree x = 3) →
    (∀ x, J.Adj f x → J.degree x = 3) →
    (∀ x, G.Adj e x →
      ∃ y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ y ≠ e ∧ z ≠ e ∧ G.degree y = 3) →
    (∀ x, J.Adj f x → ∃! y, J.Adj f y ∧ J.Adj x y) →
    ((univ.filter (fun w : G.lineGraph.edgeSet => G.lineGraph.lineGraph.degree w = 7)).card : ℤ) =
    ((univ.filter (fun w : J.lineGraph.edgeSet => J.lineGraph.lineGraph.degree w = 7)).card : ℤ) →
    ((univ.filter (fun w : J.lineGraph.lineGraph.edgeSet => J.lineGraph.lineGraph.lineGraph.degree w = 12)).card : ℤ) <
    ((univ.filter (fun w : G.lineGraph.lineGraph.edgeSet => G.lineGraph.lineGraph.lineGraph.degree w = 12)).card : ℤ) →
    ((univ.filter (fun w : G.lineGraph.edgeSet => G.lineGraph.lineGraph.degree w = 7)).card : ℤ) = 8 →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let j := 8 * Nat.log 2 n
      let X := (lineStep^[j]) ⟨V,G⟩
      let Y := (lineStep^[j]) ⟨W,J⟩
      ∃ p : ℕ, j + (p+1) = n ∧
        (n:ℝ)^2 * (∑ᶠ v : Y.1, (Nat.card (Y.2.neighborSet v) : ℝ)^(p+1)) <
        ((n:ℝ)^2 - 1) * (∑ᶠ v : X.1, (Nat.card (X.2.neighborSet v) : ℝ)^(p+1))

def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (e : V) (f : W),
    G.degree e = 4 → (∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3) →
    (∀ x, G.Adj e x → G.degree x = 3) →
    J.degree f = 4 → (∀ x, x ≠ f → J.degree x = 2 ∨ J.degree x = 3) →
    (∀ x, J.Adj f x → J.degree x = 3) →
    (∀ x, G.Adj e x →
      ∃ y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ y ≠ e ∧ z ≠ e ∧ G.degree y = 3) →
    (∀ x, J.Adj f x → ∃! y, J.Adj f y ∧ J.Adj x y) →
    ((univ.filter (fun w : G.lineGraph.edgeSet => G.lineGraph.lineGraph.degree w = 7)).card : ℤ) =
    ((univ.filter (fun w : J.lineGraph.edgeSet => J.lineGraph.lineGraph.degree w = 7)).card : ℤ) →
    ((univ.filter (fun w : J.lineGraph.lineGraph.edgeSet => J.lineGraph.lineGraph.lineGraph.degree w = 12)).card : ℤ) <
    ((univ.filter (fun w : G.lineGraph.lineGraph.edgeSet => G.lineGraph.lineGraph.lineGraph.degree w = 12)).card : ℤ) →
    ((univ.filter (fun w : G.lineGraph.edgeSet => G.lineGraph.lineGraph.degree w = 7)).card : ℤ) ≠ 8 →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let j := 8 * Nat.log 2 n
      let X := (lineStep^[j]) ⟨V,G⟩
      let Y := (lineStep^[j]) ⟨W,J⟩
      ∃ p : ℕ, j + (p+1) = n ∧
        (n:ℝ)^2 * (∑ᶠ v : Y.1, (Nat.card (Y.2.neighborSet v) : ℝ)^(p+1)) <
        ((n:ℝ)^2 - 1) * (∑ᶠ v : X.1, (Nat.card (X.2.neighborSet v) : ℝ)^(p+1))


section

-- The following lemmas on edges and sums over neighbors are from
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fce6561183ff60ea254562c824845882d0042e20/proofs/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/67da0c651f8f36460cce95ab82f9ccb00e9012e1/proofs/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H2.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d8d8c562b1efac50d419b18b1fd8b24ad867ebfb/proofs/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H1.lean
-- Credit: @JasonZhu314
-- Credit: Xavier Butler for the weighted mass and Laplacian argument adapted below.
-- Credit: @sashaMSU for the zero-mass argument and simplified propagation.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16969bd9d0c49b59f8c00bb5aad3d7e064903f23/proofs/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H2.lean
-- Source: Xavier Butler, original proof in this file, blob 12cf3b7c1339cb920262b6d1bbed86a6c7d5f7d5.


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

private lemma monomial (k : ℕ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    y^(k+1) + ((k:ℝ)+1) * y^k * (z-y) ≤ z^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 ≤ (z-y)*(z^(k+1)-y^(k+1)) := by
      rcases le_total y z with a|a
      · exact mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr (pow_le_pow_left₀ hy a _))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr a)
          (sub_nonpos.mpr (pow_le_pow_left₀ hz a _))
    rw [Nat.cast_succ, pow_succ y (k+1), pow_succ z (k+1)]
    rw [pow_succ y k] at ih hp ⊢
    linarith only [hp, mul_le_mul_of_nonneg_left ih hy]

private lemma tangent (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℝ, 0 ≤ z → y^n + c*(z-y) ≤ z^n := by
  cases n with
  | zero => exact ⟨0, le_rfl, fun z _ => by simp⟩
  | succ k => exact ⟨((k:ℝ)+1)*y^k, by positivity, fun _ hz => monomial k hy hz⟩

private lemma star_jensen {α : Type} (s : Finset α) (f : α → ℝ) (n : ℕ) (y : ℝ)
    (hy : 0 ≤ y) (h : (s.card : ℝ) * y ≤ ∑ x ∈ s, f x) :
    (s.card : ℝ) * y^n ≤ ∑ x ∈ s, (max 0 (f x))^n := by
  obtain ⟨c,hc,ht⟩ := tangent n hy
  have hsum : 0 ≤ ∑ x ∈ s, (f x - y) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    exact sub_nonneg.mpr h
  calc
    _ ≤ (s.card : ℝ) * y^n + c * ∑ x ∈ s, (f x - y) :=
      le_add_of_nonneg_right (mul_nonneg hc hsum)
    _ = ∑ x ∈ s, (y^n + c * (f x - y)) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
    _ ≤ _ := by
      refine sum_le_sum fun x _ => ?_
      have hm : f x - y ≤ max 0 (f x) - y := sub_le_sub (le_max_right _ _) le_rfl
      linarith only [ht (max 0 (f x)) (le_max_left _ _), mul_le_mul_of_nonneg_left hm hc]

private lemma endpoint (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : c ≤ a+b) (p : ℕ) :
    2*c^p ≤ (2:ℝ)^p*a^p + (2:ℝ)^p*b^p := by
  obtain ⟨t,_,ht⟩ := tangent p (show 0 ≤ (a+b)/2 by positivity)
  have m : 2*((a+b)/2)^p ≤ a^p+b^p := by linarith only [ht a ha, ht b hb]
  have u := mul_le_mul_of_nonneg_left m (show (0:ℝ) ≤ 2^p by positivity)
  rw [mul_left_comm, ← mul_pow, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at u
  linarith only [u, pow_le_pow_left₀ hc he p]

private lemma upper {V : Type} [Fintype V] (G : SimpleGraph V) (p : ℕ) :
    2 * (∑ e, (G.lineGraph.degree e : ℝ)^p) ≤
      2^p * ∑ u, (G.degree u : ℝ)^(p+1) := by
  rw [mul_sum]
  have h := edgeSum_le_real G (fun e => 2 * (G.lineGraph.degree e : ℝ)^p)
    (fun v => 2^p * (G.degree v : ℝ)^p) (by
      intro x y h
      apply endpoint _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [lineGraph_degree_real G h]
      linarith)
  refine h.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [pow_succ]
  exact le_of_eq (by ring)

private lemma lap_step {V : Type} [Fintype V] (G : SimpleGraph V) (C : ℝ)
    (h : ∀ x, (∑ y ∈ G.neighborFinset x, ((G.degree x : ℝ) - G.degree y)) ≤ C) :
    ∀ x, (∑ y ∈ G.lineGraph.neighborFinset x,
      ((G.lineGraph.degree x : ℝ) - G.lineGraph.degree y)) ≤ 2*C := by
  have half (a b : V) (hab : G.Adj a b) :
      (∑ w ∈ (G.neighborFinset a).erase b,
        if hw : G.Adj a w then
          (G.lineGraph.degree ⟨s(a,b),hab⟩ : ℝ) - G.lineGraph.degree ⟨s(a,w),hw⟩ else 0)
        ≤ (G.degree a : ℝ) * (G.degree b - (G.degree a : ℝ)) + C := by
    have e : (∑ w ∈ (G.neighborFinset a).erase b, ((G.degree b : ℝ) - G.degree w)) =
        ∑ w ∈ G.neighborFinset a, ((G.degree b : ℝ) - G.degree w) := by
      rw [← add_sum_erase _ _ ((G.mem_neighborFinset a b).mpr hab)]
      simp
    calc
      _ = ∑ w ∈ (G.neighborFinset a).erase b, ((G.degree b : ℝ) - G.degree w) := by
        refine sum_congr rfl fun w hw => ?_
        have ha := (G.mem_neighborFinset a w).mp (mem_of_mem_erase hw)
        rw [dif_pos ha, lineGraph_degree_real G hab, lineGraph_degree_real G ha]
        ring
      _ ≤ _ := by
        rw [e, sum_sub_distrib, sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
        have t := h a
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree] at t
        linarith only [t]
  rintro ⟨⟨u,v⟩,h'⟩
  have huv : G.Adj u v := h'
  rw [lineGraph_neighborFinset_sum G huv]
  have hv := half v u huv.symm
  have he : (⟨s(v,u),huv.symm⟩ : G.edgeSet) = ⟨s(u,v),huv⟩ :=
    Subtype.ext (Sym2.eq_swap)
  rw [he] at hv
  linarith only [half u v huv,hv,sq_nonneg ((G.degree u : ℝ) - G.degree v)]

private lemma lower {V : Type} [Fintype V] (G : SimpleGraph V) (p : ℕ) (R : ℝ)
    (hr : 8 ≤ R)
    (hl : ∀ u, (∑ v ∈ G.neighborFinset u, ((G.degree u : ℝ) - G.degree v)) ≤ R^2/4) :
    2^p * (∑ u, (max 0 ((G.degree u : ℝ)-R))^(p+1)) ≤
      2 * ∑ e, (max 0 ((G.lineGraph.degree e : ℝ)-3*R/2))^p := by
  let f := fun u v => (G.degree u : ℝ) + G.degree v - 2 - 3*R/2
  have hs := edgeSum_real G (fun e => 2 * (max 0 ((G.lineGraph.degree e : ℝ)-3*R/2))^p)
    (fun u v => (max 0 (f u v))^p) (by
      intro u v h
      unfold f
      rw [lineGraph_degree_real G h, add_comm (G.degree v : ℝ) (G.degree u : ℝ), two_mul])
  rw [mul_sum, mul_sum, hs]
  apply sum_le_sum
  intro u _
  by_cases lo : (G.degree u : ℝ) ≤ R
  · rw [max_eq_left (sub_nonpos.mpr lo), zero_pow (Nat.succ_ne_zero p), mul_zero]
    exact sum_nonneg fun v _ => pow_nonneg (le_max_left _ _) _
  have hi : R ≤ (G.degree u : ℝ) := le_of_not_ge lo
  have hy := sub_nonneg.mpr hi
  have bound : R^2/4 ≤ (G.degree u : ℝ) * (R/2 - 2) := by
    have h0 : 0 ≤ R/2-2 := by linarith
    linarith only [mul_le_mul_of_nonneg_right hi h0,
      mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr hr)]
  have hm : ((G.neighborFinset u).card : ℝ) * (2*((G.degree u : ℝ)-R)) ≤
      ∑ v ∈ G.neighborFinset u, f u v := by
    have hh := hl u
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree] at hh
    unfold f
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
      G.card_neighborFinset_eq_degree]
    linarith only [hh,bound]
  have s := star_jensen _ _ p _ (mul_nonneg (by norm_num) hy) hm
  rw [G.card_neighborFinset_eq_degree,mul_pow] at s
  rw [max_eq_right hy, pow_succ]
  refine le_trans ?_ s
  have ht : (G.degree u : ℝ)-R ≤ G.degree u := by linarith
  linarith only [mul_le_mul_of_nonneg_left ht
    (show (0:ℝ) ≤ 2^p * ((G.degree u : ℝ)-R)^p by positivity)]

-- A strict comparison of moments survives each line step. At exponent
-- zero both sides simply count vertices, including those of degree zero.
private lemma compare_steps (p : ℕ) {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (J : SimpleGraph W) (R : ℝ) (hr : 8 ≤ R)
    (hl : ∀ u, (∑ v ∈ G.neighborFinset u, ((G.degree u : ℝ) - G.degree v)) ≤ R^2/4)
    (h : (∑ v, (J.degree v : ℝ)^p) < ∑ u, (max 0 ((G.degree u : ℝ)-R))^p) :
    lineSeq ⟨W,J⟩ p < lineSeq ⟨V,G⟩ p := by
  induction p generalizing V W R with
  | zero =>
    simp only [pow_zero, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
    change Nat.card W < Nat.card V
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact_mod_cast h
  | succ p ih =>
    have he : (∑ v, (J.lineGraph.degree v : ℝ)^p) <
        ∑ u, (max 0 ((G.lineGraph.degree u : ℝ)-3*R/2))^p := by
      apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2 by norm_num)
      exact (upper J p).trans_lt ((mul_lt_mul_of_pos_left h (by positivity : (0:ℝ) < 2^p)).trans_le
        (lower G p R hr hl))
    have hnext : ∀ u, (∑ v ∈ G.lineGraph.neighborFinset u,
        ((G.lineGraph.degree u : ℝ) - G.lineGraph.degree v)) ≤ (3*R/2)^2/4 := by
      intro u
      exact (lap_step G _ hl u).trans (by nlinarith [sq_nonneg R])
    unfold lineSeq
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact ih G.lineGraph J.lineGraph (3*R/2) (by linarith) hnext he

private lemma shift_loss {V : Type} [Fintype V] (G : SimpleGraph V) (p : ℕ) (R : ℝ) :
    (∑ u, (G.degree u : ℝ)^(p+1)) - ((p:ℝ)+1)*R*(∑ u, (G.degree u : ℝ)^p) ≤
      ∑ u, (max 0 ((G.degree u : ℝ)-R))^(p+1) := by
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun u _ => ?_
  have t := monomial p (Nat.cast_nonneg (α := ℝ) (G.degree u))
    (le_max_left 0 ((G.degree u : ℝ)-R))
  have h : -R ≤ max 0 ((G.degree u : ℝ)-R) - G.degree u :=
    by linarith only [le_max_right 0 ((G.degree u : ℝ)-R)]
  linarith only [t, mul_le_mul_of_nonneg_left h
    (show (0:ℝ) ≤ ((p:ℝ)+1) * (G.degree u : ℝ)^p by positivity)]

-- Transport the local Laplacian bound to the chosen observation time.
private lemma transfer (i p : ℕ) {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (J : SimpleGraph W) (R C : ℝ) (hr : 8 ≤ R)
    (hl : ∀ u, (∑ v ∈ G.neighborFinset u, ((G.degree u : ℝ) - G.degree v)) ≤ C)
    (hc : 2^i * C ≤ R^2/4)
    (h :
      let X := (lineStep^[i]) ⟨V,G⟩
      let Y := (lineStep^[i]) ⟨W,J⟩
      (∑ᶠ v : Y.1, (Nat.card (Y.2.neighborSet v) : ℝ)^(p+1)) <
      (∑ᶠ u : X.1, (Nat.card (X.2.neighborSet u) : ℝ)^(p+1)) -
      ((p:ℝ)+1)*R*(∑ᶠ u : X.1, (Nat.card (X.2.neighborSet u) : ℝ)^p)) :
    lineSeq ⟨W,J⟩ (i+(p+1)) < lineSeq ⟨V,G⟩ (i+(p+1)) := by
  induction i generalizing V W C with
  | zero =>
    rw [pow_zero,one_mul] at hc
    rw [Nat.zero_add]
    simp only [Function.iterate_zero_apply, finsum_eq_sum_of_fintype,
      natCard_neighborSet_eq_degree] at h
    exact compare_steps (p+1) G J R hr (fun u => (hl u).trans hc)
      (h.trans_le (shift_loss G p R))
  | succ i ih =>
    rw [pow_succ, mul_assoc] at hc
    simp only [Function.iterate_succ_apply] at h
    rw [show i.succ + (p+1) = (i+(p+1))+1 by omega]
    unfold lineSeq
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact ih G.lineGraph J.lineGraph (2*C) (lap_step G C hl) hc h

private lemma parameters (m n p : ℕ) (hn : 2^(m+20) ≤ n)
    (h : 8 * Nat.log 2 n + (p+1) = n) :
    (m + (8*Nat.log 2 n)*(8*Nat.log 2 n+2) ≤ p+1) ∧
    4*n^2*(p+1)*(8*2^(4*Nat.log 2 n)) ≤ 2^(8*Nat.log 2 n) ∧
    0 < 8 * Nat.log 2 n := by
  let k := Nat.log 2 n
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hlo : 2^k ≤ n := Nat.pow_log_le_self 2 hn0.ne'
  have hu : n < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hmk : m+20 ≤ k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn0.ne').mpr hn
  have hk : 20 ≤ k := by omega
  have sq : ∀ r : ℕ, 20 ≤ r → 100*r^2 ≤ 2^r := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => norm_num
    | succ r hr ih =>
      rw [pow_succ (2:ℕ) r]
      nlinarith only [ih, hr, Nat.mul_le_mul_right r hr]
  change 8*k + (p+1) = n at h
  change m + 8*k*(8*k+2) ≤ p+1 ∧ 4*n^2*(p+1)*(8*2^(4*k)) ≤ 2^(8*k) ∧ 0 < 8*k
  refine ⟨?_,?_,by omega⟩
  · nlinarith only [sq k hk,hlo,h,hmk,hk,Nat.mul_le_mul_right k hk]
  · have hp : p+1 ≤ 2^(k+1) := (show p+1 ≤ n by omega).trans hu.le
    calc
      _ ≤ 4*(2^(k+1))^2*2^(k+1)*(8*2^(4*k)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu.le 2)) hp)
      _ = 2^(7*k+8) := by
        rw [pow_succ (2:ℕ) k, show 7*k+8 = k+k+k+4*k+8 by omega]
        simp only [pow_add]
        ring
      _ ≤ _ := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega : 7*k+8 ≤ 8*k)

private lemma high_ratio {V : Type} [Fintype V] (x : V → ℝ) (p : ℕ) (M : ℝ)
    (hM : 0 < M) (hx : ∀ v, 0 ≤ x v) (hi : ∃ v, M ≤ x v)
    (hc : Fintype.card V ≤ 2^(p+1)) :
    M * (∑ v, x v^p) ≤ 4 * ∑ v, x v^(p+1) := by
  obtain ⟨w,hw⟩ := hi
  have hpeak : M^(p+1) ≤ ∑ v, x v^(p+1) := by
    refine (pow_le_pow_left₀ hM.le hw (p+1)).trans ?_
    exact single_le_sum (f := fun v => x v^(p+1))
      (fun v _ => pow_nonneg (hx v) _) (mem_univ w)
  have hcard : (Fintype.card V : ℝ) ≤ (2:ℝ)^(p+1) := by
    exact_mod_cast hc
  have hsmall : (Fintype.card V : ℝ) * (M * (M/2)^p) ≤ 2 * M^(p+1) := by
    refine (mul_le_mul_of_nonneg_right hcard (by positivity :
      0 ≤ M * (M/2)^p)).trans ?_
    rw [div_pow, pow_succ, pow_succ]
    exact le_of_eq (by field_simp)
  have point (v : V) : M * x v^p ≤ 2 * x v^(p+1) + M * (M/2)^p := by
    rcases le_total (x v) (M/2) with h|h
    · have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx v) h p) hM.le
      linarith only [h₁, pow_nonneg (hx v) (p+1)]
    · have h₁ := mul_le_mul_of_nonneg_right
        (show M ≤ 2 * x v by linarith only [h]) (pow_nonneg (hx v) p)
      rw [pow_succ]
      linarith only [h₁, show 0 ≤ M * (M/2)^p by positivity]
  calc
    _ = ∑ v, M * x v^p := mul_sum _ _ _
    _ ≤ ∑ v, (2 * x v^(p+1) + M * (M/2)^p) := sum_le_sum fun v _ => point v
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      linarith only [hsmall, hpeak]

private lemma shared {V : Type} (G : SimpleGraph V) {x y u v t : V}
    (h : G.Adj x y) (g : G.Adj u v)
    (ne : s(x,y) ≠ s(u,v)) (ht : t = x ∨ t = y) (ht' : t = u ∨ t = v) :
    G.lineGraph.Adj ⟨s(x,y),h⟩ ⟨s(u,v),g⟩ := by
  exact lineGraph_adj_iff_exists.mpr ⟨fun k => ne (congrArg Subtype.val k), t,
    Sym2.mem_iff.mpr ht, Sym2.mem_iff.mpr ht'⟩

private lemma triangle_start {V : Type} [Fintype V] (G : SimpleGraph V) (e : V)
    (ge : G.degree e = 4) (gn : ∀ x, G.Adj e x → G.degree x = 3) :
    ∃ a b c, G.lineGraph.Adj a b ∧ G.lineGraph.Adj b c ∧ G.lineGraph.Adj c a ∧
      2+(2:ℝ)^1 ≤ G.lineGraph.degree a ∧ 2+(2:ℝ)^1 ≤ G.lineGraph.degree b ∧
      2+(2:ℝ)^1 ≤ G.lineGraph.degree c := by
  let s₀ := G.neighborFinset e
  have hc : s₀.card = 4 := (G.card_neighborFinset_eq_degree e).trans ge
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s₀.card by omega)
  have hx' := card_erase_of_mem hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (s₀.erase x).card by omega)
  have hy' := card_erase_of_mem hy
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((s₀.erase x).erase y).card by omega)
  obtain ⟨hyx,hy⟩ := mem_erase.mp hy
  obtain ⟨hzy,hz⟩ := mem_erase.mp hz
  obtain ⟨hzx,hz⟩ := mem_erase.mp hz
  have a := (G.mem_neighborFinset e x).mp hx
  have b := (G.mem_neighborFinset e y).mp hy
  have c := (G.mem_neighborFinset e z).mp hz
  have pair {u v : V} (h : G.Adj e u) (g : G.Adj e v) (ne : u ≠ v) :
      G.lineGraph.Adj ⟨s(e,u),h⟩ ⟨s(e,v),g⟩ := by
    apply shared G (t := e) h g _ (.inl rfl) (.inl rfl)
    rw [Ne, Sym2.eq_iff]
    exact fun k => k.elim (fun j => ne j.2) (fun j => g.ne j.1)
  have high {u : V} (h : G.Adj e u) :
      2+(2:ℝ)^1 ≤ G.lineGraph.degree ⟨s(e,u),h⟩ := by
    rw [lineGraph_degree_real G h,ge,gn u h]
    norm_num
  exact ⟨_,_,_,pair a b hyx.symm,pair b c hzy.symm,pair c a hzx,high a,high b,high c⟩

private lemma triangle_next {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (h : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      2+(2:ℝ)^k ≤ G.degree a ∧ 2+(2:ℝ)^k ≤ G.degree b ∧ 2+(2:ℝ)^k ≤ G.degree c) :
    ∃ a b c, G.lineGraph.Adj a b ∧ G.lineGraph.Adj b c ∧ G.lineGraph.Adj c a ∧
      2+(2:ℝ)^(k+1) ≤ G.lineGraph.degree a ∧ 2+(2:ℝ)^(k+1) ≤ G.lineGraph.degree b ∧
      2+(2:ℝ)^(k+1) ≤ G.lineGraph.degree c := by
  obtain ⟨a,b,c,ab,bc,ca,ha,hb,hc⟩ := h
  have pair {u v w : V} (h : G.Adj u v) (g : G.Adj v w) (r : G.Adj w u) :
      G.lineGraph.Adj ⟨s(u,v),h⟩ ⟨s(v,w),g⟩ := by
    apply shared G (t := v) h g _ (.inr rfl) (.inl rfl)
    rw [Ne, Sym2.eq_iff]
    exact fun k => k.elim (fun j => h.ne j.1) (fun j => r.ne j.1.symm)
  have high {u v : V} (h : G.Adj u v)
      (hu : 2+(2:ℝ)^k ≤ G.degree u) (hv : 2+(2:ℝ)^k ≤ G.degree v) :
      2+(2:ℝ)^(k+1) ≤ G.lineGraph.degree ⟨s(u,v),h⟩ := by
    rw [lineGraph_degree_real G h, pow_succ]
    linarith
  exact ⟨_,_,_,pair ab bc ca,pair bc ca ab,pair ca ab bc,
    high ab ha hb,high bc hb hc,high ca hc ha⟩

private lemma card_next {V : Type} [Fintype V] (G : SimpleGraph V) (k m : ℕ)
    (hc : Fintype.card V ≤ 2^(m+k*(k+2)))
    (hd : ∀ x, G.degree x ≤ 2+2^(k+1)) :
    Fintype.card G.edgeSet ≤ 2^(m+(k+1)*(k+1+2)) := by
  have a := edgeSum_le_real G (fun _ => (1:ℝ)) (fun _ => (1:ℝ))
    (fun _ _ _ => by norm_num)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at a
  have b : (Fintype.card G.edgeSet : ℝ) ≤
      ∑ _x : V, ((2:ℝ)+2^(k+1)) :=
    a.trans (sum_le_sum fun x _ => by exact_mod_cast hd x)
  rw [sum_const,card_univ,nsmul_eq_mul] at b
  have t : Fintype.card G.edgeSet ≤ Fintype.card V * (2+2^(k+1)) := by exact_mod_cast b
  have c : 2 + 2^(k+1) ≤ (2:ℕ)^(k+2) := by
    have z : 1 ≤ (2:ℕ)^k := one_le_pow₀ (by decide)
    rw [pow_succ 2 (k+1),pow_succ 2 k]
    omega
  apply t.trans
  refine (Nat.mul_le_mul hc c).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by decide) (by nlinarith)

private lemma ratio_iter (i k m p : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc : Fintype.card V ≤ 2^(m+k*(k+2)))
    (hd : ∀ x, G.degree x ≤ 2+2^(k+1))
    (ht : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      2+(2:ℝ)^k ≤ G.degree a ∧ 2+(2:ℝ)^k ≤ G.degree b ∧ 2+(2:ℝ)^k ≤ G.degree c)
    (hb : m+(k+i)*(k+i+2) ≤ p+1) :
    let X := (lineStep^[i]) ⟨V,G⟩
    (2:ℝ)^(k+i) * (∑ᶠ v : X.1, (Nat.card (X.2.neighborSet v) : ℝ)^p) ≤
      4 * ∑ᶠ v : X.1, (Nat.card (X.2.neighborSet v) : ℝ)^(p+1) := by
  induction i generalizing k V with
  | zero =>
    simp only [Nat.add_zero,Function.iterate_zero_apply,finsum_eq_sum_of_fintype,
      natCard_neighborSet_eq_degree]
    obtain ⟨a,_,_,_,_,_,ha,_⟩ := ht
    exact high_ratio (fun v => (G.degree v : ℝ)) p _ (by positivity)
      (fun v => Nat.cast_nonneg _) ⟨a,by linarith only [ha]⟩
      (hc.trans (pow_le_pow_right₀ (by decide) hb))
  | succ i ih =>
    have hnext (x : G.edgeSet) : G.lineGraph.degree x ≤ 2+2^(k+1+1) := by
      rcases x with ⟨⟨u,v⟩,a⟩
      have hd' (y : V) : (G.degree y : ℝ) ≤ 2+2^(k+1) := by exact_mod_cast hd y
      have h : (G.lineGraph.degree ⟨s(u,v),a⟩ : ℝ) ≤ 2+2^(k+1+1) := by
        rw [lineGraph_degree_real G (show G.Adj u v from a),pow_succ (2:ℝ) (k+1)]
        linarith only [hd' u, hd' v]
      exact_mod_cast h
    rw [show k+i.succ = k+1+i by omega] at hb
    simp only [Function.iterate_succ_apply,show k+i.succ = k+1+i by omega]
    exact ih (k+1) G.lineGraph (card_next G k m hc hd) hnext (triangle_next G k ht) hb

private lemma loss_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (e : V) (ge : G.degree e = 4) (gx : ∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3)
    (gn : ∀ x, G.Adj e x → G.degree x = 3) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let j := 8 * Nat.log 2 n
      let X := (lineStep^[j]) ⟨V,G⟩
      ∀ p : ℕ, j + (p+1) = n →
        (n:ℝ)^2 * (p+1:ℝ) * (8 * 2^(4 * Nat.log 2 n)) *
          (∑ᶠ v : X.1, (Nat.card (X.2.neighborSet v) : ℝ)^p) ≤
        ∑ᶠ v : X.1, (Nat.card (X.2.neighborSet v) : ℝ)^(p+1) := by
  let m := Fintype.card G.edgeSet
  refine ⟨2^(m+20),?_⟩
  intro n hn
  dsimp only
  intro p hp
  obtain ⟨hb,ha,hj⟩ := parameters m n p hn hp
  have hcap (x : V) : G.degree x ≤ 4 := by
    by_cases h : x = e
    · exact le_of_eq (h ▸ ge)
    · rcases gx x h with h'|h' <;> omega
  have hd : ∀ x, G.lineGraph.degree x ≤ 2+2^(1+1) := by
    rintro ⟨⟨u,v⟩,a⟩
    have hi : (G.lineGraph.degree ⟨s(u,v),a⟩ : ℝ) ≤ 6 := by
      rw [lineGraph_degree_real G (show G.Adj u v from a)]
      have hu : (G.degree u : ℝ) ≤ 4 := by exact_mod_cast hcap u
      have hv : (G.degree v : ℝ) ≤ 4 := by exact_mod_cast hcap v
      linarith
    norm_num
    exact_mod_cast hi
  have hc : Fintype.card G.edgeSet ≤ 2^(m+1*(1+2)) := by
    have h : m < 2^m := Nat.lt_two_pow_self
    exact h.le.trans (pow_le_pow_right₀ (by decide) (by omega))
  have fac : 4*(n:ℝ)^2*(p+1)*(8*2^(4*Nat.log 2 n)) ≤ (2:ℝ)^(8*Nat.log 2 n) := by
    exact_mod_cast ha
  obtain ⟨i,he⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [he] at hb fac ⊢
  rw [show i.succ = 1+i by omega] at hb
  have w := ratio_iter i 1 m p G.lineGraph hc hd (triangle_start G e ge gn) hb
  rw [show 1+i = i.succ by omega] at w
  simp only [Function.iterate_succ_apply]
  let X := (lineStep^[i]) ⟨G.edgeSet,G.lineGraph⟩
  let s := ∑ᶠ v : X.1, (Nat.card (X.2.neighborSet v) : ℝ)^p
  let t := ∑ᶠ v : X.1, (Nat.card (X.2.neighborSet v) : ℝ)^(p+1)
  have hn' : 0 ≤ s := finsum_nonneg (fun v => by positivity)
  change (2:ℝ)^i.succ * s ≤ 4*t at w
  change (n:ℝ)^2 * (p+1:ℝ) * (8 * 2^(4 * Nat.log 2 n)) * s ≤ t
  linarith only [mul_le_mul_of_nonneg_right fac hn', w]

private lemma combine (x y z R n p : ℝ) (hn : 0 < n)
    (hs : n^2 * y < (n^2 - 1) * x) (hl : n^2 * (p+1) * R * z ≤ x) :
    y < x - (p+1)*R*z := by
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ n^2 by positivity)
  linarith only [hs,hl]

theorem main : H1 → H2 → OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro h₁ h₂ V W _ _ G J ig _ e f ge gx gn jf jx jn gc jc eq7 lt12
  have selected := (if h : ((univ.filter (fun w : G.lineGraph.edgeSet => G.lineGraph.lineGraph.degree w = 7)).card : ℤ) = 8
      then h₁ V W G J e f ge gx gn jf jx jn gc jc eq7 lt12 h
      else h₂ V W G J e f ge gx gn jf jx jn gc jc eq7 lt12 h)
  obtain ⟨N,hN⟩ := selected
  have hdec : ig = (fun a b => Classical.propDecidable (G.Adj a b)) := Subsingleton.elim _ _
  subst ig
  obtain ⟨M,hM⟩ := loss_bound G e ge gx gn
  have hcap (x : V) : (G.degree x : ℝ) ≤ 4 := by
    by_cases he : x = e
    · rw [he, ge]; norm_num
    · rcases gx x he with hx|hx <;> rw [hx] <;> norm_num
  have hl (u : V) : (∑ v ∈ G.neighborFinset u, ((G.degree u : ℝ) - G.degree v)) ≤ 16 := by
    calc
      _ ≤ ∑ _v ∈ G.neighborFinset u, (4:ℝ) :=
        sum_le_sum fun v _ => (sub_le_self _ (Nat.cast_nonneg _)).trans (hcap u)
      _ ≤ 16 := by
        rw [sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
        linarith only [hcap u]
  refine ⟨N+M+1,?_⟩
  intro n hn
  obtain ⟨p,heq,hs⟩ := hN n (by omega)
  have hb := hM n (by omega) p heq
  let i := 8 * Nat.log 2 n
  let R := 8 * (2:ℝ)^(4 * Nat.log 2 n)
  have hr : 8 ≤ R := by
    unfold R
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  have hc : (2:ℝ)^i * 16 ≤ R^2/4 := by
    unfold i R
    rw [mul_pow, ← pow_mul, show 4 * Nat.log 2 n * 2 = 8 * Nat.log 2 n by omega]
    exact le_of_eq (by ring)
  have hm := combine _ _ _ R (n:ℝ) (p:ℝ)
    (by exact_mod_cast (show 0 < n by omega)) hs hb
  have res := transfer i p G J R 16 hr hl hc hm
  change i + (p+1) = n at heq
  rw [heq] at res
  exact res

end

end OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
