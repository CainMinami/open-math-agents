import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1

-- Credit: @drdedge. Uses the smooth-support objective of @Zihanbubu, OMA #421832.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/421832
-- Source: https://arxiv.org/html/2311.04714#S2 (Kollár and Voisin, Corollary 2.7)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400606

/-!
# Smooth representatives from rank-drop loci

H1 asks for the rational Chern class step. The constant rank matrix
presents a bundle of rank d+t-k. The t sections of its twist have
dependence locus of expected codimension d+1-k. A representing cycle
may vary with the sections, but its ambient class must stay fixed on
an open parameter set.

H2 is geometric. Generic sections should meet the first rank-drop
stratum transversally and miss the next one, of codimension
2*(d+2-k) greater than the ambient dimension. H3 is the connected
component form of Chow's theorem, as in SmallHodge.Chow.smooth_piece
of @William7743 in #400606.

The chain argument below separates the components without any
assumption of connectedness on the general rank-drop locus.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1

open OMA.S_wp_hodge_conjecture Set Submodule

def H1 : Prop :=
  ∀ n d X, SmoothProj n (d+2) X → ∀ k, 2*(k+1) ≤ d →
  ∀ m e Z, e ≤ k+1 → SmoothProj m e Z →
  ∀ F : C(HSpace m,HSpace n), MapsTo F Z X →
  (∃ S : Set (Fin (n+1) → Fin (m+1)),
    ∀ z : HChartSpace (m+1), z ≠ 0 → projPt z ∈ Z →
      (∃ l ∈ S, z ∘ l ≠ 0) ∧ ∀ l ∈ S, z ∘ l ≠ 0 → projPt (z ∘ l) = F (projPt z)) →
  let B := span ℚ {c : Chain (2*(k+1)) (HSpace n) | ∃ b, ChainIn X b ∧ boundary (2*(k+1)) b = c}
  ∀ u : Chain (2*(k+1)) (HSpace m), ChainIn Z u → IsSmoothChain u → IsCycle u →
  Finsupp.mapDomain (fun s : Simplex (2*(k+1)) (HSpace m) => F.comp s) u ∈
  B ⊔ span ℚ {a : Chain (2*(k+1)) (HSpace n) |
    ∃ (p q t l : ℕ) (M : Fin p → Fin q → MvPolynomial (Fin (n+1)) ℂ),
    let A := fun z => Matrix.of fun i j => MvPolynomial.eval z (M i j)
    0 < t ∧ (∀ i j, (M i j).IsHomogeneous (l+1)) ∧
    (∀ z, z ≠ 0 → projPt z ∈ X → (A z).rank + k = d + t) ∧
    ∃ U : Set (HChartSpace (n+1) →L[ℂ] HChartSpace t →L[ℂ] HChartSpace q),
      IsOpen U ∧ U.Nonempty ∧
    ∀ T ∈ U,
      let W := {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
        (A z * Matrix.of (fun i j => T z (Pi.single j 1) i)).rank < t}
      ∃ v, ChainIn W v ∧ IsCycle v ∧ a-v ∈ B}


def H2 : Prop :=
  ∀ n d X, SmoothProj n (d+2) X → ∀ k, 2*(k+1) ≤ d →
  ∀ (p q t l : ℕ) (M : Fin p → Fin q → MvPolynomial (Fin (n+1)) ℂ),
    let A := fun z => Matrix.of fun i j => MvPolynomial.eval z (M i j)
    0 < t → (∀ i j, (M i j).IsHomogeneous (l+1)) →
    (∀ z, z ≠ 0 → projPt z ∈ X → (A z).rank + k = d + t) →
    ∀ U : Set (HChartSpace (n+1) →L[ℂ] HChartSpace t →L[ℂ] HChartSpace q),
      IsOpen U → U.Nonempty →
    ∃ T ∈ U,
    let W := {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
      (A z * Matrix.of (fun i j => T z (Pi.single j 1) i)).rank < t}
    IsCompact W ∧ ∀ x ∈ W,
      ∃ (V : Set (HChartSpace (k+1))) (O : Set (HSpace n))
        (g : HChartSpace (k+1) → HChartSpace (n+1)) (h : HSpace n → HChartSpace (k+1)),
        HolLiftInto W V g ∧ IsOpen O ∧ x ∈ O ∧
        (fun u => projPt (g u)) '' V = W ∩ O ∧
        ContinuousOn h (W ∩ O) ∧ (∀ u ∈ V, h (projPt (g u)) = u) ∧
        ∀ u ∈ V, Function.Injective (fderiv ℝ (fun y => projPt (g y)) u)

def H3 : Prop :=
  ∀ n j (W : Set (HSpace n)), IsCompact W →
    (∀ x ∈ W, ∃ (V : Set (HChartSpace j)) (O : Set (HSpace n))
      (g : HChartSpace j → HChartSpace (n+1)) (h : HSpace n → HChartSpace j),
      HolLiftInto W V g ∧ IsOpen O ∧ x ∈ O ∧
      (fun u => projPt (g u)) '' V = W ∩ O ∧
      ContinuousOn h (W ∩ O) ∧ (∀ u ∈ V, h (projPt (g u)) = u) ∧
      ∀ u ∈ V, Function.Injective (fderiv ℝ (fun y => projPt (g y)) u)) →
    ∀ x ∈ W, SmoothProj n j (connectedComponentIn W x)


/-- Every face has the component of its parent simplex. Only finitely many
components meet the chain, even without a global finiteness hypothesis. -/
lemma component_split {n k j : ℕ} {X S : Set (HSpace n)}
    (sub : S ⊆ X) (hs : ∀ x ∈ S, SmoothProj n j (connectedComponentIn S x))
    (c : Chain k (HSpace n)) (hc : ChainIn S c) (zc : IsCycle c) :
    c ∈ span ℚ {a : Chain k (HSpace n) |
      ∃ W ⊆ X, SmoothProj n j W ∧ ChainIn W a ∧ IsCycle a} := by
  classical
  let pt := fun r => Classical.choice (inferInstance : Nonempty (BarySimplex r))
  let tag := fun r (s : Simplex r (HSpace n)) => connectedComponentIn S (s (pt r))
  have hit (r) (s : Simplex r (HSpace n)) (h : ∀ t, s t ∈ S) (t) :
      s t ∈ tag r s := by
    have con : IsPreconnected (Set.range s) := isPreconnected_range s.continuous
    exact con.subset_connectedComponentIn (mem_range_self (pt r))
      (range_subset_iff.mpr h) (mem_range_self t)
  let P := fun (C : Set (HSpace n)) r => (show Chain r (HSpace n) →ₗ[ℚ] Chain r (HSpace n) from
    { toFun := fun a => a.filter (fun s => tag r s = C)
      map_add' := fun _ _ => Finsupp.filter_add
      map_smul' := fun _ _ => Finsupp.filter_smul })
  have applyP (C) (r) (a : Chain r (HSpace n)) (s) :
      P C r a s = if tag r s = C then a s else 0 := by rfl
  have singleP (C) (r) (s : Simplex r (HSpace n)) (q : ℚ) :
      P C r (Finsupp.single s q) = if tag r s = C then Finsupp.single s q else 0 := by
    change Finsupp.filter (fun s => tag r s = C) (Finsupp.single s q) = _
    split
    · apply Finsupp.filter_single_of_pos; assumption
    · apply Finsupp.filter_single_of_neg; assumption
  have cycle (C) : IsCycle (P C k c) := by
    cases k with
    | zero => trivial
    | succ r =>
      change boundary r (P C _ c) = 0
      change boundary r c = 0 at zc
      suffices boundary r (P C _ c) = P C _ (boundary r c) by rw [this,zc,map_zero]
      rw [← Finsupp.sum_single c,Finsupp.sum,map_sum,map_sum,map_sum,map_sum]
      refine Finset.sum_congr rfl fun s h => ?_
      have same (i : Fin (r+2)) : tag r (simplexFace s i) = tag (r+1) s :=
        (connectedComponentIn_eq (hit (r+1) s (hc s (Finsupp.mem_support_iff.mp h))
          (_root_.stdSimplex.map i.succAbove (pt r)))).symm
      rw [singleP]
      unfold boundary
      rw [Finsupp.linearCombination_single,map_smul,map_sum]
      by_cases e : tag (r+1) s = C
      · simp only [e,ite_true,Finsupp.linearCombination_single,singleP,same]
      · simp only [e,ite_false,map_zero,singleP,same,Finset.sum_const_zero,smul_zero]
  have eq : (∑ C ∈ c.support.image (tag k), P C k c) = c := by
    ext s
    rw [Finsupp.finsetSum_apply]
    by_cases h : c s = 0
    · simp [applyP,h]
    have mem : tag k s ∈ c.support.image (tag k) :=
      Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr h)
    simp [applyP,mem]
  rw [← eq]
  refine Submodule.sum_mem _ fun C h => Submodule.subset_span ?_
  obtain ⟨s,hs',rfl⟩ := Finset.mem_image.mp h
  refine ⟨tag k s,(connectedComponentIn_subset _ _).trans sub,
    hs _ (hc s (Finsupp.mem_support_iff.mp hs') (pt k)),?_,cycle _⟩
  intro t ht
  rw [applyP] at ht
  split at ht
  · rename_i e
    rw [← e]
    exact hit k t (hc t ht)
  · exact (ht rfl).elim

lemma map_generators {V : Type} [AddCommGroup V] [Module ℚ V]
    {B D : Submodule ℚ V} {S : Set V} {u : V}
    (hu : u ∈ B ⊔ span ℚ S) (move : ∀ a ∈ S, a ∈ B ⊔ D) :
    u ∈ B ⊔ D := by
  have incl : B ⊔ span ℚ S ≤ B ⊔ D :=
    sup_le le_sup_left (span_le.mpr fun _ ha => move _ ha)
  exact incl hu

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro move regular pieces
  unfold OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2
  intro n d X sm k low m e Z dim sz F into rows B u hu su zu
  have eq := move n d X sm k low m e Z dim sz F into rows u hu su zu
  refine map_generators eq ?_
  rintro a ⟨p,q,t,l,M,ht,hom,rk,U,op,ne,rep⟩
  obtain ⟨T,tU,cmp,charts⟩ := regular n d X sm k low p q t l M ht hom rk U op ne
  obtain ⟨v,hv,zv,b⟩ := rep T tU
  have gen := component_split (X:=X) (fun _ h => h.1) (pieces n (k+1) _ cmp charts) v hv zv
  exact Submodule.mem_sup.mpr ⟨a-v,b,v,gen,sub_add_cancel a v⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
