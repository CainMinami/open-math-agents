import OMAReductions.R_arxiv_2303_12046_R3
import Mathlib

-- Reduction arxiv-2303.12046.R3.H2.R1 of step arxiv-2303.12046.R3.H2
-- Credit: @Rahpaka

namespace OMA.R_arxiv_2303_12046_R3_H2_R1

-- Source: https://arxiv.org/abs/2303.12046, Conjecture 1.3.
-- Forests are settled deterministically below by vertex deletion.
open SimpleGraph Filter Set OMA.S_arxiv_2303_12046
open scoped Classical Topology

/-- The bipartite case with a nonempty 2-core. -/
def H1 : Prop :=
  ∀ (d : ℕ) (F : SimpleGraph (Fin d)),
    (∃ T : Set (Fin d), T.Nonempty ∧
      ∀ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, F.Adj x y ∧ F.Adj x z ∧ y ≠ z) →
    (∃ c : Fin d → Bool, ∀ x y, F.Adj x y → c x ≠ c y) →
    ∀ p : ℝ, 0 < p → p < 1 → ∃ C : ℕ, Tendsto
      (fun n : ℕ => prob n p {G | sat F G ≤ C*n}) atTop (𝓝 1)

/-- In the remaining nonbipartite case it suffices to block all
but linearly many host edges with a single free seed. -/
def H2 : Prop :=
  ∀ (d : ℕ) (F : SimpleGraph (Fin d)),
    (∃ T : Set (Fin d), T.Nonempty ∧
      ∀ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, F.Adj x y ∧ F.Adj x z ∧ y ≠ z) →
    ¬ (∃ c : Fin d → Bool, ∀ x y, F.Adj x y → c x ≠ c y) →
    ¬ (∃ (k : ℕ) (A B : Set (Fin d)) (u v : Fin k ↪ Fin d),
    2 ≤ k ∧ 3 ≤ A.ncard ∧ 3 ≤ B.ncard ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
    F.IsClique A ∧ F.IsClique B ∧ (∀ r, u r ∈ A ∧ v r ∈ B) ∧
    (∀ x ∈ A, ∀ y ∈ B, F.Adj x y ↔ ∃ r, u r = x ∧ v r = y)) →
    (∃ u v, F.Adj u v ∧ ∀ w, ¬ (F.Adj u w ∧ F.Adj v w)) →
    ∀ p : ℝ, 0 < p → p < 1 → ∃ C : ℕ, Tendsto
      (fun n : ℕ => prob n p {G | ∃ S E : SimpleGraph (Fin n),
        S ≤ G ∧ ¬ F ⊑ S ∧ E.edgeSet.ncard ≤ C*n ∧
        ∀ x y, G.Adj x y → ¬ E.Adj x y → F ⊑ (S ⊔ edge x y)}) atTop (𝓝 1)

/-- Delete a leaf or isolated vertex, embed the rest, and select an
unused neighbor in the host core. The partial map is injective only
on the vertices currently being embedded. -/
lemma embed_forest {d n : ℕ} {F : SimpleGraph (Fin d)} {G : SimpleGraph (Fin n)}
    (hf : ¬ (∃ T : Set (Fin d), T.Nonempty ∧
      ∀ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, F.Adj x y ∧ F.Adj x z ∧ y ≠ z))
    (U : Set (Fin n)) (hu : U.Nonempty)
    (degree : ∀ v ∈ U, d ≤ {w ∈ U | G.Adj v w}.ncard) : F ⊑ G := by
  have aux (m : ℕ) (T : Set (Fin d)) (hcard : T.ncard = m) :
      ∃ f : Fin d → Fin n, InjOn f T ∧ MapsTo f T U ∧
        ∀ x ∈ T, ∀ y ∈ T, F.Adj x y → G.Adj (f x) (f y) := by
    induction m using Nat.strong_induction_on generalizing T with
    | h m ih =>
      by_cases ht : T.Nonempty
      · have rem : ∃ v ∈ T, ∀ y ∈ T, ∀ z ∈ T, F.Adj v y → F.Adj v z → y = z := by
          by_contra! h
          exact hf ⟨T,ht,h⟩
        obtain ⟨v,hv,leaf⟩ := rem
        let S := T \ {v}
        have hs : S.ncard+1 = T.ncard := ncard_sdiff_singleton_add_one hv
        obtain ⟨f,inj,maps,adj⟩ := ih S.ncard (by omega) S rfl
        have prev : ∃ w ∈ U, ∀ y ∈ S, F.Adj v y → f y = w := by
          by_cases h : ∃ y ∈ S, F.Adj v y
          · obtain ⟨y,hy,hvy⟩ := h
            exact ⟨f y,maps hy,fun z hz hvz => congrArg f (leaf z hz.1 y hy.1 hvz hvy)⟩
          · obtain ⟨w,hw⟩ := hu
            exact ⟨w,hw,fun y hy hvy => (h ⟨y,hy,hvy⟩).elim⟩
        obtain ⟨w,hw,prior⟩ := prev
        have fresh : ∃ b ∈ U, G.Adj w b ∧ b ∉ f '' S := by
          by_contra! h
          have sub : {b ∈ U | G.Adj w b} ⊆ f '' S := fun b hb => h b hb.1 hb.2
          have h1 := (degree w hw).trans ((ncard_le_ncard sub).trans (ncard_image_le (f := f) (s := S)))
          have h2 := ncard_le_ncard (subset_univ T)
          simp at h2
          omega
        obtain ⟨b,hb,hwb,fb⟩ := fresh
        let g : Fin d → Fin n := fun x => if x = v then b else f x
        have rest (x : Fin d) (hx : x ∈ T) (hne : x ≠ v) : x ∈ S ∧ g x = f x :=
          ⟨⟨hx,hne⟩,if_neg hne⟩
        have gv : g v = b := if_pos rfl
        refine ⟨g,?_,?_,?_⟩
        · intro x hx y hy he
          by_cases h : x = v
          · subst x
            by_contra hne
            obtain ⟨hys,hyf⟩ := rest y hy (Ne.symm hne)
            exact fb ⟨y,hys,hyf.symm.trans (he.symm.trans gv)⟩
          obtain ⟨hxs,hxf⟩ := rest x hx h
          by_cases h' : y = v
          · subst y
            exact (fb ⟨x,hxs,hxf.symm.trans (he.trans gv)⟩).elim
          obtain ⟨hys,hyf⟩ := rest y hy h'
          exact inj hxs hys (hxf.symm.trans (he.trans hyf))
        · intro x hx
          by_cases h : x = v
          · rwa [h,gv]
          obtain ⟨hxs,hxf⟩ := rest x hx h
          rw [hxf]
          exact maps hxs
        · intro x hx y hy hxy
          by_cases h : x = v
          · subst x
            obtain ⟨hys,hyf⟩ := rest y hy hxy.ne.symm
            rw [gv,hyf,prior y hys hxy]
            exact hwb.symm
          obtain ⟨hxs,hxf⟩ := rest x hx h
          by_cases h' : y = v
          · subst y
            rw [gv,hxf,prior x hxs hxy.symm]
            exact hwb
          obtain ⟨hys,hyf⟩ := rest y hy h'
          rw [hxf,hyf]
          exact adj x hxs y hys hxy
      · obtain ⟨u,_⟩ := hu
        rw [not_nonempty_iff_eq_empty.mp ht]
        exact ⟨fun _ => u,by simp,by simp [MapsTo],by simp⟩
  obtain ⟨f,hi,_,ha⟩ := aux _ univ rfl
  exact isContained_iff_exists_le_comap.mpr ⟨⟨f,injOn_univ.mp hi⟩,fun {x y} => ha x (mem_univ _) y (mem_univ _)⟩

/-- Delete a low-degree vertex, charging incident edges just once. -/
lemma sparse {n : ℕ} {G : SimpleGraph (Fin n)} (d : ℕ)
    (low : ∀ U : Set (Fin n), U.Nonempty → ∃ x ∈ U, {y ∈ U | G.Adj x y}.ncard < d) :
    G.edgeSet.ncard ≤ d * n := by
  let E := fun U : Set (Fin n) =>
    {e : Sym2 (Fin n) | ∃ x ∈ U, ∃ y ∈ U, G.Adj x y ∧ e = s(x,y)}
  have aux (m : ℕ) (U : Set (Fin n)) (hm : U.ncard = m) : (E U).ncard ≤ d * m := by
    induction m using Nat.strong_induction_on generalizing U with
    | h m ih =>
      by_cases hu : U.Nonempty
      · obtain ⟨x,hx,bound⟩ := low U hu
        let V := U \ {x}
        let N := {y ∈ U | G.Adj x y}
        have hV : V.ncard + 1 = U.ncard := ncard_sdiff_singleton_add_one hx
        have sub : E U ⊆ E V ∪ ((fun y => s(x,y)) '' N) := by
          rintro _ ⟨u,hu,v,hv,h,rfl⟩
          by_cases hux : u = x
          · subst u
            exact Or.inr ⟨v,⟨hv,h⟩,rfl⟩
          by_cases hvx : v = x
          · subst v
            exact Or.inr ⟨u,⟨hu,h.symm⟩,Sym2.eq_swap⟩
          exact Or.inl ⟨u,⟨hu,hux⟩,v,⟨hv,hvx⟩,h,rfl⟩
        have h1 := ih V.ncard (by omega) V rfl
        have h2 := (ncard_image_le (s := N) (f := fun y => s(x,y))).trans bound.le
        rw [← hm,← hV,Nat.mul_succ]
        exact ((ncard_le_ncard sub).trans (ncard_union_le _ _)).trans (Nat.add_le_add h1 h2)
      · simp [E,not_nonempty_iff_eq_empty.mp hu]
  have sub : G.edgeSet ⊆ E univ := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro he
      exact ⟨u,mem_univ _,v,mem_univ _,G.mem_edgeSet.mp he,rfl⟩
  simpa using (ncard_le_ncard sub).trans (aux _ univ rfl)

/-- Every maximal free graph works for a forest with at least one edge. -/
lemma forest_cost {n d : ℕ} {F : SimpleGraph (Fin d)} (G : SimpleGraph (Fin n))
    (hf : ¬ (∃ T : Set (Fin d), T.Nonempty ∧
      ∀ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, F.Adj x y ∧ F.Adj x z ∧ y ≠ z)) (he : ∃ x y, F.Adj x y) :
    sat F G ≤ d * n := by
  obtain ⟨x,y,hxy⟩ := he
  have emp : ¬ F ⊑ (⊥ : SimpleGraph (Fin n)) := by
    rintro ⟨c⟩
    exact c.toHom.map_rel hxy
  obtain ⟨W,_,hw⟩ := Finite.exists_le_maximal
    (p := fun W => W ≤ G ∧ ¬ F ⊑ W)
    (show (⊥ : SimpleGraph (Fin n)) ≤ G ∧ ¬ F ⊑ ⊥ from ⟨bot_le,emp⟩)
  refine le_trans (b := W.edgeSet.ncard) (Nat.sInf_le ?_) (sparse d ?_)
  · exact ⟨W,hw.1.1,hw.1.2,fun U hu hsub h => le_antisymm (hw.2 ⟨hu,h⟩ hsub) hsub,rfl⟩
  · intro U hu
    by_contra! high
    exact hw.1.2 (embed_forest hf U hu high)

-- Adapted from @PythonProgrammer77, Apache-2.0, https://github.com/lefttosolve2/open-math-agents/pull/398632
section
variable {n d : ℕ} {F : SimpleGraph (Fin d)} {S : SimpleGraph (Fin n)}
-- Adapted from @pmaster, certified_saturation (R1).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6726f79df78d459298508dbe57daec0167d4ab77/reductions/arxiv-2303.12046.R1.lean#L32-L75 (via LTS Wiki)
lemma cost {G E : SimpleGraph (Fin n)}
    (hS : S ≤ G) (free : ¬ F ⊑ S)
    (h : ∀ x y, G.Adj x y → ¬ E.Adj x y → F ⊑ (S ⊔ edge x y)) :
    sat F G ≤ E.edgeSet.ncard := by
  obtain ⟨W,hSW,hw⟩ := Finite.exists_le_maximal
    (p := fun W => W ≤ G ∧ ¬ F ⊑ W) (show S ≤ G ∧ ¬ F ⊑ S from ⟨hS,free⟩)
  have hWE : W ≤ E := by
    intro x y hxy
    by_contra hE
    exact hw.1.2 ((h x y (hw.1.1 hxy) hE).mono_right
      (sup_le hSW ((edge_le_iff _).2 (Or.inr hxy))))
  refine le_trans (b := W.edgeSet.ncard) (Nat.sInf_le ?_)
    (Set.ncard_le_ncard (edgeSet_mono hWE))
  exact ⟨W,hw.1.1,hw.1.2,fun U hu he hf => le_antisymm (hw.2 ⟨hu,hf⟩ he) he,rfl⟩

lemma prob_mono {p : ℝ} (hp : 0 < p) (hq : p < 1)
    {A B : Set (SimpleGraph (Fin n))} (h : A ⊆ B) : prob n p A ≤ prob n p B := by
  unfold prob
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.monotone_filter_right _ (fun _ _ ha => h ha)
  · intro G _ _
    exact mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (sub_nonneg.mpr hq.le) _)

/-- Expand over subsets of the non-diagonal unordered pairs. -/
lemma normalize (n : ℕ) (p : ℝ) : prob n p Set.univ = 1 := by
  let U := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have total : U.card = n.choose 2 := by
    simp only [U,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  have h : ∑ t ∈ U.powerset, p^t.card * (1-p)^(U \ t).card = 1 := by
    simpa using (Finset.prod_add (fun _ => p) (fun _ => 1-p) U).symm
  unfold prob
  refine Eq.trans ?_ h
  refine Finset.sum_bij (fun G _ => G.edgeFinset) (fun G _ =>
    Finset.mem_powerset.mpr (edgeFinset_mono le_top)) ?_ ?_ ?_
  · exact fun _ _ _ _ he => edgeFinset_inj.mp he
  · intro t ht
    refine ⟨fromEdgeSet (↑t : Set (Sym2 (Fin n))), by simp, ?_⟩
    have sub : (↑t : Set (Sym2 (Fin n))) ⊆ Sym2.diagSetᶜ := by
      rw [← edgeSet_top,← coe_edgeFinset]
      exact Finset.coe_subset.mpr (Finset.mem_powerset.mp ht)
    apply Finset.coe_injective
    rw [coe_edgeFinset,edgeSet_fromEdgeSet]
    exact Set.ext fun _ => ⟨fun hh => hh.1,fun hh => ⟨hh,sub hh⟩⟩
  · intro G _
    have sub : G.edgeFinset ⊆ U := edgeFinset_mono le_top
    rw [Finset.card_sdiff_of_subset sub,total,edgeFinset_card,Set.fintypeCard_eq_ncard]


end


theorem main : H1 → H2 → OMA.R_arxiv_2303_12046_R3.H2 := by
  intro bip seed d F hexc he p hp hq
  by_cases core : (∃ T : Set (Fin d), T.Nonempty ∧
      ∀ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, F.Adj x y ∧ F.Adj x z ∧ y ≠ z)
  · by_cases hb : ∃ c : Fin d → Bool, ∀ x y, F.Adj x y → c x ≠ c y
    · exact bip d F core hb p hp hq
    obtain ⟨C,hC⟩ := seed d F core hb hexc he p hp hq
    refine ⟨C,hC.squeeze (tendsto_const_nhds (x := (1:ℝ))) ?_ ?_⟩
    · intro n
      apply prob_mono hp hq
      rintro G ⟨S,E,hS,hfree,hsp,hblock⟩
      exact (cost hS hfree hblock).trans hsp
    · intro n
      exact (prob_mono hp hq (Set.subset_univ _)).trans (normalize n p).le
  · obtain ⟨x,y,hxy,_⟩ := he
    refine ⟨d,?_⟩
    have hprob (n : ℕ) : prob n p {G | sat F G ≤ d * n} = 1 := by
      have all : {G : SimpleGraph (Fin n) | sat F G ≤ d * n} = Set.univ :=
        eq_univ_of_forall (fun G => forest_cost G core ⟨x,y,hxy⟩)
      rw [all,normalize]
    simp_rw [hprob]
    exact tendsto_const_nhds

end OMA.R_arxiv_2303_12046_R3_H2_R1
