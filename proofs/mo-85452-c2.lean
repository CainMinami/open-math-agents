import OMAStatements.S_mo_85452_c2

open MeasureTheory WithLp OMA.S_mo_85452_c2

namespace CoreProof

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {T G B : Submodule ℂ (E × E)}

private theorem anti (h : T ≤ G) : G.adjoint ≤ T.adjoint := by
  intro x hx
  exact (T.mem_adjoint_iff x).mpr fun u v huv =>
    (G.mem_adjoint_iff x).mp hx u v (h huv)

private theorem flipAdj (h : T ≤ G.adjoint) : G ≤ T.adjoint := by
  intro x hx
  refine (T.mem_adjoint_iff x).mpr ?_
  intro u v huv
  have e := sub_eq_zero.mp ((G.mem_adjoint_iff _).mp (h huv) x.1 x.2 hx)
  change inner ℂ x.2 u = inner ℂ x.1 v at e
  rw [sub_eq_zero, ← inner_conj_symm, ← e, inner_conj_symm]

private theorem adjSup : (T ⊔ B).adjoint = T.adjoint ⊓ B.adjoint := by
  apply le_antisymm (le_inf (anti le_sup_left) (anti le_sup_right))
  apply flipAdj
  exact sup_le (flipAdj inf_le_left) (flipAdj inf_le_right)

private theorem closedAdj (T : Submodule ℂ (E × E)) :
    IsClosed (T.adjoint : Set (E × E)) := by
  simp only [Submodule.adjoint, Submodule.map_coe]
  rw [LinearEquiv.coe_coe, LinearEquiv.image_eq_preimage_symm]
  exact (Submodule.isClosed_orthogonal _).preimage (WithLp.prod_continuous_toLp _ _ _)

private theorem closeAdj (T : Submodule ℂ (E × E)) :
    T.topologicalClosure.adjoint = T.adjoint := by
  apply le_antisymm (anti T.le_topologicalClosure)
  exact flipAdj (T.topologicalClosure_minimal (flipAdj le_rfl) (closedAdj _))

private theorem splitPair [CompleteSpace E] (T : Submodule ℂ (E × E)) (x : E × E) :
    ∃ p ∈ T.topologicalClosure, ((x - p).2, -(x - p).1) ∈ T.adjoint := by
  let K := T.topologicalClosure.comap (WithLp.linearEquiv 2 ℂ (E × E)).toLinearMap
  have hc : IsClosed (K : Set (WithLp 2 (E × E))) :=
    T.isClosed_topologicalClosure.preimage (WithLp.prod_continuous_ofLp 2 E E)
  let : CompleteSpace K := hc.completeSpace_coe
  let y := K.starProjection (toLp 2 x)
  refine ⟨y.ofLp, K.starProjection_apply_mem _, (T.mem_adjoint_iff _).mpr ?_⟩
  intro u v huv
  have ht : toLp 2 (u,v) ∈ K := T.le_topologicalClosure huv
  have he := Submodule.sub_starProjection_mem_orthogonal (K := K) (toLp 2 x) _ ht
  rw [WithLp.prod_inner_apply] at he
  change inner ℂ u (x - y.ofLp).1 + inner ℂ v (x - y.ofLp).2 = 0 at he
  change inner ℂ v (x - y.ofLp).2 - inner ℂ u (-(x - y.ofLp).1) = 0
  rw [inner_neg_right, sub_neg_eq_add, add_comm, he]

variable {d : ℕ} {a : Point d → ℝ}

private theorem test_le {L : Space d →ₗ.[ℂ] Space d} (h : ExtendsDivergence a L) :
    tests a ≤ L.graph := by
  apply Submodule.span_le.mpr
  rintro p ⟨f, hf, hc, hp⟩
  obtain ⟨q, hq, hr⟩ := h f hf hc
  have e : p = q := Prod.ext (Lp.ext (hp.1.trans hr.1.symm)) (Lp.ext (hp.2.trans hr.2.symm))
  exact e.symm ▸ hq

private theorem decompose {M : Submodule ℂ (Pairs d)}
    (h : (tests a).topologicalClosure ≤ M) (k : M ≤ (tests a).adjoint) :
    M ≤ (tests a).topologicalClosure ⊔ (defect a ⊓ M) := by
  intro x hx
  obtain ⟨p, hp, hr⟩ := splitPair (tests a) x
  have hm := M.sub_mem hx (h hp)
  exact Submodule.mem_sup.mpr ⟨p, hp, x - p, ⟨⟨k hm, hr⟩, hm⟩, by abel⟩

private theorem boundaryClosure (hs : tests a ≤ (tests a).adjoint)
    (B : Submodule ℂ (Pairs d)) (hb : Boundary a B) :
    (coreGraph a B).topologicalClosure = (coreGraph a B).adjoint := by
  have bd : B ≤ defect a ⊓ B.adjoint := le_of_eq hb
  have bt : B ≤ (tests a).adjoint := bd.trans (inf_le_left.trans inf_le_left)
  unfold coreGraph
  rw [adjSup]
  have h := (tests a ⊔ B).topologicalClosure_minimal
    (sup_le (le_inf hs (flipAdj bt)) (le_inf bt (bd.trans inf_le_right)))
    (show IsClosed ((↑((tests a).adjoint ⊓ B.adjoint)) : Set (Pairs d)) from
      (closedAdj _).inter (closedAdj _))
  apply le_antisymm h
  have ht : (tests a).topologicalClosure ≤ (tests a ⊔ B).topologicalClosure :=
    Submodule.topologicalClosure_mono le_sup_left
  refine (decompose (ht.trans h) inf_le_left).trans (sup_le ht ?_)
  exact (le_inf inf_le_left (inf_le_right.trans inf_le_right) :
    defect a ⊓ ((tests a).adjoint ⊓ B.adjoint) ≤ defect a ⊓ B.adjoint).trans
      ((le_of_eq (Eq.symm hb)).trans (le_sup_right.trans (tests a ⊔ B).le_topologicalClosure))

end CoreProof

open CoreProof

theorem OMA.solution : type_of% @OMA.S_mo_85452_c2.main := by
  intro d a L _ _ he hl
  have ht := test_le he
  have hg : L.graph.adjoint = L.graph := by
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hl.dense_domain,
      LinearPMap.isSelfAdjoint_def.mp hl]
  have kg : L.graph ≤ (tests a).adjoint := (le_of_eq hg.symm).trans (anti ht)
  refine ⟨boundaryClosure (ht.trans kg), ?_⟩
  let B := defect a ⊓ L.graph
  have bg : B ≤ L.graph := inf_le_right
  have hc : (coreGraph a B).topologicalClosure = L.graph := by
    apply le_antisymm ((coreGraph a B).topologicalClosure_minimal (sup_le ht bg) hl.isClosed)
    refine (decompose ((tests a).topologicalClosure_minimal ht hl.isClosed) kg).trans ?_
    exact sup_le (Submodule.topologicalClosure_mono le_sup_left)
      (le_sup_right.trans (coreGraph a B).le_topologicalClosure)
  have ha : (tests a).adjoint ⊓ B.adjoint = L.graph := by
    rw [← adjSup, ← closeAdj]
    exact (congrArg Submodule.adjoint hc).trans hg
  have hb : Boundary a B := by
    apply le_antisymm
    · exact le_inf inf_le_left (bg.trans ((le_of_eq hg.symm).trans (anti bg)))
    · exact le_inf inf_le_left ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
        (le_of_eq ha))
  refine ⟨B, ⟨hb, hc⟩, ?_⟩
  rintro C ⟨hd, hC⟩
  have cg : C ≤ L.graph :=
    le_sup_right.trans ((coreGraph a C).le_topologicalClosure.trans (le_of_eq hC))
  apply le_antisymm (le_inf ((le_of_eq hd).trans inf_le_left) cg)
  exact (le_inf (show B ≤ defect a from inf_le_left)
    (bg.trans ((le_of_eq hg.symm).trans (anti cg)))).trans (le_of_eq (Eq.symm hd))
